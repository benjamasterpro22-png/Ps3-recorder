#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <malloc.h>
#include <ppu-types.h>
#include <sys/systime.h>
#include <rsx/rsx.h>
#include <sysutil/video.h>
#include <sysutil/sysutil.h>
#include <io/pad.h>

static gcmContextData *ctx; static u32 *buf[2]; static int W,H,cur,quit;
static void sysevent(u64 st,u64 p,void *u){ if(st==SYSUTIL_EXIT_GAME) quit=1; }
static void video_init(void){
  videoState s; videoResolution r; videoConfiguration c; u32 off; int i;
  rsxInit(&ctx,0x10000,1024*1024,memalign(1024*1024,1024*1024));
  videoGetState(0,0,&s); videoGetResolution(s.displayMode.resolution,&r);
  W=r.width; H=r.height; memset(&c,0,sizeof c);
  c.resolution=s.displayMode.resolution; c.format=VIDEO_BUFFER_FORMAT_XRGB;
  c.pitch=W*4; c.aspect=s.displayMode.aspect;
  videoConfigure(0,&c,NULL,0); gcmSetFlipMode(GCM_FLIP_VSYNC);
  for(i=0;i<2;i++){ buf[i]=rsxMemalign(64,W*H*4); rsxAddressToOffset(buf[i],&off); gcmSetDisplayBuffer(i,off,W*4,W,H); }
  gcmResetFlipStatus();
}
static void flip(void){
  static int first=1;
  if(!first){ while(gcmGetFlipStatus()!=0) sysUsleep(200); gcmResetFlipStatus(); }
  first=0; gcmSetFlip(ctx,cur); rsxFlushBuffer(ctx); gcmSetWaitFlip(ctx); cur^=1;
}
/* Dibujo sobre un lienzo virtual de 640x360 (16:9) */
static void rect(int x,int y,int w,int h,u32 col){
  int x0=x*W/640,x1=(x+w)*W/640,y0=y*H/360,y1=(y+h)*H/360,i,j;
  for(j=y0;j<y1&&j<H;j++) for(i=x0;i<x1&&i<W;i++) buf[cur][j*W+i]=col;
}
static const u16 F[36]={075557,026227,071747,071717,055711,074717,074757,071111,075757,075717,
 025755,065656,034443,065556,074647,074644,034553,055755,072227,011152,055655,044447,057755,065555,
 025552,065644,025563,065655,034216,072222,055557,055552,055775,055255,055222,071247};
static void text(int x,int y,int z,u32 col,const char *s){
  for(;*s;s++,x+=4*z){ int c=*s,k=c>='0'&&c<='9'?c-'0':c>='A'&&c<='Z'?c-'A'+10:-1,b;
    if(k<0) continue;
    for(b=0;b<15;b++) if(F[k]>>(14-b)&1) rect(x+b%3*z,y+b/3*z,z,z,col); }
}
/* 0 cruz, 1 circulo, 2 cuadrado, 3 triangulo */
static void icon(int x,int y,int t){
  int i; rect(x,y,18,18,0x222222);
  for(i=0;i<12;i++){
    if(t==0){ rect(x+3+i,y+3+i,2,2,0x6699ff); rect(x+13-i,y+3+i,2,2,0x6699ff); }
    if(t==2){ rect(x+3+i,y+3,2,2,0xff88cc); rect(x+3+i,y+14,2,2,0xff88cc); rect(x+3,y+3+i,2,2,0xff88cc); rect(x+14,y+3+i,2,2,0xff88cc); }
    if(t==3){ rect(x+3+i,y+13,2,2,0x55dd99); rect(x+3+i/2,y+13-i,2,2,0x55dd99); rect(x+14-i/2,y+13-i,2,2,0x55dd99); }
  }
  if(t==1) for(i=-6;i<=6;i++){ int j=i<0?-i:i, e=j<3?6:j<5?5:j<6?3:1;
    rect(x+8+i,y+9-e,2,2,0xff5555); rect(x+8+i,y+9+e,2,2,0xff5555); }
}
enum {X=1,O=2,SQ=4,TR=8,LE=16,RI=32,UP=64,DN=128};
static int readpad(void){
  static int old; padInfo in; padData d; static int held; int now,hit;
  ioPadGetInfo(&in); if(!in.status[0]) return 0;
  ioPadGetData(0,&d); if(d.len){
    held=(d.BTN_CROSS?X:0)|(d.BTN_CIRCLE?O:0)|(d.BTN_SQUARE?SQ:0)|(d.BTN_TRIANGLE?TR:0)
      |(d.BTN_LEFT||d.ANA_L_H<60?LE:0)|(d.BTN_RIGHT||d.ANA_L_H>195?RI:0)
      |(d.BTN_UP||d.ANA_L_V<60?UP:0)|(d.BTN_DOWN||d.ANA_L_V>195?DN:0); }
  now=held; hit=now&~old; old=now; return hit;
}

typedef struct {int n,s;} Card;
static Card me[3],bot[3],tm,tb; static int um[3],ub[3],sel,pts[2],goal=15,stake,owner,played,shown;
static char msg[64];

static int val(Card c){
  if(c.n==1) return c.s==0?14:c.s==1?13:8;
  if(c.n==7) return c.s==0?12:c.s==2?11:4;
  if(c.n==3) return 10; if(c.n==2) return 9;
  if(c.n>=10) return c.n-5;
  return c.n-3;
}
static int envido(Card *h){
  int i,j,b=0,v[3];
  for(i=0;i<3;i++){ v[i]=h[i].n<10?h[i].n:0; if(v[i]>b) b=v[i]; }
  for(i=0;i<3;i++) for(j=i+1;j<3;j++) if(h[i].s==h[j].s && 20+v[i]+v[j]>b) b=20+v[i]+v[j];
  return b;
}
/* Cartas originales del HTML: 40 + dorso, 120x184 XRGB */
__asm__(".section .rodata\n.balign 4\n.globl cartas_bin\ncartas_bin:\n.incbin \"source/cards.bin\"\n.previous\n");
extern const u32 cartas_bin[];
static void sprite(int x,int y,int idx){
  int x0=x*W/640,x1=(x+60)*W/640,y0=y*H/360,y1=(y+92)*H/360,i,j;
  const u32 *src=cartas_bin+idx*120*184;
  for(j=y0;j<y1&&j<H;j++) for(i=x0;i<x1&&i<W;i++)
    buf[cur][j*W+i]=src[(j-y0)*184/(y1-y0)*120+(i-x0)*120/(x1-x0)];
}
static void card(int x,int y,Card c,int mark){
  if(mark) rect(x-4,y-4,68,100,0xffee00);
  sprite(x,y,c.s*10+(c.n<8?c.n-1:c.n-3));
}
/* menu: texto de cada boton (cruz, circulo, cuadrado, triangulo) o NULL */
static void draw(const char **lab,int pick){
  char t[48]; int i,y=250;
  rect(0,0,640,360,0x14532d);
  snprintf(t,48,"VOS %d  RIVAL %d  A %d",pts[0],pts[1],goal); text(12,10,3,0xffffff,t);
  text(12,160,3,0xffee88,msg);
  for(i=0;i<3;i++) if(!ub[i]) sprite(170+i*70,40,40);
  if(shown&2) card(400,70,tb,0);
  if(shown&1) card(400,180,tm,0);
  for(i=0;i<3;i++) if(!um[i]) card(100+i*80,250,me[i],pick&&sel==i);
  for(i=0;i<4;i++) if(lab[i]){ icon(480,y,i); text(504,y+4,2,0xffffff,lab[i]); y+=26; }
  if(pick) text(100,345,2,0xcccccc,"FLECHAS O STICK PARA ELEGIR CARTA");
  flip();
}
/* espera un boton valido y devuelve 0..3 */
static int ask(const char *a,const char *b,const char *c,const char *d,int pick){
  const char *l[4]={a,b,c,d}; int k,i;
  while(!quit){
    draw(l,pick); sysUtilCheckCallback(); k=readpad();
    if(pick && (k&(LE|RI))){ int step=k&LE?2:1; do sel=(sel+step)%3; while(um[sel]); }
    for(i=0;i<4;i++) if(l[i] && (k&(1<<i))) return i;
  }
  exit(0);
}
static void say(const char *s){ snprintf(msg,64,"%s",s); ask("SEGUIR",0,0,0,0); }

/* El rival canta truco: devuelve 0 si la mano termina */
static int botcalls(void){
  int r;
  snprintf(msg,64,"RIVAL CANTA %s",stake==1?"TRUCO":stake==2?"RETRUCO":"VALE CUATRO");
  r=ask("QUIERO","NO QUIERO",0,0,0);
  if(r==1){ pts[1]+=stake; return 0; }
  stake++; owner=0; return 1;
}
static int mecall(void){
  int i,best=0; for(i=0;i<3;i++) if(!ub[i]&&val(bot[i])>best) best=val(bot[i]);
  if(best>=9 || rand()%5==0){ stake++; owner=1; say("RIVAL DICE QUIERO"); return 1; }
  say("RIVAL NO QUIERE"); pts[0]+=stake; return 0;
}
static void hand(int mano){
  Card d[40],t; int i,j,k=0,turn=mano,n,w[3],sang=0;
  for(i=0;i<4;i++) for(j=1;j<=12;j++) if(j!=8&&j!=9){ d[k].n=j; d[k++].s=i; }
  for(i=39;i;i--){ j=rand()%(i+1); t=d[i]; d[i]=d[j]; d[j]=t; }
  for(i=0;i<3;i++){ me[i]=d[i]; bot[i]=d[i+3]; um[i]=ub[i]=0; }
  stake=1; owner=-1; sel=0;
  for(n=0;n<3;n++){
    int p=-1,q=-1; shown=0; msg[0]=0;
    for(j=0;j<2;j++,turn^=1){
      if(turn==0){
        for(;;){
          int can=owner!=1&&stake<4, env=!n&&!sang&&stake==1, r;
          while(um[sel]) sel=(sel+1)%3;
          r=ask("TIRAR CARTA","IRSE AL MAZO",env?"ENVIDO":0,can?(stake==1?"TRUCO":stake==2?"RETRUCO":"VALE CUATRO"):0,1);
          if(r==0) break;
          if(r==1){ pts[1]+=stake; return; }
          if(r==2){ int a=envido(me),b=envido(bot); sang=1;
            if(b>=26){ int g=a>b||(a==b&&mano==0); pts[g?0:1]+=2; snprintf(msg,64,"VOS %d RIVAL %d",a,b); ask("SEGUIR",0,0,0,0); }
            else { pts[0]++; say("RIVAL NO QUIERE"); }
          }
          if(r==3 && !mecall()) return;
          if(pts[0]>=goal||pts[1]>=goal) return;
        }
        p=sel; um[p]=1; tm=me[p]; shown|=1;
      } else {
        int need=p>=0?val(me[p]):0, low=-1, beat=-1;
        if(owner!=0 && stake<4){ int high=0; for(i=0;i<3;i++) if(!ub[i]&&val(bot[i])>=10) high=1;
          if(high && rand()%3==0 && !botcalls()) return; }
        for(i=0;i<3;i++) if(!ub[i]){
          if(low<0||val(bot[i])<val(bot[low])) low=i;
          if(val(bot[i])>need && (beat<0||val(bot[i])<val(bot[beat]))) beat=i; }
        q=beat>=0?beat:low; ub[q]=1; tb=bot[q]; shown|=2;
      }
    }
    i=val(me[p]); j=val(bot[q]); w[n]=i>j?0:j>i?1:2;
    say(w[n]==0?"GANASTE LA BAZA":w[n]==1?"BAZA DEL RIVAL":"PARDA");
    turn=w[n]==2?mano:w[n];
    { int g=-1;
      if(n==1){ if(w[0]==2) g=w[1]==2?-1:w[1]; else if(w[1]==2||w[1]==w[0]) g=w[0]; }
      if(n==2) g=w[2]!=2?w[2]:w[0]!=2?w[0]:mano;
      if(g>=0){ pts[g]+=stake; return; } }
  }
}
int main(void){
  int mano=0,opt=0,k; u64 sec,ns;
  video_init(); ioPadInit(7); sysUtilRegisterCallback(0,sysevent,NULL);
  while(!quit){
    rect(0,0,640,360,0x14532d); text(200,60,8,0xffee88,"TRUCO"); text(212,120,6,0xffffff,"CRIOLLO");
    text(230,200,4,opt==0?0xffee00:0x999999,"A 15 PUNTOS"); text(230,240,4,opt==1?0xffee00:0x999999,"A 30 PUNTOS");
    icon(230,300,0); text(254,304,2,0xffffff,"JUGAR");
    flip(); sysUtilCheckCallback(); k=readpad();
    if(k&(UP|DN)) opt^=1;
    if(k&X){
      sysGetCurrentTime(&sec,&ns); srand(sec^ns); goal=opt?30:15; pts[0]=pts[1]=0;
      while(pts[0]<goal&&pts[1]<goal){ hand(mano); mano^=1; }
      shown=0; say(pts[0]>=goal?"GANASTE LA PARTIDA":"GANO EL RIVAL");
    }
  }
  return 0;
}
