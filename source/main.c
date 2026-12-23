#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <setjmp.h>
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
  gcmResetFlipStatus(); gcmSetFlip(ctx,cur); rsxFlushBuffer(ctx); gcmSetWaitFlip(ctx);
  while(gcmGetFlipStatus()!=0) usleep(200);
  cur^=1;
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
enum {X=1,O=2,SQ=4,TR=8,LE=16,RI=32,UP=64,DN=128,ST=256};
static int readpad(void){
  static int old; padInfo in; padData d; static int held; int now,hit;
  ioPadGetInfo(&in); if(!in.status[0]) return 0;
  ioPadGetData(0,&d); if(d.len){
    held=(d.BTN_START?ST:0)|(d.BTN_CROSS?X:0)|(d.BTN_CIRCLE?O:0)|(d.BTN_SQUARE?SQ:0)|(d.BTN_TRIANGLE?TR:0)
      |(d.BTN_LEFT||d.ANA_L_H<60?LE:0)|(d.BTN_RIGHT||d.ANA_L_H>195?RI:0)
      |(d.BTN_UP||d.ANA_L_V<60?UP:0)|(d.BTN_DOWN||d.ANA_L_V>195?DN:0); }
  now=held; hit=now&~old; old=now; return hit;
}

typedef struct {int n,s;} Card;
static Card me[3],bot[3],tm[3],tb[3]; static int um[3],ub[3],sel,pts[2],goal=30,stake,owner,nm,nb;
static jmp_buf home;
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
/* Cartas originales (120x184) y pantallas del HTML (1280x720), XRGB */
#define BIN(n,f) __asm__(".section .rodata\n.balign 4\n.globl " #n "\n" #n ":\n.incbin \"source/" f "\"\n.previous\n"); extern const u32 n[];
BIN(cartas_bin,"cards.bin") BIN(menu_bin,"menu.bin") BIN(mesa_bin,"mesa.bin")
static void blit(const u32 *src,int sw,int sh,int x,int y,int w,int h){
  static u32 line[4096];
  int x0=x*W/640,x1=(x+w)*W/640,y0=y*H/360,y1=(y+h)*H/360,i,j,last=-1;
  for(j=y0;j<y1&&j<H;j++){ int sy=(j-y0)*sh/(y1-y0);
    if(sy!=last){ for(i=x0;i<x1;i++) line[i-x0]=src[sy*sw+(i-x0)*sw/(x1-x0)]; last=sy; }
    memcpy(buf[cur]+j*W+x0,line,(x1-x0)*4); }
}
static void sprite(int x,int y,int w,int h,int idx){ blit(cartas_bin+idx*120*184,120,184,x,y,w,h); }
static int idx(Card c){ return c.s*10+(c.n<8?c.n-1:c.n-3); }
static void button(int x,int y,int w,int ic,const char *s){
  rect(x,y,w,24,0x140a04); rect(x+1,y+1,w-2,21,0x4a2812);
  if(ic>=0) icon(x+4,y+3,ic);
  text(x+(ic>=0?27:(w-(int)strlen(s)*8)/2),y+7,2,0xf6e7c1,s);
}
static void table(int pick){
  char t[8]; int i;
  blit(mesa_bin,1280,720,0,0,640,360);
  text(20,14,3,0xf6e7c1,"VOS"); snprintf(t,8,"%d",pts[0]); text(20,36,6,0xf6e7c1,t);
  text(16,84,3,0xf6e7c1,"DON CACHO"); snprintf(t,8,"%d",pts[1]); text(20,106,6,0xf6e7c1,t);
  snprintf(t,8,"A %d",goal); text(20,138,1,0xffee88,t);
  for(i=nb;i<3;i++) sprite(316+i*14,18,30,46,40);
  for(i=0;i<3;i++){
    if(i<nb) sprite(180+i*95,78,54,84,idx(tb[i]));
    if(i<nm) sprite(208+i*95,122,54,84,idx(tm[i]));
  }
  for(i=0;i<3;i++) if(!um[i]){
    int x=204+i*80,y=pick&&sel==i?234:244;
    if(pick&&sel==i) rect(x-3,y-3,78,117,0xffee00);
    sprite(x,y,72,111,idx(me[i]));
  }
  text(10,286,2,0xf6e7c1,msg);
  text(556,8,2,0xf6e7c1,"START PAUSA");
}
static void frame(void){ flip(); sysUtilCheckCallback(); if(quit) exit(0); }
static void pause_menu(void){
  int k;
  for(;;){
    rect(0,0,640,360,0x140a04); text(260,80,6,0xf6e7c1,"PAUSA");
    button(230,150,180,0,"SEGUIR"); button(230,185,180,2,"MENU PRINCIPAL"); button(230,220,180,1,"SALIR");
    frame(); k=readpad();
    if(k&(X|ST)) return;
    if(k&SQ) longjmp(home,1);
    if(k&O) exit(0);
  }
}
/* espera un boton valido y devuelve 0..3 */
static int ask(const char *a,const char *b,const char *c,const char *d,int pick){
  const char *l[4]={a,b,c,d}; int k,i,y;
  for(;;){
    table(pick);
    for(i=0,y=214;i<4;i++) if(l[i]){ button(490,y,144,i,l[i]); y+=28; }
    frame(); k=readpad();
    if(k&ST) pause_menu();
    if(pick && (k&(LE|RI))){ int step=k&LE?2:1; do sel=(sel+step)%3; while(um[sel]); }
    for(i=0;i<4;i++) if(l[i] && (k&(1<<i))) return i;
  }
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
  stake=1; owner=-1; sel=0; nm=nb=0;
  for(n=0;n<3;n++){
    int p=-1,q=-1; msg[0]=0;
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
        p=sel; um[p]=1; tm[nm++]=me[p];
      } else {
        int need=p>=0?val(me[p]):0, low=-1, beat=-1;
        if(owner!=0 && stake<4){ int high=0; for(i=0;i<3;i++) if(!ub[i]&&val(bot[i])>=10) high=1;
          if(high && rand()%3==0 && !botcalls()) return; }
        for(i=0;i<3;i++) if(!ub[i]){
          if(low<0||val(bot[i])<val(bot[low])) low=i;
          if(val(bot[i])>need && (beat<0||val(bot[i])<val(bot[beat]))) beat=i; }
        q=beat>=0?beat:low; ub[q]=1; tb[nb++]=bot[q];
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
static void valores(void){
  static const char *R[14]={"1E","1B","7E","7O","3E3B3O3C","2E2B2O2C","1O1C","12E12B12O12C",
    "11E11B11O11C","10E10B10O10C","7B7C","6E6B6O6C","5E5B5O5C","4E4B4O4C"};
  int i; char t[4];
  do{
    rect(0,0,640,360,0x2a1608); text(12,8,3,0xf6e7c1,"VALORES DE MAYOR A MENOR");
    for(i=0;i<14;i++){
      const char *p=R[i]; int x=i<7?20:330,y=32+i%7*44,cx=x+30; Card c;
      snprintf(t,4,"%d",i+1); text(x,y+16,2,0xffee88,t);
      while(*p){ c.n=strtol(p,(char**)&p,10); c.s=*p=='E'?0:*p=='B'?1:*p=='O'?2:3; p++;
        sprite(cx,y,26,40,idx(c)); cx+=30; }
    }
    button(490,328,144,1,"VOLVER"); frame();
  }while(!(readpad()&O));
}
int main(void){
  static const char *info="";
  int mano=0,opt=0,k; u64 sec,ns;
  video_init(); ioPadInit(7); sysUtilRegisterCallback(0,sysevent,NULL);
  if(setjmp(home)) info="";
  for(;;){
    int y=126+opt*29; if(opt==6) y=300;
    blit(menu_bin,1280,720,0,0,640,360);
    button(245,300,150,-1,"SALIR");
    rect(242,y-3,156,2,0xffee00); rect(242,y+22,156,2,0xffee00);
    rect(242,y-3,2,27,0xffee00); rect(396,y-3,2,27,0xffee00);
    text(410,y+7,2,0xffee00,info);
    button(490,328,144,0,"ELEGIR"); frame(); k=readpad();
    if(k&UP){ opt=(opt+6)%7; info=""; }
    if(k&DN){ opt=(opt+1)%7; info=""; }
    if(opt==3 && (k&(X|LE|RI))){ goal=goal==30?15:30; info=goal==30?"A 30 PUNTOS":"A 15 PUNTOS"; continue; }
    if(!(k&X)) continue;
    if(opt==0){
      sysGetCurrentTime(&sec,&ns); srand(sec^ns); pts[0]=pts[1]=0;
      while(pts[0]<goal&&pts[1]<goal){ hand(mano); mano^=1; }
      say(pts[0]>=goal?"GANASTE":"GANO DON CACHO");
    } else if(opt==4) info="START PAUSA";
    else if(opt==5) valores();
    else if(opt==6) exit(0);
    else info="PROXIMAMENTE";
  }
}
