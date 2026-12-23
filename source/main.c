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
#include <audio/audio.h>
#include <errno.h>
#include <sys/time.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <net/net.h>
#include <sysmodule/sysmodule.h>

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
static void pump(void);
static int music=1,coins,owned=1,mazo;
static void flip(void){
  pump();
  gcmResetFlipStatus(); gcmSetFlip(ctx,cur); rsxFlushBuffer(ctx); gcmSetWaitFlip(ctx);
  while(gcmGetFlipStatus()!=0){ pump(); usleep(200); }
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
  if(t==4) text(x+2,y+4,2,0xffffff,"R1");
  if(t==1) for(i=-6;i<=6;i++){ int j=i<0?-i:i, e=j<3?6:j<5?5:j<6?3:1;
    rect(x+8+i,y+9-e,2,2,0xff5555); rect(x+8+i,y+9+e,2,2,0xff5555); }
}
enum {X=1,O=2,SQ=4,TR=8,LE=16,RI=32,UP=64,DN=128,ST=256,R1B=512};
static int readpad(void){
  static int old; padInfo in; padData d; static int held; int now,hit;
  ioPadGetInfo(&in); if(!in.status[0]) return 0;
  ioPadGetData(0,&d); if(d.len){
    held=(d.BTN_R1?R1B:0)|(d.BTN_START?ST:0)|(d.BTN_CROSS?X:0)|(d.BTN_CIRCLE?O:0)|(d.BTN_SQUARE?SQ:0)|(d.BTN_TRIANGLE?TR:0)
      |(d.BTN_LEFT||d.ANA_L_H<60?LE:0)|(d.BTN_RIGHT||d.ANA_L_H>195?RI:0)
      |(d.BTN_UP||d.ANA_L_V<60?UP:0)|(d.BTN_DOWN||d.ANA_L_V>195?DN:0); }
  now=held; hit=now&~old; old=now; return hit;
}

typedef struct {int n,s;} Card;
static Card me[3],bot[3],tm[3],tb[3]; static int um[3],ub[3],sel,pts[2],goal=30,stake,owner,nm,nb,dm,bh,sang,mano_g;
static jmp_buf home;
static int nfd=-1,online,paired,host;
static int known,turn,tw[3],club=-1,rival=-1;
static const char *CL[30]={"ARGENTINOS JRS","ATL TUCUMAN","BANFIELD","BARRACAS CENTRAL","BELGRANO","BOCA JUNIORS","CENTRAL CORDOBA","DEF Y JUSTICIA","DEP MADRYN","ESTUDIANTES LP","GIMNASIA LP","GIMNASIA MZA","GODOY CRUZ","HURACAN","INDEP RIVADAVIA","INDEPENDIENTE","INSTITUTO","LANUS","NEWELLS","PLATENSE","RACING","RIESTRA","RIVER PLATE","ROSARIO CENTRAL","SAN LORENZO","SARMIENTO","TALLERES","TIGRE","UNION","VELEZ"};
static char shout[32]; static int shouty; static const char *extra;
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
#define S_MUSICA 0,500736
#define S_CARTA 500736,6000
#define S_REPARTIR 506736,38400
#define S_MESA 545136,8400
#define S_PUNTO 553536,6000
BIN(sonidos_bin,"sonidos.bin") BIN(mazo_m_bin,"mazo_m.bin") BIN(mazo_w_bin,"mazo_w.bin")
static const struct{ const char *t; int who,off,len; } VZ[]={{"TRUCO",1,559536,11469},{"TRUCO",0,571005,11469},{"ENVIDO",1,582474,9172},{"ENVIDO ESTA PRIMERO",1,582474,9172},{"ENVIDO",0,591646,9172},{"ENVIDO ESTA PRIMERO",0,591646,9172},{"FALTA ENVIDO",1,600818,10400},{"FALTA ENVIDO",0,611218,10400},{"QUIERO",1,621618,16816},{"QUIERO",0,638434,16816},{"SON BUENAS",1,655250,10398},{"SON BUENAS",0,665648,10398},{"QUIERO RETRUCO",1,676046,14470},{"QUIERO RETRUCO",0,690516,14470},{"QUIERO VALE 4",1,704986,15484},{"QUIERO VALE 4",0,720470,15484}};
typedef struct{ int off,len,pos; } Ch;
static Ch ch[3]; /* 0 musica, 1 voz, 2 efectos */
static int aok; static audioPortConfig acfg; static u32 aport; static u64 ablk=1;
static void play(int c,int off,int len){ ch[c].off=off; ch[c].len=len; ch[c].pos=0; }
/* mezcla y llena los bloques libres: PCM de 24 kHz a la salida de 48 kHz */
static void pump(void){
  const s16 *pcm=(const s16*)sonidos_bin; u64 rd;
  if(!aok) return;
  rd=*(u64*)((u64)acfg.readIndex);
  while(ablk!=rd){
    float *o=(float*)((u64)acfg.audioDataStart)+ablk*AUDIO_BLOCK_SAMPLES*2; int i,c;
    for(i=0;i<AUDIO_BLOCK_SAMPLES;i++){ float v=0;
      for(c=0;c<3;c++){ Ch *h=&ch[c]; float vol=1.0f;
        if(!c){ if(!music) continue; if(h->pos>=h->len*2) h->pos=0; vol=ch[1].pos<ch[1].len*2?.05f:.2f; }
        if(h->pos>=h->len*2) continue;
        v+=pcm[h->off+h->pos/2]*vol/32768.0f; h->pos++; }
      o[i*2]=o[i*2+1]=v; }
    ablk=(ablk+1)%16;
  }
}
static void audio_init(void){
  audioPortParam p; memset(&p,0,sizeof p); p.numChannels=2; p.numBlocks=16;
  if(audioInit()||audioPortOpen(&p,&aport)||audioGetPortConfig(aport,&acfg)||audioPortStart(aport)) return;
  play(0,S_MUSICA); aok=1;
}
static const u32 *cartas(int m){ return m==1?mazo_m_bin:m==2?mazo_w_bin:cartas_bin; }
static void sprite(int x,int y,int w,int h,int idx){ blit(cartas(mazo)+idx*120*184,120,184,x,y,w,h); }
static int idx(Card c){ return c.s*10+(c.n<8?c.n-1:c.n-3); }
static void button(int x,int y,int w,int ic,const char *s){
  rect(x,y,w,24,0x140a04); rect(x+1,y+1,w-2,21,0x4a2812);
  if(ic>=0) icon(x+4,y+3,ic);
  text(x+(ic>=0?27:(w-(int)strlen(s)*8)/2),y+7,2,0xf6e7c1,s);
}
BIN(escudos_bin,"escudos.bin")
static void crest(int x,int y,int sz,int k){
  int x0=x*W/640,x1=(x+sz)*W/640,y0=y*H/360,y1=(y+sz)*H/360,i,j;
  for(j=y0;j<y1;j++) for(i=x0;i<x1;i++){
    u32 c=escudos_bin[k*4096+(j-y0)*64/(y1-y0)*64+(i-x0)*64/(x1-x0)];
    if(c>>24) buf[cur][j*W+i]=c&0xffffff; }
}
static void table(int pick){
  char t[8]; int i;
  { static int last; if(pts[0]+pts[1]>last) play(2,S_PUNTO); last=pts[0]+pts[1]; }
  blit(mesa_bin,1280,720,0,0,640,360);
  text(12,16,2,0xf6e7c1,club<0?"VOS":CL[club]); snprintf(t,8,"%d",pts[0]); text(20,36,6,0xf6e7c1,t);
  text(12,86,2,0xf6e7c1,online?"RIVAL":rival<0?"DON CACHO":CL[rival]);
  if(online){ rect(258,6,58,58,0x3a2010); rect(312,2,144,18,0x3a2010); text(316,6,2,0xf6e7c1,"RIVAL"); }
  if(rival>=0){ rect(258,6,58,58,0x3a2010); crest(261,9,52,rival); rect(312,2,144,18,0x3a2010); text(316,6,2,0xf6e7c1,CL[rival]); } snprintf(t,8,"%d",pts[1]); text(20,106,6,0xf6e7c1,t);
  snprintf(t,8,"A %d",goal); text(20,138,1,0xffee88,t);
  for(i=0;i<bh;i++) sprite(316+i*14,18,30,46,40);
  for(i=0;i<3;i++){
    if(i<nb) sprite(180+i*95,78,54,84,idx(tb[i]));
    if(i<nm) sprite(208+i*95,122,54,84,idx(tm[i]));
  }
  for(i=0;i<3;i++) if(i<dm&&!um[i]){
    int x=204+i*80,y=pick&&sel==i?234:244;
    if(pick&&sel==i) rect(x-3,y-3,78,117,0xffee00);
    sprite(x,y,72,111,idx(me[i]));
  }
  if(shout[0]){ int w=(int)strlen(shout)*28+30,x=320-w/2;
    rect(x-4,shouty-4,w+8,63,0x3a1c08); rect(x,shouty,w,55,0xf6e7c1);
    text(x+18,shouty+10,7,0x3a1c08,shout); }
  text(10,286,2,0xf6e7c1,msg);
  text(556,8,2,0xf6e7c1,"START PAUSA");
}
static void net_poll(void);
static void frame(void){ flip(); sysUtilCheckCallback(); if(quit) exit(0); net_poll(); }
static void pause_menu(void){
  int k;
  for(;;){
    rect(0,0,640,360,0x140a04); text(260,80,6,0xf6e7c1,"PAUSA");
    button(230,150,180,0,"SEGUIR"); button(230,185,180,2,"MENU PRINCIPAL"); button(230,220,180,1,"SALIR"); button(230,255,180,3,music?"MUSICA SI":"MUSICA NO");
    frame(); k=readpad();
    if(k&TR) music^=1;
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
    if(extra) button(490,y,144,4,extra);
    frame(); k=readpad();
    if(k&ST) pause_menu();
    if(extra&&(k&R1B)) return 4;
    if(pick && (k&(LE|RI))){ int step=k&LE?2:1; do sel=(sel+step)%3; while(um[sel]); }
    for(i=0;i<4;i++) if(l[i] && (k&(1<<i))) return i;
  }
}
static u64 now(void){ u64 sec,ns; sysGetCurrentTime(&sec,&ns); return sec*1000+ns/1000000; }
/* pausa automatica; X la saltea */
static void hold(int ms){
  u64 t=now();
  while(now()-t<(u64)ms){ int k; table(0); frame(); k=readpad(); if(k&ST) pause_menu(); if(k&X) break; }
}
static void say(const char *s){ snprintf(msg,64,"%s",s); hold(1300); }
/* animacion de una carta de un lugar a otro */
static void fly(int c,int ax,int ay,int aw,int ah,int bx,int by,int bw,int bhh,int ms){
  u64 t0=now(); int t;
  if(c!=40) play(2,S_CARTA);
  do{ t=(int)(now()-t0); if(t>ms) t=ms; table(0);
    sprite(ax+(bx-ax)*t/ms,ay+(by-ay)*t/ms,aw+(bw-aw)*t/ms,ah+(bhh-ah)*t/ms,c); frame();
  }while(t<ms);
}
/* quien gana la mano tras la baza n (-1: sigue) */
static int decide(const int *w,int n,int mano){
  if(n==1){ if(w[0]==2) return w[1]==2?-1:w[1]; if(w[1]==2||w[1]==w[0]) return w[0]; }
  if(n==2) return w[2]!=2?w[2]:w[0]!=2?w[0]:mano;
  return -1;
}
/* juega la mano hasta el final: 1 si gana el rival */
static int solve(int *a,int *b,int *w,int n,int t,int lead){
  int i,*hh=t?b:a;
  for(i=0;i<3;i++){ int c=hh[i],r; if(!c) continue; hh[i]=0;
    if(!lead) r=solve(a,b,w,n,!t,c);
    else { int mv=t?lead:c,bv=t?c:lead,g; w[n]=mv>bv?0:bv>mv?1:2; g=decide(w,n,mano_g);
      r=g>=0?g:solve(a,b,w,n+1,w[n]==2?mano_g:w[n],0); }
    hh[i]=c; if(r==t) return r; }
  return !t;
}
/* mano que podrias tener, segun lo que el rival vio (no mira tus cartas) */
static void world(Card *g){
  Card u[40],x; int i,j,k=0,m,tries=0;
  for(i=0;i<4;i++) for(j=1;j<=12;j++){
    int seen=j==8||j==9;
    for(m=0;m<3;m++) if((bot[m].s==i&&bot[m].n==j)||(m<nm&&tm[m].s==i&&tm[m].n==j)) seen=1;
    if(!seen){ u[k].n=j; u[k++].s=i; } }
  for(m=0;m<nm;m++) g[m]=tm[m];
  do for(i=0;i<3-nm;i++){ j=i+rand()%(k-i); x=u[i]; u[i]=u[j]; u[j]=x; g[nm+i]=u[i]; }
  while(known>=0&&envido(g)!=known&&++tries<60);
}
/* chance de ganar la mano; c>=0: tirando esa carta */
static float prob(int c){
  int it,i,wins=0,n=nm<nb?nm:nb,lead=nm>n?val(tm[n]):nb>n?val(tb[n]):0;
  for(it=0;it<300;it++){
    int a[3]={0,0,0},b[3],w[3],r; Card g[3]; world(g);
    for(i=nm;i<3;i++) a[i-nm]=val(g[i]);
    for(i=0;i<3;i++){ b[i]=ub[i]||i==c?0:val(bot[i]); w[i]=tw[i]; }
    if(c<0) r=solve(a,b,w,n,turn,lead);
    else if(!lead) r=solve(a,b,w,n,0,val(bot[c]));
    else { int v=val(bot[c]),d; w[n]=lead>v?0:v>lead?1:2; d=decide(w,n,mano_g);
      r=d>=0?d:solve(a,b,w,n+1,w[n]==2?mano_g:w[n],0); }
    wins+=r;
  }
  return wins/300.0f;
}
static float probE(void){
  int it,wins=0,mine=envido(bot);
  for(it=0;it<300;it++){ Card g[3]; int x; world(g); x=envido(g); wins+=!(x>mine||(x==mine&&mano_g==0)); }
  return wins/300.0f;
}
static int luck(int pct){ return rand()%100<pct; }
static void call(int who,const char *t){ snprintf(shout,32,"%s",t); shouty=who?90:170;
  int i; for(i=0;i<(int)(sizeof VZ/sizeof *VZ);i++) if(VZ[i].who==who&&!strcmp(t,VZ[i].t)) play(1,VZ[i].off,VZ[i].len);
  if(strstr(t,"TRUCO")||strstr(t,"VALE")) play(2,S_MESA); }
static void sing(int who,const char *t){ call(who,t); hold(1500); shout[0]=0; }
static int over(void){
  if(pts[0]>goal) pts[0]=goal; if(pts[1]>goal) pts[1]=goal;
  return pts[0]==goal||pts[1]==goal;
}
static int none(const int *u){ return !u[0]&&!u[1]&&!u[2]; }
/* 1 envido, 2 real, 3 falta, 0 volver */
static int raise_menu(int ne,int r){
  int k=ask(!r&&ne<2?"ENVIDO":0,"VOLVER",r?0:"REAL ENVIDO","FALTA ENVIDO",0);
  return k==0?1:k==1?0:k==2?2:3;
}
/* ---- red: MQTT ---- */
#ifndef MSG_DONTWAIT
#define MSG_DONTWAIT 0x80
#endif
#define LOBBY "trucocriollo/v2/lobby"
typedef struct{ char c; int v; } Act;
static char myid[9],peer[9]; static Act cola[32]; static int qh,qt,rxlen,caida; static u32 seed;
static u64 last_rx,last_tx;
static u64 now(void);
static void publish(const char *top,const char *m){
  unsigned char b[128]; int tl=strlen(top),ml=strlen(m);
  b[0]=0x30; b[1]=2+tl+ml; b[2]=0; b[3]=tl; memcpy(b+4,top,tl); memcpy(b+4+tl,m,ml);
  if(send(nfd,b,4+tl+ml,0)!=4+tl+ml) caida=1;
}
static void publish_to(const char *id,const char *m){ char t[48]; snprintf(t,48,"trucocriollo/v2/p/%s",id); publish(t,m); }
static void subscribe(const char *top){
  unsigned char b[80]; int tl=strlen(top);
  b[0]=0x82; b[1]=5+tl; b[2]=0; b[3]=1; b[4]=0; b[5]=tl; memcpy(b+6,top,tl); b[6+tl]=0;
  if(send(nfd,b,7+tl,0)!=7+tl) caida=1;
}
/* 1 si hay un mensaje completo (sin bloquear) */
static int receive(char *m){
  static unsigned char b[1024]; int r;
  r=recv(nfd,b+rxlen,sizeof b-rxlen,MSG_DONTWAIT);
  if(r>0) rxlen+=r; else if(r==0) caida=1;
  while(rxlen>=2){
    int n=b[1]+2,got=0;
    if(b[1]&0x80){ rxlen=0; break; }
    if(rxlen<n) break;
    if((b[0]&0xf0)==0x30&&n>4){ int tl=b[2]<<8|b[3],ml=n-4-tl;
      if(ml>0&&ml<40){ memcpy(m,b+4+tl,ml); m[ml]=0; got=1; } }
    memmove(b,b+n,rxlen-n); rxlen-=n;
    if(got) return 1;
  }
  return 0;
}
static void handle(const char *m){
  char id[9],o[48];
  if(m[0]=='H'||m[0]=='P') last_rx=now();
  if(m[0]=='P'&&paired&&qt-qh<32){ cola[qt%32].c=m[1]; cola[qt%32].v=m[2]-'0'; qt++; }
  if(m[0]=='X'&&paired) caida=1;
  if(strlen(m)<9) return;
  memcpy(id,m+1,8); id[8]=0;
  if(m[0]=='B'&&!paired&&strcmp(myid,id)<0){ snprintf(o,48,"I%s%02d%u",myid,goal,(unsigned)seed); publish_to(id,o); }
  if(m[0]=='I'&&!paired&&strlen(m)>11){
    strcpy(peer,id); goal=m[9]=='1'?15:30; seed=strtoul(m+11,0,10); paired=1; host=0; last_rx=now();
    snprintf(o,48,"A%s",myid); publish_to(peer,o); }
  if(m[0]=='A'){
    if(!paired){ strcpy(peer,id); paired=1; host=1; last_rx=now(); }
    else if(strcmp(id,peer)) publish_to(id,"X"); }
}
static void net_poll(void){
  char m[48]; u64 t;
  if(nfd<0) return;
  while(receive(m)) handle(m);
  t=now();
  if(t-last_tx>2000){ last_tx=t;
    if(paired) publish_to(peer,"H"); else { snprintf(m,48,"B%s",myid); publish(LOBBY,m); } }
  if(caida||(paired&&t-last_rx>30000)) longjmp(home,2);
}
static void net_send(Act a){ char m[4]={'P',a.c,'0'+a.v,0}; publish_to(peer,m); }
static Act net_get(void){
  while(qh==qt){
    int k; table(0); text(490,230,2,0xf6e7c1,"ESPERANDO AL"); text(490,246,2,0xf6e7c1,"RIVAL");
    frame(); k=readpad(); if(k&ST) pause_menu(); }
  return cola[qh++%32];
}
static Act act(char c,int v){ Act a; a.c=c; a.v=v; return a; }
static const char *TN[5]={"","","TRUCO","QUIERO RETRUCO","QUIERO VALE 4"};
/* ---- decisiones: mis botones, la compu o el rival online ---- */
static Act turno(int who,int n){
  Act a;
  if(!who){
    for(;;){
      int can=owner!=1&&stake<4,env=!n&&!sang&&stake==1,r;
      while(um[sel]) sel=(sel+1)%3;
      r=ask("TIRAR CARTA","IRSE AL MAZO",env?"ENVIDO":0,can?TN[stake+1]:0,1);
      if(r==0) a=act('C',sel); else if(r==1) a=act('M',0); else if(r==3) a=act('T',0);
      else { int e=raise_menu(0,0); if(!e) continue; a=act('E',e); }
      break;
    }
    if(online) net_send(a);
    return a;
  }
  if(online) return net_get();
  if(!n&&!sang&&stake==1){ float e=probE();
    if((e>.62f&&!(e>.9f&&luck(25)))||luck(9)) return act('E',pts[0]>=goal-3&&e>.5f?3:e>.88f&&luck(50)?2:1); }
  if(owner!=0&&stake<4&&pts[1]+stake<goal){ float p=prob(-1);
    if((p>.72f&&!(!n&&p>.9f&&luck(40)))||(p<.35f&&luck(n?15:6))) return act('T',0); }
  { int i,q=0; float best=-9;
    for(i=0;i<3;i++) if(!ub[i]){ float v=prob(i)-val(bot[i])*.003f; if(v>best){ best=v; q=i; } }
    hold(600); return act('C',q); }
}
static Act resp_envido(int who,int k,int ne,int r,int sum,int prev){
  Act a;
  if(!who){
    int more=k<3,x;
    extra=more&&!r&&ne<2?"ENVIDO":0;
    x=ask("QUIERO","NO QUIERO",more&&!r?"REAL ENVIDO":0,more?"FALTA ENVIDO":0,0);
    extra=0;
    a=x==0?act('Q',0):x==1?act('N',0):act('E',x==4?1:x);
    if(online) net_send(a);
    return a;
  }
  if(online) return net_get();
  { float p=probE(); hold(1400);
    if(k<3&&p>.85f&&luck(60)) return act('E',r||(p>.93f&&luck(50))?3:2);
    return act(p>(k==3?.7f:sum>2?.6f:.45f)||luck(6)||pts[0]+prev>=goal?'Q':'N',0); }
}
static Act resp_truco(int who,int lv,int env){
  Act a;
  if(!who){
    for(;;){
      int r=ask("QUIERO","NO QUIERO",env?"ENVIDO PRIMERO":0,lv<4?TN[lv+1]:0,0);
      if(r==2){ int e=raise_menu(0,0); if(!e) continue; a=act('E',e); }
      else a=act(r==0?'Q':r==1?'N':'U',0);
      break;
    }
    if(online) net_send(a);
    return a;
  }
  if(online) return net_get();
  hold(1400);
  if(env&&envido(bot)>=27) return act('E',1);
  { float p=prob(-1);
    if(lv<4&&((p>.78f&&luck(75))||(p<.2f&&luck(7)))) return act('U',0);
    return act(pts[0]+stake>=goal||p>.34f+rand()%12/100.f||luck(5)?'Q':'N',0); }
}
static void duel(int who,int k){
  static const char *N[4]={"","ENVIDO","REAL ENVIDO","FALTA ENVIDO"};
  int sum=0,ne=0,r=0;
  sang=1;
  for(;;){
    int prev=sum?sum:1,o=!who; Act a;
    if(k<1||k>3) k=1;
    if(k==1){ sum+=2; ne++; }
    if(k==2){ sum+=3; r=1; }
    call(who,N[k]);
    a=resp_envido(o,k,ne,r,sum,prev);
    shout[0]=0;
    if(a.c=='N'){ pts[who]+=prev; sing(o,"NO QUIERO"); return; }
    if(a.c!='E'){ sing(o,"QUIERO"); break; }
    k=a.v; who=o;
  }
  { int a=envido(me),b=envido(bot),g=a>b||(a==b&&mano_g==0)?0:1;
    int first=mano_g?b:a,second=mano_g?a:b; char t[32];
    int resto=goal==30&&pts[0]<15&&pts[1]<15?goal-pts[g]:goal-(pts[0]>pts[1]?pts[0]:pts[1]);
    known=!mano_g||a>b?a:-1;
    snprintf(t,32,"TENGO %d",first); sing(mano_g,t);
    snprintf(t,32,second>first?"%d SON MEJORES":"SON BUENAS",second); sing(!mano_g,t);
    pts[g]+=k==3?resto:sum;
    snprintf(msg,64,g?"ENVIDO DEL RIVAL":"ENVIDO TUYO"); }
}
/* devuelve 0 si la mano termina */
static int truco(int who,int first){
  for(;;){
    int lv=stake+1,env=first&&!sang&&stake==1,o=!who; Act a;
    call(who,TN[lv]);
    a=resp_truco(o,lv,env&&none(o?ub:um));
    shout[0]=0;
    if(a.c=='E'){ sing(o,"ENVIDO ESTA PRIMERO"); duel(o,a.v); if(over()) return 0; continue; }
    if(a.c=='N'){ sing(o,"NO QUIERO"); pts[who]+=stake; return 0; }
    if(a.c=='U'&&lv<4){ stake=lv; who=o; continue; }
    stake=lv; owner=o; sing(o,"QUIERO"); return 1;
  }
}
/* barajado propio: igual en PS3 y en el celu */
static u32 mix;
static u32 mezcla(void){ mix^=mix<<13; mix^=mix>>17; mix^=mix<<5; return mix; }
static void hand(int mano){
  Card d[40],t; int i,j,k=0,n,*w=tw,guest=online&&!host; turn=mano; known=-1; tw[0]=tw[1]=tw[2]=0;
  for(i=0;i<4;i++) for(j=1;j<=12;j++) if(j!=8&&j!=9){ d[k].n=j; d[k++].s=i; }
  for(i=39;i;i--){ j=(online?mezcla():(u32)rand())%(i+1); t=d[i]; d[i]=d[j]; d[j]=t; }
  for(i=0;i<3;i++){ me[i]=d[i+(guest?3:0)]; bot[i]=d[i+(guest?0:3)]; um[i]=ub[i]=0; }
  stake=1; owner=-1; sel=0; nm=nb=dm=bh=sang=0; mano_g=mano;
  snprintf(msg,64,mano?"EL RIVAL ES MANO":"SOS MANO");
  play(2,S_REPARTIR);
  for(i=0;i<6;i++){
    if(!((i+mano)&1)){ fly(40,456,164,34,50,204+dm*80,244,72,111,180); dm++; }
    else { fly(40,456,164,34,50,316+bh*14,18,30,46,180); bh++; }
  }
  for(n=0;n<3;n++){
    int p=-1,q=-1;
    for(j=0;j<2;j++,turn^=1){
      int who=turn,c;
      for(;;){
        Act a;
        if(over()) return;
        a=turno(who,n);
        if(a.c=='M'){ pts[!who]+=stake; sing(who,"ME VOY AL MAZO"); return; }
        if(a.c=='E'&&!sang){ duel(who,a.v); continue; }
        if(a.c=='T'&&stake<4){ if(!truco(who,!n)) return; continue; }
        c=a.v;
        if(a.c=='C'&&c>=0&&c<3&&!(who?ub[c]:um[c])) break;
        if(online) longjmp(home,2);
      }
      if(!who){ p=c; um[p]=1;
        fly(idx(me[p]),204+p*80,234,72,111,208+n*95,122,54,84,300);
        tm[nm++]=me[p]; }
      else { q=c; ub[q]=1; bh--;
        fly(idx(bot[q]),316+bh*14,18,30,46,180+n*95,78,54,84,350);
        tb[nb++]=bot[q]; }
    }
    i=val(me[p]); j=val(bot[q]); w[n]=i>j?0:j>i?1:2;
    say(w[n]==0?"GANASTE LA BAZA":w[n]==1?"BAZA DEL RIVAL":"PARDA");
    turn=w[n]==2?mano:w[n];
    { int g=decide(w,n,mano);
      if(g>=0){ pts[g]+=stake; over(); say(g?"MANO DEL RIVAL":"GANASTE LA MANO"); return; } }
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
#define SAVE "/dev_hdd0/game/TRUC00001/USRDIR/truco.sav"
static void load(void){
  int v[3]; FILE *f=fopen(SAVE,"rb"); if(!f) return;
  if(fread(v,4,3,f)==3&&v[2]>=0&&v[2]<3){ coins=v[0]; owned=v[1]|1; mazo=owned>>v[2]&1?v[2]:0; }
  fclose(f);
}
static void save(void){
  int v[3]={coins,owned,mazo}; FILE *f=fopen(SAVE,"wb"); if(f){ fwrite(v,4,3,f); fclose(f); }
}
static void tienda(void){
  static const char *N[3]={"MAZO ARGENTO","ARGENTO MEMES","CAMPEON DEL MUNDO"}; static const int P[3]={0,200,400};
  int c=mazo,i,k; char t[32]; const char *info="";
  for(;;){
    rect(0,0,640,360,0x2a1608); text(12,10,4,0xf6e7c1,"TIENDA");
    snprintf(t,32,"MONEDAS %d",coins); text(470,14,3,0xffdd66,t);
    for(i=0;i<3;i++){ int x=30+i*205;
      if(i==c) rect(x-8,62,188,190,0x8a5a20);
      blit(cartas(i),120,184,x,80,56,86); blit(cartas(i)+29*120*184,120,184,x+58,80,56,86); blit(cartas(i)+18*120*184,120,184,x+116,80,56,86);
      text(x+86-(int)strlen(N[i])*4,184,2,0xffffff,N[i]);
      if(owned>>i&1) snprintf(t,32,mazo==i?"EN USO":"TUYO"); else snprintf(t,32,"%d MONEDAS",P[i]);
      text(x+86-(int)strlen(t)*4,215,2,0xffdd66,t); }
    text(320-(int)strlen(info)*6,275,3,0xff8866,info);
    button(330,320,144,0,owned>>c&1?"USAR":"COMPRAR"); button(490,320,144,1,"VOLVER");
    frame(); k=readpad();
    if(k&LE){ c=(c+2)%3; info=""; }
    if(k&RI){ c=(c+1)%3; info=""; }
    if(k&O) return;
    if(k&X){
      if(!(owned>>c&1)){ if(coins<P[c]){ info="NO TE ALCANZA"; continue; } coins-=P[c]; owned|=1<<c; play(2,S_PUNTO); }
      mazo=c; save(); }
  }
}
static void partida(int *mano){
  pts[0]=pts[1]=0;
  while(pts[0]<goal&&pts[1]<goal){ hand(*mano); *mano^=1; }
}
static int elegir_club(void){
  int c=0,i,k;
  for(;;){
    rect(0,0,640,360,0x2a1608); text(12,8,3,0xf6e7c1,"ELEGI TU CLUB"); text(330,8,3,0xffee88,CL[c]);
    for(i=0;i<30;i++){ int x=2+i%6*106,y=30+i/6*59;
      if(i==c) rect(x,y,104,57,0x8a5a20);
      crest(x+32,y+2,40,i); text(x+52-(int)strlen(CL[i])*2,y+46,1,0xffffff,CL[i]); }
    button(330,330,144,0,"ELEGIR"); button(490,330,144,1,"VOLVER"); frame(); k=readpad();
    if(k&LE) c=(c+29)%30; if(k&RI) c=(c+1)%30; if(k&UP) c=(c+24)%30; if(k&DN) c=(c+6)%30;
    if(k&X) return c; if(k&O) return -1;
  }
}
/* pantalla de cruces: 1 = seguir, 0 = salir */
static int cruce(const char *title,int a,int b,const int *v,int n){
  int i,k;
  for(;;){
    blit(menu_bin,1280,720,0,0,640,360); rect(16,30,608,270,0x2a1608);
    text(320-(int)strlen(title)*8,45,4,0xffee88,title);
    crest(b<0?272:130,85,96,a); text((b<0?320:178)-(int)strlen(CL[a])*4,190,2,0xffffff,CL[a]);
    if(b>=0){ text(300,120,6,0xf6e7c1,"VS"); crest(414,85,96,b); text(462-(int)strlen(CL[b])*4,190,2,0xffffff,CL[b]); }
    for(i=0;i<n;i++) crest(320-n*19+i*38+(i/2*2-n/2+1),250,32,v[i]);
    button(330,320,144,0,"SEGUIR"); button(490,320,144,1,"SALIR"); frame(); k=readpad();
    if(k&X) return 1; if(k&O) return 0;
  }
}
static void copa(int *mano){
  static const char *F[4]={"OCTAVOS DE FINAL","CUARTOS DE FINAL","SEMIFINAL","FINAL"};
  int all[30],v[16],n=16,i,j,t,fase;
  if((club=elegir_club())<0) return;
  for(i=0;i<30;i++) all[i]=i;
  all[club]=all[0]; all[0]=club;
  for(i=29;i>1;i--){ j=1+rand()%i; t=all[i]; all[i]=all[j]; all[j]=t; }
  for(i=0;i<16;i++) v[i]=all[i];
  for(i=15;i;i--){ j=rand()%(i+1); t=v[i]; v[i]=v[j]; v[j]=t; }
  for(fase=0;n>1;fase++){
    for(i=0;v[i]!=club;i++);
    rival=v[i^1];
    if(!cruce(F[fase],club,rival,v,n)) break;
    partida(mano);
    if(pts[0]<goal){ cruce("QUEDASTE ELIMINADO",club,-1,v,0); break; }
    for(i=j=0;i<n;i+=2) v[j++]=v[i]==club||v[i+1]==club?club:v[i+rand()%2];
    n=j;
  }
  if(n==1){ coins+=100; save(); cruce("CAMPEON GANASTE 100 MONEDAS",club,-1,v,0); }
  club=rival=-1;
}
/* ---- prueba de conexion online (MQTT en broker.emqx.io) ---- */
static char reg[8][48]; static int nreg;
static void verlog(int fin){
  int i; rect(0,0,640,360,0x2a1608); text(30,20,4,0xf6e7c1,"PRUEBA ONLINE");
  for(i=0;i<nreg;i++) text(30,70+i*30,2,0xffffff,reg[i]);
  if(fin) button(490,320,144,1,"VOLVER");
  frame();
}
static void paso(const char *t){
  if(nreg<8) snprintf(reg[nreg++],48,"%s",t);
  verlog(0);
  /* silencio mientras la red bloquea */
  if(aok) memset((void*)((u64)acfg.audioDataStart),0,16*AUDIO_BLOCK_SAMPLES*2*sizeof(float));
}
static int readn(int fd,unsigned char *b,int n){
  int got=0,r; while(got<n){ r=recv(fd,b+got,n-got,0); if(r<=0) return 0; got+=r; } return 1;
}
static int dial(u32 ip,int port){
  struct sockaddr_in a; struct timeval tv={8,0}; int fd=socket(AF_INET,SOCK_STREAM,0);
  if(fd<0) return -1;
  setsockopt(fd,SOL_SOCKET,SO_RCVTIMEO,&tv,sizeof tv);
  memset(&a,0,sizeof a); a.sin_family=AF_INET;
  a.sin_port=port; a.sin_addr.s_addr=ip; /* la PS3 es big endian: ya es orden de red */
  if(connect(fd,(struct sockaddr*)&a,sizeof a)){ close(fd); return -1; }
  return fd;
}
/* pregunta la IP del servidor al DNS 8.8.8.8 por TCP */
static u32 resolver(void){
  static const unsigned char q[34]={0,32,0x12,0x34,1,0,0,1,0,0,0,0,0,0,
    6,'b','r','o','k','e','r',4,'e','m','q','x',2,'i','o',0,0,1,0,1};
  unsigned char r[600]; int fd=dial(0x08080808,53),n,p=34,an; u32 ip=0;
  if(fd<0) return 0;
  if(send(fd,q,34,0)==34&&readn(fd,r,2)){
    n=(r[0]<<8|r[1])+2;
    if(n>14&&n<=600&&readn(fd,r+2,n-2))
      for(an=r[8]<<8|r[9];an>0&&!ip;an--){
        int type,len;
        if(p<n&&(r[p]&0xC0)==0xC0) p+=2; else { while(p<n&&r[p]) p+=r[p]+1; p++; }
        if(p+10>n) break;
        type=r[p]<<8|r[p+1]; len=r[p+8]<<8|r[p+9]; p+=10;
        if(type==1&&len==4&&p+4<=n) ip=(u32)r[p]<<24|r[p+1]<<16|r[p+2]<<8|r[p+3];
        p+=len; }
  }
  close(fd); return ip;
}
static int conectar(void){
  static int red; unsigned char b[64]; int fd; u32 ip; char m[48];
  nreg=0;
  if(!red){ sysModuleLoad(SYSMODULE_NET); paso("CONECTANDO AL SERVIDOR"); if(netInitialize()<0) return -1; red=1; }
  else paso("CONECTANDO AL SERVIDOR");
  if(!(ip=resolver())||(fd=dial(ip,1883))<0) return -1;
  snprintf(m,48,"ps3truco%s",myid);
  memcpy(b,"\x10\x1c\0\4MQTT\4\2\0\x3c\0\x10",14); memcpy(b+14,m,16);
  if(send(fd,b,30,0)!=30||!readn(fd,b,4)||b[0]!=0x20||b[3]){ close(fd); return -1; }
  return fd;
}
static int migoal;
static void cortar(void){
  if(nfd>=0){ close(nfd); nfd=-1; }
  online=paired=0; if(migoal){ goal=migoal; migoal=0; }
}
static void jugar_online(void){
  u64 sec,ns,t0; int mano,mano_n=0; char t[48];
  sysGetCurrentTime(&sec,&ns); srand(sec^ns); seed=rand();
  snprintf(myid,9,"%08x",(unsigned)(ns^(sec<<12)^rand()));
  if((nfd=conectar())<0){ paso("NO SE PUDO CONECTAR"); do verlog(1); while(!(readpad()&O)); return; }
  paired=caida=qh=qt=rxlen=0; last_tx=0; migoal=goal;
  snprintf(t,48,"trucocriollo/v2/p/%s",myid); subscribe(t); subscribe(LOBBY);
  t0=now();
  while(!paired){
    rect(0,0,640,360,0x2a1608); text(132,100,6,0xf6e7c1,"BUSCANDO RIVAL");
    snprintf(t,48,"%d SEGUNDOS",(int)((now()-t0)/1000)); text(250,180,3,0xffdd66,t);
    button(245,280,150,1,"CANCELAR"); frame();
    if(readpad()&O){ cortar(); return; }
  }
  online=1; pts[0]=pts[1]=0; mano=host?0:1;
  snprintf(msg,64,"RIVAL ENCONTRADO"); hold(1500);
  while(pts[0]<goal&&pts[1]<goal){ mix=(seed+mano_n++)*2654435761u+1; if(!mix) mix=1; hand(mano); mano^=1; }
  snprintf(msg,64,pts[0]>=goal?"GANASTE":"GANO EL RIVAL");
  close(nfd); nfd=-1; paired=0;
  ask("VOLVER AL MENU",0,0,0,0);
  cortar();
}
int main(void){
  static const char *info="";
  int mano=0,opt=0,k; u64 sec,ns;
  video_init(); ioPadInit(7); load(); audio_init(); sysUtilRegisterCallback(0,sysevent,NULL);
  switch(setjmp(home)){
    case 0: break;
    case 1: if(nfd>=0&&paired) publish_to(peer,"X"); cortar(); info=""; shout[0]=0; extra=0; club=rival=-1; break;
    default: cortar(); info="SE CORTO LA PARTIDA"; shout[0]=0; extra=0; club=rival=-1;
  }
  for(;;){
    int y=126+opt*29; if(opt==6) y=300;
    blit(menu_bin,1280,720,0,0,640,360);
    { char t[24]; snprintf(t,24,"MONEDAS %d",coins); text(320-(int)strlen(t)*4,100,2,0xffdd66,t); }
    button(10,328,144,2,music?"MUSICA SI":"MUSICA NO");
    button(490,298,144,3,"ONLINE");
    button(245,300,150,-1,"SALIR");
    rect(242,y-3,156,2,0xffee00); rect(242,y+22,156,2,0xffee00);
    rect(242,y-3,2,27,0xffee00); rect(396,y-3,2,27,0xffee00);
    text(410,y+7,2,0xffee00,info);
    button(490,328,144,0,"ELEGIR"); frame(); k=readpad();
    if(k&SQ) music^=1;
    if(k&TR){ jugar_online(); continue; }
    if(k&UP){ opt=(opt+6)%7; info=""; }
    if(k&DN){ opt=(opt+1)%7; info=""; }
    if(opt==3 && (k&(X|LE|RI))){ goal=goal==30?15:30; info=goal==30?"A 30 PUNTOS":"A 15 PUNTOS"; continue; }
    if(!(k&X)) continue;
    if(opt==0){
      sysGetCurrentTime(&sec,&ns); srand(sec^ns); partida(&mano);
      snprintf(msg,64,pts[0]>=goal?"GANASTE":"GANO EL RIVAL"); ask("VOLVER AL MENU",0,0,0,0);
    } else if(opt==1){ u64 a,c; sysGetCurrentTime(&a,&c); srand(a^c); copa(&mano); }
    else if(opt==4) info="START PAUSA";
    else if(opt==5) valores();
    else if(opt==6) exit(0);
    else tienda();
  }
}
