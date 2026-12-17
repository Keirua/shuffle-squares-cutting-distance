#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 U;
/* is w[0..n) a shuffle square? DFS w/ pending queue (2 bits/letter), failed-state dedupe per level */
static int ss(const char*w,int n){ static __thread uint64_t cur[1<<16],nx[1<<16];static __thread int cl[1<<16],nl[1<<16];
 int c=1;cur[0]=0;cl[0]=0;
 for(int i=0;i<n;i++){int k=0,rem=n-i-1;
  static __thread uint64_t ht[1<<17];static __thread int hv[1<<17];static __thread int stamp=0;stamp++;
  for(int j=0;j<c;j++){uint64_t q=cur[j];int L=cl[j];
   for(int o=0;o<2;o++){uint64_t r;int M;
    if(o==0){if(!L||(q&3)!=(uint64_t)w[i])continue;r=q>>2;M=L-1;}
    else{if(L+1>rem)continue;r=q|((uint64_t)w[i]<<(2*L));M=L+1;}
    if(M==0&&rem==0)return 1;
    uint64_t key=r|((uint64_t)1<<(2*M));uint32_t h=(key*0x9E3779B97F4A7C15ull)>>47;
    while(hv[h]==stamp&&ht[h]!=key)h=(h+1)&((1<<17)-1);
    if(hv[h]==stamp)continue;hv[h]=stamp;ht[h]=key;
    if(k>=(1<<16)){fprintf(stderr,"ovf\n");exit(1);}
    nx[k]=r;nl[k++]=M;}}
  if(!k)return 0;memcpy(cur,nx,k*8);memcpy(cl,nl,k*sizeof(int));c=k;}
 return 0;}
static int P3[][3]={{0,2,1},{1,0,2},{2,1,0}};
static int P4[24][4],np4;
static int P5[120][5],np5;
static void gen(int k,int*a,int used,int d){if(d==k){for(int i=1;i<k;i++)if(a[i]==a[i-1]+1)return;if(k==4)memcpy(P4[np4++],a,16);else memcpy(P5[np5++],a,20);return;}
 for(int i=0;i<k;i++)if(!(used>>i&1)){a[d]=i;gen(k,a,used|1<<i,d+1);}}
static int cat(const char*w,int n,int*cut,int k,int*p){char b[64];int l=0;for(int i=0;i<k;i++){int s=cut[p[i]],e=cut[p[i]+1];memcpy(b+l,w+s,e-s);l+=e-s;}return ss(b,n);}
/* min cuts needed, cap = maxc+1 */
int dist(const char*w,int n,int maxc){if(ss(w,n))return 0;
 {int p[2]={1,0};for(int i=1;i<n;i++){int c[3]={0,i,n};if(cat(w,n,c,2,p))return 1;}}
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){int c[4]={0,i,j,n};for(int t=0;t<3;t++)if(cat(w,n,c,3,P3[t]))return 2;}
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int c[5]={0,i,j,k,n};for(int t=0;t<np4;t++)if(cat(w,n,c,4,P4[t]))return 3;}
 if(maxc<4)return 4;
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){int c[6]={0,i,j,k,l,n};for(int t=0;t<np5;t++)if(cat(w,n,c,5,P5[t]))return 4;}
 return 5;}
int K;long cnt[6];
static void ex(char*w,int i,int n,int par,int mx){if(__builtin_popcount(par)>n-i)return;if(i==n){if(mx<K)return;int d=dist(w,n,K);cnt[d]++;if(d>K){printf("COUNTEREXAMPLE ");for(int j=0;j<n;j++)putchar('0'+w[j]);puts("");fflush(stdout);}return;}
 for(int c=0;c<=mx&&c<K;c++){w[i]=c;ex(w,i+1,n,par^(1<<c),c==mx?mx+1:mx);}}
#include <math.h>
/* fitness: number of K-cut rearrangements giving a shuffle square (K=3 or 4), includes degenerate cuts via fewer-cut tests */
static long fit(const char*w,int n,long cap){long f=0;if(ss(w,n))return cap;
 {int p[2]={1,0};for(int i=1;i<n;i++){int c[3]={0,i,n};if(cat(w,n,c,2,p))f+=50;if(f>=cap)return cap;}}
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){int c[4]={0,i,j,n};for(int t=0;t<3;t++)if(cat(w,n,c,3,P3[t])){f+=10;if(f>=cap)return cap;}}
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int c[5]={0,i,j,k,n};for(int t=0;t<np4;t++)if(cat(w,n,c,4,P4[t])){f+=(K==3)?1:5;if(f>=cap)return cap;}}
 if(K==3)return f;
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){int c[6]={0,i,j,k,l,n};for(int t=0;t<np5;t++)if(cat(w,n,c,5,P5[t])){f++;if(f>=cap)return cap;}}
 return f;}
#include <time.h>
int main(int c,char**v){int a[5];gen(4,a,0,0);gen(5,a,0,0);K=atoi(v[1]);int n=atoi(v[2]);double T=atof(v[3]);srand(atoi(v[4]));
 time_t t0=time(0);long best=1e9;char B[64];long ev=0;
 while(time(0)-t0<T){char w[64],x[64];{const char*s=v[5+rand()%(c-5)];int L=strlen(s);for(int i=0;i<L;i++)w[i]=s[i]-'0';
 while(L>n){int i=rand()%L,j=rand()%L;if(i>=j||w[i]!=w[j])continue;memmove(w+j,w+j+1,L-j-1);L--;memmove(w+i,w+i+1,L-i-1);L--;}
 while(L<n){int q=rand()%K;for(int z=0;z<2;z++){int p=rand()%(L+1);memmove(w+p+1,w+p,L-p);w[p]=q;L++;}}}
  long f=fit(w,n,1000000);int stale=0;
  while(stale<(K==3?600:40)&&time(0)-t0<T){memcpy(x,w,n);int m=rand()%3;
   if(m==0){int i=rand()%n,j=rand()%n;char t=x[i];x[i]=x[j];x[j]=t;}
   else if(m==1){int i=rand()%n,j=rand()%n;char t=x[i];if(i<j)memmove(x+i,x+i+1,j-i);else memmove(x+j+1,x+j,i-j);x[j]=t;}
   else{int i=rand()%n,j=rand()%n,q=rand()%K;if(x[i]!=x[j]||i==j)continue;x[i]=x[j]=q;}
   if(!memcmp(x,w,n))continue;
   long g=fit(x,n,f+1);ev++;if(g<f)stale=0;else stale++;if(g<=f){f=g;memcpy(w,x,n);}
   if(f<best){best=f;memcpy(B,w,n);}if(f==0)goto out;}}
out:printf("k=%d n=%d evals=%ld best=%ld word=",K,n,ev,best);for(int i=0;i<n;i++)putchar('0'+B[i]);puts(best==0?"  <== COUNTEREXAMPLE":"");}
