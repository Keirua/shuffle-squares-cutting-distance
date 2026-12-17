/* hill climb: binary words, minimise number of <=2-cut rearrangements that are shuffle squares */
#define main ignored
#include "ev.c"
#undef main
static int SS(const char*w,int n){return ss(w,n);}
static long f2(const char*w,int n,long cap){long f=0;if(SS(w,n))return cap;
 {int p[2]={1,0};for(int i=1;i<n;i++){int c[3]={0,i,n};if(cat(w,n,c,2,p)&&(f+=20)>=cap)return cap;}}
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){int c[4]={0,i,j,n};for(int t=0;t<3;t++)if(cat(w,n,c,3,P3[t])&&++f>=cap)return cap;}return f;}
int main(int c,char**v){double T=atof(v[1]);srand(atoi(v[2]));time_t t0=time(0);
 for(int n=24;time(0)-t0<T;n=n>=44?24:n+4){time_t t1=time(0);long best=1e9,ev=0;char B[64];
  while(time(0)-t1<T/6&&time(0)-t0<T){char w[64],x[64];int k=0,b=0;while(k<n){int r=1+rand()%7;while(r--&&k<n)w[k++]=b;b^=1;}
   int o=0;for(int i=0;i<n;i++)o^=w[i];if(o)continue;long f=f2(w,n,1000000);int st=0;
   while(st<200&&time(0)-t1<T/6){memcpy(x,w,n);int i=rand()%n,j=rand()%n;if(i==j)continue;
    if(rand()&1){char t=x[i];if(i<j)memmove(x+i,x+i+1,j-i);else memmove(x+j+1,x+j,i-j);x[j]=t;}else{x[i]^=1;x[j]^=1;}
    if(!memcmp(x,w,n))continue;long g=f2(x,n,f+1);ev++;st=g<f?0:st+1;if(g<=f){f=g;memcpy(w,x,n);}if(f<best){best=f;memcpy(B,w,n);}if(!f)break;}
   if(!best)break;}
  printf("n=%d evals=%ld min 2-cut solutions=%ld ",n,ev,best);for(int i=0;i<n;i++)putchar('0'+B[i]);puts(best?"":"  <== NEEDS 3 CUTS");fflush(stdout);}}
