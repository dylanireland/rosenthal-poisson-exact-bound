// The same inequality, case lambda >= 32.   tangent_large tail : the conditions a_p' > 0 and W_p > 0 on slices of [4,5] for a
// list of starting points L. The line L=32 has to be OK; smaller L fail, which only says that the bound is too weak there.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
struct I{double lo,hi;};
static double dn(double x){return nextafter(x,-INFINITY);} static double up(double x){return nextafter(x,INFINITY);}
static I mk(double a){return {a,a};}
static I operator+(I a,I b){return {dn(a.lo+b.lo),up(a.hi+b.hi)};}
static I operator-(I a,I b){return {dn(a.lo-b.hi),up(a.hi-b.lo)};}
static I operator*(I a,I b){double x[4]={a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
  return {dn(*std::min_element(x,x+4)),up(*std::max_element(x,x+4))};}
static I operator/(I a,I b){ if(b.lo<=0){fprintf(stderr,"div\n");exit(2);} double x[4]={a.lo/b.lo,a.lo/b.hi,a.hi/b.lo,a.hi/b.hi};
  return {dn(*std::min_element(x,x+4)),up(*std::max_element(x,x+4))};}
static double wd(double x){return x-fabs(x)*4e-16-1e-300;} static double wu(double x){return x+fabs(x)*4e-16+1e-300;}
static I iexp(I a){return {std::max(0.0,wd(exp(a.lo))),wu(exp(a.hi))};}
static I ilog(I a){ if(a.lo<=0){fprintf(stderr,"log\n");exit(2);} return {wd(log(a.lo)),wu(log(a.hi))};}
static I ipow(I b,I e){ // b >= 0, e > 0
  if(b.hi<=0) return mk(0); if(b.lo<=0){ I t=iexp(e*ilog(mk(b.hi))); return {0,t.hi}; } return iexp(e*ilog(b)); }
static I hull(I a,I b){return {std::min(a.lo,b.lo),std::max(a.hi,b.hi)};}
// h(u,q) = u^q ln u at a point u >= 0, q interval > 0
static I hpt(double u,I q){ if(u<=0) return mk(0); I lu=ilog(mk(u)); return iexp(q*lu)*lu; }
// range of u^q ln u for u in [u.lo,u.hi], u.lo >= 0, q in [q.lo,q.hi], q.lo > 0
static I ulog(I u,I q){
  if(u.lo>=1) return {hpt(u.lo,mk(q.lo)).lo,hpt(u.hi,mk(q.hi)).hi};
  if(u.hi<=1){ // increasing in q; for fixed q decreasing then increasing in u, minimum -1/(e q) at exp(-1/q)
    I us=iexp(mk(-1)/mk(q.lo)); double lo;
    if(u.lo<=us.hi && u.hi>=us.lo) lo=(mk(-1)/(iexp(mk(1))*mk(q.lo))).lo;
    else lo=std::min(hpt(u.lo,mk(q.lo)).lo,hpt(u.hi,mk(q.lo)).lo);
    double hi=std::max(hpt(u.lo,mk(q.hi)).hi,hpt(u.hi,mk(q.hi)).hi);
    return {lo,hi}; }
  return hull(ulog({u.lo,1},q),ulog({1,u.hi},q));
}
struct C{I Phi,dPhi,L,dL;};
static C cpt(double p){ // at l = 1, point p
  I P=mk(p), e1=iexp(mk(-1)); C c; c.Phi=e1; c.dPhi=e1*(P-mk(1))+e1; c.L=mk(0); c.dL=e1;
  I pm=e1; // e^-1/k!
  for(int k=2;k<=60;k++){ pm=pm/mk(k); double x=k-1;
    I fx=ipow(mk(x),P), fx1=ipow(mk(x+1),P), fp=P*ipow(mk(x),P-mk(1));
    I lx=(x>1)?ilog(mk(x)):mk(0);
    I gx=fx*lx, gx1=fx1*ilog(mk(x+1)), gp=ipow(mk(x),P-mk(1))*(P*lx+mk(1));
    c.Phi=c.Phi+pm*fx; c.dPhi=c.dPhi+pm*(fx1-fx-fp); c.L=c.L+pm*gx; c.dL=c.dL+pm*(gx1-gx-gp); }
  I t={0,1e-30}; c.Phi=c.Phi+t; c.dPhi=c.dPhi+t; c.L=c.L+t; c.dL=c.dL+t; return c; }
struct K{I a,b,ad,bd;};
static K kbox(double p1,double p2){ C c1=cpt(p1), c2=cpt(p2); // all four are nondecreasing in p
  I Phi={c1.Phi.lo,c2.Phi.hi}, dPhi={c1.dPhi.lo,c2.dPhi.hi}, L={c1.L.lo,c2.L.hi}, dL={c1.dL.lo,c2.dL.hi};
  I pm2=I{p1,p2}-mk(2); K k; k.b=mk(2)*(dPhi-Phi)/pm2; k.a=Phi-k.b;
  k.bd=mk(2)*(dL-L)/pm2-mk(2)*(dPhi-Phi)/(pm2*pm2); k.ad=L-k.bd; return k; }
static double lowE(double p1,double p2,double l1,double l2){
  K k=kbox(p1,p2); I p={p1,p2}, l={l1,l2}, q=p/mk(2)-mk(1);
  I t2=ipow(l,q)*k.bd+(k.b/mk(2))*ulog(l,q);
  I S=ulog(l,p-mk(1)); I lk=mk(1), fact=mk(1);
  for(int kk=1;kk<=30;kk++){ fact=fact*mk(kk); if(kk>1) lk=lk*l; S=S+(lk/fact)*ulog(mk(kk)-l,p); }
  S=S+I{0,1e-20};
  I r=k.ad+t2-iexp(mk(0)-l)*S; return r.lo; }
int main(int argc,char**argv){
  if(argc>1 && argv[1][0]=='t'){
    K k4=kbox(4,4); printf("p=4: a in [%.9f,%.9f] b in [%.9f,%.9f] a' in [%.9f,%.9f] b' in [%.9f,%.9f]\n",k4.a.lo,k4.a.hi,k4.b.lo,k4.b.hi,k4.ad.lo,k4.ad.hi,k4.bd.lo,k4.bd.hi);
    int N=8192; double Ls[]={20,24,28,32,36,40,50,64,100,200};
    for(double L:Ls){ bool ok=true; double worst=1e9; I ln5=ilog(mk(5)), lL=ilog(mk(L));
      I c1=mk(1)/mk(3*L), c2=mk(5)/mk(3*L)+mk(1)/(mk(15)*mk(L)*mk(L));
      for(int i=0;i<N&&ok;i++){ double p1=4+(double)i/N,p2=4+(double)(i+1)/N; K k=kbox(p1,p2);
        I t=(I{p1,p2}-mk(4))/mk(2); I Kinf=mk(3)*iexp(t*ln5); I c=c1+mk(t.hi)*(c2-c1);
        I W=k.bd-(Kinf*(mk(1)+c)/mk(2))*(ln5+c2)-(Kinf/mk(2))*c*lL;
        if(!(W.lo>0)||!(k.ad.lo>0)) ok=false; worst=std::min(worst,W.lo); }
      printf("L=%g %s worst W lower bound %.6f\n",L,ok?"OK":"FAIL",worst); }
    return 0; }
  double pa=atof(argv[2]),pb=atof(argv[3]),l0=atof(argv[4]);
  struct B{double p1,p2,l1,l2;}; std::vector<B> st; st.push_back({pa,pb,0,l0}); long n=0; double mn=1e9;
  while(!st.empty()){ B b=st.back(); st.pop_back(); n++; double v=lowE(b.p1,b.p2,b.l1,b.l2);
    if(v>0){ mn=std::min(mn,v); continue; }
    double wp=b.p2-b.p1,wl=b.l2-b.l1;
    if(wp<1e-7&&wl<1e-7){ printf("FAIL at p=%.9f l=%.9f low=%g\n",b.p1,b.l1,v); return 1; }
    if(n>40000000){ printf("FAIL too many boxes\n"); return 1; }
    if(wp>wl){ double m=(b.p1+b.p2)/2; st.push_back({b.p1,m,b.l1,b.l2}); st.push_back({m,b.p2,b.l1,b.l2}); }
    else{ double m=(b.l1+b.l2)/2; st.push_back({b.p1,b.p2,b.l1,m}); st.push_back({b.p1,b.p2,m,b.l2}); } }
  printf("OK p in [%g,%g] l in [0,%g] boxes %ld least positive lower bound %g\n",pa,pb,l0,n,mn); return 0; }
