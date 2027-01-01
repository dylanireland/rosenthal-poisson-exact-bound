// Interval arithmetic with outward rounding for the tangent inequality (Proposition on a_p and b_p in the section on random
// vectors), case lambda <= 32. exp and log of the C library are assumed to be within 4e-16 relative error and are widened by that.
//   tangent m pa pb la lb : E(p,l)/l > 0 on the box      tangent e pa pb la lb : second derivative of E in l > 0 on the box
#include <ctime>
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
static I absI(I y){ if(y.lo>=0) return y; if(y.hi<=0) return {-y.hi,-y.lo}; return {0,std::max(-y.lo,y.hi)}; }
static I neg(I a){return {-a.hi,-a.lo};}
static I G0(I y,I p){ return ulog(absI(y),p); }                       // g = |y|^p ln|y|
static I G1p(I u,I p){ I q=p-mk(1); return p*ulog(u,q)+ipow(u,q); }   // g' for y = u >= 0
static I G1(I y,I p){ if(y.lo>=0) return G1p(y,p); if(y.hi<=0) return neg(G1p(neg(y),p));
  return hull(G1p({0,y.hi},p),neg(G1p({0,-y.lo},p))); }
static I G2(I y,I p){ I u=absI(y), q=p-mk(2); return p*(p-mk(1))*ulog(u,q)+(mk(2)*p-mk(1))*ipow(u,q); }
// lower bound of E(p,l)/l on a box, any l >= 0
static double lowEg(double p1,double p2,double l1,double l2){
  K k=kbox(p1,p2); I p={p1,p2}, l={l1,l2}, q=p/mk(2)-mk(1);
  I t2=ipow(l,q)*k.bd+(k.b/mk(2))*ulog(l,q);
  I S=ulog(l,p-mk(1)); I r=mk(1); int N=4*(int)ceil(l2)+60;
  for(int kk=1;kk<=N;kk++){ if(kk>1) r=r*l/mk(kk); S=S+r*G0(mk(kk)-l,p); }
  double tail=up(2*r.hi*up(l2/(N+1))*pow((double)N+1,6)*1.0001); S=S+I{0,tail};
  I res=k.ad+t2-iexp(mk(0)-l)*S; return res.lo; }
// lower bound of E_ll(p,l) on a box, 0.3 <= l <= 3
static double lowEll(double p1,double p2,double l1,double l2){
  K k=kbox(p1,p2); I p={p1,p2}, l={l1,l2}, s=p/mk(2), q=s-mk(2);
  I lq=iexp(q*ilog(l));
  I A=lq*(k.bd*s*(s-mk(1))+(k.b/mk(2))*(p-mk(1)))+(k.b/mk(2))*s*(s-mk(1))*lq*ilog(l);
  I S=mk(0), r=mk(1);
  for(int kk=0;kk<=70;kk++){ if(kk>0) r=r*l/mk(kk); I y=mk(kk)-l;
    I T=G0(y+mk(2),p)-mk(2)*G0(y+mk(1),p)+G0(y,p)-mk(2)*G1(y+mk(1),p)+mk(2)*G1(y,p)+G2(y,p); S=S+r*T; }
  S=S+I{-1e-20,1e-20};
  I res=A-iexp(mk(0)-l)*S; return res.lo; }
int main(int argc,char**argv){
  int mode=argv[1][0]; double pa=atof(argv[2]),pb=atof(argv[3]),la=atof(argv[4]),lb=atof(argv[5]);
  struct B{double p1,p2,l1,l2;}; std::vector<B> st; long n=0; double mn=1e9;
  int np=std::max(1,(int)((pb-pa)*64)), nl=std::max(1,(int)((lb-la)*4));
  for(int i=0;i<np;i++)for(int j=0;j<nl;j++) st.push_back({pa+(pb-pa)*i/np,(i+1==np)?pb:pa+(pb-pa)*(i+1)/np,la+(lb-la)*j/nl,(j+1==nl)?lb:la+(lb-la)*(j+1)/nl});
  while(!st.empty()){ B b=st.back(); st.pop_back(); n++; if((n&1023)==0 && clock()/CLOCKS_PER_SEC>140){ printf("TIME %c p near %.6f l near %.6f width %g %g boxes %ld left %zu\n",mode,b.p1,b.l1,b.p2-b.p1,b.l2-b.l1,n,st.size()); return 1; }
    double v=(mode=='e')?lowEll(b.p1,b.p2,b.l1,b.l2):lowEg(b.p1,b.p2,b.l1,b.l2);
    if(v>0){ mn=std::min(mn,v); continue; }
    double wp=b.p2-b.p1,wl=b.l2-b.l1;
    if(wp<2e-7&&wl<2e-7){ printf("FAIL %c at p=%.9f l=%.9f low=%g boxes %ld\n",mode,b.p1,b.l1,v,n); return 1; }
    if(wp>wl){ double m=(b.p1+b.p2)/2; st.push_back({b.p1,m,b.l1,b.l2}); st.push_back({m,b.p2,b.l1,b.l2}); }
    else{ double m=(b.l1+b.l2)/2; st.push_back({b.p1,b.p2,b.l1,m}); st.push_back({b.p1,b.p2,m,b.l2}); } }
  printf("OK %c p in [%g,%g] l in [%g,%g] boxes %ld least positive lower bound %g\n",mode,pa,pb,la,lb,n,mn); return 0; }
