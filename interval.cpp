// interval.cpp: the second program for the proposition on two integrals in "The exact Rosenthal-type bound for mean-zero random variables
// and p > 4", Section 6, Step 4. It shares no code with verify.cpp. It proves
//   (P)  int_0^tau l_t(x) t^-5 dt >= 0            for all lam > 0, x > 0, tau > 0
//   (N)  int_0^tau (l_t(x)+n_t(x)) t^-5 dt >= 0   for 0.02 <= lam <= 5, x > 0, tau > 0, and for lam <= 0.02, x <= 0.05, tau > 0
// Every number is an interval with outward rounding; sin, cos and exp are computed here from Taylor sums with remainder.
//
// Compile:  c++ -O2 -std=c++17 -ffp-contract=off -pthread -o interval interval.cpp
// Run:      ./interval         (about one minute of processor time, on 4 threads; -j2 uses 2 threads). The last line is CONFIRMED if everything is proved.
// Finer boxes: ./interval -h0.5 -x0.25 -l0.5 (about 12 minutes of processor time).  Tests at random points: ./interval test  and  ./interval test2 200 12 2026
//
// Notation: z = 1-cos t, w = t-sin t, zp = z' = t sin t - 2z, wp = w' = tz - 2w, q = eta(x) = (x^2-1)/2, U = U_t(x), W = W_t(x),
//   du = U - z - z'q, dw = W - w - w'q, dq = W^2 - w^2 - 2ww'q (in the paper with a hat), A1(y) = (1-cos y)/y^2, A2(y) = (y-sin y)/y^2.
// l_t(x) is a sum of products (function of (lam,t)) * (function of (x,t)). For every cell of the t axis the first factors are bounded over a box
// of lam and the second factors over a box of x. The part t < 0.5 is not negative by the lemma on the signs and Step 1 of the paper.
// Boxes of x: du, dw, dq are bounded on (t cell) x (x box) by the mean value form: value at the centre plus derivative over the whole
//   box times half width; the derivatives come from automatic differentiation in interval arithmetic.
// 0.6 <= x <= 1.8: everything is divided by N = (x^2-1)^2 with formulas that have no singularity at x = 1. With y = t(x-1) and
//   E1 + i E2 = t^2 e^{it} (A1(y) + i A2(y)):   x^2 du/N = (z - ts/2) + (E1 - ts/2)/(x+1)^2,   x^2 dw/N = (w - tz/2) + (E2 - tz/2)/(x+1)^2  (s = sin t),
//   dq/N = w'^2/4 + (dw/N)(W + w + w'q).
// x <= 0.02 and t >= 30: dq <= W^2, because w' <= 2 < w, and int_0^infinity W_t(x)^2 t^-5 dt = K0 does not depend on x; the factor in front of it
//   is at most (e^-u0 + u0)/2 <= (1 + u0^2/2)/2.
// Boxes of lam: after division by lam the functions (1-e^{-lam z})/lam, e^{-lam z} sigma(V0)/lam, e^{-lam z} sin(V0)/(2 V0), e^{-lam z}/lam are nonincreasing in lam,
//   (1-cos V0)/lam <= min(0.725 w, w V0 A1(V0)), u0 k/lam <= min(z/(2w), lam z/2 * sin(V0)/V0). For t > T one has lam > pi/w. If t <= T and t > T both occur, the smaller bound is taken.
// After t = 2000: with |A1 + i A2| <= 1/2 every negative term is at most G t^3, where G is taken at t = 2000, so the rest is at most G/2000 (function tails).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <thread>
#include <mutex>
#include <atomic>
#include <algorithm>
#include <random>
#include <cstring>
#ifndef M_PIl
#define M_PIl 3.14159265358979323846264338327950288L
#endif
using namespace std;
typedef double db;
struct I{db a,b;};
static inline db dn(db x){return x-(fabs(x)*4e-16+1e-300);}
static inline db up(db x){return x+(fabs(x)*4e-16+1e-300);}
static inline I mk(db x){return I{x,x};}
static inline I mk(db a,db b){return I{a,b};}
static inline I operator+(I x,I y){return I{dn(x.a+y.a),up(x.b+y.b)};}
static inline I operator-(I x,I y){return I{dn(x.a-y.b),up(x.b-y.a)};}
static inline I operator-(I x){return I{-x.b,-x.a};}
static inline I operator*(I x,I y){db p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I operator*(db k,I x){return mk(k)*x;}
static inline I recip(I y){if(!(y.a>0||y.b<0)){fprintf(stderr,"division by an interval with 0\n");exit(3);}return I{dn(1/y.b),up(1/y.a)};}
static inline I sqr(I x){db p=x.a*x.a,q=x.b*x.b;db lo=(x.a<=0&&x.b>=0)?0:min(p,q);return I{max(0.0,dn(lo)),up(max(p,q))};}
static inline I meet(I x,I y){I r{max(x.a,y.a),min(x.b,y.b)};if(!(r.a<=r.b)){fprintf(stderr,"empty intersection [%g,%g] [%g,%g]\n",x.a,x.b,y.a,y.b);exit(4);}return r;}
static const db PL=M_PI;                      // the double below pi
static const db PH=nextafter(M_PI,4.0);       // the double above pi
static I PIH;                                 // pi/2
static I IF[32];                              // 1/n!
static void init(){PIH=I{PL/2,PH/2};IF[0]=mk(1);for(int n=1;n<32;n++)IF[n]=IF[n-1]*recip(mk(n));}
struct SC{I s,c;};
static SC sc_small(I r){                      // |r| <= 0.8
  I r2=sqr(r);I p=IF[17];for(int n=15;n>=1;n-=2)p=IF[n]-r2*p;
  I q=IF[18];for(int n=16;n>=0;n-=2)q=IF[n]-r2*q;
  I e=mk(-1e-17,1e-17);return SC{r*p+e,q+e};}
static SC sc_pt(db x){
  db k=floor(x/1.5707963267948966+0.5);I r=mk(x)-mk(k)*PIH;
  if(!(r.a>=-0.8&&r.b<=0.8)){fprintf(stderr,"reduction %g\n",x);exit(5);}
  SC t=sc_small(r);switch(((long long)k)&3){case 0:return t;case 1:return SC{t.c,-t.s};case 2:return SC{-t.s,-t.c};default:return SC{-t.c,t.s};}}
static const I ONE1=I{-1,1};
static SC sc(I X){
  if(X.a==X.b)return sc_pt(X.a);
  db m=0.5*(X.a+X.b),rho=up(max(X.b-m,m-X.a));
  if(rho>=1.5)return SC{ONE1,ONE1};
  SC t=sc_pt(m);I e=mk(-rho,rho);db r2=up(0.5*up(rho*rho));I R=mk(-r2,r2);
  return SC{meet(t.s+t.c*e+R,ONE1),meet(t.c-t.s*e+R,ONE1)};}
static I ex_pt(db u){                         // e^-u, u >= 0
  if(u>700)return mk(0,1e-300);
  int m=0;db v=u;while(v>0.25){v*=0.5;m++;}
  I V=mk(v),p=IF[14];for(int k=13;k>=0;k--)p=IF[k]-V*p;p=p+mk(-1e-17,1e-17);
  for(int i=0;i<m;i++)p=sqr(p);return meet(p,mk(0,1));}
// A1(y)=(1-cos y)/y^2, A2(y)=(y-sin y)/y^2 and their derivatives. |A1''|,|A2''| <= min(1/12, 1/y^2+14/|y|^3+12/y^4)
struct AA{I a1,a2,d1,d2;};
static AA A_pt(db y){
  AA r;I E=mk(-1e-17,1e-17);
  if(fabs(y)<1.0){
    I Y=mk(y),y2=sqr(Y);I p=IF[18];for(int k=7;k>=0;k--)p=IF[2*k+2]-y2*p;r.a1=p+E;
    p=IF[19];for(int k=7;k>=0;k--)p=IF[2*k+3]-y2*p;r.a2=Y*p+E;
    p=18.0*IF[20];for(int j=7;j>=0;j--)p=(2.0*j+2)*IF[2*j+4]-y2*p;r.d1=-(Y*p)+E;
    p=17.0*IF[19];for(int k=7;k>=0;k--)p=(2.0*k+1)*IF[2*k+3]-y2*p;r.d2=p+E;
  }else{
    SC t=sc_pt(y);I Y=mk(y),iy=recip(Y),iy2=sqr(iy);
    r.a1=(mk(1)-t.c)*iy2;r.a2=(Y-t.s)*iy2;r.d1=t.s*iy2-2.0*(r.a1*iy);r.d2=r.a1-2.0*(r.a2*iy);}
  return r;}
static const db PIINV=0.31830988618379080;    // above 1/pi = 0.318309886183790671..
static AA A_iv(I Y){
  if(Y.a==Y.b)return A_pt(Y.a);
  db m=0.5*(Y.a+Y.b),rho=up(max(Y.b-m,m-Y.a));AA r=A_pt(m);
  db ym=Y.a>0?Y.a:(Y.b<0?-Y.b:0),M=0.083333333333333343;
  if(ym>1){db i=1/ym;M=min(M,(i*i)*(1+i*(14+12*i))*1.0000001);}
  db e1=up(M*rho),e2=up(0.5*up(e1*rho));I e=mk(-rho,rho);AA o;
  o.a1=meet(r.a1+r.d1*e+mk(-e2,e2),mk(0,0.5));
  o.a2=r.a2+r.d2*e+mk(-e2,e2);
  if(Y.a>=0)o.a2=meet(o.a2,mk(0,PIINV));
  I S=mk(-0.16666666666666669,0.16666666666666669);
  o.d1=meet(r.d1+mk(-e1,e1),S);o.d2=meet(r.d2+mk(-e1,e1),S);return o;}
// numbers with derivatives in t and x
struct D{I v,t,x;};
static inline D operator+(const D&a,const D&b){return D{a.v+b.v,a.t+b.t,a.x+b.x};}
static inline D operator-(const D&a,const D&b){return D{a.v-b.v,a.t-b.t,a.x-b.x};}
static inline D operator*(const D&a,const D&b){return D{a.v*b.v,a.t*b.v+a.v*b.t,a.x*b.v+a.v*b.x};}
static inline D operator*(db k,const D&a){return D{k*a.v,k*a.t,k*a.x};}
static inline D sqr(const D&a){I k=2.0*a.v;return D{sqr(a.v),k*a.t,k*a.x};}
static inline D recip(const D&a){I r=recip(a.v),m=-sqr(r);return D{r,m*a.t,m*a.x};}
static inline void scT(const I&t,I&s,I&c){SC r=sc(t);s=r.s;c=r.c;}
static inline void scT(const D&t,D&s,D&c){SC r=sc(t.v);s=D{r.s,r.c*t.t,r.c*t.x};I m=-r.s;c=D{r.c,m*t.t,m*t.x};}
static inline void AT(const I&y,I&a1,I&a2){AA r=A_iv(y);a1=r.a1;a2=r.a2;}
static inline void AT(const D&y,D&a1,D&a2){AA r=A_iv(y.v);a1=D{r.a1,r.d1*y.t,r.d1*y.x};a2=D{r.a2,r.d2*y.t,r.d2*y.x};}
template<class S> static inline S K(db c);
template<> inline I K<I>(db c){return mk(c);}
template<> inline D K<D>(db c){return D{mk(c),mk(0),mk(0)};}
template<class S> struct R4{S u,w,q,W;};      // du, dw, dq in the normalization of the zone, and W_t(x)
// zone C, around x = 1: divided by N=(x^2-1)^2
template<class S> static R4<S> fC(const S&t,const S&x){
  S s,c;scT(t,s,c);S one=K<S>(1);S z=one-c,w=t-s,dl=x-one,x1=x+one,y=t*dl,a1,a2;AT(y,a1,a2);
  S t2=sqr(t),E1=t2*(c*a1-s*a2),E2=t2*(s*a1+c*a2),r=recip(sqr(x1)),ix2=recip(sqr(x)),ts2=0.5*(t*s),tz2=0.5*(t*z);
  R4<S> o;o.u=((z-ts2)+(E1-ts2)*r)*ix2;o.w=((w-tz2)+(E2-tz2)*r)*ix2;
  S wp=2.0*(tz2-w),q=0.5*(dl*x1),L=w+wp*q,N=sqr(dl*x1);o.W=L+N*o.w;o.q=0.25*sqr(wp)+o.w*(L+o.W);return o;}
// zone 1, x <= 0.6: not divided
template<class S> static R4<S> f1(const S&t,const S&x){
  S s,c;scT(t,s,c);S one=K<S>(1);S z=one-c,w=t-s,y=t*x,a1,a2;AT(y,a1,a2);S t2=sqr(t),U=t2*a1,W=t2*a2,Q=0.5*(sqr(x)-one);
  S zp=t*s-2.0*z,wp=t*z-2.0*w;R4<S> o;o.u=(U-z)-zp*Q;o.w=(W-w)-wp*Q;o.q=(sqr(W)-sqr(w))-2.0*(w*(wp*Q));o.W=W;return o;}
// zone 2, x >= 1.8: divided by x^2-1
template<class S> static R4<S> f2(const S&t,const S&x){
  S s,c;scT(t,s,c);S one=K<S>(1);S z=one-c,w=t-s,y=t*x,a1,a2;AT(y,a1,a2);S t2=sqr(t),U=t2*a1,W=t2*a2,iq=recip(sqr(x)-one);
  S zp=t*s-2.0*z,wp=t*z-2.0*w;R4<S> o;o.u=(U-z)*iq-0.5*zp;o.w=(W-w)*iq-0.5*wp;o.q=(sqr(W)-sqr(w))*iq-w*wp;o.W=W;return o;}
// zone L, x >= X1: the part that does not depend on x (derivative of the tangent, divided by x^2-1)
template<class S> static R4<S> fL(const S&t){
  S s,c;scT(t,s,c);S one=K<S>(1);S z=one-c,w=t-s;S wp=t*z-2.0*w;R4<S> o;o.u=z-0.5*(t*s);o.w=w-0.5*(t*z);o.q=K<S>(0)-w*wp;o.W=w;return o;}
static inline I mv(I c,const D&b,I eh,I ev){return meet(c+b.t*eh+b.x*ev,b.v);}
template<class FI,class FD> static R4<I> encl(FI fi,FD fd,I T,I X){
  db tc=0.5*(T.a+T.b),xc=0.5*(X.a+X.b),h=up(max(T.b-tc,tc-T.a)),v=up(max(X.b-xc,xc-X.a));
  R4<I> c=fi(mk(tc),mk(xc));R4<D> b=fd(D{T,mk(1),mk(0)},D{X,mk(0),mk(1)});I eh=mk(-h,h),ev=mk(-v,v);
  return R4<I>{mv(c.u,b.u,eh,ev),mv(c.w,b.w,eh,ev),mv(c.q,b.q,eh,ev),mv(c.W,b.W,eh,ev)};}
static R4<I> enclZ(int zone,I T,I X){
  if(zone<=1)return encl(f1<I>,f1<D>,T,X);
  if(zone==2)return encl(f2<I>,f2<D>,T,X);
  return encl(fC<I>,fC<D>,T,X);}

// ---------------------------------------------------------------- cells of the t axis
struct Cell{db t1,t2;int type;db wl,wh;I z,w;db t3;};   // type 1: t<=pi, 2: pi<t<=2pi, 3: t>2pi, 12 and 23: tiny cells around pi, 2pi
static vector<Cell> C;static db TB=30;                   // TB: from here on zone S uses the integral K0
static db HS=1;                                          // scale of the t steps
static void cells(){
  const db sp[7]={PL,PH,2*PL,2*PH,1.0,TB,2000};vector<db> b;auto put=[&](db t){for(db s:sp)if(fabs(t-s)<1e-5)return;b.push_back(t);};
  db t=0.5;while(t<1.5){put(t);t+=0.002*HS;}
  while(t<20){put(t);t+=0.004*HS;}
  while(t<2000){put(t);t+=0.004*HS*pow(t/20,1.5);}
  for(db s:sp)b.push_back(s);
  sort(b.begin(),b.end());b.erase(unique(b.begin(),b.end()),b.end());
  for(size_t i=0;i+1<b.size();i++){Cell c;c.t1=b[i];c.t2=b[i+1];
    c.type=c.t2<=PL?1:c.t1>=2*PH?3:(c.t1>=PH&&c.t2<=2*PL)?2:(c.t1<PH?12:23);
    I i1=recip(sqr(sqr(mk(c.t1)))),i2=recip(sqr(sqr(mk(c.t2)))),W=0.25*(i1-i2);c.wl=max(0.0,W.a);c.wh=W.b;
    SC s=sc(mk(c.t1,c.t2));c.z=meet(mk(1)-s.c,mk(0,2));
    I w1=mk(c.t1)-sc_pt(c.t1).s,w2=mk(c.t2)-sc_pt(c.t2).s;c.w=mk(w1.a,w2.b);
    c.t3=dn(dn(c.t1*c.t1)*c.t1);C.push_back(c);}}

// ---------------------------------------------------------------- coefficients for a box of lam
struct Coef{db l1,l2;bool big;db Th;db kap;vector<db> kU,kUm,kW,kQp,kQm,oA,gU,gUm,gW,oB,nA,nB;};
static I sincI(db V){AA r=A_pt(V);return mk(1)-mk(V)*r.a2;}     // sin V / V = 1 - V A2(V)
static db Tup(db l){                                            // upper bound for T(l)
  db lo=0.1,hi=1e5;for(int i=0;i<200;i++){db m=0.5*(lo+hi);if(l*(m-sin(m))<M_PI)lo=m;else hi=m;}
  for(db e=1e-9;e<1;e*=4){db T=hi*(1+e)+e;I w=mk(T)-sc_pt(T).s;if((mk(l)*w).a>=PH)return T;}fprintf(stderr,"Tup %g\n",l);exit(6);}
static Coef coef(db l1,db l2,bool big){                         // big: lam in [1,infinity), not divided by lam
  Coef k;k.l1=l1;k.l2=l2;k.big=big;size_t n=C.size();
  for(auto v:{&k.kU,&k.kUm,&k.kW,&k.kQp,&k.kQm,&k.oA,&k.gU,&k.gUm,&k.gW,&k.oB,&k.nA,&k.nB})v->assign(n,0.0);
  k.Th=big?PH:(l1>0?Tup(l1):1e99);k.kap=0;
  if(!big&&k.Th>TB){I wb=mk(TB)-sc_pt(TB).s;db lm=min(l2,(mk(PH)*recip(wb)).b);db u=up(2*lm);k.kap=up(0.5*up(1+up(0.5*up(u*u))));}
  for(size_t j=0;j<n;j++){const Cell&c=C[j];int ty=c.type;
    if(big){
      db lam=max(1.0,(mk(PL)*recip(mk(c.w.b))).a);
      if(c.t2<=1.0)continue; // t <= T: l >= 0 by Lemmas 1 and 2, t > T: l >= 0 by (H1), so the exact lower bound 0 is used
      if(c.t1<=PH&&(ty==1||ty==12))k.kU[j]=max(0.0,(mk(1)-ex_pt(max(0.0,c.z.a))).a);else k.oA[j]=1e200;
      I e=ex_pt(max(0.0,dn(lam*c.z.a)));
      k.gU[j]=max(0.0,(mk(1)-e).a);k.gW[j]=e.b;if(ty==3||ty==23)k.gUm[j]=3;
      continue;}
    bool A=(l1==0)||dn(l1*c.w.a)<=PH,B=up(l2*c.w.b)>=PL;
    if(!A&&!B){fprintf(stderr,"no regime\n");exit(7);}
    db aLo=max(0.0,((mk(1)-ex_pt(max(0.0,dn(l2*c.z.a))))*recip(mk(l2))).a);
    if(A){
      db aHi=c.z.b;if(l1>0)aHi=min(aHi,((mk(1)-ex_pt(up(l1*c.z.b)))*recip(mk(l1))).b);
      db Vm=max(0.0,dn(l1*c.w.a)),VM=min(up(l2*c.w.b),PH);if(Vm>VM)Vm=VM;
      I eL=ex_pt(up(l2*c.z.b)),eH=ex_pt(max(0.0,dn(l1*c.z.a)));
      k.kU[j]=aLo;
      if(ty==1){AA a=A_pt(VM);db sg=max(0.0,min(a.a1.a,sincI(VM).a));db bLo=max(0.0,dn(dn(eL.a*c.w.a)*sg));k.kW[j]=bLo;k.nA[j]=max(0.0,dn(2*bLo*c.t3));}
      else{
        db cH=up(0.5*up(eH.b*min(1.0,max(0.0,sincI(Vm).b)))),cL=ty==12?0:max(0.0,dn(0.5*dn(eL.a*max(0.0,sincI(VM).a))));
        k.kQm[j]=cL;k.kQp[j]=cH;
        if(ty==3||ty==23){
          db d=min(up(c.w.b*0.725),up(up(c.w.b*VM)*A_pt(Vm).a1.b));
          db f=min(up(0.5*up(up(l2*c.z.b)*min(1.0,max(0.0,sincI(Vm).b)))),up(c.z.b*up(1/dn(2*c.w.a))));
          k.kUm[j]=up(aHi+d);k.kQp[j]=up(cH+f);}}
    }else k.oA[j]=1e200;
    if(B){
      db lam=max(l1,(mk(PL)*recip(mk(c.w.b))).a);I e=ex_pt(max(0.0,dn(lam*c.z.a)));db il=up(1/lam),g=up(e.b*il);k.nB[j]=up(2*g);
      if(c.t2<=1.0){/* (H1) */}else{k.gU[j]=aLo;k.gW[j]=g;
        if(ty==3||ty==23)k.gUm[j]=up(min(c.z.b,((mk(1)-ex_pt(up(lam*c.z.b)))*recip(mk(lam))).b)+up(2*il));}
    }else k.oB[j]=1e200;
  }
  return k;}

// ---------------------------------------------------------------- boxes of x
struct XB{int zone;db x1,x2;};                                  // zone 0: [0,x0], 1, 3 (= C), 2, 4: [X1,infinity)
struct XA{vector<db> pU,mU,pW,aW,pQ,mQ,Wh;db tP,tN,Fmin;};
static db K0;
static void tails(const XB&b,XA&a){                             // bounds of what comes after the last cell, see the comment at the top
  db t=C.back().t2,U,W,Q,Wv,x1=b.x1,x2=b.x2;
  if(b.zone==0){Wv=t*t/3.1415926;U=t/2+4;W=Wv+2*t+2;Q=0;}
  else if(b.zone==1){Wv=t/x1+1/(x1*x1);U=t/2+4;W=Wv+2*t+2;Q=Wv*Wv;}
  else if(b.zone==3){db r=1/((x1+1)*(x1+1)),i2=1/(x1*x1),qm=max(fabs(x1*x1-1),fabs(x2*x2-1))/2;Wv=t/x1+i2;
    U=i2*((2+t/2)+(t*t/2+t/2)*r);W=i2*((t+1)+(t*t/2+t)*r);Q=(t+1)*(t+1)+W*(Wv+(t+1)+(2*t+2)*qm);}
  else{db iq=1/(x1*x1-1);Wv=t/x1+1/(x1*x1);U=2*iq+(t+4)/2;W=(Wv+t+1)*iq+t+1;Q=Wv*Wv*iq+(t+1)*(2*t+2);}
  db A=(2+0.725*(t+1))*U+(0.5+1/(t-1))*Q,B=(2+0.6367*(t+1))*U+0.3184*(t+1)*W,t4=t*t*t*t;
  a.tP=1.000001*(A+B)/t4;a.tN=1.000001*0.6367*(t+1)*Wv/t4;}
static void arrays(const XB&b,XA&a){
  size_t n=C.size();for(auto v:{&a.pU,&a.mU,&a.pW,&a.aW,&a.pQ,&a.mQ,&a.Wh})v->assign(n,0.0);
  for(size_t j=0;j<n;j++){const Cell&c=C[j];I T=mk(c.t1,c.t2);R4<I> e;
    if(b.zone==0&&c.t1>=TB){
      SC s=sc(T);I z=c.z,w=c.w,zp=T*s.s-2.0*z,wp=T*z-2.0*w,Q=mk(-0.5,up(-0.5*dn(1-up(b.x2*b.x2))));
      I g=z+zp*Q,h=w+wp*Q;a.mU[j]=max(0.0,g.b);db y=up(c.t2*b.x2);db m=y<PL?A_pt(y).a2.b:PIINV;
      a.Wh[j]=up(up(c.t2*c.t2)*m);a.aW[j]=up(a.Wh[j]+max(fabs(h.a),fabs(h.b)));continue;}
    if(b.zone==4){
      db tc=0.5*(T.a+T.b),h=up(max(T.b-tc,tc-T.a));R4<I> f=fL<I>(mk(tc));R4<D> g=fL<D>(D{T,mk(1),mk(0)});I eh=mk(-h,h);
      I iq=mk(0,recip(sqr(mk(b.x1))-mk(1)).b);
      db ix=up(1/b.x1);I U=mk(0,min(up(0.5*up(c.t2*c.t2)),up(2*up(ix*ix)))),W=mk(0,min(up(up(c.t2*c.t2)*PIINV),up(up(c.t2*ix)+up(ix*ix))));
      e.u=(U-c.z)*iq+meet(f.u+g.u.t*eh,g.u.v);e.w=(W-c.w)*iq+meet(f.w+g.w.t*eh,g.w.v);e.q=(sqr(W)-sqr(c.w))*iq+meet(f.q+g.q.t*eh,g.q.v);e.W=W;
    }else e=enclZ(b.zone,T,mk(b.x1,b.x2));
    a.pU[j]=max(0.0,e.u.a);a.mU[j]=max(0.0,-e.u.a);a.pW[j]=max(0.0,-e.w.b);a.aW[j]=max(fabs(e.w.a),fabs(e.w.b));
    a.pQ[j]=max(0.0,e.q.b);a.mQ[j]=max(0.0,-e.q.b);a.Wh[j]=max(0.0,e.W.b);}
  if(b.zone<=1)a.Fmin=1;else if(b.zone==3){a.Fmin=(b.x1<=1&&b.x2>=1)?0:0.999999*min((b.x1*b.x1-1)*(b.x1*b.x1-1),(b.x2*b.x2-1)*(b.x2*b.x2-1));}
  else a.Fmin=0.999999*(b.x1*b.x1-1);
  tails(b,a);}

struct Out{db rP,tatP,rN,tatN,SP,SN;};
static void run(const Coef&k,const XB&b,const XA&a,bool doN,Out&o,vector<db>&tm,vector<db>&ab){
  size_t n=C.size();tm.resize(n);ab.resize(n);
  const db*kU=k.kU.data(),*kUm=k.kUm.data(),*kW=k.kW.data(),*kQp=k.kQp.data(),*kQm=k.kQm.data(),*oA=k.oA.data(),*gU=k.gU.data(),*gUm=k.gUm.data(),*gW=k.gW.data(),*oB=k.oB.data();
  const db*pU=a.pU.data(),*mU=a.mU.data(),*pW=a.pW.data(),*aW=a.aW.data(),*pQ=a.pQ.data(),*mQ=a.mQ.data();db*tp=tm.data(),*ap=ab.data();
  for(size_t j=0;j<n;j++){
    db A1=kU[j]*pU[j]+kW[j]*pW[j]+kQm[j]*mQ[j],A2=kUm[j]*mU[j]+kQp[j]*pQ[j],B1=gU[j]*pU[j],B2=gUm[j]*mU[j]+gW[j]*aW[j];
    db mA=A1-A2+oA[j],mB=B1-B2+oB[j];tp[j]=mA<mB?mA:mB;db pA=A1+A2,pB=B1+B2;ap[j]=pA>pB?pA:pB;}
  db S=0,Ab=0,Pos=0,Sn=0,An=0,Pn=0;o.rP=1e9;o.rN=1e9;o.tatP=o.tatN=0;db kl=(b.zone==0&&k.kap>0)?up(k.kap*K0):0;
  db om=0;if(doN&&b.zone!=4&&k.Th<1e98){I Y=mk(dn(k.Th*b.x1),up(k.Th*b.x2));om=max(0.0,dn(A_iv(Y).a2.a*dn(1/k.Th)));}
  db v=0,nv=0;
  for(size_t j=0;j<n;j++){
    db m=tp[j],r=m>=0?m*C[j].wl:m*C[j].wh;S+=r;if(r>0)Pos+=r;Ab+=ap[j]*C[j].wh;
    v=S-1e-11*Ab-(C[j].t1>=TB?kl:0);
    if(Pos>0||v<0){db q=Pos>0?v/Pos:-1;if(q<o.rP){o.rP=q;o.tatP=C[j].t2;}}
    if(doN){db s=k.oB[j]>0?k.nA[j]*om:-k.nB[j]*a.Wh[j];db rr=s>=0?s*C[j].wl:s*C[j].wh;Sn+=rr;if(rr>0)Pn+=rr;An+=fabs(s)*C[j].wh;
      nv=a.Fmin*(v>0?v:0)+Sn-1e-11*An;db d=a.Fmin*Pos+Pn;if(d>0||nv<0){db q=(d>0&&v>=0)?nv/d:-1;if(q<o.rN){o.rN=q;o.tatN=C[j].t2;}}}}
  db ve=v-a.tP;db q=Pos>0?ve/Pos:-1;if(q<o.rP){o.rP=q;o.tatP=1e9;}o.SP=ve;
  if(doN){db ne=a.Fmin*(ve>0?ve:0)+Sn-1e-11*An-a.tN,d=a.Fmin*Pos+Pn;db q2=(d>0&&ve>=0)?ne/d:-1;if(q2<o.rN){o.rN=q2;o.tatN=1e9;}o.SN=ne;}}

static db k0(){                                                 // upper bound of int_0^inf (y-sin y)^2 y^-5 dy
  db y=0.01;I S=mk(0,up(y*y/72));while(y<1000){db y2=y*1.0005;I a=mk(y2)-sc_pt(y2).s;I W=0.25*(recip(sqr(sqr(mk(y))))-recip(sqr(sqr(mk(y2)))));S=S+mk(0,(sqr(a)*W).b);y=y2;}
  return up(S.b+up(1.0021/(2*y*y)));}

static void selftest(long N){                                   // random points in random boxes against long double values
  mt19937_64 g(12345);uniform_real_distribution<db> u(0,1);long bad=0;db worst=0;
  for(long i=0;i<N;i++){int zone=1+i%3;db t=exp(log(0.5)+u(g)*log(400.0)),h=0.002*t*u(g),x,v;
    if(zone==1)x=0.6*u(g);else if(zone==3)x=0.6+1.2*u(g);else x=1.8*pow(12.0,u(g));v=0.006*u(g);if(zone==3&&u(g)<0.3)x=1+0.02*(u(g)-0.5);
    I T=mk(t-h,t+h),X=mk(max(0.0,x-v),x+v);R4<I> e=enclZ(zone,T,X);
    for(int r=0;r<4;r++){long double tt=(long double)T.a+(T.b-T.a)*u(g),xx=(long double)X.a+(X.b-X.a)*u(g);if(r==0){tt=T.a;xx=X.b;}if(r==1){tt=T.b;xx=X.a;}
      if(xx==0)continue;long double z=1-cosl(tt),w=tt-sinl(tt),zp=tt*sinl(tt)-2*z,wp=tt*z-2*w,q=(xx*xx-1)/2,U=(1-cosl(tt*xx))/(xx*xx),W=(tt*xx-sinl(tt*xx))/(xx*xx);
      long double du=U-z-zp*q,dw=W-w-wp*q,dq=W*W-w*w-2*w*wp*q,F=zone==1?1:zone==3?4*q*q:2*q;if(zone==3&&fabsl(xx-1)<1e-4L)continue;
      long double er=1e-17L*(tt*tt+1)*(tt+1)*(xx*xx+1)*20/F;du/=F;dw/=F;dq/=F;
      bool ok=du>=e.u.a-er&&du<=e.u.b+er&&dw>=e.w.a-er&&dw<=e.w.b+er&&dq>=e.q.a-er*tt&&dq<=e.q.b+er*tt&&W>=e.W.a-er*F&&W<=e.W.b+er*F;
      if(!ok){bad++;if(bad<6)printf("BAD zone %d t %.6Lf x %.6Lf du %.6Lg [%g,%g] dw %.6Lg [%g,%g] dq %.6Lg [%g,%g] W %.6Lg [%g,%g]\n",zone,tt,xx,du,e.u.a,e.u.b,dw,e.w.a,e.w.b,dq,e.q.a,e.q.b,W,e.W.a,e.W.b);}
    }}
  printf("selftest: %ld boxes, 4 points each, %ld outside\n",N,bad);(void)worst;}


// ---------------------------------------------------------------- end-to-end test: the definitions of l_t and n_t, typed again from the paper, in long double
typedef long double ld;
struct Ref{ld l,n,W;};
static ld Tref(ld lam){ld lo=0,hi=1e6;for(int i=0;i<300;i++){ld m=(lo+hi)/2;if(lam*(m-sinl(m))<M_PIl)lo=m;else hi=m;}return (lo+hi)/2;}
static Ref ref(ld lam,ld T,ld t,ld x){
  ld z=1-cosl(t),w=t-sinl(t),zp=t*sinl(t)-2*z,wp=t*z-2*w,q=(x*x-1)/2,U,W,WT;
  if(x*t<1e-4L){ld y=t*x;U=t*t*(0.5L-y*y/24);W=t*t*(y/6-y*y*y/120);}else{U=(1-cosl(t*x))/(x*x);W=(t*x-sinl(t*x))/(x*x);}
  if(x*T<1e-4L){ld y=T*x;WT=T*T*(y/6-y*y*y/120);}else WT=(T*x-sinl(T*x))/(x*x);
  ld du=U-z-zp*q,dw=W-w-wp*q,dq=W*W-w*w-2*w*wp*q;
  if(fabsl(x-1)*t<2e-3L){ld d=x-1;ld U2=t*t*cosl(t)-4*t*sinl(t)+6*z,W2=t*t*sinl(t)-4*t*z+6*w;du=(U2-zp)*d*d/2;dw=(W2-wp)*d*d/2;dq=(2*wp*wp+2*w*W2-2*w*wp)*d*d/2;}   // second order at x = 1
  ld u0=lam*z,V0=lam*w,E=expl(-u0),dum=du<0?-du:0,dqp=dq>0?dq:0;Ref r;r.W=W;
  if(t<=min(T,M_PIl)){ld sig=V0>0?min((1-cosl(V0))/V0,sinl(V0)):0;r.l=(1-E)*du-E*sig*dw;r.n=2*E*sig*(t/T)*(t/T)*(t/T)*WT;}
  else if(t<=T){ld k=lam*sinl(V0)/(2*V0);r.l=(1-E)*du-E*k*dq;if(t>2*M_PIl)r.l-=(1-cosl(V0))*dum+u0*k*dqp;r.n=0;}
  else{r.l=(1-E)*du-E*fabsl(dw);if(t>2*M_PIl)r.l-=2*dum;r.n=-2*E*W;}
  return r;}
static void test2(int NX,int NL,uint64_t seed){
  mt19937_64 g(seed);uniform_real_distribution<db> u(0,1);long pts=0,badl=0,badn=0,badS=0,sums=0;db worst=1e9,gap=0,trueP=1e9,trueN=1e9;
  for(int i=0;i<NX;i++){XB b;db r=u(g);
    if(i%8==0)b=XB{0,0,0.02};else if(i%8==1)b=XB{4,20,1e300};else if(i%8<=3){db x=0.02*pow(30,r);b=XB{1,x,min(0.6,x*1.01)};}else if(i%8<=6){db x=i%8==6?0.98+0.04*r:0.6+1.195*r;b=XB{3,x,x+0.005};}else{db x=1.8*pow(11,r);b=XB{2,x,x*1.01};}
    XA a;arrays(b,a);
    for(int m=0;m<NL;m++){Coef k;db s=u(g);if(m%6==0)k=coef(0,0.02,false);else if(m%6==1)k=coef(1,1e300,true);else{db l=0.02*pow(250,s);if(m%6==2)l=0.485+0.03*s;k=coef(l,l*(m%6==2?1.001:1.015),false);}
      db lam=m%6==0?0.02*pow(10,-3*u(g)*(m%12==0)):m%6==1?pow(10,2*u(g)):k.l1+(k.l2-k.l1)*u(g);db x=b.zone==4?20*pow(10,1.5*u(g)):b.x1+(b.x2-b.x1)*u(g);if(x==0)x=1e-3;
      ld T=Tref(lam),F=b.zone<=1?1:b.zone==3?((ld)x*x-1)*((ld)x*x-1):((ld)x*x-1),dv=k.big?1:lam;
      Out o;vector<db> tm,ab;run(k,b,a,!k.big,o,tm,ab);db om=0;if(b.zone!=4&&k.Th<1e98&&!k.big){I Y=mk(dn(k.Th*b.x1),up(k.Th*b.x2));om=max(0.0,dn(A_iv(Y).a2.a*dn(1/k.Th)));}
      ld S=0,Sn=0,W2=0;db B=0,Bn=0,P=0,Pt=0,mr=1e9,mrn=1e9,PN=0;
      for(size_t j=0;j<C.size();j++){const Cell&c=C[j];ld h=c.t2-c.t1;
        // random point against the lower bound of the cell
        ld t=c.t1+h*(ld)u(g);Ref r=ref(lam,T,t,x);ld ex=(b.zone==0&&c.t1>=TB)?k.kap*r.W*r.W:0;ld lv=r.l/dv/F+ex;ld eps=1e-15L*(t*t*t+1)*((ld)x*x+1)/F*5+1e-15L;
        if(b.zone==3&&fabs(x-1)*c.t2<2.1e-3)eps+=1e-2L*fabsl(lv)+1e-9L;
        pts++;if(!(lv>=tm[j]-eps)){badl++;if(badl<6)printf("BAD l zone %d x %g lam %g t %.5Lf value %.6Lg bound %.6g\n",b.zone,x,lam,t,lv,tm[j]);}
        if(!k.big){db sn=k.oB[j]>0?k.nA[j]*om:-k.nB[j]*a.Wh[j];if(!(r.n/dv>=sn-1e-15L)){badn++;if(badn<6)printf("BAD n zone %d x %g lam %g t %.5Lf value %.6Lg bound %.6g\n",b.zone,x,lam,t,r.n/dv,sn);}
          Bn+=sn>=0?sn*c.wl:sn*c.wh;}
        // Simpson's rule for the true partial sums
        Ref r1=ref(lam,T,c.t1,x),r2=ref(lam,T,c.t2,x),rm=ref(lam,T,(c.t1+c.t2)/2,x);auto p5=[](ld t){return 1/(t*t*t*t*t);};ld tmid=((ld)c.t1+c.t2)/2;
        ld q=h/6*(r1.l*p5(c.t1)+4*rm.l*p5(tmid)+r2.l*p5(c.t2))/dv/F,qn=h/6*(r1.n*p5(c.t1)+4*rm.n*p5(tmid)+r2.n*p5(c.t2))/dv;S+=q;Sn+=qn;if(q>0)Pt+=q;if(qn>0)PN+=qn;
        B+=tm[j]>=0?tm[j]*c.wl:tm[j]*c.wh;P=max(P,(db)fabsl(S));db kl=(b.zone==0&&c.t1>=TB)?k.kap*K0:0;
        if(c.t1>1.0){sums++;if(!((db)S>=B-kl-1e-3*P)){badS++;if(badS<6)printf("BAD S zone %d x %g lam %g t %g true %.6Lg bound %.6g\n",b.zone,x,lam,c.t2,S,B-kl);}
          mr=min(mr,(db)S/Pt);if(!k.big)mrn=min(mrn,(db)((S*F+Sn)/(Pt*F+PN)));}}
      if(mr<trueP)trueP=mr;if(!k.big&&mrn<trueN)trueN=mrn;worst=min(worst,mr-o.rP);gap=max(gap,mr-o.rP);
      if(i<8&&m<12)printf("zone %d x %.5g lam %.5g: true ratio P %.4f, proved %.4f; N %.4f, proved %.4f\n",b.zone,x,lam,mr,o.rP,k.big?0:mrn,k.big?0:o.rN);}}
  printf("test2: %ld points, l below its bound %ld, n below its bound %ld; %ld partial sums, below their bound %ld; true ratio - proved ratio between %.4f and %.4f; smallest true ratios P %.4f N %.4f\n",pts,badl,badn,sums,badS,worst,gap,trueP,trueN);}

static void point(ld lam,ld x){                                 // the integrals themselves at one point (Simpson's rule)
  ld T=Tref(lam),S=0,N=0,S1=-1,N1=-1,mS=1e9,mN=1e9;auto g=[&](ld t){Ref r=ref(lam,T,t,x);ld p=t*t*t*t*t;return pair<ld,ld>(r.l/p,(r.l+r.n)/p);};
  vector<ld> b;for(ld t=0.02L;t<0.5L;t+=0.002L)b.push_back(t);for(auto&c:C)b.push_back(c.t1);b.push_back(2000);if(T<2000&&T>0.02L)b.push_back(T);sort(b.begin(),b.end());
  for(size_t i=0;i+1<b.size();i++){ld a=b[i],h=b[i+1]-a;if(h<=1e-12L)continue;ld d=h*1e-9L;auto p=g(a+d),q=g(a+h/2),r=g(a+h-d);S+=h/6*(p.first+4*q.first+r.first);N+=h/6*(p.second+4*q.second+r.second);
    if(a+h>=min(T,M_PIl)-1e-9L){if(S1<0){S1=S;N1=N;}mS=min(mS,S);mN=min(mN,N);}}
  printf("lam %.4Lf x %.4Lf: min I_P/I_P(first) %.4Lf  min I_N/I_N(first) %.4Lf\n",lam,x,mS/S1,mN/N1);}

int main(int argc,char**argv){
  init();db XS=1,LS=1;int TH=4;for(int i=1;i<argc;i++){if(!strncmp(argv[i],"-h",2))HS=atof(argv[i]+2);if(!strncmp(argv[i],"-x",2))XS=atof(argv[i]+2);if(!strncmp(argv[i],"-l",2))LS=atof(argv[i]+2);if(!strncmp(argv[i],"-j",2))TH=atoi(argv[i]+2);}
  if(argc>1&&!strcmp(argv[1],"test")){selftest(300000);return 0;}
  cells();K0=k0();printf("cells %zu, K0 <= %.8f\n",C.size(),K0);
  if(argc>3&&!strcmp(argv[1],"point")){for(int i=2;i+1<argc;i+=2)point(atof(argv[i]),atof(argv[i+1]));return 0;}
  if(argc>1&&!strcmp(argv[1],"test2")){test2(argc>2?atoi(argv[2]):40,argc>3?atoi(argv[3]):12,argc>4?atoi(argv[4]):1);return 0;}
  vector<Coef> L;L.push_back(coef(0,0.02,false));vector<db> g;db l=0.02;
  while(l<5){g.push_back(l);db r=l<1?0.015:0.02;db s=l*r;if(l>0.488&&l<0.512)s=0.0005;l+=s*LS;if(g.back()<1&&l>1)l=1;}g.push_back(5);
  for(size_t i=0;i+1<g.size();i++)L.push_back(coef(g[i],g[i+1],false));
  L.push_back(coef(1,1e300,true));printf("lam boxes %zu\n",L.size());fflush(stdout);
  vector<XB> X;db x0=0.02;X.push_back(XB{0,0,x0});db x=x0;while(x<0.6){db y=min(0.6,x*(1+0.01*XS));if(0.6-y<1e-3)y=0.6;X.push_back(XB{1,x,y});x=y;}
  while(x<1.8){db y=min(1.8,x+0.005*XS);if(1.8-y<1e-4)y=1.8;X.push_back(XB{3,x,y});x=y;}
  while(x<20){db y=min(20.0,x*(1+0.01*XS));if(20-y<1e-2)y=20;X.push_back(XB{2,x,y});x=y;}X.push_back(XB{4,20,1e300});
  printf("x boxes %zu\n",X.size());fflush(stdout);
  atomic<size_t> nx(0);mutex mu;struct Best{db r=1e9,x1=0,x2=0,l1=0,l2=0,t=0;};Best best[5];long fail[5]={0,0,0,0,0},cnt[5]={0,0,0,0,0};vector<Best> bad;
  const char*nm[5]={"P, lam in (0,0.02]","P, lam in [0.02,5]","P, lam >= 1","N, lam in [0.02,5]","N, lam in (0,0.02]"};
  auto work=[&](){XA a;vector<db> tm,ab;for(;;){size_t i=nx++;if(i>=X.size())return;arrays(X[i],a);
      Best lb[5];long lf[5]={0,0,0,0,0},lc[5]={0,0,0,0,0};vector<Best> lbad;
      for(size_t k=0;k<L.size();k++){Out o;bool doN=!L[k].big&&(L[k].l1>0||X[i].x1<0.05);run(L[k],X[i],a,doN,o,tm,ab);
        int cP=L[k].big?2:L[k].l1==0?0:1,cN=L[k].l1==0?4:3;
        lc[cP]++;if(o.rP<lb[cP].r)lb[cP]=Best{o.rP,X[i].x1,X[i].x2,L[k].l1,L[k].l2,o.tatP};if(!(o.rP>0)){lf[cP]++;lbad.push_back(Best{o.rP,X[i].x1,X[i].x2,L[k].l1,L[k].l2,o.tatP});}
        if(doN){lc[cN]++;if(o.rN<lb[cN].r)lb[cN]=Best{o.rN,X[i].x1,X[i].x2,L[k].l1,L[k].l2,o.tatN};if(!(o.rN>0)){lf[cN]++;Best q{o.rN,X[i].x1,X[i].x2,L[k].l1,L[k].l2,o.tatN};q.r-=1000;lbad.push_back(q);}}}
      lock_guard<mutex> gd(mu);for(int c=0;c<5;c++){fail[c]+=lf[c];cnt[c]+=lc[c];if(lb[c].r<best[c].r)best[c]=lb[c];}for(auto&q:lbad)bad.push_back(q);}};
  vector<thread> th;for(int i=0;i<TH;i++)th.emplace_back(work);for(auto&t:th)t.join();
  for(int c=0;c<5;c++)printf("%-22s boxes %8ld not proved %6ld, smallest ratio %.4f at x [%.5g,%.5g] lam [%.6g,%.6g] t %.4g\n",nm[c],cnt[c],fail[c],best[c].r,best[c].x1,best[c].x2,best[c].l1,best[c].l2,best[c].t);
  sort(bad.begin(),bad.end(),[](const Best&a,const Best&b){return a.x1!=b.x1?a.x1<b.x1:a.l1<b.l1;});size_t m=0;
  for(auto&q:bad){if(m++<60)printf("  open %s x [%.6g,%.6g] lam [%.6g,%.6g] ratio %.4f t %.4g\n",q.r<-500?"N":"P",q.x1,q.x2,q.l1,q.l2,q.r<-500?q.r+1000:q.r,q.t);}
  bool all=fail[0]+fail[1]+fail[2]+fail[3]+fail[4]==0&&cnt[0]>0&&cnt[1]>0&&cnt[2]>0&&cnt[3]>0&&cnt[4]>0;
  printf(all?"CONFIRMED\n":"FAILED\n");return all?0:1;}
