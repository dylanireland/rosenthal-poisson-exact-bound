// Independent check of tangent.cpp and tangent_large.cpp, with other formulas and other boxes.
// Differences: constants at l = 1 are enclosed with p as an interval (no monotonicity in p used);
// E_ll uses the regrouped series  L'' = e^-l sum_j l^j/j! [ ((y^2-j)/l^2) g(y) - (2y/l) g'(y) + g''(y) ], y = j-l;
// other starting grid, boxes split in four; libm allowance 1e-15 relative; shorter series with its own tail.
//   tan_check A pa pb la lb   E/l > 0 on the box      tan_check B pa pb la lb   E_ll > 0 on the box
//   tan_check pt p l          enclosures of E/l and E_ll at a point
//   tan_check C L n           part C constants on n slices of p
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <algorithm>
struct V{double a,b;};
static double Dn(double x){return nextafter(x,-INFINITY);} static double Up(double x){return nextafter(x,INFINITY);}
static V P(double x){return {x,x};}
static V operator+(V x,V y){return {Dn(x.a+y.a),Up(x.b+y.b)};}
static V operator-(V x,V y){return {Dn(x.a-y.b),Up(x.b-y.a)};}
static V operator*(V x,V y){double c[4]={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b}; double lo=c[0],hi=c[0];
  for(int i=1;i<4;i++){lo=std::min(lo,c[i]);hi=std::max(hi,c[i]);} return {Dn(lo),Up(hi)};}
static V operator/(V x,V y){ if(!(y.a>0)){fprintf(stderr,"bad division\n");exit(3);} V r={Dn(1/y.b),Up(1/y.a)}; return x*r; }
static const double EPS=1e-15;
static V ex(V x){double lo=exp(x.a),hi=exp(x.b); return {std::max(0.0,lo-lo*EPS-1e-300),hi+hi*EPS+1e-300};}
static V lg(V x){ if(!(x.a>0)){fprintf(stderr,"bad log\n");exit(3);} double lo=log(x.a),hi=log(x.b);
  return {lo-fabs(lo)*EPS-1e-300,hi+fabs(hi)*EPS+1e-300};}
static V hul(V x,V y){return {std::min(x.a,y.a),std::max(x.b,y.b)};}
static V av(V y){ if(y.a>=0) return y; if(y.b<=0) return {-y.b,-y.a}; return {0,std::max(-y.a,y.b)}; }
// u^q, u >= 0, q > 0
static V pw(V u,V q){ if(u.b<=0) return P(0); if(u.a<=0){ V t=ex(q*lg(P(u.b))); return {0,t.b}; } return ex(q*lg(u)); }
// u^q ln u, u >= 0, q > 0
static V hl(V u,V q){
  if(u.b<=0) return P(0);
  if(u.a>=1){ V l1=lg(P(u.a)), l2=lg(P(u.b)); return {(ex(P(q.a)*l1)*l1).a,(ex(P(q.b)*l2)*l2).b}; }
  if(u.b<=1){ double fl=(P(-1)/(ex(P(1))*P(q.a))).a;   // global least value of u^q ln u on (0,1] for q >= q.a
    if(u.a<=0){ if(u.b<ex(P(-1)/P(q.a)).a){ V lb=lg(P(u.b)); return {(ex(P(q.a)*lb)*lb).a,0}; } return {fl,0}; }  // decreasing in u below exp(-1/q)
    V lu=lg(u); double lo=(ex(P(q.a)*lu)*lu).a, hi=(ex(P(q.b)*lu)*lu).b;   // increasing in q since ln u <= 0
    return {std::max(lo,fl),std::min(hi,0.0)}; }
  return hul(hl({u.a,1},q),hl({1,u.b},q));
}
struct K{V b,ad,bd;};
static K con(V p){ V e1=ex(P(-1)); V Phi=P(1), dPhi=p, L=P(0), dL=P(1), w=P(1);
  for(int k=2;k<=40;k++){ w=w/P(k); V x=P(k-1), x1=P(k); V lx=(k>2)?lg(x):P(0), lx1=lg(x1);
    V f=ex(p*lx), f1=ex(p*lx1), fm=ex((p-P(1))*lx);
    Phi=Phi+w*f; dPhi=dPhi+w*(f1-f-p*fm); L=L+w*(f*lx); dL=dL+w*(f1*lx1-f*lx-fm*(p*lx+P(1))); }
  V t={0,1e-30}; Phi=e1*(Phi+t); dPhi=e1*(dPhi+t); L=e1*(L+t); dL=e1*(dL+t);
  V m=p-P(2); K k; k.b=P(2)*(dPhi-Phi)/m; k.bd=P(2)*(dL-L)/m-P(2)*(dPhi-Phi)/(m*m); k.ad=L-k.bd; return k; }
static V encA(V p,V l){ K k=con(p); V q=p/P(2)-P(1);
  V t2=pw(l,q)*k.bd+(k.b/P(2))*hl(l,q);
  int N=2*(int)ceil(l.b)+40; V S=hl(l,p-P(1)), r=P(1);
  for(int j=1;j<=N;j++){ if(j>1) r=r*l/P(j); S=S+r*hl(av(P(j)-l),p); }
  double tail=3.0*r.b*(l.b/(N+1))*pow((double)(N+1),6)*1.001; S=S+V{0,tail};
  return k.ad+t2-ex(P(0)-l)*S; }
static V encB(V p,V l){ K k=con(p); V s=p/P(2); V ll=lg(l), lq=ex((s-P(2))*ll);
  V A=lq*(s*(s-P(1))*k.bd+(p-P(1))*k.b/P(2))+(k.b/P(2))*s*(s-P(1))*lq*ll;
  V S=P(0), w=P(1), l2=l*l;
  for(int j=0;j<=50;j++){ if(j>0) w=w*l/P(j); V u=av(P(j)-l);
    V hp=hl(u,p), up=pw(u,p), h2=hl(u,p-P(2)), u2=pw(u,p-P(2));
    S=S+w*(((u*u-P(j))/l2)*hp-(P(2)/l)*(p*hp+up)+p*(p-P(1))*h2+(P(2)*p-P(1))*u2); }
  S=S+V{-1e-30,1e-30};
  return A-ex(P(0)-l)*S; }
int main(int argc,char**argv){
  if(argc<4) return 2;
  if(argv[1][0]=='C'){ // part C: W > 0, a' > 0 and b' > (ln 5 / 2) Kinf on n slices of [4,5], for l >= Lc
    double Lc=atof(argv[2]); int n=atoi(argv[3]); double wm=1e9, am=1e9, gm=1e9; V l5=lg(P(5)), lL=lg(P(Lc));
    V c1=P(1)/(P(3)*P(Lc)), c2=P(5)/(P(3)*P(Lc))+P(1)/(P(15)*P(Lc)*P(Lc));
    for(int i=0;i<n;i++){ V p={4+(double)i/n,4+(double)(i+1)/n}; K k=con(p); V t=(p-P(4))/P(2), Ki=P(3)*ex(t*l5);
      V c=c1+t*(c2-c1); V W=k.bd-(Ki*(P(1)+c)/P(2))*(l5+c2)-(Ki/P(2))*c*lL;
      wm=std::min(wm,W.a); am=std::min(am,k.ad.a); gm=std::min(gm,(k.bd-l5*Ki/P(2)).a); }
    printf("C L=%g slices %d least W %g least a' %g least b'-(ln5/2)Kinf %g %s\n",Lc,n,wm,am,gm,(wm>0&&am>0&&gm>0)?"OK":"FAIL"); return 0; }
  if(argv[1][0]=='p'){ V p=P(atof(argv[2])), l=P(atof(argv[3])); V a=encA(p,l), b={0,0}; if(l.a>=0.3&&l.b<=3) b=encB(p,l);
    printf("%.17g %.17g %.17g %.17g\n",a.a,a.b,b.a,b.b); return 0; }
  char md=argv[1][0]; double pa=atof(argv[2]),pb=atof(argv[3]),la=atof(argv[4]),lb=atof(argv[5]);
  struct B{double p1,p2,l1,l2;}; std::vector<B> st; long n=0; double mn=1e9;
  int np=std::max(1,(int)ceil((pb-pa)*10)), nl=std::max(1,(int)ceil((lb-la)*3));
  std::vector<double> gp(np+1), gl(nl+1);
  for(int i=0;i<=np;i++) gp[i]=(i==np)?pb:pa+(pb-pa)*i/np; for(int j=0;j<=nl;j++) gl[j]=(j==nl)?lb:la+(lb-la)*j/nl;
  for(int i=0;i<np;i++)for(int j=0;j<nl;j++) st.push_back({gp[i],gp[i+1],gl[j],gl[j+1]});
  while(!st.empty()){ B b=st.back(); st.pop_back(); n++;
    if((n&255)==0 && clock()/CLOCKS_PER_SEC>235){ printf("TIME %c [%g,%g]x[%g,%g] at p=%.6f l=%.6f widths %g %g boxes %ld left %zu\n",md,pa,pb,la,lb,b.p1,b.l1,b.p2-b.p1,b.l2-b.l1,n,st.size()); return 1; }
    V r=(md=='B')?encB({b.p1,b.p2},{b.l1,b.l2}):encA({b.p1,b.p2},{b.l1,b.l2});
    if(r.a>0){ mn=std::min(mn,r.a); continue; }
    if(r.b<0){ printf("NEGATIVE %c box p=[%.12g,%.12g] l=[%.12g,%.12g] upper %g\n",md,b.p1,b.p2,b.l1,b.l2,r.b); return 1; }
    if(b.p2-b.p1<1e-7&&b.l2-b.l1<1e-7){ printf("FAIL %c p=%.9f l=%.9f low %g\n",md,b.p1,b.l1,r.a); return 1; }
    double pm=(b.p1+b.p2)/2, lm=(b.l1+b.l2)/2;
    st.push_back({b.p1,pm,b.l1,lm}); st.push_back({pm,b.p2,b.l1,lm}); st.push_back({b.p1,pm,lm,b.l2}); st.push_back({pm,b.p2,lm,b.l2}); }
  printf("OK %c p in [%g,%g] l in [%g,%g] boxes %ld least lower bound %g\n",md,pa,pb,la,lb,n,mn); return 0; }
