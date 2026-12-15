\\ Numerical check of the independently derived Euler product in Erdos975Research.md.
\\ The displayed tail bound is rigorous given exact factor classification, but
\\ PARI floating-point display is a numerical sanity check, not a proof artifact.
\\ Run: gp -fq Submission/erdos975_cubic_euler.gp
\\ Field is Q(alpha), alpha^3-alpha-1=0; its field discriminant is -23.
\p 50
P=x^3-x-1;
alpha=polrootsreal(P)[1];
res=2*Pi*log(alpha)/sqrt(23);
B=2000000;
H=1.;
forprime(p=2,B, \
  if(p==23, H*=1-2/p^2+1/p^3, \
    r=#polrootsmod(P,p); \
    if(r==0, H*=1-1/p^3, \
      if(r==1, H*=1-1/p^2, \
        if(r==3, H*=1-3/p^2+2/p^3, error("unexpected splitting"))))));
tail=3/(B*(1-3/(B+1)^2));
print("alpha = ",alpha);
print("zeta residue = ",res);
print("truncated C = ",res*H);
print("tail bounded C interval, numerically = [",res*H*exp(-tail),", ",res*H,"]");
quit
