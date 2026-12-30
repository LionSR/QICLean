import math, numpy as np, sys
def simulate(k,mu,theta=None):
 rho=1-mu
 I=np.arange(2-k%2,k+1,2,dtype=float)
 t=math.pi/(2*(k+1)) if theta is None else theta
 g=2*math.sin(t)**2
 L=np.empty_like(I);L[0]=I[0]
 for j in range(1,len(I)):
  L[j]=2+rho*L[j-1]/(rho+mu*L[j-1])
 V=rho+mu*L
 c=L/V; r=rho/V; D0=c*L
 w=np.cos((I-1)*t); wstep=np.cos((I+1)*t); wstep[-1]=0
 a=(w-r*wstep)/c; B=a[:-1]-a[1:]
 U=np.dot(a*a,D0)
 C=rho/2*c[:-1]*L[1:]
 check=(rho*g*U-a[-1]**2*r[-1]*L[-1]-np.dot(B*B,C))/(rho*g*U)
 d=V[1:]-1
 chi=1-d+(6+2*d**2+8*np.sqrt(I[:-1]))/(4*I[:-1]-2)
 M0=np.zeros_like(I)
 p=B*B/4*c[:-1]*c[1:]/r[:-1]
 # residual = cost on first variation Y_i=1, all others zero
 budget=np.zeros_like(I);cost=np.zeros_like(I)
 # M_i = r_i^2 Mprev + c_i^2 Y_i
 # delta C term linearly in D_i=M_i-Mprev, M_i and Y_i, Y'=Y_i+1
 # desired rho g (M_i-Mprev)+mu a_k^2 M_k
 coefD=rho*g*a*a
 coefD[1:]-=p*V[1:]/c[1:]**2;coefD[:-1]-=p*V[1:]*r[:-1]**2/c[:-1]**2
 coefM=coefD.copy(); coefM[:-1]-=coefD[1:]; coefM[-1]+=mu*a[-1]**2
 coefM[:-1]-=4*d*mu*p/c[1:]
 coefY=np.zeros_like(I); coefY[1:]+=p*chi;coefY[:-1]+=p*chi
 acc=coefM.copy()
 for j in range(len(I)-2,-1,-1): acc[j]+=r[j+1]**2*acc[j+1]
 good=acc*c*c
 deficit=good-coefY
 norm=rho*g*a**2*c**2
 return locals()
if __name__=='__main__':
 for k in [3,4,5,6,7,8,10,16,24,32,64,128,256,512,1024]:
  stats=[]
  for mu in [0,1/k**2,10/k**2,1/k,0.01,.05,.1,.2,.4,.6,.8,.95,.999]:
   if mu>=1:continue
   z=simulate(k,mu)
   vals=z['deficit']/z['norm'];arg=np.argmin(vals);wmin=vals[arg]
   stats.append(('%5.2f' if abs(wmin)<100 else '%5.0f')%wmin)
   if abs(z['check'])>1e-4 or min(z['B'])<=0: print('err',k,mu,z['check'],min(z['B']))
  print('%4d '%k+' '.join(stats))
