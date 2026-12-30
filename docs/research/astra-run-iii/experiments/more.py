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
 l=r[:-1]/c[:-1]; t1=1/c[1:]; A=l+t1
 chi=1+np.sqrt(2/(2*I[:-1]-1))
 chi=chi**2+0.5/(I[:-1]-.5) + 1
 # Z ≤ (sqrt(Y+2F)+2sqrt F)^2; Y≥(4m-2)F
 chi=1+(np.sqrt(1+2/(4*I[:-1]-2))+2/np.sqrt(4*I[:-1]-2))**2
 p=B*B/A**2
 coefD=rho*g*a*a
 coefM=coefD.copy(); coefM[:-1]-=coefD[1:]; coefM[-1]+=mu*a[-1]**2
 coefM[:-1]+=mu*A*(2+l-t1)*p
 coefY=np.zeros_like(I); coefY[1:]+=p*(chi+np.maximum(0,l*l-t1*t1)/(2*(t1-mu)));coefY[:-1]+=p*(chi+l/2)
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
