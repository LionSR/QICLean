from math import *
tau=lambda m: 2+(3+4*sqrt(m))/(2*m-1)
for m in list(range(1,26))+[30,40,50,70,100,200,500,1000]:
 t=pi/(2*(m+3))
 u=pi/(2*(m+1))
 L=(m-2)*tau(m-2)*m*m if m>2 else 0
 R=(m+2)*tau(m)*(m+1)**2
 print(m,round((L+R)/(2*m)*(4*t*t/(sin(t)*pi**2))**2,6),round(L/(2*m)*(4*u*u/(sin(u)*pi**2))**2,6))
