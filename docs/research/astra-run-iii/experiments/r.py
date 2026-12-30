import math
from math import sin,cos,pi,sqrt
for n in list(range(4,25))+[30,35,40,50,70,100,200,500,1000]:
 g=2*sin(pi/(2*n))**2
 a=lambda m: sin(m*pi/(2*n))/m
 b=lambda m: a(m)-a(m+2)
 ratio=lambda m: (((m-2)*b(m-2)**2 if m>2 else 0)+((m+2)*b(m)**2 if m<n-1 else 0))/(4*m*a(m)**2*g)
 penalty=lambda m: (sqrt(1+2/(4*m-2))+2/sqrt(4*m-2))**2+1
 rat2=lambda m: (((m-2)*penalty(m-2)*b(m-2)**2 if m>2 else 0)+((m+2)*penalty(m)*b(m)**2 if m<n-1 else 0))/(4*m*a(m)**2*g)
 print(n,max((ratio(m),m) for m in range(n-1,0,-2)),max((rat2(m),m) for m in range(n-1,0,-2)))
