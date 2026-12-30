import math
for k in [2,3,4,5,6,7,8,9,10,12,16,20,24,32,48,64,128,256,512,1024,2048]:
 t=math.pi/(2*(k+1))
 I=list(range(2-k%2,k+1,2)); a={m:math.sin(m*t)/m for m in I}; g=2*math.sin(t)**2
 D={m:m**2 for m in I}
 U=sum(a[m]**2*D[m] for m in I)
 E=k*(k-1)*a[k]**2-sum((a[m]**2-a[m+2]**2)*m*(m+2)/2 for m in I[:-1])
 Z=sum((m+2)/2*(2 if m==1 else 1.25)*(a[m]-a[m+2])**2*m*m for m in I[:-1])
 print('%4d E=%8.5f Z=%8.5f E-Z=%8.5f T=%8.5f'%(k,E,Z,E-Z,E-Z-2*a[k]**2*k))
