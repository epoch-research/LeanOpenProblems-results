import numpy as np
p=3; d=5; q=3**5
W=3**np.arange(5,dtype=np.int64)
def co(x):return [(x//3**i)%3 for i in range(5)]
def en(a):return int(sum((t%3)*3**i for i,t in enumerate(a)))
def add(a,b):return en([(x+y)%3 for x,y in zip(co(a),co(b))])
def neg(a):return en([-x for x in co(a)])
def mul(a,b):
 ca,cb=co(a),co(b); cc=[0]*9
 for i in range(5):
  for j in range(5):cc[i+j]+=ca[i]*cb[j]
 # z^5=z+1 over F_3
 for k in range(8,4,-1):cc[k-5]+=cc[k];cc[k-4]+=cc[k]
 return en(cc[:5])
def pw(x,n):
 o=1
 while n:
  if n&1:o=mul(o,x)
  x=mul(x,x);n//=2
 return o
Add=np.array([[add(a,b) for b in range(q)] for a in range(q)],dtype=np.int16)
Mul=np.array([[mul(a,b) for b in range(q)] for a in range(q)],dtype=np.int16)
chi=np.zeros(q,dtype=np.int8)
for a in range(1,q):chi[a]=1 if pw(a,(q-1)//2)==1 else -1
g=[1,1,-1]; C=[sum(g[a]*g[(h-a)%3] for a in range(3)) for h in range(3)]
beta=gamma=None
for b in range(3,q):
 old={int(Add[a,Mul[r,b]]) for a in range(3) for r in range(3)}
 for c in range(3,q):
  if c in old:continue
  if all(chi[Add[1,Add[Mul[a,b],Mul[z,c]]]]==g[a] for a in range(3) for z in range(3)):
   beta,gamma=b,c;break
 if beta is not None:break
print('beta',beta,'gamma',gamma,'chi(-1)',chi[2], 'g*g',C)
assert beta is not None and chi[2]==-1
A=[]
for a in range(3):
 for b in range(3):
  t=int(Add[Mul[a,beta],Mul[b,gamma]])
  inv=pw(int(Add[1,t]),q-2)
  for xx in range(q):
   yy=int(Add[neg(t),Mul[Mul[xx,xx],inv]])
   A.append((*co(xx),*co(yy),a))
A=np.array(A,dtype=np.int16); assert len(set(map(tuple,A)))==len(A)
weights=3**np.arange(11,dtype=np.int64)
counts=np.zeros(3**11,dtype=np.int16)
for a in A:
 ids=(((A+a)%3)*weights).sum(axis=1)
 np.add.at(counts,ids,1)
U=np.arange(q); u2=Mul[U,U]; nu2=np.array([neg(int(z)) for z in u2],dtype=np.int16)
for a in range(3):
 expect=np.full((q,q),27,dtype=np.int16)
 for b in range(3):
  h=Add[Mul[a,beta],Mul[b,gamma]]
  vv=Add[U,h]
  val=Add[Mul[Add[2,h],vv][None,:],nu2[:,None]]
  expect+=3*C[a]*chi[val]
 actual=counts[a*q*q:(a+1)*q*q].reshape((q,q)).T
 assert np.array_equal(actual,expect)
print('tail sign search works; checked',3**11,'targets; mean',counts.mean(),'range',counts.min(),counts.max())
