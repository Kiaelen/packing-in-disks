"""Independent direct proof on one eight-site box. Only Python's standard library.
No imports from the interval search, the LP generator, or the existing proof library.
The input angles are bounded by tangents in local coordinates, after the quarter turns.
"""
from fractions import Fraction as F
from itertools import product
def require(ok):
    if not ok:raise ArithmeticError("failed inequality or data check")
R=F(1107,500)
H=F(1,2)
A=F(-27,100)
B=F(-28,100)
# id, lower x, upper x, lower y, upper y, tangent radius, quarter turn, frame
data=[
(1,1441,1463,-562,-526,13,0,0),
(2,572,590,441,457,8,-1,0),
(3,1482,1508,435,474,14,0,0),
(4,1623,1643,-18,18,14,2,B),
(5,1617,1635,60,143,32,1,A),
(7,543,559,314,350,0,-2,0),
(10,1542,1559,318,347,11,2,0),
(11,1116,1156,-1013,-969,14,2,B)]
# complex arithmetic on rational pairs
def J(z):return -z[1],z[0]
def plus(z,w):return z[0]+w[0],z[1]+w[1]
def scale(r,z):return r*z[0],r*z[1]
def dot(z,w):return z[0]*w[0]+z[1]*w[1]
def cmul(z,w):return dot(z,(w[0],-w[1])),z[0]*w[1]+z[1]*w[0]
def chord(t):return F(1-t*t,1+t*t),F(2*t,1+t*t)
def quarter(z,k):
    for _ in range(k%4):z=J(z)
    return z
def corner(i,a,b):return cmul(U[i],(a*H,b*H))
def axis(i,code):return scale(1 if code>0 else -1,quarter(U[i],abs(code)-1))
U={};D={};verts={};middle={};variables={}
for i,x,X,y,Y,d,q,t in data:
    require(i not in U and x<=X and y<=Y)
    U[i]=chord(t);D[i]=F(d,1000)
    vertices=[quarter((F(a,1000),F(b,1000)),q) for a,b in product((x,X),(y,Y))]
    verts[i]=[cmul(U[i],z) for z in vertices]
    middle[i]=scale(H,plus(verts[i][0],verts[i][-1]))
    variables[i]=[(min(v),max(v)) for v in zip(*vertices)]+[(-D[i],D[i])]
    require(dot(U[i],U[i])==1 and 0<=D[i]<H)
def extent(i,n,c=(0,0)):
    v=[dot(plus(z,c),n) for z in verts[i]]
    return min(v),max(v)
def check_projection(i,j,n,c=(0,0)):
    # Independent vertex extremes for R_{delta_j-delta_i}(Y_j+c)-Y_i.
    u=D[i]+D[j]
    a,b=extent(i,n)
    X=extent(j,n,c)
    Y=extent(j,J(n),c)
    p=[co*x-si*y for co,si,x,y in product((1-H*u*u,1),(-u,u),X,Y)]
    return min(p)-b,max(p)-a

walls=[(1,1,-1,0,75),(3,1,1,0,35),(10,-1,-1,1,72),(11,-1,1,-1,47)]
flat=[(2,1,1,43,104),(3,1,-2,35,43),(7,2,1,12,135),(10,7,1,20,127),(11,4,-2,25,44)]
tilted=[(5,3,1,-1,1,82),(10,4,2,1,-1,80),(5,11,-1,1,1,76)]
def prepare():
    plane=[]
    for i,a,b,e,w in walls:
        c=corner(i,a,b)
        y=plus(middle[i],c)
        n=plus(y,scale(F(e,100),J(y)))
        # 2 n.p <= |n|^2 + |p|^2 for a disk corner p. No square roots.
        plane.append((i,n,c,H*(R*R+dot(n,n)),w))
    aligned=[]
    for i,j,k,wp,wm in flat:
        n=axis(i,k)
        require(n==axis(j,k))
        for r,s,m in [(i,j,n),(j,i,scale(-1,n))]:
            require(check_projection(r,s,m)[0]>-1)
            l,h=check_projection(r,s,J(m))
            require(-1<l<=h<1)
        t=max(D[i],D[j])
        g=t if i!=7 and j!=7 else H*t
        ell=1/(1+t*t)
        def coeff(sign):
            a=H+extent(i,scale(sign,J(n)))[0]+g*min(0,-extent(i,n)[1]-H)
            b=H+extent(j,scale(sign,J(n)))[0]+g*min(0,extent(j,n)[0]-H)
            return min(a,b,a*ell,b*ell)
        p,m=coeff(1),coeff(-1)
        require(p+m>=0)
        aligned.append((i,j,n,wp,wm,p,m))
    oblique=[]
    for i,j,k,a,b,w in tilted:
        n,c=axis(i,k),corner(j,a,b)
        require(check_projection(i,j,n,c)[0]>-H)
        l,h=check_projection(i,j,J(n),c)
        require(-H<l<=h<H)
        require(extent(j,n,c)[0]>0)
        l,h=extent(j,J(n),c)
        S=D[i]+D[j]
        loss=S*max(D[i],D[j])**2*max(abs(l),abs(h))
        oblique.append((i,j,n,c,S,h,loss,w))
    return plane,aligned,oblique
def evaluate(positions,prepared):
    plane,aligned,oblique=prepared
    z={i:cmul(U[i],positions[i][:2]) for i in U}
    total=F(0)
    for i,n,c,v,w in plane:
        total+=w*(v-dot(n,plus(z[i],c)))
    for i,j,n,wp,wm,p,m in aligned:
        gap=dot(n,z[j])-dot(n,z[i])-1
        d=positions[j][2]-positions[i][2]
        total+=wp*(gap-p*d)+wm*(gap+m*d)
    for i,j,n,c,S,h,loss,w in oblique:
        point=plus(z[j],c)
        d=positions[j][2]-positions[i][2]
        # X > 0, so drop X*(1-cos(phi)). Use (S-d)*(h-P) >= 0.
        X=dot(n,point);P=dot(J(n),point)
        total+=w*(X-dot(n,z[i])-H-S*(P-h)-h*d+loss)
    return total
def verify():
    prepared=prepare()
    base={i:[l for l,h in variables[i]] for i in U}
    top=evaluate(base,prepared)
    for i in U:
        for k,(l,h) in enumerate(variables[i]):
            base[i][k]=h
            right=evaluate(base,prepared)
            if right>top:top=right
            else:base[i][k]=l
    require(top==evaluate(base,prepared))
    print("Sum of weighted slacks is at most",F((top*10**10).__ceil__(),10**10))
    require(top<0)
    print("PASS simplified rational eight-site exclusion")
    return top
if __name__=="__main__":verify()
