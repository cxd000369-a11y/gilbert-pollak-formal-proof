"""Targeted editorial checks for GP-178. Not a search or a formal GP proof."""
from collections import Counter
from fractions import Fraction as F
import json
def require(value):
    if not value:raise ValueError('mismatch')
def face_sides(rot):
    # Cyclic neighbors in their plane order. Follow the left-hand side.
    pairs={(x,y) for x,around in rot.items() for y in around}
    require(all((v,u) in pairs for u,v in pairs))
    ans=[]
    while pairs:
        a=b=min(pairs)
        walk=[]
        while True:
            u,v=b
            pairs.remove(b)
            walk.append(u)
            ring=rot[v]
            b=(v,ring[ring.index(u)-1])
            if b==a:break
        ans.append(walk)
    return ans
# A rectangle with a collinear vertex 1 and an interior pendant edge 1--5.
rot={0:[1,4],1:[2,5,0],2:[3,1],3:[4,2],4:[0,3],5:[1]}
walks=face_sides(rot)
require(sorted(map(len,walks))==[5,7])
require(len(set(max(walks,key=len)))==6)
# Explicit excluded case: a single edge has one face of length two.
require(list(map(len,face_sides({0:[1],1:[0]})))==[2])
# The square expansion in Lemma 2.2 has degree <=2 separately in t,r,L.
# Matching three distinct values per variable checks polynomial coefficients.
grid=0
for t in (F(0),F(1,3),F(1)):
    for r in (0,1,2):
        for L in (3,4,5):
            a=16*((1-t)*r*r+t*t*L*L)-12*(r+t*(L-r)/2)**2
            b=(2*r-(r+3*L)*t)**2+4*(L*L-r*r)*t*t
            require(a==b)
            grid+=1
require(1-F(3,4)==F(1,2)**2)
# Check signs of (14) as an identity of formal coefficients on a four-leaf
# rooted tree. Leaves are 2,3,4,5. Vertex 0 is root. Vertex 1 is nonroot.
children={0:[1,2,3],1:[4,5]}
coeff=Counter()
for x,ch in children.items():
    for y in ch:
        coeff['length',x,y]+=1
        coeff['p',y,y]-=1
        coeff['p',y,x]+=1
    coeff['p',x,x]+=1
    for y in ch:coeff['p',y,x]-=1
want=Counter({('length',x,y):1 for x,ch in children.items() for y in ch})
want['p',0,0]=1
for leaf in (2,3,4,5):want['p',leaf,leaf]=-1
require({k:v for k,v in coeff.items() if v}==dict(want))
print(json.dumps(dict(square_grid=grid,transverse_square='1/4',
        facial_walks=walks,face_degrees=sorted(map(len,walks)),single_edge_degree=2,
        residual_leaves=4,root_coefficient=coeff['p',0,0],
        leaf_coefficients=[coeff['p',x,x] for x in range(2,6)],
        coefficient_identity=True),indent=2))
