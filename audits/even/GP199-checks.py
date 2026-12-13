"""Independent exact checks for GP 199. Run with Python 3.12 and SymPy 1.14.
python3 GP199-checks.py [--source 199.md --deps deps.md]
No network calls. Without arguments this checks the mathematics only.
All test cases are supplemental. The proof is in GP199-review.md.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Fr
from textwrap import indent
import platform, sympy
if not __debug__:
    raise RuntimeError("Do not use -O or PYTHONOPTIMIZE")

def inputs():
    parser=argparse.ArgumentParser()
    parser.add_argument('--source',type=Path)
    parser.add_argument('--deps',type=Path)
    args=parser.parse_args()
    print('Python',platform.python_version(),'SymPy',sympy.__version__)
    for path,n,digest in [(args.source,91865,"6fa5711b058d337f279ca2765b7fa082d5fd340759137b715c3663d0bcdf37bc"),
                          (args.deps,6632,"29bc404fd5173c124febe9fcdc3eff448cee7c8ba86ab2e9bb8ec98932adc2a0")]:
        if path is None: continue
        data=path.read_bytes()
        assert sha256(data).hexdigest()==digest and len(data)==n
        print("verified",n,digest)

def ancestors():
    # Compute the *actual* bottlenecks on the four collinear terminals.
    points=[0,1,3,7]
    V=range(len(points))
    W=[[abs(a-b) for a in points] for b in points]
    for k in V:
        for i in V:
            for j in V:
                W[i][j]=min(W[i][j],max(W[i][k],W[k][j]))
    assert W==[[0,1,2,4],[1,0,2,4],[2,2,0,4],[4,4,4,0]]
    h=[1,2,4]; sq=[Fr(4,5),Fr(3),Fr(15)]
    assert all(sq[i]>=Fr(3,4)*h[i]**2 for i in range(3))
    def test(i,j):
        return sq[i]/(h[i]**2)+sq[j]/(4*h[j]**2-h[i]**2)
    assert test(0,1)==test(1,2)==1 and test(0,2)==Fr(109,105)>1
    print('parent-only negative control:',test(0,1),test(1,2),test(0,2))

def parameter_control():
    # Independent appendix test of the rejected h=D/d and the chosen h=1+2c.
    from sympy import Rational as F, symbols, sqrt, diff, simplify
    rt=sqrt(3); q=rt/2
    c=symbols("c",real=True)
    k=symbols("k",real=True)
    v=1/sqrt(1-4*c)
    H=q*v; L=sqrt(H**2+F(1,4)); beta=q*L/(2*H)
    gamma=sqrt(1-beta**2); ell=4*(gamma+2*q*L)
    R=rt*(1+7*c/6); u=1/(2*H)
    d=rt*H-F(1,2); D=R*H-F(1,2)
    def E(h):
        b=R+(h-1)*u
        return 2*ell*(h*gamma-beta*b)+4-h*h-b*b
    assert simplify(E(1+k*c).subs(c,0))==0
    assert simplify(diff(E(1+k*c),c).subs(c,0)-8*(k-2))==0
    test=(1-F(20,21)**2)/4
    for name,h,lo,hi in [('old',D/d,-25315,-25314),('chosen',1+2*c,33345,33346)]:
        def positive(ex):
            assert simplify(ex.subs(c,test)).is_positive is True
        positive(2*D-h)
        positive(7-2*D+h)
        positive(2*D-1)
        positive(2*D-h-2+1/d)
        positive(E(h)-F(lo,10**6))
        positive(F(hi,10**6)-E(h))
        print(name,'squared slack in',lo,hi,'times 1e-6')
    print('appendix derivative = 8*(k-2)')


def local_table():
    """接续 199 引理 7、8、9 与第 14 页示例的精确复核。Python 3.9+，无第三方依赖。
    运行时不要使用 -O。检查的是已在纸面推出的仿射候选和局部离散规则，
    不替代从原式化简到这些候选、从局部到全链或全局网络的数学证明。
    """
    from fractions import Fraction as F
    from itertools import product

    if not __debug__:
        raise RuntimeError("请启用 assert 并去掉 -O")


    def edge_checks():
        # 六个非负坐标 J-J', J', P-P', P', v-P-J, 1-v 之和为一。
        # 逐顶点比较每个仿射候选与同一目标。后两行 P=P'=0。
        count = 0
        for mode in ("AC_near_A", "AC_near_C", "AB_near_A"):
            for j in range(6):
                if mode != "AC_near_A" and j in (2, 3):
                    continue
                r = [F(int(i == j)) for i in range(6)]
                J, Jp, P, Pp = r[0]+r[1], r[1], r[2]+r[3], r[3]
                v = 1-r[5]
                t = (1-v)/2
                if mode == "AC_near_A":
                    near, far = 0, 2
                    f = (1-t, 0, t)
                    g = (t+P, v-P, 1-t)
                    rows = ((J, Jp, (1, -1, -1)), (P, Pp, (0, 0, -1)))
                    attaining = (2, 1)
                elif mode == "AC_near_C":
                    near, far = 2, 0
                    f = (t, 0, 1-t)
                    g = (1-t, v, t)
                    rows = ((J, Jp, (-1, -1, 1)),)
                    attaining = (0, 1)
                else:
                    near, far = 0, 1
                    f = (1-t, t, 0)
                    g = (t, 1-t, v)
                    rows = ((J, Jp, (1, -1, -1)),)
                    attaining = (2, 1)
                M = v-Pp-Jp
                assert M >= 0
                candidates = {}
                for l in range(3):
                    wp = sum(w for w, b, s in rows if s[l] == 1)
                    wm = sum(w for w, b, s in rows if s[l] == -1)
                    V = sum(b*abs(s[l]) for w, b, s in rows)
                    Z = sum(b*s[l] for w, b, s in rows)
                    candidates[l, 0] = f[l]-g[l]+wm-V
                    candidates[l, 1] = g[l]-f[l]+wp-V
                    expected = (1-t)*(l == near)+t*(l == far)
                    assert f[l] == expected
                    # 只占一个底角时，必拆分包含双底角的类。
                    if mode == "AC_near_A" and l in (0, 1) and Pp != P:
                        continue
                    assert g[l]+Z == expected+(1-2*(l == near))*M
                assert candidates[attaining] == M
                assert all(z <= M for z in candidates.values())
                count += 1
        return count


    def partitions():
        # J 遇见的组集合可取任何包含 I 对应角组的超集。
        # 被拆分的组恰为集合中的组且集合至少含两组。
        groups = set(range(3))
        hit_sets = [{j for j in groups if mask & (1 << j)} for mask in range(1, 8)]
        n = 0
        for occupied, odd in product(product(range(3), repeat=3), [set(), {0, 1}, {0, 2}, {1, 2}]):
            for I in ({0}, {1}, {2}, {0, 1}):
                forced = {occupied[j] for j in I}
                for hit in hit_sets:
                    if not forced <= hit:
                        continue
                    n += 1
                    b = [int(g in hit and len(hit) >= 2) for g in range(3)]
                    tri = int(len(hit) == 3)
                    size = [occupied.count(g) for g in range(3)]
                    if max(size) == 1:
                        sigma = [1 if I == {j} else -1 if j not in I else 0 for j in range(3)]
                        z = sum(b[g]*sigma[j] for j, g in enumerate(occupied) if g in odd)
                        # 单角方向为偶，由基本式的两倍方向余量单独支付。
                        cover = 2 if len(I) == 1 and odd and not forced & odd else 0
                        assert z + cover >= -tri
                    elif max(size) == 2:
                        a, c, d = (size.index(k) for k in (1, 2, 0))
                        j = occupied.index(a)
                        s = 1 if I == {j} else -1 if j not in I else 0
                        if not odd:
                            z = 0
                        elif d not in odd:
                            z = (b[a]-b[c])*s
                            assert z >= 0
                        elif a in odd:
                            z = b[a]*s+int(s == -1)-abs(s)*b[d]
                        else:
                            z = -b[c]*s+int(s == 1)-abs(s)*b[d]
                        assert z >= -tri
                    else:
                        a = size.index(3)
                        if a in odd:
                            d, = odd - {a}
                            assert b[a] >= b[d]
        return n


    def constants():
        # r=u², 升幂排列。核对 β²-rγ²=c(2+c)/3 的系数。
        bsq = [F(3, 16), F(3, 16), F(0)]
        gsq = [1-bsq[0], -bsq[1]]
        lhs = [bsq[0], bsq[1]-gsq[0], -gsq[1]]
        a, b = F(1, 4), F(-3, 4)
        assert lhs == [a*(2+a)/3, b*(2+2*a)/3, b*b/3]
        assert F(13, 48) < F(25, 48)**2
        assert F(25, 48)*(4+F(7, 3))*F(3, 2) == F(475, 96) < 5
        # 第 14 页末示例。单位 q 计 H、ℬ，重心数乘十一。
        x, y, z = 8, 2, 1
        d = D = 2
        m = min(x, y)
        ga = max(0, y-D*z, min(D*z-y, x), z-y+(1-F(1, d))*m)
        fb = min(11-x+d*z, 11-z+F(x, D), 3*y)
        gc = abs(x-y)
        omega = max(0, x-y-z)-max(0, x-y-D*z)
        assert (ga, fb, gc, omega) == (0, 5, 6, 1)
        H = F(5, 3)
        residual = 4*(4+H)*(H-1)*F(3, 4)/22+F(ga+fb+gc-omega, 11)-1
        assert residual == F(14, 33)
        return residual


    if __name__ == "__main__":
        print("edge simplex vertices =", edge_checks())
        print("partition incidence cases =", partitions())
        print("growth polynomial and rational constants OK, example residual =", constants())


def slopes():
    #!/usr/bin/env python3
    """接续 199，斜率链的精确代数辅助校验。
    运行 python3 verify_slopes_199.py，使用 SymPy（测试版本 1.14.0）。
    所有小数均按十进制有理数读取。不采样，不调用网络。
    本脚本只校验恒等式和常数。适用域、分片覆盖、单调性及几何推导见独立报告。
    """
    from sympy import Matrix, Rational as Q, sqrt, symbols, diff, simplify, expand
    rt = sqrt(3)
    q = rt/2
    parts = {}
    def zero(expr):
        val = simplify(expr)
        if val != 0:
            raise ArithmeticError((part,expr,val))
        parts[part]=parts.get(part,0)+1
    def pos(expr):
        val = simplify(expr)
        if val.is_positive is not True:
            raise ArithmeticError((part,expr,val))
        parts[part]=parts.get(part,0)+1
    def vec(a,b):
        return Matrix([a,b])
    def same(V,W):
        for x,y in zip(V,W):
            zero(x-y)

    part='11–12 gradients'
    a,b,P,V,A,B,u,c,s,H,T=symbols('a b P V alpha beta u c s H T', positive=True)
    # s/H=2u, tau_L=2 beta H
    for raw,goal in [
     ((s*(A-a)+H*B-s*A/2,s*b+H*B-s*A/2,H*V),(-A+a+b,-B+u*(a-b)+V)),
     ((s*a+H*P,s*b+H*P,H*(2*B-V)),(b-a,2*B-P-u*(a+b)-V)),
     ((s*a+H*P,s*b+H*P,H*V),(b-a,V-P-u*(a+b))) ]:
        l,r,top=raw
        same(vec((r-l)/s,((top-(l+r)/2)/H).subs(s,2*u*H)),vec(*goal))
    R=rt*(1+7*c/6)
    e=2*c
    d=rt/(2*u)-Q(1,2)
    D=R/(2*u)-Q(1,2)
    x,y,z=vec(-1,-u),vec(1,-u),vec(0,2*u)
    same(-y+d*z,vec(-1,rt))
    same(-z+y/D,vec(1,-R)/D)
    same(y-D*z,vec(1,-R))
    same(D*z-(1+e)*y,vec(-1-e,R+e*u))
    same(z-y+(1-1/d)*y,vec(-1,rt)/d)
    same(z-y+(1-1/d)*x,vec(-2+1/d,rt/d))
    same((2*D+1)*z,vec(0,2*R))
    for sg,m in [(1,y),(-1,x)]:
        same(-sg*(x-y)+e*m,vec(sg*(2+e),-u*e))
        same(sg*(x-y)+e*d*z,vec(-2*sg,2*e*d*u))
        same(sg*(x-y)+e*m,vec(-sg*(2-e),-u*e))

    part='13 fixed lower node'
    L,t,v,w,h,zeta=symbols('L t v w h zeta',positive=True)
    def hgt(x,y):
        return sqrt(y*y-x*x/4)
    def rawD(x,y,tau2):
        h0=hgt(x,y)
        return rt*(13*h0/6-7*tau2/(6*h0))/x-Q(1,2)
    for y0 in [L,s]:
        yH=hgt(t,y0)
        zero(rawD(t,y0,y0**2-s**2/4) - (rt/t*(yH+7*(s*s-t*t)/(24*yH))-Q(1,2)))
    zero(diff(rawD(t,v,3*v*v/4),v) - rt*v/(t*hgt(t,v))*(1+Q(7,12)-7*(v*v-t*t)/(24*hgt(t,v)**2)))
    zero(Q(19,6)+Q(7,18)-Q(32,9))
    zero(Q(32,9)*9/(2*rt)-16/rt)
    zero((1-8/(3*(1+2*s))-(1-q/s)/2)*6*s*(1+2*s) - (6*s*s+(6*q-13)*s+3*q))
    pos(9*q-7)
    pos(12+6*q-13)

    part='14 fixed upper node'
    f=sqrt(w*w+(1-v*v)/4)
    Afun=w+(1+v)*(1/(4*(f+w))+7/(24*f))
    zero(rt*(f+7*(1-v*v)/(24*f))/v-rt*w-rt*(1-v)*Afun/v)
    zero(diff(Afun,w)-(1-(1+v)*(1/(4*f*(f+w))+7*w/(24*f**3))))
    pos(q/100-(sqrt(Q(5,6))-q)**2/q)
    hv=hgt(v,L)
    zero(-diff(rawD(v,L,zeta),v)-rt/(v*v*hv)*(13*L*L/6-7*zeta*(1-v*v/(4*hv*hv))/6))
    F=(93+63*u*u)*(1+u*u)/16
    zero((Q(13,6)-Q(7,8)*(1-u*u))*(1+u*u)*Q(9,2)-F)
    for u0 in [0,1/rt]:
        f0=F.subs(u,u0)
        pos(Q('.56')+u0-f0/(6*rt))
        pos(Q('.34')*(1-rt*u0)+u0-f0/(10*rt))
        pos(Q('11.37')-Q('2.26')*u0-f0-(Q('.64')-u0)*5*rt)
    pos(2*rt-Q('3.46'))
    pos(Q('.64')-1/rt)
    zero(Q('3.46')*(2+1/(2*u))*(u+Q('.64'))-Q('11.37')+Q('2.26')*u
         -(Q('9.18')*u+Q('1.1072')/u-Q('5.2112')))
    pos(4*Q('9.18')*Q('1.1072')-Q('5.212')**2)

    part='15 no vertex'
    pos(Q('2.53')-rt*(1+Q(11,24)))
    pos(Q('4.3')-Q('2.53')-rt)
    for p1,p2 in [('3','4.3'),('4','2.25'),('4.5','1.2'),('2','4.8')]:
        pos(Q('5.25')**2-Q(p1)**2-Q(p2)**2)
    pos(Q('2.60')-Q(9,4)/q)
    pos(Q('3.8')**2-Q('2.75')**2-Q('2.60')**2)
    pos(Q('3.2')-Q(11,4)/q)
    pos(Q('.049')*6*rt-Q('.5'))
    pos(Q('6.5')+Q('2.7')-Q('5.25')-Q('3.8'))

    part='16 top vertex'
    k,i,j=symbols('k i j',positive=True)
    # k=(D(t,s)-1)/T, i=(D(t,L)-D(t,s))*2u/T
    same(k*y+(k+i/(2*u))*z,vec(k,i+u*k))
    r=symbols('r',positive=True)
    zero(1-r*r-(1-c)*(2-r)**2/4-(c*(1-r/2)**2+r-5*r*r/4))
    pos(Q(9,16)*(6*rt)**2-4*6*rt-1-9)
    pos(1-Q(5,8)*Q('.902')-Q('.43'))
    pos(5*q/8-Q('.54'))
    pos(Q('.54')-5/(6*rt))

    part='17 bottom vertex'
    gamma=sqrt((3+c)/4)
    beta=sqrt(1-c)/2
    zero(gamma**2-3*beta**2-c)
    zero((beta*R)**2-gamma**2-c*(3-35*c/12-49*c*c/12)/4)
    zero((1+2*c)**2+3*(1+11*c/6)**2-4-15*c-169*c*c/12)
    zero((beta*R).subs(c,Q(1,4))-Q(31,32))
    pos(Q(47,25)-Q(31,32)-sqrt(13)/4)
    pos(3-35*Q(1,4)/12-49*Q(1,16)/12)
    poly=29025-77809*v+17850*v**2+59598*v**3-3675*v**4-8477*v**5
    left=(Q(173,50)*v+Q(3,2))*(3-35*c/12-49*c*c/12)
    right=Q(47,25)*v*(7+49*c/12)
    zero(9600*(left-right).subs(c,(1-v**2)/4)-poly)
    zero(diff(poly,v,2)-(35700+357588*v-44100*v**2-169540*v**3))
    pos(357588-44100-169540)
    v0=Q(3,5)
    zero(diff(poly,v).subs(v,v0)+Q(86432,125))
    zero((poly+(1-v)*diff(poly,v)).subs(v,v0)-Q(708544,3125))

    part='18–19 offset signs and constants'
    # j=(D(t,L)-D(s,L))*2u/T
    same(-k*y-j*z/(2*u),vec(-k,u*k-j))
    same(k*x+j*z/(2*u),vec(-k,-u*k+j))
    same(-(x-y-D*z),vec(2,R-u))
    same(y-D*z-(y-x-D*z),x)
    pos(Q('.902')-sqrt(13)/4)
    pos(q/2-Q(9,4)/(6*rt))
    pos(Q('6.9')-Q(9,2)-4/rt)
    pos(Q('6.9')-Q(27,4))
    pos(4*rt-Q('6.9'))
    pos(3*q/2-Q('1.299'))
    pos(Q('.292')-Q('.451')/rt)
    pos(Q('.292')-(2-sqrt(Q('.848')))**2/4)
    pos(Q('.132')-Q('.56')*(Q('.902')-q/2)/2)
    pos(q/2-Q('.292')-Q('.132'))
    pos(Q('.415')-(1/rt+Q('.34'))*Q('.451'))
    pos((1/rt+Q('.34'))*q/2-Q('.397'))
    pos(Q('.260')-Q(9,2)/(10*rt))
    pos(Q('.27')-(1/rt+Q('.56'))*(Q('.902')-q/2)/2)
    pos(Q('.27')-Q('.451')/rt)
    pos(Q('.64')-Q('1.1')/rt)
    zero(Q('1.1')*(b-k)-(b-Q('.98')*k)-(b-Q('1.2')*k)/10)
    pos(2*q-Q('.64')-Q('1.092'))
    pos(Q('7.24')-4-Q('1.28')*Q('2.53'))
    pos(Q('1.092')-Q('1.41')*Q('.902')+Q('.18'))
    pos(Q('1.41')*q-Q('1.22'))
    for t0 in [1,2]:
        pos((Q('1.22')-Q('.18')*t0)*(1+2*t0)-Q('10.06')/Q('3.46'))
    pos(2*q-4/(20*rt)-Q('1.61'))
    pos(Q('1.15')-1-2*Q('2.53')/(20*rt))
    pos(Q('1.61')-Q('.64')*Q('1.15')-Q('1.41')/2)
    for t0 in [Q('.5'),Q('.902')]:
        pos(t0*(Q('1.61')-t0)-Q('.27')*(Q('1.15')+Q('.27')))
    zero(vec(-A+a+b,-B+u*(a-b)+V).dot(x)-(A-(1+u*u)*a-(1-u*u)*b+u*(B-V)))

    part='20 edge'
    ell=symbols('ell',positive=True)
    zero((H*H+Q(1,4))*(ell*ell+4)-(ell*H+1)**2-(ell/2-2*H)**2)
    pos(6*rt*(1-q)-1)
    for name,num in parts.items():
        print(name,num)
    print('PASS',sum(parts.values()),'exact identities and scalar signs')


def quadrilateral():
    """接续 199 审阅稿 4.0 第 35–36 页的两项精确算例。Python 3.9+，仅标准库。

    运行 python3 check_31_32.py 。不使用外部文件、网络或浮点计算。
    只检验公式及原文示例，不声称样本是极值记录，亦不代替任意规模证明。
    """
    from fractions import Fraction as Q
    from itertools import combinations
    from math import isqrt

    # (4.6) 的独立算例。顶点和叶用 0–3，另有两个三价内点 4、5。
    # 正权仅为代数测试而选，不要求在给定各形下都是杆长的倒数。
    W = [(Q(1),0,0,0), (0,Q(1,2),Q(1,2),0),
         (0,0,Q(1),0), (Q(3,4),0,0,Q(1,4))]
    pairs = tuple(combinations(range(4),2))
    def pair(i,j):
        return min(i,j),max(i,j)
    def coefficients(partner):
        # 叶 0 和 partner 连内点 4，其余连 5。
        G={(i,4 if i in (0,partner) else 5):Q(1,i+1) for i in range(4)}
        G[4,5]=Q(1,5)
        for k in (4,5):
            c={i:G.pop(pair(i,k)) for i in range(6)
               if i!=k and pair(i,k) in G}
            total=sum(c.values())
            for i,j in combinations(sorted(c),2):
                G[i,j]=G.get((i,j),0)+c[i]*c[j]/total
        assert set(G)==set(pairs) and min(G.values())>0
        ans={}
        for a,b in pairs:
            ans[a,b]=sum(G[i,j]*(W[i][a]*W[j][b]+W[i][b]*W[j][a]
                                  -W[i][a]*W[i][b]-W[j][a]*W[j][b])
                          for i,j in pairs)
        assert ans[0,2]>0 and ans[1,3]>0
        # 在一维支撑位置上独立解两元平衡方程，验证二次型。
        # 各标准基和各双基相加涵盖全部纯平方和交叉项。
        for a,b in [(i,i) for i in range(4)]+list(pairs):
            x=[Q(int(i in (a,b))) for i in range(4)]
            p=[sum(w*z for w,z in zip(row,x)) for row in W]
            left=[0,partner]
            right=[i for i in range(4) if i not in left]
            def rhs(group):
                return Q(1,5)+sum(Q(1,i+1) for i in group),sum(p[i]/(i+1) for i in group)
            L,u=rhs(left)
            R,v=rhs(right)
            r=Q(1,5)
            det=L*R-r*r
            z=(u*R+r*v)/det
            t=(v*L+r*u)/det
            direct=sum((p[i]-(z if i in left else t))**2/(i+1)
                       for i in range(4))+r*(z-t)**2
            assert direct==sum(ans[i,j]*(x[i]-x[j])**2 for i,j in pairs)
        return ans[0,2],ans[1,3]

    # 原文 1272 行，按圈序四边为 72,72,72,60。13 轴长平方 d，
    # 2、4 在 13 上的投影参数分别为 r 和 s，轴向坐标为 r√d 和 s√d。
    # e = |24|² = d(r−s)² + h₂² + h₄² + 2√(h₂² h₄²)。
    def bracket(d):
        d=Q(d)
        r=Q(1,2)
        s=(d+60**2-72**2)/(2*d)
        a=72**2-r*r*d
        b=60**2-s*s*d
        assert 0<r<1 and 0<s<1 and a>0 and b>0 and d>72**2
        rational=d*(r-s)**2+a+b
        scale=10**8
        z=a*b
        n=isqrt(z.numerator*scale**2//z.denominator)
        assert Q(n,scale)**2<=z<Q(n+1,scale)**2
        lo=rational+2*Q(n,scale)
        hi=rational+2*Q(n+1,scale)
        assert lo>72**2
        return lo,hi

    if __name__=='__main__':
        for partner in (1,2,3):
            A,B=coefficients(partner)
            print('4 leaves, partner',partner+1,'A =',A,'B =',B)
        d=(6084,8836,11588)
        assert d[0]+d[2]==2*d[1]
        e=[bracket(x) for x in d]
        for x,(lo,hi) in zip(d,e):
            print('d =',x, 'e in [',lo,',',hi,')')
        margin=e[1][0]-(e[0][1]+e[2][1])/2
        assert margin>0
        print('e0 - (e- + e+)/2 >',margin)


def attainment():
    """接续 199 取等链复核。Python 3.10+ 与 SymPy 1.14。
    执行 python3 check_199_equality.py。符号部分检验恒等式，有限样本仅为独立复核。
    X 为通常横坐标，Y 为纵坐标除以 q。数值分支只用有理数。
    """
    from fractions import Fraction as F
    from itertools import permutations
    import sympy as sp


    def symbolic():
        t, u, c, s, H, X, Y = sp.symbols('t u c s H X Y', real=True)
        q = sp.sqrt(3) / 2
        vec = sp.Matrix

        def zero(expr):
            if isinstance(expr, sp.MatrixBase):
                for entry in expr:
                    zero(entry)
            else:
                assert sp.simplify(expr) == 0, expr

        def grad(expr):
            return vec([sp.diff(expr, a) for a in (X, Y)])

        def det(a, b):
            return a[0]*b[1] - a[1]*b[0]

        J = vec([[0, -1], [1, 0]])
        z = Y/H
        x, y = (1-z)/2-X, (1-z)/2+X
        mu, d = (H-q)/(2*H), 2*q*H-sp.Rational(1, 2)
        a = vec([-q, -sp.Rational(1, 2)])
        b = vec([q, -sp.Rational(1, 2)])
        e = vec([0, 1])
        for r, direction in [(y-d*z, a), (d*z-x, b), (x-y, e)]:
            zero(grad(r) - 2*J*direction)
        zero((d-1)/H - 4*q*mu)
        zero(grad(z-x-y) - vec([0, 2/H]))
        zero(grad((d-1)*(x+y)) - vec([0, -4*q*mu]))
        zero(grad((1-d)*z) - vec([0, -4*q*mu]))
        zero(grad(x-y) - grad(x-y-z) - vec([0, 1/H]))
        zero(a.dot(grad(3*x)) - 3*(q+1/(4*H)))
        for epsi in (1, -1):
            U = vec([sp.Rational(1, 2), epsi*q])
            D = vec([q, sp.Rational(epsi, 2)])
            V = vec([sp.Rational(1, 2), -epsi*q])
            E = vec([q, -sp.Rational(epsi, 2)])
            W = U+t*D
            zero(D.dot(D)-1)
            zero(U.dot(D)-q)
            zero(V.dot(D))
            zero(D.dot(W) - q-t)
            zero(det(D, W)-sp.Rational(epsi, 2))
            zero(W.dot(W)-(q+t)**2-sp.Rational(1, 4))
            zero(-epsi*det(W, V+u*E) - (q+t+u+q*t*u))
            dx, dy = vec([[c, s], [-s, c]])*W
            zero(dx-(c/2+epsi*q*s+t*(q*c+epsi*s/2)))
            zero(dy-epsi*dx/sp.sqrt(3)-(epsi*c-2*s*(q+t))/sp.sqrt(3))
            zero(E-D-vec([0, -epsi]))
        print('symbolic identities OK')


    def sample(n, cut, r):
        # t_cut = q*r. cut=-1 denotes the unit configuration.
        q2, N = F(3, 4), n-1
        B = N+r   # actual fee divided by q
        pts = [(F(i, 2)+(q2*r if i > cut else 0),
                F(i%2)+(F((-1)**cut, 2)*r if i > cut and r else 0))
               for i in range(n)]

        def dist2(i, j):
            x, y = pts[i]
            a, b = pts[j]
            return (x-a)**2 + q2*(y-b)**2

        def lam2(i, j):
            if i==j:
                return F(0)
            if min(i, j) <= cut < max(i, j):
                return q2*(1+r)**2+F(1, 4)
            return F(1)

        W = [[dist2(i,j) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i+1, n):
                assert W[i][j] >= lam2(i,j)
                assert (W[i][j] == lam2(i,j)) == (j-i<=2)
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    W[i][j] = min(W[i][j], max(W[i][k], W[k][j]))
        assert all(W[i][j] == lam2(i,j) for i in range(n) for j in range(n))

        # Rotate by -phi and divide by cos(phi). Y also carries division by q.
        X = [x+y/(2*B) for x,y in pts]
        Y = [y-2*x/(3*B) for x,y in pts]
        Z = [Y[0]]
        total = F(0)
        for i in range(N):
            step = X[i+1]-X[i]
            assert step > 0
            Z.append(Z[-1]+F(2,3)*(-1)**i*step)
            total += F(4,3)*step
        assert Z[N]==Y[N]
        for i in range(1,N):
            assert (-1)**(i+1)*(Y[i]-Z[i])>0
            total += abs(Y[i]-Z[i])
        assert total == B+1/(3*B)

        if n == 4:
            # Consecutive triples must be the two tight faces. A long face has its
            # fixed terminal on the short base. Two root classes change at most once.
            pairings = set()
            for p in permutations(range(4)):
                if not all(dist2(p[i],p[j])==lam2(p[i],p[j])
                           for i in range(4) for j in range(i+1,4) if j-i<=2):
                    continue
                if sum(lam2(i,j)>1 for i,j in zip(p,p[1:])) > 1:
                    continue
                if not all(min(lam2(p[i],p[i-1]),lam2(p[i],p[i+1]))==1 for i in (1,2)):
                    continue
                pairings.add(frozenset([frozenset(p[:2]), frozenset(p[2:])]))
            assert len(pairings) == (1 if cut==1 else 2)


    if __name__ == '__main__':
        symbolic()
        count = 0
        for n in range(4,13,2):
            sample(n, -1, F(0))
            count += 1
            for cut in range(n-1):
                for r in (F(1,10**6), F(1), F(10**6)):
                    sample(n, cut, r)
                    count += 1
        print('exact sample checks OK:', count)


def negative_n3():
    """负面对照。若删去依赖表 P 行的 n≥4，三标签给出正差违例。
    用有理区间而非浮点复算。运行 python3 gp199_negative_n3.py，不加 -O。
    """
    from fractions import Fraction as F
    from math import isqrt

    if not __debug__:
        raise RuntimeError("请启用 assert 并去掉 -O")


    def sqrt_bounds(x):
        # floor(10^16 * sqrt(x)) 只用整数运算。
        scale = 10**16
        n = isqrt((x.numerator*scale**2)//x.denominator)
        return F(n, scale), F(n+1, scale)


    s2 = F(1)
    L2 = F(33, 32)
    H2 = L2 - s2/4
    tau_top2 = F(3, 4)*L2
    beta2 = tau_top2/(4*H2)
    gamma2 = 1-beta2
    c = 1-4*beta2
    R2 = 3*(1+7*c/6)**2
    assert L2 > s2 and gamma2 >= F(3, 4)
    assert gamma2 + tau_top2/(4*L2-1) == 1
    assert (beta2, gamma2, c) == (F(99, 400), F(301, 400), F(1, 100))
    assert beta2*R2-gamma2 == c*(3-35*c/12-49*c*c/12)/4 > 0
    G, T, B, R, H = map(sqrt_bounds, (gamma2, tau_top2, beta2, R2, H2))
    ell = [4*(G[i]+T[i]) for i in (0, 1)]
    assert ell[1] < 7 and ell[0]*B[0]-R[1] > 0
    # A 在 AB 的左端，B 在右，C 在正上。U={A}，总表标记 A 与 B。
    # 在 B 附近，K=y-Dz，D=RH-1/2；p 的梯度 (−γ,−β)。
    # 目标差为 (ell²+4)(|∇f|²−1)=R²−3−2ell(βR−γ)。
    diff = (B[0]*R[0]-G[1], B[1]*R[1]-G[0])
    margin = (R2-3-2*ell[1]*diff[1], R2-3-2*ell[0]*diff[0])
    assert 0 < diff[0] and F(107, 10000) < margin[0] <= margin[1] < F(108, 10000)
    # 取 P=B−(ε,0)，Q=B+z(C−B)。令斜率为 (ell β−R)/(ell γ+1)>0，
    # 则 z=ε*斜率/(H+斜率/2) ∈ (0,2ε)，Q−P 正比于 −∇f。
    eps = F(1, 10)
    assert 2*eps < F(1, 2)
    assert 2*eps*(R[1]*H[1]+F(1, 2)) < 1
    print("n=3 only: exact interval for (ell^2+4)(|gradient|^2-1) lies in (0.0107,0.0108)")

if __name__=="__main__":
    inputs()
    ancestors()
    parameter_control()
    local_table()
    slopes()
    quadrilateral()
    attainment()
    negative_n3()
    print("ALL CHECKS PASSED")
