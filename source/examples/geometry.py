"""Independent high-precision illustration. The exact dimensions are proved in Lean."""
from decimal import Decimal as D, getcontext
from itertools import permutations

getcontext().prec = 86
n = 4
sites = range(n)
one = [D(1)] * n

def solve(A, b):
    rows = [r[:] + [x] for r, x in zip(A, b)]
    for i in sites:
        j = max(range(i, n), key=lambda k: abs(rows[k][i]))
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        assert pivot != 0
        rows[i] = [x / pivot for x in rows[i]]
        for k in sites:
            if k != i:
                rows[k] = [x - rows[k][i] * y for x, y in zip(rows[k], rows[i])]
    return [r[-1] for r in rows]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def derivative_matrix(L,E,N):
    return [[L[i][j] + (E[i]*N[i] if i == j else 0) for j in sites] for i in sites]

def equilibrium(L,E):
    u = [D(0)]*n
    for _ in range(40):
        N = [z.exp() for z in u]
        f = [dot(L[i],u) + E[i]*N[i] for i in sites]
        if max(map(abs,f)) < D('1e-75'):
            return N
        change = solve(derivative_matrix(L,E,N), f)
        u = [x-y for x,y in zip(u,change)]
    raise ArithmeticError("Newton residual exceeds tolerance")

def volume6(A):
    return abs(sum((-1)**sum(u>v for i,u in enumerate(p) for v in p[i+1:]) *
        A[0][p[0]]*A[1][p[1]]*A[2][p[2]] for p in permutations(range(3))))

def numerical_rank(A, tol=D("1e-49")):
    rows = [r[:] for r in A]
    k = 0
    for i in range(3):
        j = max(range(k,3), key=lambda j: abs(rows[j][i]))
        if abs(rows[j][i]) < tol:
            continue
        rows[k], rows[j] = rows[j], rows[k]
        for j in range(k+1, 3):
            c = rows[j][i]/rows[k][i]
            rows[j] = [a-c*b for a,b in zip(rows[j],rows[k])]
        k += 1
    return k

def test(label,L,E,dim):
    N = equilibrium(L,E)
    H = derivative_matrix(L,E,N)
    err = D(0)
    responses = []
    for v in [one,E]:
        w = solve(H,[N[i]*v[i] for i in sites])
        p = [N[i]*w[i] for i in sites]
        h = D("1e-24")
        left = equilibrium(L,[E[i]-h*v[i] for i in sites])
        right = equilibrium(L,[E[i]+h*v[i] for i in sites])
        err = max(err, max(abs(p[i]-(left[i]-right[i])/(2*h)) for i in sites))
        responses.append(p)
    assert err < D("1e-43")
    A = [[r[i]-r[0] for r in [N,*responses]] for i in range(1,n)]
    rank = numerical_rank(A)
    assert rank == dim
    vol = volume6(A)/6
    shown = f"{vol:.6E}" if vol else "0"
    print(f"{label:23} {sum(E):9.5f} {rank:6d} {shown:>14} {err:13.3E}")
    return vol

def main():
    U = [[D(int(i==j))-D(1)/8 for j in sites] for i in sites]
    B = [[D(x) for x in row] for row in
         [[3,-1,0,-1],[-1,4,-1,0],[0,-1,5,-1],[-1,0,-1,6]]]
    m = D("2.5")
    print("Network / profile         Sum E   Rank      Volume      Max FD error")
    for d, (label,loads) in enumerate([("point",[m]*4), ("line",[1,1,4,4]),
            ("plane",[1,m,m,4]), ("tetrahedron",[1,2,3,4])]):
        assert sum(loads)==10
        test("uniform / "+label, U, list(map(D,loads)),d)
    fixed = [D(1).exp()*i for i in range(1,5)]
    test("uniform / same load",U,fixed,3)
    test("cycle / same load",B,fixed,1)
    vols = [test("uniform / gap "+str(h),U,[m+h*(i-D('1.5')) for i in sites],3)
            for h in map(D,["0.1","0.01","0.001"])]
    assert vols[0]>vols[1]>vols[2]>0
    print("Finite differences use positive interior loads and step 1e-24.")
    print("The 86-digit computation uses an absolute pivot threshold of 1e-49.")
    print("Euclidean volumes are in the chosen channel units. Tiny volumes need not imply rank loss.")

if __name__ == "__main__":
    main()
