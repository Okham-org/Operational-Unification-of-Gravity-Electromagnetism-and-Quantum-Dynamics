"""Independent exact controls. Rational examples, not observations."""
from fractions import Fraction as F

def read(a,b,w):
    return a+(a+b)*w

print("w\tQ_standard/rho\tQ_alternative/rho\tcontact_index\tg\tK/J_at_residual_2/3")
for w in (F(1,3), F(1,6), F(1,4)):
    q = read(F(1,2),1,w)
    alt = read(F(2,3),F(1,3),w)
    k = (1-w)/(1+w)
    g = 4*(1+w)/(1+3*w)
    ratio = (7+2*w+3*w*w)/(1+3*w*w)
    assert 4/(2-k) == g == 4*(1+q)/(3*q)
    assert (15*g*g-40*g+32)/(3*(g-2)**2+4) == ratio
    assert (q,alt) == {F(1,3):(1,1),F(1,6):(F(3,4),F(5,6)),F(1,4):(F(7,8),F(11,12))}[w]
    print(w,q,alt,k,g,ratio,sep="\t")
# Orthogonal electric and magnetic blocks at unit density, w=1/3.
def scalar(e,h):
    def norm(m,k):
        return (m-2*k)**2+2*(m+k)**2
    return 4*(norm(F(1,3),e)+norm(F(1,3),-e)-2*norm(0,h))
z,t=F(0),F(1,3)
assert [scalar(e,h)/F(4,3) for e,h in [(z,z),(t,z),(t,t)]] == [2,6,2]
for j in range(6,501):
    assert 2+F(4,j) <= F(8,3)
