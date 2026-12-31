"""Check the twist by -14 and two split reductions."""

from certificate import fourier_coefficients, prime_trace
from gaussian_box_certificate import Interval, SCALE
from paper_v_certificate import rank_zero_value, real_period, square_root

E = (0, 1, 1, -2, 0)
D = (0, -14, 0, -392, -686)
def chi(n):
    return {1:1, 3:-1, 5:-1, 7:1}.get(n % 8, 0) * (0,1,1,-1,1,-1,-1)[n % 7]

a = fourier_coefficients(E, {389}, 3200)
b = [v * chi(i) for i, v in enumerate(a)]
assert chi(-389) == 1
assert b == fourier_coefficients(D, {2,7,389}, 3200)
v = rank_zero_value(b, 389 * 56**2)
assert 105392*SCALE < 100000*v.low < 100000*v.high < 105395*SCALE
omega0 = real_period(lambda x: 4*(x**3-2*x*x-8*x-2),
                     [(-2,-1), (-1,0), (4,5)])
r = v * square_root(Interval.point(7)) * omega0.reciprocal()
assert 999*SCALE < 1000*r.low < 1000*r.high < 1001*SCALE
for p, u, w, count in [(19,6,8,15), (139,50,29,124)]:
    assert (u*u+2) % p == (w*w-7) % p == 0
    assert p+1-prime_trace(p,E) == count
assert [(t**3-2*t*t-8*t-2) % 7 for t in range(7)] == [5,3,3,4,5,5,3]
assert 6*(40*284)**4 < 10**17 < 6*(40*285)**4
assert 6*40**2*1796**4 < 10**17 < 6*40**2*1797**4
print("Twist by -14: 1.05392 < L(1) < 1.05395 and 0.999 < L(1)/period < 1.001")
print("Split reductions over H: 15 and 124")
