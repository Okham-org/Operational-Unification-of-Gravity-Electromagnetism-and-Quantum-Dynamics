"""Synthetic example in normalized units. All responses are model-generated."""
from fractions import Fraction
from math import fsum, isclose, pi, sqrt

def check(actual, target):
    if not isclose(actual, target, rel_tol=2e-12, abs_tol=2e-12):
        raise ValueError((actual, target))

def periods(z):
    # Outer radius B = 2 A. Use the excess ratio from the static exterior.
    return 1 / (sqrt((1-z)/(1-2*z))-1)

def invert(p):
    squared = (1 + 1/p)**(-2)
    return (1-squared)/(2-squared)

def flux_slope():
    # c, hbar, vacuum permittivity, wave number, frequency scale and width = 1.
    # Initial expansion is an input. Compare FieldExistence.arbitrary at G = 1.
    expansion = sqrt(32*pi)
    H, X = expansion, 1
    chi = H**2/(2*(1+X))
    first, second = (-2,0), (2,0)
    chord = sum((x-y)**2 for x,y in zip(first,second))
    return chi*chord/(8*pi*sum(x*x for x in first)**2)

def trial(k):
    E, radius, A, initial = 1, 8, 10, 1
    field = flux_slope()
    check(field, 1)
    first = periods(initial/A)
    prediction = invert(first) + field*E/A
    predicted_spacing = periods(prediction)
    final = initial + k*E
    second = periods(final/A)
    clock = A*(invert(second)-invert(first))/E
    def load(m):
        return radius*(1-sqrt(1-2*m/radius))/k
    def cost(q):
        return q-k*q*q/(2*radius)
    x, y = load(initial), load(final)
    a, b = x/4, x/3
    pair = -radius*fsum([cost(a+b), -cost(a), -cost(b), cost(0)])/(a*b)
    check(cost(y)-cost(x), E)
    for q in (x,y):
        rate = 1-k*q/radius
        if not (1/5 < rate < 1 and (1-rate)**2/(4*rate) <= 1-rate):
            raise ValueError('unsupported endpoint')
    if not (0 < a+b < x < y < radius/k):
        raise ValueError('load interval')
    check(clock,k)
    check(pair,k)
    check(invert(second)-prediction, (k-field)*E/A)
    print(f'{field:.6f}  {pair:.6f}  {clock:.6f}  {first:.6f}  {predicted_spacing:.6f}  {second:.6f}  {prediction:.6f}  {invert(second):.6f}')
    return second

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def exchange():
    # All three sectors are active. Two rows can isolate the end-to-end transfer.
    u, v = (1,-2,1), (0,1,-1)
    g = (Fraction(1),Fraction(3,4),Fraction(1,2))
    if sum(u) or sum(v) or dot(u,g) != 0 or dot(v,g) == 0:
        raise ValueError('balance')
    if tuple(x+2*y for x,y in zip(u,v)) != (1,0,-1):
        raise ValueError('certificate')
    print('Exchange rows u, v. Weighted residuals at g = (1, 3/4, 1/2) are', dot(u,g), dot(v,g))
    print('u + 2v = (1, 0, -1). Error bound for first minus third weight is err_u + 2 err_v.')

def mixed():
    def diff(W,u,v,h):
        return (W(u+h,u)-W(u,u+h)) - (W(v+h,v)-W(v,v+h))
    for a in range(1,5):
        for b in range(-2,3):
            for d in range(1,5):
                def W(x,y):
                    return a*x*x + 2*b*x*y + d*y*y + 7*x - 3*y + 19
                check(diff(W,1,3,2), 4*(1-3)*(a-d))
    def cubic(x,y):
        return x*x + 10*y*y + Fraction(3,2)*x**3
    check(diff(cubic,1,2,1),0)
    check(diff(cubic,1,3,1),-9)
    print('Four readings. 80 quadratic controls passed. Cubic residuals are 0 and -9.')

if __name__ == '__main__':
    print('Synthetic K values, spacings in periods and compactness')
    print('K_Phi     K_pair    K_clock   P1         P2_pred   P2_model  Z_pred    Z_model')
    a, b = trial(1), trial(2)
    if a == b:
        raise ValueError('indistinguishable second scans')
    exchange()
    mixed()
