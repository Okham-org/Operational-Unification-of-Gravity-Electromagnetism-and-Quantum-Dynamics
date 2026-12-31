"""Real resultant check using the same winding input."""

from paper_v_base_change_certificate import winding_polynomial, pi_enclosure

c = winding_polynomial(pi_enclosure())
assert len(c) == 97 and all(c[j] == -c[-j] for j in range(97))
S = [[1], [0, 1]]
for j in range(2, 49):
    p = [0] + S[-1]
    for k, v in enumerate(S[-2]):
        p[k] -= v
    S.append(p)
psi = [x + y for x, y in zip(S[48], S[47] + [0])]
H = [sum(c[j+1] * S[j][k] for j in range(k, 48)) for k in range(48)] + [0]
def at_two(p):
    return sum(v * 2**k for k, v in enumerate(p))
assert at_two(H) == at_two(psi) == 97
r = [x-y for x, y in zip(H, psi)]
J = [0] * 48
for i in range(47, -1, -1):
    J[i] = r[i+1]
    r[i] += 2 * J[i]
assert r[0] == 0 and at_two(J) == 5470
rows = [J]
for k in range(47):
    v = [0] + rows[-1]
    rows.append([v[j] - v[-1]*psi[j] for j in range(48)])
det = 1
for col in range(48):
    for row in range(col+1, 48):
        while rows[row][col]:
            q = rows[col][col] // rows[row][col]
            rows[col], rows[row] = rows[row], [x-q*y for x,y in zip(rows[col],rows[row])]
            det = -det
    det *= rows[col][col]
assert det == 187022866628199982766488387 and det % 97 == 96
print(det)
