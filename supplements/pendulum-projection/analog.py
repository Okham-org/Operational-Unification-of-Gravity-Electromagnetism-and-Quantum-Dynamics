"""Comprobación de realimentación angular ideal. Ejecutar python3 -B analog.py.

El estado simulado es q = r exp(i theta). El único sensor mide X = 1 - Re q.
Se admiten giros reversibles, una referencia de nivel 1, retención de la
muestra y un puerto que acepta un ángulo de valor kappa (1 - Y). Ese puerto
añade una operación dependiente del estado a la red de giros prefijados.
Suponemos lectura no destructiva, sin deriva, ruido ni saturación.

Y = X(theta + pi/2) = 1 + r sin(theta). Con g = kappa r, el paso real es
f(theta) = theta - g sin(theta). Si 0 < g <= 2 y 0 < |theta| < pi, entonces
0 < g sin(theta)/theta < 2, por lo que |f(theta)| < |theta|. Como |f| es
par y continua, las distancias al cero convergen a cero. La fase pi es fija.
En g=2 la derivada en cero es -1 y no se deduce convergencia geométrica.
Para g>2 el origen es localmente repulsivo. No se afirma un límite global
para todas las ganancias ni se interpreta un ciclo como tiempo físico.

El pronóstico algebraico usa datos previos a la acción, nunca la lectura
reservada para el contraste. Una previsualización por giro y retorno también
se comprueba aquí. Esta última ejecuta la transformación que desea anticipar.
Repetirla prueba reversibilidad y repetibilidad en el simulador, sin aportar
una predicción independiente ni evidencia experimental del modelo.
"""
from cmath import phase, rect
from math import cos, pi, sin, sqrt


def read(q):
    return 1 - q.real


def rotate(q, angle):
    return q * rect(1, angle)


def probe(q, kappa):
    """Un sensor y dos instantes. El retorno recupera theta, no la fase cero."""
    at_quarter = 1j * q
    y = read(at_quarter)
    restored = -1j * at_quarter
    assert restored == q
    return restored, kappa * (1 - y)


def predict_x(x, r, kappa):
    """Pronóstico externo con radio calibrado. No calcula el mando con signo."""
    a = 1 - x
    b = sqrt(max(0.0, r*r - a*a))  # protege el redondeo en los extremos
    return 1 - a*cos(kappa*b) - b*sin(kappa*b)


def cycle(q, kappa, preview=False):
    restored, angle = probe(q, kappa)
    if preview:
        trial = rotate(restored, angle)
        measured = read(trial)
        restored = rotate(trial, -angle)
        assert abs(restored - q) < 2e-15
    after = rotate(restored, angle)
    if preview:
        assert abs(read(after) - measured) < 2e-15
    return after


def sweep():
    n = 0
    worst_state = worst_x = worst_preview = 0.0
    for r in (0.55, 0.75, 0.95):
        for g in (0.25, 1, 1.5, 2, 2.5, pi, 0, -0.5):
            kappa = g/r
            for j in range(-127, 128):
                theta = j*pi/128
                q = rect(r, theta)
                expected = rect(r, theta - g*sin(theta))
                forecast = predict_x(read(q), r, kappa)
                after = cycle(q, kappa)
                trial = cycle(q, kappa, preview=True)
                worst_state = max(worst_state, abs(after - expected))
                worst_x = max(worst_x, abs(read(after) - forecast))
                worst_preview = max(worst_preview, abs(trial - after))
                if 0 < g <= 2 and j:
                    assert abs(phase(after)) < abs(theta)
                    assert read(after) < read(q)
                n += 1
    assert max(worst_state, worst_x, worst_preview) < 1e-13
    print(f"{n} fases y ganancias. Errores máximos de un paso")
    print(f"estado {worst_state:.3g}, pronóstico X {worst_x:.3g}, "
          f"sonda de ensayo y retorno {worst_preview:.3g}")


def boundaries():
    r = 0.75
    # Los dos puntos axiales se representan exactamente, sin redondear sin(pi).
    for q in (-r+0j, r+0j):
        assert cycle(q, 1/r) == q
    q = 1j*r
    assert cycle(q, 0) == q
    assert abs(phase(cycle(q, -0.25/r))) > abs(phase(q))
    assert abs(cycle(q, pi/r) + q) < 1e-14
    assert abs(cycle(-q, pi/r) - q) < 1e-14
    small = rect(r, 0.01)
    assert abs(phase(cycle(small, 2.5/r))) > 0.01
    print("Cero y antípoda fijos. Con g=π se alternan +π/2 y −π/2.")
    for g in (0.25, 1, 1.5, 2):
        q = rect(r, 0.99*pi)
        for _ in range(100):
            q = cycle(q, g/r)
        assert abs(abs(q) - r) < 1e-13
        print(f"g={g}, desde 0.99π tras 100 ciclos, |fase|={abs(phase(q)):.6g}")
    a, b = 1j*r, -1j*r
    assert read(a) == read(b)
    assert probe(a, 1/r)[1] == -probe(b, 1/r)[1] != 0
    assert read(cycle(a, 1/r)) == read(cycle(b, 1/r))
    print("Fases opuestas, misma X siguiente, mandos opuestos.")


def stale():
    r, g = 0.75, pi/2
    kappa = g/r
    # Sustituir Y_k por X_{k-1} da theta_{k+1}=theta_k+g cos(theta_{k-1}).
    old = current = complex(r, 0)
    wrong = rotate(current, kappa*(1 - read(old)))
    assert cycle(current, kappa) == current
    assert abs(wrong - 1j*r) < 1e-14
    # Con dos muestras en pi/2 la misma sustitución deja el sistema inmóvil.
    old = current = 1j*r
    assert rotate(current, kappa*(1-read(old))) == current
    assert abs(cycle(current, kappa) - r) < 1e-14
    print("X anterior como Y. El cero salta a π/2 y π/2 puede quedar bloqueado.")
    # Incluso la cuadratura verdadera, retrasada un ciclo, cambia la dinámica.
    # theta_{k+1}=theta_k-g sin(theta_{k-1}). Aquí surge un ciclo de período 6.
    old = current = 1j*r
    for expected in (r, -1j*r, -1j*r, r, 1j*r, 1j*r):
        _, u = probe(old, kappa)
        old, current = current, rotate(current, u)
        assert abs(current - expected) < 1e-14
    print("Y retrasada, g=π/2, dos fases iniciales π/2. Ciclo de seis pasos.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Ejecutar sin -O para mantener las aserciones.")
    sweep()
    boundaries()
    stale()
