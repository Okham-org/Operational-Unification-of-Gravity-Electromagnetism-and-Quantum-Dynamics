"""Mezcla de agua. Predicción y diagnóstico separado por eliminación racional."""
import argparse
from fractions import Fraction as Q
import json
from math import sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from balance import Solver, require

FUENTE = "https://www.uwosh.edu/faculty_staff/gutow/Chem_106_F07/VG_Example_Calorimetry_Report.pdf"
# Tabla.recipiente -> masa caliente, masa fría (g), T caliente previa, T fría (°C).
ENTRADAS = {
    "1.1": "50.93 50.54 44.7 19.73",
    "1.2": "65.05 83.28 42.1 19.73",
    "2.1": "24.80 28.27 38.0 20.0",
    "2.2": "32.35 23.43 36.6 20.2",
}
# Solo se consultan después de generar todas las predicciones.
OBSERVADAS = {"1.1": "35.2", "1.2": "28.1", "2.1": "29.8", "2.2": "29.5"}
CP = Q("4.184")  # J/(g K), solo en el diagnóstico.


def predecir(solver, mh, mc, th, tc):
    require(mh > 0 and mc > 0 and th > tc, "entradas fuera de dominio")
    # Energías por encima de Tc divididas por el calor específico común, en g K.
    disponible = mh * (th - tc)
    filas = [
        ("conservación", {"eh": 1, "ec": 1}, disponible),
        ("agua caliente al equilibrio", {"eh": 1, "T": -mh}, -mh * tc),
        ("agua fría al equilibrio", {"ec": 1, "T": -mc}, -mc * tc),
    ]
    libre = solver.solve(["eh", "ec"], filas[:1], "ec")
    require(libre["status"] == "free", "la suma sola deja el reparto libre")
    sol = solver.solve(["eh", "ec", "T"], filas, "T")
    require(sol["status"] == "fixed", "la mezcla no fija T")
    t = Q(sol["value"])
    eh, ec = map(Q, sol["point"][:2])
    require(eh > 0 and ec > 0 and eh + ec == disponible, "reparto inválido")
    clasico = (mh * th + mc * tc) / (mh + mc)
    require(tc < t == clasico < th, "discrepancia con el control")
    return dict(solo_suma=libre, equilibrio=sol, clasico=clasico, prediccion=t)


def capacidad(mh, mc, th, tc, obs):
    require(tc < obs < th, "temperatura fuera de rango")
    return CP * (mc * (obs - tc) / (th - obs) - mh)


def diagnosticar(solver, datos, obs):
    mh, mc, th, tc = datos
    rhs = CP * (mc * (obs - tc) - mh * (th - obs))
    sol = solver.solve(["C"], [("recipiente inicialmente caliente", {"C": th - obs}, rhs)], "C")
    require(sol["status"] == "fixed", "no se identifica la capacidad")
    c = Q(sol["value"])
    require(c == capacidad(*datos, obs), "diagnóstico incoherente")
    # Extremos por monotonía. Masa neta de dos pesadas al centigramo.
    dm, dt = Q("0.01"), Q("0.05")
    df = Q("0.005") if tc == Q("19.73") else dt
    cmin = capacidad(mh + dm, mc - dm, th + dt, tc + df, obs - dt)
    cmax = capacidad(mh - dm, mc + dm, th - dt, tc - df, obs + dt)
    require(cmin <= c <= cmax, "intervalo inválido")
    return dict(observada=obs, diagnostico=sol, capacidad=c, intervalo=[cmin, cmax])


def evaluar():
    solver = Solver()
    datos = {k: tuple(map(Q, s.split())) for k, s in ENTRADAS.items()}
    pruebas = {k: predecir(solver, *d) for k, d in datos.items()}
    for k, p in pruebas.items():
        p["entrada_mh_mc_Th_Tc"] = ENTRADAS[k].split()
        p.update(diagnosticar(solver, datos[k], Q(OBSERVADAS[k])))
        p["error"] = p["prediccion"] - p["observada"]
        require(p["error"] * p["capacidad"] <= 0, "signo incoherente")
    return dict(fuente=FUENTE, llamadas=solver.calls, cp=CP, pruebas=pruebas)


def imprimir(resultado):
    print("Error = predicción − observación. T en °C y capacidad C en J/K.")
    for ensayo, estado in (("1", "descartado"), ("2", "retenido")):
        print(f"\nEnsayo {ensayo} ({estado})")
        print("Caso    RREF     Clásico   Registro    Error     C exigida   C con redondeo")
        errores = []
        for k, p in resultado["pruebas"].items():
            if k.startswith(ensayo + "."):
                valores = ("prediccion", "clasico", "observada", "error", "capacidad")
                print(k, *(f"{float(p[c]):9.4f}" for c in valores),
                      "[%.4f, %.4f]" % tuple(p["intervalo"]))
                errores.append(p["error"])
        mae = sum(map(abs, errores)) / len(errores)
        rmse = sqrt(sum(e**2 for e in errores) / len(errores))
        print(f"n = {len(errores)}, MAE = {float(mae):.4f} °C, RMSE = {rmse:.4f} °C")
    print(f"\nSistemas resueltos = {resultado['llamadas']}")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--json", action="store_true", help="matrices y soluciones exactas")
    args = opciones.parse_args()
    resultado = evaluar()
    if args.json:
        print(json.dumps(resultado, indent=2, default=str, ensure_ascii=False))
    else:
        imprimir(resultado)
