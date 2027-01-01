# De las lecturas del brazo al control adaptativo

Apéndice de verificación para las secciones 6.2, 9, 11, 17.5 y A.1 de [Fundamentos 0.29](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/4ef0b076122f4b62fe7a76b759d8e8e49186c843/On_the_Relational_Foundations_of_Physical_Reality_v0.29_Draft.pdf). El código importa la definición original de [Eta.lean](base/Eta.lean#L14) del [péndulo 0.5](https://doi.org/10.5281/zenodo.25757383). En Lean el índice 0 es el primer brazo. No se asigna a $t$ una unidad de tiempo física.

## ¿Cuánta geometría exige una lectura?

Sea $\theta=t\log 2$, $r=2^{-\sigma}$ y $X=\Re(1+a_2)=1-r\cos\theta$. Se conserva el mismo radio durante cada serie. Escribamos $u=X-1$. Una muestra indica la proyección. La fase opuesta $-\theta$ devuelve la misma proyección.

Al permitir las órdenes de espera y de giro de $\pi/2$, el par de lecturas $(X,X')$ funciona como estado si las lecturas están separadas por un cuarto de giro efectivo. Dos lecturas repetidas en espera no forman ese par. La espera deja intacto el par y el giro lo transforma en $(X',2-X)$. Dos estados producen la misma lectura después de **toda** palabra finita si y solo si tienen el mismo par. Toda otra representación que prediga todos esos resultados debe distinguir los pares diferentes. Se trata de información mínima para esta interfaz. No se cuentan bits, dimensiones del universo ni el número de sensores físicos.

Con un giro fijo $\delta$, si $x,y$ son dos lecturas centradas consecutivas y $c=\cos\delta$, la actualización es

$$
 T(x,y)=(y,2cy-x).
$$

Una lectura basta para avanzar en todas las fases exactamente cuando $\sin\delta=0$. En el resto de casos el segundo dato determina la componente perdida. Exigir que una forma cuadrática real homogénea $ax^2+2bxy+dy^2$ se conserve para todos los puntos del plano obliga a $d=a$ y $b=-ac$. Solo si $\sin\delta\ne0$ existe una forma definida positiva, que entonces queda fijada salvo una escala positiva.

$$
 Q_c(x,y)=x^2+y^2-2cxy,\qquad Q_c(T(x,y))=Q_c(x,y).
$$

Sobre la órbita $Q_c=r^2(1-c^2)$. Para $\delta=\pi/2$ el par centrado recorre puntos de una circunferencia. Para $|c|<1$ son puntos de una elipse. La forma se selecciona dentro de la clase cuadrática, con paso constante y exigiendo invariancia en todo el plano. Sobre una órbita aislada o entre invariantes generales no se afirma unicidad.

## Cuatro preparaciones y una quinta de contraste

En el analizador equilibrado de la sección 17.5,

$$
 P_+(\beta)=\tfrac12\big(1+\Re(e^{i\beta}F)\big).
$$

Para interpretar la fórmula como probabilidad en todas las fases se exige $|F|\le1$. Se toman cuatro probabilidades a incrementos angulares iguales. El valor del incremento puede ser desconocido. Definimos $x,y,z,w$ como sus contrastes $2P_+-1$, en orden. Si $F\ne0$ y $\sin\delta\ne0$, las dos ecuaciones de recurrencia dan

$$
 c=\frac{y(x+z)+z(y+w)}{2(y^2+z^2)},\quad
 |F|^2=\frac{Q_c(x,y)}{1-c^2},\quad
 P_{+,4}=\frac{1+2cw-z}{2}.
$$

El índice 4 es la quinta preparación, empezando en 0. Cada probabilidad experimental exigiría ensayos repetidos. Tres muestras ya permiten dividir por $2y$ cuando $y\ne0$. El triple centrado $(0.6,0,-0.6)$ permite en cambio un cuarto valor de $0$ o de $-0.6$ en dos órbitas admisibles. Cuatro resultados evitan ese punto ciego. No distinguen el signo del giro ni las vueltas completas.

En el control con fracciones, el nivel bajo tiene fase unitaria y la fase relativa es $(3+4i)/5$. Así $F=(4+2i)/5$. Cada paso del analizador multiplica por $(3+4i)/5$. Se generan las cinco probabilidades por multiplicación compleja antes de aplicar la recurrencia. Las cuatro primeras son $0.9,0.58,0.196,0.0552$. Se reconstruyen $c=3/5$, $|F|^2=4/5$ y la quinta probabilidad $1689/6250=0.27024$.

Si $F=0$ todas las probabilidades valen $1/2$. Cerca de ese caso, o de un giro de media vuelta o una vuelta completa, los denominadores pueden amplificar el error. La correspondencia usa un radio matemático $|F|$. Su exponente auxiliar puede quedar fuera de la franja crítica. No se extrae una constante gravitatoria de esa recodificación.

La recurrencia sinusoidal es clásica en [tratamiento de señales, §2.2](https://web.eecs.umich.edu/~aey/eng100/e100.pdf#page=9). Existe también un precedente de estimación del paso desconocido en [interferometría de cuatro fases](https://arxiv.org/abs/1203.1947). Aquí se utiliza el nivel de referencia conocido del puerto equilibrado. El control es una prueba de consistencia del modelo ideal, sin datos de laboratorio ni reivindicación de prioridad.

## ¿Puede calcular?

Para cada puerta reiniciamos la fase en cero. Cada entrada 1 suma $\pi/2$ y cada 0 deja la fase intacta. Tras dos entradas, $X$ vale $1-r$, $1$ o $1+r$, según la suma de los bits. Con $\sigma\le1$ se tiene $r\ge1/2$. El comparador $X<5/4$ devuelve NAND y tolera un error aditivo de lectura de módulo estrictamente inferior a $1/4$. En la frontera, un error $+1/4$ sobre una entrada mixta puede cambiar el resultado.

Las entradas 01 y 10 producen exactamente la misma señal. Un brazo usado una sola vez de esta manera no representa cualquier función. Al disponer de entradas reutilizables, una constante verdadera, reinicio, fases controladas, comparación y composición de puertas, existen árboles finitos para todas las funciones booleanas de aridad finita. La demostración no garantiza eficiencia, un transductor autónomo ni una máquina universal con memoria no acotada. Los ensayos de [puertas mecánicas encadenadas](https://doi.org/10.1088/1361-6439/aaf0e6) ilustran por qué la conexión física entre etapas exige su propia prueba.

## Qué aprende al actuar

Las páginas 3 a 6 del [apéndice](Pendulum_Projection.pdf) preguntan qué puede hacer el brazo con esa predicción. El objetivo, las operaciones disponibles y la regla de revisión están especificados desde el principio.

**Usar una predicción.** En el plano orientado, el estado es $z=((1-X)+i(Y-1))/r$. La maniobra hipotética predice $\widehat z=iz$. Si esa orientación se aplica al estado actual, queda $z^+=iz^2$. Con giros constantes y composición, toda expresión finita que reutilice el estado tiene la forma $e^{i\alpha}z^m$ para un entero $m\ge0$. [Composition.lean](Composition.lean) y [Word.lean](Word.lean) prueban la equivalencia. [Controller.lean](Controller.lean), [AffineLimit.lean](AffineLimit.lean) y [FeedbackCircuit.lean](FeedbackCircuit.lean) delimitan lo que cambia al añadir comparación y memoria.

**Regular sin identificar.** Cuando solo se observa $X$, invertir simultáneamente la fase, el desfase y el sentido del actuador conserva todo el historial, incluso si se elige cada orden según lo observado. Aun así, sin desfase y con sentido fijo, una sonda de cuarto de giro y una segunda orden de compensación producen $\theta^+=\theta-\kappa r\sin\theta$. La convergencia desde toda fase interior exige y admite $0<\kappa r\le2$ para ganancia positiva. Un ciclo de retraso puede introducir una órbita de seis pasos. Véanse [Identifiability.lean](Identifiability.lean), [Analog.lean](Analog.lean), [AnalogWide.lean](AnalogWide.lean) y [Delay.lean](Delay.lean).

**Aprender una corrección.** Con una referencia de orientación independiente del mecanismo se ensaya $z^+=zbu^s$, donde $b$ es un desfase fijo de módulo uno y $s=\pm1$ es el sentido de respuesta. Las órdenes $1,i$ producen tres observaciones contando la inicial. Entonces

$$
\widehat b=z_1/z_0,\qquad D=z_0z_2/z_1^2=i^s,\qquad
u_*=\left(\frac{w}{z\widehat b}\right)^{\widehat s}.
$$

El signo de la parte imaginaria de $D$ selecciona $\widehat s$. El objetivo $w$ puede ser la orientación de otro brazo mientras permanezca fija en una referencia común. Una única prueba no garantiza acertar cualquier objetivo posterior. Si falla una orden previa, el procedimiento exacto recalibra y corrige con tres órdenes más. En [Calibration.lean](Calibration.lean) se demuestra esta regla. Con errores angulares acotados, [Noise.lean](Noise.lean) establece el umbral estricto de $22{,}5^\circ$ por lectura para identificar el sentido con esas dos pruebas. El límite se refiere al error angular. [blind.py](blind.py) comprueba por separado errores sobre la proyección.

**Elegir entre explicaciones.** Con $m$ modelos deterministas, uno de ellos exacto y cada estrategia capaz de cumplir el objetivo de un paso en su propio modelo desde cualquier estado, descartar modelos que predicen mal permite fallar el objetivo como máximo $m-1$ veces. [Selection.lean](Selection.lean) no exige identificar un modelo único. Este resultado finito y la calibración con un continuo de posibles desfases tienen hipótesis distintas.

Los cálculos son sintéticos. Falta probar en un montaje la estabilidad del sensor, el retardo, la deriva y la conexión entre una predicción y el mando. El sistema todavía recibe el criterio de éxito. La [nota de orientación](limits.md) detalla ejemplos adicionales y su alcance.

## Verificación

- [Projection.lean](Projection.lean) parte de los dos primeros brazos, prueba el registro mínimo para espera y cuarto de giro, la tabla NAND y su composición abstracta mediante [Circuits.lean](Circuits.lean).
- [Sampling.lean](Sampling.lean) clasifica las formas invariantes, demuestra la condición de degeneración y recupera el coseno y el radio.
- [Fringe.lean](Fringe.lean) parte de la expresión del analizador como definición y prueba la predicción de la quinta probabilidad. El modelo físico de preparación es una hipótesis.
- [controls.py](controls.py) verifica el ejemplo exacto, 125 series sintéticas y las 256 tablas booleanas de tres entradas. Los errores numéricos miden el redondeo del cálculo.
- [verification.txt](verification.txt) recoge la comprobación y los axiomas de las declaraciones auditadas.

En esta carpeta, con Lean 4.38.0-rc2 y Mathlib previamente compilada en LEAN_PATH, ejecutar `bash verify.sh`. El verificador compila los 16 módulos, comprueba los 115 informes de axiomas y ejecuta los seis programas de Python. Para el control inicial basta `python3 -B controls.py`.
