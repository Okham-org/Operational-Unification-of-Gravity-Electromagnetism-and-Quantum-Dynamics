# El péndulo elige su resolución

**Pregunta.** Si damos al brazo una precisión absoluta y acceso a sus propias lecturas, ¿puede elegir hasta dónde sumar y con qué detalle medir, sin conocer el resultado?

**Resultado.** Para la familia de brazos que representa la serie alternada de Dirichlet, sí. Una lectura de control, la altura del último término impar y las medidas redondeadas de la suma bastan para certificar el error. El sistema puede desechar escalas antes de sumar, ensayar otras y detenerse. La garantía depende de la ley de la serie, de poder medir de nuevo y de conservar información sobre las vueltas. El experimento es matemático y computacional.

Partimos del [brazo de la versión 0.30](../../source/arm/README.md), en particular de `Nested.lean`. Allí se exigía una cota externa para el error de la suma medida. Aquí la calculamos a partir de la separación entre marcas. También propagamos el error de la propia lectura que se usa como divisor.

## Una decisión que cambia con el instrumento

Pedimos un error máximo de $1/200$ para $\zeta(2)$. Con un máximo de 15 bits fraccionarios por coordenada, el selector toma **32 términos a 15 bits**. Al permitir 24 bits, prefiere **16 términos a 17 bits**. Puede invertir dos bits más en cada coordenada y ahorrarse la mitad de los términos. En ambos ensayos la señal, la regla y la precisión pedida son las mismas. Cambia únicamente la capacidad de lectura.

El coste elegido para comparar planes es $M(b+1)$. En el ejemplo baja de 512 a 288. Es una medida sencilla del tamaño del plan final. Excluye la búsqueda, los sondeos, el almacenamiento de vueltas, el coste de producir cada señal y la aritmética. Otros objetivos pueden elegir otra escala.

## De la señal a una decisión verificable

Escribimos $s=\sigma+it$, con $\sigma>0$. El brazo $n$ tiene altura $h_n=n^{-\sigma}$ y fase $\phi_n=-t\log n$. Se proyecta radialmente la dirección sobre el perímetro del cuadrado. Al volver al círculo y multiplicar por la altura se obtiene $z_n=n^{-s}$. El signo alternante se aplica por separado.

$$
\eta(s)=\sum_{n\ge1}(-1)^{n-1}z_n,\qquad
d=1-2z_2=1-2^{1-s},\qquad \zeta(s)=\frac{\eta(s)}{d}\quad(d\ne0).
$$

El controlador puede pedir $M=2\cdot2^k$ términos y una malla de paso $q=2^{-b}$ con $k,b$ enteros no negativos. Los bits indican resolución fraccionaria. El segundo brazo ofrece además el ángulo acumulado, con sus vueltas enteras.

### 1. Qué información aporta el segundo brazo

Con medidas exactas se recuperan $\sigma=-\log h_2/\log 2$ y $t=-\phi_2/\log 2$. Para $M$ par, la cota de la cola de la versión anterior toma una forma directamente medible.

$$
T_M=\frac{|s|}{2\sigma}\,h_{M-1}.
$$

El índice $M-1$ es el último impar incluido. Este margen acota el error de truncar $\eta$. Al duplicar $M$, el margen disminuye al menos por un factor $2^{-\sigma}$. Véanse [Sensor](Sensor.lean) y [Scale](Scale.lean).

### 2. Qué cuesta redondear las lecturas

Cada coordenada se redondea a la marca más cercana, con los empates hacia $+\infty$. Una de las dos coordenadas horizontales es $+1$ o $-1$ y queda fija. El error de la otra y el de la altura son como máximo $q/2$ cada uno. Al normalizar la dirección y decodificar se obtiene

$$
|z_n-\widehat z_n|\le q,\qquad
\left|\eta(s)-\underbrace{\sum_{n=1}^{M}(-1)^{n-1}\widehat z_n}_{Y}\right|
\le T_M+ Mq.
$$

La suma usa la desigualdad triangular. No hace falta suponer errores independientes. Duplicar el número de términos y añadir un bit conserva $Mq$. Para reducir ambos márgenes a la vez basta, por ejemplo, duplicar $M$ y añadir dos bits, volviendo a medir los términos anteriores. [Grid](Grid.lean) prueba la cota por término. [ClosedLoop](ClosedLoop.lean) la conecta con la suma y la división exacta.

### 3. Cómo decidir cuando también se redondean los controles

El selector solo recibe cantidades redondeadas. Construye los siguientes extremos superiores y el divisor medido.

$$
H=\widehat h_2+q/2,\qquad
P=|\widehat\phi_2|+q/2,\qquad
L=\widehat h_{M-1}+q/2,\qquad
v=1-2\widehat z_2,\qquad \delta=2q.
$$

Si $H\ge1$ o $|v|\le\delta$, la prueba descarta el plan. Si $H<1$, la relación $-\log h_2\ge 1-h_2$ y $|s|\le\sigma+|t|$ dan

$$
T_M\le T^+=\frac{L}{2}\left(1+\frac{P}{1-H}\right).
$$

Además $|d-v|\le\delta$. Para $|v|>\delta$ la salida es $\widehat Z=Y/v$ y el criterio de aceptación es

$$
\boxed{\quad
|\zeta(s)-\widehat Z|
\le
\mathcal E(M,b)=
\frac{T^+ + Mq + \delta|\widehat Z|}{|v|-\delta}
\le\varepsilon .
\quad}
$$

La primera desigualdad procede de $d(\zeta-\widehat Z)=(\eta-Y)-(d-v)\widehat Z$. La segunda se comprueba con las lecturas. El propio valor estimado contribuye al margen que decide si hay que volver a medir. Si se rechaza un plan, su error real aún podría ser menor que la tolerancia.

[Probe](Probe.lean), [Ratio](Ratio.lean) y [FinitePilot](FinitePilot.lean) justifican cada paso. En particular, `ArmPlan.finite_safe` deduce de la aceptación que $\sigma>0$, $d\ne0$ y el error es como máximo $\varepsilon$.

### 4. Cómo elegir y cuándo parar

Antes de sumar, a una resolución de sondeo $r$, se toma $l_r=\widehat h_{M-1,r}-2^{-r}/2$ y $D_r=|v_r|+2\cdot2^{-r}$. Cualquier candidato que pase el criterio debe cumplir

$$
l_r/2 + M2^{-b}\le \varepsilon D_r.
$$

Si $l_r/2\ge\varepsilon D_r$ se descarta ese número de términos a **cualquier** profundidad. En caso contrario se saltan los bits que no cubren la diferencia. [Screen](Screen.lean) demuestra esta condición necesaria para el certificado. El programa de Python atiende los planes restantes por coste creciente. Si también falla el margen previo $T^++Mq\le\varepsilon(|v|-\delta)$, evita la suma completa.

Hay dos garantías distintas.

* **Sin tope de resolución.** Para todo $\varepsilon>0$, $\sigma>0$ y $d\ne0$, la sucesión $M=2^{k+1}$, $b=2k+1$ termina pasando el criterio. En ella $Mq=2^{-k}$, el término de cola tiende a cero y el divisor medido converge a $d$. La existencia de esta ruta basta para demostrar que hay un primer éxito y un coste mínimo entre todos los planes certificados. Véanse [Limits](Limits.lean) y [Termination](Termination.lean).
* **Con topes.** El selector ejecutable de [Selector](Selector.lean) elige un plan de coste mínimo dentro de la lista permitida si la función que comprueba cada candidato coincide con el criterio matemático. Si no encuentra ninguno, devuelve una ausencia de certificado. Los teoremas `selected`, `available` y `eventually_available` precisan la garantía. [Demo](Demo.lean) ejecuta ocho casos racionales. La cola de prioridad de Python se contrasta por separado con búsqueda exhaustiva.

La estrategia de [Plan](Plan.lean) con referencias exactas admite una simplificación adicional. En cuanto $T_M\le\varepsilon|d|/2$, ningún número de términos diádico mayor mejora el coste de un plan aceptable con el mismo número de bits. El controlador con referencias redondeadas utiliza la criba anterior, que contempla también la incertidumbre del divisor.

## Contrastes reproducibles

En los ensayos reales con exponente entero $p$, el simulador produce marcas de $n^{-p}$ y fase cero. Solo el simulador conoce $p$. El selector recibe la tolerancia, los topes y las lecturas. El ensayo usa fracciones exactas y dispone de hasta 65 536 términos y 48 bits. Las cifras de la tabla son aproximaciones para lectura.

| Entrada | Tolerancia | Términos | Bits | Estimación | Cota del controlador | Cota independiente |
|---|---:|---:|---:|---:|---:|---:|
| $\zeta(2)$ | $10^{-2}$ | 16 | 13 | 1,640869140625 | $9,17\cdot10^{-3}$ | $4,07\cdot10^{-3}$ |
| $\zeta(2)$ | $10^{-4}$ | 128 | 23 | 1,644873380661 | $9,34\cdot10^{-5}$ | $6,07\cdot10^{-5}$ |
| $\zeta(2)$ | $10^{-6}$ | 1 024 | 36 | 1,644933113770 | $9,86\cdot10^{-7}$ | $9,55\cdot10^{-7}$ |
| $\zeta(3)$ | $10^{-4}$ | 32 | 20 | 1,202033996582 | $6,64\cdot10^{-5}$ | $2,30\cdot10^{-5}$ |
| $\zeta(4)$ | $10^{-4}$ | 16 | 18 | 1,082310267857 | $9,12\cdot10^{-5}$ | $1,30\cdot10^{-5}$ |

La última columna acota el error de la estimación original antes de formatearla. Se calcula **después** de seleccionar el plan mediante una suma positiva independiente. Con $N=20000$ y $S_N=\sum_{n=1}^N n^{-p}$, la prueba integral da

$$
S_N+\frac{(N+1)^{1-p}}{p-1}\le\zeta(p)\le S_N+\frac{N^{1-p}}{p-1}.
$$

El control redondea cada sumando hacia abajo en unidades de $10^{-20}$ e incluye todo el margen acumulado. Se comprueba que ambos extremos quedan dentro del intervalo certificado. Las cotas de la tabla se han redondeado hacia arriba.

En el caso $\zeta(2)$ con objetivo $10^{-4}$, el sondeo excluye las seis filas de 2 a 64 términos. Para 128 términos, 22 bits dan una cota aproximada $1,24712\cdot10^{-4}$ y 23 bits la bajan a $9,33504\cdot10^{-5}$. En esta última decisión, las contribuciones de la cola, la malla y el divisor son aproximadamente $6,20485\cdot10^{-5}$, $3,05176\cdot10^{-5}$ y $7,84337\cdot10^{-7}$.

Se hicieron también dos controles complejos con fase distinta de cero. Para $s=2+3i$ y tolerancia $10^{-4}$, la simulación elige 128 términos y 24 bits. Para $s=1/2+3i$ y tolerancia $0,05$, elige 2 048 y 18. Las diferencias respecto a una estimación independiente de Euler–Maclaurin son aproximadamente $2,28\cdot10^{-5}$ y $0,00528$. Estos dos ejemplos usan aritmética de máquina y sirven como diagnóstico. No se ha certificado su error de coma flotante.

## Qué se ha supuesto y qué se deduce

* **Lo que fijamos.** La familia $n^{-s}$, las señales que se pueden leer, la ley de redondeo, el acceso a la fase acumulada en radianes del segundo término, una tolerancia absoluta, los planes admisibles y el coste. La señal permanece estable y la lectura se puede repetir a mayor resolución. El análisis supone decodificación, suma, división y comparaciones exactas. Si hay ruido, deriva o error de cálculo adicional, hay que introducir su cota.
* **Lo que determina el sistema.** Si puede certificar el objetivo, qué pares de tamaño y resolución descartar, cuál elegir y cuándo detenerse. La optimalidad es relativa al certificado y al coste especificados. No se afirma que toda máquina necesite esos bits.
* **Qué falla si se pierden las vueltas.** Sustituir $t$ por $t+2\pi j/\log 2$, con $j$ entero, deja intactas las posiciones y alturas en todos los índices $2^a$. Sin embargo, $|s|/(2\sigma)$ puede crecer sin límite. [Alias](Alias.lean) demuestra que esas lecturas diádicas por sí solas no bastan para acotar ese factor. No se concluye que el error real crezca ni que otras familias de medidas sean insuficientes.
* **Qué falla sin una ley para la cola.** [Blind](Blind.lean) muestra que cualquier prefijo finito de una sucesión convergente admite continuaciones con límites incompatibles con una tolerancia fija. Incluso dos mallas consecutivas de $n$ y $2n$ subintervalos pueden registrar solo ceros para $a\sin(4\pi nx)$, que alcanza $a$ entre las muestras. Si un intervalo real $[l,u]$ describe exactamente las posibilidades, el punto medio minimiza el peor error y la condición exacta de parada es $u-l\le 2\varepsilon$.
* **Dónde falla la conversión.** Si $d=0$ no se divide. Se mantiene la cota para $\eta$ con $\sigma>0$. Cerca de $d=0$ se puede necesitar una resolución muy superior. Ningún resultado aquí resuelve la hipótesis de Riemann ni establece un principio universal de cálculo o una prueba de laboratorio.

## Evidencia y reproducción

La inferencia acotada de OKHAM comprobó ocho identidades enteras para combinar demandas de resolución mediante máximos y desplazar presupuestos. La comprobación Lean del conector informó de 19 obligaciones verificadas. [ResolutionJoin](ResolutionJoin.lean) vuelve a expresar las ocho identidades y la condición mínima de resolución común. Esa parte trata de la composición de solicitudes. Las cotas analíticas, la parada y el selector se han probado por separado en Lean.

El programa [controller.py](controller.py) compara el selector con 20 búsquedas exhaustivas, 135 comparaciones en umbrales o a ambos lados de ellos y dos límites de bits para una misma tolerancia. También comprueba los empates de redondeo y el rechazo de tres configuraciones sin certificado.

El [registro de la verificación](verification.txt) distingue 94 declaraciones, incluidos los lemas auxiliares, en 15 módulos y ocho pruebas ejecutables en un módulo adicional. Las pruebas de los teoremas solo admiten las dependencias axiomáticas estándar indicadas en el verificador. Los ensayos ejecutables y la comparación de implementaciones aportan evidencia adicional. La correspondencia completa entre el código del simulador y las hipótesis reales del teorema sigue abierta.

Para repetir los controles con la biblioteca estándar de Python 3, ejecutar desde esta carpeta

```bash
python3 -I -S -B controller.py
```

Para verificar también los teoremas se necesitan Lean 4.38.0-rc2, Mathlib en la [revisión de la 0.30](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) y sus dependencias ya compiladas en `LEAN_PATH`. El verificador recompila 15 módulos previos desde la carpeta pública `source/arm`. Si se dispone de otra copia de la 0.30, definir `ARM_BASE` con la ruta absoluta de esa carpeta. El verificador comprueba sus manifiestos antes de compilar. La reproducción no requiere acceso al kernel de OKHAM.

```bash
sha256sum --quiet -c SHA256SUMS
bash verify.sh
```
