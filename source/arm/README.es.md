# El brazo como calculadora y el intercambio como criterio

Dos preguntas conectan este estudio con el [apéndice del péndulo 0.29](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/a3f70b14e8b319b7012460fb1ec754f8162f6d48/supplements/pendulum-projection/README.md). ¿Puede la salida de un cálculo alimentar otro sin perder su significado? ¿Puede una interacción determinar qué información sigue siendo válida? La primera admite una construcción para expresiones finitas. La segunda admite reglas exactas de revisión una vez fijado qué significa conservar o predecir. Una preferencia entre futuros posibles exige más información.

## Una calculadora dentro de otra

Una entrada lleva un peso real firmado $w$ y una dirección. Para $u(θ)=(\cos θ,\sin θ)$ proyectamos radialmente sobre el perímetro del cuadrado.

$$
Q(v)=\frac{v}{\|v\|_\infty},\qquad C(v)=\frac{v}{\|v\|_2},
\qquad D(Q(u(θ)),w)=w\,e^{iθ}.
$$

[Square.lean](Square.lean) demuestra la inversión entre las dos fronteras y la recuperación del paso de realimentación si guardamos el radio. Elegimos esta proyección. La dirección sigue teniendo un grado de libertad. El ángulo pierde el número de vueltas. Un peso con fase cero admite cualquier lectura real, con su signo y escala. Al combinar medidas físicas corresponde al usuario del modelo fijar unidades compatibles y una conversión a fase adimensional.

Representamos una suma mediante una lista de brazos. Para sumar concatenamos listas. Para multiplicar formamos todos los pares entre las listas y combinamos cada par de entradas mediante

$$
((x,y),w)\odot((a,b),h)
=\left(Q(xa-yb,xb+ya),wh\right).
$$

La dirección resultante representa la suma de fases. Tras codificar las entradas, este producto usa aritmética, valores absolutos y máximos. El retorno a norma euclídea puede necesitar una raíz. [ArmCalculator.correct](Calculator.lean) prueba por inducción que **cualquier fórmula finita de sumas y productos** da la misma lectura que la aritmética compleja de sus entradas. Los resultados intermedios pueden alimentar el siguiente cálculo directamente. La lista puede crecer exponencialmente. El resultado depende de la representación elegida y las operaciones añadidas. No implica computación arbitraria, ventaja de coste ni precisión física ilimitada.

[Multiples.lean](Multiples.lean) y [SquareMultiples.lean](SquareMultiples.lean) verifican los múltiplos enteros de una fase y su composición. Si $q=(1,1/2)$, las direcciones doble y triple son $(3/4,1)$ y $(2/11,1)$. Al duplicar, las fases $0$ y $π$ dan la misma dirección. Esto distingue una transformación con pérdida de un cambio de coordenadas reversible.

## Recorrido de los términos de Riemann

Para $s=σ+it$, $σ>0$, y $n\ge1$, elegimos

$$
P_s(n)=\left(Q(u(-t\log n)),n^{-σ}\right),\qquad
D(P_s(n))=n^{-s},\qquad P_s(mn)=P_s(m)\odot P_s(n).
$$

[CubeScale.lean](CubeScale.lean) y [CubeProduct.lean](CubeProduct.lean) prueban que las entradas recorren la superficie lateral de $[-1,1]^2\times(0,1]$. Con la altura $2h-1$ se representan en la superficie lateral del cubo $[-1,1]^3$. A $s$ fijo la altura distingue todos los índices en aritmética exacta. Multiplicar $n$ por dos añade el giro $-t\log 2$ y multiplica la altura por $2^{-σ}$. Pasar a $n+1$ usa la razón variable $(n+1)/n$. Elevar la dirección a su múltiplo $k$ y la altura a su potencia $k$ corresponde al índice $n^k$.

La paridad se añade por separado. [Nested.lean](Nested.lean) aplica la misma calculadora a $S_M=\sum_{n=1}^M(-1)^{n-1}n^{-s}$. El control en [cube.py](cube.py) encadena $(S_{64}+A)(B+C)$ con tres medidas complejas y 130 brazos, con una única lectura final. La diferencia numérica de ese ejemplo fue cero a la precisión de la prueba.

Para $M=2N\ge2$, [TailBound.lean](TailBound.lean) acota el resto de la serie alternante emparejando términos y sumando diferencias de potencias. Si además $|V-S_M|\le δ$, $s\ne1$ y $d=1-2^{1-s}\ne0$, [ArmCalculator.zeta_error](Nested.lean) demuestra

$$
\left|\zeta(s)-\frac{V}{d}\right|
\le\frac{1}{|d|}\left(\frac{|s|}{2σ}(M-1)^{-σ}+δ\right).
$$

El primer término desciende al añadir brazos. El segundo cubre errores de entrada, cuantización y cálculo. Requiere una cota independiente. La división puede amplificar ambos errores. Se emplea la identidad del [módulo Eta original](projection/base/Eta.lean) en su dominio. Aquí se evalúan sumas y cotas puntuales.

| $s=1/2+3i$ | Diferencia de las dos sumas finitas de η | Error estimado frente a ζ | Cota de truncación para ζ |
|---:|---:|---:|---:|
| 64 brazos | 0 | 0,02976 | 0,1832 |
| 1 024 brazos | 1,11 × 10⁻¹⁶ | 0,007466 | 0,04545 |
| 16 384 brazos | 2,22 × 10⁻¹⁶ | 0,001867 | 0,01136 |

Las cotas de la tabla se redondean hacia arriba. La referencia numérica usa Euler–Maclaurin con seis correcciones y dos cortes. Es un contraste en coma flotante. En otra prueba, para 4 096 brazos y el mismo $s$, redondear las tres coordenadas a pasos $2^{-8},2^{-12},2^{-16}$ produjo distancias de 0,02534, 0,003271 y 0,000330 a la suma finita de η sin redondear. Con $s=2+3i$ y paso $2^{-12}$, 4 006 alturas se redondearon a cero. La precisión de representación limita la utilidad de prolongar el recorrido.

## Qué obliga a revisar un intercambio

El [selector anterior](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/blob/a3f70b14e8b319b7012460fb1ec754f8162f6d48/supplements/pendulum-projection/Selection.lean) medía fallos respecto a un objetivo suministrado. Aquí cambiamos la pregunta. Dada la relación $R$ de transiciones observadas, llamamos conservada a una lectura que vale lo mismo en ambos extremos de cada paso. Una propiedad es persistente si ser cierta antes obliga a que siga siendo cierta después. Son dos convenciones explícitas. El sistema recibe los extremos de cada paso y calcula qué reglas siguen siendo compatibles.

[Revision.lean](Revision.lean) demuestra para cualquier conjunto de estados las decisiones exactas al incorporar $a\to b$.

| Situación anterior | ¿Se invalida alguna lectura conservada? | ¿Se invalida alguna propiedad persistente? |
|---|---|---|
| Ya había un camino dirigido de $a$ a $b$ | No | No |
| Había conexión solo al ignorar la dirección | No | Sí |
| Pertenecían a componentes distintas | Sí | Sí |

Si $R^*$ denota todos los caminos, incluido el vacío, la actualización completa es

$$
(R\cup\{(a,b)\})^*=R^*\cup\{(x,y)\mid x R^* a\;\land\; b R^* y\}.
$$

Se puede calcular a partir del estado anterior y del nuevo intercambio. El camino representa una composición permitida por la relación registrada. Una observación directa puede ser nueva aunque sus consecuencias ya estuvieran implicadas. Se presupone que los estados distinguen los contextos que afectan a los pasos y que se pueden componer esas transiciones. Una observación errónea o una ley que cambie en el tiempo requieren otro tratamiento.

En [ArmRevision.arm_return](ArmRevision.lean) la regla publicada $θ\mapsto2θ+π/2$ produce la órbita $π/6\to5π/6\toπ/6$ módulo $2π$. El primer paso obliga a igualar las lecturas conservadas. Al regresar se descarta la afirmación «una vez en el segundo estado, siempre en él». Ninguna igualdad previa cambia. Las vueltas posteriores de esa órbita ya no añaden conexiones. [ArmEcho.lean](ArmEcho.lean) prueba además que, para la familia de registros, todo invariante real continuo de esta regla depende solo del radio. El ciclo impide una mejora estricta en cada paso no fijo.

[revision.py](revision.py) mantiene ambas relaciones y compara cada revisión con una enumeración independiente de predicados. En las 512 relaciones sobre tres estados, las nueve inserciones posibles por relación dan 3 456 casos sin revisión, 816 que revisan solo persistencia y 336 que revisan ambas familias.

### Qué memoria conservar para predecir

En un sistema determinista con transiciones parciales etiquetadas, dos estados pueden compartir memoria para predecir la ejecutabilidad de toda secuencia si y solo si admiten los mismos futuros. Al ejecutar $a$, el nuevo conjunto de futuros admite $w$ exactamente cuando antes admitía $aw$. Dos participantes sincronizados admiten la intersección de sus futuros. Si todo paso está siempre habilitado, esta interfaz por sí sola no distingue salidas.

[Continuations.lean](Continuations.lean) y [FiniteDiscovery.lean](FiniteDiscovery.lean) demuestran que con $N$ estados basta comparar palabras de longitud hasta $N-1$. La cota es óptima. Una ronda que no divide ninguna clase de estados certifica estabilidad. Para una prueba exhaustiva finita hacen falta un alfabeto finito y acceso suficiente a todos los estados. La cota limita la longitud, no el número de pruebas.

## Aprender una ley sin suministrar su fórmula

Supongamos observaciones completas y exactas de tres estados consecutivos $v_0,v_1,v_2$ de una misma transformación lineal real desconocida $T$ del plano. Escribamos $a=v_0$, $d=v_1-v_0$, $e=v_2-v_1$ y $[u,v]=\det(u,v)$. Si $[a,d]\ne0$, conocemos la acción en una base porque $Ta=a+d$ y $Td=e$.

$$
I(x)=\frac{[x,d]}{[a,d]},\qquad
Tx=I(x)(a+d)+\frac{[a,x]}{[a,d]}e.
$$

[Discovery.lean](Discovery.lean) prueba que existe un invariante lineal no nulo **si y solo si** $[d,e]=0$. En ese caso todos son proporcionales a $I$. Definamos $λ=[a,e]/[a,d]$. Si $|λ|<1$, todo invariante real continuo es función de $I$ y

$$
P(x)=I(x)\left(a+\frac{d}{1-λ}\right),\qquad
T^n x=P(x)+λ^n(x-P(x)).
$$

El punto $P(x)$ es el único fijo con la misma lectura. El cambio entre pasos sucesivos se multiplica por $λ$. Para dos leyes sobre el mismo plano con estas hipótesis, [Joint.lean](Joint.lean) demuestra que existe un invariante real continuo común no constante exactamente cuando las dos direcciones $d_1,d_2$ son paralelas. El reparto final puede diferir.

Con $(4,0),(3,2),(5/2,3)$ se obtiene $I(x,y)=(2x+y)/8$, $λ=1/2$ y límite $(2,4)$. La suma simple cambia. Se predice $(1/2,3)$ al partir de $(0,4)$. [Counterexample.lean](Counterexample.lean) construye una ley no lineal que reproduce **toda** la órbita inicial pero lleva $(0,4)$ a $(3/4,3)$. [identify.py](identify.py) comprueba 540 estados con aritmética racional sobre doce mapas y cinco preparaciones adicionales por mapa.

[PairExchange.lean](PairExchange.lean) estudia por separado dos depósitos con flujos $px$ y $qy$. El balance cerrado se introduce al construirlos. Para $0<p+q<2$ se deduce que toda lectura real continua conservada depende de $x+y$. Tres lecturas de una componente inicialmente móvil bastan para recuperar el multiplicador y su valor límite. La interpretación como cantidades no negativas requiere entradas no negativas y $p,q\in[0,1]$.

### Qué se puede modificar

Si exigimos alcanzar en un paso un estado que el siguiente intercambio deje intacto y permitimos cambios $x+k(Tx-x)$, [Intervention.lean](Intervention.lean) fuerza $k=1/(1-λ)$ para un estado en movimiento. Cuando $0<λ<1$ se requiere extrapolar. En el ejemplo $k=2$. Para $0<|λ|<1$, repetir únicamente la transformación ordinaria desde un estado móvil nunca alcanza exactamente ese límite en un número finito de pasos.

El requisito de detener el cambio y el mecanismo de intervención son aportaciones de diseño. [Symmetry.lean](Symmetry.lean) prueba que una regla determinista que respete el intercambio de dos etiquetas no puede elegir una sola de ellas ante un estado inicial y una historia completamente simétricos. Con cantidades desiguales, elegir la mayor o la menor respeta la misma simetría. Las reglas de compatibilidad permiten descartar contradicciones y no establecen por sí solas una preferencia universal.

## Evidencia y reproducción

Tres agentes trabajaron en paralelo en invariantes, memoria de futuros y límites de identificación. Hubo además una revisión independiente de los argumentos de revisión y de compatibilidad conjunta. El kernel de OKHAM demostró 13 de 19 consultas algebraicas enteras en tres tandas. El conector indicó verificación de 29 obligaciones de Lean. Las otras seis consultas alcanzaron límites de búsqueda o de expresión. Por ejemplo, la suma directa del balance agotó el presupuesto, pero se verificó la forma $x'-y=x-y'$ con $x'=x-a+b$ e $y'=y-b+a$. [KernelChecks.lean](KernelChecks.lean) reproduce las trece identidades admitidas, la equivalencia con $x'+y'=x+y$ y resultados adicionales. Los teoremas del plano, el péndulo y la calculadora se desarrollaron directamente en Lean.

La [salida de verificación](verification.txt) incluye 158 declaraciones auditadas en 20 módulos nuevos, entre ellas la definición de la equivalencia de fronteras. El recuento incluye lemas auxiliares. Se admiten únicamente las dependencias axiomáticas estándar indicadas en el verificador. Los ensayos de Python constituyen controles separados. No se usaron medidas de laboratorio.

Ejecutar desde este directorio con Lean 4.38.0-rc2 en PATH y LEAN_PATH apuntando a los directorios absolutos de compilación de [Mathlib](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) y sus dependencias. La carpeta [projection](projection/) incluye las siete dependencias públicas del apéndice anterior. Los controles numéricos funcionan con la biblioteca estándar de Python 3.

```bash
sha256sum --quiet -c SHA256SUMS
bash verify.sh
```

Para ejecutar solo el ejemplo de medidas, escalas y Riemann se puede usar `python3 -I -S -B cube.py`. El verificador recompila las dependencias públicas necesarias en un directorio temporal. La reproducción no exige acceso a OKHAM.
