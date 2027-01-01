# Predecir la quinta lectura y escoger un giro

Se usan contrastes exactos $x_j=2P_j-1=\Re Z_j$, con $Z_j=Z_0e^{ijh}$, $0<|Z_0|\le1$ y $\sin h\ne0$. El paso $h$ es constante durante el muestreo. Escribimos $(x,y,z,w)=(x_0,x_1,x_2,x_3)$, $c=\cos h$ y $Z_3=w+iB$. La decisión busca maximizar la próxima probabilidad del puerto positivo.

## Qué identifican las lecturas

Por la recurrencia de `ArmSampling.recurrence` y la predicción de `ArmFringe.four_predict` en este apéndice, y tomando la parte real de $Z_3e^{-ih}$,

$$c=\frac{y(x+z)+z(y+w)}{2(y^2+z^2)},\qquad x_4=2cw-z,\qquad z-cw=B\sin h.$$

Un cambio de paso a dos giros calibrados $\pm\delta$ produce

$$P(\pm\delta)=\frac{1+w\cos\delta\mp B\sin\delta}{2},\qquad P(+\delta)-P(-\delta)=-B\sin\delta.$$

Se conoce $|B|=|z-cw|/\sqrt{1-c^2}$ y, por tanto, el **valor** óptimo $(1+w\cos\delta+|B\sin\delta|)/2$. Para asignarlo a un giro importa la orientación. Conjugando a la vez $Z_0$ y $e^{ih}$ se conserva toda la serie de lecturas y se cambia $B$ por $-B$. Si se admiten ambas historias y $B\sin\delta\ne0$, incluso un decisor arbitrario que solo recibe esa serie falla en una de ellas.

En el ejemplo de `controls.py`, $Z_0=(4+2i)/5$ y $e^{ih}=(3+4i)/5$. Sus conjugados dan las mismas cuatro probabilidades $(9/10,29/50,49/250,69/1250)$ y la misma quinta $1689/6250$. A partir de la cuarta, con $B=-58/625$, los giros $+\pi/2,-\pi/2$ dan $683/1250,567/1250$. La historia conjugada invierte el orden. La diferencia es $58/625$.

Si se conoce el signo de $\sin h$, queda determinado $B$. Una lectura adicional de cuadratura calibrada $+\pi/2$ en la misma preparación también da $B=1-2P(+\pi/2)$. Si las órdenes significan **repetir o deshacer el paso propio**, la diferencia ya es $cw-z$, incluso con orientación desconocida. Si $B\sin\delta=0$, hay empate.

## Límite del dispositivo

Una secuencia prefijada de rotaciones, proyecciones lineales y sumas con coeficientes fijos, incluso con referencias constantes, da una función afín del estado inicial. Sobre la circunferencia de fases a radio fijo toda salida escalar toma la forma $a+b\cos\theta+d\sin\theta$. No puede emitir dos órdenes discretas distintas para toda esa familia por continuidad. Tampoco puede producir directamente el máximo anterior cuando $\sin\delta\ne0$. La media de una salida afín en dos estados antípodas es constante y la del máximo depende de $|B|$. Un contraste con signo sí puede ser lineal. Convertir su signo en una de dos rotaciones exige una operación adicional.

La restricción del dominio importa. Sobre $B=\pm b$ conocido en módulo, $b>0$, y $\sin\delta>0$, $-B/b$ ya codifica la orden óptima como $\pm1$. Para datos discretos, una salida afín existe exactamente si las etiquetas respetan todas las dependencias afines entre las entradas. Leer una etiqueta no implementa por sí solo el giro condicionado.

Por ejemplo, tras dos pulsos externos de entrada como en `Projection.lean`, con radio conocido $r$, las sumas de bits $0,1,2$ producen $X=1-r,1,1+r$. Una sola salida afín en $X$ no puede dar NAND, pues la etiqueta central $1$ debería ser la media de $1$ y $0$. En cambio, con la segunda proyección $X'=1+r\sin\theta$ y referencia constante, $(1+(X'-X)/r)/2$ sí entrega exactamente $1,1,0$ en esos tres estados. Los pulsos condicionados por las entradas siguen siendo un recurso externo.

## Cuándo la quinta lectura admite un predictor lineal fijo

Supónganse todas las fases iniciales a radio fijo para cada paso permitido. Un único predictor afín de $x_4$ desde las cuatro lecturas, independiente de $h$, existe **si y solo si se permiten a lo sumo dos cosenos distintos** en el régimen no degenerado. Las fases opuestas eliminan la constante. Probar las dos cuadraturas obliga a que $e^{ih}$ sea raíz del polinomio real $t^4-\sum_{j=0}^3a_jt^j$ del predictor. Cada coseno distinto aporta dos raíces conjugadas distintas. Recíprocamente, para $c_1,c_2$ permitidos, posiblemente iguales, el producto $(t^2-2c_1t+1)(t^2-2c_2t+1)$ da

$$x_4=2(c_1+c_2)(w+y)-(2+4c_1c_2)z-x.$$

Así, para tres o más cosenos, la fórmula racional de cuatro lecturas sigue prediciendo la quinta, pero supera la clase afín fija. El argumento se refiere al cálculo desde cuatro datos almacenados. Esperar una rotación más y medirla es un experimento distinto. El límite para salidas binarias continuas se comprueba en [AffineLimit.lean](AffineLimit.lean) y la simetría de las lecturas del brazo en [Identifiability.lean](Identifiability.lean). La clasificación de los predictores lineales de la quinta lectura se argumenta aquí y se ilustra en [limits.py](limits.py). No se ha formalizado esa clasificación en Lean ni se ha probado el montaje en laboratorio.
