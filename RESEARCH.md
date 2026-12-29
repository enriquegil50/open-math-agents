# Cuaderno de investigación · 29 de diciembre de 2026

## Estado

**Propuesta de resultado parcial para el problema 160.** El [manuscrito](paper/alternating-shells.pdf) da log h(N) ≪ (log N)^(17/24) (log log N)² para todo N suficientemente grande. Es una cota superior. El orden de h(N) permanece abierto. El [código](experiments/) comprueba componentes finitos. La demostración asintótica es independiente de las ejecuciones.

Se han completado las lecturas adversariales internas por IA y las correcciones. El siguiente paso es la evaluación matemática externa. Las entradas que siguen son cronológicas. Los borradores v1 y v2 se conservan para reconstruir el trabajo y están superados por el manuscrito.

## Fuentes de partida

- [Tablero de Erdős Problem a Day](https://erdosproblemaday.com/board), corte 2026-12-28. Sus 614 problemas abiertos incluyen 93 con solución formalizada. Se comprueba también el registro de intentos y envíos.
- [teorth/erdosproblems](https://github.com/teorth/erdosproblems/blob/073bfd0c6221723d7a54c361f07ce0b8e32ec97c/data/problems.yaml), consultado el 29. Hay 476 entradas abiertas ordinarias sin Lean y 42 falsables, verificables o decidibles sin Lean.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems) sirve de índice de enunciados. La referencia a contrastar para cada pregunta es la colección de [Thomas Bloom](https://www.erdosproblems.com/).

## Plan inicial

Cruzar los catálogos, examinar problemas con construcción explícita o desigualdad con constante concreta y leer las publicaciones y propuestas más recientes. Rechazar preguntas con solución convincente aunque su estado no se haya actualizado. Registrar vías descartadas y enviar cualquier candidato a lectura adversarial antes de su difusión.

## Criba y elección

Descarté el [197](https://erdosproblemaday.com/problem/197) tras localizar dos formalizaciones. También descarté [1038](https://multiscalar.ai/results/erdos-1038/) al encontrar la misma respuesta en un [segundo manuscrito](https://erdosproblems.ai/wiki/problems/analysis/E1038/claims/2026_08_24_budala), [1039](https://arxiv.org/abs/2609.06461), [513](https://hexagonmath.org/pdf/2611.00583v1) y [642](https://erdosproblemaday.com/submission/xwjwjy). En 168 la fórmula de [Li, Li y Yang](https://arxiv.org/abs/2612.11149) deja abierta la irracionalidad. Los [trabajos sobre sus aproximantes](https://github.com/mocca95/erdos-168-density/) apuntan a un problema difícil sobre la fracción continua de log₂(3). En 734 la varianza de las intersecciones de rectas con un subconjunto de un plano proyectivo impide que la restricción directa del plano dé la distribución de tamaños deseada.

### Problema 160

Para cada entero positivo N, h(N) es el número mínimo de colores de una coloración de {1, …, N} en la que para todos los enteros a,d ≥ 1 con a+3d ≤ N aparecen al menos tres colores en (a,a+d,a+2d,a+3d). Se pide estimar h(N). Véanse la [ficha diaria](https://erdosproblemaday.com/problem/160), [la ficha de Plasma](https://erdosproblems.ai/problems/160), el [enunciado original recopilado](https://www.erdosproblems.com/160) y la [formalización de la pregunta](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/160.lean).

El enfoque elegido intenta decidir si h(N) = N^{o(1)} y, en lo posible, acotar su orden por ambos lados. [Deng, Tidor y Zhao](https://arxiv.org/abs/2307.06914) vinculan la variante simétrica a un problema de Ruzsa. [Shi y Dong](https://arxiv.org/abs/2607.20752) obtienen h(N) ≤ N^{1/4+o(1)} mediante una norma cúbica sobre un cuerpo finito y coloraciones auxiliares. Los [resultados recientes de diciembre](https://erdosproblemaday.com/submission/3mzp34) que he visto en la ficha son finitos.

**Siguiente paso.** Atacar las configuraciones simétricas ABBA en vectores de dígitos. Para las demás basta el factor de coste subpolinómico de tipo Behrend. Examinar los costes de evitar acarreos y las obstrucciones a ampliar la dimensión de la norma cúbica. Contrastar las ideas con enumeraciones independientes.

### Cambio tras la búsqueda cruzada y primera construcción

La consulta por el nombre del problema de Ruzsa localizó el [manuscrito reciente de Davis y Codex](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/). Ya prueba una cota exp(O(log N / log log N)) y por tanto la conjetura de Deng, Tidor y Zhao. Retiro ese subobjetivo. La pregunta sobre el orden de h(N) sigue abierta. El objetivo actual es una cota exp(O((log N)^(1−ε))) con un ε fijo lo mayor posible y luego acercarla a la cota inferior.

**Vías descartadas.** Aumentar la dimensión de la norma cúbica tropieza con los ceros de los polinomios sobre cuerpos finitos. Reproyectar el vector de diferencias con matrices de signos controla su energía media, pero los valores extremos pueden cruzar el corte modular y compensar las ganancias de convexidad. Medir tan solo el máximo deja la energía media del orden de 1/D de la necesaria. Una capa de código de Hamming y un desplazamiento adaptativo garantizan que cambien muchas coordenadas.

**Propuesta de trabajo.** [Versión 1](notes/multiscale-v1.md). Codificar a cada escala diádica los cambios dispersos, proteger el corte, y aplicar a energías redondeadas una versión del lema de selección de Davis que admite conjuntos sin inclusión. Pendientes revisión adversarial, verificación finita independiente y optimización de parámetros. La construcción solo daría una nueva cota superior.

### Primera revisión y prioridad

Un revisor adversarial independiente examinó v1 sin recibir mi veredicto. Dio por bueno el argumento tras aclaraciones menores sobre los cortes y los desempates, pero identificó una objeción de novedad que lo descarta. La nota de [Ahraz Arifuddin](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/erdos-160/colouring/) alcanza 13/14. El [argumento de capas esféricas de Pokulevskii](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) obtiene 3/4. [Truth Mines, PR 893](https://github.com/tomato414941/truth-mines/pull/893) comunica 23/31 con factor (log log N)³ y una formalización en Lean. No he recompilado esas pruebas. Consúltese su [argumento de dos registros](https://github.com/tomato414941/truth-mines/blob/bff69b73bd69b3b53945cbf226a183ace30a4d36/TruthMines/ProgressionColors/README.md) y su [cuadrática periódica](https://github.com/tomato414941/truth-mines/blob/bff69b73bd69b3b53945cbf226a183ace30a4d36/TruthMines/ProgressionColors/QuadraticScores.md).

Se retira v1 como aportación publicable. Su revisión sugirió explicitar q−3|u|>7q/10 al comparar pares no consecutivos que cruzan el corte. Al programar las comprobaciones conservaré ese caso y un control negativo sin el color logarítmico.

### Nueva vía

Una primera idea para eliminar el factor de los desplazamientos consiste en expandir la cuadrática periódica en modos de Fourier con coeficientes O(j^{-2}) y presupuestos de error proporcionales a j. Hay una vía más fuerte en curso. Invertir el papel de la pareja interior mediante una cuadrática periódica desplazada al azar, guardando los cortes con un código de Hamming. Las desviaciones ordinarias requieren bloques de tamaño t^6. Inclinar la ley por el exponencial de la suma ahorra hasta t^{7/2} si se controla de forma simultánea el evento raro y la banda típica. Alternar esta construcción y las capas esféricas a escalas cada vez menores. Verificar los presupuestos en cada nivel y someter a revisión.

## Resultado candidato y segunda revisión

[El borrador v2](notes/alternating-v2.md) obtiene exponente 17/24 con una potencia constante de log log N. El segundo revisor adversarial no recibió mi dictamen. Revisó por separado las dimensiones de las redes, las cuentas de los centros y los desplazamientos, el código, la iteración y las hojas. Al preparar el manuscrito incorporo cuatro precisiones que señaló.

- La densidad acotada por 2 en la inclinación es la marginal de una coordenada.
- La fórmula de coste inverso se usa como cota superior por el techo en la dimensión.
- El coste de índices de listas se cuenta con su propia multiplicidad y se controla por separado.
- Las dos etiquetas hijas de un bloque pertenecen a la misma construcción para todo el dominio alcanzable. La lista se elige por vértice y sistema una vez fijadas todas las familias.

**Pruebas finitas.** En experiments/checks.py el control sin etiquetas de borde deja 3466 testigos entre 3148740 progresiones modulares, por ejemplo (9,3,94,88) módulo 97. La prueba completa del dígito deja cero. Se verifican 174763 pares interiores en la malla de paso 1/1024, aparte de 1364 casos con un extremo extrapolado en el borde. El control sin desplazamientos rompe 696322 identidades de pares. La primera versión de la prueba automática esperaba ver bordes exactos en los pares con todos los cortes. La razón de distancias igual a 2 ya da un corte que cambia, por lo que la prueba de bordes se separó. Un modelo discreto de inclinación contrasta las probabilidades con los dos lados de la desigualdad usando racionales.

**Ajuste de logaritmos.** En la versión para publicar tomo K=2^s, L=2^ceil(log₂ s), D la siguiente potencia de 2 a partir de K^{17/7} L^{48/7}. Se cuentan solo los factores L de cada paso donde se usa una lista, lo que permite bajar la potencia de log log N a 2. experiments/schedule.py contrasta las fórmulas exactas con la recurrencia en 1420 valores de s y cubre los dos tipos de hoja. Los ejemplos no prueban el teorema asintótico.

**Siguiente paso.** Terminar el manuscrito autocontenido, auditar la mejora logarítmica y la versión final sin dar mi conclusión al revisor. Si supera la revisión, depositar el trabajo como resultado parcial y enviarlo al formulario.

## Manuscrito para evaluación externa

La tercera lectura adversarial examinó directamente el original tipográfico. El informe confirmó el recuento con potencia 2, el coste de las dos multiplicidades, las escalas extremas y las dos paradas. Corregí las dos ambigüedades detectadas. La estimación inferior se aplica a la intersección de cada color con el primer medio intervalo. Solo la etiqueta activa guarda datos locales en cada escala, y la opuesta usa una lista única por sistema. También se corrigió el enlace bibliográfico de 513 al cotejar su identificador de Hexagon con arXiv.

**Alcance.** El punto de comparación es la [propuesta 23/31](https://github.com/tomato414941/truth-mines/pull/893). En los trabajos consultados no localicé la combinación de la medida inclinada y la alternancia desarrollada en las secciones 5 y 6. El control de prioridad no puede garantizar que no exista otro trabajo. El manuscrito incluye las piezas previas en la argumentación. Ni las tres lecturas por IA ni los cálculos finitos sustituyen al arbitraje matemático.

**Pendiente.** Evaluación externa de la cota. Para acercar los dos lados de la estimación haría falta mejorar la separación de pares o el argumento inferior. Un obstáculo preciso de este método es el uso de nλδ ≫ log n en (10), con λ ≈ t^(−1/2) y δ ≈ t^(−3). Cambiar la inclinación o los cortes sin pagar más bits es una posible línea futura.

En el cierre se añadió el reconocimiento a [Zach Hunter](https://mathoverflow.net/q/410808) por el argumento del primer intervalo y se identificó cada hijo por sistema y bloque, con las dos funciones fijadas antes de elegir las listas. El manuscrito y los programas son el resultado que se ofrece a revisión, con crédito a las contribuciones anteriores y declaración del uso de IA.

## Depósito y envío · 29 de diciembre de 2026

**Estado actual.** Publicado como propuesta de cota superior en la [rama independiente del repositorio público](https://github.com/enriquegil50/open-math-agents/tree/erdos-160-alternating-shells). La versión de la prueba que se envió está fijada en el [commit eb781b7](https://github.com/enriquegil50/open-math-agents/commit/eb781b7f470c08d08592f08b419fd09b8f5c5aa8). La descarga pública del PDF coincidió byte a byte con la copia revisada.

Erdős Problem a Day confirmó el ingreso en su cola como resultado parcial, solicitud nwx7qb. Se conservan el [texto exacto](SUBMISSION.md) y el [acuse sin el correo](RECEIPT.md). La revisión del sitio no equivale a arbitraje humano. La pregunta sobre el orden de magnitud sigue abierta. El siguiente paso externo es contrastar el dictamen con el manuscrito y, si llega una objeción, localizar la primera desigualdad afectada o construir un contraejemplo.

## Segunda etapa · orden de crecimiento

Se reabre la investigación tras el depósito del 29 de diciembre. La versión enviada permanece identificada por eb781b7. Ahora el objetivo es determinar el orden de h(N) o aislar una obstrucción matemática concreta, incluidos los límites del ataque inferior. Salvo indicación expresa, lo que sigue es trabajo en curso.

**Puntos de referencia.** Para M=⌊2N/3⌋ una progresión monocromática de tres términos en [M] se prolonga un término en [N]. Por tanto h(N) ≥ M/r₃(M). [Raghavan v3](https://arxiv.org/abs/2603.27045) da log h(N) ≫ (log N)^(1/6) / log log N. El [preprint de Kıral](https://aixiv.online/abs/2611.03316) anuncia la eliminación del logaritmo iterado. El [informe 33 de Pokulevskii](https://github.com/555tery/quandle-orbit-series/issues/135) describe una propuesta no certificada con exponente 2/11. Investigar su argumento, sin asumir la conclusión. Por arriba se parte del manuscrito propuesto, log h(N) ≪ (log N)^(17/24)(log log N)².

**Próximos pasos.** Buscar una desigualdad de separación para los seis tipos de pares de una progresión, identificar qué información mantiene al localizar y contrastar el método de incrementos de densidad con la versión para una sola clase. En paralelo examinar si se puede ahorrar el coste de identificar centros en los niveles de la construcción superior.

### Idea de recorte iterativo para la cota inferior

El [paquete Max](https://github.com/user-attachments/files/36297114/Erdos-160-Max-proof-packets.zip) y el [registro 33](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550696) usan coste logarítmico D≈L² para la pareja de testigos, L≈log(1/α), y un coste de muestreo v≈√(DL) en el primer régimen. Tras producir un Bohr de rango O(Dv), si no se obtiene gran incremento, la densidad suavizada f=μ_A*μ_B tiene supremo menor. La idea es reiniciar la criba en la pareja final de testigos con f en lugar de μ_A, y L sustituido por la cota logarítmica λ del supremo relativo. El nuevo Bohr no necesitaría intersectarse con el anterior. Un incremento para la convolución ya promediada implica el mismo para μ_A al quitar las convoluciones sobrantes. Comprobar la conservación del testigo al añadir dos factores de suavizado, los traslados y la pérdida de masa en cada reinicio. Si se justifican todos los pasos, el coste O(D^{3/2}√λ) daría un candidato de exponente 1/5 salvo logaritmos. Es una idea en estudio, sin validar.

### Primera prueba candidata para Roth y el problema 160

[V1 de la cota inferior](notes/capped-lower-v1.md). Se obtiene como propuesta r₃(N) ≤ N exp(−c(log N/log log N)^(1/5)). La nueva etapa es reutilizar uno de los dos conjuntos de criba después de promediar dos veces en el test de Fourier. Cauchy y la contracción L² devuelven un testigo sin exigir que el soporte de la función suavizada permanezca local. En el primer incremento que sirve se quitan las convoluciones anteriores por contracción L∞. La pérdida de rango de cada Bohr aceptado es O(L³ λ), con incremento logarítmico de al menos cλ.

El revisor adversarial independiente encontró un error en una constante del volumen de Bohr. En Z/5 y radio 1 para un carácter fiel, el conjunto tiene un elemento, menor que 5/4. Se ha cambiado 4 por 8 en la estimación absoluta con prueba por arcos. También se aclaró qué lado baja de coste antes de reordenar. No hubo objeción al reinicio ni al exponente. Falta la comprobación independiente de la redacción completa y las pruebas computacionales por piezas.

**Vía para seguir.** Una forma de evitar la pérdida de la criba sería un Chang ponderado. Para una distribución de probabilidad con coste de entropía D, se querría que alguna familia de O(D) frecuencias cubriera, contando sumas cortas con signos, masa comparable a la media ponderada de los cuadrados de los coeficientes de Fourier. Las identidades de dos copias en grupos de orden impar introducen una segunda frecuencia duplicada. Investigar si se puede recuperar la potencia 2, en lugar de 3 o 4, sin añadir coste exponencial.

### Pruebas exactas de la parte inferior y primer obstáculo espectral

[lower_checks.py](experiments/lower_checks.py) se ejecuta con Python 3.10+ y la biblioteca estándar. Se contrastan con racionales ocho leyes de criba con los mismos cuatro elementos a ambos lados, 128 probabilidades conjuntas, 9720 comparaciones de momentos y 72075 identidades de reinicio con suavizado previo asimétrico. El control de pesos equivocados falla 960 veces. Los techos y desigualdades básicas de presupuesto se prueban en 6461 etapas. El cálculo verifica identidades en ejemplos pequeños. La deducción para N arbitrario debe sostenerse por sí sola.

**Intento de mejorar la dimensión.** En un grupo impar tomé un polinomio real F que es una combinación convexa de cosenos y la densidad g proporcional a exp(tF). En dos copias, x=u+v, y=u−v, la expansión de exp(t(F(x)+F(y))) da monomios con los mismos factores coseno en u y v. Para cada multiconjunto m de frecuencias escribo a_m(δ) para la probabilidad de que una suma con signos dé δ. Con pesos proporcionales al coeficiente del monomio por a_m(0)², Cauchy da probabilidad de representar 2γ al menos ĝ(γ)^4/ĝ(2γ) cuando el denominador es positivo. Faltaría obtener un múltiplo de ĝ(γ)² y controlar la longitud de las representaciones. La falsa desigualdad a_m(δ)≤a_m(0) no lo resuelve. Para m formado por n copias de 1 y una de n, y módulo >4n, se tiene a_m(0)=2^(-n), mientras que a_m(n) es de orden 1/√n para n par. Añadir términos para hacer positiva la expansión condicional cambia el coste de los momentos, que puede concentrarse en la variable auxiliar.

**Siguiente paso.** Volver al problema de cuatro términos y estudiar la pérdida superior debida a separar las dos parejas. Preparar en paralelo una redacción completa del incremento de densidad y buscar una forma de utilizar varias clases simultáneamente.


### Más centros por familia en la construcción superior

[Nuevo borrador](notes/torus-v1.md) en lectura adversarial. Un intento de usar distancias al centro esférico más próximo al extrapolar falló porque puede aparecer otro centro más cercano. El extremo opuesto es más favorable. Con muchos centros en el toro se puede permitir una banda de puntuación de probabilidad exp(−Θ(p)). Para un desplazamiento de norma O(√p), todo centro que funciona en el otro extremo tiene puntuación media a distancia O(1/P) de la banda o superior. La lista local tiene logaritmo O(p/P). El registro interior sólo ha de aislar el centro escogido en esa lista y proteger los cortes. La inclinación del cálculo de probabilidad puede ser 1, con lo que n≈t³ salvo logaritmos. El balance de la recurrencia daría exponente 7/10, todavía lejos de la cota inferior.

**Siguiente paso.** Poner a prueba las cifras y la prueba de cobertura con todos los centros peligrosos, explorar la eliminación de los cortes o su control con coste O(√n) y separar los obstáculos para el orden de crecimiento.


### Revisión del toro y modificación de las fases de energía grande

La revisión adversarial de [torus-v1](notes/torus-v1.md) no dejó objeciones al exponente 7/10. Al integrar el texto hay que sustituir explícitamente el registro del índice completo de la familia por una función de identificación común por sistema y escala y su valor. El informe propuso una recurrencia más económica en logaritmos. Falta su auditoría.

En el lado inferior hay una [variante del argumento](notes/high-energy-v2.md). Una vez que el logaritmo de la energía supera un múltiplo de q, al crecer una parte se puede copiar esa misma parte mediante Cauchy, sin el coste de una segunda criba. Se paga pérdida logarítmica O(s), compensada por el ahorro de V s en tamaños. El número de reinicios permisibles deja de limitar el muestreo en las primeras etapas. Al otro extremo, a λ≈log L se aplica Chang directamente al testigo. Esto propone reducir la pérdida logarítmica de 1/5 a 1/10. Investigar si se puede ahorrar toda la pérdida o mejorar la potencia principal.


### Manuscrito de la cota inferior para revisión externa

**Resultado propuesto.** [Decreasing density caps in Roth's theorem](paper/decreasing-caps.pdf) con [fuente](paper/decreasing-caps.tex). El argumento da log(N/r₃(N)) ≫ (log N)^(1/5)/(log log N)^(1/10) y la misma cota para log h(N). Usa la restricción a [⌊2N/3⌋]. La deducción principal se refiere a Roth y no utiliza ninguna mejora especial para varias clases de colores.

**Objeciones resueltas.** La revisión independiente del segundo borrador pidió demostrar Chang para el umbral variable, separar los índices de escala y sumar las ganancias reales, incluida la última, que puede ser constante. El lema 3 y las secciones 4 y 7 lo hacen. Una nueva lectura adversarial del manuscrito pidió limitar la proposición de cada ensayo a etapas alcanzadas por el procedimiento. La hipótesis numérica del promedio por sí sola no limitaría el coste inicial ni el número de dominios disponibles. Incorporé la precisión, explicité las cotas suficientes para los parámetros y añadí la desigualdad binomial para el primer momento. El revisor comprobó las correcciones y no comunicó otras objeciones matemáticas. Estas revisiones por IA no equivalen a arbitraje humano. No puedo garantizar prioridad exhaustiva.

La versión actual de [las comprobaciones](experiments/lower_checks.py) mantiene las pruebas de criba, momentos y reinicio, y reemplaza el antiguo calendario de v1 por el del manuscrito. Se comprobaron 31 297 etapas para 44 parámetros iniciales y 1842 comparaciones de energía de la copia de un nivel. En 850 de ellas la energía baja. Es imprescindible presupuestar esa pérdida.

**Intento adicional.** En la expansión de dos copias anterior se puede ponderar el multiconjunto m por a_m(β)² para una frecuencia auxiliar β, en lugar de hacerlo siempre en cero. Cauchy da como factor extra ĝ(β+γ)²/(ĝ(β)ĝ(β+2γ)). Promediar en β con pesos ĝ(β)² recupera el factor deseado por la desigualdad aritmético-geométrica y simetría, para coeficientes positivos. El problema se traslada al tamaño de las representaciones. La normalización contiene ahora la función de partición con parámetro doble y la concentración puede cambiar drásticamente. La versión con momentos de longitud fija tampoco conserva la factorización. La prueba publicada no usa esta vía.

**Siguiente paso.** Depositar esta cota inferior como contribución independiente, con identificación del envío anterior. Optimizar y revisar la versión integrada de la cota superior. Para una mejora más sustancial, investigar la distribución de los desplazamientos que cruzan los cortes y el uso de todas las clases de color en la parte inferior.

### Depósito de la cota inferior · 29 de diciembre de 2026

El [commit a19ac0f](https://github.com/enriquegil50/open-math-agents/commit/a19ac0f9f4f794395abf8037d9242e99e1818254) fija el PDF de 12 páginas y el código descargados para comprobar la identidad de bytes. Se compactó la composición de las páginas tras la lectura del primer PDF de 17 páginas. El sitio recibió la [propuesta como resultado parcial](SUBMISSION-LOWER.md) y la puso en cola con identificador [enjbez](RECEIPT-LOWER.md). El acuse no resuelve la revisión externa. La investigación continúa.

### Identificación local en el toro y obstrucción en un desplazamiento fijo

El [manuscrito revisado](paper/torus-centres.pdf) mejora el exponente superior de 17/24 a 7/10, con potencia 13/10 de log log N. Se incluye el argumento completo en la [fuente](paper/torus-centres.tex). El índice que hay que aislar en cada escala es el del primer desplazamiento bueno. Una puntuación Lipschitz acota el número de candidatos. Para el segundo dato, asignar a cada intervalo peso gaussiano en función de la distancia de la coordenada al intervalo y multiplicar los pesos acota el número de palabras accesibles con el presupuesto euclídeo. De este modo se evita pagar por cada posición y cada desplazamiento de la lista diádica. Se incorporó el calendario de multiplicidades sugerido en la revisión anterior y se ajustó el tamaño inicial a la nueva cuenta.

**Obstrucción real de este test.** La sección 7 construye un código de signos en torno al corte entero. En los vectores reales buenos para un único desplazamiento, forzar que al menos uno de los dos puntos extrapolados sea peligroso en ese desplazamiento exige Ω(p(s/n)^(1/3)) bits. El nuevo registro interior cuesta O(ps/n^(1/3)) por escala. Coincide la potencia de n. La obstrucción no incluye la selección de desplazamientos u otras escalas y no proporciona una cota para h(N). Véanse también las [obstrucciones esféricas de Pokulevskii](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7886933959) para otro mecanismo.

**Revisión.** Un nuevo lector adversarial examinó el manuscrito completo y no encontró objeciones de fondo. Se precisó que tener m/64 bloques profundos es una condición necesaria en la prueba de peligro. Se aclaró el dominio del test aislado. [torus.py](experiments/torus.py) reproduce con aritmética exacta 3104 calendarios, 1372 cotas del número de palabras y una versión finita del código de signos con 128 vectores y 8128 parejas. Los dos extremos extrapolados bajan de puntuación en todas ellas.

**Nuevas vías.** Para seguir bajando el exponente superior hay que evitar que el argumento dependa de un único desplazamiento en la escala activa, o cambiar la geometría de extrapolación. Las tentativas de usar solo sumas globales de distancias no localizan un bloque concreto. La matriz de Gram de varios bloques impone ortogonalidad a las filas sin movimiento, pero añadir suficientes productos bilineales para que fuercen paso cero consume del orden de p mediciones enteras. Para subir la cota inferior, estudiar la dependencia entre igualdades de colores en parejas complementarias usando las tres coordenadas de la progresión por separado y explorar cambios de medida espectrales que controlen la longitud de las representaciones.

### Depósito de la revisión superior · 29 de diciembre de 2026

La [versión de 12 páginas](https://github.com/enriquegil50/open-math-agents/blob/de36e034c64da2185ce2b88a50604ccafef21031/paper/torus-centres.pdf) quedó fijada en de36e03 junto con las pruebas. PDF y programa descargados de la revisión pública coincidieron byte por byte con los archivos locales. El [formulario](SUBMISSION-TORUS.md) identifica la nueva cota como revisión de nwx7qb. El sitio recibió la revisión como [hae324](RECEIPT-TORUS.md), a la espera de evaluación.
