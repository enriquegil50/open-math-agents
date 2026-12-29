# Cuaderno de investigación · 29 de diciembre de 2026

## Estado

**Dos cotas propuestas para el problema 160.** El [argumento inferior](paper/entropy.pdf) propone log h(N) ≫ (log N / log log N)^(5/24) mediante una cota para Roth. El [argumento superior](paper/random-centres.pdf) da log h(N) ≪ (log N)^(13/19)(log log N)^(46/19). El orden de h(N) permanece abierto. Un [suplemento](paper/record-cost.pdf) prueba una limitación del método superior anterior de cortes periódicos sobre cajas completas. Se sigue investigando. Los depósitos, las revisiones adversariales por IA y los envíos se registran en las entradas cronológicas. El [código](experiments/) comprueba componentes finitos. Las demostraciones asintóticas son independientes de las ejecuciones.

Las entradas son cronológicas. En particular el primer manuscrito superior y los borradores v1 y v2 quedan superados. El trabajo no publicado está al final del cuaderno.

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

### Vía directa para la parte inferior · capas de signos

Para una capa $A\in \{0,\ldots,r-1\}^m$ y un signo $v\in\mathbb F_2^m$ consideré el color $c_A(v)$ del punto $\sum_i (-1)^{v_i}3^{A_i}a_i$ tras un traslado fijo. Sean $S\ne0$ una máscara binaria y $B=A+S$, sin rebasar el tope de las capas. Los puntos asociados a $(B,v),(A,v),(A,v+S),(B,v+S)$ son una progresión. Basta evitar la anulación de las subsumas con signos, por ejemplo por separación de dígitos. Luego no pueden darse juntas las igualdades de colores dentro de A y dentro de B en esa pareja de signos. Mantener sólo estas restricciones define un modelo auxiliar.

En la versión cíclica se toma la suma de capas módulo r. Para r impar al menos 3, sirve el grupo de orden $Q=(3^r-1)/2$, coprimo con 6. La etiqueta de borde de la reducción de dígitos convierte una coloración de $[Q]$ en una del grupo con coste adicional constante en bits. La probabilidad de anulación de cada subsuma no vacía es $1/Q$ con coeficientes independientes uniformes. Hay a lo sumo $(1+2r)^m-1$ subsumas que comprobar. Así se realiza el modelo al menos para $m<\log Q/\log(1+2r)$. Para r=2 esta realización no ofrece dimensiones crecientes.

**Dos límites del modelo.**

- En el ciclo impar, para S fija no nula y v fijo, las capas A con $c_A(v)=c_A(v+S)$ no son consecutivas en ninguna órbita de longitud r. Su proporción es a lo sumo $(r-1)/(2r)$. Al promediar también en S y v y añadir el caso S=0 la cota superior es $2^{-m}+(1-2^{-m})(r-1)/(2r)$. Cauchy da una cota inferior de $1/k$ para k colores. Con dos colores se deduce $2^m\le r+1$. Para tres o más el argumento ya no da crecimiento.
- En el ciclo de dos capas supóngase además que cada fila es lineal en los signos y devuelve $\ell$ bits. La matriz sobre $\mathbb F_2$ con entrada $H(A,B)=1_{c_A(A+B)=0}$ tiene rango a lo sumo $\sum_{j\le\ell}\binom mj$, pues cada fila es un polinomio de grado a lo sumo $\ell$ en B. El producto entrada a entrada de H y su traspuesta es la identidad, así que el cuadrado de este rango es al menos $2^m$. Esto exige $\ell=\Omega(m)$ bajo esas dos hipótesis. No vale trasladar el cálculo a las capas con extremos, donde sólo se controlan las parejas comparables, ni suponer que la coloración original es lineal.

[sign_layers.py](experiments/sign_layers.py) valida exhaustivamente 6752, 3840 y 108 restricciones individuales de tres tablas de dos colores. Con la opción `--search` y python-sat 1.9.dev28 se reproducen los ensayos SAT. En las capas con extremos y r=2 se encuentran filas lineales de un bit para m=5 y dos bits para m=8. Con un bit para m=6 se agotó el presupuesto, sin decisión. Los resultados del solver no se utilizan en las demostraciones.

**Siguiente paso.** Investigar la pérdida en el paso de energía alta a estructura aditiva y buscar una forma de incorporar las parejas complementarias sin imponer linealidad a las filas. En la parte superior hay que abordar la protección simultánea de cortes y escalas, pues el cálculo para un único desplazamiento alcanza una barrera de potencia.

### Dos muestras de signos y una nueva vía por la energía

El intento de arreglar la representación espectral con un código binario de longitud $O(k\log(1/\theta))$ y distancia mínima k falla por el peso de la diagonal. Para dos palabras a distancia k la contribución puede ser de orden $\theta^k$. Por cada palabra hay a lo sumo $\binom{O(k\log(1/\theta))}k$ parejas a esa distancia. Esto no alcanza a compensar la pareja de la palabra consigo misma. Tampoco una sola comparación de momentos impares y pares soluciona la normalización.

**Primer avance posterior a los depósitos.** [Borrador de reducción de la diferencia de energías](notes/energy-gap-v1.md). Desde un testigo W de energía b para f tomo $h=f*\mu_W$ y una muestra de desplazamientos de ley f con umbrales aleatorios. Exijo que todos los valores de h en los desplazamientos de un punto pasen su umbral. El punto decisivo es seleccionar muchas tuplas que sean traslaciones de la misma tupla y tomar como V el mayor conjunto de puntos que pasan en W. Los puntos malos se cuentan en un dominio ampliado. Así se obtiene otro conjunto X de traslaciones para el cual la energía de $f*\mu_V$ sobre X retiene casi toda b. Si la energía sobre V ya era grande se sigue directamente con V. La diferencia entre los logaritmos de la energía total y la observada se reduce a la mitad con error controlado.

La primera lectura adversarial examinó el argumento y la prueba base. No dejó objeciones de fondo. Pidió explicitar la contención del Bohr anterior en D, el control del soporte, el cambio de dominio de referencia y el uso de nombres distintos para dos parámetros. La aplicación propuesta mejora el orden inferior de $\log h(N)$ a $(\log N)^{1/5}\exp(c\sqrt{\log\log N})$ para un $c>0$. Es un borrador, sin arbitraje humano. Queda por hacer una comprobación independiente de la redacción definitiva.

**Vía para mejorar la potencia.** El coste de la última reducción depende del supremo de f, incluso cuando su energía es pequeña. Estoy probando separar f en bandas de amplitud comparable, trasladar muchas copias independientes de cada banda dispersa para que cubran una proporción controlada del grupo y promediar las autocorrelaciones. Las copias distintas añaden un término constante que se puede hacer pequeño. Quiero expresar el nuevo coste sólo en función del cociente de energías y ajustar la precisión en cada paso. Esto permitiría reducir la diferencia con un coste polinómico en su logaritmo.

### Reducción polinómica del coste final

[Versión 2](notes/polynomial-terminal-v2.md) sustituye la etapa final del manuscrito de recortes. Se permite una lista de funciones no negativas. La energía es la suma de las energías de las componentes. Se separan por tamaño y se toma el máximo de varias copias trasladadas al azar con una normalización cuadrática. Las copias diferentes sólo añaden un error uniforme, mientras que los términos diagonales sobreviven cuando en ambos extremos no aparecen otras copias. Con un criterio de aceptación de dos umbrales, el producto de los tamaños relativos de los dos testigos queda controlado. La parte final del calendario usa esa cota del producto.

El revisor adversarial no encontró objeciones de fondo tras comprobar las cotas del máximo, la separación, los dos regímenes, los conjuntos de Bohr y la transición desde el manuscrito anterior. El borrador da una potencia de 14/69 para la parte inferior, con una pérdida logarítmica que puede eliminarse subiendo el umbral de parada a $L^{1/7}(\log L)^4$, como observó el revisor. La validez asintótica no depende de la experimentación.

[energy_split.py](experiments/energy_split.py) verifica por aritmética exacta 127 desplazamientos en mezclas de máximos, 155 leyes de aceptación y 1465 comparaciones de fibras. En 114 desplazamientos falla la cota superior si se quita la constante aditiva. En el control módulo 7 con conteo de malos sólo en el testigo la energía final baja a 5/6 de la inicial. Los umbrales de la prueba correcta sí excluyen ese caso.

**Mejora en curso.** Basta aproximar la correlación cruzada entre la función y su promedio sobre W. Se pueden usar por separado las bandas de ambas y asignar a cada pareja un error. El producto de los dos supremos sustituye a la suma de sus cuadrados en el coste. Una vez pasada la prueba de muestreo se vuelve inmediatamente a la función inicial. Aprovechar también la ganancia real de densidad cuando sube la energía.

### Correlaciones cruzadas y potencia 26/127

[Manuscrito autocontenido](paper/paired-shifts.pdf) con [fuente](paper/paired-shifts.tex). La [versión 3](notes/paired-terminal-v3.md) de la última etapa introdujo dos listas, con bandas distintas para la función f y para su promedio h. En lugar de controlar toda la autocorrelación, se compara $\mathbb E_y f(y)h(y+x)$ con una suma de correlaciones de máximos trasladados. Esto da coste logarítmico de muestreo $u+s+O(\log(2+u)+\log(1/\epsilon))$, donde u acota la diferencia de logaritmos de las energías y s mide la pérdida permitida. Tras la comparación se vuelve a f. Al mantener la ganancia real de densidad a lo largo de los pasos, el coste por unidad de ganancia baja de nuevo.

La revisión adversarial de v3 comprobó la potencia 9/44 y sugirió mejorar los parámetros. En el manuscrito la potencia del presupuesto equilibrado es 3.45, la del cociente de energías en la primera parte es .37 y la división usa .267. El umbral para pasar de los recortes al nuevo lema es $H_*= L^{3/13}(\log L)^4$. Los rangos cuestan $O(L^3/\sqrt{H_*})$ por unidad de ganancia logarítmica. Así, $\log n\ll L^{127/26}$, lo que da la potencia inferior 26/127 tanto para $\log(N/r_3(N))$ como para $\log h(N)$.

**Revisión del texto final.** Una nueva lectura adversarial examinó el manuscrito completo sin recibir mi veredicto. Verificó la transferencia entre conjuntos, la positividad de las estimaciones iniciales, los dominios locales, la iteración, la desigualdad numérica más ajustada y el margen 1/325 del exponente que controla el rango. Incorporé las dos sugerencias, indicar el espectro preciso y dar el cálculo de la cota 8.8 con $U_0=10^4$. Las revisiones son por IA. La propuesta requiere evaluación matemática independiente, sin garantía de prioridad.

**Reproducción.** La comprobación de máximos incluye ahora 375 desplazamientos de parejas asimétricas con hasta 308 traslaciones. El control con traslaciones independientes falla 192 veces. Se verifican 4401 repartos de costes y las potencias críticas por aritmética exacta. La prueba del calendario previo con el nuevo umbral cubre 5697 etapas de 11 tamaños iniciales. La ejecución de make all pasó. El PDF final tiene 17 páginas.

**Siguiente paso.** Depositar esta revisión de enjbez y seguir buscando una mejora de orden, en particular una separación superior sin el coste de todos los cortes. La parte inferior aún usa sólo la obstrucción de tres términos de un mismo color.

### Depósito de la revisión inferior · 29 de diciembre de 2026

El [commit 9ba13c2](https://github.com/enriquegil50/open-math-agents/commit/9ba13c2a21b19989bc6aa1d007ae5b68444ad09b) fija la prueba y las comprobaciones. Se verificó la identidad de bytes del PDF y de energy_split.py tras descargarlos de la revisión pública. El [formulario](SUBMISSION-PAIRED.md) se envió como resultado parcial que sustituye a enjbez. El sitio confirmó el ingreso en cola con [identificador vnwpqf](RECEIPT-PAIRED.md). No se dispone aún de un veredicto matemático externo. Continúa la investigación.

### Mejorar la detección en el toro

[Nuevo argumento](notes/rounded-cuts-v1.md) y [prueba de una limitación](notes/rounded-obstruction.md) en revisión. Si h es la inversa de la raíz del período P y r vale $h^{3/2}$, el registro interior puede detectar hasta $O(n r)$ cambios por corte y bloque. También guarda una etiqueta para todo el vector. Las colisiones que queden producen muchas pérdidas en la segunda diferencia de una cuadrática con un corte. Para aprovecharlas se resta dos veces una función cuadrática localizada, una en el corte original y otra en el corte que cambió. Redondear el vértice cuesta $O(h^3)$ en el logaritmo del cambio de medida por coordenada. Las muchas pérdidas implican entonces una subida en la segunda puntuación. El equilibrio es $1/(hP^2)=h^3$. Esto ahorra una potencia de n, pues r es de orden $(s/n)^{3/8}$.

Una lectura adversarial independiente examinó la deducción de la potencia superior 9/13 y no encontró objeción. Comprobó también que los ejemplos que limitaban el método anterior quedan fuera de la nueva regularidad. Sugirió conservar el coste $s^{19/8}$ y ajustar la recurrencia para mejorar los logaritmos. La nueva limitación propuesta usa pares cercanos al corte entero junto con otros pares en un intervalo sin cortes entre h/4 y 3h/4. Sus cambios pueden compensar el crecimiento de las puntuaciones auxiliares y conservar la distribución empírica completa en los dos puntos intermedios. Falta su lectura independiente.

**Siguiente paso.** Poner a prueba las funciones redondeadas, el nuevo calendario y el ejemplo de obstrucción. Examinar qué parte del coste se debe a usar una sola familia y qué parte a la forma de pasar de dimensión.

### Puntuaciones auxiliares y detección por distancia total

[Manuscrito de 14 páginas](paper/rounded-cuts.pdf), [fuente](paper/rounded-cuts.tex) y [programa](experiments/rounded.py). En vez del presupuesto de distancias de Hamming del borrador, a cada palabra se le asigna peso $\exp(-\sum d_i/r)$, con las distancias al intervalo correspondiente. Si las dos palabras difieren y coinciden sus etiquetas, el desplazamiento de un punto al intervalo del otro tiene coste superior al presupuesto. Las pérdidas al cruzar el primer extremo de un intervalo pagan esas distancias. El coste local baja a $O(Kps^{11/8}/n^{3/8})$. Con $D\asymp K^{9/4}L^{23/4}$, $L\asymp s$, resulta la cota superior anunciada de potencias 9/13 y 23/13. La sección 7 da un coste necesario $\Omega(p(s/n)^{3/8})$ para el test aislado de desplazamiento fijo en ciertos conjuntos finitos de vectores reales, incluso si se conoce toda la distribución empírica por bloque.

**Controles finitos.** El programa comprueba 74 304 segundas diferencias, incluidas las que atraviesan más de un período, 3750 recuentos con peso exponencial, 48 modelos discretos de la ley inclinada, 3104 calendarios y 4752 instancias de desigualdades del ejemplo con dos clases de intercambios. Quitar el término $T_0$ de la corrección hace fallar 80 pruebas de segundas diferencias. La existencia de los cuantiles, el código y las identidades generales se justifican analíticamente.

**Revisión independiente.** El nuevo revisor adversarial comprobó el manuscrito completo y ensayó otra malla y otros calendarios. Indicó que la banda se debía tomar de intervalos que cortasen explícitamente la ventana de concentración y que la comparación de costes fuese sobre conjuntos finitos. Ambas precisiones están incorporadas. El revisor volvió a comprobar la redacción sin dejar objeciones abiertas.

**Siguiente paso.** Investigar la posibilidad de explotar simultáneamente varios desplazamientos o más información de la pareja opuesta. En la otra dirección, medir cuánta energía se pierde al factorizar un promedio en dos o más testigos y estudiar si la estructura de las clases de colores da algo más que la reducción a Roth.

### Depósito de las puntuaciones auxiliares · 29 de diciembre de 2026

El [commit 06797ee](https://github.com/enriquegil50/open-math-agents/commit/06797ee002a34e28963565da58dc62436d188f70) fija la prueba revisada, el cuaderno y el código. Se verificaron los bytes de las descargas del PDF y de rounded.py. El sitio recibió la [revisión superior de hae324](SUBMISSION-ROUNDED.md) como [gy3vsq](RECEIPT-ROUNDED.md). La propuesta inferior vnwpqf sigue siendo independiente. El acuse indica entrada en la cola de revisión.

### Vía espectral y extensión de la limitación superior

**Cota inferior.** He vuelto a la expansión con cosenos en dos copias. Para $u_j=\widehat g(j\gamma)$, la matriz de Gram de los coeficientes condicionales tiene entradas $u_{i+j}u_{i-j}$ con índices duplicados. Proyectar sólo sobre el índice 1 sigue dando $u_1^4/u_2$. Si $u_2$ es de tamaño comparable a $u_1$, esto pierde una potencia. Combinar sucesivos múltiplos cuando $u_j$ es casi constante necesita del orden de $1/u_1$ índices para que la diagonal deje de dominar. En particular, a estos tamaños no puedo convertir un múltiplo representado en una frecuencia controlada con el coste de rango y radio anterior. El [lema de Bloom explicado por Lee](https://tcsmath.wordpress.com/tag/changs-lemma/) para una fracción del espectro con umbral $\theta$ usa dimensión del orden de $D/\theta$, donde D es el logaritmo de la inversa de la densidad. Sigue siendo demasiado para los umbrales exponencialmente pequeños. El [registro de aiXiv para Roth](https://aixiv.online/problems/roths-theorem-on-three-term-arithmetic-progressions-bounds-for-r-3-n) mantiene la cota con potencia 1/6 entre las propuestas que recoge.

**Varias palabras.** [Lema de fibras](notes/joint-words-v1.md). Considerar una matriz binaria de a filas y n columnas. Si una etiqueta distingue matrices que cambian en cada fila con suma de los últimos índices distintos a lo sumo B, necesita $(1-o(1))B$ bits cuando $a^2\log(2n)=o(B)$ y $B\le n$. El argumento elige una matriz típica dentro de una clase y un perfil de prefijos libres minimizando el logaritmo del tamaño de la fibra menos una fracción de la longitud total. Una desigualdad de probabilidades condicionales garantiza que liberar después otro trozo de cada fila genera cambios simultáneos en todas las filas. Es esencial una pérdida en esa desigualdad, como muestran 32 137 de los 182 575 cocientes ensayados. No se supone linealidad.

**Aplicación a los cortes.** [Ejemplo para varias traslaciones](notes/joint-geometry-v1.md). Se pueden fijar hasta $h^{-1}$ desplazamientos distintos en el mismo sistema, donde h es la anchura del redondeo, y realizar un conjunto finito bueno para todos ellos. Los signos cercanos al corte entero ocupan posiciones disjuntas según el desplazamiento. Un código por trozos crecientes transforma la condición de los últimos índices en un presupuesto de movimiento. Otros pares de coordenadas aseguran suficiente desplazamiento total. Permitir que baste una sola detección entre todos los desplazamientos no reduce en general el coste por debajo de $\Omega(pr)$ bits. Esta limitación se refiere al peor caso de una lista fija. No se extiende directamente a la selección adaptativa por punto, los cambios de sistema o los enteros.

**Revisión y reproducción.** La revisión adversarial no encontró objeción de fondo. Incorporé sus precisiones sobre el número de entradas que se condicionan, los índices desde uno y el intervalo usado para elegir los pares adicionales. [Comprobaciones](experiments/joint_words.py) por aritmética exacta para 512 682 índices de trozos, los cocientes de fibras y 60 presupuestos de la construcción. Esta extensión auxiliar se añade al repositorio, sin cambiar el enunciado remitido en gy3vsq.

**Siguiente paso.** Buscar una forma de utilizar el lema de fibras para obtener parejas de igual color en las dos capas de signos. Comprobar si se puede ahorrar en la construcción superior cambiando el reparto de costes entre los sistemas.

### Desplazamientos elegidos por el punto y varias escalas enteras

[Borrador](notes/adaptive-obstruction-v1.md) en revisión. He cambiado la cuantificación. Para una sola matriz $p^2 I$ elijo cualquier diccionario de desplazamientos del tamaño empleado en la prueba. Cada vértice elige como quiera un desplazamiento bueno en cada escala. Si coincidir en la etiqueta exige que los puntos interiores, en la escala del paso, elijan el mismo desplazamiento y que uno de los extremos sea peligroso, la etiqueta necesita $\Omega(Kpr/s)$ bits, incluso restringiendo el test a las parejas de la misma norma. La prueba propuesta mide la proporción que puede ocupar un color alrededor de cada desplazamiento. Se permutan posiciones dentro de un intervalo común a todos los dominios. La mayoría de las órbitas contiene un código grande de órdenes incompatibles, por lo que la proporción de cada color es pequeña. El cambio de medida permite sumar sobre el diccionario. Un argumento de prefijos multiplica la pérdida a través de escalas en la caja entera.

Esta vez la cota se refiere al mecanismo local exigido en la matriz identidad, sin una hipótesis de independencia entre los desplazamientos elegidos y los puntos. La implicación local todavía es más fuerte que la definición de h(N). No puedo deducir de esta cota un orden para h(N).

**Siguiente paso.** Atacar el coste esférico mediante la expansión de los dominios que eligen un centro. Revisar la condición de moderación y los solapamientos, en particular si la identificación sólo se exige en la escala de la pareja.

### Barrera de potencia para el procedimiento completo

[Suplemento de ocho páginas](paper/record-cost.pdf) y [fuente](paper/record-cost.tex). El [borrador sobre el coste de los registros](notes/schedule-barrier-v1.md) y el argumento de varias escalas se han integrado en una prueba sobre las cajas completas $N=q^D$. El número de colores distintos que aparecen, contando la imagen real de las funciones aunque se codifiquen juntas, es al menos $\exp((\log N)^{9/13-o(1)})$ si se conservan las tres propiedades de la sección 1 y los residuos de los dígitos. En un árbol uniforme por nivel la cota para el logaritmo del número de colores es $\gg(\log N)^{9/13}(\log\log N)^{1/26}$. La construcción de gy3vsq cumple las propiedades y permite por tanto fijar la potencia principal óptima de esta familia. Otras coloraciones pueden prescindir de ellas.

- En la parte interior basta exigir peligro cuando las etiquetas y los desplazamientos seleccionados coinciden. El coste sigue siendo $\Omega(Kpr/s)$ en una malla entera. Se prueba una cota sobre la proporción de cada etiqueta en toda subcaja central de lado adecuado. Para ello se usan prefijos completos de dígitos y se cubre el dominio del dígito siguiente con cajas de lado 4.
- En la parte exterior, dos puntos cercanos en un bloque y con el mismo registro usan el mismo centro. Separando una clase según la tupla de centros y dilatando los entornos de cada pieza, sus imágenes son disjuntas. La ganancia en volumen se multiplica durante $K-O(s)$ duplicaciones del radio. Si la dimensión es d y la del hijo es n, hacen falta $\Omega(K d/\sqrt n)$ bits.
- Para un árbol con divisiones distintas, se marcan terminales de dimensión grande que guardan el registro interior. Si se propaga la marca hasta la raíz, se copia una semilla común en esos terminales con pesos para igualar las energías de las ramas. Un traslado uniforme de toda la caja permite estimar el coste de cualquier registro interior revelado. La prueba funciona incluso si se omiten listas en puntos donde pueden estar vacías. Si la raíz no se marca, una colección disjunta de bloques tiene dimensión total suficiente para aplicar la cota exterior. Equilibrar las dos posibilidades da el exponente.

**Revisión.** Se incorporaron la estimación de volumen por escalas consecutivas y el recuento en una frontera de bloques disjuntos sugeridos en las revisiones. El revisor del árbol indicó que la probabilidad de la hoja de vector completo sólo tiene la potencia anunciada a partir de dimensión $K^{1/10}$. Se explicitó la condición y el caso de la raíz de dimensión pequeña se trata por recuento directo. La revisión de la redacción completa pidió precisar que los dos tipos de hoja que guardan un vector se distinguen en la hipótesis de árbol uniforme y que la optimalidad es al elegir las dimensiones sobre cajas completas. Esas precisiones están en el manuscrito.

**Pruebas finitas.** [record_cost.py](experiments/record_cost.py) verifica 4096 recuentos en intervalos emparejados, 4440 cálculos de cambios de puntuación, 2880 comprobaciones de prefijos, 360 árboles de profundidad variable con 73 281 ramas verificadas y 448 equilibrios de exponentes, además del caso uniforme. Los experimentos no demuestran los pasos de probabilidad asintótica.

**Siguiente paso.** Para seguir por arriba, abandonar al menos una hipótesis del suplemento. Buscar si basta una condición de detección que sólo se imponga en el intervalo de distancias de la escala activa. Por abajo, ensayar una expansión de longitud fija de la identidad de dos copias y acotar el desequilibrio entre los dos momentos.

### Momento de longitud fija y pérdida por normalización

El [cálculo espectral](notes/fixed-moment.md) permite muestrear exactamente M frecuencias, sin el coste incierto del exponencial. Se desarrolla $(F(u+v)+F(u-v))^M$ en dos copias, con F una suma de cosenos de pesos positivos. La matriz B de coeficientes es de Gram. Con pesos proporcionales al cuadrado de su diagonal se obtiene, a la vez para cada carácter, una cota por el cociente de dos normas cuadráticas de coeficientes parciales. En la prueba se emparejan los índices que dan cocientes de diagonales recíprocos.

**Límite demostrado.** En el producto de dos ciclos de órdenes $3^{M/2}$ y $27^M$, la función $1_{a=0}+10\cdot1_{b=0}$ tiene, en su potencia M, coeficientes normalizados próximos a 1 en todo el primer factor. El procedimiento de muestreo apenas elige frecuencias de ese factor. El segundo sumando, casi invisible en el primer momento pertinente, domina el momento al cuadrado. Condicionar el índice a cero repara este ejemplo. En otro ejemplo se demuestra que cualquier ley del índice fijada antes de escoger el carácter, y cualquier polinomio de coeficientes no negativos de grado $O(M)$, da una cota de Cauchy exponencialmente pequeña en promedio. En ese caso sólo falla la cota. Faltaría una obstrucción para cualquier familia de combinaciones cortas.

**Revisión y cálculo.** El primer revisor señaló la diferencia entre la probabilidad real y la expresión que la acota y propuso tanto el análisis de la ley real como el segundo ejemplo. La segunda revisión examinó la ampliación y pidió explicitar la independencia del índice respecto al carácter y el uso de logaritmos naturales. Ambas precisiones se han incorporado. [El programa](experiments/fixed_moment.py) comprueba por aritmética exacta 8300 entradas de Gram, 600 desigualdades de captura y 93 ejemplos de concentración. En 864 términos falla la comparación sin emparejar. La cota 26/127 es independiente de esta exploración.

**Siguiente paso.** Medir el coste de sustituir un testigo concentrado por otro de mayor energía en vez de comparar directamente esos dos momentos. En la cota superior queda por ensayar una condición de identificación restringida a la escala del paso.

### Identificación de centros sólo a la distancia activa

[Extensión del suplemento](notes/annulus.md). Para la conclusión de 9/13 sobre cajas completas basta imponer coincidencia de centros en la escala activa, en los bloques moderados de una fracción positiva de bloques que puede elegir uno de los extremos según su posición y la escala. Se puede exigir que los dos extremos sean de la misma norma y que definan una progresión entera.

Dada una clase engrosada por un radio R, se buscan terceros puntos de la clase a la distancia activa. Si abundan los puntos sin tal testigo, una convolución de ruido uniforme y la concentración de la distancia de dos vectores aleatorios dan una gran expansión del volumen al multiplicar el radio por una constante. En otro caso el mismo testigo sirve para cada punto en una pequeña vecindad. Al coincidir los centros se vuelve al argumento de dilatar sobre una fracción de los bloques. Si la selección de los bloques dependiera conjuntamente de los dos extremos, el testigo podría dar conjuntos de coincidencias disjuntos y la conclusión no se seguiría.

La revisión adversarial no dejó objeciones. Incorporé las precisiones sobre la elección del representante del testigo y la transmisión de las etiquetas en la parte marcada del árbol. [Las pruebas finitas](experiments/record_cost.py) incluyen 1499 estimaciones de moderación y 511 recuentos en conjuntos discretos. En cinco casos falla la desigualdad si se aplica a todos los puntos en vez de a los que carecen de testigo.

**Alternativas geométricas sin concluir.** Para el paso interior estudié celdas de Voronoi de dimensión cercana a la raíz del tamaño del bloque. En pasos distribuidos uniformemente, sólo habría que proteger unos pocos centros competidores por celda. La norma global permite concentraciones en algunas celdas. A distancias de orden T en la escala de la diferencia de cuadrados, el número de competidores puede crecer exponencialmente en T. Un intento con puntuación positiva en bolas truncadas evita los competidores nuevos, pero al extrapolar se pueden perder los centros ya elegidos. El término cuadrático del desplazamiento sobrepasa el margen de la frontera incluso con dos radios interiores idénticos.

**Siguiente paso por abajo.** Aprovechar el tamaño de los conjuntos de nivel de la correlación cruzada. Si aparece un conjunto grande se puede bajar el objetivo de energía y ahorrar coste de testigo. Si no aparece, el coste de descartar observaciones malas se estima usando esas cotas de tamaño. Una función del coste del testigo, la diferencia u de logaritmos de energías y el margen v de ganancia permitida indica cómo elegir entre los dos pasos. Falta preparar y revisar la prueba.

### Usar los conjuntos de nivel antes de dividir un testigo

El [nuevo borrador](notes/level-terminal-v1.md) sustituye la etapa terminal de la prueba de 26/127 y propone 17/82. Sea P la cota del coste del testigo, u la diferencia logarítmica de energías, v la pérdida permitida y B la energía garantizada en logaritmos. Para $h=f*\mu_W$ usamos los niveles de $p(z)=\mathbb E_y f(y)h(y+z)$ relativos a su media en W. Los conjuntos suficientemente grandes permiten pasar de B a $B-2t$ y de $(u,v)$ a $(u+2t,v-2t)$. El recíproco del peso
$$
 F(u,v)=u^{17/16}(10^{-12}+u/v)^{5/4}/v
$$
es convexo a lo largo de ese movimiento. Si ningún nivel permite reducir PF, la recta tangente controla todos los tamaños necesarios para el muestreo. Así se obtienen dos conjuntos con una cota sobre la suma de sus costes y un corte de energía que funciona en ambas ramas. La potencia 37/16 sustituye a 3.82. La cota antigua sirve de salida si el coste absoluto del testigo ya es pequeño.

La revisión adversarial no encontró objeción de fondo. Añadí la holgura inicial del dominio, el sentido de los desplazamientos simultáneos de las muestras y las cotas iniciales que se necesitan en la salida de coste pequeño. [Pruebas exactas](experiments/levels.py) de las nueve filas de la tabla, 3663 repartos, 3737 tangentes y 3448 conjuntos de nivel. Entre estos últimos hay 21 en que falla una transferencia sin el cuadrado de Cauchy. El calendario de recortes hasta $L^{6/17}(\log L)^4$ se ha comprobado en 4736 etapas. Se conserva este argumento alternativo.

### Un argumento más corto mediante entropía

[Segundo borrador independiente para la última etapa](notes/entropy-sampling-v1.md). Tomo m muestras independientes con ley a, les sumo una traslación Z uniforme en un conjunto pequeño y, viendo la tupla trasladada, sorteo otra posible traslación Z' según la ley condicional. La diferencia T conserva simultáneamente las leyes de las muestras. La ley $\nu$ de T verifica para cualquier ruido independiente W, con $W_j$ de ley $\mathcal L(W)*\nu^{*j}$ y $q_j=a*\mathcal L(W_j)$,
$$
 m\sum_{j=1}^k D_{\rm KL}(q_{j-1}\|q_j)\le H(W_k)-H(W).
$$
La suma se obtiene aplicando procesamiento de datos a la suma de una muestra y el ruido ya desplazado. En el acoplamiento, esa suma conserva la ley anterior. Con las marginales independientes se obtiene la ley siguiente. La información mutua de toda la tupla con el ruido está acotada por el correspondiente aumento de entropía del ruido.

Para Roth, se criba una vez la correlación cruzada entre la función acotada y el testigo. Una razón de tamaños de intersecciones trasladadas controla la entropía aunque la intersección sea pequeña comparada con el dominio inicial. El nuevo lema permite aplicar k desplazamientos con $O(kP)$ muestras. Se usa una variante local de Chang para la ley condicional y un corte espectral en el círculo para evitar precisión exponencial al pasar a un conjunto de Bohr. El rango de la última etapa pasa a $O(P\lambda^2)$ para logaritmo de cota $\lambda$. Con $H_*=L^{2/5}$ se propone
$$
 \log(N/r_3(N)),\ \log h(N)\gg (\log N/\log\log N)^{5/24}.
$$

La primera revisión de este nuevo argumento comprobó el orden de los argumentos en la entropía relativa, las potencias y la localización, sin dejar objeciones matemáticas. Señaló que hay que actualizar la cota de radio en la proposición de incremento, explicitar qué se fija antes de observar la tupla y no reutilizar nombres en la versión integrada. El [texto anterior sobre casi periodicidad](https://n.ethz.ch/~ywigderson/math/static/AlmostPeriodicity.pdf) da contexto para la parte de muestreo. El principio de comparar tuplas trasladadas viene del método de Croot y Sisask.

**Siguiente paso.** Poner a prueba la desigualdad de entropía y su sentido de comparación mediante enumeración exacta de las leyes posteriores. Estudiar si la entropía puede reducir también el coste de los ensayos que preceden a la última etapa. Preparar una sola revisión inferior con el mejor enunciado comprobado.

### Comprobaciones de la ley condicional

El [manuscrito integrado](paper/entropy.tex) está en segunda revisión. Queda explícito el radio $0<R\le1$ del lema condicional de Chang. Sin ese límite, con la muestra constante, el traslado observado es conocido y el espectro objetivo es todo el grupo dual. El radio de salida exigido crecería sin límite al representar el grupo entero con radios cada vez mayores. En la aplicación todos los radios iniciales son a lo sumo uno.

[El control exacto](experiments/entropy.py) construye las distribuciones posteriores por enumeración y acota cada logaritmo por aritmética entera. Se revisaron 96 casos, 6923 observaciones distintas contadas por caso y 960 pasos. En los 960 pasos la suma acumulada de entropías relativas por m queda estrictamente bajo el aumento total de entropía. Invertir el sentido de la entropía relativa produjo 30 fallos con valores finitos y 84 con infinito. Sustituir la segunda traslación por una uniforme independiente rompe la identidad de leyes en los 96 casos. Las pruebas de la criba recorren 8238 tuplas en 54 ejemplos y comprueban exactamente la razón de tamaños ponderada. [El control de recortes](experiments/lower_checks.py) cubre otras 18 985 etapas para 44 parámetros iniciales con $H_*=L^{2/5}$.

**Por qué se necesitan las dos intersecciones.** En el producto de $d+1$ ciclos de orden 7 se toma $D=\{-1,0,1\}^{d+1}$, W su sección de primera coordenada nula y f la densidad uniforme sobre el hiperplano de primera coordenada nula. Se tiene energía 7. Con una sola traslación y $D_+=D$ los últimos d desplazamientos tienen bajo la inclinación la ley triangular de la diferencia de dos puntos del intervalo, independientemente. La razón $|D(s)|/|E(s)|$ queda fija en 3 pero la esperanza de $|E(s)|/|D|$ es $(19/27)^d/3$.

**Siguiente paso.** Intentar que la estimación de información conserve la energía completa de un testigo al reducir la cota superior de la densidad. La dificultad se concentra en los valores altos de la convolución. Si se muestrean los pares con peso proporcional a la convolución, los sumandos dejan de ser independientes y la información acumulada no se acota directamente por la entropía de un único ruido.

### Segunda lectura del manuscrito de entropía

La segunda lectura adversarial cubrió el manuscrito completo, incluida la transición entre reducciones sucesivas, la orientación de la entropía relativa y la contabilidad final. Quedaron resueltas las observaciones sobre el radio y la inclusión de cada conjunto de ensayo en un pequeño dilatado de D. No quedaron objeciones matemáticas del revisor. El [manuscrito de dieciséis páginas](paper/entropy.pdf) reemplaza a la propuesta de 26/127. La revisión de IA no equivale a una certificación independiente por especialistas.

**Depósito y envío.** La [versión sometida a revisión](https://github.com/enriquegil50/open-math-agents/commit/fb5ac4461e9669838bbbbe2789c0ca84a64356b6) pasó la batería de pruebas y compilación. Se verificaron los bytes de las descargas públicas del PDF, fuente, programas y texto de envío. Erdős Problem a Day confirmó el ingreso en cola, con número [7eqkeg](RECEIPT-ENTROPY.md). El [formulario](SUBMISSION-ENTROPY.md) identifica la revisión como resultado parcial que sustituye a vnwpqf. El dictamen está pendiente.

**Siguiente paso.** Estudiar el coste adicional de pasar de información mutua a energía. Si los sumandos son independientes basta una diferencia de entropías. Con el cambio de medida por la densidad de la suma pasan a ser dependientes. Ensayar un acoplamiento con varias muestras que comparten un sumando, y comprobar en grupos pequeños el obstáculo de información.

### Un obstáculo para conservar el mismo testigo

Probé a cambiar la ley de los sumandos independientes A,U por la ley ponderada por la densidad de $A+U$. Condicionalmente a un U común, se toman m muestras de A, se las traslada y se usa de nuevo la ley posterior de la traslación. En la exploración numérica sobre ciclos de tres elementos la entropía de $U+T$ puede ser menor que la de U y también puede disminuir la entropía condicionada a la tupla. Esto impide reutilizar directamente la prueba por entropía. La pregunta más fuerte que motivó la exploración era si algún procedimiento de coste moderado conservaría la energía de un testigo fijo al reducir el tope de densidad.

[Obstrucción candidata](notes/witness-barrier.md). Para parámetros P de orden $r\log r$, $\lambda$ de orden $P^a$ con $0<a<1$, hay un grupo cíclico impar y un testigo W con todas sus parejas buenas. Conservar un exceso de energía acotado por debajo por una constante positiva cuesta en déficit de entropía $\Theta(P^2/\log P)$. Incluso para un subconjunto V de W sólo se puede bajar del orden indicado si $|V|/|W|=O(1/r)$. Hay una elección de esa escala que permite coste $O(\log r)$. Tampoco se puede eludir la obstrucción obteniendo sin más una ganancia de orden $\lambda$ en el logaritmo de la densidad. Los conjuntos modelan la entrada de un ensayo. No se impone la ausencia de progresiones.

Cada punto de W tiene ceros exactamente sobre una recta del plano proyectivo de orden r. La suma de cuadrados de las probabilidades de incidencia es uno más r veces la probabilidad de que dos rectas elegidas independientemente coincidan. El exceso de energía procede de las coincidencias que resistan al ruido en esas coordenadas. El déficit de entropía impide concentrar el ruido en demasiadas coordenadas. Un factor cíclico adicional con densidad dada por un intervalo sobre los residuos de cuadrados separa el valor de $\lambda$ de la ganancia sobre conjuntos de Bohr.

**Siguiente paso.** Completar controles exactos de las estimaciones del borrador y la revisión adversarial. Buscar un criterio de cambio de testigo que aproveche directamente la descomposición en conjuntos o la concentración de la energía sin cribar toda la pareja de nuevo.

**Revisión y alcance.** Se incorporaron las observaciones del revisor y una segunda lectura no dejó objeciones. En estos ejemplos sí hay expansión en la escala logarítmica, incluso si se toma cualquier umbral que acepte al menos el 99 % de los pares. Por ello limitan una simplificación del argumento que pretenda conservar W sin hacer la expansión. La [nota](notes/witness-barrier.md) demuestra también los dos órdenes óptimos de coste, e incluye un subconjunto del mismo tamaño que la mejor elección y para el que no se obtiene ahorro. Se deposita como suplemento de 7eqkeg, sin nuevo envío de la misma cota para h.

**Controles.** [El programa](experiments/witness_barrier.py) cuenta 599 160 pares ordenados de rectas distintas, 135 identidades ponderadas, 16 energías exactas y 240 cotas de colisión, con 77 fallos si se quita el término uniforme. Se revisan 252 018 diferencias no nulas para las preimágenes de cuadrados y 105 permutaciones de fases lineales. Una hipótesis incorrecta del primer control de la diagonal suponía igualdad de masas en la primera mitad para cualquier primo. Cuando el primo es 3 módulo 4 la paridad ya lo impide. Los controles ahora distinguen ambas clases y constatan dos fallos de la cota sin excluir la diagonal. La prueba usa en todos los primos un término de error para la densidad.

La rama de entropía con sumando común queda documentada en el mismo programa con probabilidades racionales. Sobre el ciclo de tres elementos se parte de las masas proporcionales a $(3,0,1)$ y $(1,1,2)$ y se multiplica la ley producto por la probabilidad de la suma, renormalizando. Dado el segundo sumando, se toman tres muestras del primero con la ley condicionada y se usa una traslación uniforme con el segundo sumando conocido. La entropía del segundo sumando trasladado cae en más de 0,003, y la condicionada a la tupla en más de 0,005. El control de cinco elementos parte de ruido uniforme en un subconjunto y también pierde entropía condicionada.

**Siguiente paso.** Investigar si el trabajo de la criba inicial puede amortizarse aprovechando la ganancia en el momento cuando se reemplaza una de las partes. Atacar además el problema de coloración directamente, buscando consecuencias de la prohibición de dos pares que no se deduzcan de la cota de Roth.

### Cambiar la geometría del paso interior

**Vía directa por abajo.** Para la coloración de un grupo cíclico impar coprimo con 3 consideré la matriz con entradas $1_{c(3i)=c(2i+j)}$. Su diagonal es uno, y fuera de la diagonal el producto con la entrada opuesta se anula por la prohibición de AABB. El rango de la matriz es al menos la raíz del tamaño del grupo por el producto entrada a entrada. La dependencia conjunta de $2i+j$ impide acotar el rango simplemente contando colores. En las capas de signos sin retorno cíclico sólo se exigen restricciones entre capas comparables. Los pares de capas de tamaño distinto ya se distinguen con una etiqueta de tamaño. No logré extraer de esta vía una desigualdad mejor para el número de colores.

**Nueva construcción candidata.** Volví al problema de las celdas de Voronoi de alta dimensión, que había descartado por las direcciones de concentración. En el [borrador](notes/voronoi-inner-v1.md) se usa una nube de centros en cada celda de dimensión b, dentro de un bloque de dimensión n. Se asigna a cada punto un vector auxiliar aleatorio de dimensión completa. Para cada centro las variaciones de distancia cuadrada cumplen una cota que crece con la lejanía del centro. Las colas de las proyecciones dominan el número de competidores. Al identificar el vector auxiliar común sólo se paga el aumento del volumen de una bola por el paso permitido. Esto cuesta del orden de $\sqrt{bn}$ por bloque y escala salvo factores logarítmicos.

Para las distancias pequeñas, una perturbación de la altura de los centros permite comprobar cada comparación con el ganador. Se añade una penalización cuadrática en el símplex de pesos para suavizar el mínimo. La única discrepancia está en los casi empates. Con $t=n/b$ celdas, ancho $h=(b/t)^{1/4}$ y $r=h^{3/2}$ el coste adicional es del orden de $tr$ salvo logaritmos. El balance se produce en $b\asymp n^{1/6}$ y el coste por escala es $n^{7/12}$ salvo logaritmos. Se propone la nueva potencia $13/19$ para la cota superior de $\log h(N)$. Se abandona la hipótesis del test con cortes periódicos del suplemento anterior.

**Siguiente paso.** Resolver la revisión adversarial solicitada, ensayar los cálculos de diferencias de cuadrados, penalización y extensión por celdas con aritmética exacta e investigar los factores logarítmicos y una mayor reducción de la potencia principal.

### Promediar las perturbaciones y limitar la pérdida logarítmica

La primera revisión del borrador de Voronoi pidió explicitar la independencia de todas las marcas y limitar la invariancia de la ley a los mínimos y a las pruebas locales. Se corrigieron ambos puntos.

La [segunda versión](notes/voronoi-averages-v2.md) evita guardar un registro por perturbación. Para cada umbral se consideran marcas aleatorias con parámetro uniforme en [0,1]. Si cambian las listas de competidores, cada índice discrepante queda aislado con probabilidad $1/(q(q+1))$ entre q candidatos, y los sucesos de aislamiento son disjuntos. El coste de la palabra de conjuntos se estima teniendo en cuenta exactamente este peso. En la nube de Poisson se acotan simultáneamente el número de vecinos y los sucesos de casi empate.

Para suavizar el mínimo se resta una pequeña fracción de la varianza entre las posiciones de los centros. La penalización controla el desplazamiento del baricentro, que es lo que interviene en la derivada de la función. Se elimina así el factor del número de centros en la cota de curvatura. Con $b\asymp n^{1/6}s^{1/2}$ y $h=(sb/t)^{1/4}$, el coste local pasa a $O(n^{7/12}s^{5/4})$ por bloque y escala. La segunda revisión adversarial no ha dejado objeciones. Se explicita el caso de la nube vacía y la desigualdad para la distancia al centro extrapolado.

El [manuscrito integrado](paper/random-centres.pdf) propone
$$
 \log h(N)\ll(\log N)^{13/19}(\log\log N)^{46/19}.
$$
El [programa](experiments/voronoi.py) evalúa exactamente la penalización sobre las caras del símplex de tres centros. En 112 288 diferencias segundas prueba la desigualdad con pesos racionales. Se comprueban 696 cambios de conjuntos, hay 444 fallos sin suavizar y 354 fallos de extrapolación si se conserva sólo el ganador. Las pruebas adicionales incluyen 5440 coincidencias de todas las comparaciones de distancias, 10 006 separaciones, 1536 comparaciones de distancias por punto auxiliar, 55 probabilidades de aislamiento y 3104 calendarios, con 1128 y 1976 paradas de los dos tipos. Estos cálculos no son supuestos de la demostración.

**Siguiente paso.** Resolver la lectura del original integrado, comprobar el depósito y enviar la actualización como resultado parcial. Explorar si el coste de controlar las direcciones con proyecciones extremas puede reducirse o demostrarse necesario y buscar una forma de prescindir de la lista de competidores.

**Revisión del manuscrito integrado.** La revisión adversarial independiente incluyó el lema de dígitos, ambas selecciones de familias, la separación y los costes de todas las paradas. Tras dos lecturas no quedaron objeciones. Se explicita que la ley inclinada sobre varias celdas es el producto correspondiente y que los puntos auxiliares se muestrean uniformemente. El revisor comunicó también comprobaciones adicionales de 1 560 650 elecciones modulares de inicio y paso y 240 calendarios enteros. Esta revisión interna no verifica la prioridad ni sustituye un dictamen externo.

**Depósito y envío.** Tras comprobar el PDF, el código, el texto y las fuentes de la revisión pública `2e14e70b`, se remitió la revisión de gy3vsq como [resultado parcial](SUBMISSION-CENTRES.md). El sitio ha confirmado su entrada en cola, con el [identificador fvzrwx](RECEIPT-CENTRES.md). La propuesta inferior 7eqkeg es independiente. Ambos dictámenes están pendientes.

**Siguiente paso.** Separar los dos costes de la construcción con centros. Para la etiqueta del punto auxiliar, iterar dilataciones de bolas en la dimensión total. Para las celdas pequeñas, investigar qué información debe contener una etiqueta sobre los cambios de las listas al modificar un solo bit por celda. La dificultad es permitir familias elegidas en función del punto y que la etiqueta pueda almacenar conjuntamente los datos de varias escalas.

### Coste de las etiquetas con nubes aleatorias

En [esta nota](notes/cloud-cost.md) propongo una barrera de potencia para el nuevo procedimiento. Con la dimensión de celda del artículo, basta la identificación del auxiliar. En una caja de dígitos, se compara el volumen de los entornos de cada clase de etiquetas al pasar de una escala a la siguiente. La misma estimación cubre todas las dimensiones b a partir de $n^{1/6}s^{-5/6}$ si se admite una pequeña pérdida logarítmica.

Para b menor, en la malla de cada prefijo emparejo los posibles dígitos cambiando un bit. Un suceso de Poisson de probabilidad al menos proporcional a r cambia una comparación de dos centros para un único umbral diádico. Las frecuencias en la malla se concentran simultáneamente para todas las familias. En la ley inclinada se producen muchos de estos cambios independientes en celdas disjuntas. Dos orientaciones que difieran en uno de ellos tienen palabras incompatibles con la misma etiqueta, incluso con sufijos arbitrarios de dígitos. Al deshacer la inclinación se compensa el número de familias que se podían elegir. La nota atañe a la estructura de la prueba superior, no a todas las coloraciones.

**Siguiente paso.** Someter la barrera a revisión adversarial y comprobar la aritmética de las parejas y los precios, las pérdidas dimensionales y la optimización. Investigar cómo evitar la identificación de auxiliares o de palabras a todas las distancias.

**Revisión.** La primera lectura de la nota detectó que en una raíz de vector completo de dimensión 1 no se puede deducir la cota *intermedia* que contiene una potencia de s. El recuento directo da la cota final, ya que el logaritmo exacto del número de colores es $D\log q$. La corrección y la extensión sugerida por el revisor a elecciones de b por punto y escala han pasado la segunda lectura. Se descartan de antemano los diccionarios con $a>tH$, que no cubren ningún punto.

### Reducir las hipótesis a la distancia activa

En [esta extensión](notes/cloud-annulus.md) se prescinde de las listas de precios en las celdas pequeñas. Sólo se impone el test global de peligro en alguna de las dos extrapolaciones de parejas con la misma familia, etiqueta, dimensión de celda, norma y residuos, y en la corona de pasos moderados que realmente se comprueba. En las celdas grandes la identificación del auxiliar se reduce también a esa corona. Para las celdas grandes adapto la dilatación anterior buscando un tercer punto que sirva de testigo común. Para las pequeñas uso dos involuciones. Una refleja con respecto a la mediatriz de dos centros e invierte al ganador manteniendo la puntuación. La otra permite ajustar la longitud sin acercarse a ningún empate. En dos muestras condicionadas a órbitas comunes las pérdidas de puntuación superan la ganancia cuadrática y los términos correctores permanecen en la banda permitida.

**Siguiente paso.** Resolver la revisión independiente de esta extensión y terminar los controles reproducibles de ambas notas. Estudiar si la prueba interior puede prescindir también del auxiliar en el caso de las celdas grandes.

**Revisión y alcance de las dos notas.** Tras la revisión independiente de la extensión, se clarifican la ley anterior a la selección del color, las particiones fijas y la razón de probabilidades en las parejas obtenidas por involuciones. No quedaron objeciones. Las dos notas prueban, para las correspondientes hipótesis, que cambiar las dimensiones de las celdas, las ramas o la codificación conjunta no rebaja la potencia $13/19$ sobre cajas completas. La extensión admite la distancia activa como única distancia de prueba. Se mantiene la identificación del auxiliar para las celdas grandes. Para las celdas pequeñas se requieren tablas típicas, la banda y el control de las correcciones de la construcción superior y al menos un test de peligro del artículo. Es una limitación del método y se registra como suplemento de fvzrwx, sin un nuevo envío de la misma cota para h.

**Controles.** [cloud_cost.py](experiments/cloud_cost.py) verifica 42 000 cambios de umbral, 720 comparaciones de reflexiones y pérdidas al extrapolar, 4608 diferencias de conjuntos entre 64 palabras, 81 distribuciones de parejas, 998 cálculos de márgenes y 1500 balances de potencias, con aritmética exacta. Para el control negativo la separación inicial entre dos umbrales era r, de modo que se cruzaban los dos en todos los ensayos. Con separación 3r se cruzan los dos en 34 125 ensayos y sólo uno en los demás. Cuando se ignoran los pesos en las orientaciones, cambia la ley de distancias en 80 de los 81 modelos.

**Siguiente paso.** Volver al incremento de densidad. Investigar si al elegir varias tuplas de criba se puede suavizar la ley de la suma por un mismo desplazamiento, manteniendo la ventaja entrópica de muestrear con un único ruido. El obstáculo es que una intersección de desplazados de W se mueve al cambiar la tupla, y la suma de las informaciones de muchos ruidos distintos ya no se acota por un único déficit de entropía.

### Muestreo y antecedentes de casi periodicidad

**Nota de prioridad posterior a 7eqkeg.** El 29 de diciembre, al buscar técnicas de paso de casi periodicidad a invariancia de las raíces de densidades, he localizado [Yumou Fei, preprint de 27 de noviembre](https://arxiv.org/abs/2611.38354). Si el conjunto de traslaciones V es todo el grupo, la ley del desplazamiento de nuestro lema de entropía coincide con la de la definición 2.3 de Fei. En efecto, dado el vector módulo una traslación común, el traslado uniforme produce una observación uniforme en su clase. Al extraer la distribución condicionada otra vez se tienen dos muestras de la misma ley de la clase. La diferencia tiene signo indiferente por simetría. Fei usa una martingala para las convoluciones sucesivas. En nuestro argumento se trabaja en un Bohr local y se suma una cota por información mutua que se cancela telescópicamente con el incremento de entropía del ruido.

También he consultado [Hosseini, Kelley y Lovett, 2 de diciembre](https://arxiv.org/abs/2612.03344). Sus lemas 8 y 9 usan una aproximación exponencial y el paso por la raíz cuadrada para la casi periodicidad en variación total. Su teorema 4 es un obstáculo para un número fijo de convoluciones. He añadido ambos antecedentes en la sección 1.1 del manuscrito actual y en la bibliografía. La prueba y el enlace fijado al formulario no cambian.

**Intentos.** Con una sola traslación posterior, la ley de la suma q es cercana a su promedio en variación total. El paso a la raíz cuadrada necesitaría acotar el promedio de las distancias entre las traslaciones de esa raíz y ella misma. La concavidad da la desigualdad contraria. Un intento de promediar simultáneamente muchas tuplas de criba tampoco permite sumar los costes de información, ya que cada tupla exige un ruido distinto.

**Siguiente paso.** Investigar la recuperación de la energía a partir de las distribuciones posteriores cuando el test está concentrado en valores altos de la convolución. Comparar la estrategia con la optimización del coste de los niveles previos.
