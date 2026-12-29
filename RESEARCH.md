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
