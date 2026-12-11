"""Verifica las estrategias que comparten subárboles. Solo requiere Python 3."""

from pathlib import Path
from zipfile import ZipFile


def comprobar(lado, x, y, apertura, datos, respuesta=None):
    n = lado * lado
    tablero = (1 << n) - 1
    izquierda = sum(1 << (fila * lado) for fila in range(lado))
    derecha = izquierda << (lado - 1)
    memoria = {}
    cursor = 0

    def alcanzables(pos, libres):
        # Una casilla inaccesible seguirá siéndolo tras borrar más casillas.
        origen = 1 << pos
        zona = origen
        while True:
            vecinas = ((zona & ~derecha) << 1) | (zona << lado) | ((zona & ~izquierda) >> (lado + 1))
            siguiente = zona | (vecinas & libres)
            if siguiente == zona:
                return zona ^ origen
            zona = siguiente

    def visitar(pos, libres, gana):
        nonlocal cursor
        libres = alcanzables(pos, libres)
        clave = (pos, libres)
        if clave in memoria:
            if memoria[clave] != gana:
                raise ValueError('Resultados incompatibles para el mismo estado')
            return
        x_actual, y_actual = pos % lado, pos // lado
        destinos = (pos + 1 if x_actual + 1 < lado else -1,
                    pos + lado if y_actual + 1 < lado else -1,
                    pos - lado - 1 if min(x_actual, y_actual) > 0 else -1)
        if gana:
            if cursor >= len(datos) or datos[cursor] >= len(destinos):
                raise ValueError('Jugada ausente o inválida')
            jugadas = (destinos[datos[cursor]],)
            cursor += 1
        else:
            jugadas = destinos
        for q in jugadas:
            if q < 0 or not libres & (1 << q):
                if gana:
                    raise ValueError('Jugada ilegal en una rama ganadora')
                continue
            visitar(q, libres ^ (1 << q), not gana)
        memoria[clave] = gana

    inicio = y * lado + x
    if not (x % 2 == y % 2 == 0 and x + 4 <= y < lado and 0 <= x < lado
            and apertura in (0, 1) and (apertura == 0 or y + 1 < lado)):
        raise ValueError('La apertura no pertenece a H1')
    primero = inicio + (1 if apertura == 0 else lado)
    libres = tablero ^ (1 << inicio) ^ (1 << primero)
    if respuesta is None:
        visitar(primero, libres, True)
    else:
        px, py = primero % lado, primero // lado
        direcciones = ((1, 0), (0, 1), (-1, -1))
        if respuesta not in range(3):
            raise ValueError('Dirección desconocida')
        dx, dy = direcciones[respuesta]
        if not (0 <= px+dx < lado and 0 <= py+dy < lado):
            raise ValueError('La respuesta sale del tablero')
        segundo = (py+dy)*lado + px+dx
        if not libres & (1 << segundo):
            raise ValueError('La respuesta repite casilla')
        # La jugada elegida por el segundo debe dejar al primero perdiendo.
        visitar(segundo, libres ^ (1 << segundo), False)
    if cursor != len(datos):
        raise ValueError('Quedan jugadas sin comprobar')
    return len(memoria)


def main():
    with ZipFile(Path(__file__).with_name('estrategias_grandes.zip')) as archivo:
        contadores = {}
        estados = 0
        for entrada in archivo.namelist():
            lado, x, y, apertura = map(int, Path(entrada).stem.split('-'))
            estados += comprobar(lado, x, y, apertura, archivo.read(entrada))
            contadores[lado] = contadores.get(lado, 0) + 1
        for lado, cantidad in sorted(contadores.items()):
            print(f'{lado}×{lado}: {cantidad} aperturas certificadas.')
        print(f'{estados} estados certificados, sumando cada apertura por separado.')


if __name__ == '__main__':
    main()
