"""Comprueba los certificados del juego. Solo requiere Python 3."""

import gzip
from pathlib import Path


MOVIMIENTOS = ((1, 0), (0, 1), (-1, -1))


def comprobar(lado, historial, gana, datos):
    """El ganador elige una jugada. Para el perdedor se visitan todas."""
    visitadas = set(historial)

    def visitar(posicion, gana_el_que_mueve):
        x, y = posicion
        if gana_el_que_mueve:
            valor = datos.read(1)
            if not valor or valor[0] >= len(MOVIMIENTOS):
                raise ValueError('Falta una jugada certificada válida')
            direcciones = (MOVIMIENTOS[valor[0]],)
        else:
            direcciones = MOVIMIENTOS
        nodos = 1
        for dx, dy in direcciones:
            destino = (x + dx, y + dy)
            legal = (0 <= destino[0] < lado and 0 <= destino[1] < lado
                     and destino not in visitadas)
            if not legal:
                if gana_el_que_mueve:
                    raise ValueError(f'Jugada ilegal de {posicion} a {destino}')
                continue
            visitadas.add(destino)
            nodos += visitar(destino, not gana_el_que_mueve)
            visitadas.remove(destino)
        return nodos

    return visitar(historial[-1], gana)


def main():
    total = 0
    with gzip.open(Path(__file__).with_name('tablero.cert.gz'), 'rb') as datos:
        for lado in (5, 7, 9):
            casos = 0
            for y in range(4, lado, 2):
                for x in range(0, y - 3, 2):
                    for dx, dy in MOVIMIENTOS[:2]:
                        primera = (x + dx, y + dy)
                        if max(primera) >= lado:
                            continue
                        total += comprobar(lado, [(x, y), primera], True, datos)
                        casos += 1
            unidad = 'apertura certificada' if casos == 1 else 'aperturas certificadas'
            print(f'{lado}×{lado}: {casos} {unidad}, gana el segundo.')
        for direccion, (dx, dy) in enumerate(MOVIMIENTOS):
            respuesta = (1 + dx, 4 + dy)
            gana_primero = direccion == 0
            total += comprobar(9, [(0, 4), (1, 4), respuesta], gana_primero, datos)
            ganador = 'primero' if gana_primero else 'segundo'
            print(f'9×9, (0,4) → (1,4) → {respuesta}: gana el {ganador}.')
        if datos.read(1):
            raise ValueError('Quedan datos sin comprobar')
    print(f'{total} nodos de estrategia comprobados.')


if __name__ == '__main__':
    main()
