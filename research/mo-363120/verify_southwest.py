"""Verify the other legal reply after (8,12) → (9,12) on the 13×13 board."""

import lzma
from pathlib import Path

from verificar_grandes import comprobar


def main():
    with lzma.open(Path(__file__).with_name('13-8-12-east-sw.xz'), 'rb') as stream:
        data = stream.read()
    states = comprobar(13, 8, 12, 0, data, respuesta=2)
    print(f'Southwest wins for player 2. Checked {states:,} distinct states.')


if __name__ == '__main__':
    main()
