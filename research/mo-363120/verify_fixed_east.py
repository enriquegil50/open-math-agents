"""Exhaustive cross-check of the fixed-east language on the unbounded lattice."""

from itertools import product


def geometric_trace(word):
    x, y = 0, 0
    path = [(x, y)]
    for dx, dy in word:
        x += 1
        path.append((x, y))
        x, y = x + dx, y + dy
        path.append((x, y))
    return path


def main():
    east, north, southwest = (1, 0), (0, 1), (-1, -1)
    forbidden = {(north, southwest), (southwest, north)}
    counts = []
    for length in range(11):
        count = 0
        for word in product((east, north, southwest), repeat=length):
            path = geometric_trace(word)
            self_avoiding = len(path) == len(set(path))
            respects_rule = all(pair not in forbidden for pair in zip(word, word[1:]))
            if self_avoiding != respects_rule:
                raise ValueError(f'Criterion disagrees with direct simulation for {word}')
            count += self_avoiding
        if length >= 2 and count != 2 * counts[-1] + counts[-2]:
            raise ValueError('Recurrence disagrees with direct enumeration')
        counts.append(count)
    print('Counts for 0 through 10 rounds:', counts)


if __name__ == '__main__':
    main()
