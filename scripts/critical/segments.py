# SPDX-License-Identifier: Apache-2.0
# Few Directions Project
"""Check the maximum system of non-avoiding primitive segments."""
from collections import defaultdict
from itertools import combinations

from geometry import Configuration


def graph(P: Configuration) -> tuple[list[int], list[int]]:
    """Return vertex masks for directions and neighbourhoods.

    Vertices are primitive segments. Adjacent pairs have distinct
    directions and at least one supporting line meets the other segment.
    """
    t, edge = P.turn, P.edge
    indices = range(P.n)
    vertices = []
    for a, b in combinations(indices, 2):
        r = next(i for i in indices if t[a][b][i])
        # A collinear third point x is interior precisely when a,b
        # are on opposite sides of the transversal xr.
        if any(t[a][b][x] == 0 and t[x][r][a] * t[x][r][b] < 0 for x in indices):
            continue
        vertices.append((a, b))

    masks = defaultdict(int)
    neighbours = [0] * len(vertices)
    for i, (a, b) in enumerate(vertices):
        masks[edge[a][b]] |= 1 << i
        for j in range(i):
            c, d = vertices[j]
            meets = t[a][b][c] * t[a][b][d] <= 0 or t[c][d][a] * t[c][d][b] <= 0
            if edge[a][b] != edge[c][d] and meets:
                neighbours[i] |= 1 << j
                neighbours[j] |= 1 << i
    assert len(masks) == P.directions
    return list(masks.values()), neighbours


def complete(masks: list[int], neighbours: list[int]) -> bool:
    """Branch on the direction with the fewest remaining choices."""
    if not masks:
        return True
    choices = min(masks, key=int.bit_count)
    while choices:
        bit = choices & -choices
        adjacent = neighbours[bit.bit_length()-1]
        remaining = [m & adjacent for m in masks if not (m & bit)]
        if complete(remaining, neighbours):
            return True
        choices ^= bit
    return False


def reorder(neighbours: list[int]) -> list[int]:
    """Give the greedy colouring a deterministic order by decreasing degree."""
    order = sorted(range(len(neighbours)), key=lambda i: -neighbours[i].bit_count())
    return [sum(1 << j for j, y in enumerate(order) if (neighbours[x] >> y) & 1)
            for x in order]


def has_clique(size: int, vertices: int, neighbours: list[int]) -> bool:
    """Exact branch and bound on the vertex mask.

    Colour each successive independent set with one new colour. Every
    prefix is now covered by the colours through its last vertex, so the
    number of colours is an upper bound on the clique size of that prefix.
    """
    if size == 0:
        return True
    order = []
    colours = 0
    uncoloured = vertices
    while uncoloured:
        colours += 1
        available = uncoloured
        while available:
            bit = available & -available
            uncoloured ^= bit
            available &= ~(bit | neighbours[bit.bit_length()-1])
            order.append((bit, colours))
    for bit, bound in reversed(order):
        if bound < size:
            return False
        vertices ^= bit
        if has_clique(size-1, vertices & neighbours[bit.bit_length()-1], neighbours):
            return True
    return False


def check_maximum(P: Configuration, size: int) -> int:
    """Check both bounds, returning the number of primitive segments."""
    masks, neighbours = graph(P)
    assert 1 <= size <= P.directions
    if size == P.directions:
        # At most one vertex can be chosen per direction.
        assert complete(masks, neighbours), "no complete system"
    else:
        neighbours = reorder(neighbours)
        vertices = (1 << len(neighbours)) - 1
        assert has_clique(size, vertices, neighbours), "lower bound failed"
        assert not has_clique(size+1, vertices, neighbours), "upper bound failed"
    return len(neighbours)
