"""Generate the three original diagrams for Paper II with ReportLab.

Run with Python 3.10+ and reportlab. All text is set in built-in PDF fonts.
The staircase uses the relative height U/A. The lattice example is exact.
"""
from cmath import exp
from itertools import combinations, combinations_with_replacement
from math import gcd, pi, sqrt
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

root = Path(__file__).resolve().parent
ink, teal, rust, violet, pale, grid, grey, white = map(
    HexColor, ('#132b37', '#006663', '#ae402b', '#635297',
               '#abbdc0', '#e0e9e9', '#455e68', '#ffffff'))
Sans, Bold = 'Helvetica', 'Helvetica-Bold'


def page(name, title, size):
    pdf = Canvas(str(root / (name + '.pdf')), pagesize=size, invariant=1)
    pdf.setTitle(title)
    pdf.setAuthor('Few Directions Project')
    pdf.setSubject('Paper II | CC BY 4.0 | github.com/cahos7381/few-directions')
    pdf.setLineJoin(1)
    return pdf


def line(p, q, color, width=0.5):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(*p, *q)


def mark(x, y, r, color, border=white):
    c.setFillColor(color)
    c.setStrokeColor(border)
    c.setLineWidth(.65)
    c.circle(x, y, r, stroke=1, fill=1)


def label(x, y, s, size=8, color=ink, face=Sans, align='middle'):
    c.setFont(face, size)
    c.setFillColor(color)
    draw = {'middle': c.drawCentredString, 'left': c.drawString, 'right': c.drawRightString}
    draw[align](x, y, s)


def stair_panel():
    label(8, 134, 'A', 9.5, teal, Bold)
    label(20, 134, 'Limit sets in convex position', 10, ink, Bold, 'left')
    left, base, width, height = 26, 23, 249, 89
    x = lambda a: left + (a - 1) * width
    y = lambda z: base + z * height
    for z, text in [(0, '0'), (1/3, '1/3'), (1/2, '1/2'), (1, '1')]:
        line((left, y(z)), (x(2), y(z)), grid, .57)
        label(left-6, y(z)-2.8, text, 8.5, grey, align='right')
    for a, text in [(1, '1'), (1.5, '3/2'), (5/3, '5/3'), (7/4, '7/4'), (2, '2')]:
        line((x(a), base-2), (x(a), y(1)), grid, .52)
        label(x(a), 9, text, 8.4, grey)
    line((left, base), (left, y(1)+5), pale, .75)
    line((left, base), (x(2), base), pale, .75)
    for k in range(1, 71):
        z, z2 = 1/k, 1/(k+1)
        a, b = 2-z, 2-z2
        stroke = min(2.15, max(.3, 18/k))
        line((x(a), y(z)), (x(b), y(z)), teal, stroke)
        line((x(b), y(z)), (x(b), y(z2)), rust, stroke)
        if k <= 4:
            for v in [z, z2]:
                mark(x(b), y(v), 1.65, rust, rust)
    mark(left, y(1), 2.25, white, teal)
    label(94, 98, 'one limit', 8.6, teal, Bold)
    label(163, 96, 'all intermediate', 8.2, rust, Bold, 'left')
    label(163, 86, 'limits', 8.2, rust, Bold, 'left')
    line((153, 93), (160, 93), rust, .74)
    label(x(2), 121, 'Relative height  U / A', 8.1, grey, align='right')
    label(85, 9, 'Budget ratio', 8.1, grey, 'Helvetica-Oblique')


def first_jump():
    label(302, 134, 'B', 9.5, teal, Bold)
    label(313, 134, 'First jump, general position', 10, ink, Bold, 'left')
    label(313, 114, 'Sample sizes', 8.3, grey, align='left')
    label(458, 114, 'Relative height', 8.3, grey, align='right')
    for x, s in [(385, '1/2'), (420, '3/4'), (455, '1')]:
        line((x, 22), (x, 107), grid, .65)
        label(x, 9, s, 8.5, grey)
    for y, s, start in [(95, 'All n', 385), (72, '6j + 2', 420),
                        (49, '4j + 2', 455), (26, '2j + 1', 455)]:
        label(313, y-3.1, s, 9, ink, align='left')
        if start < 455:
            line((start, y), (455, y), rust, 2)
            mark(start, y, 2.35, rust, rust)
            mark(455, y, 2.35, rust, rust)
        else:
            mark(455, y, 2.35, teal, teal)


c = page('staircase', 'The staircase and three restrictions at the first jump', (469, 147))
stair_panel()
line((290, 7), (290, 140), pale, .55)
first_jump()
c.showPage()
c.save()


# Each pair (x, y) below represents x + i sqrt(3) y after circular normalization.
base = [(14, 0), (7, 7), (-7, 7), (-14, 0), (-7, -7), (7, -7)]
tilt = [(2, 8), (-11, 5), (-13, -3), (-2, -8), (11, -5), (13, 3)]
pts = base + tilt
assert all(x*x + 3*y*y == 196 for x,y in pts)
slopes = set()
for i, (x,y) in enumerate(pts):
    for u,v in pts[:i]:
        a,b=x-u,y-v
        factor=gcd(a,b)
        if a<0 or (a==0 and b<0):
            factor=-factor
        slopes.add((a//factor,b//factor))
assert len(slopes)==18

c = page('hexagons', 'Twelve integral points and their eighteen direction codes', (440, 180))

def plot(pair):
    x,y=pair
    return 124+7.5*x,90+7.5*y

for x in range(-14,15,2):
    line(plot((x,-8)),plot((x,8)),pale if x==0 else grid,.6 if x==0 else .32)
for y in range(-8,9,2):
    line(plot((-14,y)),plot((14,y)),pale if y==0 else grid,.6 if y==0 else .32)
c.setStrokeColor(grey)
c.setLineWidth(.54)
c.ellipse(19,90-105/sqrt(3),229,90+105/sqrt(3))
for points,color in [(base,teal),(tilt,rust)]:
    for p,q in zip(points,points[1:]+points[:1]):
        line(plot(p),plot(q),color,.94)
    for p in points:
        mark(*plot(p),3.2,color)
for x in (-14,0,14):
    label(124+7.5*x,17,str(x),7.2,grey)
for y in (-8,0,8):
    label(9,87.5+7.5*y,str(y),7.2,grey)
label(124,166,'Twelve lattice points',9.2,ink,Bold)

origin=(342,90)
g=(1+4j*sqrt(3))/7
codes=[g**j*exp(1j*i*pi/3) for j in range(3) for i in range(6)]
assert all(abs(z-w)>1e-8 for i,z in enumerate(codes) for w in codes[:i])
c.setStrokeColor(pale)
c.setLineWidth(.65)
c.circle(*origin,61)
for j,color in enumerate((teal,violet,rust)):
    for z in codes[6*j:6*j+6]:
        point=(342+61*z.real,90+61*z.imag)
        line(origin,point,color,.66)
        mark(*point,2.95,color)
mark(*origin,1.7,ink)
label(342,166,'Eighteen direction codes',9.2,ink,Bold)
for x,s,color in [(293,'first',teal),(341,'mixed',violet),(393,'second',rust)]:
    mark(x-15,9.6,2.6,color)
    label(x+2,7,s,7.6,grey)
c.showPage()
c.save()

# Products of twelfth roots of unity add their exponents modulo twelve.
sample = (0, 1, 4, 5, 6, 9, 10)
ordinary = [(a+b) % 12 for a,b in combinations_with_replacement(sample, 2)]
restricted = [(a+b) % 12 for a,b in combinations(sample, 2)]
assert set(ordinary) == set(range(12))
assert set(ordinary) - set(restricted) == {0, 8}
assert all(ordinary.count(t) == 2 for t in (0, 8))
c = page('missing', 'Seven vertices and two missing products', (464, 150))
label(67, 137, 'Seven vertices', 10, ink, Bold)
label(304, 137, 'Product exponents modulo 12', 10, ink, Bold)
line((136, 8), (136, 142), pale, .55)
c.setStrokeColor(pale)
c.setLineWidth(.65)
c.circle(67, 68, 44)
for a in range(12):
    z = exp(1j*pi*a/6)
    pos = 67+44*z.real, 68+44*z.imag
    if a in sample:
        line((67,68), pos, grid, .6)
        mark(*pos, 3.1, teal)
    else:
        mark(*pos, 2.6, white, pale)
    label(67+55*z.real, 68+55*z.imag-2.85, str(a), 8.4,
          teal if a in sample else grey, Bold if a in sample else Sans)

for y, text in [(108, 'Exponent'), (82, 'All pairs'), (57, 'Distinct only')]:
    label(150, y, text, 9, ink, Bold if y == 108 else Sans, 'left')
line((150, 100), (455, 100), pale)
for k in range(12):
    x = 221+20.2*k
    color = rust if k in (0, 8) else teal
    if k in (0, 8):
        c.setFillColor(HexColor('#fff0e9'))
        c.roundRect(x-8, 51, 16, 44, 3, fill=1, stroke=0)
    label(x, 108, str(k), 8.8, color, Bold)
    label(x, 82, str(ordinary.count(k)), 9.1, ink)
    label(x, 57, str(restricted.count(k)), 9.1, color, Bold)
line((150, 43), (455, 43), pale)
label(150, 25, 'Two diagonal pairs give each missing exponent.', 9, rust, Bold, 'left')
label(150, 11, '0 from (0, 0) and (6, 6)     /     8 from (4, 4) and (10, 10)', 8.8, grey, Sans, 'left')
c.showPage()
c.save()
