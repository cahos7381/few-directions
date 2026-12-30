"""Four vector diagrams for the paper. Requires ReportLab. Apache-2.0."""
from math import cos, sin, pi
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from certificates import certify, PAIRS

BASE = Path(__file__).resolve().parent
ink = "#132B37"
teal = "#006769"
rust = "#AB4228"
ash = "#4A5B67"
line = "#A9BFC2"
light = "#E7F1F0"
white = "#FFFFFF"


def new(name, w, h):
    c = Canvas(str(BASE / (name + ".pdf")), pagesize=(w, h), invariant=1)
    c.setTitle(name.capitalize())
    c.setAuthor("Few Directions Project")
    c.setLineCap(1)
    return c


def segment(c, a, b, colour, width):
    c.setStrokeColor(HexColor(colour))
    c.setLineWidth(width)
    c.line(*a, *b)


def dot(c, xy, radius, colour, border=white, thickness=0.6):
    c.setFillColor(HexColor(colour))
    c.setStrokeColor(HexColor(border))
    c.setLineWidth(thickness)
    c.circle(*xy, radius, fill=1, stroke=1)


def label(c, x, y, s, colour=ink, font="Helvetica", size=9):
    c.setFillColor(HexColor(colour))
    c.setFont(font, size)
    c.drawCentredString(x, y, s)


def diagrams():
    c = new("chords", 440, 231)
    for i, cx in enumerate([106, 334]):
        cy, radius = 107, 78
        r = 2*cos((11 if i else 12)*pi/30)

        def xy(k, shift=0):
            return (cx+(radius+shift)*cos(k*pi/30), cy+(radius+shift)*sin(k*pi/30))

        label(c, cx, 219, "Shifted layer" if i else "Ordinary layer", ink, "Helvetica-Bold", 10.2)
        dot(c, (cx, cy), radius, white, line, 0.8)
        for k in range(0, 60, 1 if i else 2):
            segment(c, xy(k, -1.9), xy(k, 1.9), line, 0.55)
        f = certify(i)
        for a, b in PAIRS[i]:
            segment(c, xy(a), xy(b), teal if a else rust, 0.95)
        for k in f:
            off = 11
            if i and k in (1, 59):
                off = 15
            if i and k == 0:
                off = 7.5
            dot(c, xy(k), 2.55, teal if k % 30 else rust)
            x, y = xy(k, off)
            label(c, x, y-2.8, str(k), ash if k % 30 else rust, size=8.4)
        dot(c, (cx+r*radius, cy), 3.45, ink, white, 0.85)
        label(c, cx+r*radius-10, cy+5, "p", ink, "Times-Italic", 11)
    segment(c, (220, 29), (220, 185), "#D1DFE0", 0.5)
    c.showPage()
    c.save()


def overlap():
    c = new("overlap", 440, 69)
    a = {(k+1) % 60 for k in certify(0)}
    b = set(certify(1))
    assert len(a & b) == 9
    for n in range(60):
        x = 46+6.50*n
        if n in a and n in b:
            segment(c, (x, 28), (x, 53), "#C3DDDB", 4)
        if n % 5 == 0 or n == 59:
            label(c, x, 6, str(n), ash, size=8.2)
            segment(c, (x, 15), (x, 17), line, 0.7)
        for y, m in [(53, a), (28, b)]:
            if n in m:
                dot(c, (x, y), 2.55, teal if n in a & b else rust, white, .4)
            else:
                dot(c, (x, y), 0.76, line, line, .25)
    label(c, 19, 50, "A + 1", ink, "Helvetica-Bold", 9)
    label(c, 19, 25, "B", ink, "Helvetica-Bold", 9)
    c.showPage()
    c.save()


def window():
    from panels import MATRIX
    c = new("window", 444, 102)
    def pos(n):
        return 54+6.38*n
    for y, name in [(74, "Input"), (26, "Output")]:
        label(c, 21, y-2.6, name, ink, "Helvetica-Bold", 9)
        segment(c, (pos(0),y), (pos(59),y), line, .4)
        for j in range(60):
            if j % 2 == 0:
                segment(c, (pos(j),y-2.0), (pos(j),y+2.0), line, .52)
            else:
                dot(c, (pos(j),y), .72, line, line, .1)
    for k, (i, j) in enumerate(zip(*MATRIX)):
        col = teal if k<12 else rust
        x1, x2 = pos(i), pos(j)
        segment(c, (x1,74), (x2,26), col, .85 if k<12 else 1.55)
        dot(c, (x1,74), 2.55, col)
        dot(c, (x2,26), 2.55, col)
        label(c, x1, 84, str(i), col, "Helvetica-Bold" if k>=12 else "Helvetica", 8.2)
        label(c, x2, 10, str(j), col, "Helvetica-Bold" if k>=12 else "Helvetica", 8.2)
    c.showPage()
    c.save()


def traces():
    from certificates import x, phi
    c = new("traces", 428, 151)
    for q,cx in [(7,100), (10,328)]:
        n = 6*q
        cy, radius = 67, 57
        def xy(k, offset=0):
            theta = 2*pi*k/n
            return cx+(radius+offset)*cos(theta),cy+(radius+offset)*sin(theta)
        p = 1/(2*cos(2*pi/n))
        pairs = [(0,3*q), (1,3*q-3), (n-1,3*q+3), (q-1,q+1), (5*q-1,5*q+1)]
        basic = {tuple(sorted((i, -j % n))) for i,j in pairs}
        if q == 10:
            powers = [(x**i).mod(phi) for i in range(60)]
            r = powers[1]+powers[59]
            full = {(i,j) for i in range(60) for j in range(i+1, 60)
                    if (r*(powers[i]+powers[j])).mod(phi) == 1+powers[(i+j) % 60]}
            assert basic <= full and len(full) == 7
        else:
            full = basic
        label(c, cx, 138, f"Order {n}", ink, "Helvetica-Bold", 10)
        dot(c, (cx,cy), radius, white, line, .8)
        for j in range(n):
            segment(c, xy(j,-1.5), xy(j,1.5), line, .5)
        for i,j in sorted(full):
            col = teal if (i,j) in basic else rust
            a, b = xy(i), xy(j)
            assert abs((a[0]-cx-p*radius)*(b[1]-cy)-(b[0]-cx-p*radius)*(a[1]-cy)) < 1e-7
            segment(c, a, b, col, .88)
            for pt in (a,b):
                dot(c, pt, 2.1, col)
        dot(c, (cx+p*radius,cy), 3, ink)
    segment(c, (214,17), (214,122), "#D1DFE0", .55)
    c.showPage()
    c.save()


if __name__ == "__main__":
    diagrams()
    overlap()
    window()
    traces()
