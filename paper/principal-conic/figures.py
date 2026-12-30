"""Vector diagrams for Linear Bounds on Directions. Requires ReportLab. Apache-2.0."""
from math import cos, sin, pi
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import atan2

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


def staircase():
    c = new("staircase", 442, 120)
    x = lambda t: 33 + 378*(t-1)
    y = lambda t: 19 + 86*t
    for v, labeltext in [(1, "1"), (0.5, "1/2"), (1/3, "1/3"), (.2, "1/5")]:
        segment(c, (x(1), y(v)), (x(2), y(v)), light, .8)
        label(c, 18, y(v)-2.7, labeltext, ash, size=8.3)
    for j, labeltext in [(1, "1"), (2, "3/2"), (3, "5/3"), (4, "7/4"), (5, "9/5")]:
        xp = x(2-1/j)
        segment(c, (xp, y(0)), (xp, y(1)), light, .65)
        label(c, xp, 5, labeltext, ash, size=8.3)
    segment(c, (x(1), y(0)), (x(2), y(0)), line, .85)
    segment(c, (x(1), y(0)), (x(1), y(1)), line, .85)
    segment(c, (x(2), y(0)), (x(2), y(1)), line, .6)
    label(c, x(2), 5, "2", ash, size=8.3)
    for j in range(1, 44):
        xp, xn = x(2-1/j), x(2-1/(j+1))
        segment(c, (xp, y(1/j)), (xn, y(1/j)), teal, 1.9 if j < 9 else 1.15)
        segment(c, (xn, y(1/j)), (xn, y(1/(j+1))), rust, 1.85 if j < 9 else .75)
        if j < 6:
            for v in [1/j, 1/(j+1)]:
                dot(c, (xn, y(v)), 2 if j < 4 else 1.7, rust, rust, 0)
    dot(c, (x(1), y(1)), 2.4, white, teal, 1.15)
    label(c, 350, 95, "Normalized least degree", ink, "Helvetica-Bold", 9.5)
    segment(c, (299, 80), (310, 80), rust, 1.9)
    label(c, 356, 77, "Full interval of limits", ash, size=9)
    segment(c, (299, 66), (310, 66), teal, 1.9)
    label(c, 343, 63, "Single limit", ash, size=9)
    c.save()


def layers():
    c = new("layers", 442, 124)
    for p, x in enumerate([68, 221, 374], 1):
        r = 44
        dot(c, (x, 72), r, white, line, .85)
        for layer in range(p):
            pts = [(x+r*cos(t), 72+r*sin(t)) for t in
                   [j*pi/4+layer*atan2(16, 63) for j in range(8)]]
            color = [teal, rust, ink][layer]
            for j, pt in enumerate(pts):
                segment(c, pt, pts[(j+1)%8], color, .48)
            for pt in pts:
                dot(c, pt, 2.55, color)
        label(c, x, 6, f"{8*p} points    /    {8*(2*p-1)} directions", ink,
              "Helvetica-Bold", 9.1)
        if p < 3:
            segment(c, (x+76, 29), (x+76, 116), light, 1.2)
    c.save()



def sharp():
    """An extremal pair with the same 24 slopes, from a dodecagon."""
    import cmath
    from itertools import combinations
    c = new("sharp", 442, 178)
    roots = [cmath.exp(j*pi*1j/6) for j in range(12)]
    p = .29*cmath.exp(pi*1j/12)
    def angles(pts):
        return { (round(((a-b)/(a-b).conjugate()).real, 8),
                  round(((a-b)/(a-b).conjugate()).imag, 8)) for a,b in combinations(pts,2) }
    def line_size(pts):
        return max(sum(abs(((z-a)/(b-a)).imag)<1e-8 for z in pts)
                   for a,b in combinations(pts,2))
    for e, cx in enumerate([106,336]):
        a = roots[2+e:]
        pts = a+[p,-p]+([0] if e else [])
        assert len(pts) == 12 and len(angles(pts)) == 24 and line_size(pts) == 2+e
        assert angles(pts) == angles(roots+[p,-p])
        x = lambda z: (cx+70*z.real, 100+70*z.imag)
        dot(c,(cx,100),70,white,line,.95)
        for r in a:
            segment(c,x(p),x(r),line,.45)
        for j,r in enumerate(roots):
            if r in a:
                dot(c,x(r),3.0,teal)
            else:
                dot(c,x(r),2.8,white,line,1)
        segment(c,x(p),x(-p),rust,1.25)
        segment(c,x(roots[3]),x(roots[4]),rust,1.25)
        for r in [p,-p]:
            dot(c,x(r),3.4,rust)
        if e:
            dot(c,x(0),3.05,ink)
        label(c,cx,6,("9 vertices and 3 exceptions" if e else
                       "10 vertices and 2 exceptions"),ink,"Helvetica-Bold",9.6)
    segment(c,(221,18),(221,169),light,1.2)
    c.save()



def sweep():
    c=new("sweep",442,153)
    colors=[teal,rust,ink,"#975F1C","#476DB1"]
    for i in range(5):
        y=27+23*i
        segment(c,(16,y),(422,y),light,.6)
        label(c,8,y-2.6,str(i),colors[i],size=8.5)
        label(c,434,y-2.6,str(4-i),colors[4-i],size=8.5)
    for i in range(5):
        y=27+23*i
        segment(c,(16,y),(156,146-y),colors[i],1.4)
    dot(c,(86,73),2.8,white,ink,.8)
    label(c,86,139,"One physical time",ink,"Helvetica-Bold",10)
    label(c,86,7,"Five equal projection values",ash,size=8.5)
    label(c,309,139,"Seven successive matchings",ink,"Helvetica-Bold",10)
    x=lambda t: 195+32*t
    y=lambda j: 27+23*j
    for j in range(1,8):
        xx=x(j-.5)
        segment(c,(xx,18),(xx,127),line,.38)
        label(c,xx,7,str(j),ash,size=8.5)
    for i in range(5):
        a=i
        for j in range(1,8):
            k=j-i
            b=a+(1 if k>i else -1) if 0<=k<5 and k!=i else a
            segment(c,(x(j-1),y(a)),(x(j),y(b)),colors[i],1.38)
            a=b
        assert a==4-i
    segment(c,(173,9),(173,147),line,.8)
    c.save()



def anchors():
    c=new("anchors",442,194)
    w=[-.95,-.61,-.28,.24,.56,.94]
    gamma=lambda x:.75*x+x*x/64
    panel=lambda x,y:(105+91*x,98+78*y)
    fine=lambda x:(334+91*x,26+127*x*x)
    for cx in (105,334):
        segment(c,(cx-96,98 if cx==105 else 26),(cx+96,98 if cx==105 else 26),line,.62)
        segment(c,(cx,18),(cx,174),line,.62)
    segment(c,panel(-.99,-.99),panel(.99,.99),rust,.9)
    for i in range(120):
        a,b=i/60-1,(i+1)/60-1
        segment(c,panel(a,gamma(a)),panel(b,gamma(b)),teal,.85)
        segment(c,fine(a),fine(b),teal,.9)
    for target in [-.56,.68]:
        for a in w:
            if a*target<0:
                segment(c,panel(target,target),panel(a,gamma(a)),ash,.64)
        dot(c,panel(target,target),3.25,rust)
    for a in w:
        dot(c,panel(a,gamma(a)),2.65,teal)
        dot(c,fine(a),2.65,teal)
    for i in [1,2,3]:
        segment(c,fine(w[i]),fine(w[i+1 if i<3 else 1]),ink,.68)
    for a in w[1:4]:
        dot(c,fine(a),2.65,teal)
    label(c,105,181,"Two targets on the diagonal",ink,"Helvetica-Bold",9.7)
    label(c,334,181,"Curvature after the shear",ink,"Helvetica-Bold",9.7)
    label(c,105,5,"Opposite triples give shorter times",ash,size=8.8)
    label(c,334,5,"The six centres form no collinear triple",ash,size=8.8)
    segment(c,(220,8),(220,187),light,1.2)
    c.save()



def passage():
    c = new("passage", 442, 151)
    v, w = -.45, .75
    def point(x, y, middle):
        return middle + x*26, 23 + y*26
    def axes(zero, x, y, a, b):
        segment(c, (zero-a, 23), (zero+b, 23), ash, .7)
        segment(c, (zero, 19), (zero, 131), ash, .7)
        label(c, zero+b+8, 20, x, ash, 'Times-Italic', 12)
        label(c, zero-7, 129, y, ash, 'Times-Italic', 12)
    def box(p, col):
        c.setFillColor(HexColor(col))
        path = c.beginPath()
        path.moveTo(*p[0])
        for z in p[1:]:
            path.lineTo(*z)
        path.close()
        c.drawPath(path,fill=1,stroke=0)
        for j in range(4):
            segment(c, p[j], p[(j+1)%4], teal if j%2==0 else rust, 1.5)
            dot(c,p[j],2.5,ink)
    left, right = 44, 326
    pairs = [(.5,1), (2.1,1), (2.1,3), (.5,3)]
    p = [point(z,t,left) for z,t in pairs]
    q = [point(z+t*v,t*w+z,right) for z,t in pairs]
    box(p,light)
    box(q,light)
    axes(left,"z","t",17,92)
    axes(right,"r","s",61,75)
    for pts in [p,q]:
        for j,(x,y) in enumerate(pts):
            label(c,x+(-8 if j in [0,3] else 7), y-2,"ABCD"[j],ink,"Helvetica-Bold",7.8)
    label(c,79,4,"Swap site",ash,"Helvetica-Bold",9)
    label(c,334,4,"Initial ranks",ash,"Helvetica-Bold",9)
    label(c,205,91, "r = z + tv",teal,"Times-Italic",12)
    label(c,205,76, "s = z + tw",rust,"Times-Italic",12)
    segment(c,(156,64),(254,64),ink,1)
    for k in [-1,1]:
        segment(c,(254,64),(249,64+k*2.3),ink,1)
    label(c,205,47,"area factor  |w - v|",ink,"Helvetica",9.2)
    c.showPage()
    c.save()




def poles():
    import cmath
    from itertools import combinations
    c = new("poles", 442, 172)
    h = 8
    points = [cmath.exp(1j*(2*j+1)*pi/h) for j in range(h)]
    p = 1/cos(pi/h)
    def code(a,b):
        z = (a-b)/(a-b).conjugate()
        return round(z.real,7), round(z.imag,7)
    old = {code(x,y) for x,y in combinations(points,2)}
    add = {code(p,x) for x in points}
    assert len(old)==h and len(add)==h and len(add & old) == 2
    assert add == {code(-p,x) for x in points}
    assert code(p,-p) in old
    for idx, cx in enumerate((109,333)):
        Y = 94
        r = 65
        def pos(z): return cx+r*z.real, Y+r*z.imag
        c.setStrokeColor(HexColor(line))
        c.setLineWidth(.7)
        c.circle(cx,Y,r,fill=0)
        for a,b in zip(points,points[1:]+[points[0]]):
            segment(c,pos(a),pos(b),line,.8)
        segment(c,pos(-p),pos(p),line,.75)
        q = p if idx == 0 else -p
        for z in points:
            if code(q,z) in old:
                segment(c,pos(q+.26*(q-z)), pos(z+.33*(z-q)), rust,1.55)
            else:
                segment(c,pos(q),pos(z),teal,.95)
        for z in points:
            dot(c,pos(z),3.45,ink)
        for z in [p,-p]:
            dot(c,pos(z),3.9,rust if z==q else white,white if z==q else rust,1)
            label(c,pos(z)[0] + (12 if z>0 else -14),Y-3.5,"p" if z>0 else "-p",rust,"Times-Italic",12)
        label(c,cx,6,"Two tangent directions" if idx==0 else "The same six new directions", ash,"Helvetica-Bold",9)
    c.showPage()
    c.save()


if __name__ == "__main__":
    staircase()
    layers()
    sharp()
    sweep()
    anchors()
    passage()
    poles()
