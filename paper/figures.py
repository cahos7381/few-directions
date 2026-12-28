"""Regenerate the paper's diagrams with ReportLab and installed TrueType fonts."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

base = Path(__file__).parent
for name,win,linux in [('Sans','arial','DejaVuSans'),('Bold','arialbd','DejaVuSans-Bold'),
                       ('Ital','cambriai','DejaVuSerif-Italic')]:
    paths=[Path('C:/Windows/Fonts')/(win+'.ttf'),Path('/usr/share/fonts/truetype/dejavu')/(linux+'.ttf')]
    pdfmetrics.registerFont(TTFont(name,str(next(p for p in paths if p.is_file()))))

ink,teal,coral,muted,light,sea,pink,white=map(HexColor,
    ['#142d39','#006968','#b33d2b','#425966','#c2d1d3','#c7e9e3','#f7ded3','#ffffff'])


def label(c,x,y,body,size=9,colour=ink,face='Sans',centre=True):
    c.setFillColor(colour)
    c.setFont(face,size)
    if centre:
        c.drawCentredString(x,y,body)
    else:
        c.drawString(x,y,body)


def dot(c,x,y,r,bg,fg,width=0.8):
    c.setLineWidth(width)
    c.setStrokeColor(fg)
    c.setFillColor(bg)
    c.circle(x,y,r,stroke=1,fill=1)


def grid():
    c=Canvas(str(base/'sublevels.pdf'),pagesize=(456,196),invariant=1)
    c.setTitle('A translated grid at three levels')
    c.setLineCap(1)
    points=[(x,y) for x in range(-4,5) for y in range(-4,5)]
    edges=[((x,y),(x+i,y+j)) for x,y in points for i,j in [(0,1),(1,0)] if (x+i,y+j) in points]
    faces=[[(x+i,y+j) for i in (0,1) for j in (0,1)] for x in range(-4,4) for y in range(-4,4)]
    for step,t in enumerate([-7,2,18]):
        mid=76+152*step
        def pos(p):
            return mid+15*p[0],99+15*p[1]
        below={p for p in points if p[0]**2+p[1]**2+4*p[0]*p[1]<=t}
        V=len(below)
        E=sum(a in below and b in below for a,b in edges)
        F=0
        c.setFillColor(sea)
        for f in faces:
            if set(f)<=below:
                F+=1
                c.rect(*pos(f[0]),15,15,fill=1,stroke=0)
        for a,b in edges:
            keep=a in below and b in below
            c.setLineWidth(1.25 if keep else .5)
            c.setStrokeColor(teal if keep else light)
            c.line(*pos(a),*pos(b))
        for p in points:
            lo=p in below
            dot(c,*pos(p),2.1 if lo else 1.85,teal if lo else white,teal if lo else coral,.85)
        label(c,mid,177,'t = '+str(t).replace('-','−'),11,ink,'Ital')
        label(c,mid,18,f'{V} − {E} + {F} = {V-E+F}',10,teal,'Bold')
        print(t,V,E,F,V-E+F)
    c.showPage()
    c.save()


def smoothing():
    c=Canvas(str(base/'smoothing.pdf'),pagesize=(450,178),invariant=1)
    c.setTitle('Source-dependent smoothing and the mass of the Laplacian')
    c.setLineCap(1)
    for mid in (100,340):
        c.setLineWidth(2.3)
        c.setStrokeColor(teal)
        c.line(mid-84,26,mid+84,26)
        label(c,mid+92,22,'E',11,teal,'Ital')
    for x,y,r,title,tag,dist in [(100,51,22,'Near the compact set','ε','d ≤ 2ε'),
                                 (340,94,34,'Farther away','d/2','d > 2ε')]:
        dot(c,x,y,r,pink,coral,1)
        c.setStrokeColor(teal)
        c.setLineWidth(2.2)
        c.line(x-30,26,x+30,26)
        c.setStrokeColor(muted)
        c.setLineWidth(.8)
        c.setDash(2,2)
        c.line(x,y,x,26)
        c.setDash()
        c.setStrokeColor(coral)
        c.setLineWidth(1)
        c.line(x,y,x+r,y)
        dot(c,x,26,2,teal,teal)
        dot(c,x,y,2.15,coral,coral)
        label(c,x-10,y+3,'w',11,ink,'Ital')
        label(c,x+r/2+2,y+5,tag,10.5,ink,'Ital')
        label(c,x-10,(y+26)/2-3,'d',10.5,muted,'Ital')
        label(c,x,5,dist,10,ink,'Ital')
    c.setStrokeColor(light)
    c.setLineWidth(.5)
    c.line(220,10,220,170)
    label(c,100,161,'Near the set',10,ink,'Bold')
    label(c,100,143,'Fixed minimum radius',9,muted)
    label(c,340,161,'Farther away',10,ink,'Bold')
    label(c,340,143,'Radius proportional to distance',9,muted)
    c.showPage()
    c.save()


def families():
    import math
    c=Canvas(str(base/'families.pdf'),pagesize=(456,204),invariant=1)
    c.setTitle('Two rotations with twenty-one directions')
    c.setLineCap(1)
    c.setLineJoin(1)
    c.setStrokeColor(light)
    c.setLineWidth(.6)
    c.line(228,8,228,198)
    for cx,theta,title,sub,centre in [
        (110,2*math.pi/35,'Two rotated polygons','14 points    /    21 directions',False),
        (346,math.pi/2,'Quarter turn and centre','15 points    /    21 directions',True)]:
        cy=99
        r=69
        label(c,cx,188,title,10.7,ink,'Bold')
        label(c,cx,4,sub,9.5,muted,'Sans')
        c.setStrokeColor(light)
        c.setLineWidth(.65)
        c.circle(cx,cy,r,stroke=1,fill=0)
        coords=[]
        for angle,tint in [(0,teal),(theta,coral)]:
            pts=[(cx+r*math.cos(angle+j*math.tau/7),
                  cy+r*math.sin(angle+j*math.tau/7)) for j in range(7)]
            coords.append(pts)
            c.setLineWidth(1.1)
            c.setStrokeColor(tint)
            path=c.beginPath()
            path.moveTo(*pts[0])
            for pt in pts[1:]:
                path.lineTo(*pt)
            path.close()
            c.drawPath(path,stroke=1,fill=0)
        if centre:
            # Radial direction to 1 parallels the chord from i*zeta^2 to i*zeta^5.
            c.setStrokeColor(ink)
            c.setLineWidth(.95)
            c.line(cx,cy,*coords[0][0])
            c.setDash(3,2.6)
            c.line(*coords[1][2],*coords[1][5])
            c.setDash()
            dot(c,cx,cy,3.1,ink,white,1)
        for j,pts in enumerate(coords):
            for x,y in pts:
                if j==0:
                    dot(c,x,y,3.25,teal,white,.75)
                else:
                    dot(c,x,y,2.85,white,coral,1.3)
    c.showPage()
    c.save()


if __name__=='__main__':
    grid()
    smoothing()
    families()
