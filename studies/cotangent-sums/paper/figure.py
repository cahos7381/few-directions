"""Recreate the five lines in the extremal example. ReportLab, Apache-2.0."""
from math import cos, sin, pi, hypot
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

out = Path(__file__).resolve().parent / "pencil.pdf"
c = Canvas(str(out), pagesize=(442,216), invariant=1)
c.setAuthor("Few Directions Project")
c.setTitle("The five contact lines at 1+i")
navy, teal, rust, ash, light = map(HexColor, (
    "#132B37","#005A5E","#A13D27","#4A5B67","#B1C8CB"))
c.setLineCap(1)
def line(p,q,col,w):
    c.setStrokeColor(col)
    c.setLineWidth(w)
    c.line(*p,*q)
def dot(p,col,r):
    c.setFillColor(col)
    c.circle(*p,r,fill=1,stroke=0)
def text(x,y,s,size=10,col=navy,font='Helvetica',anchor='left'):
    c.setFont(font,size)
    c.setFillColor(col)
    (c.drawCentredString if anchor=='middle' else c.drawString)(x,y,s)
x,y,R = 107,102,81
P=x+R,y+R
dots=[(x+R*cos(pi*j/12),y+R*sin(pi*j/12)) for j in range(24)]
c.setStrokeColor(light)
c.setLineWidth(.9)
c.circle(x,y,R)
for z in dots:
    dot(z,ash,1.65)
pairs=[((0,0),rust),((6,6),rust),((3,15),ash),((2,20),teal),((4,10),teal)]
for (a,b),col in pairs:
    A,B = dots[a],dots[b]
    dx,dy = B[0]-P[0],B[1]-P[1]
    s = max(1,hypot(A[0]-P[0],A[1]-P[1])/hypot(dx,dy))
    if a==b: s+=.22
    line(P,(P[0]+s*dx,P[1]+s*dy),col,1.24)
    for v in set([a,b]):
        dot(dots[v],col,2.65)
dot(P,navy,2.9)
text(187,193,'1 + i',12,navy,'Times-Italic','middle')
dot((x,y),ash,1.5)
text(x-2,y-13,'0',10,ash,'Times-Italic')
labels={0:(13,-3),2:(24,-3),3:(11,-2),4:(2,21),6:(-1,9),10:(-13,3),15:(-11,-11),20:(5,-12)}
for j,(dx,dy) in labels.items():
    X,Y=dots[j]
    text(X+dx,Y+dy,str(j),9,navy,'Helvetica','middle')
line((229,20),(229,197),light,.65)
text(251,182,'Order 24',14,navy,'Helvetica-Bold')
text(251,163,'Vertex j has argument j' + chr(183) + '15' + chr(176) + '.',10.8,ash)
for y0,label,pairs0,col in [(133,'Tangents','(0, 0)   (6, 6)',rust),(87,'Other secants','(2, 20)   (4, 10)',teal),(41,'Diameter','(3, 15)',ash)]:
    line((251,y0+3),(273,y0+3),col,1.6)
    text(282,y0,label,10.7,col,'Helvetica-Bold')
    text(282,y0-16,pairs0,11.4,navy,'Times-Roman')
c.showPage()
c.save()
