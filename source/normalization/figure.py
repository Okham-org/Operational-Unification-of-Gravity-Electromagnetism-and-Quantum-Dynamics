"""Plot the quadrature measured under the assumed collective readout."""
import math
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont("Body", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))
c=Canvas(str(Path(__file__).with_name('sampling.pdf')),pagesize=(458,153),invariant=True)
ink,teal,amber,grid=map(HexColor,("#1B3447","#046568","#BB5B1D","#C9D8DD"))
def label(x,y,t,col=ink,bold=False,size=9):
    c.setFont("Bold" if bold else "Body",size)
    c.setFillColor(col)
    c.drawString(x,y,t)
label(6,140,"Re Fₙ(s)",bold=True)
label(97,140,"N = 4",teal,True)
label(166,140,"N = 24",amber,True)
c.setFillColor(ink)
c.circle(254,144,2.4,stroke=0,fill=1)
label(262,140,"21 coincident samples")
x=lambda s:29+418*s
y=lambda z:77+46*z
c.setStrokeColor(grid)
c.setLineWidth(.5)
for u,t in [(1,"1"),(0,"0"),(-1,"−1")]:
    c.line(x(0),y(u),x(1),y(u))
    label(6,y(u)-3,t)
for i,t in enumerate(("0","0.25","0.50","0.75","1")):
    c.line(x(i/4),31,x(i/4),123)
    label(x(i/4)-len(t)*2.5,14,t)
label(403,14,"s",bold=True)
for n,col,width in [(24,amber,1),(4,teal,1.8)]:
    c.setStrokeColor(col)
    c.setLineWidth(width)
    p=c.beginPath()
    p.moveTo(x(0),y(1))
    for j in range(1,1921):
        p.lineTo(x(j/1920),y(math.cos(math.tau*n*j/1920)))
    c.drawPath(p)
for j in range(21):
    c.setFillColor(ink)
    c.setStrokeColorRGB(1,1,1)
    c.setLineWidth(.65)
    c.circle(x(j/20),y(math.cos(math.tau*4*j/20)),2.65,fill=1)
c.save()
