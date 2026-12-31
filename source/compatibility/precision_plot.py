"""Paired errors from exact rational spinor trajectories. Requires ReportLab."""
from fractions import Fraction as F
from math import log10
from rational import prepare, observe, invert
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

plot = Canvas('precision.pdf', pagesize=(458,118), invariant=True)
plot.setTitle('Rounding phase derivatives to six decimal places')
ink, sea, rust, grid = '#17374A', '#006769', '#A84724', '#CEDFDF'

def line(x,y,r,s,col,w=.6):
    plot.setStrokeColor(HexColor(col))
    plot.setLineWidth(w)
    plot.line(x,y,r,s)

def label(x,y,value,size=9,col=ink,bold=False,anchor='left'):
    plot.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    plot.setFillColor(HexColor(col))
    {'left':plot.drawString,'right':plot.drawRightString,'mid':plot.drawCentredString}[anchor](x,y,value)

def X(e):
    return 70+(e+8)*33

label(7,105,'g = d',9,ink,True)
label(70,105,'Absolute relative error',9,ink,True)
label(262,105,'Gravity combination',9,sea,True)
label(442,105,'Mode K',9,rust,True,'right')
for j in range(-8,4,2):
    x=X(j)
    line(x,17,x,98,grid)
    label(x-2,5,'10',8,anchor='mid')
    label(x+3,9,str(j),6)
for i in range(4):
    g=F(1,10**i)
    y=88-20*i
    label(7,y-3,format(float(g),'g'))
    model=prepare(F(7,5),F(8,9),F(5,7),g,9,g,F(9,10),F(7,6))
    obs=observe(model)
    est=invert({key:tuple(round(v,6) for v in obs[key]) for key in obs})
    errors=[abs(est.H/model.kappa-1),abs(est.W*est.T2/est.D2/model.K-1)]
    a,b=[X(log10(float(e))) for e in errors]
    line(a,y,b,y,grid,2)
    plot.setFillColor(HexColor(sea))
    plot.circle(a,y,3.8,stroke=0,fill=1)
    plot.setFillColor(HexColor(rust))
    plot.rect(b-3.5,y-3.5,7,7,stroke=0,fill=1)
plot.save()
