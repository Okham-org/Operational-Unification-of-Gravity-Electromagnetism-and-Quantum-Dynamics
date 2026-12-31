"""Regenerate the unwrapped-angle example for the article using ReportLab."""
import contextlib, io, math, runpy
from trajectories import sources
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

with contextlib.redirect_stdout(io.StringIO()):
    advance=runpy.run_path(str(sources()/'geometry/check.py'))['advance']
s=(1.,0.,0.,1.,1.,1.,0.,1.,0.,1.,0.,0.,0.)
phase=0.
rows=[(0.,1.,0.)]
roots=[]
for i in range(1,4097):
    n=advance(s,1/1024,.5,1.,.05,'conformal',2)
    if n[0]*s[0]<0:
        roots.append((i-1+s[0]/(s[0]-n[0]))/1024)
    phase+=math.atan2(s[0]*n[1]-s[1]*n[0],s[0]*n[0]+s[1]*n[1])
    s=n
    rows.append((i/1024,s[0],phase))
assert len(roots)==4 and abs(phase-12.60671)<.00001
c=canvas.Canvas('phase.pdf',pagesize=(458,183),invariant=True)
c.setTitle('Accumulated phase and zero crossings')
ink='#17374a'
teal='#006a6a'
orange='#ae4c27'
def line(x,y,x1,y1,col,w=.6):
    c.setLineWidth(w);c.setStrokeColor(HexColor(col));c.line(x,y,x1,y1)
def label(x,y,t,col=ink,bold=False,size=9):
    c.setFillColor(HexColor(col));c.setFont('Helvetica-Bold' if bold else 'Helvetica',size);c.drawString(x,y,t)
X=lambda t:33+102*t
Y=lambda p:104+4.4*p
Z=lambda v:54+26*v
for t in range(5):
    line(X(t),21,X(t),164,'#d7e3e3')
    label(X(t)-2,8,str(t))
for h in (0,6,12):
    label(14,Y(h)-3,str(h))
    line(33,Y(h),441,Y(h),'#d7e3e3')
for v in (-1,0,1):
    label(14 if v<0 else 17,Z(v)-3,str(v))
    line(33,Z(v),441,Z(v),'#8fa2a8' if v==0 else '#d7e3e3')
c.setDash(2,2)
for t in roots:line(X(t),22,X(t),163,'#c59876',.8)
c.setDash()
for j,fn,col in ((1,Z,orange),(2,Y,teal)):
    p=c.beginPath();p.moveTo(X(0),fn(rows[0][j]))
    for row in rows[1::2]:p.lineTo(X(row[0]),fn(row[j]))
    c.setLineWidth(1.7);c.setStrokeColor(HexColor(col));c.drawPath(p)
for t in roots:
    c.setFillColor(HexColor(orange));c.circle(X(t),Z(0),2.2,stroke=0,fill=1)
label(34,171,'Accumulated phase in radians',teal,True,10)
label(34,88,'Field component x',orange,True,10)
label(337,171,'Trial with Q = 1 and L = 1',ink,False,9)
label(257,8,'Conformal time')
c.showPage();c.save()
