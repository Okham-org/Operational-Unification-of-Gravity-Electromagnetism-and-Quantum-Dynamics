from pathlib import Path
import numpy as np, runpy
here=Path(__file__).resolve().parent
data=runpy.run_path(str(here/'observable_tests.py'))
V=data['VIDEO']
L,H=data['LOW'],data['HIGH']
def figure(n):
    lines=[]
    add=lines.append
    add(r'\begin{center}\begingroup\setlength{\unitlength}{1pt}\sffamily\small\begin{picture}(430,164)')
    def put(x,y,text):
        return r'\put(%.2f,%.2f){%s}'%(x,y,text)
    def label(x,y,t,k=''):
        add(put(x,y,r'\makebox(0,0)['+k+']{'+t+'}'))
    def path(x,y,u,v):
        add(r'\qbezier(%.2f,%.2f)(%.2f,%.2f)(%.2f,%.2f)'%(x,y,(x+u)/2,(y+v)/2,u,v))
    def mark(x,y,series):
        if series==0:
            add(put(x,y,r'\makebox(0,0){\Large •}'))
        else:
            add(put(x-2.5,y-2.5,r'\rule{5pt}{5pt}'))
    xmin,xmax,xticks,ymax,yticks=(3,10,range(3,11),32,range(0,31,10)) if n==1 else (0,100,range(0,101,20),30,range(0,31,10))
    X=lambda x: 25+383*(x-xmin)/(xmax-xmin)
    Y=lambda y: 29+111*y/ymax
    add(r'\color{ink}\linethickness{.3pt}')
    for y in yticks:
        label(18,Y(y),str(y),'r')
        add(r'{\color{ink!23!white}'+put(25,Y(y),r'\rule{383pt}{.35pt}')+'}')
    for x in xticks: label(X(x),18,str(x))
    label(216,3,'Calibration frames' if n==1 else r'Conversion (\%)')
    label(25,155,r'\textbf{RMSE (mm)}' if n==1 else r'\textbf{Dimer yield (\%)}','l')
    if n==1:
        t,x,y=V.T
        t=t-t[0]
        series=[[],[]]
        for j in xticks:
            u,x0=np.polyfit(t[:j],x[:j],1)
            for i,pred in enumerate([np.polyval(np.polyfit(x[:j],y[:j],2),x[j:]),np.polyval(np.polyfit(t[:j],y[:j],2),(x[j:]-x0)/u)]):
                series[i].append((j,1000*np.sqrt(np.mean((pred-y[j:])**2))))
        legends=('Direct fit','Via time')
        cap='Later-frame errors at the same measured positions. Each split tests the remaining frames.'
    else:
        series=[list(zip(100-arr[:,1],arr[:,2])) for arr in (L,H)]
        legends=(r'189.5 °C',r'204.5 °C')
        cap='The line interpolates the cooler observations. The squares show the hotter series.'
    for i,coords in enumerate(series):
        add(r'\color{'+['sea','rust'][i]+r'}\linethickness{1.15pt}')
        mark(254+91*i,155,i)
        label(262+91*i,155,legends[i],'l')
        if n==1 or i==0:
            for (x,y),(z,w) in zip(coords,coords[1:]): path(X(x),Y(y),X(z),Y(w))
        for x,y in coords: mark(X(x),Y(y),i)
    add(r'\end{picture}\endgroup\par\small\textbf{Figure '+str(n)+'.} '+cap+r'\end{center}')
    return '\n'.join(lines)

if __name__=="__main__":
    tex=(here.parent/"On_the_Relational_Foundations_of_Physical_Reality.tex").read_text()
    for i in [1,2]:
        if figure(i) not in tex:
            raise ValueError(f"Check source coordinates for figure {i}")
        print(f"Figure {i} matches the data and plotting code.")
