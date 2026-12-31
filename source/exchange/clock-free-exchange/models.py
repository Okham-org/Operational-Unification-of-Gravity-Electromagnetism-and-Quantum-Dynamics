"""Assemble dimensioned balances. No withheld outcome and no time column.
Each case contains balances (always included), closures (removed one by one)
and a coordinate map. Units and external calibration are documented in Sources.md.
"""
from fractions import Fraction as Q
import math,csv
from pathlib import Path
from dataclasses import dataclass

def read(name):
    with (Path(__file__).parent/'quanta'/name).open() as f:return list(csv.DictReader(f))

@dataclass
class Case:
    label:str
    group:str
    unit:str
    variables:list
    balances:list
    closures:list
    target:str
    decode:str='identity'

def rounded(x,n):
    return Q(round(x*10**n),10**n)
def gauges():
    # Calibrations and inputs only. No measured range or temperature rise.
    for h in [300,600,800,1000]:
        yield Case('G'+str(h),'Galileo','punti',['advance','spin','loss','range_sq'],
            [('descent',dict(advance=1,spin=1,loss=1),h)],
            [('no loss',dict(loss=1),0),
             ('solid rolling',dict(spin=5,advance=-2),0),
             ('horizontal exit and vertical fall',dict(range_sq=1,advance=-4*828),0)],'range_sq','sqrt')
    # Joule. Cancel the conversion of grains to kg on both sides.
    fall=Q('1260.248')*Q('.0254')
    work_per_grain=Q('9.80665')*fall
    yield Case('J','Joule','degF',['water','pulley','other','rise'],
        [('fall',dict(water=1,pulley=1,other=1),round(406152*work_per_grain*10))],
        [('resistance',dict(pulley=1),round(2837*work_per_grain*10)),
         ('no further loss',dict(other=1),0),
         ('effective heat capacity',dict(water=1,rise=-round(Q('97470.2')*4184*5*10/9)),0)],'rise')
    # Gravitational work per equivalent mass. Comparison unit 1e-18.
    potential=(Q('9.7979441')+Q('9.7965514'))*Q('452.596')/2
    yield Case('T','Tokyo','1e-18',['ratio','shift','other'],
        [('equivalent work',dict(shift=round(Q(299792458**2,10**4)),other=round(Q(299792458**2,10**4))),round(potential*10**14))],
        [('ideal transfer',dict(other=1),0),
         ('clock reads fractional energy',dict(shift=1,ratio=-1),0)],'ratio')
    # Energy in nano-eV. Unknown work/contact offset is common to both lines.
    hc=Q('1239.8419843320026')
    for wave in (365,405,436,546):
        yield Case('P'+str(wave),'Photocell','V',['offset','base','excess'],
            [('reference light',dict(offset=1,base=1),round(hc*10**9/568)),
             ('incident light',dict(offset=1,excess=1),round(hc*10**9/wave))],
            [('568 nm calibration and electric work',dict(base=1),310000000)],'excess','nano')
    for line in read('compton.csv'):
        deg=int(line['angle_deg'])
        # Same conservation equation. An independent detector OR momentum
        # conservation closes the system. Never use both in a prediction.
        for mode in ('electron','angle'):
            if mode=='electron':
                closure=('measured recoil',dict(electron=1),Q(line['electron_keV']))
            else:
                r=Q('661.6')*Q(str(1-math.cos(math.radians(deg))))/511
                closure=('relativistic kinematics',dict(electron=1,photon=-rounded(r,8)),0)
            yield Case(mode+str(deg),'Compton '+mode,'keV',['electron','photon'],
                [('incident',dict(electron=1,photon=1),Q('661.6'))],[closure],'photon')
    lines=read('capture.csv')
    ref,=(r for r in lines if r['role']=='reference')
    for mass in read('mass.csv'):
        name=mass['isotope']
        # All quantities in 10^-12 inverse pm, after external energy conversion.
        k=Q('0.0013310250506')
        def line_energy(r):return round(10**12/Q(r['lambda_trans_pm']))
        known=[r for r in lines if r['isotope']==name and r['role']=='debit']
        debits={'line'+str(i):line_energy(r) for i,r in enumerate(known)}
        yield Case(name,'Capture','1/pm',['star','mass','ref',*debits],
            [('cascade',{'star':1,'mass':-1,'ref':-1,**dict.fromkeys(debits,1)},0)],
            [('mass equivalent',dict(mass=1),round(10**12*Q(mass['trap_u'])/k)),
             ('deuterium',dict(ref=1),line_energy(ref)),
             *[(j,{j:1},v) for j,v in debits.items()]],'star','pico')

def joint(skip):
    """Separate cross-calibration. A full reference nucleus replaces k.
    y is inverse wavelength in 1e-9/pm units, b converts 1e-11 u to those units.
    """
    lines=read('capture.csv')
    ref,=(r for r in lines if r['role']=='reference')
    def wave(r):return round(10**9/Q(r['lambda_trans_pm']))
    partial=full=None
    for m in read('mass.csv'):
        name=m['isotope']
        use=[r for r in lines if r['isotope']==name and (name!=skip or r['role']!='reserved')]
        row={'scale':int(10**11*Q(m['trap_u']))}
        if name==skip:row['star']=-1
        eq=(name,row,sum(wave(r) for r in use)-wave(ref))
        if name==skip:partial=eq
        else:full=eq
    return Case('cross'+skip,'Cross capture','1/pm',['scale','star'],[partial],[full],'star','nano')

def decode(c,x):
    if c.decode=='sqrt':return math.sqrt(x)
    return float(Q(x)/{'identity':1,'nano':10**9,'pico':10**12}[c.decode])


def bridge(wave,source='29Si'):
    """Calibrate H=hc in eV nm on one gamma spectrum, then predict a photo-voltage.
    m_u c² in eV is supplied, so this is not metrologically independent.
    """
    lines=read('capture.csv')
    m,=(r for r in read('mass.csv') if r['isotope']==source)
    sig=sum((1 if r['isotope']==source else -1)/Q(r['lambda_trans_pm'])
            for r in lines if r['isotope'] in (source,'2H'))
    # Gamma in pm, photo in nm. Divide the nuclear energy row by 1000.
    mu=Q('931494103.72')
    return Case('bridge'+source+'_'+str(wave),'Photo via '+source,'V',['voltage','H'],
        [('electric work',dict(voltage=1,H=Q(1,568)-Q(1,wave)),Q('.31'))],
        [('nuclear transfer',dict(H=rounded(sig,8)),rounded(Q(m['trap_u'])*mu/1000,8))],
        'voltage')

def all_cases():
    yield from gauges()
    for source in ['29Si','33S']:
        yield joint(source)
        for wave in (365,405,436,546):
            yield bridge(wave,source)
