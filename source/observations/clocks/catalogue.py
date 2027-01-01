"""Reproduce the inventory from the OpenAI Git objects. No network access."""
from pathlib import Path
import re, subprocess, sys
from collections import Counter

G = ['git','--no-replace-objects','--git-dir',str(Path(sys.argv[1]).resolve())]
C = 'a2bbc6fd79ca59f967fa6599169d1e688ca75185'
P = '0364b3e06d1c3b91010358658966a9ae79491f15'
def git(*args):
    return subprocess.check_output(G+list(args)).decode('utf-8')
def get(path, rev=C):
    return git('show',rev+':'+path)
assert git('rev-parse',C+'^1').strip()==P
hist = get('history.md').split('## December 31, 2026')[1].split('## December 25, 2026')[0]
paths = set(git('diff','--name-only','--no-renames','--diff-filter=A',P,C,'--','preprints/**/paper.pdf').splitlines())
listed = set(re.findall(r'\((preprints/[^)]*/paper.pdf)\)',hist))
assert len(listed)==55 and len(paths)==57 and listed<=paths
lean = set(re.findall('id: ../(.*pdf)', get('lean/formalization.yaml')))
old = set(re.findall('id: ../(.*pdf)', get('lean/formalization.yaml',P)))
assert lean-old==lean&paths and len(lean-old)==28
toc=get('CONTENTS.md')
refs={}
for block in re.split(r'<a name="family-(\d+)"></a>',toc)[1:]:
    if block.isdecimal():
        family=int(block)
        continue
    for hit in re.finditer(r'&emsp;\[(.+?)\]\((preprints/[^)]*/paper.pdf)\)\s*(.*?)\s*</td>',block,re.S):
        title,path,abstract=hit.groups()
        if path not in paths:
            continue
        assert path not in refs and abstract.strip()
        # Descriptive screening only. No absence of a word is an exclusion theorem.
        tags=[k for k,pattern in {
            'reloj':r'\bclock|proper time|time dilation|redshift',
            'curvatura':r'curvature|Kretschmann|Weyl tensor',
            'gravedad':r'gravitation|Einstein|general relativity|black hole',
            'presión':r'pressure|hydrostatic|Navier.Stokes',
            'marea':r'tidal|geodesic deviation',
            'escala':r'scal(e|ing)|exponent|self.similar',
        }.items() if re.search(pattern,title+' '+abstract,re.I)]
        refs[path]=(family,','.join(tags) or '—')
assert set(refs)==paths
counts = Counter(x[0] for x in refs.values())
assert counts=={158:2,388:5,389:39,390:6,391:5}
print('family\tlisted_in_dec31_history\tlisted_in_lean_sources\tterms_in_title_or_abstract\tcommit_url')
for path,(f,tags) in sorted(refs.items(), key=lambda item:item[1][0]):
    print(f,int(path in listed),int(path in lean),tags,'https://github.com/openai/math/blob/'+C+'/'+path,sep='\t')
