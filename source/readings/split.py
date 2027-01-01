"""Split the complete draft into contiguous readings, preserving page labels and link targets.
Usage: python split.py MAIN.pdf guides.pdf OUTPUT_DIR
"""
import json
from pathlib import Path
import sys
from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, NameObject, TextStringObject

SOURCE = Path(__file__).resolve().parent
PARTS = json.loads((SOURCE / 'sections.json').read_text(encoding="utf-8"))
URL = "https://raw.githubusercontent.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/main/On_the_Relational_Foundations_of_Physical_Reality_v0.30_Draft.pdf"
NAME = NameObject


def actions(pg):
    if '/Annots' in pg:
        for ref in pg['/Annots']:
            annotation = ref.get_object()
            if '/A' in annotation:
                yield annotation['/A']


def addmarks(r, w, items, start, end, parent=None):
    anchor = None
    for item in items:
        if isinstance(item, list):
            addmarks(r, w, item, start, end, anchor if anchor is not None else parent)
        else:
            p = r.get_destination_page_number(item) + 1
            anchor = (w.add_outline_item(item.title, 1 + p - start, parent=parent)
                      if start <= p <= end else None)


def replace_link(act, target, w, lo, hi):
    act.clear()
    if lo <= target <= hi:
        act[NAME('/S')] = NAME('/GoTo')
        page = w.pages[1 + target - lo]
        act[NAME('/D')] = ArrayObject([page.indirect_reference, NAME('/Fit')])
    else:
        act[NAME('/S')] = NAME('/URI')
        act[NAME('/URI')] = TextStringObject(f"{URL}#page={target}")


def split(main, covers, output):
    output.mkdir(parents=True, exist_ok=True)
    master, front = PdfReader(main), PdfReader(covers)
    assert len(front.pages) == len(PARTS)
    assert [n for s in PARTS for n in range(s['a'], s['b']+1)] == list(range(1, len(master.pages)+1))
    by_name = {s: 1 + master.get_destination_page_number(dest)
               for s, dest in master.named_destinations.items()}
    for index, info in enumerate(PARTS):
        w = PdfWriter()
        a, b = info['a'], info['b']
        w.add_page(front.pages[index])
        for number in range(a, b+1):
            w.add_page(master.pages[number-1])
        for j, page in enumerate(w.pages):
            for act in actions(page):
                if act.get('/S') == '/GoTo':
                    target = by_name[act['/D']]
                    replace_link(act, target, w, a, b)
                elif j == 0 and act.get('/URI','').startswith(URL+'#page='):
                    target = int(act['/URI'].rsplit('=', 1)[1])
                    assert a <= target <= b
                    replace_link(act, target, w, a, b)
        w.set_page_label(0, 0, prefix="Guide")
        w.set_page_label(1, len(w.pages)-1, style="/D", start=a)
        w.add_outline_item(info['title'], 0)
        addmarks(master, w, master.outline, a, b)
        w.add_metadata({'/Title':info['title'] + ' | Relational Foundations 0.30',
                        '/Author':master.metadata.author,
                        '/Subject':f"Draft 0.30, pp. {a}-{b}. Reading {index+1} of {len(PARTS)}."})
        name = output / (info['slug'] + '.pdf')
        w.write(name)
        r = PdfReader(name)
        assert r.page_labels == ['Guide'] + [str(i) for i in range(a,b+1)]
        assert len(r.pages) == b-a+2
        print(name.name, a, b, len(r.pages), "pages including reading guide")
    w = PdfWriter()
    page = w.add_page(master.pages[0])
    for act in actions(page):
        if act.get('/S') == '/GoTo':
            replace_link(act, by_name[act['/D']], w, 1, 0)
    w.add_metadata({'/Title':master.metadata.title + ' | Abstract', '/Author':master.metadata.author})
    w.write(output / 'Cover_v0.30.pdf')


if __name__ == '__main__':
    split(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
