# Rebuild the twelve thematic readings

Each volume starts with a guide, then retains the original numbered pages from the master PDF. Together they cover pages 1–377 once. The guide links to the local start of each recommended passage. References outside the volume open the corresponding page of the full draft on GitHub in viewers that support PDF page fragments. Page numbers remain the fallback for other viewers.

[sections.json](sections.json) specifies the inclusive cuts. [guides.tex](guides.tex) contains the twelve opening pages. [split.py](split.py) copies the original pages, creates PDF labels and bookmarks, redirects cross-volume references and also exports the main cover. The directory containing the complete draft and the location of the outputs may be changed.

Use the fonts and Tectonic version specified in the main source guide, Python 3.12 and pypdf 6.21.4. This optional publishing step is separate from the scientific checks. Run from this directory after compiling the full article in its parent directory.

```sh
SOURCE_DATE_EPOCH=1798761600 tectonic guides.tex
python3 split.py ../On_the_Relational_Foundations_of_Physical_Reality.pdf guides.pdf output
```

The released cover is placed at the repository root. The other files are in the [reading collection](https://github.com/Okham-org/Operational-Unification-of-Gravity-Electromagnetism-and-Quantum-Dynamics/tree/main/readings/v0.30).
