# Citation: Roger Cooperman and A.E. Petrunina V.V. (2026). Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis. XISOSIS, Vienna. GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS. DOI https://doi.org/10.5281/zenodo.24872028.
#
# Work: Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
#
# MIT License
#
# Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V.
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.
#
# Previously released W2 materials retain their own attribution.
"""Verify this edition's citations, theorem destinations, historical maps and PDF supplements."""
import io
import json
import re
import zipfile
from collections import Counter, defaultdict
from pathlib import Path

import fitz
from proofs import ROOT


def require(ok, why):
    if not ok:
        raise ValueError(why)


def publication():
    title=(ROOT/"LICENSE").read_text().splitlines()[0].removeprefix("Work: ")
    required=(ROOT/"AUTHORS-LICENCE-CITATION.txt").read_text().split("\n\n",1)[1].strip()
    paths=sorted([*ROOT.glob("*.lean"),*ROOT.glob("E2b/*.lean"),*ROOT.glob("Research/*.lean"),*ROOT.glob("validation/*.py"),*ROOT.glob("paper/*.py")])
    for path in paths:
        s=path.read_text()
        require("Citation: Roger Cooperman and A.E. Petrunina V.V. (2026). "+title+"." in s and
                "THE SOFTWARE IS PROVIDED" in s and required in s and title in s, f"Licence citation missing in {path}")
    for path in [*ROOT.glob("README.md"),*ROOT.glob("*/README.md")]:
        s=path.read_text()
        require(all(t in s for t in (title,"https://doi.org/10.5281/zenodo.24872028","https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS")),f"Incomplete citation in {path}")
    require(title in (ROOT/"CITATION.cff").read_text(),"Title in CITATION.cff")
    index=json.loads((ROOT/"records/proof-index.json").read_text())
    mapping=json.loads((ROOT/"records/result-map.json").read_text())
    manuscript=json.loads((ROOT/"paper/manuscript.json").read_text())
    expected=[]
    refs=defaultdict(list)
    for num,page in manuscript.items():
        for kind,v in page['blocks']:
            if kind=="h" and re.match(r"^(?:Definition|Lemma|Proposition|Theorem|Corollary)\s+\d+\.\d+[a-z]?\b",v,re.I):
                expected.append((int(num),v))
            if kind=="ref":refs[int(num)].append(v)
    require([(r['page'],r['label']) for r in mapping]==expected,"Numbered results do not exactly match the manuscript")
    for result in mapping:
        require(result['formal'],"No formal evidence for "+result['label'])
        for row in result['formal']:
            require(row==dict(name=row['name'],**index[row['name']]),"Stale source reference in "+result['label'])
    historical=json.loads((ROOT/"records/predecessor-results.json").read_text())
    parent=json.loads((ROOT/"records/parent-source-map.json").read_text())
    names={n.rsplit(".",1)[1] for n in index}
    require(len(historical)==33 and all(set(r['lean'])<=names for r in historical),"Predecessor result correspondence")
    require(len({r['label'] for r in parent})==26 and all(r['statement'][0]<=r['proof'][-1] for r in parent),"Historical parent index")
    old_radial=json.loads((ROOT/"records/predecessor-radial-moments.json").read_text())
    radial=json.loads((ROOT/"records/strip-windows.json").read_text())["angular_diagnostics_ten_decimal_ticks"]
    require(radial==[[r["s"],r["k"],round(r["mean"]*10**10)] for r in old_radial],"Published radial moments differ")
    with fitz.open(ROOT/"Wilson-Board-White-Paper.pdf") as doc:
        require(len(doc)==91 and doc.metadata['title']==title,"PDF title or pagination")
        require(len(doc.get_toc())>=75,"Missing document outline")
        require(set(doc.embfile_names())=={'proofs-and-validation.zip','proof-index.json','LICENSE.txt'},"Missing PDF attachments")
        require(doc.embfile_get('proof-index.json')==(ROOT/'records/proof-index.json').read_bytes(),"Embedded statement ledger differs")
        require(doc.embfile_get('LICENSE.txt')==(ROOT/'LICENSE').read_bytes(),"Embedded licence differs")
        with zipfile.ZipFile(io.BytesIO(doc.embfile_get('proofs-and-validation.zip'))) as src:
            require(src.testzip() is None,"Embedded ZIP corruption")
            require({p.relative_to(ROOT).as_posix() for p in paths}<=set(src.namelist()),"Missing complete script in PDF")
            for name in src.namelist():
                require((ROOT/name).read_bytes()==src.read(name),"Embedded source differs from distribution: "+name)
        total_links=0
        for n,page in enumerate(doc,1):
            txt=page.get_text()
            require(txt.count(title)>=2,f"Running title missing on page {n}")
            pix=page.get_pixmap(matrix=fitz.Matrix(.25,.25),alpha=False)
            for x,y in [(1,1),(pix.width-2,1),(1,pix.height-2),(pix.width-2,pix.height-2)]:
                require(max(pix.pixel(x,y))<27,f"Missing black background on page {n}")
            links=page.get_links()
            if n==3:require(len(links)==12,"Contents links")
            if n in refs:
                source_links=[lk for lk in links if lk['kind']==fitz.LINK_GOTO and 59<=lk.get('page',-1)<=87]
                require(len(refs[n])==len(source_links),f"Proof link mismatch on page {n}")
                # Each clickable annotation points to the baseline of its exact source row.
                for name,lk in zip(refs[n],source_links):
                    dest=doc[lk['page']];pos=lk['to'];rect=fitz.Rect(pos.x-1,pos.y-2,pos.x+385,pos.y+20)
                    fragment=dest.get_text(clip=rect)
                    bare=name.rsplit('.',1)[-1]
                    require(bare in fragment,f"Incorrect appendix destination for {name} on page {n}")
                total_links+=len(source_links)
            if n in (1,90):
                require('https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS' in txt.replace('\n','') and 'https://doi.org/10.5281/zenodo.24872028' in txt.replace('\n',''),"Repository identifiers")
        require('Licence. MIT License.' in doc[-1].get_text(),"Missing authors’ licence citation on final page")
    print(f"91 black pages, {len(mapping)} numbered results, {total_links} exact clickable source references, {len(paths)} licensed scripts and three matching PDF attachments.")

if __name__ == "__main__":
    publication()

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
