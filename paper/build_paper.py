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
"""Typeset the board edition from the manuscript, audited sources and finite records."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import math
import re
import tempfile
import zipfile
from collections import defaultdict
from functools import lru_cache
from html import escape
from pathlib import Path

import fitz
import matplotlib
matplotlib.use("Agg")
from matplotlib import font_manager
from matplotlib.mathtext import MathTextParser
from PIL import Image
from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT, TA_CENTER
from reportlab.lib.pagesizes import A4, landscape
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph, Table, TableStyle

ROOT=Path(__file__).resolve().parents[1]
TITLE=(ROOT/"LICENSE").read_text().splitlines()[0].removeprefix("Work: ")
AUTHORS="Roger Cooperman and A.E. Petrunina V.V."
BG="#0D0F12"; FG="#F1EFE9"; BODY="#E0DEDA"; MUTED="#B4BDC9"; BLUE="#91C7FF"; RULE="#33404C"; BOX="#141B23"; GOLD="#DBC296"
W,H=A4
LEFT=49
CW=W-2*LEFT
CHAPTERS=[(1,"XISOSIS institutional research paper"),(6,"1   The open Wilson strip"),(16,"2   From cycles to arithmetic"),(23,"3   The calibrated SU(2) ensemble"),(33,"4   Samples and windows"),(42,"5   The arithmetic criterion"),(53,"6   Independent certificates"),(60,"Appendix   The formal development"),(89,"Sources and licence")]
CONTENTS=[
(2,"Abstract","The half-unit theorem and the scope of the model."),
(4,"Evidence and notation","Independent checks, conditional inputs and cutoff conventions."),
(6,"1. The open Wilson strip","The retained field, fibre integration and information lost in blocking."),
(16,"2. From cycles to arithmetic","Prime labels, transfer identities and the finite strip certificate."),
(23,"3. The calibrated SU(2) ensemble","Four-edge holonomies, one sign per prime and uniform tracking."),
(33,"4. Samples and windows","Variance at a cutoff and Wilson weights in an interval."),
(42,"5. The arithmetic criterion","Two directions of transfer, Mellin continuation and zero exclusion."),
(53,"6. Independent certificates","Finite enclosures, matrix controls and a negative sampling control."),
(60,"Appendix. The formal development","Complete mathematical code, line numbers and per-proof destinations."),
(89,"References and mathematical sources","Classical inputs, formal library and previous releases."),
(90,"References and repository","Recommended citation, author records and rebuild instructions."),
(91,"MIT licence and attribution","Distribution terms and the authors’ citation wording.")]
FONTS={}
for key,family,style,weight in [('Book','DejaVu Serif','normal','normal'),('BookB','DejaVu Serif','normal','bold'),('BookI','DejaVu Serif','italic','normal'),('BookBI','DejaVu Serif','italic','bold'),('Sans','DejaVu Sans','normal','normal'),('SansB','DejaVu Sans','normal','bold'),('Mono','DejaVu Sans Mono','normal','normal'),('MST','STIXGeneral','normal','normal'),('MIt','STIXGeneral','italic','normal')]:
    fp=font_manager.findfont(font_manager.FontProperties(family=family,style=style,weight=weight))
    pdfmetrics.registerFont(TTFont(key,fp));FONTS[key]=fp
pdfmetrics.registerFontFamily("Book",normal="Book",bold="BookB",italic="BookI",boldItalic="BookBI")
pdfmetrics.registerFontFamily("Sans",normal="Sans",bold="SansB",italic="Sans",boldItalic="SansB")
PARSER=MathTextParser("path")
C=colors.HexColor
TAGS={"<b>","</b>","<i>","</i>","<sub>","</sub>","<super>","</super>","<br/>"}
def safe(text):
    return "".join(x if x in TAGS else escape(x,quote=False) for x in re.split(r"(</?(?:b|i|sub|super)>|<br/>)",str(text)))
def font_for(ch,font):
    k=ord(ch)
    for label in [font,"Sans","MST","MIt"]:
        if k in pdfmetrics.getFont(label).face.charWidths:return label
    return font
def rich(text,font):
    parts=[]
    for piece in re.split(r"(</?(?:b|i|sub|super)>|<br/>)",str(text)):
        if piece in TAGS:parts.append(piece);continue
        group="";kind=font
        for ch in piece:
            prefer=font_for(ch,font) if ord(ch)>126 else font
            if prefer!=kind:
                escaped=escape(group,quote=False);parts.append(escaped if kind==font else '<font name="'+kind+'">'+escaped+'</font>')
                group="";kind=prefer
            group+=ch
        escaped=escape(group,quote=False);parts.append(escaped if kind==font else '<font name="'+kind+'">'+escaped+'</font>')
    return "".join(parts)
def par(s,font,fs,leading,col=BODY,align=TA_LEFT):
    return Paragraph(rich(s,font),ParagraphStyle("style",fontName=font,fontSize=fs,leading=leading,textColor=C(col),alignment=align,splitLongWords=True,spaceBefore=0,spaceAfter=0,allowWidows=1,allowOrphans=1))
def line(c,x,y,s,font="Sans",sz=9,col=BODY):
    c.setFont(font,sz);c.setFillColor(C(col));c.drawString(x,y,s)
def center(c,x,y,s,font,sz,col=FG):
    c.setFillColor(C(col));c.setFont(font,sz);c.drawCentredString(x,y,s)
def rule(c,x,y,x2,col=RULE):
    c.setStrokeColor(C(col));c.setLineWidth(.55);c.line(x,y,x2,y)
def plain(p):
    return re.sub(r"<[^>]+>","",p)
def px(c,P,w,x,y):
    _,h=P.wrap(w,10000)
    if c:P.drawOn(c,x,y-h)
    return h
def namefont(path):
    key="Formula"+hashlib.sha1(str(path).encode()).hexdigest()[:12]
    if key not in pdfmetrics.getRegisteredFontNames():pdfmetrics.registerFont(TTFont(key,path))
    return key
@lru_cache(maxsize=512)
def equation(formula):
    return PARSER.parse("$"+formula+"$",72,font_manager.FontProperties(size=17,math_fontfamily="stix"))
def plot_equation(c,formula,x,y,w,s):
    data=equation(formula);factor=min(s,(w-24)/max(1,data.width));h=data.height*factor+12*s
    if c:
        ox=x+(w-data.width*factor)/2;baseline=y-(data.height-data.depth)*factor-6*s
        c.saveState();c.setFillColor(C(FG));c.translate(ox,baseline);c.scale(factor,factor)
        for ft,fs,ch,gx,gy in data.glyphs:
            c.setFont(namefont(ft.fname),fs);c.drawString(gx,gy,chr(ch))
        for rx,ry,rw,rh in data.rects:c.rect(rx,ry,rw,rh,fill=1,stroke=0)
        c.restoreState()
    return h
def framing(c,num,wide=False):
    w,h=landscape(A4) if wide else A4
    c.setPageSize((w,h));c.setFillColor(C(BG));c.rect(0,0,w,h,fill=1,stroke=0)
    tag=next(t for start,t in reversed(CHAPTERS) if start<=num)
    if num>1:
        line(c,LEFT,h-25,TITLE,"Sans",min(6.75,(w-110)/pdfmetrics.stringWidth(TITLE,"Sans",1)),MUTED)
        rule(c,LEFT,h-36,w-LEFT)
        line(c,LEFT,h-56,tag.upper(),"SansB",8.5,BLUE)
        c.bookmarkPage("p"+str(num))
    else:
        c.bookmarkPage("p1")
    rule(c,LEFT,40,w-LEFT)
    line(c,LEFT,26,TITLE,"Sans",min(5.6,(w-125)/pdfmetrics.stringWidth(TITLE,"Sans",1)),MUTED)
    line(c,w-LEFT-14,24,f"{num:02d}","SansB",8,BLUE)
    return w,h

def cover(c):
    w,h=framing(c,1)
    line(c,LEFT,h-25,TITLE,"Sans",min(6.55,CW/pdfmetrics.stringWidth(TITLE,"Sans",1)),MUTED)
    mast="X I S O S I S    ·    I N S T I T U T I O N A L   R E S E A R C H   P A P E R"
    center(c,w/2,h-106,mast,"Book",8.6,BLUE)
    lines=["UNIFORM HALF-UNIT TRACKING","OF PRIME-LABELLED CYCLES","IN AN SU(2) WILSON ENSEMBLE","AND A SQUARE-ROOT CRITERION","FOR THE RIEMANN HYPOTHESIS"]
    for i,v in enumerate(lines):
        fs=min(23.6,(CW+8)/pdfmetrics.stringWidth(v,"BookB",1))
        center(c,w/2,h-176-30*i,v,"BookB",fs)
    blurb=("Main result. At every real cutoff, the mean Wilson tally in a calibrated SU(2) ensemble tracks its prime-labelled tally to within half a unit. For every positive exponent allowance, the same mean tally stays within square-root scale of the cutoff if and only if the ordinary Riemann hypothesis holds.")
    pp=par(blurb,"BookI",12.6,19,FG,TA_CENTER);px(c,pp,CW-48,LEFT+24,h-347)
    for j,(au,oid) in enumerate([("Roger Cooperman","0009-0009-5011-2135"),("A.E. Petrunina V.V.","0009-0002-4595-736X")]):
        y=h-502-56*j
        center(c,w/2,y,au,"BookB",14)
        url="https://orcid.org/"+oid;tw=pdfmetrics.stringWidth(url,"BookB",10.6)
        center(c,w/2,y-20,url,"BookB",10.6,BLUE);rule(c,(w-tw)/2,y-22,(w+tw)/2,BLUE)
        c.linkURL(url,((w-tw)/2,y-24,(w+tw)/2,y-10),relative=0,thickness=0)
    center(c,w/2,149,"Vienna · 5 December 2026","Book",12)
    for yy,label,link in ((99,"GitHub https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS","https://github.com/teknoquants/CYCLES-IN-AN-SU-2--WILSON-ENSEMBLE-SQUARE-ROOT-CRITERION-FOR-THE-RIEMANN-HYPOTHESIS"),(78,"DOI https://doi.org/10.5281/zenodo.24872028","https://doi.org/10.5281/zenodo.24872028")):
        fz=min(9.4,(w-2*LEFT)/pdfmetrics.stringWidth(label,"Book",1));tw=pdfmetrics.stringWidth(label,"Book",fz)
        center(c,w/2,yy,label,"Book",fz,BLUE);c.linkURL(link,((w-tw)/2,yy-3,(w+tw)/2,yy+fz),relative=0,thickness=0)
    c.showPage()

def script_badge(c,name,row,target,x,y,w,s):
    main=name; detail=f"{row['path']}  ·  statement L{row['start']}  ·  proof L{row['proof_start']}–{row['end']}  ·  p. {target}"
    fs=min(8.9*s,(w-16)/pdfmetrics.stringWidth(main,"Mono",1));dy=24*s
    if c:
        line(c,x+8,y-7*s,main,"Mono",fs,BLUE);line(c,x+8,y-18*s,detail,"Sans",7.65*s,MUTED)
        c.setStrokeColor(C(BLUE));c.setLineWidth(1.3);c.line(x+1,y-1,x+1,y-17*s)
        c.linkRect("",name,(x,y-dy,x+w,y+1),relative=0,thickness=0)
    return dy
def doblock(c,kind,val,x,y,w,s,index,landing):
    if kind in ("p","h","lead"):
        font,fs,lead,col={"p":("Book",11.2,16.3,BODY),"h":("SansB",11.15,14.4,BLUE),"lead":("BookI",13,18.7,FG)}[kind]
        return px(c,par(val,font,fs*s,lead*s,col),w,x,y)+(6 if kind!="h" else 4)*s
    if kind=="math":
        return plot_equation(c,val,x,y,w,s)+5*s
    if kind=="ref":
        return script_badge(c,val,index[val],landing[val],x,y,w,s)
    if kind=="code":
        lines=val.splitlines();height=(len(lines)*13+12)*s
        if c:
            c.setFillColor(C(BOX));c.roundRect(x,y-height+3,w,height-3,4,fill=1,stroke=0)
            for i,v in enumerate(lines):line(c,x+9,y-(13+i*13)*s,v,"Mono",9.4*s,FG)
        return height+5*s
    if kind=="url":
        label,url=val
        fz=min(9*s,w/pdfmetrics.stringWidth(label,"Sans",1));obj=par(label,"Sans",fz,12*s,BLUE);hh=px(c,obj,w,x,y)
        if c:c.linkURL(url,(x,y-hh,x+w,y),relative=0,thickness=0)
        return hh+4*s
    if kind=="table":
        head=val['headers'];rows=val['rows'];k=len(head)
        widths=val.get('widths') or ({2:[.28,.72],3:[.29,.48,.23],4:[.25,.34,.21,.20]}.get(k,[1/k]*k))
        if len(widths)!=k:widths=[1/k]*k
        if abs(sum(widths)-1)>.02:widths=[v/sum(widths) for v in widths]
        data=[]
        for i,row in enumerate([head,*rows]):
            data.append([par(str(v),"SansB" if not i else "Sans",8.65*s,12.15*s,BLUE if not i else BODY) for v in row])
        tb=Table(data,colWidths=[w*z for z in widths]);pol=[('VALIGN',(0,0),(-1,-1),'TOP'),('BACKGROUND',(0,0),(-1,0),C(BOX)),('LINEBELOW',(0,0),(-1,-1),.37,C(RULE))]
        for k2 in ('TOP','BOTTOM','LEFT','RIGHT'):pol.append((k2+'PADDING',(0,0),(-1,-1),4.25*s))
        tb.setStyle(TableStyle(pol));_,th=tb.wrap(w,10000)
        if c:tb.drawOn(c,x,y-th)
        return th+9*s
    if kind=="figure":
        path=ROOT/val['path'];im=Image.open(path)
        fw=min(w,375*s);fh=min(143*s,fw*im.height/im.width);fw=fh*im.width/im.height
        if c:c.drawImage(str(path),x+(w-fw)/2,y-fh,width=fw,height=fh,mask='auto')
        return fh+5*s+px(c,par(val['caption'],"Sans",8.2*s,11.8*s,MUTED),w,x,y-fh-4*s)+7*s
    if kind=="toc":
        yy=y
        for num,label,note in CONTENTS:
            if c:
                line(c,x,yy-12,label,"SansB",11.3*s,FG);line(c,x+w-24,yy-12,str(num).rjust(2),"Mono",10.7*s,BLUE)
                line(c,x,yy-27*s,note,"Sans",8.4*s,MUTED);rule(c,x,yy-34*s,x+w);c.linkRect("","p"+str(num),(x,yy-34*s,x+w,yy),relative=0,thickness=0)
            yy-=42*s
        return y-yy
    raise ValueError("Unknown block "+kind)

def narrative(c,n,page,index,landing):
    framing(c,n)
    title_top=H-73
    obj=par(page['title'],"BookB",23,28,FG)
    head=px(c,obj,CW,LEFT,title_top)
    top=title_top-head-12
    blocks=[("lead",page['lead']),*page["blocks"]]
    def fill(canv,s):
        yy=top
        for kind,val in blocks:yy-=doblock(canv,kind,val,LEFT,yy,CW,s,index,landing)
        return yy
    hi=1.13 if n not in (3,91) else 1.01
    lo=.74
    if fill(None,lo)<48:raise ValueError(f"Page {n} too long at minimum scale")
    for _ in range(13):
        mid=(lo+hi)/2
        if fill(None,mid)<51:hi=mid
        else:lo=mid
    bottom=fill(c,lo)
    c.showPage()
    return {'page':n,'bottom':round(bottom,2),'scale':round(lo,3)}

def excerpt_rows(index,limit=85):
    # Every nonblank executable source line is printed, including private helpers.
    # Licences, documentation-only comments and duplicate axiom queries are embedded.
    by_file=defaultdict(dict)
    for n,v in index.items():by_file[v['path']][v['start']]=n
    sources=['E2b/'+s+'.lean' for s in ('Transport','Coordinates','Haar','Fibre','Strip','Ensembles','Controls','Decoder','Estimates','Transfer','Arithmetic','Parent')]
    sources+=['Research/'+s+'.lean' for s in ('Strip','Tracking','Square','Windows','Fluctuations','Analytic')]
    if set(sources)!=set(by_file):raise ValueError("The printed appendix must cover all proof-bearing modules")
    out=[]
    for file in sources:
        out.append(dict(file=file,text=file,no=0,tag='file',anchor=''))
        comment=0
        for no,original in enumerate((ROOT/file).read_text().splitlines(),1):
            ch=original.strip()
            if not ch:continue
            if comment:
                comment+=original.count('/-')-original.count('-/')
                if comment<0:comment=0
                continue
            if ch.startswith('/-'):
                comment=max(0,original.count('/-')-original.count('-/'));continue
            if ch.startswith(('--','#print axioms')):continue
            # The left gutter preserves physical file line numbers even after display wrapping.
            text=original.expandtabs(2);anchor=by_file[file].get(no,"")
            part=0
            while text:
                if len(text)>limit:
                    take=text.rfind(' ',int(limit*.65),limit+1)
                    if take<0:take=limit
                else:take=len(text)
                fragment,text=text[:take],text[take:].lstrip() if take<len(text) else ""
                out.append(dict(file=file,text=fragment,no=no if not part else 0,tag='code',anchor=anchor if not part else ''))
                if text:text='    '+text
                part+=1
    return out

def appendix_plan(index):
    rows=excerpt_rows(index)
    # Balance all 58 columns. No source line or declaration is omitted at a page boundary.
    columns=[]
    while len(columns)<58:
        left=58-len(columns);count=math.ceil(len(rows)/left)
        if count<len(rows) and rows[count-1]['tag']=='file':count-=1
        columns.append(rows[:count]);rows=rows[count:]
    landing={v['anchor']:60+i//2 for i,rows in enumerate(columns) for v in rows if v['anchor']}
    if set(landing)!=set(index):raise ValueError("Missing proof anchors in the typeset source")
    return columns,landing

def appendix(c,p,columns):
    w,h=framing(c,p,True)
    cols=columns[2*(p-60):2*(p-60)+2]
    names=list(dict.fromkeys(r['file'] for rows in cols for r in rows))
    line(c,LEFT,h-76,"Formal source · "+", ".join(names),"BookB",12.8,FG)
    line(c,LEFT,h-91,"Line numbers match the companion files. Blue entries are declaration starts. Long lines continue in the same column.","Sans",7.7,MUTED)
    gap=19;wid=(w-2*LEFT-gap)/2
    stride=min(11.4,(h-151)/max(len(x) for x in cols))
    size=min(7.3,(wid-25)/(86*pdfmetrics.stringWidth("M","Mono",1)),stride*.86)
    for j,rows in enumerate(cols):
        xx=LEFT+j*(wid+gap);yy=h-106
        rule(c,xx,yy+4,xx+wid)
        for row in rows:
            yy-=stride
            if row['tag']=='file':
                line(c,xx,yy,row['text'],"SansB",min(8.4,stride*.90),GOLD);continue
            if row['anchor']:c.bookmarkHorizontalAbsolute(row['anchor'],yy+stride,left=xx)
            if row['no']:line(c,xx,yy,str(row['no']).rjust(3),"Mono",size*.82,MUTED)
            col=BLUE if row['anchor'] else BODY
            dx=xx+23;step=pdfmetrics.stringWidth("M","Mono",size)
            # Draw long runs together, preserving monospace positions for uncommon symbols.
            chars=row["text"];i=0
            while i<len(chars):
                f=font_for(chars[i],"Mono");end=i+1
                while end<len(chars) and font_for(chars[end],"Mono")==f:end+=1
                line(c,dx+i*step,yy,chars[i:end],f,size,col);i=end
        if yy<41:raise ValueError(f"Overflow on source page {p}")
    c.showPage()
    return {'page':p,'font':round(size,2),'rows':sum(map(len,cols))}

def public_sources():
    paths=set()
    for pattern in ('*.lean','E2b/*.lean','Research/*.lean','validation/*.py','paper/*.py','paper/*.json','records/*.json','records/*.csv','records/*.txt','*.toml','lake-manifest.json','lean-toolchain','LICENSE','AUTHORS-*.txt','README.md','Research/*.md','validation/*.md','paper/*.md','CITATION.cff','requirements.txt','figures/*.png'):
        paths.update(ROOT.glob(pattern))
    return sorted(paths)

def supplements():
    mem=io.BytesIO()
    with zipfile.ZipFile(mem,'w',compression=zipfile.ZIP_DEFLATED) as z:
        for path in public_sources():
            name=path.relative_to(ROOT).as_posix()
            info=zipfile.ZipInfo(name,(2026,12,5,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,path.read_bytes())
    return mem.getvalue()

def main(dest):
    pages=json.loads((ROOT/'paper/manuscript.json').read_text());index=json.loads((ROOT/'records/proof-index.json').read_text())
    columns,landing=appendix_plan(index)
    toc=[[1,'Cover',1],[1,'Abstract',2],[1,'Contents',3],[1,'Evidence and notation',4]]
    for start,name in CHAPTERS[1:]:
        toc.append([1,name,start])
        if start<60:
            stop=next(s for s,_ in CHAPTERS if s>start)
            for n in range(start,stop):toc.append([2,pages[str(n)]['title'],n])
        if start==60:
            for path in dict.fromkeys(r['file'] for col in columns for r in col):
                ns=[landing[k] for k,v in index.items() if v['path']==path];toc.append([2,path,min(ns)])
        if start==89:toc.extend([[2,'Recommended citation and repository',90],[2,'MIT licence and attribution',91]])
    report=[]
    with tempfile.TemporaryDirectory() as t:
        stage=Path(t)/'body.pdf';c=Canvas(str(stage),pagesize=A4,pageCompression=1,invariant=1)
        c.setTitle(TITLE);c.setAuthor(AUTHORS);c.setSubject("XISOSIS institutional research paper, Vienna, 5 December 2026")
        cover(c)
        for n in range(2,92):
            if 60<=n<=88:report.append(appendix(c,n,columns))
            else:report.append(narrative(c,n,pages[str(n)],index,landing))
        c.save()
        with fitz.open(stage) as doc:
            doc.set_toc(toc)
            for name,contents,descr in [('proofs-and-validation.zip',supplements(),'Complete Lean, Python, manuscript, licence, inputs and numerical records'),('proof-index.json',(ROOT/'records/proof-index.json').read_bytes(),'Exact declaration, proof start, line range and SHA-256'),('LICENSE.txt',(ROOT/'LICENSE').read_bytes(),'Distribution licence and full citation title')]:
                doc.embfile_add(name,contents,filename=name,ufilename=name,desc=descr)
            doc.save(str(dest),garbage=4,deflate=True,no_new_id=True)
    print(f"Created {dest.name}: 91 pages, {len(index)} named proofs, {len(toc)} outline entries, 3 attachments.")
    print(f"Body text scale {min(r['scale'] for r in report if 'scale' in r):.3f} to {max(r['scale'] for r in report if 'scale' in r):.3f}.")
    return report

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path,default=ROOT/'Wilson-Board-White-Paper.pdf')
    main(ap.parse_args().output.resolve())

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
