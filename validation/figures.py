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
"""Regenerate the open-strip coordinate diagram and finite strip budget figure."""
import csv
import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT=Path(__file__).resolve().parents[1]
BLUE="#91C7FF"
GOLD="#E9C385"
FG="#E4E9EE"
MUTED="#ADBBC8"


def strip():
    fig,ax=plt.subplots(figsize=(7.6,2.0))
    ax.set_xlim(-.5,4.5);ax.set_ylim(-.43,1.54);ax.set_aspect("equal")
    for j in range(5):
        ax.plot([j,j],[0,1],color=BLUE,lw=2,zorder=1)
        for y,label in ((0,"b"),(1,"t")):
            ax.plot(j,y,"o",mec="#11181E",mew=1.3,mfc=FG,ms=7,zorder=3)
            ax.text(j,y+(.17 if y else -.23),"$"+f"{label}_{j}$",ha="center",va="center",color=FG,fontsize=12)
        if j<4:
            ax.plot([j,j+1],[0,0],color=BLUE,lw=2)
            ax.plot([j,j+1],[1,1],color=GOLD,lw=2)
            ax.text(j+.5,.48,f"$H_{j+1}$",color=MUTED,ha="center")
    handles=[Line2D([],[],color=BLUE,lw=2,label="tree edges"),Line2D([],[],color=GOLD,lw=2,label="independent links")]
    ax.legend(handles=handles,loc="center left",bbox_to_anchor=(1.04,.53),labelcolor=FG,frameon=False,fontsize=10)
    ax.axis("off");fig.subplots_adjust(left=.045,right=.74,bottom=.14,top=.94)
    fig.savefig(ROOT/"figures/strip-tree.png",dpi=210,transparent=True,bbox_inches="tight",pad_inches=.08);plt.close(fig)


def budgets():
    with (ROOT/"records/strip-cells.csv").open() as fp:rows=list(csv.DictReader(fp))
    Q=10**12
    x=[int(r["n"]) for r in rows]
    a=[int(r["A_upper"])/(Q*math.sqrt(n)) for r,n in zip(rows,x)]
    b=[int(r["B_hi"])/(Q*math.sqrt(n)) for r,n in zip(rows,x)]
    assert x[a.index(max(a))]==10 and x[b.index(max(b))]==32
    fig,ax=plt.subplots(figsize=(7.8,2.75))
    ax.plot(x,a,color=BLUE,lw=.55,label="centering ratio")
    ax.plot(x,b,color=GOLD,lw=1.2,label="matching ratio")
    for y,col,label in [(2.2,BLUE,"11/5"),(1.4,GOLD,"7/5")]:
        ax.axhline(y,color=col,alpha=.65,ls="--",lw=.8);ax.text(4310,y,label,color=col,fontsize=8,va="center")
    ax.set_xscale("log",base=2);ax.set_xlim(2,5200);ax.set_ylim(0,2.5)
    ticks=[2,8,32,128,512,2048];ax.set_xticks(ticks,labels=[str(k) for k in ticks])
    ax.set_xlabel("Cell start n (logarithmic axis)",color=FG,fontsize=9);ax.set_ylabel("Upper bound / √n",color=FG,fontsize=9)
    ax.tick_params(colors=MUTED,labelsize=8);ax.grid(axis="y",color="#384756",lw=.45)
    ax.spines[['top','right']].set_visible(False)
    for k in ('left','bottom'):ax.spines[k].set_color(MUTED)
    ax.legend(frameon=False,labelcolor=FG,loc="upper right",fontsize=8,ncol=2,bbox_to_anchor=(1.0,1.22))
    fig.subplots_adjust(left=.11,right=.97,bottom=.25,top=.83)
    fig.savefig(ROOT/"figures/strip-budgets.png",dpi=210,transparent=True);plt.close(fig)


if __name__=="__main__":
    strip()
    budgets()

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
