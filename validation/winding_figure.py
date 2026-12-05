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

"""Recreate the exact winding cancellation diagram for the prime two."""
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator

ROOT = Path(__file__).resolve().parents[1]
DESTINATION = ROOT / "figures" / "winding-two.png"


def winding_table(p=2, max_winding=20):
    """Verify the normalized p-row against the imaginary-part endpoint as rationals."""
    a = Fraction(p*p-1, p*p+1)
    b = Fraction(2*p, p*p+1)
    real = Fraction(1)
    imag = Fraction(0)
    odd_sum = Fraction(0)
    endpoint = Fraction(0)
    values = [endpoint]
    for k in range(1, max_winding+1):
        real, imag = a*real-b*imag, b*real+a*imag
        if k % 2:
            odd_sum += real
            endpoint = b*real+a*imag
        assert 2*b*odd_sum == endpoint
        assert abs(endpoint) <= 1
        values.append(endpoint)
    return values


def main():
    values = winding_table()
    axis_color = "#b9c7d4"
    accent = "#ace0ef"
    fig, ax = plt.subplots(figsize=(8.25, 2.45), layout="constrained")
    fig.patch.set_alpha(0)
    ax.set_facecolor("#10161d")
    ax.axhspan(-1, 1, color="#152430")
    for bound in (-1, 1):
        ax.axhline(bound, color="#82a1b3", linewidth=0.8, linestyle="--")
    ax.axhline(0, color="#617583", linewidth=0.65)
    x = list(range(len(values)))
    y = [float(v) for v in values]
    for start in range(1, len(x)-1, 2):
        ax.plot(x[start:start+2], y[start:start+2], color=accent,
                linewidth=1.8, zorder=2)
    ax.scatter(x, y, s=20, color=accent, zorder=3)
    ax.xaxis.set_major_locator(MultipleLocator(2))
    ax.set_yticks([-1, 0, 1])
    ax.set_ylim(-1.16, 1.16)
    ax.set_xlim(-0.3, len(x)-0.7)
    ax.tick_params(colors=axis_color, labelsize=9)
    ax.spines[["top","right"]].set_visible(False)
    for side in ("bottom","left"):
        ax.spines[side].set_color("#697d8b")
    ax.set_xlabel("Largest included winding K", color=axis_color)
    ax.set_ylabel("Normalized row", color=axis_color)
    DESTINATION.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(DESTINATION, dpi=180, transparent=True,
                metadata={"Title":"Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis"})
    plt.close(fig)
    print(f"Verified {len(values)} winding endpoints and wrote {DESTINATION.name}.")


if __name__ == "__main__":
    main()

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
