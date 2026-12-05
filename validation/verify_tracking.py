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

"""Independently enclose the arithmetic and Wilson tallies on [1, 65536]."""
from fractions import Fraction as Q
from math import isqrt
from functools import cache
import json

LIMIT = 65536
UNIT = 2**72
DIGITS = 12
SAMPLES = {2, 4, 7, 8, 16, 100, 1000, 10000, LIMIT}


def floor(q):
    return q.numerator // q.denominator


def ceil(q):
    return -floor(-q)


def decimal_bounds(lo, hi, digits=DIGITS):
    def show(k):
        sign = "-" if k < 0 else ""
        a, b = divmod(abs(k), 10**digits)
        return f"{sign}{a}.{b:0{digits}d}"
    return [show(floor(Q(lo, UNIT)*10**digits)), show(ceil(Q(hi, UNIT)*10**digits))]


def primes_through(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p:n+1:p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if flags[p]]


@cache
def log_reduced(y):
    t = (y-1)/(y+1)
    power = t
    total = Q(0)
    for j in range(24):
        total += 2*power/(2*j+1)
        power *= t*t
    return total, total + 2*power/(49*(1-t*t))


def log_interval(p):
    k = p.bit_length()-1
    a, b = log_reduced(Q(2))
    c, d = log_reduced(Q(p, 2**k))
    return floor((k*a+c)*UNIT), ceil((k*b+d)*UNIT)


def mul(a, b):
    w, x, y, z = a
    v, i, j, k = b
    return (w*v-x*i-y*j-z*k, w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i, w*k+x*j-y*i+z*v)


def conj(q):
    return q[0], -q[1], -q[2], -q[3]


IDENTITY = (1, 0, 0, 0)
GAUGES = [(Q(3,5),0,Q(4,5),0), (Q(5,13),Q(12,13),0,0),
          (Q(7,25),0,0,Q(24,25)), (Q(8,17),Q(15,17),0,0)]


def path_holonomy(link):
    product = IDENTITY
    for k, edge in enumerate([IDENTITY, IDENTITY, IDENTITY, link]):
        moved = mul(mul(GAUGES[k], edge), conj(GAUGES[(k+1)%4]))
        product = mul(product, moved)
    return product


def weighted(coef, log_bounds):
    a, b = (coef*t for t in log_bounds)
    return floor(min(a,b)), ceil(max(a,b))


def run():
    primes = primes_through(LIMIT)
    events = {}
    for p in primes:
        a, b = Q(p*p-1,p*p+1), Q(2*p,p*p+1)
        d = Q(1,p**4)
        hpos, hneg = path_holonomy((a,b,0,0)), path_holonomy((-a,-b,0,0))
        pos = neg = IDENTITY
        prev, current = Q(1), a
        imag, real = Q(0), Q(1)
        K, power = 0, p
        row, endpoint = Q(0), Q(0)
        log = log_interval(p)
        while power <= LIMIT:
            K += 1
            pos, neg = mul(pos,hpos), mul(neg,hneg)
            mix = (1-d)*pos[0]+d*neg[0]
            real, imag = a*real-b*imag, b*real+a*imag
            row += current-mix
            if K%2:
                endpoint = d*(b*real+a*imag)/b
            assert row == endpoint
            assert abs(row)*log[1]*2*p*p <= UNIT
            assert current == pos[0]
            assert power not in events
            events[power] = weighted(current,log), weighted(mix,log), weighted(current-mix,log)
            prev, current = current, 2*a*current-prev
            power *= p
    s0 = s1 = g0 = g1 = d0 = d1 = 0
    samples, peaks = {}, []
    for n in range(1,LIMIT+1):
        if n in events:
            (a,b),(c,d),(e,f) = events[n]
            s0 += a; s1 += b; g0 += c; g1 += d; d0 += e; d1 += f
        assert s0-g1 <= d1 and d0 <= s1-g0
        assert 2*n*max(abs(d0),abs(d1)) <= (n-1)*UNIT
        amin = 0 if d0 <= 0 <= d1 else min(abs(d0),abs(d1))
        amax = max(abs(d0),abs(d1))
        peaks.append((amin,amax))
        if n in SAMPLES:
            samples[n] = {"S":decimal_bounds(s0,s1,10),"G":decimal_bounds(g0,g1,10),
                          "difference":decimal_bounds(d0,d1)}
    lo, hi = max(t[0] for t in peaks), max(t[1] for t in peaks)
    winner = [i+1 for i,(_,v) in enumerate(peaks) if v >= lo]
    assert winner == [7]
    return {"cutoffs":LIMIT, "primes":len(primes), "powers":len(events),
            "max":decimal_bounds(lo,hi), "maximizers":winner,"sample":samples}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
