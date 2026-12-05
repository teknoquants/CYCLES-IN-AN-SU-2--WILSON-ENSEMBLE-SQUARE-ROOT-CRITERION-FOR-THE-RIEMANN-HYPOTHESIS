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

"""Rebuild the strip interval certificate and independent window and graph checks."""
import argparse
import csv
import hashlib
import io
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

import verify_tracking

ROOT = Path(__file__).resolve().parents[1]
RECORDS = ROOT / "records"
STRIP_LIMIT = 4096
SCALE = 10**12
VAR_SCALE = 10**18
LOG_TERMS = 20
OLD_CSV_SHA256 = "276f0ebe0ad62bdd8b98fbacae373434b1eff6799406cbcb3cb6faaa67f73648"
OLD_ANGULAR_TICKS_SHA256 = "a64f69f68cf1fb62489e236575561f93a96c7010fe4fb057df196dbbe797b0bd"
COLUMNS = ("n", "psi_lo", "psi_hi", "cycles_lo", "cycles_hi", "B_lo", "B_hi",
           "opposed_lo", "opposed_hi", "theta_lo", "theta_hi", "A_upper")


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def floor_num(q):
    return q.numerator // q.denominator


def ceil_num(q):
    return -floor_num(-q)


def decimal_bounds(lo, hi, scale=SCALE, digits=10):
    def format_int(v):
        whole, frac = divmod(abs(v), 10**digits)
        return ("-" if v < 0 else "") + f"{whole}.{frac:0{digits}d}"
    return [format_int(floor_num(Q(lo*10**digits, scale))),
            format_int(ceil_num(Q(hi*10**digits, scale)))]


def sieve(limit):
    is_prime = bytearray(b"\1") * (limit + 1)
    is_prime[:2] = bytes(2)
    for p in range(2, math.isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p, flag in enumerate(is_prime) if flag]


@cache
def log_reduced(y):
    v = (y-1)/(y+1)
    power, lower = v, Q(0)
    for j in range(LOG_TERMS):
        lower += 2*power/(2*j+1)
        power *= v*v
    tail = 2*power/((2*LOG_TERMS+1)*(1-v*v))
    return lower, lower+tail


@cache
def log_ticks(p):
    j = p.bit_length()-1
    lo, hi = log_reduced(Q(2))
    left, right = log_reduced(Q(p, 2**j))
    return floor_num(SCALE*(j*lo+left)), ceil_num(SCALE*(j*hi+right))


def times_interval(coef, lr):
    a, b = (coef*t for t in lr)
    return floor_num(min(a,b)), ceil_num(max(a,b))


def plus(lr, ab):
    return lr[0]+ab[0], lr[1]+ab[1]


def prime_powers(p, upper):
    real = Q(p*p-1, p*p+1)
    prior, current = Q(1), real
    k, pk = 1, p
    while pk <= upper:
        yield pk, k, current
        prior, current = current, 2*real*current-prior
        k += 1
        pk *= p


def ratio_of_ticks_to_root(upper, n, digits=9):
    """Outward display of upper/(SCALE*sqrt(n)) by integer square roots."""
    numerator = upper * 10**digits
    denom2 = SCALE*SCALE*n
    lower = math.isqrt(numerator*numerator//denom2)
    higher = lower + (lower*lower*denom2 != numerator*numerator)
    return decimal_bounds(lower, higher, 10**digits, digits)


def strip_certificate():
    entries = {}
    primes = sieve(STRIP_LIMIT)
    for p in primes:
        for pk,k,w in prime_powers(p, STRIP_LIMIT):
            check(pk not in entries, "Colliding prime powers")
            entries[pk] = (p,k,w)
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(COLUMNS)
    psi = S = D = opposed = theta = (0,0)
    leaders = {"S_minus_x": [], "psi_minus_S": [], "psi_minus_x": []}
    for n in range(2,STRIP_LIMIT+1):
        if n in entries:
            p,k,w = entries[n]
            logp = log_ticks(p)
            psi = plus(psi, logp)
            S = plus(S, times_interval(w,logp))
            D = plus(D, times_interval(1-w,logp))
            opposite_cosine = (0,-1,0,1)[(k-1)%4]
            opposed = plus(opposed, times_interval(1-opposite_cosine,logp))
            if k == 1:
                theta = plus(theta,logp)
        right = min(n+1,STRIP_LIMIT)
        a = max(abs(S[0]-right*SCALE),abs(S[1]-n*SCALE))
        b = D[1]
        c = max(abs(psi[0]-right*SCALE),abs(psi[1]-n*SCALE))
        for val,kmax,key in [(a,11,"S_minus_x"),(b,7,"psi_minus_S"),(c,18,"psi_minus_x")]:
            check((5*val)**2 <= kmax*kmax*n*SCALE**2, f"{key} fails on cell {n}")
            leaders[key].append((Q(val*val,n),n,val))
        check(0 <= D[0] <= D[1] and psi[0]-S[1] <= D[1] and D[0] <= psi[1]-S[0],
              f"Independent deficit on cell {n}")
        check(opposed[0] >= theta[0], f"Opposed control on cell {n}")
        writer.writerow((n,*psi,*S,*D,*opposed,*theta,a))
    out = stream.getvalue()
    digest = hashlib.sha256(out.encode()).hexdigest()
    check(digest == OLD_CSV_SHA256, "Released finite-certificate CSV disagrees")
    worst = {}
    for name,candidates in leaders.items():
        _,n,v = max(candidates)
        worst[name] = {"n":n, "audit_ratio":ratio_of_ticks_to_root(v,n)}
    summary = {"cutoffs":[2,STRIP_LIMIT],"singleton_last_cell":STRIP_LIMIT,
               "cells":STRIP_LIMIT-1,"primes":len(primes),"prime_powers":len(entries),
               "scale":SCALE,"log_terms":LOG_TERMS,"csv_sha256":digest,
               "largest_conservative_ratios":worst,
               "endpoint":{field:decimal_bounds(*val) for field,val in
                  [("psi",psi),("S",S),("D",D),("opposed_deficit",opposed),("theta",theta)]}}
    return out,summary


def window_rows(a,b):
    rows = []
    for p in sieve(b):
        base = lost = Q(0)
        count = 0
        for pk,k,w in prime_powers(p,b):
            if a < pk:
                base += w
                if k%2:
                    lost += 2*w
                count += 1
        if count:
            rows.append((p,count,base,lost))
    return rows


def check_by_enumeration(rows):
    """Compare every coefficient of the centered second moment before inserting logs."""
    n = len(rows)
    deltas = [Q(1,p**4) for p,*_ in rows]
    means = [base-d*lost for d,(_,_,base,lost) in zip(deltas,rows)]
    first = [Q(0)]*n
    covariance = [[Q(0)]*n for _ in rows]
    total = Q(0)
    for signs in itertools.product((0,1),repeat=n):
        probability = math.prod(d if bit else 1-d for bit,d in zip(signs,deltas))
        values = [base-bit*lost for (_,_,base,lost),bit in zip(rows,signs)]
        total += probability
        for i,vi in enumerate(values):
            first[i] += probability*vi
            for j in range(i+1):
                covariance[i][j] += probability*(vi-means[i])*(values[j]-means[j])
    check(total == 1 and first == means,"Enumerated mean differs")
    for i,(_,_,_,lost) in enumerate(rows):
        for j in range(i+1):
            expected = deltas[i]*(1-deltas[i])*lost**2 if i == j else 0
            check(covariance[i][j] == expected,"Enumerated covariance differs")
    return 2**n


def window_profile(a,b,enumerate_law):
    rows = window_rows(a,b)
    S = G = D = V = (0,0)
    for p,count,base,lost in rows:
        delta = Q(1,p**4)
        logp = log_ticks(p)
        S = plus(S,times_interval(base,logp))
        G = plus(G,times_interval(base-delta*lost,logp))
        D = plus(D,times_interval(delta*lost,logp))
        cv = delta*(1-delta)*lost**2
        squared = tuple(Q(v*v*VAR_SCALE,SCALE*SCALE) for v in logp)
        V = plus(V,times_interval(cv,squared))
    check(S[0]-G[1] <= D[1] and D[0] <= S[1]-G[0],"Window estimates disagree")
    check(max(abs(D[0]),abs(D[1])) < SCALE, "Window half-unit endpoint test")
    return {"a":a, "b":b,"prime_rows":len(rows),"prime_powers":sum(n for _,n,_,_ in rows),
            "S_increment":decimal_bounds(*S),"G_increment":decimal_bounds(*G),
            "S_minus_G_increment":decimal_bounds(*D),"variance":decimal_bounds(*V,VAR_SCALE),
            "enumerated_configurations":check_by_enumeration(rows) if enumerate_law else 0}


def add_poly(target, source, multiplier=1, shift=0):
    for k,v in source.items():
        target[k+shift] += multiplier*v


def clean(poly):
    return {k:v for k,v in poly.items() if v}


def poly_product(a,b):
    product = defaultdict(int)
    for i,x in a.items():
        add_poly(product,b,x,i)
    return clean(product)


def graph_polynomials(sign):
    sides=[(0,1),(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]
    edges=sides+[(j,i) for i,j in sides]
    phases={(2,3):(1,-1),(3,2):(1,1),(4,5):(sign,1),(5,4):(sign,-1)}
    choices=[[(b,*phases.get((u,v),(1,0))) for b,(u,v) in enumerate(edges)
              if u==t and v!=s] for s,t in edges]
    traces=[defaultdict(int) for _ in range(len(edges)+1)]
    for origin in range(len(edges)):
        paths={(origin,0):1}
        for k in range(1,len(edges)+1):
            extended=defaultdict(int)
            for (idx,power),weight in paths.items():
                for new,sg,shift in choices[idx]:
                    extended[new,power+shift] += sg*weight
            paths=extended
            for (idx,power),weight in paths.items():
                if idx==origin:
                    traces[k][power] += weight
    det=[{0:1}]
    for k in range(1,len(edges)+1):
        coeff=defaultdict(int)
        for j in range(1,k+1):
            add_poly(coeff,poly_product(det[k-j],traces[j]),-1)
        check(all(v%k==0 for v in coeff.values()),"Newton identities failed")
        det.append(clean({p:v//k for p,v in coeff.items()}))
    if sign == 1:
        expected={0:{0:1},4:{-1:-2,1:-2},6:{-2:-1,2:-1},
                  8:{-2:1,0:2,2:1},10:{-1:2,1:2},12:{0:1},14:{0:-4}}
        evaluated={k:sum(v.values()) for k,v in enumerate(det) if sum(v.values())}
        factored=poly_product({0:1,6:-1},poly_product({0:1,3:-1,4:-2},{0:1,3:1,4:-2}))
        check(factored==evaluated,"Scalar factorization failed")
    else:
        expected={0:{0:1},6:{-2:1,2:1},8:{-2:-1,0:2,2:-1},12:{0:1},14:{0:-4}}
    check({k:v for k,v in enumerate(det) if v}==expected,"Directed-edge determinant failed")
    check(clean(traces[4])==clean({-1:4*(1+sign),1:4*(1+sign)}),"Rooted fourth trace failed")
    return {str(k):{str(j):v for j,v in sorted(vals.items())} for k,vals in expected.items()}


def angular_moment(nodes,s,k):
    density=[]
    waves=[]
    for j in range(1,nodes):
        t=math.pi*j/nodes
        mass=math.sin(t)**2*math.exp(s*(math.cos(t)-1))
        density.append(mass)
        waves.append(math.cos(k*t)*mass)
    return math.fsum(waves)/math.fsum(density)


def diagnostics():
    rows=[]
    for s in (0,1,2,4,8,18,50):
        for k in range(1,9):
            coarse=angular_moment(128,s,k)
            fine=angular_moment(256,s,k)
            check(abs(coarse-fine)<1e-12,"Angular mesh disagreement")
            if s:
                check(-1e-12 <= 1-fine <= 3*k*k/(2*s)+1e-12,"Radial deficit test")
            else:
                check(abs(fine-(-0.5 if k==2 else 0.0))<1e-12,"Balanced moment test")
            rows.append([s,k,int(round(fine*10**10))])
    canonical = json.dumps(rows, separators=(",", ":")).encode()
    check(hashlib.sha256(canonical).hexdigest() == OLD_ANGULAR_TICKS_SHA256,
          "Published ten-decimal angular values differ")
    return rows


def run(write):
    cells,strip=strip_certificate()
    tracking=verify_tracking.run()
    frozen=json.loads((RECORDS/"tracking.json").read_text())
    check(json.loads(json.dumps(tracking)) == frozen,
          "Independent companion run differs from its published record")
    windows=[window_profile(a,b,small) for a,b,small in
             [(1,2,True),(1,4,True),(3,8,True),(8,11,True),(1,11,True),
              (32,64,False),(64,80,True),(256,320,False),(1024,1280,False),(4096,4608,False),
              (16384,17408,False)]]
    z2={k:w for _,k,w in prime_powers(2,8)}
    delta=Q(1,16)
    same=delta*(1-delta)*(2*(z2[1]+z2[3]))**2
    independent=delta*(1-delta)*4*(z2[1]**2+z2[3]**2)
    check(z2=={1:Q(3,5),2:Q(-7,25),3:Q(-117,125)} and same!=independent,
          "Repeated-winding control lost")
    summary={"strip":strip,"ensemble_65536":{"cutoffs":tracking["cutoffs"],
             "primes":tracking["primes"],"prime_powers":tracking["powers"],
             "max_abs_discrepancy":tracking["max"],"maximizers":tracking["maximizers"]},
             "windows":windows,"prime_two_variance_at_eight_coefficients_of_log2_squared":{
                 "fixed_sign_coefficient":str(same),"independent_windings_coefficient":str(independent)},
             "edge_determinants_laurent":{str(e):graph_polynomials(e) for e in (1,-1)},
             "angular_diagnostics_ten_decimal_ticks":diagnostics()}
    outputs={"strip-cells.csv":cells, "strip-windows.json":json.dumps(summary,indent=2)+"\n"}
    for name,body in outputs.items():
        path=RECORDS/name
        if write:
            path.write_bytes(body.encode())
        else:
            check(path.read_bytes()==body.encode(),f"Release replay differs in {name}")
    print(f"PASS: {strip['cells']} strip cells, {tracking['cutoffs']} ensemble cutoffs, "
          f"{len(windows)} windows, two symbolic determinants, 56 angular diagnostics.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="regenerate the records")
    run(parser.parse_args().write)

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
