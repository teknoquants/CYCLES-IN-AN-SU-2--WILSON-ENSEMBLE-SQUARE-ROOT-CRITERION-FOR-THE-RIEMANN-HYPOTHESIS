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
"""Read source coordinates, check preserved proofs, and replay the Lean kernel audit."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(r"^(?:(private|protected|noncomputable) )?(theorem|lemma|def|abbrev|structure|instance|class|namespace|end|section|open|set_option|variable|example|attribute|notation|#\w+)\b(?:\s+([^\s:({\[]+))?")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def check_source_policy():
    """Ignore source comments and strings when detecting proof holes or new axioms."""
    comment_or_string = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"')
    for prefix in ("*.lean", "E2b/*.lean", "Research/*.lean"):
        for path in ROOT.glob(prefix):
            text = path.read_text()
            level, start = 0, 0
            chunks = []
            for token in comment_or_string.finditer(text):
                if not level:
                    chunks.append(text[start:token.start()])
                if token.group() == "/-":
                    level += 1
                elif token.group() == "-/" and level:
                    level -= 1
                start = token.end()
            if level:
                raise ValueError(f"Unclosed source comment in {path.name}")
            chunks.append(text[start:])
            if re.search(r"\b(?:sorry|admit|sorryAx|axiom)\b", " ".join(chunks)):
                raise ValueError(f"Unproved declaration or novel axiom in {path.name}")


def coordinates():
    result = {}
    for directory in ("E2b", "Research"):
        for path in sorted((ROOT / directory).glob("*.lean")):
            if path.stem.endswith("Audit"):
                continue
            lines = path.read_text().splitlines()
            namespace = ""
            for i, line in enumerate(lines):
                m = DECL.match(line)
                if m and m[2] == "namespace":
                    namespace = m[3]
                if not m or m[2] not in ("theorem", "lemma") or m[1] == "private":
                    continue
                name = f"{namespace}.{m[3]}"
                if name in result:
                    raise ValueError(f"Duplicate public declaration {name}")
                end = i + 1
                while end < len(lines) and not (DECL.match(lines[end]) or lines[end].startswith(("/-", "--", "@[", "#"))):
                    end += 1
                while end > i + 1 and not lines[end-1].strip():
                    end -= 1
                # A theorem type can contain local lets. The final, top-level assignment
                # is the last assignment on the first declaration line containing ':= by',
                # or the term assignment on the closing line of the type.
                choices = [k for k in range(i, end) if ":=" in lines[k]]
                if not choices:
                    raise ValueError(f"No proof delimiter for {name}")
                split = next((k for k in choices if re.search(r":=\s*(?:by\b|$|(?!(?:let|fun)\b)[A-Za-z(⟨])", lines[k]) and not lines[k].lstrip().startswith(("let ", "have "))), choices[0])
                left, right = lines[split].rsplit(":=", 1)
                statement = "\n".join(lines[i:split] + [left]).rstrip()
                proof = "\n".join([right.strip()] + lines[split+1:end]).strip()
                unit = "\n".join(lines[i:end])+"\n"
                result[name] = dict(path=path.relative_to(ROOT).as_posix(), start=i+1, proof_start=split+1,
                                    end=end, sha256=digest(unit), statement_sha256=digest(statement),
                                    proof_sha256=digest(proof))
    return dict(sorted(result.items()))


def parse_audit(text):
    rows = {}
    for name, axioms in AUDIT.findall(text):
        if name in rows:
            raise ValueError(f"Duplicate audit line for {name}")
        found = {v.strip() for v in axioms.split(",") if v.strip()}
        if found - AXIOMS:
            raise ValueError(f"Nonstandard axiom for {name}: {found - AXIOMS}")
        rows[name] = sorted(found)
    return rows


def check(lean=False):
    check_source_policy()
    index = coordinates()
    if index != json.loads((ROOT/"records/proof-index.json").read_text()):
        raise ValueError("The published source coordinates or hashes have changed")
    predecessor=json.loads((ROOT/"records/predecessor-proof-index.json").read_text())
    for old in predecessor.values():
        current=index[old['qualified']]
        if old['sha256']!=current['sha256']:
            raise ValueError("Inherited proof differs: "+old['qualified'])
    saved = parse_audit((ROOT/"records/lean-audit.txt").read_text())
    if set(saved) != set(index):
        raise ValueError("The declaration ledger and saved kernel queries differ")
    if lean:
        subprocess.run(["lake","build"],cwd=ROOT,check=True)
        cmd = subprocess.run(["lake","env","lean","Audit.lean"],cwd=ROOT,text=True,capture_output=True,check=True)
        if "sorry" in cmd.stdout + cmd.stderr or parse_audit(cmd.stdout) != saved:
            raise ValueError("Live Lean audit differs from the release transcript")
    print(f"{len(index)} public declaration proofs, including {len(predecessor)} source-identical inherited proofs; axiom audit passed.")
    return index


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean",action="store_true",help="also rebuild and run each kernel query")
    check(cli.parse_args().lean)

# Author licence citation for Uniform Half-Unit Tracking of Prime-Labelled Cycles in an SU(2) Wilson Ensemble and a Square-Root Criterion for the Riemann Hypothesis
# Licence. MIT License. Copyright (c) 2026 Roger Cooperman; A.E. Petrunina V.V. Permission is herebygranted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all copies or sub‐tantial portions of the Software. THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE   SOFTWARE. Previously released W2 materials retain their own attribution.
