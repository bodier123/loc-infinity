"""Check the compiled rows against the rational scripts, including unused fields.

Run after lake build. This is a cross-check of the two data encodings.
No output of this program is trusted by a Lean theorem.
"""
import ast
import hashlib
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions to run the schedule check.")

ROOT = Path(__file__).resolve().parents[1]
EXPORT = """import Werner.Arithmetic
import Merge.Schedule725

def main : IO Unit := do
  for i in [1:232] do
    let r := Werner.row i
    IO.println s!"A {i} {r.ell} {r.u} {r.v} {r.c} {r.scale} {Werner.copies i}"
  for i in [0:725] do
    let r := WernerAudit725.row i
    IO.println s!"B {i} {r.delta} {r.rate} {r.cap} {r.fee}"
"""


def literal(path, name):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    values = [n.value for n in tree.body if isinstance(n, ast.Assign)
              and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    assert len(values) == 1, (path, name)
    return ast.literal_eval(values[0])


def compiled():
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory, "ScheduleRows.lean")
        file.write_text(EXPORT, encoding="utf-8")
        lines = subprocess.check_output(
            ["lake", "env", "lean", "--run", str(file)], text=True, cwd=ROOT
        ).splitlines()
    rows = {}
    for line in lines:
        name, i, *fields = line.split()
        key = (name, int(i))
        assert key not in rows
        rows[key] = tuple(map(int, fields))
    return rows


def check_231(rows):
    script = ROOT / "scripts/schedule.py"
    schedule = literal(script, "schedule")
    caps = literal(script, "caps")
    tau = F(3, 625)
    fee = F(4, 10**11)
    delta = 1-(1-tau)*F(181, 189)
    previous = 0
    value = F(0)
    for end, ell in schedule:
        p = tau+(1-tau)*F(4, 7)*(1-F(1, 7*(ell+1)))**6
        for i in range(previous+1, end+1):
            length, u, v, c, scale, copies = rows.pop(("A", i))
            assert length == ell and scale > 0, i
            assert (F(u, scale), F(v, scale), F(c, scale)) == (p, fee, p-delta+fee), i
            value = (p*value + fee)/(p-delta+fee)
            assert copies == ((i*value.denominator-1)//(3*value.numerator) if i in caps else 0), i
        previous = end
    assert previous == 231 and len(caps) == 13
    print("Compiled 231-step rows match the exact reserve, fee, denominators and all block caps.")


def check_725(rows):
    script = ROOT / "checks/extra/Werner_Correction_Checks/check_repair.py"
    checksum = "d0c3d18b10b0331261e5f91e61db5d30482b064e01a6aef3befcc4525940e4f2"
    assert hashlib.sha256(script.read_bytes()).hexdigest() == checksum
    # Use the original scan parameters and the revised fees of checks/extend_725.py.
    i, error = 0, F(0)
    for index, (delta, rate, cap) in enumerate(literal(script, "schedule")):
        fee = 465 if index == 0 else 510
        assert error <= F(cap, 10**6)
        while error <= F(cap, 10**6):
            assert rows.pop(("B", i)) == (delta, rate, cap, fee), i
            error = (1 + F(rate, 10000))*error + F(fee, 10**13)
            i += 1
    assert i == 725 and F(44898, 100000) < error < F(44899, 100000)
    print("Compiled 725-step rows match all mesh deltas, rates, incoming caps and revised fees.")


if __name__ == "__main__":
    actual = compiled()
    check_231(actual)
    check_725(actual)
    assert not actual
