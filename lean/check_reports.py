"""Check the full output of Lean's axiom queries, plus a real failing proof."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
DRIVER = ROOT / "VerifyAxioms.lean"
EXPECTED = ROOT / "AXIOMS_OUTPUT.txt"
COUNT = 20


def lines(text):
    return [s.strip() for s in text.splitlines() if s.strip()]


def check(actual, expected):
    if lines(actual) != expected:
        raise ValueError("Lean's declaration list or dependencies changed\n" + actual)


def main():
    source = DRIVER.read_text(encoding="utf8")
    targets = re.findall(r"(?m)^#print axioms (\S+)[ \t]*\r?$", source)
    if len(targets) != COUNT or len(set(targets)) != COUNT:
        raise ValueError("Unexpected number of distinct declarations")
    expected = lines(EXPECTED.read_text(encoding="utf8"))
    if len(expected) != COUNT:
        raise ValueError("Incomplete reference transcript")
    for name, row in zip(targets, expected):
        if row not in {
            f"'{name}' does not depend on any axioms",
            f"'{name}' depends on axioms: [propext, Quot.sound]",
            f"'{name}' depends on axioms: [propext]",
            f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
        }:
            raise ValueError("Unexpected reference report " + row)
    for file in (DRIVER, ROOT / "Sarkozy4bRecord.lean", ROOT / "BinaryReturnCrossing.lean"):
        if re.search(r"(?m)^[ \t]*(sorry|admit|axiom|native_decide)\b", file.read_text(encoding="utf8")):
            raise ValueError("Forbidden command in " + file.name)
    bad = [f"'{targets[0]}' depends on axioms: [sorryAx]"]
    for invalid in ([], expected[:-1], expected + expected[:1],
                    expected[::-1], bad + expected[1:], expected + ["error"]):
        try:
            check("\n".join(invalid), expected)
        except ValueError:
            continue
        raise RuntimeError("Invalid audit transcript was accepted")

    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    result = subprocess.run([*lean, DRIVER.name], cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf8")
    print(result.stdout, end="")
    result.check_returncode()
    check(result.stdout, expected)
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        test = Path(tmp) / "Tamper.lean"
        test.write_text("theorem tamper : (1 : Nat) = 2 := by sorry\n", encoding="utf8")
        proc = subprocess.run([*lean, str(test.relative_to(ROOT))], cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        if not proc.returncode or not re.search(
            r"Tamper\.lean:1:\d+: error: .*declaration uses .sorry.", proc.stdout
        ):
            raise RuntimeError("Expected a rejected placeholder proof\n" + proc.stdout)
    print(f"PASS {COUNT} exact reports, six invalid transcripts and a rejected placeholder proof")


if __name__ == "__main__":
    main()
