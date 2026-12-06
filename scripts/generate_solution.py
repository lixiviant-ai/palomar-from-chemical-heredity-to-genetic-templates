"""Write Solution.lean from Challenge.lean.

Solution.lean keeps every definition and every theorem statement of
Challenge.lean character for character and replaces each `sorry` by a
reference to the theorem of the same name proved in the library
`OriginOfLifeMonograph`. Two statements mention types declared in the
statement file itself (`Inventory`, `StockEvent`) or a structurally recursive
definition (`cubeExpected`); their short proofs are given in place.

    python scripts/generate_solution.py
"""
from __future__ import annotations
import re
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
MODULES = ["Thermodynamics", "ConcentrationCapacity", "SpontaneousAndShared",
           "BoundedDensityPhases", "SelectionAndTakeover"]

INLINE = {
    "monomer_conservation": """  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    cases e <;> simp only [stockStep, Inventory.total] <;> ring
""",
    "cube_expected_order": """  induction params generalizing f g with
  | nil => exact scores [] [] .nil
  | @cons a b as bs head _ ih =>
    let F (x : Bool) := cubeExpected as (fun w => f (x :: w))
    let G (x : Bool) := cubeExpected bs (fun w => g (x :: w))
    have couple (x y : Bool) (hxy : x ≤ y) : F x ≤ G y :=
      ih _ _ (fun u v huv => scores _ _ (.cons hxy huv))
    have h00 := sub_nonneg.mpr (couple false false le_rfl)
    have h01 := sub_nonneg.mpr (couple false true (by decide))
    have h11 := sub_nonneg.mpr (couple true true le_rfl)
    change (1 - a) * F false + a * F true ≤ (1 - b) * G false + b * G true
    nlinarith only [mul_nonneg (sub_nonneg.mpr head.2.2) h00,
      mul_nonneg (sub_nonneg.mpr head.2.1) h01, mul_nonneg head.1 h11]
""",
}

OPEN, CLOSE = "([{", ")]}"


def binder_names(signature: str) -> list[str]:
    """Names bound before the top-level colon of a theorem signature."""
    names, depth, start, i = [], 0, None, 0
    while i < len(signature):
        ch = signature[i]
        if ch in OPEN:
            if depth == 0:
                start = i
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth == 0:
                group = signature[start + 1:i]
                head = group.split(":", 1)[0]
                names += head.split()
        elif ch == ":" and depth == 0:
            break
        i += 1
    return names


def main() -> None:
    src = (PKG / "Challenge.lean").read_text(encoding="utf-8")
    pattern = re.compile(r"^(theorem\s+(\w+)(.*?):= by\n)  sorry\n", re.S | re.M)

    def fill(m: re.Match) -> str:
        head, name, signature = m.group(1), m.group(2), m.group(3)
        if name in INLINE:
            return head + INLINE[name]
        args = "".join(f" ({n} := {n})" for n in binder_names(signature))
        return head + f"  exact OriginOfLifeMonograph.{name}{args}\n"

    out, count = pattern.subn(fill, src)
    header_end = out.index("/-!")
    imports = out[:header_end] + "".join(
        f"public import OriginOfLifeMonograph.{m}\n" for m in MODULES) + "\n"
    body = out[header_end:]
    body = body.replace(
        "It contains definitions and theorem statements and no proofs:\n"
        "every theorem body is `sorry` here and is proved, with the identical\n"
        "statement, in `Solution.lean`.",
        "This is the solution file: the definitions and statements are those of\n"
        "`Challenge.lean`, character for character, and every theorem is proved.\n"
        "The proofs live in the library `OriginOfLifeMonograph`.")
    assert "sorry" not in body.replace("`sorry`", ""), "a sorry survived"
    (PKG / "Solution.lean").write_text(imports + body, encoding="utf-8", newline="\n")
    print(f"Solution.lean written: {count} theorems")


if __name__ == "__main__":
    main()
