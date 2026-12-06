/-
  Limits / boundary results: Auxiliary Bidegree facts.
  (Machine-checked boundary of what the bare `DHasType` judgment proves.)
-/
import LeanProof.QCDTT.DStress
import LeanProof.QCDTT.DStressCubes
import LeanProof.QCDTT.DInternalInterval
import LeanProof.QCDTT.DDirectedCubical
import LeanProof.QCDTT.DDerived
import LeanProof.QCDTT.DCategory
import LeanProof.QCDTT.DExamples
import LeanProof.QCDTT.DirectedCubical
import LeanProof.QCDTT.InternalInterval
import LeanProof.QCDTT.Examples
import LeanProof.QCDTT.Category
import LeanProof.QCDTT.DerivedCells

namespace QCDTT.Limits.BidegreeFacts

open QCDTT

-- 1. smul_shift holds without Δ ≤ d.pos, even though Bidegree.smul_shift requires it
example : 2 * Bidegree.shift 5 (⟨2, 1⟩ : Bidegree) =
    Bidegree.shift (2 * 5) (2 * (⟨2, 1⟩ : Bidegree)) := by
  decide

-- 2. mul_smul holds on Bidegree (not a theorem in Bidegree.lean)
theorem bidegree_mul_smul (k₁ k₂ : Nat) (d : Bidegree) :
    (k₁ * k₂) * d = k₁ * (k₂ * d) := by
  cases d
  simp only [Bidegree.smul_def, Nat.mul_assoc]

-- 3. DHasType allows ill-typed endpoints inside Hom/iPath types (only Ty.Scoped is checked)
def badHom : Ty :=
  .hom 1 (.base 0) (.lam 1 ⟨0, 0⟩ (.base 0) (.var 0)) (.const 0)

example : DHasType Mode.runtime [] (.lam 1 ⟨0, 0⟩ badHom (.var 0))
    (.pi 1 ⟨0, 0⟩ badHom badHom) ⟨0, 0⟩ := by
  have hsc : Ty.Scoped 0 badHom := by
    simp only [badHom, Ty.Scoped, Term.Scoped]
    exact ⟨trivial, ⟨trivial, Nat.zero_lt_one⟩, trivial⟩
  refine DHasType.lam Mode.runtime [] 1 badHom badHom (.var 0) ⟨0, 0⟩ ⟨0, 0⟩ hsc ?_ ?_
  · have hv := DHasType.var Mode.runtime [⟨1, badHom, ⟨0, 0⟩⟩] 0 badHom ⟨0, 0⟩
      ⟨hsc, trivial⟩ (Ctx.VarAt.here trivial)
    simpa [badHom, Ty.shiftN, Ty.shift, Term.shift, Bidegree.add_def, Bidegree.smul_def] using hv
  · intro h; simp at h

-- 4. Bare `DHasType` checks scoping (`Ty.Scoped`), whereas endpoint crystal lookup
-- (`Var-Zero`, d_x^+ = 0) is enforced by the type-formation judgment `DIsType` (`DTypeForm.lean`, Remark 3.1).
def outerCtx : Ctx := [⟨0, .base 0, ⟨1, 0⟩⟩]

def domWithOuterNonCrystal : Ty :=
  .hom 1 (.base 0) (.var 1) (.var 1)

def codWithOuterNonCrystal : Ty :=
  .hom 1 (.base 0) (.var 2) (.var 2)

example : DHasType Mode.runtime outerCtx
    (.lam 0 ⟨0, 0⟩ (.base 0) (.lam 1 ⟨0, 0⟩ domWithOuterNonCrystal (.var 0)))
    (.pi 0 ⟨0, 0⟩ (.base 0)
      (.pi 1 ⟨0, 0⟩ domWithOuterNonCrystal codWithOuterNonCrystal))
    ⟨0, 0⟩ := by
  refine DHasType.lam Mode.runtime outerCtx 0 (.base 0) _ _ ⟨0, 0⟩ ⟨0, 0⟩ trivial ?_ ?_
  · have hsc : Ty.Scoped (⟨0, .base 0, ⟨0, 0⟩⟩ :: outerCtx).length domWithOuterNonCrystal := by
      simp [domWithOuterNonCrystal, outerCtx, Ty.Scoped, Term.Scoped]
    refine DHasType.lam Mode.runtime (⟨0, .base 0, ⟨0, 0⟩⟩ :: outerCtx) 1
        domWithOuterNonCrystal codWithOuterNonCrystal (.var 0) ⟨0, 0⟩ ⟨0, 0⟩ hsc ?_ ?_
    · have hWF : Ctx.WF (⟨1, domWithOuterNonCrystal, ⟨0, 0⟩⟩ ::
          ⟨0, .base 0, ⟨0, 0⟩⟩ :: outerCtx) := by
        simp [Ctx.WF, domWithOuterNonCrystal, outerCtx, Ty.Scoped, Term.Scoped]
      have hv := DHasType.var Mode.runtime
        (⟨1, domWithOuterNonCrystal, ⟨0, 0⟩⟩ :: ⟨0, .base 0, ⟨0, 0⟩⟩ :: outerCtx)
        0 domWithOuterNonCrystal ⟨0, 0⟩ hWF
        (Ctx.VarAt.here ⟨rfl, ⟨rfl, trivial⟩⟩)
      simpa [domWithOuterNonCrystal, codWithOuterNonCrystal, Ty.shiftN, Ty.shift, Term.shift,
        Bidegree.add_def, Bidegree.smul_def] using hv
    · intro h; simp at h
  · intro h; simp at h

-- 5. IsType.weaken0 does not check IsType on B and does not shift A
example : IsType [⟨0, .univ 99, ⟨0, 0⟩⟩] (.base 1) 1 :=
  IsType.weaken0 [] (.univ 99) ⟨0, 0⟩ (.base 1) 1 IsType.base

-- 6. No IsType for base 0, univ, hom, iPath
example : ¬ ∃ ℓ, IsType [] (.base 0) ℓ := by
  rintro ⟨ℓ, h⟩; cases h

example : ¬ ∃ ℓ, IsType [] (.univ 1) ℓ := by
  rintro ⟨ℓ, h⟩; cases h

example : ¬ ∃ ℓ, IsType [] (.hom 1 (.base 1) (.const 0) (.const 0)) ℓ := by
  rintro ⟨ℓ, h⟩; cases h

-- 7. IsType.pi cannot form Π with an open Hom codomain in a non-empty context
example : ¬ ∃ ℓ, IsType [⟨0, .base 1, ⟨0, 0⟩⟩]
    (.pi 1 ⟨0, 0⟩ (.base 1) (.hom 1 (.base 1) (.var 1) (.var 1))) ℓ := by
  rintro ⟨ℓ, h⟩
  cases h
  rename_i hinner
  cases hinner
  rename_i h2
  cases h2
  rename_i h3
  cases h3

-- 8. DHasType.const in non-empty zeroed ctx is not a single rule, needs weaken0
example : DHasType Mode.runtime [⟨0, .base 1, ⟨0, 0⟩⟩] (.const 3) (.base 1) ⟨0, 3⟩ := by
  have hc := DHasType.const Mode.runtime 1 3
  simpa [Term.shift, Ty.shift] using DHasType.weaken hc (B := .base 1) (dB := ⟨0, 0⟩) trivial

-- 9. Self-application `x @_r x` is untypable in `DHasType` (see also `DHasType.no_self_app` in `DTypeForm.lean`).
theorem ty_ne_pi_self (r : Nat) (d₁ : Bidegree) (A B : Ty) : A ≠ .pi r d₁ A B := by
  intro h
  have hlt : sizeOf A < sizeOf (Ty.pi r d₁ A B) := by
    simp +arith
  rw [← h] at hlt
  omega


end QCDTT.Limits.BidegreeFacts
