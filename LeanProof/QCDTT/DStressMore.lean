/-
  Stress tests, completed in `DHasType`:

  * **T2, call-by-value schedule.** The four CbV steps as `Step`, `DHasType`
    typings for every intermediate state `f_er @₀ a_Δ` (Δ = 1, 2, 3), the full
    chain as a `BSteps` with total budget `d⁺ = 4`, and the CbN chain.
    The intermediate states have type `A` (the codomain), at `shift Δ ⟨4,3⟩`.
  * **T3, general `k ≥ 4` cancellation.** For an arbitrary typed cell
    `φ : Hom^k(p,q)` at `d` in a zeroed context: the composite `φ ∘ φ⁻¹` is typed,
    steps to `tick (2(d⁺+d⁻)+1) refl_k(p)`, whose typing is the SM theorem, the
    budget is exactly `2d⁺+1` and the landing bidegree is crystal.
-/
import LeanProof.QCDTT.DInversion
import LeanProof.QCDTT.DStress
import LeanProof.QCDTT.DDerived

namespace QCDTT
namespace DStress

/-! ## T2 — call-by-value schedule -/

def T1_mid1 : Term := .tick 1 (.pair inner inner)
def T1_mid2 : Term := .tick 1 (.pair (.tick 1 c) inner)

theorem T1_mid1_typed : DHasType Mode.runtime [] T1_mid1 TA d23 := T1_CbN_typed_1
theorem T1_mid2_typed : DHasType Mode.runtime [] T1_mid2 TA d14 := T1_CbN_typed_L
theorem T1_nf_typed' : DHasType Mode.runtime [] T1_nf TA d05 := T1_nf_typed

/-- CbV₁: congruence under the annotation, `⟨4,3⟩ → ⟨3,4⟩`. -/
theorem T2_CbV_1 : Step T2 d43 (.app 0 d23 lam_erase T1_mid1) d34 :=
  Step.congAppR 0 d32 lam_erase T1 T1_mid1 d01 1 T1_CbN_1 (by decide) rfl

/-- CbV₂: `⟨3,4⟩ → ⟨2,5⟩`. -/
theorem T2_CbV_2 :
    Step (.app 0 d23 lam_erase T1_mid1) d34 (.app 0 d14 lam_erase T1_mid2) d25 :=
  Step.congAppR 0 d23 lam_erase T1_mid1 T1_mid2 d01 1 T1_CbN_2 (by decide) rfl

/-- CbV₃: `⟨2,5⟩ → ⟨1,6⟩`. -/
theorem T2_CbV_3 :
    Step (.app 0 d14 lam_erase T1_mid2) d25 (.app 0 d05 lam_erase T1_nf) d16 :=
  Step.congAppR 0 d14 lam_erase T1_mid2 T1_nf d01 1 T1_CbN_3 (by decide) rfl

/-- CbV₄: β at the normal-form argument, `⟨1,6⟩ → ⟨0,7⟩`. -/
theorem T2_CbV_4 :
    Step (.app 0 d05 lam_erase T1_nf) d16 (.tick 6 kA) d07 := by
  have hstep := Step.beta 0 d05 d32 TA kA T1_nf d01
    (deltaBeta_le_ambient 0 d05 d01)
  have hs : Term.subst0 T1_nf kA = kA := Term.subst0_const _ _
  rw [hs] at hstep
  exact hstep

/-- Typing of `f_er @₀ a_Δ` for an erased-mode argument at `shift Δ d₃₂`, with type `A`. -/
theorem T2_state_typed (a : Term) (Δ : Nat) (hΔ : Δ ≤ d32.pos)
    (ha : DHasType Mode.erased [] a TA (Bidegree.shift Δ d32)) :
    DHasType Mode.runtime [] (.app 0 (Bidegree.shift Δ d32) lam_erase a) A
      (d01 + rhat 0 * Bidegree.shift Δ d32 + Bidegree.onePos) :=
  DHasType.app_closed Mode.runtime [] [] [] 0 TA A lam_erase a d32 d01 Δ
    lam_erase_typed (by simpa [piArgMode] using ha) (CtxAddMul.nil 0) (fun _ => trivial) hΔ hA

theorem T2_S1_typed :
    DHasType Mode.runtime [] (.app 0 d23 lam_erase T1_mid1) A d34 := by
  have h := T2_state_typed T1_mid1 1 (by decide) T1_mid1_typed.toErased
  have e : d01 + rhat 0 * Bidegree.shift 1 d32 + Bidegree.onePos = d34 := by decide
  have e2 : Bidegree.shift 1 d32 = d23 := by decide
  rw [e2] at h
  rw [e2] at e
  rw [e] at h
  exact h

theorem T2_S2_typed :
    DHasType Mode.runtime [] (.app 0 d14 lam_erase T1_mid2) A d25 := by
  have h := T2_state_typed T1_mid2 2 (by decide) T1_mid2_typed.toErased
  have e2 : Bidegree.shift 2 d32 = d14 := by decide
  have e : d01 + rhat 0 * d14 + Bidegree.onePos = d25 := by decide
  rw [e2] at h
  rw [e] at h
  exact h

theorem T2_S3_typed :
    DHasType Mode.runtime [] (.app 0 d05 lam_erase T1_nf) A d16 := by
  have h := T2_state_typed T1_nf 3 (by decide) T1_nf_typed'.toErased
  have e2 : Bidegree.shift 3 d32 = d05 := by decide
  have e : d01 + rhat 0 * d05 + Bidegree.onePos = d16 := by decide
  rw [e2] at h
  rw [e] at h
  exact h

/-- Initial and final states of both schedules. -/
theorem T2_S0_typed : DHasType Mode.runtime [] T2 A d43 := T2_typed
theorem T2_S4_typed : DHasType Mode.runtime [] (.tick 6 kA) A d07 := T2_CbN_typed

/-- The whole CbV chain as a `BSteps`: 4 steps, total budget `4 = d⁺`. -/
theorem T2_CbV_chain : BSteps T2 d43 (.tick 6 kA) d07 4 4 :=
  BSteps.cons_eq (n := 3) (σ := 3) 1 T2_CbV_1 (by decide)
    (BSteps.cons_eq (n := 2) (σ := 2) 1 T2_CbV_2 (by decide)
      (BSteps.cons_eq (n := 1) (σ := 1) 1 T2_CbV_3 (by decide)
        (BSteps.cons_eq (n := 0) (σ := 0) 1 T2_CbV_4 (by decide)
          (BSteps.nil _ _))))

/-- The CbN chain: a single β of budget `1 + d₃₂⁺ = 4`. -/
theorem T2_CbN_chain : BSteps T2 d43 (.tick 6 kA) d07 1 4 :=
  BSteps.cons_eq (n := 0) (σ := 0) 4 T2_CbN_beta (by decide) (BSteps.nil _ _)

/-- Both schedules spend exactly `d⁺ = 4` and land on the same crystal. -/
theorem T2_budget_both :
    BSteps T2 d43 (.tick 6 kA) d07 4 4 ∧ BSteps T2 d43 (.tick 6 kA) d07 1 4 :=
  ⟨T2_CbV_chain, T2_CbN_chain⟩

/-! ## T3 — general `k ≥ 4` groupoid cancellation -/

/--
For any typed `k`-cell `φ : Hom^k(p,q)` (`k ≥ 4`) at `d` in a zeroed context:
`φ ∘ φ⁻¹` is typed at `d + d + ⟨1,0⟩`, steps with budget `2d⁺+1` to the tick of
`refl_k(p)` at the crystal bidegree `⟨0, 2(d⁺+d⁻)+1⟩`, and the contractum is typed.
-/
theorem T3_general {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {d : Bidegree} {dp : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ) (hA : Ty.Scoped Γ.length A)
    (hp : DHasType Mode.erased Γ p A ⟨0, dp⟩)
    (hphi : DHasType μ Γ phi (.hom k A p q) d) :
    DHasType μ Γ (.comp k phi (.inv k phi)) (.hom k A p p) (d + d + Bidegree.onePos) ∧
    Step (.comp k phi (.inv k phi)) (d + d + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p))
      ⟨0, 2 * (d.pos + d.neg) + 1⟩ ∧
    DHasType μ Γ (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) (.hom k A p p)
      ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
  have hinv := DHasType.inv μ Γ k A p q phi d hk hz hphi
  have hcomp := DHasType.comp μ Γ Γ Γ k A p q p phi (.inv k phi) d d (by omega) hphi hinv
    (DerivedCells.ctxAdd_of_isZero_dep hz)
  have hSM := DHasType.subject_migration_inv_cancel_r (μ := μ) (Γ := Γ) (k := k) (A := A)
    (p := p) (q := q) (phi := phi) (d := d) (dp := dp) hk hz hA hp hphi
  have e : Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos) =
      ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
    cases d
    apply Bidegree.ext <;>
      simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
  rw [e] at hSM
  exact ⟨hcomp, hSM.1, hSM.2⟩

/-- The cancellation as a `BSteps`: one step, budget exactly `2d⁺+1`, crystal landing. -/
theorem T3_general_steps {k : Nat} {phi p : Term} {d : Bidegree} (hk : 4 ≤ k) :
    BSteps (.comp k phi (.inv k phi)) (d + d + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p))
      ⟨0, 2 * (d.pos + d.neg) + 1⟩ 1 (2 * d.pos + 1) := by
  have hs := Step.inv_cancel_r k phi p d hk
  have e : Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos) =
      ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
    cases d
    apply Bidegree.ext <;>
      simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
  have h := BSteps.cons (n := 0) (σ := 0) (2 * d.pos + 1) hs (BSteps.nil _ _)
  rw [e] at h
  simpa using h

end DStress
end QCDTT
