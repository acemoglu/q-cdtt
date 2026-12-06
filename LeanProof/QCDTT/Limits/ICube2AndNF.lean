/-
  Limits / boundary results: Non-degenerate 4-corner iCube2 is untypeable; stuck positive normal forms; omega.
  (Machine-checked boundaries of the formalised calculus.)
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

namespace QCDTT.Limits.ICube2AndNF


open QCDTT
open DirectedCubical DerivedCells Category

/-! 1. Closed normal form with positive potential d+ > 0 (motivating the crystal-normalisation premise of `thm:cr`) -/
def nfPos : Term := .assocCell 4 DExamples.cell4 DExamples.cell4 DExamples.cell4

theorem nfPos_typed :
    DHasType Mode.runtime [] nfPos (.hom 5 DExamples.A DExamples.c DExamples.c) ⟨2, 0⟩ :=
  DExamples.assocCell_ex_typed

theorem nfPos_no_step (d : Bidegree) (_t' : Term) (d' : Bidegree) :
    ¬ Step nfPos d _t' d' := by
  intro h
  cases h

theorem appErasedNfPos_no_congAppR (d' : Bidegree) :
    ¬ (∃ a' d_a', Step nfPos ⟨2, 0⟩ a' d_a' ∧
       Step (.app 0 ⟨2, 0⟩ (.lam 0 ⟨2, 0⟩ (.hom 5 DExamples.A DExamples.c DExamples.c) DExamples.c) nfPos)
            ⟨3, 1⟩
            (.app 0 d_a' (.lam 0 ⟨2, 0⟩ (.hom 5 DExamples.A DExamples.c DExamples.c) DExamples.c) a') d') := by
  rintro ⟨a', d_a', hstep, _⟩
  exact nfPos_no_step ⟨2, 0⟩ a' d_a' hstep

/-! 2. Untyped Steps can loop on Omega because Steps discards intermediate bidegrees -/
def omegaLam : Term := .lam 1 ⟨0, 0⟩ (.base 1) (.app 1 ⟨0, 0⟩ (.var 0) (.var 0))
def omega : Term := .app 1 ⟨0, 0⟩ omegaLam omegaLam

theorem omega_step_1 :
    Step omega ⟨1, 0⟩ (.tick 1 omega) ⟨0, 1⟩ := by
  have h := Step.beta 1 ⟨0, 0⟩ ⟨0, 0⟩ (.base 1) (.app 1 ⟨0, 0⟩ (.var 0) (.var 0)) omegaLam ⟨0, 0⟩
    (by decide)
  have h1 : (⟨0, 0⟩ : Bidegree) + rhat 1 * (⟨0, 0⟩ : Bidegree) + Bidegree.onePos = ⟨1, 0⟩ := by decide
  have h2 : Bidegree.shift (deltaBeta 1 ⟨0, 0⟩) ⟨1, 0⟩ = ⟨0, 1⟩ := by decide
  have h3 : tickAmount 1 ⟨0, 0⟩ = 1 := rfl
  have h4 : Term.subst0 omegaLam (.app 1 ⟨0, 0⟩ (.var 0) (.var 0)) = omega := rfl
  rw [h1] at h
  rw [h2, h3, h4] at h
  exact h

/-! 3. Nested iCube2 cannot be typed in DHasType or HasType for Δ₁ ≥ 1 or distinct faces -/
theorem step_from_iLam_false (Δ : Nat) (t0 t1 : Term) (d : Bidegree) (_t' : Term) (d' : Bidegree) :
    ¬ Step (.iLam Δ t0 t1) d _t' d' := by
  intro h
  cases h

theorem redWitness_from_iLam_inv {Δ₁ Δ₂ : Nat} {t00 t01 t' : Term} {d d' : Bidegree}
    (hw : RedWitness (.iLam Δ₂ t00 t01) d t' d' Δ₁) :
    t' = .iLam Δ₂ t00 t01 ∧ Δ₁ = 0 ∧ d' = d := by
  generalize hsrc : Term.iLam Δ₂ t00 t01 = s at hw
  induction hw with
  | refl t d =>
      subst hsrc
      exact ⟨rfl, rfl, rfl⟩
  | of_step h _ =>
      subst hsrc
      exact absurd h (step_from_iLam_false _ _ _ _ _ _)
  | trans _ _ _ ih1 ih2 =>
      obtain ⟨ht1, hΔ1, hd1⟩ := ih1 hsrc
      obtain ⟨ht2, hΔ2, hd2⟩ := ih2 (hsrc.trans ht1.symm)
      refine ⟨ht2.trans ht1, by omega, ?_⟩
      simp [hΔ1, hΔ2, Bidegree.shift_zero]
  | tensor _ _ _ _ =>
      cases hsrc

theorem shift_eq_iLam {k : Nat} {s : Term} {Δ : Nat} {a b : Term}
    (h : Term.shift k s = Term.iLam Δ a b) :
    ∃ a₀ b₀, s = Term.iLam Δ a₀ b₀ ∧ Term.shift k a₀ = a ∧ Term.shift k b₀ = b := by
  cases s with
  | iLam Δ' a₀ b₀ =>
      simp [Term.shift] at h
      exact ⟨a₀, b₀, congrArg (fun d => Term.iLam d a₀ b₀) h.1, h.2.1, h.2.2⟩
  | var i => simp [Term.shift] at h; split at h <;> cases h
  | _ => cases h

theorem iCube2_untypeable_DHasType {μ : Mode} {Γ : Ctx} {Δ₁ Δ₂ : Nat}
    {t00 t01 t10 t11 : Term} {T : Ty} {d : Bidegree}
    (ht : DHasType μ Γ (iCube2 Δ₁ Δ₂ t00 t01 t10 t11) T d) :
    Δ₁ = 0 ∧ t10 = t00 ∧ t11 = t01 := by
  generalize he : iCube2 Δ₁ Δ₂ t00 t01 t10 t11 = tm at ht
  induction ht generalizing Δ₁ Δ₂ t00 t01 t10 t11 with
  | weaken0 _ _ _ _ t t' _ _ _ _ hteq ih =>
      rw [← he] at hteq
      obtain ⟨a0, b0, hseq, ha0, hb0⟩ := shift_eq_iLam hteq.symm
      obtain ⟨x0, x1, ha0', hx0, hx1⟩ := shift_eq_iLam ha0
      obtain ⟨y0, y1, hb0', hy0, hy1⟩ := shift_eq_iLam hb0
      have hcube : iCube2 Δ₁ Δ₂ x0 x1 y0 y1 = t := by
        rw [hseq, ha0', hb0']; rfl
      obtain ⟨hΔ, h10, h11⟩ := ih hcube
      refine ⟨hΔ, ?_, ?_⟩
      · rw [← hy0, ← hx0, h10]
      · rw [← hy1, ← hx1, h11]
  | iLam _ _ Δ _ t0 t1 _ _ _ _ _ hw =>
      cases he
      obtain ⟨heq, hΔ1, _⟩ := redWitness_from_iLam_inv hw
      injection heq with _ h10 h11
      exact ⟨hΔ1, h10, h11⟩
  | _ => cases he

theorem iCube2_untypeable_HasType {μ : Mode} {Γ : Ctx} {Δ₁ Δ₂ : Nat}
    {t00 t01 t10 t11 : Term} {T : Ty} {d : Bidegree}
    (ht : HasType μ Γ (iCube2 Δ₁ Δ₂ t00 t01 t10 t11) T d) :
    Δ₁ = 0 ∧ t10 = t00 ∧ t11 = t01 := by
  generalize he : iCube2 Δ₁ Δ₂ t00 t01 t10 t11 = tm at ht
  induction ht generalizing Δ₁ Δ₂ t00 t01 t10 t11 with
  | conv _ _ _ _ _ _ _ _ _ ih => exact ih he
  | weaken0 _ _ _ _ t t' _ _ _ _ hteq ih =>
      rw [← he] at hteq
      obtain ⟨a0, b0, hseq, ha0, hb0⟩ := shift_eq_iLam hteq.symm
      obtain ⟨x0, x1, ha0', hx0, hx1⟩ := shift_eq_iLam ha0
      obtain ⟨y0, y1, hb0', hy0, hy1⟩ := shift_eq_iLam hb0
      have hcube : iCube2 Δ₁ Δ₂ x0 x1 y0 y1 = t := by
        rw [hseq, ha0', hb0']; rfl
      obtain ⟨hΔ, h10, h11⟩ := ih hcube
      refine ⟨hΔ, ?_, ?_⟩
      · rw [← hy0, ← hx0, h10]
      · rw [← hy1, ← hx1, h11]
  | iLam _ _ Δ _ t0 t1 _ _ _ _ _ _ _ hw =>
      cases he
      obtain ⟨heq, hΔ1, _⟩ := redWitness_from_iLam_inv hw
      injection heq with _ h10 h11
      exact ⟨hΔ1, h10, h11⟩
  | _ => cases he

/-! 4. thm:icube2 Phase 3 (iApp1 (iApp1 (iCube2 ...))) DOES step via congIApp1 + iBeta1_tick -/
theorem icube2_phase3_steps (Δ₁ Δ₂ : Nat) (t00 t01 t10 t11 : Term) (d : Bidegree)
    (hcap : Δ₁ + Δ₂ ≤ d.pos) :
    let e := iCube2 Δ₁ Δ₂ t00 t01 t10 t11
    let bd_init := Bidegree.shift Δ₂ (Bidegree.shift Δ₁ d + Bidegree.onePos) + Bidegree.onePos
    let bd_mid := Bidegree.shift 1 bd_init
    let bd_end := Bidegree.shift 2 (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩)
    Step (.iApp1 (.iApp1 e)) bd_init (.iApp1 (.tick 1 (.iLam Δ₂ t10 t11))) bd_mid ∧
    Step (.iApp1 (.tick 1 (.iLam Δ₂ t10 t11))) bd_mid (.tick 2 t11) bd_end := by
  intro e bd_init bd_mid bd_end
  cases d with
  | mk dp dn =>
    dsimp only at hcap
    have h1 : Δ₁ ≤ dp := by omega
    have h2 : Δ₂ ≤ (Bidegree.shift Δ₁ ⟨dp, dn⟩).pos := by
      simp [Bidegree.shift_def]; omega
    have hinner : Step (.iApp1 e) (Bidegree.shift Δ₁ ⟨dp, dn⟩ + Bidegree.onePos)
        (.tick 1 (.iLam Δ₂ t10 t11))
        (Bidegree.shift 1 (Bidegree.shift Δ₁ ⟨dp, dn⟩ + Bidegree.onePos)) :=
      Step.iBeta1 Δ₁ (.iLam Δ₂ t00 t01) (.iLam Δ₂ t10 t11) ⟨dp, dn⟩ h1
        (by simp [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def])
    have hstep1 : Step (.iApp1 (.iApp1 e)) bd_init
        (.iApp1 (.tick 1 (.iLam Δ₂ t10 t11))) bd_mid :=
      Step.congIApp1 Δ₂ (.iApp1 e) (.tick 1 (.iLam Δ₂ t10 t11))
        (Bidegree.shift Δ₁ ⟨dp, dn⟩ + Bidegree.onePos) 1 hinner
        (by simp [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]; omega)
    have hpeel : Term.peelTicks (.tick 1 (.iLam Δ₂ t10 t11)) = (1, .iLam Δ₂ t10 t11) := rfl
    have hstep2_raw := Step.iBeta1_tick Δ₂ 1 (.tick 1 (.iLam Δ₂ t10 t11)) t10 t11
      (Bidegree.shift Δ₁ ⟨dp, dn⟩) hpeel (by decide) h2
      (by simp [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def])
    have hmid_eq : Bidegree.shift Δ₂ ⟨(Bidegree.shift Δ₁ ⟨dp, dn⟩).pos, (Bidegree.shift Δ₁ ⟨dp, dn⟩).neg + 1⟩ +
        Bidegree.onePos = bd_mid := by
      apply Bidegree.ext <;> simp [bd_mid, bd_init, Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
    have hend_eq : Bidegree.shift 1 bd_mid = bd_end := by
      apply Bidegree.ext <;> simp [bd_end, bd_mid, bd_init, Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
    rw [hmid_eq] at hstep2_raw
    rw [hend_eq] at hstep2_raw
    exact ⟨hstep1, hstep2_raw⟩

/-! 5. Suspension of binder potential under `Step.congLam`: a body redex needing `r*d₁` does not step at `d₂` -/
def lam_id_11 : Term := .lam 1 ⟨1, 1⟩ DStress.A (.var 0)
def stuckLamBody2 : Term := .app 1 ⟨1, 1⟩ lam_id_11 (.var 0)
def stuckLam2 : Term := .lam 1 ⟨1, 1⟩ DStress.A stuckLamBody2

theorem stuckLam2_typed :
    DHasType Mode.runtime [] stuckLam2 (.pi 1 ⟨1, 1⟩ DStress.A DStress.A) ⟨1, 0⟩ := by
  have hfun0 : DHasType Mode.runtime [] lam_id_11 (.pi 1 ⟨1, 1⟩ DStress.A DStress.A) ⟨0, 0⟩ := by
    refine DHasType.lam Mode.runtime [] 1 DStress.A DStress.A (.var 0) ⟨1, 1⟩ ⟨0, 0⟩ DStress.hAs ?_
      (fun _ => Ty.not_occurs_of_closed DStress.hA 0)
    have e : (⟨0, 0⟩ : Bidegree) + (1 : Nat) * (⟨1, 1⟩ : Bidegree) = ⟨1, 1⟩ := by decide
    rw [e]; exact DStress.var0 ⟨1, 1⟩
  have hfun : DHasType Mode.runtime [⟨0, DStress.A, ⟨1, 1⟩⟩] lam_id_11 (.pi 1 ⟨1, 1⟩ DStress.A DStress.A) ⟨0, 0⟩ := by
    have hw := DHasType.weaken0 Mode.runtime [] DStress.A ⟨1, 1⟩ lam_id_11 (Term.shift 0 lam_id_11)
      (.pi 1 ⟨1, 1⟩ DStress.A DStress.A) ⟨0, 0⟩ DStress.hAs hfun0 rfl
    have hsh : Term.shift 0 lam_id_11 = lam_id_11 := rfl
    have hty : Ty.shift 0 (.pi 1 ⟨1, 1⟩ DStress.A DStress.A) = .pi 1 ⟨1, 1⟩ DStress.A DStress.A := rfl
    rw [hsh, hty] at hw
    exact hw
  have hadd : CtxAddMul [⟨0, DStress.A, ⟨1, 1⟩⟩] [⟨1, DStress.A, ⟨1, 1⟩⟩] [⟨1, DStress.A, ⟨1, 1⟩⟩] 1 := by
    rw [CtxAddMul.iff]
    exact CtxAddU.cons (p := 0) (q := 1) (A := DStress.A) (d := ⟨1, 1⟩) CtxAddU.nil
  have happ : DHasType Mode.runtime [⟨1, DStress.A, ⟨1, 1⟩⟩] stuckLamBody2 DStress.A
      ((⟨1, 0⟩ : Bidegree) + (1 : Nat) * (⟨1, 1⟩ : Bidegree)) := by
    have h := DHasType.app Mode.runtime [⟨0, DStress.A, ⟨1, 1⟩⟩] [⟨1, DStress.A, ⟨1, 1⟩⟩] [⟨1, DStress.A, ⟨1, 1⟩⟩]
      1 DStress.A DStress.A lam_id_11 (.var 0) ⟨1, 1⟩ ⟨0, 0⟩ 0 hfun (DStress.var0 ⟨1, 1⟩)
      hadd (fun h => by cases h) (Nat.zero_le _)
      (fun _ => Ty.not_occurs_of_closed DStress.hA 0)
    have e : (⟨0, 0⟩ : Bidegree) + rhat 1 * Bidegree.shift 0 ⟨1, 1⟩ + Bidegree.onePos =
        (⟨1, 0⟩ : Bidegree) + (1 : Nat) * (⟨1, 1⟩ : Bidegree) := by decide
    have e2 : Ty.subst0 (.var 0) DStress.A = DStress.A := rfl
    have e3 : Bidegree.shift 0 (⟨1, 1⟩ : Bidegree) = ⟨1, 1⟩ := by decide
    rw [e, e2] at h
    rw [e3] at h
    exact h
  exact DHasType.lam Mode.runtime [] 1 DStress.A DStress.A stuckLamBody2 ⟨1, 1⟩ ⟨1, 0⟩ DStress.hAs
    happ (fun _ => Ty.not_occurs_of_closed DStress.hA 0)

theorem stuckLam2_no_step (_t' : Term) (d' : Bidegree) :
    ¬ Step stuckLam2 ⟨1, 0⟩ _t' d' := by
  intro h
  cases h with
  | congLam _ _ _ _ _ _ Δ ht hΔ =>
      cases ht


end QCDTT.Limits.ICube2AndNF
