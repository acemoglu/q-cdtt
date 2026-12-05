/-
  Limits / negative results: Boundary of subject migration: r=1 redex with Δ>0, Cong-Lam mismatch, inv-cancel with wrong endpoint.
  (Machine-checked boundary of what the Lean calculus proves; see paper/qcdtt/proofs/LEAN_GAP_REPORT.md.)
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

namespace QCDTT.Limits.SmBoundary

open QCDTT

def ce_g : Term := .lam 1 ⟨1, 0⟩ (.base 0) (.var 0)
def ce_f : Term := .lam 1 ⟨1, 0⟩ (.base 0) (.app 1 ⟨1, 0⟩ ce_g (.var 0))
def ce_a : Term := .const 1
def ce_redex : Term := .app 1 ⟨0, 1⟩ ce_f ce_a
def ce_bideg : Bidegree := (⟨1, 0⟩ : Bidegree) + rhat 1 * (⟨0, 1⟩ : Bidegree) + Bidegree.onePos
def ce_reduct : Term := .tick (tickAmount 1 ⟨0, 1⟩) (.app 1 ⟨1, 0⟩ ce_g ce_a)
def ce_bideg' : Bidegree := Bidegree.shift (deltaBeta 1 ⟨0, 1⟩) ce_bideg

private theorem ce_g_typed :
    DHasType .runtime [] ce_g (.pi 1 ⟨1, 0⟩ (.base 0) (.base 0)) ⟨0, 0⟩ := by
  have hg : DHasType .runtime [⟨1, .base 0, ⟨1, 0⟩⟩] (.var 0) (.base 0)
      ((⟨0, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree)) := by
    have hv := DHasType.var .runtime [⟨1, .base 0, ⟨1, 0⟩⟩] 0 (.base 0) ⟨1, 0⟩
      ⟨by simp [Ty.Scoped], trivial⟩ (Ctx.VarAt.here Ctx.isZero_nil)
    have hdeg : (⟨1, 0⟩ : Bidegree) = (⟨0, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree) := by decide
    rw [← hdeg]
    simpa [Ty.shiftN, Ty.shift] using hv
  exact DHasType.lam .runtime [] 1 (.base 0) (.base 0) (.var 0) ⟨1, 0⟩ ⟨0, 0⟩
    (by simp [Ty.Scoped]) hg (fun _ => by simp [Ty.Occurs, Ty.occurs])

private theorem ce_lam_body_typed :
    DHasType .runtime [⟨1, .base 0, ⟨1, 0⟩⟩]
      (.app 1 ⟨1, 0⟩ ce_g (.var 0)) (.base 0) ((⟨1, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree)) := by
  have hg_w : DHasType .runtime [⟨0, .base 0, ⟨1, 0⟩⟩]
      ce_g (.pi 1 ⟨1, 0⟩ (.base 0) (.base 0)) ⟨0, 0⟩ := by
    have hw := DHasType.weaken0 .runtime [] (.base 0) ⟨1, 0⟩ ce_g (Term.shift 0 ce_g)
      (.pi 1 ⟨1, 0⟩ (.base 0) (.base 0)) ⟨0, 0⟩ (by simp [Ty.Scoped]) ce_g_typed rfl
    simpa [ce_g, Term.shift, Ty.shift] using hw
  have hvar : DHasType .runtime [⟨1, .base 0, ⟨1, 0⟩⟩] (.var 0) (.base 0)
      (Bidegree.shift 0 ⟨1, 0⟩) := by
    simpa [Bidegree.shift, Ty.shiftN, Ty.shift] using
      DHasType.var .runtime [⟨1, .base 0, ⟨1, 0⟩⟩] 0 (.base 0) ⟨1, 0⟩
        ⟨by simp [Ty.Scoped], trivial⟩ (Ctx.VarAt.here Ctx.isZero_nil)
  have hadd : CtxAddMul [⟨0, .base 0, ⟨1, 0⟩⟩] [⟨1, .base 0, ⟨1, 0⟩⟩]
      [⟨1, .base 0, ⟨1, 0⟩⟩] 1 := by
    show CtxAdd [⟨0, .base 0, ⟨1, 0⟩⟩] (Ctx.smul 1 [⟨1, .base 0, ⟨1, 0⟩⟩]) [⟨1, .base 0, ⟨1, 0⟩⟩]
    rw [Ctx.smul_one]
    exact CtxAdd.cons CtxAdd.nil
  have h := DHasType.app .runtime [⟨0, .base 0, ⟨1, 0⟩⟩] [⟨1, .base 0, ⟨1, 0⟩⟩]
    [⟨1, .base 0, ⟨1, 0⟩⟩] 1 (.base 0) (.base 0) ce_g (.var 0) ⟨1, 0⟩ ⟨0, 0⟩ 0
    hg_w hvar hadd (fun h0 => by cases h0) (by decide)
    (fun _ => by simp [Ty.Occurs, Ty.occurs])
  have hdeg : (⟨0, 0⟩ : Bidegree) + rhat 1 * Bidegree.shift 0 ⟨1, 0⟩ + Bidegree.onePos =
      (⟨1, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree) := by decide
  rw [← hdeg]
  simpa [Bidegree.shift, Ty.subst0, Ty.subst] using h

theorem ce_redex_typed : DHasType .runtime [] ce_redex (.base 0) ce_bideg := by
  have hf : DHasType .runtime [] ce_f (.pi 1 ⟨1, 0⟩ (.base 0) (.base 0)) ⟨1, 0⟩ :=
    DHasType.lam .runtime [] 1 (.base 0) (.base 0) (.app 1 ⟨1, 0⟩ ce_g (.var 0)) ⟨1, 0⟩ ⟨1, 0⟩
      (by simp [Ty.Scoped]) ce_lam_body_typed (fun _ => by simp [Ty.Occurs, Ty.occurs])
  have ha : DHasType .runtime [] ce_a (.base 0) (Bidegree.shift 1 ⟨1, 0⟩) := by
    change DHasType .runtime [] (.const 1) (.base 0) ⟨0, 1⟩
    exact DHasType.const .runtime 0 1
  have h := DHasType.app .runtime [] [] [] 1 (.base 0) (.base 0) ce_f ce_a ⟨1, 0⟩ ⟨1, 0⟩ 1
    hf ha (CtxAddMul.nil 1) (fun h0 => by cases h0) (by decide)
    (fun _ => by simp [Ty.Occurs, Ty.occurs])
  simpa [ce_redex, ce_bideg, Bidegree.shift, Ty.subst0, Ty.subst] using h

theorem ce_redex_steps : Step ce_redex ce_bideg ce_reduct ce_bideg' := by
  have h := Step.beta 1 ⟨0, 1⟩ ⟨1, 0⟩ (.base 0) (.app 1 ⟨1, 0⟩ ce_g (.var 0)) ce_a ⟨1, 0⟩
    (by decide)
  simpa [ce_redex, ce_bideg, ce_reduct, ce_bideg', Term.subst0, Term.subst, ce_f, ce_g, ce_a] using h

private theorem shift_eq_const_imp {t : Term} {c n : Nat}
    (h : Term.shift c t = .const n) : t = .const n := by
  cases t with
  | var i => by_cases hle : c ≤ i <;> simp [Term.shift, hle] at h
  | const m => simpa [Term.shift] using h
  | _ => simp [Term.shift] at h

private theorem shift_eq_app_imp {t f a : Term} {c r : Nat} {da : Bidegree}
    (h : Term.shift c t = .app r da f a) :
    ∃ f0 a0, t = .app r da f0 a0 ∧ Term.shift c f0 = f ∧ Term.shift c a0 = a := by
  cases t with
  | var i => by_cases hle : c ≤ i <;> simp [Term.shift, hle] at h
  | app r0 da0 f0 a0 =>
      simp only [Term.shift, Term.app.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨f0, a0, rfl, rfl, rfl⟩
  | _ => simp [Term.shift] at h

private theorem shift_eq_tick_imp {t u : Term} {c m : Nat}
    (h : Term.shift c t = .tick m u) :
    ∃ u0, t = .tick m u0 ∧ Term.shift c u0 = u := by
  cases t with
  | var i => by_cases hle : c ≤ i <;> simp [Term.shift, hle] at h
  | tick m0 u0 =>
      simp only [Term.shift, Term.tick.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u0, rfl, rfl⟩
  | _ => simp [Term.shift] at h

private theorem shift_eq_refl_imp {t p : Term} {c k : Nat}
    (h : Term.shift c t = .refl k p) :
    ∃ p0, t = .refl k p0 ∧ Term.shift c p0 = p := by
  cases t with
  | var i => by_cases hle : c ≤ i <;> simp [Term.shift, hle] at h
  | refl k0 p0 =>
      simp only [Term.shift, Term.refl.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨p0, rfl, rfl⟩
  | _ => simp [Term.shift] at h

private theorem ty_shift_eq_hom_imp {T A : Ty} {c k : Nat} {p q : Term}
    (h : Ty.shift c T = .hom k A p q) :
    ∃ A0 p0 q0, T = .hom k A0 p0 q0 ∧ Ty.shift c A0 = A ∧
      Term.shift c p0 = p ∧ Term.shift c q0 = q := by
  cases T with
  | hom k0 A0 p0 q0 =>
      simp only [Ty.shift, Ty.hom.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨A0, p0, q0, rfl, rfl, rfl, rfl⟩
  | _ => simp [Ty.shift] at h

private theorem const1_pos_zero_aux {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) : t = .const 1 → d.pos = 0 := by
  induction h with
  | const => intro _; rfl
  | weaken0 _ _ _ _ _ _ _ _ _ _ ht' ih =>
      intro ht
      subst ht'
      exact ih (shift_eq_const_imp ht)
  | _ => intro ht; cases ht

private theorem any_app_da10_const1_false_aux {μ : Mode} {Γ : Ctx} {t : Term}
    {T : Ty} {d : Bidegree} (h : DHasType μ Γ t T d) :
    ∀ f1, t = .app 1 ⟨1, 0⟩ f1 (.const 1) → False := by
  induction h with
  | app _ _ _ _ _ _ _ _ _ d1 _ Δ _ ha _ _ _ _ =>
      intro f1 ht
      simp only [Term.app.injEq] at ht
      rcases ht with ⟨_, hda, _, rfl⟩
      have hpos1 : (Bidegree.shift Δ d1).pos = 1 := congrArg Bidegree.pos hda
      have hpos0 : (Bidegree.shift Δ d1).pos = 0 := const1_pos_zero_aux ha rfl
      omega
  | weaken0 _ _ _ _ _ _ _ _ _ _ ht' ih =>
      intro f1 ht
      subst ht'
      rcases shift_eq_app_imp ht with ⟨f2, a2, rfl, _, ha2⟩
      have ha2_eq := shift_eq_const_imp ha2
      subst ha2_eq
      exact ih f2 rfl
  | _ => intro _ ht; cases ht

private theorem ce_reduct_untypable_aux {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (hd : DHasType μ Γ t T d) :
    ∀ m f1, t = .tick m (.app 1 ⟨1, 0⟩ f1 (.const 1)) → False := by
  induction hd with
  | tick _ _ _ _ _ _ hsub =>
      intro m f1 ht
      simp only [Term.tick.injEq] at ht
      rcases ht with ⟨_, rfl⟩
      exact any_app_da10_const1_false_aux hsub f1 rfl
  | weaken0 _ _ _ _ _ _ _ _ _ _ ht' ih =>
      intro m f1 ht
      subst ht'
      rcases shift_eq_tick_imp ht with ⟨u0, rfl, hu0⟩
      rcases shift_eq_app_imp hu0 with ⟨f2, a2, rfl, _, ha2⟩
      have ha2_eq := shift_eq_const_imp ha2
      subst ha2_eq
      exact ih m f2 rfl
  | _ => intro _ _ ht; cases ht

theorem ce_reduct_untypable :
    ∀ μ Γ T d, ¬ DHasType μ Γ ce_reduct T d :=
  fun _ _ _ _ h => ce_reduct_untypable_aux h (tickAmount 1 ⟨0, 1⟩) ce_g rfl

/-!
  2. `Step.congLam` mismatch: well-typed `lam_term` steps under paper `Cong-Lam`,
     but cannot take ANY `Step` in Lean!
-/
def lam_body : Term := .app 1 ⟨1, 0⟩ ce_g (.var 0)
def lam_term : Term := .lam 1 ⟨1, 0⟩ (.base 0) lam_body

theorem lam_term_typed :
    DHasType .runtime [] lam_term (.pi 1 ⟨1, 0⟩ (.base 0) (.base 0)) ⟨1, 0⟩ :=
  DHasType.lam .runtime [] 1 (.base 0) (.base 0) lam_body ⟨1, 0⟩ ⟨1, 0⟩
    (by simp [Ty.Scoped]) ce_lam_body_typed (fun _ => by simp [Ty.Occurs, Ty.occurs])

theorem lam_body_steps_paper :
    Step lam_body ((⟨1, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree)) (.tick 1 (.var 0))
      (Bidegree.shift 1 ((⟨1, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree))) := by
  have h := Step.beta 1 ⟨1, 0⟩ ⟨1, 0⟩ (.base 0) (.var 0) (.var 0) ⟨0, 0⟩ (by decide)
  have hdeg : (⟨0, 0⟩ : Bidegree) + rhat 1 * (⟨1, 0⟩ : Bidegree) + Bidegree.onePos =
      (⟨1, 0⟩ : Bidegree) + 1 * (⟨1, 0⟩ : Bidegree) := by decide
  rw [← hdeg]
  simpa [lam_body, ce_g, Term.subst0, Term.subst, rhat, deltaBeta, tickAmount] using h

theorem lam_term_no_lean_step : ∀ t' d', ¬ Step lam_term ⟨1, 0⟩ t' d' := by
  intro t' d' h
  unfold lam_term lam_body at h
  cases h with
  | congLam _ _ _ _ _ _ _ hbody _ =>
      cases hbody

/-!
  3. `Step.inv_cancel_r` unrestricted `p` parameter:
     A well-typed `comp 4 φ (inv 4 φ)` where `φ : Hom^4(c₀, c₁)` steps to `.tick 1 (.refl 4 c₉₉₉)`!
-/
private theorem refl_999_not_hom0 {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) :
    t = .refl 4 (.const 999) → ∀ A0, T = .hom 4 A0 (.const 0) (.const 0) → False := by
  induction h with
  | refl =>
      intro ht A0 hT
      cases ht
      cases hT
  | weaken0 _ _ _ _ _ _ _ _ _ _ ht' ih =>
      intro ht A0 hT
      subst ht'
      rcases shift_eq_refl_imp ht with ⟨p0, rfl, hp0⟩
      have hp0_eq := shift_eq_const_imp hp0
      subst hp0_eq
      rcases ty_shift_eq_hom_imp hT with ⟨A1, q1, q2, rfl, _, hq1, hq2⟩
      have hq1_eq := shift_eq_const_imp hq1
      have hq2_eq := shift_eq_const_imp hq2
      subst hq1_eq; subst hq2_eq
      exact ih rfl A1 rfl
  | _ => intro ht _ _; cases ht

private theorem tick_refl_999_not_hom0 {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d₀ : Bidegree}
    (hd : DHasType μ Γ t T d₀) :
    t = .tick 1 (.refl 4 (.const 999)) →
    ∀ A0, T = .hom 4 A0 (.const 0) (.const 0) → False := by
  induction hd with
  | tick _ _ _ _ _ _ hsub =>
      intro ht A0 hT
      cases ht
      exact refl_999_not_hom0 hsub rfl A0 hT
  | weaken0 _ _ _ _ _ _ _ _ _ _ ht' ih =>
      intro ht A0 hT
      subst ht'
      rcases shift_eq_tick_imp ht with ⟨u0, rfl, hu0⟩
      rcases shift_eq_refl_imp hu0 with ⟨p0, rfl, hp0⟩
      have hp0_eq := shift_eq_const_imp hp0
      subst hp0_eq
      rcases ty_shift_eq_hom_imp hT with ⟨A1, q1, q2, rfl, _, hq1, hq2⟩
      have hq1_eq := shift_eq_const_imp hq1
      have hq2_eq := shift_eq_const_imp hq2
      subst hq1_eq; subst hq2_eq
      exact ih rfl A1 rfl
  | _ => intro ht _ _; cases ht

theorem inv_cancel_wrong_p_step :
    let phi : Term := .cell 4 (.base 0) (.const 0) (.const 1) 0
    DHasType .runtime [] (.comp 4 phi (.inv 4 phi)) (.hom 4 (.base 0) (.const 0) (.const 0)) ⟨1, 0⟩ ∧
    Step (.comp 4 phi (.inv 4 phi)) ⟨1, 0⟩ (.tick 1 (.refl 4 (.const 999))) ⟨0, 1⟩ ∧
    (∀ μ Γ d, ¬ DHasType μ Γ (.tick 1 (.refl 4 (.const 999)))
      (.hom 4 (.base 0) (.const 0) (.const 0)) d) := by
  intro phi
  have hphi : DHasType .runtime [] phi (.hom 4 (.base 0) (.const 0) (.const 1)) ⟨0, 0⟩ :=
    DHasType.cell .runtime [] 4 (.base 0) (.const 0) (.const 1) 0 1 0
      (by decide) (by simp [Ty.Scoped])
      (DHasType.const .erased 0 0) (DHasType.const .erased 0 1)
      Ctx.isZero_nil (by simp [deltaMin]) (by simp [deltaMin])
  have hinv : DHasType .runtime [] (.inv 4 phi) (.hom 4 (.base 0) (.const 1) (.const 0)) ⟨0, 0⟩ :=
    DHasType.inv .runtime [] 4 (.base 0) (.const 0) (.const 1) phi ⟨0, 0⟩
      (by decide) Ctx.isZero_nil hphi
  have hcomp : DHasType .runtime [] (.comp 4 phi (.inv 4 phi))
      (.hom 4 (.base 0) (.const 0) (.const 0)) ⟨1, 0⟩ := by
    have h := DHasType.comp .runtime [] [] [] 4 (.base 0) (.const 0) (.const 1) (.const 0)
      phi (.inv 4 phi) ⟨0, 0⟩ ⟨0, 0⟩ (by decide) hphi hinv CtxAdd.nil
    simpa [Bidegree.add_def, Bidegree.onePos_def] using h
  have hstep : Step (.comp 4 phi (.inv 4 phi)) ⟨1, 0⟩ (.tick 1 (.refl 4 (.const 999))) ⟨0, 1⟩ := by
    have hs := Step.inv_cancel_r 4 phi (.const 999) ⟨0, 0⟩ (by decide)
    simpa [Bidegree.add_def, Bidegree.onePos_def, Bidegree.shift_def] using hs
  refine ⟨hcomp, hstep, ?_⟩
  intro μ Γ d hbad
  exact tick_refl_999_not_hom0 hbad rfl (.base 0) rfl


end QCDTT.Limits.SmBoundary
