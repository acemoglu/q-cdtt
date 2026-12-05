import LeanProof.QCDTT

namespace QCDTT
namespace Gap

open DStress

/-! ## (a) `lem:aux-t3-typing` for arbitrary crystal endpoints -/

/-- `φ₄ = cell⁴_{A,p,q}(3)` and `T₃ = comp₄(φ₄, inv₄ φ₄)` for crystal endpoints
`p @ ⟨0,dp⟩`, `q @ ⟨0,dq⟩` with `dp ≤ dq` in any zero context. -/
theorem aux_t3_typing_gen {μ : Mode} {Γ : Ctx} {A : Ty} {p q : Term} {dp dq : Nat}
    (hz : Ctx.isZero Γ) (hA : Ty.Scoped Γ.length A)
    (hp : DHasType Mode.erased Γ p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased Γ q A ⟨0, dq⟩)
    (hpq : dp ≤ dq) :
    DHasType μ Γ (.cell 4 A p q 3) (.hom 4 A p q) ⟨0, 3⟩ ∧
    DHasType μ Γ (.comp 4 (.cell 4 A p q 3) (.inv 4 (.cell 4 A p q 3)))
      (.hom 4 A p p) ⟨1, 6⟩ := by
  have hdm : deltaMin 4 = 0 := deltaMin_ge4 (by decide)
  have hφ : DHasType μ Γ (.cell 4 A p q 3) (.hom 4 A p q) ⟨0, 3⟩ :=
    DHasType.cell μ Γ 4 A p q dp dq 3 (by decide) hA hp hq hz
      (by rw [hdm]; decide) (by rw [hdm]; omega)
  have hinv := DHasType.inv μ Γ 4 A p q _ ⟨0, 3⟩ (by decide) hz hφ
  have hcomp := DHasType.comp μ Γ Γ Γ 4 A p q p _ _ ⟨0, 3⟩ ⟨0, 3⟩ (by decide) hφ hinv
    (DerivedCells.ctxAdd_of_isZero_dep hz)
  have e : (⟨0, 3⟩ : Bidegree) + ⟨0, 3⟩ + Bidegree.onePos = ⟨1, 6⟩ := by decide
  rw [e] at hcomp
  exact ⟨hφ, hcomp⟩

/-- The paper's literal form: empty context, runtime mode. -/
theorem aux_t3_typing {A : Ty} {p q : Term} {dp dq : Nat}
    (hA : Ty.Scoped 0 A)
    (hp : DHasType Mode.erased [] p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased [] q A ⟨0, dq⟩)
    (hpq : dp ≤ dq) :
    DHasType Mode.runtime [] (.cell 4 A p q 3) (.hom 4 A p q) ⟨0, 3⟩ ∧
    DHasType Mode.runtime [] (.comp 4 (.cell 4 A p q 3) (.inv 4 (.cell 4 A p q 3)))
      (.hom 4 A p p) ⟨1, 6⟩ :=
  aux_t3_typing_gen (Γ := []) trivial hA hp hq hpq

/-- Concrete cancellation for arbitrary crystal endpoints:
`T₃ @ ⟨1,6⟩ ▹₁ tick 7 (refl₄ p) @ ⟨0,7⟩`, contractum typed. -/
theorem T3_cancel_gen {μ : Mode} {Γ : Ctx} {A : Ty} {p q : Term} {dp dq : Nat}
    (hz : Ctx.isZero Γ) (hA : Ty.Scoped Γ.length A)
    (hp : DHasType Mode.erased Γ p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased Γ q A ⟨0, dq⟩)
    (hpq : dp ≤ dq) :
    Step (.comp 4 (.cell 4 A p q 3) (.inv 4 (.cell 4 A p q 3))) ⟨1, 6⟩
      (.tick 7 (.refl 4 p)) ⟨0, 7⟩ ∧
    DHasType μ Γ (.tick 7 (.refl 4 p)) (.hom 4 A p p) ⟨0, 7⟩ := by
  have hφ := (aux_t3_typing_gen (μ := μ) hz hA hp hq hpq).1
  have h := DStress.T3_general (by decide) hz hA hp hφ
  exact ⟨h.2.1, h.2.2⟩

/-! ## (b) `prop:t3`: direct vs. congruent cancellation -/

private theorem step_budget_le {t t' : Term} {d : Bidegree} {Δ : Nat}
    (hs : Step t d t' (Bidegree.shift Δ d)) : Δ ≤ d.pos := by
  obtain ⟨Δ', _, h2, hsh⟩ := step_is_shift hs
  have : Δ = Δ' := shift_neg_inj hsh
  omega

private theorem shift_comp_left {Δ : Nat} {d e : Bidegree} (h : Δ ≤ d.pos) :
    Bidegree.shift Δ d + e + Bidegree.onePos =
      Bidegree.shift Δ (d + e + Bidegree.onePos) := by
  rw [Bidegree.shift_add_left Δ d e h,
    Bidegree.shift_add_left Δ (d + e) Bidegree.onePos
      (by simp only [Bidegree.add_def]; omega)]

private theorem shift_comp_right {Δ : Nat} {d e : Bidegree} (h : Δ ≤ d.pos) :
    e + Bidegree.shift Δ d + Bidegree.onePos =
      Bidegree.shift Δ (e + d + Bidegree.onePos) := by
  rw [Bidegree.shift_add_right Δ e d h,
    Bidegree.shift_add_left Δ (e + d) Bidegree.onePos
      (by simp only [Bidegree.add_def]; omega)]

/-- Cong-Cell at `E[-] = comp k (-) X`, lifted to sequences. -/
theorem BSteps.liftCompL (k : Nat) (X : Term) (e : Bidegree)
    {φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps φ d φ' d' n σ) :
    BSteps (.comp k φ X) (d + e + Bidegree.onePos) (.comp k φ' X)
      (d' + e + Bidegree.onePos) n σ := by
  induction h with
  | nil t d => exact BSteps.nil _ _
  | @cons t t' t'' d d'' n σ Δ hs _ ih =>
      have hΔ := step_budget_le hs
      have hstep := Step.congCompL k t t' X d e Δ hs
        (by simp only [Bidegree.add_def, Bidegree.onePos_def]; omega)
      rw [shift_comp_left hΔ] at ih
      exact BSteps.cons Δ hstep ih

/-- Cong-Cell at `E[-] = inv k (-)`, lifted to sequences. -/
theorem BSteps.liftInv (k : Nat) {φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps φ d φ' d' n σ) :
    BSteps (.inv k φ) d (.inv k φ') d' n σ := by
  induction h with
  | nil t d => exact BSteps.nil _ _
  | @cons t t' t'' d d'' n σ Δ hs _ ih =>
      exact BSteps.cons Δ (Step.congInv k t t' d Δ hs (step_budget_le hs)) ih

/-- Cong-Cell at `E[-] = comp k X (-)`, lifted to sequences. -/
theorem BSteps.liftCompR (k : Nat) (X : Term) (e : Bidegree)
    {φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps φ d φ' d' n σ) :
    BSteps (.comp k X φ) (e + d + Bidegree.onePos) (.comp k X φ')
      (e + d' + Bidegree.onePos) n σ := by
  induction h with
  | nil t d => exact BSteps.nil _ _
  | @cons t t' t'' d d'' n σ Δ hs _ ih =>
      have hΔ := step_budget_le hs
      have hstep := Step.congCompR k X t t' e d Δ hs
        (by simp only [Bidegree.add_def, Bidegree.onePos_def]; omega)
      rw [shift_comp_right hΔ] at ih
      exact BSteps.cons Δ hstep ih

/-- A reduction sequence every state of which (endpoints included) is typed at `T`. -/
inductive TBSteps (μ : Mode) (Γ : Ctx) (T : Ty) :
    Term → Bidegree → Term → Bidegree → Nat → Nat → Prop where
  | nil {t : Term} {d : Bidegree} : DHasType μ Γ t T d → TBSteps μ Γ T t d t d 0 0
  | cons {t t' t'' : Term} {d d'' : Bidegree} {n σ : Nat} (Δ : Nat) :
      DHasType μ Γ t T d →
      Step t d t' (Bidegree.shift Δ d) →
      TBSteps μ Γ T t' (Bidegree.shift Δ d) t'' d'' n σ →
      TBSteps μ Γ T t d t'' d'' (n + 1) (Δ + σ)

theorem TBSteps.toBSteps {μ : Mode} {Γ : Ctx} {T : Ty} {t t' : Term} {d d' : Bidegree}
    {n σ : Nat} (h : TBSteps μ Γ T t d t' d' n σ) : BSteps t d t' d' n σ := by
  induction h with
  | nil _ => exact BSteps.nil _ _
  | cons Δ _ hs _ ih => exact BSteps.cons Δ hs ih

theorem TBSteps.typed_last {μ : Mode} {Γ : Ctx} {T : Ty} {t t' : Term} {d d' : Bidegree}
    {n σ : Nat} (h : TBSteps μ Γ T t d t' d' n σ) : DHasType μ Γ t' T d' := by
  induction h with
  | nil ht => exact ht
  | cons _ _ _ _ ih => exact ih

theorem TBSteps.typed_first {μ : Mode} {Γ : Ctx} {T : Ty} {t t' : Term} {d d' : Bidegree}
    {n σ : Nat} (h : TBSteps μ Γ T t d t' d' n σ) : DHasType μ Γ t T d := by
  cases h with
  | nil ht => exact ht
  | cons _ ht _ _ => exact ht

theorem TBSteps.trans {μ : Mode} {Γ : Ctx} {T : Ty} {t t' t'' : Term}
    {d d' d'' : Bidegree} {n₁ n₂ σ₁ σ₂ : Nat}
    (h₁ : TBSteps μ Γ T t d t' d' n₁ σ₁) (h₂ : TBSteps μ Γ T t' d' t'' d'' n₂ σ₂) :
    TBSteps μ Γ T t d t'' d'' (n₁ + n₂) (σ₁ + σ₂) := by
  induction h₁ generalizing n₂ σ₂ with
  | nil _ => simpa using h₂
  | @cons _ _ _ _ _ n σ Δ ht hs _ ih =>
      have h := TBSteps.cons Δ ht hs (ih h₂)
      have e1 : n + 1 + n₂ = n + n₂ + 1 := by omega
      have e2 : Δ + σ + σ₂ = Δ + (σ + σ₂) := by omega
      rw [e1, e2]
      exact h

theorem TBSteps.liftCompL {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q w X : Term}
    {e : Bidegree} (hk : 1 ≤ k) (hz : Ctx.isZero Γ)
    (hX : DHasType μ Γ X (.hom k A q w) e)
    {φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : TBSteps μ Γ (.hom k A p q) φ d φ' d' n σ) :
    TBSteps μ Γ (.hom k A p w) (.comp k φ X) (d + e + Bidegree.onePos) (.comp k φ' X)
      (d' + e + Bidegree.onePos) n σ := by
  have hadd := DerivedCells.ctxAdd_of_isZero_dep hz
  induction h with
  | nil ht => exact TBSteps.nil (DHasType.comp μ Γ Γ Γ k A p q w _ X _ e hk ht hX hadd)
  | @cons t t' t'' d d'' n σ Δ ht hs _ ih =>
      have hΔ := step_budget_le hs
      have hstep := Step.congCompL k t t' X d e Δ hs
        (by simp only [Bidegree.add_def, Bidegree.onePos_def]; omega)
      rw [shift_comp_left hΔ] at ih
      exact TBSteps.cons Δ (DHasType.comp μ Γ Γ Γ k A p q w _ X _ e hk ht hX hadd) hstep ih

theorem TBSteps.liftInv {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q : Term}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    {φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : TBSteps μ Γ (.hom k A p q) φ d φ' d' n σ) :
    TBSteps μ Γ (.hom k A q p) (.inv k φ) d (.inv k φ') d' n σ := by
  induction h with
  | nil ht => exact TBSteps.nil (DHasType.inv μ Γ k A p q _ _ hk hz ht)
  | @cons t t' t'' d d'' n σ Δ ht hs _ ih =>
      exact TBSteps.cons Δ (DHasType.inv μ Γ k A p q _ _ hk hz ht)
        (Step.congInv k t t' d Δ hs (step_budget_le hs)) ih

theorem TBSteps.liftCompR {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q w X : Term}
    {e : Bidegree} (hk : 1 ≤ k) (hz : Ctx.isZero Γ)
    (hX : DHasType μ Γ X (.hom k A p q) e)
    {φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : TBSteps μ Γ (.hom k A q w) φ d φ' d' n σ) :
    TBSteps μ Γ (.hom k A p w) (.comp k X φ) (e + d + Bidegree.onePos) (.comp k X φ')
      (e + d' + Bidegree.onePos) n σ := by
  have hadd := DerivedCells.ctxAdd_of_isZero_dep hz
  induction h with
  | nil ht => exact TBSteps.nil (DHasType.comp μ Γ Γ Γ k A p q w X _ e _ hk hX ht hadd)
  | @cons t t' t'' d d'' n σ Δ ht hs _ ih =>
      have hΔ := step_budget_le hs
      have hstep := Step.congCompR k X t t' e d Δ hs
        (by simp only [Bidegree.add_def, Bidegree.onePos_def]; omega)
      rw [shift_comp_right hΔ] at ih
      exact TBSteps.cons Δ (DHasType.comp μ Γ Γ Γ k A p q w X _ e _ hk hX ht hadd) hstep ih

/-- **`prop:t3`, untyped core.** If `φ @ d` normalises by a sequence of `n` steps
(total budget `σ`) to a crystal `φ' @ d'` (`d'⁺ = 0`), then `σ = d⁺`,
`d' = ⟨0, d⁺+d⁻⟩`, and both routes from `comp k φ (inv k φ) @ d+d+⟨1,0⟩`
end at `tick (2(d⁺+d⁻)+1) (refl k p) @ ⟨0, 2(d⁺+d⁻)+1⟩`:
* direct: one `Inv-Cancel-R` step of budget `2d⁺+1`;
* congruent: left arm (`n` steps, budget `d⁺`), right arm under `inv`
  (`n` steps, budget `d⁺`), then crystal `Inv-Cancel-R` (budget `1`);
  in total `2n+1` steps of budget `2d⁺+1`. -/
theorem t3_routes_converge {k : Nat} {p φ φ' : Term} {d d' : Bidegree} {n σ : Nat}
    (hk : 4 ≤ k) (hseq : BSteps φ d φ' d' n σ) (hcr : d'.pos = 0) :
    σ = d.pos ∧ d' = ⟨0, d.pos + d.neg⟩ ∧
    Step (.comp k φ (.inv k φ)) (d + d + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ ∧
    BSteps (.comp k φ (.inv k φ)) (d + d + Bidegree.onePos)
      (.comp k φ' (.inv k φ)) (d' + d + Bidegree.onePos) n d.pos ∧
    BSteps (.comp k φ' (.inv k φ)) (d' + d + Bidegree.onePos)
      (.comp k φ' (.inv k φ')) (d' + d' + Bidegree.onePos) n d.pos ∧
    Step (.comp k φ' (.inv k φ')) (d' + d' + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ ∧
    BSteps (.comp k φ (.inv k φ)) (d + d + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩
      (2 * n + 1) (2 * d.pos + 1) := by
  have hσ : σ = d.pos := BSteps.crystal_budget hseq hcr
  subst hσ
  have hd' : d' = ⟨0, d.pos + d.neg⟩ := by
    rw [hseq.eq_shift]
    apply Bidegree.ext <;> simp only [Bidegree.shift_def] <;> omega
  have hL := BSteps.liftCompL k (.inv k φ) d hseq
  have hR := BSteps.liftCompR k φ' d' (BSteps.liftInv k hseq)
  have hD : Step (.comp k φ (.inv k φ)) (d + d + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
    have h := Step.inv_cancel_r k φ p d hk
    have e : Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos) =
        ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
      apply Bidegree.ext <;>
        simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
    rw [e] at h
    exact h
  have hC : Step (.comp k φ' (.inv k φ')) (d' + d' + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
    have h := Step.inv_cancel_r k φ' p d' hk
    have e1 : 2 * (d'.pos + d'.neg) + 1 = 2 * (d.pos + d.neg) + 1 := by
      rw [hd']; simp
    have e2 : Bidegree.shift (2 * d'.pos + 1) (d' + d' + Bidegree.onePos) =
        ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
      rw [hd']
      apply Bidegree.ext <;>
        simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
    rw [e1, e2] at h
    exact h
  have hCs : BSteps (.comp k φ' (.inv k φ')) (d' + d' + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ 1 1 := by
    have e : (⟨0, 2 * (d.pos + d.neg) + 1⟩ : Bidegree) =
        Bidegree.shift 1 (d' + d' + Bidegree.onePos) := by
      rw [hd']
      apply Bidegree.ext <;>
        simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega
    exact BSteps.cons_eq (n := 0) (σ := 0) 1 hC e (BSteps.nil _ _)
  have hall := BSteps.trans (BSteps.trans hL hR) hCs
  have e1 : n + n + 1 = 2 * n + 1 := by omega
  have e2 : d.pos + d.pos + 1 = 2 * d.pos + 1 := by omega
  rw [e1, e2] at hall
  exact ⟨rfl, hd', hD, hL, hR, hC, hall⟩

/-- **`prop:t3`, typed form.** Additionally assume the arm's normalising sequence is
typed at every state (`TBSteps`, i.e. the arm instance of `thm:sm-typing`), in a zero
context with `p` a crystal endpoint. Then every state of the congruent route is typed at
`Hom^k_A(p,p)`, the direct route starts and ends typed, and both routes reach the same
syntactic residual at the same bidegree. -/
theorem t3_routes_converge_typed {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty}
    {p q φ φ' : Term} {d d' : Bidegree} {n σ : Nat} {dp : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ) (hA : Ty.Scoped Γ.length A)
    (hp : DHasType Mode.erased Γ p A ⟨0, dp⟩)
    (hseq : TBSteps μ Γ (.hom k A p q) φ d φ' d' n σ) (hcr : d'.pos = 0) :
    σ = d.pos ∧ d' = ⟨0, d.pos + d.neg⟩ ∧
    -- direct route
    Step (.comp k φ (.inv k φ)) (d + d + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ ∧
    -- congruent route, all states typed
    TBSteps μ Γ (.hom k A p p) (.comp k φ (.inv k φ)) (d + d + Bidegree.onePos)
      (.comp k φ' (.inv k φ')) (d' + d' + Bidegree.onePos) (2 * n) (2 * d.pos) ∧
    Step (.comp k φ' (.inv k φ')) (d' + d' + Bidegree.onePos)
      (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) ⟨0, 2 * (d.pos + d.neg) + 1⟩ ∧
    -- common residual, typed
    DHasType μ Γ (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) (.hom k A p p)
      ⟨0, 2 * (d.pos + d.neg) + 1⟩ := by
  obtain ⟨hσ, hd', hD, _, _, hC, _⟩ :=
    t3_routes_converge (p := p) hk hseq.toBSteps hcr
  subst hσ
  have hk1 : 1 ≤ k := by omega
  have hφ := hseq.typed_first
  have hinvφ := DHasType.inv μ Γ k A p q φ d hk hz hφ
  have hL := TBSteps.liftCompL hk1 hz hinvφ hseq
  have hR := TBSteps.liftCompR hk1 hz hseq.typed_last (TBSteps.liftInv hk hz hseq)
  have hall := TBSteps.trans hL hR
  have e1 : n + n = 2 * n := by omega
  have e2 : d.pos + d.pos = 2 * d.pos := by omega
  rw [e1, e2] at hall
  exact ⟨rfl, hd', hD, hall, hC, (DStress.T3_general hk hz hA hp hφ).2.2⟩

/-! ## (c) `prop:t1-cbn` -/

/-- `d^out(2, ⟨1,1⟩, 0) = ⟨0,5⟩`. -/
theorem T1_degFinal : degFinal 2 ⟨1, 1⟩ ⟨0, 0⟩ = ⟨0, 5⟩ := by decide

/-- `c = const 1` has no step. -/
theorem const_no_step (n : Nat) {d d' : Bidegree} {t' : Term} :
    ¬ Step (.const n) d t' d' := by
  intro h
  cases h

/-- `tick 1 c` has no step. -/
theorem tick_c_no_step {d d' : Bidegree} {t' : Term} :
    ¬ Step (.tick 1 c) d t' d' := by
  intro h
  cases h with
  | congTick _ _ _ _ _ hs _ => exact const_no_step 1 hs

/-- `T1_nf = tick 1 (tick 1 c ⊗ tick 1 c)` is a normal form. -/
theorem pair_tick_c_no_step {d d' : Bidegree} {t' : Term} :
    ¬ Step (.pair (.tick 1 c) (.tick 1 c)) d t' d' := by
  intro h
  cases h with
  | congPairL _ _ _ _ _ _ h1 _ => exact tick_c_no_step h1
  | congPairR _ _ _ _ _ _ h2 _ => exact tick_c_no_step h2

theorem T1_nf_normal {d d' : Bidegree} {t' : Term} : ¬ Step T1_nf d t' d' := by
  intro h
  cases h with
  | congTick _ _ _ _ _ hs _ => exact pair_tick_c_no_step hs

/-- **`prop:t1-cbn`.** Both CbN orders (left component first, right component first)
take `T₁ @ ⟨3,2⟩` in three single-budget steps to the syntactic term `T1_nf @ ⟨0,5⟩`,
`⟨0,5⟩ = d^out(2,⟨1,1⟩,0)`, `T1_nf` is typed there, and no step leaves `T1_nf`. -/
theorem T1_both_paths_nf :
    BSteps T1 ⟨3, 2⟩ T1_nf ⟨0, 5⟩ 3 3 ∧
    -- left-first path
    (Step T1 ⟨3, 2⟩ (.tick 1 (.pair inner inner)) ⟨2, 3⟩ ∧
     Step (.tick 1 (.pair inner inner)) ⟨2, 3⟩ (.tick 1 (.pair (.tick 1 c) inner)) ⟨1, 4⟩ ∧
     Step (.tick 1 (.pair (.tick 1 c) inner)) ⟨1, 4⟩ T1_nf ⟨0, 5⟩) ∧
    -- right-first path
    (Step T1 ⟨3, 2⟩ (.tick 1 (.pair inner inner)) ⟨2, 3⟩ ∧
     Step (.tick 1 (.pair inner inner)) ⟨2, 3⟩ (.tick 1 (.pair inner (.tick 1 c))) ⟨1, 4⟩ ∧
     Step (.tick 1 (.pair inner (.tick 1 c))) ⟨1, 4⟩ T1_nf ⟨0, 5⟩) ∧
    degFinal 2 ⟨1, 1⟩ ⟨0, 0⟩ = ⟨0, 5⟩ ∧
    DHasType Mode.runtime [] T1_nf TA ⟨0, 5⟩ ∧
    (∀ d d' t', ¬ Step T1_nf d t' d') := by
  have hL : BSteps T1 ⟨3, 2⟩ T1_nf ⟨0, 5⟩ 3 3 :=
    BSteps.cons_eq 1 T1_CbN_1 (by decide)
      (BSteps.cons_eq 1 T1_CbN_2 (by decide)
        (BSteps.cons_eq (n := 0) (σ := 0) 1 T1_CbN_3 (by decide) (BSteps.nil _ _)))
  exact ⟨hL, ⟨T1_CbN_1, T1_CbN_2, T1_CbN_3⟩, ⟨T1_CbN_1, T1_CbN_2', T1_CbN_3'⟩,
    T1_degFinal, T1_nf_typed, fun _ _ _ => T1_nf_normal⟩

/-- The right-first path as a `BSteps` with the same endpoints and budget. -/
theorem T1_right_first_steps : BSteps T1 ⟨3, 2⟩ T1_nf ⟨0, 5⟩ 3 3 :=
  BSteps.cons_eq 1 T1_CbN_1 (by decide)
    (BSteps.cons_eq 1 T1_CbN_2' (by decide)
      (BSteps.cons_eq (n := 0) (σ := 0) 1 T1_CbN_3' (by decide) (BSteps.nil _ _)))

end Gap
end QCDTT

#print axioms QCDTT.Gap.aux_t3_typing_gen
#print axioms QCDTT.Gap.aux_t3_typing
#print axioms QCDTT.Gap.T3_cancel_gen
#print axioms QCDTT.Gap.t3_routes_converge
#print axioms QCDTT.Gap.t3_routes_converge_typed
#print axioms QCDTT.Gap.T1_degFinal
#print axioms QCDTT.Gap.T1_nf_normal
#print axioms QCDTT.Gap.T1_both_paths_nf
#print axioms QCDTT.Gap.T1_right_first_steps
