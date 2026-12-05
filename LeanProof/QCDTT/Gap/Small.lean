import LeanProof.QCDTT

namespace QCDTT
namespace Gap

/-! ## (1) `lem:aux-shift-subst`(ii), term version -/

/-- `(↑^{k+1} E)[↑^k a / k] = ↑^k E` for terms. -/
theorem Term.shiftN_subst_cancel (k : Nat) (a E : Term) :
    Term.subst k (Term.shiftN k a) (Term.shiftN (k + 1) E) = Term.shiftN k E := by
  have h := Term.shiftN_subst_comm k 0 a (Term.shift 0 E)
  rw [Nat.zero_add, Term.subst_shift_cancel E 0 a] at h
  have h2 : Term.shiftN k (Term.shift 0 E) = Term.shiftN (k + 1) E :=
    (Term.shiftN_add k 1 E).symm
  rw [h2] at h
  exact h

/-- Type version (restated from `Ty.subst_shiftN_cancel`). -/
theorem Ty.shiftN_subst_cancel (k : Nat) (a : Term) (A : Ty) :
    Ty.subst k (Term.shiftN k a) (Ty.shiftN (k + 1) A) = Ty.shiftN k A :=
  QCDTT.Ty.subst_shiftN_cancel k a A

#print axioms Term.shiftN_subst_cancel

/-! ## (2) `lem:aux-step-budget`(ii)(e),(f),(g) -/

open Bidegree in
/-- (e) first identity: `⟨d⁺, d⁻+m+1⟩ = 𝒮₁((d + ⟨0,m⟩) + ⟨1,0⟩)`. -/
theorem step_budget_e1 (d : Bidegree) (m : Nat) :
    (⟨d.pos, d.neg + m + 1⟩ : Bidegree) =
      Bidegree.shift 1 ((d + ⟨0, m⟩) + Bidegree.onePos) := by
  apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega

/-- (e) second identity, for `Δ ≤ d⁺` (both equalities; the second holds unconditionally,
the first is the paper's literal form). -/
theorem step_budget_e2 (d : Bidegree) (m Δ : Nat) (_hΔ : Δ ≤ d.pos) :
    (⟨(Bidegree.shift Δ d).pos, (Bidegree.shift Δ d).neg + m + 1⟩ : Bidegree) =
      Bidegree.shift 1 (Bidegree.shift Δ d + ⟨0, m⟩ + Bidegree.onePos) ∧
    Bidegree.shift 1 (Bidegree.shift Δ d + ⟨0, m⟩ + Bidegree.onePos) =
      Bidegree.shift 1
        (Bidegree.shift Δ (⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos) := by
  constructor <;> apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega

/-- (e) packaged. -/
theorem step_budget_e (d : Bidegree) (m Δ : Nat) (hΔ : Δ ≤ d.pos) :
    (⟨d.pos, d.neg + m + 1⟩ : Bidegree) =
      Bidegree.shift 1 ((d + ⟨0, m⟩) + Bidegree.onePos) ∧
    (⟨(Bidegree.shift Δ d).pos, (Bidegree.shift Δ d).neg + m + 1⟩ : Bidegree) =
      Bidegree.shift 1 (Bidegree.shift Δ d + ⟨0, m⟩ + Bidegree.onePos) ∧
    Bidegree.shift 1 (Bidegree.shift Δ d + ⟨0, m⟩ + Bidegree.onePos) =
      Bidegree.shift 1
        (Bidegree.shift Δ (⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos) :=
  ⟨step_budget_e1 d m, (step_budget_e2 d m Δ hΔ).1, (step_budget_e2 d m Δ hΔ).2⟩

/-- (f) unit contraction shifts. -/
theorem step_budget_f (d : Bidegree) (m : Nat) :
    (⟨d.pos, d.neg + m + 1⟩ : Bidegree) =
      Bidegree.shift 1 (⟨0, m⟩ + d + Bidegree.onePos) ∧
    Bidegree.shift 1 (⟨0, m⟩ + d + Bidegree.onePos) =
      Bidegree.shift 1 (d + ⟨0, m⟩ + Bidegree.onePos) := by
  constructor <;> apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega

/-- (g) groupoid cancellation shift: `⟨0, 2(d⁺+d⁻)+1⟩ = 𝒮_{2d⁺+1}(d + d + ⟨1,0⟩)`. -/
theorem step_budget_g (d : Bidegree) :
    (⟨0, 2 * (d.pos + d.neg) + 1⟩ : Bidegree) =
      Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos) := by
  apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega

#print axioms step_budget_e
#print axioms step_budget_f
#print axioms step_budget_g

/-! ## (3) `lem:aux-ctx-add`(iii): uniqueness of the telescope splitting -/

/-- Uniqueness of the splitting of `Γ₁`, `Γ₂` along a fixed split `X ++ x :: Y` of the sum:
positions are determined by `|X|`. -/
theorem ctx_split_unique {u : Nat} {P Q X Y : Ctx} {r : Nat} {A : Ty} {d : Bidegree}
    (h : CtxAddU u P Q (X ++ ⟨r, A, d⟩ :: Y))
    {Xp Xq Yp Yq Xp' Xq' Yp' Yq' : Ctx} {p q p' q' : Nat}
    (hP : P = Xp ++ ⟨p, A, d⟩ :: Yp) (hQ : Q = Xq ++ ⟨q, A, d⟩ :: Yq)
    (hP' : P = Xp' ++ ⟨p', A, d⟩ :: Yp') (hQ' : Q = Xq' ++ ⟨q', A, d⟩ :: Yq')
    (hlen : Xp.length = X.length ∧ Xq.length = X.length ∧
            Xp'.length = X.length ∧ Xq'.length = X.length) :
    Xp = Xp' ∧ Yp = Yp' ∧ p = p' ∧ Xq = Xq' ∧ Yq = Yq' ∧ q = q' := by
  have _ := h
  obtain ⟨h1, h2, h3, h4⟩ := hlen
  have e1 : Xp ++ ⟨p, A, d⟩ :: Yp = Xp' ++ ⟨p', A, d⟩ :: Yp' := hP.symm.trans hP'
  have e2 : Xq ++ ⟨q, A, d⟩ :: Yq = Xq' ++ ⟨q', A, d⟩ :: Yq' := hQ.symm.trans hQ'
  obtain ⟨a1, a2⟩ := List.append_inj e1 (h1.trans h3.symm)
  obtain ⟨b1, b2⟩ := List.append_inj e2 (h2.trans h4.symm)
  simp only [List.cons.injEq, CtxEntry.mk.injEq] at a2 b2
  obtain ⟨⟨hp, _, _⟩, hyp⟩ := a2
  obtain ⟨⟨hq, _, _⟩, hyq⟩ := b2
  exact ⟨a1, hyp, hp, b1, hyq, hq⟩

/-- Cancellation form: for a positive scalar the second summand is determined by the first and
the sum. (False for `u = 0`: `Θ` is then unconstrained.) -/
theorem ctx_split_unique_right {u : Nat} (hu : 1 ≤ u) {Y Θ Θ' Γ Γ' : Ctx}
    (h : CtxAddU u Y Θ Γ) (h' : CtxAddU u Y Θ' Γ') (hΓ : Γ = Γ') : Θ = Θ' := by
  induction h generalizing Θ' Γ' with
  | nil => cases h'; rfl
  | cons _ ih =>
      cases h' with
      | cons h'' =>
          simp only [List.cons.injEq, CtxEntry.mk.injEq] at hΓ
          obtain ⟨⟨hpq, _, _⟩, hrest⟩ := hΓ
          have : _ = _ := Nat.eq_of_mul_eq_mul_left hu (Nat.add_left_cancel hpq)
          rw [ih h'' hrest, this]

/-- The hypothesis `1 ≤ u` in `ctx_split_unique_right` is necessary. -/
theorem ctx_split_unique_right_fails_zero :
    ∃ (Y Θ Θ' Γ : Ctx), CtxAddU 0 Y Θ Γ ∧ CtxAddU 0 Y Θ' Γ ∧ Θ ≠ Θ' := by
  refine ⟨[⟨1, .univ 0, ⟨0, 0⟩⟩], [⟨0, .univ 0, ⟨0, 0⟩⟩], [⟨1, .univ 0, ⟨0, 0⟩⟩],
    [⟨1, .univ 0, ⟨0, 0⟩⟩], ?_, ?_, ?_⟩
  · have := CtxAddU.cons (u := 0) (p := 1) (q := 0) (A := .univ 0) (d := ⟨0, 0⟩) CtxAddU.nil
    simpa using this
  · have := CtxAddU.cons (u := 0) (p := 1) (q := 1) (A := .univ 0) (d := ⟨0, 0⟩) CtxAddU.nil
    simpa using this
  · intro h
    simp only [List.cons.injEq, CtxEntry.mk.injEq] at h
    omega

#print axioms ctx_split_unique
#print axioms ctx_split_unique_right
#print axioms ctx_split_unique_right_fails_zero

/-! ## (4) `lem:aux-monus`(b) -/

theorem monus_add_comm_le (a b c : Nat) (h : b ≤ a) : (a - b) + c = (a + c) - b := by
  omega

/-! ## (5) `def:bidegree`: semimodule law -/

theorem Bidegree.smul_smul (k l : Nat) (d : Bidegree) :
    (k * l) * d = k * (l * d) := by
  cases d
  simp only [Bidegree.smul_def, Nat.mul_assoc]

/-! ## (6) `lem:mass-shift`(iv): scalar compatibility, unconditional -/

theorem Bidegree.smul_shift' (k Δ : Nat) (d : Bidegree) :
    k * Bidegree.shift Δ d = Bidegree.shift (k * Δ) (k * d) := by
  apply Bidegree.ext
  · change k * (d.pos - Δ) = k * d.pos - k * Δ
    exact Nat.mul_sub_left_distrib k d.pos Δ
  · change k * (d.neg + Δ) = k * d.neg + k * Δ
    exact Nat.mul_add k d.neg Δ

#print axioms monus_add_comm_le
#print axioms Bidegree.smul_smul
#print axioms Bidegree.smul_shift'

/-! ## (7) `lem:aux-inv`(ii): reflexivity-spine inversion -/

/-- A typed `refl k₀ p₀` at `hom k A p q` has `k₀ = k` and `p₀ = p`. -/
theorem _root_.QCDTT.DHasType.refl_core_inversion_general
    {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ t T bd) :
    ∀ {k₀ k : Nat} {A : Ty} {p₀ p q : Term},
      t = .refl k₀ p₀ → T = .hom k A p q → k₀ = k ∧ p₀ = p := by
  induction ht
  case refl =>
    intro k₀ k A p₀ p q h1 h2
    cases h1; cases h2; exact ⟨rfl, rfl⟩
  case weaken0 μ Γ B dB t t' A d hB h heq ih =>
    intro k₀ k A p₀ p q h1 h2
    subst heq
    obtain ⟨k₁, p₁, rfl⟩ := Term.of_shift_eq_refl h1
    obtain ⟨k₂, A₂, p₂, q₂, rfl⟩ := Ty.of_shift_eq_hom h2
    obtain ⟨e1, e2⟩ := ih (k₀ := k₁) (k := k₂) (A := A₂) (p₀ := p₁) (p := p₂) (q := q₂) rfl rfl
    subst e1; subst e2
    simp only [Term.shift, Ty.shift, Term.refl.injEq, Ty.hom.injEq] at h1 h2
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2.2.1⟩
  all_goals intro k₀ k A p₀ p q h1 h2; cases h1

/--
**`lem:aux-inv`(ii).** If `Γ ⊢_μ φ : Hom^k_A(p,q) @ bd` and `peelTicks φ = (m, refl k₀ p₀)`,
then `p = q`, `bd = ⟨0, m⟩`, `Γ = 0Γ`, and — in fact for every `m`, not only `m = 0`,
since the stripped core is typed at the same type — `k₀ = k` and `p₀ = p`.
-/
theorem _root_.QCDTT.DHasType.refl_spine_inversion
    {μ : Mode} {Γ : Ctx} {φ : Term} {m k₀ k : Nat} {A : Ty} {p₀ p q : Term}
    {bd : Bidegree}
    (ht : DHasType μ Γ φ (.hom k A p q) bd)
    (hpeel : Term.peelTicks φ = (m, .refl k₀ p₀)) :
    p = q ∧ bd = ⟨0, m⟩ ∧ Ctx.isZero Γ ∧ k₀ = k ∧ p₀ = p := by
  obtain ⟨hpq, hbd⟩ := ht.peelTicks_refl_inversion hpeel
  obtain ⟨du, hdu, _⟩ := ht.tick_spine_strip hpeel
  exact ⟨hpq, hbd, hdu.refl_context_zero, hdu.refl_core_inversion_general rfl rfl⟩

/-- The `m = 0` form stated in the paper. -/
theorem _root_.QCDTT.DHasType.refl_spine_inversion_zero
    {μ : Mode} {Γ : Ctx} {k₀ k : Nat} {A : Ty} {p₀ p q : Term} {bd : Bidegree}
    (ht : DHasType μ Γ (.refl k₀ p₀) (.hom k A p q) bd) :
    p = q ∧ bd = ⟨0, 0⟩ ∧ Ctx.isZero Γ ∧ k₀ = k ∧ p₀ = p := by
  simpa using ht.refl_spine_inversion (m := 0) rfl

#print axioms QCDTT.DHasType.refl_spine_inversion
#print axioms QCDTT.DHasType.refl_spine_inversion_zero

end Gap
end QCDTT
