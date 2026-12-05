/-
  Dependent subject migration for the structural congruences that were not yet
  covered (`congTick`, `congPairL/R`, `congIApp0/1`, `congLam`, `congLetPairU`),
  and multi-step budget accounting (`BSteps`): length bound `n ≤ d⁺`, total budget
  `σ ≤ d⁺`, mass conservation.

  Each theorem has the shape *induction-hypothesis form*: the stepped subterm is
  assumed typed at its migrated bidegree (this is what the induction hypothesis
  of the paper's Theorem `thm:sm-typing`(v) provides), and the conclusion types
  the whole contractum at the migrated ambient bidegree.

  Two cases need an extra hypothesis that the paper's one-line "follows from the
  induction hypothesis" does not make explicit:

  * `congLam`: `Step.congLam` steps the body at the *lambda's* degree `d`, while
    `DHasType.lam` types the body at `d + r·d₁`. The IH therefore has to deliver the
    body at `shift Δ d₂ + r·d₁`; this is the hypothesis `ht'` below.
  * `congLetPairU`: the stepped scrutinee changes the binder degrees `dx, dy`, so the
    body must be re-typed in the migrated binder context (`hv'`).
-/
import LeanProof.QCDTT.DReductionRules

namespace QCDTT

/-! ## Congruence cases -/

/-- **Cong-Tick.** -/
theorem DHasType.subject_migration_congTick
    {μ : Mode} {Γ : Ctx} {A : Ty} {t' : Term} {d : Bidegree} {m Δs : Nat}
    (hΔ : Δs ≤ d.pos)
    (ht' : DHasType μ Γ t' A (Bidegree.shift Δs d)) :
    DHasType μ Γ (.tick m t') A (Bidegree.shift Δs (d + ⟨0, m⟩)) := by
  have h := DHasType.tick μ Γ t' A (Bidegree.shift Δs d) m ht'
  have e : (⟨(Bidegree.shift Δs d).pos, (Bidegree.shift Δs d).neg + m⟩ : Bidegree) =
      Bidegree.shift Δs (d + ⟨0, m⟩) := by
    cases d
    apply Bidegree.ext <;> simp only [Bidegree.shift_def, Bidegree.add_def] at hΔ ⊢ <;> omega
  rw [e] at h
  exact h

/-- **Cong-Pair-L.** -/
theorem DHasType.subject_migration_congPairL
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {t₁' t₂ : Term} {d₁ d₂ : Bidegree} {Δ₁ : Nat}
    (hΔ : Δ₁ ≤ d₁.pos)
    (h1 : DHasType μ Γ₁ t₁' A (Bidegree.shift Δ₁ d₁))
    (h2 : DHasType μ Γ₂ t₂ B d₂)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ (.pair t₁' t₂) (.tensor A B) (Bidegree.shift Δ₁ (d₁ + d₂)) := by
  have h := DHasType.pair μ Γ₁ Γ₂ Γ A B t₁' t₂ (Bidegree.shift Δ₁ d₁) d₂ h1 h2 hadd
  rw [Bidegree.shift_add_left Δ₁ d₁ d₂ hΔ] at h
  exact h

/-- **Cong-Pair-R.** -/
theorem DHasType.subject_migration_congPairR
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {t₁ t₂' : Term} {d₁ d₂ : Bidegree} {Δ₂ : Nat}
    (hΔ : Δ₂ ≤ d₂.pos)
    (h1 : DHasType μ Γ₁ t₁ A d₁)
    (h2 : DHasType μ Γ₂ t₂' B (Bidegree.shift Δ₂ d₂))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ (.pair t₁ t₂') (.tensor A B) (Bidegree.shift Δ₂ (d₁ + d₂)) := by
  have h := DHasType.pair μ Γ₁ Γ₂ Γ A B t₁ t₂' d₁ (Bidegree.shift Δ₂ d₂) h1 h2 hadd
  rw [Bidegree.shift_add_right Δ₂ d₁ d₂ hΔ] at h
  exact h

/-- **Cong-I-App₀.** The path type is unchanged by the step. -/
theorem DHasType.subject_migration_congIApp0
    {μ : Mode} {Γ : Ctx} {Δ : Nat} {A : Ty} {t0 t1 e' : Term} {d : Bidegree} {Δs : Nat}
    (hΔ : Δs ≤ d.pos)
    (he' : DHasType μ Γ e' (.iPath Δ A t0 t1) (Bidegree.shift Δs d)) :
    DHasType μ Γ (.iApp0 e') A (Bidegree.shift Δs (d + Bidegree.onePos)) := by
  have h := DHasType.iApp0 μ Γ Δ A t0 t1 e' (Bidegree.shift Δs d) he'
  have eq : Bidegree.shift Δs d + Bidegree.onePos =
      Bidegree.shift Δs (d + Bidegree.onePos) :=
    Bidegree.shift_add_left Δs d Bidegree.onePos hΔ
  rw [eq] at h
  exact h

/-- **Cong-I-App₁.** Budget `Δpath + Δs ≤ d⁺`. -/
theorem DHasType.subject_migration_congIApp1
    {μ : Mode} {Γ : Ctx} {Δpath : Nat} {A : Ty} {t0 t1 e' : Term} {d : Bidegree}
    {Δs : Nat}
    (hΔ : Δpath + Δs ≤ d.pos)
    (he' : DHasType μ Γ e' (.iPath Δpath A t0 t1) (Bidegree.shift Δs d)) :
    DHasType μ Γ (.iApp1 e') A
      (Bidegree.shift Δs (Bidegree.shift Δpath d + Bidegree.onePos)) := by
  have hle : Δpath ≤ (Bidegree.shift Δs d).pos := by
    change Δpath ≤ d.pos - Δs
    omega
  have h := DHasType.iApp1 μ Γ Δpath A t0 t1 e' (Bidegree.shift Δs d) hle he'
  have eq : Bidegree.shift Δpath (Bidegree.shift Δs d) + Bidegree.onePos =
      Bidegree.shift Δs (Bidegree.shift Δpath d + Bidegree.onePos) := by
    cases d
    apply Bidegree.ext <;>
      simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢ <;> omega
  rw [eq] at h
  exact h

/--
**Cong-Lam** (for the Lean rule `Step.congLam`, which steps the body at the
lambda's own degree). The induction hypothesis must supply the body at the
migrated degree `shift Δ d₂ + r·d₁`; the binder annotation and the Π-guard are
unchanged, so the abstraction is typed at `shift Δ d₂`.
-/
theorem DHasType.subject_migration_congLam
    {μ : Mode} {Γ : Ctx} {r : Nat} {A B : Ty} {t' : Term} {d₁ d₂ : Bidegree} {Δ : Nat}
    (hA : Ty.Scoped Γ.length A)
    (ht' : DHasType μ (⟨r, A, d₁⟩ :: Γ) t' B (Bidegree.shift Δ d₂ + r * d₁))
    (hguard : 1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) :
    DHasType μ Γ (.lam r d₁ A t') (.pi r d₁ A B) (Bidegree.shift Δ d₂) :=
  DHasType.lam μ Γ r A B t' d₁ (Bidegree.shift Δ d₂) hA ht' hguard

/--
**Cong-Let** (scrutinee congruence). The scrutinee is typed at the migrated
bidegree `dx' + dy' = shift Δu (dx + dy)`, and the body is re-typed in the migrated
binder context. The result sits at `shift Δu (dx + dy + dv + ⟨1,0⟩)`.
-/
theorem DHasType.subject_migration_congLetPairU
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B C : Ty} {u' v : Term}
    {dx dy dx' dy' dv : Bidegree} {Δu : Nat}
    (hA : Ty.Scoped Γ₂.length A) (hB : Ty.Scoped Γ₂.length B)
    (hΔ : Δu ≤ (dx + dy).pos)
    (hdx : dx' + dy' = Bidegree.shift Δu (dx + dy))
    (hu' : DHasType μ Γ₁ u' (.tensor A B) (dx' + dy'))
    (hv' : DHasType μ (⟨1, Ty.shift 0 B, dy'⟩ :: ⟨1, A, dx'⟩ :: Γ₂) v (Ty.shiftN 2 C)
      (dv + dx' + dy'))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hC : Ty.Scoped Γ.length C) :
    DHasType μ Γ (.letPair u' v) C
      (Bidegree.shift Δu (dx + dy + dv + Bidegree.onePos)) := by
  have h := DHasType.letPair μ Γ₁ Γ₂ Γ A B C u' v dx' dy' dv hA hB hu' hv' hadd hC
  have e : dx' + dy' + dv + Bidegree.onePos =
      Bidegree.shift Δu (dx + dy + dv + Bidegree.onePos) := by
    rw [hdx]
    have h1 : Bidegree.shift Δu (dx + dy) + dv = Bidegree.shift Δu (dx + dy + dv) :=
      Bidegree.shift_add_left Δu (dx + dy) dv hΔ
    have hΔ' : Δu ≤ (dx + dy + dv).pos := by
      have : (dx + dy + dv).pos = (dx + dy).pos + dv.pos := rfl
      omega
    rw [h1]
    exact Bidegree.shift_add_left Δu (dx + dy + dv) Bidegree.onePos hΔ'
  rw [e] at h
  exact h

/-! ## Multi-step reduction: length, budget, mass -/

/--
Reduction sequences with `n` steps and total budget `σ`. Every step is recorded in
its shift form `d ↦ shift Δ d` (every `Step` has this form, `step_is_shift`).
-/
inductive BSteps : Term → Bidegree → Term → Bidegree → Nat → Nat → Prop where
  | nil (t : Term) (d : Bidegree) : BSteps t d t d 0 0
  | cons {t t' t'' : Term} {d d'' : Bidegree} {n σ : Nat} (Δ : Nat) :
      Step t d t' (Bidegree.shift Δ d) →
      BSteps t' (Bidegree.shift Δ d) t'' d'' n σ →
      BSteps t d t'' d'' (n + 1) (Δ + σ)

/-- `cons` for a `Step` whose target bidegree is only *equal* to `shift Δ d`. -/
theorem BSteps.cons_eq {t t' t'' : Term} {d d' d'' : Bidegree} {n σ : Nat} (Δ : Nat)
    (hs : Step t d t' d') (he : d' = Bidegree.shift Δ d)
    (rest : BSteps t' d' t'' d'' n σ) :
    BSteps t d t'' d'' (n + 1) (Δ + σ) := by
  subst he
  exact BSteps.cons Δ hs rest

/-- A single `Step` is a one-step `BSteps`. -/
theorem BSteps.single {t t' : Term} {d d' : Bidegree} (h : Step t d t' d') :
    ∃ σ, BSteps t d t' d' 1 σ := by
  obtain ⟨Δ, _, _, hsh⟩ := step_is_shift h
  subst hsh
  exact ⟨Δ + 0, BSteps.cons Δ h (BSteps.nil _ _)⟩

/-- Total budget lands the bidegree at `shift σ d`. -/
theorem BSteps.eq_shift {t t' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps t d t' d' n σ) : d' = Bidegree.shift σ d := by
  induction h with
  | nil t d => exact (Bidegree.shift_zero d).symm
  | cons Δ hs _ ih =>
      rw [ih, Bidegree.shift_shift']

/-- Length and budget bounds: `n ≤ σ ≤ d⁺`. -/
theorem BSteps.bounds {t t' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps t d t' d' n σ) : n ≤ σ ∧ σ ≤ d.pos := by
  induction h with
  | nil t d => exact ⟨Nat.le_refl 0, Nat.zero_le _⟩
  | cons Δ hs _ ih =>
      obtain ⟨Δ', h1, h2, hsh⟩ := step_is_shift hs
      have hΔ : Δ = Δ' := shift_neg_inj hsh
      subst hΔ
      obtain ⟨ih1, ih2⟩ := ih
      simp only [Bidegree.shift_def] at ih2
      omega

/-- **Strong normalisation, multi-step form.** Any reduction sequence has at most `d⁺` steps. -/
theorem BSteps.length_le_pos {t t' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps t d t' d' n σ) : n ≤ d.pos :=
  Nat.le_trans h.bounds.1 h.bounds.2

/-- Mass is conserved along any reduction sequence. -/
theorem BSteps.mass_eq {t t' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps t d t' d' n σ) : d'.mass = d.mass := by
  induction h with
  | nil t d => rfl
  | cons Δ hs _ ih => rw [ih]; exact step_mass_eq hs

/-- Sequences compose (lengths and budgets add). -/
theorem BSteps.trans {t t' t'' : Term} {d d' d'' : Bidegree} {n₁ n₂ σ₁ σ₂ : Nat}
    (h₁ : BSteps t d t' d' n₁ σ₁) (h₂ : BSteps t' d' t'' d'' n₂ σ₂) :
    BSteps t d t'' d'' (n₁ + n₂) (σ₁ + σ₂) := by
  induction h₁ generalizing n₂ σ₂ with
  | nil t d =>
      simpa using h₂
  | @cons _ _ _ _ _ n σ Δ hs _ ih =>
      have h := BSteps.cons Δ hs (ih h₂)
      have e1 : n + 1 + n₂ = n + n₂ + 1 := by omega
      have e2 : Δ + σ + σ₂ = Δ + (σ + σ₂) := by omega
      rw [e1, e2]
      exact h

/--
**Crystal landing.** If a sequence from `⟨d⁺, d⁻⟩` ends at `⟨0, d⁺ + d⁻⟩`, the
total budget is exactly `d⁺`.
-/
theorem BSteps.crystal_budget {t t' : Term} {d d' : Bidegree} {n σ : Nat}
    (h : BSteps t d t' d' n σ) (hd' : d'.pos = 0) : σ = d.pos := by
  have e := h.eq_shift
  have hb := h.bounds.2
  have : d'.pos = d.pos - σ := by rw [e]; rfl
  omega

end QCDTT
