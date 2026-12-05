/-
  Q-CDTT — Dynamics: mass conservation, Lyapunov descent, thermodynamic
  confluence, and graded Subject Migration (open contexts).

  What is (and is not) claimed
  ----------------------------
  * `step_mass_eq`, `step_is_shift`, `step_pos_lt`, `no_infinite_reduction`
    are *index-level* facts about `Step` (they hold for untyped terms): every
    step is a polarity shift `d ↦ 𝒮_Δ(d)` with `1 ≤ Δ ≤ d⁺`, hence conserves
    mass `d⁺ + d⁻` and strictly decreases `d⁺` (Lyapunov function).
  * `confluence_pos` / `confluence_zero` are *bidegree arithmetic* (the
    thermodynamic ledger of the two β-schedules); they are NOT a syntactic
    Church–Rosser theorem.  Syntactic diamonds (`T1`, `T2`, `ICube2`) are
    exhibited concretely in `Examples.lean` / `DirectedCubical.lean`.
  * Subject Migration is proved for β (closed and OPEN contexts, via the raw-`r`
    merge `CtxAddMul`), tick-spine β, `Cong-App-L/R` (with the `d_a`
    annotation update), let-β / let-β-tick (empty context, closed codomain `C`),
    and the cubical β rules.
  * **No progress theorem** is claimed: suspended `λ`, unapplied `iLam`, and
    open variables are legitimate normal forms.  Subject migration for `β`
    with a *partially migrated* argument (`Δ > 0`, `r ≥ 1`) is NOT claimed:
    there the typing degree of the contractum is the declared one
    (`d₂ + r·d₁`, argument at its declared degree), see
    `subject_migration_typing`; the `r = 0` case is covered for every `Δ`
    (`subject_migration_typing_erased`).
-/
import LeanProof.QCDTT.Typing
import LeanProof.QCDTT.ParallelSubst

namespace QCDTT
open ParallelSubst

/-! ## Mass conservation and Lyapunov potential -/

theorem step_mass_eq {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : d'.mass = d.mass := by
  cases h with
  | congAppL r da _ _ _ d₂ Δf _ hΔ =>
      have hAmb : Δf ≤ (d₂ + rhat r * da + Bidegree.onePos).pos := by
        cases d₂; cases da
        simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def] at *
        omega
      exact Bidegree.mass_shift _ _ hAmb
  | inv_cancel_r _ _ _ d _ =>
      have hΔ : 2 * d.pos + 1 ≤ (d + d + Bidegree.onePos).pos := by
        cases d
        simp only [Bidegree.add_def, Bidegree.onePos_def]
        omega
      exact Bidegree.mass_shift _ _ hΔ
  | inv_cancel_l _ _ _ d _ =>
      have hΔ : 2 * d.pos + 1 ≤ (d + d + Bidegree.onePos).pos := by
        cases d
        simp only [Bidegree.add_def, Bidegree.onePos_def]
        omega
      exact Bidegree.mass_shift _ _ hΔ
  | congIApp1 Δpath _ _ d Δs _ hΔ =>
      have hAmb : Δs ≤ (Bidegree.shift Δpath d + Bidegree.onePos).pos := by
        cases d
        simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at *
        omega
      exact Bidegree.mass_shift _ _ hAmb
  | _ => exact Bidegree.mass_shift _ _ (by assumption)

theorem shift_neg_inj {Δ₁ Δ₂ : Nat} {d : Bidegree}
    (h : Bidegree.shift Δ₁ d = Bidegree.shift Δ₂ d) : Δ₁ = Δ₂ := by
  have := congrArg Bidegree.neg h
  change d.neg + Δ₁ = d.neg + Δ₂ at this
  omega

/-- Every step is a polarity shift `d ↦ 𝒮_Δ(d)` with `1 ≤ Δ ≤ d⁺`. -/
theorem step_is_shift {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') :
    ∃ Δ, 1 ≤ Δ ∧ Δ ≤ d.pos ∧ d' = Bidegree.shift Δ d := by
  induction h with
  | beta r da bd1 A t a d₂ hΔ =>
      exact ⟨deltaBeta r da, deltaBeta_ge_one r da, hΔ, rfl⟩
  | beta_tick r m da bd1 A f t a d₂ hf hm hΔ =>
      exact ⟨deltaBeta r da, deltaBeta_ge_one r da, hΔ, rfl⟩
  | congAppL r da f f' a d₂ Δf hf hΔ ih =>
      obtain ⟨Δ, h1, _, heq⟩ := ih
      have hEq : Δf = Δ := shift_neg_inj heq
      subst hEq
      have hAmb : Δf ≤ (d₂ + rhat r * da + Bidegree.onePos).pos := by
        cases d₂; cases da
        simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def] at *
        omega
      exact ⟨Δf, h1, hAmb, rfl⟩
  | congAppR r da f a a' d₂ Δa ha hΔ _hr ih =>
      obtain ⟨Δ, h1, _, heq⟩ := ih
      have hEq : Δa = Δ := shift_neg_inj heq
      subst hEq
      refine ⟨rhat r * Δa, ?_, hΔ, rfl⟩
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_left Δa (rhat_ge_one r))
  | congPairL t₁ t₁' t₂ d₁ d₂ Δ₁ h1 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₁ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₁, hge, hΔ, rfl⟩
  | congPairR t₁ t₂ t₂' d₁ d₂ Δ₂ h2 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₂ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₂, hge, hΔ, rfl⟩
  | congTick m Δs t t' d hs hΔ ih =>
      obtain ⟨Δ', hge, _, heq⟩ := ih
      have hEq : Δs = Δ' := shift_neg_inj heq
      subst hEq
      exact ⟨Δs, hge, hΔ, rfl⟩
  | congLam r bd1 A t t' d Δ ht hΔ ih =>
      obtain ⟨Δ', hge, _, heq⟩ := ih
      have hEq : Δ = Δ' := shift_neg_inj heq
      subst hEq
      exact ⟨Δ, hge, hΔ, rfl⟩
  | letBeta a b v d₁ d₂ dv hΔ =>
      exact ⟨1, Nat.le_refl 1, hΔ, rfl⟩
  | letBeta_tick m u a b v d₁ d₂ dv hu hm hΔ =>
      exact ⟨1, Nat.le_refl 1, hΔ, rfl⟩
  | congLetPairU u u' v du dv Δu hu hΔ ih =>
      obtain ⟨Δ', hge, _, heq⟩ := ih
      have hEq : Δu = Δ' := shift_neg_inj heq
      subst hEq
      exact ⟨Δu, hge, hΔ, rfl⟩
  | iBeta0 Δ t0 t1 d hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | iBeta1 Δ t0 t1 d hΔ hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | iBeta0_tick Δ m e t0 t1 d he hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | iBeta1_tick Δpath m e t0 t1 d he hm hΔ hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | congIApp0 e e' d Δs hs hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δs = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δs, hge, hΔ, rfl⟩
  | congIApp1 Δpath e e' d Δs hs hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δs = Δ := shift_neg_inj heq
      subst hEq
      have hAmb : Δs ≤ (Bidegree.shift Δpath d + Bidegree.onePos).pos := by
        cases d
        simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at *
        omega
      exact ⟨Δs, hge, hAmb, rfl⟩
  | comp_refl_l k p phi bd₂ hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | comp_refl_l_tick k m phi1 phi p bd₂ hphi hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | comp_refl_r k phi q bd₁ hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | comp_refl_r_tick k m phi phi2 q bd₁ hphi hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | congCompL k phi1 phi1' phi2 bd₁ bd₂ Δ₁ h1 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₁ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₁, hge, hΔ, rfl⟩
  | congCompR k phi1 phi2 phi2' bd₁ bd₂ Δ₂ h2 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₂ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₂, hge, hΔ, rfl⟩
  | inv_cancel_r k phi p d hk =>
      refine ⟨2 * d.pos + 1, ?_, ?_, rfl⟩
      · omega
      · cases d
        simp only [Bidegree.add_def, Bidegree.onePos_def]
        omega
  | inv_cancel_l k phi q d hk =>
      refine ⟨2 * d.pos + 1, ?_, ?_, rfl⟩
      · omega
      · cases d
        simp only [Bidegree.add_def, Bidegree.onePos_def]
        omega
  | congInv k phi phi' d Δ hs hΔ ih =>
      obtain ⟨Δ', hge, _, heq⟩ := ih
      have hEq : Δ = Δ' := shift_neg_inj heq
      subst hEq
      exact ⟨Δ, hge, hΔ, rfl⟩
  | whiskerL_refl k p alpha bdA hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | whiskerL_refl_tick k m f alpha p bdA hf hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | whiskerR_refl k alpha q bdA hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | whiskerR_refl_tick k m alpha f q bdA hf hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | congWhiskerL1 k f f' alpha bdF bdA Δ₁ h1 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₁ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₁, hge, hΔ, rfl⟩
  | congWhiskerL2 k f alpha alpha' bdF bdA Δ₂ h2 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₂ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₂, hge, hΔ, rfl⟩
  | congWhiskerR1 k alpha alpha' f bdA bdF Δ₁ h1 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₁ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₁, hge, hΔ, rfl⟩
  | congWhiskerR2 k alpha f f' bdA bdF Δ₂ h2 hΔ ih =>
      obtain ⟨Δ, hge, _, heq⟩ := ih
      have hEq : Δ₂ = Δ := shift_neg_inj heq
      subst hEq
      exact ⟨Δ₂, hge, hΔ, rfl⟩
  | transport_refl p u bdu hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | transport_refl_tick m phi u p bdu hphi hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | dirJ_refl k P d p bdd hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | dirJ_refl_tick k m P d phi p bdd hphi hm hpos =>
      exact ⟨1, Nat.le_refl 1, hpos, rfl⟩
  | congTransport phi phi' u bdφ bdu Δ hs hΔ ih =>
      obtain ⟨Δ', hge, _, heq⟩ := ih
      have hEq : Δ = Δ' := shift_neg_inj heq
      subst hEq
      exact ⟨Δ, hge, hΔ, rfl⟩
  | congDirJ P d phi phi' bdd bdφ Δ hs hΔ ih =>
      obtain ⟨Δ', hge, _, heq⟩ := ih
      have hEq : Δ = Δ' := shift_neg_inj heq
      subst hEq
      exact ⟨Δ, hge, hΔ, rfl⟩

/-- Lyapunov descent: the active potential `d⁺` strictly decreases. -/
theorem step_pos_lt {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : d'.pos < d.pos := by
  obtain ⟨Δ, hΔ1, hΔle, hsh⟩ := step_is_shift h
  subst hsh
  change d.pos - Δ < d.pos
  omega

theorem strong_normalization_bound {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : d'.pos + 1 ≤ d.pos :=
  Nat.succ_le_of_lt (step_pos_lt h)

private def stepRel : Bidegree × Term → Bidegree × Term → Prop :=
  fun p q => ∃ d' t', Step q.2 q.1 t' d' ∧ p = (d', t')

/-- No infinite reduction sequence `(d, t) ▹ (d', t') ▹ …` (well-founded in `d⁺`). -/
theorem no_infinite_reduction (d : Bidegree) (t : Term) :
    Acc stepRel (d, t) := by
  have : ∀ n (d : Bidegree) (t : Term), d.pos = n → Acc stepRel (d, t) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro d t hd
        refine Acc.intro _ fun p hp => ?_
        obtain ⟨d', t', hstep, rfl⟩ := hp
        have hlt : d'.pos < n := by
          have hstep' : d'.pos < d.pos := step_pos_lt hstep
          rw [← hd]
          exact hstep'
        exact ih d'.pos hlt d' t' rfl
  exact this d.pos d t rfl

/-! ## Thermodynamic Church-Rosser degree confluence -/

def degInit (r : Nat) (d₁ d₂ : Bidegree) : Bidegree :=
  d₂ + rhat r * d₁ + Bidegree.onePos

def degFinal (r : Nat) (d₁ d₂ : Bidegree) : Bidegree :=
  ⟨d₂.pos, d₂.neg + rhat r * (d₁.pos + d₁.neg) + 1⟩

theorem degInit_pos (r : Nat) (d₁ d₂ : Bidegree) :
    (degInit r d₁ d₂).pos = d₂.pos + rhat r * d₁.pos + 1 := by
  simp only [degInit, Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def]

theorem degInit_neg (r : Nat) (d₁ d₂ : Bidegree) :
    (degInit r d₁ d₂).neg = d₂.neg + rhat r * d₁.neg := by
  simp only [degInit, Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def,
    Nat.add_zero]

theorem confluence_CbV_pos {r : Nat} (hr : 1 ≤ r) (d₁ d₂ : Bidegree) :
    Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂)) =
      degFinal r d₁ d₂ := by
  have hrhat : rhat r = r := rhat_of_pos hr
  apply Bidegree.ext
  · -- pos
    change ((degInit r d₁ d₂).pos - rhat r * d₁.pos) - 1 = d₂.pos
    rw [degInit_pos, hrhat]
    omega
  · -- neg
    change ((degInit r d₁ d₂).neg + rhat r * d₁.pos) + 1 =
      d₂.neg + rhat r * (d₁.pos + d₁.neg) + 1
    rw [degInit_neg, hrhat, Nat.mul_add]
    omega

theorem confluence_CbN_pos {r : Nat} (hr : 1 ≤ r) (d₁ d₂ : Bidegree) :
    Bidegree.shift (rhat r * d₁.pos) (Bidegree.shift 1 (degInit r d₁ d₂)) =
      degFinal r d₁ d₂ := by
  have hrhat : rhat r = r := rhat_of_pos hr
  apply Bidegree.ext
  · change ((degInit r d₁ d₂).pos - 1) - rhat r * d₁.pos = d₂.pos
    rw [degInit_pos, hrhat]
    omega
  · change ((degInit r d₁ d₂).neg + 1) + rhat r * d₁.pos =
      d₂.neg + rhat r * (d₁.pos + d₁.neg) + 1
    rw [degInit_neg, hrhat, Nat.mul_add]
    omega

theorem confluence_pos {r : Nat} (hr : 1 ≤ r) (d₁ d₂ : Bidegree) :
    Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂)) =
    Bidegree.shift (rhat r * d₁.pos) (Bidegree.shift 1 (degInit r d₁ d₂)) :=
  (confluence_CbV_pos hr d₁ d₂).trans (confluence_CbN_pos hr d₁ d₂).symm

theorem confluence_CbN_zero (d₁ d₂ : Bidegree) :
    Bidegree.shift (1 + d₁.pos) (degInit 0 d₁ d₂) = degFinal 0 d₁ d₂ := by
  apply Bidegree.ext
  · change (degInit 0 d₁ d₂).pos - (1 + d₁.pos) = d₂.pos
    rw [degInit_pos, rhat_zero]
    omega
  · change (degInit 0 d₁ d₂).neg + (1 + d₁.pos) =
      d₂.neg + rhat 0 * (d₁.pos + d₁.neg) + 1
    rw [degInit_neg, rhat_zero]
    omega

theorem confluence_CbV_zero (d₁ d₂ : Bidegree) :
    Bidegree.shift 1 (Bidegree.shift d₁.pos (degInit 0 d₁ d₂)) =
      degFinal 0 d₁ d₂ := by
  apply Bidegree.ext
  · change ((degInit 0 d₁ d₂).pos - d₁.pos) - 1 = d₂.pos
    rw [degInit_pos, rhat_zero]
    omega
  · change ((degInit 0 d₁ d₂).neg + d₁.pos) + 1 =
      d₂.neg + rhat 0 * (d₁.pos + d₁.neg) + 1
    rw [degInit_neg, rhat_zero]
    omega

theorem confluence_zero (d₁ d₂ : Bidegree) :
    Bidegree.shift 1 (Bidegree.shift d₁.pos (degInit 0 d₁ d₂)) =
    Bidegree.shift (1 + d₁.pos) (degInit 0 d₁ d₂) :=
  (confluence_CbV_zero d₁ d₂).trans (confluence_CbN_zero d₁ d₂).symm

theorem confluence_degree (r : Nat) (d₁ d₂ : Bidegree) :
    (if 1 ≤ r then
      Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂))
     else
      Bidegree.shift 1 (Bidegree.shift d₁.pos (degInit r d₁ d₂))) =
    degFinal r d₁ d₂ := by
  by_cases hr : 1 ≤ r
  · have hif :
        (if 1 ≤ r then
          Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂))
         else
          Bidegree.shift 1 (Bidegree.shift d₁.pos (degInit r d₁ d₂))) =
        Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂)) := by
      simp only [hr, ↓reduceIte]
    rw [hif]
    exact confluence_CbV_pos hr d₁ d₂
  · have hr0 : r = 0 := by omega
    subst hr0
    have hif :
        (if 1 ≤ (0 : Nat) then
          Bidegree.shift 1 (Bidegree.shift (rhat 0 * d₁.pos) (degInit 0 d₁ d₂))
         else
          Bidegree.shift 1 (Bidegree.shift d₁.pos (degInit 0 d₁ d₂))) =
        Bidegree.shift 1 (Bidegree.shift d₁.pos (degInit 0 d₁ d₂)) := by
      have : ¬(1 ≤ (0 : Nat)) := by decide
      simp only [this, ↓reduceIte]
    rw [hif]
    exact confluence_CbV_zero d₁ d₂

theorem confluence_mass (r : Nat) (d₁ d₂ : Bidegree) :
    (degFinal r d₁ d₂).mass = (degInit r d₁ d₂).mass := by
  have hp := degInit_pos r d₁ d₂
  have hn := degInit_neg r d₁ d₂
  change d₂.pos + (d₂.neg + rhat r * (d₁.pos + d₁.neg) + 1) =
    (degInit r d₁ d₂).pos + (degInit r d₁ d₂).neg
  rw [hp, hn, Nat.mul_add]
  omega

theorem beta_migration_pos {r : Nat} (hr : 1 ≤ r) (d₁ d₂ : Bidegree) :
    ⟨(d₂ + r * d₁).pos, (d₂ + r * d₁).neg + 1⟩ =
      Bidegree.shift 1 (degInit r d₁ d₂) ∧
    tickAmount r d₁ = 1 ∧ deltaBeta r d₁ = 1 := by
  refine ⟨?_, tickAmount_of_pos hr d₁, deltaBeta_of_pos hr d₁⟩
  have hrhat : rhat r = r := rhat_of_pos hr
  have hp := degInit_pos r d₁ d₂
  have hn := degInit_neg r d₁ d₂
  apply Bidegree.ext
  · change (d₂ + r * d₁).pos = (degInit r d₁ d₂).pos - 1
    simp only [Bidegree.add_def, Bidegree.smul_def]
    rw [hp, hrhat]
    omega
  · change (d₂ + r * d₁).neg + 1 = (degInit r d₁ d₂).neg + 1
    simp only [Bidegree.add_def, Bidegree.smul_def]
    rw [hn, hrhat]

theorem beta_migration_zero (d₁ d₂ : Bidegree) :
    ⟨d₂.pos, d₂.neg + (1 + d₁.pos + d₁.neg)⟩ =
      Bidegree.shift (1 + d₁.pos) (degInit 0 d₁ d₂) ∧
    tickAmount 0 d₁ = 1 + d₁.pos + d₁.neg ∧
    deltaBeta 0 d₁ = 1 + d₁.pos := by
  refine ⟨?_, tickAmount_zero d₁, deltaBeta_zero d₁⟩
  have hp := degInit_pos 0 d₁ d₂
  have hn := degInit_neg 0 d₁ d₂
  apply Bidegree.ext
  · change d₂.pos = (degInit 0 d₁ d₂).pos - (1 + d₁.pos)
    rw [hp, rhat_zero]
    omega
  · change d₂.neg + (1 + d₁.pos + d₁.neg) = (degInit 0 d₁ d₂).neg + (1 + d₁.pos)
    rw [hn, rhat_zero]
    omega


theorem subject_migration {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') :
    d'.mass = d.mass ∧ d'.pos < d.pos :=
  ⟨step_mass_eq h, step_pos_lt h⟩

theorem strong_normalization {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : d'.pos < d.pos :=
  step_pos_lt h

/-! ## β-degree ledger -/

/-- Post-β-migration bidegree: Tick-Trace and shift compatibility (`r ≥ 1`). -/
theorem beta_degree_pos {r : Nat} (hr : 1 ≤ r)
    (d₁ d₂ : Bidegree) :
    let dSubst := d₂ + r * d₁
    let dTick : Bidegree := ⟨dSubst.pos, dSubst.neg + 1⟩
    dTick = Bidegree.shift 1 (d₂ + rhat r * d₁ + Bidegree.onePos) := by
  intro dSubst dTick
  have hrhat : rhat r = r := rhat_of_pos hr
  apply Bidegree.ext
  · change (d₂ + r * d₁).pos = (d₂ + rhat r * d₁ + Bidegree.onePos).pos - 1
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, hrhat]
    omega
  · change (d₂ + r * d₁).neg + 1 = (d₂ + rhat r * d₁ + Bidegree.onePos).neg + 1
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, hrhat]

/-- Post-β-migration bidegree (`r = 0`). -/
theorem beta_degree_zero (d₁ d₂ : Bidegree) :
    let dTick : Bidegree := ⟨d₂.pos, d₂.neg + (1 + d₁.pos + d₁.neg)⟩
    dTick = Bidegree.shift (1 + d₁.pos) (d₂ + rhat 0 * d₁ + Bidegree.onePos) := by
  intro dTick
  apply Bidegree.ext
  · change d₂.pos = (d₂ + rhat 0 * d₁ + Bidegree.onePos).pos - (1 + d₁.pos)
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat_zero]
    omega
  · change d₂.neg + (1 + d₁.pos + d₁.neg) =
        (d₂ + rhat 0 * d₁ + Bidegree.onePos).neg + (1 + d₁.pos)
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat_zero]
    omega


theorem beta_tick_degree_pos {r : Nat} (hr : 1 ≤ r) (m : Nat) (d₁ d₂ : Bidegree) :
    (⟨(d₂ + r * d₁).pos, (d₂ + r * d₁).neg + (m + 1)⟩ : Bidegree) =
      Bidegree.shift 1
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos) := by
  have hrhat : rhat r = r := rhat_of_pos hr
  apply Bidegree.ext
  · change (d₂ + r * d₁).pos = _ - 1
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, hrhat]
    omega
  · change (d₂ + r * d₁).neg + (m + 1) = _ + 1
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, hrhat]
    omega

theorem beta_tick_degree_zero (m : Nat) (d₁ d₂ : Bidegree) :
    (⟨d₂.pos, d₂.neg + (m + (1 + d₁.pos + d₁.neg))⟩ : Bidegree) =
      Bidegree.shift (1 + d₁.pos)
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat 0 * d₁ + Bidegree.onePos) := by
  apply Bidegree.ext
  · change d₂.pos = _ - (1 + d₁.pos)
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat_zero]
    omega
  · change d₂.neg + (m + (1 + d₁.pos + d₁.neg)) = _ + (1 + d₁.pos)
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat_zero]
    omega

/-- The β-migration `Δ_β` never exceeds the ambient potential. -/
theorem deltaBeta_le_ambient (r : Nat) (da d₂ : Bidegree) :
    deltaBeta r da ≤ (d₂ + rhat r * da + Bidegree.onePos).pos := by
  by_cases hr : 1 ≤ r
  · rw [deltaBeta_of_pos hr]
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def]
    omega
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [deltaBeta_zero]
    simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat_zero]
    omega

theorem deltaBeta_le_ambient_tick (r m : Nat) (da d₂ : Bidegree) :
    deltaBeta r da ≤
      ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * da + Bidegree.onePos).pos := by
  have h := deltaBeta_le_ambient r da ⟨d₂.pos, d₂.neg + m⟩
  exact h

/-! ## Subject Migration for β (closed and OPEN) -/

/--
**Subject Migration (β, open contexts).**

`x :_r A @ d₁, Y ⊢ t : B @ d₂ + r·d₁` and `Θ ⊢ a : A @ d₁` with the raw-`r`
merge `Y ⊕ r•Θ = Γ` give
`Γ ⊢ tick τ (t[a]) : B @ 𝒮_{Δ_β}(d₂ + r̂·d₁ + ⟨1,0⟩)`
with `τ = tickAmount r d₁`, `Δ_β = deltaBeta r d₁` — exactly the right-hand
side of `Step.beta` for the annotation `da = d₁`.

No `SubstBody` is required: the proof is `subst_typing` (any term).
-/
theorem subject_migration_typing
    {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {d₁ d₂ : Bidegree}
    (ht : HasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ Γ (.tick (tickAmount r d₁) (Term.subst0 a t)) (outTy 0 a t B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) := by
  have hs := subst_typing ht ha ha0 hadd
  by_cases hr : 1 ≤ r
  · have htickAmt : tickAmount r d₁ = 1 := tickAmount_of_pos hr d₁
    have hΔβ : deltaBeta r d₁ = 1 := deltaBeta_of_pos hr d₁
    rw [htickAmt, hΔβ]
    have htick := HasType.tick μ Γ (Term.subst0 a t) (outTy 0 a t B) (d₂ + r * d₁) 1 hs
    have hd := beta_degree_pos hr d₁ d₂
    simp only at hd
    rw [← hd]
    exact htick
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [Bidegree.smul_zero_left, Bidegree.add_zero] at hs
    have htickAmt : tickAmount 0 d₁ = 1 + d₁.pos + d₁.neg := tickAmount_zero d₁
    have hΔβ : deltaBeta 0 d₁ = 1 + d₁.pos := deltaBeta_zero d₁
    rw [htickAmt, hΔβ]
    have htick := HasType.tick μ Γ (Term.subst0 a t) (outTy 0 a t B) d₂ (1 + d₁.pos + d₁.neg) hs
    have hd := beta_degree_zero d₁ d₂
    simp only at hd
    rw [← hd]
    exact htick

/-- Closed instance (`Y = Θ = Γ = []`). -/
theorem subject_migration_typing_closed
    {μ : Mode} {r : Nat} {A B : Ty} {t a : Term} {d₁ d₂ : Bidegree}
    (ht : HasType μ [⟨r, A, d₁⟩] t B (d₂ + r * d₁))
    (ha : HasType μ [] a A d₁) :
    HasType μ [] (.tick (tickAmount r d₁) (Term.subst0 a t)) (outTy 0 a t B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) :=
  subject_migration_typing ht ha (fun _ => ha.toErased) (CtxAddMul.nil r)

/--
`r = 0` β with an arbitrary *migrated* argument annotation
`da = 𝒮_Δ(d₁)` (`Δ ≤ d₁⁺`): the erased binder is unused at runtime, so the
contractum is typed at `d₂` and the Step's residual degree is exact.
-/
theorem subject_migration_typing_erased
    {μ : Mode} {Y Θ Γ : Ctx} {A B : Ty} {t a : Term} {d₁ d₂ da : Bidegree} {Δ : Nat}
    (ht : HasType μ (⟨0, A, d₁⟩ :: Y) t B d₂)
    (hda : da = Bidegree.shift Δ d₁) (hΔ : Δ ≤ d₁.pos)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A da)
    (hadd : CtxAddMul Y Θ Γ 0) :
    HasType μ Γ (.tick (tickAmount 0 da) (Term.subst0 a t)) (outTy 0 a t B)
      (Bidegree.shift (deltaBeta 0 da) (d₂ + rhat 0 * da + Bidegree.onePos)) := by
  have ha0' : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁ := by
    intro hp
    have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    have : da = d₁ := by rw [hda]; cases d₁; rfl
    rw [← this]
    exact ha0 hp
  have hs := subst_typing_cond (a := a) (r := 0) ht (fun h => absurd h (by omega)) ha0' hadd
  have htickAmt : tickAmount 0 da = 1 + da.pos + da.neg := tickAmount_zero da
  have hΔβ : deltaBeta 0 da = 1 + da.pos := deltaBeta_zero da
  rw [htickAmt, hΔβ]
  have htick := HasType.tick μ Γ (Term.subst0 a t) (outTy 0 a t B) d₂ (1 + da.pos + da.neg) hs
  have hd := beta_degree_zero da d₂
  simp only at hd
  rw [← hd]
  exact htick

/-- β step together with type preservation (`da = d₁`). -/
theorem subject_migration_beta_step
    {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {bd1 d₁ d₂ : Bidegree}
    (ht : HasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    Step (.app r d₁ (.lam r bd1 A t) a)
         (d₂ + rhat r * d₁ + Bidegree.onePos)
         (.tick (tickAmount r d₁) (Term.subst0 a t))
         (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (tickAmount r d₁) (Term.subst0 a t)) (outTy 0 a t B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) :=
  ⟨Step.beta r d₁ bd1 A t a d₂ (deltaBeta_le_ambient r d₁ d₂),
    subject_migration_typing ht ha ha0 hadd⟩

/--
Tick-spine β (`beta_tick`): the function-side kinetic mass `m` is absorbed
into the result tick.  Same hypotheses as `subject_migration_typing`.
-/
theorem subject_migration_typing_tick
    {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {d₁ d₂ : Bidegree}
    (m : Nat)
    (ht : HasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ Γ (.tick (m + tickAmount r d₁) (Term.subst0 a t)) (outTy 0 a t B)
      (Bidegree.shift (deltaBeta r d₁)
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)) := by
  have hs := subst_typing ht ha ha0 hadd
  by_cases hr : 1 ≤ r
  · have htickAmt : tickAmount r d₁ = 1 := tickAmount_of_pos hr d₁
    have hΔβ : deltaBeta r d₁ = 1 := deltaBeta_of_pos hr d₁
    rw [htickAmt, hΔβ, ← beta_tick_degree_pos hr m d₁ d₂]
    exact HasType.tick μ Γ (Term.subst0 a t) (outTy 0 a t B) (d₂ + r * d₁) (m + 1) hs
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [Bidegree.smul_zero_left, Bidegree.add_zero] at hs
    have htickAmt : tickAmount 0 d₁ = 1 + d₁.pos + d₁.neg := tickAmount_zero d₁
    have hΔβ : deltaBeta 0 d₁ = 1 + d₁.pos := deltaBeta_zero d₁
    rw [htickAmt, hΔβ, ← beta_tick_degree_zero m d₁ d₂]
    exact HasType.tick μ Γ (Term.subst0 a t) (outTy 0 a t B) d₂ (m + (1 + d₁.pos + d₁.neg)) hs

/-- `beta_tick` step together with type preservation (`da = d₁`, `1 ≤ m`). -/
theorem subject_migration_beta_tick_step
    {μ : Mode} {Y Θ Γ : Ctx} {r m : Nat} {A B : Ty} {f t a : Term}
    {bd1 d₁ d₂ : Bidegree}
    (hf : Term.peelTicks f = (m, .lam r bd1 A t)) (hm : 1 ≤ m)
    (ht : HasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    Step (.app r d₁ f a)
         ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)
         (.tick (m + tickAmount r d₁) (Term.subst0 a t))
         (Bidegree.shift (deltaBeta r d₁)
           ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + tickAmount r d₁) (Term.subst0 a t)) (outTy 0 a t B)
      (Bidegree.shift (deltaBeta r d₁)
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)) :=
  ⟨Step.beta_tick r m d₁ bd1 A f t a d₂ hf hm (deltaBeta_le_ambient_tick r m d₁ d₂),
    subject_migration_typing_tick m ht ha ha0 hadd⟩

/-! ## Open telescopes -/

/--
Telescope form: the contractum is typed in the open context `Ξ ++ Γ`.
(`Step.beta` itself fires with `Ξ = []`; the telescope version is the
workhorse for β under binders.)
-/
theorem subject_migration_open
    {μ : Mode} {Ξ Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {d₁ d₂ : Bidegree}
    (hΞ : Ctx.Closed Ξ)
    (ht : HasType μ (Ξ ++ ⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ (Ξ ++ Γ)
      (.tick (tickAmount r d₁)
        (Term.subst Ξ.length (shiftN Ξ.length a) t))
      (outTy Ξ.length (shiftN Ξ.length a) t B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) := by
  have hs := subst_typing_open_at hΞ ht ha ha0 hadd
  by_cases hr : 1 ≤ r
  · have htickAmt : tickAmount r d₁ = 1 := tickAmount_of_pos hr d₁
    have hΔβ : deltaBeta r d₁ = 1 := deltaBeta_of_pos hr d₁
    rw [htickAmt, hΔβ]
    have htick := HasType.tick μ (Ξ ++ Γ) _ (outTy Ξ.length (shiftN Ξ.length a) t B) (d₂ + r * d₁) 1 hs
    have hd := beta_degree_pos hr d₁ d₂
    simp only at hd
    rw [← hd]
    exact htick
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [Bidegree.smul_zero_left, Bidegree.add_zero] at hs
    have htickAmt : tickAmount 0 d₁ = 1 + d₁.pos + d₁.neg := tickAmount_zero d₁
    have hΔβ : deltaBeta 0 d₁ = 1 + d₁.pos := deltaBeta_zero d₁
    rw [htickAmt, hΔβ]
    have htick := HasType.tick μ (Ξ ++ Γ) _ (outTy Ξ.length (shiftN Ξ.length a) t B) d₂ (1 + d₁.pos + d₁.neg) hs
    have hd := beta_degree_zero d₁ d₂
    simp only at hd
    rw [← hd]
    exact htick

/-! ## Cong-App: Subject Migration with annotation update -/

/-- `d₂ + r̂·𝒮_{Δa}(da) + ⟨1,0⟩ = 𝒮_{r̂·Δa}(d₂ + r̂·da + ⟨1,0⟩)` (`Δa ≤ da⁺`). -/
theorem app_degree_shift (r : Nat) (d₂ da : Bidegree) (Δa : Nat) (h : Δa ≤ da.pos) :
    d₂ + rhat r * Bidegree.shift Δa da + Bidegree.onePos =
      Bidegree.shift (rhat r * Δa) (d₂ + rhat r * da + Bidegree.onePos) := by
  have hmul : rhat r * Δa ≤ rhat r * da.pos := Nat.mul_le_mul_left _ h
  cases d₂; cases da
  simp only [Bidegree.smul_def, Bidegree.shift_def, Bidegree.add_def,
    Bidegree.onePos_def] at *
  apply Bidegree.ext
  · simp only
    rw [Nat.mul_sub]
    omega
  · simp only
    rw [Nat.mul_add]
    omega

/--
**Cong-App-R.**  The annotation is updated in lockstep with the argument:
`f @_{r,d_a} a ▹ f @_{r,𝒮_{Δa} d_a} a'`.  With `da = 𝒮_Δ(d₁)` the new
annotation is again a shift of the declared `d₁` (`Δ + Δa ≤ d₁⁺`), so the
reduct is typed by the *same* application rule.  The ambient degree migrates
by `r̂·Δa`, exactly as `Step.congAppR`.
-/
theorem subject_migration_congAppR
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {r : Nat} {A B : Ty} {f a a' : Term}
    {d₁ d₂ : Bidegree} {Δ Δa : Nat}
    (hf : HasType μ Γ₁ f (.pi r d₁ A B) d₂)
    (_hstep : Step a (Bidegree.shift Δ d₁) a'
      (Bidegree.shift Δa (Bidegree.shift Δ d₁)))
    (ha' : HasType (piArgMode μ r) Γ₂ a' A (Bidegree.shift Δa (Bidegree.shift Δ d₁)))
    (hadd : CtxAddMul Γ₁ Γ₂ Γ r) (hz : r = 0 → Ctx.isZero Γ₂)
    (hΔ : Δ ≤ d₁.pos) (hΔa : Δa ≤ (Bidegree.shift Δ d₁).pos)
    (hB : Ty.Closed B) :
    HasType μ Γ (.app r (Bidegree.shift Δa (Bidegree.shift Δ d₁)) f a') B
      (Bidegree.shift (rhat r * Δa)
        (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos)) := by
  have hsum : Bidegree.shift Δa (Bidegree.shift Δ d₁) = Bidegree.shift (Δ + Δa) d₁ :=
    Bidegree.shift_shift' Δ Δa d₁
  have hle : Δ + Δa ≤ d₁.pos := by
    change Δa ≤ d₁.pos - Δ at hΔa
    omega
  rw [← app_degree_shift r d₂ (Bidegree.shift Δ d₁) Δa hΔa]
  rw [hsum] at ha' ⊢
  exact HasType.app μ Γ₁ Γ₂ Γ r A B f a' d₁ d₂ (Δ + Δa) hf ha' hadd hz hle hB

/-- **Cong-App-L**: the function migrates; the application keeps its annotation. -/
theorem subject_migration_congAppL
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {r : Nat} {A B : Ty} {f' a : Term}
    {d₁ d₂ : Bidegree} {Δ Δf : Nat}
    (hf' : HasType μ Γ₁ f' (.pi r d₁ A B) (Bidegree.shift Δf d₂))
    (ha : HasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δ d₁))
    (hadd : CtxAddMul Γ₁ Γ₂ Γ r) (hz : r = 0 → Ctx.isZero Γ₂)
    (hΔ : Δ ≤ d₁.pos) (hΔf : Δf ≤ d₂.pos) (hB : Ty.Closed B) :
    HasType μ Γ (.app r (Bidegree.shift Δ d₁) f' a) B
      (Bidegree.shift Δf (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos)) := by
  have h := HasType.app μ Γ₁ Γ₂ Γ r A B f' a d₁ (Bidegree.shift Δf d₂) Δ hf' ha hadd hz hΔ hB
  have e : Bidegree.shift Δf d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos =
      Bidegree.shift Δf (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos) := by
    cases d₂; cases d₁
    simp only [Bidegree.smul_def, Bidegree.shift_def, Bidegree.add_def,
      Bidegree.onePos_def] at *
    apply Bidegree.ext <;> simp only <;> omega
  rw [e] at h
  exact h

/-! ## Let-β: Subject Migration (closed codomain, empty context) -/

/--
`tick (m+1) (v[a,b])` at the let-β degree.  The components `a`, `b` and the
result live in the empty context; `C` closed so substitution does not change
the codomain.  `b` is weakened under an unused copy of the `A` binder so the
first substitution replaces `y` without capturing `x`.
-/
theorem subject_migration_let_contractum
    {μ : Mode} {A B C : Ty} {a b v : Term} {d₁ d₂ dv : Bidegree}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hC : Ty.Closed C)
    (ha : HasType μ [] a A d₁)
    (hb : HasType μ [] b B d₂)
    (hv : HasType μ [⟨1, B, d₂⟩, ⟨1, A, d₁⟩] v C (dv + d₁ + d₂))
    (m : Nat) :
    HasType μ []
      (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v))) C
      (Bidegree.shift 1
        ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)) := by
  have hbE : HasType Mode.erased [] b B d₂ := by
    cases μ with
    | erased => exact hb
    | runtime => exact hb.toErased
  have haE : HasType Mode.erased [] a A d₁ := by
    cases μ with
    | erased => exact ha
    | runtime => exact ha.toErased
  have hbW : HasType μ [⟨0, A, d₁⟩] (Term.shift 0 b) B d₂ := by
    have hw := HasType.weaken0 μ [] A d₁ b (Term.shift 0 b) B d₂ hA hb rfl
    simpa [Ty.shift_closed hB 0] using hw
  have hbW0 : d₂.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx [⟨0, A, d₁⟩]) (Term.shift 0 b) B d₂ := by
    intro _
    have hw := HasType.weaken0 Mode.erased [] A d₁ b (Term.shift 0 b) B d₂ hA hbE rfl
    simpa [Ctx.zeroCtx, Ctx.zeroify, Ty.shift_closed hB 0] using hw
  have ha0 : d₁.pos = 0 → HasType Mode.erased (Ctx.zeroCtx ([] : Ctx)) a A d₁ :=
    fun _ => haE
  have hmid : CtxAddMul [⟨1, A, d₁⟩] [⟨0, A, d₁⟩] [⟨1, A, d₁⟩] 1 := by
    show CtxAdd [⟨1, A, d₁⟩] (Ctx.smul 1 [⟨0, A, d₁⟩]) [⟨1, A, d₁⟩]
    rw [Ctx.smul_one]
    exact CtxAdd.cons CtxAdd.nil
  have hsub1 := subst_typing hv hbW hbW0 hmid
  have hsub1' : HasType μ [⟨1, A, d₁⟩]
      (Term.subst 0 (Term.shift 0 b) v) C (dv + d₁ + d₂) := by
    simpa [outTy_of_closed hC, Term.subst0] using hsub1
  have hsub2 := subst_typing hsub1' ha ha0 (CtxAddMul.nil 1)
  have hsub2' : HasType μ []
      (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)) C (dv + d₁ + d₂) := by
    simpa [outTy_of_closed hC, Term.subst0] using hsub2
  have htick := HasType.tick μ [] _ C (dv + d₁ + d₂) (m + 1) hsub2'
  have hdeg :
      (⟨(dv + d₁ + d₂).pos, (dv + d₁ + d₂).neg + (m + 1)⟩ : Bidegree) =
        Bidegree.shift 1
          ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos) := by
    cases d₁; cases d₂; cases dv
    apply Bidegree.ext <;>
      simp only [Bidegree.add_def, Bidegree.onePos_def, Bidegree.shift_def] <;> omega
  rw [hdeg] at htick
  exact htick

/-- Let-β step together with type preservation of the contractum (`C` closed). -/
theorem subject_migration_letBeta_step
    {μ : Mode} {A B C : Ty} {a b v : Term} {d₁ d₂ dv : Bidegree}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hC : Ty.Closed C)
    (ha : HasType μ [] a A d₁)
    (hb : HasType μ [] b B d₂)
    (hv : HasType μ [⟨1, B, d₂⟩, ⟨1, A, d₁⟩] v C (dv + d₁ + d₂)) :
    Step (.letPair (.pair a b) v)
         (d₁ + d₂ + dv + Bidegree.onePos)
         (.tick 1 (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)))
         (Bidegree.shift 1 (d₁ + d₂ + dv + Bidegree.onePos)) ∧
    HasType μ []
      (.tick 1 (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v))) C
      (Bidegree.shift 1 (d₁ + d₂ + dv + Bidegree.onePos)) := by
  have hΔ : 1 ≤ (d₁ + d₂ + dv + Bidegree.onePos).pos := by
    cases d₁; cases d₂; cases dv
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  refine ⟨Step.letBeta a b v d₁ d₂ dv hΔ, ?_⟩
  simpa using subject_migration_let_contractum hA hB hC ha hb hv 0

/-- Tick-spine let-β together with type preservation of the contractum (`C` closed). -/
theorem subject_migration_letBeta_tick_step
    {μ : Mode} {A B C : Ty} {u a b v : Term} {d₁ d₂ dv : Bidegree} {m : Nat}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hC : Ty.Closed C)
    (ha : HasType μ [] a A d₁)
    (hb : HasType μ [] b B d₂)
    (hv : HasType μ [⟨1, B, d₂⟩, ⟨1, A, d₁⟩] v C (dv + d₁ + d₂))
    (hu : Term.peelTicks u = (m, .pair a b)) (hm : 1 ≤ m) :
    Step (.letPair u v)
         ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)
         (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)))
         (Bidegree.shift 1
           ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)) ∧
    HasType μ []
      (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v))) C
      (Bidegree.shift 1
        ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)) := by
  have hΔ : 1 ≤
      ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos).pos := by
    cases d₁; cases d₂; cases dv
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  exact ⟨Step.letBeta_tick m u a b v d₁ d₂ dv hu hm hΔ,
    subject_migration_let_contractum hA hB hC ha hb hv m⟩

/-! ## Cubical β: Subject Migration -/

theorem subject_migration_iBeta0
    {μ : Mode} {Γ : Ctx} {A : Ty} {t0 : Term} {d : Bidegree}
    (ht0 : HasType μ Γ t0 A d) :
    HasType μ Γ (.tick 1 t0) A (Bidegree.shift 1 (d + Bidegree.onePos)) := by
  rw [← tick1_degree_eq d]
  exact HasType.tick μ Γ t0 A d 1 ht0

theorem subject_migration_iBeta1
    {μ : Mode} {Γ : Ctx} {A : Ty} {t1 : Term} {dΔ : Bidegree}
    (ht1 : HasType μ Γ t1 A dΔ) :
    HasType μ Γ (.tick 1 t1) A (Bidegree.shift 1 (dΔ + Bidegree.onePos)) :=
  subject_migration_iBeta0 ht1

theorem subject_migration_iBeta0_step
    {μ : Mode} {Γ : Ctx} (Δ : Nat) {A : Ty} (t0 t1 : Term) (d : Bidegree)
    (ht0 : HasType μ Γ t0 A d) :
    Step (.iApp0 (.iLam Δ t0 t1)) (d + Bidegree.onePos)
         (.tick 1 t0) (Bidegree.shift 1 (d + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 t0) A (Bidegree.shift 1 (d + Bidegree.onePos)) := by
  have hpos : 1 ≤ (d + Bidegree.onePos).pos := by
    cases d; simp only [Bidegree.add_def, Bidegree.onePos_def]; omega
  exact ⟨Step.iBeta0 Δ t0 t1 d hpos, subject_migration_iBeta0 ht0⟩

theorem subject_migration_iBeta1_step
    {μ : Mode} {Γ : Ctx} (Δ : Nat) {A : Ty} (t0 t1 : Term) (d : Bidegree)
    (hΔ : Δ ≤ d.pos)
    (ht1 : HasType μ Γ t1 A (Bidegree.shift Δ d)) :
    Step (.iApp1 (.iLam Δ t0 t1)) (Bidegree.shift Δ d + Bidegree.onePos)
         (.tick 1 t1) (Bidegree.shift 1 (Bidegree.shift Δ d + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 t1) A
      (Bidegree.shift 1 (Bidegree.shift Δ d + Bidegree.onePos)) := by
  have hpos : 1 ≤ (Bidegree.shift Δ d + Bidegree.onePos).pos := by
    cases d; simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]; omega
  exact ⟨Step.iBeta1 Δ t0 t1 d hΔ hpos, subject_migration_iBeta1 ht1⟩

/-- Nested-tick `iBeta0_tick`: `tick (m+1) t0` at `𝒮₁(⟨d⁺, d⁻+m⟩ + ⟨1,0⟩)`. -/
theorem subject_migration_iBeta0_tick
    {μ : Mode} {Γ : Ctx} {A : Ty} {t0 : Term} {d : Bidegree} (m : Nat)
    (ht0 : HasType μ Γ t0 A d) :
    HasType μ Γ (.tick (m + 1) t0) A
      (Bidegree.shift 1 ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos)) := by
  have h := HasType.tick μ Γ t0 A d (m + 1) ht0
  have e : (⟨d.pos, d.neg + (m + 1)⟩ : Bidegree) =
      Bidegree.shift 1 ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos) := by
    apply Bidegree.ext <;> simp only [Bidegree.shift_def, Bidegree.add_def,
      Bidegree.onePos_def] <;> omega
  rw [e] at h
  exact h

/-- Nested-tick `iBeta1_tick`. -/
theorem subject_migration_iBeta1_tick
    {μ : Mode} {Γ : Ctx} {A : Ty} {t1 : Term} {d : Bidegree} (Δpath m : Nat)
    (hΔ : Δpath ≤ d.pos)
    (ht1 : HasType μ Γ t1 A (Bidegree.shift Δpath d)) :
    HasType μ Γ (.tick (m + 1) t1) A
      (Bidegree.shift 1
        (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos)) := by
  have h := HasType.tick μ Γ t1 A (Bidegree.shift Δpath d) (m + 1) ht1
  have e : (⟨(Bidegree.shift Δpath d).pos, (Bidegree.shift Δpath d).neg + (m + 1)⟩ : Bidegree) =
      Bidegree.shift 1 (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos) := by
    apply Bidegree.ext <;> simp only [Bidegree.shift_def, Bidegree.add_def,
      Bidegree.onePos_def] <;> omega
  rw [e] at h
  exact h

/-! ## Hom composition: unit laws and congruence -/

theorem comp_tick_degree_left (m : Nat) (bd₂ : Bidegree) :
    (⟨bd₂.pos, bd₂.neg + (m + 1)⟩ : Bidegree) =
      Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos) := by
  apply Bidegree.ext
  · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
    omega
  · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
    omega

theorem comp_tick_degree_right (m : Nat) (bd₁ : Bidegree) :
    (⟨bd₁.pos, bd₁.neg + (m + 1)⟩ : Bidegree) =
      Bidegree.shift 1 (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos) := by
  apply Bidegree.ext
  · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
    omega
  · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
    omega

/--
Left unit. A `HasType.comp` whose left factor is `HasType.refl` (degree `⟨0,0⟩`)
types the redex at `⟨0,0⟩ + bd₂ + ⟨1,0⟩`; the contractum is `tick 1 φ` at
`𝒮₁` of that degree.
-/
theorem subject_migration_comp_refl_l
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {bd₂ : Bidegree}
    (hphi : HasType μ Γ phi (.hom k A p q) bd₂) :
    Step (.comp k (.refl k p) phi)
        ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)
        (.tick 1 phi)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 phi) (.hom k A p q)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos := by
    cases bd₂
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ phi (.hom k A p q) bd₂ 1 hphi
  rw [comp_tick_degree_left 0 bd₂] at htick
  exact ⟨Step.comp_refl_l k p phi bd₂ hpos, htick⟩

/-- Tick-spine left unit, `1 ≤ m`: `tick (m+1) φ` at `𝒮₁(⟨0,m⟩ + bd₂ + ⟨1,0⟩)`. -/
theorem subject_migration_comp_refl_l_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p q phi1 phi : Term} {bd₂ : Bidegree}
    (hpeel : Term.peelTicks phi1 = (m, .refl k p)) (hm : 1 ≤ m)
    (hphi : HasType μ Γ phi (.hom k A p q) bd₂) :
    Step (.comp k phi1 phi)
        ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)
        (.tick (m + 1) phi)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + 1) phi) (.hom k A p q)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos := by
    cases bd₂
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ phi (.hom k A p q) bd₂ (m + 1) hphi
  rw [comp_tick_degree_left m bd₂] at htick
  exact ⟨Step.comp_refl_l_tick k m phi1 phi p bd₂ hpeel hm hpos, htick⟩

/-- Right unit. The contractum is `tick 1 φ` at `𝒮₁(bd₁ + ⟨0,0⟩ + ⟨1,0⟩)`. -/
theorem subject_migration_comp_refl_r
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {bd₁ : Bidegree}
    (hphi : HasType μ Γ phi (.hom k A p q) bd₁) :
    Step (.comp k phi (.refl k q))
        (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 phi)
        (Bidegree.shift 1 (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 phi) (.hom k A p q)
      (Bidegree.shift 1 (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bd₁
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ phi (.hom k A p q) bd₁ 1 hphi
  rw [comp_tick_degree_right 0 bd₁] at htick
  exact ⟨Step.comp_refl_r k phi q bd₁ hpos, htick⟩

/-- Tick-spine right unit, `1 ≤ m`. -/
theorem subject_migration_comp_refl_r_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p q phi phi2 : Term} {bd₁ : Bidegree}
    (hpeel : Term.peelTicks phi2 = (m, .refl k q)) (hm : 1 ≤ m)
    (hphi : HasType μ Γ phi (.hom k A p q) bd₁) :
    Step (.comp k phi phi2)
        (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) phi)
        (Bidegree.shift 1 (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + 1) phi) (.hom k A p q)
      (Bidegree.shift 1 (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bd₁
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ phi (.hom k A p q) bd₁ (m + 1) hphi
  rw [comp_tick_degree_right m bd₁] at htick
  exact ⟨Step.comp_refl_r_tick k m phi phi2 q bd₁ hpeel hm hpos, htick⟩

/-- Cong-Cell on the left factor of `comp`. Requires `Δ₁ ≤ bd₁⁺`. -/
theorem subject_migration_congCompL
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w phi1' phi2 : Term}
    {bd₁ bd₂ : Bidegree} {Δ₁ : Nat}
    (hk : 1 ≤ k) (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q)
    (hw : Term.Closed w)
    (h1 : HasType μ Γ₁ phi1' (.hom k A p q) (Bidegree.shift Δ₁ bd₁))
    (h2 : HasType μ Γ₂ phi2 (.hom k A q w) bd₂)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₁ ≤ bd₁.pos) :
    HasType μ Γ (.comp k phi1' phi2) (.hom k A p w)
      (Bidegree.shift Δ₁ (bd₁ + bd₂ + Bidegree.onePos)) := by
  have h := HasType.comp μ Γ₁ Γ₂ Γ k A p q w phi1' phi2
      (Bidegree.shift Δ₁ bd₁) bd₂ hk hA hp hq hw h1 h2 hadd
  have e : Bidegree.shift Δ₁ bd₁ + bd₂ + Bidegree.onePos =
      Bidegree.shift Δ₁ (bd₁ + bd₂ + Bidegree.onePos) := by
    cases bd₁; cases bd₂
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

/-- Cong-Cell on the right factor of `comp`. Requires `Δ₂ ≤ bd₂⁺`. -/
theorem subject_migration_congCompR
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w phi1 phi2' : Term}
    {bd₁ bd₂ : Bidegree} {Δ₂ : Nat}
    (hk : 1 ≤ k) (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q)
    (hw : Term.Closed w)
    (h1 : HasType μ Γ₁ phi1 (.hom k A p q) bd₁)
    (h2 : HasType μ Γ₂ phi2' (.hom k A q w) (Bidegree.shift Δ₂ bd₂))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₂ ≤ bd₂.pos) :
    HasType μ Γ (.comp k phi1 phi2') (.hom k A p w)
      (Bidegree.shift Δ₂ (bd₁ + bd₂ + Bidegree.onePos)) := by
  have h := HasType.comp μ Γ₁ Γ₂ Γ k A p q w phi1 phi2' bd₁
      (Bidegree.shift Δ₂ bd₂) hk hA hp hq hw h1 h2 hadd
  have e : bd₁ + Bidegree.shift Δ₂ bd₂ + Bidegree.onePos =
      Bidegree.shift Δ₂ (bd₁ + bd₂ + Bidegree.onePos) := by
    cases bd₁; cases bd₂
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

/-! ## Inverse cancellation and whiskering -/

theorem subject_migration_inv_cancel_r
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree} {dp : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Closed A) (hpC : Term.Closed p)
    (hp : HasType Mode.erased Γ p A ⟨0, dp⟩)
    (_hphi : HasType μ Γ phi (.hom k A p q) d) :
    Step (.comp k phi (.inv k phi))
        (d + d + Bidegree.onePos)
        (.tick (2 * (d.pos + d.neg) + 1) (.refl k p))
        (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) (.hom k A p p)
      (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) := by
  have hk1 : 1 ≤ k := by omega
  have hrefl := HasType.refl μ Γ k A p dp hk1 hA hpC hp hz
  have htick := HasType.tick μ Γ (.refl k p) (.hom k A p p) ⟨0, 0⟩
      (2 * (d.pos + d.neg) + 1) hrefl
  have e : (⟨(⟨0, 0⟩ : Bidegree).pos,
      (⟨0, 0⟩ : Bidegree).neg + (2 * (d.pos + d.neg) + 1)⟩ : Bidegree) =
      Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos) := by
    cases d
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at htick
  exact ⟨Step.inv_cancel_r k phi p d hk, htick⟩

theorem subject_migration_inv_cancel_l
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree} {dq : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Closed A) (hqC : Term.Closed q)
    (hq : HasType Mode.erased Γ q A ⟨0, dq⟩)
    (_hphi : HasType μ Γ phi (.hom k A p q) d) :
    Step (.comp k (.inv k phi) phi)
        (d + d + Bidegree.onePos)
        (.tick (2 * (d.pos + d.neg) + 1) (.refl k q))
        (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (2 * (d.pos + d.neg) + 1) (.refl k q)) (.hom k A q q)
      (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) := by
  have hk1 : 1 ≤ k := by omega
  have hrefl := HasType.refl μ Γ k A q dq hk1 hA hqC hq hz
  have htick := HasType.tick μ Γ (.refl k q) (.hom k A q q) ⟨0, 0⟩
      (2 * (d.pos + d.neg) + 1) hrefl
  have e : (⟨(⟨0, 0⟩ : Bidegree).pos,
      (⟨0, 0⟩ : Bidegree).neg + (2 * (d.pos + d.neg) + 1)⟩ : Bidegree) =
      Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos) := by
    cases d
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at htick
  exact ⟨Step.inv_cancel_l k phi q d hk, htick⟩

theorem subject_migration_congInv
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi' : Term} {d : Bidegree} {Δ : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q)
    (hphi' : HasType μ Γ phi' (.hom k A p q) (Bidegree.shift Δ d)) :
    HasType μ Γ (.inv k phi') (.hom k A q p) (Bidegree.shift Δ d) :=
  HasType.inv μ Γ k A p q phi' (Bidegree.shift Δ d) hk hz hA hp hq hphi'

theorem subject_migration_whiskerL_refl
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p w alpha : Term} {bdA : Bidegree}
    (halpha : HasType μ Γ alpha (.hom (k + 1) A p w) bdA) :
    Step (.whiskerL k (.refl k p) alpha)
        ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)
        (.tick 1 alpha)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 alpha) (.hom (k + 1) A p w)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ alpha (.hom (k + 1) A p w) bdA 1 halpha
  rw [comp_tick_degree_left 0 bdA] at htick
  exact ⟨Step.whiskerL_refl k p alpha bdA hpos, htick⟩

theorem subject_migration_whiskerL_refl_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p w f alpha : Term} {bdA : Bidegree}
    (hf : Term.peelTicks f = (m, .refl k p)) (hm : 1 ≤ m)
    (halpha : HasType μ Γ alpha (.hom (k + 1) A p w) bdA) :
    Step (.whiskerL k f alpha)
        ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)
        (.tick (m + 1) alpha)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + 1) alpha) (.hom (k + 1) A p w)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ alpha (.hom (k + 1) A p w) bdA (m + 1) halpha
  rw [comp_tick_degree_left m bdA] at htick
  exact ⟨Step.whiskerL_refl_tick k m f alpha p bdA hf hm hpos, htick⟩

theorem subject_migration_whiskerR_refl
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q alpha : Term} {bdA : Bidegree}
    (halpha : HasType μ Γ alpha (.hom (k + 1) A p q) bdA) :
    Step (.whiskerR k alpha (.refl k q))
        (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 alpha)
        (Bidegree.shift 1 (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 alpha) (.hom (k + 1) A p q)
      (Bidegree.shift 1 (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ alpha (.hom (k + 1) A p q) bdA 1 halpha
  rw [comp_tick_degree_right 0 bdA] at htick
  exact ⟨Step.whiskerR_refl k alpha q bdA hpos, htick⟩

theorem subject_migration_whiskerR_refl_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p q alpha f : Term} {bdA : Bidegree}
    (hf : Term.peelTicks f = (m, .refl k q)) (hm : 1 ≤ m)
    (halpha : HasType μ Γ alpha (.hom (k + 1) A p q) bdA) :
    Step (.whiskerR k alpha f)
        (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) alpha)
        (Bidegree.shift 1 (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + 1) alpha) (.hom (k + 1) A p q)
      (Bidegree.shift 1 (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := HasType.tick μ Γ alpha (.hom (k + 1) A p q) bdA (m + 1) halpha
  rw [comp_tick_degree_right m bdA] at htick
  exact ⟨Step.whiskerR_refl_tick k m alpha f q bdA hf hm hpos, htick⟩

theorem subject_migration_congWhiskerL1
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w f' alpha : Term}
    {bdF bdA : Bidegree} {Δ₁ : Nat}
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q) (hw : Term.Closed w)
    (h1 : HasType μ Γ₁ f' (.hom k A p q) (Bidegree.shift Δ₁ bdF))
    (h2 : HasType μ Γ₂ alpha (.hom (k + 1) A q w) bdA)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₁ ≤ bdF.pos) :
    HasType μ Γ (.whiskerL k f' alpha) (.hom (k + 1) A p w)
      (Bidegree.shift Δ₁ (bdF + bdA + Bidegree.onePos)) := by
  have h := HasType.whiskerL μ Γ₁ Γ₂ Γ k A p q w f' alpha
      (Bidegree.shift Δ₁ bdF) bdA hA hp hq hw h1 h2 hadd
  have e : Bidegree.shift Δ₁ bdF + bdA + Bidegree.onePos =
      Bidegree.shift Δ₁ (bdF + bdA + Bidegree.onePos) := by
    cases bdF; cases bdA
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

theorem subject_migration_congWhiskerL2
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w f alpha' : Term}
    {bdF bdA : Bidegree} {Δ₂ : Nat}
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q) (hw : Term.Closed w)
    (h1 : HasType μ Γ₁ f (.hom k A p q) bdF)
    (h2 : HasType μ Γ₂ alpha' (.hom (k + 1) A q w) (Bidegree.shift Δ₂ bdA))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₂ ≤ bdA.pos) :
    HasType μ Γ (.whiskerL k f alpha') (.hom (k + 1) A p w)
      (Bidegree.shift Δ₂ (bdF + bdA + Bidegree.onePos)) := by
  have h := HasType.whiskerL μ Γ₁ Γ₂ Γ k A p q w f alpha' bdF
      (Bidegree.shift Δ₂ bdA) hA hp hq hw h1 h2 hadd
  have e : bdF + Bidegree.shift Δ₂ bdA + Bidegree.onePos =
      Bidegree.shift Δ₂ (bdF + bdA + Bidegree.onePos) := by
    cases bdF; cases bdA
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

theorem subject_migration_congWhiskerR1
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w alpha' f : Term}
    {bdA bdF : Bidegree} {Δ₁ : Nat}
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q) (hw : Term.Closed w)
    (h1 : HasType μ Γ₁ alpha' (.hom (k + 1) A p q) (Bidegree.shift Δ₁ bdA))
    (h2 : HasType μ Γ₂ f (.hom k A q w) bdF)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₁ ≤ bdA.pos) :
    HasType μ Γ (.whiskerR k alpha' f) (.hom (k + 1) A p w)
      (Bidegree.shift Δ₁ (bdA + bdF + Bidegree.onePos)) := by
  have h := HasType.whiskerR μ Γ₁ Γ₂ Γ k A p q w alpha' f
      (Bidegree.shift Δ₁ bdA) bdF hA hp hq hw h1 h2 hadd
  have e : Bidegree.shift Δ₁ bdA + bdF + Bidegree.onePos =
      Bidegree.shift Δ₁ (bdA + bdF + Bidegree.onePos) := by
    cases bdA; cases bdF
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

theorem subject_migration_congWhiskerR2
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w alpha f' : Term}
    {bdA bdF : Bidegree} {Δ₂ : Nat}
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q) (hw : Term.Closed w)
    (h1 : HasType μ Γ₁ alpha (.hom (k + 1) A p q) bdA)
    (h2 : HasType μ Γ₂ f' (.hom k A q w) (Bidegree.shift Δ₂ bdF))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₂ ≤ bdF.pos) :
    HasType μ Γ (.whiskerR k alpha f') (.hom (k + 1) A p w)
      (Bidegree.shift Δ₂ (bdA + bdF + Bidegree.onePos)) := by
  have h := HasType.whiskerR μ Γ₁ Γ₂ Γ k A p q w alpha f' bdA
      (Bidegree.shift Δ₂ bdF) hA hp hq hw h1 h2 hadd
  have e : bdA + Bidegree.shift Δ₂ bdF + Bidegree.onePos =
      Bidegree.shift Δ₂ (bdA + bdF + Bidegree.onePos) := by
    cases bdA; cases bdF
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

/-! ## Closed-motive transport and dirJ -/

theorem subject_migration_transport_refl
    {μ : Mode} {Γ : Ctx} {B : Ty} {p u : Term} {bdu : Bidegree}
    (hu : HasType μ Γ u B bdu) :
    Step (.transport (.refl 1 p) u)
        ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)
        (.tick 1 u)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 u) B
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos).pos := by
    cases bdu; simp only [Bidegree.add_def, Bidegree.onePos_def]; omega
  have htick := HasType.tick μ Γ u B bdu 1 hu
  rw [comp_tick_degree_left 0 bdu] at htick
  exact ⟨Step.transport_refl p u bdu hpos, htick⟩

theorem subject_migration_transport_refl_tick
    {μ : Mode} {Γ : Ctx} {B : Ty} {phi u p : Term} {bdu : Bidegree} {m : Nat}
    (hpeel : Term.peelTicks phi = (m, .refl 1 p)) (hm : 1 ≤ m)
    (hu : HasType μ Γ u B bdu) :
    Step (.transport phi u)
        ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)
        (.tick (m + 1) u)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + 1) u) B
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos).pos := by
    cases bdu; simp only [Bidegree.add_def, Bidegree.onePos_def]; omega
  have htick := HasType.tick μ Γ u B bdu (m + 1) hu
  rw [comp_tick_degree_left m bdu] at htick
  exact ⟨Step.transport_refl_tick m phi u p bdu hpeel hm hpos, htick⟩

theorem subject_migration_dirJ_refl
    {μ : Mode} {Γ : Ctx} {P : Ty} {k : Nat} {d p : Term} {bdd : Bidegree}
    (hd : HasType μ Γ d P bdd) :
    Step (.dirJ P d (.refl k p))
        (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 d)
        (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 d) P
      (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bdd; simp only [Bidegree.add_def, Bidegree.onePos_def]; omega
  have htick := HasType.tick μ Γ d P bdd 1 hd
  rw [comp_tick_degree_right 0 bdd] at htick
  exact ⟨Step.dirJ_refl k P d p bdd hpos, htick⟩

theorem subject_migration_dirJ_refl_tick
    {μ : Mode} {Γ : Ctx} {P : Ty} {k m : Nat} {d phi p : Term} {bdd : Bidegree}
    (hpeel : Term.peelTicks phi = (m, .refl k p)) (hm : 1 ≤ m)
    (hd : HasType μ Γ d P bdd) :
    Step (.dirJ P d phi)
        (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) d)
        (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType μ Γ (.tick (m + 1) d) P
      (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bdd; simp only [Bidegree.add_def, Bidegree.onePos_def]; omega
  have htick := HasType.tick μ Γ d P bdd (m + 1) hd
  rw [comp_tick_degree_right m bdd] at htick
  exact ⟨Step.dirJ_refl_tick k m P d phi p bdd hpeel hm hpos, htick⟩

theorem subject_migration_congTransport
    {μ : Mode} {Γz Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q phi' u : Term}
    {dp dq : Nat} {bdφ bdu : Bidegree} {Δ : Nat}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hpC : Term.Closed p) (hqC : Term.Closed q)
    (hz : Ctx.isZero Γz) (hpol : dp ≤ dq)
    (hp : HasType Mode.erased Γz p A ⟨0, dp⟩)
    (hq : HasType Mode.erased Γz q A ⟨0, dq⟩)
    (hphi' : HasType μ Γ₁ phi' (.hom 1 A p q) (Bidegree.shift Δ bdφ))
    (hu : HasType μ Γ₂ u B bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ ≤ bdφ.pos) :
    HasType μ Γ (.transport phi' u) B
      (Bidegree.shift Δ (bdφ + bdu + Bidegree.onePos)) := by
  have h := HasType.transport μ Γz Γ₁ Γ₂ Γ A B p q dp dq phi' u
      (Bidegree.shift Δ bdφ) bdu hA hB hpC hqC hz hpol hp hq hphi' hu hadd
  have e : Bidegree.shift Δ bdφ + bdu + Bidegree.onePos =
      Bidegree.shift Δ (bdφ + bdu + Bidegree.onePos) := by
    cases bdφ; cases bdu
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

theorem subject_migration_congDirJ
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A P : Ty} {p q d phi' : Term}
    {bdd bdφ : Bidegree} {Δ : Nat}
    (hA : Ty.Closed A) (hP : Ty.Closed P) (hpC : Term.Closed p) (hqC : Term.Closed q)
    (hd : HasType μ Γ₁ d P bdd)
    (hphi' : HasType μ Γ₂ phi' (.hom k A p q) (Bidegree.shift Δ bdφ))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ ≤ bdφ.pos) :
    HasType μ Γ (.dirJ P d phi') P
      (Bidegree.shift Δ (bdd + bdφ + Bidegree.onePos)) := by
  have h := HasType.dirJ μ Γ₁ Γ₂ Γ k A P p q d phi' bdd (Bidegree.shift Δ bdφ)
      hA hP hpC hqC hd hphi' hadd
  have e : bdd + Bidegree.shift Δ bdφ + Bidegree.onePos =
      Bidegree.shift Δ (bdd + bdφ + Bidegree.onePos) := by
    cases bdd; cases bdφ
    apply Bidegree.ext
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢
      omega
    · simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
      omega
  rw [e] at h
  exact h

end QCDTT
