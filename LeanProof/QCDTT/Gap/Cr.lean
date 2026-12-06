/-
  Supplementary lemmas for `thm:cr`, `lem:aux-deginit-coords` (iii), and `def:termcube`.

  * `BSteps.congAppR0`, `thm_cr_operational`: the general CbV/CbN schedule at the
    erasure boundary `r = 0`.  The CbV argument run (`Cong-App-R₀`, any length) to a
    crystal is forced to land at `⟨0, d₁⁺ + d₁⁻⟩`; the unit β then closes the run at
    `degFinal 0 d₁ d₂`, which is also the endpoint of the one-step CbN β.  The two
    endpoint terms are `tick τ (t[a'/x])` and `tick τ (t[a/x])`; they coincide when
    `x` does not occur in `t` (`thm_cr_terms_eq`) and differ in general
    (`thm_cr_terms_ne`, untyped body `t = var 0`).
  * `aux_deginit_coords`: (i)–(iii) of `lem:aux-deginit-coords` for every `r`.
  * `DTermCubeChained`: term cubes whose edges are `BSteps` between vertex
    bidegrees; every edge spends exactly its axis budget.
-/
import LeanProof.QCDTT

namespace QCDTT
namespace Gap

open DirectedCubical

/-! ## Index transport for `BSteps` -/

theorem BSteps.congr_idx {t t' u : Term} {d d' e : Bidegree} {n m σ s : Nat}
    (h : BSteps t d t' d' n σ) (h1 : t' = u) (h2 : d' = e) (h3 : n = m) (h4 : σ = s) :
    BSteps t d u e m s := by
  subst h1 h2 h3 h4
  exact h

/-! ## (a) `thm:cr`, operational part -/

/--
Multi-step **Cong-App-R₀**: every argument run `a ▹* a'` (budget `σ`) lifts to a run of
`f @_{0,da} a` with the annotation updated in lockstep; the ambient budget is the same `σ`
(since `r̂(0) = 1`).
-/
theorem BSteps.congAppR0 {f a a' : Term} {da da' : Bidegree} {n σ : Nat} (d₂ : Bidegree)
    (h : BSteps a da a' da' n σ) :
    BSteps (.app 0 da f a) (d₂ + rhat 0 * da + Bidegree.onePos)
      (.app 0 da' f a') (d₂ + rhat 0 * da' + Bidegree.onePos) n σ := by
  induction h with
  | nil t d => exact BSteps.nil _ _
  | @cons t t₁ t'' d d'' n σ Δ hs _ ih =>
      have hΔ : Δ ≤ d.pos := by
        obtain ⟨Δ', _, hle, hsh⟩ := step_is_shift hs
        have := shift_neg_inj hsh
        omega
      have hamb : rhat 0 * Δ ≤ (d₂ + rhat 0 * d + Bidegree.onePos).pos := by
        simp only [rhat_zero, Nat.one_mul, Bidegree.add_def, Bidegree.smul_def,
          Bidegree.onePos_def]
        omega
      have hstep := Step.congAppR 0 d f t t₁ d₂ Δ hs hamb rfl
      have hdeg : d₂ + rhat 0 * Bidegree.shift Δ d + Bidegree.onePos =
          Bidegree.shift (rhat 0 * Δ) (d₂ + rhat 0 * d + Bidegree.onePos) :=
        app_degree_shift 0 d₂ d Δ hΔ
      rw [hdeg] at ih
      exact BSteps.cons_eq Δ hstep (by rw [rhat_zero, Nat.one_mul]) ih

/--
**`thm:cr`, operational part (general, `r = 0`).**

Hypotheses (as in the paper): the argument `a`, annotated at its declared bidegree `d₁`,
reduces (any number `n` of steps, total budget `σ`) to a crystal `a'` (`d_a⁺ = 0`).

Conclusions:
1. the crystal is forced: `σ = d₁⁺`, `bd_a = ⟨0, d₁⁺ + d₁⁻⟩`, `n ≤ d₁⁺`;
2. the final β at `bd_a` is the `lem:aux-beta-migration`(ii) ledger at `bd_a`:
   `Δ_β(0,bd_a) = 1`, `τ(0,bd_a) = 1 + d₁⁺ + d₁⁻`, post-β degree `⟨d₂⁺, d₂⁻ + τ(0,bd_a)⟩`;
3. CbV: `n` congruence steps then unit β, `n + 1` steps of total budget `d₁⁺ + 1`, from
   `degInit 0 d₁ d₂` to `tick_τ(t[a'/x])` at `degFinal 0 d₁ d₂`;
4. CbN: one β of budget `Δ_β(0,d₁) = 1 + d₁⁺` to `tick_τ(t[a/x])` at the same
   `degFinal 0 d₁ d₂`, with the same tick count `τ(0,d₁) = τ(0,bd_a)`;
5. mass is conserved and `degFinal 0 d₁ d₂ = ⟨d₂⁺, d₂⁻ + 1 + d₁⁺ + d₁⁻⟩`.
-/
theorem thm_cr_operational {bd1 : Bidegree} {A : Ty} {t a a' : Term}
    {d₁ d₂ da' : Bidegree} {n σ : Nat}
    (hCbV : BSteps a d₁ a' da' n σ) (hcrys : da'.pos = 0) :
    (σ = d₁.pos ∧ da' = ⟨0, d₁.pos + d₁.neg⟩ ∧ n ≤ d₁.pos) ∧
    (deltaBeta 0 da' = 1 ∧ tickAmount 0 da' = 1 + d₁.pos + d₁.neg ∧
      Bidegree.shift (deltaBeta 0 da') (degInit 0 da' d₂) =
        ⟨d₂.pos, d₂.neg + tickAmount 0 da'⟩) ∧
    BSteps (.app 0 d₁ (.lam 0 bd1 A t) a) (degInit 0 d₁ d₂)
      (.tick (1 + d₁.pos + d₁.neg) (Term.subst0 a' t)) (degFinal 0 d₁ d₂)
      (n + 1) (d₁.pos + 1) ∧
    (BSteps (.app 0 d₁ (.lam 0 bd1 A t) a) (degInit 0 d₁ d₂)
      (.tick (1 + d₁.pos + d₁.neg) (Term.subst0 a t)) (degFinal 0 d₁ d₂)
      1 (1 + d₁.pos) ∧
      deltaBeta 0 d₁ = 1 + d₁.pos ∧ tickAmount 0 d₁ = tickAmount 0 da') ∧
    (degFinal 0 d₁ d₂).mass = (degInit 0 d₁ d₂).mass ∧
    degFinal 0 d₁ d₂ = ⟨d₂.pos, d₂.neg + (1 + d₁.pos + d₁.neg)⟩ := by
  have hσ : σ = d₁.pos := hCbV.crystal_budget hcrys
  have hda' : da' = ⟨0, d₁.pos + d₁.neg⟩ := by
    rw [hCbV.eq_shift, hσ]
    apply Bidegree.ext
    · change d₁.pos - d₁.pos = 0; omega
    · change d₁.neg + d₁.pos = d₁.pos + d₁.neg; omega
  have hn : n ≤ d₁.pos := hCbV.length_le_pos
  have hΔβ' : deltaBeta 0 da' = 1 := by rw [deltaBeta_zero, hcrys]
  have hτ' : tickAmount 0 da' = 1 + d₁.pos + d₁.neg := by
    rw [tickAmount_zero, hda']
    show 1 + 0 + (d₁.pos + d₁.neg) = 1 + d₁.pos + d₁.neg
    omega
  have hledger : Bidegree.shift (deltaBeta 0 da') (degInit 0 da' d₂) =
      ⟨d₂.pos, d₂.neg + tickAmount 0 da'⟩ := by
    have h := (beta_migration_zero da' d₂).1
    rw [deltaBeta_zero, tickAmount_zero]
    exact h.symm
  have hfin : degFinal 0 d₁ d₂ = ⟨d₂.pos, d₂.neg + (1 + d₁.pos + d₁.neg)⟩ := by
    apply Bidegree.ext
    · rfl
    · change d₂.neg + rhat 0 * (d₁.pos + d₁.neg) + 1 = d₂.neg + (1 + d₁.pos + d₁.neg)
      rw [rhat_zero]; omega
  -- CbV
  have hlift := BSteps.congAppR0 (f := .lam 0 bd1 A t) d₂ hCbV
  have hβ := Step.beta 0 da' bd1 A t a' d₂ (deltaBeta_le_ambient 0 da' d₂)
  have hβs := BSteps.cons (n := 0) (σ := 0) (deltaBeta 0 da') hβ (BSteps.nil _ _)
  have hCbVfull := BSteps.trans hlift hβs
  have hCbV' : BSteps (.app 0 d₁ (.lam 0 bd1 A t) a) (degInit 0 d₁ d₂)
      (.tick (1 + d₁.pos + d₁.neg) (Term.subst0 a' t)) (degFinal 0 d₁ d₂)
      (n + 1) (d₁.pos + 1) := by
    refine BSteps.congr_idx hCbVfull (by rw [hτ']) ?_ rfl (by rw [hσ, hΔβ'])
    rw [hfin, hΔβ', hda']
    apply Bidegree.ext
    · change (d₂.pos + rhat 0 * 0 + 1) - 1 = d₂.pos; omega
    · change (d₂.neg + rhat 0 * (d₁.pos + d₁.neg) + 0) + 1 = d₂.neg + (1 + d₁.pos + d₁.neg)
      rw [rhat_zero]; omega
  -- CbN
  have hβN := Step.beta 0 d₁ bd1 A t a d₂ (deltaBeta_le_ambient 0 d₁ d₂)
  have hβNs := BSteps.cons (n := 0) (σ := 0) (deltaBeta 0 d₁) hβN (BSteps.nil _ _)
  have hCbN : BSteps (.app 0 d₁ (.lam 0 bd1 A t) a) (degInit 0 d₁ d₂)
      (.tick (1 + d₁.pos + d₁.neg) (Term.subst0 a t)) (degFinal 0 d₁ d₂)
      1 (1 + d₁.pos) := by
    refine BSteps.congr_idx hβNs (by rw [tickAmount_zero]) ?_ rfl (by rw [deltaBeta_zero, Nat.add_zero])
    rw [deltaBeta_zero]
    exact confluence_CbN_zero d₁ d₂
  exact ⟨⟨hσ, hda', hn⟩, ⟨hΔβ', hτ', hledger⟩, hCbV',
    ⟨hCbN, deltaBeta_zero d₁, by rw [tickAmount_zero, hτ']⟩,
    confluence_mass 0 d₁ d₂, hfin⟩

/-- Term-level coincidence of the two schedules when the erased binder does not occur. -/
theorem thm_cr_terms_eq (u a a' : Term) (τ : Nat) :
    (Term.tick τ (Term.subst0 a' (Term.shift 0 u))) =
      Term.tick τ (Term.subst0 a (Term.shift 0 u)) := by
  simp only [Term.subst0, Term.subst_shift_cancel]

/-- CbV and CbN reach the same term (and bidegree) when `t = ↑u`. -/
theorem thm_cr_operational_vacuous {bd1 : Bidegree} {A : Ty} {u a a' : Term}
    {d₁ d₂ da' : Bidegree} {n σ : Nat}
    (hCbV : BSteps a d₁ a' da' n σ) (hcrys : da'.pos = 0) :
    BSteps (.app 0 d₁ (.lam 0 bd1 A (Term.shift 0 u)) a) (degInit 0 d₁ d₂)
      (.tick (1 + d₁.pos + d₁.neg) u) (degFinal 0 d₁ d₂) (n + 1) (d₁.pos + 1) ∧
    BSteps (.app 0 d₁ (.lam 0 bd1 A (Term.shift 0 u)) a) (degInit 0 d₁ d₂)
      (.tick (1 + d₁.pos + d₁.neg) u) (degFinal 0 d₁ d₂) 1 (1 + d₁.pos) := by
  obtain ⟨_, _, hV, ⟨hN, _⟩, _⟩ :=
    thm_cr_operational (bd1 := bd1) (A := A) (t := Term.shift 0 u) (d₂ := d₂) hCbV hcrys
  simp only [Term.subst0, Term.subst_shift_cancel] at hV hN
  exact ⟨hV, hN⟩

/-- The T1 argument run `T1 ▹³ T1_nf` (`⟨3,2⟩ → ⟨0,5⟩`). -/
theorem T1_run : BSteps DStress.T1 DStress.d32 DStress.T1_nf DStress.d05 3 3 :=
  BSteps.cons_eq (n := 2) (σ := 2) 1 DStress.T1_CbN_1 (by decide)
    (BSteps.cons_eq (n := 1) (σ := 1) 1 DStress.T1_CbN_2 (by decide)
      (BSteps.cons_eq (n := 0) (σ := 0) 1 DStress.T1_CbN_3 (by decide)
        (BSteps.nil _ _)))

/--
Without the non-occurrence hypothesis the endpoint *terms* differ (untyped body
`t = var 0`): CbV ends at `tick 6 T1_nf`, CbN at `tick 6 T1`, both at the crystal
`⟨0,7⟩`, where no further step is possible.  Only the bidegree diamond holds.
-/
theorem thm_cr_terms_ne :
    BSteps (.app 0 DStress.d32 (.lam 0 DStress.d32 DStress.TA (.var 0)) DStress.T1)
      (degInit 0 DStress.d32 DStress.d01) (.tick 6 DStress.T1_nf) ⟨0, 7⟩ 4 4 ∧
    BSteps (.app 0 DStress.d32 (.lam 0 DStress.d32 DStress.TA (.var 0)) DStress.T1)
      (degInit 0 DStress.d32 DStress.d01) (.tick 6 DStress.T1) ⟨0, 7⟩ 1 4 ∧
    (Term.tick 6 DStress.T1_nf ≠ Term.tick 6 DStress.T1) ∧
    (∀ (u : Term) (e : Bidegree), ¬ Step (.tick 6 DStress.T1) ⟨0, 7⟩ u e) := by
  obtain ⟨_, _, hV, ⟨hN, _⟩, _, hfin⟩ :=
    thm_cr_operational (bd1 := DStress.d32) (A := DStress.TA) (t := .var 0)
      (d₂ := DStress.d01) T1_run (by decide)
  have e1 : (1 + DStress.d32.pos + DStress.d32.neg) = 6 := by decide
  have e2 : degFinal 0 DStress.d32 DStress.d01 = ⟨0, 7⟩ := by rw [hfin]; decide
  rw [e1, e2] at hV hN
  simp only [Term.subst0, Term.subst] at hV hN
  refine ⟨hV, hN, ?_, ?_⟩
  · intro h
    injection h with _ h2
    simp [DStress.T1_nf, DStress.T1] at h2
  · intro u e hs
    have := step_pos_lt hs
    exact absurd this (by simp)

/-! ## (b) `lem:aux-deginit-coords`, uniformly in `r` -/

/--
**`lem:aux-deginit-coords` (i)–(iii) for every `r ∈ ℕ`** (no split `r ≥ 1` / `r = 0`):
coordinates, mass, and the four-path degree diamond
`𝒮₁𝒮_{r̂d₁⁺}(in) = 𝒮_{r̂d₁⁺}𝒮₁(in) = 𝒮_{1+r̂d₁⁺}(in) = out`.
-/
theorem aux_deginit_coords (r : Nat) (d₁ d₂ : Bidegree) :
    ((degInit r d₁ d₂).pos = d₂.pos + rhat r * d₁.pos + 1 ∧
      (degInit r d₁ d₂).neg = d₂.neg + rhat r * d₁.neg) ∧
    ((degFinal r d₁ d₂).mass = (degInit r d₁ d₂).mass ∧
      (degInit r d₁ d₂).mass = d₂.pos + d₂.neg + rhat r * (d₁.pos + d₁.neg) + 1) ∧
    (Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂)) =
        Bidegree.shift (rhat r * d₁.pos) (Bidegree.shift 1 (degInit r d₁ d₂)) ∧
      Bidegree.shift (rhat r * d₁.pos) (Bidegree.shift 1 (degInit r d₁ d₂)) =
        Bidegree.shift (1 + rhat r * d₁.pos) (degInit r d₁ d₂) ∧
      Bidegree.shift (1 + rhat r * d₁.pos) (degInit r d₁ d₂) = degFinal r d₁ d₂) := by
  have hp := degInit_pos r d₁ d₂
  have hn := degInit_neg r d₁ d₂
  refine ⟨⟨hp, hn⟩, ⟨confluence_mass r d₁ d₂, ?_⟩, ?_, ?_, ?_⟩
  · rw [Bidegree.mass_def, hp, hn, Nat.mul_add]; omega
  · rw [Bidegree.shift_shift', Bidegree.shift_shift', Nat.add_comm]
  · rw [Bidegree.shift_shift']
  · apply Bidegree.ext
    · change (degInit r d₁ d₂).pos - (1 + rhat r * d₁.pos) = d₂.pos
      rw [hp]; omega
    · change (degInit r d₁ d₂).neg + (1 + rhat r * d₁.pos) =
        d₂.neg + rhat r * (d₁.pos + d₁.neg) + 1
      rw [hn, Nat.mul_add]; omega

/-- The diamond in the form `𝒮₁ ∘ 𝒮_{r̂d₁⁺}` = `out`, for every `r`. -/
theorem confluence_CbV_all (r : Nat) (d₁ d₂ : Bidegree) :
    Bidegree.shift 1 (Bidegree.shift (rhat r * d₁.pos) (degInit r d₁ d₂)) =
      degFinal r d₁ d₂ := by
  obtain ⟨_, _, h1, h2, h3⟩ := aux_deginit_coords r d₁ d₂
  rw [h1, h2, h3]

/-- The diamond in the form `𝒮_{r̂d₁⁺} ∘ 𝒮₁` = `out`, for every `r`. -/
theorem confluence_CbN_all (r : Nat) (d₁ d₂ : Bidegree) :
    Bidegree.shift (rhat r * d₁.pos) (Bidegree.shift 1 (degInit r d₁ d₂)) =
      degFinal r d₁ d₂ := by
  obtain ⟨_, _, _, h2, h3⟩ := aux_deginit_coords r d₁ d₂
  rw [h2, h3]

/-- At `r = 0` the combined shift is exactly the CbN β budget `Δ_β(0,d₁)`. -/
theorem deltaBeta_zero_eq_combined (d₁ : Bidegree) :
    deltaBeta 0 d₁ = 1 + rhat 0 * d₁.pos := by
  rw [deltaBeta_zero, rhat_zero, Nat.one_mul]

/-! ## (c) `def:termcube` with chained (graded) edge witnesses -/

theorem vertexShiftOf_setBit :
    ∀ (Φ : PhaseCtx) (bits : List Bool) (k : Nat),
      k < bits.length → k < Φ.length → bits.getD k false = false →
      vertexShiftOf Φ (setBit bits k) = vertexShiftOf Φ bits + Φ.getD k 0 := by
  intro Φ
  induction Φ with
  | nil => intro bits k _ hk _; simp at hk
  | cons Δ Φ ih =>
      intro bits k hkb hk h0
      match bits, k with
      | [], _ => simp at hkb
      | b :: bs, 0 =>
          simp only [List.getD_cons_zero] at h0
          subst h0
          simp only [setBit, List.set_cons_zero, vertexShiftOf, ↓reduceIte,
            Bool.false_eq_true, List.getD_cons_zero]
          omega
      | b :: bs, k + 1 =>
          simp only [List.getD_cons_succ] at h0
          simp only [List.length_cons] at hkb hk
          have := ih bs k (by omega) (by omega) h0
          simp only [setBit] at this
          simp only [setBit, List.set_cons_succ, vertexShiftOf, List.getD_cons_succ, this]
          omega

/-- Vertex-degree form of the edge shift formula: `vd(b[k↦1]) = 𝒮_{Δ_k}(vd(b))`. -/
theorem vertexDegOf_setBit (Φ : PhaseCtx) (d_base : Bidegree) (bits : List Bool) (k : Nat)
    (hkb : k < bits.length) (hk : k < Φ.length) (h0 : bits.getD k false = false) :
    vertexDegOf Φ d_base (setBit bits k) =
      Bidegree.shift (Φ.getD k 0) (vertexDegOf Φ d_base bits) := by
  simp only [vertexDegOf, Bidegree.shift_shift', vertexShiftOf_setBit Φ bits k hkb hk h0]

/--
**Computational term `n`-cube with chained edges.** Every edge `b → b[k↦1]` is a graded
multi-step run `BSteps` from `termAt b` at `vd(b)` to `termAt (b[k↦1])` at `vd(b[k↦1])`,
so consecutive edges compose (`BSteps.trans`) with budgets adding in the shift semigroup.
-/
structure DTermCubeChained (Γ : Ctx) (A : Ty) (n : Nat) where
  Φ : PhaseCtx
  d_base : Bidegree
  dim_eq : Φ.length = n
  capacity : PhaseCtx.totalShift Φ ≤ d_base.pos
  termAt : List Bool → Term
  typed : ∀ (bits : List Bool), bits.length = n →
      DHasType Mode.runtime Γ (termAt bits) A (vertexDegOf Φ d_base bits)
  edge : ∀ (bits : List Bool) (k : Nat),
      bits.length = n → k < n → bits.getD k false = false →
      ∃ m σ, BSteps (termAt bits) (vertexDegOf Φ d_base bits)
        (termAt (setBit bits k)) (vertexDegOf Φ d_base (setBit bits k)) m σ

namespace DTermCubeChained

variable {Γ : Ctx} {A : Ty} {n : Nat}

/--
Any graded run between two vertices spends exactly the difference of their vertex
shifts: `vs(u) + σ = vs(v)`.
-/
theorem path_budget (C : DTermCubeChained Γ A n) {u v : List Bool} {m σ : Nat}
    (h : BSteps (C.termAt u) (vertexDegOf C.Φ C.d_base u)
      (C.termAt v) (vertexDegOf C.Φ C.d_base v) m σ) :
    vertexShiftOf C.Φ u + σ = vertexShiftOf C.Φ v := by
  have e := h.eq_shift
  simp only [vertexDegOf, Bidegree.shift_shift'] at e
  exact (shift_neg_inj e).symm

/--
**Edge degree law.** Every edge witness along axis `k` has budget exactly `Δ_k`,
length `≤ Δ_k`, conserves mass, and lands at `𝒮_{Δ_k}(vd(b))`.
-/
theorem edge_budget (C : DTermCubeChained Γ A n) (bits : List Bool) (k : Nat)
    (hlen : bits.length = n) (hk : k < n) (h0 : bits.getD k false = false) :
    ∃ m, BSteps (C.termAt bits) (vertexDegOf C.Φ C.d_base bits)
        (C.termAt (setBit bits k)) (vertexDegOf C.Φ C.d_base (setBit bits k)) m
        (C.Φ.getD k 0) ∧
      m ≤ C.Φ.getD k 0 ∧
      vertexDegOf C.Φ C.d_base (setBit bits k) =
        Bidegree.shift (C.Φ.getD k 0) (vertexDegOf C.Φ C.d_base bits) ∧
      (vertexDegOf C.Φ C.d_base (setBit bits k)).mass =
        (vertexDegOf C.Φ C.d_base bits).mass := by
  obtain ⟨m, σ, h⟩ := C.edge bits k hlen hk h0
  have hkb : k < bits.length := by omega
  have hkΦ : k < C.Φ.length := by rw [C.dim_eq]; exact hk
  have hb := C.path_budget h
  rw [vertexShiftOf_setBit C.Φ bits k hkb hkΦ h0] at hb
  have hσ : σ = C.Φ.getD k 0 := by omega
  subst hσ
  refine ⟨m, h, ?_, vertexDegOf_setBit C.Φ C.d_base bits k hkb hkΦ h0, h.mass_eq⟩
  have := h.bounds.1
  omega

/-- Forgetting the degrees gives the existing `DTermCube`. -/
theorem BSteps.toSteps {t t' : Term} {d d' : Bidegree} {m σ : Nat}
    (h : BSteps t d t' d' m σ) : DirectedCubical.Steps t t' := by
  induction h with
  | nil t d => exact DirectedCubical.Steps.refl t
  | cons Δ hs _ ih => exact DirectedCubical.Steps.head hs ih

def toDTermCube (C : DTermCubeChained Γ A n) : DTermCube Γ A n where
  Φ := C.Φ
  d_base := C.d_base
  dim_eq := C.dim_eq
  capacity := C.capacity
  termAt := C.termAt
  typed := C.typed
  edge_steps := fun bits k hlen hk h0 => by
    obtain ⟨_, _, h⟩ := C.edge bits k hlen hk h0
    exact BSteps.toSteps h

/-- 2-cube: both Gray orderings are graded runs `00 → 11` of total budget `Δ₀ + Δ₁`. -/
theorem square_paths (C : DTermCubeChained Γ A 2) :
    (∃ m, BSteps (C.termAt [false, false]) (vertexDegOf C.Φ C.d_base [false, false])
      (C.termAt [true, true]) (vertexDegOf C.Φ C.d_base [true, true]) m
      (C.Φ.getD 0 0 + C.Φ.getD 1 0)) ∧
    (∃ m, BSteps (C.termAt [false, false]) (vertexDegOf C.Φ C.d_base [false, false])
      (C.termAt [true, true]) (vertexDegOf C.Φ C.d_base [true, true]) m
      (C.Φ.getD 1 0 + C.Φ.getD 0 0)) := by
  obtain ⟨m1, h1, _⟩ := C.edge_budget [false, false] 0 rfl (by omega) rfl
  obtain ⟨m2, h2, _⟩ := C.edge_budget [true, false] 1 rfl (by omega) rfl
  obtain ⟨m3, h3, _⟩ := C.edge_budget [false, false] 1 rfl (by omega) rfl
  obtain ⟨m4, h4, _⟩ := C.edge_budget [false, true] 0 rfl (by omega) rfl
  exact ⟨⟨m1 + m2, BSteps.trans h1 h2⟩, ⟨m3 + m4, BSteps.trans h3 h4⟩⟩

end DTermCubeChained

/-! ### Concrete 1- and 2-cubes -/

theorem bsteps_of_step {t t' : Term} {d d' D D' : Bidegree}
    (hs : Step t d t' d') (hd : d = D) (hd' : d' = D') :
    ∃ m σ, BSteps t D t' D' m σ := by
  subst hd hd'
  obtain ⟨σ, h⟩ := BSteps.single hs
  exact ⟨1, σ, h⟩

def stepToDCubeChained1 {Γ : Ctx} {A : Ty} {t t' : Term} {d : Bidegree} {Δ : Nat}
    (hstep : Step t d t' (Bidegree.shift Δ d))
    (ht : DHasType Mode.runtime Γ t A d)
    (ht' : DHasType Mode.runtime Γ t' A (Bidegree.shift Δ d))
    (hΔ : Δ ≤ d.pos) : DTermCubeChained Γ A 1 where
  Φ := [Δ]
  d_base := d
  dim_eq := rfl
  capacity := (stepToDCube1 hstep ht ht' hΔ).capacity
  termAt := (stepToDCube1 hstep ht ht' hΔ).termAt
  typed := (stepToDCube1 hstep ht ht' hΔ).typed
  edge := by
    intro bits k hlen hk h0
    have : k = 0 := by omega
    subst this
    match bits with
    | [false] =>
        exact bsteps_of_step hstep
          (by simp [vertexDegOf, vertexShiftOf, shift_zero])
          (by simp [vertexDegOf, vertexShiftOf, setBit])
    | [true] => exact False.elim (Bool.noConfusion h0)
    | [] => cases hlen
    | _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

def tensorDCubeChained2 {Γ₁ Γ₂ Γ : Ctx} {A B : Ty}
    {t1 t1' t2 t2' : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (h1 : Step t1 d1 t1' (Bidegree.shift Δ1 d1))
    (h2 : Step t2 d2 t2' (Bidegree.shift Δ2 d2))
    (ht1 : DHasType Mode.runtime Γ₁ t1 A d1)
    (ht1' : DHasType Mode.runtime Γ₁ t1' A (Bidegree.shift Δ1 d1))
    (ht2 : DHasType Mode.runtime Γ₂ t2 B d2)
    (ht2' : DHasType Mode.runtime Γ₂ t2' B (Bidegree.shift Δ2 d2))
    (hΔ1 : Δ1 ≤ d1.pos) (hΔ2 : Δ2 ≤ d2.pos) :
    DTermCubeChained Γ (.tensor A B) 2 where
  Φ := [Δ1, Δ2]
  d_base := d1 + d2
  dim_eq := rfl
  capacity := (tensorDCube2 hadd h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2).capacity
  termAt := (tensorDCube2 hadd h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2).termAt
  typed := (tensorDCube2 hadd h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2).typed
  edge := by
    intro bits k hlen hk h0
    have hL : Δ1 ≤ (d1 + d2).pos := by
      cases d1; cases d2; simp only [Bidegree.add_def] at *; omega
    have hR : Δ2 ≤ (d1 + d2).pos := by
      cases d1; cases d2; simp only [Bidegree.add_def] at *; omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    match bits with
    | [b0, b1] =>
        cases hk01 with
        | inl hk0 =>
            subst hk0
            simp only [List.getD_cons_zero] at h0
            cases h0
            cases b1 with
            | false =>
                refine bsteps_of_step (Step.congPairL t1 t1' t2 d1 d2 Δ1 h1 hL) ?_ ?_
                · simp [vertexDegOf, vertexShiftOf, shift_zero]
                · simp [vertexDegOf, vertexShiftOf, setBit]
            | true =>
                have hL' : Δ1 ≤ (d1 + Bidegree.shift Δ2 d2).pos := by
                  cases d1; cases d2
                  simp only [Bidegree.add_def, Bidegree.shift_def] at *; omega
                refine bsteps_of_step
                  (Step.congPairL t1 t1' t2' d1 (Bidegree.shift Δ2 d2) Δ1 h1 hL') ?_ ?_
                · cases d1; cases d2
                  simp only [vertexDegOf, vertexShiftOf, Bidegree.add_def, Bidegree.shift_def,
                    Bool.false_eq_true, ↓reduceIte] at *
                  apply Bidegree.ext <;> simp only <;> omega
                · cases d1; cases d2
                  simp only [vertexDegOf, vertexShiftOf, setBit, List.set_cons_zero,
                    Bidegree.add_def, Bidegree.shift_def, ↓reduceIte] at *
                  apply Bidegree.ext <;> simp only <;> omega
        | inr hk1 =>
            subst hk1
            simp only [List.getD_cons_succ, List.getD_cons_zero] at h0
            cases h0
            cases b0 with
            | false =>
                refine bsteps_of_step (Step.congPairR t1 t2 t2' d1 d2 Δ2 h2 hR) ?_ ?_
                · simp [vertexDegOf, vertexShiftOf, shift_zero]
                · simp [vertexDegOf, vertexShiftOf, setBit]
            | true =>
                have hR' : Δ2 ≤ (Bidegree.shift Δ1 d1 + d2).pos := by
                  cases d1; cases d2
                  simp only [Bidegree.add_def, Bidegree.shift_def] at *; omega
                refine bsteps_of_step
                  (Step.congPairR t1' t2 t2' (Bidegree.shift Δ1 d1) d2 Δ2 h2 hR') ?_ ?_
                · cases d1; cases d2
                  simp only [vertexDegOf, vertexShiftOf, Bidegree.add_def, Bidegree.shift_def,
                    Bool.false_eq_true, ↓reduceIte] at *
                  apply Bidegree.ext <;> simp only <;> omega
                · cases d1; cases d2
                  simp only [vertexDegOf, vertexShiftOf, setBit, List.set_cons_succ,
                    List.set_cons_zero, Bidegree.add_def, Bidegree.shift_def, ↓reduceIte] at *
                  apply Bidegree.ext <;> simp only <;> omega
    | [] => cases hlen
    | [_] => simp only [List.length_cons, List.length_nil] at hlen; omega
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-- The chained cube refines the existing one (same vertices, typings, phase data). -/
theorem tensorDCubeChained2_refines {Γ₁ Γ₂ Γ : Ctx} {A B : Ty}
    {t1 t1' t2 t2' : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (h1 : Step t1 d1 t1' (Bidegree.shift Δ1 d1))
    (h2 : Step t2 d2 t2' (Bidegree.shift Δ2 d2))
    (ht1 : DHasType Mode.runtime Γ₁ t1 A d1)
    (ht1' : DHasType Mode.runtime Γ₁ t1' A (Bidegree.shift Δ1 d1))
    (ht2 : DHasType Mode.runtime Γ₂ t2 B d2)
    (ht2' : DHasType Mode.runtime Γ₂ t2' B (Bidegree.shift Δ2 d2))
    (hΔ1 : Δ1 ≤ d1.pos) (hΔ2 : Δ2 ≤ d2.pos) :
    let C := tensorDCubeChained2 hadd h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2
    let D := tensorDCube2 hadd h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2
    C.toDTermCube.Φ = D.Φ ∧ C.toDTermCube.d_base = D.d_base ∧
      C.toDTermCube.termAt = D.termAt :=
  ⟨rfl, rfl, rfl⟩

#print axioms BSteps.congAppR0
#print axioms thm_cr_operational
#print axioms thm_cr_terms_eq
#print axioms thm_cr_operational_vacuous
#print axioms thm_cr_terms_ne
#print axioms aux_deginit_coords
#print axioms confluence_CbV_all
#print axioms confluence_CbN_all
#print axioms vertexShiftOf_setBit
#print axioms vertexDegOf_setBit
#print axioms DTermCubeChained.path_budget
#print axioms DTermCubeChained.edge_budget
#print axioms DTermCubeChained.square_paths
#print axioms DTermCubeChained.toDTermCube
#print axioms stepToDCubeChained1
#print axioms tensorDCubeChained2

end Gap
end QCDTT
