/-
  Supplementary lemmas for `thm:ikan`, `thm:synthetic-cubical`(v), `lem:aux-inv`(iv),
  `thm:icube2` (flat Phase 1), `lem:aux-icube2-deg`(ii), `lem:aux-icube2-bounds`.
-/
import LeanProof.QCDTT

namespace QCDTT
namespace Gap

open DirectedCubical DerivedCells

/-! ## `thm:ikan` -/

/--
**`thm:ikan` (I-Kan).** Two typed `iLam` segments sharing the midpoint `t1`, the second
at `𝒮_{Δ1} d`, with `Δ1 + Δ2 ≤ d⁺`, compose to the typed fill
`iKanFill Δ1 Δ2 t0 t1 t2 = iLam (Δ1+Δ2) t0 t2 : iPath (Δ1+Δ2) A t0 t2 @ d`,
with mass conservation `‖𝒮_{Δ1+Δ2} d‖ = ‖d‖`.
-/
theorem ikan_typed {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 t2 : Term}
    {Δ1 Δ2 : Nat} {bd : Bidegree}
    (h1 : DHasType μ Γ (.iLam Δ1 t0 t1) (.iPath Δ1 A t0 t1) bd)
    (h2 : DHasType μ Γ (.iLam Δ2 t1 t2) (.iPath Δ2 A t1 t2) (Bidegree.shift Δ1 bd))
    (hsum : Δ1 + Δ2 ≤ bd.pos) :
    iKanFill Δ1 Δ2 t0 t1 t2 = Term.iLam (Δ1 + Δ2) t0 t2 ∧
    DHasType μ Γ (iKanFill Δ1 Δ2 t0 t1 t2) (.iPath (Δ1 + Δ2) A t0 t2) bd ∧
    (Bidegree.shift (Δ1 + Δ2) bd).mass = bd.mass := by
  obtain ⟨A1, hT1, ht0, _, _, hw1⟩ := h1.iLam_inversion
  obtain ⟨A2, hT2, _, ht2, _, hw2⟩ := h2.iLam_inversion
  cases hT1
  cases hT2
  have hA : Ty.Scoped Γ.length A := h1.ty_scoped.1
  exact ⟨rfl, iKanFill_typed_dep hsum hA ht0 ht2 hw1 hw2, iKanFill_mass hsum⟩

/--
Strict associativity of three typed segments: both bracketings of the fill are the same
term `iLam (Δ1+Δ2+Δ3) t0 t3`, typed at `d`.
-/
theorem ikan_assoc_typed {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 t2 t3 : Term}
    {Δ1 Δ2 Δ3 : Nat} {bd : Bidegree}
    (h1 : DHasType μ Γ (.iLam Δ1 t0 t1) (.iPath Δ1 A t0 t1) bd)
    (h2 : DHasType μ Γ (.iLam Δ2 t1 t2) (.iPath Δ2 A t1 t2) (Bidegree.shift Δ1 bd))
    (h3 : DHasType μ Γ (.iLam Δ3 t2 t3) (.iPath Δ3 A t2 t3)
      (Bidegree.shift (Δ1 + Δ2) bd))
    (hsum : Δ1 + Δ2 + Δ3 ≤ bd.pos) :
    iKanFill (Δ1 + Δ2) Δ3 t0 t2 t3 = iKanFill Δ1 (Δ2 + Δ3) t0 t1 t3 ∧
    DHasType μ Γ (iKanFill (Δ1 + Δ2) Δ3 t0 t2 t3)
      (.iPath (Δ1 + Δ2 + Δ3) A t0 t3) bd ∧
    DHasType μ Γ (iKanFill Δ1 (Δ2 + Δ3) t0 t1 t3)
      (.iPath (Δ1 + (Δ2 + Δ3)) A t0 t3) bd := by
  have h12 : Δ1 + Δ2 ≤ bd.pos := by omega
  obtain ⟨_, hL, _⟩ := ikan_typed h1 h2 h12
  obtain ⟨_, hLL, _⟩ := ikan_typed (Δ1 := Δ1 + Δ2) hL h3 hsum
  have h3' : DHasType μ Γ (.iLam Δ3 t2 t3) (.iPath Δ3 A t2 t3)
      (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)) := by
    rw [Bidegree.shift_shift']; exact h3
  have h23 : Δ2 + Δ3 ≤ (Bidegree.shift Δ1 bd).pos := by
    simp only [Bidegree.shift_def]; omega
  obtain ⟨_, hR, _⟩ := ikan_typed h2 h3' h23
  have hRsum : Δ1 + (Δ2 + Δ3) ≤ bd.pos := by omega
  obtain ⟨_, hRR, _⟩ := ikan_typed h1 hR hRsum
  refine ⟨?_, hLL, hRR⟩
  simp only [iKanFill, Nat.add_assoc]

#print axioms ikan_typed
#print axioms ikan_assoc_typed

/-! ## `thm:synthetic-cubical`(v) without the scoping premise -/

/--
**`thm:synthetic-cubical`(v).** From `Γ ⊢ p : A @ d` alone, every level of the
degenerate tower is typed: `Γ ⊢ id□_k(p) : tower_k(A;p) @ d`. The scoping of `A` and
`p` is derived from the typing (`DHasType.ty_scoped`, `DHasType.tm_scoped`).
-/
theorem synthetic_v_noscope {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (ht : DHasType μ Γ p A bd) :
    ∀ k, DHasType μ Γ (iIdCell k p) (iHomTower k A p) bd :=
  iIdCell_typed_dep ht.ty_scoped ht.tm_scoped ht

#print axioms synthetic_v_noscope

/-! ## `lem:aux-inv`(iv): internal-abstraction spine inversion -/

/--
**`lem:aux-inv`(iv), general tick-spine form.** If `e` is typed at `T`, `d_e` and
`sp(e) = (m, iLam Δ t0 t1)`, then `T = iPath Δ A t0 t1`, `d_e = d0 + ⟨0,m⟩`,
`Δ ≤ d0⁺`, the endpoints are typed at `d0` and `𝒮_Δ d0`, and there is a witness.
-/
theorem iLam_spine_inversion {μ : Mode} {Γ : Ctx} {e : Term} {T : Ty} {de : Bidegree}
    {m Δ : Nat} {t0 t1 : Term}
    (ht : DHasType μ Γ e T de) (hsp : Term.peelTicks e = (m, .iLam Δ t0 t1)) :
    ∃ (A : Ty) (d0 : Bidegree), T = .iPath Δ A t0 t1 ∧ de = d0 + ⟨0, m⟩ ∧
      Δ ≤ d0.pos ∧
      DHasType μ Γ t0 A d0 ∧
      DHasType μ Γ t1 A (Bidegree.shift Δ d0) ∧
      RedWitness t0 d0 t1 (Bidegree.shift Δ d0) Δ := by
  obtain ⟨d0, hu, hd⟩ := ht.tick_spine_strip hsp
  obtain ⟨A, hT, h0, h1, hΔ, hw⟩ := hu.iLam_inversion
  exact ⟨A, d0, hT, hd, hΔ, h0, h1, hw⟩

/--
**`lem:aux-inv`(iv), paper form.** With the type given as `iPath Δ A t0' t1'`:
`Δ' = Δ`, `t0' = t0`, `t1' = t1`, `d_e = d0 + ⟨0,m⟩`, `Δ ≤ d0⁺`, and endpoint typings.
-/
theorem iLam_spine_inversion_paper {μ : Mode} {Γ : Ctx} {e : Term} {A : Ty}
    {Δ Δ' m : Nat} {t0 t1 t0' t1' : Term} {de : Bidegree}
    (ht : DHasType μ Γ e (.iPath Δ A t0' t1') de)
    (hsp : Term.peelTicks e = (m, .iLam Δ' t0 t1)) :
    Δ' = Δ ∧ t0' = t0 ∧ t1' = t1 ∧
    ∃ d0 : Bidegree, de = d0 + ⟨0, m⟩ ∧ Δ ≤ d0.pos ∧
      DHasType μ Γ t0 A d0 ∧ DHasType μ Γ t1 A (Bidegree.shift Δ d0) := by
  obtain ⟨A', d0, hT, hd, hΔ, h0, h1, _⟩ := iLam_spine_inversion ht hsp
  injection hT with hΔeq hA ht0 ht1
  subst hΔeq hA ht0 ht1
  exact ⟨rfl, rfl, rfl, d0, hd, hΔ, h0, h1⟩

/-- Single-wrapper instance: `Γ ⊢ tick m (iLam Δ t0 t1) : T @ d`. -/
theorem iLam_tick_inversion {μ : Mode} {Γ : Ctx} {T : Ty} {d : Bidegree}
    {m Δ : Nat} {t0 t1 : Term}
    (ht : DHasType μ Γ (.tick m (.iLam Δ t0 t1)) T d) :
    ∃ (A : Ty) (d0 : Bidegree), T = .iPath Δ A t0 t1 ∧ d = d0 + ⟨0, m⟩ ∧
      DHasType μ Γ (.iLam Δ t0 t1) T d0 ∧
      Δ ≤ d0.pos ∧
      DHasType μ Γ t0 A d0 ∧
      DHasType μ Γ t1 A (Bidegree.shift Δ d0) ∧
      RedWitness t0 d0 t1 (Bidegree.shift Δ d0) Δ := by
  have hsp : Term.peelTicks (.tick m (.iLam Δ t0 t1)) = (m, .iLam Δ t0 t1) := by
    simp [Term.peelTicks]
  obtain ⟨d0, hu, hd⟩ := ht.tick_spine_strip hsp
  obtain ⟨A, hT, h0, h1, hΔ, hw⟩ := hu.iLam_inversion
  exact ⟨A, d0, hT, hd, hu, hΔ, h0, h1, hw⟩

#print axioms iLam_spine_inversion
#print axioms iLam_spine_inversion_paper
#print axioms iLam_tick_inversion

/-! ## `lem:aux-icube2-bounds`: the `⟨2,0⟩` conjunct -/

/-- `(𝒮_{Δ1+Δ2} d + ⟨2,0⟩)⁺ = d⁺ − Δ1 − Δ2 + 2 ≥ 2`; holds with truncated subtraction. -/
theorem icube2_bounds_two_uncond (d : Bidegree) (Δ₁ Δ₂ : Nat) :
    (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos = d.pos - Δ₁ - Δ₂ + 2 ∧
    2 ≤ (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos := by
  simp only [Bidegree.shift_def, Bidegree.add_def]
  omega

/-- Paper form: the same conjunct under `Δ1 + Δ2 ≤ d⁺`. -/
theorem icube2_bounds_two (d : Bidegree) (Δ₁ Δ₂ : Nat) (_h : Δ₁ + Δ₂ ≤ d.pos) :
    (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos = d.pos - Δ₁ - Δ₂ + 2 ∧
    2 ≤ (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos :=
  icube2_bounds_two_uncond d Δ₁ Δ₂

/-- The full "moreover" clause of `lem:aux-icube2-bounds`. -/
theorem icube2_bounds_moreover (d : Bidegree) (Δ₁ Δ₂ : Nat) (h : Δ₁ + Δ₂ ≤ d.pos) :
    Δ₂ ≤ d.pos ∧ Δ₁ ≤ d.pos ∧
    (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos).pos = d.pos - Δ₁ - Δ₂ + 1 ∧
    1 ≤ (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos).pos ∧
    (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos = d.pos - Δ₁ - Δ₂ + 2 ∧
    2 ≤ (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos := by
  simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
  omega

#print axioms icube2_bounds_two_uncond
#print axioms icube2_bounds_two
#print axioms icube2_bounds_moreover

/-! ## `lem:aux-icube2-deg`(ii) -/

/-- (ii-1) `𝒮₁(𝒮_{Δ1+Δ2} d + ⟨1,0⟩) = ⟨d⁺−Δ1−Δ2, d⁻+Δ1+Δ2+1⟩`. -/
theorem icube2_deg_ii_1 (d : Bidegree) (Δ₁ Δ₂ : Nat) (h : Δ₁ + Δ₂ ≤ d.pos) :
    Bidegree.shift 1 (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos) =
      ⟨d.pos - Δ₁ - Δ₂, d.neg + Δ₁ + Δ₂ + 1⟩ := by
  apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega

/--
(ii-2) `𝒮_{Δ2}(𝒮_{Δ1} d + ⟨1,0⟩) + ⟨1,0⟩ = 𝒮_{Δ1}(𝒮_{Δ2} d + ⟨1,0⟩) + ⟨1,0⟩
= 𝒮_{Δ1+Δ2} d + ⟨2,0⟩`.
-/
theorem icube2_deg_ii_2 (d : Bidegree) (Δ₁ Δ₂ : Nat) (h : Δ₁ + Δ₂ ≤ d.pos) :
    Bidegree.shift Δ₂ (Bidegree.shift Δ₁ d + Bidegree.onePos) + Bidegree.onePos =
      Bidegree.shift Δ₁ (Bidegree.shift Δ₂ d + Bidegree.onePos) + Bidegree.onePos ∧
    Bidegree.shift Δ₁ (Bidegree.shift Δ₂ d + Bidegree.onePos) + Bidegree.onePos =
      Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩ := by
  constructor <;> apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] <;> omega

/--
(ii-3) `𝒮₂(𝒮_{Δ1+Δ2} d + ⟨2,0⟩) = 𝒮_{Δ1+Δ2+2}(d + ⟨2,0⟩)
= ⟨d⁺−Δ1−Δ2, d⁻+Δ1+Δ2+2⟩`.
-/
theorem icube2_deg_ii_3 (d : Bidegree) (Δ₁ Δ₂ : Nat) (h : Δ₁ + Δ₂ ≤ d.pos) :
    Bidegree.shift 2 (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩) =
      Bidegree.shift (Δ₁ + Δ₂ + 2) (d + ⟨2, 0⟩) ∧
    Bidegree.shift (Δ₁ + Δ₂ + 2) (d + ⟨2, 0⟩) =
      ⟨d.pos - Δ₁ - Δ₂, d.neg + Δ₁ + Δ₂ + 2⟩ := by
  constructor <;> apply Bidegree.ext <;>
    simp only [Bidegree.shift_def, Bidegree.add_def] <;> omega

/-- The capacity hypothesis of (ii-2) cannot be dropped: `d = ⟨0,0⟩`, `Δ1 = 1`, `Δ2 = 0`. -/
theorem icube2_deg_ii_2_needs_capacity :
    ¬ (Bidegree.shift 0 (Bidegree.shift 1 ⟨0, 0⟩ + Bidegree.onePos) + Bidegree.onePos =
      Bidegree.shift 1 (Bidegree.shift 0 ⟨0, 0⟩ + Bidegree.onePos) + Bidegree.onePos) := by
  decide

#print axioms icube2_deg_ii_1
#print axioms icube2_deg_ii_2
#print axioms icube2_deg_ii_3
#print axioms icube2_deg_ii_2_needs_capacity

/-! ## `thm:icube2`: flat Phase 1, typed -/

/--
**`thm:icube2` (flat Phase 1, typed).** Let `e = sq(Δ1,Δ2,t00,t11) = iLam (Δ1+Δ2) t00 t11`
be typed at `iPath (Δ1+Δ2) A t00 t11 @ d`, and `e' = sq(Δ2,Δ1,t00,t11)`.
Then `Δ1 + Δ2 ≤ d⁺`, `e'` is typed, `iApp₁ e` and `iApp₁ e'` are typed at the common
source degree, both step by `I-Beta1` to the typed reduct `tick 1 t11` at
`sq12 = sq21 = 𝒮₁(𝒮_{Δ1+Δ2} d + ⟨1,0⟩) = ⟨d⁺−Δ1−Δ2, d⁻+Δ1+Δ2+1⟩`, with mass `‖d‖ + 1`.
-/
theorem icube2_flat_typed {μ : Mode} {Γ : Ctx} {A : Ty} {Δ₁ Δ₂ : Nat}
    {t00 t11 : Term} {d : Bidegree}
    (he : DHasType μ Γ (.iLam (Δ₁ + Δ₂) t00 t11) (.iPath (Δ₁ + Δ₂) A t00 t11) d) :
    let e := Term.iLam (Δ₁ + Δ₂) t00 t11
    let e' := Term.iLam (Δ₂ + Δ₁) t00 t11
    let src := Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos
    Δ₁ + Δ₂ ≤ d.pos ∧
    DHasType μ Γ e' (.iPath (Δ₂ + Δ₁) A t00 t11) d ∧
    DHasType μ Γ (.iApp1 e) A src ∧
    DHasType μ Γ (.iApp1 e') A (Bidegree.shift (Δ₂ + Δ₁) d + Bidegree.onePos) ∧
    Bidegree.shift (Δ₂ + Δ₁) d + Bidegree.onePos = src ∧
    Step (.iApp1 e) src (.tick 1 t11) (iCube2_deg12 Δ₁ Δ₂ d) ∧
    Step (.iApp1 e') src (.tick 1 t11) (iCube2_deg21 Δ₁ Δ₂ d) ∧
    DHasType μ Γ (.tick 1 t11) A (iCube2_deg12 Δ₁ Δ₂ d) ∧
    iCube2_deg12 Δ₁ Δ₂ d = iCube2_deg21 Δ₁ Δ₂ d ∧
    iCube2_deg12 Δ₁ Δ₂ d = Bidegree.shift 1 src ∧
    iCube2_deg12 Δ₁ Δ₂ d = ⟨d.pos - Δ₁ - Δ₂, d.neg + Δ₁ + Δ₂ + 1⟩ ∧
    (iCube2_deg12 Δ₁ Δ₂ d).mass = d.mass + 1 := by
  intro e e' src
  obtain ⟨A', hT, _, ht11, hcap, _⟩ := he.iLam_inversion
  injection hT with _ hA _ _
  subst hA
  have hcomm : Δ₂ + Δ₁ = Δ₁ + Δ₂ := Nat.add_comm Δ₂ Δ₁
  have he' : DHasType μ Γ e' (.iPath (Δ₂ + Δ₁) A t00 t11) d := by
    simp only [e', hcomm]; exact he
  have hsrc : Bidegree.shift (Δ₂ + Δ₁) d + Bidegree.onePos = src := by
    simp only [src, hcomm]
  have h12 : iCube2_deg12 Δ₁ Δ₂ d = Bidegree.shift 1 src := iCube2_deg_eq_shift Δ₁ Δ₂ d
  have hcomm' := iCube2_deg_comm Δ₁ Δ₂ d
  obtain ⟨hstep, hred⟩ :=
    DHasType.subject_migration_iBeta1_step (μ := μ) (Γ := Γ) (Δ₁ + Δ₂) t00 t11 d hcap ht11
  have hstep' : Step (.iApp1 e') src (.tick 1 t11) (iCube2_deg21 Δ₁ Δ₂ d) := by
    rw [← hcomm', h12]
    simpa only [e', hcomm] using hstep
  refine ⟨hcap, he', DHasType.iApp1 μ Γ _ A t00 t11 e d hcap he,
    DHasType.iApp1 μ Γ _ A t00 t11 e' d (by omega) he', hsrc, ?_, hstep', ?_,
    hcomm', h12, ?_, ?_⟩
  · rw [h12]; exact hstep
  · rw [h12]; exact hred
  · rw [h12]; exact icube2_deg_ii_1 d Δ₁ Δ₂ hcap
  · rw [h12, icube2_deg_ii_1 d Δ₁ Δ₂ hcap]
    simp only [Bidegree.mass_def]
    omega

/-- Untyped flat Phase 1 under the paper's capacity hypothesis only. -/
theorem icube2_flat_steps (Δ₁ Δ₂ : Nat) (t00 t11 : Term) (d : Bidegree)
    (hcap : Δ₁ + Δ₂ ≤ d.pos) :
    Step (.iApp1 (.iLam (Δ₁ + Δ₂) t00 t11)) (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos)
      (.tick 1 t11) (iCube2_deg12 Δ₁ Δ₂ d) ∧
    Step (.iApp1 (.iLam (Δ₂ + Δ₁) t00 t11)) (Bidegree.shift (Δ₂ + Δ₁) d + Bidegree.onePos)
      (.tick 1 t11) (iCube2_deg21 Δ₁ Δ₂ d) ∧
    iCube2_deg12 Δ₁ Δ₂ d = iCube2_deg21 Δ₁ Δ₂ d := by
  have hpos : ∀ Δ, 1 ≤ (Bidegree.shift Δ d + Bidegree.onePos).pos := by
    intro Δ; simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]; omega
  have h12 := iCube2_deg_eq_shift Δ₁ Δ₂ d
  have h21 : iCube2_deg21 Δ₁ Δ₂ d =
      Bidegree.shift 1 (Bidegree.shift (Δ₂ + Δ₁) d + Bidegree.onePos) := by
    rw [← iCube2_deg_comm, h12, Nat.add_comm Δ₂ Δ₁]
  refine ⟨?_, ?_, iCube2_deg_comm Δ₁ Δ₂ d⟩
  · rw [h12]; exact Step.iBeta1 _ t00 t11 d hcap (hpos _)
  · rw [h21]; exact Step.iBeta1 _ t00 t11 d (by omega) (hpos _)

#print axioms icube2_flat_typed
#print axioms icube2_flat_steps

end Gap
end QCDTT
