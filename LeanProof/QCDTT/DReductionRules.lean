/-
  Dependent subject migration for application congruence, cubical β, and
  the higher-cell rules (unit, inverse, whiskering).
-/
import LeanProof.QCDTT.DReduction

namespace QCDTT

/-! ## Application congruence (dependent codomain) -/

/--
**Cong-App-R.** The argument steps, so the annotation shifts in lockstep.
Because the step has positive budget, `1 ≤ d₁⁺`, and the Π-guard gives
`¬ Occurs 0 B`. The codomain `B[a/x]` is therefore unchanged by `a ↦ a'`.
-/
theorem DHasType.subject_migration_congAppR
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {r : Nat} {A B : Ty} {f a a' : Term}
    {d₁ d₂ : Bidegree} {Δ Δa : Nat}
    (hf : DHasType μ Γ₁ f (.pi r d₁ A B) d₂)
    (hstep : Step a (Bidegree.shift Δ d₁) a'
      (Bidegree.shift Δa (Bidegree.shift Δ d₁)))
    (ha' : DHasType (piArgMode μ r) Γ₂ a' A
      (Bidegree.shift Δa (Bidegree.shift Δ d₁)))
    (hadd : CtxAddMul Γ₁ Γ₂ Γ r) (hz : r = 0 → Ctx.isZero Γ₂)
    (hΔ : Δ ≤ d₁.pos) (hΔa : Δa ≤ (Bidegree.shift Δ d₁).pos)
    (hguard : 1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) :
    DHasType μ Γ (.app r (Bidegree.shift Δa (Bidegree.shift Δ d₁)) f a')
      (Ty.subst0 a B)
      (Bidegree.shift (rhat r * Δa)
        (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos)) := by
  have hsum : Bidegree.shift Δa (Bidegree.shift Δ d₁) = Bidegree.shift (Δ + Δa) d₁ :=
    Bidegree.shift_shift' Δ Δa d₁
  have hle : Δ + Δa ≤ d₁.pos := by
    change Δa ≤ d₁.pos - Δ at hΔa
    omega
  have hpos : 1 ≤ (Bidegree.shift Δ d₁).pos := Step.pos hstep
  have hd1 : 1 ≤ d₁.pos := by
    change 1 ≤ d₁.pos - Δ at hpos
    omega
  have hT : Ty.subst0 a' B = Ty.subst0 a B :=
    Ty.subst_of_not_occurs (hguard hd1)
  rw [← app_degree_shift r d₂ (Bidegree.shift Δ d₁) Δa hΔa]
  rw [hsum] at ha' ⊢
  have h := DHasType.app μ Γ₁ Γ₂ Γ r A B f a' d₁ d₂ (Δ + Δa) hf ha' hadd hz hle hguard
  rw [hT] at h
  exact h

/-- **Cong-App-L**: the function migrates; the application keeps its annotation. -/
theorem DHasType.subject_migration_congAppL
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {r : Nat} {A B : Ty} {f' a : Term}
    {d₁ d₂ : Bidegree} {Δ Δf : Nat}
    (hf' : DHasType μ Γ₁ f' (.pi r d₁ A B) (Bidegree.shift Δf d₂))
    (ha : DHasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δ d₁))
    (hadd : CtxAddMul Γ₁ Γ₂ Γ r) (hz : r = 0 → Ctx.isZero Γ₂)
    (hΔ : Δ ≤ d₁.pos) (hΔf : Δf ≤ d₂.pos)
    (hguard : 1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) :
    DHasType μ Γ (.app r (Bidegree.shift Δ d₁) f' a) (Ty.subst0 a B)
      (Bidegree.shift Δf (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos)) := by
  have h := DHasType.app μ Γ₁ Γ₂ Γ r A B f' a d₁ (Bidegree.shift Δf d₂) Δ hf' ha hadd hz
    hΔ hguard
  have e : Bidegree.shift Δf d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos =
      Bidegree.shift Δf (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos) := by
    cases d₂; cases d₁
    simp only [Bidegree.smul_def, Bidegree.shift_def, Bidegree.add_def,
      Bidegree.onePos_def] at *
    apply Bidegree.ext <;> simp only <;> omega
  rw [e] at h
  exact h

/-! ## Cubical β -/

theorem DHasType.subject_migration_iBeta0
    {μ : Mode} {Γ : Ctx} {A : Ty} {t0 : Term} {d : Bidegree}
    (ht0 : DHasType μ Γ t0 A d) :
    DHasType μ Γ (.tick 1 t0) A (Bidegree.shift 1 (d + Bidegree.onePos)) := by
  rw [← tick1_degree_eq d]
  exact DHasType.tick μ Γ t0 A d 1 ht0

theorem DHasType.subject_migration_iBeta1
    {μ : Mode} {Γ : Ctx} {A : Ty} {t1 : Term} {dΔ : Bidegree}
    (ht1 : DHasType μ Γ t1 A dΔ) :
    DHasType μ Γ (.tick 1 t1) A (Bidegree.shift 1 (dΔ + Bidegree.onePos)) :=
  DHasType.subject_migration_iBeta0 ht1

theorem DHasType.subject_migration_iBeta0_step
    {μ : Mode} {Γ : Ctx} (Δ : Nat) {A : Ty} (t0 t1 : Term) (d : Bidegree)
    (ht0 : DHasType μ Γ t0 A d) :
    Step (.iApp0 (.iLam Δ t0 t1)) (d + Bidegree.onePos)
         (.tick 1 t0) (Bidegree.shift 1 (d + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 t0) A (Bidegree.shift 1 (d + Bidegree.onePos)) := by
  have hpos : 1 ≤ (d + Bidegree.onePos).pos := by
    cases d; simp only [Bidegree.add_def, Bidegree.onePos_def]; omega
  exact ⟨Step.iBeta0 Δ t0 t1 d hpos, DHasType.subject_migration_iBeta0 ht0⟩

theorem DHasType.subject_migration_iBeta1_step
    {μ : Mode} {Γ : Ctx} (Δ : Nat) {A : Ty} (t0 t1 : Term) (d : Bidegree)
    (hΔ : Δ ≤ d.pos)
    (ht1 : DHasType μ Γ t1 A (Bidegree.shift Δ d)) :
    Step (.iApp1 (.iLam Δ t0 t1)) (Bidegree.shift Δ d + Bidegree.onePos)
         (.tick 1 t1) (Bidegree.shift 1 (Bidegree.shift Δ d + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 t1) A
      (Bidegree.shift 1 (Bidegree.shift Δ d + Bidegree.onePos)) := by
  have hpos : 1 ≤ (Bidegree.shift Δ d + Bidegree.onePos).pos := by
    cases d; simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]; omega
  exact ⟨Step.iBeta1 Δ t0 t1 d hΔ hpos, DHasType.subject_migration_iBeta1 ht1⟩

theorem DHasType.subject_migration_iBeta0_tick
    {μ : Mode} {Γ : Ctx} {A : Ty} {t0 : Term} {d : Bidegree} (m : Nat)
    (ht0 : DHasType μ Γ t0 A d) :
    DHasType μ Γ (.tick (m + 1) t0) A
      (Bidegree.shift 1 ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos)) := by
  have h := DHasType.tick μ Γ t0 A d (m + 1) ht0
  have e : (⟨d.pos, d.neg + (m + 1)⟩ : Bidegree) =
      Bidegree.shift 1 ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos) := by
    apply Bidegree.ext <;> simp only [Bidegree.shift_def, Bidegree.add_def,
      Bidegree.onePos_def] <;> omega
  rw [e] at h
  exact h

theorem DHasType.subject_migration_iBeta1_tick
    {μ : Mode} {Γ : Ctx} {A : Ty} {t1 : Term} {d : Bidegree} (Δpath m : Nat)
    (hΔ : Δpath ≤ d.pos)
    (ht1 : DHasType μ Γ t1 A (Bidegree.shift Δpath d)) :
    DHasType μ Γ (.tick (m + 1) t1) A
      (Bidegree.shift 1
        (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos)) := by
  have h := DHasType.tick μ Γ t1 A (Bidegree.shift Δpath d) (m + 1) ht1
  have e : (⟨(Bidegree.shift Δpath d).pos, (Bidegree.shift Δpath d).neg + (m + 1)⟩ :
      Bidegree) =
      Bidegree.shift 1 (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos) := by
    apply Bidegree.ext <;> simp only [Bidegree.shift_def, Bidegree.add_def,
      Bidegree.onePos_def] <;> omega
  rw [e] at h
  exact h

/-! ## Hom composition: unit laws and congruence -/

theorem DHasType.subject_migration_comp_refl_l
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {bd₂ : Bidegree}
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₂) :
    Step (.comp k (.refl k p) phi)
        ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)
        (.tick 1 phi)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 phi) (.hom k A p q)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos := by
    cases bd₂
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ phi (.hom k A p q) bd₂ 1 hphi
  rw [comp_tick_degree_left 0 bd₂] at htick
  exact ⟨Step.comp_refl_l k p phi bd₂ hpos, htick⟩

theorem DHasType.subject_migration_comp_refl_l_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p q phi1 phi : Term} {bd₂ : Bidegree}
    (hpeel : Term.peelTicks phi1 = (m, .refl k p)) (hm : 1 ≤ m)
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₂) :
    Step (.comp k phi1 phi)
        ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)
        (.tick (m + 1) phi)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) phi) (.hom k A p q)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos := by
    cases bd₂
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ phi (.hom k A p q) bd₂ (m + 1) hphi
  rw [comp_tick_degree_left m bd₂] at htick
  exact ⟨Step.comp_refl_l_tick k m phi1 phi p bd₂ hpeel hm hpos, htick⟩

theorem DHasType.subject_migration_comp_refl_r
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {bd₁ : Bidegree}
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₁) :
    Step (.comp k phi (.refl k q))
        (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 phi)
        (Bidegree.shift 1 (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 phi) (.hom k A p q)
      (Bidegree.shift 1 (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bd₁
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ phi (.hom k A p q) bd₁ 1 hphi
  rw [comp_tick_degree_right 0 bd₁] at htick
  exact ⟨Step.comp_refl_r k phi q bd₁ hpos, htick⟩

theorem DHasType.subject_migration_comp_refl_r_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p q phi phi2 : Term} {bd₁ : Bidegree}
    (hpeel : Term.peelTicks phi2 = (m, .refl k q)) (hm : 1 ≤ m)
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₁) :
    Step (.comp k phi phi2)
        (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) phi)
        (Bidegree.shift 1 (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) phi) (.hom k A p q)
      (Bidegree.shift 1 (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bd₁
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ phi (.hom k A p q) bd₁ (m + 1) hphi
  rw [comp_tick_degree_right m bd₁] at htick
  exact ⟨Step.comp_refl_r_tick k m phi phi2 q bd₁ hpeel hm hpos, htick⟩

theorem DHasType.subject_migration_congCompL
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w phi1' phi2 : Term}
    {bd₁ bd₂ : Bidegree} {Δ₁ : Nat}
    (hk : 1 ≤ k)
    (h1 : DHasType μ Γ₁ phi1' (.hom k A p q) (Bidegree.shift Δ₁ bd₁))
    (h2 : DHasType μ Γ₂ phi2 (.hom k A q w) bd₂)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₁ ≤ bd₁.pos) :
    DHasType μ Γ (.comp k phi1' phi2) (.hom k A p w)
      (Bidegree.shift Δ₁ (bd₁ + bd₂ + Bidegree.onePos)) := by
  have h := DHasType.comp μ Γ₁ Γ₂ Γ k A p q w phi1' phi2
      (Bidegree.shift Δ₁ bd₁) bd₂ hk h1 h2 hadd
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

theorem DHasType.subject_migration_congCompR
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w phi1 phi2' : Term}
    {bd₁ bd₂ : Bidegree} {Δ₂ : Nat}
    (hk : 1 ≤ k)
    (h1 : DHasType μ Γ₁ phi1 (.hom k A p q) bd₁)
    (h2 : DHasType μ Γ₂ phi2' (.hom k A q w) (Bidegree.shift Δ₂ bd₂))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₂ ≤ bd₂.pos) :
    DHasType μ Γ (.comp k phi1 phi2') (.hom k A p w)
      (Bidegree.shift Δ₂ (bd₁ + bd₂ + Bidegree.onePos)) := by
  have h := DHasType.comp μ Γ₁ Γ₂ Γ k A p q w phi1 phi2' bd₁
      (Bidegree.shift Δ₂ bd₂) hk h1 h2 hadd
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

theorem DHasType.subject_migration_inv_cancel_r
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree} {dp : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Scoped Γ.length A)
    (hp : DHasType Mode.erased Γ p A ⟨0, dp⟩)
    (_hphi : DHasType μ Γ phi (.hom k A p q) d) :
    Step (.comp k phi (.inv k phi))
        (d + d + Bidegree.onePos)
        (.tick (2 * (d.pos + d.neg) + 1) (.refl k p))
        (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (2 * (d.pos + d.neg) + 1) (.refl k p)) (.hom k A p p)
      (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) := by
  have hk1 : 1 ≤ k := by omega
  have hrefl := DHasType.refl μ Γ k A p dp hk1 hA hp hz
  have htick := DHasType.tick μ Γ (.refl k p) (.hom k A p p) ⟨0, 0⟩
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

theorem DHasType.subject_migration_inv_cancel_l
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree} {dq : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Scoped Γ.length A)
    (hq : DHasType Mode.erased Γ q A ⟨0, dq⟩)
    (_hphi : DHasType μ Γ phi (.hom k A p q) d) :
    Step (.comp k (.inv k phi) phi)
        (d + d + Bidegree.onePos)
        (.tick (2 * (d.pos + d.neg) + 1) (.refl k q))
        (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (2 * (d.pos + d.neg) + 1) (.refl k q)) (.hom k A q q)
      (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos)) := by
  have hk1 : 1 ≤ k := by omega
  have hrefl := DHasType.refl μ Γ k A q dq hk1 hA hq hz
  have htick := DHasType.tick μ Γ (.refl k q) (.hom k A q q) ⟨0, 0⟩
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

theorem DHasType.subject_migration_congInv
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi' : Term} {d : Bidegree} {Δ : Nat}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hphi' : DHasType μ Γ phi' (.hom k A p q) (Bidegree.shift Δ d)) :
    DHasType μ Γ (.inv k phi') (.hom k A q p) (Bidegree.shift Δ d) :=
  DHasType.inv μ Γ k A p q phi' (Bidegree.shift Δ d) hk hz hphi'

theorem DHasType.subject_migration_whiskerL_refl
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p w alpha : Term} {bdA : Bidegree}
    (halpha : DHasType μ Γ alpha (.hom (k + 1) A p w) bdA) :
    Step (.whiskerL k (.refl k p) alpha)
        ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)
        (.tick 1 alpha)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 alpha) (.hom (k + 1) A p w)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ alpha (.hom (k + 1) A p w) bdA 1 halpha
  rw [comp_tick_degree_left 0 bdA] at htick
  exact ⟨Step.whiskerL_refl k p alpha bdA hpos, htick⟩

theorem DHasType.subject_migration_whiskerL_refl_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p w f alpha : Term} {bdA : Bidegree}
    (hf : Term.peelTicks f = (m, .refl k p)) (hm : 1 ≤ m)
    (halpha : DHasType μ Γ alpha (.hom (k + 1) A p w) bdA) :
    Step (.whiskerL k f alpha)
        ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)
        (.tick (m + 1) alpha)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) alpha) (.hom (k + 1) A p w)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)) := by
  have hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ alpha (.hom (k + 1) A p w) bdA (m + 1) halpha
  rw [comp_tick_degree_left m bdA] at htick
  exact ⟨Step.whiskerL_refl_tick k m f alpha p bdA hf hm hpos, htick⟩

theorem DHasType.subject_migration_whiskerR_refl
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q alpha : Term} {bdA : Bidegree}
    (halpha : DHasType μ Γ alpha (.hom (k + 1) A p q) bdA) :
    Step (.whiskerR k alpha (.refl k q))
        (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 alpha)
        (Bidegree.shift 1 (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 alpha) (.hom (k + 1) A p q)
      (Bidegree.shift 1 (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ alpha (.hom (k + 1) A p q) bdA 1 halpha
  rw [comp_tick_degree_right 0 bdA] at htick
  exact ⟨Step.whiskerR_refl k alpha q bdA hpos, htick⟩

theorem DHasType.subject_migration_whiskerR_refl_tick
    {μ : Mode} {Γ : Ctx} {k m : Nat} {A : Ty} {p q alpha f : Term} {bdA : Bidegree}
    (hf : Term.peelTicks f = (m, .refl k q)) (hm : 1 ≤ m)
    (halpha : DHasType μ Γ alpha (.hom (k + 1) A p q) bdA) :
    Step (.whiskerR k alpha f)
        (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) alpha)
        (Bidegree.shift 1 (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) alpha) (.hom (k + 1) A p q)
      (Bidegree.shift 1 (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) := by
  have hpos : 1 ≤ (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bdA
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  have htick := DHasType.tick μ Γ alpha (.hom (k + 1) A p q) bdA (m + 1) halpha
  rw [comp_tick_degree_right m bdA] at htick
  exact ⟨Step.whiskerR_refl_tick k m alpha f q bdA hf hm hpos, htick⟩

theorem DHasType.subject_migration_congWhiskerL1
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w f' alpha : Term}
    {bdF bdA : Bidegree} {Δ₁ : Nat}
    (h1 : DHasType μ Γ₁ f' (.hom k A p q) (Bidegree.shift Δ₁ bdF))
    (h2 : DHasType μ Γ₂ alpha (.hom (k + 1) A q w) bdA)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₁ ≤ bdF.pos) :
    DHasType μ Γ (.whiskerL k f' alpha) (.hom (k + 1) A p w)
      (Bidegree.shift Δ₁ (bdF + bdA + Bidegree.onePos)) := by
  have h := DHasType.whiskerL μ Γ₁ Γ₂ Γ k A p q w f' alpha
      (Bidegree.shift Δ₁ bdF) bdA h1 h2 hadd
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

theorem DHasType.subject_migration_congWhiskerL2
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w f alpha' : Term}
    {bdF bdA : Bidegree} {Δ₂ : Nat}
    (h1 : DHasType μ Γ₁ f (.hom k A p q) bdF)
    (h2 : DHasType μ Γ₂ alpha' (.hom (k + 1) A q w) (Bidegree.shift Δ₂ bdA))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₂ ≤ bdA.pos) :
    DHasType μ Γ (.whiskerL k f alpha') (.hom (k + 1) A p w)
      (Bidegree.shift Δ₂ (bdF + bdA + Bidegree.onePos)) := by
  have h := DHasType.whiskerL μ Γ₁ Γ₂ Γ k A p q w f alpha' bdF
      (Bidegree.shift Δ₂ bdA) h1 h2 hadd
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

theorem DHasType.subject_migration_congWhiskerR1
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w alpha' f : Term}
    {bdA bdF : Bidegree} {Δ₁ : Nat}
    (h1 : DHasType μ Γ₁ alpha' (.hom (k + 1) A p q) (Bidegree.shift Δ₁ bdA))
    (h2 : DHasType μ Γ₂ f (.hom k A q w) bdF)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₁ ≤ bdA.pos) :
    DHasType μ Γ (.whiskerR k alpha' f) (.hom (k + 1) A p w)
      (Bidegree.shift Δ₁ (bdA + bdF + Bidegree.onePos)) := by
  have h := DHasType.whiskerR μ Γ₁ Γ₂ Γ k A p q w alpha' f
      (Bidegree.shift Δ₁ bdA) bdF h1 h2 hadd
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

theorem DHasType.subject_migration_congWhiskerR2
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w alpha f' : Term}
    {bdA bdF : Bidegree} {Δ₂ : Nat}
    (h1 : DHasType μ Γ₁ alpha (.hom (k + 1) A p q) bdA)
    (h2 : DHasType μ Γ₂ f' (.hom k A q w) (Bidegree.shift Δ₂ bdF))
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ₂ ≤ bdF.pos) :
    DHasType μ Γ (.whiskerR k alpha f') (.hom (k + 1) A p w)
      (Bidegree.shift Δ₂ (bdA + bdF + Bidegree.onePos)) := by
  have h := DHasType.whiskerR μ Γ₁ Γ₂ Γ k A p q w alpha f' bdA
      (Bidegree.shift Δ₂ bdF) h1 h2 hadd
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

/-! ## Let-β (closed carriers, empty context) -/

/--
`tick (m+1) (v[a,b])` at the let-β degree. `A`, `B`, `C` are closed so substitution
does not change the types. `b` is weakened under an unused `A` binder so the first
substitution replaces `y` without capturing `x`. The body is typed through the
dependent substitution lemma `dsubst_typing`.
-/
theorem DHasType.subject_migration_let_contractum
    {μ : Mode} {A B C : Ty} {a b v : Term} {d₁ d₂ dv : Bidegree}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hC : Ty.Closed C)
    (ha : DHasType μ [] a A d₁)
    (hb : DHasType μ [] b B d₂)
    (hv : DHasType μ [⟨1, B, d₂⟩, ⟨1, A, d₁⟩] v C (dv + d₁ + d₂))
    (m : Nat) :
    DHasType μ []
      (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v))) C
      (Bidegree.shift 1
        ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)) := by
  have hbE : DHasType Mode.erased [] b B d₂ := hb.toErased
  have haE : DHasType Mode.erased [] a A d₁ := ha.toErased
  have hAs : Ty.Scoped ([] : Ctx).length A := Ty.closed_imp_scoped0 hA
  have hbW : DHasType μ [⟨0, A, d₁⟩] (Term.shift 0 b) B d₂ := by
    have hw := DHasType.weaken0 μ [] A d₁ b (Term.shift 0 b) B d₂ hAs hb rfl
    simpa [Ty.shift_closed hB 0] using hw
  have hbW0 : d₂.pos = 0 →
      DHasType Mode.erased (Ctx.zeroCtx [⟨0, A, d₁⟩]) (Term.shift 0 b) B d₂ := by
    intro _
    have hw := DHasType.weaken0 Mode.erased [] A d₁ b (Term.shift 0 b) B d₂ hAs hbE rfl
    simpa [Ctx.zeroCtx, Ctx.zeroify, Ty.shift_closed hB 0] using hw
  have ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx ([] : Ctx)) a A d₁ :=
    fun _ => haE
  have hmid : CtxAddMul [⟨1, A, d₁⟩] [⟨0, A, d₁⟩] [⟨1, A, d₁⟩] 1 := by
    show CtxAdd [⟨1, A, d₁⟩] (Ctx.smul 1 [⟨0, A, d₁⟩]) [⟨1, A, d₁⟩]
    rw [Ctx.smul_one]
    exact CtxAdd.cons CtxAdd.nil
  have hsub1 := dsubst_typing hv hbW hbW0 hmid
  have hsub1' : DHasType μ [⟨1, A, d₁⟩]
      (Term.subst 0 (Term.shift 0 b) v) C (dv + d₁ + d₂) := by
    simpa [Ty.Closed.subst hC, Term.subst0, Ty.subst0] using hsub1
  have hsub2 := dsubst_typing hsub1' ha ha0 (CtxAddMul.nil 1)
  have hsub2' : DHasType μ []
      (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)) C (dv + d₁ + d₂) := by
    simpa [Ty.Closed.subst hC, Term.subst0, Ty.subst0] using hsub2
  have htick := DHasType.tick μ [] _ C (dv + d₁ + d₂) (m + 1) hsub2'
  have hdeg :
      (⟨(dv + d₁ + d₂).pos, (dv + d₁ + d₂).neg + (m + 1)⟩ : Bidegree) =
        Bidegree.shift 1
          ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos) := by
    cases d₁; cases d₂; cases dv
    apply Bidegree.ext <;>
      simp only [Bidegree.add_def, Bidegree.onePos_def, Bidegree.shift_def] <;> omega
  rw [hdeg] at htick
  exact htick

theorem DHasType.subject_migration_letBeta_step
    {μ : Mode} {A B C : Ty} {a b v : Term} {d₁ d₂ dv : Bidegree}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hC : Ty.Closed C)
    (ha : DHasType μ [] a A d₁)
    (hb : DHasType μ [] b B d₂)
    (hv : DHasType μ [⟨1, B, d₂⟩, ⟨1, A, d₁⟩] v C (dv + d₁ + d₂)) :
    Step (.letPair (.pair a b) v)
         (d₁ + d₂ + dv + Bidegree.onePos)
         (.tick 1 (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)))
         (Bidegree.shift 1 (d₁ + d₂ + dv + Bidegree.onePos)) ∧
    DHasType μ []
      (.tick 1 (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v))) C
      (Bidegree.shift 1 (d₁ + d₂ + dv + Bidegree.onePos)) := by
  have hΔ : 1 ≤ (d₁ + d₂ + dv + Bidegree.onePos).pos := by
    cases d₁; cases d₂; cases dv
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  refine ⟨Step.letBeta a b v d₁ d₂ dv hΔ, ?_⟩
  simpa using DHasType.subject_migration_let_contractum hA hB hC ha hb hv 0

theorem DHasType.subject_migration_letBeta_tick_step
    {μ : Mode} {A B C : Ty} {u a b v : Term} {d₁ d₂ dv : Bidegree} {m : Nat}
    (hA : Ty.Closed A) (hB : Ty.Closed B) (hC : Ty.Closed C)
    (ha : DHasType μ [] a A d₁)
    (hb : DHasType μ [] b B d₂)
    (hv : DHasType μ [⟨1, B, d₂⟩, ⟨1, A, d₁⟩] v C (dv + d₁ + d₂))
    (hu : Term.peelTicks u = (m, .pair a b)) (hm : 1 ≤ m) :
    Step (.letPair u v)
         ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)
         (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)))
         (Bidegree.shift 1
           ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)) ∧
    DHasType μ []
      (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v))) C
      (Bidegree.shift 1
        ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)) := by
  have hΔ : 1 ≤
      ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos).pos := by
    cases d₁; cases d₂; cases dv
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  exact ⟨Step.letBeta_tick m u a b v d₁ d₂ dv hu hm hΔ,
    DHasType.subject_migration_let_contractum hA hB hC ha hb hv m⟩

/-! ## Erased β with a migrated argument annotation -/

/--
`r = 0` β with an arbitrary migrated annotation `da = 𝒮_Δ(d₁)`. The erased binder is
unused at runtime, so the contractum is typed at `d₂`. The payload is only required
to be scoped in `Y`; the dependent codomain becomes `B[a/x]`.
-/
theorem DHasType.subject_migration_typing_erased
    {μ : Mode} {Y Θ Γ : Ctx} {A B : Ty} {t a : Term} {d₁ d₂ da : Bidegree} {Δ : Nat}
    (ht : DHasType μ (⟨0, A, d₁⟩ :: Y) t B d₂)
    (hda : da = Bidegree.shift Δ d₁) (hΔ : Δ ≤ d₁.pos)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A da)
    (hsc : Term.Scoped Y.length a)
    (hadd : CtxAddMul Y Θ Γ 0) :
    DHasType μ Γ (.tick (tickAmount 0 da) (Term.subst0 a t)) (Ty.subst0 a B)
      (Bidegree.shift (deltaBeta 0 da) (d₂ + rhat 0 * da + Bidegree.onePos)) := by
  have ha0' : d₁.pos = 0 →
      DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁ := by
    intro hp
    have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    have : da = d₁ := by rw [hda]; cases d₁; rfl
    rw [← this]
    exact ha0 hp
  have hs := dsubst_typing_zero ht ha0' hadd hsc
  have htickAmt : tickAmount 0 da = 1 + da.pos + da.neg := tickAmount_zero da
  have hΔβ : deltaBeta 0 da = 1 + da.pos := deltaBeta_zero da
  rw [htickAmt, hΔβ]
  have htick := DHasType.tick μ Γ (Term.subst0 a t) (Ty.subst0 a B) d₂
    (1 + da.pos + da.neg) hs
  have hd := beta_degree_zero da d₂
  simp only at hd
  rw [← hd]
  exact htick

end QCDTT
