/-
  Dependent derived cells: verified paths, Kan fill, `iRefl`, parallel Gray composite,
  reification, unitors as `iLam` paths, and concrete higher cells, all over `DHasType`.

  Compared with `DerivedCells`: no `Ty.Closed` / `Term.Closed` premises. The carrier
  needs only `Ty.Scoped Γ.length A`, and the endpoints may be open terms.
-/
import LeanProof.QCDTT.DReductionRules
import LeanProof.QCDTT.DerivedCells

namespace QCDTT
namespace DerivedCells

open DirectedCubical

/-! ## Verified paths -/

structure DVerifiedIPath (μ : Mode) where
  Γ : Ctx
  A : Ty
  t0 : Term
  t1 : Term
  Δ : Nat
  bd : Bidegree
  hΔ : Δ ≤ bd.pos
  hA : Ty.Scoped Γ.length A
  ht0 : DHasType μ Γ t0 A bd
  ht1 : DHasType μ Γ t1 A (Bidegree.shift Δ bd)
  hw : RedWitness t0 bd t1 (Bidegree.shift Δ bd) Δ
  hpath : DHasType μ Γ (.iLam Δ t0 t1) (.iPath Δ A t0 t1) bd

def DVerifiedIPath.ofCore {μ : Mode} (Γ : Ctx) (A : Ty) (t0 t1 : Term) (Δ : Nat)
    (bd : Bidegree) (hΔ : Δ ≤ bd.pos) (hA : Ty.Scoped Γ.length A)
    (ht0 : DHasType μ Γ t0 A bd)
    (ht1 : DHasType μ Γ t1 A (Bidegree.shift Δ bd))
    (hw : RedWitness t0 bd t1 (Bidegree.shift Δ bd) Δ) : DVerifiedIPath μ where
  Γ := Γ
  A := A
  t0 := t0
  t1 := t1
  Δ := Δ
  bd := bd
  hΔ := hΔ
  hA := hA
  ht0 := ht0
  ht1 := ht1
  hw := hw
  hpath := DHasType.iLam μ Γ Δ A t0 t1 bd hΔ hA ht0 ht1 hw

/-! ## Kan fill -/

theorem iKanFill_typed_dep {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 t2 : Term}
    {Δ1 Δ2 : Nat} {bd : Bidegree}
    (hsum : Δ1 + Δ2 ≤ bd.pos)
    (hA : Ty.Scoped Γ.length A)
    (ht0 : DHasType μ Γ t0 A bd)
    (ht2 : DHasType μ Γ t2 A (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)))
    (hw1 : RedWitness t0 bd t1 (Bidegree.shift Δ1 bd) Δ1)
    (hw2 : RedWitness t1 (Bidegree.shift Δ1 bd) t2
      (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)) Δ2) :
    DHasType μ Γ (iKanFill Δ1 Δ2 t0 t1 t2)
      (.iPath (Δ1 + Δ2) A t0 t2) bd := by
  have ht2' : DHasType μ Γ t2 A (Bidegree.shift (Δ1 + Δ2) bd) := by
    rw [Bidegree.shift_shift'] at ht2
    exact ht2
  have hw := RedWitness.trans hw1 hw2 hsum
  exact DHasType.iLam μ Γ (Δ1 + Δ2) A t0 t2 bd hsum hA ht0 ht2' hw

theorem iKanFill_from_paths_typed_dep {μ : Mode} (v1 v2 : DVerifiedIPath μ)
    (hΓ : v2.Γ = v1.Γ) (hAeq : v2.A = v1.A) (hglue : v2.t0 = v1.t1)
    (hbd : v2.bd = Bidegree.shift v1.Δ v1.bd)
    (hsum : v1.Δ + v2.Δ ≤ v1.bd.pos) :
    DHasType μ v1.Γ (iKanFill v1.Δ v2.Δ v1.t0 v1.t1 v2.t1)
      (.iPath (v1.Δ + v2.Δ) v1.A v1.t0 v2.t1) v1.bd := by
  have ht := v2.ht1
  have hw := v2.hw
  simp only [hΓ, hAeq, hglue, hbd] at ht hw
  exact iKanFill_typed_dep (Γ := v1.Γ) (A := v1.A) (t0 := v1.t0) (t1 := v1.t1)
    (t2 := v2.t1) (Δ1 := v1.Δ) (Δ2 := v2.Δ) (bd := v1.bd)
    hsum v1.hA v1.ht0 ht v1.hw hw

theorem iKanAssocCube_typed_dep {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 t2 t3 : Term}
    {Δ1 Δ2 Δ3 : Nat} {bd : Bidegree}
    (hsum : Δ1 + Δ2 + Δ3 ≤ bd.pos)
    (hA : Ty.Scoped Γ.length A)
    (ht0 : DHasType μ Γ t0 A bd)
    (ht3 : DHasType μ Γ t3 A (Bidegree.shift (Δ1 + Δ2 + Δ3) bd))
    (hw1 : RedWitness t0 bd t1 (Bidegree.shift Δ1 bd) Δ1)
    (hw2 : RedWitness t1 (Bidegree.shift Δ1 bd) t2 (Bidegree.shift (Δ1 + Δ2) bd) Δ2)
    (hw3 : RedWitness t2 (Bidegree.shift (Δ1 + Δ2) bd) t3
      (Bidegree.shift (Δ1 + Δ2 + Δ3) bd) Δ3) :
    iKanFill (Δ1 + Δ2) Δ3 t0 t2 t3 = Term.iLam ((Δ1 + Δ2) + Δ3) t0 t3 ∧
    iKanFill Δ1 (Δ2 + Δ3) t0 t1 t3 = Term.iLam (Δ1 + (Δ2 + Δ3)) t0 t3 ∧
    Term.iLam ((Δ1 + Δ2) + Δ3) t0 t3 = Term.iLam (Δ1 + (Δ2 + Δ3)) t0 t3 ∧
    DHasType μ Γ (iKanFill (Δ1 + Δ2) Δ3 t0 t2 t3)
      (.iPath ((Δ1 + Δ2) + Δ3) A t0 t3) bd ∧
    DHasType μ Γ (iKanFill Δ1 (Δ2 + Δ3) t0 t1 t3)
      (.iPath (Δ1 + (Δ2 + Δ3)) A t0 t3) bd := by
  have hLsum : (Δ1 + Δ2) + Δ3 ≤ bd.pos := by simpa [Nat.add_assoc] using hsum
  have hRsum : Δ1 + (Δ2 + Δ3) ≤ bd.pos := by
    simpa [Nat.add_assoc] using hsum
  have h12 : Δ1 + Δ2 ≤ bd.pos := by omega
  have h23 : Δ2 + Δ3 ≤ (Bidegree.shift Δ1 bd).pos := by
    change Δ2 + Δ3 ≤ bd.pos - Δ1
    omega
  have e2 : Bidegree.shift (Δ1 + Δ2) bd =
      Bidegree.shift Δ2 (Bidegree.shift Δ1 bd) :=
    (Bidegree.shift_shift' Δ1 Δ2 bd).symm
  have e3 : Bidegree.shift (Δ1 + Δ2 + Δ3) bd =
      Bidegree.shift Δ3 (Bidegree.shift (Δ1 + Δ2) bd) :=
    (Bidegree.shift_shift' (Δ1 + Δ2) Δ3 bd).symm
  have eR : Bidegree.shift (Δ1 + Δ2 + Δ3) bd =
      Bidegree.shift (Δ2 + Δ3) (Bidegree.shift Δ1 bd) := by
    have h := (Bidegree.shift_shift' Δ1 (Δ2 + Δ3) bd).symm
    simpa [Nat.add_assoc] using h
  have hw2n : RedWitness t1 (Bidegree.shift Δ1 bd) t2
      (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)) Δ2 := by
    simpa [e2] using hw2
  have hw3L : RedWitness t2 (Bidegree.shift (Δ1 + Δ2) bd) t3
      (Bidegree.shift Δ3 (Bidegree.shift (Δ1 + Δ2) bd)) Δ3 := by
    simpa [e3] using hw3
  have ht3L : DHasType μ Γ t3 A
      (Bidegree.shift Δ3 (Bidegree.shift (Δ1 + Δ2) bd)) := by
    simpa [e3] using ht3
  have hw3R : RedWitness t2 (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)) t3
      (Bidegree.shift Δ3 (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd))) Δ3 := by
    simpa [e2] using hw3L
  have ht3R : DHasType μ Γ t3 A
      (Bidegree.shift (Δ2 + Δ3) (Bidegree.shift Δ1 bd)) := by
    simpa [eR] using ht3
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact congrArg (fun n => Term.iLam n t0 t3) (Nat.add_assoc Δ1 Δ2 Δ3)
  · have hw12 := RedWitness.trans hw1 hw2n h12
    exact iKanFill_typed_dep (t1 := t2) hLsum hA ht0 ht3L hw12 hw3L
  · have hw23 := RedWitness.trans hw2n hw3R h23
    exact iKanFill_typed_dep (t1 := t1) hRsum hA ht0 ht3R hw1 hw23

/-! ## Reflexive unit -/

theorem iRefl_typed_dep {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (hA : Ty.Scoped Γ.length A) (ht : DHasType μ Γ p A bd) :
    DHasType μ Γ (iRefl p) (.iPath 0 A p p) bd := by
  have hΔ : 0 ≤ bd.pos := Nat.zero_le _
  have ht1 : DHasType μ Γ p A (Bidegree.shift 0 bd) := by
    rw [Bidegree.shift_zero]
    exact ht
  exact DHasType.iLam μ Γ 0 A p p bd hΔ hA ht ht1 (RedWitness.refl p bd)

theorem iRefl_beta0_dep {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (ht : DHasType μ Γ p A bd) :
    Step (.iApp0 (iRefl p)) (bd + Bidegree.onePos)
      (.tick 1 p) (Bidegree.shift 1 (bd + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 p) A (Bidegree.shift 1 (bd + Bidegree.onePos)) :=
  DHasType.subject_migration_iBeta0_step (μ := μ) (Γ := Γ) 0 p p bd ht

theorem iRefl_beta1_dep {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (ht : DHasType μ Γ p A bd) :
    Step (.iApp1 (iRefl p)) (Bidegree.shift 0 bd + Bidegree.onePos)
      (.tick 1 p) (Bidegree.shift 1 (Bidegree.shift 0 bd + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 p) A
      (Bidegree.shift 1 (Bidegree.shift 0 bd + Bidegree.onePos)) :=
  DHasType.subject_migration_iBeta1_step (μ := μ) (Γ := Γ) 0 p p bd (Nat.zero_le _)
    (by rwa [Bidegree.shift_zero])

/-! ## Parallel Gray composite and whiskers -/

theorem iHComp2_typed_dep {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty}
    {p1 q1 p2 q2 : Term} {Δ1 Δ2 : Nat} {bd1 bd2 : Bidegree}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hAB : Ty.Scoped Γ.length (.tensor A B))
    (hΔ1 : Δ1 ≤ bd1.pos) (hΔ2 : Δ2 ≤ bd2.pos)
    (hp1t : DHasType μ Γ₁ p1 A bd1)
    (hq1t : DHasType μ Γ₁ q1 A (Bidegree.shift Δ1 bd1))
    (hp2t : DHasType μ Γ₂ p2 B bd2)
    (hq2t : DHasType μ Γ₂ q2 B (Bidegree.shift Δ2 bd2))
    (hw1 : RedWitness p1 bd1 q1 (Bidegree.shift Δ1 bd1) Δ1)
    (hw2 : RedWitness p2 bd2 q2 (Bidegree.shift Δ2 bd2) Δ2) :
    DHasType μ Γ (iHComp2 Δ1 Δ2 p1 q1 p2 q2)
      (.iPath (Δ1 + Δ2) (.tensor A B) (.pair p1 p2) (.pair q1 q2))
      (bd1 + bd2) := by
  have hsum : Δ1 + Δ2 ≤ (bd1 + bd2).pos := by
    cases bd1; cases bd2
    simp only [Bidegree.add_def] at *
    omega
  have hstart := DHasType.pair μ Γ₁ Γ₂ Γ A B p1 p2 bd1 bd2 hp1t hp2t hadd
  have hend0 := DHasType.pair μ Γ₁ Γ₂ Γ A B q1 q2
      (Bidegree.shift Δ1 bd1) (Bidegree.shift Δ2 bd2) hq1t hq2t hadd
  have hend : DHasType μ Γ (.pair q1 q2) (.tensor A B)
      (Bidegree.shift (Δ1 + Δ2) (bd1 + bd2)) := by
    rw [← Bidegree.shift_add_parallel Δ1 Δ2 bd1 bd2 hΔ1 hΔ2]
    exact hend0
  have hw := RedWitness.tensor hw1 hw2 hΔ1 hΔ2
  exact DHasType.iLam μ Γ (Δ1 + Δ2) (.tensor A B) (.pair p1 p2) (.pair q1 q2)
    (bd1 + bd2) hsum hAB hstart hend hw

theorem iWhiskerL_typed_dep {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q0 q1 : Term}
    {Δ : Nat} {bd1 bd2 : Bidegree}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hAB : Ty.Scoped Γ.length (.tensor A B))
    (hΔ : Δ ≤ bd2.pos)
    (hpt : DHasType μ Γ₁ p A bd1)
    (hq0t : DHasType μ Γ₂ q0 B bd2)
    (hq1t : DHasType μ Γ₂ q1 B (Bidegree.shift Δ bd2))
    (hw : RedWitness q0 bd2 q1 (Bidegree.shift Δ bd2) Δ) :
    DHasType μ Γ (iWhiskerL Δ p q0 q1)
      (.iPath (0 + Δ) (.tensor A B) (.pair p q0) (.pair p q1)) (bd1 + bd2) := by
  have hpt1 : DHasType μ Γ₁ p A (Bidegree.shift 0 bd1) := by
    rw [Bidegree.shift_zero]; exact hpt
  exact iHComp2_typed_dep hadd hAB (Nat.zero_le _) hΔ
    hpt hpt1 hq0t hq1t (RedWitness.refl p bd1) hw

theorem iWhiskerR_typed_dep {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p0 p1 q : Term}
    {Δ : Nat} {bd1 bd2 : Bidegree}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hAB : Ty.Scoped Γ.length (.tensor A B))
    (hΔ : Δ ≤ bd1.pos)
    (hp0t : DHasType μ Γ₁ p0 A bd1)
    (hp1t : DHasType μ Γ₁ p1 A (Bidegree.shift Δ bd1))
    (hqt : DHasType μ Γ₂ q B bd2)
    (hw : RedWitness p0 bd1 p1 (Bidegree.shift Δ bd1) Δ) :
    DHasType μ Γ (iWhiskerR Δ p0 p1 q)
      (.iPath (Δ + 0) (.tensor A B) (.pair p0 q) (.pair p1 q)) (bd1 + bd2) := by
  have hqt1 : DHasType μ Γ₂ q B (Bidegree.shift 0 bd2) := by
    rw [Bidegree.shift_zero]; exact hqt
  exact iHComp2_typed_dep hadd hAB hΔ (Nat.zero_le _)
    hp0t hp1t hqt hqt1 hw (RedWitness.refl q bd2)

/-! ## Identity-cell tower -/

theorem iIdCell_scoped {n : Nat} {p : Term} (hp : Term.Scoped n p) :
    ∀ k, Term.Scoped n (iIdCell k p)
  | 0 => hp
  | k + 1 => by
      have ih := iIdCell_scoped hp k
      exact ⟨ih, ih⟩

theorem iHomTower_scoped {n : Nat} {A : Ty} {p : Term}
    (hA : Ty.Scoped n A) (hp : Term.Scoped n p) :
    ∀ k, Ty.Scoped n (iHomTower k A p)
  | 0 => hA
  | k + 1 => by
      have ih := iHomTower_scoped hA hp k
      have hc := iIdCell_scoped hp k
      exact ⟨ih, hc, hc⟩

theorem iIdCell_typed_dep {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (hA : Ty.Scoped Γ.length A) (hp : Term.Scoped Γ.length p)
    (ht : DHasType μ Γ p A bd) :
    ∀ k, DHasType μ Γ (iIdCell k p) (iHomTower k A p) bd
  | 0 => ht
  | n + 1 => by
      have ih := iIdCell_typed_dep hA hp ht n
      simpa [iIdCell, iHomTower] using
        iRefl_typed_dep (iHomTower_scoped hA hp n) ih

/-! ## Reification `iPath → Hom¹` -/

theorem reifyIPathToHom_dep {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 c : Term}
    {Δ d0n : Nat}
    (hA : Ty.Scoped Γ.length A) (hz : Ctx.isZero Γ) (hΔ : 1 ≤ Δ)
    (_ht0 : DHasType μ Γ t0 A ⟨Δ, d0n⟩)
    (ht1 : DHasType μ Γ t1 A ⟨0, d0n + Δ⟩)
    (hc : DHasType μ Γ c A ⟨0, d0n⟩)
    (_hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    DHasType μ Γ (.cell 1 A c t1 Δ) (.hom 1 A c t1) ⟨0, Δ⟩ := by
  have hmin : deltaMin 1 = 1 := deltaMin_le3 (by decide) (by decide)
  have hfloor : deltaMin 1 ≤ Δ := by simp [hmin, hΔ]
  have hpol : d0n + deltaMin 1 ≤ d0n + Δ := by simp [hmin]; omega
  exact DHasType.cell μ Γ 1 A c t1 d0n (d0n + Δ) Δ
    (by decide) hA hc.toErased ht1.toErased hz hfloor hpol

theorem reifyIPath_iLam_dep {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 : Term} {Δ d0n : Nat}
    (hA : Ty.Scoped Γ.length A) (hΔ : 1 ≤ Δ)
    (ht0 : DHasType μ Γ t0 A ⟨Δ, d0n⟩)
    (ht1 : DHasType μ Γ t1 A ⟨0, d0n + Δ⟩)
    (hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    DHasType μ Γ (.iLam Δ t0 t1) (.iPath Δ A t0 t1) ⟨Δ, d0n⟩ := by
  have hle : Δ ≤ (⟨Δ, d0n⟩ : Bidegree).pos := by
    have := hΔ
    simp
  have ht1' : DHasType μ Γ t1 A (Bidegree.shift Δ ⟨Δ, d0n⟩) := by
    have e : Bidegree.shift Δ ⟨Δ, d0n⟩ = ⟨0, d0n + Δ⟩ := by
      apply Bidegree.ext
      · simp [Bidegree.shift_def]
      · simp [Bidegree.shift_def]
    rw [e]
    exact ht1
  exact DHasType.iLam μ Γ Δ A t0 t1 ⟨Δ, d0n⟩ hle hA ht0 ht1' hw

/-! ## Unitors as verified 1-cells -/

theorem ctxAdd_of_isZero_dep {Γ : Ctx} (hz : Ctx.isZero Γ) : CtxAdd Γ Γ Γ := by
  induction Γ with
  | nil => exact CtxAdd.nil
  | cons e Γ ih =>
      obtain ⟨hr, hΓ⟩ := hz
      cases e with
      | mk r A d =>
          have hr' : r = 0 := hr
          subst hr'
          simpa using (CtxAdd.cons (ih hΓ))

theorem leftUnitor_typed_dep {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {dp : Nat} {bd₂ : Bidegree}
    (hk : 1 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Scoped Γ.length A) (hpS : Term.Scoped Γ.length p)
    (hqS : Term.Scoped Γ.length q)
    (hp : DHasType Mode.erased Γ p A ⟨0, dp⟩)
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₂) :
    let d := (⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos
    let redex := Term.comp k (.refl k p) phi
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    DHasType μ Γ (.iLam 1 redex contractum)
      (.iPath 1 (.hom k A p q) redex contractum) d := by
  intro d redex contractum
  have hrefl := DHasType.refl μ Γ k A p dp hk hA hp hz
  have hcomp := DHasType.comp μ Γ Γ Γ k A p p q (.refl k p) phi ⟨0, 0⟩ bd₂
    hk hrefl hphi (ctxAdd_of_isZero_dep hz)
  have hsm := DHasType.subject_migration_comp_refl_l hphi
  have hstep : Step redex d contractum (Bidegree.shift 1 d) := hsm.1
  have hcon : DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) := hsm.2
  have hw := RedWitness.of_step_shift hstep
  have hle : 1 ≤ d.pos := by
    cases bd₂
    simp only [d, Bidegree.add_def, Bidegree.onePos_def]
    omega
  have hty := DHasType.iLam μ Γ 1 (.hom k A p q) redex contractum d hle
    ⟨hA, hpS, hqS⟩ hcomp hcon hw
  exact ⟨hstep, hcon, hw, hty⟩

theorem rightUnitor_typed_dep {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {dq : Nat} {bd₁ : Bidegree}
    (hk : 1 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Scoped Γ.length A) (hpS : Term.Scoped Γ.length p)
    (hqS : Term.Scoped Γ.length q)
    (hq : DHasType Mode.erased Γ q A ⟨0, dq⟩)
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₁) :
    let d := bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos
    let redex := Term.comp k phi (.refl k q)
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    DHasType μ Γ (.iLam 1 redex contractum)
      (.iPath 1 (.hom k A p q) redex contractum) d := by
  intro d redex contractum
  have hrefl := DHasType.refl μ Γ k A q dq hk hA hq hz
  have hcomp := DHasType.comp μ Γ Γ Γ k A p q q phi (.refl k q) bd₁ ⟨0, 0⟩
    hk hphi hrefl (ctxAdd_of_isZero_dep hz)
  have hsm := DHasType.subject_migration_comp_refl_r hphi
  have hstep : Step redex d contractum (Bidegree.shift 1 d) := hsm.1
  have hcon : DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) := hsm.2
  have hw := RedWitness.of_step_shift hstep
  have hle : 1 ≤ d.pos := by
    cases bd₁
    simp only [d, Bidegree.add_def, Bidegree.onePos_def]
    omega
  have hty := DHasType.iLam μ Γ 1 (.hom k A p q) redex contractum d hle
    ⟨hA, hpS, hqS⟩ hcomp hcon hw
  exact ⟨hstep, hcon, hw, hty⟩

/-! ## Concrete higher cells (constructors, not paths) -/

namespace DExamples

def A : Ty := .base 1
def c : Term := .const 1
def t1 : Term := .tick 1 c
def t2 : Term := .tick 1 t1

theorem hAs : Ty.Scoped 0 A := trivial
theorem c_ty : DHasType Mode.runtime [] c A ⟨0, 1⟩ := DHasType.const Mode.runtime 1 1
theorem t1_ty : DHasType Mode.runtime [] t1 A ⟨0, 2⟩ :=
  DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty
theorem t2_ty : DHasType Mode.runtime [] t2 A ⟨0, 3⟩ :=
  DHasType.tick Mode.runtime [] t1 A ⟨0, 2⟩ 1 t1_ty

def cell4 : Term := .cell 4 A c c 0

theorem cell4_typed :
    DHasType Mode.runtime [] cell4 (.hom 4 A c c) ⟨0, 0⟩ :=
  DHasType.cell Mode.runtime [] 4 A c c 1 1 0 (by decide) hAs
    c_ty.toErased c_ty.toErased trivial
    (by rw [deltaMin_ge4 (by decide)]; decide)
    (by decide)

theorem assocCell_ex_typed :
    DHasType Mode.runtime [] (.assocCell 4 cell4 cell4 cell4) (.hom 5 A c c) ⟨2, 0⟩ := by
  have h := DHasType.assocCell Mode.runtime [] [] [] [] [] 4 A c c c c
      cell4 cell4 cell4 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
      cell4_typed cell4_typed cell4_typed CtxAdd.nil CtxAdd.nil
  simpa [Bidegree.add_def] using h

def cell2a : Term := .cell 2 A c t1 1
def cell2b : Term := .cell 2 A t1 t2 1

theorem cell2a_typed :
    DHasType Mode.runtime [] cell2a (.hom 2 A c t1) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime [] 2 A c t1 1 2 1 (by decide) hAs
    c_ty.toErased t1_ty.toErased trivial
    (by rw [deltaMin_le3 (by decide) (by decide)]; decide)
    (by decide)

theorem cell2b_typed :
    DHasType Mode.runtime [] cell2b (.hom 2 A t1 t2) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime [] 2 A t1 t2 2 3 1 (by decide) hAs
    t1_ty.toErased t2_ty.toErased trivial
    (by rw [deltaMin_le3 (by decide) (by decide)]; decide)
    (by decide)

theorem interchangeCell_ex_typed :
    DHasType Mode.runtime [] (.interchangeCell cell2a cell2b cell2a cell2b)
      (.hom 3 (.tensor A A) (.pair c c) (.pair t2 t2))
      (⟨0, 1⟩ + ⟨0, 1⟩ + ⟨0, 1⟩ + ⟨0, 1⟩ + ⟨2, 0⟩) :=
  DHasType.interchangeCell Mode.runtime [] [] [] [] [] [] [] A A
    c t1 t2 c t1 t2 cell2a cell2b cell2a cell2b
    ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩
    cell2a_typed cell2b_typed cell2a_typed cell2b_typed
    CtxAdd.nil CtxAdd.nil CtxAdd.nil

theorem pentagonCell_ex_typed :
    DHasType Mode.runtime [] (.pentagonCell 4 cell4 cell4 cell4 cell4) (.hom 6 A c c)
      ⟨3, 0⟩ := by
  have h := DHasType.pentagonCell Mode.runtime [] [] [] [] [] [] [] 4 A
      c c c c c cell4 cell4 cell4 cell4 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
      cell4_typed cell4_typed cell4_typed cell4_typed
      CtxAdd.nil CtxAdd.nil CtxAdd.nil
  simpa [Bidegree.add_def] using h

def cell3 : Term := .cell 3 A c t1 1

theorem cell3_typed :
    DHasType Mode.runtime [] cell3 (.hom 3 A c t1) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime [] 3 A c t1 1 2 1 (by decide) hAs
    c_ty.toErased t1_ty.toErased trivial
    (by rw [deltaMin_le3 (by decide) (by decide)]; decide)
    (by decide)

theorem zamolodchikovCell_ex_typed :
    DHasType Mode.runtime [] (.zamolodchikovCell cell3 cell3) (.hom 4 A c t1)
      (⟨0, 1⟩ + ⟨0, 1⟩) :=
  DHasType.zamolodchikovCell Mode.runtime [] [] [] A c t1 cell3 cell3 ⟨0, 1⟩ ⟨0, 1⟩
    cell3_typed cell3_typed CtxAdd.nil

end DExamples

end DerivedCells
end QCDTT
