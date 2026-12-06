/-
  Q-CDTT — Derived cubical cells, Kan composition, and reification.

  Directed Kan composition and the synthetic cubical engine are built from
  `iLam` / `RedWitness` (iso-mass). Reification is the crystal bridge
  `iPath → Hom¹`. Coherence cells that the paper phrases as paths between
  `comp` bracketings are stated only at the degree / cube level: there is no
  reduction relating those bracketings, so no `RedWitness` is invented.
-/
import LeanProof.QCDTT.InternalInterval
import LeanProof.QCDTT.DirectedCubical

namespace QCDTT
namespace DerivedCells

open DirectedCubical

/-! ## Verified paths -/

/--
A path whose operational witness and `iLam` typing are both on record.
`t1` and the witness are the proof-relevant telemetry; the boundary term is
`iLam Δ t0 t1`.
-/
structure VerifiedIPath (μ : Mode) where
  Γ : Ctx
  A : Ty
  t0 : Term
  t1 : Term
  Δ : Nat
  bd : Bidegree
  hΔ : Δ ≤ bd.pos
  hA : Ty.Closed A
  hc0 : Term.Closed t0
  hc1 : Term.Closed t1
  ht0 : HasType μ Γ t0 A bd
  ht1 : HasType μ Γ t1 A (Bidegree.shift Δ bd)
  hw : RedWitness t0 bd t1 (Bidegree.shift Δ bd) Δ
  hpath : HasType μ Γ (.iLam Δ t0 t1) (.iPath Δ A t0 t1) bd

/-- Build a verified path from the iLam premises; the path typing is `iLam`. -/
def VerifiedIPath.ofCore {μ : Mode} (Γ : Ctx) (A : Ty) (t0 t1 : Term) (Δ : Nat)
    (bd : Bidegree) (hΔ : Δ ≤ bd.pos) (hA : Ty.Closed A) (hc0 : Term.Closed t0)
    (hc1 : Term.Closed t1) (ht0 : HasType μ Γ t0 A bd)
    (ht1 : HasType μ Γ t1 A (Bidegree.shift Δ bd))
    (hw : RedWitness t0 bd t1 (Bidegree.shift Δ bd) Δ) : VerifiedIPath μ where
  Γ := Γ
  A := A
  t0 := t0
  t1 := t1
  Δ := Δ
  bd := bd
  hΔ := hΔ
  hA := hA
  hc0 := hc0
  hc1 := hc1
  ht0 := ht0
  ht1 := ht1
  hw := hw
  hpath := HasType.iLam μ Γ Δ A t0 t1 bd hΔ hA hc0 hc1 ht0 ht1 hw

/-! ## Kan fill -/

/--
Boundary-quotiented Kan composite. The midpoint `t1` is not stored in the
term: it lives only in the `RedWitness.trans` derivation.
-/
def iKanFill (Δ1 Δ2 : Nat) (t0 _t1 t2 : Term) : Term :=
  .iLam (Δ1 + Δ2) t0 t2

/--
`iKanFill_typed`. From the two segment witnesses, `RedWitness.trans` types
`iLam (Δ1+Δ2) t0 t2` at the shared base degree `bd`.
-/
theorem iKanFill_typed {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 t2 : Term}
    {Δ1 Δ2 : Nat} {bd : Bidegree}
    (hsum : Δ1 + Δ2 ≤ bd.pos)
    (hA : Ty.Closed A) (hc0 : Term.Closed t0) (hc2 : Term.Closed t2)
    (ht0 : HasType μ Γ t0 A bd)
    (ht2 : HasType μ Γ t2 A (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)))
    (hw1 : RedWitness t0 bd t1 (Bidegree.shift Δ1 bd) Δ1)
    (hw2 : RedWitness t1 (Bidegree.shift Δ1 bd) t2
      (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)) Δ2) :
    HasType μ Γ (iKanFill Δ1 Δ2 t0 t1 t2)
      (.iPath (Δ1 + Δ2) A t0 t2) bd := by
  have ht2' : HasType μ Γ t2 A (Bidegree.shift (Δ1 + Δ2) bd) := by
    rw [Bidegree.shift_shift'] at ht2
    exact ht2
  have hw := RedWitness.trans hw1 hw2 hsum
  exact HasType.iLam μ Γ (Δ1 + Δ2) A t0 t2 bd hsum hA hc0 hc2 ht0 ht2' hw

/-- Same fill, read off two `VerifiedIPath`s that share the midpoint. -/
theorem iKanFill_from_paths_typed {μ : Mode} (v1 v2 : VerifiedIPath μ)
    (hΓ : v2.Γ = v1.Γ) (hAeq : v2.A = v1.A) (hglue : v2.t0 = v1.t1)
    (hbd : v2.bd = Bidegree.shift v1.Δ v1.bd)
    (hsum : v1.Δ + v2.Δ ≤ v1.bd.pos) :
    HasType μ v1.Γ (iKanFill v1.Δ v2.Δ v1.t0 v1.t1 v2.t1)
      (.iPath (v1.Δ + v2.Δ) v1.A v1.t0 v2.t1) v1.bd := by
  have ht := v2.ht1
  have hw := v2.hw
  have hc := v2.hc1
  simp only [hΓ, hAeq, hglue, hbd] at ht hw hc
  exact iKanFill_typed (Γ := v1.Γ) (A := v1.A) (t0 := v1.t0) (t1 := v1.t1)
    (t2 := v2.t1) (Δ1 := v1.Δ) (Δ2 := v2.Δ) (bd := v1.bd)
    hsum v1.hA v1.hc0 hc v1.ht0 ht v1.hw hw

/-- Mass is unchanged across the concatenated budget. -/
theorem iKanFill_mass {bd : Bidegree} {Δ1 Δ2 : Nat} (hsum : Δ1 + Δ2 ≤ bd.pos) :
    (Bidegree.shift (Δ1 + Δ2) bd).mass = bd.mass :=
  Bidegree.mass_shift _ _ hsum

/--
Strict associativity of three-segment fills.

Both bracketings are the boundary term `iLam _ t0 t3`. They are equal because
`(Δ1+Δ2)+Δ3 = Δ1+(Δ2+Δ3)` (`Nat.add_assoc`), not because a reduction relates
two different composites. There is no `comp`-bracketing here.
-/
theorem iKanAssocCube_typed {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 t2 t3 : Term}
    {Δ1 Δ2 Δ3 : Nat} {bd : Bidegree}
    (hsum : Δ1 + Δ2 + Δ3 ≤ bd.pos)
    (hA : Ty.Closed A)
    (hc0 : Term.Closed t0) (_hc1 : Term.Closed t1) (_hc2 : Term.Closed t2)
    (hc3 : Term.Closed t3)
    (ht0 : HasType μ Γ t0 A bd)
    (_ht1 : HasType μ Γ t1 A (Bidegree.shift Δ1 bd))
    (_ht2 : HasType μ Γ t2 A (Bidegree.shift (Δ1 + Δ2) bd))
    (ht3 : HasType μ Γ t3 A (Bidegree.shift (Δ1 + Δ2 + Δ3) bd))
    (hw1 : RedWitness t0 bd t1 (Bidegree.shift Δ1 bd) Δ1)
    (hw2 : RedWitness t1 (Bidegree.shift Δ1 bd) t2 (Bidegree.shift (Δ1 + Δ2) bd) Δ2)
    (hw3 : RedWitness t2 (Bidegree.shift (Δ1 + Δ2) bd) t3
      (Bidegree.shift (Δ1 + Δ2 + Δ3) bd) Δ3) :
    iKanFill (Δ1 + Δ2) Δ3 t0 t2 t3 = Term.iLam ((Δ1 + Δ2) + Δ3) t0 t3 ∧
    iKanFill Δ1 (Δ2 + Δ3) t0 t1 t3 = Term.iLam (Δ1 + (Δ2 + Δ3)) t0 t3 ∧
    Term.iLam ((Δ1 + Δ2) + Δ3) t0 t3 = Term.iLam (Δ1 + (Δ2 + Δ3)) t0 t3 ∧
    HasType μ Γ (iKanFill (Δ1 + Δ2) Δ3 t0 t2 t3)
      (.iPath ((Δ1 + Δ2) + Δ3) A t0 t3) bd ∧
    HasType μ Γ (iKanFill Δ1 (Δ2 + Δ3) t0 t1 t3)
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
  have ht3L : HasType μ Γ t3 A
      (Bidegree.shift Δ3 (Bidegree.shift (Δ1 + Δ2) bd)) := by
    simpa [e3] using ht3
  have hw3R : RedWitness t2 (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd)) t3
      (Bidegree.shift Δ3 (Bidegree.shift Δ2 (Bidegree.shift Δ1 bd))) Δ3 := by
    simpa [e2] using hw3L
  have ht3R : HasType μ Γ t3 A
      (Bidegree.shift (Δ2 + Δ3) (Bidegree.shift Δ1 bd)) := by
    simpa [eR] using ht3
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact congrArg (fun n => Term.iLam n t0 t3) (Nat.add_assoc Δ1 Δ2 Δ3)
  · have hw12 := RedWitness.trans hw1 hw2n h12
    exact iKanFill_typed (t1 := t2) hLsum hA hc0 hc3 ht0 ht3L hw12 hw3L
  · have hw23 := RedWitness.trans hw2n hw3R h23
    exact iKanFill_typed (t1 := t1) hRsum hA hc0 hc3 ht0 ht3R hw1 hw23

/-! ## Reflexive unit and synthetic engine -/

/-- Degenerate unit `iRefl p := iLam 0 p p`. -/
def iRefl (p : Term) : Term := .iLam 0 p p

theorem iRefl_typed {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (hA : Ty.Closed A) (hp : Term.Closed p) (ht : HasType μ Γ p A bd) :
    HasType μ Γ (iRefl p) (.iPath 0 A p p) bd := by
  have hΔ : 0 ≤ bd.pos := Nat.zero_le _
  have ht1 : HasType μ Γ p A (Bidegree.shift 0 bd) := by
    rw [Bidegree.shift_zero]
    exact ht
  exact HasType.iLam μ Γ 0 A p p bd hΔ hA hp hp ht ht1 (RedWitness.refl p bd)

theorem iRefl_beta0 {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (ht : HasType μ Γ p A bd) :
    Step (.iApp0 (iRefl p)) (bd + Bidegree.onePos)
      (.tick 1 p) (Bidegree.shift 1 (bd + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 p) A (Bidegree.shift 1 (bd + Bidegree.onePos)) :=
  subject_migration_iBeta0_step (μ := μ) (Γ := Γ) 0 p p bd ht

theorem iRefl_beta1 {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (ht : HasType μ Γ p A bd) :
    Step (.iApp1 (iRefl p)) (Bidegree.shift 0 bd + Bidegree.onePos)
      (.tick 1 p) (Bidegree.shift 1 (Bidegree.shift 0 bd + Bidegree.onePos)) ∧
    HasType μ Γ (.tick 1 p) A
      (Bidegree.shift 1 (Bidegree.shift 0 bd + Bidegree.onePos)) :=
  subject_migration_iBeta1_step (μ := μ) (Γ := Γ) 0 p p bd (Nat.zero_le _)
    (by rwa [Bidegree.shift_zero])

/-- Parallel Gray composite `iLam (Δ1+Δ2) (p1⊗p2) (q1⊗q2)`. -/
def iHComp2 (Δ1 Δ2 : Nat) (p1 q1 p2 q2 : Term) : Term :=
  .iLam (Δ1 + Δ2) (.pair p1 p2) (.pair q1 q2)

theorem iHComp2_typed {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty}
    {p1 q1 p2 q2 : Term} {Δ1 Δ2 : Nat} {bd1 bd2 : Bidegree}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hA : Ty.Closed A) (hB : Ty.Closed B)
    (hp1 : Term.Closed p1) (hq1 : Term.Closed q1)
    (hp2 : Term.Closed p2) (hq2 : Term.Closed q2)
    (hΔ1 : Δ1 ≤ bd1.pos) (hΔ2 : Δ2 ≤ bd2.pos)
    (hp1t : HasType μ Γ₁ p1 A bd1)
    (hq1t : HasType μ Γ₁ q1 A (Bidegree.shift Δ1 bd1))
    (hp2t : HasType μ Γ₂ p2 B bd2)
    (hq2t : HasType μ Γ₂ q2 B (Bidegree.shift Δ2 bd2))
    (hw1 : RedWitness p1 bd1 q1 (Bidegree.shift Δ1 bd1) Δ1)
    (hw2 : RedWitness p2 bd2 q2 (Bidegree.shift Δ2 bd2) Δ2) :
    HasType μ Γ (iHComp2 Δ1 Δ2 p1 q1 p2 q2)
      (.iPath (Δ1 + Δ2) (.tensor A B) (.pair p1 p2) (.pair q1 q2))
      (bd1 + bd2) := by
  have hsum : Δ1 + Δ2 ≤ (bd1 + bd2).pos := by
    cases bd1; cases bd2
    simp only [Bidegree.add_def] at *
    omega
  have hstart := HasType.pair μ Γ₁ Γ₂ Γ A B p1 p2 bd1 bd2 hp1t hp2t hadd
  have hend0 := HasType.pair μ Γ₁ Γ₂ Γ A B q1 q2
      (Bidegree.shift Δ1 bd1) (Bidegree.shift Δ2 bd2) hq1t hq2t hadd
  have hend : HasType μ Γ (.pair q1 q2) (.tensor A B)
      (Bidegree.shift (Δ1 + Δ2) (bd1 + bd2)) := by
    rw [← Bidegree.shift_add_parallel Δ1 Δ2 bd1 bd2 hΔ1 hΔ2]
    exact hend0
  have hw := RedWitness.tensor hw1 hw2 hΔ1 hΔ2
  exact HasType.iLam μ Γ (Δ1 + Δ2) (.tensor A B) (.pair p1 p2) (.pair q1 q2)
    (bd1 + bd2) hsum (Ty.closed_tensor hA hB)
    (Term.closed_pair hp1 hp2) (Term.closed_pair hq1 hq2)
    hstart hend hw

/-- Left whisker: `iHComp2` with a `Δ = 0` reflexive arm on the left. -/
def iWhiskerL (Δ : Nat) (p q0 q1 : Term) : Term :=
  iHComp2 0 Δ p p q0 q1

theorem iWhiskerL_eq (Δ : Nat) (p q0 q1 : Term) :
    iWhiskerL Δ p q0 q1 = .iLam Δ (.pair p q0) (.pair p q1) := by
  simp [iWhiskerL, iHComp2, Nat.zero_add]

/-- Right whisker: `Δ + 0` is the right arm at budget 0. -/
def iWhiskerR (Δ : Nat) (p0 p1 q : Term) : Term :=
  iHComp2 Δ 0 p0 p1 q q

theorem iWhiskerR_eq (Δ : Nat) (p0 p1 q : Term) :
    iWhiskerR Δ p0 p1 q = .iLam Δ (.pair p0 q) (.pair p1 q) := by
  simp [iWhiskerR, iHComp2]

theorem iWhiskerL_typed {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q0 q1 : Term}
    {Δ : Nat} {bd1 bd2 : Bidegree}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hA : Ty.Closed A) (hB : Ty.Closed B)
    (hp : Term.Closed p) (hq0 : Term.Closed q0) (hq1 : Term.Closed q1)
    (hΔ : Δ ≤ bd2.pos)
    (hpt : HasType μ Γ₁ p A bd1)
    (hq0t : HasType μ Γ₂ q0 B bd2)
    (hq1t : HasType μ Γ₂ q1 B (Bidegree.shift Δ bd2))
    (hw : RedWitness q0 bd2 q1 (Bidegree.shift Δ bd2) Δ) :
    HasType μ Γ (iWhiskerL Δ p q0 q1)
      (.iPath (0 + Δ) (.tensor A B) (.pair p q0) (.pair p q1)) (bd1 + bd2) := by
  have hpt1 : HasType μ Γ₁ p A (Bidegree.shift 0 bd1) := by
    rw [Bidegree.shift_zero]; exact hpt
  exact iHComp2_typed hadd hA hB hp hp hq0 hq1 (Nat.zero_le _) hΔ
    hpt hpt1 hq0t hq1t (RedWitness.refl p bd1) hw

theorem iWhiskerR_typed {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p0 p1 q : Term}
    {Δ : Nat} {bd1 bd2 : Bidegree}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hA : Ty.Closed A) (hB : Ty.Closed B)
    (hp0 : Term.Closed p0) (hp1 : Term.Closed p1) (hq : Term.Closed q)
    (hΔ : Δ ≤ bd1.pos)
    (hp0t : HasType μ Γ₁ p0 A bd1)
    (hp1t : HasType μ Γ₁ p1 A (Bidegree.shift Δ bd1))
    (hqt : HasType μ Γ₂ q B bd2)
    (hw : RedWitness p0 bd1 p1 (Bidegree.shift Δ bd1) Δ) :
    HasType μ Γ (iWhiskerR Δ p0 p1 q)
      (.iPath (Δ + 0) (.tensor A B) (.pair p0 q) (.pair p1 q)) (bd1 + bd2) := by
  have hqt1 : HasType μ Γ₂ q B (Bidegree.shift 0 bd2) := by
    rw [Bidegree.shift_zero]; exact hqt
  exact iHComp2_typed hadd hA hB hp0 hp1 hq hq hΔ (Nat.zero_le _)
    hp0t hp1t hqt hqt1 hw (RedWitness.refl q bd2)

/--
`iIdCell 0 p = p`, and `iIdCell (k+1) p = iRefl (iIdCell k p)`.
This is the evident Δ=0 iteration; the paper only says the tower encodes
static identity diagonals via `iIdCell`.
-/
def iIdCell : Nat → Term → Term
  | 0, p => p
  | n + 1, p => iRefl (iIdCell n p)

/-- `iHomTower 0 = A`, then `iPath 0` of the previous tower on `iIdCell`. -/
def iHomTower : Nat → Ty → Term → Ty
  | 0, A, _ => A
  | n + 1, A, p => .iPath 0 (iHomTower n A p) (iIdCell n p) (iIdCell n p)

theorem iIdCell_closed {p : Term} (hp : Term.Closed p) :
    ∀ k, Term.Closed (iIdCell k p)
  | 0 => hp
  | n + 1 => by
      have ih := iIdCell_closed hp n
      simp only [iIdCell, iRefl, Term.Closed, Term.closedAt, Bool.and_eq_true]
      exact ⟨ih, ih⟩

theorem iHomTower_closed {A : Ty} {p : Term} (hA : Ty.Closed A) (hp : Term.Closed p) :
    ∀ k, Ty.Closed (iHomTower k A p)
  | 0 => hA
  | n + 1 => by
      have ih := iHomTower_closed hA hp n
      have hc := iIdCell_closed hp n
      simp only [iHomTower, Ty.Closed, Ty.closedAt, Bool.and_eq_true]
      exact ⟨⟨ih, hc⟩, hc⟩

theorem iIdCell_typed {μ : Mode} {Γ : Ctx} {A : Ty} {p : Term} {bd : Bidegree}
    (hA : Ty.Closed A) (hp : Term.Closed p) (ht : HasType μ Γ p A bd) :
    ∀ k, HasType μ Γ (iIdCell k p) (iHomTower k A p) bd
  | 0 => ht
  | n + 1 => by
      have ih := iIdCell_typed hA hp ht n
      simpa [iIdCell, iHomTower] using
        iRefl_typed (iHomTower_closed hA hp n) (iIdCell_closed hp n) ih

/-! ## Reification `iPath → Hom¹` -/

/--
`reifyIPathToHom`. A normalisation `t0 @ ⟨Δ, d0n⟩ ▹_Δ t1 @ ⟨0, d0n+Δ⟩`
becomes the crystal cell `cell¹_{A,c,t1}(Δ)` at `⟨0,Δ⟩`.

`t0` itself is not an endpoint of the `Hom`: the anchor is the separate
crystal `c @ ⟨0, d0n⟩`. The floor `Δ_min(1) = 1` holds because `1 ≤ Δ`,
and `d0n + 1 ≤ d0n + Δ`.
-/
theorem reifyIPathToHom {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 c : Term}
    {Δ d0n : Nat}
    (hA : Ty.Closed A) (_ht0c : Term.Closed t0) (ht1c : Term.Closed t1)
    (hcc : Term.Closed c) (hz : Ctx.isZero Γ) (hΔ : 1 ≤ Δ)
    (_ht0 : HasType μ Γ t0 A ⟨Δ, d0n⟩)
    (ht1 : HasType μ Γ t1 A ⟨0, d0n + Δ⟩)
    (hc : HasType μ Γ c A ⟨0, d0n⟩)
    (_hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    HasType μ Γ (.cell 1 A c t1 Δ) (.hom 1 A c t1) ⟨0, Δ⟩ := by
  have hmin : deltaMin 1 = 1 := deltaMin_le3 (by decide) (by decide)
  have hfloor : deltaMin 1 ≤ Δ := by simp [hmin, hΔ]
  have hpol : d0n + deltaMin 1 ≤ d0n + Δ := by simp [hmin]; omega
  exact HasType.cell μ Γ 1 A c t1 d0n (d0n + Δ) Δ
    (by decide) hA hcc ht1c hc.toErased ht1.toErased hz hfloor hpol

/-- The same data types the iso-mass `iLam`. -/
theorem reifyIPath_iLam {μ : Mode} {Γ : Ctx} {A : Ty} {t0 t1 : Term} {Δ d0n : Nat}
    (hA : Ty.Closed A) (ht0c : Term.Closed t0) (ht1c : Term.Closed t1)
    (hΔ : 1 ≤ Δ)
    (ht0 : HasType μ Γ t0 A ⟨Δ, d0n⟩)
    (ht1 : HasType μ Γ t1 A ⟨0, d0n + Δ⟩)
    (hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    HasType μ Γ (.iLam Δ t0 t1) (.iPath Δ A t0 t1) ⟨Δ, d0n⟩ := by
  have hle : Δ ≤ (⟨Δ, d0n⟩ : Bidegree).pos := by
    have := hΔ
    simp
  have ht1' : HasType μ Γ t1 A (Bidegree.shift Δ ⟨Δ, d0n⟩) := by
    have e : Bidegree.shift Δ ⟨Δ, d0n⟩ = ⟨0, d0n + Δ⟩ := by
      apply Bidegree.ext
      · simp [Bidegree.shift_def]
      · simp [Bidegree.shift_def]
    rw [e]
    exact ht1
  exact HasType.iLam μ Γ Δ A t0 t1 ⟨Δ, d0n⟩ hle hA ht0c ht1c ht0 ht1' hw

theorem reifyIPath_mass (Δ d0n : Nat) :
    (⟨Δ, d0n⟩ : Bidegree).mass = (⟨0, d0n + Δ⟩ : Bidegree).mass := by
  simp [Bidegree.mass_def]
  omega

/-! ## Unitors as verified 1-cells -/

private theorem CtxAdd.of_isZero {Γ : Ctx} (hz : Ctx.isZero Γ) : CtxAdd Γ Γ Γ := by
  induction Γ with
  | nil => exact CtxAdd.nil
  | cons e Γ ih =>
      obtain ⟨hr, hΓ⟩ := hz
      cases e with
      | mk r A d =>
          have hr' : r = 0 := hr
          subst hr'
          simpa using (CtxAdd.cons (ih hΓ))

private theorem Term.closed_refl {k : Nat} {p : Term} (hp : Term.Closed p) :
    Term.Closed (.refl k p) := by
  simpa [Term.Closed, Term.closedAt] using hp

private theorem Term.closed_comp {k : Nat} {a b : Term}
    (ha : Term.Closed a) (hb : Term.Closed b) : Term.Closed (.comp k a b) := by
  simpa [Term.Closed, Term.closedAt] using And.intro ha hb

private theorem Term.closed_tick {n : Nat} {t : Term} (ht : Term.Closed t) :
    Term.Closed (.tick n t) := by
  simpa [Term.Closed, Term.closedAt] using ht

/--
Left unitor as a Δ=1 `iLam` path.

Proved: `comp k (refl k p) φ ▹₁ tick 1 φ`, the contractum typing, the
`RedWitness 1`, and the `iLam` of that step.
Not proved: any further quotient `tick 1 φ ~ φ`.
-/
theorem leftUnitor_typed {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {dp : Nat} {bd₂ : Bidegree}
    (hk : 1 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Closed A) (hpC : Term.Closed p) (hqC : Term.Closed q)
    (hphiC : Term.Closed phi)
    (hp : HasType Mode.erased Γ p A ⟨0, dp⟩)
    (hphi : HasType μ Γ phi (.hom k A p q) bd₂) :
    let d := (⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos
    let redex := Term.comp k (.refl k p) phi
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    HasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    HasType μ Γ (.iLam 1 redex contractum)
      (.iPath 1 (.hom k A p q) redex contractum) d := by
  intro d redex contractum
  have hrefl := HasType.refl μ Γ k A p dp hk hA hpC hp hz
  have hcomp := HasType.comp μ Γ Γ Γ k A p p q (.refl k p) phi ⟨0, 0⟩ bd₂
    hk hA hpC hpC hqC hrefl hphi (CtxAdd.of_isZero hz)
  have hsm := subject_migration_comp_refl_l hphi
  have hstep : Step redex d contractum (Bidegree.shift 1 d) := hsm.1
  have hcon : HasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) := hsm.2
  have hw := RedWitness.of_step_shift hstep
  have hle : 1 ≤ d.pos := by
    cases bd₂
    simp only [d, Bidegree.add_def, Bidegree.onePos_def]
    omega
  have hty := HasType.iLam μ Γ 1 (.hom k A p q) redex contractum d hle
    (Ty.closed_hom hA hpC hqC)
    (Term.closed_comp (Term.closed_refl hpC) hphiC)
    (Term.closed_tick hphiC) hcomp hcon hw
  exact ⟨hstep, hcon, hw, hty⟩

/-- Right unitor, dual of `leftUnitor_typed`. -/
theorem rightUnitor_typed {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {dq : Nat} {bd₁ : Bidegree}
    (hk : 1 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Closed A) (hpC : Term.Closed p) (hqC : Term.Closed q)
    (hphiC : Term.Closed phi)
    (hq : HasType Mode.erased Γ q A ⟨0, dq⟩)
    (hphi : HasType μ Γ phi (.hom k A p q) bd₁) :
    let d := bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos
    let redex := Term.comp k phi (.refl k q)
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    HasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    HasType μ Γ (.iLam 1 redex contractum)
      (.iPath 1 (.hom k A p q) redex contractum) d := by
  intro d redex contractum
  have hrefl := HasType.refl μ Γ k A q dq hk hA hqC hq hz
  have hcomp := HasType.comp μ Γ Γ Γ k A p q q phi (.refl k q) bd₁ ⟨0, 0⟩
    hk hA hpC hqC hqC hphi hrefl (CtxAdd.of_isZero hz)
  have hsm := subject_migration_comp_refl_r hphi
  have hstep : Step redex d contractum (Bidegree.shift 1 d) := hsm.1
  have hcon : HasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) := hsm.2
  have hw := RedWitness.of_step_shift hstep
  have hle : 1 ≤ d.pos := by
    cases bd₁
    simp only [d, Bidegree.add_def, Bidegree.onePos_def]
    omega
  have hty := HasType.iLam μ Γ 1 (.hom k A p q) redex contractum d hle
    (Ty.closed_hom hA hpC hqC)
    (Term.closed_comp hphiC (Term.closed_refl hqC))
    (Term.closed_tick hphiC) hcomp hcon hw
  exact ⟨hstep, hcon, hw, hty⟩

/-! ## Coherence: degree and cube level only

There is no `Step` between `comp (comp a b) c` and `comp a (comp b c)`,
nor between the other bracketings. `assocCell` / `interchangeCell` /
`pentagonCell` / `zamolodchikovCell` are separate constructors, not paths.
The theorems below record the shared bidegree and the phase-cube commutation
(`cube_comm_2d`, `cube_zamolodchikov_3d`, `cube_pentagon_4d`). They do not
produce a `RedWitness` or an `iLam` between those terms.
-/

/--
Both `comp` bracketings bill `bd1+bd2+bd3+⟨2,0⟩`, the same expression as
`assocCell`'s degree. The bracketings are `Hom^k`; `assocCell` is `Hom^{k+1}`.
Not proved: a term-level path between the bracketings.
-/
theorem assocFromCube_degree (bd1 bd2 bd3 : Bidegree) :
    ((bd1 + bd2 + Bidegree.onePos) + bd3 + Bidegree.onePos) =
      bd1 + bd2 + bd3 + ⟨2, 0⟩ ∧
    (bd1 + (bd2 + bd3 + Bidegree.onePos) + Bidegree.onePos) =
      bd1 + bd2 + bd3 + ⟨2, 0⟩ := by
  constructor
  · cases bd1; cases bd2; cases bd3
    apply Bidegree.ext <;> simp only [Bidegree.add_def, Bidegree.onePos_def] <;> omega
  · cases bd1; cases bd2; cases bd3
    apply Bidegree.ext <;> simp only [Bidegree.add_def, Bidegree.onePos_def] <;> omega

/-- The two unit-potential axes commute as phase shifts. Not a term path. -/
theorem assocFromCube_cube (bd : Bidegree) :
    Bidegree.shift 1 (Bidegree.shift 1 bd) =
      Bidegree.shift 1 (Bidegree.shift 1 bd) :=
  cube_comm_2d 1 1 bd

/--
Interchange bills four cells plus `⟨2,0⟩` in either grouping of the two
binary sums. Not proved: a path between `hcomp` bracketings.
-/
theorem interchangeFromCube_degree (a1 a2 b1 b2 : Bidegree) :
    ((a1 + a2) + (b1 + b2) + ⟨2, 0⟩) =
      a1 + a2 + b1 + b2 + ⟨2, 0⟩ ∧
    ((a1 + b1) + (a2 + b2) + ⟨2, 0⟩) =
      (a1 + a2 + b1 + b2 + ⟨2, 0⟩) := by
  constructor
  · cases a1; cases a2; cases b1; cases b2
    apply Bidegree.ext <;> simp only [Bidegree.add_def] <;> omega
  · cases a1; cases a2; cases b1; cases b2
    apply Bidegree.ext <;> simp only [Bidegree.add_def] <;> omega

theorem interchangeFromCube_cube (Δ1 Δ2 : Nat) (bd : Bidegree) :
    Bidegree.shift Δ2 (Bidegree.shift Δ1 bd) =
      Bidegree.shift Δ1 (Bidegree.shift Δ2 bd) :=
  cube_comm_2d Δ1 Δ2 bd

/-- Pentagon degree: four cells plus `⟨3,0⟩`, independent of parenthesisation. -/
theorem pentagonFromCube_degree (bd1 bd2 bd3 bd4 : Bidegree) :
    (((bd1 + bd2 + Bidegree.onePos) + bd3 + Bidegree.onePos) + bd4 + Bidegree.onePos) =
      bd1 + bd2 + bd3 + bd4 + ⟨3, 0⟩ := by
  cases bd1; cases bd2; cases bd3; cases bd4
  apply Bidegree.ext <;> simp only [Bidegree.add_def, Bidegree.onePos_def] <;> omega

/-- All 4-axis phase orders meet `shift (Δ1+Δ2+Δ3+Δ4)`. Not a term path. -/
theorem pentagonFromCube_cube (Δ1 Δ2 Δ3 Δ4 : Nat) (bd : Bidegree) :
    applyPath [Δ1, Δ2, Δ3, Δ4] bd = Bidegree.shift (Δ1 + Δ2 + Δ3 + Δ4) bd ∧
    applyPath [Δ4, Δ3, Δ2, Δ1] bd = Bidegree.shift (Δ1 + Δ2 + Δ3 + Δ4) bd ∧
    applyPath [Δ2, Δ1, Δ4, Δ3] bd = Bidegree.shift (Δ1 + Δ2 + Δ3 + Δ4) bd :=
  cube_pentagon_4d Δ1 Δ2 Δ3 Δ4 bd

/-- Two parallel 3-cells sum; `zamolodchikovCell` uses that degree and no extra `⟨1,0⟩`. -/
theorem zamolodchikovFromCube_degree (bd1 bd2 : Bidegree) :
    bd1 + bd2 = bd2 + bd1 :=
  Bidegree.add_comm bd1 bd2

/-- The three phase axes of a Zamolodchikov cube agree. Not a term path. -/
theorem zamolodchikovFromCube_cube (Δ1 Δ2 Δ3 : Nat) (bd : Bidegree) :
    applyPath [Δ1, Δ2, Δ3] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    applyPath [Δ2, Δ3, Δ1] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    applyPath [Δ3, Δ1, Δ2] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    applyPath [Δ1, Δ3, Δ2] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    applyPath [Δ2, Δ1, Δ3] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    applyPath [Δ3, Δ2, Δ1] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd :=
  cube_zamolodchikov_3d Δ1 Δ2 Δ3 bd

/-! ## Concrete closed cells (constructors, not paths) -/

namespace Examples

def A : Ty := .base 1
def c : Term := .const 1
def t1 : Term := .tick 1 c
def t2 : Term := .tick 1 t1

theorem hA : Ty.Closed A := rfl
theorem c_ty : HasType.runtime [] c A ⟨0, 1⟩ := HasType.const Mode.runtime 1 1
theorem t1_ty : HasType.runtime [] t1 A ⟨0, 2⟩ :=
  HasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty
theorem t2_ty : HasType.runtime [] t2 A ⟨0, 3⟩ :=
  HasType.tick Mode.runtime [] t1 A ⟨0, 2⟩ 1 t1_ty

/-- Equi-degree 4-cell: `Δ_min(4) = 0`. -/
def cell4 : Term := .cell 4 A c c 0

theorem cell4_typed :
    HasType.runtime [] cell4 (.hom 4 A c c) ⟨0, 0⟩ :=
  HasType.cell Mode.runtime [] 4 A c c 1 1 0 (by decide) hA (by decide) (by decide)
    c_ty.toErased c_ty.toErased trivial
    (by rw [deltaMin_ge4 (by decide)]; decide)
    (by decide)

theorem assocCell_ex_typed :
    HasType.runtime [] (.assocCell 4 cell4 cell4 cell4) (.hom 5 A c c) ⟨2, 0⟩ := by
  have h := HasType.assocCell Mode.runtime [] [] [] [] [] 4 A c c c c
      cell4 cell4 cell4 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
      hA (by decide) (by decide) (by decide) (by decide)
      cell4_typed cell4_typed cell4_typed CtxAdd.nil CtxAdd.nil
  simpa [Bidegree.add_def] using h

def cell2a : Term := .cell 2 A c t1 1
def cell2b : Term := .cell 2 A t1 t2 1

theorem cell2a_typed :
    HasType.runtime [] cell2a (.hom 2 A c t1) ⟨0, 1⟩ :=
  HasType.cell Mode.runtime [] 2 A c t1 1 2 1 (by decide) hA (by decide) (by decide)
    c_ty.toErased t1_ty.toErased trivial
    (by rw [deltaMin_le3 (by decide) (by decide)]; decide)
    (by decide)

theorem cell2b_typed :
    HasType.runtime [] cell2b (.hom 2 A t1 t2) ⟨0, 1⟩ :=
  HasType.cell Mode.runtime [] 2 A t1 t2 2 3 1 (by decide) hA (by decide) (by decide)
    t1_ty.toErased t2_ty.toErased trivial
    (by rw [deltaMin_le3 (by decide) (by decide)]; decide)
    (by decide)

theorem interchangeCell_ex_typed :
    HasType.runtime [] (.interchangeCell cell2a cell2b cell2a cell2b)
      (.hom 3 (.tensor A A) (.pair c c) (.pair t2 t2))
      (⟨0, 1⟩ + ⟨0, 1⟩ + ⟨0, 1⟩ + ⟨0, 1⟩ + ⟨2, 0⟩) :=
  HasType.interchangeCell Mode.runtime [] [] [] [] [] [] [] A A
    c t1 t2 c t1 t2 cell2a cell2b cell2a cell2b
    ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩
    hA hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    cell2a_typed cell2b_typed cell2a_typed cell2b_typed
    CtxAdd.nil CtxAdd.nil CtxAdd.nil

theorem pentagonCell_ex_typed :
    HasType.runtime [] (.pentagonCell 4 cell4 cell4 cell4 cell4) (.hom 6 A c c) ⟨3, 0⟩ := by
  have h := HasType.pentagonCell Mode.runtime [] [] [] [] [] [] [] 4 A
      c c c c c cell4 cell4 cell4 cell4 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
      hA (by decide) (by decide) (by decide) (by decide) (by decide)
      cell4_typed cell4_typed cell4_typed cell4_typed
      CtxAdd.nil CtxAdd.nil CtxAdd.nil
  simpa [Bidegree.add_def] using h

def cell3 : Term := .cell 3 A c t1 1

theorem cell3_typed :
    HasType.runtime [] cell3 (.hom 3 A c t1) ⟨0, 1⟩ :=
  HasType.cell Mode.runtime [] 3 A c t1 1 2 1 (by decide) hA (by decide) (by decide)
    c_ty.toErased t1_ty.toErased trivial
    (by rw [deltaMin_le3 (by decide) (by decide)]; decide)
    (by decide)

theorem zamolodchikovCell_ex_typed :
    HasType.runtime [] (.zamolodchikovCell cell3 cell3) (.hom 4 A c t1)
      (⟨0, 1⟩ + ⟨0, 1⟩) :=
  HasType.zamolodchikovCell Mode.runtime [] [] [] A c t1 cell3 cell3 ⟨0, 1⟩ ⟨0, 1⟩
    hA (by decide) (by decide) cell3_typed cell3_typed CtxAdd.nil

end Examples

-- non-dependent motive fragment
/-!
## Non-dependent motive fragment

`Term.transport` and `Term.dirJ` are the closed-motive forms of the paper's
Transport and Dir-J. This development has only `Ty.Closed` types: no type
variables and no dependent motives.

What is not covered, compared with the paper:
- Transport's motive is a family `B(x)`, and the conclusion type is the
  substituted family `B[q/x]`. Here `B` is closed, the conclusion type is `B`
  itself, and there is no substitution into the motive.
- Dir-J's motive is `P(y, z)`, and the conclusion type is `P[q/y, φ/z]`.
  Here `P` is a closed type annotation. Shift and substitution leave a closed
  `P` inert (the same treatment as `cell`'s carrier and `lam`'s domain), and
  the conclusion type is that same `P`.
- The dependent motive substitution `P[q/y, φ/z]` is not represented.
-/

end DerivedCells
end QCDTT
