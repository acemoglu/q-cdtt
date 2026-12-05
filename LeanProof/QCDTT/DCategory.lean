/-
  Dependent 0-anchored syntactic model.

  `DDirCell` packages a typed `Hom` cell over `DHasType`. Unlike `Category.DirCell`, it
  does not demand closed carriers or closed endpoints: the carrier and endpoints may
  be open in the cell's own context. `CellEq` and the degree/cube bundles are reused
  from `Category`, since they do not mention a typing judgment. This is still not a
  tricategory.
-/
import LeanProof.QCDTT.DDerived
import LeanProof.QCDTT.Category

namespace QCDTT
namespace Category

open DerivedCells

/-- Every zero-context `Hom^k` cell with `k ≥ 4` has an inverse at the same bidegree. -/
theorem groupoid_strongly_connected_ge4_dep
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hphi : DHasType μ Γ phi (.hom k A p q) d) :
    DHasType μ Γ (.inv k phi) (.hom k A q p) d ∧
    DHasType μ Γ (.inv k (.inv k phi)) (.hom k A p q) d ∧
    deltaMin k = 0 := by
  have hinv := DHasType.inv μ Γ k A p q phi d hk hz hphi
  exact ⟨hinv, DHasType.inv μ Γ k A q p (.inv k phi) d hk hz hinv, deltaMin_ge4 hk⟩

theorem CellEq.tick_coalesce_typed_dep
    {μ : Mode} {Γ : Ctx} {A : Ty} {t : Term} {d : Bidegree} {m1 m2 : Nat}
    (ht : DHasType μ Γ t A d) :
    DHasType μ Γ (.tick m1 (.tick m2 t)) A ⟨d.pos, d.neg + m2 + m1⟩ ∧
    DHasType μ Γ (.tick (m1 + m2) t) A ⟨d.pos, d.neg + (m1 + m2)⟩ ∧
    (⟨d.pos, d.neg + m2 + m1⟩ : Bidegree) = ⟨d.pos, d.neg + (m1 + m2)⟩ ∧
    CellEq (.tick m1 (.tick m2 t)) (.tick (m1 + m2) t) := by
  refine ⟨DHasType.tick μ Γ (.tick m2 t) A ⟨d.pos, d.neg + m2⟩ m1
      (DHasType.tick μ Γ t A d m2 ht),
    DHasType.tick μ Γ t A d (m1 + m2) ht, ?_, tick_coalesce m1 m2 t⟩
  apply Bidegree.ext
  · rfl
  · change d.neg + m2 + m1 = d.neg + (m1 + m2)
    omega

/-- A typed point. The carrier is only required to be scoped. -/
structure DPoint (μ : Mode) where
  Γ : Ctx
  A : Ty
  t : Term
  d : Bidegree
  ht : DHasType μ Γ t A d

/-- A typed `Hom` cell. Carrier and endpoints may be open. -/
structure DDirCell (μ : Mode) where
  Γ : Ctx
  k : Nat
  A : Ty
  p : Term
  q : Term
  phi : Term
  d : Bidegree
  hk : 1 ≤ k
  ht : DHasType μ Γ phi (.hom k A p q) d

def DDirCell.mkRefl {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p : Term} {dp : Nat}
    (hk : 1 ≤ k) (hz : Ctx.isZero Γ) (hA : Ty.Scoped Γ.length A)
    (ht : DHasType Mode.erased Γ p A ⟨0, dp⟩) : DDirCell μ where
  Γ := Γ
  k := k
  A := A
  p := p
  q := p
  phi := .refl k p
  d := ⟨0, 0⟩
  hk := hk
  ht := DHasType.refl μ Γ k A p dp hk hA ht hz

def DDirCell.comp {μ : Mode} {Γ : Ctx} (c1 c2 : DDirCell μ)
    (hk : c1.k = c2.k) (hA : c1.A = c2.A) (hmid : c1.q = c2.p)
    (hadd : CtxAdd c1.Γ c2.Γ Γ) : DDirCell μ where
  Γ := Γ
  k := c1.k
  A := c1.A
  p := c1.p
  q := c2.q
  phi := .comp c1.k c1.phi c2.phi
  d := c1.d + c2.d + Bidegree.onePos
  hk := c1.hk
  ht := by
    have h2 := c2.ht
    simp only [← hk, ← hA, ← hmid] at h2
    exact DHasType.comp μ c1.Γ c2.Γ Γ c1.k c1.A c1.p c1.q c2.q
      c1.phi c2.phi c1.d c2.d c1.hk c1.ht h2 hadd

def DDirCell.inv {μ : Mode} (c : DDirCell μ) (hk4 : 4 ≤ c.k) (hz : Ctx.isZero c.Γ) :
    DDirCell μ where
  Γ := c.Γ
  k := c.k
  A := c.A
  p := c.q
  q := c.p
  phi := .inv c.k c.phi
  d := c.d
  hk := c.hk
  ht := DHasType.inv μ c.Γ c.k c.A c.p c.q c.phi c.d hk4 hz c.ht

theorem DDirCell.leftUnitor_cellEq {μ : Mode} (c : DDirCell μ) :
    CellEq (.comp c.k (.refl c.k c.p) c.phi) (.tick 1 c.phi) :=
  CellEq.leftUnitor c.k c.p c.phi c.d

theorem DDirCell.rightUnitor_cellEq {μ : Mode} (c : DDirCell μ) :
    CellEq (.comp c.k c.phi (.refl c.k c.q)) (.tick 1 c.phi) :=
  CellEq.rightUnitor c.k c.phi c.q c.d

/--
Dependent syntactic model. Compared with the closed fragment `ClosedSyntacticModel`, `groupoid_inv` carries
no closedness premises: the carrier and the endpoints of the cell are arbitrary.
-/
structure QCDTT_SyntacticModel : Prop where
  coherence : DirectedInf3Cat
  synthetic : SyntheticCubicalTricat
  left_unitor : ∀ (k : Nat) (p phi : Term) (_bd₂ : Bidegree),
    CellEq (.comp k (.refl k p) phi) (.tick 1 phi)
  right_unitor : ∀ (k : Nat) (phi q : Term) (_bd₁ : Bidegree),
    CellEq (.comp k phi (.refl k q)) (.tick 1 phi)
  groupoid_inv : ∀ {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree},
    4 ≤ k → Ctx.isZero Γ →
    DHasType μ Γ phi (.hom k A p q) d →
    DHasType μ Γ (.inv k phi) (.hom k A q p) d

theorem qcdtt_SyntacticModel : QCDTT_SyntacticModel where
  coherence := directedInf3Cat
  synthetic := syntheticCubicalTricat
  left_unitor := CellEq.leftUnitor
  right_unitor := CellEq.rightUnitor
  groupoid_inv := fun hk hz hphi =>
    (groupoid_strongly_connected_ge4_dep hk hz hphi).1

end Category
end QCDTT
