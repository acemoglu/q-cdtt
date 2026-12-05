/-
  `def:aux-gps-model` / `thm:gps` over the dependent judgment `DHasType`.

  Carrier data (D1)–(D6): objects are `DIsType` types, points are `Category.DPoint`,
  `k`-cells carry a well-formed `Hom` type (`Hom-Type`), identities and composites
  are built by `Refl-k` / `Comp-k` and stay well-formed, cell equality is `CellEq`.
  Clauses (5a)/(5b) of `def:aux-celleq-exact` are stated with `DHasType` premises.
-/
import LeanProof.QCDTT.DTypeForm
import LeanProof.QCDTT.DCategory

namespace QCDTT
namespace GpsModel

open Category DerivedCells

/-! ## (D6) `CellEq` closures over `DHasType` -/

/-- A reduction trajectory witness already yields `∼`. -/
theorem CellEq.of_redWitness {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
    (hw : RedWitness t0 d0 t1 d1 Δ) : CellEq t0 t1 := by
  induction hw with
  | refl t _ => exact CellEq.refl t
  | of_step h _ => exact CellEq.of_step h
  | trans _ _ _ ih1 ih2 => exact CellEq.trans ih1 ih2
  | tensor _ _ _ _ ih1 ih2 => exact CellEq.congPair ih1 ih2

/-- Clause (5a): a witnessed `iPath_Δ` trajectory between typed endpoints. -/
theorem CellEq.of_dIPath {μ : Mode} {Γ : Ctx} {A : Ty} {ℓ : Nat} {t0 t1 : Term}
    {bd : Bidegree} {Δ : Nat}
    (_hA : DIsType [] A ℓ)
    (_h0 : DHasType μ Γ t0 A bd) (_h1 : DHasType μ Γ t1 A (Bidegree.shift Δ bd))
    (_hΔ : Δ ≤ bd.pos)
    (hw : RedWitness t0 bd t1 (Bidegree.shift Δ bd) Δ) : CellEq t0 t1 :=
  CellEq.of_redWitness hw

/-- Clause (5b): a witnessed trajectory between the endpoints of a typed `Hom` cell. -/
theorem CellEq.of_dHom {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {bd d : Bidegree} {Δ : Nat}
    (hw : RedWitness p bd q (Bidegree.shift Δ bd) Δ)
    (_hcell : DHasType μ Γ phi (.hom k A p q) d) : CellEq p q :=
  CellEq.of_redWitness hw

/-! ## (D1)–(D5) carrier data -/

/-- (D1) Objects: well-formed types, scoped in their context. -/
structure GObj where
  Γ : Ctx
  A : Ty
  ℓ : Nat
  h : DIsType Γ A ℓ

theorem GObj.scoped (o : GObj) : Ty.Scoped o.Γ.length o.A := o.h.ty_scoped

/-- (D2) Points. -/
abbrev GPoint (μ : Mode) := DPoint μ

/-- (D3) `k`-cells: a typed `Hom` cell whose `Hom` type is well-formed. -/
structure GCell (μ : Mode) where
  Γ : Ctx
  k : Nat
  A : Ty
  p : Term
  q : Term
  phi : Term
  d : Bidegree
  ℓ : Nat
  hk : 1 ≤ k
  hH : DIsType Γ (.hom k A p q) ℓ
  ht : DHasType μ Γ phi (.hom k A p q) d

/-- (D3) The endpoints of a cell are crystal points of `0Γ` (Rule `Hom-Type`). -/
theorem GCell.endpoints {μ : Mode} (c : GCell μ) :
    DIsType c.Γ c.A c.ℓ ∧
    (∃ dp, DHasType Mode.erased (Ctx.zeroCtx c.Γ) c.p c.A ⟨0, dp⟩) ∧
    (∃ dq, DHasType Mode.erased (Ctx.zeroCtx c.Γ) c.q c.A ⟨0, dq⟩) :=
  (DIsType.hom_inv c.hH).2

/-- (D4) `Refl-k` in a zeroed context gives a well-formed identity cell at `𝟎`. -/
theorem refl_cell {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p : Term} {ℓ dp : Nat}
    (hk : 1 ≤ k) (hA : DIsType (Ctx.zeroCtx Γ) A ℓ)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩) :
    DIsType (Ctx.zeroCtx Γ) (.hom k A p p) ℓ ∧
    DHasType μ (Ctx.zeroCtx Γ) (.refl k p) (.hom k A p p) ⟨0, 0⟩ := by
  have hp' : DHasType Mode.erased (Ctx.zeroCtx (Ctx.zeroCtx Γ)) p A ⟨0, dp⟩ := by
    rw [TypeForm.zeroCtx_zeroCtx]; exact hp
  exact ⟨DIsType.hom _ k A p p ℓ dp dp hk hA hp' hp',
    DHasType.refl μ _ k A p dp hk hA.ty_scoped hp (Ctx.zeroCtx_isZero Γ)⟩

def GCell.mkRefl {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p : Term} {ℓ dp : Nat}
    (hk : 1 ≤ k) (hA : DIsType (Ctx.zeroCtx Γ) A ℓ)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩) : GCell μ where
  Γ := Ctx.zeroCtx Γ
  k := k
  A := A
  p := p
  q := p
  phi := .refl k p
  d := ⟨0, 0⟩
  ℓ := ℓ
  hk := hk
  hH := (refl_cell (μ := μ) hk hA hp).1
  ht := (refl_cell (μ := μ) hk hA hp).2

/-- (D5) `Comp-k` on shared `k, A` and middle endpoint gives a well-formed composite. -/
theorem comp_cell {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w φ₁ φ₂ : Term}
    {d₁ d₂ : Bidegree} {ℓ₁ ℓ₂ : Nat}
    (h1H : DIsType Γ₁ (.hom k A p q) ℓ₁) (h1 : DHasType μ Γ₁ φ₁ (.hom k A p q) d₁)
    (h2H : DIsType Γ₂ (.hom k A q w) ℓ₂) (h2 : DHasType μ Γ₂ φ₂ (.hom k A q w) d₂)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DIsType Γ (.hom k A p w) ℓ₁ ∧
    DHasType μ Γ (.comp k φ₁ φ₂) (.hom k A p w) (d₁ + d₂ + Bidegree.onePos) := by
  obtain ⟨hk, hA, ⟨dp, hp⟩, _⟩ := DIsType.hom_inv h1H
  obtain ⟨_, _, _, ⟨dw, hw⟩⟩ := DIsType.hom_inv h2H
  have hz1 : Ctx.zeroCtx Γ₁ = Ctx.zeroCtx Γ := TypeForm.zeroify_ctxAdd_left hadd
  have hz2 : Ctx.zeroCtx Γ₂ = Ctx.zeroCtx Γ := SMRedex.zeroify_ctxAdd hadd
  rw [hz1] at hp
  rw [hz2] at hw
  exact ⟨DIsType.hom Γ k A p w ℓ₁ dp dw hk (hA.congr_zero Γ hz1.symm) hp hw,
    DHasType.comp μ Γ₁ Γ₂ Γ k A p q w φ₁ φ₂ d₁ d₂ hk h1 h2 hadd⟩

def GCell.comp {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w φ₁ φ₂ : Term}
    {d₁ d₂ : Bidegree} {ℓ₁ ℓ₂ : Nat}
    (h1H : DIsType Γ₁ (.hom k A p q) ℓ₁) (h1 : DHasType μ Γ₁ φ₁ (.hom k A p q) d₁)
    (h2H : DIsType Γ₂ (.hom k A q w) ℓ₂) (h2 : DHasType μ Γ₂ φ₂ (.hom k A q w) d₂)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) : GCell μ where
  Γ := Γ
  k := k
  A := A
  p := p
  q := w
  phi := .comp k φ₁ φ₂
  d := d₁ + d₂ + Bidegree.onePos
  ℓ := ℓ₁
  hk := (DIsType.hom_inv h1H).1
  hH := (comp_cell h1H h1 h2H h2 hadd).1
  ht := (comp_cell h1H h1 h2H h2 hadd).2

/-! ## `thm:gps` bundle -/

/-- `def:aux-gps-model` over `DHasType`: carrier data (D1)–(D6) (objects, points, cells,
identities, composites), the typed unitors (C1)–(C2), groupoid inversion for `k ≥ 4`,
the degree/cube/synthetic axioms via `base`, and the cell-equivalence closures.
NOT bundled here: the companion laws (M1) and (M2) (see `proofs/PAPER_LEAN_MAP.md`, row
`thm:gps`). Their Lean counterparts live in separate files and are not part of this structure. -/
structure GPSModel : Prop where
  obj_scoped : ∀ o : GObj, Ty.Scoped o.Γ.length o.A
  cell_endpoints : ∀ {μ : Mode} (c : GCell μ),
    (∃ dp, DHasType Mode.erased (Ctx.zeroCtx c.Γ) c.p c.A ⟨0, dp⟩) ∧
    (∃ dq, DHasType Mode.erased (Ctx.zeroCtx c.Γ) c.q c.A ⟨0, dq⟩)
  refl_wf : ∀ {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p : Term} {ℓ dp : Nat},
    1 ≤ k → DIsType (Ctx.zeroCtx Γ) A ℓ →
    DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
    DIsType (Ctx.zeroCtx Γ) (.hom k A p p) ℓ ∧
    DHasType μ (Ctx.zeroCtx Γ) (.refl k p) (.hom k A p p) ⟨0, 0⟩
  comp_wf : ∀ {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q w φ₁ φ₂ : Term}
    {d₁ d₂ : Bidegree} {ℓ₁ ℓ₂ : Nat},
    DIsType Γ₁ (.hom k A p q) ℓ₁ → DHasType μ Γ₁ φ₁ (.hom k A p q) d₁ →
    DIsType Γ₂ (.hom k A q w) ℓ₂ → DHasType μ Γ₂ φ₂ (.hom k A q w) d₂ →
    CtxAdd Γ₁ Γ₂ Γ →
    DIsType Γ (.hom k A p w) ℓ₁ ∧
    DHasType μ Γ (.comp k φ₁ φ₂) (.hom k A p w) (d₁ + d₂ + Bidegree.onePos)
  cellEq_equiv : Equivalence CellEq
  cellEq_ipath : ∀ {μ : Mode} {Γ : Ctx} {A : Ty} {ℓ : Nat} {t0 t1 : Term}
    {bd : Bidegree} {Δ : Nat},
    DIsType [] A ℓ → DHasType μ Γ t0 A bd → DHasType μ Γ t1 A (Bidegree.shift Δ bd) →
    Δ ≤ bd.pos → RedWitness t0 bd t1 (Bidegree.shift Δ bd) Δ → CellEq t0 t1
  cellEq_hom : ∀ {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {bd d : Bidegree} {Δ : Nat},
    RedWitness p bd q (Bidegree.shift Δ bd) Δ →
    DHasType μ Γ phi (.hom k A p q) d → CellEq p q
  base : QCDTT_SyntacticModel
  left_unitor_typed : ∀ {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {bd₂ : Bidegree} {ℓ : Nat},
    Ctx.isZero Γ → DIsType Γ (.hom k A p q) ℓ →
    DHasType μ Γ phi (.hom k A p q) bd₂ →
    let d := (⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos
    let redex := Term.comp k (Term.refl k p) phi
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    DHasType μ Γ (.iLam 1 redex contractum) (.iPath 1 (.hom k A p q) redex contractum) d
  right_unitor_typed : ∀ {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {bd₁ : Bidegree} {ℓ : Nat},
    Ctx.isZero Γ → DIsType Γ (.hom k A p q) ℓ →
    DHasType μ Γ phi (.hom k A p q) bd₁ →
    let d := bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos
    let redex := Term.comp k phi (Term.refl k q)
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    DHasType μ Γ (.iLam 1 redex contractum) (.iPath 1 (.hom k A p q) redex contractum) d
  irreversible_le3 : ∀ {k dp dq : Nat}, 1 ≤ k → k ≤ 3 → dp + deltaMin k ≤ dq → dp < dq
  const_isolated : ∀ {a : Nat} {t : Term}, CellEq (.const a) t → t = .const a
  constants_distinct : ∀ {a b : Nat}, a ≠ b → ¬ CellEq (.const a) (.const b)

theorem gpsModel : GPSModel where
  obj_scoped := GObj.scoped
  cell_endpoints := fun c => (GCell.endpoints c).2
  refl_wf := refl_cell
  comp_wf := comp_cell
  cellEq_equiv := CellEq.equivalence
  cellEq_ipath := CellEq.of_dIPath
  cellEq_hom := CellEq.of_dHom
  base := qcdtt_SyntacticModel
  left_unitor_typed := leftUnitor_of_homType
  right_unitor_typed := rightUnitor_of_homType
  irreversible_le3 := directed_irreversibility_le3
  const_isolated := CellEq.const_isolated
  constants_distinct := CellEq.constants_distinct

end GpsModel
end QCDTT
