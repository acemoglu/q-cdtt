/-
  Q-CDTT — 0-anchored GPS telemetry (slice B4).

  This is not a globular tricategory. Objects are closed types, hom-cells are
  indexed by crystal endpoints, and equality is `CellEq`. Coherence that was
  proved only at degree/cube level stays at that level: there is no `CellEq`
  between `comp` bracketings, and there is no `tick Δ t ~ t` rule for `Δ ≥ 1`.
-/
import LeanProof.QCDTT.DerivedCells

namespace QCDTT
namespace Category

open DerivedCells

/-! ## Group 2: polarity floor, irreversibility, groupoid collapse -/

/-- Paper `Δ_min`: `1` on `1 ≤ k ≤ 3`, `0` on `k ≥ 4`. -/
theorem polarity_floor (k : Nat) :
    (1 ≤ k → k ≤ 3 → deltaMin k = 1) ∧ (4 ≤ k → deltaMin k = 0) :=
  ⟨fun hk1 hk3 => deltaMin_le3 hk1 hk3, fun hk => deltaMin_ge4 hk⟩

/-- Cell-Gen consequence: a generator in the directed regime raises `d⁻`. -/
theorem directed_irreversibility_le3 {k dp dq : Nat}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hpol : dp + deltaMin k ≤ dq) :
    dp < dq := by
  rw [deltaMin_le3 hk1 hk3] at hpol
  omega

/-- No `cell k` generator is typeable at equal endpoint degrees when `k ≤ 3`. -/
theorem no_equidegree_cell_le3 {k dp dq : Nat}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hpol : dp + deltaMin k ≤ dq) (heq : dq = dp) :
    False := by
  have hlt := directed_irreversibility_le3 hk1 hk3 hpol
  omega

/--
A backward cell generator `Hom^k(q,p)` would need `dq + Δ_min(k) ≤ dp`.
Together with the forward floor this is impossible for `1 ≤ k ≤ 3`.
This is a constraint on the `HasType.cell` premises, not an inversion of an
arbitrary `HasType` derivation.
-/
theorem no_backward_cell_generator {k dp dq : Nat}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hfwd : dp + deltaMin k ≤ dq) (hback : dq + deltaMin k ≤ dp) : False := by
  rw [deltaMin_le3 hk1 hk3] at hfwd hback
  omega

/--
The same floor is the budget in `no_backward_kan_fill`: once a degree has room
for `Δ_min(k) = 1`, no positive phase path returns to the start.
Cell generators themselves live at `d⁺ = 0`, so this applies to an ambient
degree that can pay the floor, not to the generator's own `⟨0, d⁻⟩`.
-/
theorem no_backward_from_cell_floor {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (d : Bidegree) (hroom : deltaMin k ≤ d.pos) (Ψ : DirectedCubical.PhaseCtx)
    (hΨ : 1 ≤ DirectedCubical.PhaseCtx.totalShift Ψ) :
    DirectedCubical.applyPath Ψ (Bidegree.shift (deltaMin k) d) ≠ d := by
  have hmin : deltaMin k = 1 := deltaMin_le3 hk1 hk3
  rw [hmin] at hroom ⊢
  exact DirectedCubical.no_backward_kan_fill 1 (by decide) d hroom Ψ hΨ

/-- For `k ≥ 4`, `Δ_min = 0`, so equal endpoint degrees satisfy the floor. -/
theorem equidegree_endpoints_ge4 {k dp : Nat} (hk : 4 ≤ k) :
    dp + deltaMin k ≤ dp := by
  rw [deltaMin_ge4 hk]
  omega

/--
Every zero-context `Hom^k` cell with `k ≥ 4` has an inverse at the same
bidegree, and inverting twice returns the original type and degree.
-/
theorem groupoid_strongly_connected_ge4
    {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree}
    (hk : 4 ≤ k) (hz : Ctx.isZero Γ)
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q)
    (hphi : HasType μ Γ phi (.hom k A p q) d) :
    HasType μ Γ (.inv k phi) (.hom k A q p) d ∧
    HasType μ Γ (.inv k (.inv k phi)) (.hom k A p q) d ∧
    deltaMin k = 0 := by
  have hinv := HasType.inv μ Γ k A p q phi d hk hz hA hp hq hphi
  refine ⟨hinv, ?_, deltaMin_ge4 hk⟩
  exact HasType.inv μ Γ k A q p (.inv k phi) d hk hz hA hq hp hinv

/-- Constants do not step. Re-proved here so `Category` does not import `Examples`. -/
theorem const_no_step (a : Nat) (d : Bidegree) (t' : Term) (d' : Bidegree) :
    ¬ Step (.const a) d t' d' := by
  intro h
  cases h

theorem const_no_step_target (t : Term) (d : Bidegree) (a : Nat) (d' : Bidegree) :
    ¬ Step t d (.const a) d' := by
  intro h
  cases h

theorem Steps.from_const {t u : Term} {a : Nat} (h : Steps t u) (ht : t = .const a) :
    u = .const a := by
  induction h with
  | refl _ => exact ht
  | head hs _ _ =>
      subst ht
      exact absurd hs (const_no_step _ _ _ _)

theorem Steps.to_const {t u : Term} {a : Nat} (h : Steps t u) (hu : u = .const a) :
    t = .const a := by
  induction h with
  | refl _ => exact hu
  | head hs _ ih => exact absurd (ih hu ▸ hs) (const_no_step_target _ _ _ _)

theorem RedWitness.const_source {a : Nat} {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
    (h : RedWitness t0 d0 t1 d1 Δ) (ht0 : t0 = .const a) :
    t1 = .const a ∧ Δ = 0 ∧ d1 = d0 := by
  induction h with
  | refl _ _ =>
      subst ht0
      exact ⟨rfl, rfl, rfl⟩
  | of_step hs _ =>
      subst ht0
      exact absurd hs (const_no_step _ _ _ _)
  | trans _h1 _h2 _hb ih1 ih2 =>
      obtain ⟨ht1, rfl, hd1⟩ := ih1 ht0
      obtain ⟨ht2, rfl, _hd2⟩ := ih2 ht1
      exact ⟨ht2, rfl, hd1⟩
  | tensor _ _ _ _ _ _ =>
      cases ht0

theorem RedWitness.const_target {a : Nat} {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
    (h : RedWitness t0 d0 t1 d1 Δ) (ht1 : t1 = .const a) :
    t0 = .const a ∧ Δ = 0 ∧ d1 = d0 := by
  induction h with
  | refl _ _ =>
      subst ht1
      exact ⟨rfl, rfl, rfl⟩
  | of_step hs _ =>
      subst ht1
      exact absurd hs (const_no_step_target _ _ _ _)
  | trans _h1 _h2 _hb ih1 ih2 =>
      obtain ⟨hmid, rfl, _hd2⟩ := ih2 ht1
      obtain ⟨ht0, rfl, hd1⟩ := ih1 hmid
      exact ⟨ht0, rfl, hd1⟩
  | tensor _ _ _ _ _ _ =>
      cases ht1

/--
Distinct constants have no positive-budget `RedWitness` and no `Step`.
`RedWitness.refl` is the only constant trajectory, and it has budget `0`.
-/
theorem non_degenerate_constants {a b : Nat} {d0 d1 : Bidegree} {Δ : Nat}
    (hne : a ≠ b) :
    ¬ RedWitness (.const a) d0 (.const b) d1 Δ ∧
    (∀ t' d d', ¬ Step (.const a) d t' d') := by
  refine ⟨?_, fun t' d d' => const_no_step a d t' d'⟩
  intro h
  have hsame := (RedWitness.const_source h rfl).1
  cases hsame
  exact hne rfl

/-! ## Group 3: `CellEq` -/

/--
Verified cell equivalence (paper Definition celleq), closed-motive fragment.

Generated by steps, tick coalescing, congruences, and witness-backed closures.
There is no rule `tick Δ t ~ t` for `Δ ≥ 1`. `of_verified_hom` does not
invent a `RedWitness` from a `Hom` typing: the witness is a separate hypothesis.
-/
inductive CellEq : Term → Term → Prop where
  | refl (t : Term) : CellEq t t
  | symm {t u : Term} : CellEq t u → CellEq u t
  | trans {t u v : Term} : CellEq t u → CellEq u v → CellEq t v
  | of_step {t t' : Term} {d d' : Bidegree} : Step t d t' d' → CellEq t t'
  | of_steps {t u : Term} : Steps t u → CellEq t u
  | tick_coalesce (m1 m2 : Nat) (t : Term) :
      CellEq (.tick m1 (.tick m2 t)) (.tick (m1 + m2) t)
  | congComp (k : Nat) {a a' b b' : Term} :
      CellEq a a' → CellEq b b' → CellEq (.comp k a b) (.comp k a' b')
  | congInv (k : Nat) {a a' : Term} :
      CellEq a a' → CellEq (.inv k a) (.inv k a')
  | congWhiskerL (k : Nat) {f f' alpha alpha' : Term} :
      CellEq f f' → CellEq alpha alpha' →
        CellEq (.whiskerL k f alpha) (.whiskerL k f' alpha')
  | congWhiskerR (k : Nat) {alpha alpha' f f' : Term} :
      CellEq alpha alpha' → CellEq f f' →
        CellEq (.whiskerR k alpha f) (.whiskerR k alpha' f')
  | congTransport {phi phi' u u' : Term} :
      CellEq phi phi' → CellEq u u' →
        CellEq (.transport phi u) (.transport phi' u')
  | congDirJ (P : Ty) {d d' phi phi' : Term} :
      CellEq d d' → CellEq phi phi' →
        CellEq (.dirJ P d phi) (.dirJ P d' phi')
  | congTick (n : Nat) {t t' : Term} :
      CellEq t t' → CellEq (.tick n t) (.tick n t')
  | congPair {a a' b b' : Term} :
      CellEq a a' → CellEq b b' → CellEq (.pair a b) (.pair a' b')
  | of_verified_ipath {μ : Mode} (v : VerifiedIPath μ) : CellEq v.t0 v.t1
  | of_verified_hom {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
      {bd d : Bidegree} {Δ : Nat}
      (hw : RedWitness p bd q (Bidegree.shift Δ bd) Δ)
      (_hcell : HasType μ Γ phi (.hom k A p q) d) : CellEq p q

theorem CellEq.equivalence : Equivalence CellEq where
  refl := CellEq.refl
  symm := CellEq.symm
  trans := CellEq.trans

/-- Nested ticks and the coalesced tick carry the same bidegree, hence the same mass. -/
theorem CellEq.tick_coalesce_preserves_mass (d : Bidegree) (m1 m2 : Nat) :
    (⟨d.pos, d.neg + m2 + m1⟩ : Bidegree) = ⟨d.pos, d.neg + (m1 + m2)⟩ ∧
    (⟨d.pos, d.neg + m2 + m1⟩ : Bidegree).mass =
      (⟨d.pos, d.neg + (m1 + m2)⟩ : Bidegree).mass := by
  refine ⟨?_, ?_⟩
  · apply Bidegree.ext
    · rfl
    · change d.neg + m2 + m1 = d.neg + (m1 + m2)
      omega
  · change (d.pos + (d.neg + m2 + m1)) = (d.pos + (d.neg + (m1 + m2)))
    omega

theorem CellEq.tick_coalesce_typed
    {μ : Mode} {Γ : Ctx} {A : Ty} {t : Term} {d : Bidegree} {m1 m2 : Nat}
    (ht : HasType μ Γ t A d) :
    HasType μ Γ (.tick m1 (.tick m2 t)) A ⟨d.pos, d.neg + m2 + m1⟩ ∧
    HasType μ Γ (.tick (m1 + m2) t) A ⟨d.pos, d.neg + (m1 + m2)⟩ ∧
    (⟨d.pos, d.neg + m2 + m1⟩ : Bidegree) = ⟨d.pos, d.neg + (m1 + m2)⟩ ∧
    CellEq (.tick m1 (.tick m2 t)) (.tick (m1 + m2) t) := by
  refine ⟨HasType.tick μ Γ (.tick m2 t) A ⟨d.pos, d.neg + m2⟩ m1
      (HasType.tick μ Γ t A d m2 ht),
    HasType.tick μ Γ t A d (m1 + m2) ht, ?_, tick_coalesce m1 m2 t⟩
  apply Bidegree.ext
  · rfl
  · change d.neg + m2 + m1 = d.neg + (m1 + m2)
    omega

/--
Both sides of a `CellEq` are a given constant together.
Symmetric closure does not identify a constant with any other term: no `Step`
starts or ends at `const`, tick coalescing and the congruences change a
different head, and `of_verified_*` demands a `RedWitness`, which on a constant
is only `refl`.
-/
theorem CellEq.preserves_const {a : Nat} {t u : Term} (h : CellEq t u) :
    (t = .const a → u = .const a) ∧ (u = .const a → t = .const a) := by
  induction h with
  | refl _ => exact ⟨fun ht => ht, fun hu => hu⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
      exact ⟨fun ht => ih2.1 (ih1.1 ht), fun hu => ih1.2 (ih2.2 hu)⟩
  | of_step hs =>
      exact ⟨fun ht => absurd (ht ▸ hs) (const_no_step _ _ _ _),
        fun hu => absurd (hu ▸ hs) (const_no_step_target _ _ _ _)⟩
  | of_steps hs =>
      exact ⟨fun ht => Steps.from_const hs ht, fun hu => Steps.to_const hs hu⟩
  | tick_coalesce _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congComp _ _ _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congInv _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congWhiskerL _ _ _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congWhiskerR _ _ _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congTransport _ _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congDirJ _ _ _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congTick _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | congPair _ _ _ _ =>
      constructor
      · intro ht; nomatch ht
      · intro hu; nomatch hu
  | of_verified_ipath v =>
      exact ⟨fun ht => (RedWitness.const_source v.hw ht).1,
        fun hu => (RedWitness.const_target v.hw hu).1⟩
  | of_verified_hom hw _ =>
      exact ⟨fun ht => (RedWitness.const_source hw ht).1,
        fun hu => (RedWitness.const_target hw hu).1⟩

theorem CellEq.const_isolated {a : Nat} {t : Term} (h : CellEq (.const a) t) :
    t = .const a :=
  (preserves_const h).1 rfl

theorem CellEq.constants_distinct {a b : Nat} (hne : a ≠ b) :
    ¬ CellEq (.const a) (.const b) := by
  intro h
  have hb := const_isolated h
  injection hb with hba
  exact hne hba.symm

theorem CellEq.leftUnitor (k : Nat) (p phi : Term) (bd₂ : Bidegree) :
    CellEq (.comp k (.refl k p) phi) (.tick 1 phi) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos := by
    cases bd₂
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  exact of_step (Step.comp_refl_l k p phi bd₂ hpos)

theorem CellEq.rightUnitor (k : Nat) (phi q : Term) (bd₁ : Bidegree) :
    CellEq (.comp k phi (.refl k q)) (.tick 1 phi) := by
  have hpos : 1 ≤ (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    cases bd₁
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  exact of_step (Step.comp_refl_r k phi q bd₁ hpos)

/-- A typed closed point. The context is the one in the typing derivation. -/
structure Point (μ : Mode) where
  Γ : Ctx
  A : Ty
  t : Term
  d : Bidegree
  hA : Ty.Closed A
  htC : Term.Closed t
  ht : HasType μ Γ t A d

/--
A typed `Hom` cell. The context is arbitrary: `refl` and `inv` additionally
need `Ctx.isZero` at the use site. Endpoints are closed, as in `HasType`.
-/
structure DirCell (μ : Mode) where
  Γ : Ctx
  k : Nat
  A : Ty
  p : Term
  q : Term
  phi : Term
  d : Bidegree
  hA : Ty.Closed A
  hp : Term.Closed p
  hq : Term.Closed q
  hk : 1 ≤ k
  ht : HasType μ Γ phi (.hom k A p q) d

def DirCell.mkRefl {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p : Term} {dp : Nat}
    (hk : 1 ≤ k) (hz : Ctx.isZero Γ) (hA : Ty.Closed A) (hp : Term.Closed p)
    (ht : HasType Mode.erased Γ p A ⟨0, dp⟩) : DirCell μ where
  Γ := Γ
  k := k
  A := A
  p := p
  q := p
  phi := .refl k p
  d := ⟨0, 0⟩
  hA := hA
  hp := hp
  hq := hp
  hk := hk
  ht := HasType.refl μ Γ k A p dp hk hA hp ht hz

def DirCell.comp {μ : Mode} {Γ : Ctx} (c1 c2 : DirCell μ)
    (hk : c1.k = c2.k) (hA : c1.A = c2.A) (hmid : c1.q = c2.p)
    (hadd : CtxAdd c1.Γ c2.Γ Γ) : DirCell μ where
  Γ := Γ
  k := c1.k
  A := c1.A
  p := c1.p
  q := c2.q
  phi := .comp c1.k c1.phi c2.phi
  d := c1.d + c2.d + Bidegree.onePos
  hA := c1.hA
  hp := c1.hp
  hq := c2.hq
  hk := c1.hk
  ht := by
    have h2 := c2.ht
    simp only [← hk, ← hA, ← hmid] at h2
    exact HasType.comp μ c1.Γ c2.Γ Γ c1.k c1.A c1.p c1.q c2.q
      c1.phi c2.phi c1.d c2.d c1.hk c1.hA c1.hp c1.hq c2.hq
      c1.ht h2 hadd

def DirCell.inv {μ : Mode} (c : DirCell μ) (hk4 : 4 ≤ c.k) (hz : Ctx.isZero c.Γ) :
    DirCell μ where
  Γ := c.Γ
  k := c.k
  A := c.A
  p := c.q
  q := c.p
  phi := .inv c.k c.phi
  d := c.d
  hA := c.hA
  hp := c.hq
  hq := c.hp
  hk := c.hk
  ht := HasType.inv μ c.Γ c.k c.A c.p c.q c.phi c.d hk4 hz c.hA c.hp c.hq c.ht

theorem DirCell.leftUnitor_cellEq {μ : Mode} (c : DirCell μ) :
    CellEq (.comp c.k (.refl c.k c.p) c.phi) (.tick 1 c.phi) :=
  CellEq.leftUnitor c.k c.p c.phi c.d

theorem DirCell.rightUnitor_cellEq {μ : Mode} (c : DirCell μ) :
    CellEq (.comp c.k c.phi (.refl c.k c.q)) (.tick 1 c.phi) :=
  CellEq.rightUnitor c.k c.phi c.q c.d

/--
Degree-and-cube bundle. These fields are exactly `DerivedCells.*FromCube_*`.
Missing, and not fields: a `CellEq` (or `Step`, or `RedWitness`) between
`comp` bracketings, interchange, the pentagon, or Zamolodchikov cells.
-/
structure DirectedInf3Cat : Prop where
  assoc_degree : ∀ bd1 bd2 bd3 : Bidegree,
    ((bd1 + bd2 + Bidegree.onePos) + bd3 + Bidegree.onePos) =
        bd1 + bd2 + bd3 + ⟨2, 0⟩ ∧
    (bd1 + (bd2 + bd3 + Bidegree.onePos) + Bidegree.onePos) =
        bd1 + bd2 + bd3 + ⟨2, 0⟩
  assoc_cube : ∀ bd : Bidegree,
    Bidegree.shift 1 (Bidegree.shift 1 bd) = Bidegree.shift 1 (Bidegree.shift 1 bd)
  interchange_degree : ∀ a1 a2 b1 b2 : Bidegree,
    ((a1 + a2) + (b1 + b2) + ⟨2, 0⟩) = a1 + a2 + b1 + b2 + ⟨2, 0⟩ ∧
    ((a1 + b1) + (a2 + b2) + ⟨2, 0⟩) = a1 + a2 + b1 + b2 + ⟨2, 0⟩
  interchange_cube : ∀ Δ1 Δ2 bd,
    Bidegree.shift Δ2 (Bidegree.shift Δ1 bd) = Bidegree.shift Δ1 (Bidegree.shift Δ2 bd)
  pentagon_degree : ∀ bd1 bd2 bd3 bd4 : Bidegree,
    (((bd1 + bd2 + Bidegree.onePos) + bd3 + Bidegree.onePos) + bd4 + Bidegree.onePos) =
      bd1 + bd2 + bd3 + bd4 + ⟨3, 0⟩
  pentagon_cube : ∀ Δ1 Δ2 Δ3 Δ4 bd,
    DirectedCubical.applyPath [Δ1, Δ2, Δ3, Δ4] bd =
        Bidegree.shift (Δ1 + Δ2 + Δ3 + Δ4) bd ∧
    DirectedCubical.applyPath [Δ4, Δ3, Δ2, Δ1] bd =
        Bidegree.shift (Δ1 + Δ2 + Δ3 + Δ4) bd ∧
    DirectedCubical.applyPath [Δ2, Δ1, Δ4, Δ3] bd =
        Bidegree.shift (Δ1 + Δ2 + Δ3 + Δ4) bd
  zamo_degree : ∀ bd1 bd2 : Bidegree, bd1 + bd2 = bd2 + bd1
  zamo_cube : ∀ Δ1 Δ2 Δ3 bd,
    DirectedCubical.applyPath [Δ1, Δ2, Δ3] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    DirectedCubical.applyPath [Δ2, Δ3, Δ1] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    DirectedCubical.applyPath [Δ3, Δ1, Δ2] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    DirectedCubical.applyPath [Δ1, Δ3, Δ2] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    DirectedCubical.applyPath [Δ2, Δ1, Δ3] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd ∧
    DirectedCubical.applyPath [Δ3, Δ2, Δ1] bd = Bidegree.shift (Δ1 + Δ2 + Δ3) bd

theorem directedInf3Cat : DirectedInf3Cat where
  assoc_degree := assocFromCube_degree
  assoc_cube := assocFromCube_cube
  interchange_degree := interchangeFromCube_degree
  interchange_cube := interchangeFromCube_cube
  pentagon_degree := pentagonFromCube_degree
  pentagon_cube := pentagonFromCube_cube
  zamo_degree := zamolodchikovFromCube_degree
  zamo_cube := zamolodchikovFromCube_cube

/--
Paper name for the same degree/cube bundle.
Not a tricategory: no associator 2-cell, no pentagonator, no triangle.
-/
abbrev GPSTricategory_DHTT : Prop := DirectedInf3Cat

/--
Synthetic cubical engine, the part that is actually proved.
Typing theorems `iRefl_typed`, `iKanFill_typed`, `iHComp2_typed`,
`iWhiskerL_typed`, `iWhiskerR_typed`, `iIdCell_typed` stay in `DerivedCells`
and are not re-stated. Missing: a `comp`-level associator inside this engine.
The Kan brackets below are equal as `iLam` terms because `iKanFill` discards
the midpoint and `Nat.add_assoc` identifies the budgets.
-/
structure SyntheticCubicalTricat : Prop where
  kan_mass : ∀ {bd : Bidegree} {Δ1 Δ2 : Nat},
    Δ1 + Δ2 ≤ bd.pos → (Bidegree.shift (Δ1 + Δ2) bd).mass = bd.mass
  refl_def : ∀ p : Term, iRefl p = .iLam 0 p p
  whiskerL_def : ∀ Δ p q0 q1, iWhiskerL Δ p q0 q1 = iHComp2 0 Δ p p q0 q1
  whiskerR_def : ∀ Δ p0 p1 q, iWhiskerR Δ p0 p1 q = iHComp2 Δ 0 p0 p1 q q
  homTower_zero : ∀ A p, iHomTower 0 A p = A
  idCell_zero : ∀ p, iIdCell 0 p = p
  kan_brackets : ∀ Δ1 Δ2 Δ3 t0 mid1 mid2 t3,
    iKanFill (Δ1 + Δ2) Δ3 t0 mid1 t3 = iKanFill Δ1 (Δ2 + Δ3) t0 mid2 t3

theorem syntheticCubicalTricat : SyntheticCubicalTricat where
  kan_mass := iKanFill_mass
  refl_def := fun _ => rfl
  whiskerL_def := fun _ _ _ _ => rfl
  whiskerR_def := fun _ _ _ _ => rfl
  homTower_zero := fun _ _ => rfl
  idCell_zero := fun _ => rfl
  kan_brackets := fun Δ1 Δ2 Δ3 t0 _ _ t3 => by
    unfold iKanFill
    exact congrArg (fun n => Term.iLam n t0 t3) (Nat.add_assoc Δ1 Δ2 Δ3)

abbrev QCDTT_SyntheticCubicalTricat : Prop := SyntheticCubicalTricat

/--
0-anchored syntactic telemetry model.
Objects are closed types (`Point.hA` / `DirCell.hA`), points are `Point`,
hom-cells are `DirCell`, equality is `CellEq`, composition is `DirCell.comp`,
identity is `DirCell.mkRefl`, unitors are the `CellEq` unitors, and inverses
for `k ≥ 4` are `DirCell.inv`.
Not claimed: globular boundary data, a tricategory, term-level associators,
or dependent-motive transport / dirJ.
-/
structure ClosedSyntacticModel : Prop where
  coherence : DirectedInf3Cat
  synthetic : SyntheticCubicalTricat
  left_unitor : ∀ (k : Nat) (p phi : Term) (_bd₂ : Bidegree),
    CellEq (.comp k (.refl k p) phi) (.tick 1 phi)
  right_unitor : ∀ (k : Nat) (phi q : Term) (_bd₁ : Bidegree),
    CellEq (.comp k phi (.refl k q)) (.tick 1 phi)
  groupoid_inv : ∀ {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term} {d : Bidegree},
    4 ≤ k → Ctx.isZero Γ → Ty.Closed A → Term.Closed p → Term.Closed q →
    HasType μ Γ phi (.hom k A p q) d →
    HasType μ Γ (.inv k phi) (.hom k A q p) d

theorem closedSyntacticModel : ClosedSyntacticModel where
  coherence := directedInf3Cat
  synthetic := syntheticCubicalTricat
  left_unitor := CellEq.leftUnitor
  right_unitor := CellEq.rightUnitor
  groupoid_inv := fun hk hz hA hp hq hphi =>
    (groupoid_strongly_connected_ge4 hk hz hA hp hq hphi).1

end Category
end QCDTT
