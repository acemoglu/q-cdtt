/-
  Supplementary lemmas for `def:aux-gps-model` (M1)/(M2), `lem:aux-gps-dhtt` (`CellEq` identities),
  and `prop:reify-ipath` / `lem:aux-gps-synthetic` (mode-changing reification).
-/
import LeanProof.QCDTT

namespace QCDTT
namespace Gap

open Category DerivedCells GpsModel

/-! ## `lem:aux-gps-dhtt` (ii): the `CellEq` identities -/

theorem peelTicks_tick_refl (m k : Nat) (p : Term) :
    Term.peelTicks (.tick m (.refl k p)) = (m, .refl k p) := by
  simp [Term.peelTicks]

/-- `transport(refl₁ p, u) ∼ tick₁ u` (bare case `m = 0`). -/
theorem cellEq_transport_refl (p u : Term) :
    CellEq (.transport (.refl 1 p) u) (.tick 1 u) :=
  CellEq.of_step (Step.transport_refl p u ⟨0, 0⟩
    (by simp [Bidegree.add_def, Bidegree.onePos_def]))

/-- `transport(φ, u) ∼ tick_{m+1} u` for any tick spine `peelTicks φ = (m, refl₁ p)`, `m ≥ 1`. -/
theorem cellEq_transport_reflSpine {phi u p : Term} {m : Nat}
    (hpeel : Term.peelTicks phi = (m, .refl 1 p)) (hm : 1 ≤ m) :
    CellEq (.transport phi u) (.tick (m + 1) u) :=
  CellEq.of_step (Step.transport_refl_tick m phi u p ⟨0, 0⟩ hpeel hm
    (by simp [Bidegree.add_def, Bidegree.onePos_def]))

/-- `transport(tick_m(refl₁ p), u) ∼ tick_{m+1} u`, `m ≥ 1`. -/
theorem cellEq_transport_refl_tick (m : Nat) (hm : 1 ≤ m) (p u : Term) :
    CellEq (.transport (.tick m (.refl 1 p)) u) (.tick (m + 1) u) :=
  cellEq_transport_reflSpine (peelTicks_tick_refl m 1 p) hm

/-- `J(P, d, refl_k p) ∼ tick₁ d` (bare case `m = 0`). -/
theorem cellEq_dirJ_refl (k : Nat) (P : Ty) (d p : Term) :
    CellEq (.dirJ P d (.refl k p)) (.tick 1 d) :=
  CellEq.of_step (Step.dirJ_refl k P d p ⟨0, 0⟩
    (by simp [Bidegree.add_def, Bidegree.onePos_def]))

theorem cellEq_dirJ_reflSpine {P : Ty} {d phi p : Term} {k m : Nat}
    (hpeel : Term.peelTicks phi = (m, .refl k p)) (hm : 1 ≤ m) :
    CellEq (.dirJ P d phi) (.tick (m + 1) d) :=
  CellEq.of_step (Step.dirJ_refl_tick k m P d phi p ⟨0, 0⟩ hpeel hm
    (by simp [Bidegree.add_def, Bidegree.onePos_def]))

/-- `J(P, d, tick_m(refl_k p)) ∼ tick_{m+1} d`, `m ≥ 1`. -/
theorem cellEq_dirJ_refl_tick (k m : Nat) (hm : 1 ≤ m) (P : Ty) (d p : Term) :
    CellEq (.dirJ P d (.tick m (.refl k p))) (.tick (m + 1) d) :=
  cellEq_dirJ_reflSpine (peelTicks_tick_refl m k p) hm

/-- Uniform spine: `reflSpine 0 φ = φ`, `reflSpine (m+1) φ = tick_{m+1} φ`. -/
def reflSpine : Nat → Term → Term
  | 0, t => t
  | m + 1, t => .tick (m + 1) t

/-- Paper statement for all `m ≥ 0`: `transport(tick^m(refl₁ p), u) ∼ tick_{m+1} u`. -/
theorem cellEq_transport_spine (m : Nat) (p u : Term) :
    CellEq (.transport (reflSpine m (.refl 1 p)) u) (.tick (m + 1) u) := by
  cases m with
  | zero => exact cellEq_transport_refl p u
  | succ n => exact cellEq_transport_refl_tick (n + 1) (by omega) p u

/-- Paper statement for all `m ≥ 0`: `J(P, d, tick^m(refl_k p)) ∼ tick_{m+1} d`. -/
theorem cellEq_dirJ_spine (k m : Nat) (P : Ty) (d p : Term) :
    CellEq (.dirJ P d (reflSpine m (.refl k p))) (.tick (m + 1) d) := by
  cases m with
  | zero => exact cellEq_dirJ_refl k P d p
  | succ n => exact cellEq_dirJ_refl_tick k (n + 1) (by omega) P d p

/-! ### Typed versions (redex typed, Step, contractum typed, `CellEq`) -/

theorem transport_refl_typed
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q u : Term}
    {dp dq : Nat} {bdu : Bidegree}
    (hB : Ty.Scoped (Γ.length + 1) B)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hphi : DHasType μ Γ₁ (.refl 1 p) (.hom 1 A p q) ⟨0, 0⟩)
    (hu : DHasType μ Γ₂ u (Ty.subst0 p B) bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ (.transport (.refl 1 p) u) (Ty.subst0 q B)
      ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos) ∧
    Step (.transport (.refl 1 p) u)
        ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)
        (.tick 1 u)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 u) (Ty.subst0 q B)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    CellEq (.transport (.refl 1 p) u) (.tick 1 u) := by
  obtain ⟨hs, ht⟩ := DHasType.subject_migration_transport_refl hB hp hq hpol hphi hu hadd
  exact ⟨DHasType.transport μ Γ₁ Γ₂ Γ A B p q _ u dp dq _ bdu hB hp hq hpol hphi hu hadd,
    hs, ht, CellEq.of_step hs⟩

theorem transport_refl_tick_typed
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q u p₀ : Term}
    {dp dq m : Nat} {bdφ bdu : Bidegree}
    (hB : Ty.Scoped (Γ.length + 1) B)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq) (hm : 1 ≤ m)
    (hphi : DHasType μ Γ₁ (.tick m (.refl 1 p₀)) (.hom 1 A p q) bdφ)
    (hu : DHasType μ Γ₂ u (Ty.subst0 p B) bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    bdφ = ⟨0, m⟩ ∧
    DHasType μ Γ (.transport (.tick m (.refl 1 p₀)) u) (Ty.subst0 q B)
      ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos) ∧
    Step (.transport (.tick m (.refl 1 p₀)) u)
        ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)
        (.tick (m + 1) u)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) u) (Ty.subst0 q B)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    CellEq (.transport (.tick m (.refl 1 p₀)) u) (.tick (m + 1) u) := by
  obtain ⟨hbd, hs, ht⟩ := DHasType.subject_migration_transport_refl_tick hB hp hq hpol hphi
    (peelTicks_tick_refl m 1 p₀) hm hu hadd
  have hred := DHasType.transport μ Γ₁ Γ₂ Γ A B p q _ u dp dq bdφ bdu hB hp hq hpol hphi hu hadd
  rw [hbd] at hred
  exact ⟨hbd, hred, hs, ht, CellEq.of_step hs⟩

theorem dirJ_refl_typed
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A P : Ty} {p q d : Term}
    {dp dq : Nat} {bdd : Bidegree}
    (hk : 1 ≤ k) (hP : Ty.Scoped (Γ.length + 2) P)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hd : DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd)
    (hphi : DHasType μ Γ₂ (.refl k p) (.hom k A p q) ⟨0, 0⟩)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ (.dirJ P d (.refl k p)) (Ty.subst2 q (.refl k p) P)
      (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos) ∧
    Step (.dirJ P d (.refl k p))
        (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 d)
        (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 d) (Ty.subst2 q (.refl k p) P)
      (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    CellEq (.dirJ P d (.refl k p)) (.tick 1 d) := by
  obtain ⟨hs, ht⟩ := DHasType.subject_migration_dirJ_refl hk hP hp hq hpol hd hphi hadd
  exact ⟨DHasType.dirJ μ Γ₁ Γ₂ Γ k A P p q d _ dp dq bdd _ hk hP hp hq hpol hd hphi hadd
      (fun h => absurd rfl h),
    hs, ht, CellEq.of_step hs⟩

theorem dirJ_refl_tick_typed
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k k₀ m : Nat} {A P : Ty} {p q d p₀ : Term}
    {dp dq : Nat} {bdd bdφ : Bidegree}
    (hk : 1 ≤ k) (hP : Ty.Scoped (Γ.length + 2) P)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq) (hm : 1 ≤ m)
    (hd : DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd)
    (hphi : DHasType μ Γ₂ (.tick m (.refl k₀ p₀)) (.hom k A p q) bdφ)
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hguard : bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 P) :
    bdφ = ⟨0, m⟩ ∧
    DHasType μ Γ (.dirJ P d (.tick m (.refl k₀ p₀))) (Ty.subst2 q (.tick m (.refl k₀ p₀)) P)
      (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos) ∧
    Step (.dirJ P d (.tick m (.refl k₀ p₀)))
        (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) d)
        (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) d) (Ty.subst2 q (.tick m (.refl k₀ p₀)) P)
      (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    CellEq (.dirJ P d (.tick m (.refl k₀ p₀))) (.tick (m + 1) d) := by
  obtain ⟨hbd, hs, ht⟩ := DHasType.subject_migration_dirJ_refl_tick hk hP hp hq hpol hd hphi
    (peelTicks_tick_refl m k₀ p₀) hm hadd hguard
  have hred := DHasType.dirJ μ Γ₁ Γ₂ Γ k A P p q d _ dp dq bdd bdφ hk hP hp hq hpol hd hphi
    hadd hguard
  rw [hbd] at hred
  exact ⟨hbd, hred, hs, ht, CellEq.of_step hs⟩

/-! ## `GPSModel2`: `GPSModel` together with (M1) and (M2) -/

/-- (M1) coherence-constructor typing at the (A1), (A3), (A5), (A7) bidegrees, each in all
the bracketings of the corresponding degree axiom of `DirectedInf3Cat`. -/
def M1Law : Prop :=
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ₃ Γ₁₂ Γ : Ctx} {k : Nat} {A : Ty}
      {p1 p2 p3 p4 phi1 phi2 phi3 : Term} {bd1 bd2 bd3 : Bidegree},
    DHasType μ Γ₁ phi1 (.hom k A p1 p2) bd1 →
    DHasType μ Γ₂ phi2 (.hom k A p2 p3) bd2 →
    DHasType μ Γ₃ phi3 (.hom k A p3 p4) bd3 →
    CtxAdd Γ₁ Γ₂ Γ₁₂ → CtxAdd Γ₁₂ Γ₃ Γ →
    DHasType μ Γ (.assocCell k phi1 phi2 phi3) (.hom (k + 1) A p1 p4)
      (bd1 + bd2 + bd3 + ⟨2, 0⟩) ∧
    DHasType μ Γ (.assocCell k phi1 phi2 phi3) (.hom (k + 1) A p1 p4)
      ((bd1 + bd2 + Bidegree.onePos) + bd3 + Bidegree.onePos) ∧
    DHasType μ Γ (.assocCell k phi1 phi2 phi3) (.hom (k + 1) A p1 p4)
      (bd1 + (bd2 + bd3 + Bidegree.onePos) + Bidegree.onePos)) ∧
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ : Ctx} {A B : Ty}
      {p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 : Term} {bda1 bda2 bdb1 bdb2 : Bidegree},
    DHasType μ Γ₁ a1 (.hom 2 A p1 q1) bda1 →
    DHasType μ Γ₂ a2 (.hom 2 A q1 w1) bda2 →
    DHasType μ Γ₃ b1 (.hom 2 B p2 q2) bdb1 →
    DHasType μ Γ₄ b2 (.hom 2 B q2 w2) bdb2 →
    CtxAdd Γ₁ Γ₂ Γ₁₂ → CtxAdd Γ₁₂ Γ₃ Γ₁₂₃ → CtxAdd Γ₁₂₃ Γ₄ Γ →
    let H := Ty.hom 3 (.tensor A B) (.pair p1 p2) (.pair w1 w2)
    DHasType μ Γ (.interchangeCell a1 a2 b1 b2) H (bda1 + bda2 + bdb1 + bdb2 + ⟨2, 0⟩) ∧
    DHasType μ Γ (.interchangeCell a1 a2 b1 b2) H ((bda1 + bda2) + (bdb1 + bdb2) + ⟨2, 0⟩) ∧
    DHasType μ Γ (.interchangeCell a1 a2 b1 b2) H ((bda1 + bdb1) + (bda2 + bdb2) + ⟨2, 0⟩)) ∧
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ : Ctx} {k : Nat} {A : Ty}
      {p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 : Term} {bd1 bd2 bd3 bd4 : Bidegree},
    DHasType μ Γ₁ phi1 (.hom k A p1 p2) bd1 →
    DHasType μ Γ₂ phi2 (.hom k A p2 p3) bd2 →
    DHasType μ Γ₃ phi3 (.hom k A p3 p4) bd3 →
    DHasType μ Γ₄ phi4 (.hom k A p4 p5) bd4 →
    CtxAdd Γ₁ Γ₂ Γ₁₂ → CtxAdd Γ₁₂ Γ₃ Γ₁₂₃ → CtxAdd Γ₁₂₃ Γ₄ Γ →
    DHasType μ Γ (.pentagonCell k phi1 phi2 phi3 phi4) (.hom (k + 2) A p1 p5)
      (bd1 + bd2 + bd3 + bd4 + ⟨3, 0⟩) ∧
    DHasType μ Γ (.pentagonCell k phi1 phi2 phi3 phi4) (.hom (k + 2) A p1 p5)
      (((bd1 + bd2 + Bidegree.onePos) + bd3 + Bidegree.onePos) + bd4 + Bidegree.onePos)) ∧
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A : Ty} {p q sL sR : Term} {bd1 bd2 : Bidegree},
    DHasType μ Γ₁ sL (.hom 3 A p q) bd1 →
    DHasType μ Γ₂ sR (.hom 3 A p q) bd2 →
    CtxAdd Γ₁ Γ₂ Γ →
    DHasType μ Γ (.zamolodchikovCell sL sR) (.hom 4 A p q) (bd1 + bd2) ∧
    DHasType μ Γ (.zamolodchikovCell sL sR) (.hom 4 A p q) (bd2 + bd1))

theorem m1Law : M1Law := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ Γ₁ Γ₂ Γ₃ Γ₁₂ Γ k A p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3 h1 h2 h3 ha hb
    have h := DHasType.assocCell μ Γ₁ Γ₂ Γ₃ Γ₁₂ Γ k A p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3
      h1 h2 h3 ha hb
    obtain ⟨e1, e2⟩ := directedInf3Cat.assoc_degree bd1 bd2 bd3
    exact ⟨h, e1 ▸ h, e2 ▸ h⟩
  · intro μ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 bda1 bda2 bdb1 bdb2
      h1 h2 h3 h4 ha hb hc
    have h := DHasType.interchangeCell μ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B
      p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 bda1 bda2 bdb1 bdb2 h1 h2 h3 h4 ha hb hc
    obtain ⟨e1, e2⟩ := directedInf3Cat.interchange_degree bda1 bda2 bdb1 bdb2
    exact ⟨h, e1 ▸ h, e2 ▸ h⟩
  · intro μ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ k A p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 bd1 bd2 bd3 bd4
      h1 h2 h3 h4 ha hb hc
    have h := DHasType.pentagonCell μ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ k A
      p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 bd1 bd2 bd3 bd4 h1 h2 h3 h4 ha hb hc
    exact ⟨h, (directedInf3Cat.pentagon_degree bd1 bd2 bd3 bd4) ▸ h⟩
  · intro μ Γ₁ Γ₂ Γ A p q sL sR bd1 bd2 h1 h2 ha
    have h := DHasType.zamolodchikovCell μ Γ₁ Γ₂ Γ A p q sL sR bd1 bd2 h1 h2 ha
    exact ⟨h, (directedInf3Cat.zamo_degree bd1 bd2) ▸ h⟩

/-- (M2) operational transport/`J` β-laws: under the premises of `Transport` / `Dir-J`, the
redex is typed, steps with budget `1`, the contractum is typed at the shifted bidegree in the
same context, and the two sides are `CellEq`. -/
def M2Law : Prop :=
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q u : Term} {dp dq : Nat} {bdu : Bidegree},
    Ty.Scoped (Γ.length + 1) B →
    DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
    DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ → dp ≤ dq →
    DHasType μ Γ₁ (.refl 1 p) (.hom 1 A p q) ⟨0, 0⟩ →
    DHasType μ Γ₂ u (Ty.subst0 p B) bdu → CtxAdd Γ₁ Γ₂ Γ →
    DHasType μ Γ (.transport (.refl 1 p) u) (Ty.subst0 q B)
      ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos) ∧
    Step (.transport (.refl 1 p) u) ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)
      (.tick 1 u) (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 u) (Ty.subst0 q B)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    CellEq (.transport (.refl 1 p) u) (.tick 1 u)) ∧
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q u p₀ : Term} {dp dq m : Nat}
      {bdφ bdu : Bidegree},
    Ty.Scoped (Γ.length + 1) B →
    DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
    DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ → dp ≤ dq → 1 ≤ m →
    DHasType μ Γ₁ (.tick m (.refl 1 p₀)) (.hom 1 A p q) bdφ →
    DHasType μ Γ₂ u (Ty.subst0 p B) bdu → CtxAdd Γ₁ Γ₂ Γ →
    bdφ = ⟨0, m⟩ ∧
    DHasType μ Γ (.transport (.tick m (.refl 1 p₀)) u) (Ty.subst0 q B)
      ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos) ∧
    Step (.transport (.tick m (.refl 1 p₀)) u) ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)
      (.tick (m + 1) u) (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) u) (Ty.subst0 q B)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    CellEq (.transport (.tick m (.refl 1 p₀)) u) (.tick (m + 1) u)) ∧
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A P : Ty} {p q d : Term} {dp dq : Nat}
      {bdd : Bidegree},
    1 ≤ k → Ty.Scoped (Γ.length + 2) P →
    DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
    DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ → dp ≤ dq →
    DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd →
    DHasType μ Γ₂ (.refl k p) (.hom k A p q) ⟨0, 0⟩ → CtxAdd Γ₁ Γ₂ Γ →
    DHasType μ Γ (.dirJ P d (.refl k p)) (Ty.subst2 q (.refl k p) P)
      (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos) ∧
    Step (.dirJ P d (.refl k p)) (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
      (.tick 1 d) (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 d) (Ty.subst2 q (.refl k p) P)
      (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    CellEq (.dirJ P d (.refl k p)) (.tick 1 d)) ∧
  (∀ {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k k₀ m : Nat} {A P : Ty} {p q d p₀ : Term} {dp dq : Nat}
      {bdd bdφ : Bidegree},
    1 ≤ k → Ty.Scoped (Γ.length + 2) P →
    DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
    DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ → dp ≤ dq → 1 ≤ m →
    DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd →
    DHasType μ Γ₂ (.tick m (.refl k₀ p₀)) (.hom k A p q) bdφ → CtxAdd Γ₁ Γ₂ Γ →
    (bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 P) →
    bdφ = ⟨0, m⟩ ∧
    DHasType μ Γ (.dirJ P d (.tick m (.refl k₀ p₀))) (Ty.subst2 q (.tick m (.refl k₀ p₀)) P)
      (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos) ∧
    Step (.dirJ P d (.tick m (.refl k₀ p₀))) (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
      (.tick (m + 1) d) (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) d) (Ty.subst2 q (.tick m (.refl k₀ p₀)) P)
      (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    CellEq (.dirJ P d (.tick m (.refl k₀ p₀))) (.tick (m + 1) d))

theorem m2Law : M2Law :=
  ⟨fun hB hp hq hpol hphi hu hadd => transport_refl_typed hB hp hq hpol hphi hu hadd,
   fun hB hp hq hpol hm hphi hu hadd => transport_refl_tick_typed hB hp hq hpol hm hphi hu hadd,
   fun hk hP hp hq hpol hd hphi hadd => dirJ_refl_typed hk hP hp hq hpol hd hphi hadd,
   fun hk hP hp hq hpol hm hd hphi hadd hguard =>
     dirJ_refl_tick_typed hk hP hp hq hpol hm hd hphi hadd hguard⟩

/-- `def:aux-gps-model` with the companion laws: `GPSModel` + (M1) + (M2) ((M3) is already
in `GPSModel` as `irreversible_le3`, `constants_distinct`). -/
structure GPSModel2 : Prop where
  base : GPSModel
  coherence_degrees : DirectedInf3Cat
  m1 : M1Law
  m2 : M2Law

theorem gpsModel2 : GPSModel2 where
  base := gpsModel
  coherence_degrees := directedInf3Cat
  m1 := m1Law
  m2 := m2Law

/-! ## `prop:reify-ipath`: mode-changing reification

`Cell-Gen` (`DHasType.cell`) takes its endpoints in `Mode.erased` and concludes in any mode,
so erased (mode-0) inputs in `0Γ` give the cell in runtime mode. -/

/-- Paper reading: `ε ⊢ A type_ℓ`, erased endpoints `c`, `t1` in `0Γ`, output in any mode `μ`
(in particular `Mode.runtime`). `t0` may live in any mode `ν`. -/
theorem reifyIPathToHom_modeShift {μ ν : Mode} {Γ : Ctx} {A : Ty} {ℓ : Nat}
    {t0 t1 c : Term} {Δ d0n : Nat}
    (hA : DIsType [] A ℓ) (hΔ : 1 ≤ Δ)
    (_ht0 : DHasType ν (Ctx.zeroCtx Γ) t0 A ⟨Δ, d0n⟩)
    (ht1 : DHasType Mode.erased (Ctx.zeroCtx Γ) t1 A ⟨0, d0n + Δ⟩)
    (hc : DHasType Mode.erased (Ctx.zeroCtx Γ) c A ⟨0, d0n⟩)
    (_hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    DHasType μ (Ctx.zeroCtx Γ) (.cell 1 A c t1 Δ) (.hom 1 A c t1) ⟨0, Δ⟩ := by
  have hS : Ty.Scoped (Ctx.zeroCtx Γ).length A :=
    Ty.scoped_mono A (Nat.zero_le _) (DIsType.ty_scoped hA)
  have hmin : deltaMin 1 = 1 := deltaMin_le3 (by decide) (by decide)
  exact DHasType.cell μ _ 1 A c t1 d0n (d0n + Δ) Δ (by decide) hS hc ht1
    (Ctx.zeroCtx_isZero Γ) (by omega) (by omega)

/-- Runtime instance of `reifyIPathToHom_modeShift`. -/
theorem reifyIPathToHom_runtime {Γ : Ctx} {A : Ty} {ℓ : Nat} {t0 t1 c : Term} {Δ d0n : Nat}
    (hA : DIsType [] A ℓ) (hΔ : 1 ≤ Δ)
    (ht0 : DHasType Mode.runtime (Ctx.zeroCtx Γ) t0 A ⟨Δ, d0n⟩)
    (ht1 : DHasType Mode.erased (Ctx.zeroCtx Γ) t1 A ⟨0, d0n + Δ⟩)
    (hc : DHasType Mode.erased (Ctx.zeroCtx Γ) c A ⟨0, d0n⟩)
    (hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    DHasType Mode.runtime (Ctx.zeroCtx Γ) (.cell 1 A c t1 Δ) (.hom 1 A c t1) ⟨0, Δ⟩ :=
  reifyIPathToHom_modeShift hA hΔ ht0 ht1 hc hw

/-- The parenthetical `iLam` judgment in mode 0, from `t0` in any mode (mode lowering). -/
theorem reifyIPath_iLam_erased {ν : Mode} {Γ : Ctx} {A : Ty} {ℓ : Nat} {t0 t1 : Term}
    {Δ d0n : Nat}
    (hA : DIsType [] A ℓ) (hΔ : 1 ≤ Δ)
    (ht0 : DHasType ν (Ctx.zeroCtx Γ) t0 A ⟨Δ, d0n⟩)
    (ht1 : DHasType Mode.erased (Ctx.zeroCtx Γ) t1 A ⟨0, d0n + Δ⟩)
    (hw : RedWitness t0 ⟨Δ, d0n⟩ t1 (Bidegree.shift Δ ⟨Δ, d0n⟩) Δ) :
    DHasType Mode.erased (Ctx.zeroCtx Γ) (.iLam Δ t0 t1) (.iPath Δ A t0 t1) ⟨Δ, d0n⟩ :=
  reifyIPath_iLam_dep (Ty.scoped_mono A (Nat.zero_le _) (DIsType.ty_scoped hA)) hΔ
    ht0.toErased ht1 hw

#print axioms cellEq_transport_spine
#print axioms cellEq_dirJ_spine
#print axioms cellEq_transport_reflSpine
#print axioms cellEq_dirJ_reflSpine
#print axioms transport_refl_typed
#print axioms transport_refl_tick_typed
#print axioms dirJ_refl_typed
#print axioms dirJ_refl_tick_typed
#print axioms m1Law
#print axioms m2Law
#print axioms gpsModel2
#print axioms reifyIPathToHom_modeShift
#print axioms reifyIPathToHom_runtime
#print axioms reifyIPath_iLam_erased

end Gap
end QCDTT
