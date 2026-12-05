/-
  Q-CDTT — Internal Directed Interval Calculus on 𝕀₊

  Single-body interval abstractions `⟨i :_Δ 𝕀₊⟩ e` via `ITerm`,
  face substitution `evalFace`, `iAbs`, β/η, and directed function
  extensionality `dirFunExt`, plus 2-axis exchange on matrix cubes.

  Adapted to the Hom-free syntax: applications are `Term.app r da f a`
  (`ITerm.appL` records `da`), typing is mode-indexed (`HasType μ …`), and
  `Π` carries its binder degree (`Π_r^{d₁}`).  Depends on `RedWitness` from
  `Syntax.lean`.
-/
import LeanProof.QCDTT.Reduction

namespace QCDTT
namespace InternalInterval

/-! ## Directed endpoints of 𝕀₊ -/

inductive DirEnd where
  | i0
  | i1
deriving DecidableEq, Repr

/-- Face scale: `0` contributes budget `0`, `1` contributes the full `Δ`. -/
def DirEnd.scale : DirEnd → Nat → Nat
  | .i0, _ => 0
  | .i1, Δ => Δ

theorem Bidegree.shift_end_zero (d : Bidegree) (Δ : Nat) :
    Bidegree.shift (DirEnd.scale .i0 Δ) d = d := by
  simp [DirEnd.scale, Bidegree.shift_def]

theorem Bidegree.shift_end_one (d : Bidegree) (Δ : Nat) :
    Bidegree.shift (DirEnd.scale .i1 Δ) d = Bidegree.shift Δ d := by
  simp [DirEnd.scale]

/-- Interval context: entry `k` stores phase budget `Δ_k` of `i_k :_{Δ_k} 𝕀₊`. -/
abbrev ICtx := List Nat

/-- Term-context binder extension (De Bruijn cons). -/
def Ctx.extend (Γ : Ctx) (r : Nat) (A : Ty) (d : Bidegree) : Ctx :=
  ⟨r, A, d⟩ :: Γ

/-! ## Single-body interval terms -/

/--
Open cubical term over a single directed interval variable `i :_Δ 𝕀₊`.
-/
inductive ITerm : Type where
  | pure (t : Term) : ITerm
  | stepCell (t0 t1 : Term) (Δ : Nat) : ITerm
  | lam (r : Nat) (bd1 : Bidegree) (A : Ty) (body : ITerm) : ITerm
  /-- Application with its self-describing annotation `da`. -/
  | appL (f : ITerm) (r : Nat) (da : Bidegree) (a : Term) : ITerm
  | pair (p q : ITerm) : ITerm
  | tick (k : Nat) (e : ITerm) : ITerm

/-- Syntactic face substitution `e[ε/i]`. -/
def ITerm.evalFace : ITerm → DirEnd → Term
  | .pure t, _ => t
  | .stepCell t0 _t1 _, .i0 => t0
  | .stepCell _t0 t1 _, .i1 => t1
  | .lam r d1 A body, ε => .lam r d1 A (body.evalFace ε)
  | .appL f r da a, ε => .app r da (f.evalFace ε) a
  | .pair p q, ε => .pair (p.evalFace ε) (q.evalFace ε)
  | .tick k e, ε => .tick k (e.evalFace ε)

/-! ## Interval-in-context typing `Γ; i :_Δ 𝕀₊ ⊢_μ e : A @ d` -/

inductive HasIType : Mode → Ctx → Nat → ITerm → Ty → Bidegree → Prop where
  | pure {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
      (ht : HasType μ Γ t A d) :
      HasIType μ Γ 0 (.pure t) A d
  | stepCell {μ : Mode} {Γ : Ctx} {t0 t1 : Term} {A : Ty} {d : Bidegree} {Δ : Nat}
      (ht0 : HasType μ Γ t0 A d)
      (ht1 : HasType μ Γ t1 A (Bidegree.shift Δ d))
      (hΔ : Δ ≤ d.pos)
      (hw : RedWitness t0 d t1 (Bidegree.shift Δ d) Δ) :
      HasIType μ Γ Δ (.stepCell t0 t1 Δ) A d
  /-- `λ`: the body is typed at `d₂ + r·d₁` (as in `HasType.lam`). -/
  | lam {μ : Mode} {Γ : Ctx} {r : Nat} {A B : Ty} {body : ITerm} {d1 d2 : Bidegree}
      {Δ : Nat}
      (hA : Ty.Closed A)
      (hb : HasIType μ (Ctx.extend Γ r A d1) Δ body B (d2 + r * d1))
      (hΔ : Δ ≤ d2.pos) :
      HasIType μ Γ Δ (.lam r d1 A body) (.pi r d1 A B) d2
  | appL {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {r : Nat} {A B : Ty} {f : ITerm} {a : Term}
      {d1 d2 : Bidegree} {Δ Δa : Nat}
      (hf : HasIType μ Γ₁ Δ f (.pi r d1 A B) d2)
      (ha : HasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δa d1))
      (hadd : CtxAddMul Γ₁ Γ₂ Γ r)
      (hz : r = 0 → Ctx.isZero Γ₂)
      (hΔa : Δa ≤ d1.pos)
      (hΔ : Δ ≤ d2.pos)
      (hB : Ty.Closed B) :
      HasIType μ Γ Δ (.appL f r (Bidegree.shift Δa d1) a) B
        (d2 + rhat r * Bidegree.shift Δa d1 + Bidegree.onePos)
  | pair {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q : ITerm}
      {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
      (hp : HasIType μ Γ₁ Δ1 p A d1)
      (hq : HasIType μ Γ₂ Δ2 q B d2)
      (hadd : CtxAdd Γ₁ Γ₂ Γ)
      (h1 : Δ1 ≤ d1.pos)
      (h2 : Δ2 ≤ d2.pos) :
      HasIType μ Γ (Δ1 + Δ2) (.pair p q) (.tensor A B) (d1 + d2)
  | tick {μ : Mode} {Γ : Ctx} {k Δ : Nat} {e : ITerm} {A : Ty} {d : Bidegree}
      (he : HasIType μ Γ Δ e A d)
      (hΔ : Δ ≤ d.pos) :
      HasIType μ Γ Δ (.tick k e) A ⟨d.pos, d.neg + k⟩

theorem HasIType.delta_le_pos {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree} (h : HasIType μ Γ Δ e A d) : Δ ≤ d.pos := by
  induction h with
  | pure => exact Nat.zero_le _
  | stepCell _ _ hΔ _ => exact hΔ
  | lam _ _ hΔ _ => exact hΔ
  | appL _ _ _ _ _ hΔ _ _ =>
      simp only [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def,
        Bidegree.shift_def]
      omega
  | pair _ _ _ h1 h2 _ _ =>
      simpa [Bidegree.add_def] using Nat.add_le_add h1 h2
  | tick _ hΔ _ => exact hΔ

/-- Face `i = 0`: recovers the source typing at base degree `d`. -/
theorem HasIType.evalFace_i0_typed {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree} (h : HasIType μ Γ Δ e A d) :
    HasType μ Γ (e.evalFace .i0) A d := by
  induction h with
  | pure ht => exact ht
  | stepCell ht0 _ _ _ => exact ht0
  | lam hA _ _ ih => exact HasType.lam _ _ _ _ _ _ _ _ hA ih
  | appL _ ha hadd hz hΔa _ hB ih =>
      exact HasType.app _ _ _ _ _ _ _ _ _ _ _ _ ih ha hadd hz hΔa hB
  | pair _ _ hadd _ _ ihp ihq =>
      exact HasType.pair _ _ _ _ _ _ _ _ _ _ ihp ihq hadd
  | tick _ _ ih =>
      exact HasType.tick _ _ _ _ _ _ ih

/-- Face `i = 1`: recovers the target typing at shifted degree `𝒮_Δ(d)`. -/
theorem HasIType.evalFace_i1_typed {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree} (h : HasIType μ Γ Δ e A d) :
    HasType μ Γ (e.evalFace .i1) A (Bidegree.shift Δ d) := by
  induction h with
  | pure ht => simpa [ITerm.evalFace, Bidegree.shift_def] using ht
  | stepCell _ ht1 _ _ => exact ht1
  | lam hA _ hΔ ih =>
      rename_i Γ' r A' B' body d1 d2 Δ' _
      show HasType μ Γ' (.lam r d1 A' (body.evalFace .i1)) (.pi r d1 A' B')
        (Bidegree.shift Δ' d2)
      refine HasType.lam μ Γ' r A' B' _ d1 _ hA ?_
      have e1 : Bidegree.shift Δ' d2 + r * d1 = Bidegree.shift Δ' (d2 + r * d1) :=
        Bidegree.shift_add_left Δ' d2 (r * d1) hΔ
      rw [e1]
      exact ih
  | appL _ ha hadd hz hΔa hΔ hB ih =>
      rename_i Γ₁ Γ₂ Γ' r A' B' f a d1 d2 Δ' Δa _
      show HasType μ Γ' (.app r (Bidegree.shift Δa d1) (f.evalFace .i1) a) B'
        (Bidegree.shift Δ' (d2 + rhat r * Bidegree.shift Δa d1 + Bidegree.onePos))
      have hface := HasType.app μ Γ₁ Γ₂ Γ' r A' B' (f.evalFace .i1) a d1
        (Bidegree.shift Δ' d2) Δa ih ha hadd hz hΔa hB
      have hshift :
          Bidegree.shift Δ' d2 + rhat r * Bidegree.shift Δa d1 + Bidegree.onePos =
            Bidegree.shift Δ' (d2 + rhat r * Bidegree.shift Δa d1 + Bidegree.onePos) := by
        simpa [Bidegree.add_assoc] using
          (Bidegree.shift_add_left Δ' d2
            (rhat r * Bidegree.shift Δa d1 + Bidegree.onePos) hΔ)
      rw [← hshift]
      exact hface
  | pair _ _ hadd h1 h2 ihp ihq =>
      rename_i Γ₁ Γ₂ Γ' A' B' p q d1 d2 Δ1 Δ2 _ _
      show HasType μ Γ' (.pair (p.evalFace .i1) (q.evalFace .i1)) (.tensor A' B')
        (Bidegree.shift (Δ1 + Δ2) (d1 + d2))
      have hface := HasType.pair μ Γ₁ Γ₂ Γ' A' B' (p.evalFace .i1) (q.evalFace .i1)
        (Bidegree.shift Δ1 d1) (Bidegree.shift Δ2 d2) ihp ihq hadd
      rw [← Bidegree.shift_add_parallel Δ1 Δ2 d1 d2 h1 h2]
      exact hface
  | tick _ hΔ ih =>
      rename_i Γ' k Δ' e' A' d' _
      show HasType μ Γ' (.tick k (e'.evalFace .i1)) A'
        (Bidegree.shift Δ' ⟨d'.pos, d'.neg + k⟩)
      have htk := HasType.tick μ Γ' (e'.evalFace .i1) A' (Bidegree.shift Δ' d') k ih
      have heq :
          (⟨(Bidegree.shift Δ' d').pos, (Bidegree.shift Δ' d').neg + k⟩ : Bidegree) =
            Bidegree.shift Δ' ⟨d'.pos, d'.neg + k⟩ := by
        simp [Bidegree.shift_def]; omega
      rw [← heq]
      exact htk

/-! ## Internal abstraction, β/η, directed funext -/

/-- Package a single-body interval term as a boundary `iLam`. -/
def iAbs (Δ : Nat) (e : ITerm) : Term :=
  .iLam Δ (e.evalFace .i0) (e.evalFace .i1)

/-- Extract witness from `pure` / `stepCell` (compound forms take an explicit `hw`). -/
theorem HasIType.redWitness_pure {t : Term} {d : Bidegree} :
    RedWitness ((ITerm.pure t).evalFace .i0) d ((ITerm.pure t).evalFace .i1)
      (Bidegree.shift 0 d) 0 := by
  simpa [ITerm.evalFace, Bidegree.shift_def] using RedWitness.refl t d

theorem HasIType.redWitness_stepCell {t0 t1 : Term} {d : Bidegree} {Δ : Nat}
    (hw : RedWitness t0 d t1 (Bidegree.shift Δ d) Δ) :
    RedWitness ((ITerm.stepCell t0 t1 Δ).evalFace .i0) d
      ((ITerm.stepCell t0 t1 Δ).evalFace .i1) (Bidegree.shift Δ d) Δ := by
  simpa [ITerm.evalFace] using hw

theorem iAbs_typed {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty} {d : Bidegree}
    (h : HasIType μ Γ Δ e A d)
    (hA : Ty.Closed A)
    (hc0 : Term.Closed (e.evalFace .i0))
    (hc1 : Term.Closed (e.evalFace .i1))
    (hw : RedWitness (e.evalFace .i0) d (e.evalFace .i1) (Bidegree.shift Δ d) Δ) :
    HasType μ Γ (iAbs Δ e)
      (.iPath Δ A (e.evalFace .i0) (e.evalFace .i1)) d :=
  HasType.iLam μ Γ Δ A (e.evalFace .i0) (e.evalFace .i1) d
    (HasIType.delta_le_pos h) hA hc0 hc1
    (HasIType.evalFace_i0_typed h)
    (HasIType.evalFace_i1_typed h)
    hw

theorem iAbs_eta (t0 t1 : Term) (Δ : Nat) :
    iAbs Δ (.stepCell t0 t1 Δ) = .iLam Δ t0 t1 :=
  rfl

theorem iAbs_beta0 (Δ : Nat) (e : ITerm) (d : Bidegree)
    (hpos : 1 ≤ (d + Bidegree.onePos).pos) :
    Step (.iApp0 (iAbs Δ e)) (d + Bidegree.onePos)
      (.tick 1 (e.evalFace .i0))
      (Bidegree.shift 1 (d + Bidegree.onePos)) := by
  simpa [iAbs] using Step.iBeta0 Δ (e.evalFace .i0) (e.evalFace .i1) d hpos

theorem iAbs_beta1 (Δ : Nat) (e : ITerm) (d : Bidegree)
    (hΔ : Δ ≤ d.pos)
    (hpos : 1 ≤ (Bidegree.shift Δ d + Bidegree.onePos).pos) :
    Step (.iApp1 (iAbs Δ e)) (Bidegree.shift Δ d + Bidegree.onePos)
      (.tick 1 (e.evalFace .i1))
      (Bidegree.shift 1 (Bidegree.shift Δ d + Bidegree.onePos)) := by
  simpa [iAbs] using Step.iBeta1 Δ (e.evalFace .i0) (e.evalFace .i1) d hΔ hpos

/--
Directed function extensionality: a pointwise directed homotopy
`Γ, x :_r A @ d₁; i :_Δ 𝕀₊ ⊢ body : B @ d₂ + r·d₁` induces an internal path
between `λx. body[0/i]` and `λx. body[1/i]` at degree `d₂`.
-/
theorem dirFunExt_typed {μ : Mode} {Γ : Ctx} {r Δ : Nat} {A B : Ty} {body : ITerm}
    {d1 d2 : Bidegree}
    (hA : Ty.Closed A)
    (hB : Ty.Closed B)
    (hb : HasIType μ (Ctx.extend Γ r A d1) Δ body B (d2 + r * d1))
    (hΔ : Δ ≤ d2.pos)
    (hc0 : Term.Closed (.lam r d1 A (body.evalFace .i0)))
    (hc1 : Term.Closed (.lam r d1 A (body.evalFace .i1)))
    (hw : RedWitness
      (.lam r d1 A (body.evalFace .i0)) d2
      (.lam r d1 A (body.evalFace .i1)) (Bidegree.shift Δ d2) Δ) :
    HasType μ Γ (iAbs Δ (.lam r d1 A body))
      (.iPath Δ (.pi r d1 A B)
        (.lam r d1 A (body.evalFace .i0))
        (.lam r d1 A (body.evalFace .i1)))
      d2 := by
  have hLam : HasIType μ Γ Δ (.lam r d1 A body) (.pi r d1 A B) d2 :=
    HasIType.lam hA hb hΔ
  simpa [iAbs, ITerm.evalFace] using
    iAbs_typed hLam (Ty.closed_pi hA hB) hc0 hc1 (by simpa [ITerm.evalFace] using hw)

/-! ## Two-variable matrix cubes and interval exchange -/

/--
Atomic 2-cube with faces arranged as
```
t00 --[Δ₂]--> t01
 |             |
[Δ₁]         [Δ₁]
 |             |
t10 --[Δ₂]--> t11
```
-/
structure ICube2 where
  t00 : Term
  t01 : Term
  t10 : Term
  t11 : Term
  Δ1 : Nat
  Δ2 : Nat

def ICube2.evalFace2 (c : ICube2) : DirEnd → DirEnd → Term
  | .i0, .i0 => c.t00
  | .i0, .i1 => c.t01
  | .i1, .i0 => c.t10
  | .i1, .i1 => c.t11

/-- Swap axes `(i :_Δ₁, j :_Δ₂) ↦ (j :_Δ₂, i :_Δ₁)`. -/
def ICube2.swapAxes (c : ICube2) : ICube2 where
  t00 := c.t00
  t01 := c.t10
  t10 := c.t01
  t11 := c.t11
  Δ1 := c.Δ2
  Δ2 := c.Δ1

theorem ICube2.evalFace2_swap (c : ICube2) (εi εj : DirEnd) :
    (c.swapAxes).evalFace2 εj εi = c.evalFace2 εi εj := by
  cases εi <;> cases εj <;> rfl

theorem ICube2.evalFace2_i1_i1_swap (c : ICube2) :
    (c.swapAxes).evalFace2 .i1 .i1 = c.evalFace2 .i1 .i1 :=
  ICube2.evalFace2_swap c .i1 .i1

/-- Residual phase after both axes (order-independent via `shift_shift'`). -/
theorem iExchange_shift (d : Bidegree) (Δ1 Δ2 : Nat) :
    Bidegree.shift Δ2 (Bidegree.shift Δ1 d) =
      Bidegree.shift Δ1 (Bidegree.shift Δ2 d) ∧
    Bidegree.shift Δ2 (Bidegree.shift Δ1 d) =
      Bidegree.shift (Δ1 + Δ2) d := by
  refine ⟨?_, Bidegree.shift_shift' Δ1 Δ2 d⟩
  calc
    Bidegree.shift Δ2 (Bidegree.shift Δ1 d)
        = Bidegree.shift (Δ1 + Δ2) d := Bidegree.shift_shift' Δ1 Δ2 d
    _ = Bidegree.shift (Δ2 + Δ1) d := by simp [Nat.add_comm]
    _ = Bidegree.shift Δ1 (Bidegree.shift Δ2 d) := (Bidegree.shift_shift' Δ2 Δ1 d).symm

theorem iExchange_face11_shift (c : ICube2) (d : Bidegree) :
    Bidegree.shift (DirEnd.scale .i1 c.Δ1 + DirEnd.scale .i1 c.Δ2) d =
      Bidegree.shift (c.Δ1 + c.Δ2) d := by
  simp [DirEnd.scale]

end InternalInterval
end QCDTT
