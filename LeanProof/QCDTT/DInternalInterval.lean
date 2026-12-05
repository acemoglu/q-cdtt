/-
  Dependent internal directed interval calculus.

  `HasDIType` is the interval-in-context typing over `DHasType`. Π-codomains may be
  open (Π-guard), the application concludes `B[a/x]`, and `iAbs` endpoints may be open
  terms (`DHasType.iLam` has no closedness premise).
-/
import LeanProof.QCDTT.DReductionRules
import LeanProof.QCDTT.InternalInterval

namespace QCDTT
namespace InternalInterval

inductive HasDIType : Mode → Ctx → Nat → ITerm → Ty → Bidegree → Prop where
  | pure {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
      (ht : DHasType μ Γ t A d) :
      HasDIType μ Γ 0 (.pure t) A d
  | stepCell {μ : Mode} {Γ : Ctx} {t0 t1 : Term} {A : Ty} {d : Bidegree} {Δ : Nat}
      (ht0 : DHasType μ Γ t0 A d)
      (ht1 : DHasType μ Γ t1 A (Bidegree.shift Δ d))
      (hΔ : Δ ≤ d.pos)
      (hw : RedWitness t0 d t1 (Bidegree.shift Δ d) Δ) :
      HasDIType μ Γ Δ (.stepCell t0 t1 Δ) A d
  /-- `λ`: the body is typed at `d₂ + r·d₁`, with the dependent Π-guard. -/
  | lam {μ : Mode} {Γ : Ctx} {r : Nat} {A B : Ty} {body : ITerm} {d1 d2 : Bidegree}
      {Δ : Nat}
      (hA : Ty.Scoped Γ.length A)
      (hb : HasDIType μ (Ctx.extend Γ r A d1) Δ body B (d2 + r * d1))
      (hΔ : Δ ≤ d2.pos)
      (hg : 1 ≤ d1.pos → ¬ Ty.Occurs 0 B) :
      HasDIType μ Γ Δ (.lam r d1 A body) (.pi r d1 A B) d2
  | appL {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {r : Nat} {A B : Ty} {f : ITerm} {a : Term}
      {d1 d2 : Bidegree} {Δ Δa : Nat}
      (hf : HasDIType μ Γ₁ Δ f (.pi r d1 A B) d2)
      (ha : DHasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δa d1))
      (hadd : CtxAddMul Γ₁ Γ₂ Γ r)
      (hz : r = 0 → Ctx.isZero Γ₂)
      (hΔa : Δa ≤ d1.pos)
      (hΔ : Δ ≤ d2.pos)
      (hg : 1 ≤ d1.pos → ¬ Ty.Occurs 0 B) :
      HasDIType μ Γ Δ (.appL f r (Bidegree.shift Δa d1) a) (Ty.subst0 a B)
        (d2 + rhat r * Bidegree.shift Δa d1 + Bidegree.onePos)
  | pair {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q : ITerm}
      {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
      (hp : HasDIType μ Γ₁ Δ1 p A d1)
      (hq : HasDIType μ Γ₂ Δ2 q B d2)
      (hadd : CtxAdd Γ₁ Γ₂ Γ)
      (h1 : Δ1 ≤ d1.pos)
      (h2 : Δ2 ≤ d2.pos) :
      HasDIType μ Γ (Δ1 + Δ2) (.pair p q) (.tensor A B) (d1 + d2)
  | tick {μ : Mode} {Γ : Ctx} {k Δ : Nat} {e : ITerm} {A : Ty} {d : Bidegree}
      (he : HasDIType μ Γ Δ e A d)
      (hΔ : Δ ≤ d.pos) :
      HasDIType μ Γ Δ (.tick k e) A ⟨d.pos, d.neg + k⟩

theorem HasDIType.delta_le_pos {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree} (h : HasDIType μ Γ Δ e A d) : Δ ≤ d.pos := by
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
theorem HasDIType.evalFace_i0_typed {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree} (h : HasDIType μ Γ Δ e A d) :
    DHasType μ Γ (e.evalFace .i0) A d := by
  induction h with
  | pure ht => exact ht
  | stepCell ht0 _ _ _ => exact ht0
  | lam hA _ _ hg ih => exact DHasType.lam _ _ _ _ _ _ _ _ hA ih hg
  | appL _ ha hadd hz hΔa _ hg ih =>
      exact DHasType.app _ _ _ _ _ _ _ _ _ _ _ _ ih ha hadd hz hΔa hg
  | pair _ _ hadd _ _ ihp ihq =>
      exact DHasType.pair _ _ _ _ _ _ _ _ _ _ ihp ihq hadd
  | tick _ _ ih =>
      exact DHasType.tick _ _ _ _ _ _ ih

/-- Face `i = 1`: recovers the target typing at shifted degree `𝒮_Δ(d)`. -/
theorem HasDIType.evalFace_i1_typed {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree} (h : HasDIType μ Γ Δ e A d) :
    DHasType μ Γ (e.evalFace .i1) A (Bidegree.shift Δ d) := by
  induction h with
  | pure ht => simpa [ITerm.evalFace, Bidegree.shift_def] using ht
  | stepCell _ ht1 _ _ => exact ht1
  | lam hA _ hΔ hg ih =>
      rename_i Γ' r A' B' body d1 d2 Δ' _
      show DHasType μ Γ' (.lam r d1 A' (body.evalFace .i1)) (.pi r d1 A' B')
        (Bidegree.shift Δ' d2)
      refine DHasType.lam μ Γ' r A' B' _ d1 _ hA ?_ hg
      have e1 : Bidegree.shift Δ' d2 + r * d1 = Bidegree.shift Δ' (d2 + r * d1) :=
        Bidegree.shift_add_left Δ' d2 (r * d1) hΔ
      rw [e1]
      exact ih
  | appL _ ha hadd hz hΔa hΔ hg ih =>
      rename_i Γ₁ Γ₂ Γ' r A' B' f a d1 d2 Δ' Δa _
      show DHasType μ Γ' (.app r (Bidegree.shift Δa d1) (f.evalFace .i1) a)
        (Ty.subst0 a B')
        (Bidegree.shift Δ' (d2 + rhat r * Bidegree.shift Δa d1 + Bidegree.onePos))
      have hface := DHasType.app μ Γ₁ Γ₂ Γ' r A' B' (f.evalFace .i1) a d1
        (Bidegree.shift Δ' d2) Δa ih ha hadd hz hΔa hg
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
      show DHasType μ Γ' (.pair (p.evalFace .i1) (q.evalFace .i1)) (.tensor A' B')
        (Bidegree.shift (Δ1 + Δ2) (d1 + d2))
      have hface := DHasType.pair μ Γ₁ Γ₂ Γ' A' B' (p.evalFace .i1) (q.evalFace .i1)
        (Bidegree.shift Δ1 d1) (Bidegree.shift Δ2 d2) ihp ihq hadd
      rw [← Bidegree.shift_add_parallel Δ1 Δ2 d1 d2 h1 h2]
      exact hface
  | tick _ hΔ ih =>
      rename_i Γ' k Δ' e' A' d' _
      show DHasType μ Γ' (.tick k (e'.evalFace .i1)) A'
        (Bidegree.shift Δ' ⟨d'.pos, d'.neg + k⟩)
      have htk := DHasType.tick μ Γ' (e'.evalFace .i1) A' (Bidegree.shift Δ' d') k ih
      have heq :
          (⟨(Bidegree.shift Δ' d').pos, (Bidegree.shift Δ' d').neg + k⟩ : Bidegree) =
            Bidegree.shift Δ' ⟨d'.pos, d'.neg + k⟩ := by
        simp [Bidegree.shift_def]; omega
      rw [← heq]
      exact htk

/-- The `iLam` boundary is typed with open endpoints: no closedness premise. -/
theorem iAbs_typed_dep {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm} {A : Ty}
    {d : Bidegree}
    (h : HasDIType μ Γ Δ e A d)
    (hA : Ty.Scoped Γ.length A)
    (hw : RedWitness (e.evalFace .i0) d (e.evalFace .i1) (Bidegree.shift Δ d) Δ) :
    DHasType μ Γ (iAbs Δ e)
      (.iPath Δ A (e.evalFace .i0) (e.evalFace .i1)) d :=
  DHasType.iLam μ Γ Δ A (e.evalFace .i0) (e.evalFace .i1) d
    (HasDIType.delta_le_pos h) hA
    (HasDIType.evalFace_i0_typed h)
    (HasDIType.evalFace_i1_typed h)
    hw

/--
Dependent directed function extensionality. The codomain `B` may be open (scoped under
the binder) and the endpoints are not required to be closed.
-/
theorem dirFunExt_typed_dep {μ : Mode} {Γ : Ctx} {r Δ : Nat} {A B : Ty} {body : ITerm}
    {d1 d2 : Bidegree}
    (hA : Ty.Scoped Γ.length A)
    (hB : Ty.Scoped (Γ.length + 1) B)
    (hg : 1 ≤ d1.pos → ¬ Ty.Occurs 0 B)
    (hb : HasDIType μ (Ctx.extend Γ r A d1) Δ body B (d2 + r * d1))
    (hΔ : Δ ≤ d2.pos)
    (hw : RedWitness
      (.lam r d1 A (body.evalFace .i0)) d2
      (.lam r d1 A (body.evalFace .i1)) (Bidegree.shift Δ d2) Δ) :
    DHasType μ Γ (iAbs Δ (.lam r d1 A body))
      (.iPath Δ (.pi r d1 A B)
        (.lam r d1 A (body.evalFace .i0))
        (.lam r d1 A (body.evalFace .i1)))
      d2 := by
  have hLam : HasDIType μ Γ Δ (.lam r d1 A body) (.pi r d1 A B) d2 :=
    HasDIType.lam hA hb hΔ hg
  simpa [iAbs, ITerm.evalFace] using
    iAbs_typed_dep hLam ⟨hA, hB⟩ (by simpa [ITerm.evalFace] using hw)

end InternalInterval
end QCDTT
