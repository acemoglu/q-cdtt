/-
  Dependent transport and directed path induction examples.
-/
import LeanProof.QCDTT.DReduction

namespace QCDTT

theorem dependent_transport_example
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A : Ty} {p q phi u : Term}
    {dp dq : Nat} {bdφ bdu : Bidegree}
    (hB : Ty.Scoped (Γ.length + 1)
      (.hom 1 (Ty.shift 0 A) (Term.shift 0 p) (.var 0)))
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hphi : DHasType μ Γ₁ phi (.hom 1 A p q) bdφ)
    (hu : DHasType μ Γ₂ u (.hom 1 A p p) bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ (.transport phi u) (.hom 1 A p q)
      (bdφ + bdu + Bidegree.onePos) := by
  have hu' : DHasType μ Γ₂ u
      (Ty.subst0 p (.hom 1 (Ty.shift 0 A) (Term.shift 0 p) (.var 0))) bdu := by
    simpa [Ty.subst0, Ty.subst, Term.subst, Ty.subst_shift_cancel,
      Term.subst_shift_cancel] using hu
  have h := DHasType.transport μ Γ₁ Γ₂ Γ A
      (.hom 1 (Ty.shift 0 A) (Term.shift 0 p) (.var 0))
      p q phi u dp dq bdφ bdu hB hp hq hpol hphi hu' hadd
  simpa [Ty.subst0, Ty.subst, Term.subst, Ty.subst_shift_cancel,
    Term.subst_shift_cancel] using h

/-- Dependent β: `(λx. ⟨x, x⟩) c` steps to a contractum of type `iPath₀(A, c, c)`. -/
theorem Ex.dep_beta_migrates :
    Step (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.iLam 0 (.var 0) (.var 0))) Ex.c)
      (Ex.d00 + rhat 1 * Ex.d01 + Bidegree.onePos)
      (.tick (tickAmount 1 Ex.d01) (.iLam 0 Ex.c Ex.c))
      (Bidegree.shift (deltaBeta 1 Ex.d01) (Ex.d00 + rhat 1 * Ex.d01 + Bidegree.onePos)) ∧
    DHasType Mode.runtime [] (.tick (tickAmount 1 Ex.d01) (.iLam 0 Ex.c Ex.c))
      (.iPath 0 Ex.A Ex.c Ex.c)
      (Bidegree.shift (deltaBeta 1 Ex.d01) (Ex.d00 + rhat 1 * Ex.d01 + Bidegree.onePos)) := by
  have ht : DHasType Mode.runtime [⟨1, Ex.A, Ex.d01⟩] (.iLam 0 (.var 0) (.var 0))
      (.iPath 0 Ex.A (.var 0) (.var 0)) (Ex.d00 + 1 * Ex.d01) := by
    simpa [Ex.Γcube, Ex.d00, Ex.d01, Bidegree.add_def, Bidegree.smul_def] using
      Ex.open_iPath_typed
  have h := DHasType.subject_migration_beta_step (bd1 := Ex.d01) ht Ex.c_typed
    (fun _ => Ex.c_typed.toErased) (CtxAddMul.nil 1)
  simpa [Term.subst0, Ty.subst0, Ty.subst, Term.subst, Ex.A] using h

/-- The motive mentions both `y` and `z`, which needs a neutral cell. -/
theorem dependent_dirJ_neutral_example
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q d phi : Term}
    {dp dq : Nat} {bdd : Bidegree}
    (hk : 1 ≤ k)
    (hP : Ty.Scoped (Γ.length + 2)
      (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 0)))
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hd : DHasType μ Γ₁ d
      (Ty.subst2 p (.refl k p)
        (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 0))) bdd)
    (hphi : DHasType μ Γ₂ phi (.hom k A p q) ⟨0, 0⟩)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ
      (.dirJ (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 0)) d phi)
      (Ty.subst2 q phi
        (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 0)))
      (bdd + ⟨0, 0⟩ + Bidegree.onePos) :=
  DHasType.dirJ μ Γ₁ Γ₂ Γ k A
    (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 0))
    p q d phi dp dq bdd ⟨0, 0⟩ hk hP hp hq hpol hd hphi hadd
    (fun h => absurd rfl h)

theorem dependent_dirJ_active_example
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A : Ty} {p q d phi : Term}
    {dp dq : Nat} {bdd bdφ : Bidegree}
    (hk : 1 ≤ k) (hactive : 1 ≤ bdφ.pos)
    (hP : Ty.Scoped (Γ.length + 2)
      (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 1)))
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hd : DHasType μ Γ₁ d
      (Ty.subst2 p (.refl k p)
        (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 1))) bdd)
    (hphi : DHasType μ Γ₂ phi (.hom k A p q) bdφ)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    DHasType μ Γ
      (.dirJ (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 1)) d phi)
      (Ty.subst2 q phi
        (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 1)))
      (bdd + bdφ + Bidegree.onePos) :=
  DHasType.dirJ μ Γ₁ Γ₂ Γ k A
    (.hom 1 (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (.var 1))
    p q d phi dp dq bdd bdφ hk hP hp hq hpol hd hphi hadd
    (fun _ => by
      have h := Ty.occurs_shift 0 0 (Ty.shift 0 A)
      simp only [Nat.lt_irrefl, if_false, if_true] at h
      simp [Ty.Occurs, Ty.occurs, Term.occurs, h])

end QCDTT
