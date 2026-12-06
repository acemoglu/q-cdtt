/-
  Q-CDTT — Mode-indexed bidegree typing (closed-motive fragment).

  `HasType μ Γ t A d`

  * `μ : Mode` — `runtime` / `erased`.  `Var-Zero` is the only rule that is
    exclusive to `erased`; every other rule is mode-polymorphic.
  * `Var`      : `Γ(i) = (x :_1 A @ d_x)  ⟹  Γ ⊢ x : A @ d_x`   (declared degree).
  * `Var-Zero` : `μ = erased`, `Γ` zeroed, `Γ(i) = (x :_0 A @ d_x)`, `d_x⁺ = 0`
                 ⟹  `x : A @ ⟨0, d_x⁻⟩`.
  * `Lam`      : `Γ, x :_r A @ d₁ ⊢ t : B @ d₂ + r·d₁  ⟹  Γ ⊢ λ t : Π_r^{d₁} A.B @ d₂`.
  * `Pi-Elim`  : `Γ₁ ⊕ r•Γ₂ = Γ` (`CtxAddMul`, **raw** `r`), side condition
                 `r = 0 → Γ₂` zeroed, argument at the shifted degree
                 `𝒮_Δ(d₁)` (`Δ ≤ d₁⁺`), bill `d₂ + r̂·𝒮_Δ(d₁) + ⟨1,0⟩`, and the
                 term is the self-describing `app r (𝒮_Δ d₁) f a`.

  ### Fragment convention (non-dependent / "closed types")

  Types occurring in contexts, in `λ`-annotations, in `iPath` endpoints and in
  `Hom` carriers/endpoints are *closed* (`Ty.Closed`, `Term.Closed`: no free
  variables).  This makes `Ty.subst` the identity on every type that can occur
  in a judgment, so that graded open substitution (`ParallelSubst.lean`) needs
  no type-level substitution.  Dependent Π/iPath/Hom over open endpoints is
  developed in `DTyping.lean`.
-/
import LeanProof.QCDTT.Syntax
import LeanProof.QCDTT.Scoped

namespace QCDTT

/-! ## Closed fragment -/

mutual
def Ty.closedAt (n : Nat) : Ty → Bool
  | .univ _ => true
  | .base _ => true
  | .pi _ _ A B => Ty.closedAt n A && Ty.closedAt n B
  | .tensor A B => Ty.closedAt n A && Ty.closedAt n B
  | .iPath _ A t0 t1 => Ty.closedAt n A && Term.closedAt n t0 && Term.closedAt n t1
  | .hom _ A p q => Ty.closedAt n A && Term.closedAt n p && Term.closedAt n q

def Term.closedAt (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .const _ => true
  | .lam _ _ A t => Ty.closedAt n A && Term.closedAt (n + 1) t
  | .app _ _ f a => Term.closedAt n f && Term.closedAt n a
  | .pair a b => Term.closedAt n a && Term.closedAt n b
  | .letPair u b => Term.closedAt n u && Term.closedAt (n + 2) b
  | .tick _ t => Term.closedAt n t
  | .iLam _ t0 t1 => Term.closedAt n t0 && Term.closedAt n t1
  | .iApp0 e => Term.closedAt n e
  | .iApp1 e => Term.closedAt n e
  | .cell _ A p q _ => Ty.closedAt n A && Term.closedAt n p && Term.closedAt n q
  | .refl _ p => Term.closedAt n p
  | .comp _ phi1 phi2 => Term.closedAt n phi1 && Term.closedAt n phi2
  | .inv _ phi => Term.closedAt n phi
  | .whiskerL _ f alpha => Term.closedAt n f && Term.closedAt n alpha
  | .whiskerR _ alpha f => Term.closedAt n alpha && Term.closedAt n f
  | .hcomp2 alpha psi => Term.closedAt n alpha && Term.closedAt n psi
  | .assocCell _ phi1 phi2 phi3 =>
      Term.closedAt n phi1 && Term.closedAt n phi2 && Term.closedAt n phi3
  | .interchangeCell a1 a2 b1 b2 =>
      Term.closedAt n a1 && Term.closedAt n a2 && Term.closedAt n b1 && Term.closedAt n b2
  | .pentagonCell _ phi1 phi2 phi3 phi4 =>
      Term.closedAt n phi1 && Term.closedAt n phi2 &&
        Term.closedAt n phi3 && Term.closedAt n phi4
  | .diamond3 sL sR => Term.closedAt n sL && Term.closedAt n sR
  | .zamolodchikovCell sL sR => Term.closedAt n sL && Term.closedAt n sR
  | .graySwap psi1 psi2 => Term.closedAt n psi1 && Term.closedAt n psi2
  | .transport phi u => Term.closedAt n phi && Term.closedAt n u
  | .dirJ P d phi => Ty.closedAt (n + 2) P && Term.closedAt n d && Term.closedAt n phi
end

/-- No free variables at all. -/
abbrev Ty.Closed (A : Ty) : Prop := Ty.closedAt 0 A = true
abbrev Term.Closed (t : Term) : Prop := Term.closedAt 0 t = true

-- `closedAt` lives here; `Scoped` lives in `Scoped.lean`. The implication is
-- one way: `Π` codomains are not opened by `closedAt`.

mutual

theorem Ty.closedAt_imp_scoped (A : Ty) (n : Nat) (h : Ty.closedAt n A = true) :
    Ty.Scoped n A := by
  cases A with
  | univ _ => trivial
  | base _ => trivial
  | pi _ _ A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped A n h.1,
        Ty.scoped_mono B (Nat.le_succ n) (Ty.closedAt_imp_scoped B n h.2)⟩
  | tensor A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped A n h.1, Ty.closedAt_imp_scoped B n h.2⟩
  | iPath _ A t0 t1 =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped A n h.1.1, Term.closedAt_imp_scoped t0 n h.1.2,
        Term.closedAt_imp_scoped t1 n h.2⟩
  | hom _ A p q =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped A n h.1.1, Term.closedAt_imp_scoped p n h.1.2,
        Term.closedAt_imp_scoped q n h.2⟩

theorem Term.closedAt_imp_scoped (t : Term) (n : Nat) (h : Term.closedAt n t = true) :
    Term.Scoped n t := by
  cases t with
  | var i =>
      simpa [Term.closedAt, Term.Scoped] using h
  | const _ => trivial
  | lam _ _ A body =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped A n h.1, Term.closedAt_imp_scoped body (n + 1) h.2⟩
  | app _ _ f a =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped f n h.1, Term.closedAt_imp_scoped a n h.2⟩
  | pair a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped a n h.1, Term.closedAt_imp_scoped b n h.2⟩
  | letPair u b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped u n h.1, Term.closedAt_imp_scoped b (n + 2) h.2⟩
  | tick _ u =>
      exact Term.closedAt_imp_scoped u n (by simpa [Term.closedAt] using h)
  | iLam _ t0 t1 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped t0 n h.1, Term.closedAt_imp_scoped t1 n h.2⟩
  | iApp0 e => exact Term.closedAt_imp_scoped e n (by simpa [Term.closedAt] using h)
  | iApp1 e => exact Term.closedAt_imp_scoped e n (by simpa [Term.closedAt] using h)
  | cell _ A p q _ =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped A n h.1.1, Term.closedAt_imp_scoped p n h.1.2,
        Term.closedAt_imp_scoped q n h.2⟩
  | refl _ p => exact Term.closedAt_imp_scoped p n (by simpa [Term.closedAt] using h)
  | comp _ phi1 phi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped phi1 n h.1, Term.closedAt_imp_scoped phi2 n h.2⟩
  | inv _ phi => exact Term.closedAt_imp_scoped phi n (by simpa [Term.closedAt] using h)
  | whiskerL _ f alpha =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped f n h.1, Term.closedAt_imp_scoped alpha n h.2⟩
  | whiskerR _ alpha f =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped alpha n h.1, Term.closedAt_imp_scoped f n h.2⟩
  | hcomp2 alpha psi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped alpha n h.1, Term.closedAt_imp_scoped psi n h.2⟩
  | assocCell _ phi1 phi2 phi3 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped phi1 n h.1.1, Term.closedAt_imp_scoped phi2 n h.1.2,
        Term.closedAt_imp_scoped phi3 n h.2⟩
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped a1 n h.1.1.1, Term.closedAt_imp_scoped a2 n h.1.1.2,
        Term.closedAt_imp_scoped b1 n h.1.2, Term.closedAt_imp_scoped b2 n h.2⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped phi1 n h.1.1.1, Term.closedAt_imp_scoped phi2 n h.1.1.2,
        Term.closedAt_imp_scoped phi3 n h.1.2, Term.closedAt_imp_scoped phi4 n h.2⟩
  | diamond3 sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped sL n h.1, Term.closedAt_imp_scoped sR n h.2⟩
  | zamolodchikovCell sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped sL n h.1, Term.closedAt_imp_scoped sR n h.2⟩
  | graySwap psi1 psi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped psi1 n h.1, Term.closedAt_imp_scoped psi2 n h.2⟩
  | transport phi u =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Term.closedAt_imp_scoped phi n h.1, Term.closedAt_imp_scoped u n h.2⟩
  | dirJ P d phi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      exact ⟨Ty.closedAt_imp_scoped P (n + 2) h.1.1, Term.closedAt_imp_scoped d n h.1.2,
        Term.closedAt_imp_scoped phi n h.2⟩

end

theorem Ty.closed_imp_scoped0 {A : Ty} (h : Ty.Closed A) : Ty.Scoped 0 A :=
  Ty.closedAt_imp_scoped A 0 h

theorem Term.closed_imp_scoped0 {t : Term} (h : Term.Closed t) : Term.Scoped 0 t :=
  Term.closedAt_imp_scoped t 0 h

/--
`Ty.closedAt` does not open a `Π` codomain, so a codomain may mention `var 0`
and still fail `Ty.Closed`, while `Ty.Scoped 0` allows that bound variable.
-/
theorem Ty.pi_scope_not_closed :
    Ty.Scoped 0 (.pi 1 ⟨0, 0⟩ (.base 0) (.hom 1 (.base 0) (.var 0) (.var 0))) ∧
    ¬ Ty.Closed (.pi 1 ⟨0, 0⟩ (.base 0) (.hom 1 (.base 0) (.var 0) (.var 0))) := by
  refine ⟨?_, ?_⟩
  · simp [Ty.Scoped, Term.Scoped]
  · intro h
    simp [Ty.Closed, Ty.closedAt, Term.closedAt] at h

theorem Term.lam_scope_not_closed :
    Term.Scoped 0 (.lam 1 ⟨0, 0⟩
        (.pi 1 ⟨0, 0⟩ (.base 0) (.hom 1 (.base 0) (.var 0) (.var 0))) (.const 0)) ∧
    ¬ Term.Closed (.lam 1 ⟨0, 0⟩
        (.pi 1 ⟨0, 0⟩ (.base 0) (.hom 1 (.base 0) (.var 0) (.var 0))) (.const 0)) := by
  refine ⟨?_, ?_⟩
  · simp [Term.Scoped, Ty.Scoped]
  · intro h
    simp [Term.Closed, Term.closedAt, Ty.closedAt] at h



mutual
theorem Ty.closedAt_mono (A : Ty) {n m : Nat} (hn : n ≤ m) (h : Ty.closedAt n A = true) :
    Ty.closedAt m A = true := by
  cases A with
  | univ _ => rfl
  | base _ => rfl
  | pi _ _ A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Ty.closedAt_mono A hn h.1, Ty.closedAt_mono B hn h.2⟩
  | tensor A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Ty.closedAt_mono A hn h.1, Ty.closedAt_mono B hn h.2⟩
  | iPath _ A t0 t1 =>
      simp only [Ty.closedAt] at h ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨Ty.closedAt_mono A hn h.1.1, Term.closedAt_mono t0 hn h.1.2⟩,
        Term.closedAt_mono t1 hn h.2⟩
  | hom _ A p q =>
      simp only [Ty.closedAt] at h ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨Ty.closedAt_mono A hn h.1.1, Term.closedAt_mono p hn h.1.2⟩,
        Term.closedAt_mono q hn h.2⟩

theorem Term.closedAt_mono (t : Term) {n m : Nat} (hn : n ≤ m)
    (h : Term.closedAt n t = true) : Term.closedAt m t = true := by
  cases t with
  | var i =>
      simp only [Term.closedAt, decide_eq_true_eq] at h ⊢
      omega
  | const _ => rfl
  | lam _ _ A body =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Ty.closedAt_mono A hn h.1, Term.closedAt_mono body (Nat.succ_le_succ hn) h.2⟩
  | app _ _ f a =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono f hn h.1, Term.closedAt_mono a hn h.2⟩
  | pair a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono a hn h.1, Term.closedAt_mono b hn h.2⟩
  | letPair u v =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono u hn h.1,
        Term.closedAt_mono v (Nat.add_le_add_right hn 2) h.2⟩
  | tick _ u =>
      exact Term.closedAt_mono u hn (by simpa [Term.closedAt] using h)
  | iLam _ t0 t1 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono t0 hn h.1, Term.closedAt_mono t1 hn h.2⟩
  | iApp0 e =>
      exact Term.closedAt_mono e hn (by simpa [Term.closedAt] using h)
  | iApp1 e =>
      exact Term.closedAt_mono e hn (by simpa [Term.closedAt] using h)
  | cell _ A p q _ =>
      simp only [Term.closedAt] at h ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨Ty.closedAt_mono A hn h.1.1, Term.closedAt_mono p hn h.1.2⟩,
        Term.closedAt_mono q hn h.2⟩
  | refl _ p =>
      exact Term.closedAt_mono p hn (by simpa [Term.closedAt] using h)
  | comp _ phi1 phi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono phi1 hn h.1, Term.closedAt_mono phi2 hn h.2⟩
  | inv _ phi =>
      exact Term.closedAt_mono phi hn (by simpa [Term.closedAt] using h)
  | whiskerL _ f alpha =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono f hn h.1, Term.closedAt_mono alpha hn h.2⟩
  | whiskerR _ alpha f =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono alpha hn h.1, Term.closedAt_mono f hn h.2⟩
  | hcomp2 alpha psi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono alpha hn h.1, Term.closedAt_mono psi hn h.2⟩
  | assocCell _ phi1 phi2 phi3 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨Term.closedAt_mono phi1 hn h.1.1, Term.closedAt_mono phi2 hn h.1.2⟩,
        Term.closedAt_mono phi3 hn h.2⟩
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨Term.closedAt_mono a1 hn h.1.1.1, Term.closedAt_mono a2 hn h.1.1.2⟩,
        Term.closedAt_mono b1 hn h.1.2⟩, Term.closedAt_mono b2 hn h.2⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨Term.closedAt_mono phi1 hn h.1.1.1, Term.closedAt_mono phi2 hn h.1.1.2⟩,
        Term.closedAt_mono phi3 hn h.1.2⟩, Term.closedAt_mono phi4 hn h.2⟩
  | diamond3 sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono sL hn h.1, Term.closedAt_mono sR hn h.2⟩
  | zamolodchikovCell sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono sL hn h.1, Term.closedAt_mono sR hn h.2⟩
  | graySwap psi1 psi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono psi1 hn h.1, Term.closedAt_mono psi2 hn h.2⟩
  | transport phi u =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨Term.closedAt_mono phi hn h.1, Term.closedAt_mono u hn h.2⟩
  | dirJ P d phi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨⟨Ty.closedAt_mono P (Nat.add_le_add_right hn 2) h.1.1,
        Term.closedAt_mono d hn h.1.2⟩,
        Term.closedAt_mono phi hn h.2⟩
end

mutual
theorem Ty.subst_closedAt (A : Ty) (n : Nat) (h : Ty.closedAt n A = true) :
    ∀ k, n ≤ k → ∀ s, Ty.subst k s A = A := by
  intro k hk s
  cases A with
  | univ ℓ => rfl
  | base ℓ => rfl
  | pi r d₁ A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.subst_closedAt A n h.1 k hk s,
        Ty.subst_closedAt B n h.2 (k + 1) (Nat.le_succ_of_le hk)]
  | tensor A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.subst_closedAt A n h.1 k hk s,
        Ty.subst_closedAt B n h.2 k hk s]
  | iPath Δ A t0 t1 =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.subst_closedAt A n h.1.1 k hk s,
        Term.subst_closedAt t0 n h.1.2 k hk s, Term.subst_closedAt t1 n h.2 k hk s]
  | hom kA A p q =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.subst, Ty.subst_closedAt A n h.1.1 k hk s,
        Term.subst_closedAt p n h.1.2 k hk s, Term.subst_closedAt q n h.2 k hk s]

theorem Term.subst_closedAt (t : Term) (n : Nat) (h : Term.closedAt n t = true) :
    ∀ k, n ≤ k → ∀ s, Term.subst k s t = t := by
  intro k hk s
  cases t with
  | var i =>
      simp only [Term.closedAt, decide_eq_true_eq] at h
      have h1 : i ≠ k := by omega
      have h2 : ¬ k < i := by omega
      simp only [Term.subst, h1, h2, ↓reduceIte]
  | const dc => rfl
  | lam r bd1 A t =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Ty.subst_closedAt A n h.1 k hk s,
        Term.subst_closedAt t (n + 1) h.2 (k + 1) (Nat.succ_le_succ hk)]
  | app r da f a =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt f n h.1 k hk s,
        Term.subst_closedAt a n h.2 k hk s]
  | pair a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt a n h.1 k hk s,
        Term.subst_closedAt b n h.2 k hk s]
  | letPair u b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt u n h.1 k hk s,
        Term.subst_closedAt b (n + 2) h.2 (k + 2) (Nat.add_le_add_right hk 2)]
  | tick Δ t =>
      simp only [Term.closedAt] at h
      simp only [Term.subst, Term.subst_closedAt t n h k hk s]
  | iLam Δ t0 t1 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt t0 n h.1 k hk s,
        Term.subst_closedAt t1 n h.2 k hk s]
  | iApp0 e =>
      simp only [Term.closedAt] at h
      simp only [Term.subst, Term.subst_closedAt e n h k hk s]
  | iApp1 e =>
      simp only [Term.closedAt] at h
      simp only [Term.subst, Term.subst_closedAt e n h k hk s]
  | cell kA A p q dneg =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Ty.subst_closedAt A n h.1.1 k hk s,
        Term.subst_closedAt p n h.1.2 k hk s, Term.subst_closedAt q n h.2 k hk s]
  | refl kA p =>
      simp only [Term.closedAt] at h
      simp only [Term.subst, Term.subst_closedAt p n h k hk s]
  | comp kA phi1 phi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt phi1 n h.1 k hk s,
        Term.subst_closedAt phi2 n h.2 k hk s]
  | inv kA phi =>
      simp only [Term.closedAt] at h
      simp only [Term.subst, Term.subst_closedAt phi n h k hk s]
  | whiskerL kA f alpha =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt f n h.1 k hk s,
        Term.subst_closedAt alpha n h.2 k hk s]
  | whiskerR kA alpha f =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt alpha n h.1 k hk s,
        Term.subst_closedAt f n h.2 k hk s]
  | hcomp2 alpha psi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt alpha n h.1 k hk s,
        Term.subst_closedAt psi n h.2 k hk s]
  | assocCell kA phi1 phi2 phi3 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt phi1 n h.1.1 k hk s,
        Term.subst_closedAt phi2 n h.1.2 k hk s, Term.subst_closedAt phi3 n h.2 k hk s]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt a1 n h.1.1.1 k hk s,
        Term.subst_closedAt a2 n h.1.1.2 k hk s, Term.subst_closedAt b1 n h.1.2 k hk s,
        Term.subst_closedAt b2 n h.2 k hk s]
  | pentagonCell kA phi1 phi2 phi3 phi4 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt phi1 n h.1.1.1 k hk s,
        Term.subst_closedAt phi2 n h.1.1.2 k hk s, Term.subst_closedAt phi3 n h.1.2 k hk s,
        Term.subst_closedAt phi4 n h.2 k hk s]
  | diamond3 sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt sL n h.1 k hk s,
        Term.subst_closedAt sR n h.2 k hk s]
  | zamolodchikovCell sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt sL n h.1 k hk s,
        Term.subst_closedAt sR n h.2 k hk s]
  | graySwap psi1 psi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt psi1 n h.1 k hk s,
        Term.subst_closedAt psi2 n h.2 k hk s]
  | transport phi u =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst, Term.subst_closedAt phi n h.1 k hk s,
        Term.subst_closedAt u n h.2 k hk s]
  | dirJ P d phi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.subst,
        Ty.subst_closedAt P (n + 2) h.1.1 (k + 2) (Nat.add_le_add_right hk 2)
          (Term.shift 0 (Term.shift 0 s)),
        Term.subst_closedAt d n h.1.2 k hk s, Term.subst_closedAt phi n h.2 k hk s]
end

theorem Ty.Closed.subst {A : Ty} (h : Ty.Closed A) (k : Nat) (s : Term) :
    Ty.subst k s A = A :=
  Ty.subst_closedAt A 0 h k (Nat.zero_le k) s

mutual
theorem Ty.shift_closedAt (A : Ty) (n : Nat) (h : Ty.closedAt n A = true) (c : Nat)
    (hc : n ≤ c) : Ty.shift c A = A := by
  cases A with
  | univ _ => rfl
  | base _ => rfl
  | pi r d A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.shift, Ty.shift_closedAt A n h.1 c hc,
        Ty.shift_closedAt B n h.2 (c + 1) (Nat.le_succ_of_le hc)]
  | tensor A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.shift, Ty.shift_closedAt A n h.1 c hc, Ty.shift_closedAt B n h.2 c hc]
  | iPath Δ A t0 t1 =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.shift, Ty.shift_closedAt A n h.1.1 c hc,
        Term.shift_closedAt t0 n h.1.2 c hc, Term.shift_closedAt t1 n h.2 c hc]
  | hom k A p q =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simp only [Ty.shift, Ty.shift_closedAt A n h.1.1 c hc,
        Term.shift_closedAt p n h.1.2 c hc, Term.shift_closedAt q n h.2 c hc]

theorem Term.shift_closedAt (t : Term) (n : Nat) (h : Term.closedAt n t = true) (c : Nat)
    (hc : n ≤ c) : Term.shift c t = t := by
  cases t with
  | var i =>
      simp only [Term.closedAt, decide_eq_true_eq] at h
      have hc' : ¬ c ≤ i := by omega
      simp [Term.shift, hc']
  | const _ => rfl
  | lam r bd A body =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Ty.shift_closedAt A n h.1 c hc,
        Term.shift_closedAt body (n + 1) h.2 (c + 1) (Nat.succ_le_succ hc)]
  | app r da f a =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt f n h.1 c hc, Term.shift_closedAt a n h.2 c hc]
  | pair a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt a n h.1 c hc, Term.shift_closedAt b n h.2 c hc]
  | letPair u b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt u n h.1 c hc,
        Term.shift_closedAt b (n + 2) h.2 (c + 2) (Nat.add_le_add_right hc 2)]
  | tick Δ u =>
      simp only [Term.closedAt] at h
      simp only [Term.shift, Term.shift_closedAt u n h c hc]
  | iLam Δ t0 t1 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt t0 n h.1 c hc, Term.shift_closedAt t1 n h.2 c hc]
  | iApp0 e =>
      simp only [Term.closedAt] at h
      simp only [Term.shift, Term.shift_closedAt e n h c hc]
  | iApp1 e =>
      simp only [Term.closedAt] at h
      simp only [Term.shift, Term.shift_closedAt e n h c hc]
  | cell k A p q dneg =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Ty.shift_closedAt A n h.1.1 c hc,
        Term.shift_closedAt p n h.1.2 c hc, Term.shift_closedAt q n h.2 c hc]
  | refl k p =>
      simp only [Term.closedAt] at h
      simp only [Term.shift, Term.shift_closedAt p n h c hc]
  | comp k phi1 phi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt phi1 n h.1 c hc,
        Term.shift_closedAt phi2 n h.2 c hc]
  | inv k phi =>
      simp only [Term.closedAt] at h
      simp only [Term.shift, Term.shift_closedAt phi n h c hc]
  | whiskerL k f alpha =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt f n h.1 c hc,
        Term.shift_closedAt alpha n h.2 c hc]
  | whiskerR k alpha f =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt alpha n h.1 c hc,
        Term.shift_closedAt f n h.2 c hc]
  | hcomp2 alpha psi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt alpha n h.1 c hc,
        Term.shift_closedAt psi n h.2 c hc]
  | assocCell k phi1 phi2 phi3 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt phi1 n h.1.1 c hc,
        Term.shift_closedAt phi2 n h.1.2 c hc, Term.shift_closedAt phi3 n h.2 c hc]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt a1 n h.1.1.1 c hc,
        Term.shift_closedAt a2 n h.1.1.2 c hc, Term.shift_closedAt b1 n h.1.2 c hc,
        Term.shift_closedAt b2 n h.2 c hc]
  | pentagonCell k phi1 phi2 phi3 phi4 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt phi1 n h.1.1.1 c hc,
        Term.shift_closedAt phi2 n h.1.1.2 c hc, Term.shift_closedAt phi3 n h.1.2 c hc,
        Term.shift_closedAt phi4 n h.2 c hc]
  | diamond3 sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt sL n h.1 c hc,
        Term.shift_closedAt sR n h.2 c hc]
  | zamolodchikovCell sL sR =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt sL n h.1 c hc,
        Term.shift_closedAt sR n h.2 c hc]
  | graySwap psi1 psi2 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt psi1 n h.1 c hc,
        Term.shift_closedAt psi2 n h.2 c hc]
  | transport phi u =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift, Term.shift_closedAt phi n h.1 c hc,
        Term.shift_closedAt u n h.2 c hc]
  | dirJ P d phi =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simp only [Term.shift,
        Ty.shift_closedAt P (n + 2) h.1.1 (c + 2) (Nat.add_le_add_right hc 2),
        Term.shift_closedAt d n h.1.2 c hc, Term.shift_closedAt phi n h.2 c hc]
end

theorem Ty.shift_closed {A : Ty} (h : Ty.Closed A) (c : Nat) : Ty.shift c A = A :=
  Ty.shift_closedAt A 0 h c (Nat.zero_le _)

theorem Term.Closed.subst {t : Term} (h : Term.Closed t) (k : Nat) (s : Term) :
    Term.subst k s t = t :=
  Term.subst_closedAt t 0 h k (Nat.zero_le k) s

theorem Ty.closed_iPath_inv {Δ : Nat} {A : Ty} {t0 t1 : Term}
    (h : Ty.Closed (.iPath Δ A t0 t1)) :
    Ty.Closed A ∧ Term.Closed t0 ∧ Term.Closed t1 := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Term.closed_pair {a b : Term} (ha : Term.Closed a) (hb : Term.Closed b) :
    Term.Closed (.pair a b) := by
  simp only [Term.Closed, Term.closedAt, Bool.and_eq_true] at *
  exact ⟨ha, hb⟩

theorem Ty.closed_hom {k : Nat} {A : Ty} {p q : Term}
    (hA : Ty.Closed A) (hp : Term.Closed p) (hq : Term.Closed q) :
    Ty.Closed (.hom k A p q) := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at *
  exact ⟨⟨hA, hp⟩, hq⟩

theorem Ty.closed_hom_inv {k : Nat} {A : Ty} {p q : Term}
    (h : Ty.Closed (.hom k A p q)) :
    Ty.Closed A ∧ Term.Closed p ∧ Term.Closed q := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Ty.closed_pi_inv {r : Nat} {d₁ : Bidegree} {A B : Ty}
    (h : Ty.Closed (.pi r d₁ A B)) : Ty.Closed A ∧ Ty.Closed B := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at h
  exact h

theorem Ty.closed_pi {r : Nat} {d₁ : Bidegree} {A B : Ty}
    (hA : Ty.Closed A) (hB : Ty.Closed B) : Ty.Closed (.pi r d₁ A B) := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at *
  exact ⟨hA, hB⟩

theorem Ty.closed_tensor {A B : Ty} (hA : Ty.Closed A) (hB : Ty.Closed B) :
    Ty.Closed (.tensor A B) := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at *
  exact ⟨hA, hB⟩

theorem Ty.closed_tensor_inv {A B : Ty} (h : Ty.Closed (.tensor A B)) :
    Ty.Closed A ∧ Ty.Closed B := by
  simp only [Ty.Closed, Ty.closedAt, Bool.and_eq_true] at h
  exact h

theorem Ty.closed_base (ℓ : Nat) : Ty.Closed (.base ℓ) := rfl
theorem Ty.closed_univ (ℓ : Nat) : Ty.Closed (.univ ℓ) := rfl

/-! ## Modes -/

/-- Evaluation mode: `runtime` (μ = 1) or `erased` (μ = 0). -/
inductive Mode : Type where
  | runtime
  | erased
  deriving DecidableEq, Repr

/-! ## Contexts -/

structure CtxEntry where
  r : Nat
  A : Ty
  d : Bidegree

abbrev Ctx := List CtxEntry

namespace Ctx

def empty : Ctx := []

def smul (s : Nat) : Ctx → Ctx
  | [] => []
  | e :: Γ => { e with r := s * e.r } :: smul s Γ

/-- Pointwise zero multiplicities with the same skeleton as `Γ`. -/
def zeroify (Γ : Ctx) : Ctx := Γ.map fun e => { e with r := 0 }

/-- Scalar multiplication of runtime multiplicities. -/
abbrev scale (u : Nat) (Γ : Ctx) : Ctx := smul u Γ

abbrev zeroCtx (Γ : Ctx) : Ctx := zeroify Γ

@[simp] theorem smul_nil (s : Nat) : smul s ([] : Ctx) = [] := rfl
@[simp] theorem smul_cons (s : Nat) (e : CtxEntry) (Γ : Ctx) :
    smul s (e :: Γ) = { e with r := s * e.r } :: smul s Γ := rfl
@[simp] theorem zeroify_nil : zeroify ([] : Ctx) = [] := rfl
@[simp] theorem zeroify_cons (e : CtxEntry) (Γ : Ctx) :
    zeroify (e :: Γ) = { e with r := 0 } :: zeroify Γ := rfl
@[simp] theorem scale_nil (u : Nat) : scale u ([] : Ctx) = [] := rfl
@[simp] theorem zeroCtx_nil : zeroCtx ([] : Ctx) = [] := rfl

theorem smul_zero (Γ : Ctx) : smul 0 Γ = zeroify Γ := by
  induction Γ with
  | nil => rfl
  | cons e Γ ih => simp only [smul_cons, zeroify_cons, Nat.zero_mul, ih]

theorem scale_zero (Γ : Ctx) : scale 0 Γ = zeroify Γ := smul_zero Γ

theorem smul_one (Γ : Ctx) : smul 1 Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons e Γ ih => simp only [smul_cons, Nat.one_mul, ih]

theorem zeroify_append (X Y : Ctx) : zeroify (X ++ Y) = zeroify X ++ zeroify Y := by
  simp only [zeroify, List.map_append]

theorem zeroify_length (Γ : Ctx) : (zeroify Γ).length = Γ.length := by
  simp only [zeroify, List.length_map]

/-- All multiplicities are zero (unused slots). -/
def isZero : Ctx → Prop
  | [] => True
  | e :: Γ => e.r = 0 ∧ isZero Γ

@[simp] theorem isZero_nil : isZero ([] : Ctx) := trivial

@[simp] theorem isZero_cons (e : CtxEntry) (Γ : Ctx) :
    isZero (e :: Γ) ↔ e.r = 0 ∧ isZero Γ :=
  Iff.rfl

theorem isZero_append {X Y : Ctx} : isZero (X ++ Y) ↔ isZero X ∧ isZero Y := by
  induction X with
  | nil => simp
  | cons e X ih => simp only [List.cons_append, isZero_cons, ih, and_assoc]

theorem zeroCtx_isZero (Γ : Ctx) : isZero (zeroCtx Γ) := by
  induction Γ with
  | nil => trivial
  | cons e Γ ih => exact ⟨rfl, ih⟩

theorem zeroify_eq_of_isZero {Γ : Ctx} (h : isZero Γ) : zeroify Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons e Γ ih =>
      obtain ⟨h1, h2⟩ := h
      simp only [zeroify_cons, ih h2]
      congr 1
      cases e
      simp only at h1
      simp [h1]

theorem smul_zero_isZero (Γ : Ctx) : isZero (smul 0 Γ) := by
  rw [smul_zero]; exact zeroCtx_isZero Γ

/-- Skeleton (types and declared degrees) of a context. -/
def shape (Γ : Ctx) : List (Ty × Bidegree) := Γ.map fun e => (e.A, e.d)

@[simp] theorem shape_nil : shape ([] : Ctx) = [] := rfl
@[simp] theorem shape_cons (e : CtxEntry) (Γ : Ctx) :
    shape (e :: Γ) = (e.A, e.d) :: shape Γ := rfl
theorem shape_append (X Y : Ctx) : shape (X ++ Y) = shape X ++ shape Y := by
  simp only [shape, List.map_append]
theorem shape_smul (s : Nat) (Γ : Ctx) : shape (smul s Γ) = shape Γ := by
  induction Γ with
  | nil => rfl
  | cons e Γ ih => simp only [smul_cons, shape_cons, ih]
theorem shape_zeroify (Γ : Ctx) : shape (zeroify Γ) = shape Γ := by
  rw [← smul_zero, shape_smul]
theorem shape_length (Γ : Ctx) : (shape Γ).length = Γ.length := by
  simp only [shape, List.length_map]

/-- All context types are closed. -/
def Closed (Γ : Ctx) : Prop := ∀ e ∈ Γ, Ty.Closed e.A

theorem Closed.nil : Closed ([] : Ctx) := by
  intro e he; cases he

theorem Closed.cons {e : CtxEntry} {Γ : Ctx} (he : Ty.Closed e.A) (h : Closed Γ) :
    Closed (e :: Γ) := by
  intro e' he'
  cases he' with
  | head => exact he
  | tail _ h' => exact h e' h'

theorem Closed.tail {e : CtxEntry} {Γ : Ctx} (h : Closed (e :: Γ)) : Closed Γ :=
  fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem Closed.head {e : CtxEntry} {Γ : Ctx} (h : Closed (e :: Γ)) : Ty.Closed e.A :=
  h e (List.mem_cons_self ..)

theorem Closed.of_shape {Γ Γ' : Ctx} (h : Closed Γ) (hs : shape Γ' = shape Γ) :
    Closed Γ' := by
  induction Γ generalizing Γ' with
  | nil =>
      cases Γ' with
      | nil => exact Closed.nil
      | cons e Γ' => simp [shape] at hs
  | cons e Γ ih =>
      cases Γ' with
      | nil => simp [shape] at hs
      | cons e' Γ' =>
          simp only [shape_cons, List.cons.injEq, Prod.mk.injEq] at hs
          exact Closed.cons (hs.1.1 ▸ h.head) (ih h.tail hs.2)

theorem Closed.append {X Y : Ctx} (hX : Closed X) (hY : Closed Y) : Closed (X ++ Y) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hX e h
  · exact hY e h

theorem Closed.append_left {X Y : Ctx} (h : Closed (X ++ Y)) : Closed X :=
  fun e he => h e (List.mem_append_left _ he)

theorem Closed.append_right {X Y : Ctx} (h : Closed (X ++ Y)) : Closed Y :=
  fun e he => h e (List.mem_append_right _ he)

theorem Closed.zeroify {Γ : Ctx} (h : Closed Γ) : Closed (zeroify Γ) :=
  Closed.of_shape h (shape_zeroify Γ)

/-- Resource dot product `Σ rᵢ · dᵢ`. -/
def dot : Ctx → Bidegree
  | [] => 0
  | e :: Γ => e.r * e.d + dot Γ

@[simp] theorem dot_nil : dot ([] : Ctx) = 0 := rfl
@[simp] theorem dot_cons (e : CtxEntry) (Γ : Ctx) :
    dot (e :: Γ) = e.r * e.d + dot Γ := rfl

theorem dot_append (X Y : Ctx) : dot (X ++ Y) = dot X + dot Y := by
  induction X with
  | nil => simp [dot_nil, Bidegree.zero_add]
  | cons e X ih =>
      simp only [List.cons_append, dot_cons, ih, Bidegree.add_assoc]

theorem isZero_dot {Γ : Ctx} (h : isZero Γ) : dot Γ = 0 := by
  induction Γ with
  | nil => rfl
  | cons e Γ ih =>
      obtain ⟨hr, hΓ⟩ := h
      simp only [dot_cons, hr, Bidegree.smul_zero_left, Bidegree.zero_add, ih hΓ]

theorem dot_smul (s : Nat) (Γ : Ctx) : dot (smul s Γ) = s * dot Γ := by
  induction Γ with
  | nil =>
      simp only [smul_nil, dot_nil, Bidegree.smul_zero_right]
  | cons e Γ ih =>
      cases e with
      | mk r A d =>
          simp only [smul_cons, dot_cons, ih, Bidegree.smul_def, Bidegree.add_def]
          apply Bidegree.ext
          · -- s*(r*d.pos + Γ.pos) = s*r*d.pos + s*Γ.pos
            simp only [Nat.mul_add, Nat.mul_assoc]
          · simp only [Nat.mul_add, Nat.mul_assoc]

/--
De Bruijn lookup: index `i` carries multiplicity exactly `1` at type `A` /
degree `d`, and every other entry — the prefix (spine) and the suffix (tail) —
is unused (`r = 0`).  `HasType.var` therefore cannot discard a nonzero binding.
-/
inductive VarAt : Ctx → Nat → Ty → Bidegree → Prop where
  | here {A : Ty} {d : Bidegree} {Γ : Ctx} (hz : isZero Γ) :
      VarAt (⟨1, A, d⟩ :: Γ) 0 A d
  | there {e : CtxEntry} {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
      (hr : e.r = 0) (h : VarAt Γ i A d) :
      VarAt (e :: Γ) (i + 1) A d

theorem VarAt.here_nil (A : Ty) (d : Bidegree) :
    VarAt [⟨1, A, d⟩] 0 A d :=
  VarAt.here isZero_nil

theorem VarAt.dot_eq {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (h : VarAt Γ i A d) : dot Γ = d := by
  induction h with
  | here hz =>
      simp only [dot_cons, Bidegree.smul_one, isZero_dot hz, Bidegree.add_zero]
  | there hr _ ih =>
      simp only [dot_cons, hr, Bidegree.smul_zero_left, Bidegree.zero_add, ih]

/-- Plain lookup (any multiplicity) — used by `Var-Zero`. -/
inductive Lookup : Ctx → Nat → Ty → Bidegree → Prop where
  | here {r : Nat} {A : Ty} {d : Bidegree} {Γ : Ctx} :
      Lookup (⟨r, A, d⟩ :: Γ) 0 A d
  | there {e : CtxEntry} {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
      (h : Lookup Γ i A d) : Lookup (e :: Γ) (i + 1) A d

/-- Each declaration is scoped in the context strictly below it. -/
def WF : Ctx → Prop
  | [] => True
  | e :: Γ => Ty.Scoped Γ.length e.A ∧ WF Γ

/-- Type of de Bruijn `i`, weakened into the whole context by `shiftN (i+1)`. -/
def lookupTy : Ctx → Nat → Option Ty
  | [], _ => none
  | e :: _, 0 => some (Ty.shiftN 1 e.A)
  | _ :: Γ, i + 1 => (lookupTy Γ i).map (Ty.shift 0)

theorem lookupTy_of_lookup {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (h : Lookup Γ i A d) : lookupTy Γ i = some (Ty.shiftN (i + 1) A) := by
  induction h with
  | here => rfl
  | there _ ih =>
      simp only [lookupTy, ih, Option.map_some, Ty.shiftN_succ]

theorem Ty.shiftN_closed {A : Ty} (h : Ty.Closed A) : ∀ m, Ty.shiftN m A = A
  | 0 => rfl
  | m + 1 => by simp [Ty.shiftN_succ, Ty.shiftN_closed h m, Ty.shift_closed h]

theorem lookupTy_of_lookup_closed {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (h : Lookup Γ i A d) (hA : Ty.Closed A) : lookupTy Γ i = some A := by
  rw [lookupTy_of_lookup h, Ty.shiftN_closed hA]

theorem lookupTy_of_varAt {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (h : VarAt Γ i A d) : lookupTy Γ i = some (Ty.shiftN (i + 1) A) := by
  induction h with
  | here _ => rfl
  | there _ _ ih =>
      simp only [lookupTy, ih, Option.map_some, Ty.shiftN_succ]

theorem lookupTy_of_varAt_closed {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (h : VarAt Γ i A d) (hA : Ty.Closed A) : lookupTy Γ i = some A := by
  rw [lookupTy_of_varAt h, Ty.shiftN_closed hA]

/--
Substitute the binder sitting immediately under a telescope.

The head of a context is de Bruijn 0, and an entry's type is scoped in its
tail. For `e :: Ξ'` the deleted binder is the first variable under the whole
telescope, so in `e.A` it sits at index `Ξ'.length`. The payload is weakened
by that many binders: `Term.shiftN Ξ'.length a`.
-/
def substTel : Ctx → Term → Ctx
  | [], _ => []
  | e :: Ξ', a =>
      { e with A := Ty.subst Ξ'.length (Term.shiftN Ξ'.length a) e.A } :: substTel Ξ' a

theorem substTel_length (Ξ : Ctx) (a : Term) : (substTel Ξ a).length = Ξ.length := by
  induction Ξ with
  | nil => rfl
  | cons _ Ξ' ih => simp [substTel, ih]

theorem substTel_closed {Ξ : Ctx} (h : Closed Ξ) (a : Term) : substTel Ξ a = Ξ := by
  induction Ξ with
  | nil => rfl
  | cons e Ξ' ih =>
      have hA : Ty.subst Ξ'.length (Term.shiftN Ξ'.length a) e.A = e.A :=
        Ty.Closed.subst (Closed.head h) Ξ'.length (Term.shiftN Ξ'.length a)
      simp [substTel, hA, ih (Closed.tail h)]

theorem substTel_wf {Ξ : Ctx} (h : WF Ξ) (a : Term) (ha : Term.Scoped 0 a) :
    WF (substTel Ξ a) := by
  induction Ξ with
  | nil => trivial
  | cons e Ξ' ih =>
      obtain ⟨hA, hΞ'⟩ := h
      refine ⟨?_, ih hΞ'⟩
      have hA' := Ty.subst_closed_arg_scoped e.A Ξ'.length Ξ'.length a hA ha
      simpa [substTel, substTel_length] using hA'

/--
The variable under this telescope is not `var 0` of the outer `Hom`: that
index is the inner binder. Substituting the binder under `Ξ` leaves the `Hom`
pointing at it.
-/
example (d : Bidegree) (a : Term) :
    substTel
      [⟨1, .hom 1 (.base 0) (.var 0) (.var 0), d⟩, ⟨1, .base 0, d⟩] a
    = [⟨1, .hom 1 (.base 0) (.var 0) (.var 0), d⟩, ⟨1, .base 0, d⟩] := by
  simp [substTel, Ty.subst, Term.subst, Term.shiftN]

end Ctx

/-! ## Context addition -/

/-- `Γ₁ ⊕ Γ₂ = Γ` (pointwise sum of multiplicities; same skeleton). -/
inductive CtxAdd : Ctx → Ctx → Ctx → Prop where
  | nil : CtxAdd [] [] []
  | cons {r s : Nat} {A : Ty} {d : Bidegree} {Γ₁ Γ₂ Γ : Ctx} :
      CtxAdd Γ₁ Γ₂ Γ →
      CtxAdd (⟨r, A, d⟩ :: Γ₁) (⟨s, A, d⟩ :: Γ₂) (⟨r + s, A, d⟩ :: Γ)

/-- Legacy thermodynamic merge (`r̂`-scaled). Not used by `HasType.app`. -/
def CtxAddRhat (Γ₁ Γ₂ Γ : Ctx) (r : Nat) : Prop :=
  CtxAdd Γ₁ (Ctx.smul (rhat r) Γ₂) Γ

/--
Context merge with **raw** multiplicity `r` (QTT variable accounting):
`Γ₁ ⊕ r•Γ₂ = Γ`.  The thermodynamic `r̂` only enters the *bidegree* bill.
-/
def CtxAddMul (Γ₁ Γ₂ Γ : Ctx) (r : Nat) : Prop :=
  CtxAdd Γ₁ (Ctx.smul r Γ₂) Γ

/-- Core relation: `Γ = Γ₁ + u • Γ₂` entrywise (inductive form of `CtxAddMul`). -/
inductive CtxAddU (u : Nat) : Ctx → Ctx → Ctx → Prop where
  | nil : CtxAddU u [] [] []
  | cons {p q : Nat} {A : Ty} {d : Bidegree} {Γ₁ Γ₂ Γ : Ctx} :
      CtxAddU u Γ₁ Γ₂ Γ →
      CtxAddU u (⟨p, A, d⟩ :: Γ₁) (⟨q, A, d⟩ :: Γ₂) (⟨p + u * q, A, d⟩ :: Γ)

theorem CtxAddU.of_mul : ∀ {Γ₂ Γ₁ Γ : Ctx} {u : Nat},
    CtxAdd Γ₁ (Ctx.smul u Γ₂) Γ → CtxAddU u Γ₁ Γ₂ Γ
  | [], Γ₁, Γ, u, h => by
      simp only [Ctx.smul_nil] at h
      cases h
      exact CtxAddU.nil
  | e :: Γ₂, Γ₁, Γ, u, h => by
      simp only [Ctx.smul_cons] at h
      cases h with
      | cons h' => exact CtxAddU.cons (CtxAddU.of_mul h')

theorem CtxAddU.to_mul {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ) :
    CtxAdd Γ₁ (Ctx.smul u Γ₂) Γ := by
  induction h with
  | nil => exact CtxAdd.nil
  | cons _ ih => exact CtxAdd.cons ih

theorem CtxAddMul.iff {Γ₁ Γ₂ Γ : Ctx} {r : Nat} :
    CtxAddMul Γ₁ Γ₂ Γ r ↔ CtxAddU r Γ₁ Γ₂ Γ :=
  ⟨CtxAddU.of_mul, CtxAddU.to_mul⟩

theorem CtxAdd.iff {Γ₁ Γ₂ Γ : Ctx} : CtxAdd Γ₁ Γ₂ Γ ↔ CtxAddU 1 Γ₁ Γ₂ Γ := by
  constructor
  · intro h
    apply CtxAddU.of_mul
    simpa only [Ctx.smul_one] using h
  · intro h
    simpa only [Ctx.smul_one] using CtxAddU.to_mul h

theorem CtxAdd.singleton_inv {r : Nat} {A : Ty} {d : Bidegree} {Γ₁ Γ₂ : Ctx}
    (h : CtxAdd Γ₁ Γ₂ [⟨r, A, d⟩]) :
    ∃ r₁ r₂, r₁ + r₂ = r ∧ Γ₁ = [⟨r₁, A, d⟩] ∧ Γ₂ = [⟨r₂, A, d⟩] := by
  cases h with
  | cons h' =>
      cases h' with
      | nil => exact ⟨_, _, rfl, rfl, rfl⟩

/-- Three-way context addition. -/
def CtxAdd3 (Γ₁ Γ₂ Γ₃ Γ : Ctx) : Prop :=
  ∃ Γ₁₂, CtxAdd Γ₁ Γ₂ Γ₁₂ ∧ CtxAdd Γ₁₂ Γ₃ Γ

theorem CtxAdd3.nil : CtxAdd3 [] [] [] [] :=
  ⟨[], CtxAdd.nil, CtxAdd.nil⟩

theorem CtxAddMul.nil (r : Nat) : CtxAddMul [] [] [] r := CtxAdd.nil

theorem CtxAddU.dot_eq {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ) :
    Ctx.dot Γ = Ctx.dot Γ₁ + u * Ctx.dot Γ₂ := by
  induction h with
  | nil =>
      simp only [Ctx.dot_nil, Bidegree.smul_zero_right, Bidegree.add_zero]
  | @cons p q A d Γ₁ Γ₂ Γ _ ih =>
      cases d with
      | mk dp dn =>
          simp only [Ctx.dot_cons, ih, Bidegree.smul_add, Bidegree.add_smul,
            Bidegree.smul_def, Bidegree.add_def]
          apply Bidegree.ext
          · -- (p+u*q)*dp + … = p*dp + … + u*(q*dp + …)
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
              Nat.add_left_comm, Nat.add_comm]
          · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
              Nat.add_left_comm, Nat.add_comm]

theorem CtxAdd.dot_eq {Γ₁ Γ₂ Γ : Ctx} (h : CtxAdd Γ₁ Γ₂ Γ) :
    Ctx.dot Γ = Ctx.dot Γ₁ + Ctx.dot Γ₂ := by
  have h' := CtxAddU.dot_eq (CtxAdd.iff.mp h)
  simpa [Bidegree.smul_one] using h'

/-! ## Types (well-formedness / universe level) -/

inductive IsType : Ctx → Ty → Nat → Prop where
  | base :
      IsType [] (.base 1) 1
  /-- Unused (`r = 0`) binder: type formation is resource-neutral. -/
  | weaken0 (Γ : Ctx) (B : Ty) (dB : Bidegree) (A : Ty) (ℓ : Nat) :
      IsType Γ A ℓ →
      IsType (⟨0, B, dB⟩ :: Γ) A ℓ
  | pi (r : Nat) (ℓ₁ ℓ₂ : Nat) (A B : Ty) (d₁ : Bidegree) :
      IsType [] A ℓ₁ →
      IsType [⟨0, A, d₁⟩] B ℓ₂ →
      IsType [] (.pi r d₁ A B) (rhat r * ℓ₁ + ℓ₂ + 1)
  | tensor (ℓ₁ ℓ₂ : Nat) (A B : Ty) :
      IsType [] A ℓ₁ →
      IsType [] B ℓ₂ →
      IsType [] (.tensor A B) (ℓ₁ + ℓ₂)

theorem IsType.base_nil : IsType [] (.base 1) 1 := IsType.base

theorem pi_level_gt (r ℓ₁ ℓ₂ : Nat) (_h₁ : 1 ≤ ℓ₁) (_h₂ : 1 ≤ ℓ₂) :
    ℓ₁ < rhat r * ℓ₁ + ℓ₂ + 1 := by
  have hr : 1 ≤ rhat r := rhat_ge_one r
  have : ℓ₁ ≤ rhat r * ℓ₁ := Nat.le_mul_of_pos_left ℓ₁ hr
  omega

theorem no_omega_level (r ℓ₁ ℓ₂ : Nat) (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) :
    ℓ₁ ≠ rhat r * ℓ₁ + ℓ₂ + 1 :=
  Nat.ne_of_lt (pi_level_gt r ℓ₁ ℓ₂ h₁ h₂)

/-! ## Judgmental type conversion -/

/--
Type conversion: equivalence + congruence (`Π` including its degree `d₁`,
`⊗`) + endpoint reduction inside `iPath` (multi-step and `RedWitness`).
-/
inductive TyConv : Ty → Ty → Prop where
  | refl (A : Ty) : TyConv A A
  | symm {A B : Ty} : TyConv A B → TyConv B A
  | trans {A B C : Ty} : TyConv A B → TyConv B C → TyConv A C
  | pi {r : Nat} {d₁ : Bidegree} {A A' B B' : Ty} :
      TyConv A A' → TyConv B B' → TyConv (.pi r d₁ A B) (.pi r d₁ A' B')
  | tensor {A A' B B' : Ty} :
      TyConv A A' → TyConv B B' → TyConv (.tensor A B) (.tensor A' B')
  | iPath {Δ : Nat} {A A' : Ty} {t0 t1 t0' t1' : Term} :
      TyConv A A' → Steps t0 t0' → Steps t1 t1' →
      TyConv (.iPath Δ A t0 t1) (.iPath Δ A' t0' t1')
  /-- Endpoint reduction certified by `RedWitness` (graded). -/
  | iPath_red {Δ : Nat} {A : Ty} {t0 t1 t0' t1' : Term}
      {d0 d1 : Bidegree} {Δ0 Δ1 : Nat} :
      RedWitness t0 d0 t0' (Bidegree.shift Δ0 d0) Δ0 →
      RedWitness t1 d1 t1' (Bidegree.shift Δ1 d1) Δ1 →
      TyConv (.iPath Δ A t0 t1) (.iPath Δ A t0' t1')

theorem TyConv.map_subst {A B : Ty} (h : TyConv A B) (k : Nat) (s : Term) :
    TyConv (Ty.subst k s A) (Ty.subst k s B) := by
  induction h generalizing k s with
  | refl A => exact TyConv.refl (Ty.subst k s A)
  | symm _ ih => exact TyConv.symm (ih k s)
  | trans _ _ ih1 ih2 => exact TyConv.trans (ih1 k s) (ih2 k s)
  | pi _ _ ihA ihB =>
      simpa [Ty.subst] using TyConv.pi (ihA k s) (ihB (k + 1) (Term.shift 0 s))
  | tensor _ _ ihA ihB =>
      simpa [Ty.subst] using TyConv.tensor (ihA k s) (ihB k s)
  | iPath _ h0 h1 ihA =>
      simpa [Ty.subst] using
        TyConv.iPath (ihA k s) (h0.map_subst k s) (h1.map_subst k s)
  | iPath_red h0 h1 =>
      simpa [Ty.subst] using
        TyConv.iPath_red (h0.subst k s) (h1.subst k s)

theorem TyConv.subst_closed {A B : Ty} (h : TyConv A B) (k : Nat) (s : Term)
    (hB : Ty.Closed B) : TyConv (Ty.subst k s A) B := by
  have hmap := h.map_subst k s
  rwa [Ty.Closed.subst hB k s] at hmap

/-! ## Pi-Elim argument mode -/

/--
Argument mode of Pi-Elim.
`r = 0` switches to `erased` (so `Var-Zero` is reachable from a runtime
derivation); `r ≥ 1` keeps `μ`.
-/
def piArgMode (μ : Mode) (r : Nat) : Mode :=
  if r = 0 then Mode.erased else μ

@[simp] theorem piArgMode_zero (μ : Mode) : piArgMode μ 0 = Mode.erased := rfl

theorem piArgMode_of_pos {μ : Mode} {r : Nat} (hr : 1 ≤ r) : piArgMode μ r = μ := by
  have hne : r ≠ 0 := by omega
  simp [piArgMode, hne]

theorem piArgMode_erased (r : Nat) : piArgMode Mode.erased r = Mode.erased := by
  by_cases h : r = 0
  · simp [piArgMode, h]
  · simp [piArgMode, h]

/-! ## The typing judgment -/

/--
`HasType μ Γ t A d`.  See the module header for the rule shapes.

*Closedness premises* (`Ty.Closed`, `Term.Closed`) delimit the non-dependent
fragment; they make type annotations inert under substitution.
-/
inductive HasType : Mode → Ctx → Term → Ty → Bidegree → Prop where
  /-- Constants live in the empty context at `Base` only; use `weaken0` for slots. -/
  | const (μ : Mode) (ℓ dc : Nat) :
      HasType μ [] (.const dc) (.base ℓ) ⟨0, dc⟩
  /-- Var: returns the *declared* degree `d_x`. -/
  | var (μ : Mode) (Γ : Ctx) (i : Nat) (A : Ty) (d : Bidegree) :
      Ty.Closed A →
      Ctx.VarAt Γ i A d →
      HasType μ Γ (.var i) A d
  /-- Var-Zero: erased mode only, zeroed context, crystal `d_x⁺ = 0`. -/
  | varZero (Γ : Ctx) (i : Nat) (A : Ty) (d : Bidegree) :
      Ty.Closed A →
      Ctx.isZero Γ →
      Ctx.Lookup Γ i A d →
      d.pos = 0 →
      HasType Mode.erased Γ (.var i) A ⟨0, d.neg⟩
  /-- Insert an unused (`r = 0`) binder; `t' = shift₀ t` is an explicit index. -/
  | weaken0 (μ : Mode) (Γ : Ctx) (B : Ty) (dB : Bidegree) (t t' : Term) (A : Ty)
      (d : Bidegree) :
      Ty.Closed B →
      HasType μ Γ t A d →
      t' = Term.shift 0 t →
      HasType μ (⟨0, B, dB⟩ :: Γ) t' (Ty.shift 0 A) d
  | tick (μ : Mode) (Γ : Ctx) (t : Term) (A : Ty) (d : Bidegree) (Δ : Nat) :
      HasType μ Γ t A d →
      HasType μ Γ (.tick Δ t) A ⟨d.pos, d.neg + Δ⟩
  /-- Lam: body at `d₂ + r·d₁` ⟹ `λ` at `d₂` of type `Π_r^{d₁} A.B`. -/
  | lam (μ : Mode) (Γ : Ctx) (r : Nat) (A B : Ty) (t : Term) (d₁ d₂ : Bidegree) :
      Ty.Closed A →
      HasType μ (⟨r, A, d₁⟩ :: Γ) t B (d₂ + r * d₁) →
      HasType μ Γ (.lam r d₁ A t) (.pi r d₁ A B) d₂
  /--
  Pi-Elim: `Γ₁ ⊕ r•Γ₂ = Γ` (raw `r`).  The argument sits at `𝒮_Δ(d₁)`
  (`Δ ≤ d₁⁺`).  If `r ≥ 1` it is typed in mode `μ`; if `r = 0` it is typed in
  `Mode.erased` and `Γ₂` is zeroed.
  -/
  | app (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (r : Nat) (A B : Ty) (f a : Term)
      (d₁ d₂ : Bidegree) (Δ : Nat) :
      HasType μ Γ₁ f (.pi r d₁ A B) d₂ →
      HasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δ d₁) →
      CtxAddMul Γ₁ Γ₂ Γ r →
      (r = 0 → Ctx.isZero Γ₂) →
      Δ ≤ d₁.pos →
      Ty.Closed B →
      HasType μ Γ (.app r (Bidegree.shift Δ d₁) f a) B
        (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos)
  | pair (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (a b : Term) (d₁ d₂ : Bidegree) :
      HasType μ Γ₁ a A d₁ →
      HasType μ Γ₂ b B d₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.pair a b) (.tensor A B) (d₁ + d₂)
  /-- Tensor eliminator (linear split `x :_1 A @ dx`, `y :_1 B @ dy`). -/
  | letPair (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B C : Ty) (u v : Term)
      (dx dy dv : Bidegree) :
      Ty.Closed A →
      Ty.Closed B →
      HasType μ Γ₁ u (.tensor A B) (dx + dy) →
      HasType μ (⟨1, B, dy⟩ :: ⟨1, A, dx⟩ :: Γ₂) v C (dv + dx + dy) →
      CtxAdd Γ₁ Γ₂ Γ →
      Ty.Closed C →
      HasType μ Γ (.letPair u v) C (dx + dy + dv + Bidegree.onePos)
  /--
  Internal directed cube.  The carrier `A` and the endpoints `t0`, `t1` are
  closed (`Ty.Closed` / `Term.Closed`), matching `Ty.Closed` of `iPath`.
  Guarded by `RedWitness` (no Hom endpoints).
  -/
  | iLam (μ : Mode) (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 : Term) (d : Bidegree) :
      Δ ≤ d.pos →
      Ty.Closed A →
      Term.Closed t0 →
      Term.Closed t1 →
      HasType μ Γ t0 A d →
      HasType μ Γ t1 A (Bidegree.shift Δ d) →
      RedWitness t0 d t1 (Bidegree.shift Δ d) Δ →
      HasType μ Γ (.iLam Δ t0 t1) (.iPath Δ A t0 t1) d
  /-- `e @ 0`: projection potential `⟨1,0⟩`. -/
  | iApp0 (μ : Mode) (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 e : Term) (d : Bidegree) :
      HasType μ Γ e (.iPath Δ A t0 t1) d →
      HasType μ Γ (.iApp0 e) A (d + Bidegree.onePos)
  /-- `e @ 1`: activates the `Δ` migration (`Δ ≤ d⁺`) + projection potential. -/
  | iApp1 (μ : Mode) (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 e : Term) (d : Bidegree) :
      Δ ≤ d.pos →
      HasType μ Γ e (.iPath Δ A t0 t1) d →
      HasType μ Γ (.iApp1 e) A (Bidegree.shift Δ d + Bidegree.onePos)
  /--
  Cell-Gen. Endpoints are erased crystals in a zero context. Polarity floor is
  the paper's `Δ_min(k)`, not `k` itself: `Δ_min(k) ≤ d⁻` and
  `d_p⁻ + Δ_min(k) ≤ d_q⁻`.
  -/
  | cell (μ : Mode) (Γ : Ctx) (k : Nat) (A : Ty) (p q : Term) (dp dq dneg : Nat) :
      1 ≤ k →
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      HasType Mode.erased Γ p A ⟨0, dp⟩ →
      HasType Mode.erased Γ q A ⟨0, dq⟩ →
      Ctx.isZero Γ →
      deltaMin k ≤ dneg →
      dp + deltaMin k ≤ dq →
      HasType μ Γ (.cell k A p q dneg) (.hom k A p q) ⟨0, dneg⟩
  /-- refl-k: neutral transition bidegree `⟨0,0⟩` in a zero context. -/
  | refl (μ : Mode) (Γ : Ctx) (k : Nat) (A : Ty) (p : Term) (dp : Nat) :
      1 ≤ k →
      Ty.Closed A →
      Term.Closed p →
      HasType Mode.erased Γ p A ⟨0, dp⟩ →
      Ctx.isZero Γ →
      HasType μ Γ (.refl k p) (.hom k A p p) ⟨0, 0⟩
  /-- comp-k. Closed endpoints stay inert under substitution. -/
  | comp (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A : Ty) (p q w phi1 phi2 : Term)
      (bd₁ bd₂ : Bidegree) :
      1 ≤ k →
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      Term.Closed w →
      HasType μ Γ₁ phi1 (.hom k A p q) bd₁ →
      HasType μ Γ₂ phi2 (.hom k A q w) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.comp k phi1 phi2) (.hom k A p w) (bd₁ + bd₂ + Bidegree.onePos)
  /-- inv-k. Same bidegree, endpoints swapped, zero context, `k ≥ 4`. -/
  | inv (μ : Mode) (Γ : Ctx) (k : Nat) (A : Ty) (p q phi : Term) (bd : Bidegree) :
      4 ≤ k →
      Ctx.isZero Γ →
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      HasType μ Γ phi (.hom k A p q) bd →
      HasType μ Γ (.inv k phi) (.hom k A q p) bd
  /-- whiskerL-k: `f ▹ α` raises dimension by one and bills `⟨1,0⟩`. -/
  | whiskerL (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A : Ty) (p q w f alpha : Term)
      (bdF bdA : Bidegree) :
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      Term.Closed w →
      HasType μ Γ₁ f (.hom k A p q) bdF →
      HasType μ Γ₂ alpha (.hom (k + 1) A q w) bdA →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.whiskerL k f alpha) (.hom (k + 1) A p w)
        (bdF + bdA + Bidegree.onePos)
  /-- whiskerR-k: `α ◃ f`, symmetric to whiskerL. -/
  | whiskerR (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A : Ty) (p q w alpha f : Term)
      (bdA bdF : Bidegree) :
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      Term.Closed w →
      HasType μ Γ₁ alpha (.hom (k + 1) A p q) bdA →
      HasType μ Γ₂ f (.hom k A q w) bdF →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.whiskerR k alpha f) (.hom (k + 1) A p w)
        (bdA + bdF + Bidegree.onePos)
  /-- hcomp-2. Endpoints are tensor pairs of closed terms. -/
  | hcomp2 (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (p1 q1 p2 q2 alpha psi : Term)
      (bd₁ bd₂ : Bidegree) :
      Ty.Closed A →
      Ty.Closed B →
      Term.Closed p1 →
      Term.Closed q1 →
      Term.Closed p2 →
      Term.Closed q2 →
      HasType μ Γ₁ alpha (.hom 2 A p1 q1) bd₁ →
      HasType μ Γ₂ psi (.hom 2 B p2 q2) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.hcomp2 alpha psi)
        (.hom 2 (.tensor A B) (.pair p1 p2) (.pair q1 q2)) (bd₁ + bd₂)
  /-- Assoc-Cell. Three contexts, chained by two `CtxAdd`s. -/
  | assocCell (μ : Mode) (Γ₁ Γ₂ Γ₃ Γ₁₂ Γ : Ctx) (k : Nat) (A : Ty)
      (p1 p2 p3 p4 phi1 phi2 phi3 : Term) (bd1 bd2 bd3 : Bidegree) :
      Ty.Closed A →
      Term.Closed p1 →
      Term.Closed p2 →
      Term.Closed p3 →
      Term.Closed p4 →
      HasType μ Γ₁ phi1 (.hom k A p1 p2) bd1 →
      HasType μ Γ₂ phi2 (.hom k A p2 p3) bd2 →
      HasType μ Γ₃ phi3 (.hom k A p3 p4) bd3 →
      CtxAdd Γ₁ Γ₂ Γ₁₂ →
      CtxAdd Γ₁₂ Γ₃ Γ →
      HasType μ Γ (.assocCell k phi1 phi2 phi3) (.hom (k + 1) A p1 p4)
        (bd1 + bd2 + bd3 + ⟨2, 0⟩)
  /-- Interchange-Cell. Four contexts, chained left to right. -/
  | interchangeCell (μ : Mode) (Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ : Ctx) (A B : Ty)
      (p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 : Term)
      (bda1 bda2 bdb1 bdb2 : Bidegree) :
      Ty.Closed A →
      Ty.Closed B →
      Term.Closed p1 →
      Term.Closed q1 →
      Term.Closed w1 →
      Term.Closed p2 →
      Term.Closed q2 →
      Term.Closed w2 →
      HasType μ Γ₁ a1 (.hom 2 A p1 q1) bda1 →
      HasType μ Γ₂ a2 (.hom 2 A q1 w1) bda2 →
      HasType μ Γ₃ b1 (.hom 2 B p2 q2) bdb1 →
      HasType μ Γ₄ b2 (.hom 2 B q2 w2) bdb2 →
      CtxAdd Γ₁ Γ₂ Γ₁₂ →
      CtxAdd Γ₁₂ Γ₃ Γ₁₂₃ →
      CtxAdd Γ₁₂₃ Γ₄ Γ →
      HasType μ Γ (.interchangeCell a1 a2 b1 b2)
        (.hom 3 (.tensor A B) (.pair p1 p2) (.pair w1 w2))
        (bda1 + bda2 + bdb1 + bdb2 + ⟨2, 0⟩)
  /-- Pentagon-Cell. -/
  | pentagonCell (μ : Mode) (Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ : Ctx) (k : Nat) (A : Ty)
      (p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 : Term) (bd1 bd2 bd3 bd4 : Bidegree) :
      Ty.Closed A →
      Term.Closed p1 →
      Term.Closed p2 →
      Term.Closed p3 →
      Term.Closed p4 →
      Term.Closed p5 →
      HasType μ Γ₁ phi1 (.hom k A p1 p2) bd1 →
      HasType μ Γ₂ phi2 (.hom k A p2 p3) bd2 →
      HasType μ Γ₃ phi3 (.hom k A p3 p4) bd3 →
      HasType μ Γ₄ phi4 (.hom k A p4 p5) bd4 →
      CtxAdd Γ₁ Γ₂ Γ₁₂ →
      CtxAdd Γ₁₂ Γ₃ Γ₁₂₃ →
      CtxAdd Γ₁₂₃ Γ₄ Γ →
      HasType μ Γ (.pentagonCell k phi1 phi2 phi3 phi4) (.hom (k + 2) A p1 p5)
        (bd1 + bd2 + bd3 + bd4 + ⟨3, 0⟩)
  /-- diamond₃ : two parallel 3-cells, summed degree, no extra potential. -/
  | diamond3 (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A : Ty) (p q sL sR : Term)
      (bd₁ bd₂ : Bidegree) :
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      HasType μ Γ₁ sL (.hom 3 A p q) bd₁ →
      HasType μ Γ₂ sR (.hom 3 A p q) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.diamond3 sL sR) (.hom 4 A p q) (bd₁ + bd₂)
  /-- Zamolodchikov cell: same typing as `diamond3`. -/
  | zamolodchikovCell (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A : Ty) (p q sL sR : Term)
      (bd₁ bd₂ : Bidegree) :
      Ty.Closed A →
      Term.Closed p →
      Term.Closed q →
      HasType μ Γ₁ sL (.hom 3 A p q) bd₁ →
      HasType μ Γ₂ sR (.hom 3 A p q) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.zamolodchikovCell sL sR) (.hom 4 A p q) (bd₁ + bd₂)
  /-- Gray swap of two 2-cells into a 3-cell on the tensor. -/
  | graySwap (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (p1 q1 p2 q2 psi1 psi2 : Term)
      (bd₁ bd₂ : Bidegree) :
      Ty.Closed A →
      Ty.Closed B →
      Term.Closed p1 →
      Term.Closed q1 →
      Term.Closed p2 →
      Term.Closed q2 →
      HasType μ Γ₁ psi1 (.hom 2 A p1 q1) bd₁ →
      HasType μ Γ₂ psi2 (.hom 2 B p2 q2) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.graySwap psi1 psi2)
        (.hom 3 (.tensor A B) (.pair p1 p2) (.pair q1 q2)) (bd₁ + bd₂)
  /--
  Closed-motive transport. The paper's motive `B(x)` is a closed type `B`
  here: there is no dependent substitution `B[q/x]`. Endpoints are erased
  crystals in a zero context, with `dp ≤ dq`.
  -/
  | transport (μ : Mode) (Γz Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (p q : Term)
      (dp dq : Nat) (phi u : Term) (bdφ bdu : Bidegree) :
      Ty.Closed A →
      Ty.Closed B →
      Term.Closed p →
      Term.Closed q →
      Ctx.isZero Γz →
      dp ≤ dq →
      HasType Mode.erased Γz p A ⟨0, dp⟩ →
      HasType Mode.erased Γz q A ⟨0, dq⟩ →
      HasType μ Γ₁ phi (.hom 1 A p q) bdφ →
      HasType μ Γ₂ u B bdu →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.transport phi u) B (bdφ + bdu + Bidegree.onePos)
  /--
  Closed-motive `dirJ`. `P` is a closed type annotation, not the paper's
  dependent motive `P(y,z)`. The conclusion type is that same `P`.
  -/
  | dirJ (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A P : Ty) (p q d phi : Term)
      (bdd bdφ : Bidegree) :
      Ty.Closed A →
      Ty.Closed P →
      Term.Closed p →
      Term.Closed q →
      HasType μ Γ₁ d P bdd →
      HasType μ Γ₂ phi (.hom k A p q) bdφ →
      CtxAdd Γ₁ Γ₂ Γ →
      HasType μ Γ (.dirJ P d phi) P (bdd + bdφ + Bidegree.onePos)
  /-- Judgmental conversion. -/
  | conv (μ : Mode) (Γ : Ctx) (t : Term) (A B : Ty) (d : Bidegree) :
      Ty.Closed B →
      HasType μ Γ t A d →
      TyConv A B →
      HasType μ Γ t B d

/-- Convenience: runtime-mode (`μ = 1`) typing. -/
abbrev HasType.runtime (Γ : Ctx) (t : Term) (A : Ty) (d : Bidegree) : Prop :=
  HasType Mode.runtime Γ t A d

/-- Convenience: erased-mode (`μ = 0`) typing. -/
abbrev HasType.erased (Γ : Ctx) (t : Term) (A : Ty) (d : Bidegree) : Prop :=
  HasType Mode.erased Γ t A d

/-! ## Basic consequences -/

/-- Replay any derivation in erased mode (structural rules are mode-polymorphic;
`varZero` already lives in erased mode). -/
theorem HasType.toErased {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : HasType μ Γ t A d) : HasType Mode.erased Γ t A d := by
  induction ht with
  | const _ ℓ dc => exact HasType.const Mode.erased ℓ dc
  | var _ Γ i A d hA hv => exact HasType.var Mode.erased Γ i A d hA hv
  | varZero Γ i A d hA hz hlk hd0 =>
      exact HasType.varZero Γ i A d hA hz hlk hd0
  | weaken0 _ Γ B dB t t' A d hB _ heq ih =>
      exact HasType.weaken0 Mode.erased Γ B dB t t' A d hB ih heq
  | tick _ Γ t A d Δ _ ih => exact HasType.tick Mode.erased Γ t A d Δ ih
  | lam _ Γ r A B t d₁ d₂ hA _ ih =>
      exact HasType.lam Mode.erased Γ r A B t d₁ d₂ hA ih
  | app _ Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ _ _ hadd hz hΔ hB ihf iha =>
      have iha' : HasType (piArgMode Mode.erased r) Γ₂ a A (Bidegree.shift Δ d₁) := by
        simpa [piArgMode_erased] using iha
      exact HasType.app Mode.erased Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ ihf iha' hadd hz hΔ hB
  | pair _ Γ₁ Γ₂ Γ A B a b d₁ d₂ _ _ hadd iha ihb =>
      exact HasType.pair Mode.erased Γ₁ Γ₂ Γ A B a b d₁ d₂ iha ihb hadd
  | letPair _ Γ₁ Γ₂ Γ A B C u v dx dy dv hA hB _ _ hadd hC ihu ihv =>
      exact HasType.letPair Mode.erased Γ₁ Γ₂ Γ A B C u v dx dy dv hA hB ihu ihv hadd hC
  | iLam _ Γ Δ A t0 t1 d hΔ hA hc0 hc1 _ _ hw ih0 ih1 =>
      exact HasType.iLam Mode.erased Γ Δ A t0 t1 d hΔ hA hc0 hc1 ih0 ih1 hw
  | iApp0 _ Γ Δ A t0 t1 e d _ ih =>
      exact HasType.iApp0 Mode.erased Γ Δ A t0 t1 e d ih
  | iApp1 _ Γ Δ A t0 t1 e d hΔ _ ih =>
      exact HasType.iApp1 Mode.erased Γ Δ A t0 t1 e d hΔ ih
  | cell _ Γ k A p q dp dq dneg hk hA hcP hcQ _ _ hz hfloor hpol ihp ihq =>
      exact HasType.cell Mode.erased Γ k A p q dp dq dneg hk hA hcP hcQ ihp ihq hz
        hfloor hpol
  | refl _ Γ k A p dp hk hA hc _ hz ih =>
      exact HasType.refl Mode.erased Γ k A p dp hk hA hc ih hz
  | comp _ Γ₁ Γ₂ Γ k A p q w phi1 phi2 bd₁ bd₂ hk hA hp hq hw _ _ hadd ih1 ih2 =>
      exact HasType.comp Mode.erased Γ₁ Γ₂ Γ k A p q w phi1 phi2 bd₁ bd₂ hk hA hp hq hw
        ih1 ih2 hadd
  | inv _ Γ k A p q phi bd hk hz hA hp hq _ ih =>
      exact HasType.inv Mode.erased Γ k A p q phi bd hk hz hA hp hq ih
  | whiskerL _ Γ₁ Γ₂ Γ k A p q w f alpha bdF bdA hA hp hq hw _ _ hadd ih1 ih2 =>
      exact HasType.whiskerL Mode.erased Γ₁ Γ₂ Γ k A p q w f alpha bdF bdA hA hp hq hw
        ih1 ih2 hadd
  | whiskerR _ Γ₁ Γ₂ Γ k A p q w alpha f bdA bdF hA hp hq hw _ _ hadd ih1 ih2 =>
      exact HasType.whiskerR Mode.erased Γ₁ Γ₂ Γ k A p q w alpha f bdA bdF hA hp hq hw
        ih1 ih2 hadd
  | hcomp2 _ Γ₁ Γ₂ Γ A B p1 q1 p2 q2 alpha psi bd₁ bd₂ hA hB hp1 hq1 hp2 hq2 _ _ hadd
      ih1 ih2 =>
      exact HasType.hcomp2 Mode.erased Γ₁ Γ₂ Γ A B p1 q1 p2 q2 alpha psi bd₁ bd₂
        hA hB hp1 hq1 hp2 hq2 ih1 ih2 hadd
  | assocCell _ Γ₁ Γ₂ Γ₃ Γ₁₂ Γ k A p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3
      hA hp1 hp2 hp3 hp4 _ _ _ h12 h123 ih1 ih2 ih3 =>
      exact HasType.assocCell Mode.erased Γ₁ Γ₂ Γ₃ Γ₁₂ Γ k A p1 p2 p3 p4
        phi1 phi2 phi3 bd1 bd2 bd3 hA hp1 hp2 hp3 hp4 ih1 ih2 ih3 h12 h123
  | interchangeCell _ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B p1 q1 w1 p2 q2 w2 a1 a2 b1 b2
      bda1 bda2 bdb1 bdb2 hA hB hp1 hq1 hw1 hp2 hq2 hw2 _ _ _ _ h12 h123 h4
      ih1 ih2 ih3 ih4 =>
      exact HasType.interchangeCell Mode.erased Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B
        p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 bda1 bda2 bdb1 bdb2
        hA hB hp1 hq1 hw1 hp2 hq2 hw2 ih1 ih2 ih3 ih4 h12 h123 h4
  | pentagonCell _ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ k A p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4
      bd1 bd2 bd3 bd4 hA hp1 hp2 hp3 hp4 hp5 _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      exact HasType.pentagonCell Mode.erased Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ k A
        p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 bd1 bd2 bd3 bd4
        hA hp1 hp2 hp3 hp4 hp5 ih1 ih2 ih3 ih4 h12 h123 h4
  | diamond3 _ Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ hA hp hq _ _ hadd ih1 ih2 =>
      exact HasType.diamond3 Mode.erased Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ hA hp hq
        ih1 ih2 hadd
  | zamolodchikovCell _ Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ hA hp hq _ _ hadd ih1 ih2 =>
      exact HasType.zamolodchikovCell Mode.erased Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂
        hA hp hq ih1 ih2 hadd
  | graySwap _ Γ₁ Γ₂ Γ A B p1 q1 p2 q2 psi1 psi2 bd₁ bd₂ hA hB hp1 hq1 hp2 hq2 _ _
      hadd ih1 ih2 =>
      exact HasType.graySwap Mode.erased Γ₁ Γ₂ Γ A B p1 q1 p2 q2 psi1 psi2 bd₁ bd₂
        hA hB hp1 hq1 hp2 hq2 ih1 ih2 hadd
  | transport _ Γz Γ₁ Γ₂ Γ A B p q dp dq phi u bdφ bdu hA hB hpC hqC hz hpol
      _ _ _ _ hadd ihp ihq ihφ ihu =>
      exact HasType.transport Mode.erased Γz Γ₁ Γ₂ Γ A B p q dp dq phi u bdφ bdu
        hA hB hpC hqC hz hpol ihp ihq ihφ ihu hadd
  | dirJ _ Γ₁ Γ₂ Γ k A P p q d phi bdd bdφ hA hP hpC hqC _ _ hadd ihd ihφ =>
      exact HasType.dirJ Mode.erased Γ₁ Γ₂ Γ k A P p q d phi bdd bdφ
        hA hP hpC hqC ihd ihφ hadd
  | conv _ Γ t A B d hB _ hconv ih =>
      exact HasType.conv Mode.erased Γ t A B d hB ih hconv

/--
Erase-Val.  A runtime crystal term in an already-zero context is erased at
`0•Γ` (equal to `Γ` when `isZero`).
-/
theorem HasType.eraseVal {Γ : Ctx} {t : Term} {A : Ty} {dneg : Nat}
    (ht : HasType Mode.runtime Γ t A ⟨0, dneg⟩) (hz : Ctx.isZero Γ) :
    HasType Mode.erased (Ctx.zeroCtx Γ) t A ⟨0, dneg⟩ := by
  have hΓ : Ctx.zeroCtx Γ = Γ := Ctx.zeroify_eq_of_isZero hz
  rw [hΓ]
  exact ht.toErased

/-- Without `iApp1`, the degree is the context dot plus a residual. -/
theorem HasType.degree_additive {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {D : Bidegree}
    (ht : HasType μ Γ t A D) (hn : Term.noIApp1 t) :
    ∃ dres, D = dres + Ctx.dot Γ := by
  induction ht with
  | const _ _ dc =>
      exact ⟨⟨0, dc⟩, by simp [Ctx.dot_nil, Bidegree.add_zero]⟩
  | var _ _ _ _ _ _ hv =>
      refine ⟨0, ?_⟩
      rw [Bidegree.zero_add, Ctx.VarAt.dot_eq hv]
  | varZero _ _ _ d _ hz _ _ =>
      refine ⟨⟨0, d.neg⟩, ?_⟩
      simp [Ctx.isZero_dot hz, Bidegree.add_zero]
  | weaken0 _ Γ _ _ t _ _ d _ ht' heq ih =>
      have hn' : Term.noIApp1 t :=
        Term.noIApp1.of_shift t 0 (by simpa [heq] using hn)
      obtain ⟨dres, hd⟩ := ih hn'
      refine ⟨dres, ?_⟩
      simpa [Ctx.dot_cons, Bidegree.smul_zero_left, Bidegree.zero_add] using hd
  | tick _ _ t _ d Δ ht' ih =>
      obtain ⟨dres, hd⟩ := ih (by simpa [Term.noIApp1] using hn)
      refine ⟨⟨dres.pos, dres.neg + Δ⟩, ?_⟩
      rw [hd]
      cases dres
      apply Bidegree.ext
      · simp [Bidegree.add_def]
      · simp only [Bidegree.add_def]; omega
  | lam _ Γ r _ _ _ d₁ d₂ _ ht' ih =>
      obtain ⟨dres, hd⟩ := ih (by simpa [Term.noIApp1] using hn)
      have hd' : d₂ + r * d₁ = (dres + Ctx.dot Γ) + r * d₁ := by
        have h := hd
        simp only [Ctx.dot_cons] at h
        calc
          d₂ + r * d₁ = dres + (r * d₁ + Ctx.dot Γ) := h
          _ = dres + r * d₁ + Ctx.dot Γ := by
            simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
          _ = (dres + Ctx.dot Γ) + r * d₁ := by
            simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
      exact ⟨dres, Bidegree.add_right_cancel hd'⟩
  | app _ Γ₁ Γ₂ Γ r _ _ f a _ d₂ _ _ _ hadd hz _ _ ihf iha =>
      have hn' : Term.noIApp1 f ∧ Term.noIApp1 a := by simpa [Term.noIApp1] using hn
      obtain ⟨df, hdf⟩ := ihf hn'.1
      obtain ⟨da, hda⟩ := iha hn'.2
      have hdot := CtxAddU.dot_eq (CtxAddMul.iff.mp hadd)
      by_cases hr : r = 0
      · subst hr
        have hdot2 : Ctx.dot Γ₂ = 0 := Ctx.isZero_dot (hz rfl)
        refine ⟨df + da + Bidegree.onePos, ?_⟩
        simp only [rhat_zero, Bidegree.smul_one, hdot, hdot2, Bidegree.smul_zero_left,
          Bidegree.add_zero, Bidegree.zero_add, hdf, hda, Bidegree.add_assoc,
          Bidegree.add_left_comm, Bidegree.add_comm]
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
        have hrhat : rhat r = r := rhat_of_pos hr1
        refine ⟨df + r * da + Bidegree.onePos, ?_⟩
        simp only [hrhat, hdot, hdf, hda, Bidegree.smul_add, Bidegree.add_assoc,
          Bidegree.add_left_comm, Bidegree.add_comm]
  | pair _ Γ₁ Γ₂ Γ _ _ a b _ _ _ _ hadd iha ihb =>
      have hn' : Term.noIApp1 a ∧ Term.noIApp1 b := by simpa [Term.noIApp1] using hn
      obtain ⟨da, ha⟩ := iha hn'.1
      obtain ⟨db, hb⟩ := ihb hn'.2
      refine ⟨da + db, ?_⟩
      simp only [CtxAdd.dot_eq hadd, ha, hb, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | letPair _ Γ₁ Γ₂ Γ _ _ _ u v dx dy dv _ _ _ _ hadd _ ihu ihv =>
      have hn' : Term.noIApp1 u ∧ Term.noIApp1 v := by simpa [Term.noIApp1] using hn
      obtain ⟨du, hu⟩ := ihu hn'.1
      obtain ⟨dresv, hv⟩ := ihv hn'.2
      have hdv : dv = dresv + Ctx.dot Γ₂ := by
        simp only [Ctx.dot_cons, Bidegree.smul_one] at hv
        have hvEq : dv + (dx + dy) = (dresv + Ctx.dot Γ₂) + (dx + dy) := by
          calc
            dv + (dx + dy) = dv + dx + dy := by simp [Bidegree.add_assoc]
            _ = dresv + (dy + (dx + Ctx.dot Γ₂)) := hv
            _ = (dresv + Ctx.dot Γ₂) + (dx + dy) := by
              simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
        exact Bidegree.add_right_cancel hvEq
      refine ⟨du + dresv + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, hu, hdv, Bidegree.add_assoc,
        Bidegree.add_left_comm, Bidegree.add_comm]
  | iLam _ _ _ _ t0 t1 _ _ _ _ _ _ _ _ ih0 _ =>
      have hn' : Term.noIApp1 t0 ∧ Term.noIApp1 t1 := by simpa [Term.noIApp1] using hn
      obtain ⟨dres, hd⟩ := ih0 hn'.1
      exact ⟨dres, hd⟩
  | iApp0 _ _ _ _ _ _ _ _ _ ih =>
      obtain ⟨dres, hd⟩ := ih (by simpa [Term.noIApp1] using hn)
      refine ⟨dres + Bidegree.onePos, ?_⟩
      rw [hd]
      simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | iApp1 _ _ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by simpa [Term.noIApp1] using hn)
  | cell _ Γ _ _ _ _ _ _ dneg _ _ _ _ _ _ hz _ _ _ _ =>
      refine ⟨⟨0, dneg⟩, ?_⟩
      simp [Ctx.isZero_dot hz, Bidegree.add_zero]
  | refl _ Γ _ _ _ _ _ _ _ _ hz _ =>
      refine ⟨0, ?_⟩
      rw [Ctx.isZero_dot hz, Bidegree.zero_add]
      rfl
  | comp _ _ _ _ _ _ _ _ _ phi1 phi2 _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | inv _ _ _ _ _ _ phi _ _ _ _ _ _ _ ih =>
      exact ih (by simpa [Term.noIApp1] using hn)
  | whiskerL _ _ _ _ _ _ _ _ _ f alpha _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 f ∧ Term.noIApp1 alpha := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | whiskerR _ _ _ _ _ _ _ _ _ alpha f _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 alpha ∧ Term.noIApp1 f := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | hcomp2 _ _ _ _ _ _ _ _ _ _ alpha psi _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 alpha ∧ Term.noIApp1 psi := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | assocCell _ _ _ _ _ _ _ _ _ _ _ _ phi1 phi2 phi3 _ _ _ _ _ _ _ _ _ _ _
      h12 h123 ih1 ih2 ih3 =>
      have hn' : Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 ∧ Term.noIApp1 phi3 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2.1
      obtain ⟨d3, h3⟩ := ih3 hn'.2.2
      refine ⟨d1 + d2 + d3 + ⟨2, 0⟩, ?_⟩
      simp only [CtxAdd.dot_eq h12, CtxAdd.dot_eq h123, h1, h2, h3,
        Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | interchangeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 b1 b2 _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ h12 h123 hAdd ih1 ih2 ih3 ih4 =>
      have hn' : Term.noIApp1 a1 ∧ Term.noIApp1 a2 ∧ Term.noIApp1 b1 ∧ Term.noIApp1 b2 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2.1
      obtain ⟨d3, h3⟩ := ih3 hn'.2.2.1
      obtain ⟨d4, h4⟩ := ih4 hn'.2.2.2
      refine ⟨d1 + d2 + d3 + d4 + ⟨2, 0⟩, ?_⟩
      simp only [CtxAdd.dot_eq h12, CtxAdd.dot_eq h123, CtxAdd.dot_eq hAdd, h1, h2, h3, h4,
        Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | pentagonCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ phi1 phi2 phi3 phi4 _ _ _ _
      _ _ _ _ _ _ _ _ _ _ h12 h123 hAdd ih1 ih2 ih3 ih4 =>
      have hn' : Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 ∧ Term.noIApp1 phi3 ∧
          Term.noIApp1 phi4 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2.1
      obtain ⟨d3, h3⟩ := ih3 hn'.2.2.1
      obtain ⟨d4, h4⟩ := ih4 hn'.2.2.2
      refine ⟨d1 + d2 + d3 + d4 + ⟨3, 0⟩, ?_⟩
      simp only [CtxAdd.dot_eq h12, CtxAdd.dot_eq h123, CtxAdd.dot_eq hAdd, h1, h2, h3, h4,
        Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | diamond3 _ _ _ _ _ _ _ sL sR _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 sL ∧ Term.noIApp1 sR := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | zamolodchikovCell _ _ _ _ _ _ _ sL sR _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 sL ∧ Term.noIApp1 sR := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | graySwap _ _ _ _ _ _ _ _ _ _ psi1 psi2 _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 psi1 ∧ Term.noIApp1 psi2 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | transport _ _ _ _ _ _ _ _ _ _ _ phi u _ _ _ _ _ _ _ _ _ _ _ _ hadd
      _ _ ihφ ihu =>
      have hn' : Term.noIApp1 phi ∧ Term.noIApp1 u := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ihφ hn'.1
      obtain ⟨d2, h2⟩ := ihu hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | dirJ _ _ _ _ _ _ _ _ _ d phi _ _ _ _ _ _ _ _ hadd ihd ihφ =>
      have hn' : Term.noIApp1 d ∧ Term.noIApp1 phi := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ihd hn'.1
      obtain ⟨d2, h2⟩ := ihφ hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | conv _ _ _ _ _ _ _ _ _ ih =>
      exact ih hn

theorem HasType.weaken0' {μ : Mode} (Γ : Ctx) (B : Ty) (dB : Bidegree) (t : Term)
    (A : Ty) (d : Bidegree) (hB : Ty.Closed B) (ht : HasType μ Γ t A d) :
    HasType μ (⟨0, B, dB⟩ :: Γ) (Term.shift 0 t) (Ty.shift 0 A) d :=
  HasType.weaken0 μ Γ B dB t (Term.shift 0 t) A d hB ht rfl

theorem HasType.var0 {μ : Mode} (A : Ty) (d : Bidegree) (hA : Ty.Closed A) :
    HasType μ [⟨1, A, d⟩] (.var 0) A d :=
  HasType.var μ _ 0 A d hA (Ctx.VarAt.here_nil A d)

/-- `Const` followed by arbitrary unused slots. -/
theorem HasType.const_unused {μ : Mode} (ℓ dc : Nat) (B : Ty) (dB : Bidegree)
    (hB : Ty.Closed B) :
    HasType μ [⟨0, B, dB⟩] (.const dc) (.base ℓ) ⟨0, dc⟩ := by
  have h := HasType.weaken0 μ [] B dB (.const dc) (.const dc) (.base ℓ) ⟨0, dc⟩ hB
    (HasType.const μ ℓ dc) rfl
  exact h

/-- Reflexivity instance of judgmental conversion. -/
theorem HasType.conv_of_refl {μ : Mode} (Γ : Ctx) (t : Term) (A : Ty) (d : Bidegree)
    (hA : Ty.Closed A) (ht : HasType μ Γ t A d) : HasType μ Γ t A d :=
  HasType.conv μ Γ t A A d hA ht (TyConv.refl A)

/-! ## Weak-coherence degree identities (pure `Bidegree` arithmetic) -/

theorem Bidegree.shift_one_ne_add_one (d : Bidegree) (hpos : 1 ≤ d.pos) :
    Bidegree.shift 1 d ≠ d + ⟨1, 1⟩ := by
  intro h
  have := congrArg Bidegree.pos h
  simp only [Bidegree.shift_def, Bidegree.add_def] at this
  omega

theorem tick1_degree_eq (d : Bidegree) :
    (⟨d.pos, d.neg + 1⟩ : Bidegree) = Bidegree.shift 1 (d + Bidegree.onePos) := by
  cases d
  apply Bidegree.ext
  · simp only [Bidegree.add_def, Bidegree.onePos_def, Bidegree.shift]; omega
  · simp only [Bidegree.add_def, Bidegree.onePos_def, Bidegree.shift]

/-! ## Context algebra for open substitution -/

namespace CtxAddU

theorem shape_eq {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ) :
    Ctx.shape Γ₁ = Ctx.shape Γ₂ ∧ Ctx.shape Γ₁ = Ctx.shape Γ := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ih => exact ⟨by simp [Ctx.shape_cons, ih.1], by simp [Ctx.shape_cons, ih.2]⟩

theorem length_eq {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ) :
    Γ₁.length = Γ₂.length ∧ Γ₁.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem closed_left {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ)
    (hΓ : Ctx.Closed Γ) : Ctx.Closed Γ₁ :=
  Ctx.Closed.of_shape hΓ h.shape_eq.2

theorem closed_right {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ)
    (hΓ : Ctx.Closed Γ) : Ctx.Closed Γ₂ :=
  Ctx.Closed.of_shape hΓ (h.shape_eq.1.symm.trans h.shape_eq.2)

/-- Functionality of the sum. -/
theorem unique {u : Nat} {Γ₁ Γ₂ Γ Γ' : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ)
    (h' : CtxAddU u Γ₁ Γ₂ Γ') : Γ = Γ' := by
  induction h generalizing Γ' with
  | nil => cases h'; rfl
  | cons _ ih =>
      cases h' with
      | cons h'' => rw [ih h'']

/-- Existence of the sum when skeletons agree. -/
theorem exists_of_shape {u : Nat} : ∀ {Γ₁ Γ₂ : Ctx},
    Ctx.shape Γ₁ = Ctx.shape Γ₂ → ∃ Γ, CtxAddU u Γ₁ Γ₂ Γ
  | [], [], _ => ⟨[], CtxAddU.nil⟩
  | [], _ :: _, h => by simp [Ctx.shape] at h
  | _ :: _, [], h => by simp [Ctx.shape] at h
  | ⟨p, A, d⟩ :: Γ₁, ⟨q, A', d'⟩ :: Γ₂, h => by
      simp only [Ctx.shape_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hA, hd⟩, h'⟩ := h
      subst hA; subst hd
      obtain ⟨Γ, hΓ⟩ := exists_of_shape (u := u) h'
      exact ⟨_, CtxAddU.cons hΓ⟩

/-- Zero scalar: the sum is the left summand. -/
theorem zero_scalar {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU 0 Γ₁ Γ₂ Γ) : Γ = Γ₁ := by
  induction h with
  | nil => rfl
  | cons _ ih => simp only [Nat.zero_mul, Nat.add_zero, ih]

/-- Zero left summand with scalar `1`: the sum is the right summand. -/
theorem zero_left_one {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU 1 Γ₁ Γ₂ Γ)
    (hz : Ctx.isZero Γ₁) : Γ = Γ₂ := by
  induction h with
  | nil => rfl
  | cons _ ih =>
      obtain ⟨h1, h2⟩ := hz
      simp only at h1
      simp only [h1, Nat.zero_add, Nat.one_mul, ih h2]

theorem isZero_left {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ)
    (hz : Ctx.isZero Γ) : Ctx.isZero Γ₁ := by
  induction h with
  | nil => trivial
  | cons _ ih =>
      obtain ⟨h1, h2⟩ := hz
      exact ⟨by simp only at h1; exact (Nat.eq_zero_of_add_eq_zero h1).1, ih h2⟩

theorem append {u : Nat} {Xp Xq X Yp Yq Y : Ctx}
    (hX : CtxAddU u Xp Xq X) (hY : CtxAddU u Yp Yq Y) :
    CtxAddU u (Xp ++ Yp) (Xq ++ Yq) (X ++ Y) := by
  induction hX with
  | nil => exact hY
  | cons _ ih => exact CtxAddU.cons ih

/-- Split a sum along an append with a distinguished entry in the middle. -/
theorem append_inv {u : Nat} : ∀ {X Y P Q : Ctx} {r : Nat} {A : Ty} {d : Bidegree},
    CtxAddU u P Q (X ++ ⟨r, A, d⟩ :: Y) →
    ∃ Xp Xq p q Yp Yq,
      P = Xp ++ ⟨p, A, d⟩ :: Yp ∧ Q = Xq ++ ⟨q, A, d⟩ :: Yq ∧
      p + u * q = r ∧ CtxAddU u Xp Xq X ∧ CtxAddU u Yp Yq Y
  | [], Y, P, Q, r, A, d, h => by
      simp only [List.nil_append] at h
      cases h with
      | cons h' =>
          exact ⟨[], [], _, _, _, _, rfl, rfl, rfl, CtxAddU.nil, h'⟩
  | e :: X, Y, P, Q, r, A, d, h => by
      simp only [List.cons_append] at h
      cases h with
      | cons h' =>
          obtain ⟨Xp, Xq, p, q, Yp, Yq, hP, hQ, hr, hX, hY⟩ := append_inv h'
          refine ⟨_ :: Xp, _ :: Xq, p, q, Yp, Yq, ?_, ?_, hr, CtxAddU.cons hX, hY⟩
          · rw [hP]; rfl
          · rw [hQ]; rfl

/--
Recombination used by `pair` / `app` / `letPair` in open substitution:
`Y = Yf + u•Ya`, `Rf = Yf + rf•Γ₂`, `Ra = Ya + ra•Γ₂`  ⟹
`R = Y + (rf + u·ra)•Γ₂` exists with `R = Rf + u•Ra`.
-/
theorem recombine_arith (p q s u rf ra : Nat) :
    (p + rf * s) + u * (q + ra * s) = (p + u * q) + (rf + u * ra) * s := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem recombine {u rf ra : Nat} {Yf Ya Y : Ctx} (h : CtxAddU u Yf Ya Y) :
    ∀ {Γ₂ Rf Ra : Ctx}, CtxAddU rf Yf Γ₂ Rf → CtxAddU ra Ya Γ₂ Ra →
    ∃ R, CtxAddU (rf + u * ra) Y Γ₂ R ∧ CtxAddU u Rf Ra R := by
  induction h with
  | nil =>
      intro Γ₂ Rf Ra h1 h2
      cases h1; cases h2
      exact ⟨[], CtxAddU.nil, CtxAddU.nil⟩
  | @cons p q A d Yf' Ya' Y' h ih =>
      intro Γ₂ Rf Ra h1 h2
      cases h1 with
      | @cons p1 s1 A1 d1 Yf1 Γ₂1 Rf1 h1' =>
          cases h2 with
          | @cons q2 s2 A2 d2 Ya2 Γ₂2 Ra2 h2' =>
              obtain ⟨R, hR1, hR2⟩ := ih h1' h2'
              refine ⟨_ :: R, CtxAddU.cons hR1, ?_⟩
              have := CtxAddU.cons (p := p + rf * s1) (q := q + ra * s1) (A := A) (d := d) hR2
              rwa [recombine_arith] at this

end CtxAddU

end QCDTT
