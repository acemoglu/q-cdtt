/-
  Q-CDTT — De Bruijn scoping and variable-occurrence infrastructure.

  `Ty.Scoped` / `Term.Scoped` are the dependent-scope predicates: a binder
  raises the scope, and a `Π` codomain is scoped at `n + 1`. That is stricter
  than `Ty.closedAt` on `Π`, which does not open the codomain. Consequently
  `Ty.Closed A → Ty.Scoped 0 A`, and the converse is false.

  `Ty.subst k s` replaces index `k` and lowers every free index `> k`.
  It does not leave indices above `k` untouched.
-/
import LeanProof.QCDTT.Syntax

namespace QCDTT

/-! ## Scoping -/

mutual

/-- Free de Bruijn variables of a type are `< n`. `Π` opens its codomain. -/
def Ty.Scoped (n : Nat) : Ty → Prop
  | .univ _ => True
  | .base _ => True
  | .pi _ _ A B => Ty.Scoped n A ∧ Ty.Scoped (n + 1) B
  | .tensor A B => Ty.Scoped n A ∧ Ty.Scoped n B
  | .iPath _ A t0 t1 => Ty.Scoped n A ∧ Term.Scoped n t0 ∧ Term.Scoped n t1
  | .hom _ A p q => Ty.Scoped n A ∧ Term.Scoped n p ∧ Term.Scoped n q

/-- Free de Bruijn variables of a term are `< n`. Binders raise the scope. -/
def Term.Scoped (n : Nat) : Term → Prop
  | .var i => i < n
  | .const _ => True
  | .lam _ _ A t => Ty.Scoped n A ∧ Term.Scoped (n + 1) t
  | .app _ _ f a => Term.Scoped n f ∧ Term.Scoped n a
  | .pair a b => Term.Scoped n a ∧ Term.Scoped n b
  | .letPair u b => Term.Scoped n u ∧ Term.Scoped (n + 2) b
  | .tick _ t => Term.Scoped n t
  | .iLam _ t0 t1 => Term.Scoped n t0 ∧ Term.Scoped n t1
  | .iApp0 e => Term.Scoped n e
  | .iApp1 e => Term.Scoped n e
  | .cell _ A p q _ => Ty.Scoped n A ∧ Term.Scoped n p ∧ Term.Scoped n q
  | .refl _ p => Term.Scoped n p
  | .comp _ phi1 phi2 => Term.Scoped n phi1 ∧ Term.Scoped n phi2
  | .inv _ phi => Term.Scoped n phi
  | .whiskerL _ f alpha => Term.Scoped n f ∧ Term.Scoped n alpha
  | .whiskerR _ alpha f => Term.Scoped n alpha ∧ Term.Scoped n f
  | .hcomp2 alpha psi => Term.Scoped n alpha ∧ Term.Scoped n psi
  | .assocCell _ phi1 phi2 phi3 =>
      Term.Scoped n phi1 ∧ Term.Scoped n phi2 ∧ Term.Scoped n phi3
  | .interchangeCell a1 a2 b1 b2 =>
      Term.Scoped n a1 ∧ Term.Scoped n a2 ∧ Term.Scoped n b1 ∧ Term.Scoped n b2
  | .pentagonCell _ phi1 phi2 phi3 phi4 =>
      Term.Scoped n phi1 ∧ Term.Scoped n phi2 ∧ Term.Scoped n phi3 ∧ Term.Scoped n phi4
  | .diamond3 sL sR => Term.Scoped n sL ∧ Term.Scoped n sR
  | .zamolodchikovCell sL sR => Term.Scoped n sL ∧ Term.Scoped n sR
  | .graySwap psi1 psi2 => Term.Scoped n psi1 ∧ Term.Scoped n psi2
  | .transport phi u => Term.Scoped n phi ∧ Term.Scoped n u
  | .dirJ P d phi => Ty.Scoped (n + 2) P ∧ Term.Scoped n d ∧ Term.Scoped n phi

end

mutual

theorem Ty.scoped_mono (A : Ty) {n m : Nat} (hn : n ≤ m) (h : Ty.Scoped n A) :
    Ty.Scoped m A := by
  cases A with
  | univ _ => trivial
  | base _ => trivial
  | pi _ _ A B =>
      exact ⟨Ty.scoped_mono A hn h.1, Ty.scoped_mono B (Nat.succ_le_succ hn) h.2⟩
  | tensor A B =>
      exact ⟨Ty.scoped_mono A hn h.1, Ty.scoped_mono B hn h.2⟩
  | iPath _ A t0 t1 =>
      exact ⟨Ty.scoped_mono A hn h.1, Term.scoped_mono t0 hn h.2.1,
        Term.scoped_mono t1 hn h.2.2⟩
  | hom _ A p q =>
      exact ⟨Ty.scoped_mono A hn h.1, Term.scoped_mono p hn h.2.1,
        Term.scoped_mono q hn h.2.2⟩

theorem Term.scoped_mono (t : Term) {n m : Nat} (hn : n ≤ m) (h : Term.Scoped n t) :
    Term.Scoped m t := by
  cases t with
  | var i =>
      simp only [Term.Scoped] at h ⊢
      omega
  | const _ => trivial
  | lam _ _ A body =>
      exact ⟨Ty.scoped_mono A hn h.1, Term.scoped_mono body (Nat.succ_le_succ hn) h.2⟩
  | app _ _ f a =>
      exact ⟨Term.scoped_mono f hn h.1, Term.scoped_mono a hn h.2⟩
  | pair a b =>
      exact ⟨Term.scoped_mono a hn h.1, Term.scoped_mono b hn h.2⟩
  | letPair u b =>
      exact ⟨Term.scoped_mono u hn h.1, Term.scoped_mono b (Nat.add_le_add_right hn 2) h.2⟩
  | tick _ u => exact Term.scoped_mono u hn h
  | iLam _ t0 t1 =>
      exact ⟨Term.scoped_mono t0 hn h.1, Term.scoped_mono t1 hn h.2⟩
  | iApp0 e => exact Term.scoped_mono e hn h
  | iApp1 e => exact Term.scoped_mono e hn h
  | cell _ A p q _ =>
      exact ⟨Ty.scoped_mono A hn h.1, Term.scoped_mono p hn h.2.1, Term.scoped_mono q hn h.2.2⟩
  | refl _ p => exact Term.scoped_mono p hn h
  | comp _ phi1 phi2 =>
      exact ⟨Term.scoped_mono phi1 hn h.1, Term.scoped_mono phi2 hn h.2⟩
  | inv _ phi => exact Term.scoped_mono phi hn h
  | whiskerL _ f alpha =>
      exact ⟨Term.scoped_mono f hn h.1, Term.scoped_mono alpha hn h.2⟩
  | whiskerR _ alpha f =>
      exact ⟨Term.scoped_mono alpha hn h.1, Term.scoped_mono f hn h.2⟩
  | hcomp2 alpha psi =>
      exact ⟨Term.scoped_mono alpha hn h.1, Term.scoped_mono psi hn h.2⟩
  | assocCell _ phi1 phi2 phi3 =>
      exact ⟨Term.scoped_mono phi1 hn h.1, Term.scoped_mono phi2 hn h.2.1,
        Term.scoped_mono phi3 hn h.2.2⟩
  | interchangeCell a1 a2 b1 b2 =>
      exact ⟨Term.scoped_mono a1 hn h.1, Term.scoped_mono a2 hn h.2.1,
        Term.scoped_mono b1 hn h.2.2.1, Term.scoped_mono b2 hn h.2.2.2⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      exact ⟨Term.scoped_mono phi1 hn h.1, Term.scoped_mono phi2 hn h.2.1,
        Term.scoped_mono phi3 hn h.2.2.1, Term.scoped_mono phi4 hn h.2.2.2⟩
  | diamond3 sL sR =>
      exact ⟨Term.scoped_mono sL hn h.1, Term.scoped_mono sR hn h.2⟩
  | zamolodchikovCell sL sR =>
      exact ⟨Term.scoped_mono sL hn h.1, Term.scoped_mono sR hn h.2⟩
  | graySwap psi1 psi2 =>
      exact ⟨Term.scoped_mono psi1 hn h.1, Term.scoped_mono psi2 hn h.2⟩
  | transport phi u =>
      exact ⟨Term.scoped_mono phi hn h.1, Term.scoped_mono u hn h.2⟩
  | dirJ P d phi =>
      exact ⟨Ty.scoped_mono P (Nat.add_le_add_right hn 2) h.1,
        Term.scoped_mono d hn h.2.1, Term.scoped_mono phi hn h.2.2⟩

end

mutual

theorem Ty.shift_scoped (A : Ty) (n c : Nat) (h : Ty.Scoped n A) :
    Ty.Scoped (n + 1) (Ty.shift c A) := by
  cases A with
  | univ _ => trivial
  | base _ => trivial
  | pi _ _ A B =>
      exact ⟨Ty.shift_scoped A n c h.1, Ty.shift_scoped B (n + 1) (c + 1) h.2⟩
  | tensor A B =>
      exact ⟨Ty.shift_scoped A n c h.1, Ty.shift_scoped B n c h.2⟩
  | iPath _ A t0 t1 =>
      exact ⟨Ty.shift_scoped A n c h.1, Term.shift_scoped t0 n c h.2.1,
        Term.shift_scoped t1 n c h.2.2⟩
  | hom _ A p q =>
      exact ⟨Ty.shift_scoped A n c h.1, Term.shift_scoped p n c h.2.1,
        Term.shift_scoped q n c h.2.2⟩

theorem Term.shift_scoped (t : Term) (n c : Nat) (h : Term.Scoped n t) :
    Term.Scoped (n + 1) (Term.shift c t) := by
  cases t with
  | var i =>
      simp only [Term.Scoped] at h
      by_cases hc : c ≤ i
      · simp only [Term.shift, hc, ↓reduceIte, Term.Scoped]
        omega
      · simp only [Term.shift, hc, ↓reduceIte, Term.Scoped]
        omega
  | const _ => trivial
  | lam _ _ A body =>
      exact ⟨Ty.shift_scoped A n c h.1, Term.shift_scoped body (n + 1) (c + 1) h.2⟩
  | app _ _ f a =>
      exact ⟨Term.shift_scoped f n c h.1, Term.shift_scoped a n c h.2⟩
  | pair a b =>
      exact ⟨Term.shift_scoped a n c h.1, Term.shift_scoped b n c h.2⟩
  | letPair u b =>
      exact ⟨Term.shift_scoped u n c h.1, Term.shift_scoped b (n + 2) (c + 2) h.2⟩
  | tick _ u => exact Term.shift_scoped u n c h
  | iLam _ t0 t1 =>
      exact ⟨Term.shift_scoped t0 n c h.1, Term.shift_scoped t1 n c h.2⟩
  | iApp0 e => exact Term.shift_scoped e n c h
  | iApp1 e => exact Term.shift_scoped e n c h
  | cell _ A p q _ =>
      exact ⟨Ty.shift_scoped A n c h.1, Term.shift_scoped p n c h.2.1,
        Term.shift_scoped q n c h.2.2⟩
  | refl _ p => exact Term.shift_scoped p n c h
  | comp _ phi1 phi2 =>
      exact ⟨Term.shift_scoped phi1 n c h.1, Term.shift_scoped phi2 n c h.2⟩
  | inv _ phi => exact Term.shift_scoped phi n c h
  | whiskerL _ f alpha =>
      exact ⟨Term.shift_scoped f n c h.1, Term.shift_scoped alpha n c h.2⟩
  | whiskerR _ alpha f =>
      exact ⟨Term.shift_scoped alpha n c h.1, Term.shift_scoped f n c h.2⟩
  | hcomp2 alpha psi =>
      exact ⟨Term.shift_scoped alpha n c h.1, Term.shift_scoped psi n c h.2⟩
  | assocCell _ phi1 phi2 phi3 =>
      exact ⟨Term.shift_scoped phi1 n c h.1, Term.shift_scoped phi2 n c h.2.1,
        Term.shift_scoped phi3 n c h.2.2⟩
  | interchangeCell a1 a2 b1 b2 =>
      exact ⟨Term.shift_scoped a1 n c h.1, Term.shift_scoped a2 n c h.2.1,
        Term.shift_scoped b1 n c h.2.2.1, Term.shift_scoped b2 n c h.2.2.2⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      exact ⟨Term.shift_scoped phi1 n c h.1, Term.shift_scoped phi2 n c h.2.1,
        Term.shift_scoped phi3 n c h.2.2.1, Term.shift_scoped phi4 n c h.2.2.2⟩
  | diamond3 sL sR =>
      exact ⟨Term.shift_scoped sL n c h.1, Term.shift_scoped sR n c h.2⟩
  | zamolodchikovCell sL sR =>
      exact ⟨Term.shift_scoped sL n c h.1, Term.shift_scoped sR n c h.2⟩
  | graySwap psi1 psi2 =>
      exact ⟨Term.shift_scoped psi1 n c h.1, Term.shift_scoped psi2 n c h.2⟩
  | transport phi u =>
      exact ⟨Term.shift_scoped phi n c h.1, Term.shift_scoped u n c h.2⟩
  | dirJ P d phi =>
      exact ⟨by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            Ty.shift_scoped P (n + 2) (c + 2) h.1,
        Term.shift_scoped d n c h.2.1, Term.shift_scoped phi n c h.2.2⟩

end

/-- Iterate `Ty.shift 0`, matching `Term.shiftN`. -/
def Ty.shiftN : Nat → Ty → Ty
  | 0, A => A
  | n + 1, A => Ty.shift 0 (Ty.shiftN n A)

@[simp] theorem Ty.shiftN_zero (A : Ty) : Ty.shiftN 0 A = A := rfl
@[simp] theorem Ty.shiftN_succ (n : Nat) (A : Ty) :
    Ty.shiftN (n + 1) A = Ty.shift 0 (Ty.shiftN n A) := rfl

theorem Ty.shiftN_scoped (m : Nat) (A : Ty) (n : Nat) (h : Ty.Scoped n A) :
    Ty.Scoped (n + m) (Ty.shiftN m A) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      simpa [Ty.shiftN_succ, Nat.add_assoc, Nat.add_comm 1] using
        Ty.shift_scoped (Ty.shiftN m A) (n + m) 0 ih

theorem Term.shiftN_scoped (m : Nat) (t : Term) (n : Nat) (h : Term.Scoped n t) :
    Term.Scoped (n + m) (Term.shiftN m t) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      simpa [Term.shiftN_succ, Nat.add_assoc, Nat.add_comm 1] using
        Term.shift_scoped (Term.shiftN m t) (n + m) 0 ih

theorem Term.shift_shiftN (k : Nat) (a : Term) :
    Term.shift 0 (Term.shiftN k a) = Term.shiftN (k + 1) a := by
  simp [Term.shiftN_succ]

theorem Term.shift_shift_shiftN (k : Nat) (a : Term) :
    Term.shift 0 (Term.shift 0 (Term.shiftN k a)) = Term.shiftN (k + 2) a := by
  simp [Term.shiftN_succ]

-- `subst k (shiftN k a)` drops one scope level. `k = 0` is `subst 0 a`.
mutual

theorem Ty.subst_wk_scoped (B : Ty) (n k : Nat) (a : Term)
    (hB : Ty.Scoped (n + k + 1) B) (ha : Term.Scoped n a) :
    Ty.Scoped (n + k) (Ty.subst k (Term.shiftN k a) B) := by
  cases B with
  | univ _ => trivial
  | base _ => trivial
  | pi _ _ A B =>
      simp only [Ty.subst, Term.shift_shiftN]
      exact ⟨Ty.subst_wk_scoped A n k a hB.1 ha,
        Ty.subst_wk_scoped B n (k + 1) a hB.2 ha⟩
  | tensor A B =>
      exact ⟨Ty.subst_wk_scoped A n k a hB.1 ha, Ty.subst_wk_scoped B n k a hB.2 ha⟩
  | iPath _ A t0 t1 =>
      exact ⟨Ty.subst_wk_scoped A n k a hB.1 ha,
        Term.subst_wk_scoped t0 n k a hB.2.1 ha,
        Term.subst_wk_scoped t1 n k a hB.2.2 ha⟩
  | hom _ A p q =>
      exact ⟨Ty.subst_wk_scoped A n k a hB.1 ha,
        Term.subst_wk_scoped p n k a hB.2.1 ha,
        Term.subst_wk_scoped q n k a hB.2.2 ha⟩

theorem Term.subst_wk_scoped (t : Term) (n k : Nat) (a : Term)
    (ht : Term.Scoped (n + k + 1) t) (ha : Term.Scoped n a) :
    Term.Scoped (n + k) (Term.subst k (Term.shiftN k a) t) := by
  cases t with
  | var i =>
      simp only [Term.Scoped] at ht
      simp only [Term.subst]
      by_cases heq : i = k
      · simp only [heq, ↓reduceIte]
        exact Term.shiftN_scoped k a n ha
      · by_cases hlt : k < i
        · simp only [heq, hlt, ↓reduceIte, Term.Scoped]
          omega
        · simp only [heq, hlt, ↓reduceIte, Term.Scoped]
          omega
  | const _ => trivial
  | lam _ _ A body =>
      simp only [Term.subst, Term.shift_shiftN]
      exact ⟨Ty.subst_wk_scoped A n k a ht.1 ha,
        Term.subst_wk_scoped body n (k + 1) a ht.2 ha⟩
  | app _ _ f b =>
      exact ⟨Term.subst_wk_scoped f n k a ht.1 ha, Term.subst_wk_scoped b n k a ht.2 ha⟩
  | pair b c =>
      exact ⟨Term.subst_wk_scoped b n k a ht.1 ha, Term.subst_wk_scoped c n k a ht.2 ha⟩
  | letPair u b =>
      simp only [Term.subst, Term.shift_shift_shiftN]
      exact ⟨Term.subst_wk_scoped u n k a ht.1 ha,
        Term.subst_wk_scoped b n (k + 2) a ht.2 ha⟩
  | tick _ u => exact Term.subst_wk_scoped u n k a ht ha
  | iLam _ t0 t1 =>
      exact ⟨Term.subst_wk_scoped t0 n k a ht.1 ha, Term.subst_wk_scoped t1 n k a ht.2 ha⟩
  | iApp0 e => exact Term.subst_wk_scoped e n k a ht ha
  | iApp1 e => exact Term.subst_wk_scoped e n k a ht ha
  | cell _ A p q _ =>
      exact ⟨Ty.subst_wk_scoped A n k a ht.1 ha, Term.subst_wk_scoped p n k a ht.2.1 ha,
        Term.subst_wk_scoped q n k a ht.2.2 ha⟩
  | refl _ p => exact Term.subst_wk_scoped p n k a ht ha
  | comp _ phi1 phi2 =>
      exact ⟨Term.subst_wk_scoped phi1 n k a ht.1 ha, Term.subst_wk_scoped phi2 n k a ht.2 ha⟩
  | inv _ phi => exact Term.subst_wk_scoped phi n k a ht ha
  | whiskerL _ f alpha =>
      exact ⟨Term.subst_wk_scoped f n k a ht.1 ha, Term.subst_wk_scoped alpha n k a ht.2 ha⟩
  | whiskerR _ alpha f =>
      exact ⟨Term.subst_wk_scoped alpha n k a ht.1 ha, Term.subst_wk_scoped f n k a ht.2 ha⟩
  | hcomp2 alpha psi =>
      exact ⟨Term.subst_wk_scoped alpha n k a ht.1 ha, Term.subst_wk_scoped psi n k a ht.2 ha⟩
  | assocCell _ phi1 phi2 phi3 =>
      exact ⟨Term.subst_wk_scoped phi1 n k a ht.1 ha, Term.subst_wk_scoped phi2 n k a ht.2.1 ha,
        Term.subst_wk_scoped phi3 n k a ht.2.2 ha⟩
  | interchangeCell a1 a2 b1 b2 =>
      exact ⟨Term.subst_wk_scoped a1 n k a ht.1 ha, Term.subst_wk_scoped a2 n k a ht.2.1 ha,
        Term.subst_wk_scoped b1 n k a ht.2.2.1 ha, Term.subst_wk_scoped b2 n k a ht.2.2.2 ha⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      exact ⟨Term.subst_wk_scoped phi1 n k a ht.1 ha, Term.subst_wk_scoped phi2 n k a ht.2.1 ha,
        Term.subst_wk_scoped phi3 n k a ht.2.2.1 ha,
        Term.subst_wk_scoped phi4 n k a ht.2.2.2 ha⟩
  | diamond3 sL sR =>
      exact ⟨Term.subst_wk_scoped sL n k a ht.1 ha, Term.subst_wk_scoped sR n k a ht.2 ha⟩
  | zamolodchikovCell sL sR =>
      exact ⟨Term.subst_wk_scoped sL n k a ht.1 ha, Term.subst_wk_scoped sR n k a ht.2 ha⟩
  | graySwap psi1 psi2 =>
      exact ⟨Term.subst_wk_scoped psi1 n k a ht.1 ha, Term.subst_wk_scoped psi2 n k a ht.2 ha⟩
  | transport phi u =>
      exact ⟨Term.subst_wk_scoped phi n k a ht.1 ha, Term.subst_wk_scoped u n k a ht.2 ha⟩
  | dirJ P d phi =>
      exact ⟨by
          simpa [Term.shiftN_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            Ty.subst_wk_scoped P n (k + 2) a ht.1 ha,
        Term.subst_wk_scoped d n k a ht.2.1 ha,
        Term.subst_wk_scoped phi n k a ht.2.2 ha⟩

end

theorem Ty.subst_scoped {n : Nat} {B : Ty} {a : Term}
    (hB : Ty.Scoped (n + 1) B) (ha : Term.Scoped n a) :
    Ty.Scoped n (Ty.subst 0 a B) := by
  simpa using Ty.subst_wk_scoped B n 0 a hB ha

theorem Term.subst_scoped {n : Nat} {t : Term} {a : Term}
    (ht : Term.Scoped (n + 1) t) (ha : Term.Scoped n a) :
    Term.Scoped n (Term.subst 0 a t) := by
  simpa using Term.subst_wk_scoped t n 0 a ht ha

/-! ## Occurrence -/

mutual

def Ty.occurs (i : Nat) : Ty → Bool
  | .univ _ => false
  | .base _ => false
  | .pi _ _ A B => Ty.occurs i A || Ty.occurs (i + 1) B
  | .tensor A B => Ty.occurs i A || Ty.occurs i B
  | .iPath _ A t0 t1 => Ty.occurs i A || Term.occurs i t0 || Term.occurs i t1
  | .hom _ A p q => Ty.occurs i A || Term.occurs i p || Term.occurs i q

def Term.occurs (i : Nat) : Term → Bool
  | .var j => decide (j = i)
  | .const _ => false
  | .lam _ _ A t => Ty.occurs i A || Term.occurs (i + 1) t
  | .app _ _ f a => Term.occurs i f || Term.occurs i a
  | .pair a b => Term.occurs i a || Term.occurs i b
  | .letPair u b => Term.occurs i u || Term.occurs (i + 2) b
  | .tick _ t => Term.occurs i t
  | .iLam _ t0 t1 => Term.occurs i t0 || Term.occurs i t1
  | .iApp0 e => Term.occurs i e
  | .iApp1 e => Term.occurs i e
  | .cell _ A p q _ => Ty.occurs i A || Term.occurs i p || Term.occurs i q
  | .refl _ p => Term.occurs i p
  | .comp _ phi1 phi2 => Term.occurs i phi1 || Term.occurs i phi2
  | .inv _ phi => Term.occurs i phi
  | .whiskerL _ f alpha => Term.occurs i f || Term.occurs i alpha
  | .whiskerR _ alpha f => Term.occurs i alpha || Term.occurs i f
  | .hcomp2 alpha psi => Term.occurs i alpha || Term.occurs i psi
  | .assocCell _ phi1 phi2 phi3 =>
      Term.occurs i phi1 || Term.occurs i phi2 || Term.occurs i phi3
  | .interchangeCell a1 a2 b1 b2 =>
      Term.occurs i a1 || Term.occurs i a2 || Term.occurs i b1 || Term.occurs i b2
  | .pentagonCell _ phi1 phi2 phi3 phi4 =>
      Term.occurs i phi1 || Term.occurs i phi2 || Term.occurs i phi3 || Term.occurs i phi4
  | .diamond3 sL sR => Term.occurs i sL || Term.occurs i sR
  | .zamolodchikovCell sL sR => Term.occurs i sL || Term.occurs i sR
  | .graySwap psi1 psi2 => Term.occurs i psi1 || Term.occurs i psi2
  | .transport phi u => Term.occurs i phi || Term.occurs i u
  | .dirJ P d phi => Ty.occurs (i + 2) P || Term.occurs i d || Term.occurs i phi

end

abbrev Ty.Occurs (i : Nat) (A : Ty) : Prop := Ty.occurs i A = true
abbrev Term.Occurs (i : Nat) (t : Term) : Prop := Term.occurs i t = true

instance (i : Nat) (A : Ty) : Decidable (Ty.Occurs i A) :=
  inferInstanceAs (Decidable (Ty.occurs i A = true))

instance (i : Nat) (t : Term) : Decidable (Term.Occurs i t) :=
  inferInstanceAs (Decidable (Term.occurs i t = true))

mutual

theorem Ty.subst_of_occurs_false (B : Ty) (k : Nat) (a a' : Term)
    (h : Ty.occurs k B = false) : Ty.subst k a B = Ty.subst k a' B := by
  cases B with
  | univ _ => rfl
  | base _ => rfl
  | pi _ _ A B =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at h
      simp only [Ty.subst, Ty.subst_of_occurs_false A k a a' h.1,
        Ty.subst_of_occurs_false B (k + 1) (Term.shift 0 a) (Term.shift 0 a') h.2]
  | tensor A B =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at h
      simp only [Ty.subst, Ty.subst_of_occurs_false A k a a' h.1,
        Ty.subst_of_occurs_false B k a a' h.2]
  | iPath _ A t0 t1 =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at h
      simp only [Ty.subst, Ty.subst_of_occurs_false A k a a' h.1.1,
        Term.subst_of_occurs_false t0 k a a' h.1.2,
        Term.subst_of_occurs_false t1 k a a' h.2]
  | hom _ A p q =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at h
      simp only [Ty.subst, Ty.subst_of_occurs_false A k a a' h.1.1,
        Term.subst_of_occurs_false p k a a' h.1.2,
        Term.subst_of_occurs_false q k a a' h.2]

theorem Term.subst_of_occurs_false (t : Term) (k : Nat) (a a' : Term)
    (h : Term.occurs k t = false) : Term.subst k a t = Term.subst k a' t := by
  cases t with
  | var i =>
      have hne : i ≠ k := by simpa [Term.occurs] using h
      simp [Term.subst, hne]
  | const _ => rfl
  | lam _ _ A body =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Ty.subst_of_occurs_false A k a a' h.1,
        Term.subst_of_occurs_false body (k + 1) (Term.shift 0 a) (Term.shift 0 a') h.2]
  | app _ _ f b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false f k a a' h.1,
        Term.subst_of_occurs_false b k a a' h.2]
  | pair b c =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false b k a a' h.1,
        Term.subst_of_occurs_false c k a a' h.2]
  | letPair u b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst,
        Term.subst_of_occurs_false u k a a' h.1,
        Term.subst_of_occurs_false b (k + 2) (Term.shift 0 (Term.shift 0 a))
          (Term.shift 0 (Term.shift 0 a')) h.2]
  | tick _ u =>
      simp only [Term.occurs] at h
      simp only [Term.subst, Term.subst_of_occurs_false u k a a' h]
  | iLam _ t0 t1 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false t0 k a a' h.1,
        Term.subst_of_occurs_false t1 k a a' h.2]
  | iApp0 e =>
      simp only [Term.occurs] at h
      simp only [Term.subst, Term.subst_of_occurs_false e k a a' h]
  | iApp1 e =>
      simp only [Term.occurs] at h
      simp only [Term.subst, Term.subst_of_occurs_false e k a a' h]
  | cell _ A p q _ =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Ty.subst_of_occurs_false A k a a' h.1.1,
        Term.subst_of_occurs_false p k a a' h.1.2,
        Term.subst_of_occurs_false q k a a' h.2]
  | refl _ p =>
      simp only [Term.occurs] at h
      simp only [Term.subst, Term.subst_of_occurs_false p k a a' h]
  | comp _ phi1 phi2 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false phi1 k a a' h.1,
        Term.subst_of_occurs_false phi2 k a a' h.2]
  | inv _ phi =>
      simp only [Term.occurs] at h
      simp only [Term.subst, Term.subst_of_occurs_false phi k a a' h]
  | whiskerL _ f alpha =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false f k a a' h.1,
        Term.subst_of_occurs_false alpha k a a' h.2]
  | whiskerR _ alpha f =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false alpha k a a' h.1,
        Term.subst_of_occurs_false f k a a' h.2]
  | hcomp2 alpha psi =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false alpha k a a' h.1,
        Term.subst_of_occurs_false psi k a a' h.2]
  | assocCell _ phi1 phi2 phi3 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false phi1 k a a' h.1.1,
        Term.subst_of_occurs_false phi2 k a a' h.1.2,
        Term.subst_of_occurs_false phi3 k a a' h.2]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false a1 k a a' h.1.1.1,
        Term.subst_of_occurs_false a2 k a a' h.1.1.2,
        Term.subst_of_occurs_false b1 k a a' h.1.2,
        Term.subst_of_occurs_false b2 k a a' h.2]
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false phi1 k a a' h.1.1.1,
        Term.subst_of_occurs_false phi2 k a a' h.1.1.2,
        Term.subst_of_occurs_false phi3 k a a' h.1.2,
        Term.subst_of_occurs_false phi4 k a a' h.2]
  | diamond3 sL sR =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false sL k a a' h.1,
        Term.subst_of_occurs_false sR k a a' h.2]
  | zamolodchikovCell sL sR =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false sL k a a' h.1,
        Term.subst_of_occurs_false sR k a a' h.2]
  | graySwap psi1 psi2 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false psi1 k a a' h.1,
        Term.subst_of_occurs_false psi2 k a a' h.2]
  | transport phi u =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst, Term.subst_of_occurs_false phi k a a' h.1,
        Term.subst_of_occurs_false u k a a' h.2]
  | dirJ P d phi =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at h
      simp only [Term.subst,
        Ty.subst_of_occurs_false P (k + 2) (Term.shift 0 (Term.shift 0 a))
          (Term.shift 0 (Term.shift 0 a')) h.1.1,
        Term.subst_of_occurs_false d k a a' h.1.2,
        Term.subst_of_occurs_false phi k a a' h.2]

end

theorem Ty.subst_of_not_occurs {k : Nat} {B : Ty} {a a' : Term}
    (h : ¬ Ty.Occurs k B) : Ty.subst k a B = Ty.subst k a' B :=
  Ty.subst_of_occurs_false B k a a' (by simpa [Ty.Occurs, Bool.not_eq_true] using h)

theorem Term.subst_of_not_occurs {k : Nat} {t : Term} {a a' : Term}
    (h : ¬ Term.Occurs k t) : Term.subst k a t = Term.subst k a' t :=
  Term.subst_of_occurs_false t k a a' (by simpa [Term.Occurs, Bool.not_eq_true] using h)

-- A closed payload does not increase scope. Indices above the cutoff are lowered,
-- and monotonicity puts the result back at the original scope.
mutual

theorem Ty.subst_closed_arg_scoped (B : Ty) (n j : Nat) (a : Term)
    (hB : Ty.Scoped n B) (ha : Term.Scoped 0 a) :
    Ty.Scoped n (Ty.subst j (Term.shiftN j a) B) := by
  cases B with
  | univ _ => trivial
  | base _ => trivial
  | pi _ _ A B =>
      simp only [Ty.subst, Term.shift_shiftN]
      exact ⟨Ty.subst_closed_arg_scoped A n j a hB.1 ha,
        Ty.subst_closed_arg_scoped B (n + 1) (j + 1) a hB.2 ha⟩
  | tensor A B =>
      exact ⟨Ty.subst_closed_arg_scoped A n j a hB.1 ha,
        Ty.subst_closed_arg_scoped B n j a hB.2 ha⟩
  | iPath _ A t0 t1 =>
      exact ⟨Ty.subst_closed_arg_scoped A n j a hB.1 ha,
        Term.subst_closed_arg_scoped t0 n j a hB.2.1 ha,
        Term.subst_closed_arg_scoped t1 n j a hB.2.2 ha⟩
  | hom _ A p q =>
      exact ⟨Ty.subst_closed_arg_scoped A n j a hB.1 ha,
        Term.subst_closed_arg_scoped p n j a hB.2.1 ha,
        Term.subst_closed_arg_scoped q n j a hB.2.2 ha⟩

theorem Term.subst_closed_arg_scoped (t : Term) (n j : Nat) (a : Term)
    (ht : Term.Scoped n t) (ha : Term.Scoped 0 a) :
    Term.Scoped n (Term.subst j (Term.shiftN j a) t) := by
  cases t with
  | var i =>
      simp only [Term.Scoped] at ht
      simp only [Term.subst]
      by_cases heq : i = j
      · simp only [heq, ↓reduceIte]
        have hj : j < n := by simpa [heq] using ht
        exact Term.scoped_mono _ (Nat.le_of_lt hj)
          (by simpa [Nat.zero_add] using Term.shiftN_scoped j a 0 ha)
      · by_cases hlt : j < i
        · simp only [heq, hlt, ↓reduceIte, Term.Scoped]
          omega
        · simp only [heq, hlt, ↓reduceIte, Term.Scoped]
          omega
  | const _ => trivial
  | lam _ _ A body =>
      simp only [Term.subst, Term.shift_shiftN]
      exact ⟨Ty.subst_closed_arg_scoped A n j a ht.1 ha,
        Term.subst_closed_arg_scoped body (n + 1) (j + 1) a ht.2 ha⟩
  | app _ _ f b =>
      exact ⟨Term.subst_closed_arg_scoped f n j a ht.1 ha,
        Term.subst_closed_arg_scoped b n j a ht.2 ha⟩
  | pair b c =>
      exact ⟨Term.subst_closed_arg_scoped b n j a ht.1 ha,
        Term.subst_closed_arg_scoped c n j a ht.2 ha⟩
  | letPair u b =>
      simp only [Term.subst, Term.shift_shift_shiftN]
      exact ⟨Term.subst_closed_arg_scoped u n j a ht.1 ha,
        Term.subst_closed_arg_scoped b (n + 2) (j + 2) a ht.2 ha⟩
  | tick _ u => exact Term.subst_closed_arg_scoped u n j a ht ha
  | iLam _ t0 t1 =>
      exact ⟨Term.subst_closed_arg_scoped t0 n j a ht.1 ha,
        Term.subst_closed_arg_scoped t1 n j a ht.2 ha⟩
  | iApp0 e => exact Term.subst_closed_arg_scoped e n j a ht ha
  | iApp1 e => exact Term.subst_closed_arg_scoped e n j a ht ha
  | cell _ A p q _ =>
      exact ⟨Ty.subst_closed_arg_scoped A n j a ht.1 ha,
        Term.subst_closed_arg_scoped p n j a ht.2.1 ha,
        Term.subst_closed_arg_scoped q n j a ht.2.2 ha⟩
  | refl _ p => exact Term.subst_closed_arg_scoped p n j a ht ha
  | comp _ phi1 phi2 =>
      exact ⟨Term.subst_closed_arg_scoped phi1 n j a ht.1 ha,
        Term.subst_closed_arg_scoped phi2 n j a ht.2 ha⟩
  | inv _ phi => exact Term.subst_closed_arg_scoped phi n j a ht ha
  | whiskerL _ f alpha =>
      exact ⟨Term.subst_closed_arg_scoped f n j a ht.1 ha,
        Term.subst_closed_arg_scoped alpha n j a ht.2 ha⟩
  | whiskerR _ alpha f =>
      exact ⟨Term.subst_closed_arg_scoped alpha n j a ht.1 ha,
        Term.subst_closed_arg_scoped f n j a ht.2 ha⟩
  | hcomp2 alpha psi =>
      exact ⟨Term.subst_closed_arg_scoped alpha n j a ht.1 ha,
        Term.subst_closed_arg_scoped psi n j a ht.2 ha⟩
  | assocCell _ phi1 phi2 phi3 =>
      exact ⟨Term.subst_closed_arg_scoped phi1 n j a ht.1 ha,
        Term.subst_closed_arg_scoped phi2 n j a ht.2.1 ha,
        Term.subst_closed_arg_scoped phi3 n j a ht.2.2 ha⟩
  | interchangeCell a1 a2 b1 b2 =>
      exact ⟨Term.subst_closed_arg_scoped a1 n j a ht.1 ha,
        Term.subst_closed_arg_scoped a2 n j a ht.2.1 ha,
        Term.subst_closed_arg_scoped b1 n j a ht.2.2.1 ha,
        Term.subst_closed_arg_scoped b2 n j a ht.2.2.2 ha⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      exact ⟨Term.subst_closed_arg_scoped phi1 n j a ht.1 ha,
        Term.subst_closed_arg_scoped phi2 n j a ht.2.1 ha,
        Term.subst_closed_arg_scoped phi3 n j a ht.2.2.1 ha,
        Term.subst_closed_arg_scoped phi4 n j a ht.2.2.2 ha⟩
  | diamond3 sL sR =>
      exact ⟨Term.subst_closed_arg_scoped sL n j a ht.1 ha,
        Term.subst_closed_arg_scoped sR n j a ht.2 ha⟩
  | zamolodchikovCell sL sR =>
      exact ⟨Term.subst_closed_arg_scoped sL n j a ht.1 ha,
        Term.subst_closed_arg_scoped sR n j a ht.2 ha⟩
  | graySwap psi1 psi2 =>
      exact ⟨Term.subst_closed_arg_scoped psi1 n j a ht.1 ha,
        Term.subst_closed_arg_scoped psi2 n j a ht.2 ha⟩
  | transport phi u =>
      exact ⟨Term.subst_closed_arg_scoped phi n j a ht.1 ha,
        Term.subst_closed_arg_scoped u n j a ht.2 ha⟩
  | dirJ P d phi =>
      exact ⟨by
          simpa [Term.shiftN_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            Ty.subst_closed_arg_scoped P (n + 2) (j + 2) a ht.1 ha,
        Term.subst_closed_arg_scoped d n j a ht.2.1 ha,
        Term.subst_closed_arg_scoped phi n j a ht.2.2 ha⟩

end

theorem Ty.subst_shiftN_comm (A : Ty) (k j : Nat) (s : Term) :
    Ty.subst (k + j) (Term.shiftN j s) (Ty.shiftN j A) =
      Ty.shiftN j (Ty.subst k s A) := by
  induction j generalizing k s A with
  | zero => rfl
  | succ j ih =>
      have hcomm := Ty.subst_shift_comm (Ty.shiftN j A) (Term.shiftN j s) 0 (k + j)
        (Nat.zero_le _)
      have hidx : k + (j + 1) = (k + j) + 1 := by omega
      simp only [Ty.shiftN_succ, Term.shiftN_succ, hidx, hcomm, ih]

theorem Term.shiftN_var (k j : Nat) : Term.shiftN k (.var j) = .var (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Term.shiftN_succ, ih, Term.shift]
      have : 0 ≤ j + k := Nat.zero_le _
      simp [this, Nat.add_assoc]

namespace Subst

def liftN : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | n + 1, σ => lift (liftN n σ)

theorem liftN_zero (σ : Nat → Term) : liftN 0 σ = σ := rfl

theorem liftN_apply (k i : Nat) (σ : Nat → Term) :
    liftN k σ i = if i < k then .var i else Term.shiftN k (σ (i - k)) := by
  induction k generalizing i with
  | zero => simp [liftN]
  | succ k ih =>
      cases i with
      | zero => simp [liftN, lift]
      | succ i =>
          by_cases h : i < k
          · have h' : i + 1 < k + 1 := by omega
            simp only [liftN, lift, ih, h, ↓reduceIte, h', Term.shift]
            simp [Nat.zero_le]
          · have h' : ¬ i + 1 < k + 1 := by omega
            simp only [liftN, lift, ih, h, h', ↓reduceIte, Term.shiftN_succ]
            have hd : (i + 1) - (k + 1) = i - k := by omega
            simp [hd]

theorem lift_scoped {n m : Nat} (σ : Nat → Term)
    (hσ : ∀ i, i < n → Term.Scoped m (σ i)) :
    ∀ i, i < n + 1 → Term.Scoped (m + 1) (lift σ i) := by
  intro i hi
  cases i with
  | zero =>
      simp [lift, Term.Scoped]
  | succ i =>
      have hi' : i < n := by omega
      simpa [lift] using Term.shift_scoped (σ i) m 0 (hσ i hi')

theorem lift2_scoped {n m : Nat} (σ : Nat → Term)
    (hσ : ∀ i, i < n → Term.Scoped m (σ i)) :
    ∀ i, i < n + 2 → Term.Scoped (m + 2) (lift2 σ i) := by
  have h1 := lift_scoped (n := n) (m := m) σ hσ
  simpa [lift2] using lift_scoped (n := n + 1) (m := m + 1) (lift σ) h1

end Subst

mutual

theorem Ty.applyTm_scoped (A : Ty) (n m : Nat) (σ : Nat → Term)
    (hσ : ∀ i, i < n → Term.Scoped m (σ i)) (hA : Ty.Scoped n A) :
    Ty.Scoped m (Ty.applyTm σ A) := by
  cases A with
  | univ _ => trivial
  | base _ => trivial
  | pi _ _ A B =>
      exact ⟨Ty.applyTm_scoped A n m σ hσ hA.1,
        Ty.applyTm_scoped B (n + 1) (m + 1) (Subst.lift σ)
          (Subst.lift_scoped σ hσ) hA.2⟩
  | tensor A B =>
      exact ⟨Ty.applyTm_scoped A n m σ hσ hA.1, Ty.applyTm_scoped B n m σ hσ hA.2⟩
  | iPath _ A t0 t1 =>
      exact ⟨Ty.applyTm_scoped A n m σ hσ hA.1,
        Term.applyTm_scoped t0 n m σ hσ hA.2.1,
        Term.applyTm_scoped t1 n m σ hσ hA.2.2⟩
  | hom _ A p q =>
      exact ⟨Ty.applyTm_scoped A n m σ hσ hA.1,
        Term.applyTm_scoped p n m σ hσ hA.2.1,
        Term.applyTm_scoped q n m σ hσ hA.2.2⟩

theorem Term.applyTm_scoped (t : Term) (n m : Nat) (σ : Nat → Term)
    (hσ : ∀ i, i < n → Term.Scoped m (σ i)) (ht : Term.Scoped n t) :
    Term.Scoped m (Term.applyTm σ t) := by
  cases t with
  | var i =>
      simp only [Term.Scoped] at ht
      simpa [Term.applyTm] using hσ i ht
  | const _ => trivial
  | lam _ _ A body =>
      exact ⟨Ty.applyTm_scoped A n m σ hσ ht.1,
        Term.applyTm_scoped body (n + 1) (m + 1) (Subst.lift σ)
          (Subst.lift_scoped σ hσ) ht.2⟩
  | app _ _ f b =>
      exact ⟨Term.applyTm_scoped f n m σ hσ ht.1, Term.applyTm_scoped b n m σ hσ ht.2⟩
  | pair b c =>
      exact ⟨Term.applyTm_scoped b n m σ hσ ht.1, Term.applyTm_scoped c n m σ hσ ht.2⟩
  | letPair u b =>
      exact ⟨Term.applyTm_scoped u n m σ hσ ht.1,
        Term.applyTm_scoped b (n + 2) (m + 2) (Subst.lift2 σ)
          (Subst.lift2_scoped σ hσ) ht.2⟩
  | tick _ u => exact Term.applyTm_scoped u n m σ hσ ht
  | iLam _ t0 t1 =>
      exact ⟨Term.applyTm_scoped t0 n m σ hσ ht.1, Term.applyTm_scoped t1 n m σ hσ ht.2⟩
  | iApp0 e => exact Term.applyTm_scoped e n m σ hσ ht
  | iApp1 e => exact Term.applyTm_scoped e n m σ hσ ht
  | cell _ A p q _ =>
      exact ⟨Ty.applyTm_scoped A n m σ hσ ht.1, Term.applyTm_scoped p n m σ hσ ht.2.1,
        Term.applyTm_scoped q n m σ hσ ht.2.2⟩
  | refl _ p => exact Term.applyTm_scoped p n m σ hσ ht
  | comp _ phi1 phi2 =>
      exact ⟨Term.applyTm_scoped phi1 n m σ hσ ht.1, Term.applyTm_scoped phi2 n m σ hσ ht.2⟩
  | inv _ phi => exact Term.applyTm_scoped phi n m σ hσ ht
  | whiskerL _ f alpha =>
      exact ⟨Term.applyTm_scoped f n m σ hσ ht.1, Term.applyTm_scoped alpha n m σ hσ ht.2⟩
  | whiskerR _ alpha f =>
      exact ⟨Term.applyTm_scoped alpha n m σ hσ ht.1, Term.applyTm_scoped f n m σ hσ ht.2⟩
  | hcomp2 alpha psi =>
      exact ⟨Term.applyTm_scoped alpha n m σ hσ ht.1, Term.applyTm_scoped psi n m σ hσ ht.2⟩
  | assocCell _ phi1 phi2 phi3 =>
      exact ⟨Term.applyTm_scoped phi1 n m σ hσ ht.1, Term.applyTm_scoped phi2 n m σ hσ ht.2.1,
        Term.applyTm_scoped phi3 n m σ hσ ht.2.2⟩
  | interchangeCell a1 a2 b1 b2 =>
      exact ⟨Term.applyTm_scoped a1 n m σ hσ ht.1, Term.applyTm_scoped a2 n m σ hσ ht.2.1,
        Term.applyTm_scoped b1 n m σ hσ ht.2.2.1, Term.applyTm_scoped b2 n m σ hσ ht.2.2.2⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      exact ⟨Term.applyTm_scoped phi1 n m σ hσ ht.1, Term.applyTm_scoped phi2 n m σ hσ ht.2.1,
        Term.applyTm_scoped phi3 n m σ hσ ht.2.2.1, Term.applyTm_scoped phi4 n m σ hσ ht.2.2.2⟩
  | diamond3 sL sR =>
      exact ⟨Term.applyTm_scoped sL n m σ hσ ht.1, Term.applyTm_scoped sR n m σ hσ ht.2⟩
  | zamolodchikovCell sL sR =>
      exact ⟨Term.applyTm_scoped sL n m σ hσ ht.1, Term.applyTm_scoped sR n m σ hσ ht.2⟩
  | graySwap psi1 psi2 =>
      exact ⟨Term.applyTm_scoped psi1 n m σ hσ ht.1, Term.applyTm_scoped psi2 n m σ hσ ht.2⟩
  | transport phi u =>
      exact ⟨Term.applyTm_scoped phi n m σ hσ ht.1, Term.applyTm_scoped u n m σ hσ ht.2⟩
  | dirJ P d phi =>
      exact ⟨Ty.applyTm_scoped P (n + 2) (m + 2) (Subst.lift2 σ)
          (Subst.lift2_scoped σ hσ) ht.1,
        Term.applyTm_scoped d n m σ hσ ht.2.1,
        Term.applyTm_scoped phi n m σ hσ ht.2.2⟩

end

-- Parallel substitution for `P[q/y, φ/z]`: index 0 is `φ` (inner), index 1 is `q`.
-- Pointwise this is `if i = 0 then φ else if i = 1 then q else var (i - 2)`.
def subst2σ (q φ : Term) : Nat → Term
  | 0 => φ
  | 1 => q
  | i + 2 => .var i

theorem subst2σ_apply (q φ : Term) (i : Nat) :
    subst2σ q φ i =
      (if i = 0 then φ else if i = 1 then q else .var (i - 2)) := by
  cases i with
  | zero => rfl
  | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
          simp [subst2σ]

def Ty.subst2 (q φ : Term) (P : Ty) : Ty :=
  Ty.applyTm (subst2σ q φ) P

def Term.subst2 (q φ : Term) (t : Term) : Term :=
  Term.applyTm (subst2σ q φ) t

mutual

theorem Ty.subst2_eq_seq (k : Nat) (q φ : Term) (P : Ty) :
    Ty.applyTm (Subst.liftN k (subst2σ q φ)) P =
      Ty.subst k (Term.shiftN k q)
        (Ty.subst k (Term.shiftN (k + 1) φ) P) := by
  cases P with
  | univ _ => rfl
  | base _ => rfl
  | pi _ _ A B =>
      have hlift : Subst.lift (Subst.liftN k (subst2σ q φ)) =
          Subst.liftN (k + 1) (subst2σ q φ) := rfl
      simp only [Ty.applyTm, Ty.subst, hlift, Term.shift_shiftN,
        Ty.subst2_eq_seq k q φ A, Ty.subst2_eq_seq (k + 1) q φ B]
  | tensor A B =>
      simp only [Ty.applyTm, Ty.subst, Ty.subst2_eq_seq k q φ A, Ty.subst2_eq_seq k q φ B]
  | iPath _ A t0 t1 =>
      simp only [Ty.applyTm, Ty.subst, Ty.subst2_eq_seq k q φ A,
        Term.subst2_eq_seq k q φ t0, Term.subst2_eq_seq k q φ t1]
  | hom _ A p qv =>
      simp only [Ty.applyTm, Ty.subst, Ty.subst2_eq_seq k q φ A,
        Term.subst2_eq_seq k q φ p, Term.subst2_eq_seq k q φ qv]

theorem Term.subst2_eq_seq (k : Nat) (q φ : Term) (t : Term) :
    Term.applyTm (Subst.liftN k (subst2σ q φ)) t =
      Term.subst k (Term.shiftN k q)
        (Term.subst k (Term.shiftN (k + 1) φ) t) := by
  cases t with
  | var i =>
      simp only [Term.applyTm, Subst.liftN_apply]
      by_cases hik : i < k
      · have hne : i ≠ k := by omega
        have hng : ¬ k < i := by omega
        simp only [hik, ↓reduceIte, Term.subst, hne, hng]
      · simp only [hik, ↓reduceIte]
        by_cases heq : i = k
        · rw [heq]
          have hinner :
              Term.subst k (Term.shiftN (k + 1) φ) (.var k) = Term.shiftN (k + 1) φ := by
            simp [Term.subst]
          rw [hinner]
          have h0 : subst2σ q φ (k - k) = φ := by simp [subst2σ]
          rw [h0]
          exact (Term.subst_shiftN_succ k φ q).symm
        · by_cases h1 : i = k + 1
          · subst h1
            have hgt : k < k + 1 := by omega
            have hne2 : k + 1 ≠ k := by omega
            simp only [Term.subst, hne2, hgt, ↓reduceIte, Nat.add_sub_cancel]
            have hsub : (k + 1) - k = 1 := by omega
            simp only [hsub, subst2σ, Term.shiftN_succ, Term.shiftN_zero]
          · have hgt : k < i := by omega
            have hgt' : k < i - 1 := by omega
            have hne' : i - 1 ≠ k := by omega
            simp only [Term.subst, heq, hgt, hne', hgt', ↓reduceIte]
            have hge : 2 ≤ i - k := by omega
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
            have hσ : subst2σ q φ (i - k) = .var m := by
              rw [hm, Nat.add_comm]
              rfl
            rw [hσ, Term.shiftN_var]
            apply congrArg Term.var
            omega
  | const _ => rfl
  | lam _ _ A body =>
      have hlift : Subst.lift (Subst.liftN k (subst2σ q φ)) =
          Subst.liftN (k + 1) (subst2σ q φ) := rfl
      simp only [Term.applyTm, Term.subst, hlift, Term.shift_shiftN,
        Ty.subst2_eq_seq k q φ A, Term.subst2_eq_seq (k + 1) q φ body]
  | app _ _ f b =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ f,
        Term.subst2_eq_seq k q φ b]
  | pair b c =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ b,
        Term.subst2_eq_seq k q φ c]
  | letPair u b =>
      have hlift : Subst.lift2 (Subst.liftN k (subst2σ q φ)) =
          Subst.liftN (k + 2) (subst2σ q φ) := rfl
      simp only [Term.applyTm, Term.subst, hlift, Term.shift_shift_shiftN,
        Term.subst2_eq_seq k q φ u, Term.subst2_eq_seq (k + 2) q φ b]
  | tick _ u =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ u]
  | iLam _ t0 t1 =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ t0,
        Term.subst2_eq_seq k q φ t1]
  | iApp0 e => simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ e]
  | iApp1 e => simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ e]
  | cell _ A p qv _ =>
      simp only [Term.applyTm, Term.subst, Ty.subst2_eq_seq k q φ A,
        Term.subst2_eq_seq k q φ p, Term.subst2_eq_seq k q φ qv]
  | refl _ p => simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ p]
  | comp _ phi1 phi2 =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ phi1,
        Term.subst2_eq_seq k q φ phi2]
  | inv _ phi => simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ phi]
  | whiskerL _ f alpha =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ f,
        Term.subst2_eq_seq k q φ alpha]
  | whiskerR _ alpha f =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ alpha,
        Term.subst2_eq_seq k q φ f]
  | hcomp2 alpha psi =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ alpha,
        Term.subst2_eq_seq k q φ psi]
  | assocCell _ phi1 phi2 phi3 =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ phi1,
        Term.subst2_eq_seq k q φ phi2, Term.subst2_eq_seq k q φ phi3]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ a1,
        Term.subst2_eq_seq k q φ a2, Term.subst2_eq_seq k q φ b1,
        Term.subst2_eq_seq k q φ b2]
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ phi1,
        Term.subst2_eq_seq k q φ phi2, Term.subst2_eq_seq k q φ phi3,
        Term.subst2_eq_seq k q φ phi4]
  | diamond3 sL sR =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ sL,
        Term.subst2_eq_seq k q φ sR]
  | zamolodchikovCell sL sR =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ sL,
        Term.subst2_eq_seq k q φ sR]
  | graySwap psi1 psi2 =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ psi1,
        Term.subst2_eq_seq k q φ psi2]
  | transport phi u =>
      simp only [Term.applyTm, Term.subst, Term.subst2_eq_seq k q φ phi,
        Term.subst2_eq_seq k q φ u]
  | dirJ P d phi =>
      have hlift : Subst.lift2 (Subst.liftN k (subst2σ q φ)) =
          Subst.liftN (k + 2) (subst2σ q φ) := rfl
      simp only [Term.applyTm, Term.subst, hlift,
        Ty.subst2_eq_seq (k + 2) q φ P,
        Term.subst2_eq_seq k q φ d, Term.subst2_eq_seq k q φ phi,
        Term.shiftN_succ]

end

theorem Ty.subst2_eq (q φ : Term) (P : Ty) :
    Ty.subst2 q φ P = Ty.subst 0 q (Ty.subst 0 (Term.shift 0 φ) P) := by
  have h := Ty.subst2_eq_seq 0 q φ P
  rw [Subst.liftN_zero] at h
  simpa [Ty.subst2, Term.shiftN_zero, Term.shiftN_succ] using h

theorem Term.subst2_eq (q φ : Term) (t : Term) :
    Term.subst2 q φ t = Term.subst 0 q (Term.subst 0 (Term.shift 0 φ) t) := by
  have h := Term.subst2_eq_seq 0 q φ t
  rw [Subst.liftN_zero] at h
  simpa [Term.subst2, Term.shiftN_zero, Term.shiftN_succ] using h

theorem subst2σ_scoped {n : Nat} {q φ : Term}
    (hq : Term.Scoped n q) (hφ : Term.Scoped n φ) :
    ∀ i, i < n + 2 → Term.Scoped n (subst2σ q φ i) := by
  intro i hi
  cases i with
  | zero => simpa [subst2σ] using hφ
  | succ i =>
      cases i with
      | zero => simpa [subst2σ] using hq
      | succ i =>
          simp only [subst2σ, Term.Scoped]
          omega

theorem Ty.subst2_scoped {n : Nat} {P : Ty} {q φ : Term}
    (hP : Ty.Scoped (n + 2) P) (hq : Term.Scoped n q) (hφ : Term.Scoped n φ) :
    Ty.Scoped n (Ty.subst2 q φ P) :=
  Ty.applyTm_scoped P (n + 2) n (subst2σ q φ) (subst2σ_scoped hq hφ) hP

theorem Term.subst2_scoped {n : Nat} {t : Term} {q φ : Term}
    (ht : Term.Scoped (n + 2) t) (hq : Term.Scoped n q) (hφ : Term.Scoped n φ) :
    Term.Scoped n (Term.subst2 q φ t) :=
  Term.applyTm_scoped t (n + 2) n (subst2σ q φ) (subst2σ_scoped hq hφ) ht

end QCDTT
