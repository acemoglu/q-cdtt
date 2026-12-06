/-
  Auxiliary shifting and commutation lemmas for the `DHasType` substitution induction (`DSubst.lean`).
-/
import LeanProof.QCDTT.DTyping
import LeanProof.QCDTT.ParallelSubst

namespace QCDTT

theorem Term.shiftN_add (m n : Nat) (a : Term) :
    Term.shiftN (m + n) a = Term.shiftN m (Term.shiftN n a) := by
  induction m generalizing a with
  | zero => simp [Nat.zero_add]
  | succ m ih => simp [Term.shiftN_succ, Nat.succ_add, ih]

theorem Ty.shiftN_add (m n : Nat) (A : Ty) :
    Ty.shiftN (m + n) A = Ty.shiftN m (Ty.shiftN n A) := by
  induction m generalizing A with
  | zero => simp [Nat.zero_add]
  | succ m ih => simp [Ty.shiftN_succ, Nat.succ_add, ih]

theorem Ty.shiftN_shift0 (k : Nat) (A : Ty) :
    Ty.shiftN k (Ty.shift 0 A) = Ty.shiftN (k + 1) A :=
  (Ty.shiftN_add k 1 A).symm

/-- Substituting `shiftN k a` undoes one extra `shiftN` above the cutoff. -/
theorem Ty.subst_shiftN_cancel (k : Nat) (a : Term) (A : Ty) :
    Ty.subst k (Term.shiftN k a) (Ty.shiftN (k + 1) A) = Ty.shiftN k A := by
  have h := Ty.subst_shiftN_comm (Ty.shift 0 A) 0 k a
  rw [Nat.zero_add, Ty.shiftN_shift0, Ty.subst_shift_cancel A 0 a] at h
  exact h

/-- Variable strictly inside the telescope: the stored type is substituted at the tail index. -/
theorem Ty.subst_var_low (k i : Nat) (a : Term) (A : Ty) (hi : i < k) :
    Ty.subst k (Term.shiftN k a) (Ty.shiftN (i + 1) A) =
      Ty.shiftN (i + 1)
        (Ty.subst (k - (i + 1)) (Term.shiftN (k - (i + 1)) a) A) := by
  have raw := Ty.subst_shiftN_comm A (k - (i + 1)) (i + 1)
    (Term.shiftN (k - (i + 1)) a)
  have hsum : (k - (i + 1)) + (i + 1) = k := by omega
  rw [hsum] at raw
  have hpay : Term.shiftN (i + 1) (Term.shiftN (k - (i + 1)) a) = Term.shiftN k a := by
    have hadd := Term.shiftN_add (i + 1) (k - (i + 1)) a
    have hidx : (i + 1) + (k - (i + 1)) = k := by omega
    rw [hidx] at hadd
    exact hadd.symm
  rw [hpay] at raw
  exact raw

/-- Variable strictly below the deleted binder: substitution only lowers the shift. -/
theorem Ty.subst_var_high (k i : Nat) (a : Term) (A : Ty) (hi : k < i) :
    Ty.subst k (Term.shiftN k a) (Ty.shiftN (i + 1) A) = Ty.shiftN i A := by
  have hcancel := Ty.subst_shiftN_cancel k a (Ty.shiftN (i - k) A)
  have hL : Ty.shiftN (k + 1) (Ty.shiftN (i - k) A) = Ty.shiftN (i + 1) A := by
    have h := Ty.shiftN_add (k + 1) (i - k) A
    have hgap : (k + 1) + (i - k) = i + 1 := by omega
    rw [hgap] at h
    exact h.symm
  rw [hL] at hcancel
  have hR : Ty.shiftN k (Ty.shiftN (i - k) A) = Ty.shiftN i A := by
    have h := Ty.shiftN_add k (i - k) A
    have hadd : k + (i - k) = i := by omega
    rw [hadd] at h
    exact h.symm
  rw [hR] at hcancel
  exact hcancel

/-- `shiftN n` commutes with substitution at the cutoff below it. Used for `letPair`'s `shiftN 2 C`. -/
theorem Ty.subst_shiftN_lift (k n : Nat) (a : Term) (A : Ty) :
    Ty.subst (k + n) (Term.shiftN (k + n) a) (Ty.shiftN n A) =
      Ty.shiftN n (Ty.subst k (Term.shiftN k a) A) := by
  have h := Ty.subst_shiftN_comm A k n (Term.shiftN k a)
  have hp : Term.shiftN n (Term.shiftN k a) = Term.shiftN (k + n) a := by
    have hadd := Term.shiftN_add n k a
    rw [Nat.add_comm n k] at hadd
    exact hadd.symm
  rw [hp] at h
  exact h

theorem Ty.subst_shiftN_lift2 (k : Nat) (a : Term) (C : Ty) :
    Ty.subst (k + 2) (Term.shiftN (k + 2) a) (Ty.shiftN 2 C) =
      Ty.shiftN 2 (Ty.subst k (Term.shiftN k a) C) :=
  Ty.subst_shiftN_lift k 2 a C

/-- One `shift 0` past a substitution, the `weaken0` type equation. -/
theorem Ty.subst_shift0_succ (k : Nat) (a : Term) (A : Ty) :
    Ty.shift 0 (Ty.subst k (Term.shiftN k a) A) =
      Ty.subst (k + 1) (Term.shiftN (k + 1) a) (Ty.shift 0 A) := by
  have h := Ty.subst_shift_comm A (Term.shiftN k a) 0 k (Nat.zero_le _)
  rw [Term.shift_shiftN k a] at h
  exact h.symm

/-- Application: substitute into `B[a'/0]`. -/
theorem Ty.subst_subst0_comm (k : Nat) (α a' : Term) (B : Ty) :
    Ty.subst k (Term.shiftN k α) (Ty.subst0 a' B) =
      Ty.subst0 (Term.subst k (Term.shiftN k α) a')
        (Ty.subst (k + 1) (Term.shiftN (k + 1) α) B) := by
  have h := Ty.subst_compose B k 0 (Term.shiftN k α) a'
  simp only [Nat.add_zero, Nat.zero_add, Term.shiftN_zero, Ty.subst0] at h
  have hpay : Term.shiftN 1 (Term.shiftN k α) = Term.shiftN (k + 1) α := by
    simpa [Nat.add_comm] using (Term.shiftN_add 1 k α)
  rw [hpay] at h
  exact h

theorem Ty.subst_subst2_comm (k : Nat) (s q φ : Term) (P : Ty) :
    Ty.subst k s (Ty.subst2 q φ P) =
      Ty.subst2 (Term.subst k s q) (Term.subst k s φ)
        (Ty.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) P) := by
  rw [Ty.subst2_eq, Ty.subst_subst0, Ty.subst_subst0]
  rw [Term.subst_shift_comm φ s 0 k (Nat.zero_le _)]
  simp [Ty.subst2_eq, Nat.add_assoc]

theorem Ctx.zeroify_substTel (Ξ : Ctx) (a : Term) :
    Ctx.zeroify (Ctx.substTel Ξ a) = Ctx.substTel (Ctx.zeroify Ξ) a := by
  induction Ξ with
  | nil => rfl
  | cons e Ξ ih =>
      simp only [Ctx.substTel, Ctx.zeroify_cons, Ctx.zeroify_length, ih]

/-! ## Π-guard: index 0 is not created by a shifted payload -/

mutual
theorem Ty.occurs_shift (c j : Nat) (A : Ty) :
    Ty.occurs j (Ty.shift c A) =
      if j < c then Ty.occurs j A
      else if j = c then false
      else Ty.occurs (j - 1) A := by
  cases A with
  | univ _ => simp [Ty.shift, Ty.occurs]
  | base _ => simp [Ty.shift, Ty.occurs]
  | pi _ _ A B =>
      simp only [Ty.shift, Ty.occurs, Ty.occurs_shift c j A, Ty.occurs_shift (c + 1) (j + 1) B]
      by_cases hlt : j < c
      · simp [hlt, show j + 1 < c + 1 by omega]
      · by_cases heq : j = c
        · simp [heq, show ¬ j + 1 < c + 1 by omega, show j + 1 = c + 1 by omega]
        · simp [hlt, heq, show ¬ j + 1 < c + 1 by omega, show j + 1 ≠ c + 1 by omega,
            show j + 1 - 1 = j by omega, show j - 1 + 1 = j by omega]
  | tensor A B =>
      simp only [Ty.shift, Ty.occurs, Ty.occurs_shift c j A, Ty.occurs_shift c j B]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | iPath _ A t0 t1 =>
      simp only [Ty.shift, Ty.occurs, Ty.occurs_shift c j A,
        Term.occurs_shift c j t0, Term.occurs_shift c j t1]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | hom _ A p q =>
      simp only [Ty.shift, Ty.occurs, Ty.occurs_shift c j A,
        Term.occurs_shift c j p, Term.occurs_shift c j q]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]

theorem Term.occurs_shift (c j : Nat) (t : Term) :
    Term.occurs j (Term.shift c t) =
      if j < c then Term.occurs j t
      else if j = c then false
      else Term.occurs (j - 1) t := by
  cases t with
  | var i =>
      simp only [Term.shift]
      by_cases hc : c ≤ i
      · simp only [hc, ↓reduceIte, Term.occurs]
        by_cases hlt : j < c
        · have hne : i + 1 ≠ j := by omega
          have hne' : i ≠ j := by omega
          simp [hlt, hne, hne']
        · by_cases heq : j = c
          · have hne : i + 1 ≠ c := by omega
            simp [hlt, heq, hne]
          · by_cases hi : i = j - 1
            · have heq' : i + 1 = j := by omega
              have hsub : j - 1 + 1 = j := by omega
              simp [hlt, heq, hi, heq', hsub]
            · have hne : i + 1 ≠ j := by omega
              simp [hlt, heq, hi, hne]
      · simp only [hc, ↓reduceIte, Term.occurs]
        by_cases hlt : j < c
        · simp [hlt]
        · by_cases heq : j = c
          · have hne : i ≠ c := by omega
            simp [hlt, heq, hne]
          · have hne : i ≠ j := by omega
            have hne' : i ≠ j - 1 := by omega
            simp [hlt, heq, hne, hne']
  | const _ => simp [Term.shift, Term.occurs]
  | lam _ _ A body =>
      simp only [Term.shift, Term.occurs, Ty.occurs_shift c j A,
        Term.occurs_shift (c + 1) (j + 1) body]
      by_cases hlt : j < c
      · simp [hlt, show j + 1 < c + 1 by omega]
      · by_cases heq : j = c
        · simp [heq, show ¬ j + 1 < c + 1 by omega, show j + 1 = c + 1 by omega]
        · simp [hlt, heq, show ¬ j + 1 < c + 1 by omega, show j + 1 ≠ c + 1 by omega,
            show j + 1 - 1 = j by omega, show j - 1 + 1 = j by omega]
  | app _ _ f a =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j f, Term.occurs_shift c j a]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | pair a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | letPair u b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j u,
        Term.occurs_shift (c + 2) (j + 2) b]
      by_cases hlt : j < c
      · simp [hlt, show j + 2 < c + 2 by omega]
      · by_cases heq : j = c
        · simp [heq, show ¬ j + 2 < c + 2 by omega, show j + 2 = c + 2 by omega]
        · simp [hlt, heq, show ¬ j + 2 < c + 2 by omega, show j + 2 ≠ c + 2 by omega,
            show j + 2 - 1 = j + 1 by omega, show (j - 1) + 2 = j + 1 by omega]
  | tick _ u => simp [Term.shift, Term.occurs, Term.occurs_shift c j u]
  | iLam _ t0 t1 =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j t0, Term.occurs_shift c j t1]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | iApp0 e => simp [Term.shift, Term.occurs, Term.occurs_shift c j e]
  | iApp1 e => simp [Term.shift, Term.occurs, Term.occurs_shift c j e]
  | cell _ A p q _ =>
      simp only [Term.shift, Term.occurs, Ty.occurs_shift c j A,
        Term.occurs_shift c j p, Term.occurs_shift c j q]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | refl _ p => simp [Term.shift, Term.occurs, Term.occurs_shift c j p]
  | comp _ a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | inv _ p => simp [Term.shift, Term.occurs, Term.occurs_shift c j p]
  | whiskerL _ f alpha =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j f, Term.occurs_shift c j alpha]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | whiskerR _ alpha f =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j alpha, Term.occurs_shift c j f]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | hcomp2 a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | assocCell _ a b d =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b,
        Term.occurs_shift c j d]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | interchangeCell a b d e =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b,
        Term.occurs_shift c j d, Term.occurs_shift c j e]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | pentagonCell _ a b d e =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b,
        Term.occurs_shift c j d, Term.occurs_shift c j e]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | diamond3 a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | zamolodchikovCell a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | graySwap a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | transport a b =>
      simp only [Term.shift, Term.occurs, Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt]
      · by_cases heq : j = c <;> simp [hlt, heq]
  | dirJ P a b =>
      simp only [Term.shift, Term.occurs, Ty.occurs_shift (c + 2) (j + 2) P,
        Term.occurs_shift c j a, Term.occurs_shift c j b]
      by_cases hlt : j < c
      · simp [hlt, show j + 2 < c + 2 by omega]
      · by_cases heq : j = c
        · simp [heq, show ¬ j + 2 < c + 2 by omega, show j + 2 = c + 2 by omega]
        · simp [hlt, heq, show ¬ j + 2 < c + 2 by omega, show j + 2 ≠ c + 2 by omega,
            show j + 2 - 1 = j + 1 by omega, show (j - 1) + 2 = j + 1 by omega]
end

mutual
theorem Ty.occurs_subst_below (B : Ty) (j k : Nat) (s : Term)
    (hjk : j < k) (hB : Ty.occurs j B = false) (hs : Term.occurs j s = false) :
    Ty.occurs j (Ty.subst k s B) = false := by
  cases B with
  | univ _ => rfl
  | base _ => rfl
  | pi _ _ A B =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at hB
      have hs' : Term.occurs (j + 1) (Term.shift 0 s) = false := by
        have hsh := Term.occurs_shift 0 (j + 1) s
        simp only [Nat.not_lt_zero, ↓reduceIte] at hsh
        simpa [show j + 1 ≠ 0 by omega, hs] using hsh
      simpa [Ty.subst, Ty.occurs, Ty.occurs_subst_below A j k s hjk hB.1 hs,
        Ty.occurs_subst_below B (j + 1) (k + 1) (Term.shift 0 s) (Nat.succ_lt_succ hjk) hB.2 hs']
  | tensor A B =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at hB
      simpa [Ty.subst, Ty.occurs, Ty.occurs_subst_below A j k s hjk hB.1 hs,
        Ty.occurs_subst_below B j k s hjk hB.2 hs]
  | iPath _ A t0 t1 =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at hB
      simpa [Ty.subst, Ty.occurs, Ty.occurs_subst_below A j k s hjk hB.1.1 hs,
        Term.occurs_subst_below t0 j k s hjk hB.1.2 hs,
        Term.occurs_subst_below t1 j k s hjk hB.2 hs]
  | hom _ A p q =>
      simp only [Ty.occurs, Bool.or_eq_false_iff] at hB
      simpa [Ty.subst, Ty.occurs, Ty.occurs_subst_below A j k s hjk hB.1.1 hs,
        Term.occurs_subst_below p j k s hjk hB.1.2 hs,
        Term.occurs_subst_below q j k s hjk hB.2 hs]

theorem Term.occurs_subst_below (t : Term) (j k : Nat) (s : Term)
    (hjk : j < k) (ht : Term.occurs j t = false) (hs : Term.occurs j s = false) :
    Term.occurs j (Term.subst k s t) = false := by
  cases t with
  | var i =>
      simp only [Term.occurs, decide_eq_false_iff_not] at ht
      simp only [Term.subst]
      by_cases heq : i = k
      · simpa [heq] using hs
      · by_cases hlt : k < i
        · have : i - 1 ≠ j := by omega
          simp [heq, hlt, Term.occurs, this]
        · simp [heq, hlt, Term.occurs, ht]
  | const _ => rfl
  | lam _ _ A body =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      have hs' : Term.occurs (j + 1) (Term.shift 0 s) = false := by
        have hsh := Term.occurs_shift 0 (j + 1) s
        simp only [Nat.not_lt_zero, ↓reduceIte] at hsh
        simpa [show j + 1 ≠ 0 by omega, hs] using hsh
      simpa [Term.subst, Term.occurs, Ty.occurs_subst_below A j k s hjk ht.1 hs,
        Term.occurs_subst_below body (j + 1) (k + 1) (Term.shift 0 s)
          (Nat.succ_lt_succ hjk) ht.2 hs']
  | app _ _ f a =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below f j k s hjk ht.1 hs,
        Term.occurs_subst_below a j k s hjk ht.2 hs]
  | pair a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | letPair u b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      have hs2 : Term.occurs (j + 2) (Term.shift 0 (Term.shift 0 s)) = false := by
        have h1 := Term.occurs_shift 0 (j + 1) s
        simp only [Nat.not_lt_zero, ↓reduceIte] at h1
        have hs1 : Term.occurs (j + 1) (Term.shift 0 s) = false := by
          simpa [show j + 1 ≠ 0 by omega, hs] using h1
        have h2 := Term.occurs_shift 0 (j + 2) (Term.shift 0 s)
        simp only [Nat.not_lt_zero, ↓reduceIte] at h2
        simpa [show j + 2 ≠ 0 by omega, hs1] using h2
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below u j k s hjk ht.1 hs,
        Term.occurs_subst_below b (j + 2) (k + 2) (Term.shift 0 (Term.shift 0 s))
          (by omega) ht.2 hs2]
  | tick _ u =>
      simpa [Term.subst, Term.occurs] using Term.occurs_subst_below u j k s hjk ht hs
  | iLam _ t0 t1 =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below t0 j k s hjk ht.1 hs,
        Term.occurs_subst_below t1 j k s hjk ht.2 hs]
  | iApp0 e =>
      simpa [Term.subst, Term.occurs] using Term.occurs_subst_below e j k s hjk ht hs
  | iApp1 e =>
      simpa [Term.subst, Term.occurs] using Term.occurs_subst_below e j k s hjk ht hs
  | cell _ A p q _ =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Ty.occurs_subst_below A j k s hjk ht.1.1 hs,
        Term.occurs_subst_below p j k s hjk ht.1.2 hs,
        Term.occurs_subst_below q j k s hjk ht.2 hs]
  | refl _ p =>
      simpa [Term.subst, Term.occurs] using Term.occurs_subst_below p j k s hjk ht hs
  | comp _ a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | inv _ p =>
      simpa [Term.subst, Term.occurs] using Term.occurs_subst_below p j k s hjk ht hs
  | whiskerL _ f alpha =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below f j k s hjk ht.1 hs,
        Term.occurs_subst_below alpha j k s hjk ht.2 hs]
  | whiskerR _ alpha f =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below alpha j k s hjk ht.1 hs,
        Term.occurs_subst_below f j k s hjk ht.2 hs]
  | hcomp2 a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | assocCell _ a b d =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1.1 hs,
        Term.occurs_subst_below b j k s hjk ht.1.2 hs,
        Term.occurs_subst_below d j k s hjk ht.2 hs]
  | interchangeCell a b d e =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1.1.1 hs,
        Term.occurs_subst_below b j k s hjk ht.1.1.2 hs,
        Term.occurs_subst_below d j k s hjk ht.1.2 hs,
        Term.occurs_subst_below e j k s hjk ht.2 hs]
  | pentagonCell _ a b d e =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1.1.1 hs,
        Term.occurs_subst_below b j k s hjk ht.1.1.2 hs,
        Term.occurs_subst_below d j k s hjk ht.1.2 hs,
        Term.occurs_subst_below e j k s hjk ht.2 hs]
  | diamond3 a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | zamolodchikovCell a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | graySwap a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | transport a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      simpa [Term.subst, Term.occurs, Term.occurs_subst_below a j k s hjk ht.1 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
  | dirJ P a b =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at ht
      have hs2 : Term.occurs (j + 2) (Term.shift 0 (Term.shift 0 s)) = false := by
        have h1 := Term.occurs_shift 0 (j + 1) s
        simp only [Nat.not_lt_zero, ↓reduceIte] at h1
        have hs1 : Term.occurs (j + 1) (Term.shift 0 s) = false := by
          simpa [show j + 1 ≠ 0 by omega, hs] using h1
        have h2 := Term.occurs_shift 0 (j + 2) (Term.shift 0 s)
        simp only [Nat.not_lt_zero, ↓reduceIte] at h2
        simpa [show j + 2 ≠ 0 by omega, hs1] using h2
      simpa [Term.subst, Term.occurs,
        Ty.occurs_subst_below P (j + 2) (k + 2) (Term.shift 0 (Term.shift 0 s))
          (by omega) ht.1.1 hs2,
        Term.occurs_subst_below a j k s hjk ht.1.2 hs,
        Term.occurs_subst_below b j k s hjk ht.2 hs]
end

theorem Ty.not_occurs_subst_below (B : Ty) (j k : Nat) (s : Term)
    (hjk : j < k) (hB : ¬ Ty.Occurs j B) (hs : ¬ Term.Occurs j s) :
    ¬ Ty.Occurs j (Ty.subst k s B) := by
  have hB' : Ty.occurs j B = false := by simpa [Ty.Occurs] using hB
  have hs' : Term.occurs j s = false := by simpa [Term.Occurs] using hs
  simpa [Ty.Occurs, Bool.not_eq_true] using Ty.occurs_subst_below B j k s hjk hB' hs'

/-- The bound variable of a Π stays absent after substituting under that binder. -/
theorem Ty.not_occurs0_subst_shiftN (B : Ty) (k : Nat) (a : Term) (hB : ¬ Ty.Occurs 0 B) :
    ¬ Ty.Occurs 0 (Ty.subst (k + 1) (Term.shiftN (k + 1) a) B) := by
  have hs : ¬ Term.Occurs 0 (Term.shiftN (k + 1) a) := by
    have h := Term.occurs_shift 0 0 (Term.shiftN k a)
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    simpa [Term.shiftN_succ, Term.Occurs] using h.symm
  exact Ty.not_occurs_subst_below B 0 (k + 1) (Term.shiftN (k + 1) a) (by omega) hB hs

/-! ## List characterisation of lookup, with no index-unification on `VarAt` -/

namespace Ctx

/-- Every entry strictly before index `i` has multiplicity 0. -/
def prefixZero (Γ : Ctx) (i : Nat) : Prop :=
  ∀ j, j < i → (Γ[j]?).map (·.r) = some 0

theorem get?_zero_cons (e : CtxEntry) (Γ : Ctx) : (e :: Γ)[0]? = some e := by
  rfl

theorem get?_succ_cons (e : CtxEntry) (Γ : Ctx) (i : Nat) :
    (e :: Γ)[(i + 1)]? = Γ[i]? := by
  rfl

theorem drop_one_cons (e : CtxEntry) (Γ : Ctx) : (e :: Γ).drop 1 = Γ := rfl

theorem drop_succ_cons (e : CtxEntry) (Γ : Ctx) (i : Nat) :
    (e :: Γ).drop (i + 1 + 1) = Γ.drop (i + 1) := by
  simp [List.drop, Nat.add_assoc]

theorem isZero_of_prefix (Γ : Ctx) (h : prefixZero Γ Γ.length) : isZero Γ := by
  induction Γ with
  | nil => trivial
  | cons e Γ ih =>
      have hr : e.r = 0 := by
        have h0 := h 0 (by simp)
        simp at h0
        exact h0
      have htail : prefixZero Γ Γ.length := by
        intro j hj
        have hlt : j + 1 < (e :: Γ).length := by
          simp [List.length_cons]
          omega
        simpa [get?_succ_cons] using h (j + 1) hlt
      exact ⟨hr, ih htail⟩

theorem get?_append_cons (X : Ctx) (e : CtxEntry) (Y : Ctx) (i : Nat) :
    (X ++ e :: Y)[i]? =
      if i < X.length then X[i]?
      else if i = X.length then some e
      else Y[(i - X.length - 1)]? := by
  induction X generalizing i with
  | nil =>
      cases i with
      | zero =>
          rw [List.nil_append, List.length_nil, get?_zero_cons]
          rfl
      | succ i =>
          rw [List.nil_append, List.length_nil, get?_succ_cons]
          rfl
  | cons x X ih =>
      cases i with
      | zero =>
          rw [List.cons_append, List.length_cons, get?_zero_cons]
          rfl
      | succ i =>
          rw [List.cons_append, get?_succ_cons, List.length_cons, ih]
          by_cases hlt : i < X.length
          · simp [hlt, Nat.succ_lt_succ hlt]
          · by_cases heq : i = X.length
            · simp [hlt, heq]
            · have hlt' : ¬ i + 1 < X.length + 1 := by omega
              have hne' : i + 1 ≠ X.length + 1 := by omega
              have hsub : (i + 1) - (X.length + 1) - 1 = i - X.length - 1 := by omega
              simp [hlt, heq, hlt', hne', hsub]

theorem drop_append_cons_succ (X : Ctx) (e : CtxEntry) (Y : Ctx) :
    (X ++ e :: Y).drop (X.length + 1) = Y := by
  induction X with
  | nil => simp [List.drop]
  | cons x X ih =>
      simp only [List.cons_append, List.length_cons, Nat.succ_add]
      rw [List.drop_succ_cons, ih]

/-- `VarAt` read off the list: the entry at `i` is the unique multiplicity-1 declaration, earlier entries are unused, and the tail is unused. -/
theorem VarAt_iff {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree} :
    VarAt Γ i A d ↔
      ∃ e, Γ[i]? = some e ∧ e.r = 1 ∧ e.A = A ∧ e.d = d ∧
        prefixZero Γ i ∧ isZero (Γ.drop (i + 1)) := by
  constructor
  · intro h
    induction h with
    | here hz =>
        refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro j hj; simp at hj
        · simpa using hz
    | @there e Γ i A d hr h ih =>
        obtain ⟨e0, hget, hr1, hA, hd, hpre, htail⟩ := ih
        refine ⟨e0, ?_, hr1, hA, hd, ?_, ?_⟩
        · simpa [get?_succ_cons] using hget
        · intro j hj
          cases j with
          | zero => simp [hr]
          | succ j =>
              simpa [get?_succ_cons] using hpre j (by omega)
        · simpa [drop_succ_cons] using htail
  · intro h
    rcases h with ⟨e, hget, hr, hA, hd, hpre, htail⟩
    induction i generalizing Γ with
    | zero =>
        cases Γ with
        | nil =>
            have hnone : (([] : List CtxEntry)[0]? : Option CtxEntry) = none := rfl
            rw [hnone] at hget
            cases hget
        | cons e' Γ =>
            cases hget
            have he : e = ⟨1, A, d⟩ := by
              obtain ⟨r, A', d'⟩ := e
              subst hr
              subst hA
              subst hd
              rfl
            rw [he]
            exact VarAt.here (by simpa [drop_one_cons] using htail)
    | succ i ih =>
        cases Γ with
        | nil =>
            have hnone : (([] : List CtxEntry)[(i + 1)]? : Option CtxEntry) = none := rfl
            rw [hnone] at hget
            cases hget
        | cons e' Γ =>
            have hr0 : e'.r = 0 := by
              have h0 := hpre 0 (by simp)
              simp at h0
              exact h0
            have hpre' : prefixZero Γ i := by
              intro j hj
              simpa [get?_succ_cons] using hpre (j + 1) (by omega)
            have htail' : isZero (Γ.drop (i + 1)) := by
              simpa [drop_succ_cons] using htail
            have hget' : Γ[i]? = some e := by simpa [get?_succ_cons] using hget
            exact VarAt.there hr0 (ih hget' hpre' htail')

theorem Lookup_of_get? :
    ∀ {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree} {e : CtxEntry},
      Γ[i]? = some e → e.A = A → e.d = d → Lookup Γ i A d
  | [], _, _, _, _, hget, _, _ => by
      cases hget
  | _ :: _, 0, _, _, _, hget, hA, hd => by
      cases hget
      subst hA; subst hd
      exact Lookup.here
  | _ :: Γ, i + 1, A, d, e, hget, hA, hd =>
      Lookup.there (Lookup_of_get? (Γ := Γ) (i := i) (by simpa [get?_succ_cons] using hget) hA hd)

/-- `Lookup` ignores multiplicity. -/
theorem Lookup_iff {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree} :
    Lookup Γ i A d ↔ ∃ e, Γ[i]? = some e ∧ e.A = A ∧ e.d = d := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨_, rfl, rfl, rfl⟩
    | @there e Γ i A d h ih =>
        obtain ⟨e0, hget, hA, hd⟩ := ih
        exact ⟨e0, by simpa [get?_succ_cons] using hget, hA, hd⟩
  · intro h
    rcases h with ⟨e, hget, hA, hd⟩
    exact Lookup_of_get? hget hA hd

/-- The same three-way split the old substitution proof uses. -/
theorem VarAt.append_split : ∀ {X : Ctx} {e : CtxEntry} {Y : Ctx} {i : Nat} {A : Ty}
    {d : Bidegree}, VarAt (X ++ e :: Y) i A d →
    (i = X.length ∧ e.r = 1 ∧ e.A = A ∧ e.d = d ∧ isZero X ∧ isZero Y) ∨
    (i < X.length ∧ e.r = 0 ∧ VarAt (X ++ Y) i A d) ∨
    (X.length < i ∧ e.r = 0 ∧ VarAt (X ++ Y) (i - 1) A d)
  | [], e, Y, i, A, d, h => by
      simp only [List.nil_append] at h
      cases h with
      | here hz => exact Or.inl ⟨rfl, rfl, rfl, rfl, trivial, hz⟩
      | there hr h' =>
          exact Or.inr (Or.inr ⟨by simp, hr, by simpa using h'⟩)
  | x :: X, e, Y, i, A, d, h => by
      simp only [List.cons_append] at h
      cases h with
      | here hz =>
          have hz' := isZero_append.mp hz
          refine Or.inr (Or.inl ⟨by simp, hz'.2.1, ?_⟩)
          exact VarAt.here (isZero_append.mpr ⟨hz'.1, hz'.2.2⟩)
      | there hr h' =>
          rename_i i'
          rcases VarAt.append_split h' with
            ⟨hi, he1, hA, hd, hZX, hZY⟩ | ⟨hi, he0, hv⟩ | ⟨hi, he0, hv⟩
          · exact Or.inl ⟨by simp [hi], he1, hA, hd, ⟨hr, hZX⟩, hZY⟩
          · exact Or.inr (Or.inl ⟨by simp; omega, he0, VarAt.there hr hv⟩)
          · refine Or.inr (Or.inr ⟨by simp; omega, he0, ?_⟩)
            have : i' - 1 + 1 = i' + 1 - 1 := by omega
            have h'' := VarAt.there (e := x) hr hv
            rw [this] at h''
            simpa using h''

theorem Lookup.append_split : ∀ {X : Ctx} {e : CtxEntry} {Y : Ctx} {i : Nat} {A : Ty}
    {d : Bidegree}, Lookup (X ++ e :: Y) i A d →
    (i = X.length ∧ e.A = A ∧ e.d = d) ∨
    (i < X.length ∧ Lookup (X ++ Y) i A d) ∨
    (X.length < i ∧ Lookup (X ++ Y) (i - 1) A d)
  | [], _, _, _, _, _, h => by
      simp only [List.nil_append] at h
      cases h with
      | here => exact Or.inl ⟨rfl, rfl, rfl⟩
      | there h' => exact Or.inr (Or.inr ⟨by simp, by simpa using h'⟩)
  | x :: X, e, Y, _, _, _, h => by
      simp only [List.cons_append] at h
      cases h with
      | here => exact Or.inr (Or.inl ⟨by simp, Lookup.here⟩)
      | there h' =>
          rename_i i'
          rcases Lookup.append_split h' with ⟨hi, hA, hd⟩ | ⟨hi, hv⟩ | ⟨hi, hv⟩
          · exact Or.inl ⟨by simp [hi], hA, hd⟩
          · exact Or.inr (Or.inl ⟨by simp; omega, Lookup.there hv⟩)
          · refine Or.inr (Or.inr ⟨by simp; omega, ?_⟩)
            have : i' - 1 + 1 = i' + 1 - 1 := by omega
            have h'' := Lookup.there (e := x) hv
            rw [this] at h''
            simpa using h''

theorem isZero_substTel_iff {Ξ : Ctx} (a : Term) : isZero (substTel Ξ a) ↔ isZero Ξ := by
  induction Ξ with
  | nil => simp [substTel]
  | cons e Ξ ih =>
      cases e with
      | mk r A d =>
          simp only [substTel, isZero_cons, ih]

theorem isZero_substTel {Ξ : Ctx} (h : isZero Ξ) (a : Term) : isZero (substTel Ξ a) :=
  (isZero_substTel_iff a).mpr h

theorem substTel_get? (a : Term) :
    ∀ (Ξ : Ctx) (i : Nat), i < Ξ.length →
      (substTel Ξ a)[i]? =
        (Ξ[i]?).map fun e =>
          { e with
            A := Ty.subst (Ξ.length - (i + 1)) (Term.shiftN (Ξ.length - (i + 1)) a) e.A } := by
  intro Ξ
  induction Ξ with
  | nil =>
      intro i hi
      exact absurd hi (Nat.not_lt_zero i)
  | cons e Ξ ih =>
      intro i hi
      cases i with
      | zero =>
          cases e with
          | mk r A d =>
              have hlen : (⟨r, A, d⟩ :: Ξ).length - 1 = Ξ.length := by
                simp [List.length_cons]
              simp only [hlen, substTel, get?_zero_cons]
              rfl
      | succ i =>
          have hi' : i < Ξ.length := by
            simp [List.length_cons] at hi
            omega
          simp only [substTel, get?_succ_cons, List.length_cons, ih i hi']
          have hidx : Ξ.length - (i + 1) = Ξ.length + 1 - (i + 1 + 1) := by omega
          rw [hidx]

theorem isZero_substTel_append {Ξ Y : Ctx} {A : Ty} {d : Bidegree} (a : Term) :
    isZero (substTel Ξ a ++ Y) ↔ isZero (Ξ ++ ⟨0, A, d⟩ :: Y) := by
  rw [isZero_append, isZero_substTel_iff, isZero_append, isZero_cons]
  simp

theorem substTel_drop (a : Term) :
    ∀ (Ξ : Ctx) (k : Nat), k ≤ Ξ.length →
      (substTel Ξ a).drop k = substTel (Ξ.drop k) a := by
  intro Ξ k hk
  induction k generalizing Ξ with
  | zero => simp
  | succ k ih =>
      cases Ξ with
      | nil => simp at hk
      | cons e Ξ =>
          simp only [substTel, List.drop_succ_cons, List.drop_succ_cons]
          exact ih Ξ (by simp [List.length_cons] at hk; omega)

/-- Variable inside `Ξ`: same index, stored type rewritten by `substTel`. -/
theorem VarAt.substTel_low (a : Term) :
    ∀ {Ξ Y : Ctx} {i : Nat} {A : Ty} {d : Bidegree},
      VarAt (Ξ ++ Y) i A d → i < Ξ.length →
        VarAt (substTel Ξ a ++ Y) i
          (Ty.subst (Ξ.length - (i + 1)) (Term.shiftN (Ξ.length - (i + 1)) a) A) d := by
  intro Ξ
  induction Ξ with
  | nil =>
      intros
      simp_all
  | cons e Ξ ih =>
      intro Y i A d hv hi
      have hvC : VarAt (e :: (Ξ ++ Y)) i A d := by
        simpa [List.cons_append] using hv
      cases hvC with
      | here hz =>
          have hΞ : isZero Ξ := (isZero_append.mp hz).1
          have hY : isZero Y := (isZero_append.mp hz).2
          have hzero := isZero_append.mpr ⟨isZero_substTel hΞ a, hY⟩
          simpa [substTel] using
            (VarAt.here (A := Ty.subst Ξ.length (Term.shiftN Ξ.length a) A) (d := d) hzero)
      | there hr hv' =>
          rename_i i
          have hi' : i < Ξ.length := by
            simp [List.length_cons] at hi
            omega
          have hvS := ih hv' hi'
          have hthere := VarAt.there
            (e := ⟨e.r, Ty.subst Ξ.length (Term.shiftN Ξ.length a) e.A, e.d⟩) hr hvS
          simpa [substTel, List.length_cons] using hthere

theorem Lookup.substTel_low (a : Term) :
    ∀ {Ξ Y : Ctx} {i : Nat} {A : Ty} {d : Bidegree},
      Lookup (Ξ ++ Y) i A d → i < Ξ.length →
        Lookup (substTel Ξ a ++ Y) i
          (Ty.subst (Ξ.length - (i + 1)) (Term.shiftN (Ξ.length - (i + 1)) a) A) d := by
  intro Ξ
  induction Ξ with
  | nil =>
      intros
      simp_all
  | cons e Ξ ih =>
      intro Y i A d hv hi
      have hvC : Lookup (e :: (Ξ ++ Y)) i A d := by
        simpa [List.cons_append] using hv
      cases hvC with
      | here =>
          rename_i r
          simpa [substTel] using
            (Lookup.here (r := r)
              (A := Ty.subst Ξ.length (Term.shiftN Ξ.length a) A) (d := d)
              (Γ := substTel Ξ a ++ Y))
      | there hv' =>
          rename_i i
          have hi' : i < Ξ.length := by
            simp [List.length_cons] at hi
            omega
          have hthere := Lookup.there
            (e := ⟨e.r, Ty.subst Ξ.length (Term.shiftN Ξ.length a) e.A, e.d⟩)
            (ih hv' hi')
          simpa [substTel, List.length_cons] using hthere

/-- Variable in the tail `Y`: `substTel` does not change that entry or its index. -/
theorem VarAt.substTel_high (a : Term) :
    ∀ {Ξ Y : Ctx} {i : Nat} {A : Ty} {d : Bidegree},
      VarAt (Ξ ++ Y) i A d → Ξ.length ≤ i →
        VarAt (substTel Ξ a ++ Y)
          ((substTel Ξ a).length + (i - Ξ.length)) A d := by
  intro Ξ
  induction Ξ with
  | nil =>
      intro Y i A d hv _
      simpa [substTel, substTel_length, Nat.sub_zero] using hv
  | cons e Ξ ih =>
      intro Y i A d hv hi
      have hvC : VarAt (e :: (Ξ ++ Y)) i A d := by
        simpa [List.cons_append] using hv
      cases hvC with
      | here _ =>
          simp [List.length_cons] at hi
      | there hr hv' =>
          rename_i i
          have hi' : Ξ.length ≤ i := by
            simp [List.length_cons] at hi
            omega
          have hvS := ih hv' hi'
          have hthere := VarAt.there
            (e := ⟨e.r, Ty.subst Ξ.length (Term.shiftN Ξ.length a) e.A, e.d⟩) hr hvS
          have hcomm :
              (substTel Ξ a).length + (i - Ξ.length) + 1 =
                (substTel Ξ a).length + 1 + (i - Ξ.length) := by
            omega
          rw [hcomm] at hthere
          simpa [substTel] using hthere

theorem Lookup.substTel_high (a : Term) :
    ∀ {Ξ Y : Ctx} {i : Nat} {A : Ty} {d : Bidegree},
      Lookup (Ξ ++ Y) i A d → Ξ.length ≤ i →
        Lookup (substTel Ξ a ++ Y)
          ((substTel Ξ a).length + (i - Ξ.length)) A d := by
  intro Ξ
  induction Ξ with
  | nil =>
      intro Y i A d hv _
      simpa [substTel, substTel_length, Nat.sub_zero] using hv
  | cons e Ξ ih =>
      intro Y i A d hv hi
      have hvC : Lookup (e :: (Ξ ++ Y)) i A d := by
        simpa [List.cons_append] using hv
      cases hvC with
      | here =>
          simp [List.length_cons] at hi
      | there hv' =>
          rename_i i
          have hi' : Ξ.length ≤ i := by
            simp [List.length_cons] at hi
            omega
          have hvS := ih hv' hi'
          have hthere := Lookup.there
            (e := ⟨e.r, Ty.subst Ξ.length (Term.shiftN Ξ.length a) e.A, e.d⟩) hvS
          have hcomm :
              (substTel Ξ a).length + (i - Ξ.length) + 1 =
                (substTel Ξ a).length + 1 + (i - Ξ.length) := by
            omega
          rw [hcomm] at hthere
          simpa [substTel] using hthere

end Ctx

namespace CtxAddU

theorem substTel {u : Nat} {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU u Γ₁ Γ₂ Γ) (a : Term) :
    CtxAddU u (Ctx.substTel Γ₁ a) (Ctx.substTel Γ₂ a) (Ctx.substTel Γ a) := by
  induction h with
  | nil =>
      simp [Ctx.substTel]
      exact CtxAddU.nil
  | cons h ih =>
      have hl := h.length_eq
      simp only [Ctx.substTel]
      rw [hl.1]
      rw [hl.1.symm.trans hl.2]
      exact CtxAddU.cons ih

end CtxAddU

/-- The tail under `Ξ` stays well-formed after `substTel`. -/
theorem Ctx.substTel_wf_over {Ξ Y : Ctx} {r : Nat} {Ax : Ty} {dx : Bidegree}
    (h : Ctx.WF (Ξ ++ ⟨r, Ax, dx⟩ :: Y)) (a : Term) (ha : Term.Scoped Y.length a) :
    Ctx.WF (Ctx.substTel Ξ a ++ Y) := by
  induction Ξ with
  | nil =>
      simpa [Ctx.substTel] using h.2
  | cons e Ξ ih =>
      have htail := ih (by simpa [List.cons_append] using h.2)
      have hsc : Ty.Scoped (Y.length + Ξ.length + 1) e.A := by
        simpa [List.cons_append, List.length_append, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using h.1
      have hB := Ty.subst_wk_scoped e.A Y.length Ξ.length a hsc ha
      have hlen : (Ctx.substTel Ξ a ++ Y).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, Nat.add_comm]
      refine ⟨?_, htail⟩
      simpa [Ctx.substTel, hlen] using hB

/-- Typing of the substituted variable: weaken `a` through `substTel Ξ a` (zero multiplicities). -/
theorem DHasType.weakenSubstTel {μ : Mode} {Θ : Ctx} {a : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Θ a A d) {Ξ Y : Ctx} {r : Nat} {dx : Bidegree}
    (hWF : Ctx.WF (Ξ ++ ⟨r, A, dx⟩ :: Y)) (hz : Ctx.isZero Ξ)
    (hsh : Ctx.shape Y = Ctx.shape Θ) (hsc : Term.Scoped Y.length a) :
    DHasType μ (Ctx.substTel Ξ a ++ Θ) (Term.shiftN Ξ.length a) (Ty.shiftN Ξ.length A) d := by
  have hlenYT : Θ.length = Y.length := by
    simpa [Ctx.shape_length] using congrArg List.length hsh.symm
  induction Ξ with
  | nil =>
      simpa [Ctx.substTel, Term.shiftN, Ty.shiftN] using ht
  | cons e Ξ ih =>
      have ih' := ih (by simpa [List.cons_append] using hWF.2) hz.2
      have hscA : Ty.Scoped (Y.length + Ξ.length + 1) e.A := by
        simpa [List.cons_append, List.length_append, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hWF.1
      have hB := Ty.subst_wk_scoped e.A Y.length Ξ.length a hscA hsc
      have hlen : (Ctx.substTel Ξ a ++ Θ).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, hlenYT, Nat.add_comm]
      have hw := DHasType.weaken (dB := e.d) ih' (by simpa [hlen] using hB)
      cases e with
      | mk rr Av dv =>
          have hr : rr = 0 := by simpa using hz.1
          subst hr
          simpa [Ctx.substTel, Term.shiftN_succ, Ty.shiftN_succ] using hw

/-- A typed term is scoped in its context. Needed to feed `subst_wk_scoped`. -/
theorem DHasType.tm_scoped {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t A d) : Term.Scoped Γ.length t := by
  induction ht with
  | const => simp [Term.Scoped, List.length_nil]
  | var _ Γ i _ _ _ hv =>
      rcases Ctx.VarAt_iff.mp hv with ⟨_, hget, _⟩
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, _⟩
      simpa [Term.Scoped] using hlt
  | varZero _ i _ _ _ _ hlk _ =>
      rcases Ctx.Lookup_iff.mp hlk with ⟨_, hget, _⟩
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, _⟩
      simpa [Term.Scoped] using hlt
  | weaken0 _ Γ _ _ t _ _ _ _ _ heq ih =>
      subst heq
      simpa [List.length_cons] using Term.shift_scoped t Γ.length 0 ih
  | tick _ _ t _ _ _ _ ih =>
      simpa [Term.Scoped] using ih
  | lam _ _ _ A _ t _ _ hA _ _ ih =>
      exact ⟨hA, ih⟩
  | app _ _ _ _ _ _ _ f a _ _ _ _ _ hadd _ _ _ ihf iha =>
      have hlen := (CtxAddMul.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ihf, by simpa [hlen.1.symm.trans hlen.2] using iha⟩
  | pair _ _ _ _ _ _ a b _ _ _ _ hadd iha ihb =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using iha, by simpa [hlen.1.symm.trans hlen.2] using ihb⟩
  | letPair _ _ _ _ _ _ _ u v _ _ _ _ _ _ _ hadd _ ihu ihv =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ihu, by simpa [hlen.1.symm.trans hlen.2] using ihv⟩
  | iLam _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
      exact ⟨ih0, ih1⟩
  | iApp0 _ _ _ _ _ _ _ _ _ ih =>
      simpa [Term.Scoped] using ih
  | iApp1 _ _ _ _ _ _ _ _ _ _ ih =>
      simpa [Term.Scoped] using ih
  | transport _ Γ₁ Γ₂ Γ _ _ _ _ phi u _ _ _ _ _ _ _ _ _ _ hadd _ _ ihφ ihu =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ihφ,
        by simpa [hlen.1.symm.trans hlen.2] using ihu⟩
  | dirJ _ Γ₁ Γ₂ Γ k A P p q d phi dp dq bdd bdφ hk hP hp hq hpq hd hphi hadd
      hguard ihp ihq ihd ihφ =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨hP, by simpa [hlen.2] using ihd,
        by simpa [hlen.1.symm.trans hlen.2] using ihφ⟩
  | cell _ _ _ _ _ _ _ _ _ _ hA _ _ _ _ _ ihp ihq =>
      exact ⟨hA, ihp, ihq⟩
  | refl _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | inv _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | whiskerL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | whiskerR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | hcomp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | assocCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h12 h123 ih1 ih2 ih3 =>
      have hlen12 := (CtxAdd.iff.mp h12).length_eq
      have hlen3 := (CtxAdd.iff.mp h123).length_eq
      exact ⟨by simpa [hlen12.2, hlen3.2] using ih1,
        by simpa [hlen12.1.symm.trans hlen12.2, hlen3.2] using ih2,
        by simpa [hlen3.1.symm.trans hlen3.2] using ih3⟩
  | interchangeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      have hlen12 := (CtxAdd.iff.mp h12).length_eq
      have hlen123 := (CtxAdd.iff.mp h123).length_eq
      have hlen4 := (CtxAdd.iff.mp h4).length_eq
      exact ⟨by simpa [hlen12.2, hlen123.2, hlen4.2] using ih1,
        by simpa [hlen12.1.symm.trans hlen12.2, hlen123.2, hlen4.2] using ih2,
        by simpa [hlen123.1.symm.trans hlen123.2, hlen4.2] using ih3,
        by simpa [hlen4.1.symm.trans hlen4.2] using ih4⟩
  | pentagonCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      have hlen12 := (CtxAdd.iff.mp h12).length_eq
      have hlen123 := (CtxAdd.iff.mp h123).length_eq
      have hlen4 := (CtxAdd.iff.mp h4).length_eq
      exact ⟨by simpa [hlen12.2, hlen123.2, hlen4.2] using ih1,
        by simpa [hlen12.1.symm.trans hlen12.2, hlen123.2, hlen4.2] using ih2,
        by simpa [hlen123.1.symm.trans hlen123.2, hlen4.2] using ih3,
        by simpa [hlen4.1.symm.trans hlen4.2] using ih4⟩
  | diamond3 _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | zamolodchikovCell _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | graySwap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩

theorem Ctx.WF.get_scoped {Γ : Ctx} (hWF : Ctx.WF Γ) {i : Nat} {e : CtxEntry}
    (hget : Γ[i]? = some e) : Ty.Scoped (Γ.length - (i + 1)) e.A := by
  induction Γ generalizing i with
  | nil => simp at hget
  | cons x Γ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst e
          simpa using hWF.1
      | succ i =>
          have htail : Γ[i]? = some e := by simpa using hget
          have hs := ih hWF.2 htail
          simpa [List.length_cons] using hs

/-- The result type of a dependent derivation is scoped in its context. -/
theorem DHasType.ty_scoped {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t A d) : Ty.Scoped Γ.length A := by
  induction ht with
  | const => trivial
  | var _ Γ i A _ hWF hv =>
      rcases Ctx.VarAt_iff.mp hv with ⟨e, hget, _, hA, _⟩
      subst hA
      have hs := hWF.get_scoped hget
      have hlt : i + 1 ≤ Γ.length := by
        rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, _⟩
        omega
      simpa [Nat.sub_add_cancel hlt] using
        Ty.shiftN_scoped (i + 1) e.A (Γ.length - (i + 1)) hs
  | varZero Γ i A _ hWF _ hlk _ =>
      rcases Ctx.Lookup_iff.mp hlk with ⟨e, hget, hA, _⟩
      subst hA
      have hs := hWF.get_scoped hget
      have hlt : i + 1 ≤ Γ.length := by
        rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, _⟩
        omega
      simpa [Nat.sub_add_cancel hlt] using
        Ty.shiftN_scoped (i + 1) e.A (Γ.length - (i + 1)) hs
  | weaken0 _ Γ _ _ _ _ A _ _ _ _ ih =>
      simpa [List.length_cons] using Ty.shift_scoped A Γ.length 0 ih
  | tick _ _ _ _ _ _ _ ih => exact ih
  | lam _ _ _ _ _ _ _ _ hA _ _ ih => exact ⟨hA, by simpa using ih⟩
  | app _ _ _ Γ _ _ B _ a _ _ _ hf ha hadd _ _ _ ihf _ =>
      have hlen := (CtxAddMul.iff.mp hadd).length_eq
      have hB : Ty.Scoped (Γ.length + 1) B := by simpa [hlen.2] using ihf.2
      have ha' : Term.Scoped Γ.length a := by
        simpa [hlen.1.symm.trans hlen.2] using DHasType.tm_scoped ha
      exact Ty.subst_scoped hB ha'
  | pair _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1, by simpa [hlen.1.symm.trans hlen.2] using ih2⟩
  | letPair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC _ _ => exact hC
  | iLam _ _ _ A _ _ _ _ hA ht0 ht1 _ _ _ =>
      exact ⟨hA, DHasType.tm_scoped ht0, DHasType.tm_scoped ht1⟩
  | iApp0 _ _ _ _ _ _ _ _ _ ih => exact ih.1
  | iApp1 _ _ _ _ _ _ _ _ _ _ ih => exact ih.1
  | transport _ Γ₁ Γ₂ Γ A B p q phi u dp dq bdφ bdu hB hp hq hpq hphi hu hadd
      ihp ihq ihphi ihu =>
      have hq' : Term.Scoped Γ.length q := by
        simpa [Ctx.zeroCtx, Ctx.zeroify_length] using DHasType.tm_scoped hq
      exact Ty.subst_scoped hB hq'
  | dirJ _ Γ₁ Γ₂ Γ k A P p q d phi dp dq bdd bdφ hk hP hp hq hpq hd hφ hadd
      hguard ihp ihq ihd ihφ =>
      have hq' : Term.Scoped Γ.length q := by
        simpa [Ctx.zeroCtx, Ctx.zeroify_length] using DHasType.tm_scoped hq
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      have hφ' : Term.Scoped Γ.length phi := by
        simpa [hlen.1.symm.trans hlen.2] using DHasType.tm_scoped hφ
      exact Ty.subst2_scoped hP hq' hφ'
  | cell _ _ _ A _ _ _ _ _ _ hA hp hq _ _ _ _ _ =>
      exact ⟨hA, DHasType.tm_scoped hp, DHasType.tm_scoped hq⟩
  | refl _ _ _ A p _ _ hA hp _ _ =>
      exact ⟨hA, DHasType.tm_scoped hp, DHasType.tm_scoped hp⟩
  | comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1.1, by simpa [hlen.2] using ih1.2.1,
        by simpa [hlen.1.symm.trans hlen.2] using ih2.2.2⟩
  | inv _ _ _ _ _ _ _ _ _ _ _ ih => exact ⟨ih.1, ih.2.2, ih.2.1⟩
  | whiskerL _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1.1, by simpa [hlen.2] using ih1.2.1,
        by simpa [hlen.1.symm.trans hlen.2] using ih2.2.2⟩
  | whiskerR _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1.1, by simpa [hlen.2] using ih1.2.1,
        by simpa [hlen.1.symm.trans hlen.2] using ih2.2.2⟩
  | hcomp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨⟨by simpa [hlen.2] using ih1.1,
          by simpa [hlen.1.symm.trans hlen.2] using ih2.1⟩,
        ⟨by simpa [hlen.2] using ih1.2.1,
          by simpa [hlen.1.symm.trans hlen.2] using ih2.2.1⟩,
        ⟨by simpa [hlen.2] using ih1.2.2,
          by simpa [hlen.1.symm.trans hlen.2] using ih2.2.2⟩⟩
  | assocCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h12 h123 ih1 ih2 ih3 =>
      have hlen12 := (CtxAdd.iff.mp h12).length_eq
      have hlen3 := (CtxAdd.iff.mp h123).length_eq
      exact ⟨by simpa [hlen12.2, hlen3.2] using ih1.1,
        by simpa [hlen12.2, hlen3.2] using ih1.2.1,
        by simpa [hlen3.1.symm.trans hlen3.2] using ih3.2.2⟩
  | interchangeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 h3 h4 h12 h123 hAdd ih1 ih2 ih3 ih4 =>
      have hlen12 := (CtxAdd.iff.mp h12).length_eq
      have hlen123 := (CtxAdd.iff.mp h123).length_eq
      have hlen4 := (CtxAdd.iff.mp hAdd).length_eq
      exact ⟨⟨by simpa [hlen12.2, hlen123.2, hlen4.2] using ih1.1,
          by simpa [hlen123.1.symm.trans hlen123.2, hlen4.2] using ih3.1⟩,
        ⟨by simpa [hlen12.2, hlen123.2, hlen4.2] using ih1.2.1,
          by simpa [hlen123.1.symm.trans hlen123.2, hlen4.2] using ih3.2.1⟩,
        ⟨by simpa [hlen12.1.symm.trans hlen12.2, hlen123.2, hlen4.2] using ih2.2.2,
          by simpa [hlen4.1.symm.trans hlen4.2] using ih4.2.2⟩⟩
  | pentagonCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 h3 h4 h12 h123 hAdd ih1 ih2 ih3 ih4 =>
      have hlen12 := (CtxAdd.iff.mp h12).length_eq
      have hlen123 := (CtxAdd.iff.mp h123).length_eq
      have hlen4 := (CtxAdd.iff.mp hAdd).length_eq
      exact ⟨by simpa [hlen12.2, hlen123.2, hlen4.2] using ih1.1,
        by simpa [hlen12.2, hlen123.2, hlen4.2] using ih1.2.1,
        by simpa [hlen4.1.symm.trans hlen4.2] using ih4.2.2⟩
  | diamond3 _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1.1, by simpa [hlen.2] using ih1.2.1,
        by simpa [hlen.2] using ih1.2.2⟩
  | zamolodchikovCell _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨by simpa [hlen.2] using ih1.1, by simpa [hlen.2] using ih1.2.1,
        by simpa [hlen.2] using ih1.2.2⟩
  | graySwap _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hadd ih1 ih2 =>
      have hlen := (CtxAdd.iff.mp hadd).length_eq
      exact ⟨⟨by simpa [hlen.2] using ih1.1,
          by simpa [hlen.1.symm.trans hlen.2] using ih2.1⟩,
        ⟨by simpa [hlen.2] using ih1.2.1,
          by simpa [hlen.1.symm.trans hlen.2] using ih2.2.1⟩,
        ⟨by simpa [hlen.2] using ih1.2.2,
          by simpa [hlen.1.symm.trans hlen.2] using ih2.2.2⟩⟩

end QCDTT
