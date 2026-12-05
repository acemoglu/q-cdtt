/-
  Q-CDTT — Graded open substitution (open arguments, `CtxAddMul`).

  This module replaces the former `SubstBody` / `OpenSpine`-restricted,
  Hom-heavy development.  Public theorems quantify over **arbitrary** terms:

  * `subst_typing_open_at` — telescope version
      `Ξ, x :_r A @ d₁, Y ⊢ t : B @ D`   and   `Θ ⊢ a : A @ d₁`
      with `Y ⊕ r•Θ = Γ`  ⟹  `Ξ, Γ ⊢ t[a/x] : B @ D`.
    The argument may live in an *open* context `Θ`; the quantity accounting
    is the raw-`r` merge `CtxAddMul` (so `r = 0` zeroes `Θ`'s contribution).
  * `subst_typing` — the one-binder case (`Ξ = []`, `Term.subst0`).

  Because `Var` returns the *declared* degree `d₁` (not `⟨0,0⟩`), substitution
  of an argument typed at exactly `d₁` leaves every bidegree unchanged.

  Erased uses (`Var-Zero`) of the substituted variable require an erased
  typing of the argument in the zeroed argument context (`ha0`).  The
  multiplicity-conditioned hypothesis `1 ≤ r → …` lets the `r = 0` case drop
  the runtime argument entirely.

  Conventions: closed (non-dependent) types, see `Typing.lean`.
-/
import LeanProof.QCDTT.Typing

namespace QCDTT
namespace ParallelSubst

/-! ## Iterated weakening of the payload -/

/-- `shiftN n a = shift₀ⁿ a`. -/
def shiftN : Nat → Term → Term
  | 0, a => a
  | n + 1, a => Term.shift 0 (shiftN n a)

@[simp] theorem shiftN_zero (a : Term) : shiftN 0 a = a := rfl
@[simp] theorem shiftN_succ (n : Nat) (a : Term) :
    shiftN (n + 1) a = Term.shift 0 (shiftN n a) := rfl

/--
Result type after substituting at `k`.  An `iLam`'s path endpoints live in the
same index context as the term, so they are substituted; every other type is
left unchanged (Π-codomains are non-dependent in this fragment).
-/
def outTy (k : Nat) (s : Term) (_t : Term) (B : Ty) : Ty :=
  Ty.subst k s B

theorem outTy_of_closed {k : Nat} {s : Term} {t : Term} {B : Ty}
    (hB : Ty.Closed B) : outTy k s t B = B := by
  simp [outTy, Ty.Closed.subst hB]

/-- Weakening commutes with the payload schedule `shiftN`. -/
theorem Term.subst_shift0_comm (t s : Term) (k : Nat) :
    Term.subst (k + 1) (shiftN (k + 1) s) (Term.shift 0 t) =
      Term.shift 0 (Term.subst k (shiftN k s) t) := by
  have := Term.subst_shift_comm t (shiftN k s) 0 k (Nat.zero_le k)
  simpa using this

end ParallelSubst

namespace Ctx

theorem VarAt.append_inv : ∀ {X : Ctx} {e : CtxEntry} {Y : Ctx} {i : Nat} {A : Ty}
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
          rcases VarAt.append_inv h' with
            ⟨hi, he1, hA, hd, hZX, hZY⟩ | ⟨hi, he0, hv⟩ | ⟨hi, he0, hv⟩
          · exact Or.inl ⟨by simp [hi], he1, hA, hd, ⟨hr, hZX⟩, hZY⟩
          · exact Or.inr (Or.inl ⟨by simp; omega, he0, VarAt.there hr hv⟩)
          · refine Or.inr (Or.inr ⟨by simp; omega, he0, ?_⟩)
            have : i' - 1 + 1 = i' + 1 - 1 := by omega
            have h'' := VarAt.there (e := x) hr hv
            rw [this] at h''
            simpa using h''

theorem Lookup.append_inv : ∀ {X : Ctx} {e : CtxEntry} {Y : Ctx} {i : Nat} {A : Ty}
    {d : Bidegree}, Lookup (X ++ e :: Y) i A d →
    (i = X.length ∧ e.A = A ∧ e.d = d) ∨
    (i < X.length ∧ Lookup (X ++ Y) i A d) ∨
    (X.length < i ∧ Lookup (X ++ Y) (i - 1) A d)
  | [], e, Y, i, A, d, h => by
      simp only [List.nil_append] at h
      cases h with
      | here => exact Or.inl ⟨rfl, rfl, rfl⟩
      | there h' => exact Or.inr (Or.inr ⟨by simp, by simpa using h'⟩)
  | x :: X, e, Y, i, A, d, h => by
      simp only [List.cons_append] at h
      cases h with
      | here => exact Or.inr (Or.inl ⟨by simp, Lookup.here⟩)
      | there h' =>
          rename_i i'
          rcases Lookup.append_inv h' with ⟨hi, hA, hd⟩ | ⟨hi, hv⟩ | ⟨hi, hv⟩
          · exact Or.inl ⟨by simp [hi], hA, hd⟩
          · exact Or.inr (Or.inl ⟨by simp; omega, Lookup.there hv⟩)
          · refine Or.inr (Or.inr ⟨by simp; omega, ?_⟩)
            have : i' - 1 + 1 = i' + 1 - 1 := by omega
            have h'' := Lookup.there (e := x) hv
            rw [this] at h''
            simpa using h''

end Ctx

theorem zeroify_eq_of_shape_zero : ∀ {Γ₁ Γ₂ : Ctx},
    Ctx.isZero Γ₁ → Ctx.shape Γ₁ = Ctx.shape Γ₂ → Ctx.zeroify Γ₂ = Γ₁
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Ctx.shape] at h
  | _ :: _, [], _, h => by simp [Ctx.shape] at h
  | e₁ :: Γ₁, e₂ :: Γ₂, hz, h => by
      simp only [Ctx.shape_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hA, hd⟩, h'⟩ := h
      simp only [Ctx.zeroify_cons]
      rw [zeroify_eq_of_shape_zero hz.2 h']
      have hr : e₁.r = 0 := hz.1
      cases e₁; cases e₂
      simp only at hA hd hr
      subst hA; subst hd; subst hr
      rfl

theorem Bidegree.eq_of_pos_zero {d : Bidegree} (h : d.pos = 0) :
    (⟨0, d.neg⟩ : Bidegree) = d := by
  cases d
  simp only at h
  subst h
  rfl

namespace ParallelSubst

/-! ## Weakening by a telescope -/

theorem weakenN {μ : Mode} {Γ₂ : Ctx} {a : Term} {A : Ty} {d : Bidegree}
    (ha : HasType μ Γ₂ a A d) (hA : Ty.Closed A) :
    ∀ {Ξ : Ctx}, Ctx.Closed Ξ →
      HasType μ (Ctx.zeroify Ξ ++ Γ₂) (shiftN Ξ.length a) A d
  | [], _ => ha
  | e :: Ξ, hΞ => by
      have ih := weakenN ha hA hΞ.tail
      have hw := HasType.weaken0 μ (Ctx.zeroify Ξ ++ Γ₂) e.A e.d
        (shiftN Ξ.length a) (Term.shift 0 (shiftN Ξ.length a)) A d hΞ.head ih rfl
      simpa [Ty.shift_closed hA] using hw

/-! ## The core substitution lemma -/

/--
Graded open substitution, existential form.

`Γb = Ξ ++ x :: Y` is the body context (`x :_r Ax @ dx` the substituted
binder, `Ξ` the telescope of binders opened after it); the payload `a` lives
in `Θ` (skeleton-compatible with `Y`).  The conclusion produces the merged
context `Y ⊕ r•Θ`.
-/
theorem subst_core {μ : Mode} {Γb : Ctx} {t : Term} {B : Ty} {D : Bidegree}
    (ht : HasType μ Γb t B D) :
    ∀ {Ξ Y Θ : Ctx} {r : Nat} {Ax : Ty} {dx : Bidegree} {a : Term},
      Γb = Ξ ++ ⟨r, Ax, dx⟩ :: Y →
      Ctx.Closed Ξ →
      Ctx.shape Y = Ctx.shape Θ →
      (1 ≤ r → HasType μ Θ a Ax dx) →
      (dx.pos = 0 →
        HasType Mode.erased (Ctx.zeroCtx Θ) a Ax dx) →
      ∃ Γres, CtxAddU r Y Θ Γres ∧
        HasType μ (Ξ ++ Γres) (Term.subst Ξ.length (shiftN Ξ.length a) t)
          (outTy Ξ.length (shiftN Ξ.length a) t B) D := by
  induction ht with
  | const μ' ℓ dc =>
      intro Ξ Y Θ r Ax dx a hΓ _ _ _ _
      exact absurd hΓ (by simp)
  | var μ' Γ i A d hA hv =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      subst hΓ
      rcases Ctx.VarAt.append_inv hv with
        ⟨hi, hr1, hA', hd', hZΞ, hZY⟩ | ⟨hi, hr0, hv'⟩ | ⟨hi, hr0, hv'⟩
      · have hr1' : r = 1 := hr1
        have hA'' : Ax = A := hA'
        have hd'' : dx = d := hd'
        subst hr1'; subst hA''; subst hd''; subst hi
        obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 1) hsh
        have hΓres : Γres = Θ := hRes.zero_left_one hZY
        refine ⟨Γres, hRes, ?_⟩
        rw [hΓres]
        simp only [Term.subst, ↓reduceIte]
        have := weakenN (hva (Nat.le_refl 1)) hA hΞ
        rw [Ctx.zeroify_eq_of_isZero hZΞ] at this
        simpa [outTy_of_closed hA] using this
      · have hr0' : r = 0 := hr0
        subst hr0'
        obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
        have hΓres : Γres = Y := hRes.zero_scalar
        refine ⟨Γres, hRes, ?_⟩
        rw [hΓres]
        have h1 : i ≠ Ξ.length := by omega
        have h2 : ¬ Ξ.length < i := by omega
        simp only [Term.subst, h1, h2, ↓reduceIte]
        simpa [outTy_of_closed hA] using HasType.var μ' (Ξ ++ Y) i A d hA hv'
      · have hr0' : r = 0 := hr0
        subst hr0'
        obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
        have hΓres : Γres = Y := hRes.zero_scalar
        refine ⟨Γres, hRes, ?_⟩
        rw [hΓres]
        have h1 : i ≠ Ξ.length := by omega
        have h2 : Ξ.length < i := by omega
        simp only [Term.subst, h1, h2, ↓reduceIte]
        simpa [outTy_of_closed hA] using HasType.var μ' (Ξ ++ Y) (i - 1) A d hA hv'
  | varZero Γ i A d hA hzΓ hlk hd0 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      subst hΓ
      have hzz := Ctx.isZero_append.mp hzΓ
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
      have hΓres : Γres = Y := hRes.zero_scalar
      refine ⟨Γres, hRes, ?_⟩
      rw [hΓres]
      rcases Ctx.Lookup.append_inv hlk with ⟨hi, hA', hd'⟩ | ⟨hi, hl⟩ | ⟨hi, hl⟩
      · have hA'' : Ax = A := hA'
        have hd'' : dx = d := hd'
        subst hA''; subst hd''; subst hi
        simp only [Term.subst, ↓reduceIte]
        have hw := weakenN (hz0 hd0) hA hΞ
        have e2 : Ctx.zeroCtx Θ = Y := zeroify_eq_of_shape_zero hzz.2.2 hsh
        rw [Ctx.zeroify_eq_of_isZero hzz.1, e2] at hw
        rw [Bidegree.eq_of_pos_zero hd0]
        simpa [outTy_of_closed hA] using hw
      · have h1 : i ≠ Ξ.length := by omega
        have h2 : ¬ Ξ.length < i := by omega
        simp only [Term.subst, h1, h2, ↓reduceIte]
        simpa [outTy_of_closed hA] using
          HasType.varZero (Ξ ++ Y) i A d hA
            (Ctx.isZero_append.mpr ⟨hzz.1, hzz.2.2⟩) hl hd0
      · have h1 : i ≠ Ξ.length := by omega
        have h2 : Ξ.length < i := by omega
        simp only [Term.subst, h1, h2, ↓reduceIte]
        simpa [outTy_of_closed hA] using
          HasType.varZero (Ξ ++ Y) (i - 1) A d hA
            (Ctx.isZero_append.mpr ⟨hzz.1, hzz.2.2⟩) hl hd0
  | weaken0 μ' Γ B dB t t' A d hB ht heq ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      subst heq
      cases Ξ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, CtxEntry.mk.injEq] at hΓ
          obtain ⟨⟨hr, _, _⟩, hΓ'⟩ := hΓ
          subst hr
          subst hΓ'
          obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
          have hΓres : Γres = Γ := hRes.zero_scalar
          refine ⟨Γres, hRes, ?_⟩
          rw [hΓres]
          simp only [List.nil_append, List.length_nil, shiftN_zero]
          have e : Term.subst 0 a (Term.shift 0 t) = t := Term.subst0_shift0 a t
          rw [e]
          simpa [outTy, Ty.subst_shift_cancel] using ht
      | cons e Ξ' =>
          simp only [List.cons_append, List.cons.injEq] at hΓ
          obtain ⟨he, hΓ'⟩ := hΓ
          subst he
          obtain ⟨Γres, hRes, hT⟩ := ih hΓ' hΞ.tail hsh hva hz0
          refine ⟨Γres, hRes, ?_⟩
          have hw := HasType.weaken0 μ' (Ξ' ++ Γres) B dB
            (Term.subst Ξ'.length (shiftN Ξ'.length a) t)
            (Term.shift 0 (Term.subst Ξ'.length (shiftN Ξ'.length a) t))
            (Ty.subst Ξ'.length (shiftN Ξ'.length a) A) d hB hT rfl
          have hcomm := Ty.subst_shift_comm A (shiftN Ξ'.length a) 0 Ξ'.length (Nat.zero_le _)
          simp only [List.length_cons, shiftN_succ, outTy] at hw ⊢
          rw [← Term.subst_shift0_comm, ← hcomm] at hw
          exact hw
  | tick μ' Γ t A d Δ ht ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hΞ hsh hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simp only [Term.subst, outTy]
      exact HasType.tick μ' (Ξ ++ Γres)
        (Term.subst Ξ.length (shiftN Ξ.length a) t)
        (Ty.subst Ξ.length (shiftN Ξ.length a) A) d Δ hT
  | lam μ' Γ r' A' B' t d₁ d₂ hA ht ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hΓ' : (⟨r', A', d₁⟩ :: Γ : Ctx) =
          (⟨r', A', d₁⟩ :: Ξ) ++ ⟨r, Ax, dx⟩ :: Y := by rw [hΓ]; rfl
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ' (Ctx.Closed.cons hA hΞ) hsh hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simp only [Term.subst, outTy, Ty.subst, Ty.Closed.subst hA, Term.shiftN]
      exact HasType.lam μ' (Ξ ++ Γres) r' A'
        (Ty.subst (Ξ.length + 1) (Term.shift 0 (shiftN Ξ.length a)) B')
        (Term.subst (Ξ.length + 1) (Term.shift 0 (shiftN Ξ.length a)) t)
        d₁ d₂ hA hT
  | app μ' Γ₁' Γ₂' Γ r' A' B' f a' d₁ d₂ Δ hf ha' hadd hz' hΔ hBc ihf iha =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU r' Γ₁' Γ₂' Γ := CtxAddMul.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hΞf : Ctx.Closed Xf := hX.closed_left hΞ
      have hΞa : Ctx.Closed Xa := hX.closed_right hΞ
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans (hshY.2.trans hsh)
      have hvf : 1 ≤ rf → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → HasType (piArgMode μ' r') Θ a Ax dx := by
        intro h
        have hr'1 : 1 ≤ r' := by
          by_cases hr'0 : r' = 0
          · exfalso
            have h0 := hz' hr'0
            rw [hAc] at h0
            have hzz := Ctx.isZero_append.mp h0
            have : ra = 0 := hzz.2.1
            omega
          · exact Nat.one_le_iff_ne_zero.mpr hr'0
        rw [piArgMode_of_pos hr'1]
        apply hva
        have h1 : ra ≤ r' * ra := Nat.le_mul_of_pos_left ra (Nat.pos_of_ne_zero (by omega))
        omega
      obtain ⟨Rf, hRf, hTf⟩ := ihf hF hΞf hshf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := iha hAc hΞa hsha hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      have hadd' : CtxAddMul (Xf ++ Rf) (Xa ++ Ra) (Ξ ++ R) r' :=
        CtxAddMul.iff.mpr (CtxAddU.append hX hR2)
      have hz'' : r' = 0 → Ctx.isZero (Xa ++ Ra) := by
        intro h0
        have h00 := hz' h0
        rw [hAc] at h00
        have hzz := Ctx.isZero_append.mp h00
        have hra : ra = 0 := hzz.2.1
        subst hra
        have hRaY : Ra = Ya := hRa.zero_scalar
        rw [hRaY]
        exact Ctx.isZero_append.mpr ⟨hzz.1, hzz.2.2⟩
      simp only [Term.subst, outTy, Ty.subst, Ty.Closed.subst hBc] at hTf hTa ⊢
      exact HasType.app μ' (Xf ++ Rf) (Xa ++ Ra) (Ξ ++ R) r'
        (Ty.subst Ξ.length (shiftN Ξ.length a) A') B'
        (Term.subst Ξ.length (shiftN Ξ.length a) f)
        (Term.subst Ξ.length (shiftN Ξ.length a) a')
        d₁ d₂ Δ hTf hTa hadd' hz'' hΔ hBc
  | pair μ' Γ₁' Γ₂' Γ A' B' a' b' d₁ d₂ ha hb hadd iha ihb =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hΞf : Ctx.Closed Xf := hX.closed_left hΞ
      have hΞa : Ctx.Closed Xa := hX.closed_right hΞ
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans (hshY.2.trans hsh)
      have hvf : 1 ≤ rf → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      obtain ⟨Rf, hRf, hTf⟩ := iha hF hΞf hshf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := ihb hAc hΞa hsha hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      simp only [Term.subst, outTy, Ty.subst] at hTf hTa ⊢
      exact HasType.pair μ' (Xf ++ Rf) (Xa ++ Ra) (Ξ ++ R)
        (Ty.subst Ξ.length (shiftN Ξ.length a) A')
        (Ty.subst Ξ.length (shiftN Ξ.length a) B')
        (Term.subst Ξ.length (shiftN Ξ.length a) a')
        (Term.subst Ξ.length (shiftN Ξ.length a) b')
        d₁ d₂ hTf hTa
        (CtxAdd.iff.mpr (CtxAddU.append hX hR2))
  | letPair μ' Γ₁' Γ₂' Γ A' B' C u v dx' dy dv hA hB hu hv hadd hC ihu ihv =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xu, Xv, ru, rv, Yu, Yv, hUc, hVc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hΞu : Ctx.Closed Xu := hX.closed_left hΞ
      have hΞv : Ctx.Closed Xv := hX.closed_right hΞ
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshu : Ctx.shape Yu = Ctx.shape Θ := hshY.2.trans hsh
      have hshv : Ctx.shape Yv = Ctx.shape Θ := hshY.1.symm.trans (hshY.2.trans hsh)
      have hvu : 1 ≤ ru → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hvv : 1 ≤ rv → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hΓv : (⟨1, B', dy⟩ :: ⟨1, A', dx'⟩ :: Γ₂' : Ctx) =
          (⟨1, B', dy⟩ :: ⟨1, A', dx'⟩ :: Xv) ++ ⟨rv, Ax, dx⟩ :: Yv := by
        rw [hVc]; rfl
      obtain ⟨Ru, hRu, hTu⟩ := ihu hUc hΞu hshu hvu hz0
      obtain ⟨Rv, hRv, hTv⟩ :=
        ihv hΓv (Ctx.Closed.cons hB (Ctx.Closed.cons hA hΞv)) hshv hvv hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRu hRv
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTu
      simp only [List.length_cons] at hTv
      rw [← hlen.1, hlen.2] at hTv
      simp only [Term.subst, outTy, Ty.subst, Ty.Closed.subst hA, Ty.Closed.subst hB,
        Ty.Closed.subst hC] at hTu hTv ⊢
      exact HasType.letPair μ' (Xu ++ Ru) (Xv ++ Rv) (Ξ ++ R) A' B' C
        (Term.subst Ξ.length (shiftN Ξ.length a) u)
        (Term.subst (Ξ.length + 2) (shiftN (Ξ.length + 2) a) v)
        dx' dy dv hA hB hTu hTv
        (CtxAdd.iff.mpr (CtxAddU.append hX hR2)) hC
  | iLam μ' Γ Δ A' t0 t1 d hΔ hA hc0 hc1 ht0 ht1 hw ih0 ih1 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      obtain ⟨Γres, hRes, hT0⟩ := ih0 hΓ hΞ hsh hva hz0
      obtain ⟨Γres', hRes', hT1⟩ := ih1 hΓ hΞ hsh hva hz0
      have hEq := hRes.unique hRes'
      subst hEq
      have hT0' : HasType μ' (Ξ ++ Γres)
          (Term.subst Ξ.length (shiftN Ξ.length a) t0) A' d := by
        simpa [outTy_of_closed hA] using hT0
      have hT1' : HasType μ' (Ξ ++ Γres)
          (Term.subst Ξ.length (shiftN Ξ.length a) t1) A' (Bidegree.shift Δ d) := by
        simpa [outTy_of_closed hA] using hT1
      have hc0' : Term.Closed (Term.subst Ξ.length (shiftN Ξ.length a) t0) := by
        simpa [Term.Closed.subst hc0] using hc0
      have hc1' : Term.Closed (Term.subst Ξ.length (shiftN Ξ.length a) t1) := by
        simpa [Term.Closed.subst hc1] using hc1
      refine ⟨Γres, hRes, ?_⟩
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA] using
        HasType.iLam μ' (Ξ ++ Γres) Δ A'
          (Term.subst Ξ.length (shiftN Ξ.length a) t0)
          (Term.subst Ξ.length (shiftN Ξ.length a) t1)
          d hΔ hA hc0' hc1' hT0' hT1' (RedWitness.subst hw _ _)
  | iApp0 μ' Γ Δ A' t0 t1 e d he ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hΞ hsh hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simp only [Term.subst, outTy, Ty.subst] at hT ⊢
      exact HasType.iApp0 μ' (Ξ ++ Γres) Δ
        (Ty.subst Ξ.length (shiftN Ξ.length a) A')
        (Term.subst Ξ.length (shiftN Ξ.length a) t0)
        (Term.subst Ξ.length (shiftN Ξ.length a) t1)
        (Term.subst Ξ.length (shiftN Ξ.length a) e) d hT
  | iApp1 μ' Γ Δ A' t0 t1 e d hΔ he ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hΞ hsh hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simp only [Term.subst, outTy, Ty.subst] at hT ⊢
      exact HasType.iApp1 μ' (Ξ ++ Γres) Δ
        (Ty.subst Ξ.length (shiftN Ξ.length a) A')
        (Term.subst Ξ.length (shiftN Ξ.length a) t0)
        (Term.subst Ξ.length (shiftN Ξ.length a) t1)
        (Term.subst Ξ.length (shiftN Ξ.length a) e) d hΔ hT
  | cell μ' Γ k A' p q dp dq dneg hk hA hcP hcQ hp hq hz hfloor hpol ihp ihq =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh _ hz0
      have hzSplit : Ctx.isZero (Ξ ++ ⟨r, Ax, dx⟩ :: Y) := by simpa [hΓ] using hz
      have hzz := Ctx.isZero_append.mp hzSplit
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      have hvaE : 1 ≤ (0 : Nat) → HasType Mode.erased Θ a Ax dx :=
        fun h => absurd h (by omega)
      obtain ⟨Γres, hRes, hTp⟩ := ihp hΓ hΞ hsh hvaE hz0
      obtain ⟨Γres', hRes', hTq⟩ := ihq hΓ hΞ hsh hvaE hz0
      have hEq := hRes.unique hRes'
      subst hEq
      have hΓres : Γres = Y := hRes.zero_scalar
      refine ⟨Γres, hRes, ?_⟩
      rw [hΓres] at hTp hTq ⊢
      have hTp' : HasType Mode.erased (Ξ ++ Y)
          (Term.subst Ξ.length (shiftN Ξ.length a) p) A' ⟨0, dp⟩ := by
        simpa [outTy_of_closed hA] using hTp
      have hTq' : HasType Mode.erased (Ξ ++ Y)
          (Term.subst Ξ.length (shiftN Ξ.length a) q) A' ⟨0, dq⟩ := by
        simpa [outTy_of_closed hA] using hTq
      have hcP' : Term.Closed (Term.subst Ξ.length (shiftN Ξ.length a) p) := by
        simpa [Term.Closed.subst hcP] using hcP
      have hcQ' : Term.Closed (Term.subst Ξ.length (shiftN Ξ.length a) q) := by
        simpa [Term.Closed.subst hcQ] using hcQ
      have hz' : Ctx.isZero (Ξ ++ Y) := Ctx.isZero_append.mpr ⟨hzz.1, hzz.2.2⟩
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hcP,
          Term.Closed.subst hcQ] using
        HasType.cell μ' (Ξ ++ Y) k A'
          (Term.subst Ξ.length (shiftN Ξ.length a) p)
          (Term.subst Ξ.length (shiftN Ξ.length a) q)
          dp dq dneg hk hA hcP' hcQ' hTp' hTq' hz' hfloor hpol
  | refl μ' Γ k A' p dp hk hA hc hp hz ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh _ hz0
      have hzSplit : Ctx.isZero (Ξ ++ ⟨r, Ax, dx⟩ :: Y) := by simpa [hΓ] using hz
      have hzz := Ctx.isZero_append.mp hzSplit
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      have hvaE : 1 ≤ (0 : Nat) → HasType Mode.erased Θ a Ax dx :=
        fun h => absurd h (by omega)
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hΞ hsh hvaE hz0
      have hΓres : Γres = Y := hRes.zero_scalar
      refine ⟨Γres, hRes, ?_⟩
      rw [hΓres] at hT ⊢
      have hT' : HasType Mode.erased (Ξ ++ Y)
          (Term.subst Ξ.length (shiftN Ξ.length a) p) A' ⟨0, dp⟩ := by
        simpa [outTy_of_closed hA] using hT
      have hc' : Term.Closed (Term.subst Ξ.length (shiftN Ξ.length a) p) := by
        simpa [Term.Closed.subst hc] using hc
      have hz' : Ctx.isZero (Ξ ++ Y) := Ctx.isZero_append.mpr ⟨hzz.1, hzz.2.2⟩
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hc] using
        HasType.refl μ' (Ξ ++ Y) k A'
          (Term.subst Ξ.length (shiftN Ξ.length a) p) dp hk hA hc' hT' hz'
  | comp μ' Γ₁' Γ₂' Γ k A' p q w phi1 phi2 bd₁ bd₂ hk hA hpC hqC hwC hphi hpsi hadd
      ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hΞf : Ctx.Closed Xf := hX.closed_left hΞ
      have hΞa : Ctx.Closed Xa := hX.closed_right hΞ
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans (hshY.2.trans hsh)
      have hvf : 1 ≤ rf → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      obtain ⟨Rf, hRf, hTf⟩ := ih1 hF hΞf hshf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := ih2 hAc hΞa hsha hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      have hhom1 : Ty.Closed (.hom k A' p q) := Ty.closed_hom hA hpC hqC
      have hhom2 : Ty.Closed (.hom k A' q w) := Ty.closed_hom hA hqC hwC
      have hTf' : HasType μ' (Xf ++ Rf)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi1) (.hom k A' p q) bd₁ := by
        simpa [outTy_of_closed hhom1] using hTf
      have hTa' : HasType μ' (Xa ++ Ra)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi2) (.hom k A' q w) bd₂ := by
        simpa [outTy_of_closed hhom2] using hTa
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hpC,
          Term.Closed.subst hqC, Term.Closed.subst hwC] using
        HasType.comp μ' (Xf ++ Rf) (Xa ++ Ra) (Ξ ++ R) k A' p q w
          (Term.subst Ξ.length (shiftN Ξ.length a) phi1)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi2)
          bd₁ bd₂ hk hA hpC hqC hwC hTf' hTa'
          (CtxAdd.iff.mpr (CtxAddU.append hX hR2))
  | inv μ' Γ k A' p q phi bd hk hz hA hpC hqC hphi ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh _ hz0
      have hzSplit : Ctx.isZero (Ξ ++ ⟨r, Ax, dx⟩ :: Y) := by simpa [hΓ] using hz
      have hzz := Ctx.isZero_append.mp hzSplit
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      have hvaE : 1 ≤ (0 : Nat) → HasType μ' Θ a Ax dx := fun h => absurd h (by omega)
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hΞ hsh hvaE hz0
      have hΓres : Γres = Y := hRes.zero_scalar
      refine ⟨Γres, hRes, ?_⟩
      rw [hΓres] at hT ⊢
      have hhom : Ty.Closed (.hom k A' p q) := Ty.closed_hom hA hpC hqC
      have hT' : HasType μ' (Ξ ++ Y)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi) (.hom k A' p q) bd := by
        simpa [outTy_of_closed hhom] using hT
      have hz' : Ctx.isZero (Ξ ++ Y) := Ctx.isZero_append.mpr ⟨hzz.1, hzz.2.2⟩
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hpC,
          Term.Closed.subst hqC] using
        HasType.inv μ' (Ξ ++ Y) k A' p q
          (Term.subst Ξ.length (shiftN Ξ.length a) phi) bd hk hz' hA hpC hqC hT'
  | whiskerL μ' Γ₁' Γ₂' Γ k A' p q w f alpha bdF bdA hA hpC hqC hwC hf ha hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hΞf : Ctx.Closed Xf := hX.closed_left hΞ
      have hΞa : Ctx.Closed Xa := hX.closed_right hΞ
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans (hshY.2.trans hsh)
      have hvf : 1 ≤ rf → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      obtain ⟨Rf, hRf, hTf⟩ := ih1 hF hΞf hshf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := ih2 hAc hΞa hsha hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      have hhom1 : Ty.Closed (.hom k A' p q) := Ty.closed_hom hA hpC hqC
      have hhom2 : Ty.Closed (.hom (k + 1) A' q w) := Ty.closed_hom hA hqC hwC
      have hTf' : HasType μ' (Xf ++ Rf)
          (Term.subst Ξ.length (shiftN Ξ.length a) f) (.hom k A' p q) bdF := by
        simpa [outTy_of_closed hhom1] using hTf
      have hTa' : HasType μ' (Xa ++ Ra)
          (Term.subst Ξ.length (shiftN Ξ.length a) alpha) (.hom (k + 1) A' q w) bdA := by
        simpa [outTy_of_closed hhom2] using hTa
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hpC,
          Term.Closed.subst hqC, Term.Closed.subst hwC] using
        HasType.whiskerL μ' (Xf ++ Rf) (Xa ++ Ra) (Ξ ++ R) k A' p q w
          (Term.subst Ξ.length (shiftN Ξ.length a) f)
          (Term.subst Ξ.length (shiftN Ξ.length a) alpha)
          bdF bdA hA hpC hqC hwC hTf' hTa'
          (CtxAdd.iff.mpr (CtxAddU.append hX hR2))
  | whiskerR μ' Γ₁' Γ₂' Γ k A' p q w alpha f bdA bdF hA hpC hqC hwC ha hf hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hΞf : Ctx.Closed Xf := hX.closed_left hΞ
      have hΞa : Ctx.Closed Xa := hX.closed_right hΞ
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans (hshY.2.trans hsh)
      have hvf : 1 ≤ rf → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → HasType μ' Θ a Ax dx := fun h => hva (by omega)
      obtain ⟨Rf, hRf, hTf⟩ := ih1 hF hΞf hshf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := ih2 hAc hΞa hsha hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      have hhom1 : Ty.Closed (.hom (k + 1) A' p q) := Ty.closed_hom hA hpC hqC
      have hhom2 : Ty.Closed (.hom k A' q w) := Ty.closed_hom hA hqC hwC
      have hTf' : HasType μ' (Xf ++ Rf)
          (Term.subst Ξ.length (shiftN Ξ.length a) alpha) (.hom (k + 1) A' p q) bdA := by
        simpa [outTy_of_closed hhom1] using hTf
      have hTa' : HasType μ' (Xa ++ Ra)
          (Term.subst Ξ.length (shiftN Ξ.length a) f) (.hom k A' q w) bdF := by
        simpa [outTy_of_closed hhom2] using hTa
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hpC,
          Term.Closed.subst hqC, Term.Closed.subst hwC] using
        HasType.whiskerR μ' (Xf ++ Rf) (Xa ++ Ra) (Ξ ++ R) k A' p q w
          (Term.subst Ξ.length (shiftN Ξ.length a) alpha)
          (Term.subst Ξ.length (shiftN Ξ.length a) f)
          bdA bdF hA hpC hqC hwC hTf' hTa'
          (CtxAdd.iff.mpr (CtxAddU.append hX hR2))
  | hcomp2 μ' Γ₁' Γ₂' Γ A' B' p1 q1 p2 q2 alpha psi bd₁ bd₂ hA hB hp1 hq1 hp2 hq2
      _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c (hX.closed_left hΞ) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c (hX.closed_right hΞ) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      have hhom1 : Ty.Closed (.hom 2 A' p1 q1) := Ty.closed_hom hA hp1 hq1
      have hhom2 : Ty.Closed (.hom 2 B' p2 q2) := Ty.closed_hom hB hp2 hq2
      have hT1' := by simpa [outTy_of_closed hhom1] using hT1
      have hT2' := by simpa [outTy_of_closed hhom2] using hT2
      have hpair1 : Term.Closed (.pair p1 p2) := Term.closed_pair hp1 hp2
      have hpair2 : Term.Closed (.pair q1 q2) := Term.closed_pair hq1 hq2
      simp only [outTy, Ty.subst, Term.subst, Ty.Closed.subst hA, Ty.Closed.subst hB,
        Term.Closed.subst hp1, Term.Closed.subst hp2, Term.Closed.subst hq1,
        Term.Closed.subst hq2]
      exact HasType.hcomp2 μ' (X1 ++ R1) (X2 ++ R2) (Ξ ++ R) A' B' p1 q1 p2 q2
          (Term.subst Ξ.length (shiftN Ξ.length a) alpha)
          (Term.subst Ξ.length (shiftN Ξ.length a) psi)
          bd₁ bd₂ hA hB hp1 hq1 hp2 hq2 hT1' hT2'
          (CtxAdd.iff.mpr (CtxAddU.append hX hRb))
  | assocCell μ' Γ₁' Γ₂' Γ₃' Γ₁₂ Γ k A' p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3
      hA hp1 hp2 hp3 hp4 _ _ _ h12 h123 ih1 ih2 ih3 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU3 : CtxAddU 1 Γ₁₂ Γ₃' Γ := CtxAdd.iff.mp h123
      rw [hΓ] at hU3
      obtain ⟨X12, X3, r12, r3, Y12, Y3, h12ctx, h3ctx, hr3, hX3, hY3⟩ :=
        CtxAddU.append_inv hU3
      have hU12 : CtxAddU 1 Γ₁' Γ₂' Γ₁₂ := CtxAdd.iff.mp h12
      rw [h12ctx] at hU12
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1ctx, h2ctx, hr12, hX12, hY12⟩ :=
        CtxAddU.append_inv hU12
      have hΞ12 : Ctx.Closed X12 := hX3.closed_left hΞ
      have hsh12 : Ctx.shape Y12 = Ctx.shape Θ := hY3.shape_eq.2.trans hsh
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY12.shape_eq.2.trans hsh12
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY12.shape_eq.1.symm.trans (hY12.shape_eq.2.trans hsh12)
      have hsh3 : Ctx.shape Y3 = Ctx.shape Θ :=
        hY3.shape_eq.1.symm.trans (hY3.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ :=
        ih1 h1ctx (hX12.closed_left hΞ12) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ :=
        ih2 h2ctx (hX12.closed_right hΞ12) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R3, hR3, hT3⟩ :=
        ih3 h3ctx (hX3.closed_right hΞ) hsh3 (fun h => hva (by omega)) hz0
      obtain ⟨R12, hR12a, hR12b⟩ := CtxAddU.recombine hY12 hR1 hR2
      rw [hr12] at hR12a
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY3 hR12a hR3
      rw [hr3] at hRa
      refine ⟨R, hRa, ?_⟩
      have hlen3 := hX3.length_eq
      have hlen12 := hX12.length_eq
      rw [hlen12.2, hlen3.2] at hT1
      rw [← hlen12.1, hlen12.2, hlen3.2] at hT2
      rw [← hlen3.1, hlen3.2] at hT3
      have hhom1 : Ty.Closed (.hom k A' p1 p2) := Ty.closed_hom hA hp1 hp2
      have hhom2 : Ty.Closed (.hom k A' p2 p3) := Ty.closed_hom hA hp2 hp3
      have hhom3 : Ty.Closed (.hom k A' p3 p4) := Ty.closed_hom hA hp3 hp4
      have hT1' := by simpa [outTy_of_closed hhom1] using hT1
      have hT2' := by simpa [outTy_of_closed hhom2] using hT2
      have hT3' := by simpa [outTy_of_closed hhom3] using hT3
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hp1,
          Term.Closed.subst hp4] using
        HasType.assocCell μ' (X1 ++ R1) (X2 ++ R2) (X3 ++ R3) (X12 ++ R12) (Ξ ++ R)
          k A' p1 p2 p3 p4
          (Term.subst Ξ.length (shiftN Ξ.length a) phi1)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi2)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi3)
          bd1 bd2 bd3 hA hp1 hp2 hp3 hp4 hT1' hT2' hT3'
          (CtxAdd.iff.mpr (CtxAddU.append hX12 hR12b))
          (CtxAdd.iff.mpr (CtxAddU.append hX3 hRb))
  | diamond3 μ' Γ₁' Γ₂' Γ A' p q sL sR bd₁ bd₂ hA hp hq _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c (hX.closed_left hΞ) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c (hX.closed_right hΞ) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      have hhom : Ty.Closed (.hom 3 A' p q) := Ty.closed_hom hA hp hq
      have hT1' := by simpa [outTy_of_closed hhom] using hT1
      have hT2' := by simpa [outTy_of_closed hhom] using hT2
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hp,
          Term.Closed.subst hq] using
        HasType.diamond3 μ' (X1 ++ R1) (X2 ++ R2) (Ξ ++ R) A' p q
          (Term.subst Ξ.length (shiftN Ξ.length a) sL)
          (Term.subst Ξ.length (shiftN Ξ.length a) sR)
          bd₁ bd₂ hA hp hq hT1' hT2'
          (CtxAdd.iff.mpr (CtxAddU.append hX hRb))
  | zamolodchikovCell μ' Γ₁' Γ₂' Γ A' p q sL sR bd₁ bd₂ hA hp hq _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c (hX.closed_left hΞ) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c (hX.closed_right hΞ) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      have hhom : Ty.Closed (.hom 3 A' p q) := Ty.closed_hom hA hp hq
      have hT1' := by simpa [outTy_of_closed hhom] using hT1
      have hT2' := by simpa [outTy_of_closed hhom] using hT2
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hp,
          Term.Closed.subst hq] using
        HasType.zamolodchikovCell μ' (X1 ++ R1) (X2 ++ R2) (Ξ ++ R) A' p q
          (Term.subst Ξ.length (shiftN Ξ.length a) sL)
          (Term.subst Ξ.length (shiftN Ξ.length a) sR)
          bd₁ bd₂ hA hp hq hT1' hT2'
          (CtxAdd.iff.mpr (CtxAddU.append hX hRb))
  | graySwap μ' Γ₁' Γ₂' Γ A' B' p1 q1 p2 q2 psi1 psi2 bd₁ bd₂ hA hB hp1 hq1 hp2 hq2
      _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c (hX.closed_left hΞ) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c (hX.closed_right hΞ) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      have hhom1 : Ty.Closed (.hom 2 A' p1 q1) := Ty.closed_hom hA hp1 hq1
      have hhom2 : Ty.Closed (.hom 2 B' p2 q2) := Ty.closed_hom hB hp2 hq2
      have hT1' := by simpa [outTy_of_closed hhom1] using hT1
      have hT2' := by simpa [outTy_of_closed hhom2] using hT2
      have hpair1 : Term.Closed (.pair p1 p2) := Term.closed_pair hp1 hp2
      have hpair2 : Term.Closed (.pair q1 q2) := Term.closed_pair hq1 hq2
      simp only [outTy, Ty.subst, Term.subst, Ty.Closed.subst hA, Ty.Closed.subst hB,
        Term.Closed.subst hp1, Term.Closed.subst hp2, Term.Closed.subst hq1,
        Term.Closed.subst hq2]
      exact HasType.graySwap μ' (X1 ++ R1) (X2 ++ R2) (Ξ ++ R) A' B' p1 q1 p2 q2
          (Term.subst Ξ.length (shiftN Ξ.length a) psi1)
          (Term.subst Ξ.length (shiftN Ξ.length a) psi2)
          bd₁ bd₂ hA hB hp1 hq1 hp2 hq2 hT1' hT2'
          (CtxAdd.iff.mpr (CtxAddU.append hX hRb))
  | interchangeCell μ' Γ₁' Γ₂' Γ₃' Γ₄' Γ₁₂ Γ₁₂₃ Γ A' B' p1 q1 w1 p2 q2 w2
      a1 a2 b1 b2 bda1 bda2 bdb1 bdb2 hA hB hp1 hq1 hw1 hp2 hq2 hw2
      _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU4 : CtxAddU 1 Γ₁₂₃ Γ₄' Γ := CtxAdd.iff.mp h4
      rw [hΓ] at hU4
      obtain ⟨X123, X4, r123, r4, Y123, Y4, h123ctx, h4ctx, hr4, hX4, hY4⟩ :=
        CtxAddU.append_inv hU4
      have hU3 : CtxAddU 1 Γ₁₂ Γ₃' Γ₁₂₃ := CtxAdd.iff.mp h123
      rw [h123ctx] at hU3
      obtain ⟨X12, X3, r12, r3, Y12, Y3, h12ctx, h3ctx, hr3, hX3, hY3⟩ :=
        CtxAddU.append_inv hU3
      have hU2 : CtxAddU 1 Γ₁' Γ₂' Γ₁₂ := CtxAdd.iff.mp h12
      rw [h12ctx] at hU2
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1ctx, h2ctx, hr2, hX2, hY2⟩ :=
        CtxAddU.append_inv hU2
      have hΞ123 : Ctx.Closed X123 := hX4.closed_left hΞ
      have hΞ12 : Ctx.Closed X12 := hX3.closed_left hΞ123
      have hsh123 : Ctx.shape Y123 = Ctx.shape Θ := hY4.shape_eq.2.trans hsh
      have hsh12 : Ctx.shape Y12 = Ctx.shape Θ := hY3.shape_eq.2.trans hsh123
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY2.shape_eq.2.trans hsh12
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY2.shape_eq.1.symm.trans (hY2.shape_eq.2.trans hsh12)
      have hsh3 : Ctx.shape Y3 = Ctx.shape Θ :=
        hY3.shape_eq.1.symm.trans (hY3.shape_eq.2.trans hsh123)
      have hsh4 : Ctx.shape Y4 = Ctx.shape Θ :=
        hY4.shape_eq.1.symm.trans (hY4.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ :=
        ih1 h1ctx (hX2.closed_left hΞ12) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ :=
        ih2 h2ctx (hX2.closed_right hΞ12) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R3, hR3, hT3⟩ :=
        ih3 h3ctx (hX3.closed_right hΞ123) hsh3 (fun h => hva (by omega)) hz0
      obtain ⟨R4, hR4, hT4⟩ :=
        ih4 h4ctx (hX4.closed_right hΞ) hsh4 (fun h => hva (by omega)) hz0
      obtain ⟨R12, hR12a, hR12b⟩ := CtxAddU.recombine hY2 hR1 hR2
      rw [hr2] at hR12a
      obtain ⟨R123, hR123a, hR123b⟩ := CtxAddU.recombine hY3 hR12a hR3
      rw [hr3] at hR123a
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY4 hR123a hR4
      rw [hr4] at hRa
      refine ⟨R, hRa, ?_⟩
      have hlen4 := hX4.length_eq
      have hlen3 := hX3.length_eq
      have hlen2 := hX2.length_eq
      rw [hlen2.2, hlen3.2, hlen4.2] at hT1
      rw [← hlen2.1, hlen2.2, hlen3.2, hlen4.2] at hT2
      rw [← hlen3.1, hlen3.2, hlen4.2] at hT3
      rw [← hlen4.1, hlen4.2] at hT4
      have hhom1 : Ty.Closed (.hom 2 A' p1 q1) := Ty.closed_hom hA hp1 hq1
      have hhom2 : Ty.Closed (.hom 2 A' q1 w1) := Ty.closed_hom hA hq1 hw1
      have hhom3 : Ty.Closed (.hom 2 B' p2 q2) := Ty.closed_hom hB hp2 hq2
      have hhom4 : Ty.Closed (.hom 2 B' q2 w2) := Ty.closed_hom hB hq2 hw2
      have hT1' := by simpa [outTy_of_closed hhom1] using hT1
      have hT2' := by simpa [outTy_of_closed hhom2] using hT2
      have hT3' := by simpa [outTy_of_closed hhom3] using hT3
      have hT4' := by simpa [outTy_of_closed hhom4] using hT4
      have hpw : Term.Closed (.pair p1 p2) := Term.closed_pair hp1 hp2
      have hww : Term.Closed (.pair w1 w2) := Term.closed_pair hw1 hw2
      simp only [outTy, Ty.subst, Term.subst, Ty.Closed.subst hA, Ty.Closed.subst hB,
        Term.Closed.subst hp1, Term.Closed.subst hp2, Term.Closed.subst hw1,
        Term.Closed.subst hw2]
      exact HasType.interchangeCell μ' (X1 ++ R1) (X2 ++ R2) (X3 ++ R3) (X4 ++ R4)
          (X12 ++ R12) (X123 ++ R123) (Ξ ++ R) A' B' p1 q1 w1 p2 q2 w2
          (Term.subst Ξ.length (shiftN Ξ.length a) a1)
          (Term.subst Ξ.length (shiftN Ξ.length a) a2)
          (Term.subst Ξ.length (shiftN Ξ.length a) b1)
          (Term.subst Ξ.length (shiftN Ξ.length a) b2)
          bda1 bda2 bdb1 bdb2 hA hB hp1 hq1 hw1 hp2 hq2 hw2 hT1' hT2' hT3' hT4'
          (CtxAdd.iff.mpr (CtxAddU.append hX2 hR12b))
          (CtxAdd.iff.mpr (CtxAddU.append hX3 hR123b))
          (CtxAdd.iff.mpr (CtxAddU.append hX4 hRb))
  | pentagonCell μ' Γ₁' Γ₂' Γ₃' Γ₄' Γ₁₂ Γ₁₂₃ Γ k A' p1 p2 p3 p4 p5
      phi1 phi2 phi3 phi4 bd1 bd2 bd3 bd4 hA hp1 hp2 hp3 hp4 hp5
      _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU4 : CtxAddU 1 Γ₁₂₃ Γ₄' Γ := CtxAdd.iff.mp h4
      rw [hΓ] at hU4
      obtain ⟨X123, X4, r123, r4, Y123, Y4, h123ctx, h4ctx, hr4, hX4, hY4⟩ :=
        CtxAddU.append_inv hU4
      have hU3 : CtxAddU 1 Γ₁₂ Γ₃' Γ₁₂₃ := CtxAdd.iff.mp h123
      rw [h123ctx] at hU3
      obtain ⟨X12, X3, r12, r3, Y12, Y3, h12ctx, h3ctx, hr3, hX3, hY3⟩ :=
        CtxAddU.append_inv hU3
      have hU2 : CtxAddU 1 Γ₁' Γ₂' Γ₁₂ := CtxAdd.iff.mp h12
      rw [h12ctx] at hU2
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1ctx, h2ctx, hr2, hX2, hY2⟩ :=
        CtxAddU.append_inv hU2
      have hΞ123 : Ctx.Closed X123 := hX4.closed_left hΞ
      have hΞ12 : Ctx.Closed X12 := hX3.closed_left hΞ123
      have hsh123 : Ctx.shape Y123 = Ctx.shape Θ := hY4.shape_eq.2.trans hsh
      have hsh12 : Ctx.shape Y12 = Ctx.shape Θ := hY3.shape_eq.2.trans hsh123
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY2.shape_eq.2.trans hsh12
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY2.shape_eq.1.symm.trans (hY2.shape_eq.2.trans hsh12)
      have hsh3 : Ctx.shape Y3 = Ctx.shape Θ :=
        hY3.shape_eq.1.symm.trans (hY3.shape_eq.2.trans hsh123)
      have hsh4 : Ctx.shape Y4 = Ctx.shape Θ :=
        hY4.shape_eq.1.symm.trans (hY4.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ :=
        ih1 h1ctx (hX2.closed_left hΞ12) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ :=
        ih2 h2ctx (hX2.closed_right hΞ12) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R3, hR3, hT3⟩ :=
        ih3 h3ctx (hX3.closed_right hΞ123) hsh3 (fun h => hva (by omega)) hz0
      obtain ⟨R4, hR4, hT4⟩ :=
        ih4 h4ctx (hX4.closed_right hΞ) hsh4 (fun h => hva (by omega)) hz0
      obtain ⟨R12, hR12a, hR12b⟩ := CtxAddU.recombine hY2 hR1 hR2
      rw [hr2] at hR12a
      obtain ⟨R123, hR123a, hR123b⟩ := CtxAddU.recombine hY3 hR12a hR3
      rw [hr3] at hR123a
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY4 hR123a hR4
      rw [hr4] at hRa
      refine ⟨R, hRa, ?_⟩
      have hlen4 := hX4.length_eq
      have hlen3 := hX3.length_eq
      have hlen2 := hX2.length_eq
      rw [hlen2.2, hlen3.2, hlen4.2] at hT1
      rw [← hlen2.1, hlen2.2, hlen3.2, hlen4.2] at hT2
      rw [← hlen3.1, hlen3.2, hlen4.2] at hT3
      rw [← hlen4.1, hlen4.2] at hT4
      have hhom1 : Ty.Closed (.hom k A' p1 p2) := Ty.closed_hom hA hp1 hp2
      have hhom2 : Ty.Closed (.hom k A' p2 p3) := Ty.closed_hom hA hp2 hp3
      have hhom3 : Ty.Closed (.hom k A' p3 p4) := Ty.closed_hom hA hp3 hp4
      have hhom4 : Ty.Closed (.hom k A' p4 p5) := Ty.closed_hom hA hp4 hp5
      have hT1' := by simpa [outTy_of_closed hhom1] using hT1
      have hT2' := by simpa [outTy_of_closed hhom2] using hT2
      have hT3' := by simpa [outTy_of_closed hhom3] using hT3
      have hT4' := by simpa [outTy_of_closed hhom4] using hT4
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hA, Term.Closed.subst hp1,
          Term.Closed.subst hp5] using
        HasType.pentagonCell μ' (X1 ++ R1) (X2 ++ R2) (X3 ++ R3) (X4 ++ R4)
          (X12 ++ R12) (X123 ++ R123) (Ξ ++ R) k A' p1 p2 p3 p4 p5
          (Term.subst Ξ.length (shiftN Ξ.length a) phi1)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi2)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi3)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi4)
          bd1 bd2 bd3 bd4 hA hp1 hp2 hp3 hp4 hp5 hT1' hT2' hT3' hT4'
          (CtxAdd.iff.mpr (CtxAddU.append hX2 hR12b))
          (CtxAdd.iff.mpr (CtxAddU.append hX3 hR123b))
          (CtxAdd.iff.mpr (CtxAddU.append hX4 hRb))
  | transport μ' Γz Γ₁' Γ₂' Γ A' B' p q dp dq phi u bdφ bdu hA hB hpC hqC hz hpol
      hp hq _ _ hadd _ _ ihφ ihu =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ := ihφ h1c (hX.closed_left hΞ) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ihu h2c (hX.closed_right hΞ) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      have hhom : Ty.Closed (.hom 1 A' p q) := Ty.closed_hom hA hpC hqC
      have hT1' := by simpa [outTy_of_closed hhom] using hT1
      have hT2' := by simpa [outTy_of_closed hB] using hT2
      simpa [outTy, Term.subst, Ty.Closed.subst hB] using
        HasType.transport μ' Γz (X1 ++ R1) (X2 ++ R2) (Ξ ++ R) A' B' p q dp dq
          (Term.subst Ξ.length (shiftN Ξ.length a) phi)
          (Term.subst Ξ.length (shiftN Ξ.length a) u)
          bdφ bdu hA hB hpC hqC hz hpol hp hq hT1' hT2'
          (CtxAdd.iff.mpr (CtxAddU.append hX hRb))
  | dirJ μ' Γ₁' Γ₂' Γ k A' P p q dmot phi bdd bdφ hA hP hpC hqC _ _ hadd ihd ihφ =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' Γ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      obtain ⟨R1, hR1, hT1⟩ := ihd h1c (hX.closed_left hΞ) hsh1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ihφ h2c (hX.closed_right hΞ) hsh2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      have hhom : Ty.Closed (.hom k A' p q) := Ty.closed_hom hA hpC hqC
      have hT1' := by simpa [outTy_of_closed hP] using hT1
      have hT2' := by simpa [outTy_of_closed hhom] using hT2
      simpa [outTy, Term.subst, Ty.subst, Ty.Closed.subst hP] using
        HasType.dirJ μ' (X1 ++ R1) (X2 ++ R2) (Ξ ++ R) k A' P p q
          (Term.subst Ξ.length (shiftN Ξ.length a) dmot)
          (Term.subst Ξ.length (shiftN Ξ.length a) phi)
          bdd bdφ hA hP hpC hqC hT1' hT2'
          (CtxAdd.iff.mpr (CtxAddU.append hX hRb))
  | conv μ' Γ t A B' d hB ht hconv ih =>
      intro Ξ Y Θ r Ax dx a hΓ hΞ hsh hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hΞ hsh hva hz0
      have hmap := TyConv.map_subst hconv Ξ.length (shiftN Ξ.length a)
      exact ⟨Γres, hRes, by
        simpa [outTy, Ty.Closed.subst hB] using
          HasType.conv μ' (Ξ ++ Γres)
            (Term.subst Ξ.length (shiftN Ξ.length a) t)
            (Ty.subst Ξ.length (shiftN Ξ.length a) A) B' d hB hT
            (by simpa [Ty.Closed.subst hB] using hmap)⟩

/-! ## Public substitution theorems (no `SubstBody` / `OpenSpine`) -/

/--
**Graded open substitution (telescope form).**
`Ξ, x :_r A @ d₁, Y ⊢ t : B @ D`, `Θ ⊢ a : A @ d₁`, `Y ⊕ r•Θ = Γ`
⟹ `Ξ, Γ ⊢ t[a/x] : B @ D`.  Holds for *all* terms `t`.

`ha0` supplies the erased typing of the payload in the zeroed argument
context; it is only consulted for `Var-Zero` occurrences (erased mode,
crystal `d₁⁺ = 0`).
-/
theorem subst_typing_open_at {μ : Mode} {Ξ Y Θ Γ : Ctx} {r : Nat} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (hΞ : Ctx.Closed Ξ)
    (ht : HasType μ (Ξ ++ ⟨r, A, d₁⟩ :: Y) t B D)
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ (Ξ ++ Γ) (Term.subst Ξ.length (shiftN Ξ.length a) t)
      (outTy Ξ.length (shiftN Ξ.length a) t B) D := by
  have hU := CtxAddMul.iff.mp hadd
  obtain ⟨Γres, hRes, hT⟩ := subst_core ht rfl hΞ hU.shape_eq.1 (fun _ => ha) ha0
  rw [hU.unique hRes]
  exact hT

/--
Variant where the runtime payload is only required when the binder is
actually used (`1 ≤ r`); for `r = 0` the argument may be absent from the
runtime judgment (only an erased copy for `Var-Zero` is needed).
-/
theorem subst_typing_open_at_cond {μ : Mode} {Ξ Y Θ Γ : Ctx} {r : Nat} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (hΞ : Ctx.Closed Ξ)
    (ht : HasType μ (Ξ ++ ⟨r, A, d₁⟩ :: Y) t B D)
    (ha : 1 ≤ r → HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ (Ξ ++ Γ) (Term.subst Ξ.length (shiftN Ξ.length a) t)
      (outTy Ξ.length (shiftN Ξ.length a) t B) D := by
  have hU := CtxAddMul.iff.mp hadd
  obtain ⟨Γres, hRes, hT⟩ := subst_core ht rfl hΞ hU.shape_eq.1 ha ha0
  rw [hU.unique hRes]
  exact hT

/-- One-binder substitution: `x :_r A @ d₁, Y ⊢ t : B @ D` ⟹ `Γ ⊢ t[a] : B @ D`. -/
theorem subst_typing {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (ht : HasType μ (⟨r, A, d₁⟩ :: Y) t B D)
    (ha : HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ Γ (Term.subst0 a t) (outTy 0 a t B) D :=
  subst_typing_open_at (Ξ := []) Ctx.Closed.nil ht ha ha0 hadd

/-- One-binder substitution with the conditional payload hypothesis. -/
theorem subst_typing_cond {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (ht : HasType μ (⟨r, A, d₁⟩ :: Y) t B D)
    (ha : 1 ≤ r → HasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    HasType μ Γ (Term.subst0 a t) (outTy 0 a t B) D :=
  subst_typing_open_at_cond (Ξ := []) Ctx.Closed.nil ht ha ha0 hadd

/-- Closed argument, closed remaining context (`Y = Θ = Γ = []`). -/
theorem subst_typing_closed {μ : Mode} {r : Nat} {A B : Ty} {t a : Term}
    {d₁ D : Bidegree}
    (ht : HasType μ [⟨r, A, d₁⟩] t B D)
    (ha : HasType μ [] a A d₁) :
    HasType μ [] (Term.subst0 a t) (outTy 0 a t B) D :=
  subst_typing ht ha
    (fun hp => by
      cases μ with
      | erased => exact ha
      | runtime => exact ha.toErased)
    (CtxAddMul.nil r)

/-- Erased binder (`r = 0`): the payload needs only an erased copy. -/
theorem subst_typing_zero {μ : Mode} {Y Θ Γ : Ctx} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (ht : HasType μ (⟨0, A, d₁⟩ :: Y) t B D)
    (ha0 : d₁.pos = 0 →
      HasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ 0) :
    HasType μ Γ (Term.subst0 a t) (outTy 0 a t B) D :=
  subst_typing_cond ht (fun h => absurd h (by omega)) ha0 hadd

end ParallelSubst
end QCDTT
