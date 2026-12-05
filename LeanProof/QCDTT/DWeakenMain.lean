/-
  Mid-context zero-weakening for `DHasType` (`weakenAt`) and lam-body inversion.

  `weakenAt`: inserting a zero-multiplicity entry at an arbitrary depth `k` preserves
  typing (all 27 constructors). `lam_inversion` then follows from `weakenAt` for the
  `weaken0` case.
-/
import LeanProof.QCDTT.DWeakenAt

namespace QCDTT
namespace WeakenAt

open QCDTT

/-! ## Helper lemmas -/

theorem ctxEntry_eq_zero {e : CtxEntry} (h : e.r = 0) : e = ⟨0, e.A, e.d⟩ := by
  obtain ⟨r, A, d⟩ := e
  have hr : r = 0 := h
  subst hr
  rfl

theorem CtxAdd.length_eq' {Γ₁ Γ₂ Γ : Ctx} (h : CtxAdd Γ₁ Γ₂ Γ) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem smul_length (r : Nat) : ∀ Γ : Ctx, (Ctx.smul r Γ).length = Γ.length
  | [] => rfl
  | e :: Γ => by
      simp [Ctx.smul_cons, smul_length r Γ]

theorem scoped_len {Γ' Γ : Ctx} {A : Ty} {k : Nat} (hl : Γ'.length = Γ.length)
    (hk : k ≤ Γ.length) (hB : Ty.Scoped (Γ.length - k) A) :
    k ≤ Γ'.length ∧ Ty.Scoped (Γ'.length - k) A := by
  rw [hl]
  exact ⟨hk, hB⟩

theorem scoped_ins (k : Nat) (e : CtxEntry) {Γ : Ctx} {A : Ty} (hk : k ≤ Γ.length)
    (hA : Ty.Scoped Γ.length A) : Ty.Scoped (insAt k e Γ).length (Ty.shift k A) := by
  rw [insAt_length k e Γ hk]
  exact Ty.shift_scoped A Γ.length k hA

theorem insAt_ctxAdd (k : Nat) (e : CtxEntry) (he : e.r = 0) :
    ∀ (Γ₁ Γ₂ Γ : Ctx), CtxAdd Γ₁ Γ₂ Γ →
      CtxAdd (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) := by
  obtain ⟨er, eA, ed⟩ := e
  have hr : er = 0 := he
  subst hr
  induction k with
  | zero =>
      intro Γ₁ Γ₂ Γ h
      simp only [insAt_zero]
      exact CtxAdd.cons h
  | succ k ih =>
      intro Γ₁ Γ₂ Γ h
      cases h with
      | nil => exact CtxAdd.nil
      | @cons p q A₁ d₁ Γ₁' Γ₂' Γ' h' =>
          simp only [insAt_succ_cons]
          exact CtxAdd.cons (ih _ _ _ h')

theorem smul_insAt (r : Nat) (k : Nat) (e : CtxEntry) (he : e.r = 0) :
    ∀ Γ : Ctx, Ctx.smul r (insAt k e Γ) = insAt k e (Ctx.smul r Γ) := by
  obtain ⟨er, eA, ed⟩ := e
  have hr : er = 0 := he
  subst hr
  induction k with
  | zero =>
      intro Γ
      cases Γ with
      | nil => rfl
      | cons x Γ' =>
          simp only [insAt_zero, Ctx.smul_cons, Nat.mul_zero]
  | succ k ih =>
      intro Γ
      cases Γ with
      | nil => rfl
      | cons x Γ' =>
          simp only [insAt_succ_cons, Ctx.smul_cons, ih]

theorem zeroCtx_insAt (k : Nat) (e : CtxEntry) (he : e.r = 0) (Γ : Ctx) :
    Ctx.zeroCtx (insAt k e Γ) = insAt k e (Ctx.zeroCtx Γ) := by
  have h1 := smul_insAt 0 k e he Γ
  rw [Ctx.smul_zero, Ctx.smul_zero] at h1
  exact h1

theorem zeroCtx_length (Γ : Ctx) : (Ctx.zeroCtx Γ).length = Γ.length := by
  simp [Ctx.zeroCtx, Ctx.zeroify]

theorem shift_subst0_comm (k : Nat) (a : Term) (B : Ty) :
    Ty.shift k (Ty.subst0 a B) = Ty.subst0 (Term.shift k a) (Ty.shift (k + 1) B) :=
  Ty.shift_subst_comm_high B a 0 k (Nat.zero_le k)

theorem shift_subst2_comm (k : Nat) (q φ : Term) (P : Ty) :
    Ty.shift k (Ty.subst2 q φ P) =
      Ty.subst2 (Term.shift k q) (Term.shift k φ) (Ty.shift (k + 2) P) := by
  rw [Ty.subst2_eq, Ty.subst2_eq, Ty.shift_subst_comm_high _ _ 0 k (Nat.zero_le k),
    Ty.shift_subst_comm_high _ _ 0 (k + 1) (Nat.zero_le _),
    Term.shift_shift_comm φ 0 k (Nat.zero_le k)]

/-! ## Mid-context weakening -/

/-- Main induction for depth `k ≥ 1`. Depth `0` is the `weaken0` constructor. -/
theorem weakenAt_pos {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) :
    ∀ (k : Nat) (e : CtxEntry), 1 ≤ k → k ≤ Γ.length → e.r = 0 →
      Ty.Scoped (Γ.length - k) e.A →
      DHasType μ (insAt k e Γ) (Term.shift k t) (Ty.shift k T) d := by
  induction h with
  | const μ ℓ dc =>
      intro k e hk1 hk _ _
      simp at hk
      omega
  | var μ Γ i A₀ d hWF hV =>
      intro k e hk1 hk he hB
      by_cases hki : k ≤ i
      · have e1 : Term.shift k (.var i) = .var (i + 1) := by simp [Term.shift, hki]
        have e2 : Ty.shift k (Ty.shiftN (i + 1) A₀) = Ty.shiftN (i + 1 + 1) A₀ :=
          Ty.shift_shiftN_of_le (i + 1) k A₀ (by omega)
        rw [e1, e2]
        exact DHasType.var μ _ (i + 1) A₀ d (insAt_wf k e Γ hk hB hWF)
          (varAt_ins_hi k e Γ i A₀ d he hki hV)
      · have e1 : Term.shift k (.var i) = .var i := by simp [Term.shift, hki]
        have e2 : Ty.shift k (Ty.shiftN (i + 1) A₀) =
            Ty.shiftN (i + 1) (Ty.shift (k - (i + 1)) A₀) :=
          Ty.shift_shiftN_of_ge (i + 1) k A₀ (by omega)
        rw [e1, e2]
        exact DHasType.var μ _ i (Ty.shift (k - (i + 1)) A₀) d (insAt_wf k e Γ hk hB hWF)
          (varAt_ins_lo k e Γ i A₀ d he (by omega) hV)
  | varZero Γ i A₀ d hWF hz hL hpos =>
      intro k e hk1 hk he hB
      by_cases hki : k ≤ i
      · have e1 : Term.shift k (.var i) = .var (i + 1) := by simp [Term.shift, hki]
        have e2 : Ty.shift k (Ty.shiftN (i + 1) A₀) = Ty.shiftN (i + 1 + 1) A₀ :=
          Ty.shift_shiftN_of_le (i + 1) k A₀ (by omega)
        rw [e1, e2]
        exact DHasType.varZero (insAt k e Γ) (i + 1) A₀ d (insAt_wf k e Γ hk hB hWF)
          (insAt_isZero k e Γ he hz) (lookup_ins_hi k e Γ i A₀ d hki hL) hpos
      · have e1 : Term.shift k (.var i) = .var i := by simp [Term.shift, hki]
        have e2 : Ty.shift k (Ty.shiftN (i + 1) A₀) =
            Ty.shiftN (i + 1) (Ty.shift (k - (i + 1)) A₀) :=
          Ty.shift_shiftN_of_ge (i + 1) k A₀ (by omega)
        rw [e1, e2]
        exact DHasType.varZero (insAt k e Γ) i (Ty.shift (k - (i + 1)) A₀) d
          (insAt_wf k e Γ hk hB hWF) (insAt_isZero k e Γ he hz)
          (lookup_ins_lo k e Γ i A₀ d (by omega) hL) hpos
  | weaken0 μ Γ B dB t t' A d hB hsub heq ih =>
      subst heq
      intro k e hk1 hk he hE
      obtain ⟨er, eA, ed⟩ := e
      have hr : er = 0 := he
      subst hr
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hE' : Ty.Scoped Γ.length eA := by simpa using hE
        have inner := DHasType.weaken0 μ Γ eA ed t (Term.shift 0 t) A d hE' hsub rfl
        have hBs : Ty.Scoped (⟨0, eA, ed⟩ :: Γ).length (Ty.shift 0 B) :=
          Ty.shift_scoped B Γ.length 0 hB
        have outer := DHasType.weaken0 μ (⟨0, eA, ed⟩ :: Γ) (Ty.shift 0 B) dB (Term.shift 0 t)
          (Term.shift 0 (Term.shift 0 t)) (Ty.shift 0 A) d hBs inner rfl
        show DHasType μ (insAt 1 ⟨0, eA, ed⟩ (⟨0, B, dB⟩ :: Γ)) (Term.shift 1 (Term.shift 0 t))
          (Ty.shift 1 (Ty.shift 0 A)) d
        have t1 : Term.shift 1 (Term.shift 0 t) = Term.shift 0 (Term.shift 0 t) :=
          Term.shift_shift_comm t 0 0 (Nat.le_refl 0)
        have A1 : Ty.shift 1 (Ty.shift 0 A) = Ty.shift 0 (Ty.shift 0 A) :=
          Ty.shift_shift_comm A 0 0 (Nat.le_refl 0)
        rw [t1, A1]
        exact outer
      · have hjΓ : j ≤ Γ.length := by
          simp only [List.length_cons] at hk
          omega
        have hE' : Ty.Scoped (Γ.length - j) eA := by simpa using hE
        have ihj := ih j ⟨0, eA, ed⟩ hj hjΓ rfl hE'
        have hBs : Ty.Scoped (insAt j ⟨0, eA, ed⟩ Γ).length (Ty.shift j B) := by
          rw [insAt_length j _ Γ hjΓ]
          exact Ty.shift_scoped B Γ.length j hB
        have outer := DHasType.weaken0 μ (insAt j ⟨0, eA, ed⟩ Γ) (Ty.shift j B) dB
          (Term.shift j t) (Term.shift 0 (Term.shift j t)) (Ty.shift j A) d hBs ihj rfl
        rw [Term.shift_shift_comm t 0 j (Nat.zero_le j),
          Ty.shift_shift_comm A 0 j (Nat.zero_le j)]
        exact outer
  | tick μ Γ t A d Δ hs ih =>
      intro k e hk1 hk he hB
      exact DHasType.tick μ _ _ _ _ _ (ih k e hk1 hk he hB)
  | lam μ Γ r A B t d₁ d₂ hA hbody hocc ihb =>
      intro k e hk1 hk he hB
      have hl : ((⟨r, A, d₁⟩ : CtxEntry) :: Γ).length - (k + 1) = Γ.length - k := by
        simp only [List.length_cons]
        omega
      have hB' : Ty.Scoped (((⟨r, A, d₁⟩ : CtxEntry) :: Γ).length - (k + 1)) e.A := by
        rw [hl]
        exact hB
      have hbody' := ihb (k + 1) e (by omega) (by simp only [List.length_cons]; omega) he hB'
      have hA' := scoped_ins k e hk hA
      have hocc' : 1 ≤ d₁.pos → ¬ Ty.Occurs 0 (Ty.shift (k + 1) B) := by
        intro h1
        show ¬ (Ty.occurs 0 (Ty.shift (k + 1) B) = true)
        rw [Ty.occurs_shift, if_pos (by omega)]
        exact hocc h1
      exact DHasType.lam μ (insAt k e Γ) r (Ty.shift k A) (Ty.shift (k + 1) B)
        (Term.shift (k + 1) t) d₁ d₂ hA' hbody' hocc'
  | app μ Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ hf ha hadd hz hΔ hocc ihf iha =>
      intro k e hk1 hk he hB
      have hadd' : CtxAdd Γ₁ (Ctx.smul r Γ₂) Γ := hadd
      have hl1 : Γ₁.length = Γ.length := (CtxAdd.length_eq' hadd').1
      have hl2 : Γ₂.length = Γ.length := by
        have := (CtxAdd.length_eq' hadd').2
        rw [smul_length] at this
        exact this
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      have hf' := ihf k e hk1 hk₁ he hB₁
      have ha' := iha k e hk1 hk₂ he hB₂
      have hadd'' : CtxAddMul (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) r := by
        unfold CtxAddMul
        rw [smul_insAt r k e he Γ₂]
        exact insAt_ctxAdd k e he Γ₁ (Ctx.smul r Γ₂) Γ hadd'
      have hz' : r = 0 → Ctx.isZero (insAt k e Γ₂) := fun h0 =>
        insAt_isZero k e Γ₂ he (hz h0)
      have hocc' : 1 ≤ d₁.pos → ¬ Ty.Occurs 0 (Ty.shift (k + 1) B) := by
        intro h1
        show ¬ (Ty.occurs 0 (Ty.shift (k + 1) B) = true)
        rw [Ty.occurs_shift, if_pos (by omega)]
        exact hocc h1
      rw [shift_subst0_comm]
      exact DHasType.app μ (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) r (Ty.shift k A)
        (Ty.shift (k + 1) B) (Term.shift k f) (Term.shift k a) d₁ d₂ Δ hf' ha' hadd'' hz' hΔ
        hocc'
  | pair μ Γ₁ Γ₂ Γ A B a b d₁ d₂ h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      have hl1 : Γ₁.length = Γ.length := (CtxAdd.length_eq' hadd).1
      have hl2 : Γ₂.length = Γ.length := (CtxAdd.length_eq' hadd).2
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      exact DHasType.pair μ (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) (Ty.shift k A)
        (Ty.shift k B) (Term.shift k a) (Term.shift k b) d₁ d₂
        (ih1 k e hk1 hk₁ he hB₁) (ih2 k e hk1 hk₂ he hB₂) (insAt_ctxAdd k e he _ _ _ hadd)
  | letPair μ Γ₁ Γ₂ Γ A B C u v dx dy dv hA hB' hu hv hadd hC ihu ihv =>
      intro k e hk1 hk he hB
      have hl1 : Γ₁.length = Γ.length := (CtxAdd.length_eq' hadd).1
      have hl2 : Γ₂.length = Γ.length := (CtxAdd.length_eq' hadd).2
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      have hu' := ihu k e hk1 hk₁ he hB₁
      have hvl : ((⟨1, Ty.shift 0 B, dy⟩ : CtxEntry) :: (⟨1, A, dx⟩ : CtxEntry) :: Γ₂).length
          - (k + 1 + 1) = Γ₂.length - k := by
        simp only [List.length_cons]
        omega
      have hvB : Ty.Scoped (((⟨1, Ty.shift 0 B, dy⟩ : CtxEntry) :: (⟨1, A, dx⟩ : CtxEntry) ::
          Γ₂).length - (k + 1 + 1)) e.A := by
        rw [hvl]
        exact hB₂
      have hv' := ihv (k + 1 + 1) e (by omega) (by simp only [List.length_cons]; omega) he hvB
      have hctx : insAt (k + 1 + 1) e ((⟨1, Ty.shift 0 B, dy⟩ : CtxEntry) ::
          (⟨1, A, dx⟩ : CtxEntry) :: Γ₂) =
          (⟨1, Ty.shift 0 (Ty.shift k B), dy⟩ : CtxEntry) ::
          (⟨1, Ty.shift k A, dx⟩ : CtxEntry) :: insAt k e Γ₂ := by
        simp only [insAt_succ_cons]
        rw [Ty.shift_shift_comm B 0 k (Nat.zero_le k)]
      have e4 : Ty.shift (k + 1 + 1) (Ty.shiftN 2 C) = Ty.shiftN 2 (Ty.shift k C) := by
        rw [Ty.shift_shiftN_of_ge 2 (k + 1 + 1) C (by omega)]
        rfl
      rw [hctx, e4] at hv'
      have hA' : Ty.Scoped (insAt k e Γ₂).length (Ty.shift k A) := scoped_ins k e hk₂ hA
      have hB'' : Ty.Scoped (insAt k e Γ₂).length (Ty.shift k B) := scoped_ins k e hk₂ hB'
      have hC' := scoped_ins k e hk hC
      exact DHasType.letPair μ (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) (Ty.shift k A)
        (Ty.shift k B) (Ty.shift k C) (Term.shift k u) (Term.shift (k + 2) v) dx dy dv hA' hB''
        hu' hv' (insAt_ctxAdd k e he _ _ _ hadd) hC'
  | iLam μ Γ Δ A t0 t1 d hΔ hA h0 h1 hR ih0 ih1 =>
      intro k e hk1 hk he hB
      exact DHasType.iLam μ (insAt k e Γ) Δ (Ty.shift k A) (Term.shift k t0) (Term.shift k t1) d
        hΔ (scoped_ins k e hk hA) (ih0 k e hk1 hk he hB) (ih1 k e hk1 hk he hB)
        (RedWitness.shift hR k)
  | iApp0 μ Γ Δ A t0 t1 e' d he' ih =>
      intro k e hk1 hk he hB
      exact DHasType.iApp0 μ _ Δ _ _ _ _ _ (ih k e hk1 hk he hB)
  | iApp1 μ Γ Δ A t0 t1 e' d hΔ he' ih =>
      intro k e hk1 hk he hB
      exact DHasType.iApp1 μ _ Δ _ _ _ _ _ hΔ (ih k e hk1 hk he hB)
  | transport μ Γ₁ Γ₂ Γ A B p q phi u dp dq bdφ bdu hB' hp hq hpq hphi hu hadd ihp ihq ihphi ihu =>
      intro k e hk1 hk he hB
      have hl1 : Γ₁.length = Γ.length := (CtxAdd.length_eq' hadd).1
      have hl2 : Γ₂.length = Γ.length := (CtxAdd.length_eq' hadd).2
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      obtain ⟨hkz, hBz⟩ := scoped_len (zeroCtx_length Γ) hk hB
      have hp' : DHasType Mode.erased (Ctx.zeroCtx (insAt k e Γ)) (Term.shift k p)
          (Ty.shift k A) ⟨0, dp⟩ := by
        rw [zeroCtx_insAt k e he Γ]
        exact ihp k e hk1 hkz he hBz
      have hq' : DHasType Mode.erased (Ctx.zeroCtx (insAt k e Γ)) (Term.shift k q)
          (Ty.shift k A) ⟨0, dq⟩ := by
        rw [zeroCtx_insAt k e he Γ]
        exact ihq k e hk1 hkz he hBz
      have hu2 := ihu k e hk1 hk₂ he hB₂
      rw [shift_subst0_comm] at hu2
      have hBs : Ty.Scoped ((insAt k e Γ).length + 1) (Ty.shift (k + 1) B) := by
        rw [insAt_length k e Γ hk]
        exact Ty.shift_scoped B (Γ.length + 1) (k + 1) hB'
      rw [shift_subst0_comm]
      exact DHasType.transport μ (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) (Ty.shift k A)
        (Ty.shift (k + 1) B) (Term.shift k p) (Term.shift k q) (Term.shift k phi)
        (Term.shift k u) dp dq bdφ bdu hBs hp' hq' hpq
        (ihphi k e hk1 hk₁ he hB₁) hu2 (insAt_ctxAdd k e he _ _ _ hadd)
  | dirJ μ Γ₁ Γ₂ Γ kh A P p q d phi dp dq bdd bdφ hkh hP hp hq hpq hd hphi hadd hocc
      ihp ihq ihd ihphi =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      obtain ⟨hkz, hBz⟩ := scoped_len (zeroCtx_length Γ) hk hB
      have hp' : DHasType Mode.erased (Ctx.zeroCtx (insAt k e Γ)) (Term.shift k p)
          (Ty.shift k A) ⟨0, dp⟩ := by
        rw [zeroCtx_insAt k e he Γ]
        exact ihp k e hk1 hkz he hBz
      have hq' : DHasType Mode.erased (Ctx.zeroCtx (insAt k e Γ)) (Term.shift k q)
          (Ty.shift k A) ⟨0, dq⟩ := by
        rw [zeroCtx_insAt k e he Γ]
        exact ihq k e hk1 hkz he hBz
      have hd2 := ihd k e hk1 hk₁ he hB₁
      rw [shift_subst2_comm] at hd2
      have hphi2 := ihphi k e hk1 hk₂ he hB₂
      have hP' : Ty.Scoped ((insAt k e Γ).length + 2) (Ty.shift (k + 2) P) := by
        rw [insAt_length k e Γ hk]
        exact Ty.shift_scoped P (Γ.length + 2) (k + 2) hP
      have hocc' : bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 (Ty.shift (k + 2) P) := by
        intro hne
        show ¬ (Ty.occurs 0 (Ty.shift (k + 2) P) = true)
        rw [Ty.occurs_shift, if_pos (by omega)]
        exact hocc hne
      rw [shift_subst2_comm]
      exact DHasType.dirJ μ (insAt k e Γ₁) (insAt k e Γ₂) (insAt k e Γ) kh (Ty.shift k A)
        (Ty.shift (k + 2) P) (Term.shift k p) (Term.shift k q) (Term.shift k d)
        (Term.shift k phi) dp dq bdd bdφ hkh hP' hp' hq' hpq hd2 hphi2
        (insAt_ctxAdd k e he _ _ _ hadd) hocc'
  | cell μ Γ kh A p q dp dq dneg hkh hA hp hq hz hdn hpq ihp ihq =>
      intro k e hk1 hk he hB
      exact DHasType.cell μ (insAt k e Γ) kh (Ty.shift k A) (Term.shift k p) (Term.shift k q)
        dp dq dneg hkh (scoped_ins k e hk hA) (ihp k e hk1 hk he hB) (ihq k e hk1 hk he hB)
        (insAt_isZero k e Γ he hz) hdn hpq
  | refl μ Γ kh A p dp hkh hA hp hz ihp =>
      intro k e hk1 hk he hB
      exact DHasType.refl μ (insAt k e Γ) kh (Ty.shift k A) (Term.shift k p) dp hkh
        (scoped_ins k e hk hA) (ihp k e hk1 hk he hB) (insAt_isZero k e Γ he hz)
  | comp μ Γ₁ Γ₂ Γ kh A p q w phi1 phi2 bd₁ bd₂ hkh h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.comp
      · exact hkh
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd
  | inv μ Γ kh A p q phi bd hkh hz hphi ihphi =>
      intro k e hk1 hk he hB
      exact DHasType.inv μ (insAt k e Γ) kh (Ty.shift k A) (Term.shift k p) (Term.shift k q)
        (Term.shift k phi) bd hkh (insAt_isZero k e Γ he hz) (ihphi k e hk1 hk he hB)
  | whiskerL μ Γ₁ Γ₂ Γ kh A p q w f alpha bdF bdA h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.whiskerL
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd
  | whiskerR μ Γ₁ Γ₂ Γ kh A p q w alpha f bdA bdF h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.whiskerR
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd
  | hcomp2 μ Γ₁ Γ₂ Γ A B p1 q1 p2 q2 alpha psi bd₁ bd₂ h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.hcomp2
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd
  | assocCell μ Γ₁ Γ₂ Γ₃ Γ₁₂ Γ kh A p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3 h1 h2 h3
      c12 c ih1 ih2 ih3 =>
      intro k e hk1 hk he hB
      have L12 := CtxAdd.length_eq' c12
      have L := CtxAdd.length_eq' c
      have hl1 : Γ₁.length = Γ.length := by rw [L12.1, L.1]
      have hl2 : Γ₂.length = Γ.length := by rw [L12.2, L.1]
      have hl3 : Γ₃.length = Γ.length := L.2
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      obtain ⟨hk₃, hB₃⟩ := scoped_len hl3 hk hB
      apply DHasType.assocCell
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact ih3 k e hk1 hk₃ he hB₃
      · exact insAt_ctxAdd k e he _ _ _ c12
      · exact insAt_ctxAdd k e he _ _ _ c
  | interchangeCell μ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B p1 q1 w1 p2 q2 w2 a1 a2 b1 b2
      bda1 bda2 bdb1 bdb2 ha1 ha2 hb1 hb2 c12 c123 c ih1 ih2 ih3 ih4 =>
      intro k e hk1 hk he hB
      have L12 := CtxAdd.length_eq' c12
      have L123 := CtxAdd.length_eq' c123
      have L := CtxAdd.length_eq' c
      have hl1 : Γ₁.length = Γ.length := by rw [L12.1, L123.1, L.1]
      have hl2 : Γ₂.length = Γ.length := by rw [L12.2, L123.1, L.1]
      have hl3 : Γ₃.length = Γ.length := by rw [L123.2, L.1]
      have hl4 : Γ₄.length = Γ.length := L.2
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      obtain ⟨hk₃, hB₃⟩ := scoped_len hl3 hk hB
      obtain ⟨hk₄, hB₄⟩ := scoped_len hl4 hk hB
      apply DHasType.interchangeCell
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact ih3 k e hk1 hk₃ he hB₃
      · exact ih4 k e hk1 hk₄ he hB₄
      · exact insAt_ctxAdd k e he _ _ _ c12
      · exact insAt_ctxAdd k e he _ _ _ c123
      · exact insAt_ctxAdd k e he _ _ _ c
  | pentagonCell μ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ kh A p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4
      bd1 bd2 bd3 bd4 h1 h2 h3 h4 c12 c123 c ih1 ih2 ih3 ih4 =>
      intro k e hk1 hk he hB
      have L12 := CtxAdd.length_eq' c12
      have L123 := CtxAdd.length_eq' c123
      have L := CtxAdd.length_eq' c
      have hl1 : Γ₁.length = Γ.length := by rw [L12.1, L123.1, L.1]
      have hl2 : Γ₂.length = Γ.length := by rw [L12.2, L123.1, L.1]
      have hl3 : Γ₃.length = Γ.length := by rw [L123.2, L.1]
      have hl4 : Γ₄.length = Γ.length := L.2
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      obtain ⟨hk₃, hB₃⟩ := scoped_len hl3 hk hB
      obtain ⟨hk₄, hB₄⟩ := scoped_len hl4 hk hB
      apply DHasType.pentagonCell
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact ih3 k e hk1 hk₃ he hB₃
      · exact ih4 k e hk1 hk₄ he hB₄
      · exact insAt_ctxAdd k e he _ _ _ c12
      · exact insAt_ctxAdd k e he _ _ _ c123
      · exact insAt_ctxAdd k e he _ _ _ c
  | diamond3 μ Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.diamond3
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd
  | zamolodchikovCell μ Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.zamolodchikovCell
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd
  | graySwap μ Γ₁ Γ₂ Γ A B p1 q1 p2 q2 psi1 psi2 bd₁ bd₂ h1 h2 hadd ih1 ih2 =>
      intro k e hk1 hk he hB
      obtain ⟨hl1, hl2⟩ := CtxAdd.length_eq' hadd
      obtain ⟨hk₁, hB₁⟩ := scoped_len hl1 hk hB
      obtain ⟨hk₂, hB₂⟩ := scoped_len hl2 hk hB
      apply DHasType.graySwap
      · exact ih1 k e hk1 hk₁ he hB₁
      · exact ih2 k e hk1 hk₂ he hB₂
      · exact insAt_ctxAdd k e he _ _ _ hadd

/-- Mid-context zero-weakening at any depth `k ≤ Γ.length`. -/
theorem weakenAt {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) (k : Nat) (e : CtxEntry) (hk : k ≤ Γ.length) (he : e.r = 0)
    (hB : Ty.Scoped (Γ.length - k) e.A) :
    DHasType μ (insAt k e Γ) (Term.shift k t) (Ty.shift k T) d := by
  obtain ⟨er, eA, ed⟩ := e
  have hr : er = 0 := he
  subst hr
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hB0 : Ty.Scoped Γ.length eA := by simpa using hB
    exact DHasType.weaken0 μ Γ eA ed t (Term.shift 0 t) T d hB0 h rfl
  · exact weakenAt_pos h k ⟨0, eA, ed⟩ hk1 hk rfl hB

/-- A shifted term equal to a `lam` comes from a `lam`. -/
theorem shift0_eq_lam (t : Term) (r : Nat) (d₁ : Bidegree) (A : Ty) (b : Term)
    (h : Term.shift 0 t = .lam r d₁ A b) :
    ∃ A₀ t₀, t = .lam r d₁ A₀ t₀ ∧ A = Ty.shift 0 A₀ ∧ b = Term.shift 1 t₀ := by
  cases t
  case lam r' bd A' t' =>
      simp only [Term.shift] at h
      obtain ⟨h1, h2, h3, h4⟩ := Term.lam.inj h
      exact ⟨A', t', by rw [h1, h2], h3.symm, h4.symm⟩
  all_goals simp [Term.shift] at h

/-- Body inversion for a derivable `lam`, for an arbitrary (generalised) term. -/
theorem lam_inv_gen {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) :
    ∀ (r : Nat) (d₁ : Bidegree) (A : Ty) (b : Term), t = Term.lam r d₁ A b →
      ∃ B d₂, T = Ty.pi r d₁ A B ∧ d = d₂ ∧
        DHasType μ (⟨r, A, d₁⟩ :: Γ) b B (d₂ + r * d₁) ∧
        (1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) := by
  induction h
  case lam μ Γ r A B t d₁ d₂ hA hbody hocc ih =>
      intro r' d₁' A' b heq
      cases heq
      exact ⟨B, d₂, rfl, rfl, hbody, hocc⟩
  case weaken0 μ Γ B dB t t' A d hB hsub heq ih =>
      intro r d₁ A' b hlam
      subst heq
      obtain ⟨A₀, t₀, rfl, rfl, rfl⟩ := shift0_eq_lam t r d₁ A' b hlam
      obtain ⟨B₀, d₂, hT, hd, hbody, hocc⟩ := ih r d₁ A₀ t₀ rfl
      refine ⟨Ty.shift 1 B₀, d₂, ?_, hd, ?_, ?_⟩
      · rw [hT]
        rfl
      · have hk : 1 ≤ (⟨r, A₀, d₁⟩ :: Γ).length := by simp
        have hBs : Ty.Scoped (((⟨r, A₀, d₁⟩ : CtxEntry) :: Γ).length - 1) B := by
          simpa using hB
        exact weakenAt_pos hbody 1 ⟨0, B, dB⟩ (Nat.le_refl 1) hk rfl hBs
      · intro h1
        show ¬ (Ty.occurs 0 (Ty.shift 1 B₀) = true)
        rw [Ty.occurs_shift, if_pos (by omega)]
        exact hocc h1
  all_goals
    intro r d₁ A b heq
    cases heq

/-- **Lam-body inversion.** A derivable `lam r d₁ A t` of type `T` at degree `d` has
codomain `B` with `T = Π_{r,d₁} A. B`, and the body `t` typed under `⟨r,A,d₁⟩ :: Γ`
at degree `d + r·d₁`. -/
theorem lam_inversion {μ : Mode} {Γ : Ctx} {r : Nat} {d₁ : Bidegree} {A : Ty} {t : Term}
    {T : Ty} {d : Bidegree} (h : DHasType μ Γ (Term.lam r d₁ A t) T d) :
    ∃ B, T = Ty.pi r d₁ A B ∧ DHasType μ (⟨r, A, d₁⟩ :: Γ) t B (d + r * d₁) ∧
      (1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) := by
  obtain ⟨B, d₂, hT, hd, hb, ho⟩ := lam_inv_gen h r d₁ A t rfl
  subst hd
  exact ⟨B, hT, hb, ho⟩

end WeakenAt
end QCDTT
