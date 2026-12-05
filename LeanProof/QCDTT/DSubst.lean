/-
  Dependent substitution for `DHasType`.

  The degree of the derivation is preserved, as in `subst_typing_open_at`.
  The conclusion context is `Ctx.substTel Ξ a ++ Γ`, and the conclusion type is
  `Ty.subst` at the deleted binder. `Ctx.Closed Ξ` is not assumed.
  `Term.Scoped` of the payload is derived from its typing when that typing is
  given, and taken as a hypothesis for the erased-binder corollary.
-/
import LeanProof.QCDTT.DSubstLemmas

namespace QCDTT

/-- Substituting an application commutes with substituting its codomain. -/
theorem dsubst_beta_type (k : Nat) (α a' : Term) (B : Ty) :
    Ty.subst k (Term.shiftN k α) (Ty.subst0 a' B) =
      Ty.subst0 (Term.subst k (Term.shiftN k α) a')
        (Ty.subst (k + 1) (Term.shiftN (k + 1) α) B) :=
  Ty.subst_subst0_comm k α a' B

theorem dsubst_core {μ : Mode} {Γb : Ctx} {t : Term} {B : Ty} {D : Bidegree}
    (ht : DHasType μ Γb t B D) :
    ∀ {Ξ Y Θ : Ctx} {r : Nat} {Ax : Ty} {dx : Bidegree} {a : Term},
      Γb = Ξ ++ ⟨r, Ax, dx⟩ :: Y →
      Ctx.shape Y = Ctx.shape Θ →
      Term.Scoped Y.length a →
      (1 ≤ r → DHasType μ Θ a Ax dx) →
      (dx.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a Ax dx) →
      ∃ Γres, CtxAddU r Y Θ Γres ∧
        DHasType μ (Ctx.substTel Ξ a ++ Γres)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) t)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B) D := by
  induction ht with
  | const _ _ _ =>
      intro Ξ Y Θ r Ax dx a hΓ _ _ _ _
      exfalso
      have hlen := congrArg List.length hΓ
      simp [List.length_append, List.length_cons] at hlen
  | var μ' _ i A₀ d hWF hv =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva _
      subst hΓ
      rcases Ctx.VarAt.append_split hv with
        ⟨hi, hr1, hA', hd', hZΞ, hZY⟩ | ⟨hi, hr0, hv'⟩ | ⟨hi, hr0, hv'⟩
      · subst hr1
        subst hA'
        subst hd'
        subst hi
        obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 1) hsh
        have hΓres : Γres = Θ := hRes.zero_left_one hZY
        refine ⟨Γres, hRes, ?_⟩
        rw [hΓres]
        have hw := DHasType.weakenSubstTel (hva (Nat.le_refl 1)) hWF hZΞ hsh hsc
        simp only [Term.subst, ↓reduceIte]
        rw [Ty.subst_shiftN_cancel Ξ.length a Ax]
        exact hw
      · subst hr0
        obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
        have hΓres : Γres = Y := hRes.zero_scalar
        refine ⟨Γres, hRes, ?_⟩
        rw [hΓres]
        have hne : i ≠ Ξ.length := by omega
        have hlt : ¬ Ξ.length < i := by omega
        have hW := Ctx.substTel_wf_over hWF a hsc
        have hvS := Ctx.VarAt.substTel_low a hv' hi
        simp only [Term.subst, hne, hlt, ↓reduceIte]
        rw [Ty.subst_var_low Ξ.length i a A₀ hi]
        exact DHasType.var μ' (Ctx.substTel Ξ a ++ Y) i
          (Ty.subst (Ξ.length - (i + 1)) (Term.shiftN (Ξ.length - (i + 1)) a) A₀) d hW hvS
      · subst hr0
        obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
        have hΓres : Γres = Y := hRes.zero_scalar
        refine ⟨Γres, hRes, ?_⟩
        rw [hΓres]
        have hne : i ≠ Ξ.length := by omega
        have hgt : Ξ.length < i := by omega
        have hW := Ctx.substTel_wf_over hWF a hsc
        have hvS0 := Ctx.VarAt.substTel_high a hv' (by omega)
        have hidx : (Ctx.substTel Ξ a).length + ((i - 1) - Ξ.length) = i - 1 := by
          simp [Ctx.substTel_length]; omega
        have hvS : Ctx.VarAt (Ctx.substTel Ξ a ++ Y) (i - 1) A₀ d := by
          simpa [hidx] using hvS0
        simp only [Term.subst, hne, hgt, ↓reduceIte]
        rw [Ty.subst_var_high Ξ.length i a A₀ hgt]
        have hs : (i - 1) + 1 = i := by omega
        simpa [hs] using
          DHasType.var μ' (Ctx.substTel Ξ a ++ Y) (i - 1) A₀ d hW hvS
  | varZero _ i A₀ d hWF hzΓ hlk hd0 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc _ hz0
      subst hΓ
      have hzz := Ctx.isZero_append.mp hzΓ
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
      have hΓres : Γres = Y := hRes.zero_scalar
      refine ⟨Γres, hRes, ?_⟩
      rw [hΓres]
      have hsz : Ctx.shape (Ctx.zeroCtx Θ) = Ctx.shape Θ := by
        simp [Ctx.zeroCtx, Ctx.zeroify, Ctx.shape]
      rcases Ctx.Lookup.append_split hlk with ⟨hi, hA', hd'⟩ | ⟨hi, hl⟩ | ⟨hi, hl⟩
      · subst hA'
        subst hd'
        subst hi
        have hw := DHasType.weakenSubstTel (hz0 hd0) hWF hzz.1 (hsh.trans hsz.symm) hsc
        have hY : Ctx.zeroCtx Θ = Y := zeroify_eq_of_shape_zero hzz.2.2 hsh
        simp only [Term.subst, ↓reduceIte] at hw ⊢
        rw [hY] at hw
        rw [Bidegree.eq_of_pos_zero hd0]
        rw [Ty.subst_shiftN_cancel Ξ.length a Ax]
        exact hw
      · have hne : i ≠ Ξ.length := by omega
        have hlt : ¬ Ξ.length < i := by omega
        have hW := Ctx.substTel_wf_over hWF a hsc
        have hzero : Ctx.isZero (Ctx.substTel Ξ a ++ Y) :=
          Ctx.isZero_append.mpr ⟨Ctx.isZero_substTel hzz.1 a, hzz.2.2⟩
        have hlS := Ctx.Lookup.substTel_low a hl hi
        simp only [Term.subst, hne, hlt, ↓reduceIte]
        rw [Ty.subst_var_low Ξ.length i a A₀ hi]
        exact DHasType.varZero (Ctx.substTel Ξ a ++ Y) i
          (Ty.subst (Ξ.length - (i + 1)) (Term.shiftN (Ξ.length - (i + 1)) a) A₀) d
          hW hzero hlS hd0
      · have hne : i ≠ Ξ.length := by omega
        have hgt : Ξ.length < i := by omega
        have hW := Ctx.substTel_wf_over hWF a hsc
        have hzero : Ctx.isZero (Ctx.substTel Ξ a ++ Y) :=
          Ctx.isZero_append.mpr ⟨Ctx.isZero_substTel hzz.1 a, hzz.2.2⟩
        have hlS0 := Ctx.Lookup.substTel_high a hl (by omega)
        have hidx : (Ctx.substTel Ξ a).length + ((i - 1) - Ξ.length) = i - 1 := by
          simp [Ctx.substTel_length]; omega
        have hlS : Ctx.Lookup (Ctx.substTel Ξ a ++ Y) (i - 1) A₀ d := by
          simpa [hidx] using hlS0
        simp only [Term.subst, hne, hgt, ↓reduceIte]
        rw [Ty.subst_var_high Ξ.length i a A₀ hgt]
        have hs : (i - 1) + 1 = i := by omega
        simpa [hs] using
          DHasType.varZero (Ctx.substTel Ξ a ++ Y) (i - 1) A₀ d hW hzero hlS hd0
  | weaken0 μ' Γ B dB t _ A d hB ht heq ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      subst heq
      cases Ξ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, CtxEntry.mk.injEq] at hΓ
          obtain ⟨⟨hr, hA, hd⟩, hΓ'⟩ := hΓ
          subst hr
          subst hA
          subst hd
          subst hΓ'
          obtain ⟨Γres, hRes⟩ := CtxAddU.exists_of_shape (u := 0) hsh
          have hΓres : Γres = Γ := hRes.zero_scalar
          refine ⟨Γres, hRes, ?_⟩
          rw [hΓres]
          simp only [Ctx.substTel, List.nil_append, List.length_nil, Term.shiftN_zero]
          have heqt := Term.subst0_shift0 a t
          simp only [Term.subst0] at heqt
          rw [heqt, Ty.subst_shift_cancel A 0 a]
          exact ht
      | cons e Ξ' =>
          simp only [List.cons_append, List.cons.injEq] at hΓ
          obtain ⟨he, hΓ'⟩ := hΓ
          subst he
          obtain ⟨Γres, hRes, hT⟩ :=
            ih hΓ' hsh hsc hva hz0
          refine ⟨Γres, hRes, ?_⟩
          have hlenΓ : Γ.length = Y.length + Ξ'.length + 1 := by
            simp [hΓ', List.length_append, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
              Nat.add_comm]
          have hBs : Ty.Scoped (Y.length + Ξ'.length + 1) B := by simpa [hlenΓ] using hB
          have hBsub := Ty.subst_wk_scoped B Y.length Ξ'.length a hBs hsc
          have hlen : (Ctx.substTel Ξ' a ++ Γres).length = Y.length + Ξ'.length := by
            simp [Ctx.substTel_length, hRes.length_eq.2, Nat.add_comm]
          have hB' : Ty.Scoped (Ctx.substTel Ξ' a ++ Γres).length
              (Ty.subst Ξ'.length (Term.shiftN Ξ'.length a) B) := by
            simpa [hlen] using hBsub
          have hw := DHasType.weaken0 μ' (Ctx.substTel Ξ' a ++ Γres)
            (Ty.subst Ξ'.length (Term.shiftN Ξ'.length a) B) dB
            (Term.subst Ξ'.length (Term.shiftN Ξ'.length a) t)
            (Term.shift 0 (Term.subst Ξ'.length (Term.shiftN Ξ'.length a) t))
            (Ty.subst Ξ'.length (Term.shiftN Ξ'.length a) A) d hB' hT rfl
          have hterm := Term.subst_shift_comm t (Term.shiftN Ξ'.length a) 0 Ξ'.length
            (Nat.zero_le _)
          rw [Term.shift_shiftN Ξ'.length a] at hterm
          simp only [List.length_cons]
          rw [hterm, ← Ty.subst_shift0_succ]
          simpa [Ctx.substTel] using hw
  | tick μ' _ t A d Δ _ ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hsh hsc hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simpa [Term.subst] using
        DHasType.tick μ' (Ctx.substTel Ξ a ++ Γres)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) t)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A) d Δ hT
  | lam μ' Γ r' A' B' t d₁ d₂ hA _ hguard ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hΓ' : (⟨r', A', d₁⟩ :: Γ) =
          (⟨r', A', d₁⟩ :: Ξ) ++ ⟨r, Ax, dx⟩ :: Y := by
        rw [hΓ]; rfl
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ' hsh hsc hva hz0
      refine ⟨Γres, hRes, ?_⟩
      have hAs : Ty.Scoped (Y.length + Ξ.length + 1) A' := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hA
      have hAsub := Ty.subst_wk_scoped A' Y.length Ξ.length a hAs hsc
      have hlen : (Ctx.substTel Ξ a ++ Γres).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, hRes.length_eq.2, Nat.add_comm]
      have hA' : Ty.Scoped (Ctx.substTel Ξ a ++ Γres).length
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A') := by
        simpa [hlen] using hAsub
      have hguard' : 1 ≤ d₁.pos →
          ¬ Ty.Occurs 0 (Ty.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) B') := by
        intro hp
        exact Ty.not_occurs0_subst_shiftN B' Ξ.length a (hguard hp)
      have hlam := DHasType.lam μ' (Ctx.substTel Ξ a ++ Γres) r'
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Ty.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) B')
        (Term.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) t)
        d₁ d₂ hA' hT hguard'
      simp only [Term.subst, Ty.subst]
      rw [Term.shift_shiftN Ξ.length a]
      exact hlam
  | app μ' Γ₁' Γ₂' _ r' A' B' f a' d₁ d₂ Δ _ _ hadd hz' hΔ hguard ihf iha =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU r' Γ₁' Γ₂' _ := CtxAddMul.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans hshf
      have hscf : Term.Scoped Yf.length a := by
        have hlenY : Yf.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hshY.2
        simpa [hlenY] using hsc
      have hsca : Term.Scoped Ya.length a := by
        have hlenY : Ya.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hshY.1.symm.trans hshY.2)
        simpa [hlenY] using hsc
      have hvf : 1 ≤ rf → DHasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → DHasType (piArgMode μ' r') Θ a Ax dx := by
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
      obtain ⟨Rf, hRf, hTf⟩ := ihf hF hshf hscf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := iha hAc hsha hsca hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      simp only [Ty.subst, Term.shift_shiftN] at hTf hTa
      have hadd' : CtxAddMul (Ctx.substTel Xf a ++ Rf) (Ctx.substTel Xa a ++ Ra)
          (Ctx.substTel Ξ a ++ R) r' :=
        CtxAddMul.iff.mpr (CtxAddU.append (hX.substTel a) hR2)
      have hz'' : r' = 0 → Ctx.isZero (Ctx.substTel Xa a ++ Ra) := by
        intro h0
        have h00 := hz' h0
        rw [hAc] at h00
        have hzz := Ctx.isZero_append.mp h00
        have hra : ra = 0 := hzz.2.1
        subst hra
        have hRaY : Ra = Ya := hRa.zero_scalar
        have hzS := (Ctx.isZero_substTel_append (A := Ax) (d := dx) a).mpr h00
        simpa [hRaY] using hzS
      have hguard' : 1 ≤ d₁.pos →
          ¬ Ty.Occurs 0 (Ty.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) B') := by
        intro hp
        exact Ty.not_occurs0_subst_shiftN B' Ξ.length a (hguard hp)
      have happ := DHasType.app μ' (Ctx.substTel Xf a ++ Rf) (Ctx.substTel Xa a ++ Ra)
        (Ctx.substTel Ξ a ++ R) r'
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Ty.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) B')
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) f)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) a')
        d₁ d₂ Δ hTf hTa hadd' hz'' hΔ hguard'
      rw [dsubst_beta_type]
      simpa [Term.subst] using happ
  | pair μ' Γ₁' Γ₂' _ A' B' a' b' d₁ d₂ _ _ hadd iha ihb =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xf, Xa, rf, ra, Yf, Ya, hF, hAc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshf : Ctx.shape Yf = Ctx.shape Θ := hshY.2.trans hsh
      have hsha : Ctx.shape Ya = Ctx.shape Θ := hshY.1.symm.trans hshf
      have hscf : Term.Scoped Yf.length a := by
        have hlenY : Yf.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hshY.2
        simpa [hlenY] using hsc
      have hsca : Term.Scoped Ya.length a := by
        have hlenY : Ya.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hshY.1.symm.trans hshY.2)
        simpa [hlenY] using hsc
      have hvf : 1 ≤ rf → DHasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hva' : 1 ≤ ra → DHasType μ' Θ a Ax dx := fun h => hva (by omega)
      obtain ⟨Rf, hRf, hTf⟩ := iha hF hshf hscf hvf hz0
      obtain ⟨Ra, hRa, hTa⟩ := ihb hAc hsha hsca hva' hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRf hRa
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTf
      rw [hlen.1.symm.trans hlen.2] at hTa
      have hpair := DHasType.pair μ' (Ctx.substTel Xf a ++ Rf) (Ctx.substTel Xa a ++ Ra)
        (Ctx.substTel Ξ a ++ R)
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B')
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) a')
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) b')
        d₁ d₂ hTf hTa
        (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hR2))
      simpa [Term.subst, Ty.subst] using hpair
  | letPair μ' Γ₁' Γ₂' _ A' B' C u v dx' dy dv hA hB _ _ hadd hC ihu ihv =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xu, Xv, ru, rv, Yu, Yv, hUc, hVc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshu : Ctx.shape Yu = Ctx.shape Θ := hshY.2.trans hsh
      have hshv : Ctx.shape Yv = Ctx.shape Θ := hshY.1.symm.trans hshu
      have hscu : Term.Scoped Yu.length a := by
        have hlenY : Yu.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hshY.2
        simpa [hlenY] using hsc
      have hscv : Term.Scoped Yv.length a := by
        have hlenY : Yv.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hshY.1.symm.trans hshY.2)
        simpa [hlenY] using hsc
      have hvu : 1 ≤ ru → DHasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hvv : 1 ≤ rv → DHasType μ' Θ a Ax dx := fun h => hva (by omega)
      have hΓv : (⟨1, Ty.shift 0 B', dy⟩ :: ⟨1, A', dx'⟩ :: Γ₂') =
          (⟨1, Ty.shift 0 B', dy⟩ :: ⟨1, A', dx'⟩ :: Xv) ++ ⟨rv, Ax, dx⟩ :: Yv := by
        rw [hVc]; rfl
      obtain ⟨Ru, hRu, hTu⟩ := ihu hUc hshu hscu hvu hz0
      obtain ⟨Rv, hRv, hTv⟩ := ihv hΓv hshv hscv hvv hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRu hRv
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTu
      simp only [Ty.subst] at hTu
      have hXv : Xv.length = Ξ.length := hlen.1.symm.trans hlen.2
      simp only [List.length_cons, hXv, Ctx.substTel] at hTv
      rw [← Ty.subst_shift0_succ, Ty.subst_shiftN_lift2] at hTv
      have hAs : Ty.Scoped (Yv.length + Xv.length + 1) A' := by
        simpa [hVc, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hA
      have hAsub := Ty.subst_wk_scoped A' Yv.length Xv.length a hAs hscv
      have hlen2 : (Ctx.substTel Xv a ++ Rv).length = Yv.length + Xv.length := by
        simp [Ctx.substTel_length, hRv.length_eq.2, Nat.add_comm]
      have hA' : Ty.Scoped (Ctx.substTel Xv a ++ Rv).length
          (Ty.subst Xv.length (Term.shiftN Xv.length a) A') := by
        simpa [hlen2] using hAsub
      have hBs : Ty.Scoped (Yv.length + Xv.length + 1) B' := by
        simpa [hVc, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hB
      have hBsub := Ty.subst_wk_scoped B' Yv.length Xv.length a hBs hscv
      have hB' : Ty.Scoped (Ctx.substTel Xv a ++ Rv).length
          (Ty.subst Xv.length (Term.shiftN Xv.length a) B') := by
        simpa [hlen2] using hBsub
      have hCs : Ty.Scoped (Y.length + Ξ.length + 1) C := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hC
      have hCsub := Ty.subst_wk_scoped C Y.length Ξ.length a hCs hsc
      have hlenC : (Ctx.substTel Ξ a ++ R).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, hR1.length_eq.2, Nat.add_comm]
      have hC' : Ty.Scoped (Ctx.substTel Ξ a ++ R).length
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) C) := by
        simpa [hlenC] using hCsub
      simp only [hXv] at hA' hB' hTu hTv
      have hlet := DHasType.letPair μ'
        (Ctx.substTel Xu a ++ Ru) (Ctx.substTel Xv a ++ Rv) (Ctx.substTel Ξ a ++ R)
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B')
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) C)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) u)
        (Term.subst (Ξ.length + 2) (Term.shiftN (Ξ.length + 2) a) v)
        dx' dy dv hA' hB' hTu hTv
        (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hR2)) hC'
      have hpay : Term.shift 0 (Term.shift 0 (Term.shiftN Ξ.length a)) =
          Term.shiftN (Ξ.length + 2) a := by
        rw [Term.shift_shiftN, Term.shift_shiftN]
      simp only [Term.subst]
      rw [hpay]
      exact hlet
  | iLam μ' Γ Δ A' t0 t1 d hΔ hA _ _ hw ih0 ih1 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      obtain ⟨Γres, hRes, hT0⟩ := ih0 hΓ hsh hsc hva hz0
      obtain ⟨Γres', hRes', hT1⟩ := ih1 hΓ hsh hsc hva hz0
      have hEq : Γres' = Γres := hRes'.unique hRes
      subst Γres'
      refine ⟨Γres, hRes, ?_⟩
      have hAs : Ty.Scoped (Y.length + Ξ.length + 1) A' := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hA
      have hAsub := Ty.subst_wk_scoped A' Y.length Ξ.length a hAs hsc
      have hlen : (Ctx.substTel Ξ a ++ Γres).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, hRes.length_eq.2, Nat.add_comm]
      have hA' : Ty.Scoped (Ctx.substTel Ξ a ++ Γres).length
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A') := by
        simpa [hlen] using hAsub
      have hi := DHasType.iLam μ' (Ctx.substTel Ξ a ++ Γres) Δ
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) t0)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) t1) d hΔ hA' hT0 hT1
        (RedWitness.subst hw Ξ.length (Term.shiftN Ξ.length a))
      simpa [Term.subst, Ty.subst] using hi
  | iApp0 μ' _ Δ A' t0 t1 e d _ ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hsh hsc hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simpa [Term.subst, Ty.subst] using
        DHasType.iApp0 μ' (Ctx.substTel Ξ a ++ Γres) Δ
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) t0)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) t1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) e) d hT
  | iApp1 μ' _ Δ A' t0 t1 e d hΔ _ ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      obtain ⟨Γres, hRes, hT⟩ := ih hΓ hsh hsc hva hz0
      refine ⟨Γres, hRes, ?_⟩
      simpa [Term.subst, Ty.subst] using
        DHasType.iApp1 μ' (Ctx.substTel Ξ a ++ Γres) Δ
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) t0)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) t1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) e) d hΔ hT
  | transport μ' Γ₁' Γ₂' _ A' B' p q phi u dp dq bdφ bdu hB _ _ hpq _ _ hadd
      ihp ihq ihφ ihu =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xφ, Xu, rφ, ru, Yφ, Yu, hΦ, hUc, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshφ : Ctx.shape Yφ = Ctx.shape Θ := hshY.2.trans hsh
      have hshu : Ctx.shape Yu = Ctx.shape Θ := hshY.1.symm.trans hshφ
      have hscφ : Term.Scoped Yφ.length a := by
        have hlenY : Yφ.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hshY.2
        simpa [hlenY] using hsc
      have hscu : Term.Scoped Yu.length a := by
        have hlenY : Yu.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hshY.1.symm.trans hshY.2)
        simpa [hlenY] using hsc
      obtain ⟨Rφ, hRφ, hTφ⟩ := ihφ hΦ hshφ hscφ (fun h => hva (by omega)) hz0
      obtain ⟨Ru, hRu, hTu⟩ := ihu hUc hshu hscu (fun h => hva (by omega)) hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRφ hRu
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTφ
      rw [hlen.1.symm.trans hlen.2] at hTu
      have hΓ0 : Ctx.zeroCtx (Ξ ++ ⟨r, Ax, dx⟩ :: Y) =
          Ctx.zeroCtx Ξ ++ ⟨0, Ax, dx⟩ :: Ctx.zeroCtx Y := by
        simp [Ctx.zeroCtx, Ctx.zeroify_append]
      have hsh0 : Ctx.shape (Ctx.zeroCtx Y) = Ctx.shape (Ctx.zeroCtx Θ) := by
        simpa [Ctx.shape_zeroify] using hsh
      have hsc0 : Term.Scoped (Ctx.zeroCtx Y).length a := by
        simpa [Ctx.zeroCtx, Ctx.zeroify_length] using hsc
      have hz00 : dx.pos = 0 →
          DHasType Mode.erased (Ctx.zeroCtx (Ctx.zeroCtx Θ)) a Ax dx := by
        intro hdx
        have hzero : Ctx.zeroCtx (Ctx.zeroCtx Θ) = Ctx.zeroCtx Θ :=
          Ctx.zeroify_eq_of_isZero (Ctx.zeroCtx_isZero Θ)
        rw [hzero]
        exact hz0 hdx
      obtain ⟨Rp, hRp, hTp⟩ := ihp (by simpa [hΓ] using hΓ0) hsh0 hsc0
        (fun h => by omega) hz00
      obtain ⟨Rq, hRq, hTq⟩ := ihq (by simpa [hΓ] using hΓ0) hsh0 hsc0
        (fun h => by omega) hz00
      have hRpY : Rp = Ctx.zeroCtx Y := hRp.zero_scalar
      have hRqY : Rq = Ctx.zeroCtx Y := hRq.zero_scalar
      rw [hRpY] at hTp
      rw [hRqY] at hTq
      have hzeroR : Ctx.zeroCtx R = Ctx.zeroCtx Y := by
        exact zeroify_eq_of_shape_zero (Ctx.zeroCtx_isZero Y)
          ((Ctx.shape_zeroify Y).trans hR1.shape_eq.2)
      have hctx : Ctx.substTel (Ctx.zeroCtx Ξ) a ++ Ctx.zeroCtx Y =
          Ctx.zeroCtx (Ctx.substTel Ξ a ++ R) := by
        simp [Ctx.zeroCtx, Ctx.zeroify_append, Ctx.zeroify_substTel, hzeroR]
      rw [hctx] at hTp hTq
      have hBs : Ty.Scoped (Y.length + Ξ.length + 2) B' := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hB
      have hBsub := Ty.subst_wk_scoped B' Y.length (Ξ.length + 1) a
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hBs) hsc
      have hlenR : (Ctx.substTel Ξ a ++ R).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, hR1.length_eq.2, Nat.add_comm]
      have hB' : Ty.Scoped ((Ctx.substTel Ξ a ++ R).length + 1)
          (Ty.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) B') := by
        simpa [hlenR, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hBsub
      have hTp' := hTp
      have hTq' := hTq
      simp only [Ctx.zeroCtx, Ctx.zeroify_length] at hTp' hTq'
      have ht := DHasType.transport μ' (Ctx.substTel Xφ a ++ Rφ)
        (Ctx.substTel Xu a ++ Ru) (Ctx.substTel Ξ a ++ R)
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Ty.subst (Ξ.length + 1) (Term.shiftN (Ξ.length + 1) a) B')
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) u)
        dp dq bdφ bdu hB' hTp' hTq' hpq hTφ
        (by rw [Ty.subst_subst0_comm] at hTu; exact hTu)
        (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hR2))
      rw [Ty.subst_subst0_comm]
      simpa [Term.subst] using ht
  | dirJ μ' Γ₁' Γ₂' _ k A' P p q d phi dp dq bdd bdφ hk hP _ _ hpq _ _ hadd
      hguard ihp ihq ihd ihφ =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨Xd, Xφ, rd, rφ, Yd, Yφ, hDc, hΦ, hr, hX, hY⟩ := CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hshY := hY.shape_eq
      have hshd : Ctx.shape Yd = Ctx.shape Θ := hshY.2.trans hsh
      have hshφ : Ctx.shape Yφ = Ctx.shape Θ := hshY.1.symm.trans hshd
      have hscd : Term.Scoped Yd.length a := by
        have hlenY : Yd.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hshY.2
        simpa [hlenY] using hsc
      have hscφ : Term.Scoped Yφ.length a := by
        have hlenY : Yφ.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hshY.1.symm.trans hshY.2)
        simpa [hlenY] using hsc
      obtain ⟨Rd, hRd, hTd⟩ := ihd hDc hshd hscd (fun h => hva (by omega)) hz0
      obtain ⟨Rφ, hRφ, hTφ⟩ := ihφ hΦ hshφ hscφ (fun h => hva (by omega)) hz0
      obtain ⟨R, hR1, hR2⟩ := CtxAddU.recombine hY hRd hRφ
      rw [hr] at hR1
      refine ⟨R, hR1, ?_⟩
      rw [hlen.2] at hTd
      rw [hlen.1.symm.trans hlen.2] at hTφ
      have hΓ0 : Ctx.zeroCtx (Ξ ++ ⟨r, Ax, dx⟩ :: Y) =
          Ctx.zeroCtx Ξ ++ ⟨0, Ax, dx⟩ :: Ctx.zeroCtx Y := by
        simp [Ctx.zeroCtx, Ctx.zeroify_append]
      have hsh0 : Ctx.shape (Ctx.zeroCtx Y) = Ctx.shape (Ctx.zeroCtx Θ) := by
        simpa [Ctx.shape_zeroify] using hsh
      have hsc0 : Term.Scoped (Ctx.zeroCtx Y).length a := by
        simpa [Ctx.zeroCtx, Ctx.zeroify_length] using hsc
      have hz00 : dx.pos = 0 →
          DHasType Mode.erased (Ctx.zeroCtx (Ctx.zeroCtx Θ)) a Ax dx := by
        intro hdx
        have hzero : Ctx.zeroCtx (Ctx.zeroCtx Θ) = Ctx.zeroCtx Θ :=
          Ctx.zeroify_eq_of_isZero (Ctx.zeroCtx_isZero Θ)
        rw [hzero]
        exact hz0 hdx
      obtain ⟨Rp, hRp, hTp⟩ := ihp (by simpa [hΓ] using hΓ0) hsh0 hsc0
        (fun h => by omega) hz00
      obtain ⟨Rq, hRq, hTq⟩ := ihq (by simpa [hΓ] using hΓ0) hsh0 hsc0
        (fun h => by omega) hz00
      have hRpY : Rp = Ctx.zeroCtx Y := hRp.zero_scalar
      have hRqY : Rq = Ctx.zeroCtx Y := hRq.zero_scalar
      rw [hRpY] at hTp
      rw [hRqY] at hTq
      have hzeroR : Ctx.zeroCtx R = Ctx.zeroCtx Y := by
        exact zeroify_eq_of_shape_zero (Ctx.zeroCtx_isZero Y)
          ((Ctx.shape_zeroify Y).trans hR1.shape_eq.2)
      have hctx : Ctx.substTel (Ctx.zeroCtx Ξ) a ++ Ctx.zeroCtx Y =
          Ctx.zeroCtx (Ctx.substTel Ξ a ++ R) := by
        simp [Ctx.zeroCtx, Ctx.zeroify_append, Ctx.zeroify_substTel, hzeroR]
      rw [hctx] at hTp hTq
      have hPs : Ty.Scoped (Y.length + Ξ.length + 3) P := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hP
      have hPsub := Ty.subst_wk_scoped P Y.length (Ξ.length + 2) a
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPs) hsc
      have hlenR : (Ctx.substTel Ξ a ++ R).length = Y.length + Ξ.length := by
        simp [Ctx.substTel_length, hR1.length_eq.2, Nat.add_comm]
      have hP' : Ty.Scoped ((Ctx.substTel Ξ a ++ R).length + 2)
          (Ty.subst (Ξ.length + 2) (Term.shift 0 (Term.shift 0
            (Term.shiftN Ξ.length a))) P) := by
        simpa [hlenR, Term.shiftN_succ, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hPsub
      have hguard' : bdφ ≠ ⟨0, 0⟩ →
          ¬ Ty.Occurs 0 (Ty.subst (Ξ.length + 2)
            (Term.shift 0 (Term.shift 0 (Term.shiftN Ξ.length a))) P) := by
        intro hpos
        simpa [Term.shiftN_succ, Nat.add_assoc] using
          Ty.not_occurs0_subst_shiftN P (Ξ.length + 1) a (hguard hpos)
      have hTp' := hTp
      have hTq' := hTq
      simp only [Ctx.zeroCtx, Ctx.zeroify_length] at hTp' hTq'
      rw [Ty.subst_subst2_comm] at hTd
      have hj := DHasType.dirJ μ' (Ctx.substTel Xd a ++ Rd)
        (Ctx.substTel Xφ a ++ Rφ) (Ctx.substTel Ξ a ++ R) k
        (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
        (Ty.subst (Ξ.length + 2) (Term.shift 0 (Term.shift 0
          (Term.shiftN Ξ.length a))) P)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) d)
        (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi)
        dp dq bdd bdφ hk hP' hTp' hTq' hpq hTd hTφ
        (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hR2)) hguard'
      rw [Ty.subst_subst2_comm]
      simpa [Term.subst] using hj
  | cell μ' Γ k A' p q dp dq dneg hk hA _ _ hz hfloor hpol ihp ihq =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc _ hz0
      have hzSplit : Ctx.isZero (Ξ ++ ⟨r, Ax, dx⟩ :: Y) := by simpa [hΓ] using hz
      have hzz := Ctx.isZero_append.mp hzSplit
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      obtain ⟨Rp, hRp, hTp⟩ := ihp hΓ hsh hsc (fun h => by omega) hz0
      obtain ⟨Rq, hRq, hTq⟩ := ihq hΓ hsh hsc (fun h => by omega) hz0
      have hEq : Rq = Rp := hRq.unique hRp
      subst Rq
      have hRpY : Rp = Y := hRp.zero_scalar
      refine ⟨Rp, hRp, ?_⟩
      rw [hRpY] at hTp hTq ⊢
      have hAs : Ty.Scoped (Y.length + Ξ.length + 1) A' := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hA
      have hA' : Ty.Scoped (Ctx.substTel Ξ a ++ Y).length
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A') := by
        have hs := Ty.subst_wk_scoped A' Y.length Ξ.length a hAs hsc
        simpa [Ctx.substTel_length, Nat.add_comm] using hs
      have hz' : Ctx.isZero (Ctx.substTel Ξ a ++ Y) :=
        Ctx.isZero_append.mpr ⟨Ctx.isZero_substTel hzz.1 a, hzz.2.2⟩
      simpa [Term.subst, Ty.subst] using
        DHasType.cell μ' (Ctx.substTel Ξ a ++ Y) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          dp dq dneg hk hA' hTp hTq hz' hfloor hpol
  | refl μ' Γ k A' p dp hk hA _ hz ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc _ hz0
      have hzSplit : Ctx.isZero (Ξ ++ ⟨r, Ax, dx⟩ :: Y) := by simpa [hΓ] using hz
      have hzz := Ctx.isZero_append.mp hzSplit
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      obtain ⟨R, hR, hT⟩ := ih hΓ hsh hsc (fun h => by omega) hz0
      have hRY : R = Y := hR.zero_scalar
      refine ⟨R, hR, ?_⟩
      rw [hRY] at hT ⊢
      have hAs : Ty.Scoped (Y.length + Ξ.length + 1) A' := by
        simpa [hΓ, List.length_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hA
      have hA' : Ty.Scoped (Ctx.substTel Ξ a ++ Y).length
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A') := by
        have hs := Ty.subst_wk_scoped A' Y.length Ξ.length a hAs hsc
        simpa [Ctx.substTel_length, Nat.add_comm] using hs
      have hz' : Ctx.isZero (Ctx.substTel Ξ a ++ Y) :=
        Ctx.isZero_append.mpr ⟨Ctx.isZero_substTel hzz.1 a, hzz.2.2⟩
      simpa [Term.subst, Ty.subst] using
        DHasType.refl μ' (Ctx.substTel Ξ a ++ Y) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p) dp hk hA' hT hz'
  | comp μ' Γ₁' Γ₂' _ k A' p q w phi1 phi2 bd₁ bd₂ hk _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsc1 : Term.Scoped Y1.length a := by
        have hl : Y1.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hY.shape_eq.2
        simpa [hl] using hsc
      have hsc2 : Term.Scoped Y2.length a := by
        have hl : Y2.length = Y.length := by
          simpa [Ctx.shape_length] using
            congrArg List.length (hY.shape_eq.1.symm.trans hY.shape_eq.2)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 hsc1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 hsc2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.comp μ' (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel Ξ a ++ R) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) w)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi2)
          bd₁ bd₂ hk hT1 hT2
          (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))
  | inv μ' Γ k A' p q phi bd hk hz _ ih =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc _ hz0
      have hzSplit : Ctx.isZero (Ξ ++ ⟨r, Ax, dx⟩ :: Y) := by simpa [hΓ] using hz
      have hzz := Ctx.isZero_append.mp hzSplit
      have hr0 : r = 0 := hzz.2.1
      subst hr0
      obtain ⟨R, hR, hT⟩ := ih hΓ hsh hsc (fun h => by omega) hz0
      have hRY : R = Y := hR.zero_scalar
      refine ⟨R, hR, ?_⟩
      rw [hRY] at hT ⊢
      have hz' : Ctx.isZero (Ctx.substTel Ξ a ++ Y) :=
        Ctx.isZero_append.mpr ⟨Ctx.isZero_substTel hzz.1 a, hzz.2.2⟩
      simpa [Term.subst, Ty.subst] using
        DHasType.inv μ' (Ctx.substTel Ξ a ++ Y) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi) bd hk hz' hT
  | whiskerL μ' Γ₁' Γ₂' _ k A' p q w f alpha bdF bdA _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsc1 : Term.Scoped Y1.length a := by
        have hl : Y1.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hY.shape_eq.2
        simpa [hl] using hsc
      have hsc2 : Term.Scoped Y2.length a := by
        have hl : Y2.length = Y.length := by
          simpa [Ctx.shape_length] using
            congrArg List.length (hY.shape_eq.1.symm.trans hY.shape_eq.2)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 hsc1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 hsc2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.whiskerL μ' (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel Ξ a ++ R) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) w)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) f)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) alpha)
          bdF bdA hT1 hT2 (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))
  | whiskerR μ' Γ₁' Γ₂' _ k A' p q w alpha f bdA bdF _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsc1 : Term.Scoped Y1.length a := by
        have hl : Y1.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hY.shape_eq.2
        simpa [hl] using hsc
      have hsc2 : Term.Scoped Y2.length a := by
        have hl : Y2.length = Y.length := by
          simpa [Ctx.shape_length] using
            congrArg List.length (hY.shape_eq.1.symm.trans hY.shape_eq.2)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 hsc1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 hsc2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.whiskerR μ' (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel Ξ a ++ R) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) w)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) alpha)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) f)
          bdA bdF hT1 hT2 (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))
  | hcomp2 μ' Γ₁' Γ₂' _ A' B' p1 q1 p2 q2 alpha psi bd₁ bd₂ _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hlen := hX.length_eq
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsc1 : Term.Scoped Y1.length a := by
        have hl : Y1.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length hY.shape_eq.2
        simpa [hl] using hsc
      have hsc2 : Term.Scoped Y2.length a := by
        have hl : Y2.length = Y.length := by
          simpa [Ctx.shape_length] using
            congrArg List.length (hY.shape_eq.1.symm.trans hY.shape_eq.2)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 hsc1 (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 hsc2 (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.hcomp2 μ' (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel Ξ a ++ R)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) alpha)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) psi)
          bd₁ bd₂ hT1 hT2 (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))
  | assocCell μ' Γ₁' Γ₂' Γ₃' Γ₁₂ _ k A' p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3
      _ _ _ h12 h123 ih1 ih2 ih3 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU3 : CtxAddU 1 Γ₁₂ Γ₃' _ := CtxAdd.iff.mp h123
      rw [hΓ] at hU3
      obtain ⟨X12, X3, r12, r3, Y12, Y3, h12c, h3c, hr3, hX3, hY3⟩ :=
        CtxAddU.append_inv hU3
      have hU12 : CtxAddU 1 Γ₁' Γ₂' Γ₁₂ := CtxAdd.iff.mp h12
      rw [h12c] at hU12
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr12, hX12, hY12⟩ :=
        CtxAddU.append_inv hU12
      have hsh12 : Ctx.shape Y12 = Ctx.shape Θ := hY3.shape_eq.2.trans hsh
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY12.shape_eq.2.trans hsh12
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY12.shape_eq.1.symm.trans (hY12.shape_eq.2.trans hsh12)
      have hsh3 : Ctx.shape Y3 = Ctx.shape Θ :=
        hY3.shape_eq.1.symm.trans (hY3.shape_eq.2.trans hsh)
      have hsci {Z : Ctx} (hz : Ctx.shape Z = Ctx.shape Θ) : Term.Scoped Z.length a := by
        have hl : Z.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hz.trans hsh.symm)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 (hsci hsh1) (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 (hsci hsh2) (fun h => hva (by omega)) hz0
      obtain ⟨R3, hR3, hT3⟩ := ih3 h3c hsh3 (hsci hsh3) (fun h => hva (by omega)) hz0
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
      simpa [Term.subst, Ty.subst] using
        DHasType.assocCell μ'
          (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel X3 a ++ R3) (Ctx.substTel X12 a ++ R12)
          (Ctx.substTel Ξ a ++ R) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p3)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p4)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi3)
          bd1 bd2 bd3 hT1 hT2 hT3
          (CtxAdd.iff.mpr (CtxAddU.append (hX12.substTel a) hR12b))
          (CtxAdd.iff.mpr (CtxAddU.append (hX3.substTel a) hRb))
  | interchangeCell μ' Γ₁' Γ₂' Γ₃' Γ₄' Γ₁₂ Γ₁₂₃ _ A' B'
      p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 bda1 bda2 bdb1 bdb2
      _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU4 : CtxAddU 1 Γ₁₂₃ Γ₄' _ := CtxAdd.iff.mp h4
      rw [hΓ] at hU4
      obtain ⟨X123, X4, r123, r4, Y123, Y4, h123c, h4c, hr4, hX4, hY4⟩ :=
        CtxAddU.append_inv hU4
      have hU3 : CtxAddU 1 Γ₁₂ Γ₃' Γ₁₂₃ := CtxAdd.iff.mp h123
      rw [h123c] at hU3
      obtain ⟨X12, X3, r12, r3, Y12, Y3, h12c, h3c, hr3, hX3, hY3⟩ :=
        CtxAddU.append_inv hU3
      have hU2 : CtxAddU 1 Γ₁' Γ₂' Γ₁₂ := CtxAdd.iff.mp h12
      rw [h12c] at hU2
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr2, hX2, hY2⟩ :=
        CtxAddU.append_inv hU2
      have hsh123 : Ctx.shape Y123 = Ctx.shape Θ := hY4.shape_eq.2.trans hsh
      have hsh12 : Ctx.shape Y12 = Ctx.shape Θ := hY3.shape_eq.2.trans hsh123
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY2.shape_eq.2.trans hsh12
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY2.shape_eq.1.symm.trans (hY2.shape_eq.2.trans hsh12)
      have hsh3 : Ctx.shape Y3 = Ctx.shape Θ :=
        hY3.shape_eq.1.symm.trans (hY3.shape_eq.2.trans hsh123)
      have hsh4 : Ctx.shape Y4 = Ctx.shape Θ :=
        hY4.shape_eq.1.symm.trans (hY4.shape_eq.2.trans hsh)
      have hsci {Z : Ctx} (hz : Ctx.shape Z = Ctx.shape Θ) : Term.Scoped Z.length a := by
        have hl : Z.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hz.trans hsh.symm)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 (hsci hsh1) (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 (hsci hsh2) (fun h => hva (by omega)) hz0
      obtain ⟨R3, hR3, hT3⟩ := ih3 h3c hsh3 (hsci hsh3) (fun h => hva (by omega)) hz0
      obtain ⟨R4, hR4, hT4⟩ := ih4 h4c hsh4 (hsci hsh4) (fun h => hva (by omega)) hz0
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
      simpa [Term.subst, Ty.subst] using
        DHasType.interchangeCell μ'
          (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel X3 a ++ R3) (Ctx.substTel X4 a ++ R4)
          (Ctx.substTel X12 a ++ R12) (Ctx.substTel X123 a ++ R123)
          (Ctx.substTel Ξ a ++ R)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) w1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) w2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) a1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) a2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) b1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) b2)
          bda1 bda2 bdb1 bdb2 hT1 hT2 hT3 hT4
          (CtxAdd.iff.mpr (CtxAddU.append (hX2.substTel a) hR12b))
          (CtxAdd.iff.mpr (CtxAddU.append (hX3.substTel a) hR123b))
          (CtxAdd.iff.mpr (CtxAddU.append (hX4.substTel a) hRb))
  | pentagonCell μ' Γ₁' Γ₂' Γ₃' Γ₄' Γ₁₂ Γ₁₂₃ _ k A'
      p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 bd1 bd2 bd3 bd4
      _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU4 : CtxAddU 1 Γ₁₂₃ Γ₄' _ := CtxAdd.iff.mp h4
      rw [hΓ] at hU4
      obtain ⟨X123, X4, r123, r4, Y123, Y4, h123c, h4c, hr4, hX4, hY4⟩ :=
        CtxAddU.append_inv hU4
      have hU3 : CtxAddU 1 Γ₁₂ Γ₃' Γ₁₂₃ := CtxAdd.iff.mp h123
      rw [h123c] at hU3
      obtain ⟨X12, X3, r12, r3, Y12, Y3, h12c, h3c, hr3, hX3, hY3⟩ :=
        CtxAddU.append_inv hU3
      have hU2 : CtxAddU 1 Γ₁' Γ₂' Γ₁₂ := CtxAdd.iff.mp h12
      rw [h12c] at hU2
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr2, hX2, hY2⟩ :=
        CtxAddU.append_inv hU2
      have hsh123 : Ctx.shape Y123 = Ctx.shape Θ := hY4.shape_eq.2.trans hsh
      have hsh12 : Ctx.shape Y12 = Ctx.shape Θ := hY3.shape_eq.2.trans hsh123
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY2.shape_eq.2.trans hsh12
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY2.shape_eq.1.symm.trans (hY2.shape_eq.2.trans hsh12)
      have hsh3 : Ctx.shape Y3 = Ctx.shape Θ :=
        hY3.shape_eq.1.symm.trans (hY3.shape_eq.2.trans hsh123)
      have hsh4 : Ctx.shape Y4 = Ctx.shape Θ :=
        hY4.shape_eq.1.symm.trans (hY4.shape_eq.2.trans hsh)
      have hsci {Z : Ctx} (hz : Ctx.shape Z = Ctx.shape Θ) : Term.Scoped Z.length a := by
        have hl : Z.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hz.trans hsh.symm)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 (hsci hsh1) (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 (hsci hsh2) (fun h => hva (by omega)) hz0
      obtain ⟨R3, hR3, hT3⟩ := ih3 h3c hsh3 (hsci hsh3) (fun h => hva (by omega)) hz0
      obtain ⟨R4, hR4, hT4⟩ := ih4 h4c hsh4 (hsci hsh4) (fun h => hva (by omega)) hz0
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
      simpa [Term.subst, Ty.subst] using
        DHasType.pentagonCell μ'
          (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel X3 a ++ R3) (Ctx.substTel X4 a ++ R4)
          (Ctx.substTel X12 a ++ R12) (Ctx.substTel X123 a ++ R123)
          (Ctx.substTel Ξ a ++ R) k
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p3)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p4)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p5)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi3)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) phi4)
          bd1 bd2 bd3 bd4 hT1 hT2 hT3 hT4
          (CtxAdd.iff.mpr (CtxAddU.append (hX2.substTel a) hR12b))
          (CtxAdd.iff.mpr (CtxAddU.append (hX3.substTel a) hR123b))
          (CtxAdd.iff.mpr (CtxAddU.append (hX4.substTel a) hRb))
  | diamond3 μ' Γ₁' Γ₂' _ A' p q sL sR bd₁ bd₂ _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsci {Z : Ctx} (hz : Ctx.shape Z = Ctx.shape Θ) : Term.Scoped Z.length a := by
        have hl : Z.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hz.trans hsh.symm)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 (hsci hsh1) (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 (hsci hsh2) (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      have hlen := hX.length_eq
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.diamond3 μ' (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel Ξ a ++ R)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) sL)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) sR)
          bd₁ bd₂ hT1 hT2 (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))
  | zamolodchikovCell μ' Γ₁' Γ₂' _ A' p q sL sR bd₁ bd₂ _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsci {Z : Ctx} (hz : Ctx.shape Z = Ctx.shape Θ) : Term.Scoped Z.length a := by
        have hl : Z.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hz.trans hsh.symm)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 (hsci hsh1) (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 (hsci hsh2) (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      have hlen := hX.length_eq
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.zamolodchikovCell μ'
          (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2) (Ctx.substTel Ξ a ++ R)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) sL)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) sR)
          bd₁ bd₂ hT1 hT2 (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))
  | graySwap μ' Γ₁' Γ₂' _ A' B' p1 q1 p2 q2 psi1 psi2 bd₁ bd₂ _ _ hadd ih1 ih2 =>
      intro Ξ Y Θ r Ax dx a hΓ hsh hsc hva hz0
      have hU : CtxAddU 1 Γ₁' Γ₂' _ := CtxAdd.iff.mp hadd
      rw [hΓ] at hU
      obtain ⟨X1, X2, r1, r2, Y1, Y2, h1c, h2c, hr, hX, hY⟩ :=
        CtxAddU.append_inv hU
      have hsh1 : Ctx.shape Y1 = Ctx.shape Θ := hY.shape_eq.2.trans hsh
      have hsh2 : Ctx.shape Y2 = Ctx.shape Θ :=
        hY.shape_eq.1.symm.trans (hY.shape_eq.2.trans hsh)
      have hsci {Z : Ctx} (hz : Ctx.shape Z = Ctx.shape Θ) : Term.Scoped Z.length a := by
        have hl : Z.length = Y.length := by
          simpa [Ctx.shape_length] using congrArg List.length (hz.trans hsh.symm)
        simpa [hl] using hsc
      obtain ⟨R1, hR1, hT1⟩ := ih1 h1c hsh1 (hsci hsh1) (fun h => hva (by omega)) hz0
      obtain ⟨R2, hR2, hT2⟩ := ih2 h2c hsh2 (hsci hsh2) (fun h => hva (by omega)) hz0
      obtain ⟨R, hRa, hRb⟩ := CtxAddU.recombine hY hR1 hR2
      rw [hr] at hRa
      refine ⟨R, hRa, ?_⟩
      have hlen := hX.length_eq
      rw [hlen.2] at hT1
      rw [hlen.1.symm.trans hlen.2] at hT2
      simpa [Term.subst, Ty.subst] using
        DHasType.graySwap μ' (Ctx.substTel X1 a ++ R1) (Ctx.substTel X2 a ++ R2)
          (Ctx.substTel Ξ a ++ R)
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) A')
          (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B')
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) p2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) q2)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) psi1)
          (Term.subst Ξ.length (Term.shiftN Ξ.length a) psi2)
          bd₁ bd₂ hT1 hT2 (CtxAdd.iff.mpr (CtxAddU.append (hX.substTel a) hRb))

/--
Graded open substitution for `DHasType`. The degree `D` is unchanged.
Instantiating `D` with `d₂ + r * d₁` is the binder-degree form.
-/
theorem dsubst_typing_open_at {μ : Mode} {Ξ Y Θ Γ : Ctx} {r : Nat} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (ht : DHasType μ (Ξ ++ ⟨r, A, d₁⟩ :: Y) t B D)
    (ha : DHasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    DHasType μ (Ctx.substTel Ξ a ++ Γ)
      (Term.subst Ξ.length (Term.shiftN Ξ.length a) t)
      (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B) D := by
  have hU := CtxAddMul.iff.mp hadd
  have hsh : Ctx.shape Y = Ctx.shape Θ := by
    simpa [Ctx.shape_smul] using hU.shape_eq.1
  have hsc : Term.Scoped Y.length a := by
    have hs := DHasType.tm_scoped ha
    have hlen : Θ.length = Y.length := by
      simpa [Ctx.shape_length] using congrArg List.length hsh.symm
    simpa [hlen] using hs
  obtain ⟨Γres, hRes, hT⟩ := dsubst_core ht rfl hsh hsc (fun _ => ha) ha0
  have hEq : Γ = Γres := hU.unique hRes
  simpa [hEq] using hT

/-- One-binder substitution. -/
theorem dsubst_typing {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (ht : DHasType μ (⟨r, A, d₁⟩ :: Y) t B D)
    (ha : DHasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    DHasType μ Γ (Term.subst0 a t) (Ty.subst0 a B) D := by
  simpa [Ctx.substTel, Term.shiftN_zero, Term.subst0, Ty.subst0] using
    dsubst_typing_open_at (Ξ := []) ht ha ha0 hadd

/-- Erased binder. The payload must be scoped at `|Y|` even though its runtime typing is absent. -/
theorem dsubst_typing_zero {μ : Mode} {Y Θ Γ : Ctx} {A B : Ty}
    {t a : Term} {d₁ D : Bidegree}
    (ht : DHasType μ (⟨0, A, d₁⟩ :: Y) t B D)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ 0)
    (hsc : Term.Scoped Y.length a) :
    DHasType μ Γ (Term.subst0 a t) (Ty.subst0 a B) D := by
  have hU := CtxAddMul.iff.mp hadd
  have hsh : Ctx.shape Y = Ctx.shape Θ := by
    simpa [Ctx.shape_smul] using hU.shape_eq.1
  obtain ⟨Γres, hRes, hT⟩ :=
    dsubst_core (Ξ := []) ht rfl hsh hsc (fun h => absurd h (by omega)) ha0
  have hEq : Γ = Γres := hU.unique hRes
  simpa [Ctx.substTel, Term.shiftN_zero, Term.subst0, Ty.subst0, hEq] using hT

end QCDTT
