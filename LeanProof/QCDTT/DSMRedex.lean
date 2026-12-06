/-
  Redex-level subject migration (restricted to the paper's `thm:sm-typing` (i)
  with `r ≥ 1` and `Δ₀ = 0`, plus the unconditional `r = 0` case).

  * `app_inv_gen`: inversion of a derivable `app r da (lam r bd1 A b) a`
    (cases: the `app` constructor and `weaken0`).
  * `redex_subject_migration`: a derivable redex contracts to a derivable reduct at the
    migrated bidegree, using the existing `subject_migration_typing` and the paper's
    erased-typing premise `hA0` for `d₁⁺ = 0`.
-/
import LeanProof.QCDTT.DReduction
import LeanProof.QCDTT.DWeakenMain

namespace QCDTT
namespace SMRedex

theorem zeroify_ctxAdd {Γ₁ Γ₂ Γ : Ctx} (h : CtxAdd Γ₁ Γ₂ Γ) :
    Ctx.zeroify Γ₂ = Ctx.zeroify Γ := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [Ctx.zeroify_cons, ih]

theorem zeroify_smul (r : Nat) : ∀ Γ : Ctx, Ctx.zeroify (Ctx.smul r Γ) = Ctx.zeroify Γ
  | [] => rfl
  | ⟨er, eA, ed⟩ :: Γ => by
      simp [Ctx.smul_cons, Ctx.zeroify_cons, zeroify_smul r Γ]

/-- The argument context of a split has the same zeroed context as the whole. -/
theorem zeroCtx_of_ctxAddMul {Γ₁ Γ₂ Γ : Ctx} {r : Nat} (h : CtxAddMul Γ₁ Γ₂ Γ r) :
    Ctx.zeroCtx Γ₂ = Ctx.zeroCtx Γ := by
  show Ctx.zeroify Γ₂ = Ctx.zeroify Γ
  rw [← zeroify_smul r Γ₂]
  exact zeroify_ctxAdd h

/-- A shifted term equal to `app r da (lam r bd1 A b) a` comes from such an `app`. -/
theorem shift0_eq_app (t : Term) (r : Nat) (da bd1 : Bidegree) (A : Ty) (b a : Term)
    (h : Term.shift 0 t = .app r da (.lam r bd1 A b) a) :
    ∃ A₀ t₀ a₀, t = .app r da (.lam r bd1 A₀ t₀) a₀ ∧ A = Ty.shift 0 A₀ ∧
      b = Term.shift 1 t₀ ∧ a = Term.shift 0 a₀ := by
  cases t
  case app r' da' f' a' =>
      simp only [Term.shift] at h
      obtain ⟨h1, h2, h3, h4⟩ := Term.app.inj h
      obtain ⟨A₀, t₀, hf, hA, hb⟩ := WeakenAt.shift0_eq_lam f' r bd1 A b h3
      subst hf
      exact ⟨A₀, t₀, a', by rw [h1, h2], hA, hb, h4.symm⟩
  all_goals simp [Term.shift] at h

/-- Inversion of a derivable `app r da (lam r bd1 A b) a`. -/
theorem app_inv_gen {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) :
    ∀ (r : Nat) (da bd1 : Bidegree) (A : Ty) (b a : Term),
      t = Term.app r da (Term.lam r bd1 A b) a →
      ∃ Γ₁ Γ₂ B d₁ d₂ Δ, CtxAddMul Γ₁ Γ₂ Γ r ∧ T = Ty.subst0 a B ∧
        da = Bidegree.shift Δ d₁ ∧ d = d₂ + rhat r * da + Bidegree.onePos ∧
        DHasType μ Γ₁ (Term.lam r bd1 A b) (Ty.pi r d₁ A B) d₂ ∧
        DHasType (piArgMode μ r) Γ₂ a A da ∧
        (r = 0 → Ctx.isZero Γ₂) ∧ Δ ≤ d₁.pos ∧ (1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) := by
  induction h
  case app μ Γ₁ Γ₂ Γ r A B f a' d₁ d₂ Δ hf ha hadd hz hΔ hocc ihf iha =>
      intro r' da bd1 A' b a heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Term.app.inj heq
      obtain ⟨B', hpi, -, -⟩ := WeakenAt.lam_inversion hf
      obtain ⟨-, hd, hA, -⟩ := Ty.pi.inj hpi
      subst hd
      subst hA
      exact ⟨Γ₁, Γ₂, B, d₁, d₂, Δ, hadd, rfl, rfl, rfl, hf, ha, hz, hΔ, hocc⟩
  case weaken0 μ Γ' B dB t t' A d hB hsub heq ih =>
      intro r da bd1 A' b a hcase
      subst heq
      obtain ⟨A₀, t₀, a₀, ht, hA, hb, ha⟩ := shift0_eq_app t r da bd1 A' b a hcase
      subst hA hb ha
      obtain ⟨Γ₁, Γ₂, B₁, d₁, d₂, Δ, hadd, hT, hda, hd, hf, ha', hz, hΔ, hocc⟩ :=
        ih r da bd1 A₀ t₀ a₀ ht
      have hlen1 : Γ₁.length = Γ'.length := (WeakenAt.CtxAdd.length_eq' hadd).1
      have hlen2 : Γ₂.length = Γ'.length := by
        have h2 := (WeakenAt.CtxAdd.length_eq' hadd).2
        rw [WeakenAt.smul_length] at h2
        exact h2
      have hB1 : Ty.Scoped Γ₁.length B := by rw [hlen1]; exact hB
      have hB2 : Ty.Scoped Γ₂.length B := by rw [hlen2]; exact hB
      refine ⟨⟨0, B, dB⟩ :: Γ₁, ⟨0, B, dB⟩ :: Γ₂, Ty.shift 1 B₁, d₁, d₂, Δ, ?_, ?_, hda, hd,
        ?_, ?_, ?_, hΔ, ?_⟩
      · unfold CtxAddMul at hadd ⊢
        simp only [Ctx.smul_cons, Nat.mul_zero]
        exact CtxAdd.cons hadd
      · rw [hT]
        exact WeakenAt.shift_subst0_comm 0 a₀ B₁
      · exact DHasType.weaken0 μ Γ₁ B dB _ _ _ d₂ hB1 hf rfl
      · exact DHasType.weaken0 (piArgMode μ r) Γ₂ B dB a₀ (Term.shift 0 a₀) A₀ da hB2 ha' rfl
      · intro h0
        exact ⟨rfl, hz h0⟩
      · intro h1
        show ¬ (Ty.occurs 0 (Ty.shift 1 B₁) = true)
        rw [Ty.occurs_shift, if_pos (by omega)]
        exact hocc h1
  all_goals
    intro r da bd1 A b a heq
    cases heq

end SMRedex

open SMRedex in
/-- **Redex subject migration (paper `thm:sm-typing` (i), `r ≥ 1`, `Δ₀ = 0`).**
A derivable redex `(λ_{r,bd1} A. t) @_r a` at degree `d` contracts to
`⊛ (t[a/x])` of the same type `T`, at the migrated degree `𝒮_{Δ_β}(d)`. The erased-typing
premise `hA0` is the paper's requirement for `d₁⁺ = 0` (`zeroCtx Γ₂ = zeroCtx Γ`). -/
theorem DHasType.redex_subject_migration {μ : Mode} {Γ : Ctx} {r : Nat} {bd1 : Bidegree}
    {A : Ty} {t a : Term} {T : Ty} {d : Bidegree}
    (hr : 1 ≤ r)
    (ht : DHasType μ Γ (.app r bd1 (.lam r bd1 A t) a) T d)
    (hA0 : bd1.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Γ) a A bd1) :
    DHasType μ Γ (.tick (tickAmount r bd1) (Term.subst0 a t)) T
      (Bidegree.shift (deltaBeta r bd1) d) := by
  obtain ⟨Γ₁, Γ₂, B, d₁, d₂, Δ, hadd, hT, hda, hd, hf, ha, hz, hΔ, hocc⟩ :=
    app_inv_gen ht r bd1 bd1 A t a rfl
  obtain ⟨B₁, hpi, hbody, -⟩ := WeakenAt.lam_inversion hf
  obtain ⟨-, hd1, -, hB⟩ := Ty.pi.inj hpi
  subst hd1
  subst hB
  have hΔ0 : Δ = 0 := by
    have h := congrArg (fun x : Bidegree => x.neg) hda
    simp only [Bidegree.shift_def] at h
    omega
  subst hΔ0
  rw [piArgMode_of_pos hr] at ha
  have hz0 := zeroCtx_of_ctxAddMul hadd
  have hmain := DHasType.subject_migration_typing hbody ha
    (fun h0 => by rw [hz0]; exact hA0 h0) hadd
  rw [hT, hd]
  exact hmain

/-- **Redex subject migration, `r = 0` (paper `thm:sm-typing` (i), erased argument).**
No premise is needed: the `app` rule already types the argument in erased mode at
`shift Δ d₁`, and `Δ ≤ d₁⁺` forces `Δ = 0` whenever `d₁⁺ = 0`, so the erased-typing premise
`ha0` of the substitution lemma is derived from the redex itself. The binder multiplicity is
zero, so the body is substituted by `dsubst_typing_zero`. -/
theorem DHasType.redex_subject_migration_zero {μ : Mode} {Γ : Ctx} {bd1 da : Bidegree}
    {A : Ty} {t a : Term} {T : Ty} {d : Bidegree}
    (ht : DHasType μ Γ (.app 0 da (.lam 0 bd1 A t) a) T d) :
    DHasType μ Γ (.tick (tickAmount 0 da) (Term.subst0 a t)) T
      (Bidegree.shift (deltaBeta 0 da) d) := by
  obtain ⟨Γ₁, Γ₂, B, d₁, d₂, Δ, hadd, hT, hda, hd, hf, ha, hz, hΔ, -⟩ :=
    SMRedex.app_inv_gen ht 0 da bd1 A t a rfl
  obtain ⟨B₁, hpi, hbody, -⟩ := WeakenAt.lam_inversion hf
  obtain ⟨-, hd1, -, hB⟩ := Ty.pi.inj hpi
  subst hd1
  subst hB
  have ha' : DHasType Mode.erased Γ₂ a A da := ha
  have hlen : Γ₁.length = Γ₂.length := by
    have h1 := (WeakenAt.CtxAdd.length_eq' hadd).1
    have h2 := (WeakenAt.CtxAdd.length_eq' hadd).2
    rw [WeakenAt.smul_length] at h2
    omega
  -- erased-typing premise of the substitution lemma, derived from the redex itself
  have ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Γ₂) a A d₁ := by
    intro h0
    have hΔ0 : Δ = 0 := by omega
    have hda0 : da = d₁ := by rw [hda, hΔ0, Bidegree.shift_zero]
    have hz' : Ctx.zeroCtx Γ₂ = Γ₂ := Ctx.zeroify_eq_of_isZero (hz rfl)
    rw [hz', ← hda0]
    exact ha'
  have hsc : Term.Scoped Γ₁.length a := by
    rw [hlen]
    exact DHasType.tm_scoped ha'
  have hmid := dsubst_typing_zero hbody ha0 hadd hsc
  have z : ∀ x : Bidegree, d₂ + (0 : Nat) * x = d₂ := fun x => by
    rw [Bidegree.smul_zero_left, Bidegree.add_zero]
  rw [z] at hmid
  have hfin : DHasType μ Γ (Term.subst0 a t) (Ty.subst0 a B) (d₂ + (0 : Nat) * da) := by
    rw [z]
    exact hmid
  have key := DHasType.beta_contract (r := 0) (d₁ := da) (d₂ := d₂) hfin
  rw [hT, hd]
  exact key

end QCDTT
