/-
  Type formation `Γ ⊢ A type_ℓ` for `DHasType` (paper `def:judgments`, `rem:type-formation`,
  `def:pi-level`, `Hom-Type`, `I-Path-Type`).

  * `DIsType`: the judgment. Universes are read predicatively (`𝒰_ℓ : type_{ℓ+1}`); the paper
    lists universes among the type formers but fixes no level rule for them.
  * `DIsType.ty_scoped`: type formation implies the `Ty.Scoped` premises used by `DHasType`.
  * `DIsType.hom_inv`, `DIsType.pi_inv`, `DIsType.pi_level_gt_dom` (`lem:no-omega` Step 2).
  * Stability under zero-weakening (`DIsType.weaken`) and substitution (`DIsType.subst_gen`,
    `DIsType.subst0`), the only properties the metatheory uses (`rem:type-formation`).
  * `leftUnitor_of_homType` / `rightUnitor_of_homType`: `lem:aux-gps-unitors` Steps 4–5, with the
    endpoint typings read off `Hom-Type`.
  * `DHasType.no_self_app`: `lem:no-omega` Step 3, `x @_r x` is untypable.
-/
import LeanProof.QCDTT.DSMRedex
import LeanProof.QCDTT.DDerived

namespace QCDTT

/-- Type formation. -/
inductive DIsType : Ctx → Ty → Nat → Prop where
  | univ (Γ : Ctx) (ℓ : Nat) : DIsType Γ (.univ ℓ) (ℓ + 1)
  | base (Γ : Ctx) (ℓ : Nat) : DIsType Γ (.base ℓ) ℓ
  | pi (Γ : Ctx) (r : Nat) (d₁ : Bidegree) (A B : Ty) (ℓ₁ ℓ₂ : Nat) :
      DIsType Γ A ℓ₁ →
      DIsType (⟨0, A, d₁⟩ :: Ctx.zeroCtx Γ) B ℓ₂ →
      DIsType Γ (.pi r d₁ A B) (rhat r * ℓ₁ + ℓ₂ + 1)
  | tensor (Γ : Ctx) (A B : Ty) (ℓ₁ ℓ₂ : Nat) :
      DIsType Γ A ℓ₁ →
      DIsType Γ B ℓ₂ →
      DIsType Γ (.tensor A B) (ℓ₁ + ℓ₂)
  | iPath (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 : Term) (ℓ : Nat) (bd0 bd1 : Bidegree) :
      DIsType Γ A ℓ →
      DHasType Mode.erased (Ctx.zeroCtx Γ) t0 A bd0 →
      DHasType Mode.erased (Ctx.zeroCtx Γ) t1 A bd1 →
      DIsType Γ (.iPath Δ A t0 t1) ℓ
  | hom (Γ : Ctx) (k : Nat) (A : Ty) (p q : Term) (ℓ dp dq : Nat) :
      1 ≤ k →
      DIsType Γ A ℓ →
      DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
      DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ →
      DIsType Γ (.hom k A p q) ℓ

namespace TypeForm

theorem zeroCtx_append (X Y : Ctx) :
    Ctx.zeroCtx (X ++ Y) = Ctx.zeroCtx X ++ Ctx.zeroCtx Y := by
  simp [Ctx.zeroCtx, Ctx.zeroify]

theorem zeroCtx_zeroCtx (Γ : Ctx) : Ctx.zeroCtx (Ctx.zeroCtx Γ) = Ctx.zeroCtx Γ := by
  simp [Ctx.zeroCtx, Ctx.zeroify, List.map_map, Function.comp_def]

theorem substTel_zeroify (a : Term) : ∀ Ξ : Ctx,
    Ctx.substTel (Ctx.zeroify Ξ) a = Ctx.zeroify (Ctx.substTel Ξ a)
  | [] => rfl
  | ⟨er, eA, ed⟩ :: Ξ => by
      have hl : (Ctx.zeroify Ξ).length = Ξ.length := by simp [Ctx.zeroify]
      simp only [Ctx.zeroify_cons, Ctx.substTel, hl, substTel_zeroify a Ξ]

theorem ctxAddU_zero_eq {Y Θ Γ : Ctx} (h : CtxAddU 0 Y Θ Γ) : Γ = Y := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [ih]

theorem zeroify_ctxAdd_left {Γ₁ Γ₂ Γ : Ctx} (h : CtxAdd Γ₁ Γ₂ Γ) :
    Ctx.zeroify Γ₁ = Ctx.zeroify Γ := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [Ctx.zeroify_cons, ih]

end TypeForm

namespace DIsType

open TypeForm

theorem ty_scoped {Γ : Ctx} {A : Ty} {ℓ : Nat} (h : DIsType Γ A ℓ) : Ty.Scoped Γ.length A := by
  induction h with
  | univ => simp [Ty.Scoped]
  | base => simp [Ty.Scoped]
  | pi Γ r d₁ A B ℓ₁ ℓ₂ _ _ ihA ihB =>
      simp only [Ty.Scoped]
      refine ⟨ihA, ?_⟩
      simpa [WeakenAt.zeroCtx_length] using ihB
  | tensor _ _ _ _ _ _ _ ihA ihB =>
      simp only [Ty.Scoped]
      exact ⟨ihA, ihB⟩
  | iPath Γ Δ A t0 t1 ℓ bd0 bd1 _ h0 h1 ihA =>
      have s0 := DHasType.tm_scoped h0
      have s1 := DHasType.tm_scoped h1
      rw [WeakenAt.zeroCtx_length] at s0 s1
      simp only [Ty.Scoped]
      exact ⟨ihA, s0, s1⟩
  | hom Γ k A p q ℓ dp dq _ _ hp hq ihA =>
      have s0 := DHasType.tm_scoped hp
      have s1 := DHasType.tm_scoped hq
      rw [WeakenAt.zeroCtx_length] at s0 s1
      simp only [Ty.Scoped]
      exact ⟨ihA, s0, s1⟩

/-- Type formation only depends on the zeroed context. -/
theorem congr_zero {Γ : Ctx} {A : Ty} {ℓ : Nat} (h : DIsType Γ A ℓ) :
    ∀ Γ' : Ctx, Ctx.zeroCtx Γ' = Ctx.zeroCtx Γ → DIsType Γ' A ℓ := by
  induction h with
  | univ => intro Γ' _; exact DIsType.univ _ _
  | base => intro Γ' _; exact DIsType.base _ _
  | pi Γ r d₁ A B ℓ₁ ℓ₂ _ hB ihA _ =>
      intro Γ' hz
      refine DIsType.pi _ r d₁ A B ℓ₁ ℓ₂ (ihA Γ' hz) ?_
      rw [hz]
      exact hB
  | tensor Γ A B ℓ₁ ℓ₂ _ _ ihA ihB =>
      intro Γ' hz
      exact DIsType.tensor _ A B ℓ₁ ℓ₂ (ihA Γ' hz) (ihB Γ' hz)
  | iPath Γ Δ A t0 t1 ℓ bd0 bd1 _ h0 h1 ihA =>
      intro Γ' hz
      refine DIsType.iPath _ Δ A t0 t1 ℓ bd0 bd1 (ihA Γ' hz) ?_ ?_
      · rw [hz]; exact h0
      · rw [hz]; exact h1
  | hom Γ k A p q ℓ dp dq hk _ hp hq ihA =>
      intro Γ' hz
      refine DIsType.hom _ k A p q ℓ dp dq hk (ihA Γ' hz) ?_ ?_
      · rw [hz]; exact hp
      · rw [hz]; exact hq

/-- `Hom-Type` inversion: a well-formed `Hom` has a well-formed carrier and crystal endpoints. -/
theorem hom_inv {Γ : Ctx} {k : Nat} {A : Ty} {p q : Term} {ℓ : Nat}
    (h : DIsType Γ (.hom k A p q) ℓ) :
    1 ≤ k ∧ DIsType Γ A ℓ ∧
      (∃ dp, DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩) ∧
      (∃ dq, DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩) := by
  cases h with
  | hom _ _ _ _ _ _ dp dq hk hA hp hq => exact ⟨hk, hA, ⟨dp, hp⟩, ⟨dq, hq⟩⟩

theorem pi_inv {Γ : Ctx} {r : Nat} {d₁ : Bidegree} {A B : Ty} {ℓ : Nat}
    (h : DIsType Γ (.pi r d₁ A B) ℓ) :
    ∃ ℓ₁ ℓ₂, ℓ = rhat r * ℓ₁ + ℓ₂ + 1 ∧ DIsType Γ A ℓ₁ ∧
      DIsType (⟨0, A, d₁⟩ :: Ctx.zeroCtx Γ) B ℓ₂ := by
  cases h with
  | pi _ _ _ _ _ ℓ₁ ℓ₂ hA hB => exact ⟨ℓ₁, ℓ₂, rfl, hA, hB⟩

/-- `lem:no-omega` Step 2: a `Π`-type lies strictly above the level of its domain. -/
theorem pi_level_gt_dom {Γ : Ctx} {r : Nat} {d₁ : Bidegree} {A B : Ty} {ℓ : Nat}
    (h : DIsType Γ (.pi r d₁ A B) ℓ) : ∃ ℓ₁, DIsType Γ A ℓ₁ ∧ ℓ₁ < ℓ := by
  obtain ⟨ℓ₁, ℓ₂, rfl, hA, _⟩ := pi_inv h
  refine ⟨ℓ₁, hA, ?_⟩
  have hr : 1 ≤ rhat r := rhat_ge_one r
  have : ℓ₁ ≤ rhat r * ℓ₁ := Nat.le_mul_of_pos_left ℓ₁ hr
  omega

/-- Stability under zero-weakening at any depth `k`. -/
theorem weaken {Γ : Ctx} {A : Ty} {ℓ : Nat} (h : DIsType Γ A ℓ) :
    ∀ (k : Nat) (e : CtxEntry), k ≤ Γ.length → e.r = 0 →
      Ty.Scoped (Γ.length - k) e.A →
      DIsType (WeakenAt.insAt k e Γ) (Ty.shift k A) ℓ := by
  induction h with
  | univ => intro k e _ _ _; exact DIsType.univ _ _
  | base => intro k e _ _ _; exact DIsType.base _ _
  | pi Γ r d₁ A B ℓ₁ ℓ₂ _ _ ihA ihB =>
      intro k e hk he hs
      have h1 := ihA k e hk he hs
      have hk' : k + 1 ≤ (⟨0, A, d₁⟩ :: Ctx.zeroCtx Γ : Ctx).length := by
        simp [WeakenAt.zeroCtx_length]; omega
      have hs' : Ty.Scoped ((⟨0, A, d₁⟩ :: Ctx.zeroCtx Γ : Ctx).length - (k + 1)) e.A := by
        simpa [WeakenAt.zeroCtx_length] using hs
      have h2 := ihB (k + 1) e hk' he hs'
      rw [WeakenAt.insAt_succ_cons, ← WeakenAt.zeroCtx_insAt k e he] at h2
      exact DIsType.pi _ r d₁ _ _ ℓ₁ ℓ₂ h1 h2
  | tensor Γ A B ℓ₁ ℓ₂ _ _ ihA ihB =>
      intro k e hk he hs
      exact DIsType.tensor _ _ _ ℓ₁ ℓ₂ (ihA k e hk he hs) (ihB k e hk he hs)
  | iPath Γ Δ A t0 t1 ℓ bd0 bd1 _ h0 h1 ihA =>
      intro k e hk he hs
      have hk0 : k ≤ (Ctx.zeroCtx Γ).length := by rw [WeakenAt.zeroCtx_length]; exact hk
      have hs0 : Ty.Scoped ((Ctx.zeroCtx Γ).length - k) e.A := by
        rw [WeakenAt.zeroCtx_length]; exact hs
      have w0 := WeakenAt.weakenAt h0 k e hk0 he hs0
      have w1 := WeakenAt.weakenAt h1 k e hk0 he hs0
      rw [← WeakenAt.zeroCtx_insAt k e he] at w0 w1
      exact DIsType.iPath _ Δ _ _ _ ℓ bd0 bd1 (ihA k e hk he hs) w0 w1
  | hom Γ kk A p q ℓ dp dq hkk _ hp hq ihA =>
      intro k e hk he hs
      have hk0 : k ≤ (Ctx.zeroCtx Γ).length := by rw [WeakenAt.zeroCtx_length]; exact hk
      have hs0 : Ty.Scoped ((Ctx.zeroCtx Γ).length - k) e.A := by
        rw [WeakenAt.zeroCtx_length]; exact hs
      have w0 := WeakenAt.weakenAt hp k e hk0 he hs0
      have w1 := WeakenAt.weakenAt hq k e hk0 he hs0
      rw [← WeakenAt.zeroCtx_insAt k e he] at w0 w1
      exact DIsType.hom _ kk _ _ _ ℓ dp dq hkk (ihA k e hk he hs) w0 w1

/-- Stability under substitution, for an arbitrary telescope `Ξ` below the binder. The result
context only matters through its zeroed form. -/
theorem subst_gen {Γb : Ctx} {B : Ty} {ℓ : Nat} (h : DIsType Γb B ℓ) :
    ∀ {Ξ Y Θ : Ctx} {r : Nat} {Ax : Ty} {dx : Bidegree} {a : Term} (Γ' : Ctx),
      Γb = Ξ ++ ⟨r, Ax, dx⟩ :: Y →
      Ctx.shape Y = Ctx.shape Θ →
      Term.Scoped Y.length a →
      (dx.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a Ax dx) →
      Ctx.zeroCtx Γ' = Ctx.zeroCtx Y →
      DIsType (Ctx.substTel Ξ a ++ Γ') (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B) ℓ := by
  induction h with
  | univ => intros; exact DIsType.univ _ _
  | base => intros; exact DIsType.base _ _
  | pi Γb r' d₁ A B ℓ₁ ℓ₂ _ _ ihA ihB =>
      intro Ξ Y Θ r Ax dx a Γ' hΓ hsh hsc ha0 hz
      have h1 := ihA Γ' hΓ hsh hsc ha0 hz
      have hΓ2 : (⟨0, A, d₁⟩ :: Ctx.zeroCtx Γb : Ctx) =
          (⟨0, A, d₁⟩ :: Ctx.zeroCtx Ξ) ++ ⟨0, Ax, dx⟩ :: Ctx.zeroCtx Y := by
        rw [hΓ]; simp [Ctx.zeroCtx, Ctx.zeroify]
      have hsh2 : Ctx.shape (Ctx.zeroCtx Y) = Ctx.shape Θ := by
        rw [Ctx.shape_zeroify]; exact hsh
      have hsc2 : Term.Scoped (Ctx.zeroCtx Y).length a := by
        rw [WeakenAt.zeroCtx_length]; exact hsc
      have hz2 : Ctx.zeroCtx (Ctx.zeroCtx Γ') = Ctx.zeroCtx (Ctx.zeroCtx Y) := by rw [hz]
      have h2 := ihB (Ctx.zeroCtx Γ') hΓ2 hsh2 hsc2 ha0 hz2
      have e1 : Ctx.substTel (⟨0, A, d₁⟩ :: Ctx.zeroCtx Ξ) a ++ Ctx.zeroCtx Γ' =
          ⟨0, Ty.subst Ξ.length (Term.shiftN Ξ.length a) A, d₁⟩ ::
            Ctx.zeroCtx (Ctx.substTel Ξ a ++ Γ') := by
        have hl : (Ctx.zeroCtx Ξ).length = Ξ.length := WeakenAt.zeroCtx_length Ξ
        simp only [Ctx.substTel, List.cons_append, hl, zeroCtx_append]
        rw [substTel_zeroify]
      have e2 : (⟨0, A, d₁⟩ :: Ctx.zeroCtx Ξ : Ctx).length = Ξ.length + 1 := by
        simp [WeakenAt.zeroCtx_length]
      rw [e1, e2] at h2
      exact DIsType.pi _ r' d₁ _ _ ℓ₁ ℓ₂ h1 h2
  | tensor Γb A B ℓ₁ ℓ₂ _ _ ihA ihB =>
      intro Ξ Y Θ r Ax dx a Γ' hΓ hsh hsc ha0 hz
      exact DIsType.tensor _ _ _ ℓ₁ ℓ₂ (ihA Γ' hΓ hsh hsc ha0 hz) (ihB Γ' hΓ hsh hsc ha0 hz)
  | iPath Γb Δ A t0 t1 ℓ bd0 bd1 _ h0 h1 ihA =>
      intro Ξ Y Θ r Ax dx a Γ' hΓ hsh hsc ha0 hz
      have hΓz : Ctx.zeroCtx Γb = Ctx.zeroCtx Ξ ++ ⟨0, Ax, dx⟩ :: Ctx.zeroCtx Y := by
        rw [hΓ]; simp [Ctx.zeroCtx, Ctx.zeroify]
      have hsh2 : Ctx.shape (Ctx.zeroCtx Y) = Ctx.shape Θ := by
        rw [Ctx.shape_zeroify]; exact hsh
      have hsc2 : Term.Scoped (Ctx.zeroCtx Y).length a := by
        rw [WeakenAt.zeroCtx_length]; exact hsc
      have hl : (Ctx.zeroCtx Ξ).length = Ξ.length := WeakenAt.zeroCtx_length Ξ
      have hctx : ∀ Γres, Γres = Ctx.zeroCtx Y →
          Ctx.substTel (Ctx.zeroCtx Ξ) a ++ Γres = Ctx.zeroCtx (Ctx.substTel Ξ a ++ Γ') := by
        intro Γres hres
        rw [hres, zeroCtx_append, hz]
        show Ctx.substTel (Ctx.zeroify Ξ) a ++ _ = Ctx.zeroify (Ctx.substTel Ξ a) ++ _
        rw [substTel_zeroify]
      obtain ⟨R0, hR0, s0⟩ := dsubst_core h0 hΓz hsh2 hsc2 (fun h => absurd h (by omega)) ha0
      obtain ⟨R1, hR1, s1⟩ := dsubst_core h1 hΓz hsh2 hsc2 (fun h => absurd h (by omega)) ha0
      rw [hctx R0 (ctxAddU_zero_eq hR0), hl] at s0
      rw [hctx R1 (ctxAddU_zero_eq hR1), hl] at s1
      exact DIsType.iPath _ Δ _ _ _ ℓ bd0 bd1 (ihA Γ' hΓ hsh hsc ha0 hz) s0 s1
  | hom Γb kk A p q ℓ dp dq hkk _ hp hq ihA =>
      intro Ξ Y Θ r Ax dx a Γ' hΓ hsh hsc ha0 hz
      have hΓz : Ctx.zeroCtx Γb = Ctx.zeroCtx Ξ ++ ⟨0, Ax, dx⟩ :: Ctx.zeroCtx Y := by
        rw [hΓ]; simp [Ctx.zeroCtx, Ctx.zeroify]
      have hsh2 : Ctx.shape (Ctx.zeroCtx Y) = Ctx.shape Θ := by
        rw [Ctx.shape_zeroify]; exact hsh
      have hsc2 : Term.Scoped (Ctx.zeroCtx Y).length a := by
        rw [WeakenAt.zeroCtx_length]; exact hsc
      have hl : (Ctx.zeroCtx Ξ).length = Ξ.length := WeakenAt.zeroCtx_length Ξ
      have hctx : ∀ Γres, Γres = Ctx.zeroCtx Y →
          Ctx.substTel (Ctx.zeroCtx Ξ) a ++ Γres = Ctx.zeroCtx (Ctx.substTel Ξ a ++ Γ') := by
        intro Γres hres
        rw [hres, zeroCtx_append, hz]
        show Ctx.substTel (Ctx.zeroify Ξ) a ++ _ = Ctx.zeroify (Ctx.substTel Ξ a) ++ _
        rw [substTel_zeroify]
      obtain ⟨R0, hR0, s0⟩ := dsubst_core hp hΓz hsh2 hsc2 (fun h => absurd h (by omega)) ha0
      obtain ⟨R1, hR1, s1⟩ := dsubst_core hq hΓz hsh2 hsc2 (fun h => absurd h (by omega)) ha0
      rw [hctx R0 (ctxAddU_zero_eq hR0), hl] at s0
      rw [hctx R1 (ctxAddU_zero_eq hR1), hl] at s1
      exact DIsType.hom _ kk _ _ _ ℓ dp dq hkk (ihA Γ' hΓ hsh hsc ha0 hz) s0 s1

/-- Stability under one-binder substitution `B[a/x]`, in the context of the split. -/
theorem subst0 {Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {d₁ : Bidegree} {a : Term} {ℓ : Nat}
    (h : DIsType (⟨r, A, d₁⟩ :: Y) B ℓ)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) (hsc : Term.Scoped Y.length a) :
    DIsType Γ (Ty.subst0 a B) ℓ := by
  have hU := CtxAddMul.iff.mp hadd
  have hsh : Ctx.shape Y = Ctx.shape Θ := by
    simpa [Ctx.shape_smul] using hU.shape_eq.1
  have hz : Ctx.zeroCtx Γ = Ctx.zeroCtx Y := (zeroify_ctxAdd_left hadd).symm
  have := subst_gen h (Ξ := []) Γ rfl hsh hsc ha0 hz
  simpa [Ctx.substTel, Term.shiftN_zero, Ty.subst0] using this

end DIsType

/-! ## `lem:aux-gps-unitors` Steps 4–5: endpoints from `Hom-Type` -/

/-- Left unitor in a zeroed context, with the endpoint typings supplied by `Hom-Type`. -/
theorem leftUnitor_of_homType {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {bd₂ : Bidegree} {ℓ : Nat}
    (hz : Ctx.isZero Γ) (hH : DIsType Γ (.hom k A p q) ℓ)
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₂) :
    let d := (⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos
    let redex := Term.comp k (.refl k p) phi
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    DHasType μ Γ (.iLam 1 redex contractum)
      (.iPath 1 (.hom k A p q) redex contractum) d := by
  obtain ⟨hk, _, ⟨dp, hp⟩, -⟩ := DIsType.hom_inv hH
  have hz' : Ctx.zeroCtx Γ = Γ := Ctx.zeroify_eq_of_isZero hz
  rw [hz'] at hp
  have hS := DIsType.ty_scoped hH
  simp only [Ty.Scoped] at hS
  exact DerivedCells.leftUnitor_typed_dep hk hz hS.1 hS.2.1 hS.2.2 hp hphi

/-- Right unitor in a zeroed context, with the endpoint typings supplied by `Hom-Type`. -/
theorem rightUnitor_of_homType {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q phi : Term}
    {bd₁ : Bidegree} {ℓ : Nat}
    (hz : Ctx.isZero Γ) (hH : DIsType Γ (.hom k A p q) ℓ)
    (hphi : DHasType μ Γ phi (.hom k A p q) bd₁) :
    let d := bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos
    let redex := Term.comp k phi (.refl k q)
    let contractum := Term.tick 1 phi
    Step redex d contractum (Bidegree.shift 1 d) ∧
    DHasType μ Γ contractum (.hom k A p q) (Bidegree.shift 1 d) ∧
    RedWitness redex d contractum (Bidegree.shift 1 d) 1 ∧
    DHasType μ Γ (.iLam 1 redex contractum)
      (.iPath 1 (.hom k A p q) redex contractum) d := by
  obtain ⟨hk, _, -, ⟨dq, hq⟩⟩ := DIsType.hom_inv hH
  have hz' : Ctx.zeroCtx Γ = Γ := Ctx.zeroify_eq_of_isZero hz
  rw [hz'] at hq
  have hS := DIsType.ty_scoped hH
  simp only [Ty.Scoped] at hS
  exact DerivedCells.rightUnitor_typed_dep hk hz hS.1 hS.2.1 hS.2.2 hq hphi

/-! ## `lem:no-omega` Step 3: self-application is untypable -/

namespace TypeForm

theorem shift0_eq_var (t : Term) (i : Nat) (h : Term.shift 0 t = .var i) :
    ∃ j, t = .var j ∧ i = j + 1 := by
  cases t
  case var j =>
      simp only [Term.shift, Nat.zero_le, ite_true] at h
      exact ⟨j, rfl, (Term.var.inj h).symm⟩
  all_goals simp [Term.shift] at h

/-- A derivable variable has the (weakened) type of its context slot. -/
theorem var_type {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) :
    ∀ i, t = .var i → ∃ e, Γ[i]? = some e ∧ T = Ty.shiftN (i + 1) e.A := by
  induction h
  case var μ Γ i A₀ d hWF hv =>
      intro i' heq
      cases heq
      obtain ⟨e, hget, _, hA, _⟩ := Ctx.VarAt_iff.mp hv
      exact ⟨e, hget, by rw [hA]⟩
  case varZero Γ i A₀ d hWF hz hl hpos =>
      intro i' heq
      cases heq
      obtain ⟨e, hget, hA, _⟩ := Ctx.Lookup_iff.mp hl
      exact ⟨e, hget, by rw [hA]⟩
  case weaken0 μ Γ B dB t t' A d hB hsub heq ih =>
      intro i hvar
      subst heq
      obtain ⟨j, rfl, rfl⟩ := shift0_eq_var t i hvar
      obtain ⟨e, hget, hT⟩ := ih j rfl
      refine ⟨e, by simpa using hget, ?_⟩
      rw [hT]
      rfl
  all_goals
    intro i heq
    cases heq

theorem shift0_eq_app_var (t : Term) (r : Nat) (da : Bidegree) (i : Nat)
    (h : Term.shift 0 t = .app r da (.var i) (.var i)) :
    ∃ j, t = .app r da (.var j) (.var j) := by
  cases t
  case app r' da' f' a' =>
      simp only [Term.shift] at h
      obtain ⟨h1, h2, h3, h4⟩ := Term.app.inj h
      obtain ⟨j, rfl, hj⟩ := shift0_eq_var f' i h3
      obtain ⟨j', rfl, hj'⟩ := shift0_eq_var a' i h4
      have : j' = j := by omega
      subst this
      exact ⟨j', by rw [h1, h2]⟩
  all_goals simp [Term.shift] at h

theorem pi_ne_dom {r : Nat} {d₁ : Bidegree} {A B : Ty} : Ty.pi r d₁ A B ≠ A := by
  intro h
  have h' := congrArg sizeOf h
  simp only [Ty.pi.sizeOf_spec] at h'
  omega

theorem self_app_gen {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ t T d) :
    ∀ r da i, t = .app r da (.var i) (.var i) → False := by
  induction h
  case app μ Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ hf ha hadd hz hΔ hocc ihf iha =>
      intro r' da i heq
      obtain ⟨-, -, rfl, rfl⟩ := Term.app.inj heq
      obtain ⟨e₁, hg₁, hT₁⟩ := var_type hf i rfl
      obtain ⟨e₂, hg₂, hT₂⟩ := var_type ha i rfl
      have hU := CtxAddMul.iff.mp hadd
      have hsh : Ctx.shape Γ₁ = Ctx.shape Γ₂ := by
        simpa [Ctx.shape_smul] using hU.shape_eq.1
      have hget := congrArg (fun L => L[i]?) hsh
      simp only [Ctx.shape, List.getElem?_map, hg₁, hg₂, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hget
      rw [hget.1] at hT₁
      exact pi_ne_dom (hT₁.trans hT₂.symm)
  case weaken0 μ Γ B dB t t' A d hB hsub heq ih =>
      intro r da i hcase
      subst heq
      obtain ⟨j, hj⟩ := shift0_eq_app_var t r da i hcase
      exact ih r da j hj
  all_goals
    intro r da i heq
    cases heq

end TypeForm

/-- **`lem:no-omega` Step 3.** Self-application `x @_r x` is untypable: the declared type of `x`
would have to be both `Π_r^{d₁} A. B` and its domain `A`. -/
theorem DHasType.no_self_app {μ : Mode} {Γ : Ctx} {r : Nat} {da : Bidegree} {i : Nat}
    {T : Ty} {d : Bidegree} :
    ¬ DHasType μ Γ (.app r da (.var i) (.var i)) T d :=
  fun h => TypeForm.self_app_gen h r da i rfl

end QCDTT
