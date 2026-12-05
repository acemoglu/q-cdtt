/-
  Limits / negative results: Hom typability does not imply endpoint typability in DHasType.
  (Machine-checked boundary of what the Lean calculus proves; see paper/qcdtt/proofs/LEAN_GAP_REPORT.md.)
-/
import LeanProof.QCDTT.DStress
import LeanProof.QCDTT.DStressCubes
import LeanProof.QCDTT.DInternalInterval
import LeanProof.QCDTT.DDirectedCubical
import LeanProof.QCDTT.DDerived
import LeanProof.QCDTT.DCategory
import LeanProof.QCDTT.DExamples
import LeanProof.QCDTT.DirectedCubical
import LeanProof.QCDTT.InternalInterval
import LeanProof.QCDTT.Examples
import LeanProof.QCDTT.Category
import LeanProof.QCDTT.DerivedCells

namespace QCDTT.Limits.GpsEndpoints

open QCDTT

def bad_p : Term := .app 1 ⟨0, 0⟩ (.const 0) (.const 0)
def bad_Γ : Ctx := [⟨0, .hom 4 (.base 1) bad_p bad_p, ⟨0, 0⟩⟩]

theorem bad_Γ_wf : Ctx.WF bad_Γ := by
  simp [bad_Γ, Ctx.WF, Ty.Scoped, Term.Scoped, bad_p]

theorem bad_Γ_zero : Ctx.isZero bad_Γ := by
  simp [bad_Γ, Ctx.isZero]

theorem bad_var_typed :
    DHasType Mode.erased bad_Γ (.var 0) (.hom 4 (.base 1) bad_p bad_p) ⟨0, 0⟩ :=
  DHasType.varZero bad_Γ 0 (.hom 4 (.base 1) bad_p bad_p) ⟨0, 0⟩
    bad_Γ_wf bad_Γ_zero Ctx.Lookup.here rfl

def bad_φ : Term := .comp 4 (.var 0) (.inv 4 (.var 0))

theorem bad_φ_typed :
    DHasType Mode.erased bad_Γ bad_φ (.hom 4 (.base 1) bad_p bad_p) ⟨1, 0⟩ := by
  have hinv := DHasType.inv Mode.erased bad_Γ 4 (.base 1) bad_p bad_p (.var 0) ⟨0, 0⟩
    (by decide) bad_Γ_zero bad_var_typed
  have hadd : CtxAdd bad_Γ bad_Γ bad_Γ := CtxAdd.cons CtxAdd.nil
  exact DHasType.comp Mode.erased bad_Γ bad_Γ bad_Γ 4 (.base 1) bad_p bad_p bad_p
    (.var 0) (.inv 4 (.var 0)) ⟨0, 0⟩ ⟨0, 0⟩ (by decide) bad_var_typed hinv hadd

theorem bad_φ_steps :
    Step bad_φ ⟨1, 0⟩ (.tick 1 (.refl 4 bad_p)) ⟨0, 1⟩ := by
  have h := Step.inv_cancel_r 4 (.var 0) bad_p ⟨0, 0⟩ (by decide)
  have h1 : (⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos = ⟨1, 0⟩ := by
    apply Bidegree.ext <;> decide
  have h2 : Bidegree.shift 1 ⟨1, 0⟩ = ⟨0, 1⟩ := by
    apply Bidegree.ext <;> decide
  simpa [bad_φ, h1, h2] using h

theorem shift_eq_const0 (k : Nat) (t0 : Term) (h : Term.shift k t0 = .const 0) :
    t0 = .const 0 := by
  cases t0 with
  | var i => simp [Term.shift] at h; split at h <;> cases h
  | const dc => simp [Term.shift] at h; subst h; rfl
  | _ => simp [Term.shift] at h

theorem const0_not_pi_aux :
    ∀ {μ Γ t T d}, DHasType μ Γ t T d → t = .const 0 → ∃ ℓ, T = .base ℓ := by
  intro μ Γ t T d h ht
  induction h with
  | const => exact ⟨_, rfl⟩
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh ih =>
      have h0 : Term.shift 0 t0 = .const 0 := hsh.symm.trans ht
      obtain ⟨ℓ, hℓ⟩ := ih (shift_eq_const0 0 t0 h0)
      exact ⟨ℓ, by simp [hℓ, Ty.shift]⟩
  | _ => cases ht

theorem shift_eq_bad_p (k : Nat) (p0 : Term) (h : Term.shift k p0 = bad_p) :
    p0 = bad_p := by
  cases p0 with
  | var i => simp [Term.shift] at h; split at h <;> cases h
  | app r0 da0 f0 a0 =>
      simp [Term.shift, bad_p] at h
      rcases h with ⟨rfl, rfl, hf, ha⟩
      rw [shift_eq_const0 k f0 hf, shift_eq_const0 k a0 ha]
      rfl
  | _ => simp [Term.shift, bad_p] at h

theorem app_const0_not_typed_aux :
    ∀ {μ Γ t T d}, DHasType μ Γ t T d → t = bad_p → False := by
  intro μ Γ t T d h ht
  induction h with
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh ih =>
      exact ih (shift_eq_bad_p 0 t0 (hsh.symm.trans ht))
  | app _ _ _ _ _ _ _ f _ _ _ _ hf _ _ _ _ _ _ _ =>
      simp [bad_p] at ht
      rcases ht with ⟨_, _, hf0, _⟩
      rcases const0_not_pi_aux hf hf0 with ⟨ℓ, hℓ⟩
      cases hℓ
  | _ => cases ht

theorem refl_bad_p_not_typed :
    ∀ {μ Γ T d}, DHasType μ Γ (.refl 4 bad_p) T d → False := by
  intro μ Γ T d h
  generalize ht : Term.refl 4 bad_p = t at h
  induction h with
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh ih =>
      have h0 : Term.shift 0 t0 = .refl 4 bad_p := hsh.symm.trans ht.symm
      cases t0 with
      | var i => simp [Term.shift] at h0
      | refl k0 p0 =>
          simp [Term.shift] at h0
          rcases h0 with ⟨hk, hp⟩
          subst hk
          rw [shift_eq_bad_p 0 p0 hp] at ih
          exact ih rfl
      | _ => simp [Term.shift] at h0
  | refl _ _ _ _ _ _ _ _ hp _ _ =>
      cases ht
      exact app_const0_not_typed_aux hp rfl
  | _ => cases ht

theorem tick1_refl_bad_p_not_typed :
    ∀ {μ Γ T d}, DHasType μ Γ (.tick 1 (.refl 4 bad_p)) T d → False := by
  intro μ Γ T d h
  generalize ht : Term.tick 1 (.refl 4 bad_p) = t at h
  induction h with
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh ih =>
      have h0 : Term.shift 0 t0 = .tick 1 (.refl 4 bad_p) := hsh.symm.trans ht.symm
      cases t0 with
      | var i => simp [Term.shift] at h0
      | tick Δ0 u0 =>
          simp [Term.shift] at h0
          rcases h0 with ⟨hΔ, hu⟩
          subst hΔ
          cases u0 with
          | var i => simp [Term.shift] at hu
          | refl k0 p0 =>
              simp [Term.shift] at hu
              rcases hu with ⟨hk, hp⟩
              subst hk
              rw [shift_eq_bad_p 0 p0 hp] at ih
              exact ih rfl
          | _ => simp [Term.shift] at hu
      | _ => simp [Term.shift] at h0
  | tick _ _ _ _ _ _ hsub =>
      cases ht
      exact refl_bad_p_not_typed hsub
  | _ => cases ht

theorem comp_refl_bad_p_not_typed :
    ∀ {μ Γ T d phi}, DHasType μ Γ (.comp 4 (.refl 4 bad_p) phi) T d → False := by
  intro μ Γ T d phi h
  generalize ht : Term.comp 4 (.refl 4 bad_p) phi = t at h
  induction h generalizing phi with
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh ih =>
      have h0 : Term.shift 0 t0 = .comp 4 (.refl 4 bad_p) phi := hsh.symm.trans ht.symm
      cases t0 with
      | var i => simp [Term.shift] at h0
      | comp k0 c1 c2 =>
          simp [Term.shift] at h0
          rcases h0 with ⟨hk, hc1, _⟩
          subst hk
          cases c1 with
          | var i => simp [Term.shift] at hc1
          | refl k1 p0 =>
              simp [Term.shift] at hc1
              rcases hc1 with ⟨hk1, hp⟩
              subst hk1
              rw [shift_eq_bad_p 0 p0 hp] at ih
              exact ih (phi := c2) rfl
          | _ => simp [Term.shift] at hc1
      | _ => simp [Term.shift] at h0
  | comp _ _ _ _ _ _ _ _ _ phi1 _ _ _ _ hphi1 _ _ =>
      cases ht
      exact refl_bad_p_not_typed hphi1
  | _ => cases ht

theorem left_unitor_iLam_bad_not_typed :
    ∀ {μ Γ T d}, DHasType μ Γ
      (.iLam 1 (.comp 4 (.refl 4 bad_p) (.var 0)) (.tick 1 (.var 0))) T d → False := by
  intro μ Γ T d h
  generalize ht : Term.iLam 1 (.comp 4 (.refl 4 bad_p) (.var 0)) (.tick 1 (.var 0)) = t at h
  induction h with
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh =>
      have h0 : Term.shift 0 t0 = .iLam 1 (.comp 4 (.refl 4 bad_p) (.var 0)) (.tick 1 (.var 0)) :=
        hsh.symm.trans ht.symm
      cases t0 with
      | var i => simp [Term.shift] at h0
      | iLam Δ0 a0 b0 =>
          simp [Term.shift] at h0
          rcases h0 with ⟨_, ha, _⟩
          cases a0 with
          | var i => simp [Term.shift] at ha
          | comp k0 c1 c2 =>
              simp [Term.shift] at ha
              rcases ha with ⟨_, hc1, hc2⟩
              cases c1 with
              | var i => simp [Term.shift] at hc1
              | refl k1 p0 =>
                  simp [Term.shift] at hc1
                  cases c2 with
                  | var i => simp [Term.shift] at hc2
                  | _ => simp [Term.shift] at hc2
              | _ => simp [Term.shift] at hc1
          | _ => simp [Term.shift] at ha
      | _ => simp [Term.shift] at h0
  | iLam _ _ _ _ _ _ _ _ _ ht0 _ _ =>
      cases ht
      exact comp_refl_bad_p_not_typed ht0
  | _ => cases ht

theorem tick0_refl_stuck (p u : Term) (bdu : Bidegree) :
    ∀ t' d', ¬ Step (.transport (.tick 0 (.refl 1 p)) u) bdu t' d' := by
  intro t' d' h
  generalize hphi : Term.transport (.tick 0 (.refl 1 p)) u = s at h
  cases h with
  | transport_refl => cases hphi
  | transport_refl_tick m phi u1 p0 bdu0 hpeel hm hpos =>
      cases hphi
      simp [Term.peelTicks] at hpeel
      omega
  | congTransport phi phi' u1 bdφ bdu0 Δ hs hle =>
      cases hphi
      have : ∀ (d0 : Bidegree) t' d', ¬ Step (.tick 0 (.refl 1 p)) d0 t' d' := by
        intro d0 t' d' hs0
        generalize ht0 : Term.tick 0 (.refl 1 p) = s0 at hs0
        cases hs0 with
        | congTick _ _ _ _ _ hs1 _ =>
            cases ht0
            cases hs1
        | _ => cases ht0
      exact this _ _ _ hs
  | _ => cases hphi

open DStress in
theorem T2_CbV_mid3_typed :
    DHasType Mode.runtime [] (.app 0 d05 lam_erase T1_nf) A d16 := by
  have hΔ : 3 ≤ d32.pos := by decide
  have h := DHasType.app Mode.runtime [] [] [] 0 TA A lam_erase T1_nf d32 d01 3
    lam_erase_typed T1_nf_typed.toErased (CtxAddMul.nil 0) (fun _ => trivial) hΔ
    (fun _ => Ty.not_occurs_of_closed hA 0)
  have hd : d05 = Bidegree.shift 3 d32 := by apply Bidegree.ext <;> decide
  have hb : d01 + rhat 0 * Bidegree.shift 3 d32 + Bidegree.onePos = d16 := by
    apply Bidegree.ext <;> simp [rhat] <;> decide
  have hs : Ty.subst0 T1_nf A = A := Ty.Closed.subst hA 0 T1_nf
  rw [hd]
  rw [hs] at h
  simpa [hb] using h

open DStress in
theorem const1_base_aux :
    ∀ {μ Γ t T d}, DHasType μ Γ t T d → t = kA → ∃ ℓ, T = .base ℓ := by
  intro μ Γ t T d h ht
  induction h with
  | const => exact ⟨_, rfl⟩
  | weaken0 _ _ _ _ t0 _ _ _ _ _ hsh ih =>
      have h0 : Term.shift 0 t0 = kA := hsh.symm.trans ht
      cases t0 with
      | var i => simp [Term.shift, kA] at h0
      | const dc =>
          simp [Term.shift, kA] at h0
          subst h0
          rcases ih rfl with ⟨ℓ, hℓ⟩
          exact ⟨ℓ, by simp [hℓ, Ty.shift]⟩
      | _ => simp [Term.shift, kA] at h0
  | _ => cases ht

open DStress in
theorem lam_erase_codomain_base :
    ∀ {μ Γ t T d}, DHasType μ Γ t T d → Γ = [] → t = lam_erase →
      ∃ r d1 A0 ℓ, T = .pi r d1 A0 (.base ℓ) := by
  intro μ Γ t T d h hΓ ht
  induction h with
  | weaken0 => cases hΓ
  | lam _ _ _ _ _ _ _ _ _ hb _ =>
      cases ht
      obtain ⟨ℓ, hℓ⟩ := const1_base_aux hb rfl
      exact ⟨0, d32, TA, ℓ, by simp [hℓ]⟩
  | _ => cases ht

open DStress in
theorem T2_CbV_not_TA :
    ¬ DHasType Mode.runtime [] (.app 0 d05 lam_erase T1_nf) TA d16 := by
  intro h
  have h1 : ∀ {μ Γ t T d}, DHasType μ Γ t T d →
      Γ = [] → (∃ da, t = Term.app 0 da lam_erase T1_nf) → T = TA → False := by
    intro μ Γ t T d h hΓ ⟨da, ht⟩ hT
    induction h with
    | weaken0 => cases hΓ
    | app _ Γ₁ Γ₂ _ _ _ B _ _ _ _ _ hf _ hadd _ _ _ =>
        cases ht
        cases Γ₁ with
        | nil =>
            obtain ⟨_, _, _, ℓ, hpi⟩ := lam_erase_codomain_base hf rfl rfl
            cases hpi
            simp [Ty.subst0, Ty.subst, TA, A] at hT
        | cons =>
            subst hΓ
            cases (CtxAddMul.iff.mp hadd)
    | _ => cases ht
  exact h1 h rfl ⟨d05, rfl⟩ rfl


end QCDTT.Limits.GpsEndpoints
