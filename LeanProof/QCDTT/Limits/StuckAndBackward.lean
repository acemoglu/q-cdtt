/-
  Limits / negative results: Closed typed stuck normal forms with positive potential, and backward Hom cells via transport/dirJ (formalised limits of the calculus: no progress theorem; irreversibility is generator-level only).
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

namespace QCDTT.Limits.StuckAndBackward


open QCDTT



abbrev A : Ty := .base 1
def c : Term := .const 1

theorem hAs : Ty.Scoped 0 A := trivial
theorem c_ty : DHasType Mode.runtime [] c A ⟨0, 1⟩ := DHasType.const Mode.runtime 1 1

-- 1. Closed well-typed positive-potential normal forms (no Step exists)
def stuckAssoc : Term := .assocCell 4 DStress.c4 DStress.c4 DStress.c4

theorem stuckAssoc_typed :
    DHasType Mode.runtime [] stuckAssoc (.hom 5 A c c) ⟨2, 0⟩ := by
  have h := DHasType.assocCell Mode.runtime [] [] [] [] [] 4 A c c c c
      DStress.c4 DStress.c4 DStress.c4 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
      DStress.c4_typed DStress.c4_typed DStress.c4_typed CtxAdd.nil CtxAdd.nil
  simpa [stuckAssoc, DStress.c4, Bidegree.add_def] using h

theorem stuckAssoc_no_step (d d' : Bidegree) (t' : Term) :
    ¬ Step stuckAssoc d t' d' := by
  intro h; cases h

-- 2. Closed stuck `comp` at k=1 with d+ = 1 > 0
def c1a : Term := .cell 1 A c (.tick 1 c) 1
def c1b : Term := .cell 1 A (.tick 1 c) (.tick 1 (.tick 1 c)) 1

theorem c1a_ty : DHasType Mode.runtime [] c1a (.hom 1 A c (.tick 1 c)) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime [] 1 A c (.tick 1 c) 1 2 1 (by decide) hAs
    c_ty.toErased (DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty).toErased
    trivial (by decide) (by decide)

theorem c1b_ty : DHasType Mode.runtime [] c1b (.hom 1 A (.tick 1 c) (.tick 1 (.tick 1 c))) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime [] 1 A (.tick 1 c) (.tick 1 (.tick 1 c)) 2 3 1 (by decide) hAs
    (DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty).toErased
    (DHasType.tick Mode.runtime [] (.tick 1 c) A ⟨0, 2⟩ 1
      (DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty)).toErased
    trivial (by decide) (by decide)

def stuckComp1 : Term := .comp 1 c1a c1b

theorem stuckComp1_typed :
    DHasType Mode.runtime [] stuckComp1 (.hom 1 A c (.tick 1 (.tick 1 c))) ⟨1, 2⟩ := by
  have h := DHasType.comp Mode.runtime [] [] [] 1 A c (.tick 1 c) (.tick 1 (.tick 1 c))
    c1a c1b ⟨0, 1⟩ ⟨0, 1⟩ (by decide) c1a_ty c1b_ty CtxAdd.nil
  simpa [stuckComp1, Bidegree.add_def, Bidegree.onePos_def] using h

theorem stuckComp1_no_step (d d' : Bidegree) (t' : Term) :
    ¬ Step stuckComp1 d t' d' := by
  intro h
  cases h with
  | comp_refl_l_tick _ _ _ _ _ _ hphi => simp [c1a, Term.peelTicks] at hphi
  | comp_refl_r_tick _ _ _ _ _ _ hphi => simp [c1b, Term.peelTicks] at hphi
  | congCompL _ _ _ _ _ _ _ h1 => cases h1
  | congCompR _ _ _ _ _ _ _ h2 => cases h2

-- Helper: Step induction / no_step for inert constructors
theorem c4_no_step {d d' : Bidegree} {t' : Term} (h : Step DStress.c4 d t' d') : False := by
  cases h

theorem tick_c4_no_step {d d' : Bidegree} {t' : Term} (h : Step (.tick 1 DStress.c4) d t' d') : False := by
  generalize heq : Term.tick 1 DStress.c4 = t at h
  generalize hd : d = d0 at h
  generalize hd' : d' = d1 at h
  cases h with
  | congTick _ _ _ _ _ hs =>
      injection heq with _ ht; subst ht; exact c4_no_step hs
  | _ => cases heq

theorem inv_c4_no_step {d d' : Bidegree} {t' : Term} (h : Step (.inv 4 DStress.c4) d t' d') : False := by
  generalize heq : Term.inv 4 DStress.c4 = t at h
  generalize hd : d = d0 at h
  generalize hd' : d' = d1 at h
  cases h with
  | congInv _ _ _ _ _ hs =>
      injection heq with _ ht; subst ht; exact c4_no_step hs
  | _ => cases heq

-- 3. Closed stuck `comp 4 (tick 1 c4) (inv 4 c4)` at <1, 1>
def stuckInvTick : Term := .comp 4 (.tick 1 DStress.c4) (.inv 4 DStress.c4)

theorem stuckInvTick_typed :
    DHasType Mode.runtime [] stuckInvTick (.hom 4 A c c) ⟨1, 1⟩ := by
  have h1 := DHasType.tick Mode.runtime [] DStress.c4 (.hom 4 A c c) ⟨0, 0⟩ 1 DStress.c4_typed
  have h2 := DHasType.inv Mode.runtime [] 4 A c c DStress.c4 ⟨0, 0⟩ (by decide) trivial DStress.c4_typed
  have h := DHasType.comp Mode.runtime [] [] [] 4 A c c c (.tick 1 DStress.c4) (.inv 4 DStress.c4)
    ⟨0, 1⟩ ⟨0, 0⟩ (by decide) h1 h2 CtxAdd.nil
  simpa [stuckInvTick, Bidegree.add_def, Bidegree.onePos_def] using h

theorem stuckInvTick_no_step (d d' : Bidegree) (t' : Term) :
    ¬ Step stuckInvTick d t' d' := by
  intro h
  generalize heq : stuckInvTick = t at h
  cases h with
  | comp_refl_l_tick _ _ _ _ _ _ hphi =>
      injection heq with _ h1 _; subst h1; simp [Term.peelTicks, DStress.c4] at hphi
  | comp_refl_r_tick _ _ _ _ _ _ hphi =>
      injection heq with _ _ h2; subst h2; simp [Term.peelTicks] at hphi
  | congCompL _ _ _ _ _ _ _ h1 =>
      injection heq with _ h1eq _; subst h1eq; exact tick_c4_no_step h1
  | congCompR _ _ _ _ _ _ _ h2 =>
      injection heq with _ _ h2eq; subst h2eq; exact inv_c4_no_step h2
  | _ => cases heq

-- 4. Closed stuck `app` using `transport` on a non-refl `cell 1`:
def stuckTransportApp : Term :=
  .app 1 ⟨0, 1⟩ (.transport c1a (.lam 1 ⟨0, 1⟩ A (.var 0))) c

theorem stuckTransportApp_typed :
    DHasType Mode.runtime [] stuckTransportApp A ⟨2, 2⟩ := by
  have hlam : DHasType Mode.runtime [] (.lam 1 ⟨0, 1⟩ A (.var 0)) (.pi 1 ⟨0, 1⟩ A A) ⟨0, 0⟩ :=
    DHasType.lam Mode.runtime [] 1 A A (.var 0) ⟨0, 1⟩ ⟨0, 0⟩ hAs
      (DHasType.var Mode.runtime [⟨1, A, ⟨0, 1⟩⟩] 0 A ⟨0, 1⟩ ⟨hAs, trivial⟩
        (Ctx.VarAt.here_nil A ⟨0, 1⟩))
      (fun _ => by simp [Ty.Occurs, Ty.occurs])
  have htr : DHasType Mode.runtime [] (.transport c1a (.lam 1 ⟨0, 1⟩ A (.var 0)))
      (.pi 1 ⟨0, 1⟩ A A) ⟨1, 1⟩ := by
    have h := DHasType.transport Mode.runtime [] [] [] A (.pi 1 ⟨0, 1⟩ A A) c (.tick 1 c) c1a
      (.lam 1 ⟨0, 1⟩ A (.var 0)) 1 2 ⟨0, 1⟩ ⟨0, 0⟩ ⟨hAs, hAs⟩
      c_ty.toErased (DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty).toErased
      (by decide) c1a_ty hlam CtxAdd.nil
    simpa [Ty.subst0, Ty.subst, Bidegree.add_def, Bidegree.onePos_def] using h
  have happ := DHasType.app Mode.runtime [] [] [] 1 A A
    (.transport c1a (.lam 1 ⟨0, 1⟩ A (.var 0))) c ⟨0, 1⟩ ⟨1, 1⟩ 0
    htr c_ty (CtxAddMul.nil 1) (fun h => absurd h (by decide)) (Nat.zero_le _)
    (fun _ => by simp [Ty.Occurs, Ty.occurs])
  simpa [stuckTransportApp, Bidegree.shift_def, Bidegree.add_def, Bidegree.smul_def,
    Bidegree.onePos_def, rhat, Ty.subst0, Ty.subst] using happ

theorem transport_c1a_no_step {d d' : Bidegree} {t' : Term}
    (h : Step (.transport c1a (.lam 1 ⟨0, 1⟩ A (.var 0))) d t' d') : False := by
  generalize heq : Term.transport c1a (.lam 1 ⟨0, 1⟩ A (.var 0)) = t at h
  generalize hd : d = d0 at h
  generalize hd' : d' = d1 at h
  cases h with
  | transport_refl_tick _ _ _ _ _ hphi =>
      injection heq with hphi_eq _
      subst hphi_eq
      change (0, c1a) = _ at hphi
      cases hphi
  | congTransport _ _ _ _ _ _ hs =>
      injection heq with hphi_eq _; subst hphi_eq; cases hs
  | _ => cases heq

theorem stuckTransportApp_no_step (d d' : Bidegree) (t' : Term) :
    ¬ Step stuckTransportApp d t' d' := by
  intro h
  generalize heq : stuckTransportApp = t at h
  cases h with
  | beta_tick _ _ _ _ _ _ _ _ _ hf =>
      injection heq with _ _ hf_eq _
      rw [← hf_eq] at hf
      simp [Term.peelTicks] at hf
  | congAppL _ _ _ _ _ _ _ hf =>
      injection heq with _ _ hf_eq _; subst hf_eq; exact transport_c1a_no_step hf
  | congAppR _ _ _ _ _ _ _ _ _ hr =>
      injection heq with hr_eq _ _ _; subst hr_eq; cases hr
  | _ => cases heq

-- 5. Subject migration counterexample for r = 1, Δ = 1 in DHasType.app + Step.beta!
def innerId : Term := .lam 1 ⟨1, 0⟩ A (.var 0)
def badFun : Term := .lam 1 ⟨1, 0⟩ A (.app 1 ⟨1, 0⟩ innerId (.var 0))
def badRedex : Term := .app 1 ⟨0, 1⟩ badFun c

theorem badRedex_typed :
    DHasType Mode.runtime [] badRedex A ⟨2, 1⟩ := by
  have hinner : DHasType Mode.runtime [⟨0, A, ⟨1, 0⟩⟩] innerId (.pi 1 ⟨1, 0⟩ A A) ⟨0, 0⟩ :=
    DHasType.lam Mode.runtime [⟨0, A, ⟨1, 0⟩⟩] 1 A A (.var 0) ⟨1, 0⟩ ⟨0, 0⟩
      (by simp [Ty.Scoped])
      (DHasType.var Mode.runtime [⟨1, A, ⟨1, 0⟩⟩, ⟨0, A, ⟨1, 0⟩⟩] 0 A ⟨1, 0⟩
        ⟨by simp [Ty.Scoped], ⟨by simp [Ty.Scoped], trivial⟩⟩
        (Ctx.VarAt.here (by simp [Ctx.isZero])))
      (fun _ => by simp [Ty.Occurs, Ty.occurs])
  have hvar0 : DHasType Mode.runtime [⟨1, A, ⟨1, 0⟩⟩] (.var 0) A ⟨1, 0⟩ :=
    DHasType.var Mode.runtime [⟨1, A, ⟨1, 0⟩⟩] 0 A ⟨1, 0⟩ ⟨by simp [Ty.Scoped], trivial⟩
      (Ctx.VarAt.here_nil A ⟨1, 0⟩)
  have hadd : CtxAddMul [⟨0, A, ⟨1, 0⟩⟩] [⟨1, A, ⟨1, 0⟩⟩] [⟨1, A, ⟨1, 0⟩⟩] 1 := by
    rw [CtxAddMul.iff]
    simpa using CtxAddU.cons (u := 1) (p := 0) (q := 1) (A := A) (d := ⟨1, 0⟩) CtxAddU.nil
  have hbody : DHasType Mode.runtime [⟨1, A, ⟨1, 0⟩⟩] (.app 1 ⟨1, 0⟩ innerId (.var 0)) A ⟨2, 0⟩ := by
    have h := DHasType.app Mode.runtime [⟨0, A, ⟨1, 0⟩⟩] [⟨1, A, ⟨1, 0⟩⟩] [⟨1, A, ⟨1, 0⟩⟩]
      1 A A innerId (.var 0) ⟨1, 0⟩ ⟨0, 0⟩ 0 hinner hvar0 hadd
      (fun h => absurd h (by decide)) (Nat.zero_le _) (fun _ => by simp [Ty.Occurs, Ty.occurs])
    simpa [Bidegree.shift_def, Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def,
      rhat, Ty.subst0, Ty.subst] using h
  have hbadFun : DHasType Mode.runtime [] badFun (.pi 1 ⟨1, 0⟩ A A) ⟨1, 0⟩ :=
    DHasType.lam Mode.runtime [] 1 A A (.app 1 ⟨1, 0⟩ innerId (.var 0)) ⟨1, 0⟩ ⟨1, 0⟩ hAs
      (by simpa [Bidegree.add_def, Bidegree.smul_def] using hbody)
      (fun _ => by simp [Ty.Occurs, Ty.occurs])
  have happ := DHasType.app Mode.runtime [] [] [] 1 A A badFun c ⟨1, 0⟩ ⟨1, 0⟩ 1
    hbadFun c_ty (CtxAddMul.nil 1) (fun h => absurd h (by decide)) (by decide)
    (fun _ => by simp [Ty.Occurs, Ty.occurs])
  simpa [badRedex, Bidegree.shift_def, Bidegree.add_def, Bidegree.smul_def,
    Bidegree.onePos_def, rhat, Ty.subst0, Ty.subst] using happ

def badContractum : Term := .tick 1 (.app 1 ⟨1, 0⟩ innerId c)

theorem badRedex_steps :
    Step badRedex ⟨2, 1⟩ badContractum ⟨1, 2⟩ := by
  have h := Step.beta 1 ⟨0, 1⟩ ⟨1, 0⟩ A (.app 1 ⟨1, 0⟩ innerId (.var 0)) c ⟨1, 0⟩
    (by simp [deltaBeta, rhat, Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def])
  simpa [badRedex, badFun, badContractum, tickAmount, deltaBeta, rhat, rmin1,
    Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, Bidegree.shift_def,
    Term.subst0, Term.subst, innerId] using h

theorem const_pos_zero {μ : Mode} {B : Ty} {d : Bidegree}
    (ht : DHasType μ [] c B d) : d.pos = 0 := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize hc : c = t at ht
  cases ht with
  | const => rfl
  | weaken0 => cases hΓ
  | var _ _ _ _ _ _ hv => cases hΓ; cases hv
  | varZero _ _ _ _ _ _ hv => cases hΓ; cases hv
  | _ => cases hc

theorem badContractum_untypable (μ : Mode) (B : Ty) (d : Bidegree)
    (ht : DHasType μ [] badContractum B d) : False := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize ht_eq : badContractum = t at ht
  cases ht with
  | weaken0 => cases hΓ
  | tick _ _ _ _ _ _ ht0 =>
      injection ht_eq with _ happ_eq
      cases ht0 with
      | weaken0 => cases hΓ
      | app _ Γ₁ Γ₂ _ _ _ _ _ _ d1 _ Δ hf ha hadd _ _ _ =>
          injection happ_eq with _ hda_eq _ ha_eq
          have hlen := (CtxAddMul.iff.mp hadd).length_eq
          have hΓ2 : Γ₂ = [] := by
            have h2 := hlen.1.symm.trans hlen.2
            rw [← hΓ, List.length_nil] at h2
            exact List.eq_nil_of_length_eq_zero h2
          subst hΓ2
          rw [← ha_eq] at ha
          have hpos0 : (Bidegree.shift Δ d1).pos = 0 := const_pos_zero ha
          rw [← hda_eq] at hpos0
          simp at hpos0
      | _ => cases happ_eq
  | _ => cases ht_eq

-- 6. Backward Hom^k(q, p) inhabitation for k = 1, 2, 3 with dq = 2 > dp = 1!
def backHom1 : Term := .transport c1a (.refl 1 c)
theorem backHom1_typed :
    DHasType Mode.runtime [] backHom1 (.hom 1 A (.tick 1 c) c) ⟨1, 1⟩ := by
  let B : Ty := .hom 1 (Ty.shift 0 A) (.var 0) (Term.shift 0 c)
  have hB : Ty.subst0 c B = .hom 1 A c c := by
    simp [B, Ty.subst0, Ty.subst, Ty.shift, Term.shift, Term.subst, c]
  have hBq : Ty.subst0 (.tick 1 c) B = .hom 1 A (.tick 1 c) c := by
    simp [B, Ty.subst0, Ty.subst, Ty.shift, Term.shift, Term.subst, c]
  have hrefl : DHasType Mode.runtime [] (.refl 1 c) (Ty.subst0 c B) ⟨0, 0⟩ := by
    rw [hB]
    exact DHasType.refl Mode.runtime [] 1 A c 1 (by decide) hAs c_ty.toErased trivial
  have h := DHasType.transport Mode.runtime [] [] [] A B c (.tick 1 c) c1a (.refl 1 c)
    1 2 ⟨0, 1⟩ ⟨0, 0⟩ ⟨hAs, by simp [Term.Scoped, Term.shift, c]⟩
    c_ty.toErased (DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty).toErased
    (by decide) c1a_ty hrefl CtxAdd.nil
  rw [hBq] at h
  simpa [backHom1, Bidegree.add_def, Bidegree.onePos_def] using h

def backHomk (k : Nat) : Term := .dirJ (.hom k A (.var 1) c) (.refl k c) c1a
theorem backHomk_typed (k : Nat) (hk : 1 ≤ k) :
    DHasType Mode.runtime [] (backHomk k) (.hom k A (.tick 1 c) c) ⟨1, 1⟩ := by
  let P : Ty := .hom k (Ty.shift 0 (Ty.shift 0 A)) (.var 1) (Term.shift 0 (Term.shift 0 c))
  have hP0 : Ty.subst2 c (.refl 1 c) P = .hom k A c c := rfl
  have hPq : Ty.subst2 (.tick 1 c) c1a P = .hom k A (.tick 1 c) c := rfl
  have hrefl : DHasType Mode.runtime [] (.refl k c) (Ty.subst2 c (.refl 1 c) P) ⟨0, 0⟩ := by
    rw [hP0]
    exact DHasType.refl Mode.runtime [] k A c 1 hk hAs c_ty.toErased trivial
  have h := DHasType.dirJ Mode.runtime [] [] [] 1 A P c (.tick 1 c) (.refl k c) c1a
    1 2 ⟨0, 0⟩ ⟨0, 1⟩ (by decide)
    (by simp [P, Ty.Scoped, Term.Scoped, Ty.shift, Term.shift, c])
    c_ty.toErased (DHasType.tick Mode.runtime [] c A ⟨0, 1⟩ 1 c_ty).toErased
    (by decide) hrefl c1a_ty CtxAdd.nil
    (fun _ => by
      simp [P, Ty.Occurs, Ty.occurs, Term.occurs, Ty.shift, Term.shift, c])
  rw [hPq] at h
  simpa [backHomk, P, Ty.shift, Term.shift, A, c, Bidegree.add_def, Bidegree.onePos_def] using h




end QCDTT.Limits.StuckAndBackward
