/-
  Dependent port of the stress tests T1 / T2 / T3, nested-tick β, the open `r = 0`
  redex, and the Hom layer. Every typing judgment is a `DHasType` derivation, so the
  dependent application rule (`Ty.subst0 a B`, Π-guard) and the dependent
  subject migration are exercised on the paper's examples.
-/
import LeanProof.QCDTT.DReductionRules
import LeanProof.QCDTT.DExamples

namespace QCDTT
namespace DStress

abbrev A : Ty := .base 1
abbrev TA : Ty := .tensor A A

theorem hA : Ty.Closed A := rfl
theorem hTA : Ty.Closed TA := rfl
theorem hAs : Ty.Scoped 0 A := Ty.closed_imp_scoped0 hA
theorem hTAs : Ty.Scoped 0 TA := Ty.closed_imp_scoped0 hTA

def c : Term := .const 1
/-- Black-hole payload (erased by `lam_erase`). -/
def kA : Term := .const 1

theorem c_typed : DHasType Mode.runtime [] c A ⟨0, 1⟩ := DHasType.const Mode.runtime 1 1
theorem kA_typed : DHasType Mode.runtime [] kA A ⟨0, 1⟩ := DHasType.const Mode.runtime 1 1

/-- The `x : A @ d ⊢ x : A` instance of the dependent variable rule. -/
theorem var0 {μ : Mode} (d : Bidegree) :
    DHasType μ [⟨1, A, d⟩] (.var 0) A d :=
  DHasType.var_closed hA ⟨hAs, trivial⟩ (Ctx.VarAt.here_nil A d)

def d00 : Bidegree := ⟨0, 0⟩
def d01 : Bidegree := ⟨0, 1⟩
def d02 : Bidegree := ⟨0, 2⟩
def d11 : Bidegree := ⟨1, 1⟩
def d14 : Bidegree := ⟨1, 4⟩
def d05 : Bidegree := ⟨0, 5⟩
def d22 : Bidegree := ⟨2, 2⟩
def d13 : Bidegree := ⟨1, 3⟩
def d04 : Bidegree := ⟨0, 4⟩
def d23 : Bidegree := ⟨2, 3⟩
def d32 : Bidegree := ⟨3, 2⟩
def d43 : Bidegree := ⟨4, 3⟩
def d34 : Bidegree := ⟨3, 4⟩
def d25 : Bidegree := ⟨2, 5⟩
def d16 : Bidegree := ⟨1, 6⟩
def d07 : Bidegree := ⟨0, 7⟩

theorem deg_inner : d00 + rhat 1 * d01 + Bidegree.onePos = d11 := by decide
theorem deg_T1 : d00 + rhat 2 * d11 + Bidegree.onePos = d32 := by decide
theorem deg_T2 : d01 + rhat 0 * d32 + Bidegree.onePos = d43 := by decide

theorem c_tick_typed : DHasType Mode.runtime [] (.tick 1 c) A d02 := by
  simpa [d02, d01] using DHasType.tick Mode.runtime ([] : Ctx) c A d01 1 c_typed

/-! ## Shared terms -/

def body_xx : Term := .pair (.var 0) (.var 0)

theorem body_xx_typed (d : Bidegree) :
    DHasType Mode.runtime [⟨2, A, d⟩] body_xx TA (d + d) := by
  have hL := var0 (μ := Mode.runtime) d
  have hadd : CtxAdd [⟨1, A, d⟩] [⟨1, A, d⟩] [⟨2, A, d⟩] := CtxAdd.cons CtxAdd.nil
  exact DHasType.pair Mode.runtime _ _ _ A A (.var 0) (.var 0) d d hL hL hadd

/-- `λ^2 (x : A @ d₁₁). x ⊗ x : Π_2^{d₁₁} A.(A⊗A)`. The codomain is closed, so the
Π-guard is discharged by `Ty.not_occurs_of_closed`. -/
def lam_xx : Term := .lam 2 d11 A body_xx

theorem lam_xx_typed : DHasType Mode.runtime [] lam_xx (.pi 2 d11 A TA) d00 := by
  have e : d00 + 2 * d11 = d11 + d11 := by decide
  refine DHasType.lam Mode.runtime [] 2 A TA body_xx d11 d00 hAs ?_
    (fun _ => Ty.not_occurs_of_closed hTA 0)
  rw [e]
  exact body_xx_typed d11

def lam_id : Term := .lam 1 d01 A (.var 0)

theorem lam_id_typed : DHasType Mode.runtime [] lam_id (.pi 1 d01 A A) d00 := by
  have e : d00 + 1 * d01 = d01 := by decide
  refine DHasType.lam Mode.runtime [] 1 A A (.var 0) d01 d00 hAs ?_
    (fun _ => Ty.not_occurs_of_closed hA 0)
  rw [e]
  exact var0 d01

def inner : Term := .app 1 d01 lam_id c

theorem inner_typed : DHasType Mode.runtime [] inner A d11 :=
  DHasType.app_closed Mode.runtime [] [] [] 1 A A lam_id c d01 d00 0
    lam_id_typed c_typed (CtxAddMul.nil 1) (fun _ => trivial) (Nat.zero_le _) hA

def T1 : Term := .app 2 d11 lam_xx inner

theorem T1_typed : DHasType Mode.runtime [] T1 TA d32 :=
  DHasType.app_closed Mode.runtime [] [] [] 2 A TA lam_xx inner d11 d00 0
    lam_xx_typed inner_typed (CtxAddMul.nil 2) (fun _ => trivial) (Nat.zero_le _) hTA

theorem inner_beta : Step inner d11 (.tick 1 c) d02 := by
  have hstep := Step.beta 1 d01 d01 A (.var 0) c d00
    (deltaBeta_le_ambient 1 d01 d00)
  have hs : Term.subst0 c (.var 0) = c := Term.subst0_var0 _
  rw [hs] at hstep
  exact hstep

def T1_nf : Term := .tick 1 (.pair (.tick 1 c) (.tick 1 c))

theorem T1_nf_typed : DHasType Mode.runtime [] T1_nf TA d05 := by
  have hp := DHasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A A
    (.tick 1 c) (.tick 1 c) d02 d02 c_tick_typed c_tick_typed CtxAdd.nil
  exact DHasType.tick Mode.runtime ([] : Ctx) _ TA (d02 + d02) 1 hp

theorem T1_CbN_1 : Step T1 d32 (.tick 1 (.pair inner inner)) d23 := by
  have hstep := Step.beta 2 d11 d11 A body_xx inner d00
    (deltaBeta_le_ambient 2 d11 d00)
  have hs : Term.subst0 inner body_xx = .pair inner inner := by
    simp only [body_xx, Term.subst0_pair, Term.subst0_var0]
  rw [hs] at hstep
  exact hstep

theorem pair_inner_L :
    Step (.pair inner inner) d22 (.pair (.tick 1 c) inner) d13 :=
  Step.congPairL inner (.tick 1 c) inner d11 d11 1 inner_beta (by decide)

theorem T1_CbN_2 :
    Step (.tick 1 (.pair inner inner)) d23
         (.tick 1 (.pair (.tick 1 c) inner)) d14 :=
  Step.congTick 1 1 (.pair inner inner) (.pair (.tick 1 c) inner) d22
    pair_inner_L (by decide)

theorem pair_inner_R :
    Step (.pair (.tick 1 c) inner) d13
         (.pair (.tick 1 c) (.tick 1 c)) d04 :=
  Step.congPairR (.tick 1 c) inner (.tick 1 c) d02 d11 1 inner_beta (by decide)

theorem T1_CbN_3 :
    Step (.tick 1 (.pair (.tick 1 c) inner)) d14 T1_nf d05 :=
  Step.congTick 1 1 (.pair (.tick 1 c) inner)
    (.pair (.tick 1 c) (.tick 1 c)) d13 pair_inner_R (by decide)

/-- Dependent subject migration for the CbN β of `T1`. -/
theorem T1_CbN_typed_1 :
    DHasType Mode.runtime [] (.tick 1 (.pair inner inner)) TA d23 := by
  have h := DHasType.subject_migration_typing (μ := Mode.runtime)
    (Y := ([] : Ctx)) (Θ := ([] : Ctx)) (Γ := ([] : Ctx)) (A := A) (B := TA)
    (t := body_xx) (a := inner) (r := 2) (d₁ := d11) (d₂ := d00)
    (by have e : d00 + 2 * d11 = d11 + d11 := by decide
        rw [e]; exact body_xx_typed d11)
    inner_typed (fun h => absurd h (by decide)) (CtxAddMul.nil 2)
  have hs : Term.subst0 inner body_xx = .pair inner inner := by
    simp only [body_xx, Term.subst0_pair, Term.subst0_var0]
  rw [hs] at h
  exact h

theorem T1_CbN_typed_L :
    DHasType Mode.runtime [] (.tick 1 (.pair (.tick 1 c) inner)) TA d14 := by
  have hp := DHasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A A
    (.tick 1 c) inner d02 d11 c_tick_typed inner_typed CtxAdd.nil
  exact DHasType.tick Mode.runtime ([] : Ctx) _ TA (d02 + d11) 1 hp

/-! ## Stress test 2 — the black hole `λ^0 _. k` -/

def lam_erase : Term := .lam 0 d32 TA kA

theorem kA_unused : DHasType Mode.runtime [⟨0, TA, d32⟩] kA A d01 :=
  DHasType.const_unused 1 1 TA d32 hTAs

theorem lam_erase_typed : DHasType Mode.runtime [] lam_erase (.pi 0 d32 TA A) d01 := by
  have e : d01 + 0 * d32 = d01 := by decide
  refine DHasType.lam Mode.runtime [] 0 TA A kA d32 d01 hTAs ?_
    (fun _ => Ty.not_occurs_of_closed hA 0)
  rw [e]
  exact kA_unused

def T2 : Term := .app 0 d32 lam_erase T1

theorem T2_typed : DHasType Mode.runtime [] T2 A d43 :=
  DHasType.app_closed Mode.runtime [] [] [] 0 TA A lam_erase T1 d32 d01 0
    lam_erase_typed T1_typed.toErased (CtxAddMul.nil 0) (fun _ => trivial)
    (Nat.zero_le _) hA

theorem T2_CbN_beta : Step T2 d43 (.tick 6 kA) d07 := by
  have hstep := Step.beta 0 d32 d32 TA kA T1 d01
    (deltaBeta_le_ambient 0 d32 d01)
  have hs : Term.subst0 T1 kA = kA := Term.subst0_const _ _
  rw [hs] at hstep
  exact hstep

theorem T1_closed : Term.Closed T1 := by decide

/-- Dependent SM for the black-hole β: the erased payload is only required to be scoped. -/
theorem T2_CbN_typed : DHasType Mode.runtime [] (.tick 6 kA) A d07 := by
  have h := DHasType.subject_migration_typing_erased (μ := Mode.runtime)
    (Y := ([] : Ctx)) (Θ := ([] : Ctx)) (Γ := ([] : Ctx)) (A := TA) (B := A)
    (t := kA) (a := T1) (d₁ := d32) (d₂ := d01) (da := d32) (Δ := 0)
    kA_unused (by cases d32; rfl) (Nat.zero_le _)
    (fun hμ => by cases hμ) (Term.closed_imp_scoped0 T1_closed) (CtxAddMul.nil 0)
  have hs : Term.subst0 T1 kA = kA := Term.subst0_const _ _
  have e : Bidegree.shift (deltaBeta 0 d32) (d01 + rhat 0 * d32 + Bidegree.onePos) = d07 := by
    decide
  have t6 : tickAmount 0 d32 = 6 := by decide
  rw [e, t6, hs] at h
  exact h

/-! ## Nested-tick β -/

def lam_id_tt : Term := .tick 1 (.tick 1 lam_id)

theorem lam_id_tt_typed :
    DHasType Mode.runtime [] lam_id_tt (.pi 1 d01 A A) ⟨0, 2⟩ := by
  have h1 := DHasType.tick Mode.runtime ([] : Ctx) lam_id (.pi 1 d01 A A) d00 1
    lam_id_typed
  exact DHasType.tick Mode.runtime ([] : Ctx) _ (.pi 1 d01 A A) _ 1 h1

def hoApp : Term := .app 1 d01 lam_id_tt c

theorem hoApp_typed : DHasType Mode.runtime [] hoApp A d13 :=
  DHasType.app_closed Mode.runtime [] [] [] 1 A A lam_id_tt c d01 ⟨0, 2⟩ 0
    lam_id_tt_typed c_typed (CtxAddMul.nil 1) (fun _ => trivial) (Nat.zero_le _) hA

theorem lam_id_tt_peel : Term.peelTicks lam_id_tt = (2, lam_id) := rfl

theorem hoApp_beta_tick : Step hoApp d13 (.tick 3 c) d04 := by
  have hf : Term.peelTicks lam_id_tt = (2, .lam 1 d01 A (.var 0)) := lam_id_tt_peel
  have hstep := Step.beta_tick 1 2 d01 d01 A lam_id_tt (.var 0) c d00 hf (by decide)
    (deltaBeta_le_ambient_tick 1 2 d01 d00)
  have hs : Term.subst0 c (.var 0) = c := Term.subst0_var0 _
  rw [hs] at hstep
  exact hstep

theorem hoApp_beta_tick_typed : DHasType Mode.runtime [] (.tick 3 c) A d04 := by
  have hbody : DHasType Mode.runtime [⟨1, A, d01⟩] (.var 0) A (d00 + 1 * d01) := by
    have e : d00 + 1 * d01 = d01 := by decide
    rw [e]; exact var0 d01
  have h := DHasType.beta_contract_tick (r := 1) (d₁ := d01) (d₂ := d00) 2
    (dsubst_typing hbody c_typed (fun _ => c_typed.toErased) (CtxAddMul.nil 1))
  have hs : Term.subst0 c (.var 0) = c := Term.subst0_var0 _
  have e : Bidegree.shift (deltaBeta 1 d01)
      ((⟨d00.pos, d00.neg + 2⟩ : Bidegree) + rhat 1 * d01 + Bidegree.onePos) = d04 := by
    decide
  have t3 : 2 + tickAmount 1 d01 = 3 := by decide
  rw [e, t3, hs] at h
  exact h

/-! ## Open `r = 0` argument with a free `y :_1` -/

def Γy : Ctx := [⟨1, A, d01⟩]
def Γz : Ctx := [⟨0, A, d01⟩]

def openRedex : Term := .app 0 d01 (.lam 0 d01 A (.var 1)) (.var 0)

theorem open_body_typed :
    DHasType Mode.erased [⟨0, A, d01⟩, ⟨1, A, d01⟩] (.var 1) A d01 :=
  DHasType.var_closed hA ⟨hAs, hAs, trivial⟩
    (Ctx.VarAt.there (e := ⟨0, A, d01⟩) rfl (Ctx.VarAt.here_nil A d01))

theorem open_arg_typed : DHasType Mode.erased Γz (.var 0) A d01 :=
  DHasType.varZero_closed (Γ := Γz) hA (show Ctx.WF Γz from ⟨hAs, trivial⟩)
    (show Ctx.isZero Γz from ⟨rfl, trivial⟩) Ctx.Lookup.here rfl

theorem open_fun_typed :
    DHasType Mode.erased Γy (.lam 0 d01 A (.var 1)) (.pi 0 d01 A A) d01 := by
  have e : d01 + 0 * d01 = d01 := by decide
  refine DHasType.lam Mode.erased Γy 0 A A (.var 1) d01 d01 hAs ?_
    (fun _ => Ty.not_occurs_of_closed hA 0)
  rw [e]
  exact open_body_typed

theorem openRedex_typed :
    DHasType Mode.erased Γy openRedex A (d01 + d01 + Bidegree.onePos) :=
  DHasType.app_closed Mode.erased Γy Γz Γy 0 A A (.lam 0 d01 A (.var 1)) (.var 0)
    d01 d01 0 open_fun_typed open_arg_typed (CtxAdd.cons CtxAdd.nil)
    (fun _ => ⟨rfl, trivial⟩) (Nat.zero_le _) hA

theorem openRedex_beta :
    Step openRedex (d01 + rhat 0 * d01 + Bidegree.onePos)
      (.tick 2 (.var 0)) (Bidegree.shift 1 (d01 + rhat 0 * d01 + Bidegree.onePos)) := by
  have hstep := Step.beta 0 d01 d01 A (.var 1) (.var 0) d01
    (deltaBeta_le_ambient 0 d01 d01)
  have hs : Term.subst0 (.var 0) (.var 1) = .var 0 := by
    simp [Term.subst0, Term.subst]
  rw [hs] at hstep
  exact hstep

/-- SM in the open context `Γy`; `y :_1` survives with multiplicity 1. -/
theorem openRedex_SM :
    DHasType Mode.erased Γy (.tick 2 (.var 0)) A ⟨0, 3⟩ := by
  have h := DHasType.subject_migration_typing_erased (μ := Mode.erased) (Y := Γy)
    (Θ := Γz) (Γ := Γy) (A := A) (B := A) (t := .var 1) (a := .var 0)
    (d₁ := d01) (d₂ := d01) (da := d01) (Δ := 0)
    open_body_typed (by cases d01; rfl) (Nat.zero_le _)
    (fun _ => by simpa [Γz, Ctx.zeroCtx, Ctx.zeroify] using open_arg_typed)
    (by simp [Γy, Term.Scoped])
    (CtxAdd.cons CtxAdd.nil)
  have hs : Term.subst0 (.var 0) (.var 1) = .var 0 := by
    simp [Term.subst0, Term.subst]
  have t2 : tickAmount 0 d01 = 2 := by decide
  have e : Bidegree.shift (deltaBeta 0 d01) (d01 + rhat 0 * d01 + Bidegree.onePos) =
      ⟨0, 3⟩ := by decide
  rw [e, t2, hs] at h
  exact h

/-! ## Hom layer: cell, refl, comp-refl-l -/

def c1 : Term := .cell 1 A c (.tick 1 c) 1

theorem c1_typed :
    DHasType Mode.runtime [] c1 (.hom 1 A c (.tick 1 c)) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime ([] : Ctx) 1 A c (.tick 1 c) 1 2 1
    (by decide) hAs c_typed.toErased c_tick_typed.toErased
    trivial (by decide) (by decide)

def r1 : Term := .refl 1 c

theorem r1_typed :
    DHasType Mode.runtime [] r1 (.hom 1 A c c) ⟨0, 0⟩ :=
  DHasType.refl Mode.runtime ([] : Ctx) 1 A c 1
    (by decide) hAs c_typed.toErased trivial

theorem comp_refl_c1_typed :
    DHasType Mode.runtime [] (.comp 1 r1 c1) (.hom 1 A c (.tick 1 c))
      ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos) :=
  DHasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 1 A
    c c (.tick 1 c) r1 c1 ⟨0, 0⟩ ⟨0, 1⟩
    (by decide) r1_typed c1_typed CtxAdd.nil

theorem comp_refl_c1_step :
    Step (.comp 1 r1 c1) ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)
      (.tick 1 c1)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) ∧
    DHasType Mode.runtime [] (.tick 1 c1) (.hom 1 A c (.tick 1 c))
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) :=
  DHasType.subject_migration_comp_refl_l c1_typed

/-! ## Groupoid inverse and whiskering -/

def c4 : Term := .cell 4 A c c 0

theorem c4_typed :
    DHasType Mode.runtime [] c4 (.hom 4 A c c) ⟨0, 0⟩ :=
  DHasType.cell Mode.runtime ([] : Ctx) 4 A c c 1 1 0
    (by decide) hAs c_typed.toErased c_typed.toErased
    trivial (by decide) (by decide)

theorem inv_cancel_c4 :
    Step (.comp 4 c4 (.inv 4 c4))
        ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos)
        (.tick (2 * ((⟨0, 0⟩ : Bidegree).pos + (⟨0, 0⟩ : Bidegree).neg) + 1) (.refl 4 c))
        (Bidegree.shift (2 * (⟨0, 0⟩ : Bidegree).pos + 1)
          ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos)) ∧
    DHasType Mode.runtime []
      (.tick (2 * ((⟨0, 0⟩ : Bidegree).pos + (⟨0, 0⟩ : Bidegree).neg) + 1) (.refl 4 c))
      (.hom 4 A c c)
      (Bidegree.shift (2 * (⟨0, 0⟩ : Bidegree).pos + 1)
        ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos)) :=
  DHasType.subject_migration_inv_cancel_r (by decide) trivial hAs
    c_typed.toErased c4_typed

def c2 : Term := .cell 2 A c (.tick 1 c) 1

theorem c2_typed :
    DHasType Mode.runtime [] c2 (.hom 2 A c (.tick 1 c)) ⟨0, 1⟩ :=
  DHasType.cell Mode.runtime ([] : Ctx) 2 A c (.tick 1 c) 1 2 1
    (by decide) hAs c_typed.toErased c_tick_typed.toErased
    trivial (by decide) (by decide)

theorem whiskerL_refl_c2 :
    Step (.whiskerL 1 (.refl 1 c) c2)
        ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)
        (.tick 1 c2)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) ∧
    DHasType Mode.runtime [] (.tick 1 c2) (.hom 2 A c (.tick 1 c))
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) :=
  DHasType.subject_migration_whiskerL_refl c2_typed

/-! ## Transport and dirJ at refl -/

def c' : Term := kA

theorem c'_typed : DHasType Mode.runtime [] c' A ⟨0, 1⟩ := kA_typed

def r2 : Term := .refl 2 c

theorem r2_typed :
    DHasType Mode.runtime [] r2 (.hom 2 A c c) ⟨0, 0⟩ :=
  DHasType.refl Mode.runtime ([] : Ctx) 2 A c 1
    (by decide) hAs c_typed.toErased trivial

theorem transport_refl_c_typed :
    DHasType Mode.runtime [] (.transport r1 c') A
      ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos) :=
  DHasType.transport Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx)
    A A c c r1 c' 1 1 ⟨0, 0⟩ ⟨0, 1⟩
    hAs c_typed.toErased c_typed.toErased (by decide)
    r1_typed c'_typed CtxAdd.nil

theorem transport_refl_c_step :
    Step (.transport r1 c') ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)
      (.tick 1 c')
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) ∧
    DHasType Mode.runtime [] (.tick 1 c') A
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) :=
  DHasType.subject_migration_transport_refl (A := A) (B := A) (p := c) (q := c)
    (dp := 1) (dq := 1) hAs c_typed.toErased c_typed.toErased (by decide)
    r1_typed c'_typed CtxAdd.nil

theorem dirJ_refl_c_typed :
    DHasType Mode.runtime [] (.dirJ A c r2) A
      (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos) :=
  DHasType.dirJ Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 2 A A c c c r2
    1 1 ⟨0, 1⟩ ⟨0, 0⟩
    (by decide) hAs c_typed.toErased c_typed.toErased (by decide)
    c_typed r2_typed CtxAdd.nil (fun _ => Ty.not_occurs_of_closed hA 0)

theorem dirJ_refl_c_step :
    Step (.dirJ A c r2) (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
      (.tick 1 c)
      (Bidegree.shift 1 (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType Mode.runtime [] (.tick 1 c) A
      (Bidegree.shift 1 (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) :=
  DHasType.subject_migration_dirJ_refl (A := A) (P := A) (k := 2) (p := c) (q := c)
    (dp := 1) (dq := 1) (by decide) hAs c_typed.toErased c_typed.toErased (by decide)
    c_typed r2_typed CtxAdd.nil

/-! ## Stress test T3: k = 4 groupoid collapse -/

def φ4 : Term := .cell 4 A c c 3

theorem φ4_typed :
    DHasType Mode.runtime [] φ4 (.hom 4 A c c) ⟨0, 3⟩ :=
  DHasType.cell Mode.runtime ([] : Ctx) 4 A c c 1 1 3
    (by decide) hAs c_typed.toErased c_typed.toErased
    trivial
    (by rw [deltaMin_ge4 (by decide)]; decide)
    (by decide)

def T3 : Term := .comp 4 φ4 (.inv 4 φ4)

private theorem T3_deg :
    (⟨0, 3⟩ : Bidegree) + ⟨0, 3⟩ + Bidegree.onePos = ⟨1, 6⟩ := by
  apply Bidegree.ext <;> decide

private theorem T3_shift : Bidegree.shift 1 (⟨1, 6⟩ : Bidegree) = ⟨0, 7⟩ := by
  apply Bidegree.ext <;> decide

private theorem T3_tick :
    2 * ((⟨0, 3⟩ : Bidegree).pos + (⟨0, 3⟩ : Bidegree).neg) + 1 = 7 := by
  decide

theorem T3_typed : DHasType Mode.runtime [] T3 (.hom 4 A c c) ⟨1, 6⟩ := by
  have hinv := DHasType.inv Mode.runtime ([] : Ctx) 4 A c c φ4 ⟨0, 3⟩
    (by decide) trivial φ4_typed
  have h := DHasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 4 A
    c c c φ4 (.inv 4 φ4) ⟨0, 3⟩ ⟨0, 3⟩
    (by decide) φ4_typed hinv CtxAdd.nil
  simpa [T3, T3_deg] using h

theorem T3_Groupoid_Collapse :
    Step T3 ⟨1, 6⟩ (.tick 7 (.refl 4 c)) ⟨0, 7⟩ := by
  have h := Step.inv_cancel_r 4 φ4 c ⟨0, 3⟩ (by decide)
  simpa [T3, T3_deg, T3_shift, T3_tick] using h

theorem T3_collapse_typed :
    Step T3 ⟨1, 6⟩ (.tick 7 (.refl 4 c)) ⟨0, 7⟩ ∧
    DHasType Mode.runtime [] (.tick 7 (.refl 4 c)) (.hom 4 A c c) ⟨0, 7⟩ := by
  have h := DHasType.subject_migration_inv_cancel_r (μ := Mode.runtime)
      (Γ := ([] : Ctx)) (k := 4) (A := A) (p := c) (q := c) (phi := φ4)
      (d := ⟨0, 3⟩) (dp := 1)
      (by decide) trivial hAs c_typed.toErased φ4_typed
  refine ⟨?_, ?_⟩
  · simpa [T3, T3_deg, T3_shift, T3_tick] using h.1
  · simpa [T3_deg, T3_shift, T3_tick] using h.2

/-! ## Positive potential: congruence under `inv`, `comp` -/

def r4 : Term := .refl 4 c

theorem r4_typed :
    DHasType Mode.runtime [] r4 (.hom 4 A c c) ⟨0, 0⟩ :=
  DHasType.refl Mode.runtime ([] : Ctx) 4 A c 1
    (by decide) hAs c_typed.toErased trivial

def dPos : Bidegree := (⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos

theorem dPos_eq : dPos = ⟨1, 0⟩ := by
  apply Bidegree.ext <;> decide

def φpos : Term := .comp 4 r4 c4

theorem φpos_typed :
    DHasType Mode.runtime [] φpos (.hom 4 A c c) dPos :=
  DHasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 4 A
    c c c r4 c4 ⟨0, 0⟩ ⟨0, 0⟩
    (by decide) r4_typed c4_typed CtxAdd.nil

theorem φpos_step :
    Step φpos dPos (.tick 1 c4) (Bidegree.shift 1 dPos) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos).pos := by
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  simpa [φpos, r4, dPos] using Step.comp_refl_l 4 c c4 ⟨0, 0⟩ hpos

def T3pos : Term := .comp 4 φpos (.inv 4 φpos)

def dT : Bidegree := dPos + dPos + Bidegree.onePos

theorem T3pos_typed :
    DHasType Mode.runtime [] T3pos (.hom 4 A c c) dT := by
  have hinv := DHasType.inv Mode.runtime ([] : Ctx) 4 A c c φpos dPos
    (by decide) trivial φpos_typed
  exact DHasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 4 A
    c c c φpos (.inv 4 φpos) dPos dPos
    (by decide) φpos_typed hinv CtxAdd.nil

end DStress
end QCDTT
