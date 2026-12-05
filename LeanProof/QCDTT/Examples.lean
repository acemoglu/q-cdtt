/-
  Q-CDTT — Stress tests T1 / T2, nested-tick β, internal cubes.

  Applications are self-describing `Term.app r da f a` with the annotation `da`
  read off the typing rule (`da = 𝒮_Δ(d₁)`).  Consequently the untyped
  `Step` has a *unique* β-contraction for each redex (Δ_β, τ are functions of
  `(r, da)`): see `T2_beta_unique`.
-/
import LeanProof.QCDTT.Reduction
import LeanProof.QCDTT.DirectedCubical
import LeanProof.QCDTT.DerivedCells

namespace QCDTT
namespace Stress
open DirectedCubical

abbrev A : Ty := .base 1
abbrev TA : Ty := .tensor A A

theorem hA : Ty.Closed A := rfl
theorem hTA : Ty.Closed TA := rfl

def c : Term := .const 1
/-- Black-hole payload (erased by `lam_erase`). -/
def kA : Term := .const 1

theorem c_typed : HasType.runtime [] c A ⟨0, 1⟩ := HasType.const Mode.runtime 1 1
theorem kA_typed : HasType.runtime [] kA A ⟨0, 1⟩ := HasType.const Mode.runtime 1 1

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
theorem deg_T1_nf : d00 + rhat 2 * d02 + Bidegree.onePos = d14 := by decide
theorem deg_T2 : d01 + rhat 0 * d32 + Bidegree.onePos = d43 := by decide
theorem deg_T2_23 : d01 + rhat 0 * d23 + Bidegree.onePos = d34 := by decide
theorem deg_T2_14 : d01 + rhat 0 * d14 + Bidegree.onePos = d25 := by decide
theorem deg_T2_05 : d01 + rhat 0 * d05 + Bidegree.onePos = d16 := by decide

theorem c_tick_typed : HasType.runtime [] (.tick 1 c) A d02 := by
  simpa [d02, d01] using HasType.tick Mode.runtime ([] : Ctx) c A d01 1 c_typed

/-! ## Shared terms -/

def body_xx : Term := .pair (.var 0) (.var 0)

theorem body_xx_typed (d : Bidegree) :
    HasType.runtime [⟨2, A, d⟩] body_xx TA (d + d) := by
  have hL := HasType.var0 (μ := Mode.runtime) A d hA
  have hadd : CtxAdd [⟨1, A, d⟩] [⟨1, A, d⟩] [⟨2, A, d⟩] := CtxAdd.cons CtxAdd.nil
  exact HasType.pair Mode.runtime _ _ _ A A (.var 0) (.var 0) d d hL hL hadd

/-- `λ^2 (x : A @ d₁₁). x ⊗ x : Π_2^{d₁₁} A.(A⊗A)`. -/
def lam_xx : Term := .lam 2 d11 A body_xx

theorem lam_xx_typed : HasType.runtime [] lam_xx (.pi 2 d11 A TA) d00 := by
  have e : d00 + 2 * d11 = d11 + d11 := by decide
  refine HasType.lam Mode.runtime [] 2 A TA body_xx d11 d00 hA ?_
  rw [e]
  exact body_xx_typed d11

/-- `λ^1 (x : A @ ⟨0,1⟩). x`. -/
def lam_id : Term := .lam 1 d01 A (.var 0)

theorem lam_id_typed : HasType.runtime [] lam_id (.pi 1 d01 A A) d00 := by
  have e : d00 + 1 * d01 = d01 := by decide
  refine HasType.lam Mode.runtime [] 1 A A (.var 0) d01 d00 hA ?_
  rw [e]
  exact HasType.var0 A d01 hA

def inner : Term := .app 1 d01 lam_id c

theorem inner_typed : HasType.runtime [] inner A d11 := by
  have h := HasType.app Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 1 A A
    lam_id c d01 d00 0 lam_id_typed c_typed (CtxAddMul.nil 1) (fun _ => trivial)
    (Nat.zero_le _) hA
  exact h

def T1 : Term := .app 2 d11 lam_xx inner

theorem T1_typed : HasType.runtime [] T1 TA d32 := by
  exact HasType.app Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 2 A TA
    lam_xx inner d11 d00 0 lam_xx_typed inner_typed (CtxAddMul.nil 2) (fun _ => trivial)
    (Nat.zero_le _) hTA

example : d32.mass = 5 := rfl

theorem inner_beta : Step inner d11 (.tick 1 c) d02 := by
  have hstep := Step.beta 1 d01 d01 A (.var 0) c d00
    (deltaBeta_le_ambient 1 d01 d00)
  have hs : Term.subst0 c (.var 0) = c := Term.subst0_var0 _
  rw [hs] at hstep
  exact hstep

def T1_nf : Term := .tick 1 (.pair (.tick 1 c) (.tick 1 c))

/-!
## Stress test 1 — CbN only

`T1`'s argument has multiplicity `r = 2`. `Cong-App-R` fires only for erased
arguments (`r = 0`), so the argument is not reduced before β (call-by-name).
Call-by-value for `r ≥ 1` is not part of the calculus.
-/

/-- Normal form of the CbN branch, typed at `⟨0,5⟩`. -/
theorem T1_nf_typed : HasType.runtime [] T1_nf TA d05 := by
  have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A A
    (.tick 1 c) (.tick 1 c) d02 d02 c_tick_typed c_tick_typed CtxAdd.nil
  have h := HasType.tick Mode.runtime ([] : Ctx) _ TA (d02 + d02) 1 hp
  exact h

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

/-- Right component first: `inner ⊗ inner ▹ inner ⊗ tick 1 c` at `⟨2,2⟩ → ⟨1,3⟩`. -/
theorem pair_inner_R' :
    Step (.pair inner inner) d22 (.pair inner (.tick 1 c)) d13 :=
  Step.congPairR inner inner (.tick 1 c) d11 d11 1 inner_beta (by decide)

/-- Tick wrapper of `pair_inner_R'`. -/
theorem T1_CbN_2' :
    Step (.tick 1 (.pair inner inner)) d23
         (.tick 1 (.pair inner (.tick 1 c))) d14 :=
  Step.congTick 1 1 (.pair inner inner) (.pair inner (.tick 1 c)) d22
    pair_inner_R' (by decide)

/-- After the right component, reduce the left: `⟨1,3⟩ → ⟨0,4⟩`. -/
theorem pair_inner_L' :
    Step (.pair inner (.tick 1 c)) d13
         (.pair (.tick 1 c) (.tick 1 c)) d04 :=
  Step.congPairL inner (.tick 1 c) (.tick 1 c) d11 d02 1 inner_beta (by decide)

/-- Tick wrapper of `pair_inner_L'`, closing the right-first face at `T1_nf`. -/
theorem T1_CbN_3' :
    Step (.tick 1 (.pair inner (.tick 1 c))) d14 T1_nf d05 :=
  Step.congTick 1 1 (.pair inner (.tick 1 c))
    (.pair (.tick 1 c) (.tick 1 c)) d13 pair_inner_L' (by decide)

/-- Open-context-capable SM applied to the CbN β of `T1` (`da = d₁₁`). -/
theorem T1_CbN_typed_1 : HasType.runtime [] (.tick 1 (.pair inner inner)) TA d23 := by
  have h := subject_migration_typing_closed (μ := Mode.runtime)
    (t := body_xx) (a := inner) (r := 2) (d₁ := d11) (d₂ := d00)
    (by have e : d00 + 2 * d11 = d11 + d11 := by decide
        rw [e]; exact body_xx_typed d11) inner_typed
  have hs : Term.subst0 inner body_xx = .pair inner inner := by
    simp only [body_xx, Term.subst0_pair, Term.subst0_var0]
  rw [hs] at h
  exact h

/-- Left-first face of the CbN diamond, typed at `⟨1,4⟩`. -/
theorem T1_CbN_typed_L :
    HasType.runtime [] (.tick 1 (.pair (.tick 1 c) inner)) TA d14 := by
  have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A A
    (.tick 1 c) inner d02 d11 c_tick_typed inner_typed CtxAdd.nil
  have h := HasType.tick Mode.runtime ([] : Ctx) _ TA (d02 + d11) 1 hp
  exact h

/-- Right-first face of the CbN diamond, typed at `⟨1,4⟩`. -/
theorem T1_CbN_typed_R :
    HasType.runtime [] (.tick 1 (.pair inner (.tick 1 c))) TA d14 := by
  have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A A
    inner (.tick 1 c) d11 d02 inner_typed c_tick_typed CtxAdd.nil
  have h := HasType.tick Mode.runtime ([] : Ctx) _ TA (d11 + d02) 1 hp
  exact h

example : degFinal 2 d11 d00 = d05 := by decide

example : Bidegree.shift 1 (Bidegree.shift (rhat 2 * d11.pos) (degInit 2 d11 d00)) =
    degFinal 2 d11 d00 :=
  confluence_CbV_pos (by decide) d11 d00

example : Bidegree.shift (rhat 2 * d11.pos) (Bidegree.shift 1 (degInit 2 d11 d00)) =
    degFinal 2 d11 d00 :=
  confluence_CbN_pos (by decide) d11 d00

/-! ## Stress test 2 — the black hole `λ^0 _. k` -/

/-- `λ^0 (_ : A⊗A @ d₃₂). k : Π_0^{d₃₂} (A⊗A).A`. -/
def lam_erase : Term := .lam 0 d32 TA kA

theorem kA_unused : HasType.runtime [⟨0, TA, d32⟩] kA A d01 :=
  HasType.const_unused 1 1 TA d32 hTA

theorem lam_erase_typed : HasType.runtime [] lam_erase (.pi 0 d32 TA A) d01 := by
  have e : d01 + 0 * d32 = d01 := by decide
  refine HasType.lam Mode.runtime [] 0 TA A kA d32 d01 hTA ?_
  rw [e]
  exact kA_unused

def T2 : Term := .app 0 d32 lam_erase T1

theorem T2_typed : HasType.runtime [] T2 A d43 := by
  exact HasType.app Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 0 TA A
    lam_erase T1 d32 d01 0 lam_erase_typed T1_typed.toErased (CtxAddMul.nil 0)
    (fun _ => trivial) (Nat.zero_le _) hA

example : d43.mass = 7 := rfl

/-- CbN single step `S₄`: `⟨4,3⟩ → ⟨0,7⟩`, `Δ_β = 4`, `τ = 6`. -/
theorem T2_CbN_beta : Step T2 d43 (.tick 6 kA) d07 := by
  have hstep := Step.beta 0 d32 d32 TA kA T1 d01
    (deltaBeta_le_ambient 0 d32 d01)
  have hs : Term.subst0 T1 kA = kA := Term.subst0_const _ _
  rw [hs] at hstep
  exact hstep

/-- Constants are normal. -/
theorem const_no_step (dc : Nat) (d : Bidegree) (t' : Term) (d' : Bidegree) :
    ¬ Step (.const dc) d t' d' := by
  intro h; cases h

/-- The black-hole abstraction is a normal form (its body is a constant). -/
theorem lam_erase_no_step (d : Bidegree) (t' : Term) (d' : Bidegree) :
    ¬ Step (.lam 0 d32 TA kA) d t' d' := by
  intro h
  cases h with
  | congLam _ _ _ _ _ _ _ ht _ => exact const_no_step _ _ _ _ ht

/--
**Unique β for `T2`.**  Any step of the `T2` redex that produces a `tick`
head is the β-contraction with `Δ_β = 4`, `τ = 6`: the annotation `da = d₃₂`
stored in the node fixes both, so no alternate `(d₁, d₂)` decomposition
exists.
-/
theorem T2_beta_unique {t' : Term} {d' : Bidegree} (h : Step T2 d43 t' d')
    (ht : ∃ n u, t' = .tick n u) : t' = .tick 6 kA ∧ d' = d07 := by
  generalize hD : d43 = D at h
  unfold T2 lam_erase at h
  cases h with
  | beta r da bd1 A' t a d₂ hΔ =>
      refine ⟨?_, ?_⟩
      · simp [Term.subst0, Term.subst, kA, deltaBeta, tickAmount, rmin1, d32]
      · rw [← hD]; decide
  | beta_tick r m da bd1 A' f t a d₂ hf hm hΔ =>
      simp only [Term.peelTicks, Prod.mk.injEq] at hf
      omega
  | congAppL r da f f' a d₂ Δf hf hΔ =>
      exact absurd hf (lam_erase_no_step _ _ _)
  | congAppR r da f a a' d₂ Δa ha hΔ hr =>
      obtain ⟨n, u, hh⟩ := ht
      cases hh

theorem T2_CbN_typed : HasType.runtime [] (.tick 6 kA) A d07 := by
  have h := subject_migration_typing_erased (μ := Mode.runtime) (Y := ([] : Ctx))
    (Θ := ([] : Ctx)) (Γ := ([] : Ctx)) (A := TA) (B := A) (t := kA) (a := T1)
    (d₁ := d32) (d₂ := d01) (da := d32) (Δ := 0)
    kA_unused (by cases d32; rfl) (Nat.zero_le _)
    (fun hμ => by cases hμ) (CtxAddMul.nil 0)
  have hs : Term.subst0 T1 kA = kA := Term.subst0_const _ _
  have e : Bidegree.shift (deltaBeta 0 d32) (d01 + rhat 0 * d32 + Bidegree.onePos) = d07 := by
    decide
  have t6 : tickAmount 0 d32 = 6 := by decide
  rw [e, t6, hs] at h
  exact h

/-! ### T2 CbV: Cong-App-R with annotation update, then β at the NF argument -/

def T1_mid1 : Term := .tick 1 (.pair inner inner)
def T1_mid2 : Term := .tick 1 (.pair (.tick 1 c) inner)

/-- CbV₁: `⟨4,3⟩ → ⟨3,4⟩`; the annotation `d₃₂` migrates to `d₂₃`. -/
theorem T2_CbV_1 : Step T2 d43 (.app 0 d23 lam_erase T1_mid1) d34 :=
  Step.congAppR 0 d32 lam_erase T1 T1_mid1 d01 1 T1_CbN_1 (by decide) rfl

/-- CbV₂: `⟨3,4⟩ → ⟨2,5⟩`, annotation `d₂₃ ↦ d₁₄`. -/
theorem T2_CbV_2 :
    Step (.app 0 d23 lam_erase T1_mid1) d34 (.app 0 d14 lam_erase T1_mid2) d25 :=
  Step.congAppR 0 d23 lam_erase T1_mid1 T1_mid2 d01 1 T1_CbN_2 (by decide) rfl

/-- CbV₃: `⟨2,5⟩ → ⟨1,6⟩`, annotation `d₁₄ ↦ d₀₅`. -/
theorem T2_CbV_3 :
    Step (.app 0 d14 lam_erase T1_mid2) d25 (.app 0 d05 lam_erase T1_nf) d16 :=
  Step.congAppR 0 d14 lam_erase T1_mid2 T1_nf d01 1 T1_CbN_3 (by decide) rfl

/-- CbV₄: β at the NF argument `⟨0,5⟩`: `⟨1,6⟩ → ⟨0,7⟩`, same `tick 6 k_A`. -/
theorem T2_CbV_4 :
    Step (.app 0 d05 lam_erase T1_nf) d16 (.tick 6 kA) d07 := by
  have hstep := Step.beta 0 d05 d32 TA kA T1_nf d01
    (deltaBeta_le_ambient 0 d05 d01)
  have hs : Term.subst0 T1_nf kA = kA := Term.subst0_const _ _
  rw [hs] at hstep
  exact hstep

/-- The CbN and CbV schedules of `T2` land on the identical normal form. -/
theorem T2_CbV_nf_eq_CbN_nf : (.tick 6 kA : Term) = .tick 6 kA := rfl

example : degFinal 0 d32 d01 = d07 := by decide

example : Bidegree.shift 1 (Bidegree.shift d32.pos (degInit 0 d32 d01)) =
    Bidegree.shift (1 + d32.pos) (degInit 0 d32 d01) :=
  confluence_zero d32 d01

/-! ## Nested-tick β (`beta_tick` / `peelTicks`) -/

/-- `tick 1 (tick 1 (λ^1 x. x))`: a suspended identity under two kinetic ticks. -/
def lam_id_tt : Term := .tick 1 (.tick 1 lam_id)

theorem lam_id_tt_typed :
    HasType.runtime [] lam_id_tt (.pi 1 d01 A A) ⟨0, 2⟩ := by
  have h1 := HasType.tick Mode.runtime ([] : Ctx) lam_id (.pi 1 d01 A A) d00 1 lam_id_typed
  have h2 := HasType.tick Mode.runtime ([] : Ctx) _ (.pi 1 d01 A A) _ 1 h1
  exact h2

/-- Higher-order application of the ticked identity to `c`. -/
def hoApp : Term := .app 1 d01 lam_id_tt c

theorem hoApp_typed : HasType.runtime [] hoApp A d13 := by
  exact HasType.app Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 1 A A
    lam_id_tt c d01 ⟨0, 2⟩ 0 lam_id_tt_typed c_typed (CtxAddMul.nil 1)
    (fun _ => trivial) (Nat.zero_le _) hA

theorem lam_id_tt_peel : Term.peelTicks lam_id_tt = (2, lam_id) := rfl

/-- `tick*(λ)` never sticks: `beta_tick` absorbs the spine mass `m = 2`. -/
theorem hoApp_beta_tick :
    Step hoApp d13 (.tick 3 c) d04 := by
  have hf : Term.peelTicks lam_id_tt = (2, .lam 1 d01 A (.var 0)) := lam_id_tt_peel
  have hstep := Step.beta_tick 1 2 d01 d01 A lam_id_tt (.var 0) c d00 hf (by decide)
    (deltaBeta_le_ambient_tick 1 2 d01 d00)
  have hs : Term.subst0 c (.var 0) = c := Term.subst0_var0 _
  rw [hs] at hstep
  exact hstep

/-- Subject migration for the nested-tick β (via `beta_tick` SM). -/
theorem hoApp_beta_tick_typed : HasType.runtime [] (.tick 3 c) A d04 := by
  have h := subject_migration_typing_tick (μ := Mode.runtime) (Y := ([] : Ctx))
    (Θ := ([] : Ctx)) (Γ := ([] : Ctx)) (A := A) (B := A) (t := .var 0) (a := c)
    (r := 1) (d₁ := d01) (d₂ := d00) 2
    (by have e : d00 + 1 * d01 = d01 := by decide
        rw [e]; exact HasType.var0 A d01 hA)
    c_typed (fun _ => c_typed.toErased) (CtxAddMul.nil 1)
  have hs : Term.subst0 c (.var 0) = c := Term.subst0_var0 _
  have e : Bidegree.shift (deltaBeta 1 d01)
      ((⟨d00.pos, d00.neg + 2⟩ : Bidegree) + rhat 1 * d01 + Bidegree.onePos) = d04 := by
    decide
  have t3 : 2 + tickAmount 1 d01 = 3 := by decide
  rw [e, t3, hs] at h
  exact h

/-! ## OPEN `r = 0` argument with a free `y :_1` (zeroed in the argument context) -/

/-- Ambient open context `y :_1 A @ d₀₁`. -/
def Γy : Ctx := [⟨1, A, d01⟩]
/-- The erased argument's context: `y` zeroed. -/
def Γz : Ctx := [⟨0, A, d01⟩]

/-- `(λ^0 z. y) @_{0,d₀₁} y` — the argument `y` is used only erased (`Var-Zero`). -/
def openRedex : Term := .app 0 d01 (.lam 0 d01 A (.var 1)) (.var 0)

theorem open_body_typed :
    HasType.erased [⟨0, A, d01⟩, ⟨1, A, d01⟩] (.var 1) A d01 :=
  HasType.var Mode.erased _ 1 A d01 hA
    (Ctx.VarAt.there (e := ⟨0, A, d01⟩) rfl (Ctx.VarAt.here Ctx.isZero_nil))

theorem open_arg_typed : HasType.erased Γz (.var 0) A d01 :=
  HasType.varZero Γz 0 A d01 hA ⟨rfl, trivial⟩ Ctx.Lookup.here rfl

theorem open_fun_typed :
    HasType.erased Γy (.lam 0 d01 A (.var 1)) (.pi 0 d01 A A) d01 := by
  have e : d01 + 0 * d01 = d01 := by decide
  refine HasType.lam Mode.erased Γy 0 A A (.var 1) d01 d01 hA ?_
  rw [e]
  exact open_body_typed

theorem openRedex_typed : HasType.erased Γy openRedex A (d01 + d01 + Bidegree.onePos) :=
  HasType.app Mode.erased Γy Γz Γy 0 A A (.lam 0 d01 A (.var 1)) (.var 0) d01 d01 0
    open_fun_typed open_arg_typed (CtxAdd.cons CtxAdd.nil) (fun _ => ⟨rfl, trivial⟩)
    (Nat.zero_le _) hA

/-- β on the open redex: `τ = 2`, `Δ_β = 1`; the erased `y` disappears. -/
theorem openRedex_beta :
    Step openRedex (d01 + rhat 0 * d01 + Bidegree.onePos)
      (.tick 2 (.var 0)) (Bidegree.shift 1 (d01 + rhat 0 * d01 + Bidegree.onePos)) := by
  have hstep := Step.beta 0 d01 d01 A (.var 1) (.var 0) d01
    (deltaBeta_le_ambient 0 d01 d01)
  have hs : Term.subst0 (.var 0) (.var 1) = .var 0 := by
    simp [Term.subst0, Term.subst]
  rw [hs] at hstep
  exact hstep

/-- Subject migration in the OPEN context `Γy`: `y :_1` survives with multiplicity 1. -/
theorem openRedex_SM :
    HasType.erased Γy (.tick 2 (.var 0)) A ⟨0, 3⟩ := by
  have h := subject_migration_typing_erased (μ := Mode.erased) (Y := Γy) (Θ := Γz)
    (Γ := Γy) (A := A) (B := A) (t := .var 1) (a := .var 0)
    (d₁ := d01) (d₂ := d01) (da := d01) (Δ := 0)
    open_body_typed (by cases d01; rfl) (Nat.zero_le _)
    (fun _ => by simpa [Γz, Ctx.zeroCtx, Ctx.zeroify] using open_arg_typed)
    (CtxAdd.cons CtxAdd.nil)
  have hs : Term.subst0 (.var 0) (.var 1) = .var 0 := by
    simp [Term.subst0, Term.subst]
  have t2 : tickAmount 0 d01 = 2 := by decide
  have e : Bidegree.shift (deltaBeta 0 d01) (d01 + rhat 0 * d01 + Bidegree.onePos) =
      ⟨0, 3⟩ := by decide
  rw [e, t2, hs] at h
  exact h

/-! ## TermCube packaging of the stress diamonds -/

/-- One component of the CbN pair: `⟨2,3⟩ → ⟨1,4⟩`. -/
theorem deg_T1_shift1 : Bidegree.shift 1 d23 = d14 := by decide
/-- Both components of the CbN pair: `⟨2,3⟩ → ⟨0,5⟩`. -/
theorem deg_T1_shift2 : Bidegree.shift 2 d23 = d05 := by decide

/--
Stress Test 1 diamond: after β, the two pair components reduce independently
(Δ = 1 ∥ Δ = 1) ⇒ `⟨2,3⟩ → ⟨0,5⟩`.
-/
def T1_cube : TermCube [] TA 2 where
  Φ := [1, 1]
  d_base := d23
  dim_eq := rfl
  capacity := by
    simp only [PhaseCtx.totalShift_cons, PhaseCtx.totalShift_nil, Nat.add_zero, d23]
    decide
  termAt := fun bits =>
    match bits with
    | [b0, b1] =>
        cornerTerm2 b0 b1
          (.tick 1 (.pair inner inner))
          (.tick 1 (.pair (.tick 1 c) inner))
          (.tick 1 (.pair inner (.tick 1 c)))
          T1_nf
    | _ => .tick 1 (.pair inner inner)
  typed := by
    intro bits hlen
    match bits with
    | [false, false] =>
        have hdeg : vertexDegOf [1, 1] d23 [false, false] = d23 := by
          simp only [vertexDegOf, vertexShiftOf, Bool.false_eq_true, ↓reduceIte,
            Bidegree.shift_def, Nat.sub_zero, Nat.add_zero]
        simp only [cornerTerm2, hdeg]; exact T1_CbN_typed_1
    | [true, false] =>
        have hdeg : vertexDegOf [1, 1] d23 [true, false] = d14 := by
          change Bidegree.shift (1 + 0) d23 = d14
          simpa only [Nat.add_zero] using deg_T1_shift1
        simp only [cornerTerm2, hdeg]; exact T1_CbN_typed_L
    | [false, true] =>
        have hdeg : vertexDegOf [1, 1] d23 [false, true] = d14 := by
          change Bidegree.shift (1 + 0) d23 = d14
          simpa only [Nat.add_zero] using deg_T1_shift1
        simp only [cornerTerm2, hdeg]; exact T1_CbN_typed_R
    | [true, true] =>
        have hdeg : vertexDegOf [1, 1] d23 [true, true] = d05 := by
          change Bidegree.shift (1 + (1 + 0)) d23 = d05
          simpa only [Nat.add_zero] using deg_T1_shift2
        simp only [cornerTerm2, hdeg]; exact T1_nf_typed
    | [] => cases hlen
    | [_] => simp only [List.length_cons, List.length_nil] at hlen; omega
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
  edge_steps := by
    intro bits k hlen hk h0
    have hk01 : k = 0 ∨ k = 1 := by omega
    match bits with
    | [b0, b1] =>
        cases hk01 with
        | inl hk0 =>
            subst hk0
            simp only [List.getD_cons_zero] at h0
            cases b0 with
            | false =>
                cases b1 with
                | false => exact DirectedCubical.Steps.single T1_CbN_2
                | true => exact DirectedCubical.Steps.single T1_CbN_3'
            | true => exact nomatch h0
        | inr hk1 =>
            subst hk1
            simp only [List.getD_cons_succ, List.getD_cons_zero] at h0
            cases b1 with
            | false =>
                cases b0 with
                | false => exact DirectedCubical.Steps.single T1_CbN_2'
                | true => exact DirectedCubical.Steps.single T1_CbN_3
            | true => exact nomatch h0
    | [] => cases hlen
    | [_] => simp only [List.length_cons, List.length_nil] at hlen; omega
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

theorem T1_cube_confluent :
    T1_cube.termAt [true, true] = T1_nf ∧
    vertexDegOf T1_cube.Φ T1_cube.d_base [true, true] = d05 ∧
    Bidegree.shift 1 (Bidegree.shift 1 d23) =
      Bidegree.shift 1 (Bidegree.shift 1 d23) := by
  refine ⟨rfl, ?_, cube_comm_2d 1 1 d23⟩
  change Bidegree.shift (1 + (1 + 0)) d23 = d05
  simpa only [Nat.add_zero] using deg_T1_shift2

theorem inner_beta_shift :
    Step inner d11 (.tick 1 c) (Bidegree.shift 1 d11) := inner_beta

theorem c_tick_typed_shift :
    HasType.runtime [] (.tick 1 c) A (Bidegree.shift 1 d11) := c_tick_typed

/-- Crans–Gray 2-cube on `inner ⊗ inner` (heart of T1 CbN). -/
def T1_pair_cube : TermCube [] TA 2 :=
  tensorCube2 (A := A) (B := A)
    inner_beta_shift inner_beta_shift
    inner_typed c_tick_typed_shift
    inner_typed c_tick_typed_shift
    (by decide) (by decide)

theorem T2_CbN_beta_shift :
    Step T2 d43 (.tick 6 kA) (Bidegree.shift 4 d43) := T2_CbN_beta

theorem T2_CbN_typed_shift :
    HasType.runtime [] (.tick 6 kA) A (Bidegree.shift 4 d43) := T2_CbN_typed

/-- Stress Test 2: single CbN black-hole step `⟨4,3⟩ → ⟨0,7⟩` as a 1-cube. -/
def T2_cube : TermCube [] A 1 :=
  stepToCube1 T2_CbN_beta_shift T2_typed T2_CbN_typed_shift (by decide)

/-! ## Internal directed cubical syntax -/

/-- 1-cube: `λ (i :_1 𝕀₊). ⟨inner → tick 1 c⟩` at `⟨1,1⟩`. -/
def iPath1_term : Term := .iLam 1 inner (.tick 1 c)

theorem iPath1_closed : Ty.Closed (.iPath 1 A inner (.tick 1 c)) := by decide

theorem iPath1_typed :
    HasType.runtime [] iPath1_term (.iPath 1 A inner (.tick 1 c)) d11 :=
  HasType.iLam Mode.runtime ([] : Ctx) 1 A inner (.tick 1 c) d11
    (by decide) hA (by decide) (by decide) inner_typed c_tick_typed_shift
    (RedWitness.of_step_shift inner_beta_shift)

theorem iPath1_iApp0_typed :
    HasType.runtime [] (.iApp0 iPath1_term) A (d11 + Bidegree.onePos) :=
  HasType.iApp0 Mode.runtime ([] : Ctx) 1 A inner (.tick 1 c) iPath1_term d11 iPath1_typed

theorem iPath1_iApp1_typed :
    HasType.runtime [] (.iApp1 iPath1_term) A
      (Bidegree.shift 1 d11 + Bidegree.onePos) :=
  HasType.iApp1 Mode.runtime ([] : Ctx) 1 A inner (.tick 1 c) iPath1_term d11
    (by decide) iPath1_typed

theorem iPath1_beta0 :
    Step (.iApp0 iPath1_term) (d11 + Bidegree.onePos)
         (.tick 1 inner) (Bidegree.shift 1 (d11 + Bidegree.onePos)) :=
  (subject_migration_iBeta0_step (μ := Mode.runtime) (Γ := ([] : Ctx))
    1 inner (.tick 1 c) d11 inner_typed).1

theorem iPath1_beta1 :
    Step (.iApp1 iPath1_term) (Bidegree.shift 1 d11 + Bidegree.onePos)
         (.tick 1 (.tick 1 c))
         (Bidegree.shift 1 (Bidegree.shift 1 d11 + Bidegree.onePos)) :=
  (subject_migration_iBeta1_step (μ := Mode.runtime) (Γ := ([] : Ctx))
    1 inner (.tick 1 c) d11 (by decide) c_tick_typed_shift).1

/--
Nested 2-cube (`Δ₁ = Δ₂ = 1`) over the CbN base `d₂₃`: corners are the
two intermediate ticked pairs and `T1_nf` (syntactic `iLam` nesting).
-/
def iCube2_ex : Term :=
  iCube2 1 1
    (.tick 1 (.pair inner inner))
    (.tick 1 (.pair inner (.tick 1 c)))
    (.tick 1 (.pair (.tick 1 c) inner))
    T1_nf

theorem iCube2_ex_confluence :
    Step (.iApp1 iCube2_ex) (Bidegree.shift 1 d23 + Bidegree.onePos)
         (.tick 1 (.iLam 1 (.tick 1 (.pair (.tick 1 c) inner)) T1_nf))
         (Bidegree.shift 1 (Bidegree.shift 1 d23 + Bidegree.onePos)) ∧
    Step (.iApp1 (.iLam 1 (.tick 1 (.pair (.tick 1 c) inner)) T1_nf))
         (Bidegree.shift 1 (Bidegree.shift 1 d23) + Bidegree.onePos)
         (.tick 1 T1_nf) (iCube2_deg12 1 1 d23) ∧
    iCube2_deg12 1 1 d23 = iCube2_deg21 1 1 d23 ∧
    iCube2_deg12 1 1 d23 =
      Bidegree.shift 1 (Bidegree.shift (1 + 1) d23 + Bidegree.onePos) := by
  have h := internal_cube2_confluence 1 1
    (.tick 1 (.pair inner inner))
    (.tick 1 (.pair inner (.tick 1 c)))
    (.tick 1 (.pair (.tick 1 c) inner))
    T1_nf d23 (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## Hom layer (slice B1a): cell, refl, comp-refl-l -/

/--
Crystal 1-cell. The paper's floor is `Δ_min(1) = 1`, so the endpoints are not
the same constant: `c` at `⟨0,1⟩` and `tick 1 c` at `⟨0,2⟩`, with `d⁻ = 1`.
-/
def c1 : Term := .cell 1 A c (.tick 1 c) 1

theorem c1_typed :
    HasType.runtime [] c1 (.hom 1 A c (.tick 1 c)) ⟨0, 1⟩ :=
  HasType.cell Mode.runtime ([] : Ctx) 1 A c (.tick 1 c) 1 2 1
    (by decide) hA (by decide) (by decide)
    c_typed.toErased c_tick_typed.toErased
    trivial (by decide) (by decide)

def r1 : Term := .refl 1 c

theorem r1_typed :
    HasType.runtime [] r1 (.hom 1 A c c) ⟨0, 0⟩ :=
  HasType.refl Mode.runtime ([] : Ctx) 1 A c 1
    (by decide) hA (by decide) c_typed.toErased trivial

theorem comp_refl_c1_typed :
    HasType.runtime [] (.comp 1 r1 c1) (.hom 1 A c (.tick 1 c))
      ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos) :=
  HasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 1 A
    c c (.tick 1 c) r1 c1 ⟨0, 0⟩ ⟨0, 1⟩
    (by decide) hA (by decide) (by decide) (by decide)
    r1_typed c1_typed CtxAdd.nil

theorem comp_refl_c1_step :
    Step (.comp 1 r1 c1) ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)
      (.tick 1 c1)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) ∧
    HasType.runtime [] (.tick 1 c1) (.hom 1 A c (.tick 1 c))
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) :=
  subject_migration_comp_refl_l c1_typed

/-! ## Groupoid inverse and whiskering (slice B1b) -/

/-- `Δ_min(4) = 0`, so equi-degree endpoints are allowed and `d⁻ = 0`. -/
def c4 : Term := .cell 4 A c c 0

theorem c4_typed :
    HasType.runtime [] c4 (.hom 4 A c c) ⟨0, 0⟩ :=
  HasType.cell Mode.runtime ([] : Ctx) 4 A c c 1 1 0
    (by decide) hA (by decide) (by decide)
    c_typed.toErased c_typed.toErased
    trivial (by decide) (by decide)

theorem inv_cancel_c4 :
    Step (.comp 4 c4 (.inv 4 c4))
        ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos)
        (.tick (2 * ((⟨0, 0⟩ : Bidegree).pos + (⟨0, 0⟩ : Bidegree).neg) + 1) (.refl 4 c))
        (Bidegree.shift (2 * (⟨0, 0⟩ : Bidegree).pos + 1)
          ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos)) ∧
    HasType.runtime []
      (.tick (2 * ((⟨0, 0⟩ : Bidegree).pos + (⟨0, 0⟩ : Bidegree).neg) + 1) (.refl 4 c))
      (.hom 4 A c c)
      (Bidegree.shift (2 * (⟨0, 0⟩ : Bidegree).pos + 1)
        ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos)) :=
  subject_migration_inv_cancel_r (by decide) trivial hA (by decide)
    c_typed.toErased c4_typed

/-- 2-cell for left whiskering: `Δ_min(2) = 1`, so the target is `tick 1 c`. -/
def c2 : Term := .cell 2 A c (.tick 1 c) 1

theorem c2_typed :
    HasType.runtime [] c2 (.hom 2 A c (.tick 1 c)) ⟨0, 1⟩ :=
  HasType.cell Mode.runtime ([] : Ctx) 2 A c (.tick 1 c) 1 2 1
    (by decide) hA (by decide) (by decide)
    c_typed.toErased c_tick_typed.toErased
    trivial (by decide) (by decide)

theorem whiskerL_refl_c2 :
    Step (.whiskerL 1 (.refl 1 c) c2)
        ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)
        (.tick 1 c2)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) ∧
    HasType.runtime [] (.tick 1 c2) (.hom 2 A c (.tick 1 c))
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) :=
  subject_migration_whiskerL_refl c2_typed

/-! ## B2: Kan fill of two pair steps, iRefl, reification of `inner` -/

open DerivedCells

theorem pair_ii_typed :
    HasType.runtime [] (.pair inner inner) TA (d11 + d11) :=
  HasType.pair Mode.runtime [] [] [] A A inner inner d11 d11
    inner_typed inner_typed CtxAdd.nil

theorem pair_ti_typed :
    HasType.runtime [] (.pair (.tick 1 c) inner) TA (d02 + d11) :=
  HasType.pair Mode.runtime [] [] [] A A (.tick 1 c) inner d02 d11
    c_tick_typed inner_typed CtxAdd.nil

theorem pair_tt_typed :
    HasType.runtime [] (.pair (.tick 1 c) (.tick 1 c)) TA (d02 + d02) :=
  HasType.pair Mode.runtime [] [] [] A A (.tick 1 c) (.tick 1 c) d02 d02
    c_tick_typed c_tick_typed CtxAdd.nil

private theorem pair_deg_L : d02 + d11 = Bidegree.shift 1 d22 := by
  apply Bidegree.ext <;> decide

private theorem pair_deg_R : d02 + d02 = Bidegree.shift 1 d13 := by
  apply Bidegree.ext <;> decide

private theorem pair_src_R : d02 + d11 = d13 := by
  apply Bidegree.ext <;> decide

private theorem step_deg_L : d13 = Bidegree.shift 1 d22 := by
  apply Bidegree.ext <;> decide

private theorem step_deg_R : d04 = Bidegree.shift 1 d13 := by
  apply Bidegree.ext <;> decide

def pathL : VerifiedIPath Mode.runtime :=
  VerifiedIPath.ofCore [] TA (.pair inner inner) (.pair (.tick 1 c) inner) 1 d22
    (by decide) hTA (by decide) (by decide) pair_ii_typed
    (by simpa [pair_deg_L] using pair_ti_typed)
    (RedWitness.of_step_shift (by
      have h := pair_inner_L
      rw [step_deg_L] at h
      exact h))

def pathR : VerifiedIPath Mode.runtime :=
  VerifiedIPath.ofCore [] TA (.pair (.tick 1 c) inner)
    (.pair (.tick 1 c) (.tick 1 c)) 1 d13
    (by decide) hTA (by decide) (by decide)
    (by simpa [pair_src_R] using pair_ti_typed)
    (by simpa [pair_deg_R] using pair_tt_typed)
    (RedWitness.of_step_shift (by
      have h := pair_inner_R
      rw [step_deg_R] at h
      exact h))

/-- Concatenate the two Δ=1 pair steps into `iLam 2`. -/
theorem ikan_pair_typed :
    HasType.runtime []
      (iKanFill 1 1 (.pair inner inner) (.pair (.tick 1 c) inner)
        (.pair (.tick 1 c) (.tick 1 c)))
      (.iPath 2 TA (.pair inner inner) (.pair (.tick 1 c) (.tick 1 c))) d22 :=
  iKanFill_from_paths_typed pathL pathR rfl rfl rfl (by decide) (by decide)

theorem iRefl_c_typed :
    HasType.runtime [] (iRefl c) (.iPath 0 A c c) d01 :=
  iRefl_typed hA (by decide) c_typed

theorem iRefl_c_beta0 :
    Step (.iApp0 (iRefl c)) (d01 + Bidegree.onePos)
      (.tick 1 c) (Bidegree.shift 1 (d01 + Bidegree.onePos)) :=
  (iRefl_beta0 (μ := Mode.runtime) (Γ := ([] : Ctx)) c_typed).1

/--
`inner @ ⟨1,1⟩` normalises to `tick 1 c @ ⟨0,2⟩`. The crystal anchor is `c @ ⟨0,1⟩`
(`d0n = 1`, `Δ = 1`). `inner` is closed and lives in the empty (zero) context.
-/
theorem reify_inner_typed :
    HasType.runtime [] (.cell 1 A c (.tick 1 c) 1) (.hom 1 A c (.tick 1 c)) ⟨0, 1⟩ :=
  reifyIPathToHom (μ := Mode.runtime) (Γ := ([] : Ctx)) (Δ := 1) (d0n := 1)
    hA (by decide) (by decide) (by decide) trivial (by decide)
    inner_typed c_tick_typed c_typed
    (RedWitness.of_step_shift inner_beta_shift)

theorem reify_inner_iLam :
    HasType.runtime [] (.iLam 1 inner (.tick 1 c)) (.iPath 1 A inner (.tick 1 c)) d11 :=
  reifyIPath_iLam (μ := Mode.runtime) (Γ := ([] : Ctx)) (Δ := 1) (d0n := 1)
    hA (by decide) (by decide) (by decide) inner_typed c_tick_typed
    (RedWitness.of_step_shift inner_beta_shift)

/-! ## Closed-motive transport and dirJ (slice B3) -/

/-- Payload `c'` of the transport example. Same carrier and degree as `c`. -/
def c' : Term := kA

theorem c'_typed : HasType.runtime [] c' A ⟨0, 1⟩ := kA_typed

def r2 : Term := .refl 2 c

theorem r2_typed :
    HasType.runtime [] r2 (.hom 2 A c c) ⟨0, 0⟩ :=
  HasType.refl Mode.runtime ([] : Ctx) 2 A c 1
    (by decide) hA (by decide) c_typed.toErased trivial

/-- `transport (refl 1 c) c' : A` at `⟨0,0⟩ + ⟨0,1⟩ + ⟨1,0⟩`. -/
theorem transport_refl_c_typed :
    HasType.runtime [] (.transport r1 c') A
      ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos) :=
  HasType.transport Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) ([] : Ctx)
    A A c c 1 1 r1 c' ⟨0, 0⟩ ⟨0, 1⟩
    hA hA (by decide) (by decide) trivial (by decide)
    c_typed.toErased c_typed.toErased
    r1_typed c'_typed CtxAdd.nil

theorem transport_refl_c_step :
    Step (.transport r1 c') ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)
      (.tick 1 c')
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) ∧
    HasType.runtime [] (.tick 1 c') A
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + ⟨0, 1⟩ + Bidegree.onePos)) :=
  subject_migration_transport_refl (p := c) c'_typed

/-- `dirJ A c (refl 2 c) : A` at `⟨0,1⟩ + ⟨0,0⟩ + ⟨1,0⟩`. -/
theorem dirJ_refl_c_typed :
    HasType.runtime [] (.dirJ A c r2) A
      (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos) :=
  HasType.dirJ Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 2 A A c c c r2
    ⟨0, 1⟩ ⟨0, 0⟩
    hA hA (by decide) (by decide)
    c_typed r2_typed CtxAdd.nil

theorem dirJ_refl_c_step :
    Step (.dirJ A c r2) (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
      (.tick 1 c)
      (Bidegree.shift 1 (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    HasType.runtime [] (.tick 1 c) A
      (Bidegree.shift 1 (⟨0, 1⟩ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) :=
  subject_migration_dirJ_refl (k := 2) (p := c) c_typed

/-! ## Stress test T3: k = 4 groupoid collapse -/

/-- `cell 4` at kinetic degree `3`. `Δ_min(4) = 0`, so the endpoints may share `d⁻`. -/
def φ4 : Term := .cell 4 A c c 3

theorem φ4_typed :
    HasType.runtime [] φ4 (.hom 4 A c c) ⟨0, 3⟩ :=
  HasType.cell Mode.runtime ([] : Ctx) 4 A c c 1 1 3
    (by decide) hA (by decide) (by decide)
    c_typed.toErased c_typed.toErased
    trivial
    (by rw [deltaMin_ge4 (by decide)]; decide)
    (by decide)

def T3 : Term := .comp 4 φ4 (.inv 4 φ4)

private theorem T3_deg :
    (⟨0, 3⟩ : Bidegree) + ⟨0, 3⟩ + Bidegree.onePos = ⟨1, 6⟩ := by
  apply Bidegree.ext <;> decide

private theorem T3_shift : Bidegree.shift 1 (⟨1, 6⟩ : Bidegree) = ⟨0, 7⟩ := by
  apply Bidegree.ext <;> decide

private theorem T3_tick : 2 * ((⟨0, 3⟩ : Bidegree).pos + (⟨0, 3⟩ : Bidegree).neg) + 1 = 7 := by
  decide

theorem T3_typed :
    HasType.runtime [] T3 (.hom 4 A c c) ⟨1, 6⟩ := by
  have hinv := HasType.inv Mode.runtime ([] : Ctx) 4 A c c φ4 ⟨0, 3⟩
    (by decide) trivial hA (by decide) (by decide) φ4_typed
  have h := HasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 4 A
    c c c φ4 (.inv 4 φ4) ⟨0, 3⟩ ⟨0, 3⟩
    (by decide) hA (by decide) (by decide) (by decide)
    φ4_typed hinv CtxAdd.nil
  simpa [T3, T3_deg] using h

theorem T3_mass : (⟨1, 6⟩ : Bidegree).mass = 7 ∧ (⟨0, 7⟩ : Bidegree).mass = 7 := by
  decide

/-- `inv_cancel_r` at `d = ⟨0,3⟩`: budget `Δ = 2·0+1 = 1`, contractum `tick 7 (refl 4 c)`. -/
theorem T3_Groupoid_Collapse :
    Step T3 ⟨1, 6⟩ (.tick 7 (.refl 4 c)) ⟨0, 7⟩ := by
  have h := Step.inv_cancel_r 4 φ4 c ⟨0, 3⟩ (by decide)
  simpa [T3, T3_deg, T3_shift, T3_tick] using h

theorem T3_collapse_typed :
    Step T3 ⟨1, 6⟩ (.tick 7 (.refl 4 c)) ⟨0, 7⟩ ∧
    HasType.runtime [] (.tick 7 (.refl 4 c)) (.hom 4 A c c) ⟨0, 7⟩ := by
  have h := subject_migration_inv_cancel_r (μ := Mode.runtime) (Γ := ([] : Ctx))
      (k := 4) (A := A) (p := c) (q := c) (phi := φ4) (d := ⟨0, 3⟩) (dp := 1)
      (by decide) trivial hA (by decide) c_typed.toErased φ4_typed
  refine ⟨?_, ?_⟩
  · simpa [T3, T3_deg, T3_shift, T3_tick] using h.1
  · simpa [T3_deg, T3_shift, T3_tick] using h.2

/-!
Positive potential. A bare `cell` sits at `d⁺ = 0`. The composite
`φpos = comp 4 (refl 4 c) c4` is a typed closed 4-cell at `⟨1,0⟩`, and it
has a real inner step (`comp_refl_l`). Stepping under `inv` (`congInv`) and
then in both `comp` positions reaches the same contractum and the same
residual `⟨0, 2(d⁺+d⁻)+1⟩` as firing `inv_cancel_r` immediately.
-/

def r4 : Term := .refl 4 c

theorem r4_typed :
    HasType.runtime [] r4 (.hom 4 A c c) ⟨0, 0⟩ :=
  HasType.refl Mode.runtime ([] : Ctx) 4 A c 1
    (by decide) hA (by decide) c_typed.toErased trivial

def dPos : Bidegree := (⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos

theorem dPos_eq : dPos = ⟨1, 0⟩ := by
  apply Bidegree.ext <;> decide

def φpos : Term := .comp 4 r4 c4

theorem φpos_typed :
    HasType.runtime [] φpos (.hom 4 A c c) dPos :=
  HasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 4 A
    c c c r4 c4 ⟨0, 0⟩ ⟨0, 0⟩
    (by decide) hA (by decide) (by decide) (by decide)
    r4_typed c4_typed CtxAdd.nil

theorem φpos_step :
    Step φpos dPos (.tick 1 c4) (Bidegree.shift 1 dPos) := by
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + ⟨0, 0⟩ + Bidegree.onePos).pos := by
    simp only [Bidegree.add_def, Bidegree.onePos_def]
    omega
  simpa [φpos, r4, dPos] using Step.comp_refl_l 4 c c4 ⟨0, 0⟩ hpos

def T3pos : Term := .comp 4 φpos (.inv 4 φpos)

def dT : Bidegree := dPos + dPos + Bidegree.onePos

theorem T3pos_typed :
    HasType.runtime [] T3pos (.hom 4 A c c) dT := by
  have hinv := HasType.inv Mode.runtime ([] : Ctx) 4 A c c φpos dPos
    (by decide) trivial hA (by decide) (by decide) φpos_typed
  exact HasType.comp Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) 4 A
    c c c φpos (.inv 4 φpos) dPos dPos
    (by decide) hA (by decide) (by decide) (by decide)
    φpos_typed hinv CtxAdd.nil

/-- Immediate cancellation. Residual degree is `⟨0, 2(d⁺+d⁻)+1⟩`. -/
theorem T3pos_direct :
    Step T3pos dT
      (.tick (2 * (dPos.pos + dPos.neg) + 1) (.refl 4 c))
      (Bidegree.shift (2 * dPos.pos + 1) dT) ∧
    Bidegree.shift (2 * dPos.pos + 1) dT = ⟨0, 2 * (dPos.pos + dPos.neg) + 1⟩ := by
  refine ⟨Step.inv_cancel_r 4 φpos c dPos (by decide), ?_⟩
  rw [dPos_eq]
  apply Bidegree.ext <;> decide

private theorem T3pos_after_inv_deg :
    dPos + Bidegree.shift 1 dPos + Bidegree.onePos = Bidegree.shift 1 dT := by
  rw [dPos_eq]
  apply Bidegree.ext <;> decide

private theorem T3pos_after_both_deg :
    Bidegree.shift 1 dPos + Bidegree.shift 1 dPos + Bidegree.onePos =
      Bidegree.shift 1 (Bidegree.shift 1 dT) := by
  rw [dPos_eq]
  apply Bidegree.ext <;> decide

private theorem T3pos_tick_count :
    2 * ((Bidegree.shift 1 dPos).pos + (Bidegree.shift 1 dPos).neg) + 1 =
      2 * (dPos.pos + dPos.neg) + 1 := by
  rw [dPos_eq]
  decide

private theorem T3pos_final_deg :
    Bidegree.shift (2 * (Bidegree.shift 1 dPos).pos + 1)
        (Bidegree.shift 1 (Bidegree.shift 1 dT)) =
      Bidegree.shift (2 * dPos.pos + 1) dT := by
  rw [dPos_eq]
  apply Bidegree.ext <;> decide

/--
`congInv`, then `congCompR`, then `congCompL`, then `inv_cancel_r`.
The contractum and the residual bidegree agree with `T3pos_direct`.
-/
theorem T3pos_congInv_then_cancel :
    Step T3pos dT
      (.comp 4 φpos (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 dT) ∧
    Step (.comp 4 φpos (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 dT)
      (.comp 4 (.tick 1 c4) (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 (Bidegree.shift 1 dT)) ∧
    Step (.comp 4 (.tick 1 c4) (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 (Bidegree.shift 1 dT))
      (.tick (2 * (dPos.pos + dPos.neg) + 1) (.refl 4 c))
      (Bidegree.shift (2 * dPos.pos + 1) dT) := by
  have hInv : Step (.inv 4 φpos) dPos (.inv 4 (.tick 1 c4)) (Bidegree.shift 1 dPos) :=
    Step.congInv 4 φpos (.tick 1 c4) dPos 1 φpos_step (by rw [dPos_eq]; decide)
  have hR := Step.congCompR 4 φpos (.inv 4 φpos) (.inv 4 (.tick 1 c4))
      dPos dPos 1 hInv (by
        rw [dPos_eq]
        simp only [Bidegree.add_def, Bidegree.onePos_def]
        decide)
  have hΔL : 1 ≤ (dPos + Bidegree.shift 1 dPos + Bidegree.onePos).pos := by
    rw [dPos_eq]; decide
  have hL0 := Step.congCompL 4 φpos (.tick 1 c4) (.inv 4 (.tick 1 c4))
      dPos (Bidegree.shift 1 dPos) 1 φpos_step hΔL
  have hL : Step (.comp 4 φpos (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 dT)
      (.comp 4 (.tick 1 c4) (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 (Bidegree.shift 1 dT)) := by
    simpa [T3pos_after_inv_deg, T3pos_after_both_deg] using hL0
  have hCancel0 := Step.inv_cancel_r 4 (.tick 1 c4) c (Bidegree.shift 1 dPos) (by decide)
  have hCancel : Step (.comp 4 (.tick 1 c4) (.inv 4 (.tick 1 c4)))
      (Bidegree.shift 1 (Bidegree.shift 1 dT))
      (.tick (2 * (dPos.pos + dPos.neg) + 1) (.refl 4 c))
      (Bidegree.shift (2 * dPos.pos + 1) dT) := by
    have h := hCancel0
    rw [T3pos_after_both_deg] at h
    rw [T3pos_tick_count] at h
    rw [T3pos_final_deg] at h
    exact h
  exact ⟨hR, hL, hCancel⟩

end Stress
end QCDTT
