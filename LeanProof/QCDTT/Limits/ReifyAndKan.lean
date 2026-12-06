/-
  Limits / boundary results: necessity of the crystal-reference premise in `prop:reify-ipath`
  and the λ-witness premise in `thm:interval`(iii); Kan fill drops the midpoint.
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

namespace QCDTT.Limits.ReifyAndKan


open QCDTT
open QCDTT.InternalInterval

/-! 1. Necessity of the crystal-reference premise in `prop:reify-ipath`:
    Closed type `A = Base 1 ⊗ Base 1`, closed active term `t0` at `⟨1, 0⟩`
    normalising in 1 step to `t1` at `⟨0, 1⟩`, yet `Const` alone cannot produce `c : A @ ⟨0, 0⟩`. -/

def A_pair : Ty := .tensor (.base 1) (.base 1)

def t0_pair : Term :=
  .app 0 ⟨0, 0⟩ (.lam 0 ⟨0, 0⟩ (.base 1) (.pair (.const 0) (.const 0))) (.const 0)

def t1_pair : Term :=
  .tick 1 (.pair (.const 0) (.const 0))

theorem t0_pair_typed : DHasType Mode.runtime [] t0_pair A_pair ⟨1, 0⟩ := by
  have hc0 : DHasType Mode.erased [] (.const 0) (.base 1) ⟨0, 0⟩ :=
    DHasType.const Mode.erased 1 0
  have hbody : DHasType Mode.runtime [⟨0, .base 1, ⟨0, 0⟩⟩]
      (.pair (.const 0) (.const 0)) A_pair (⟨0, 0⟩ + 0 * (⟨0, 0⟩ : Bidegree)) := by
    have hp := DHasType.pair Mode.runtime [] [] [] (.base 1) (.base 1)
      (.const 0) (.const 0) ⟨0, 0⟩ ⟨0, 0⟩
      (DHasType.const Mode.runtime 1 0) (DHasType.const Mode.runtime 1 0) CtxAdd.nil
    have hw := DHasType.weaken0 Mode.runtime [] (.base 1) ⟨0, 0⟩
      (.pair (.const 0) (.const 0)) (Term.shift 0 (.pair (.const 0) (.const 0)))
      A_pair ⟨0, 0⟩ trivial hp rfl
    simpa [Term.shift, Ty.shift, A_pair, Bidegree.smul_def, Bidegree.add_def] using hw
  have hlam : DHasType Mode.runtime []
      (.lam 0 ⟨0, 0⟩ (.base 1) (.pair (.const 0) (.const 0)))
      (.pi 0 ⟨0, 0⟩ (.base 1) A_pair) ⟨0, 0⟩ :=
    DHasType.lam Mode.runtime [] 0 (.base 1) A_pair (.pair (.const 0) (.const 0))
      ⟨0, 0⟩ ⟨0, 0⟩ trivial hbody (fun h => absurd h (by decide))
  have happ := DHasType.app Mode.runtime [] [] [] 0 (.base 1) A_pair
    (.lam 0 ⟨0, 0⟩ (.base 1) (.pair (.const 0) (.const 0))) (.const 0)
    ⟨0, 0⟩ ⟨0, 0⟩ 0 hlam hc0 (CtxAddMul.nil 0) (fun _ => trivial)
    (by decide) (fun h => absurd h (by decide))
  simpa [t0_pair, Ty.subst0, Ty.subst, A_pair, Bidegree.shift_def, Bidegree.add_def,
    Bidegree.smul_def, Bidegree.onePos_def, rhat] using happ

theorem t0_pair_step : Step t0_pair ⟨1, 0⟩ t1_pair (Bidegree.shift 1 ⟨1, 0⟩) := by
  have h := Step.beta 0 ⟨0, 0⟩ ⟨0, 0⟩ (.base 1) (.pair (.const 0) (.const 0)) (.const 0) ⟨0, 0⟩
    (by decide)
  simpa [t0_pair, t1_pair, Term.subst0, Term.subst, tickAmount, deltaBeta, rhat,
    Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, Bidegree.shift_def] using h

theorem t1_pair_typed : DHasType Mode.erased [] t1_pair A_pair ⟨0, 1⟩ := by
  have hp := DHasType.pair Mode.erased [] [] [] (.base 1) (.base 1)
    (.const 0) (.const 0) ⟨0, 0⟩ ⟨0, 0⟩
    (DHasType.const Mode.erased 1 0) (DHasType.const Mode.erased 1 0) CtxAdd.nil
  exact DHasType.tick Mode.erased [] (.pair (.const 0) (.const 0)) A_pair ⟨0, 0⟩ 1 hp

theorem no_const_at_pair (n : Nat) :
    ¬ DHasType Mode.erased [] (.const n) A_pair ⟨0, 0⟩ := by
  intro h
  cases h

/-! 2. Necessity of the λ-level witness premise in `thm:interval`(iii):
    `body = stepCell t0 t1 1` is well-typed in `HasDIType` under `λ x :_1 Base_1 @ ⟨1,0⟩`,
    at `d2 + 1*d1 = ⟨2,0⟩`, while `RedWitness (λx. t0) ⟨1,0⟩ (λx. t1) (shift 1 ⟨1,0⟩) 1`
    is not derivable without binder potential suspension being overcome. -/

def t0_fun : Term := .app 1 ⟨1, 0⟩ (.lam 1 ⟨1, 0⟩ (.base 1) (.var 0)) (.var 0)
def t1_fun : Term := .tick 1 (.var 0)

theorem body_ditype :
    HasDIType Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩] 1
      (.stepCell t0_fun t1_fun 1) (.base 1) (⟨1, 0⟩ + 1 * (⟨1, 0⟩ : Bidegree)) := by
  have hdeg : (⟨1, 0⟩ + 1 * (⟨1, 0⟩ : Bidegree)) = ⟨2, 0⟩ := by decide
  rw [hdeg]
  have hvar0 : DHasType Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩] (.var 0) (.base 1) ⟨1, 0⟩ := by
    have hv := DHasType.var Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩] 0 (.base 1) ⟨1, 0⟩
      ⟨trivial, trivial⟩ (Ctx.VarAt.here trivial)
    simpa [Ty.shiftN, Ty.shift] using hv
  have hlam0 : DHasType Mode.runtime [⟨0, .base 1, ⟨1, 0⟩⟩]
      (.lam 1 ⟨1, 0⟩ (.base 1) (.var 0)) (.pi 1 ⟨1, 0⟩ (.base 1) (.base 1)) ⟨0, 0⟩ := by
    have hz : Ctx.isZero [⟨0, .base 1, ⟨1, 0⟩⟩] := ⟨rfl, trivial⟩
    have hinner := DHasType.var Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩, ⟨0, .base 1, ⟨1, 0⟩⟩]
      0 (.base 1) ⟨1, 0⟩ ⟨trivial, ⟨trivial, trivial⟩⟩ (Ctx.VarAt.here hz)
    have hlam := DHasType.lam Mode.runtime [⟨0, .base 1, ⟨1, 0⟩⟩] 1 (.base 1) (.base 1)
      (.var 0) ⟨1, 0⟩ ⟨0, 0⟩ trivial
      (by simpa [Ty.shiftN, Ty.shift, Bidegree.add_def, Bidegree.smul_def] using hinner)
      (fun _ => by simp [Ty.Occurs, Ty.occurs])
    exact hlam
  have ht0 : DHasType Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩] t0_fun (.base 1) ⟨2, 0⟩ := by
    have hadd : CtxAddMul [⟨0, .base 1, ⟨1, 0⟩⟩] [⟨1, .base 1, ⟨1, 0⟩⟩]
        [⟨1, .base 1, ⟨1, 0⟩⟩] 1 := by
      show CtxAdd [⟨0, .base 1, ⟨1, 0⟩⟩] (Ctx.smul 1 [⟨1, .base 1, ⟨1, 0⟩⟩])
        [⟨1, .base 1, ⟨1, 0⟩⟩]
      rw [Ctx.smul_one]
      exact CtxAdd.cons CtxAdd.nil
    have ha := DHasType.app Mode.runtime [⟨0, .base 1, ⟨1, 0⟩⟩] [⟨1, .base 1, ⟨1, 0⟩⟩]
      [⟨1, .base 1, ⟨1, 0⟩⟩] 1 (.base 1) (.base 1)
      (.lam 1 ⟨1, 0⟩ (.base 1) (.var 0)) (.var 0) ⟨1, 0⟩ ⟨0, 0⟩ 0
      hlam0 hvar0 hadd (fun h => absurd h (by decide)) (by decide)
      (fun _ => by simp [Ty.Occurs, Ty.occurs])
    simpa [t0_fun, Ty.subst0, Ty.subst, Bidegree.shift_def, Bidegree.add_def,
      Bidegree.smul_def, Bidegree.onePos_def, rhat] using ha
  have ht1 : DHasType Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩] t1_fun (.base 1) (Bidegree.shift 1 ⟨2, 0⟩) := by
    have h := DHasType.tick Mode.runtime [⟨1, .base 1, ⟨1, 0⟩⟩] (.var 0) (.base 1) ⟨1, 0⟩ 1 hvar0
    simpa [t1_fun, Bidegree.shift_def] using h
  have hstep : Step t0_fun ⟨2, 0⟩ t1_fun (Bidegree.shift 1 ⟨2, 0⟩) := by
    have h := Step.beta 1 ⟨1, 0⟩ ⟨1, 0⟩ (.base 1) (.var 0) (.var 0) ⟨0, 0⟩ (by decide)
    simpa [t0_fun, t1_fun, Term.subst0, Term.subst, tickAmount, deltaBeta, rhat,
      Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, Bidegree.shift_def] using h
  exact HasDIType.stepCell ht0 ht1 (by decide) (RedWitness.of_step_shift hstep)

theorem step_lam_false {r bd1 A u d t' d'} (hs : Step (.lam r bd1 A u) d t' d') :
    ∃ t'', Step u d t'' d' := by
  have hgen : ∀ {s t' d'}, Step s d t' d' → s = .lam r bd1 A u → ∃ t'', Step u d t'' d' := by
    intro s t' d' hs heq
    cases hs with
    | congLam _ _ _ _ t'' _ _ hbody _ =>
        cases heq
        exact ⟨t'', hbody⟩
    | _ => cases heq
  exact hgen hs rfl

theorem step_var_false {i d t' d'} (hs : Step (.var i) d t' d') : False := by
  have hgen : ∀ {s}, Step s d t' d' → s = .var i → False := by
    intro s hs heq
    cases hs with
    | _ => cases heq
  exact hgen hs rfl

theorem t0_fun_no_step_at_10 {t' d'} : ¬ Step t0_fun ⟨1, 0⟩ t' d' := by
  intro hs
  have hgen : ∀ {s d}, Step s d t' d' → s = t0_fun → d = ⟨1, 0⟩ → False := by
    intro s d hs heqs heqd
    cases hs with
    | beta =>
        rename_i r da bd1 A t a d2 hΔ
        simp [t0_fun] at heqs
        rcases heqs with ⟨rfl, rfl, _, _⟩
        have hpos := congrArg Bidegree.pos heqd
        simp [Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat] at hpos
    | beta_tick =>
        rename_i r m da bd1 A f t a d2 hf hm hΔ
        simp [t0_fun] at heqs
        rcases heqs with ⟨rfl, rfl, rfl, _⟩
        simp [Term.peelTicks] at hf
        omega
    | congAppL =>
        rename_i r da f f' a d2 Δf hf hΔ
        simp [t0_fun] at heqs
        rcases heqs with ⟨rfl, rfl, rfl, _⟩
        have ⟨_, hb⟩ := step_lam_false hf
        exact step_var_false hb
    | congAppR =>
        rename_i r da f a a' d2 Δa ha hΔ hr
        simp [t0_fun] at heqs
        rcases heqs with ⟨rfl, rfl, _, rfl⟩
        exact step_var_false ha
    | _ => simp [t0_fun] at heqs
  exact hgen hs rfl rfl

theorem rw_zero_eq {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
    (h : RedWitness t0 d0 t1 d1 Δ) (h0 : Δ = 0) : t0 = t1 ∧ d0 = d1 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | of_step hs heq =>
      subst h0
      have hpos := step_pos_lt hs
      rw [heq] at hpos
      simp [Bidegree.shift_def] at hpos
  | trans h1 h2 hb ih1 ih2 =>
      have ⟨h1a, h1b⟩ := Nat.add_eq_zero_iff.mp h0
      obtain ⟨e1, hd1⟩ := ih1 h1a
      obtain ⟨e2, hd2⟩ := ih2 h1b
      subst h1a h1b
      rw [Bidegree.shift_zero] at hd2
      rw [Nat.add_zero, Bidegree.shift_zero]
      exact ⟨e1.trans e2, hd1.trans hd2⟩
  | tensor h1 h2 _ _ ih1 ih2 =>
      have ⟨h1a, h1b⟩ := Nat.add_eq_zero_iff.mp h0
      obtain ⟨e1, _⟩ := ih1 h1a
      obtain ⟨e2, _⟩ := ih2 h1b
      subst e1 e2 h1a h1b
      simp [Bidegree.shift_zero]

theorem lam_t0_rw_source {a b : Term} {da db : Bidegree} {Δ : Nat}
    (h : RedWitness a da b db Δ)
    (ha : a = .lam 1 ⟨1, 0⟩ (.base 1) t0_fun) (hda : da = ⟨1, 0⟩) :
    b = .lam 1 ⟨1, 0⟩ (.base 1) t0_fun ∧ Δ = 0 ∧ db = ⟨1, 0⟩ := by
  induction h with
  | refl => exact ⟨ha, rfl, hda⟩
  | of_step hs heq =>
      subst ha hda
      have ⟨_, hbody⟩ := step_lam_false hs
      exact False.elim (t0_fun_no_step_at_10 hbody)
  | trans h1 h2 hb ih1 ih2 =>
      obtain ⟨hb1, hΔ1, hd1⟩ := ih1 ha hda
      obtain ⟨hb2, hΔ2, hd2⟩ := ih2 hb1 hd1
      refine ⟨hb2, by omega, ?_⟩
      simpa [hΔ1, hΔ2, Bidegree.shift_zero] using hd2
  | tensor => cases ha

theorem no_lam_rw :
    ¬ RedWitness (.lam 1 ⟨1, 0⟩ (.base 1) t0_fun) ⟨1, 0⟩
        (.lam 1 ⟨1, 0⟩ (.base 1) t1_fun) (Bidegree.shift 1 ⟨1, 0⟩) 1 := by
  intro h
  obtain ⟨_, hΔ, _⟩ := lam_t0_rw_source h rfl rfl
  omega

/-! 3. Old `HasType` breaks `iLam` inversion via `TyConv.iPath_red`. -/
def t0_c : Term := .app 0 ⟨0, 0⟩ (.lam 0 ⟨0, 0⟩ (.base 1) (.const 0)) (.const 0)
def t1_c : Term := .tick 1 (.const 0)

theorem old_hastype_ilam_inv_fails :
    HasType Mode.runtime [] (.iLam 1 t0_c t1_c) (.iPath 1 (.base 1) t1_c t1_c) ⟨1, 0⟩ ∧
    t0_c ≠ t1_c := by
  have hc0 : HasType Mode.erased [] (.const 0) (.base 1) ⟨0, 0⟩ :=
    HasType.const Mode.erased 1 0
  have hbody : HasType Mode.runtime [⟨0, .base 1, ⟨0, 0⟩⟩] (.const 0) (.base 1)
      (⟨0, 0⟩ + 0 * (⟨0, 0⟩ : Bidegree)) := by
    have hp := HasType.weaken0 Mode.runtime [] (.base 1) ⟨0, 0⟩ (.const 0)
      (Term.shift 0 (.const 0)) (.base 1) ⟨0, 0⟩ rfl (HasType.const Mode.runtime 1 0) rfl
    simpa [Term.shift, Ty.shift, Bidegree.smul_def, Bidegree.add_def] using hp
  have hlam : HasType Mode.runtime [] (.lam 0 ⟨0, 0⟩ (.base 1) (.const 0))
      (.pi 0 ⟨0, 0⟩ (.base 1) (.base 1)) ⟨0, 0⟩ :=
    HasType.lam Mode.runtime [] 0 (.base 1) (.base 1) (.const 0) ⟨0, 0⟩ ⟨0, 0⟩ rfl hbody
  have ht0 : HasType Mode.runtime [] t0_c (.base 1) ⟨1, 0⟩ := by
    have ha := HasType.app Mode.runtime [] [] [] 0 (.base 1) (.base 1)
      (.lam 0 ⟨0, 0⟩ (.base 1) (.const 0)) (.const 0) ⟨0, 0⟩ ⟨0, 0⟩ 0
      hlam hc0 (CtxAddMul.nil 0) (fun _ => trivial) (by decide) rfl
    simpa [t0_c, Bidegree.shift_def, Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, rhat]
      using ha
  have ht1 : HasType Mode.runtime [] t1_c (.base 1) (Bidegree.shift 1 ⟨1, 0⟩) :=
    HasType.tick Mode.runtime [] (.const 0) (.base 1) ⟨0, 0⟩ 1 (HasType.const Mode.runtime 1 0)
  have hstep : Step t0_c ⟨1, 0⟩ t1_c (Bidegree.shift 1 ⟨1, 0⟩) := by
    have h := Step.beta 0 ⟨0, 0⟩ ⟨0, 0⟩ (.base 1) (.const 0) (.const 0) ⟨0, 0⟩ (by decide)
    simpa [t0_c, t1_c, Term.subst0, Term.subst, tickAmount, deltaBeta, rhat,
      Bidegree.add_def, Bidegree.smul_def, Bidegree.onePos_def, Bidegree.shift_def] using h
  have hilam : HasType Mode.runtime [] (.iLam 1 t0_c t1_c) (.iPath 1 (.base 1) t0_c t1_c) ⟨1, 0⟩ :=
    HasType.iLam Mode.runtime [] 1 (.base 1) t0_c t1_c ⟨1, 0⟩ (by decide) rfl
      (by decide) (by decide) ht0 ht1 (RedWitness.of_step_shift hstep)
  have hconv : TyConv (.iPath 1 (.base 1) t0_c t1_c) (.iPath 1 (.base 1) t1_c t1_c) := by
    have hw1 : RedWitness t1_c ⟨0, 1⟩ t1_c (Bidegree.shift 0 ⟨0, 1⟩) 0 := by
      rw [Bidegree.shift_zero]
      exact RedWitness.refl t1_c ⟨0, 1⟩
    exact TyConv.iPath_red (RedWitness.of_step_shift hstep) hw1
  refine ⟨HasType.conv Mode.runtime [] (.iLam 1 t0_c t1_c)
      (.iPath 1 (.base 1) t0_c t1_c) (.iPath 1 (.base 1) t1_c t1_c) ⟨1, 0⟩
      (by decide) hilam hconv, ?_⟩
  intro heq; cases heq

/-! 4. `1 ≤ k` is enforced by `DIsType.hom` (`Hom-Type`), whereas bare `DHasType.assocCell` does not re-check `1 ≤ k`. -/
theorem assocCell_k0_typed :
    DHasType Mode.runtime
      [⟨1, .hom 0 (.base 1) (.const 0) (.const 0), ⟨0, 0⟩⟩,
       ⟨1, .hom 0 (.base 1) (.const 0) (.const 0), ⟨0, 0⟩⟩,
       ⟨1, .hom 0 (.base 1) (.const 0) (.const 0), ⟨0, 0⟩⟩]
      (.assocCell 0 (.var 0) (.var 1) (.var 2))
      (.hom 1 (.base 1) (.const 0) (.const 0)) ⟨2, 0⟩ := by
  let H0 : Ty := .hom 0 (.base 1) (.const 0) (.const 0)
  have hH0s : ∀ n, Ty.Scoped n H0 := fun n => ⟨trivial, trivial, trivial⟩
  have hWF : ∀ r0 r1 r2 : Nat, Ctx.WF [⟨r0, H0, ⟨0, 0⟩⟩, ⟨r1, H0, ⟨0, 0⟩⟩, ⟨r2, H0, ⟨0, 0⟩⟩] :=
    fun _ _ _ => ⟨hH0s 2, hH0s 1, hH0s 0, trivial⟩
  have hv0 : DHasType Mode.runtime [⟨1, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩]
      (.var 0) H0 ⟨0, 0⟩ := by
    have h := DHasType.var Mode.runtime _ 0 H0 ⟨0, 0⟩ (hWF 1 0 0)
      (Ctx.VarAt.here ⟨rfl, ⟨rfl, trivial⟩⟩)
    simpa [H0, Ty.shiftN, Ty.shift, Term.shift] using h
  have hv1 : DHasType Mode.runtime [⟨0, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩]
      (.var 1) H0 ⟨0, 0⟩ := by
    have h := DHasType.var Mode.runtime _ 1 H0 ⟨0, 0⟩ (hWF 0 1 0)
      (Ctx.VarAt.there rfl (Ctx.VarAt.here ⟨rfl, trivial⟩))
    simpa [H0, Ty.shiftN, Ty.shift, Term.shift] using h
  have hv2 : DHasType Mode.runtime [⟨0, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩]
      (.var 2) H0 ⟨0, 0⟩ := by
    have h := DHasType.var Mode.runtime _ 2 H0 ⟨0, 0⟩ (hWF 0 0 1)
      (Ctx.VarAt.there rfl (Ctx.VarAt.there rfl (Ctx.VarAt.here trivial)))
    simpa [H0, Ty.shiftN, Ty.shift, Term.shift] using h
  have h12 : CtxAdd
      [⟨1, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩]
      [⟨0, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩]
      [⟨1, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩] :=
    CtxAdd.cons (CtxAdd.cons (CtxAdd.cons CtxAdd.nil))
  have h123 : CtxAdd
      [⟨1, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩]
      [⟨0, H0, ⟨0, 0⟩⟩, ⟨0, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩]
      [⟨1, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩, ⟨1, H0, ⟨0, 0⟩⟩] :=
    CtxAdd.cons (CtxAdd.cons (CtxAdd.cons CtxAdd.nil))
  exact DHasType.assocCell Mode.runtime _ _ _ _ _ 0 (.base 1)
    (.const 0) (.const 0) (.const 0) (.const 0) (.var 0) (.var 1) (.var 2)
    ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ hv0 hv1 hv2 h12 h123


end QCDTT.Limits.ReifyAndKan
