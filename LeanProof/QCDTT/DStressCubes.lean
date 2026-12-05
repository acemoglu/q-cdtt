/-
  Dependent cube-level stress tests: the `T1` diamond as a `DTermCube`, the Crans–Gray
  cube, internal `iLam` cubes, Kan fill of two pair steps, `iRefl`, and reification.
-/
import LeanProof.QCDTT.DStress
import LeanProof.QCDTT.DDirectedCubical
import LeanProof.QCDTT.DDerived

namespace QCDTT
namespace DStress

open DirectedCubical DerivedCells

/-! ## Right-first face of the CbN diamond -/

theorem pair_inner_R' :
    Step (.pair inner inner) d22 (.pair inner (.tick 1 c)) d13 :=
  Step.congPairR inner inner (.tick 1 c) d11 d11 1 inner_beta (by decide)

theorem T1_CbN_2' :
    Step (.tick 1 (.pair inner inner)) d23
         (.tick 1 (.pair inner (.tick 1 c))) d14 :=
  Step.congTick 1 1 (.pair inner inner) (.pair inner (.tick 1 c)) d22
    pair_inner_R' (by decide)

theorem pair_inner_L' :
    Step (.pair inner (.tick 1 c)) d13
         (.pair (.tick 1 c) (.tick 1 c)) d04 :=
  Step.congPairL inner (.tick 1 c) (.tick 1 c) d11 d02 1 inner_beta (by decide)

theorem T1_CbN_3' :
    Step (.tick 1 (.pair inner (.tick 1 c))) d14 T1_nf d05 :=
  Step.congTick 1 1 (.pair inner (.tick 1 c))
    (.pair (.tick 1 c) (.tick 1 c)) d13 pair_inner_L' (by decide)

theorem T1_CbN_typed_R :
    DHasType Mode.runtime [] (.tick 1 (.pair inner (.tick 1 c))) TA d14 := by
  have hp := DHasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A A
    inner (.tick 1 c) d11 d02 inner_typed c_tick_typed CtxAdd.nil
  exact DHasType.tick Mode.runtime ([] : Ctx) _ TA (d11 + d02) 1 hp

/-! ## `DTermCube` packaging of the stress diamonds -/

theorem deg_T1_shift1 : Bidegree.shift 1 d23 = d14 := by decide
theorem deg_T1_shift2 : Bidegree.shift 2 d23 = d05 := by decide

def T1_dcube : DTermCube [] TA 2 where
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

theorem T1_dcube_confluent :
    T1_dcube.termAt [true, true] = T1_nf ∧
    vertexDegOf T1_dcube.Φ T1_dcube.d_base [true, true] = d05 ∧
    Bidegree.shift 1 (Bidegree.shift 1 d23) =
      Bidegree.shift 1 (Bidegree.shift 1 d23) := by
  refine ⟨rfl, ?_, cube_comm_2d 1 1 d23⟩
  change Bidegree.shift (1 + (1 + 0)) d23 = d05
  simpa only [Nat.add_zero] using deg_T1_shift2

theorem inner_beta_shift :
    Step inner d11 (.tick 1 c) (Bidegree.shift 1 d11) := inner_beta

theorem c_tick_typed_shift :
    DHasType Mode.runtime [] (.tick 1 c) A (Bidegree.shift 1 d11) := c_tick_typed

/-- Crans–Gray 2-cube on `inner ⊗ inner` (heart of T1 CbN), over an arbitrary split. -/
def T1_pair_dcube : DTermCube [] TA 2 :=
  tensorDCube2 (A := A) (B := A) CtxAdd.nil
    inner_beta_shift inner_beta_shift
    inner_typed c_tick_typed_shift
    inner_typed c_tick_typed_shift
    (by decide) (by decide)

theorem T2_CbN_beta_shift :
    Step T2 d43 (.tick 6 kA) (Bidegree.shift 4 d43) := T2_CbN_beta

theorem T2_CbN_typed_shift :
    DHasType Mode.runtime [] (.tick 6 kA) A (Bidegree.shift 4 d43) := T2_CbN_typed

def T2_dcube : DTermCube [] A 1 :=
  stepToDCube1 T2_CbN_beta_shift T2_typed T2_CbN_typed_shift (by decide)

/-! ## Internal directed cubical syntax -/

def iPath1_term : Term := .iLam 1 inner (.tick 1 c)

theorem iPath1_typed :
    DHasType Mode.runtime [] iPath1_term (.iPath 1 A inner (.tick 1 c)) d11 :=
  DHasType.iLam Mode.runtime ([] : Ctx) 1 A inner (.tick 1 c) d11
    (by decide) hAs inner_typed c_tick_typed_shift
    (RedWitness.of_step_shift inner_beta_shift)

theorem iPath1_iApp0_typed :
    DHasType Mode.runtime [] (.iApp0 iPath1_term) A (d11 + Bidegree.onePos) :=
  DHasType.iApp0 Mode.runtime ([] : Ctx) 1 A inner (.tick 1 c) iPath1_term d11
    iPath1_typed

theorem iPath1_iApp1_typed :
    DHasType Mode.runtime [] (.iApp1 iPath1_term) A
      (Bidegree.shift 1 d11 + Bidegree.onePos) :=
  DHasType.iApp1 Mode.runtime ([] : Ctx) 1 A inner (.tick 1 c) iPath1_term d11
    (by decide) iPath1_typed

theorem iPath1_beta0 :
    Step (.iApp0 iPath1_term) (d11 + Bidegree.onePos)
         (.tick 1 inner) (Bidegree.shift 1 (d11 + Bidegree.onePos)) :=
  (DHasType.subject_migration_iBeta0_step (μ := Mode.runtime) (Γ := ([] : Ctx))
    1 inner (.tick 1 c) d11 inner_typed).1

theorem iPath1_beta1 :
    Step (.iApp1 iPath1_term) (Bidegree.shift 1 d11 + Bidegree.onePos)
         (.tick 1 (.tick 1 c))
         (Bidegree.shift 1 (Bidegree.shift 1 d11 + Bidegree.onePos)) :=
  (DHasType.subject_migration_iBeta1_step (μ := Mode.runtime) (Γ := ([] : Ctx))
    1 inner (.tick 1 c) d11 (by decide) c_tick_typed_shift).1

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

/-! ## Kan fill of two pair steps, iRefl, reification of `inner` -/

theorem pair_ii_typed :
    DHasType Mode.runtime [] (.pair inner inner) TA (d11 + d11) :=
  DHasType.pair Mode.runtime [] [] [] A A inner inner d11 d11
    inner_typed inner_typed CtxAdd.nil

theorem pair_ti_typed :
    DHasType Mode.runtime [] (.pair (.tick 1 c) inner) TA (d02 + d11) :=
  DHasType.pair Mode.runtime [] [] [] A A (.tick 1 c) inner d02 d11
    c_tick_typed inner_typed CtxAdd.nil

theorem pair_tt_typed :
    DHasType Mode.runtime [] (.pair (.tick 1 c) (.tick 1 c)) TA (d02 + d02) :=
  DHasType.pair Mode.runtime [] [] [] A A (.tick 1 c) (.tick 1 c) d02 d02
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

def pathL : DVerifiedIPath Mode.runtime :=
  DVerifiedIPath.ofCore [] TA (.pair inner inner) (.pair (.tick 1 c) inner) 1 d22
    (by decide) hTAs pair_ii_typed
    (by simpa [pair_deg_L] using pair_ti_typed)
    (RedWitness.of_step_shift (by
      have h := pair_inner_L
      rw [step_deg_L] at h
      exact h))

def pathR : DVerifiedIPath Mode.runtime :=
  DVerifiedIPath.ofCore [] TA (.pair (.tick 1 c) inner)
    (.pair (.tick 1 c) (.tick 1 c)) 1 d13
    (by decide) hTAs
    (by simpa [pair_src_R] using pair_ti_typed)
    (by simpa [pair_deg_R] using pair_tt_typed)
    (RedWitness.of_step_shift (by
      have h := pair_inner_R
      rw [step_deg_R] at h
      exact h))

theorem ikan_pair_typed :
    DHasType Mode.runtime []
      (iKanFill 1 1 (.pair inner inner) (.pair (.tick 1 c) inner)
        (.pair (.tick 1 c) (.tick 1 c)))
      (.iPath 2 TA (.pair inner inner) (.pair (.tick 1 c) (.tick 1 c))) d22 :=
  iKanFill_from_paths_typed_dep pathL pathR rfl rfl rfl (by decide) (by decide)

theorem iRefl_c_typed :
    DHasType Mode.runtime [] (iRefl c) (.iPath 0 A c c) d01 :=
  iRefl_typed_dep hAs c_typed

theorem iRefl_c_beta0 :
    Step (.iApp0 (iRefl c)) (d01 + Bidegree.onePos)
      (.tick 1 c) (Bidegree.shift 1 (d01 + Bidegree.onePos)) :=
  (iRefl_beta0_dep (μ := Mode.runtime) (Γ := ([] : Ctx)) c_typed).1

theorem reify_inner_typed :
    DHasType Mode.runtime [] (.cell 1 A c (.tick 1 c) 1) (.hom 1 A c (.tick 1 c))
      ⟨0, 1⟩ :=
  reifyIPathToHom_dep (μ := Mode.runtime) (Γ := ([] : Ctx)) (Δ := 1) (d0n := 1)
    hAs trivial (by decide)
    inner_typed c_tick_typed c_typed
    (RedWitness.of_step_shift inner_beta_shift)

theorem reify_inner_iLam :
    DHasType Mode.runtime [] (.iLam 1 inner (.tick 1 c)) (.iPath 1 A inner (.tick 1 c))
      d11 :=
  reifyIPath_iLam_dep (μ := Mode.runtime) (Γ := ([] : Ctx)) (Δ := 1) (d0n := 1)
    hAs (by decide) inner_typed c_tick_typed
    (RedWitness.of_step_shift inner_beta_shift)

end DStress
end QCDTT
