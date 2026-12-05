/-
  Dependent term cubes. `DTermCube` types every vertex with `DHasType`, so cubes live
  in an arbitrary context, and the Gray tensor cube needs only a `CtxAdd`
  splitting of the context (no closed carriers).
-/
import LeanProof.QCDTT.DReductionRules
import LeanProof.QCDTT.DirectedCubical

namespace QCDTT
namespace DirectedCubical

structure DTermCube (Γ : Ctx) (A : Ty) (n : Nat) where
  Φ : PhaseCtx
  d_base : Bidegree
  dim_eq : Φ.length = n
  capacity : PhaseCtx.totalShift Φ ≤ d_base.pos
  termAt : List Bool → Term
  typed : ∀ (bits : List Bool), bits.length = n →
      DHasType Mode.runtime Γ (termAt bits) A (vertexDegOf Φ d_base bits)
  edge_steps : ∀ (bits : List Bool) (k : Nat),
      bits.length = n →
      k < n →
      bits.getD k false = false →
      Steps (termAt bits) (termAt (setBit bits k))

/-! ### 1-cube -/

def stepToDCube1 {Γ : Ctx} {A : Ty} {t t' : Term} {d : Bidegree} {Δ : Nat}
    (hstep : Step t d t' (Bidegree.shift Δ d))
    (ht : DHasType Mode.runtime Γ t A d)
    (ht' : DHasType Mode.runtime Γ t' A (Bidegree.shift Δ d))
    (hΔ : Δ ≤ d.pos) : DTermCube Γ A 1 where
  Φ := [Δ]
  d_base := d
  dim_eq := rfl
  capacity := by
    simp only [PhaseCtx.totalShift_cons, PhaseCtx.totalShift_nil, Nat.add_zero]; exact hΔ
  termAt := fun bits => if bits.getD 0 false then t' else t
  typed := by
    intro bits hlen
    match bits with
    | [false] =>
        have hdeg : vertexDegOf [Δ] d [false] = d := by
          simp only [vertexDegOf, vertexShiftOf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            shift_zero]
        simp only [List.getD_cons_zero, hdeg]; exact ht
    | [true] =>
        have hdeg : vertexDegOf [Δ] d [true] = Bidegree.shift Δ d := by
          simp only [vertexDegOf, vertexShiftOf, ↓reduceIte, Nat.add_zero]
        simp only [List.getD_cons_zero, hdeg]; exact ht'
    | [] => cases hlen
    | _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
  edge_steps := by
    intro bits k hlen hk h0
    have : k = 0 := by omega
    subst this
    match bits with
    | [false] => exact Steps.single hstep
    | [true] => exact False.elim (Bool.noConfusion h0)
    | [] => cases hlen
    | _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-! ### 2-cube Crans–Gray -/

def tensorDCube2 {Γ₁ Γ₂ Γ : Ctx} {A B : Ty}
    {t1 t1' t2 t2' : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (h1 : Step t1 d1 t1' (Bidegree.shift Δ1 d1))
    (h2 : Step t2 d2 t2' (Bidegree.shift Δ2 d2))
    (ht1 : DHasType Mode.runtime Γ₁ t1 A d1)
    (ht1' : DHasType Mode.runtime Γ₁ t1' A (Bidegree.shift Δ1 d1))
    (ht2 : DHasType Mode.runtime Γ₂ t2 B d2)
    (ht2' : DHasType Mode.runtime Γ₂ t2' B (Bidegree.shift Δ2 d2))
    (hΔ1 : Δ1 ≤ d1.pos) (hΔ2 : Δ2 ≤ d2.pos) :
    DTermCube Γ (.tensor A B) 2 where
  Φ := [Δ1, Δ2]
  d_base := d1 + d2
  dim_eq := rfl
  capacity := by
    simp only [PhaseCtx.totalShift_cons, PhaseCtx.totalShift_nil, Nat.add_zero]
    cases d1; cases d2; simp only [Bidegree.add_def] at *; omega
  termAt := fun bits =>
    match bits with
    | [b0, b1] => cornerTerm2 b0 b1 (.pair t1 t2) (.pair t1' t2)
        (.pair t1 t2') (.pair t1' t2')
    | _ => .pair t1 t2
  typed := by
    intro bits hlen
    match bits with
    | [false, false] =>
        have hp := DHasType.pair Mode.runtime Γ₁ Γ₂ Γ A B
          t1 t2 d1 d2 ht1 ht2 hadd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [false, false] = d1 + d2 := by
          simp only [vertexDegOf, vertexShiftOf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            shift_zero]
        simp only [cornerTerm2, hdeg]; exact hp
    | [true, false] =>
        have hp := DHasType.pair Mode.runtime Γ₁ Γ₂ Γ A B
          t1' t2 (Bidegree.shift Δ1 d1) d2 ht1' ht2 hadd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [true, false] =
            Bidegree.shift Δ1 d1 + d2 := by
          simp only [vertexDegOf, vertexShiftOf, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          exact (Bidegree.shift_add_left Δ1 d1 d2 hΔ1).symm
        simp only [cornerTerm2, hdeg]; exact hp
    | [false, true] =>
        have hp := DHasType.pair Mode.runtime Γ₁ Γ₂ Γ A B
          t1 t2' d1 (Bidegree.shift Δ2 d2) ht1 ht2' hadd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [false, true] =
            d1 + Bidegree.shift Δ2 d2 := by
          simp only [vertexDegOf, vertexShiftOf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact (shift_add_right Δ2 d1 d2 hΔ2).symm
        simp only [cornerTerm2, hdeg]; exact hp
    | [true, true] =>
        have hp := DHasType.pair Mode.runtime Γ₁ Γ₂ Γ A B
          t1' t2' (Bidegree.shift Δ1 d1) (Bidegree.shift Δ2 d2) ht1' ht2' hadd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [true, true] =
            Bidegree.shift Δ1 d1 + Bidegree.shift Δ2 d2 := by
          simp only [vertexDegOf, vertexShiftOf, ↓reduceIte]
          exact (shift_pair_sum Δ1 Δ2 d1 d2 hΔ1 hΔ2).symm
        simp only [cornerTerm2, hdeg]; exact hp
    | [] => cases hlen
    | [_] => simp only [List.length_cons, List.length_nil] at hlen; omega
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
  edge_steps := by
    intro bits k hlen hk h0
    have hL : Δ1 ≤ (d1 + d2).pos := by
      cases d1; cases d2; simp only [Bidegree.add_def] at *; omega
    have hR : Δ2 ≤ (d1 + d2).pos := by
      cases d1; cases d2; simp only [Bidegree.add_def] at *; omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    match bits with
    | [b0, b1] =>
        cases hk01 with
        | inl hk0 =>
            subst hk0
            simp only [List.getD_cons_zero] at h0
            cases h0
            cases b1 with
            | false =>
                exact Steps.single (Step.congPairL t1 t1' t2 d1 d2 Δ1 h1 hL)
            | true =>
                have hL' : Δ1 ≤ (d1 + Bidegree.shift Δ2 d2).pos := by
                  cases d1; cases d2
                  simp only [Bidegree.add_def, Bidegree.shift_def] at *; omega
                exact Steps.single
                  (Step.congPairL t1 t1' t2' d1 (Bidegree.shift Δ2 d2) Δ1 h1 hL')
        | inr hk1 =>
            subst hk1
            simp only [List.getD_cons_succ, List.getD_cons_zero] at h0
            cases h0
            cases b0 with
            | false =>
                exact Steps.single (Step.congPairR t1 t2 t2' d1 d2 Δ2 h2 hR)
            | true =>
                have hR' : Δ2 ≤ (Bidegree.shift Δ1 d1 + d2).pos := by
                  cases d1; cases d2
                  simp only [Bidegree.add_def, Bidegree.shift_def] at *; omega
                exact Steps.single
                  (Step.congPairR t1' t2 t2' (Bidegree.shift Δ1 d1) d2 Δ2 h2 hR')
    | [] => cases hlen
    | [_] => simp only [List.length_cons, List.length_nil] at hlen; omega
    | _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

theorem tensorDCube2_confluent {Γ₁ Γ₂ Γ : Ctx} {A B : Ty}
    {t1 t1' t2 t2' : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (h1 : Step t1 d1 t1' (Bidegree.shift Δ1 d1))
    (h2 : Step t2 d2 t2' (Bidegree.shift Δ2 d2))
    (ht1 : DHasType Mode.runtime Γ₁ t1 A d1)
    (ht1' : DHasType Mode.runtime Γ₁ t1' A (Bidegree.shift Δ1 d1))
    (ht2 : DHasType Mode.runtime Γ₂ t2 B d2)
    (ht2' : DHasType Mode.runtime Γ₂ t2' B (Bidegree.shift Δ2 d2))
    (hΔ1 : Δ1 ≤ d1.pos) (hΔ2 : Δ2 ≤ d2.pos) :
    let C := tensorDCube2 hadd h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2
    C.termAt [true, true] = .pair t1' t2' ∧
    vertexDegOf C.Φ C.d_base [true, true] =
      Bidegree.shift (Δ1 + Δ2) (d1 + d2) ∧
    Bidegree.shift Δ2 (Bidegree.shift Δ1 (d1 + d2)) =
      Bidegree.shift Δ1 (Bidegree.shift Δ2 (d1 + d2)) := by
  refine ⟨rfl, ?_, cube_comm_2d Δ1 Δ2 (d1 + d2)⟩
  change vertexDegOf [Δ1, Δ2] (d1 + d2) [true, true] =
    Bidegree.shift (Δ1 + Δ2) (d1 + d2)
  have hvs : vertexShiftOf [Δ1, Δ2] [true, true] = Δ1 + Δ2 := by
    simp only [vertexShiftOf, ↓reduceIte, Nat.add_zero]
  simp only [vertexDegOf, hvs]

end DirectedCubical
end QCDTT
