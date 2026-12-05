import LeanProof.QCDTT

namespace QCDTT
namespace Gap

/-! ## (1) thm:dir-grp (i): inversion of `Cell-Gen` -/

/-- The conclusion of the inversion lemma: all premises of `Cell-Gen`. -/
def CellInv (Γ : Ctx) (k : Nat) (A : Ty) (p q : Term) (Δ : Nat)
    (T : Ty) (d : Bidegree) : Prop :=
  T = .hom k A p q ∧ d = ⟨0, Δ⟩ ∧ 1 ≤ k ∧ Ty.Scoped Γ.length A ∧ Ctx.isZero Γ ∧
  deltaMin k ≤ Δ ∧
  ∃ dp dq : Nat,
    DHasType Mode.erased Γ p A ⟨0, dp⟩ ∧ DHasType Mode.erased Γ q A ⟨0, dq⟩ ∧
    dp + deltaMin k ≤ dq

/-- Inversion for the `Cell-Gen` generator. Note: the only other rule whose
conclusion can be a `cell` term is `weaken0` (de Bruijn weakening by an unused
binder), which keeps the shape (all data shifted); the lemma covers that case. -/
theorem cell_inversion {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q : Term} {Δ : Nat}
    {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ (.cell k A p q Δ) T d) :
    CellInv Γ k A p q Δ T d := by
  generalize ht : Term.cell k A p q Δ = t at h
  induction h generalizing k A p q Δ with
  | cell μ Γ k' A' p' q' dp dq dneg hk hA hp hq hz hfloor hpol ihp ihq =>
      injection ht with h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      exact ⟨rfl, rfl, hk, hA, hz, hfloor, dp, dq, hp, hq, hpol⟩
  | weaken0 μ Γ B dB t t' A0 d0 hB hty heq ih =>
      subst ht
      cases t with
      | cell k0 A1 p1 q1 Δ1 =>
          simp only [Term.shift, Term.cell.injEq] at heq
          obtain ⟨h1, h2, h3, h4, h5⟩ := heq
          subst h1 h5 h2 h3 h4
          obtain ⟨hT, hd, hk, hA, hz, hfl, dp, dq, hp, hq, hpol⟩ := ih rfl
          subst hT
          refine ⟨?_, hd, hk, ?_, ?_, hfl, dp, dq, ?_, ?_, hpol⟩
          · rfl
          · exact Ty.shift_scoped _ _ _ hA
          · exact ⟨rfl, hz⟩
          · exact DHasType.weaken0 Mode.erased Γ B dB p1 _ A1 _ hB hp rfl
          · exact DHasType.weaken0 Mode.erased Γ B dB q1 _ A1 _ hB hq rfl
      | _ => simp [Term.shift] at heq
  | _ => cases ht

#print axioms cell_inversion

/-- Corollary: the polarity-floor premises read off from a typed generator. -/
theorem cell_floor {μ : Mode} {Γ : Ctx} {k : Nat} {A : Ty} {p q : Term} {Δ : Nat}
    {T : Ty} {d : Bidegree}
    (h : DHasType μ Γ (.cell k A p q Δ) T d) :
    deltaMin k ≤ Δ ∧ ∃ dp dq : Nat, dp + deltaMin k ≤ dq := by
  obtain ⟨_, _, _, _, _, hf, dp, dq, _, _, hpol⟩ := cell_inversion h
  exact ⟨hf, dp, dq, hpol⟩

#print axioms cell_floor

/-! ## (2),(3) arithmetic of phase paths -/

open DirectedCubical in
/-- Lemma (c), first part. No hypotheses beyond `Δ ≥ 1` (no `Δ ≤ d⁺`, no `Σ ≥ 1`):
the kinetic component is never truncated, only the active component is. -/
theorem applyPath_shift_ne_of_pos (Δ : Nat) (hΔ : 1 ≤ Δ) (d : Bidegree) (Ψ : PhaseCtx) :
    applyPath Ψ (Bidegree.shift Δ d) ≠ d := by
  intro heq
  have hneg := congrArg Bidegree.neg heq
  rw [applyPath_neg] at hneg
  simp only [Bidegree.shift] at hneg
  omega

open DirectedCubical in
/-- Lemma (c), second part, unconditional: `Σ(Ψ) ≥ 1 ⇒ ap(Ψ,d) ≠ d`. -/
theorem applyPath_ne_of_pos (d : Bidegree) (Ψ : PhaseCtx)
    (hΨ : 1 ≤ PhaseCtx.totalShift Ψ) : applyPath Ψ d ≠ d := by
  intro heq
  have hneg := congrArg Bidegree.neg heq
  rw [applyPath_neg] at hneg
  rw [PhaseCtx.totalShift_eq_sum] at hΨ
  omega

open DirectedCubical in
/-- The (c) kinetic strict-increase statement, as in the paper. -/
theorem applyPath_shift_neg_gt (Δ : Nat) (hΔ : 1 ≤ Δ) (d : Bidegree) (Ψ : PhaseCtx) :
    d.neg < (applyPath Ψ (Bidegree.shift Δ d)).neg := by
  rw [applyPath_neg]
  simp only [Bidegree.shift]
  omega

open DirectedCubical in
/-- thm:dir-grp (ii) without the extra hypotheses `Δ ≤ d⁺` and `Σ(Ψ) ≥ 1`. -/
theorem no_backward_kan_fill_clean (Δ : Nat) (hΔ : 1 ≤ Δ) (d : Bidegree) (Ψ : PhaseCtx) :
    applyPath Ψ (Bidegree.shift Δ d) ≠ d :=
  applyPath_shift_ne_of_pos Δ hΔ d Ψ

#print axioms applyPath_shift_ne_of_pos
#print axioms applyPath_ne_of_pos
#print axioms no_backward_kan_fill_clean

/-- Sanity: truncation does occur in the `d⁺` component (`d⁺ = 0`), yet `d` is not
recovered, because the `d⁻` component is untruncated. -/
example : DirectedCubical.applyPath [5] (⟨0, 0⟩ : Bidegree) = ⟨0, 5⟩ := by decide

example : DirectedCubical.applyPath [5] (⟨0, 0⟩ : Bidegree) ≠ ⟨0, 0⟩ := by decide

end Gap
end QCDTT
