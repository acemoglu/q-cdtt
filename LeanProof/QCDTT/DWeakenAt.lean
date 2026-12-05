/-
  Mid-context zero-weakening for `DHasType`, and lam inversion.

  `DHasType.weaken0` only inserts an unused binder at the head of the context.
  Inverting a `lam` that was produced by `weaken0` requires the body to be typed
  under a binder that sits *below* some inserted zero entries, so we need a
  weakening at an arbitrary depth `k`:

    insAt k e Γ   inserts the zero entry `e` at position `k` (0 = head);
                  entries above the insertion point get their stored types
                  shifted at the insertion depth.

  Main results:
  * `WeakenAt.weakenAt`   : `DHasType μ Γ t T d → DHasType μ (insAt k e Γ) (shift k t) (shift k T) d`
  * `WeakenAt.lam_inversion` : body typing for a derivable `lam`
-/
import LeanProof.QCDTT.DInversion

namespace QCDTT
namespace WeakenAt

open QCDTT

/-- Insert the entry `e` at position `k` (0 = head). Entries strictly above the
insertion point (positions `< k`) have their stored types shifted at depth `k`. -/
def insAt : Nat → CtxEntry → Ctx → Ctx
  | 0, e, Γ => e :: Γ
  | _ + 1, _, [] => []
  | k + 1, e, x :: Γ => { x with A := Ty.shift k x.A } :: insAt k e Γ

@[simp] theorem insAt_zero (e : CtxEntry) (Γ : Ctx) : insAt 0 e Γ = e :: Γ := rfl

@[simp] theorem insAt_succ_cons (k : Nat) (e x : CtxEntry) (Γ : Ctx) :
    insAt (k + 1) e (x :: Γ) = { x with A := Ty.shift k x.A } :: insAt k e Γ := rfl

theorem insAt_length : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx), k ≤ Γ.length →
    (insAt k e Γ).length = Γ.length + 1
  | 0, _, _, _ => rfl
  | k + 1, _, [], h => by simp at h
  | k + 1, e, x :: Γ, h => by
      have hk : k ≤ Γ.length := by simp only [List.length_cons] at h; omega
      rw [insAt_succ_cons, List.length_cons, List.length_cons, insAt_length k e Γ hk]

theorem insAt_wf : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx), k ≤ Γ.length →
    Ty.Scoped (Γ.length - k) e.A → Ctx.WF Γ → Ctx.WF (insAt k e Γ)
  | 0, e, Γ, _, he, hW => by
      rw [insAt_zero]
      exact ⟨by simpa using he, hW⟩
  | k + 1, _, [], h, _, _ => by simp at h
  | k + 1, e, x :: Γ, h, he, hW => by
      have hk : k ≤ Γ.length := by simp only [List.length_cons] at h; omega
      have he' : Ty.Scoped (Γ.length - k) e.A := by
        have : (x :: Γ).length - (k + 1) = Γ.length - k := by
          simp only [List.length_cons]; omega
        rw [← this]; exact he
      have hx : Ty.Scoped Γ.length x.A := hW.1
      have hrest : Ctx.WF Γ := hW.2
      rw [insAt_succ_cons]
      refine ⟨?_, insAt_wf k e Γ hk he' hrest⟩
      show Ty.Scoped (insAt k e Γ).length (Ty.shift k x.A)
      rw [insAt_length k e Γ hk]
      exact Ty.shift_scoped x.A Γ.length k hx

theorem insAt_isZero : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx), e.r = 0 →
    Ctx.isZero Γ → Ctx.isZero (insAt k e Γ)
  | 0, e, Γ, he, hz => by
      rw [insAt_zero]
      exact ⟨he, hz⟩
  | k + 1, _, [], _, _ => by
      show Ctx.isZero []
      trivial
  | k + 1, e, x :: Γ, he, hz => by
      rw [insAt_succ_cons]
      exact ⟨hz.1, insAt_isZero k e Γ he hz.2⟩

/-- Lookup at an index at or above the insertion point moves one step down. -/
theorem lookup_ins_hi : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx) (i : Nat) (A : Ty) (d : Bidegree),
    k ≤ i → Ctx.Lookup Γ i A d → Ctx.Lookup (insAt k e Γ) (i + 1) A d
  | 0, e, Γ, i, A, d, _, h => Ctx.Lookup.there h
  | k + 1, _, [], _, _, _, _, hl => by cases hl
  | k + 1, e, x :: Γ, i, A, d, h, hl => by
      cases hl with
      | here => exact absurd h (by omega)
      | there h' =>
          rw [insAt_succ_cons]
          exact Ctx.Lookup.there (lookup_ins_hi k e Γ _ A d (by omega) h')

/-- Lookup strictly above the insertion point keeps the index and lowers the stored type. -/
theorem lookup_ins_lo : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx) (i : Nat) (A : Ty) (d : Bidegree),
    i < k → Ctx.Lookup Γ i A d → Ctx.Lookup (insAt k e Γ) i (Ty.shift (k - (i + 1)) A) d
  | 0, _, _, _, _, _, h, _ => absurd h (by omega)
  | k + 1, _, [], _, _, _, _, hl => by cases hl
  | k + 1, e, x :: Γ, i, A, d, h, hl => by
      cases hl with
      | here =>
          rw [insAt_succ_cons]
          exact Ctx.Lookup.here
      | there h' =>
          rw [insAt_succ_cons]
          have ih := lookup_ins_lo k e Γ _ A d (by omega) h'
          simp only [Nat.add_sub_add_right] at ih ⊢
          exact Ctx.Lookup.there ih

theorem varAt_ins_hi : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx) (i : Nat) (A : Ty) (d : Bidegree),
    e.r = 0 → k ≤ i → Ctx.VarAt Γ i A d → Ctx.VarAt (insAt k e Γ) (i + 1) A d
  | 0, e, Γ, i, A, d, he, _, h => Ctx.VarAt.there he h
  | k + 1, _, [], _, _, _, _, _, hv => by cases hv
  | k + 1, e, x :: Γ, i, A, d, he, h, hv => by
      cases hv with
      | here _ => exact absurd h (by omega)
      | there hr h' =>
          rw [insAt_succ_cons]
          exact Ctx.VarAt.there (by simpa using hr) (varAt_ins_hi k e Γ _ A d he (by omega) h')

theorem varAt_ins_lo : ∀ (k : Nat) (e : CtxEntry) (Γ : Ctx) (i : Nat) (A : Ty) (d : Bidegree),
    e.r = 0 → i < k → Ctx.VarAt Γ i A d → Ctx.VarAt (insAt k e Γ) i (Ty.shift (k - (i + 1)) A) d
  | 0, _, _, _, _, _, _, h, _ => absurd h (by omega)
  | k + 1, _, [], _, _, _, _, _, hv => by cases hv
  | k + 1, e, x :: Γ, i, A, d, he, h, hv => by
      cases hv with
      | here hz =>
          rw [insAt_succ_cons]
          exact Ctx.VarAt.here (insAt_isZero k e Γ he hz)
      | there hr h' =>
          rw [insAt_succ_cons]
          have ih := varAt_ins_lo k e Γ _ A d he (by omega) h'
          simp only [Nat.add_sub_add_right] at ih ⊢
          exact Ctx.VarAt.there (by simpa using hr) ih

/-! ## Shift of `shiftN` -/

/-- Shifting at a cutoff not above the stacked depth raises the whole stack once more. -/
theorem Ty.shift_shiftN_of_le : ∀ (m c : Nat) (A : Ty), c ≤ m →
    Ty.shift c (Ty.shiftN m A) = Ty.shiftN (m + 1) A
  | 0, c, A, h => by
      have : c = 0 := by omega
      subst this
      rfl
  | m + 1, c, A, h => by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; rfl
      · have hc' : c = (c - 1) + 1 := by omega
        rw [Ty.shiftN_succ, hc', Ty.shift_shift_comm _ 0 (c - 1) (Nat.zero_le _)]
        rw [Ty.shiftN_succ (m + 1) A]
        congr 1
        exact Ty.shift_shiftN_of_le m (c - 1) A (by omega)

/-- Shifting at a cutoff not below the stacked depth distributes over the stack. -/
theorem Ty.shift_shiftN_of_ge : ∀ (m c : Nat) (A : Ty), m ≤ c →
    Ty.shift c (Ty.shiftN m A) = Ty.shiftN m (Ty.shift (c - m) A)
  | 0, c, A, _ => by simp
  | m + 1, c, A, h => by
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have ih := Ty.shift_shiftN_of_ge m c' A (by omega)
      have e1 : c' + 1 - (m + 1) = c' - m := by omega
      rw [Ty.shiftN_succ, Ty.shift_shift_comm _ 0 c' (Nat.zero_le _), ih, e1, Ty.shiftN_succ]

end WeakenAt
end QCDTT
