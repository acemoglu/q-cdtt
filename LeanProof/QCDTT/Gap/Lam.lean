import LeanProof.QCDTT

namespace QCDTT
namespace Gap

/-! ## ITEM 1: `lem:aux-inv`(iii), abstraction-spine inversion -/

/--
**`lem:aux-inv`(iii).** If `Γ ⊢_μ e : T @ d` and `peelTicks e = (m, lam r bd₁ A t)`, then
`T = Π_{r,bd₁} A. B` (so the `r, A, bd₁` of the λ agree with those of the Π),
`d = d₂ + ⟨0, m⟩`, the body is typed `⟨r,A,bd₁⟩ :: Γ ⊢ t : B @ d₂ + r·bd₁`, and
`1 ≤ bd₁.pos → 0 ∉ FV(B)`.
-/
theorem lam_spine_inversion {μ : Mode} {Γ : Ctx} {e : Term} {T : Ty} {d : Bidegree}
    {m r : Nat} {bd₁ : Bidegree} {A : Ty} {t : Term}
    (ht : DHasType μ Γ e T d)
    (hp : Term.peelTicks e = (m, .lam r bd₁ A t)) :
    ∃ (B : Ty) (d₂ : Bidegree),
      T = Ty.pi r bd₁ A B ∧ d = d₂ + ⟨0, m⟩ ∧
      DHasType μ (⟨r, A, bd₁⟩ :: Γ) t B (d₂ + r * bd₁) ∧
      (1 ≤ bd₁.pos → ¬ Ty.Occurs 0 B) := by
  obtain ⟨du, hdu, hd⟩ := ht.tick_spine_strip hp
  obtain ⟨B, hT, hb, ho⟩ := WeakenAt.lam_inversion hdu
  exact ⟨B, du, hT, hd, hb, ho⟩

/-- Version with the Π-type given: the λ-annotation and Π-annotation agree
(`r' = r`, `A' = A`, `bd₁' = bd₁`), as in the paper's statement. -/
theorem lam_spine_inversion_pi {μ : Mode} {Γ : Ctx} {e : Term} {d : Bidegree}
    {m r r' : Nat} {bd₁ bd₁' : Bidegree} {A A' B' : Ty} {t : Term}
    (ht : DHasType μ Γ e (Ty.pi r' bd₁' A' B') d)
    (hp : Term.peelTicks e = (m, .lam r bd₁ A t)) :
    r = r' ∧ bd₁ = bd₁' ∧ A = A' ∧
    ∃ d₂ : Bidegree, d = d₂ + ⟨0, m⟩ ∧
      DHasType μ (⟨r, A, bd₁⟩ :: Γ) t B' (d₂ + r * bd₁) ∧
      (1 ≤ bd₁.pos → ¬ Ty.Occurs 0 B') := by
  obtain ⟨B, d₂, hT, hd, hb, ho⟩ := lam_spine_inversion ht hp
  simp only [Ty.pi.injEq] at hT
  obtain ⟨h1, h2, h3, h4⟩ := hT
  subst h1 h2 h3 h4
  exact ⟨rfl, rfl, rfl, d₂, hd, hb, ho⟩

/-- `m = 0` instance recovers `WeakenAt.lam_inversion` (with `d₂ = d`). -/
theorem lam_spine_inversion_zero {μ : Mode} {Γ : Ctx} {r : Nat} {bd₁ : Bidegree} {A : Ty}
    {t : Term} {T : Ty} {d : Bidegree}
    (ht : DHasType μ Γ (.lam r bd₁ A t) T d) :
    ∃ B, T = Ty.pi r bd₁ A B ∧ DHasType μ (⟨r, A, bd₁⟩ :: Γ) t B (d + r * bd₁) ∧
      (1 ≤ bd₁.pos → ¬ Ty.Occurs 0 B) := by
  obtain ⟨B, d₂, hT, hd, hb, ho⟩ := lam_spine_inversion (m := 0) ht rfl
  have : d₂ = d := by
    rw [hd]; apply Bidegree.ext <;> simp [Bidegree.add_def]
  subst this
  exact ⟨B, hT, hb, ho⟩

#print axioms lam_spine_inversion
#print axioms lam_spine_inversion_pi
#print axioms lam_spine_inversion_zero

/-! ## ITEM 2: `lem:aux-ctx-add`(iii), splitting at a fixed position -/

/-- Lengths of the three contexts in a sum agree. -/
theorem ctxAddU_length {u : Nat} {P Q Γ : Ctx} (h : CtxAddU u P Q Γ) :
    P.length = Q.length ∧ Q.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ih => simp [ih.1, ih.2]

/-- Splitting at a fixed position, existence **and** unconditional uniqueness (every `u`,
including `u = 0`): if `P + u·Q = X ++ ⟨r,A,d⟩ :: Y`, there is a split of `P`, `Q` with
`|Xp| = |Xq| = |X|` (`p + u q = r`, `Xp + u Xq = X`, `Yp + u Yq = Y`), and any two
splits of `P`, `Q` with prefixes of length `|X|` coincide. -/
theorem ctx_split_unique_fixed_length {u : Nat} {P Q X Y : Ctx} {r : Nat} {A : Ty}
    {d : Bidegree} (h : CtxAddU u P Q (X ++ ⟨r, A, d⟩ :: Y)) :
    ∃ Xp Xq p q Yp Yq,
      P = Xp ++ ⟨p, A, d⟩ :: Yp ∧ Q = Xq ++ ⟨q, A, d⟩ :: Yq ∧
      p + u * q = r ∧ CtxAddU u Xp Xq X ∧ CtxAddU u Yp Yq Y ∧
      Xp.length = X.length ∧ Xq.length = X.length ∧
      ∀ {Xp' Xq' Yp' Yq' : Ctx} {p' q' : Nat},
        P = Xp' ++ ⟨p', A, d⟩ :: Yp' → Q = Xq' ++ ⟨q', A, d⟩ :: Yq' →
        Xp'.length = X.length → Xq'.length = X.length →
        Xp' = Xp ∧ Yp' = Yp ∧ p' = p ∧ Xq' = Xq ∧ Yq' = Yq ∧ q' = q := by
  obtain ⟨Xp, Xq, p, q, Yp, Yq, hP, hQ, hr, hX, hY⟩ := CtxAddU.append_inv h
  have hl := ctxAddU_length hX
  refine ⟨Xp, Xq, p, q, Yp, Yq, hP, hQ, hr, hX, hY, hl.1.trans hl.2, hl.2, ?_⟩
  intro Xp' Xq' Yp' Yq' p' q' hP' hQ' h1 h2
  have h3 : Xp'.length = Xp.length := h1.trans (hl.1.trans hl.2).symm
  have h4 : Xq'.length = Xq.length := h2.trans hl.2.symm
  have e1 : Xp' ++ ⟨p', A, d⟩ :: Yp' = Xp ++ ⟨p, A, d⟩ :: Yp := hP'.symm.trans hP
  have e2 : Xq' ++ ⟨q', A, d⟩ :: Yq' = Xq ++ ⟨q, A, d⟩ :: Yq := hQ'.symm.trans hQ
  obtain ⟨a1, a2⟩ := List.append_inj e1 h3
  obtain ⟨b1, b2⟩ := List.append_inj e2 h4
  simp only [List.cons.injEq, CtxEntry.mk.injEq] at a2 b2
  obtain ⟨⟨hp, _, _⟩, hyp⟩ := a2
  obtain ⟨⟨hq, _, _⟩, hyq⟩ := b2
  exact ⟨a1, hyp, hp, b1, hyq, hq⟩

#print axioms ctxAddU_length
#print axioms ctx_split_unique_fixed_length

/-- Without fixing `|Ξ|` the position of the split is **not** determined: a context
with two equal entries splits at index `0` and at index `1` (so the uniqueness in
(iii) is only meaningful for the given decomposition `(Y, x, Ξ)` of `Γ`). -/
theorem ctx_split_position_not_unique :
    ∃ (P Q Γ X X' Y Y' : Ctx) (r : Nat) (A : Ty) (d : Bidegree),
      CtxAddU 1 P Q Γ ∧ Γ = X ++ ⟨r, A, d⟩ :: Y ∧ Γ = X' ++ ⟨r, A, d⟩ :: Y' ∧
      X ≠ X' := by
  refine ⟨[⟨1, .univ 0, ⟨0, 0⟩⟩, ⟨1, .univ 0, ⟨0, 0⟩⟩],
    [⟨0, .univ 0, ⟨0, 0⟩⟩, ⟨0, .univ 0, ⟨0, 0⟩⟩],
    [⟨1, .univ 0, ⟨0, 0⟩⟩, ⟨1, .univ 0, ⟨0, 0⟩⟩],
    [], [⟨1, .univ 0, ⟨0, 0⟩⟩], [⟨1, .univ 0, ⟨0, 0⟩⟩], [], 1, .univ 0, ⟨0, 0⟩, ?_, rfl, rfl, ?_⟩
  · have h := CtxAddU.cons (u := 1) (p := 1) (q := 0) (A := .univ 0) (d := ⟨0, 0⟩)
      (CtxAddU.cons (u := 1) (p := 1) (q := 0) (A := .univ 0) (d := ⟨0, 0⟩) CtxAddU.nil)
    simpa using h
  · intro h
    cases h

end Gap
end QCDTT
