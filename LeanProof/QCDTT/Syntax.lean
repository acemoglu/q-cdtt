/-
  Q-CDTT — Resource + directed cubical syntax (restored open-term metatheory).

  Types : Univ | Base | Π_r^{d₁} A.B | A ⊗ B | iPath_Δ(A,t₀,t₁) | Hom_A^k(p,q)
  Terms : var | const | λ | app_{r,d_a} | pair | letPair | tick | iLam | iApp0 | iApp1
        | cell^k_{A,p,q}(d⁻) | refl_k | comp_k

  Slice B1a only: Hom, crystal `cell`, `refl`, and `comp` (no inv, whisker, hcomp,
  transport, or dirJ). Applications are self-describing: `Term.app r da f a`
  fixes Δ_β / τ in untyped Step.
-/
import LeanProof.QCDTT.Bidegree

namespace QCDTT

/-! ## Types and terms (mutual: iPath indexes terms) -/

mutual

/-- Types: `Univ | Base | Π_r^{d₁} | ⊗ | iPath | Hom_A^k(p,q)`. -/
inductive Ty : Type where
  | univ (ℓ : Nat) : Ty
  | base (ℓ : Nat) : Ty
  | pi (r : Nat) (d₁ : Bidegree) (A B : Ty) : Ty
  | tensor (A B : Ty) : Ty
  | iPath (delta : Nat) (A : Ty) (t0 t1 : Term) : Ty
  /-- Crystal-endpoint transition type `Hom_A^k(p,q)`. Endpoints are closed in judgments. -/
  | hom (k : Nat) (A : Ty) (p q : Term) : Ty

/-- Terms (De Bruijn) + directed cubical primitives. -/
inductive Term : Type where
  | var (i : Nat) : Term
  | const (dc : Nat) : Term
  /-- Binder carries declared resource degree `bd1` (`x :_r A @ bd1`). -/
  | lam (r : Nat) (bd1 : Bidegree) (A : Ty) (body : Term) : Term
  /-- Self-describing application: multiplicity `r` and argument degree `da`. -/
  | app (r : Nat) (da : Bidegree) (f a : Term) : Term
  | pair (a b : Term) : Term
  /-- Tensor eliminator: `let x ⊗ y = u in v` (De Bruijn: body under two binders). -/
  | letPair (u body : Term) : Term
  | tick (Δ : Nat) (t : Term) : Term
  | iLam (delta : Nat) (t0 t1 : Term) : Term
  | iApp0 (e : Term) : Term
  | iApp1 (e : Term) : Term
  /-- Crystal cell generator `cell^k_{A,p,q}(d⁻)`. -/
  | cell (k : Nat) (A : Ty) (p q : Term) (dneg : Nat) : Term
  /-- Reflexivity unit `refl_k(p)`. -/
  | refl (k : Nat) (p : Term) : Term
  /-- Vertical composition `comp_k(φ₁,φ₂)`. -/
  | comp (k : Nat) (phi1 phi2 : Term) : Term
  /-- Groupoid inverse `inv_k(φ)`, only typed for `k ≥ 4`. -/
  | inv (k : Nat) (phi : Term) : Term
  /-- Left whiskering `whiskerL_k(f, α)`. -/
  | whiskerL (k : Nat) (f alpha : Term) : Term
  /-- Right whiskering `whiskerR_k(α, f)`. -/
  | whiskerR (k : Nat) (alpha f : Term) : Term
  /-- Horizontal composite of two 2-cells. -/
  | hcomp2 (alpha psi : Term) : Term
  /-- Associator coherence cell. -/
  | assocCell (k : Nat) (phi1 phi2 phi3 : Term) : Term
  /-- Interchange coherence cell. -/
  | interchangeCell (a1 a2 b1 b2 : Term) : Term
  /-- Pentagon coherence cell. -/
  | pentagonCell (k : Nat) (phi1 phi2 phi3 phi4 : Term) : Term
  /-- 4-dimensional diamond coherence cell. -/
  | diamond3 (sL sR : Term) : Term
  /-- Zamolodchikov coherence cell (same typing as `diamond3`). -/
  | zamolodchikovCell (sL sR : Term) : Term
  /-- Gray swap of two 2-cells. -/
  | graySwap (psi1 psi2 : Term) : Term
  /-- Transport along a `Hom¹` cell. -/
  | transport (phi u : Term) : Term
  /-- Directed path induction with motive binders `z` and `y`. -/
  | dirJ (P : Ty) (d phi : Term) : Term

end

abbrev Term.tensor (a b : Term) : Term := .pair a b

/-! ## De Bruijn shift / subst / parallel apply -/

mutual

def Ty.shift (c : Nat) : Ty → Ty
  | .univ ℓ => .univ ℓ
  | .base ℓ => .base ℓ
  | .pi r d₁ A B => .pi r d₁ (Ty.shift c A) (Ty.shift (c + 1) B)
  | .tensor A B => .tensor (Ty.shift c A) (Ty.shift c B)
  | .iPath Δ A t0 t1 =>
      .iPath Δ (Ty.shift c A) (Term.shift c t0) (Term.shift c t1)
  | .hom k A p q =>
      .hom k (Ty.shift c A) (Term.shift c p) (Term.shift c q)

def Term.shift (c : Nat) : Term → Term
  | .var i => if c ≤ i then .var (i + 1) else .var i
  | .const dc => .const dc
  | .lam r bd1 A t => .lam r bd1 (Ty.shift c A) (Term.shift (c + 1) t)
  | .app r da f a => .app r da (Term.shift c f) (Term.shift c a)
  | .pair a b => .pair (Term.shift c a) (Term.shift c b)
  | .letPair u body => .letPair (Term.shift c u) (Term.shift (c + 2) body)
  | .tick Δ t => .tick Δ (Term.shift c t)
  | .iLam Δ t0 t1 => .iLam Δ (Term.shift c t0) (Term.shift c t1)
  | .iApp0 e => .iApp0 (Term.shift c e)
  | .iApp1 e => .iApp1 (Term.shift c e)
  | .cell k A p q dneg =>
      .cell k (Ty.shift c A) (Term.shift c p) (Term.shift c q) dneg
  | .refl k p => .refl k (Term.shift c p)
  | .comp k phi1 phi2 => .comp k (Term.shift c phi1) (Term.shift c phi2)
  | .inv k phi => .inv k (Term.shift c phi)
  | .whiskerL k f alpha => .whiskerL k (Term.shift c f) (Term.shift c alpha)
  | .whiskerR k alpha f => .whiskerR k (Term.shift c alpha) (Term.shift c f)
  | .hcomp2 alpha psi => .hcomp2 (Term.shift c alpha) (Term.shift c psi)
  | .assocCell k phi1 phi2 phi3 =>
      .assocCell k (Term.shift c phi1) (Term.shift c phi2) (Term.shift c phi3)
  | .interchangeCell a1 a2 b1 b2 =>
      .interchangeCell (Term.shift c a1) (Term.shift c a2) (Term.shift c b1) (Term.shift c b2)
  | .pentagonCell k phi1 phi2 phi3 phi4 =>
      .pentagonCell k (Term.shift c phi1) (Term.shift c phi2)
        (Term.shift c phi3) (Term.shift c phi4)
  | .diamond3 sL sR => .diamond3 (Term.shift c sL) (Term.shift c sR)
  | .zamolodchikovCell sL sR =>
      .zamolodchikovCell (Term.shift c sL) (Term.shift c sR)
  | .graySwap psi1 psi2 => .graySwap (Term.shift c psi1) (Term.shift c psi2)
  | .transport phi u => .transport (Term.shift c phi) (Term.shift c u)
  | .dirJ P d phi => .dirJ (Ty.shift (c + 2) P) (Term.shift c d) (Term.shift c phi)

end

mutual

def Ty.subst (k : Nat) (s : Term) : Ty → Ty
  | .univ ℓ => .univ ℓ
  | .base ℓ => .base ℓ
  | .pi r d₁ A B => .pi r d₁ (Ty.subst k s A) (Ty.subst (k + 1) (Term.shift 0 s) B)
  | .tensor A B => .tensor (Ty.subst k s A) (Ty.subst k s B)
  | .iPath Δ A t0 t1 =>
      .iPath Δ (Ty.subst k s A) (Term.subst k s t0) (Term.subst k s t1)
  | .hom kA A p q =>
      .hom kA (Ty.subst k s A) (Term.subst k s p) (Term.subst k s q)

def Term.subst (k : Nat) (s : Term) : Term → Term
  | .var i =>
      if i = k then s
      else if k < i then .var (i - 1)
      else .var i
  | .const dc => .const dc
  | .lam r bd1 A t => .lam r bd1 (Ty.subst k s A) (Term.subst (k + 1) (Term.shift 0 s) t)
  | .app r da f a => .app r da (Term.subst k s f) (Term.subst k s a)
  | .pair a b => .pair (Term.subst k s a) (Term.subst k s b)
  | .letPair u body =>
      .letPair (Term.subst k s u)
        (Term.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) body)
  | .tick Δ t => .tick Δ (Term.subst k s t)
  | .iLam Δ t0 t1 => .iLam Δ (Term.subst k s t0) (Term.subst k s t1)
  | .iApp0 e => .iApp0 (Term.subst k s e)
  | .iApp1 e => .iApp1 (Term.subst k s e)
  | .cell kA A p q dneg =>
      .cell kA (Ty.subst k s A) (Term.subst k s p) (Term.subst k s q) dneg
  | .refl kA p => .refl kA (Term.subst k s p)
  | .comp kA phi1 phi2 => .comp kA (Term.subst k s phi1) (Term.subst k s phi2)
  | .inv kA phi => .inv kA (Term.subst k s phi)
  | .whiskerL kA f alpha =>
      .whiskerL kA (Term.subst k s f) (Term.subst k s alpha)
  | .whiskerR kA alpha f =>
      .whiskerR kA (Term.subst k s alpha) (Term.subst k s f)
  | .hcomp2 alpha psi => .hcomp2 (Term.subst k s alpha) (Term.subst k s psi)
  | .assocCell kA phi1 phi2 phi3 =>
      .assocCell kA (Term.subst k s phi1) (Term.subst k s phi2) (Term.subst k s phi3)
  | .interchangeCell a1 a2 b1 b2 =>
      .interchangeCell (Term.subst k s a1) (Term.subst k s a2)
        (Term.subst k s b1) (Term.subst k s b2)
  | .pentagonCell kA phi1 phi2 phi3 phi4 =>
      .pentagonCell kA (Term.subst k s phi1) (Term.subst k s phi2)
        (Term.subst k s phi3) (Term.subst k s phi4)
  | .diamond3 sL sR => .diamond3 (Term.subst k s sL) (Term.subst k s sR)
  | .zamolodchikovCell sL sR =>
      .zamolodchikovCell (Term.subst k s sL) (Term.subst k s sR)
  | .graySwap psi1 psi2 => .graySwap (Term.subst k s psi1) (Term.subst k s psi2)
  | .transport phi u => .transport (Term.subst k s phi) (Term.subst k s u)
  | .dirJ P d phi =>
      .dirJ (Ty.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) P)
        (Term.subst k s d) (Term.subst k s phi)

end

def Term.subst0 (a t : Term) : Term := Term.subst 0 a t
def Ty.subst0 (a : Term) (B : Ty) : Ty := Ty.subst 0 a B
def Ty.shift0 (A : Ty) : Ty := Ty.shift 0 A

def Subst.lift (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => Term.shift 0 (σ i)

/-- Lift twice (for `letPair` body under two binders). -/
def Subst.lift2 (σ : Nat → Term) : Nat → Term :=
  Subst.lift (Subst.lift σ)

mutual
def Ty.applyTm (σ : Nat → Term) : Ty → Ty
  | .univ ℓ => .univ ℓ
  | .base ℓ => .base ℓ
  | .pi r d₁ A B => .pi r d₁ (Ty.applyTm σ A) (Ty.applyTm (Subst.lift σ) B)
  | .tensor A B => .tensor (Ty.applyTm σ A) (Ty.applyTm σ B)
  | .iPath Δ A t0 t1 =>
      .iPath Δ (Ty.applyTm σ A) (Term.applyTm σ t0) (Term.applyTm σ t1)
  | .hom k A p q =>
      .hom k (Ty.applyTm σ A) (Term.applyTm σ p) (Term.applyTm σ q)

def Term.applyTm (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .const dc => .const dc
  | .lam r bd1 A t => .lam r bd1 (Ty.applyTm σ A) (Term.applyTm (Subst.lift σ) t)
  | .app r da f a => .app r da (Term.applyTm σ f) (Term.applyTm σ a)
  | .pair a b => .pair (Term.applyTm σ a) (Term.applyTm σ b)
  | .letPair u body =>
      .letPair (Term.applyTm σ u) (Term.applyTm (Subst.lift2 σ) body)
  | .tick Δ t => .tick Δ (Term.applyTm σ t)
  | .iLam Δ t0 t1 => .iLam Δ (Term.applyTm σ t0) (Term.applyTm σ t1)
  | .iApp0 e => .iApp0 (Term.applyTm σ e)
  | .iApp1 e => .iApp1 (Term.applyTm σ e)
  | .cell k A p q dneg =>
      .cell k (Ty.applyTm σ A) (Term.applyTm σ p) (Term.applyTm σ q) dneg
  | .refl k p => .refl k (Term.applyTm σ p)
  | .comp k phi1 phi2 => .comp k (Term.applyTm σ phi1) (Term.applyTm σ phi2)
  | .inv k phi => .inv k (Term.applyTm σ phi)
  | .whiskerL k f alpha => .whiskerL k (Term.applyTm σ f) (Term.applyTm σ alpha)
  | .whiskerR k alpha f => .whiskerR k (Term.applyTm σ alpha) (Term.applyTm σ f)
  | .hcomp2 alpha psi => .hcomp2 (Term.applyTm σ alpha) (Term.applyTm σ psi)
  | .assocCell k phi1 phi2 phi3 =>
      .assocCell k (Term.applyTm σ phi1) (Term.applyTm σ phi2) (Term.applyTm σ phi3)
  | .interchangeCell a1 a2 b1 b2 =>
      .interchangeCell (Term.applyTm σ a1) (Term.applyTm σ a2)
        (Term.applyTm σ b1) (Term.applyTm σ b2)
  | .pentagonCell k phi1 phi2 phi3 phi4 =>
      .pentagonCell k (Term.applyTm σ phi1) (Term.applyTm σ phi2)
        (Term.applyTm σ phi3) (Term.applyTm σ phi4)
  | .diamond3 sL sR => .diamond3 (Term.applyTm σ sL) (Term.applyTm σ sR)
  | .zamolodchikovCell sL sR =>
      .zamolodchikovCell (Term.applyTm σ sL) (Term.applyTm σ sR)
  | .graySwap psi1 psi2 => .graySwap (Term.applyTm σ psi1) (Term.applyTm σ psi2)
  | .transport phi u => .transport (Term.applyTm σ phi) (Term.applyTm σ u)
  | .dirJ P d phi =>
      .dirJ (Ty.applyTm (Subst.lift2 σ) P) (Term.applyTm σ d) (Term.applyTm σ phi)
end

/-! ## Simplification lemmas -/

@[simp] theorem Ty.subst_univ (k : Nat) (s : Term) (ℓ : Nat) :
    Ty.subst k s (.univ ℓ) = .univ ℓ := rfl
@[simp] theorem Ty.subst_base (k : Nat) (s : Term) (ℓ : Nat) :
    Ty.subst k s (.base ℓ) = .base ℓ := rfl
@[simp] theorem Ty.subst_tensor (k : Nat) (s : Term) (A B : Ty) :
    Ty.subst k s (.tensor A B) = .tensor (Ty.subst k s A) (Ty.subst k s B) := rfl
@[simp] theorem Ty.subst0_base (a : Term) (ℓ : Nat) :
    Ty.subst0 a (.base ℓ) = .base ℓ := rfl
@[simp] theorem Ty.subst0_tensor (a : Term) (A B : Ty) :
    Ty.subst0 a (.tensor A B) = .tensor (Ty.subst0 a A) (Ty.subst0 a B) := rfl

@[simp] theorem Term.subst0_var0 (a : Term) : Term.subst0 a (.var 0) = a := by
  simp only [Term.subst0, Term.subst, ↓reduceIte]
@[simp] theorem Term.subst0_const (a : Term) (dc : Nat) :
    Term.subst0 a (.const dc) = .const dc := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_pair (a t₁ t₂ : Term) :
    Term.subst0 a (.pair t₁ t₂) = .pair (Term.subst0 a t₁) (Term.subst0 a t₂) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_tick (a : Term) (Δ : Nat) (t : Term) :
    Term.subst0 a (.tick Δ t) = .tick Δ (Term.subst0 a t) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_app (a : Term) (r : Nat) (da : Bidegree) (f b : Term) :
    Term.subst0 a (.app r da f b) =
      .app r da (Term.subst0 a f) (Term.subst0 a b) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_iLam (a : Term) (Δ : Nat) (t0 t1 : Term) :
    Term.subst0 a (.iLam Δ t0 t1) =
      .iLam Δ (Term.subst0 a t0) (Term.subst0 a t1) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_iApp0 (a e : Term) :
    Term.subst0 a (.iApp0 e) = .iApp0 (Term.subst0 a e) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_iApp1 (a e : Term) :
    Term.subst0 a (.iApp1 e) = .iApp1 (Term.subst0 a e) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Ty.subst_hom (k : Nat) (s : Term) (kA : Nat) (A : Ty) (p q : Term) :
    Ty.subst k s (.hom kA A p q) =
      .hom kA (Ty.subst k s A) (Term.subst k s p) (Term.subst k s q) := rfl
@[simp] theorem Term.subst0_cell (a : Term) (k : Nat) (A : Ty) (p q : Term) (dneg : Nat) :
    Term.subst0 a (.cell k A p q dneg) =
      .cell k (Ty.subst0 a A) (Term.subst0 a p) (Term.subst0 a q) dneg := by
  simp only [Term.subst0, Ty.subst0, Term.subst]
@[simp] theorem Term.subst0_refl (a : Term) (k : Nat) (p : Term) :
    Term.subst0 a (.refl k p) = .refl k (Term.subst0 a p) := by
  simp only [Term.subst0, Term.subst]
@[simp] theorem Term.subst0_comp (a : Term) (k : Nat) (phi1 phi2 : Term) :
    Term.subst0 a (.comp k phi1 phi2) =
      .comp k (Term.subst0 a phi1) (Term.subst0 a phi2) := by
  simp only [Term.subst0, Term.subst]

/-- Free occurrence of de Bruijn index `k` (binders shift the cutoff). -/
def Term.mentions (k : Nat) : Term → Bool
  | .var i => decide (i = k)
  | .const _ => false
  | .lam _ _ _ t => Term.mentions (k + 1) t
  | .app _ _ f a => Term.mentions k f || Term.mentions k a
  | .pair a b => Term.mentions k a || Term.mentions k b
  | .letPair u v => Term.mentions k u || Term.mentions (k + 2) v
  | .tick _ t => Term.mentions k t
  | .iLam _ t0 t1 => Term.mentions k t0 || Term.mentions k t1
  | .iApp0 e => Term.mentions k e
  | .iApp1 e => Term.mentions k e
  | .cell _ _ p q _ => Term.mentions k p || Term.mentions k q
  | .refl _ p => Term.mentions k p
  | .comp _ phi1 phi2 => Term.mentions k phi1 || Term.mentions k phi2
  | .inv _ phi => Term.mentions k phi
  | .whiskerL _ f alpha => Term.mentions k f || Term.mentions k alpha
  | .whiskerR _ alpha f => Term.mentions k alpha || Term.mentions k f
  | .hcomp2 alpha psi => Term.mentions k alpha || Term.mentions k psi
  | .assocCell _ phi1 phi2 phi3 =>
      Term.mentions k phi1 || Term.mentions k phi2 || Term.mentions k phi3
  | .interchangeCell a1 a2 b1 b2 =>
      Term.mentions k a1 || Term.mentions k a2 || Term.mentions k b1 || Term.mentions k b2
  | .pentagonCell _ phi1 phi2 phi3 phi4 =>
      Term.mentions k phi1 || Term.mentions k phi2 || Term.mentions k phi3 || Term.mentions k phi4
  | .diamond3 sL sR => Term.mentions k sL || Term.mentions k sR
  | .zamolodchikovCell sL sR => Term.mentions k sL || Term.mentions k sR
  | .graySwap psi1 psi2 => Term.mentions k psi1 || Term.mentions k psi2
  | .transport phi u => Term.mentions k phi || Term.mentions k u
  | .dirJ _ d phi => Term.mentions k d || Term.mentions k phi

theorem Term.mentions_shift (c n : Nat) (h : c ≤ n) :
    ∀ t : Term, Term.mentions (n + 1) (Term.shift c t) = Term.mentions n t
  | .var i => by
      simp only [Term.shift]
      by_cases hc : c ≤ i
      · simp only [hc, ↓reduceIte, Term.mentions]
        by_cases hie : i = n
        · subst hie
          rw [decide_eq_true (by rfl : i + 1 = i + 1), decide_eq_true (by rfl : i = i)]
        · have : i + 1 ≠ n + 1 := by omega
          simp [decide_eq_false hie, decide_eq_false this]
      · simp only [hc, ↓reduceIte, Term.mentions]
        have h1 : i ≠ n := by omega
        have h2 : i ≠ n + 1 := by omega
        simp [decide_eq_false h1, decide_eq_false h2]
  | .const _ => rfl
  | .lam _ _ _ t => by
      simpa [Term.shift, Term.mentions] using
        Term.mentions_shift (c + 1) (n + 1) (Nat.succ_le_succ h) t
  | .app _ _ f a => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h f,
        Term.mentions_shift c n h a]
  | .pair a b => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h a,
        Term.mentions_shift c n h b]
  | .letPair u v => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h u,
        Term.mentions_shift (c + 2) (n + 2) (Nat.add_le_add_right h 2) v]
  | .tick _ t => by
      simpa [Term.shift, Term.mentions] using Term.mentions_shift c n h t
  | .iLam _ t0 t1 => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h t0,
        Term.mentions_shift c n h t1]
  | .iApp0 e => by
      simpa [Term.shift, Term.mentions] using Term.mentions_shift c n h e
  | .iApp1 e => by
      simpa [Term.shift, Term.mentions] using Term.mentions_shift c n h e
  | .cell _ _ p q _ => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h p,
        Term.mentions_shift c n h q]
  | .refl _ p => by
      simpa [Term.shift, Term.mentions] using Term.mentions_shift c n h p
  | .comp _ phi1 phi2 => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h phi1,
        Term.mentions_shift c n h phi2]
  | .inv _ phi => by
      simpa [Term.shift, Term.mentions] using Term.mentions_shift c n h phi
  | .whiskerL _ f alpha => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h f,
        Term.mentions_shift c n h alpha]
  | .whiskerR _ alpha f => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h alpha,
        Term.mentions_shift c n h f]
  | .hcomp2 alpha psi => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h alpha,
        Term.mentions_shift c n h psi]
  | .assocCell _ phi1 phi2 phi3 => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h phi1,
        Term.mentions_shift c n h phi2, Term.mentions_shift c n h phi3]
  | .interchangeCell a1 a2 b1 b2 => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h a1,
        Term.mentions_shift c n h a2, Term.mentions_shift c n h b1, Term.mentions_shift c n h b2]
  | .pentagonCell _ phi1 phi2 phi3 phi4 => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h phi1,
        Term.mentions_shift c n h phi2, Term.mentions_shift c n h phi3,
        Term.mentions_shift c n h phi4]
  | .diamond3 sL sR => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h sL,
        Term.mentions_shift c n h sR]
  | .zamolodchikovCell sL sR => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h sL,
        Term.mentions_shift c n h sR]
  | .graySwap psi1 psi2 => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h psi1,
        Term.mentions_shift c n h psi2]
  | .transport phi u => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h phi,
        Term.mentions_shift c n h u]
  | .dirJ _ d phi => by
      simp only [Term.shift, Term.mentions, Term.mentions_shift c n h d,
        Term.mentions_shift c n h phi]

/-- No `iApp1` anywhere (no scrutinee can spend potential). -/
def Term.noIApp1 : Term → Prop
  | .var _ => True
  | .const _ => True
  | .lam _ _ _ t => Term.noIApp1 t
  | .app _ _ f a => Term.noIApp1 f ∧ Term.noIApp1 a
  | .pair a b => Term.noIApp1 a ∧ Term.noIApp1 b
  | .letPair u v => Term.noIApp1 u ∧ Term.noIApp1 v
  | .tick _ t => Term.noIApp1 t
  | .iLam _ t0 t1 => Term.noIApp1 t0 ∧ Term.noIApp1 t1
  | .iApp0 e => Term.noIApp1 e
  | .iApp1 _ => False
  | .cell _ _ p q _ => Term.noIApp1 p ∧ Term.noIApp1 q
  | .refl _ p => Term.noIApp1 p
  | .comp _ phi1 phi2 => Term.noIApp1 phi1 ∧ Term.noIApp1 phi2
  | .inv _ phi => Term.noIApp1 phi
  | .whiskerL _ f alpha => Term.noIApp1 f ∧ Term.noIApp1 alpha
  | .whiskerR _ alpha f => Term.noIApp1 alpha ∧ Term.noIApp1 f
  | .hcomp2 alpha psi => Term.noIApp1 alpha ∧ Term.noIApp1 psi
  | .assocCell _ phi1 phi2 phi3 =>
      Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 ∧ Term.noIApp1 phi3
  | .interchangeCell a1 a2 b1 b2 =>
      Term.noIApp1 a1 ∧ Term.noIApp1 a2 ∧ Term.noIApp1 b1 ∧ Term.noIApp1 b2
  | .pentagonCell _ phi1 phi2 phi3 phi4 =>
      Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 ∧ Term.noIApp1 phi3 ∧ Term.noIApp1 phi4
  | .diamond3 sL sR => Term.noIApp1 sL ∧ Term.noIApp1 sR
  | .zamolodchikovCell sL sR => Term.noIApp1 sL ∧ Term.noIApp1 sR
  | .graySwap psi1 psi2 => Term.noIApp1 psi1 ∧ Term.noIApp1 psi2
  | .transport phi u => Term.noIApp1 phi ∧ Term.noIApp1 u
  | .dirJ _ d phi => Term.noIApp1 d ∧ Term.noIApp1 phi

theorem Term.noIApp1.of_shift : ∀ (t : Term) (c : Nat),
    Term.noIApp1 (Term.shift c t) → Term.noIApp1 t
  | .var _, _, _ => trivial
  | .const _, _, _ => trivial
  | .lam _ _ _ t, c, h => by
      simpa [Term.shift, Term.noIApp1] using Term.noIApp1.of_shift t (c + 1) (by
        simpa [Term.shift, Term.noIApp1] using h)
  | .app _ _ f a, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift f c h.1, Term.noIApp1.of_shift a c h.2⟩
  | .pair a b, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift a c h.1, Term.noIApp1.of_shift b c h.2⟩
  | .letPair u v, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift u c h.1, Term.noIApp1.of_shift v (c + 2) h.2⟩
  | .tick _ t, c, h => by
      simpa [Term.shift, Term.noIApp1] using Term.noIApp1.of_shift t c (by
        simpa [Term.shift, Term.noIApp1] using h)
  | .iLam _ t0 t1, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift t0 c h.1, Term.noIApp1.of_shift t1 c h.2⟩
  | .iApp0 e, c, h => by
      simpa [Term.shift, Term.noIApp1] using Term.noIApp1.of_shift e c (by
        simpa [Term.shift, Term.noIApp1] using h)
  | .iApp1 _, _, h => by
      simp [Term.shift, Term.noIApp1] at h
  | .cell _ _ p q _, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift p c h.1, Term.noIApp1.of_shift q c h.2⟩
  | .refl _ p, c, h => by
      simpa [Term.shift, Term.noIApp1] using Term.noIApp1.of_shift p c (by
        simpa [Term.shift, Term.noIApp1] using h)
  | .comp _ phi1 phi2, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift phi1 c h.1, Term.noIApp1.of_shift phi2 c h.2⟩
  | .inv _ phi, c, h => by
      simpa [Term.shift, Term.noIApp1] using Term.noIApp1.of_shift phi c (by
        simpa [Term.shift, Term.noIApp1] using h)
  | .whiskerL _ f alpha, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift f c h.1, Term.noIApp1.of_shift alpha c h.2⟩
  | .whiskerR _ alpha f, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift alpha c h.1, Term.noIApp1.of_shift f c h.2⟩
  | .hcomp2 alpha psi, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift alpha c h.1, Term.noIApp1.of_shift psi c h.2⟩
  | .assocCell _ phi1 phi2 phi3, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift phi1 c h.1,
        Term.noIApp1.of_shift phi2 c h.2.1, Term.noIApp1.of_shift phi3 c h.2.2⟩
  | .interchangeCell a1 a2 b1 b2, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift a1 c h.1, Term.noIApp1.of_shift a2 c h.2.1,
        Term.noIApp1.of_shift b1 c h.2.2.1, Term.noIApp1.of_shift b2 c h.2.2.2⟩
  | .pentagonCell _ phi1 phi2 phi3 phi4, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift phi1 c h.1, Term.noIApp1.of_shift phi2 c h.2.1,
        Term.noIApp1.of_shift phi3 c h.2.2.1, Term.noIApp1.of_shift phi4 c h.2.2.2⟩
  | .diamond3 sL sR, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift sL c h.1, Term.noIApp1.of_shift sR c h.2⟩
  | .zamolodchikovCell sL sR, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift sL c h.1, Term.noIApp1.of_shift sR c h.2⟩
  | .graySwap psi1 psi2, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift psi1 c h.1, Term.noIApp1.of_shift psi2 c h.2⟩
  | .transport phi u, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift phi c h.1, Term.noIApp1.of_shift u c h.2⟩
  | .dirJ _ d phi, c, h => by
      simp only [Term.shift, Term.noIApp1] at h
      exact ⟨Term.noIApp1.of_shift d c h.1, Term.noIApp1.of_shift phi c h.2⟩

/--
`PotentialFree k t`: index `k` is not in a potential-spending or
degree-pinned position.

Sound approximation (enough for the T1 CbV path, whose body is a pair of
variables):
* any `iApp1` is rejected — its scrutinee can spend binder potential, so an
  `iApp1` that contains `k` is not potential-free;
* a term with no `iApp1` is potential-free when `k` is also absent from
  application arguments, `letPair` scrutinees, and `iLam` endpoints
  (those positions pin a bidegree that prepaid substitution would move).
-/
def Term.PotentialFree (k : Nat) : Term → Prop
  | .var _ => True
  | .const _ => True
  | .lam _ _ _ t => Term.PotentialFree (k + 1) t
  | .app _ _ f a =>
      Term.PotentialFree k f ∧ Term.PotentialFree k a ∧ Term.mentions k a = false
  | .pair a b => Term.PotentialFree k a ∧ Term.PotentialFree k b
  | .letPair u v =>
      Term.mentions k u = false ∧ Term.mentions (k + 2) v = false ∧
        Term.PotentialFree k u ∧ Term.PotentialFree (k + 2) v
  | .tick _ t => Term.PotentialFree k t
  | .iLam _ t0 t1 =>
      Term.mentions k t0 = false ∧ Term.mentions k t1 = false ∧
        Term.PotentialFree k t0 ∧ Term.PotentialFree k t1
  | .iApp0 e => Term.PotentialFree k e
  | .iApp1 _ => False
  | .cell _ _ p q _ =>
      Term.mentions k p = false ∧ Term.mentions k q = false ∧
        Term.PotentialFree k p ∧ Term.PotentialFree k q
  | .refl _ p =>
      Term.mentions k p = false ∧ Term.PotentialFree k p
  | .comp _ phi1 phi2 => Term.PotentialFree k phi1 ∧ Term.PotentialFree k phi2
  | .inv _ phi => Term.PotentialFree k phi
  | .whiskerL _ f alpha => Term.PotentialFree k f ∧ Term.PotentialFree k alpha
  | .whiskerR _ alpha f => Term.PotentialFree k alpha ∧ Term.PotentialFree k f
  | .hcomp2 alpha psi => Term.PotentialFree k alpha ∧ Term.PotentialFree k psi
  | .assocCell _ phi1 phi2 phi3 =>
      Term.PotentialFree k phi1 ∧ Term.PotentialFree k phi2 ∧ Term.PotentialFree k phi3
  | .interchangeCell a1 a2 b1 b2 =>
      Term.PotentialFree k a1 ∧ Term.PotentialFree k a2 ∧
        Term.PotentialFree k b1 ∧ Term.PotentialFree k b2
  | .pentagonCell _ phi1 phi2 phi3 phi4 =>
      Term.PotentialFree k phi1 ∧ Term.PotentialFree k phi2 ∧
        Term.PotentialFree k phi3 ∧ Term.PotentialFree k phi4
  | .diamond3 sL sR => Term.PotentialFree k sL ∧ Term.PotentialFree k sR
  | .zamolodchikovCell sL sR => Term.PotentialFree k sL ∧ Term.PotentialFree k sR
  | .graySwap psi1 psi2 => Term.PotentialFree k psi1 ∧ Term.PotentialFree k psi2
  | .transport phi u => Term.PotentialFree k phi ∧ Term.PotentialFree k u
  | .dirJ _ d phi => Term.PotentialFree k d ∧ Term.PotentialFree k phi

theorem Term.PotentialFree.noIApp1 {k : Nat} (t : Term)
    (h : Term.PotentialFree k t) : Term.noIApp1 t := by
  cases t with
  | var _ => trivial
  | const _ => trivial
  | lam _ _ _ t => exact Term.PotentialFree.noIApp1 t h
  | app _ _ f a =>
      exact ⟨Term.PotentialFree.noIApp1 f h.1, Term.PotentialFree.noIApp1 a h.2.1⟩
  | pair a b =>
      exact ⟨Term.PotentialFree.noIApp1 a h.1, Term.PotentialFree.noIApp1 b h.2⟩
  | letPair u v =>
      exact ⟨Term.PotentialFree.noIApp1 u h.2.2.1, Term.PotentialFree.noIApp1 v h.2.2.2⟩
  | tick _ t => exact Term.PotentialFree.noIApp1 t h
  | iLam _ t0 t1 =>
      exact ⟨Term.PotentialFree.noIApp1 t0 h.2.2.1, Term.PotentialFree.noIApp1 t1 h.2.2.2⟩
  | iApp0 e => exact Term.PotentialFree.noIApp1 e h
  | iApp1 _ => exact h.elim
  | cell _ _ p q _ =>
      exact ⟨Term.PotentialFree.noIApp1 p h.2.2.1, Term.PotentialFree.noIApp1 q h.2.2.2⟩
  | refl _ p => exact Term.PotentialFree.noIApp1 p h.2
  | comp _ phi1 phi2 =>
      exact ⟨Term.PotentialFree.noIApp1 phi1 h.1, Term.PotentialFree.noIApp1 phi2 h.2⟩
  | inv _ phi => exact Term.PotentialFree.noIApp1 phi h
  | whiskerL _ f alpha =>
      exact ⟨Term.PotentialFree.noIApp1 f h.1, Term.PotentialFree.noIApp1 alpha h.2⟩
  | whiskerR _ alpha f =>
      exact ⟨Term.PotentialFree.noIApp1 alpha h.1, Term.PotentialFree.noIApp1 f h.2⟩
  | hcomp2 alpha psi =>
      exact ⟨Term.PotentialFree.noIApp1 alpha h.1, Term.PotentialFree.noIApp1 psi h.2⟩
  | assocCell _ phi1 phi2 phi3 =>
      exact ⟨Term.PotentialFree.noIApp1 phi1 h.1, Term.PotentialFree.noIApp1 phi2 h.2.1,
        Term.PotentialFree.noIApp1 phi3 h.2.2⟩
  | interchangeCell a1 a2 b1 b2 =>
      exact ⟨Term.PotentialFree.noIApp1 a1 h.1, Term.PotentialFree.noIApp1 a2 h.2.1,
        Term.PotentialFree.noIApp1 b1 h.2.2.1, Term.PotentialFree.noIApp1 b2 h.2.2.2⟩
  | pentagonCell _ phi1 phi2 phi3 phi4 =>
      exact ⟨Term.PotentialFree.noIApp1 phi1 h.1, Term.PotentialFree.noIApp1 phi2 h.2.1,
        Term.PotentialFree.noIApp1 phi3 h.2.2.1, Term.PotentialFree.noIApp1 phi4 h.2.2.2⟩
  | diamond3 sL sR =>
      exact ⟨Term.PotentialFree.noIApp1 sL h.1, Term.PotentialFree.noIApp1 sR h.2⟩
  | zamolodchikovCell sL sR =>
      exact ⟨Term.PotentialFree.noIApp1 sL h.1, Term.PotentialFree.noIApp1 sR h.2⟩
  | graySwap psi1 psi2 =>
      exact ⟨Term.PotentialFree.noIApp1 psi1 h.1, Term.PotentialFree.noIApp1 psi2 h.2⟩
  | transport phi u =>
      exact ⟨Term.PotentialFree.noIApp1 phi h.1, Term.PotentialFree.noIApp1 u h.2⟩
  | dirJ _ d phi =>
      exact ⟨Term.PotentialFree.noIApp1 d h.1, Term.PotentialFree.noIApp1 phi h.2⟩
termination_by sizeOf t
decreasing_by all_goals decreasing_tactic

theorem Term.shift_ne_var_cutoff (k : Nat) (t : Term) :
    Term.shift k t ≠ .var k := by
  cases t with
  | var i =>
      simp only [Term.shift]
      split <;> (intro h; injection h; omega)
  | _ => simp [Term.shift]

theorem Term.shift_zero_ne_var0 (t : Term) : Term.shift 0 t ≠ .var 0 :=
  Term.shift_ne_var_cutoff 0 t

mutual
theorem Ty.subst_shift_cancel (A : Ty) (k : Nat) (s : Term) :
    Ty.subst k s (Ty.shift k A) = A := by
  cases A with
  | univ ℓ => rfl
  | base ℓ => rfl
  | pi r d₁ A B =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_cancel A k s,
        Ty.subst_shift_cancel B (k + 1) (Term.shift 0 s)]
  | tensor A B =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_cancel A k s,
        Ty.subst_shift_cancel B k s]
  | iPath Δ A t0 t1 =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_cancel A k s,
        Term.subst_shift_cancel t0 k s, Term.subst_shift_cancel t1 k s]
  | hom kA A p q =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_cancel A k s,
        Term.subst_shift_cancel p k s, Term.subst_shift_cancel q k s]

theorem Term.subst_shift_cancel (t : Term) (k : Nat) (s : Term) :
    Term.subst k s (Term.shift k t) = t := by
  cases t with
  | var i =>
      simp only [Term.shift]
      by_cases hle : k ≤ i
      · simp only [hle, ↓reduceIte, Term.subst]
        have hne : i + 1 ≠ k := by omega
        have hlt : k < i + 1 := by omega
        simp only [hne, ↓reduceIte, hlt, Nat.add_sub_cancel]
      · simp only [hle, ↓reduceIte, Term.subst]
        have hne : i ≠ k := by omega
        have hnlt : ¬ k < i := by omega
        simp only [hne, ↓reduceIte, hnlt]
  | const dc => rfl
  | lam r bd1 A t =>
      simp only [Term.shift, Term.subst, Ty.subst_shift_cancel A k s,
        Term.subst_shift_cancel t (k + 1) (Term.shift 0 s)]
  | app r da f a =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel f k s,
        Term.subst_shift_cancel a k s]
  | pair a b =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel a k s,
        Term.subst_shift_cancel b k s]
  | letPair u body =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel u k s,
        Term.subst_shift_cancel body (k + 2) (Term.shift 0 (Term.shift 0 s))]
  | tick Δ t =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel t k s]
  | iLam Δ t0 t1 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel t0 k s,
        Term.subst_shift_cancel t1 k s]
  | iApp0 e =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel e k s]
  | iApp1 e =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel e k s]
  | cell kA A p q dneg =>
      simp only [Term.shift, Term.subst, Ty.subst_shift_cancel A k s,
        Term.subst_shift_cancel p k s, Term.subst_shift_cancel q k s]
  | refl kA p =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel p k s]
  | comp kA phi1 phi2 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel phi1 k s,
        Term.subst_shift_cancel phi2 k s]
  | inv kA phi =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel phi k s]
  | whiskerL kA f alpha =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel f k s,
        Term.subst_shift_cancel alpha k s]
  | whiskerR kA alpha f =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel alpha k s,
        Term.subst_shift_cancel f k s]
  | hcomp2 alpha psi =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel alpha k s,
        Term.subst_shift_cancel psi k s]
  | assocCell kA phi1 phi2 phi3 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel phi1 k s,
        Term.subst_shift_cancel phi2 k s, Term.subst_shift_cancel phi3 k s]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel a1 k s,
        Term.subst_shift_cancel a2 k s, Term.subst_shift_cancel b1 k s,
        Term.subst_shift_cancel b2 k s]
  | pentagonCell kA phi1 phi2 phi3 phi4 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel phi1 k s,
        Term.subst_shift_cancel phi2 k s, Term.subst_shift_cancel phi3 k s,
        Term.subst_shift_cancel phi4 k s]
  | diamond3 sL sR =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel sL k s,
        Term.subst_shift_cancel sR k s]
  | zamolodchikovCell sL sR =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel sL k s,
        Term.subst_shift_cancel sR k s]
  | graySwap psi1 psi2 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel psi1 k s,
        Term.subst_shift_cancel psi2 k s]
  | transport phi u =>
      simp only [Term.shift, Term.subst, Term.subst_shift_cancel phi k s,
        Term.subst_shift_cancel u k s]
  | dirJ P d phi =>
      simp only [Term.shift, Term.subst,
        Ty.subst_shift_cancel P (k + 2) (Term.shift 0 (Term.shift 0 s)),
        Term.subst_shift_cancel d k s, Term.subst_shift_cancel phi k s]
end

theorem Term.subst0_shift0 (a t : Term) : Term.subst0 a (Term.shift 0 t) = t := by
  simpa [Term.subst0] using Term.subst_shift_cancel t 0 a

/-! ## Shift / subst commutation -/

mutual
theorem Ty.shift_shift_comm (A : Ty) :
    ∀ c d, c ≤ d → Ty.shift (d + 1) (Ty.shift c A) = Ty.shift c (Ty.shift d A) := by
  intro c d h
  cases A with
  | univ ℓ => rfl
  | base ℓ => rfl
  | pi r d₁ A B =>
      simp only [Ty.shift, Ty.shift_shift_comm A c d h,
        Ty.shift_shift_comm B (c + 1) (d + 1) (Nat.succ_le_succ h)]
  | tensor A B =>
      simp only [Ty.shift, Ty.shift_shift_comm A c d h, Ty.shift_shift_comm B c d h]
  | iPath Δ A t0 t1 =>
      simp only [Ty.shift, Ty.shift_shift_comm A c d h, Term.shift_shift_comm t0 c d h,
        Term.shift_shift_comm t1 c d h]
  | hom k A p q =>
      simp only [Ty.shift, Ty.shift_shift_comm A c d h, Term.shift_shift_comm p c d h,
        Term.shift_shift_comm q c d h]

theorem Term.shift_shift_comm (t : Term) :
    ∀ c d, c ≤ d → Term.shift (d + 1) (Term.shift c t) = Term.shift c (Term.shift d t) := by
  intro c d h
  cases t with
  | var i =>
      by_cases h1 : c ≤ i <;> by_cases h2 : d ≤ i <;>
        simp [Term.shift, h1, h2] <;> omega
  | const dc => rfl
  | lam r bd1 A t =>
      simp only [Term.shift, Ty.shift_shift_comm A c d h,
        Term.shift_shift_comm t (c + 1) (d + 1) (Nat.succ_le_succ h)]
  | app r da f a =>
      simp only [Term.shift, Term.shift_shift_comm f c d h, Term.shift_shift_comm a c d h]
  | pair a b =>
      simp only [Term.shift, Term.shift_shift_comm a c d h, Term.shift_shift_comm b c d h]
  | letPair u b =>
      simp only [Term.shift, Term.shift_shift_comm u c d h,
        Term.shift_shift_comm b (c + 2) (d + 2) (Nat.add_le_add_right h 2)]
  | tick Δ t =>
      simp only [Term.shift, Term.shift_shift_comm t c d h]
  | iLam Δ t0 t1 =>
      simp only [Term.shift, Term.shift_shift_comm t0 c d h, Term.shift_shift_comm t1 c d h]
  | iApp0 e => simp only [Term.shift, Term.shift_shift_comm e c d h]
  | iApp1 e => simp only [Term.shift, Term.shift_shift_comm e c d h]
  | cell k A p q dneg =>
      simp only [Term.shift, Ty.shift_shift_comm A c d h, Term.shift_shift_comm p c d h,
        Term.shift_shift_comm q c d h]
  | refl k p => simp only [Term.shift, Term.shift_shift_comm p c d h]
  | comp k phi1 phi2 =>
      simp only [Term.shift, Term.shift_shift_comm phi1 c d h, Term.shift_shift_comm phi2 c d h]
  | inv k phi => simp only [Term.shift, Term.shift_shift_comm phi c d h]
  | whiskerL k f alpha =>
      simp only [Term.shift, Term.shift_shift_comm f c d h, Term.shift_shift_comm alpha c d h]
  | whiskerR k alpha f =>
      simp only [Term.shift, Term.shift_shift_comm alpha c d h, Term.shift_shift_comm f c d h]
  | hcomp2 alpha psi =>
      simp only [Term.shift, Term.shift_shift_comm alpha c d h, Term.shift_shift_comm psi c d h]
  | assocCell k phi1 phi2 phi3 =>
      simp only [Term.shift, Term.shift_shift_comm phi1 c d h, Term.shift_shift_comm phi2 c d h,
        Term.shift_shift_comm phi3 c d h]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.shift, Term.shift_shift_comm a1 c d h, Term.shift_shift_comm a2 c d h,
        Term.shift_shift_comm b1 c d h, Term.shift_shift_comm b2 c d h]
  | pentagonCell k phi1 phi2 phi3 phi4 =>
      simp only [Term.shift, Term.shift_shift_comm phi1 c d h, Term.shift_shift_comm phi2 c d h,
        Term.shift_shift_comm phi3 c d h, Term.shift_shift_comm phi4 c d h]
  | diamond3 sL sR =>
      simp only [Term.shift, Term.shift_shift_comm sL c d h, Term.shift_shift_comm sR c d h]
  | zamolodchikovCell sL sR =>
      simp only [Term.shift, Term.shift_shift_comm sL c d h, Term.shift_shift_comm sR c d h]
  | graySwap psi1 psi2 =>
      simp only [Term.shift, Term.shift_shift_comm psi1 c d h, Term.shift_shift_comm psi2 c d h]
  | transport phi u =>
      simp only [Term.shift, Term.shift_shift_comm phi c d h, Term.shift_shift_comm u c d h]
  | dirJ P dmot phi =>
      simp only [Term.shift, Term.shift_shift_comm dmot c d h,
        Term.shift_shift_comm phi c d h]
      rw [Ty.shift_shift_comm P (c + 2) (d + 2) (Nat.add_le_add_right h 2)]
end

theorem Term.shift_zero_shift (c : Nat) (s : Term) :
    Term.shift 0 (Term.shift c s) = Term.shift (c + 1) (Term.shift 0 s) :=
  (Term.shift_shift_comm s 0 c (Nat.zero_le c)).symm

mutual
theorem Ty.subst_shift_comm (A : Ty) (s : Term) :
    ∀ c k, c ≤ k →
      Ty.subst (k + 1) (Term.shift c s) (Ty.shift c A) = Ty.shift c (Ty.subst k s A) := by
  intro c k h
  cases A with
  | univ ℓ => rfl
  | base ℓ => rfl
  | pi r d₁ A B =>
      have hB := Ty.subst_shift_comm B (Term.shift 0 s) (c + 1) (k + 1) (Nat.succ_le_succ h)
      rw [← Term.shift_zero_shift c s] at hB
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_comm A s c k h]
      exact congrArg _ hB
  | tensor A B =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_comm A s c k h,
        Ty.subst_shift_comm B s c k h]
  | iPath Δ A t0 t1 =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_comm A s c k h,
        Term.subst_shift_comm t0 s c k h, Term.subst_shift_comm t1 s c k h]
  | hom kA A p q =>
      simp only [Ty.shift, Ty.subst, Ty.subst_shift_comm A s c k h,
        Term.subst_shift_comm p s c k h, Term.subst_shift_comm q s c k h]

theorem Term.subst_shift_comm (t : Term) (s : Term) :
    ∀ c k, c ≤ k →
      Term.subst (k + 1) (Term.shift c s) (Term.shift c t) =
        Term.shift c (Term.subst k s t) := by
  intro c k h
  cases t with
  | var i =>
      by_cases h1 : i = k
      · subst h1
        simp [Term.shift, Term.subst, h]
      · by_cases h2 : k < i
        · have h3 : c ≤ i := by omega
          have h4 : i - 1 + 1 = i := by omega
          simp [Term.shift, Term.subst, h1, h2, h3, h4, show c ≤ i - 1 by omega]
        · have h5 : i < k := by omega
          by_cases h3 : c ≤ i
          · simp [Term.shift, Term.subst, h1, h2, h3]
          · have h6 : i ≠ k + 1 := by omega
            have h7 : ¬ k + 1 < i := by omega
            simp [Term.shift, Term.subst, h1, h2, h3, h6, h7]
  | const dc => rfl
  | lam r bd1 A t =>
      have ht := Term.subst_shift_comm t (Term.shift 0 s) (c + 1) (k + 1) (Nat.succ_le_succ h)
      simp only [Term.shift, Term.subst, Ty.subst_shift_comm A s c k h,
        Term.shift_zero_shift c s]
      exact congrArg _ ht
  | app r da f a =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm f s c k h,
        Term.subst_shift_comm a s c k h]
  | pair a b =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm a s c k h,
        Term.subst_shift_comm b s c k h]
  | letPair u b =>
      have hb := Term.subst_shift_comm b (Term.shift 0 (Term.shift 0 s)) (c + 2) (k + 2)
        (Nat.add_le_add_right h 2)
      have e : Term.shift 0 (Term.shift 0 (Term.shift c s)) =
          Term.shift (c + 2) (Term.shift 0 (Term.shift 0 s)) := by
        rw [Term.shift_zero_shift c s, Term.shift_zero_shift (c + 1) (Term.shift 0 s)]
      simp only [Term.shift, Term.subst, Term.subst_shift_comm u s c k h, e]
      exact congrArg _ hb
  | tick Δ t =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm t s c k h]
  | iLam Δ t0 t1 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm t0 s c k h,
        Term.subst_shift_comm t1 s c k h]
  | iApp0 e => simp only [Term.shift, Term.subst, Term.subst_shift_comm e s c k h]
  | iApp1 e => simp only [Term.shift, Term.subst, Term.subst_shift_comm e s c k h]
  | cell kA A p q dneg =>
      simp only [Term.shift, Term.subst, Ty.subst_shift_comm A s c k h,
        Term.subst_shift_comm p s c k h, Term.subst_shift_comm q s c k h]
  | refl kA p =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm p s c k h]
  | comp kA phi1 phi2 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm phi1 s c k h,
        Term.subst_shift_comm phi2 s c k h]
  | inv kA phi =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm phi s c k h]
  | whiskerL kA f alpha =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm f s c k h,
        Term.subst_shift_comm alpha s c k h]
  | whiskerR kA alpha f =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm alpha s c k h,
        Term.subst_shift_comm f s c k h]
  | hcomp2 alpha psi =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm alpha s c k h,
        Term.subst_shift_comm psi s c k h]
  | assocCell kA phi1 phi2 phi3 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm phi1 s c k h,
        Term.subst_shift_comm phi2 s c k h, Term.subst_shift_comm phi3 s c k h]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm a1 s c k h,
        Term.subst_shift_comm a2 s c k h, Term.subst_shift_comm b1 s c k h,
        Term.subst_shift_comm b2 s c k h]
  | pentagonCell kA phi1 phi2 phi3 phi4 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm phi1 s c k h,
        Term.subst_shift_comm phi2 s c k h, Term.subst_shift_comm phi3 s c k h,
        Term.subst_shift_comm phi4 s c k h]
  | diamond3 sL sR =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm sL s c k h,
        Term.subst_shift_comm sR s c k h]
  | zamolodchikovCell sL sR =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm sL s c k h,
        Term.subst_shift_comm sR s c k h]
  | graySwap psi1 psi2 =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm psi1 s c k h,
        Term.subst_shift_comm psi2 s c k h]
  | transport phi u =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm phi s c k h,
        Term.subst_shift_comm u s c k h]
  | dirJ P d phi =>
      simp only [Term.shift, Term.subst, Term.subst_shift_comm d s c k h,
        Term.subst_shift_comm phi s c k h]
      have hs :
          Term.shift 0 (Term.shift 0 (Term.shift c s)) =
            Term.shift (c + 2) (Term.shift 0 (Term.shift 0 s)) := by
        rw [Term.shift_zero_shift c s, Term.shift_zero_shift (c + 1) (Term.shift 0 s)]
      rw [hs, Ty.subst_shift_comm P (Term.shift 0 (Term.shift 0 s))
        (c + 2) (k + 2) (Nat.add_le_add_right h 2)]
end

/-- Iterate `Term.shift 0`. -/
def Term.shiftN : Nat → Term → Term
  | 0, t => t
  | n + 1, t => Term.shift 0 (Term.shiftN n t)

@[simp] theorem Term.shiftN_zero (t : Term) : Term.shiftN 0 t = t := rfl
@[simp] theorem Term.shiftN_succ (n : Nat) (t : Term) :
    Term.shiftN (n + 1) t = Term.shift 0 (Term.shiftN n t) := rfl

theorem Term.shiftN_subst_comm (j k : Nat) (s t : Term) :
    Term.subst (k + j) (Term.shiftN j s) (Term.shiftN j t) =
      Term.shiftN j (Term.subst k s t) := by
  induction j generalizing k s t with
  | zero => rfl
  | succ j ih =>
      have hcomm := Term.subst_shift_comm (Term.shiftN j t) (Term.shiftN j s) 0 (k + j)
        (Nat.zero_le _)
      have hidx : k + (j + 1) = (k + j) + 1 := by omega
      simp only [Term.shiftN_succ, hidx, hcomm, ih]

/--
Substitution composition at an arbitrary cutoff `j`.
`subst (k+j) (shiftN j s) (subst j (shiftN j a) t)`
  `= subst j (shiftN j (subst k s a)) (subst (k+j+1) (shiftN (j+1) s) t)`.
The `j = 0` case is `Term.subst_subst0`.
-/
theorem Term.subst_shiftN_succ (j : Nat) (s a : Term) :
    Term.subst j (Term.shiftN j a) (Term.shiftN (j + 1) s) = Term.shiftN j s := by
  induction j generalizing s a with
  | zero =>
      exact Term.subst_shift_cancel s 0 a
  | succ j ih =>
      calc
        Term.subst (j + 1) (Term.shiftN (j + 1) a) (Term.shiftN ((j + 1) + 1) s)
            = Term.subst (j + 1) (Term.shift 0 (Term.shiftN j a))
                (Term.shift 0 (Term.shiftN (j + 1) s)) := by
              simp only [Term.shiftN_succ]
        _ = Term.shift 0 (Term.subst j (Term.shiftN j a) (Term.shiftN (j + 1) s)) :=
              Term.subst_shift_comm (Term.shiftN (j + 1) s) (Term.shiftN j a) 0 j (Nat.zero_le _)
        _ = Term.shift 0 (Term.shiftN j s) := by rw [ih]
        _ = Term.shiftN (j + 1) s := by simp only [Term.shiftN_succ]

theorem Term.subst_compose_var (k j i : Nat) (s a : Term) :
    Term.subst (k + j) (Term.shiftN j s) (Term.subst j (Term.shiftN j a) (.var i)) =
      Term.subst j (Term.shiftN j (Term.subst k s a))
        (Term.subst (k + j + 1) (Term.shiftN (j + 1) s) (.var i)) := by
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ k + i + 1 := by omega
    have hng : ¬ k + i + 1 < i := by omega
    simp only [Term.subst, hne, hng, ↓reduceIte]
    exact Term.shiftN_subst_comm i k s a
  · by_cases hlt : j < i
    · have hi : i = (i - 1) + 1 := by omega
      have hsub : Term.subst j (Term.shiftN j a) (.var i) = .var (i - 1) := by
        have hne : i ≠ j := by omega
        simp only [Term.subst, if_neg hne, if_pos hlt]
      rw [hsub]
      by_cases heq : i - 1 = k + j
      · have hi' : i = k + j + 1 := by omega
        rw [hi']
        have hEq : (k + j + 1) - 1 = k + j := by omega
        have hNot : ¬ k + j < (k + j + 1) - 1 := by omega
        simp only [Term.subst, ite_eq_left hEq, ite_eq_right hNot, Term.shiftN_succ,
          ↓reduceIte]
        exact (Term.subst_shiftN_succ j s (Term.subst k s a)).symm
      · by_cases hgt : k + j < i - 1
        · have hL : Term.subst (k + j) (Term.shiftN j s) (.var (i - 1)) = .var (i - 1 - 1) := by
            simp only [Term.subst, if_neg heq, if_pos hgt]
          have hgt' : k + j + 1 < i := by omega
          have hne' : i ≠ k + j + 1 := by omega
          have hR : Term.subst (k + j + 1) (Term.shiftN (j + 1) s) (.var i) = .var (i - 1) := by
            simp only [Term.subst, if_neg hne', if_pos hgt']
          have hltj : j < i - 1 := by omega
          have hnej : i - 1 ≠ j := by omega
          rw [hL, hR]
          simp only [Term.subst, if_neg hnej, if_pos hltj]
        · have hL : Term.subst (k + j) (Term.shiftN j s) (.var (i - 1)) = .var (i - 1) := by
            simp only [Term.subst, if_neg heq, if_neg hgt]
          have hne' : i ≠ k + j + 1 := by omega
          have hng' : ¬ k + j + 1 < i := by omega
          have hR : Term.subst (k + j + 1) (Term.shiftN (j + 1) s) (.var i) = .var i := by
            simp only [Term.subst, if_neg hne', if_neg hng']
          have hnej : i ≠ j := by omega
          rw [hL, hR]
          simp only [Term.subst, if_neg hnej, if_pos hlt]
    · have hne : i ≠ j := hij
      have hng : ¬ j < i := hlt
      have hL0 : Term.subst j (Term.shiftN j a) (.var i) = .var i := by
        simp only [Term.subst, if_neg hne, if_neg hng]
      have hne2 : i ≠ k + j + 1 := by omega
      have hng2 : ¬ k + j + 1 < i := by omega
      have hR0 : Term.subst (k + j + 1) (Term.shiftN (j + 1) s) (.var i) = .var i := by
        simp only [Term.subst, if_neg hne2, if_neg hng2]
      have hne3 : i ≠ k + j := by omega
      have hng3 : ¬ k + j < i := by omega
      rw [hL0, hR0]
      simp only [Term.subst, if_neg hne, if_neg hng, if_neg hne3, if_neg hng3]

mutual
theorem Ty.subst_compose (A : Ty) (k j : Nat) (s a : Term) :
    Ty.subst (k + j) (Term.shiftN j s) (Ty.subst j (Term.shiftN j a) A) =
      Ty.subst j (Term.shiftN j (Term.subst k s a))
        (Ty.subst (k + j + 1) (Term.shiftN (j + 1) s) A) := by
  cases A with
  | univ _ => rfl
  | base _ => rfl
  | pi r d₁ A B =>
      simp only [Ty.subst, Term.shiftN_succ]
      congr 1
      · simpa [Nat.add_assoc] using Ty.subst_compose A k j s a
      · simpa [Nat.add_assoc] using Ty.subst_compose B k (j + 1) s a
  | tensor A B =>
      simp only [Ty.subst, Ty.subst_compose A k j s a, Ty.subst_compose B k j s a]
  | iPath Δ A t0 t1 =>
      simp only [Ty.subst, Ty.subst_compose A k j s a, Term.subst_compose t0 k j s a,
        Term.subst_compose t1 k j s a]
  | hom kA A p q =>
      simp only [Ty.subst, Ty.subst_compose A k j s a, Term.subst_compose p k j s a,
        Term.subst_compose q k j s a]

theorem Term.subst_compose (t : Term) (k j : Nat) (s a : Term) :
    Term.subst (k + j) (Term.shiftN j s) (Term.subst j (Term.shiftN j a) t) =
      Term.subst j (Term.shiftN j (Term.subst k s a))
        (Term.subst (k + j + 1) (Term.shiftN (j + 1) s) t) := by
  cases t with
  | var i => exact Term.subst_compose_var k j i s a
  | const _ => rfl
  | lam r bd1 A body =>
      simp only [Term.subst, Ty.subst, Term.shiftN_succ]
      congr 1
      · simpa [Nat.add_assoc] using Ty.subst_compose A k j s a
      · simpa [Nat.add_assoc] using Term.subst_compose body k (j + 1) s a
  | app r da f b =>
      simp only [Term.subst, Term.subst_compose f k j s a, Term.subst_compose b k j s a]
  | pair b c =>
      simp only [Term.subst, Term.subst_compose b k j s a, Term.subst_compose c k j s a]
  | letPair u v =>
      simp only [Term.subst, Term.shiftN_succ]
      congr 1
      · simpa [Nat.add_assoc] using Term.subst_compose u k j s a
      · simpa [Nat.add_assoc] using Term.subst_compose v k (j + 2) s a
  | tick Δ u =>
      simp only [Term.subst, Term.subst_compose u k j s a]
  | iLam Δ t0 t1 =>
      simp only [Term.subst, Term.subst_compose t0 k j s a, Term.subst_compose t1 k j s a]
  | iApp0 e => simp only [Term.subst, Term.subst_compose e k j s a]
  | iApp1 e => simp only [Term.subst, Term.subst_compose e k j s a]
  | cell kA A p q dneg =>
      simp only [Term.subst, Ty.subst_compose A k j s a, Term.subst_compose p k j s a,
        Term.subst_compose q k j s a]
  | refl kA p => simp only [Term.subst, Term.subst_compose p k j s a]
  | comp kA phi1 phi2 =>
      simp only [Term.subst, Term.subst_compose phi1 k j s a, Term.subst_compose phi2 k j s a]
  | inv kA phi => simp only [Term.subst, Term.subst_compose phi k j s a]
  | whiskerL kA f alpha =>
      simp only [Term.subst, Term.subst_compose f k j s a, Term.subst_compose alpha k j s a]
  | whiskerR kA alpha f =>
      simp only [Term.subst, Term.subst_compose alpha k j s a, Term.subst_compose f k j s a]
  | hcomp2 alpha psi =>
      simp only [Term.subst, Term.subst_compose alpha k j s a, Term.subst_compose psi k j s a]
  | assocCell kA phi1 phi2 phi3 =>
      simp only [Term.subst, Term.subst_compose phi1 k j s a, Term.subst_compose phi2 k j s a,
        Term.subst_compose phi3 k j s a]
  | interchangeCell a1 a2 b1 b2 =>
      simp only [Term.subst, Term.subst_compose a1 k j s a, Term.subst_compose a2 k j s a,
        Term.subst_compose b1 k j s a, Term.subst_compose b2 k j s a]
  | pentagonCell kA phi1 phi2 phi3 phi4 =>
      simp only [Term.subst, Term.subst_compose phi1 k j s a, Term.subst_compose phi2 k j s a,
        Term.subst_compose phi3 k j s a, Term.subst_compose phi4 k j s a]
  | diamond3 sL sR =>
      simp only [Term.subst, Term.subst_compose sL k j s a, Term.subst_compose sR k j s a]
  | zamolodchikovCell sL sR =>
      simp only [Term.subst, Term.subst_compose sL k j s a, Term.subst_compose sR k j s a]
  | graySwap psi1 psi2 =>
      simp only [Term.subst, Term.subst_compose psi1 k j s a, Term.subst_compose psi2 k j s a]
  | transport phi u =>
      simp only [Term.subst, Term.subst_compose phi k j s a, Term.subst_compose u k j s a]
  | dirJ P d phi =>
      simp only [Term.subst, Term.subst_compose d k j s a,
        Term.subst_compose phi k j s a]
      simpa [Term.shiftN_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Ty.subst_compose P k (j + 2) s a
end

theorem Ty.subst_subst0 (A : Ty) (k : Nat) (s a : Term) :
    Ty.subst k s (Ty.subst 0 a A) =
      Ty.subst 0 (Term.subst k s a) (Ty.subst (k + 1) (Term.shift 0 s) A) := by
  simpa [Term.shiftN] using Ty.subst_compose A k 0 s a

theorem Term.subst_subst0 (t : Term) (k : Nat) (s a : Term) :
    Term.subst k s (Term.subst 0 a t) =
      Term.subst 0 (Term.subst k s a) (Term.subst (k + 1) (Term.shift 0 s) t) := by
  simpa [Term.shiftN] using Term.subst_compose t k 0 s a

mutual
theorem Ty.shift_subst_comm_high (A : Ty) (s : Term) :
    ∀ k c, k ≤ c →
      Ty.shift c (Ty.subst k s A) =
        Ty.subst k (Term.shift c s) (Ty.shift (c + 1) A) := by
  intro k c h
  cases A with
  | univ _ => rfl
  | base _ => rfl
  | pi r d₁ A B =>
      have hB := Ty.shift_subst_comm_high B (Term.shift 0 s) (k + 1) (c + 1)
        (Nat.succ_le_succ h)
      simp only [Ty.shift, Ty.subst, Ty.shift_subst_comm_high A s k c h]
      rw [Term.shift_zero_shift c s]
      exact congrArg _ hB
  | tensor A B =>
      simp only [Ty.shift, Ty.subst, Ty.shift_subst_comm_high A s k c h,
        Ty.shift_subst_comm_high B s k c h]
  | iPath Δ A t0 t1 =>
      simp only [Ty.shift, Ty.subst, Ty.shift_subst_comm_high A s k c h,
        Term.shift_subst_comm_high t0 s k c h, Term.shift_subst_comm_high t1 s k c h]
  | hom n A p q =>
      simp only [Ty.shift, Ty.subst, Ty.shift_subst_comm_high A s k c h,
        Term.shift_subst_comm_high p s k c h, Term.shift_subst_comm_high q s k c h]

theorem Term.shift_subst_comm_high (t : Term) (s : Term) :
    ∀ k c, k ≤ c →
      Term.shift c (Term.subst k s t) =
        Term.subst k (Term.shift c s) (Term.shift (c + 1) t) := by
  intro k c h
  cases t with
  | var i =>
      by_cases hik : i = k
      · subst hik
        simp [Term.shift, Term.subst, h, show ¬c + 1 ≤ i by omega]
      · by_cases hki : k < i
        · by_cases hci : c < i
          · simp [Term.shift, Term.subst, hik, hki,
              show c ≤ i - 1 by omega, show c + 1 ≤ i by omega,
              show i + 1 ≠ k by omega, show k < i + 1 by omega,
              show i - 1 + 1 = i by omega]
          · simp [Term.shift, Term.subst, hik, hki, hci,
              show ¬c ≤ i - 1 by omega, show ¬c + 1 ≤ i by omega]
        · have hik' : i < k := by omega
          simp [Term.shift, Term.subst, hik, hki, show i < c by omega,
            show ¬c + 1 ≤ i by omega]
  | const _ => rfl
  | lam r d₁ A body =>
      have hb := Term.shift_subst_comm_high body (Term.shift 0 s) (k + 1) (c + 1)
        (Nat.succ_le_succ h)
      simp only [Term.shift, Term.subst, Ty.shift_subst_comm_high A s k c h]
      rw [Term.shift_zero_shift c s]
      exact congrArg _ hb
  | app r da f a =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high f s k c h,
        Term.shift_subst_comm_high a s k c h]
  | pair a b =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h]
  | letPair u body =>
      have hb := Term.shift_subst_comm_high body (Term.shift 0 (Term.shift 0 s))
        (k + 2) (c + 2) (Nat.add_le_add_right h 2)
      have hs : Term.shift 0 (Term.shift 0 (Term.shift c s)) =
          Term.shift (c + 2) (Term.shift 0 (Term.shift 0 s)) := by
        rw [Term.shift_zero_shift c s, Term.shift_zero_shift (c + 1) (Term.shift 0 s)]
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high u s k c h]
      rw [hs]
      exact congrArg _ hb
  | tick Δ u =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high u s k c h]
  | iLam Δ t0 t1 =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high t0 s k c h,
        Term.shift_subst_comm_high t1 s k c h]
  | iApp0 e =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high e s k c h]
  | iApp1 e =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high e s k c h]
  | cell n A p q dneg =>
      simp only [Term.shift, Term.subst, Ty.shift_subst_comm_high A s k c h,
        Term.shift_subst_comm_high p s k c h, Term.shift_subst_comm_high q s k c h]
  | refl n p =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high p s k c h]
  | comp n p q =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high p s k c h,
        Term.shift_subst_comm_high q s k c h]
  | inv n p =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high p s k c h]
  | whiskerL n f a =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high f s k c h,
        Term.shift_subst_comm_high a s k c h]
  | whiskerR n a f =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high f s k c h]
  | hcomp2 a b =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h]
  | assocCell n a b d =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h, Term.shift_subst_comm_high d s k c h]
  | interchangeCell a b d e =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h, Term.shift_subst_comm_high d s k c h,
        Term.shift_subst_comm_high e s k c h]
  | pentagonCell n a b d e =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h, Term.shift_subst_comm_high d s k c h,
        Term.shift_subst_comm_high e s k c h]
  | diamond3 a b =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h]
  | zamolodchikovCell a b =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h]
  | graySwap a b =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high a s k c h,
        Term.shift_subst_comm_high b s k c h]
  | transport p u =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high p s k c h,
        Term.shift_subst_comm_high u s k c h]
  | dirJ P d p =>
      simp only [Term.shift, Term.subst, Term.shift_subst_comm_high d s k c h,
        Term.shift_subst_comm_high p s k c h]
      have hs :
          Term.shift 0 (Term.shift 0 (Term.shift c s)) =
            Term.shift (c + 2) (Term.shift 0 (Term.shift 0 s)) := by
        rw [Term.shift_zero_shift c s, Term.shift_zero_shift (c + 1) (Term.shift 0 s)]
      rw [hs, Ty.shift_subst_comm_high P (Term.shift 0 (Term.shift 0 s))
        (k + 2) (c + 2) (Nat.add_le_add_right h 2)]
end

@[simp] theorem Term.shift_subst0 (c : Nat) (a t : Term) :
    Term.shift c (Term.subst0 a t) =
      Term.subst0 (Term.shift c a) (Term.shift (c + 1) t) := by
  simpa [Term.subst0] using
    Term.shift_subst_comm_high t a 0 c (Nat.zero_le c)

@[simp] theorem Term.shift_letSubst (c : Nat) (a b v : Term) :
    Term.shift c (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)) =
      Term.subst 0 (Term.shift c a)
        (Term.subst 0 (Term.shift 0 (Term.shift c b)) (Term.shift (c + 2) v)) := by
  rw [Term.shift_subst_comm_high _ _ 0 c (Nat.zero_le _)]
  rw [Term.shift_subst_comm_high _ _ 0 (c + 1) (Nat.zero_le _)]
  rw [← Term.shift_zero_shift]

/-! ## Tick spine (deterministic nested-tick peeling) -/

/-- Strip a (possibly empty) stack of `tick` wrappers. -/
def Term.peelTicks : Term → Nat × Term
  | .tick Δ t =>
      let (m, u) := Term.peelTicks t
      (m + Δ, u)
  | t => (0, t)

theorem Term.peelTicks_lam (r : Nat) (bd1 : Bidegree) (A : Ty) (t : Term) :
    Term.peelTicks (.lam r bd1 A t) = (0, .lam r bd1 A t) := rfl

theorem Term.peelTicks_cell (k : Nat) (A : Ty) (p q : Term) (dneg : Nat) :
    Term.peelTicks (.cell k A p q dneg) = (0, .cell k A p q dneg) := rfl

theorem Term.peelTicks_refl (k : Nat) (p : Term) :
    Term.peelTicks (.refl k p) = (0, .refl k p) := rfl

theorem Term.peelTicks_comp (k : Nat) (phi1 phi2 : Term) :
    Term.peelTicks (.comp k phi1 phi2) = (0, .comp k phi1 phi2) := rfl

theorem Term.peelTicks_tick (Δ : Nat) (t : Term) :
    Term.peelTicks (.tick Δ t) =
      (let p := Term.peelTicks t; (p.1 + Δ, p.2)) := rfl

@[simp] theorem Term.peelTicks_shift (t : Term) (c : Nat) :
    Term.peelTicks (Term.shift c t) =
      ((Term.peelTicks t).1, Term.shift c (Term.peelTicks t).2) := by
  cases t with
  | tick Δ u =>
      simp only [Term.shift, Term.peelTicks_tick]
      generalize hp : Term.peelTicks u = p
      cases p with
      | mk m core =>
          have ih := Term.peelTicks_shift u c
          simp only [hp] at ih ⊢
          rw [ih]
  | var i =>
      by_cases h : c ≤ i <;> simp [Term.shift, Term.peelTicks, h]
  | const _ => rfl
  | lam _ _ _ _ => rfl
  | app _ _ _ _ => rfl
  | pair _ _ => rfl
  | letPair _ _ => rfl
  | iLam _ _ _ => rfl
  | iApp0 _ => rfl
  | iApp1 _ => rfl
  | cell _ _ _ _ _ => rfl
  | refl _ _ => rfl
  | comp _ _ _ => rfl
  | inv _ _ => rfl
  | whiskerL _ _ _ => rfl
  | whiskerR _ _ _ => rfl
  | hcomp2 _ _ => rfl
  | assocCell _ _ _ _ => rfl
  | interchangeCell _ _ _ _ => rfl
  | pentagonCell _ _ _ _ _ => rfl
  | diamond3 _ _ => rfl
  | zamolodchikovCell _ _ => rfl
  | graySwap _ _ => rfl
  | transport _ _ => rfl
  | dirJ _ _ _ => rfl

/-! ## Operational semantics (deterministic via app annotations) -/

inductive Step : Term → Bidegree → Term → Bidegree → Prop where
  /--
  Bare β: `app r da (lam …) a`. Budget/tick amount read from syntactic `(r, da)`.
  Ambient degree uses function degree `d₂` from the Step index (must match typing).
  -/
  | beta (r : Nat) (da bd1 : Bidegree) (A : Ty) (t a : Term) (d₂ : Bidegree)
      (hΔ : deltaBeta r da ≤ (d₂ + rhat r * da + Bidegree.onePos).pos) :
      Step (.app r da (.lam r bd1 A t) a)
           (d₂ + rhat r * da + Bidegree.onePos)
           (.tick (tickAmount r da) (Term.subst0 a t))
           (Bidegree.shift (deltaBeta r da) (d₂ + rhat r * da + Bidegree.onePos))

  /--
  Tick-spine β: `app r da f a` where `peelTicks f = (m, lam …)`.
  Function-side kinetic mass `m` is absorbed into the result tick.
  Ambient = `⟨d₂.pos, d₂.neg + m⟩ + r̂·da + ⟨1,0⟩`.
  -/
  | beta_tick (r m : Nat) (da bd1 : Bidegree) (A : Ty) (f t a : Term) (d₂ : Bidegree)
      (hf : Term.peelTicks f = (m, .lam r bd1 A t))
      (hm : 1 ≤ m)
      (hΔ : deltaBeta r da ≤
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * da + Bidegree.onePos).pos) :
      Step (.app r da f a)
           ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * da + Bidegree.onePos)
           (.tick (m + tickAmount r da) (Term.subst0 a t))
           (Bidegree.shift (deltaBeta r da)
             ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * da + Bidegree.onePos))

  | congAppL (r : Nat) (da : Bidegree) (f f' a : Term) (d₂ : Bidegree) (Δf : Nat)
      (hf : Step f d₂ f' (Bidegree.shift Δf d₂))
      (hΔ : Δf ≤ d₂.pos) :
      Step (.app r da f a)
           (d₂ + rhat r * da + Bidegree.onePos)
           (.app r da f' a)
           (Bidegree.shift Δf (d₂ + rhat r * da + Bidegree.onePos))

  /--
  Cong-App-R, **erased arguments only** (`r = 0`): update the syntactic `da`
  annotation in lockstep with the argument.  For `r ≥ 1` arguments are *not*
  reduced before `β` (call-by-name): a migrated annotation `da = 𝒮_Δ(d₁) ≠ d₁`
  would make the body's leaf/annotation ledger stale, and `subst_typing`
  (exact `da = d₁`) would no longer apply.
  -/
  | congAppR (r : Nat) (da : Bidegree) (f a a' : Term) (d₂ : Bidegree) (Δa : Nat)
      (ha : Step a da a' (Bidegree.shift Δa da))
      (hΔ : rhat r * Δa ≤ (d₂ + rhat r * da + Bidegree.onePos).pos)
      (hr : r = 0) :
      Step (.app r da f a)
           (d₂ + rhat r * da + Bidegree.onePos)
           (.app r (Bidegree.shift Δa da) f a')
           (Bidegree.shift (rhat r * Δa) (d₂ + rhat r * da + Bidegree.onePos))

  | congPairL (t₁ t₁' t₂ : Term) (d₁ d₂ : Bidegree) (Δ₁ : Nat)
      (h1 : Step t₁ d₁ t₁' (Bidegree.shift Δ₁ d₁))
      (hΔ : Δ₁ ≤ (d₁ + d₂).pos) :
      Step (.pair t₁ t₂) (d₁ + d₂) (.pair t₁' t₂) (Bidegree.shift Δ₁ (d₁ + d₂))

  | congPairR (t₁ t₂ t₂' : Term) (d₁ d₂ : Bidegree) (Δ₂ : Nat)
      (h2 : Step t₂ d₂ t₂' (Bidegree.shift Δ₂ d₂))
      (hΔ : Δ₂ ≤ (d₁ + d₂).pos) :
      Step (.pair t₁ t₂) (d₁ + d₂) (.pair t₁ t₂') (Bidegree.shift Δ₂ (d₁ + d₂))

  /-- Unified tick congruence (sole tick rule; no congMigTick). -/
  | congTick (m Δs : Nat) (t t' : Term) (d : Bidegree)
      (hs : Step t d t' (Bidegree.shift Δs d))
      (hΔ : Δs ≤ d.pos) :
      Step (.tick m t) (d + ⟨0, m⟩)
           (.tick m t')
           (Bidegree.shift Δs (d + ⟨0, m⟩))

  | congLam (r : Nat) (bd1 : Bidegree) (A : Ty) (t t' : Term) (d : Bidegree) (Δ : Nat)
      (ht : Step t d t' (Bidegree.shift Δ d))
      (hΔ : Δ ≤ d.pos) :
      Step (.lam r bd1 A t) d (.lam r bd1 A t') (Bidegree.shift Δ d)

  /-- `let (x ⊗ y) = (a ⊗ b) in v  ▹  tick 1 (v[a,b])`. -/
  | letBeta (a b v : Term) (d₁ d₂ dv : Bidegree)
      (hΔ : 1 ≤ (d₁ + d₂ + dv + Bidegree.onePos).pos) :
      Step (.letPair (.pair a b) v)
           (d₁ + d₂ + dv + Bidegree.onePos)
           (.tick 1 (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)))
           (Bidegree.shift 1 (d₁ + d₂ + dv + Bidegree.onePos))

  /--
  Tick-spine let-β: `peelTicks u = (m, a ⊗ b)` with `1 ≤ m`.
  The scrutinee's kinetic mass `m` is absorbed into the result tick.
  -/
  | letBeta_tick (m : Nat) (u a b v : Term) (d₁ d₂ dv : Bidegree)
      (hu : Term.peelTicks u = (m, .pair a b))
      (hm : 1 ≤ m)
      (hΔ : 1 ≤ ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos).pos) :
      Step (.letPair u v)
           ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos)
           (.tick (m + 1) (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)))
           (Bidegree.shift 1
             ((⟨(d₁ + d₂).pos, (d₁ + d₂).neg + m⟩ : Bidegree) + dv + Bidegree.onePos))

  | congLetPairU (u u' v : Term) (du dv : Bidegree) (Δu : Nat)
      (hu : Step u du u' (Bidegree.shift Δu du))
      (hΔ : Δu ≤ (du + dv + Bidegree.onePos).pos) :
      Step (.letPair u v)
           (du + dv + Bidegree.onePos)
           (.letPair u' v)
           (Bidegree.shift Δu (du + dv + Bidegree.onePos))

  | iBeta0 (Δ : Nat) (t0 t1 : Term) (d : Bidegree)
      (_hpos : 1 ≤ (d + Bidegree.onePos).pos) :
      Step (.iApp0 (.iLam Δ t0 t1))
           (d + Bidegree.onePos)
           (.tick 1 t0)
           (Bidegree.shift 1 (d + Bidegree.onePos))

  | iBeta1 (Δ : Nat) (t0 t1 : Term) (d : Bidegree)
      (hΔ : Δ ≤ d.pos)
      (_hpos : 1 ≤ (Bidegree.shift Δ d + Bidegree.onePos).pos) :
      Step (.iApp1 (.iLam Δ t0 t1))
           (Bidegree.shift Δ d + Bidegree.onePos)
           (.tick 1 t1)
           (Bidegree.shift 1 (Bidegree.shift Δ d + Bidegree.onePos))

  /-- Nested-tick iBeta0: peelTicks e = (m, iLam …). -/
  | iBeta0_tick (Δ m : Nat) (e t0 t1 : Term) (d : Bidegree)
      (he : Term.peelTicks e = (m, .iLam Δ t0 t1))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.iApp0 e)
           ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos)
           (.tick (m + 1) t0)
           (Bidegree.shift 1 ((⟨d.pos, d.neg + m⟩ : Bidegree) + Bidegree.onePos))

  | iBeta1_tick (Δpath m : Nat) (e t0 t1 : Term) (d : Bidegree)
      (he : Term.peelTicks e = (m, .iLam Δpath t0 t1))
      (hm : 1 ≤ m)
      (hΔ : Δpath ≤ d.pos)
      (_hpos : 1 ≤
        (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos).pos) :
      Step (.iApp1 e)
           (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos)
           (.tick (m + 1) t1)
           (Bidegree.shift 1
             (Bidegree.shift Δpath ⟨d.pos, d.neg + m⟩ + Bidegree.onePos))

  | congIApp0 (e e' : Term) (d : Bidegree) (Δs : Nat)
      (hs : Step e d e' (Bidegree.shift Δs d))
      (hΔ : Δs ≤ (d + Bidegree.onePos).pos) :
      Step (.iApp0 e) (d + Bidegree.onePos) (.iApp0 e')
           (Bidegree.shift Δs (d + Bidegree.onePos))

  | congIApp1 (Δpath : Nat) (e e' : Term) (d : Bidegree) (Δs : Nat)
      (hs : Step e d e' (Bidegree.shift Δs d))
      (hΔ : Δpath + Δs ≤ d.pos) :
      Step (.iApp1 e) (Bidegree.shift Δpath d + Bidegree.onePos) (.iApp1 e')
           (Bidegree.shift Δs (Bidegree.shift Δpath d + Bidegree.onePos))

  /-- Left unit `comp k (refl k p) φ ▹₁ tick 1 φ` at `⟨0,0⟩ + bd₂ + ⟨1,0⟩`. -/
  | comp_refl_l (k : Nat) (p phi : Term) (bd₂ : Bidegree)
      (_hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos) :
      Step (.comp k (.refl k p) phi)
           ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos)
           (.tick 1 phi)
           (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bd₂ + Bidegree.onePos))

  /-- Tick-spine left unit: `peelTicks φ₁ = (m, refl k p)` with `1 ≤ m`. -/
  | comp_refl_l_tick (k m : Nat) (phi1 phi p : Term) (bd₂ : Bidegree)
      (hphi : Term.peelTicks phi1 = (m, .refl k p))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos).pos) :
      Step (.comp k phi1 phi)
           ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos)
           (.tick (m + 1) phi)
           (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bd₂ + Bidegree.onePos))

  /-- Right unit `comp k φ (refl k q) ▹₁ tick 1 φ` at `bd₁ + ⟨0,0⟩ + ⟨1,0⟩`. -/
  | comp_refl_r (k : Nat) (phi q : Term) (bd₁ : Bidegree)
      (_hpos : 1 ≤ (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.comp k phi (.refl k q))
           (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
           (.tick 1 phi)
           (Bidegree.shift 1 (bd₁ + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos))

  /-- Tick-spine right unit: `peelTicks φ₂ = (m, refl k q)` with `1 ≤ m`. -/
  | comp_refl_r_tick (k m : Nat) (phi phi2 q : Term) (bd₁ : Bidegree)
      (hphi : Term.peelTicks phi2 = (m, .refl k q))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.comp k phi phi2)
           (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
           (.tick (m + 1) phi)
           (Bidegree.shift 1 (bd₁ + (⟨0, m⟩ : Bidegree) + Bidegree.onePos))

  /-- Congruence in the left argument of `comp`. -/
  | congCompL (k : Nat) (phi1 phi1' phi2 : Term) (bd₁ bd₂ : Bidegree) (Δ₁ : Nat)
      (h1 : Step phi1 bd₁ phi1' (Bidegree.shift Δ₁ bd₁))
      (hΔ : Δ₁ ≤ (bd₁ + bd₂ + Bidegree.onePos).pos) :
      Step (.comp k phi1 phi2)
           (bd₁ + bd₂ + Bidegree.onePos)
           (.comp k phi1' phi2)
           (Bidegree.shift Δ₁ (bd₁ + bd₂ + Bidegree.onePos))

  /-- Congruence in the right argument of `comp`. -/
  | congCompR (k : Nat) (phi1 phi2 phi2' : Term) (bd₁ bd₂ : Bidegree) (Δ₂ : Nat)
      (h2 : Step phi2 bd₂ phi2' (Bidegree.shift Δ₂ bd₂))
      (hΔ : Δ₂ ≤ (bd₁ + bd₂ + Bidegree.onePos).pos) :
      Step (.comp k phi1 phi2)
           (bd₁ + bd₂ + Bidegree.onePos)
           (.comp k phi1 phi2')
           (Bidegree.shift Δ₂ (bd₁ + bd₂ + Bidegree.onePos))

  /-- `comp k φ (inv k φ) ▹_{2d⁺+1} tick (2(d⁺+d⁻)+1) (refl k p)`, `k ≥ 4`. -/
  | inv_cancel_r (k : Nat) (phi p : Term) (d : Bidegree) (hk : 4 ≤ k) :
      Step (.comp k phi (.inv k phi))
           (d + d + Bidegree.onePos)
           (.tick (2 * (d.pos + d.neg) + 1) (.refl k p))
           (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos))

  /-- `comp k (inv k φ) φ ▹_{2d⁺+1} tick (2(d⁺+d⁻)+1) (refl k q)`. -/
  | inv_cancel_l (k : Nat) (phi q : Term) (d : Bidegree) (hk : 4 ≤ k) :
      Step (.comp k (.inv k phi) phi)
           (d + d + Bidegree.onePos)
           (.tick (2 * (d.pos + d.neg) + 1) (.refl k q))
           (Bidegree.shift (2 * d.pos + 1) (d + d + Bidegree.onePos))

  /-- Congruence under `inv`. -/
  | congInv (k : Nat) (phi phi' : Term) (d : Bidegree) (Δ : Nat)
      (hs : Step phi d phi' (Bidegree.shift Δ d))
      (hΔ : Δ ≤ d.pos) :
      Step (.inv k phi) d (.inv k phi') (Bidegree.shift Δ d)

  /-- Left whisker unit: `whiskerL k (refl k p) α ▹₁ tick 1 α`. -/
  | whiskerL_refl (k : Nat) (p alpha : Term) (bdA : Bidegree)
      (_hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos).pos) :
      Step (.whiskerL k (.refl k p) alpha)
           ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos)
           (.tick 1 alpha)
           (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdA + Bidegree.onePos))

  /-- Tick-spine left whisker unit, `1 ≤ m`. -/
  | whiskerL_refl_tick (k m : Nat) (f alpha p : Term) (bdA : Bidegree)
      (hf : Term.peelTicks f = (m, .refl k p))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos).pos) :
      Step (.whiskerL k f alpha)
           ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos)
           (.tick (m + 1) alpha)
           (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdA + Bidegree.onePos))

  /-- Right whisker unit: `whiskerR k α (refl k q) ▹₁ tick 1 α`. -/
  | whiskerR_refl (k : Nat) (alpha q : Term) (bdA : Bidegree)
      (_hpos : 1 ≤ (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.whiskerR k alpha (.refl k q))
           (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
           (.tick 1 alpha)
           (Bidegree.shift 1 (bdA + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos))

  /-- Tick-spine right whisker unit, `1 ≤ m`. -/
  | whiskerR_refl_tick (k m : Nat) (alpha f q : Term) (bdA : Bidegree)
      (hf : Term.peelTicks f = (m, .refl k q))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.whiskerR k alpha f)
           (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
           (.tick (m + 1) alpha)
           (Bidegree.shift 1 (bdA + (⟨0, m⟩ : Bidegree) + Bidegree.onePos))

  /-- Congruence in the first argument of `whiskerL`. -/
  | congWhiskerL1 (k : Nat) (f f' alpha : Term) (bdF bdA : Bidegree) (Δ₁ : Nat)
      (h1 : Step f bdF f' (Bidegree.shift Δ₁ bdF))
      (hΔ : Δ₁ ≤ (bdF + bdA + Bidegree.onePos).pos) :
      Step (.whiskerL k f alpha)
           (bdF + bdA + Bidegree.onePos)
           (.whiskerL k f' alpha)
           (Bidegree.shift Δ₁ (bdF + bdA + Bidegree.onePos))

  /-- Congruence in the second argument of `whiskerL`. -/
  | congWhiskerL2 (k : Nat) (f alpha alpha' : Term) (bdF bdA : Bidegree) (Δ₂ : Nat)
      (h2 : Step alpha bdA alpha' (Bidegree.shift Δ₂ bdA))
      (hΔ : Δ₂ ≤ (bdF + bdA + Bidegree.onePos).pos) :
      Step (.whiskerL k f alpha)
           (bdF + bdA + Bidegree.onePos)
           (.whiskerL k f alpha')
           (Bidegree.shift Δ₂ (bdF + bdA + Bidegree.onePos))

  /-- Congruence in the first argument of `whiskerR` (the higher cell). -/
  | congWhiskerR1 (k : Nat) (alpha alpha' f : Term) (bdA bdF : Bidegree) (Δ₁ : Nat)
      (h1 : Step alpha bdA alpha' (Bidegree.shift Δ₁ bdA))
      (hΔ : Δ₁ ≤ (bdA + bdF + Bidegree.onePos).pos) :
      Step (.whiskerR k alpha f)
           (bdA + bdF + Bidegree.onePos)
           (.whiskerR k alpha' f)
           (Bidegree.shift Δ₁ (bdA + bdF + Bidegree.onePos))

  /-- Congruence in the second argument of `whiskerR`. -/
  | congWhiskerR2 (k : Nat) (alpha f f' : Term) (bdA bdF : Bidegree) (Δ₂ : Nat)
      (h2 : Step f bdF f' (Bidegree.shift Δ₂ bdF))
      (hΔ : Δ₂ ≤ (bdA + bdF + Bidegree.onePos).pos) :
      Step (.whiskerR k alpha f)
           (bdA + bdF + Bidegree.onePos)
           (.whiskerR k alpha f')
           (Bidegree.shift Δ₂ (bdA + bdF + Bidegree.onePos))

  /-- `transport (refl 1 p) u ▹₁ tick 1 u`. -/
  | transport_refl (p u : Term) (bdu : Bidegree)
      (_hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos).pos) :
      Step (.transport (.refl 1 p) u)
           ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)
           (.tick 1 u)
           (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos))

  /-- Tick-spine transport-refl, `1 ≤ m`. -/
  | transport_refl_tick (m : Nat) (phi u p : Term) (bdu : Bidegree)
      (hphi : Term.peelTicks phi = (m, .refl 1 p))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos).pos) :
      Step (.transport phi u)
           ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)
           (.tick (m + 1) u)
           (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos))

  /-- `dirJ P d (refl k p) ▹₁ tick 1 d`. -/
  | dirJ_refl (k : Nat) (P : Ty) (d p : Term) (bdd : Bidegree)
      (_hpos : 1 ≤ (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.dirJ P d (.refl k p))
           (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
           (.tick 1 d)
           (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos))

  /-- Tick-spine dirJ-refl, `1 ≤ m`. -/
  | dirJ_refl_tick (k m : Nat) (P : Ty) (d phi p : Term) (bdd : Bidegree)
      (hphi : Term.peelTicks phi = (m, .refl k p))
      (hm : 1 ≤ m)
      (_hpos : 1 ≤ (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos) :
      Step (.dirJ P d phi)
           (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
           (.tick (m + 1) d)
           (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos))

  /-- Cong-Cell in the `Hom¹` argument of `transport`. -/
  | congTransport (phi phi' u : Term) (bdφ bdu : Bidegree) (Δ : Nat)
      (hs : Step phi bdφ phi' (Bidegree.shift Δ bdφ))
      (hΔ : Δ ≤ (bdφ + bdu + Bidegree.onePos).pos) :
      Step (.transport phi u)
           (bdφ + bdu + Bidegree.onePos)
           (.transport phi' u)
           (Bidegree.shift Δ (bdφ + bdu + Bidegree.onePos))

  /-- Cong-Cell in the cell argument of `dirJ`. -/
  | congDirJ (P : Ty) (d phi phi' : Term) (bdd bdφ : Bidegree) (Δ : Nat)
      (hs : Step phi bdφ phi' (Bidegree.shift Δ bdφ))
      (hΔ : Δ ≤ (bdd + bdφ + Bidegree.onePos).pos) :
      Step (.dirJ P d phi)
           (bdd + bdφ + Bidegree.onePos)
           (.dirJ P d phi')
           (Bidegree.shift Δ (bdd + bdφ + Bidegree.onePos))

/-! ## Multi-step reduction -/

inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | head {t t' u : Term} {d d' : Bidegree} :
      Step t d t' d' → Steps t' u → Steps t u

theorem Steps.trans {t u v : Term} (h₁ : Steps t u) (h₂ : Steps u v) : Steps t v := by
  induction h₁ with
  | refl => exact h₂
  | head hs _ ih => exact Steps.head hs (ih h₂)

theorem Steps.of_step {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : Steps t t' :=
  Steps.head h (Steps.refl t')

theorem Steps.single {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : Steps t t' :=
  Steps.of_step h

/-! ## RedWitness (cubical / iLam gate; no Hom GPS endpoints) -/

inductive RedWitness : Term → Bidegree → Term → Bidegree → Nat → Prop where
  | refl (t : Term) (d : Bidegree) :
      RedWitness t d t d 0
  | of_step {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
      (h : Step t0 d0 t1 d1) (heq : d1 = Bidegree.shift Δ d0) :
      RedWitness t0 d0 t1 (Bidegree.shift Δ d0) Δ
  | trans {t0 t1 t2 : Term} {d0 : Bidegree} {Δ1 Δ2 : Nat}
      (h1 : RedWitness t0 d0 t1 (Bidegree.shift Δ1 d0) Δ1)
      (h2 : RedWitness t1 (Bidegree.shift Δ1 d0) t2
        (Bidegree.shift Δ2 (Bidegree.shift Δ1 d0)) Δ2)
      (hbound : Δ1 + Δ2 ≤ d0.pos) :
      RedWitness t0 d0 t2 (Bidegree.shift (Δ1 + Δ2) d0) (Δ1 + Δ2)
  | tensor {p1 q1 p2 q2 : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
      (h1 : RedWitness p1 d1 q1 (Bidegree.shift Δ1 d1) Δ1)
      (h2 : RedWitness p2 d2 q2 (Bidegree.shift Δ2 d2) Δ2)
      (h1b : Δ1 ≤ d1.pos) (h2b : Δ2 ≤ d2.pos) :
      RedWitness (.pair p1 p2) (d1 + d2) (.pair q1 q2)
        (Bidegree.shift (Δ1 + Δ2) (d1 + d2)) (Δ1 + Δ2)

theorem RedWitness.of_step_shift {t0 t1 : Term} {d0 : Bidegree} {Δ : Nat}
    (h : Step t0 d0 t1 (Bidegree.shift Δ d0)) :
    RedWitness t0 d0 t1 (Bidegree.shift Δ d0) Δ :=
  .of_step h rfl

theorem RedWitness.subst0_refl (t : Term) (d : Bidegree) (a : Term) :
    RedWitness (Term.subst0 a t) d (Term.subst0 a t) d 0 :=
  RedWitness.refl _ _

/-- Substituting into a tick-spine around a `λ` stays a tick-spine around the substituted `λ`. -/
theorem Term.peelTicks_subst_lam (f : Term) (k : Nat) (s : Term) {m r : Nat}
    {bd1 : Bidegree} {A : Ty} {t : Term}
    (hf : Term.peelTicks f = (m, .lam r bd1 A t)) :
    Term.peelTicks (Term.subst k s f) =
      (m, .lam r bd1 (Ty.subst k s A) (Term.subst (k + 1) (Term.shift 0 s) t)) := by
  cases f with
  | tick Δ u =>
      rw [Term.peelTicks_tick] at hf
      generalize hp : Term.peelTicks u = p at hf
      cases p with
      | mk m' core =>
          simp only [hp] at hf
          obtain ⟨hm, hcore⟩ := Prod.mk.inj hf
          have hu : Term.peelTicks u = (m', .lam r bd1 A t) := by rw [hp, hcore]
          have ih := Term.peelTicks_subst_lam u k s hu
          simp only [Term.subst, Term.peelTicks_tick, ih, hm]
  | lam r' bd1' A' t' =>
      simp only [Term.peelTicks, Prod.mk.injEq] at hf
      obtain ⟨hm, hlam⟩ := hf
      cases hlam
      subst hm
      simp [Term.subst, Term.peelTicks]
  | var _ => simp [Term.peelTicks] at hf
  | const _ => simp [Term.peelTicks] at hf
  | app _ _ _ _ => simp [Term.peelTicks] at hf
  | pair _ _ => simp [Term.peelTicks] at hf
  | letPair _ _ => simp [Term.peelTicks] at hf
  | iLam _ _ _ => simp [Term.peelTicks] at hf
  | iApp0 _ => simp [Term.peelTicks] at hf
  | iApp1 _ => simp [Term.peelTicks] at hf
  | cell _ _ _ _ _ => simp [Term.peelTicks] at hf
  | refl _ _ => simp [Term.peelTicks] at hf
  | comp _ _ _ => simp [Term.peelTicks] at hf
  | inv _ _ => simp [Term.peelTicks] at hf
  | whiskerL _ _ _ => simp [Term.peelTicks] at hf
  | whiskerR _ _ _ => simp [Term.peelTicks] at hf
  | hcomp2 _ _ => simp [Term.peelTicks] at hf
  | assocCell _ _ _ _ => simp [Term.peelTicks] at hf
  | interchangeCell _ _ _ _ => simp [Term.peelTicks] at hf
  | pentagonCell _ _ _ _ _ => simp [Term.peelTicks] at hf
  | diamond3 _ _ => simp [Term.peelTicks] at hf
  | zamolodchikovCell _ _ => simp [Term.peelTicks] at hf
  | graySwap _ _ => simp [Term.peelTicks] at hf
  | transport _ _ => simp [Term.peelTicks] at hf
  | dirJ _ _ _ => simp [Term.peelTicks] at hf

/-- Substituting into a tick-spine around an `iLam` stays a tick-spine around the substituted `iLam`. -/
theorem Term.peelTicks_subst_iLam (e : Term) (k : Nat) (s : Term) {m Δ : Nat}
    {t0 t1 : Term} (he : Term.peelTicks e = (m, .iLam Δ t0 t1)) :
    Term.peelTicks (Term.subst k s e) =
      (m, .iLam Δ (Term.subst k s t0) (Term.subst k s t1)) := by
  cases e with
  | tick δ u =>
      rw [Term.peelTicks_tick] at he
      generalize hp : Term.peelTicks u = p at he
      cases p with
      | mk m' core =>
          simp only [hp] at he
          obtain ⟨hm, hcore⟩ := Prod.mk.inj he
          have hu : Term.peelTicks u = (m', .iLam Δ t0 t1) := by rw [hp, hcore]
          have ih := Term.peelTicks_subst_iLam u k s hu
          simp only [Term.subst, Term.peelTicks_tick, ih, hm]
  | iLam Δ' t0' t1' =>
      simp only [Term.peelTicks, Prod.mk.injEq] at he
      obtain ⟨hm, hlam⟩ := he
      cases hlam
      subst hm
      simp [Term.subst, Term.peelTicks]
  | var _ => simp [Term.peelTicks] at he
  | const _ => simp [Term.peelTicks] at he
  | lam _ _ _ _ => simp [Term.peelTicks] at he
  | app _ _ _ _ => simp [Term.peelTicks] at he
  | pair _ _ => simp [Term.peelTicks] at he
  | letPair _ _ => simp [Term.peelTicks] at he
  | iApp0 _ => simp [Term.peelTicks] at he
  | iApp1 _ => simp [Term.peelTicks] at he
  | cell _ _ _ _ _ => simp [Term.peelTicks] at he
  | refl _ _ => simp [Term.peelTicks] at he
  | comp _ _ _ => simp [Term.peelTicks] at he
  | inv _ _ => simp [Term.peelTicks] at he
  | whiskerL _ _ _ => simp [Term.peelTicks] at he
  | whiskerR _ _ _ => simp [Term.peelTicks] at he
  | hcomp2 _ _ => simp [Term.peelTicks] at he
  | assocCell _ _ _ _ => simp [Term.peelTicks] at he
  | interchangeCell _ _ _ _ => simp [Term.peelTicks] at he
  | pentagonCell _ _ _ _ _ => simp [Term.peelTicks] at he
  | diamond3 _ _ => simp [Term.peelTicks] at he
  | zamolodchikovCell _ _ => simp [Term.peelTicks] at he
  | graySwap _ _ => simp [Term.peelTicks] at he
  | transport _ _ => simp [Term.peelTicks] at he
  | dirJ _ _ _ => simp [Term.peelTicks] at he

/-- Substituting into a tick-spine around a `pair` stays a tick-spine around the substituted `pair`. -/
theorem Term.peelTicks_subst_pair (u : Term) (k : Nat) (s : Term) {m : Nat}
    {a b : Term} (hu : Term.peelTicks u = (m, .pair a b)) :
    Term.peelTicks (Term.subst k s u) =
      (m, .pair (Term.subst k s a) (Term.subst k s b)) := by
  cases u with
  | tick δ t =>
      rw [Term.peelTicks_tick] at hu
      generalize hp : Term.peelTicks t = p at hu
      cases p with
      | mk m' core =>
          simp only at hu
          obtain ⟨hm, hcore⟩ := Prod.mk.inj hu
          have ht : Term.peelTicks t = (m', .pair a b) := by rw [hp, hcore]
          have ih := Term.peelTicks_subst_pair t k s ht
          simp only [Term.subst, Term.peelTicks_tick, ih, hm]
  | pair a' b' =>
      simp only [Term.peelTicks, Prod.mk.injEq] at hu
      obtain ⟨hm, hpair⟩ := hu
      cases hpair
      subst hm
      simp [Term.subst, Term.peelTicks]
  | var _ => simp [Term.peelTicks] at hu
  | const _ => simp [Term.peelTicks] at hu
  | lam _ _ _ _ => simp [Term.peelTicks] at hu
  | app _ _ _ _ => simp [Term.peelTicks] at hu
  | letPair _ _ => simp [Term.peelTicks] at hu
  | iLam _ _ _ => simp [Term.peelTicks] at hu
  | iApp0 _ => simp [Term.peelTicks] at hu
  | iApp1 _ => simp [Term.peelTicks] at hu
  | cell _ _ _ _ _ => simp [Term.peelTicks] at hu
  | refl _ _ => simp [Term.peelTicks] at hu
  | comp _ _ _ => simp [Term.peelTicks] at hu
  | inv _ _ => simp [Term.peelTicks] at hu
  | whiskerL _ _ _ => simp [Term.peelTicks] at hu
  | whiskerR _ _ _ => simp [Term.peelTicks] at hu
  | hcomp2 _ _ => simp [Term.peelTicks] at hu
  | assocCell _ _ _ _ => simp [Term.peelTicks] at hu
  | interchangeCell _ _ _ _ => simp [Term.peelTicks] at hu
  | pentagonCell _ _ _ _ _ => simp [Term.peelTicks] at hu
  | diamond3 _ _ => simp [Term.peelTicks] at hu
  | zamolodchikovCell _ _ => simp [Term.peelTicks] at hu
  | graySwap _ _ => simp [Term.peelTicks] at hu
  | transport _ _ => simp [Term.peelTicks] at hu
  | dirJ _ _ _ => simp [Term.peelTicks] at hu

/-- Substituting into a tick-spine around `refl` stays a tick-spine around the substituted `refl`. -/
theorem Term.peelTicks_subst_refl (e : Term) (k : Nat) (s : Term) {m n : Nat}
    {p : Term} (he : Term.peelTicks e = (m, .refl n p)) :
    Term.peelTicks (Term.subst k s e) =
      (m, .refl n (Term.subst k s p)) := by
  cases e with
  | tick δ u =>
      rw [Term.peelTicks_tick] at he
      generalize hp : Term.peelTicks u = p0 at he
      cases p0 with
      | mk m' core =>
          simp only at he
          obtain ⟨hm, hcore⟩ := Prod.mk.inj he
          have hu : Term.peelTicks u = (m', .refl n p) := by rw [hp, hcore]
          have ih := Term.peelTicks_subst_refl u k s hu
          simp only [Term.subst, Term.peelTicks_tick, ih, hm]
  | refl n' p' =>
      simp only [Term.peelTicks, Prod.mk.injEq] at he
      obtain ⟨hm, hrefl⟩ := he
      cases hrefl
      subst hm
      simp [Term.subst, Term.peelTicks]
  | var _ => simp [Term.peelTicks] at he
  | const _ => simp [Term.peelTicks] at he
  | lam _ _ _ _ => simp [Term.peelTicks] at he
  | app _ _ _ _ => simp [Term.peelTicks] at he
  | pair _ _ => simp [Term.peelTicks] at he
  | letPair _ _ => simp [Term.peelTicks] at he
  | iLam _ _ _ => simp [Term.peelTicks] at he
  | iApp0 _ => simp [Term.peelTicks] at he
  | iApp1 _ => simp [Term.peelTicks] at he
  | cell _ _ _ _ _ => simp [Term.peelTicks] at he
  | comp _ _ _ => simp [Term.peelTicks] at he
  | inv _ _ => simp [Term.peelTicks] at he
  | whiskerL _ _ _ => simp [Term.peelTicks] at he
  | whiskerR _ _ _ => simp [Term.peelTicks] at he
  | hcomp2 _ _ => simp [Term.peelTicks] at he
  | assocCell _ _ _ _ => simp [Term.peelTicks] at he
  | interchangeCell _ _ _ _ => simp [Term.peelTicks] at he
  | pentagonCell _ _ _ _ _ => simp [Term.peelTicks] at he
  | diamond3 _ _ => simp [Term.peelTicks] at he
  | zamolodchikovCell _ _ => simp [Term.peelTicks] at he
  | graySwap _ _ => simp [Term.peelTicks] at he
  | transport _ _ => simp [Term.peelTicks] at he
  | dirJ _ _ _ => simp [Term.peelTicks] at he

theorem Step.subst {t t' : Term} {d d' : Bidegree} (h : Step t d t' d') (k : Nat)
    (s : Term) : Step (Term.subst k s t) d (Term.subst k s t') d' := by
  induction h generalizing k s with
  | beta r da bd1 A body a d₂ hΔ =>
      simp only [Term.subst, Ty.subst]
      have hstep := Step.beta r da bd1 (Ty.subst k s A)
        (Term.subst (k + 1) (Term.shift 0 s) body) (Term.subst k s a) d₂ hΔ
      have heq := Term.subst_subst0 body k s a
      simpa [Term.subst0, Term.subst, heq] using hstep
  | beta_tick r m da bd1 A f body a d₂ hf hm hΔ =>
      have hf' := Term.peelTicks_subst_lam f k s hf
      simp only [Term.subst]
      have hstep := Step.beta_tick r m da bd1 (Ty.subst k s A) (Term.subst k s f)
        (Term.subst (k + 1) (Term.shift 0 s) body) (Term.subst k s a) d₂ hf' hm hΔ
      have heq := Term.subst_subst0 body k s a
      simpa [Term.subst0, Term.subst, heq] using hstep
  | congAppL r da f f' a d₂ Δf hf hΔ ih =>
      simpa [Term.subst] using
        Step.congAppL r da (Term.subst k s f) (Term.subst k s f') (Term.subst k s a)
          d₂ Δf (ih k s) hΔ
  | congAppR r da f a a' d₂ Δa ha hΔ hr ih =>
      simpa [Term.subst] using
        Step.congAppR r da (Term.subst k s f) (Term.subst k s a) (Term.subst k s a')
          d₂ Δa (ih k s) hΔ hr
  | congPairL t₁ t₁' t₂ d₁ d₂ Δ₁ h1 hΔ ih =>
      simpa [Term.subst] using
        Step.congPairL (Term.subst k s t₁) (Term.subst k s t₁') (Term.subst k s t₂)
          d₁ d₂ Δ₁ (ih k s) hΔ
  | congPairR t₁ t₂ t₂' d₁ d₂ Δ₂ h2 hΔ ih =>
      simpa [Term.subst] using
        Step.congPairR (Term.subst k s t₁) (Term.subst k s t₂) (Term.subst k s t₂')
          d₁ d₂ Δ₂ (ih k s) hΔ
  | congTick m Δs u u' d hs hΔ ih =>
      simpa [Term.subst] using
        Step.congTick m Δs (Term.subst k s u) (Term.subst k s u') d (ih k s) hΔ
  | congLam r bd1 A body body' d Δ ht hΔ ih =>
      simpa [Term.subst] using
        Step.congLam r bd1 (Ty.subst k s A)
          (Term.subst (k + 1) (Term.shift 0 s) body)
          (Term.subst (k + 1) (Term.shift 0 s) body')
          d Δ (ih (k + 1) (Term.shift 0 s)) hΔ
  | letBeta a b v d₁ d₂ dv hΔ =>
      simp only [Term.subst]
      have hstep := Step.letBeta (Term.subst k s a) (Term.subst k s b)
        (Term.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) v) d₁ d₂ dv hΔ
      have hcomm := Term.subst_shift_comm b s 0 k (Nat.zero_le _)
      have h2 := Term.subst_subst0 v (k + 1) (Term.shift 0 s) (Term.shift 0 b)
      have h1 := Term.subst_subst0 (Term.subst 0 (Term.shift 0 b) v) k s a
      have heq :
          Term.subst k s (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)) =
            Term.subst 0 (Term.subst k s a)
              (Term.subst 0 (Term.shift 0 (Term.subst k s b))
                (Term.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) v)) := by
        rw [h1, h2, hcomm]
      simpa [Term.subst, heq] using hstep
  | letBeta_tick m u a b v d₁ d₂ dv hu hm hΔ =>
      have hu' := Term.peelTicks_subst_pair u k s hu
      simp only [Term.subst]
      have hstep := Step.letBeta_tick m (Term.subst k s u) (Term.subst k s a)
        (Term.subst k s b)
        (Term.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) v) d₁ d₂ dv hu' hm hΔ
      have hcomm := Term.subst_shift_comm b s 0 k (Nat.zero_le _)
      have h2 := Term.subst_subst0 v (k + 1) (Term.shift 0 s) (Term.shift 0 b)
      have h1 := Term.subst_subst0 (Term.subst 0 (Term.shift 0 b) v) k s a
      have heq :
          Term.subst k s (Term.subst 0 a (Term.subst 0 (Term.shift 0 b) v)) =
            Term.subst 0 (Term.subst k s a)
              (Term.subst 0 (Term.shift 0 (Term.subst k s b))
                (Term.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) v)) := by
        rw [h1, h2, hcomm]
      simpa [Term.subst, heq] using hstep
  | congLetPairU u u' v du dv Δu hu hΔ ih =>
      simpa [Term.subst] using
        Step.congLetPairU (Term.subst k s u) (Term.subst k s u')
          (Term.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) v)
          du dv Δu (ih k s) hΔ
  | iBeta0 Δ t0 t1 d hpos =>
      simpa [Term.subst] using Step.iBeta0 Δ (Term.subst k s t0) (Term.subst k s t1) d hpos
  | iBeta1 Δ t0 t1 d hΔ hpos =>
      simpa [Term.subst] using
        Step.iBeta1 Δ (Term.subst k s t0) (Term.subst k s t1) d hΔ hpos
  | iBeta0_tick Δ m e t0 t1 d he hm hpos =>
      have he' := Term.peelTicks_subst_iLam e k s he
      simpa [Term.subst] using
        Step.iBeta0_tick Δ m (Term.subst k s e) (Term.subst k s t0) (Term.subst k s t1)
          d he' hm hpos
  | iBeta1_tick Δpath m e t0 t1 d he hm hΔ hpos =>
      have he' := Term.peelTicks_subst_iLam e k s he
      simpa [Term.subst] using
        Step.iBeta1_tick Δpath m (Term.subst k s e) (Term.subst k s t0) (Term.subst k s t1)
          d he' hm hΔ hpos
  | congIApp0 e e' d Δs hs hΔ ih =>
      simpa [Term.subst] using
        Step.congIApp0 (Term.subst k s e) (Term.subst k s e') d Δs (ih k s) hΔ
  | congIApp1 Δpath e e' d Δs hs hΔ ih =>
      simpa [Term.subst] using
        Step.congIApp1 Δpath (Term.subst k s e) (Term.subst k s e') d Δs (ih k s) hΔ
  | comp_refl_l kA p phi bd₂ hpos =>
      simpa [Term.subst] using
        Step.comp_refl_l kA (Term.subst k s p) (Term.subst k s phi) bd₂ hpos
  | comp_refl_l_tick kA m phi1 phi p bd₂ hphi hm hpos =>
      have hphi' := Term.peelTicks_subst_refl phi1 k s hphi
      simpa [Term.subst] using
        Step.comp_refl_l_tick kA m (Term.subst k s phi1) (Term.subst k s phi)
          (Term.subst k s p) bd₂ hphi' hm hpos
  | comp_refl_r kA phi q bd₁ hpos =>
      simpa [Term.subst] using
        Step.comp_refl_r kA (Term.subst k s phi) (Term.subst k s q) bd₁ hpos
  | comp_refl_r_tick kA m phi phi2 q bd₁ hphi hm hpos =>
      have hphi' := Term.peelTicks_subst_refl phi2 k s hphi
      simpa [Term.subst] using
        Step.comp_refl_r_tick kA m (Term.subst k s phi) (Term.subst k s phi2)
          (Term.subst k s q) bd₁ hphi' hm hpos
  | congCompL kA phi1 phi1' phi2 bd₁ bd₂ Δ₁ h1 hΔ ih =>
      simpa [Term.subst] using
        Step.congCompL kA (Term.subst k s phi1) (Term.subst k s phi1')
          (Term.subst k s phi2) bd₁ bd₂ Δ₁ (ih k s) hΔ
  | congCompR kA phi1 phi2 phi2' bd₁ bd₂ Δ₂ h2 hΔ ih =>
      simpa [Term.subst] using
        Step.congCompR kA (Term.subst k s phi1) (Term.subst k s phi2)
          (Term.subst k s phi2') bd₁ bd₂ Δ₂ (ih k s) hΔ
  | inv_cancel_r kA phi p d hk =>
      simpa [Term.subst] using
        Step.inv_cancel_r kA (Term.subst k s phi) (Term.subst k s p) d hk
  | inv_cancel_l kA phi q d hk =>
      simpa [Term.subst] using
        Step.inv_cancel_l kA (Term.subst k s phi) (Term.subst k s q) d hk
  | congInv kA phi phi' d Δ hs hΔ ih =>
      simpa [Term.subst] using
        Step.congInv kA (Term.subst k s phi) (Term.subst k s phi') d Δ (ih k s) hΔ
  | whiskerL_refl kA p alpha bdA hpos =>
      simpa [Term.subst] using
        Step.whiskerL_refl kA (Term.subst k s p) (Term.subst k s alpha) bdA hpos
  | whiskerL_refl_tick kA m f alpha p bdA hf hm hpos =>
      have hf' := Term.peelTicks_subst_refl f k s hf
      simpa [Term.subst] using
        Step.whiskerL_refl_tick kA m (Term.subst k s f) (Term.subst k s alpha)
          (Term.subst k s p) bdA hf' hm hpos
  | whiskerR_refl kA alpha q bdA hpos =>
      simpa [Term.subst] using
        Step.whiskerR_refl kA (Term.subst k s alpha) (Term.subst k s q) bdA hpos
  | whiskerR_refl_tick kA m alpha f q bdA hf hm hpos =>
      have hf' := Term.peelTicks_subst_refl f k s hf
      simpa [Term.subst] using
        Step.whiskerR_refl_tick kA m (Term.subst k s alpha) (Term.subst k s f)
          (Term.subst k s q) bdA hf' hm hpos
  | congWhiskerL1 kA f f' alpha bdF bdA Δ₁ h1 hΔ ih =>
      simpa [Term.subst] using
        Step.congWhiskerL1 kA (Term.subst k s f) (Term.subst k s f')
          (Term.subst k s alpha) bdF bdA Δ₁ (ih k s) hΔ
  | congWhiskerL2 kA f alpha alpha' bdF bdA Δ₂ h2 hΔ ih =>
      simpa [Term.subst] using
        Step.congWhiskerL2 kA (Term.subst k s f) (Term.subst k s alpha)
          (Term.subst k s alpha') bdF bdA Δ₂ (ih k s) hΔ
  | congWhiskerR1 kA alpha alpha' f bdA bdF Δ₁ h1 hΔ ih =>
      simpa [Term.subst] using
        Step.congWhiskerR1 kA (Term.subst k s alpha) (Term.subst k s alpha')
          (Term.subst k s f) bdA bdF Δ₁ (ih k s) hΔ
  | congWhiskerR2 kA alpha f f' bdA bdF Δ₂ h2 hΔ ih =>
      simpa [Term.subst] using
        Step.congWhiskerR2 kA (Term.subst k s alpha) (Term.subst k s f)
          (Term.subst k s f') bdA bdF Δ₂ (ih k s) hΔ
  | transport_refl p u bdu hpos =>
      simpa [Term.subst] using
        Step.transport_refl (Term.subst k s p) (Term.subst k s u) bdu hpos
  | transport_refl_tick m phi u p bdu hphi hm hpos =>
      have hphi' := Term.peelTicks_subst_refl phi k s hphi
      simpa [Term.subst] using
        Step.transport_refl_tick m (Term.subst k s phi) (Term.subst k s u)
          (Term.subst k s p) bdu hphi' hm hpos
  | dirJ_refl kA P d p bdd hpos =>
      simpa [Term.subst] using
        Step.dirJ_refl kA
          (Ty.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) P)
          (Term.subst k s d) (Term.subst k s p) bdd hpos
  | dirJ_refl_tick kA m P d phi p bdd hphi hm hpos =>
      have hphi' := Term.peelTicks_subst_refl phi k s hphi
      simpa [Term.subst] using
        Step.dirJ_refl_tick kA m
          (Ty.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) P) (Term.subst k s d)
          (Term.subst k s phi) (Term.subst k s p) bdd hphi' hm hpos
  | congTransport phi phi' u bdφ bdu Δ hs hΔ ih =>
      simpa [Term.subst] using
        Step.congTransport (Term.subst k s phi) (Term.subst k s phi')
          (Term.subst k s u) bdφ bdu Δ (ih k s) hΔ
  | congDirJ P d phi phi' bdd bdφ Δ hs hΔ ih =>
      simpa [Term.subst] using
        Step.congDirJ (Ty.subst (k + 2) (Term.shift 0 (Term.shift 0 s)) P)
          (Term.subst k s d) (Term.subst k s phi)
          (Term.subst k s phi') bdd bdφ Δ (ih k s) hΔ

theorem Step.shift {t t' : Term} {d d' : Bidegree} (h : Step t d t' d') (c : Nat) :
    Step (Term.shift c t) d (Term.shift c t') d' := by
  induction h generalizing c <;>
    simp only [Term.shift, Ty.shift, Term.shift_subst0, Term.shift_letSubst] <;>
    first
    | apply Step.beta
    | apply Step.beta_tick
    | apply Step.congAppL
    | apply Step.congAppR
    | apply Step.congPairL
    | apply Step.congPairR
    | apply Step.congTick
    | apply Step.congLam
    | apply Step.letBeta
    | apply Step.letBeta_tick
    | apply Step.congLetPairU
    | apply Step.iBeta0
    | apply Step.iBeta1
    | apply Step.iBeta0_tick
    | apply Step.iBeta1_tick
    | apply Step.congIApp0
    | apply Step.congIApp1
    | apply Step.comp_refl_l
    | apply Step.comp_refl_l_tick
    | apply Step.comp_refl_r
    | apply Step.comp_refl_r_tick
    | apply Step.congCompL
    | apply Step.congCompR
    | apply Step.inv_cancel_r
    | apply Step.inv_cancel_l
    | apply Step.congInv
    | apply Step.whiskerL_refl
    | apply Step.whiskerL_refl_tick
    | apply Step.whiskerR_refl
    | apply Step.whiskerR_refl_tick
    | apply Step.congWhiskerL1
    | apply Step.congWhiskerL2
    | apply Step.congWhiskerR1
    | apply Step.congWhiskerR2
    | apply Step.transport_refl
    | apply Step.transport_refl_tick
    | apply Step.dirJ_refl
    | apply Step.dirJ_refl_tick
    | apply Step.congTransport
    | apply Step.congDirJ
  all_goals try simp_all [Term.shift, Ty.shift]
  all_goals solve_by_elim

theorem Steps.map_subst {t u : Term} (h : Steps t u) (k : Nat) (s : Term) :
    Steps (Term.subst k s t) (Term.subst k s u) := by
  induction h with
  | refl t => exact Steps.refl (Term.subst k s t)
  | head hs _ ih => exact Steps.head (hs.subst k s) ih

theorem RedWitness.subst {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
    (h : RedWitness t0 d0 t1 d1 Δ) (k : Nat) (s : Term) :
    RedWitness (Term.subst k s t0) d0 (Term.subst k s t1) d1 Δ := by
  induction h with
  | refl t d => exact RedWitness.refl (Term.subst k s t) d
  | of_step h heq => exact RedWitness.of_step (Step.subst h k s) heq
  | trans _ _ hb ih1 ih2 => exact RedWitness.trans ih1 ih2 hb
  | tensor _ _ hb1 hb2 ih1 ih2 =>
      simpa [Term.subst] using RedWitness.tensor ih1 ih2 hb1 hb2

theorem RedWitness.shift {t0 t1 : Term} {d0 d1 : Bidegree} {Δ : Nat}
    (h : RedWitness t0 d0 t1 d1 Δ) (c : Nat) :
    RedWitness (Term.shift c t0) d0 (Term.shift c t1) d1 Δ := by
  induction h with
  | refl t d => exact RedWitness.refl (Term.shift c t) d
  | of_step h heq => exact RedWitness.of_step (Step.shift h c) heq
  | trans _ _ hb ih1 ih2 => exact RedWitness.trans ih1 ih2 hb
  | tensor _ _ hb1 hb2 ih1 ih2 =>
      simpa [Term.shift] using RedWitness.tensor ih1 ih2 hb1 hb2

end QCDTT
