/-
  Q-CDTT — Bidegree arithmetic
  Source: Section 2 + shift laws
-/
namespace QCDTT

/-- Bidegree: `pos` = active (potential) redex energy `d⁺`,
    `neg` = crystallised (kinetic) memory `d⁻`. -/
@[ext]
structure Bidegree where
  pos : Nat
  neg : Nat
deriving Repr, DecidableEq, Inhabited

namespace Bidegree

def zero : Bidegree := ⟨0, 0⟩

instance : Zero Bidegree where
  zero := zero

def add (d₁ d₂ : Bidegree) : Bidegree :=
  ⟨d₁.pos + d₂.pos, d₁.neg + d₂.neg⟩

instance : Add Bidegree where
  add := add

def smul (k : Nat) (d : Bidegree) : Bidegree :=
  ⟨k * d.pos, k * d.neg⟩

instance : HMul Nat Bidegree Bidegree where
  hMul := smul

def mass (d : Bidegree) : Nat := d.pos + d.neg

/-- Phase shift: `𝒮_Δ(d⁺, d⁻) = (d⁺ − Δ, d⁻ + Δ)` (for `Δ ≤ d⁺`). -/
def shift (Δ : Nat) (d : Bidegree) : Bidegree :=
  ⟨d.pos - Δ, d.neg + Δ⟩

def onePos : Bidegree := ⟨1, 0⟩

theorem zero_eq : (0 : Bidegree) = ⟨0, 0⟩ := rfl
theorem add_def (d₁ d₂ : Bidegree) :
    d₁ + d₂ = ⟨d₁.pos + d₂.pos, d₁.neg + d₂.neg⟩ := rfl
theorem smul_def (k : Nat) (d : Bidegree) :
    k * d = ⟨k * d.pos, k * d.neg⟩ := rfl
theorem mass_def (d : Bidegree) : d.mass = d.pos + d.neg := rfl
theorem shift_def (Δ : Nat) (d : Bidegree) :
    shift Δ d = ⟨d.pos - Δ, d.neg + Δ⟩ := rfl
theorem onePos_def : onePos = ⟨1, 0⟩ := rfl

theorem shift_zero (d : Bidegree) : shift 0 d = d := by
  cases d
  simp [shift_def]

theorem add_comm (d₁ d₂ : Bidegree) : d₁ + d₂ = d₂ + d₁ := by
  cases d₁; cases d₂
  simp only [add_def, Nat.add_comm]

theorem add_assoc (d₁ d₂ d₃ : Bidegree) : d₁ + d₂ + d₃ = d₁ + (d₂ + d₃) := by
  cases d₁; cases d₂; cases d₃
  simp only [add_def, Nat.add_assoc]

theorem add_left_comm (d₁ d₂ d₃ : Bidegree) : d₁ + (d₂ + d₃) = d₂ + (d₁ + d₃) := by
  rw [← add_assoc, add_comm d₁ d₂, add_assoc]

theorem add_right_cancel {a b c : Bidegree} (h : a + c = b + c) : a = b := by
  cases a; cases b; cases c
  apply Bidegree.ext
  · have := congrArg Bidegree.pos h
    simp only [add_def] at this
    exact Nat.add_right_cancel this
  · have := congrArg Bidegree.neg h
    simp only [add_def] at this
    exact Nat.add_right_cancel this

theorem add_left_cancel {a b c : Bidegree} (h : c + a = c + b) : a = b := by
  rw [add_comm c a, add_comm c b] at h
  exact add_right_cancel h

theorem add_zero (d : Bidegree) : d + 0 = d := by
  cases d; simp only [add_def, zero_eq, Nat.add_zero]

theorem zero_add (d : Bidegree) : 0 + d = d := by
  cases d; simp only [add_def, zero_eq, Nat.zero_add]

theorem smul_one (d : Bidegree) : (1 : Nat) * d = d := by
  cases d; simp only [smul_def, Nat.one_mul]

theorem smul_zero_left (d : Bidegree) : (0 : Nat) * d = 0 := by
  cases d; simp only [smul_def, zero_eq, Nat.zero_mul]

theorem smul_zero_right (k : Nat) : k * (0 : Bidegree) = 0 := by
  simp only [smul_def, zero_eq, Nat.mul_zero]

theorem smul_add (k : Nat) (d₁ d₂ : Bidegree) :
    k * (d₁ + d₂) = k * d₁ + k * d₂ := by
  cases d₁; cases d₂
  simp only [smul_def, add_def, Nat.mul_add]

theorem add_smul (k₁ k₂ : Nat) (d : Bidegree) :
    (k₁ + k₂) * d = k₁ * d + k₂ * d := by
  cases d
  simp only [smul_def, add_def, Nat.add_mul]

/-- Mass conservation under bounded phase shift. -/
theorem mass_shift (Δ : Nat) (d : Bidegree) (h : Δ ≤ d.pos) :
    (shift Δ d).mass = d.mass := by
  change (d.pos - Δ) + (d.neg + Δ) = d.pos + d.neg
  omega

/-- Shift semigroup / additivity law. -/
theorem shift_shift (Δ₁ Δ₂ : Nat) (d : Bidegree)
    (_h₁ : Δ₁ ≤ d.pos) (_h₂ : Δ₂ ≤ d.pos - Δ₁) :
    shift Δ₂ (shift Δ₁ d) = shift (Δ₁ + Δ₂) d := by
  apply Bidegree.ext
  · change (d.pos - Δ₁) - Δ₂ = d.pos - (Δ₁ + Δ₂)
    omega
  · change (d.neg + Δ₁) + Δ₂ = d.neg + (Δ₁ + Δ₂)
    omega

/-- Truncated subtraction on `Nat`: `(a - b) - c = a - (b + c)` unconditionally. -/
theorem shift_shift' (Δ₁ Δ₂ : Nat) (d : Bidegree) :
    shift Δ₂ (shift Δ₁ d) = shift (Δ₁ + Δ₂) d := by
  apply Bidegree.ext
  · exact Nat.sub_sub d.pos Δ₁ Δ₂
  · exact Nat.add_assoc d.neg Δ₁ Δ₂

/-- Left-additivity of phase shift (`Δ ≤ d₁.pos`). -/
theorem shift_add_left (Δ : Nat) (d₁ d₂ : Bidegree) (h : Δ ≤ d₁.pos) :
    shift Δ d₁ + d₂ = shift Δ (d₁ + d₂) := by
  apply Bidegree.ext
  · change (d₁.pos - Δ) + d₂.pos = (d₁.pos + d₂.pos) - Δ
    omega
  · change (d₁.neg + Δ) + d₂.neg = (d₁.neg + d₂.neg) + Δ
    omega

/--
Parallel shift additivity: independent migrations on a tensor pair
combine as a single budget on the summed bidegree.
`𝒮_{Δ₁}(d₁) + 𝒮_{Δ₂}(d₂) = 𝒮_{Δ₁+Δ₂}(d₁+d₂)` whenever `Δᵢ ≤ dᵢ⁺`.
-/
theorem shift_add_parallel (Δ₁ Δ₂ : Nat) (d₁ d₂ : Bidegree)
    (h₁ : Δ₁ ≤ d₁.pos) (h₂ : Δ₂ ≤ d₂.pos) :
    shift Δ₁ d₁ + shift Δ₂ d₂ = shift (Δ₁ + Δ₂) (d₁ + d₂) := by
  apply Bidegree.ext
  · simp only [shift_def, add_def]; omega
  · simp only [shift_def, add_def]; omega

/-- Scalar multiplication compatibility of phase shift. -/
theorem smul_shift (k Δ : Nat) (d : Bidegree) (_h : Δ ≤ d.pos) :
    k * shift Δ d = shift (k * Δ) (k * d) := by
  apply Bidegree.ext
  · change k * (d.pos - Δ) = k * d.pos - k * Δ
    exact Nat.mul_sub_left_distrib k d.pos Δ
  · change k * (d.neg + Δ) = k * d.neg + k * Δ
    exact Nat.mul_add k d.neg Δ

/-- Shift the right summand: `d₁ + 𝒮_Δ(d₂) = 𝒮_Δ(d₁ + d₂)` when `Δ ≤ d₂⁺`. -/
theorem shift_add_right (Δ : Nat) (d₁ d₂ : Bidegree) (h : Δ ≤ d₂.pos) :
    d₁ + shift Δ d₂ = shift Δ (d₁ + d₂) := by
  cases d₁; cases d₂
  apply Bidegree.ext
  · change _ + (_ - Δ) = (_ + _) - Δ; omega
  · change _ + (_ + Δ) = (_ + _) + Δ; omega

/-- `d₂ + r·𝒮_Δ(d₁) = 𝒮_{r·Δ}(d₂ + r·d₁)` when `Δ ≤ d₁⁺`. -/
theorem shift_smul_add (d₂ : Bidegree) (r Δ : Nat) (d₁ : Bidegree) (h : Δ ≤ d₁.pos) :
    d₂ + r * shift Δ d₁ = shift (r * Δ) (d₂ + r * d₁) := by
  have hσ : r * Δ ≤ (r * d₁).pos := by
    simpa only [smul_def] using Nat.mul_le_mul_left r h
  calc
    d₂ + r * shift Δ d₁ = d₂ + shift (r * Δ) (r * d₁) := by
      rw [smul_shift r Δ d₁ h]
    _ = shift (r * Δ) (d₂ + r * d₁) := shift_add_right (r * Δ) d₂ (r * d₁) hσ

end Bidegree

/-- Effective usage multiplier `r̂ = max(1, r)`. -/
def rhat (r : Nat) : Nat := max 1 r

theorem rhat_zero : rhat 0 = 1 := rfl

theorem rhat_of_pos {r : Nat} (h : 1 ≤ r) : rhat r = r :=
  Nat.max_eq_right h

theorem rhat_ge_one (r : Nat) : 1 ≤ rhat r :=
  Nat.le_max_left 1 r

theorem rhat_eq_ite (r : Nat) : rhat r = if r = 0 then 1 else r := by
  by_cases h : r = 0
  · subst h; rfl
  · have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr h
    simp only [rhat, this, Nat.max_eq_right, ↓reduceIte, h]

/-- `min(1, r)`. -/
def rmin1 (r : Nat) : Nat := min 1 r

theorem rmin1_zero : rmin1 0 = 0 := rfl

theorem rmin1_of_pos {r : Nat} (h : 1 ≤ r) : rmin1 r = 1 :=
  Nat.min_eq_left h

/-- β-migration budget `Δ_β(r, 𝐝₁)`. -/
def deltaBeta (r : Nat) (d₁ : Bidegree) : Nat :=
  if 1 ≤ r then 1 else 1 + d₁.pos

theorem deltaBeta_of_pos {r : Nat} (h : 1 ≤ r) (d₁ : Bidegree) :
    deltaBeta r d₁ = 1 := by
  simp only [deltaBeta, h, ↓reduceIte]

theorem deltaBeta_zero (d₁ : Bidegree) :
    deltaBeta 0 d₁ = 1 + d₁.pos := by
  have : ¬(1 ≤ (0 : Nat)) := by decide
  simp only [deltaBeta, this, ↓reduceIte]

theorem deltaBeta_ge_one (r : Nat) (d₁ : Bidegree) :
    1 ≤ deltaBeta r d₁ := by
  unfold deltaBeta
  split
  · exact Nat.le_refl 1
  · exact Nat.le_add_right 1 d₁.pos

/-- Tick wrapper size: `Δ_β + (1 − min(1,r)) · d₁⁻`. -/
def tickAmount (r : Nat) (d₁ : Bidegree) : Nat :=
  deltaBeta r d₁ + (1 - rmin1 r) * d₁.neg

theorem tickAmount_of_pos {r : Nat} (h : 1 ≤ r) (d₁ : Bidegree) :
    tickAmount r d₁ = 1 := by
  simp only [tickAmount, deltaBeta_of_pos h, rmin1_of_pos h, Nat.sub_self,
    Nat.zero_mul, Nat.add_zero]

theorem tickAmount_zero (d₁ : Bidegree) :
    tickAmount 0 d₁ = 1 + d₁.pos + d₁.neg := by
  simp only [tickAmount, deltaBeta_zero, rmin1_zero, Nat.sub_zero, Nat.one_mul,
    Nat.add_assoc]

/--
Dimensional polarity floor: non-identity `k`-cells require a kinetic step of
size `Δ_min(k)`. Equals `1` for `1 ≤ k ≤ 3` and `0` for `k ≥ 4`.
-/
def deltaMin (k : Nat) : Nat := min 1 (max 0 (4 - k))

theorem deltaMin_le3 {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : deltaMin k = 1 := by
  unfold deltaMin
  have : 4 - k ≥ 1 := by omega
  have : max 0 (4 - k) ≥ 1 := by omega
  omega

theorem deltaMin_ge4 {k : Nat} (hk : 4 ≤ k) : deltaMin k = 0 := by
  unfold deltaMin
  have : 4 - k = 0 := by omega
  simp only [this, Nat.max_eq_left (Nat.zero_le 0), Nat.min_zero]

end QCDTT
