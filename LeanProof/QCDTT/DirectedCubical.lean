/-
  Q-CDTT — Directed Cubical layer (𝕀₊ lattice; no De Morgan negation)

  Phase arithmetic on n-cubes induces automatic coherence
  (Crans–Gray / Zamolodchikov / pentagon / general n! confluence)
  without hand-written assocCell / pentagonCell axioms.

  `TermCube` bridges phase geometry to real `Term` / `HasType` / `Step`.
-/
import LeanProof.QCDTT.Reduction

namespace QCDTT
namespace DirectedCubical

/-! ## 1. Directed phase context (`PhaseCtx`) -/

/--
Directed phase context: each cube axis `i_k : 0 → 1` carries a migration weight `Δ_k ∈ ℕ`.
There is no negation (`1 − i`) — only the positive directed lattice `𝕀₊`.
-/
abbrev PhaseCtx := List Nat

namespace PhaseCtx

def dim (Φ : PhaseCtx) : Nat := Φ.length

def totalShift : PhaseCtx → Nat
  | [] => 0
  | Δ :: Φ => Δ + totalShift Φ

@[simp] theorem totalShift_nil : totalShift ([] : PhaseCtx) = 0 := rfl
@[simp] theorem totalShift_cons (Δ : Nat) (Φ : PhaseCtx) :
    totalShift (Δ :: Φ) = Δ + totalShift Φ := rfl

theorem totalShift_eq_sum (Φ : PhaseCtx) : totalShift Φ = Φ.sum := by
  induction Φ with
  | nil => rfl
  | cons Δ Φ ih => simp only [totalShift_cons, List.sum_cons, ih]

def axis (Φ : PhaseCtx) (k : Nat) : Nat := Φ.getD k 0

def scale (s : Nat) : PhaseCtx → PhaseCtx
  | [] => []
  | Δ :: Φ => (s * Δ) :: scale s Φ

@[simp] theorem scale_nil (s : Nat) : scale s ([] : PhaseCtx) = [] := rfl
@[simp] theorem scale_cons (s Δ : Nat) (Φ : PhaseCtx) :
    scale s (Δ :: Φ) = (s * Δ) :: scale s Φ := rfl

theorem totalShift_scale (s : Nat) (Φ : PhaseCtx) :
    totalShift (scale s Φ) = s * totalShift Φ := by
  induction Φ with
  | nil => simp only [scale_nil, totalShift_nil, Nat.mul_zero]
  | cons Δ Φ ih => simp only [scale_cons, totalShift_cons, ih, Nat.mul_add]

def eraseAxis (Φ : PhaseCtx) (k : Nat) : PhaseCtx := Φ.eraseIdx k

theorem totalShift_eraseAxis_le (Φ : PhaseCtx) (k : Nat) :
    totalShift (eraseAxis Φ k) ≤ totalShift Φ := by
  induction Φ generalizing k with
  | nil => simp only [eraseAxis, List.eraseIdx_nil, totalShift_nil, Nat.le_refl]
  | cons Δ Φ ih =>
      cases k with
      | zero =>
          simp only [eraseAxis, List.eraseIdx_cons_zero, totalShift_cons]
          exact Nat.le_add_left _ _
      | succ k =>
          simp only [eraseAxis, List.eraseIdx_cons_succ, totalShift_cons]
          exact Nat.add_le_add_left (ih k) Δ

/-- Erased axis plus remaining face equals total sum (for `k` in range). -/
theorem totalShift_eraseIdx_add (Φ : List Nat) (k : Nat) (hk : k < Φ.length) :
    totalShift Φ = totalShift (Φ.eraseIdx k) + Φ[k] := by
  induction Φ generalizing k with
  | nil => cases hk
  | cons Δ Φ ih =>
      cases k with
      | zero =>
          simp only [List.eraseIdx_cons_zero, List.getElem_cons_zero, totalShift_cons]
          exact Nat.add_comm _ _
      | succ k =>
          have hk' : k < Φ.length := Nat.lt_of_succ_lt_succ hk
          simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, totalShift_cons]
          rw [ih k hk']
          omega

end PhaseCtx

/-! ## 2. Directed paths -/

def applyPath (path : List Nat) (d : Bidegree) : Bidegree :=
  path.foldl (fun d Δ => Bidegree.shift Δ d) d

@[simp] theorem applyPath_nil (d : Bidegree) : applyPath [] d = d := rfl

theorem applyPath_cons (Δ : Nat) (path : List Nat) (d : Bidegree) :
    applyPath (Δ :: path) d = applyPath path (Bidegree.shift Δ d) := rfl

theorem applyPath_eq_shift_sum (path : List Nat) (d : Bidegree) :
    applyPath path d = Bidegree.shift path.sum d := by
  induction path generalizing d with
  | nil =>
      cases d; rfl
  | cons Δ path ih =>
      calc
        applyPath (Δ :: path) d
            = applyPath path (Bidegree.shift Δ d) := applyPath_cons Δ path d
        _ = Bidegree.shift path.sum (Bidegree.shift Δ d) := ih _
        _ = Bidegree.shift (Δ + path.sum) d := Bidegree.shift_shift' Δ path.sum d
        _ = Bidegree.shift (Δ :: path).sum d := by simp only [List.sum_cons]

theorem applyPath_eq_totalShift (Φ : PhaseCtx) (d : Bidegree) :
    applyPath Φ d = Bidegree.shift (PhaseCtx.totalShift Φ) d := by
  rw [applyPath_eq_shift_sum, PhaseCtx.totalShift_eq_sum]

theorem applyPath_neg (path : List Nat) (d : Bidegree) :
    (applyPath path d).neg = d.neg + path.sum := by
  rw [applyPath_eq_shift_sum]; rfl

/-! ## 3. Vertex geometry -/

def vertexShiftOf : PhaseCtx → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | Δ :: Φ, b :: bs => (if b then Δ else 0) + vertexShiftOf Φ bs

theorem vertexShiftOf_le_total (Φ : PhaseCtx) (bits : List Bool) :
    vertexShiftOf Φ bits ≤ PhaseCtx.totalShift Φ := by
  induction Φ generalizing bits with
  | nil => simp only [vertexShiftOf, PhaseCtx.totalShift_nil, Nat.le_refl]
  | cons Δ Φ ih =>
      match bits with
      | [] => simp only [vertexShiftOf]; exact Nat.zero_le _
      | true :: bs =>
          simp only [vertexShiftOf, ↓reduceIte, PhaseCtx.totalShift_cons]
          exact Nat.add_le_add_left (ih bs) Δ
      | false :: bs =>
          simp only [vertexShiftOf, Bool.false_eq_true, ↓reduceIte, PhaseCtx.totalShift_cons,
            Nat.zero_add]
          exact Nat.le_trans (ih bs) (Nat.le_add_left _ _)

def vertexDegOf (Φ : PhaseCtx) (d_base : Bidegree) (bits : List Bool) : Bidegree :=
  Bidegree.shift (vertexShiftOf Φ bits) d_base

def bits0 : Nat → List Bool
  | 0 => []
  | n + 1 => false :: bits0 n

def bits1 : Nat → List Bool
  | 0 => []
  | n + 1 => true :: bits1 n

theorem vertexShiftOf_bits0 (Φ : PhaseCtx) :
    vertexShiftOf Φ (bits0 Φ.length) = 0 := by
  induction Φ with
  | nil => rfl
  | cons _ Φ ih =>
      simp only [List.length_cons, bits0, vertexShiftOf, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, ih]

theorem vertexShiftOf_bits1 (Φ : PhaseCtx) :
    vertexShiftOf Φ (bits1 Φ.length) = PhaseCtx.totalShift Φ := by
  induction Φ with
  | nil => rfl
  | cons Δ Φ ih =>
      simp only [List.length_cons, bits1, vertexShiftOf, ↓reduceIte, PhaseCtx.totalShift_cons, ih]

/-! ## 4. DirCube + face maps -/

structure DirCube (n : Nat) where
  Φ : PhaseCtx
  d_base : Bidegree
  dim_eq : Φ.length = n
  capacity : PhaseCtx.totalShift Φ ≤ d_base.pos

def face0 {n : Nat} (c : DirCube (n + 1)) (k : Nat) (hk : k < n + 1) : DirCube n where
  Φ := PhaseCtx.eraseAxis c.Φ k
  d_base := c.d_base
  dim_eq := by
    have hlen := c.dim_eq
    have hkΦ : k < c.Φ.length := by omega
    simpa [PhaseCtx.eraseAxis, hlen] using
      (List.length_eraseIdx_of_lt (l := c.Φ) (i := k) hkΦ)
  capacity :=
    Nat.le_trans (PhaseCtx.totalShift_eraseAxis_le c.Φ k) c.capacity

def face1 {n : Nat} (c : DirCube (n + 1)) (k : Nat) (hk : k < n + 1) : DirCube n where
  Φ := PhaseCtx.eraseAxis c.Φ k
  d_base :=
    have hkΦ : k < c.Φ.length := by have := c.dim_eq; omega
    Bidegree.shift c.Φ[k] c.d_base
  dim_eq := by
    have hlen := c.dim_eq
    have hkΦ : k < c.Φ.length := by omega
    simpa [PhaseCtx.eraseAxis, hlen] using
      (List.length_eraseIdx_of_lt (l := c.Φ) (i := k) hkΦ)
  capacity := by
    have hkΦ : k < c.Φ.length := by have := c.dim_eq; omega
    have hparts := PhaseCtx.totalShift_eraseIdx_add c.Φ k hkΦ
    have hcap := c.capacity
    have hpos :
        (Bidegree.shift c.Φ[k] c.d_base).pos = c.d_base.pos - c.Φ[k] := rfl
    -- erase + Φ[k] = total ≤ d.pos  ⇒  erase ≤ d.pos - Φ[k]
    change PhaseCtx.totalShift (c.Φ.eraseIdx k) ≤
      (Bidegree.shift c.Φ[k] c.d_base).pos
    rw [hpos]
    have : PhaseCtx.totalShift (c.Φ.eraseIdx k) + c.Φ[k] ≤ c.d_base.pos := by
      rw [← hparts]; exact hcap
    omega

/-! ## 5. Automatic coherence -/

theorem cube_mass_invariant (Φ : PhaseCtx) (d_base : Bidegree) (bits : List Bool)
    (h : vertexShiftOf Φ bits ≤ d_base.pos) :
    (vertexDegOf Φ d_base bits).mass = d_base.mass :=
  Bidegree.mass_shift _ _ h

theorem cube_comm_2d (Δ₁ Δ₂ : Nat) (d : Bidegree) :
    Bidegree.shift Δ₂ (Bidegree.shift Δ₁ d) =
      Bidegree.shift Δ₁ (Bidegree.shift Δ₂ d) := by
  simp only [Bidegree.shift_shift']
  congr 1
  exact Nat.add_comm Δ₁ Δ₂

/-- Target crystal: `Δ₁+Δ₂+Δ₃` (left-associated on `Nat`). -/
theorem cube_zamolodchikov_3d (Δ₁ Δ₂ Δ₃ : Nat) (d : Bidegree) :
    applyPath [Δ₁, Δ₂, Δ₃] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃) d ∧
    applyPath [Δ₂, Δ₃, Δ₁] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃) d ∧
    applyPath [Δ₃, Δ₁, Δ₂] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃) d ∧
    applyPath [Δ₁, Δ₃, Δ₂] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃) d ∧
    applyPath [Δ₂, Δ₁, Δ₃] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃) d ∧
    applyPath [Δ₃, Δ₂, Δ₁] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃) d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [applyPath_eq_shift_sum]
    apply congrArg (Bidegree.shift · d)
    simp only [List.sum_cons, List.sum_nil]
    omega

theorem cube_pentagon_4d (Δ₁ Δ₂ Δ₃ Δ₄ : Nat) (d : Bidegree) :
    applyPath [Δ₁, Δ₂, Δ₃, Δ₄] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃ + Δ₄) d ∧
    applyPath [Δ₄, Δ₃, Δ₂, Δ₁] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃ + Δ₄) d ∧
    applyPath [Δ₂, Δ₁, Δ₄, Δ₃] d = Bidegree.shift (Δ₁ + Δ₂ + Δ₃ + Δ₄) d := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [applyPath_eq_shift_sum]
    apply congrArg (Bidegree.shift · d)
    simp only [List.sum_cons, List.sum_nil]
    omega

theorem cube_all_paths_confluent (Φ path : PhaseCtx) (d_base : Bidegree)
    (hsum : path.sum = PhaseCtx.totalShift Φ) :
    applyPath path d_base = Bidegree.shift (PhaseCtx.totalShift Φ) d_base ∧
    (applyPath path d_base).neg =
      (Bidegree.shift (PhaseCtx.totalShift Φ) d_base).neg := by
  have h : applyPath path d_base = Bidegree.shift (PhaseCtx.totalShift Φ) d_base := by
    rw [applyPath_eq_shift_sum, hsum]
  exact ⟨h, congrArg Bidegree.neg h⟩

theorem perm_sum_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap x y l =>
      simp only [List.sum_cons]
      omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cube_all_paths_confluent_of_perm (Φ path : PhaseCtx) (d_base : Bidegree)
    (hperm : path.Perm Φ) :
    applyPath path d_base = Bidegree.shift (PhaseCtx.totalShift Φ) d_base ∧
    (applyPath path d_base).neg =
      (Bidegree.shift (PhaseCtx.totalShift Φ) d_base).neg := by
  refine cube_all_paths_confluent Φ path d_base ?_
  rw [PhaseCtx.totalShift_eq_sum]
  exact perm_sum_eq hperm

theorem cube_paths_entropy_eq (path₁ path₂ : PhaseCtx) (d_base : Bidegree)
    (h : path₁.sum = path₂.sum) :
    (applyPath path₁ d_base).neg = (applyPath path₂ d_base).neg := by
  simp only [applyPath_neg, h]

theorem qtt_cube_scaling (r : Nat) (Φ : PhaseCtx) :
    PhaseCtx.totalShift (PhaseCtx.scale (rhat r) Φ) =
      rhat r * PhaseCtx.totalShift Φ :=
  PhaseCtx.totalShift_scale (rhat r) Φ

theorem qtt_cube_scaling_apply (r : Nat) (Φ : PhaseCtx) (d : Bidegree) :
    applyPath (PhaseCtx.scale (rhat r) Φ) d =
      Bidegree.shift (rhat r * PhaseCtx.totalShift Φ) d := by
  rw [applyPath_eq_totalShift, qtt_cube_scaling]

/-! ## 6. Directed Kan fill / equi-degree reversibility -/

def kanFillForward (Δ : Nat) (d : Bidegree) (_h : Δ ≤ d.pos) : Bidegree :=
  Bidegree.shift Δ d

theorem kanFillForward_mass (Δ : Nat) (d : Bidegree) (h : Δ ≤ d.pos) :
    (kanFillForward Δ d h).mass = d.mass :=
  Bidegree.mass_shift Δ d h

theorem no_backward_kan_fill (Δ : Nat) (hΔ : 1 ≤ Δ) (d : Bidegree)
    (_h : Δ ≤ d.pos) (Ψ : PhaseCtx) (hΨ : 1 ≤ PhaseCtx.totalShift Ψ) :
    applyPath Ψ (Bidegree.shift Δ d) ≠ d := by
  intro heq
  have hneg := congrArg Bidegree.neg heq
  have lhs :
      (applyPath Ψ (Bidegree.shift Δ d)).neg =
        d.neg + Δ + PhaseCtx.totalShift Ψ := by
    rw [applyPath_neg, PhaseCtx.totalShift_eq_sum]
    rfl
  have : Δ + PhaseCtx.totalShift Ψ = 0 := by
    rw [lhs] at hneg; omega
  omega

theorem directed_neg_mono (path : List Nat) (d : Bidegree) :
    d.neg ≤ (applyPath path d).neg := by
  rw [applyPath_neg]; exact Nat.le_add_right _ _

theorem equi_degree_reversible (path₁ path₂ : PhaseCtx) (d_base : Bidegree)
    (h : path₁.sum = path₂.sum) :
    applyPath path₁ d_base = applyPath path₂ d_base ∧
    (applyPath path₁ d_base).neg = (applyPath path₂ d_base).neg ∧
    (applyPath path₁ d_base).neg - (applyPath path₂ d_base).neg = 0 := by
  have hdeg : applyPath path₁ d_base = applyPath path₂ d_base := by
    simp only [applyPath_eq_shift_sum, h]
  refine ⟨hdeg, ?_, ?_⟩
  · rw [hdeg]
  · rw [hdeg]; omega

theorem crystal_vertex_unique (Φ : PhaseCtx) (d_base : Bidegree) :
    vertexDegOf Φ d_base (bits1 Φ.length) =
      Bidegree.shift (PhaseCtx.totalShift Φ) d_base := by
  simp only [vertexDegOf, vertexShiftOf_bits1]

theorem origin_vertex (Φ : PhaseCtx) (d_base : Bidegree) :
    vertexDegOf Φ d_base (bits0 Φ.length) = d_base := by
  simp only [vertexDegOf, vertexShiftOf_bits0]
  apply Bidegree.ext <;> (simp only [Bidegree.shift_def]; omega)

/-! ## 7. Computational term cubes (`TermCube`) -/

inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | head {t t' u : Term} {d d' : Bidegree} :
      Step t d t' d' → Steps t' u → Steps t u

theorem Steps.single {t t' : Term} {d d' : Bidegree}
    (h : Step t d t' d') : Steps t t' :=
  Steps.head h (Steps.refl t')

def setBit (bits : List Bool) (k : Nat) : List Bool := bits.set k true

def cornerTerm2 (b0 b1 : Bool) (t00 t10 t01 t11 : Term) : Term :=
  match b0, b1 with
  | false, false => t00
  | true, false => t10
  | false, true => t01
  | true, true => t11

structure TermCube (Γ : Ctx) (A : Ty) (n : Nat) where
  Φ : PhaseCtx
  d_base : Bidegree
  dim_eq : Φ.length = n
  capacity : PhaseCtx.totalShift Φ ≤ d_base.pos
  termAt : List Bool → Term
  typed : ∀ (bits : List Bool), bits.length = n →
      HasType.runtime Γ (termAt bits) A (vertexDegOf Φ d_base bits)
  edge_steps : ∀ (bits : List Bool) (k : Nat),
      bits.length = n →
      k < n →
      bits.getD k false = false →
      Steps (termAt bits) (termAt (setBit bits k))

theorem shift_zero (d : Bidegree) : Bidegree.shift 0 d = d := by
  cases d; rfl

theorem shift_add_right (Δ : Nat) (d1 d2 : Bidegree) (h : Δ ≤ d2.pos) :
    d1 + Bidegree.shift Δ d2 = Bidegree.shift Δ (d1 + d2) := by
  have h' := Bidegree.shift_add_left Δ d2 d1 h
  -- shift Δ d2 + d1 = shift Δ (d2 + d1)
  calc
    d1 + Bidegree.shift Δ d2
        = Bidegree.shift Δ d2 + d1 := Bidegree.add_comm _ _
    _ = Bidegree.shift Δ (d2 + d1) := h'
    _ = Bidegree.shift Δ (d1 + d2) := by rw [Bidegree.add_comm d2 d1]

theorem shift_pair_sum (Δ1 Δ2 : Nat) (d1 d2 : Bidegree)
    (h1 : Δ1 ≤ d1.pos) (h2 : Δ2 ≤ d2.pos) :
    Bidegree.shift Δ1 d1 + Bidegree.shift Δ2 d2 =
      Bidegree.shift (Δ1 + Δ2) (d1 + d2) :=
  Bidegree.shift_add_parallel Δ1 Δ2 d1 d2 h1 h2

/-! ### 1-cube -/

def stepToCube1 {Γ : Ctx} {A : Ty} {t t' : Term} {d : Bidegree} {Δ : Nat}
    (hstep : Step t d t' (Bidegree.shift Δ d))
    (ht : HasType.runtime Γ t A d)
    (ht' : HasType.runtime Γ t' A (Bidegree.shift Δ d))
    (hΔ : Δ ≤ d.pos) : TermCube Γ A 1 where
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

def tensorCube2 {A B : Ty}
    {t1 t1' t2 t2' : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
    (h1 : Step t1 d1 t1' (Bidegree.shift Δ1 d1))
    (h2 : Step t2 d2 t2' (Bidegree.shift Δ2 d2))
    (ht1 : HasType.runtime [] t1 A d1)
    (ht1' : HasType.runtime [] t1' A (Bidegree.shift Δ1 d1))
    (ht2 : HasType.runtime [] t2 B d2)
    (ht2' : HasType.runtime [] t2' B (Bidegree.shift Δ2 d2))
    (hΔ1 : Δ1 ≤ d1.pos) (hΔ2 : Δ2 ≤ d2.pos) :
    TermCube [] (.tensor A B) 2 where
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
    have hAdd : CtxAdd ([] : Ctx) [] [] := CtxAdd.nil
    match bits with
    | [false, false] =>
        have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A B
          t1 t2 d1 d2 ht1 ht2 hAdd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [false, false] = d1 + d2 := by
          simp only [vertexDegOf, vertexShiftOf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            shift_zero]
        simp only [cornerTerm2, hdeg]; exact hp
    | [true, false] =>
        have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A B
          t1' t2 (Bidegree.shift Δ1 d1) d2 ht1' ht2 hAdd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [true, false] =
            Bidegree.shift Δ1 d1 + d2 := by
          simp only [vertexDegOf, vertexShiftOf, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          exact (Bidegree.shift_add_left Δ1 d1 d2 hΔ1).symm
        simp only [cornerTerm2, hdeg]; exact hp
    | [false, true] =>
        have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A B
          t1 t2' d1 (Bidegree.shift Δ2 d2) ht1 ht2' hAdd
        have hdeg : vertexDegOf [Δ1, Δ2] (d1 + d2) [false, true] =
            d1 + Bidegree.shift Δ2 d2 := by
          simp only [vertexDegOf, vertexShiftOf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact (shift_add_right Δ2 d1 d2 hΔ2).symm
        simp only [cornerTerm2, hdeg]; exact hp
    | [true, true] =>
        have hp := HasType.pair Mode.runtime ([] : Ctx) ([] : Ctx) ([] : Ctx) A B
          t1' t2' (Bidegree.shift Δ1 d1) (Bidegree.shift Δ2 d2) ht1' ht2' hAdd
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

theorem tensorCube2_confluent {A B : Ty}
    {t1 t1' t2 t2' : Term} {d1 d2 : Bidegree} {Δ1 Δ2 : Nat}
    (h1 : Step t1 d1 t1' (Bidegree.shift Δ1 d1))
    (h2 : Step t2 d2 t2' (Bidegree.shift Δ2 d2))
    (ht1 : HasType.runtime [] t1 A d1)
    (ht1' : HasType.runtime [] t1' A (Bidegree.shift Δ1 d1))
    (ht2 : HasType.runtime [] t2 B d2)
    (ht2' : HasType.runtime [] t2' B (Bidegree.shift Δ2 d2))
    (hΔ1 : Δ1 ≤ d1.pos) (hΔ2 : Δ2 ≤ d2.pos) :
    let C := tensorCube2 h1 h2 ht1 ht1' ht2 ht2' hΔ1 hΔ2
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

/-! ## 8. Internal directed cubes (`iLam` / `iApp`) -/

/-- Nested 2-cube: `λ i₁. ⟨ λ i₂. ⟨t₀₀→t₀₁⟩ → λ i₂. ⟨t₁₀→t₁₁⟩ ⟩`. -/
def iCube2 (Δ₁ Δ₂ : Nat) (t00 t01 t10 t11 : Term) : Term :=
  .iLam Δ₁ (.iLam Δ₂ t00 t01) (.iLam Δ₂ t10 t11)

/-- Axis-swapped nested 2-cube. -/
def iCube2_swap (Δ₁ Δ₂ : Nat) (t00 t01 t10 t11 : Term) : Term :=
  .iLam Δ₂ (.iLam Δ₁ t00 t10) (.iLam Δ₁ t01 t11)

/-- Residual crystal bidegree after two `@1` β-steps (`Δ₁` then `Δ₂`). -/
def iCube2_deg12 (Δ₁ Δ₂ : Nat) (d : Bidegree) : Bidegree :=
  Bidegree.shift 1 (Bidegree.shift Δ₂ (Bidegree.shift Δ₁ d) + Bidegree.onePos)

/-- Residual crystal bidegree after two `@1` β-steps (`Δ₂` then `Δ₁`). -/
def iCube2_deg21 (Δ₁ Δ₂ : Nat) (d : Bidegree) : Bidegree :=
  Bidegree.shift 1 (Bidegree.shift Δ₁ (Bidegree.shift Δ₂ d) + Bidegree.onePos)

theorem iCube2_deg_comm (Δ₁ Δ₂ : Nat) (d : Bidegree) :
    iCube2_deg12 Δ₁ Δ₂ d = iCube2_deg21 Δ₁ Δ₂ d := by
  simp only [iCube2_deg12, iCube2_deg21]
  rw [Bidegree.shift_shift' Δ₁ Δ₂ d, Bidegree.shift_shift' Δ₂ Δ₁ d, Nat.add_comm Δ₁ Δ₂]

/-- Total migration `Δ₁+Δ₂` plus one projection tick. -/
theorem iCube2_deg_eq_shift (Δ₁ Δ₂ : Nat) (d : Bidegree) :
    iCube2_deg12 Δ₁ Δ₂ d =
      Bidegree.shift 1 (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos) := by
  simp only [iCube2_deg12, Bidegree.shift_shift' Δ₁ Δ₂ d]

/--
Total migration `Δ₁+Δ₂+2` including two projection potentials (`⟨2,0⟩`).
-/
theorem iCube2_total_migration (Δ₁ Δ₂ : Nat) (d : Bidegree)
    (h : Δ₁ + Δ₂ + 2 ≤ d.pos + 2) :
    Bidegree.shift (Δ₁ + Δ₂ + 2) (d + ⟨2, 0⟩) =
      ⟨d.pos - Δ₁ - Δ₂, d.neg + Δ₁ + Δ₂ + 2⟩ := by
  cases d
  apply Bidegree.ext
  · simp only [Bidegree.shift_def, Bidegree.add_def]; omega
  · simp only [Bidegree.shift_def, Bidegree.add_def]; omega

private theorem iBeta1_hpos (Δ : Nat) (d : Bidegree) :    1 ≤ (Bidegree.shift Δ d + Bidegree.onePos).pos := by
  cases d; simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]; omega

/--
Internal 2-cube diamond: outer `(e @ 1)` followed by inner `@1`, and axis-swapped `e'`,
both reduce to the crystal `tick 1 (tick 1 t₁₁)` at the same bidegree.
-/
theorem internal_cube2_confluence (Δ₁ Δ₂ : Nat)
    (t00 t01 t10 t11 : Term) (d : Bidegree)
    (hΔ1 : Δ₁ ≤ d.pos) (hΔ2 : Δ₂ ≤ (Bidegree.shift Δ₁ d).pos) :
    let e := iCube2 Δ₁ Δ₂ t00 t01 t10 t11
    let e' := iCube2_swap Δ₁ Δ₂ t00 t01 t10 t11
    Step (.iApp1 e) (Bidegree.shift Δ₁ d + Bidegree.onePos)
         (.tick 1 (.iLam Δ₂ t10 t11))
         (Bidegree.shift 1 (Bidegree.shift Δ₁ d + Bidegree.onePos)) ∧
    Step (.iApp1 (.iLam Δ₂ t10 t11))
         (Bidegree.shift Δ₂ (Bidegree.shift Δ₁ d) + Bidegree.onePos)
         (.tick 1 t11) (iCube2_deg12 Δ₁ Δ₂ d) ∧
    Step (.iApp1 e') (Bidegree.shift Δ₂ d + Bidegree.onePos)
         (.tick 1 (.iLam Δ₁ t01 t11))
         (Bidegree.shift 1 (Bidegree.shift Δ₂ d + Bidegree.onePos)) ∧
    Step (.iApp1 (.iLam Δ₁ t01 t11))
         (Bidegree.shift Δ₁ (Bidegree.shift Δ₂ d) + Bidegree.onePos)
         (.tick 1 t11) (iCube2_deg21 Δ₁ Δ₂ d) ∧
    iCube2_deg12 Δ₁ Δ₂ d = iCube2_deg21 Δ₁ Δ₂ d ∧
    iCube2_deg12 Δ₁ Δ₂ d =
      Bidegree.shift 1 (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos) := by
  intro e e'
  have hΔ2d : Δ₂ ≤ d.pos := by
    have hle : (Bidegree.shift Δ₁ d).pos ≤ d.pos := by
      cases d; simp only [Bidegree.shift_def]; omega
    exact Nat.le_trans hΔ2 hle
  have hΔ1s : Δ₁ ≤ (Bidegree.shift Δ₂ d).pos := by
    cases d
    simp only [Bidegree.shift_def] at hΔ1 hΔ2 ⊢
    omega
  refine ⟨?_, ?_, ?_, ?_, iCube2_deg_comm Δ₁ Δ₂ d, iCube2_deg_eq_shift Δ₁ Δ₂ d⟩
  · exact Step.iBeta1 Δ₁ (.iLam Δ₂ t00 t01) (.iLam Δ₂ t10 t11) d hΔ1 (iBeta1_hpos Δ₁ d)
  · exact Step.iBeta1 Δ₂ t10 t11 (Bidegree.shift Δ₁ d) hΔ2
      (iBeta1_hpos Δ₂ (Bidegree.shift Δ₁ d))
  · exact Step.iBeta1 Δ₂ (.iLam Δ₁ t00 t10) (.iLam Δ₁ t01 t11) d hΔ2d (iBeta1_hpos Δ₂ d)
  · exact Step.iBeta1 Δ₁ t01 t11 (Bidegree.shift Δ₂ d) hΔ1s
      (iBeta1_hpos Δ₁ (Bidegree.shift Δ₂ d))

end DirectedCubical
end QCDTT
