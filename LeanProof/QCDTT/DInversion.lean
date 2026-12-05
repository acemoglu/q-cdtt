/-
  Inversion lemmas and bidegree bounds.

  * `RedWitness.zero_eq` / `DHasType.iLam_zero_eq`  (paper `lem:aux-zero-witness`)
  * `DHasType.iLam_inversion`                         (paper `lem:aux-ilam-inversion`)
  * `DHasType.tick_spine_strip`                       (paper `lem:aux-inv`(i))
  * `icube2_bounds_*`                                 (paper `lem:aux-icube2-bounds`)

  The structural weakening rule `DHasType.weaken0` rewrites the subject to
  `Term.shift 0 t`; the inversion statements account for it explicitly.
-/
import LeanProof.QCDTT.DReductionCong
import LeanProof.QCDTT.DirectedCubical
import LeanProof.QCDTT.DInternalInterval

namespace QCDTT

/-! ## Zero-budget trajectories are trivial -/

/-- `lem:aux-zero-witness`, first part: a witness of budget `0` is the identity. -/
theorem RedWitness.zero_eq {t t' : Term} {d d' : Bidegree} {Δ : Nat}
    (hw : RedWitness t d t' d' Δ) (h0 : Δ = 0) : t = t' := by
  induction hw with
  | refl t d => rfl
  | of_step h heq =>
      subst h0
      exfalso
      have hlt := step_pos_lt h
      rw [heq, Bidegree.shift_zero] at hlt
      exact Nat.lt_irrefl _ hlt
  | @trans _ _ _ _ Δ1 Δ2 _ _ _ ih1 ih2 =>
      have h1 : Δ1 = 0 := by omega
      have h2 : Δ2 = 0 := by omega
      exact (ih1 h1).trans (ih2 h2)
  | @tensor _ _ _ _ _ _ Δ1 Δ2 _ _ _ _ ih1 ih2 =>
      have h1 : Δ1 = 0 := by omega
      have h2 : Δ2 = 0 := by omega
      rw [ih1 h1, ih2 h2]

/-- A witness of budget `0` also keeps the bidegree. -/
theorem RedWitness.zero_deg {t t' : Term} {d d' : Bidegree} {Δ : Nat}
    (hw : RedWitness t d t' d' Δ) (h0 : Δ = 0) : d' = d := by
  have : d' = Bidegree.shift Δ d := by
    induction hw with
    | refl t d => exact (Bidegree.shift_zero d).symm
    | of_step _ _ => rfl
    | trans _ _ _ _ _ => rfl
    | tensor _ _ _ _ _ _ => rfl
  rw [this, h0, Bidegree.shift_zero]

/-! ## Inversion of internal abstraction -/

/--
**`lem:aux-ilam-inversion`.** Typing of `iLam Δ t0 t1` forces a path type
with the same endpoints, endpoint typings at `d` and `shift Δ d`, `Δ ≤ d⁺`, and a
reduction witness. (Structural zero-weakening is handled inside the proof.)
-/
theorem DHasType.iLam_inversion {μ : Mode} {Γ : Ctx} {Δ : Nat} {t0 t1 : Term}
    {T : Ty} {d : Bidegree}
    (ht : DHasType μ Γ (.iLam Δ t0 t1) T d) :
    ∃ A : Ty, T = .iPath Δ A t0 t1 ∧
      DHasType μ Γ t0 A d ∧
      DHasType μ Γ t1 A (Bidegree.shift Δ d) ∧
      Δ ≤ d.pos ∧
      RedWitness t0 d t1 (Bidegree.shift Δ d) Δ := by
  generalize he : Term.iLam Δ t0 t1 = tm at ht
  induction ht generalizing Δ t0 t1 with
  | weaken0 μ Γ B dB t t' A d hB _ hteq ih =>
      rw [← he] at hteq
      obtain ⟨a0, b0, hseq, ha0, hb0⟩ := shift_eq_iLam' hteq.symm
      obtain ⟨A', hT, h0, h1, hΔ, hw⟩ := ih hseq.symm
      refine ⟨Ty.shift 0 A', ?_, ?_, ?_, hΔ, ?_⟩
      · rw [hT]; simp [Ty.shift, ha0, hb0]
      · rw [← ha0]
        exact DHasType.weaken0 μ Γ B dB a0 _ A' d hB h0 rfl
      · rw [← hb0]
        exact DHasType.weaken0 μ Γ B dB b0 _ A' _ hB h1 rfl
      · rw [← ha0, ← hb0]
        exact hw.shift 0
  | iLam μ Γ Δ' A t0' t1' d hΔ _ h0 h1 hw =>
      cases he
      exact ⟨A, rfl, h0, h1, hΔ, hw⟩
  | _ => cases he
where
  shift_eq_iLam' {k : Nat} {s : Term} {Δ : Nat} {a b : Term}
      (h : Term.shift k s = Term.iLam Δ a b) :
      ∃ a₀ b₀, s = Term.iLam Δ a₀ b₀ ∧ Term.shift k a₀ = a ∧ Term.shift k b₀ = b := by
    cases s with
    | iLam Δ' a₀ b₀ =>
        simp [Term.shift] at h
        exact ⟨a₀, b₀, congrArg (fun d => Term.iLam d a₀ b₀) h.1, h.2.1, h.2.2⟩
    | var i => simp [Term.shift] at h; split at h <;> cases h
    | _ => cases h

/-- Consequence: a typed `iLam 0 p q` has `p = q`. -/
theorem DHasType.iLam_zero_eq {μ : Mode} {Γ : Ctx} {p q : Term} {T : Ty} {d : Bidegree}
    (ht : DHasType μ Γ (.iLam 0 p q) T d) : p = q := by
  obtain ⟨_, _, _, _, _, hw⟩ := ht.iLam_inversion
  exact hw.zero_eq rfl

/-! ## Tick-spine stripping -/

/--
**`lem:aux-inv`(i).** If `peelTicks t = (m, u)` and `t` is typed at `T`, `d`, then
`u` is typed at `T` and some `du` with `d = du + ⟨0, m⟩`. For the weakened term
`shift 0 t` the stripped subject is the corresponding shifted term, which the
statement exposes by quantifying over the spine decomposition.
-/
theorem DHasType.tick_spine_strip {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t T d) {m : Nat} {u : Term}
    (hp : Term.peelTicks t = (m, u)) :
    ∃ du : Bidegree, DHasType μ Γ u T du ∧ d = du + ⟨0, m⟩ := by
  have ht0 := ht
  induction ht generalizing m u with
  | tick μ Γ t A d Δ h ih =>
      have hp' : (Term.peelTicks t).1 + Δ = m ∧ (Term.peelTicks t).2 = u := by
        have := hp
        simp only [Term.peelTicks_tick, Prod.mk.injEq] at this
        exact this
      obtain ⟨du, hdu, hd⟩ := ih (m := (Term.peelTicks t).1) (u := u)
        (by rw [← hp'.2]) h
      refine ⟨du, hdu, ?_⟩
      subst hd
      rw [← hp'.1]
      apply Bidegree.ext <;> simp [Bidegree.add_def]
      omega
  | weaken0 μ Γ B dB t t' A d hB h hteq ih =>
      subst hteq
      rw [Term.peelTicks_shift] at hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨du, hdu, hd⟩ := ih (m := m) (u := (Term.peelTicks t).2)
        (by rw [← hp.1]) h
      refine ⟨du, ?_, hd⟩
      rw [← hp.2]
      exact DHasType.weaken0 μ Γ B dB _ _ A du hB hdu rfl
  | _ =>
      all_goals
        first
        | (simp only [Term.peelTicks] at hp
           obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
           exact ⟨_, ht0, by apply Bidegree.ext <;> simp [Bidegree.add_def]⟩)
        | skip

/-! ## `lem:aux-icube2-bounds` -/

/-- (a) ⇔ (b). -/
theorem icube2_bounds_a_iff_b (d : Bidegree) (Δ₁ Δ₂ : Nat) :
    Δ₁ + Δ₂ ≤ d.pos ↔ (Δ₁ ≤ d.pos ∧ Δ₂ ≤ (Bidegree.shift Δ₁ d).pos) := by
  simp only [Bidegree.shift_def]
  omega

/-- (a) ⇔ (c). -/
theorem icube2_bounds_a_iff_c (d : Bidegree) (Δ₁ Δ₂ : Nat) :
    Δ₁ + Δ₂ ≤ d.pos ↔ (Δ₂ ≤ d.pos ∧ Δ₁ ≤ (Bidegree.shift Δ₂ d).pos) := by
  simp only [Bidegree.shift_def]
  omega

/-- The "moreover" part: residual positive components. -/
theorem icube2_bounds_residual (d : Bidegree) (Δ₁ Δ₂ : Nat) (h : Δ₁ + Δ₂ ≤ d.pos) :
    Δ₁ ≤ d.pos ∧ Δ₂ ≤ d.pos ∧
    (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos).pos = d.pos - Δ₁ - Δ₂ + 1 ∧
    1 ≤ (Bidegree.shift (Δ₁ + Δ₂) d + Bidegree.onePos).pos ∧
    (Bidegree.shift (Δ₁ + Δ₂) d + ⟨2, 0⟩).pos = d.pos - Δ₁ - Δ₂ + 2 := by
  simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def]
  omega


/-! ## `lem:aux-vertex-formula`(iv): axis orderings and prefixes -/

namespace DirectedCubical

/-- Indicator bit vector of an index set `S` on `n` axes. -/
def indicatorBits (n : Nat) (S : List Nat) : List Bool :=
  (List.range n).map fun k => decide (k ∈ S)

theorem vertexShiftOf_range'_indicator (S : List Nat) :
    ∀ (Φ : List Nat) (off : Nat),
      vertexShiftOf Φ ((List.range' off Φ.length).map fun k => decide (k ∈ S)) =
        (((List.range' off Φ.length).filter fun k => decide (k ∈ S)).map
          fun k => Φ.getD (k - off) 0).sum := by
  intro Φ
  induction Φ with
  | nil => intro off; simp [vertexShiftOf]
  | cons Δ Φ ih =>
      intro off
      rw [List.length_cons, List.range'_succ, List.map_cons]
      by_cases h : off ∈ S
      · simp only [vertexShiftOf, h, decide_true, ↓reduceIte, List.filter_cons, List.map_cons,
          List.sum_cons, Nat.sub_self, List.getD_cons_zero]
        rw [ih (off + 1)]
        congr 1
        congr 1
        apply List.map_congr_left
        intro k hk
        have : off + 1 ≤ k := by
          have := (List.mem_filter.mp hk).1
          simp [List.mem_range'] at this
          omega
        obtain ⟨j, rfl⟩ : ∃ j, k = off + 1 + j := ⟨k - (off + 1), by omega⟩
        have e1 : off + 1 + j - off = j + 1 := by omega
        have e2 : off + 1 + j - (off + 1) = j := by omega
        rw [e1, e2]
        simp
      · simp only [vertexShiftOf, h, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons, Nat.zero_add]
        rw [ih (off + 1)]
        congr 1
        apply List.map_congr_left
        intro k hk
        have : off + 1 ≤ k := by
          have := (List.mem_filter.mp hk).1
          simp [List.mem_range'] at this
          omega
        obtain ⟨j, rfl⟩ : ∃ j, k = off + 1 + j := ⟨k - (off + 1), by omega⟩
        have e1 : off + 1 + j - off = j + 1 := by omega
        have e2 : off + 1 + j - (off + 1) = j := by omega
        rw [e1, e2]
        simp

/-- Vertex shift of an indicator vector is the sum of the selected axis weights. -/
theorem vertexShiftOf_indicatorBits (Φ : PhaseCtx) (S : List Nat) :
    vertexShiftOf Φ (indicatorBits Φ.length S) =
      (((List.range Φ.length).filter fun k => decide (k ∈ S)).map fun k => Φ.axis k).sum := by
  have h := vertexShiftOf_range'_indicator S Φ 0
  simp only [indicatorBits, List.range_eq_range']
  simpa [PhaseCtx.axis] using h

/--
**`lem:aux-vertex-formula`(iv).** Along an axis ordering `σ` (a duplicate-free list of axes)
and a prefix length `m`, applying the prefix path equals the vertex degree at the
indicator vector of the first `m` axes.
-/
theorem applyPath_prefix_eq_vertexDeg (Φ : PhaseCtx) (d : Bidegree) (σ : List Nat)
    (hσ : σ.Nodup) (hlt : ∀ k ∈ σ, k < Φ.length) (m : Nat) :
    applyPath ((σ.take m).map Φ.axis) d =
      vertexDegOf Φ d (indicatorBits Φ.length (σ.take m)) := by
  rw [applyPath_eq_shift_sum, vertexDegOf, vertexShiftOf_indicatorBits]
  congr 1
  have hnd : (σ.take m).Nodup := hσ.sublist (List.take_sublist m σ)
  have hperm : ((List.range Φ.length).filter fun k => decide (k ∈ σ.take m)).Perm (σ.take m) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hnd]
    intro k
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hk
      exact ⟨hlt k (List.mem_of_mem_take hk), hk⟩
  exact (perm_sum_eq (hperm.map Φ.axis)).symm

end DirectedCubical

/-! ## `lem:aux-tensor-witness` -/

namespace InternalInterval

/-- Interval terms built from `pure`, `stepCell` and `pair` only. -/
inductive ITerm.TensorAtomic : ITerm → Prop where
  | pure (t : Term) : ITerm.TensorAtomic (.pure t)
  | stepCell (t0 t1 : Term) (Δ : Nat) : ITerm.TensorAtomic (.stepCell t0 t1 Δ)
  | pair {p q : ITerm} : ITerm.TensorAtomic p → ITerm.TensorAtomic q →
      ITerm.TensorAtomic (.pair p q)

/--
**`lem:aux-tensor-witness`.** A tensor-atomic interval term typed at budget `Δ` has an
automatic boundary witness between its two faces.
-/
theorem HasDIType.tensorAtomic_witness {μ : Mode} {Γ : Ctx} {Δ : Nat} {e : ITerm}
    {A : Ty} {d : Bidegree} (h : HasDIType μ Γ Δ e A d) (hat : ITerm.TensorAtomic e) :
    RedWitness (e.evalFace .i0) d (e.evalFace .i1) (Bidegree.shift Δ d) Δ := by
  induction h with
  | pure ht =>
      cases hat
      simp only [ITerm.evalFace, Bidegree.shift_zero]
      exact RedWitness.refl _ _
  | stepCell _ _ _ hw =>
      cases hat
      exact hw
  | lam _ _ _ _ _ => cases hat
  | appL _ _ _ _ _ _ _ _ => cases hat
  | pair hp hq _ h1 h2 ihp ihq =>
      cases hat with
      | pair ap aq =>
          exact RedWitness.tensor (ihp ap) (ihq aq) h1 h2
  | tick _ _ _ => cases hat

end InternalInterval

end QCDTT
