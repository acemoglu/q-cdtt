/-
  Dependent subject migration for transport and directed path induction.
-/
import LeanProof.QCDTT.DSubst
import LeanProof.QCDTT.Reduction

namespace QCDTT

theorem Step.pos {t t' : Term} {d d' : Bidegree} (h : Step t d t' d') :
    1 ≤ d.pos := by
  induction h <;> simp_all [Bidegree.shift_def, Bidegree.add_def,
    Bidegree.smul_def, Bidegree.onePos_def, rhat] <;> omega

theorem Term.of_shift_eq_refl {c k : Nat} {t p : Term}
    (h : Term.shift c t = .refl k p) :
    ∃ k₀ p₀, t = .refl k₀ p₀ := by
  cases t <;> simp [Term.shift] at h
  case var i =>
    split at h <;> cases h
  case refl k₀ p₀ => exact ⟨k₀, p₀, rfl⟩

theorem Ty.of_shift_eq_hom {c k : Nat} {T A : Ty} {p q : Term}
    (h : Ty.shift c T = .hom k A p q) :
    ∃ k₀ A₀ p₀ q₀, T = .hom k₀ A₀ p₀ q₀ := by
  cases T <;> simp [Ty.shift] at h
  case hom k₀ A₀ p₀ q₀ => exact ⟨k₀, A₀, p₀, q₀, rfl⟩

set_option maxHeartbeats 800000 in
theorem DHasType.refl_inversion_general
    {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ t T bd) :
    ∀ {k k' : Nat} {A : Ty} {p p' q' : Term},
      t = .refl k p → T = .hom k' A p' q' → p' = q' ∧ bd = ⟨0, 0⟩ := by
  induction ht <;> intros <;> simp_all [Term.shift, Ty.shift]
  case refl =>
    rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  case weaken0 =>
    obtain ⟨k₀, p₀, rfl⟩ :=
      Term.of_shift_eq_refl (Eq.symm ‹Term.refl _ _ = Term.shift 0 _›)
    obtain ⟨k₁, A₁, p₁, q₁, rfl⟩ :=
      Ty.of_shift_eq_hom ‹Ty.shift 0 _ = Ty.hom _ _ _ _›
    have hinner := ‹∀ {k k' : Nat} {A : Ty} {p p' q' : Term},
      Term.refl k₀ p₀ = Term.refl k p →
      Ty.hom k₁ A₁ p₁ q₁ = Ty.hom k' A p' q' →
      p' = q' ∧ _› (k := k₀) (k' := k₁) (A := A₁)
        (p := p₀) (p' := p₁) (q' := q₁) rfl rfl
    simp_all [Term.shift, Ty.shift]
    rcases ‹_ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _› with ⟨_, _, hp, hq⟩
    exact hp.symm.trans hq

theorem DHasType.refl_inversion
    {μ : Mode} {Γ : Ctx} {k k' : Nat} {A : Ty} {p p' q' : Term} {bd : Bidegree}
    (ht : DHasType μ Γ (.refl k p) (.hom k' A p' q') bd) :
    p' = q' ∧ bd = ⟨0, 0⟩ :=
  ht.refl_inversion_general rfl rfl

set_option maxHeartbeats 800000 in
theorem DHasType.refl_context_zero_general
    {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ t T bd) :
    ∀ {k : Nat} {p : Term}, t = .refl k p → Ctx.isZero Γ := by
  induction ht <;> intros <;> simp_all [Term.shift]
  case weaken0 =>
    obtain ⟨k₀, p₀, rfl⟩ :=
      Term.of_shift_eq_refl (Eq.symm ‹Term.refl _ _ = Term.shift 0 _›)
    exact ‹∀ {k : Nat} {p : Term},
      Term.refl k₀ p₀ = Term.refl k p → Ctx.isZero _› rfl

theorem DHasType.refl_context_zero
    {μ : Mode} {Γ : Ctx} {k : Nat} {p : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ (.refl k p) T bd) : Ctx.isZero Γ :=
  ht.refl_context_zero_general rfl

set_option maxHeartbeats 3000000 in
theorem DHasType.peelTicks_refl_inversion_general
    {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ t T bd) :
    ∀ {m k k' : Nat} {A : Ty} {p p' q' : Term},
      Term.peelTicks t = (m, .refl k p) →
      T = .hom k' A p' q' →
      p' = q' ∧ bd = ⟨0, m⟩ := by
  induction ht <;> intros <;>
    simp_all [Term.peelTicks, Term.shift, Ty.shift, Bidegree.add_def]
  case refl =>
    rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  case tick μ Γ t A d Δ ht ih m k k' A' p p' q' hpeelEq hty =>
    rcases hpeelEq with ⟨hmass, hcore⟩
    have hpeel : Term.peelTicks t =
        ((Term.peelTicks t).fst, (Term.peelTicks t).snd) :=
      (Prod.eta (Term.peelTicks t)).symm
    rw [hcore] at hpeel
    have hinner := ‹∀ {m k k' : Nat} {A : Ty} {p p' q' : Term},
      Term.peelTicks t = (m, Term.refl k p) →
      _ = k' → _ = A → _ = p' → _ = q' →
      p' = q' ∧ _› hpeel rfl rfl rfl rfl
    rcases hinner with ⟨hend, hdeg⟩
    cases hdeg
    exact ⟨hend, rfl, hmass⟩
  case weaken0 =>
    rcases ‹(Term.peelTicks _).fst = _ ∧
      Term.shift 0 (Term.peelTicks _).snd = Term.refl _ _› with ⟨hmass, hshift⟩
    obtain ⟨k₀, p₀, hcore⟩ :=
      Term.of_shift_eq_refl hshift
    obtain ⟨k₁, A₁, p₁, q₁, rfl⟩ :=
      Ty.of_shift_eq_hom ‹Ty.shift 0 _ = Ty.hom _ _ _ _›
    have hinner := ‹∀ {m k k' : Nat} {A : Ty} {p p' q' : Term},
      Term.peelTicks _ = (m, Term.refl k p) →
      Ty.hom k₁ A₁ p₁ q₁ = Ty.hom k' A p' q' →
      p' = q' ∧ _› (Prod.ext hmass hcore) rfl
    simp_all [Term.peelTicks, Term.shift, Ty.shift]
    rcases ‹k₁ = _ ∧ _› with ⟨_, _, hp, hq⟩
    exact hp.symm.trans hq

theorem DHasType.peelTicks_refl_inversion
    {μ : Mode} {Γ : Ctx} {phi : Term} {m k k' : Nat} {A : Ty}
    {p p' q' : Term} {bd : Bidegree}
    (ht : DHasType μ Γ phi (.hom k' A p' q') bd)
    (hpeel : Term.peelTicks phi = (m, .refl k p)) :
    p' = q' ∧ bd = ⟨0, m⟩ :=
  ht.peelTicks_refl_inversion_general hpeel rfl

/-! ## Dependent β -/

/-- The β contractum's tick turns `d₂ + r·d₁` into the Step's residual degree. -/
theorem DHasType.beta_contract {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {r : Nat}
    {d₁ d₂ : Bidegree} (hs : DHasType μ Γ t T (d₂ + r * d₁)) :
    DHasType μ Γ (.tick (tickAmount r d₁) t) T
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) := by
  by_cases hr : 1 ≤ r
  · rw [tickAmount_of_pos hr d₁, deltaBeta_of_pos hr d₁]
    have hd := beta_degree_pos hr d₁ d₂
    simp only at hd
    rw [← hd]
    exact DHasType.tick μ Γ t T (d₂ + r * d₁) 1 hs
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [Bidegree.smul_zero_left, Bidegree.add_zero] at hs
    rw [tickAmount_zero d₁, deltaBeta_zero d₁]
    have hd := beta_degree_zero d₁ d₂
    simp only at hd
    rw [← hd]
    exact DHasType.tick μ Γ t T d₂ (1 + d₁.pos + d₁.neg) hs

/-- Tick-spine form: the function-side mass `m` joins the result tick. -/
theorem DHasType.beta_contract_tick {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {r : Nat}
    (m : Nat) {d₁ d₂ : Bidegree} (hs : DHasType μ Γ t T (d₂ + r * d₁)) :
    DHasType μ Γ (.tick (m + tickAmount r d₁) t) T
      (Bidegree.shift (deltaBeta r d₁)
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)) := by
  by_cases hr : 1 ≤ r
  · rw [tickAmount_of_pos hr d₁, deltaBeta_of_pos hr d₁, ← beta_tick_degree_pos hr m d₁ d₂]
    exact DHasType.tick μ Γ t T (d₂ + r * d₁) (m + 1) hs
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [Bidegree.smul_zero_left, Bidegree.add_zero] at hs
    rw [tickAmount_zero d₁, deltaBeta_zero d₁, ← beta_tick_degree_zero m d₁ d₂]
    exact DHasType.tick μ Γ t T d₂ (m + (1 + d₁.pos + d₁.neg)) hs

/-- Dependent β: the contractum has type `B[a/x]`. -/
theorem DHasType.subject_migration_typing
    {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {d₁ d₂ : Bidegree}
    (ht : DHasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : DHasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    DHasType μ Γ (.tick (tickAmount r d₁) (Term.subst0 a t)) (Ty.subst0 a B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) :=
  DHasType.beta_contract (dsubst_typing ht ha ha0 hadd)

theorem DHasType.subject_migration_beta_step
    {μ : Mode} {Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {bd1 d₁ d₂ : Bidegree}
    (ht : DHasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : DHasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    Step (.app r d₁ (.lam r bd1 A t) a)
         (d₂ + rhat r * d₁ + Bidegree.onePos)
         (.tick (tickAmount r d₁) (Term.subst0 a t))
         (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (tickAmount r d₁) (Term.subst0 a t)) (Ty.subst0 a B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) :=
  ⟨Step.beta r d₁ bd1 A t a d₂ (deltaBeta_le_ambient r d₁ d₂),
    DHasType.subject_migration_typing ht ha ha0 hadd⟩

theorem DHasType.subject_migration_beta_tick_step
    {μ : Mode} {Y Θ Γ : Ctx} {r m : Nat} {A B : Ty} {f t a : Term}
    {bd1 d₁ d₂ : Bidegree}
    (hf : Term.peelTicks f = (m, .lam r bd1 A t)) (hm : 1 ≤ m)
    (ht : DHasType μ (⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : DHasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    Step (.app r d₁ f a)
         ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)
         (.tick (m + tickAmount r d₁) (Term.subst0 a t))
         (Bidegree.shift (deltaBeta r d₁)
           ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + tickAmount r d₁) (Term.subst0 a t)) (Ty.subst0 a B)
      (Bidegree.shift (deltaBeta r d₁)
        ((⟨d₂.pos, d₂.neg + m⟩ : Bidegree) + rhat r * d₁ + Bidegree.onePos)) :=
  ⟨Step.beta_tick r m d₁ bd1 A f t a d₂ hf hm (deltaBeta_le_ambient_tick r m d₁ d₂),
    DHasType.beta_contract_tick m (dsubst_typing ht ha ha0 hadd)⟩

/-- β under an open telescope `Ξ`; no closedness of `Ξ` is needed. -/
theorem DHasType.subject_migration_open
    {μ : Mode} {Ξ Y Θ Γ : Ctx} {r : Nat} {A B : Ty} {t a : Term} {d₁ d₂ : Bidegree}
    (ht : DHasType μ (Ξ ++ ⟨r, A, d₁⟩ :: Y) t B (d₂ + r * d₁))
    (ha : DHasType μ Θ a A d₁)
    (ha0 : d₁.pos = 0 → DHasType Mode.erased (Ctx.zeroCtx Θ) a A d₁)
    (hadd : CtxAddMul Y Θ Γ r) :
    DHasType μ (Ctx.substTel Ξ a ++ Γ)
      (.tick (tickAmount r d₁) (Term.subst Ξ.length (Term.shiftN Ξ.length a) t))
      (Ty.subst Ξ.length (Term.shiftN Ξ.length a) B)
      (Bidegree.shift (deltaBeta r d₁) (d₂ + rhat r * d₁ + Bidegree.onePos)) :=
  DHasType.beta_contract (dsubst_typing_open_at ht ha ha0 hadd)

set_option maxHeartbeats 3000000 in
theorem DHasType.peelTicks_refl_context_zero_general
    {μ : Mode} {Γ : Ctx} {t : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ t T bd) :
    ∀ {m k : Nat} {p : Term}, Term.peelTicks t = (m, .refl k p) → Ctx.isZero Γ := by
  induction ht <;> intros <;> simp_all [Term.peelTicks, Term.shift]
  case tick μ Γ t A d Δ ht ih m k p hpeelEq =>
    rcases hpeelEq with ⟨_, hcore⟩
    have hpeel : Term.peelTicks t =
        ((Term.peelTicks t).fst, (Term.peelTicks t).snd) :=
      (Prod.eta (Term.peelTicks t)).symm
    rw [hcore] at hpeel
    exact ih hpeel
  case weaken0 =>
    rcases ‹(Term.peelTicks _).fst = _ ∧
      Term.shift 0 (Term.peelTicks _).snd = Term.refl _ _› with ⟨hmass, hshift⟩
    obtain ⟨k₀, p₀, hcore⟩ := Term.of_shift_eq_refl hshift
    exact ‹∀ {m k : Nat} {p : Term},
      Term.peelTicks _ = (m, Term.refl k p) → Ctx.isZero _› (Prod.ext hmass hcore)

theorem DHasType.peelTicks_refl_context_zero
    {μ : Mode} {Γ : Ctx} {phi : Term} {m k : Nat} {p : Term} {T : Ty} {bd : Bidegree}
    (ht : DHasType μ Γ phi T bd) (hpeel : Term.peelTicks phi = (m, .refl k p)) :
    Ctx.isZero Γ :=
  ht.peelTicks_refl_context_zero_general hpeel

theorem Ty.subst2_cell_irrel {P : Ty} {q phi psi : Term}
    (hP : ¬ Ty.Occurs 0 P) :
    Ty.subst2 q phi P = Ty.subst2 q psi P := by
  simp only [Ty.subst2_eq]
  rw [Ty.subst_of_not_occurs hP]

theorem CtxAddU.zero_right_one {Γ₁ Γ₂ Γ : Ctx} (h : CtxAddU 1 Γ₁ Γ₂ Γ)
    (hz : Ctx.isZero Γ₂) : Γ = Γ₁ := by
  induction h with
  | nil => rfl
  | cons _ ih =>
      obtain ⟨h1, h2⟩ := hz
      simp only at h1
      simp only [h1, Nat.add_zero, Nat.one_mul, ih h2]

theorem DHasType.subject_migration_transport_refl
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q u : Term}
    {dp dq : Nat} {bdu : Bidegree}
    (hB : Ty.Scoped (Γ.length + 1) B)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hphi : DHasType μ Γ₁ (.refl 1 p) (.hom 1 A p q) ⟨0, 0⟩)
    (hu : DHasType μ Γ₂ u (Ty.subst0 p B) bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    Step (.transport (.refl 1 p) u)
        ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)
        (.tick 1 u)
        (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 u) (Ty.subst0 q B)
      (Bidegree.shift 1 ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos)) := by
  obtain ⟨hpq, _⟩ := hphi.refl_inversion
  subst q
  have hpos : 1 ≤ ((⟨0, 0⟩ : Bidegree) + bdu + Bidegree.onePos).pos := by
    simp [Bidegree.add_def, Bidegree.onePos_def]
  have htick := DHasType.tick μ Γ₂ u (Ty.subst0 p B) bdu 1 hu
  have hΓ : Γ₂ = Γ := by
    exact ((CtxAdd.iff.mp hadd).zero_left_one hphi.refl_context_zero).symm
  subst Γ₂
  rw [comp_tick_degree_left 0 bdu] at htick
  exact ⟨Step.transport_refl p u bdu hpos, htick⟩

theorem DHasType.subject_migration_transport_refl_tick
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q phi u p₀ : Term}
    {dp dq m : Nat} {bdφ bdu : Bidegree}
    (hB : Ty.Scoped (Γ.length + 1) B)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hphi : DHasType μ Γ₁ phi (.hom 1 A p q) bdφ)
    (hpeel : Term.peelTicks phi = (m, .refl 1 p₀)) (hm : 1 ≤ m)
    (hu : DHasType μ Γ₂ u (Ty.subst0 p B) bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    bdφ = ⟨0, m⟩ ∧
    Step (.transport phi u)
        ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)
        (.tick (m + 1) u)
        (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) u) (Ty.subst0 q B)
      (Bidegree.shift 1 ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos)) := by
  obtain ⟨hpq, hbd⟩ := hphi.peelTicks_refl_inversion hpeel
  subst q
  have hpos : 1 ≤ ((⟨0, m⟩ : Bidegree) + bdu + Bidegree.onePos).pos := by
    simp [Bidegree.add_def, Bidegree.onePos_def]
  have htick := DHasType.tick μ Γ₂ u (Ty.subst0 p B) bdu (m + 1) hu
  have hΓ : Γ₂ = Γ := by
    exact ((CtxAdd.iff.mp hadd).zero_left_one (hphi.peelTicks_refl_context_zero hpeel)).symm
  subst Γ₂
  rw [comp_tick_degree_left m bdu] at htick
  exact ⟨hbd, Step.transport_refl_tick m phi u p₀ bdu hpeel hm hpos, htick⟩

theorem DHasType.subject_migration_dirJ_refl
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A P : Ty} {p q d : Term}
    {dp dq : Nat} {bdd : Bidegree}
    (hk : 1 ≤ k) (hP : Ty.Scoped (Γ.length + 2) P)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hd : DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd)
    (hphi : DHasType μ Γ₂ (.refl k p) (.hom k A p q) ⟨0, 0⟩)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) :
    Step (.dirJ P d (.refl k p))
        (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)
        (.tick 1 d)
        (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick 1 d) (Ty.subst2 q (.refl k p) P)
      (Bidegree.shift 1 (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos)) := by
  obtain ⟨hpq, _⟩ := hphi.refl_inversion
  subst q
  have hpos : 1 ≤ (bdd + (⟨0, 0⟩ : Bidegree) + Bidegree.onePos).pos := by
    simp [Bidegree.add_def, Bidegree.onePos_def]
  have htick := DHasType.tick μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd 1 hd
  have hΓ : Γ₁ = Γ := by
    exact ((CtxAdd.iff.mp hadd).zero_right_one hphi.refl_context_zero).symm
  subst Γ₁
  rw [comp_tick_degree_right 0 bdd] at htick
  exact ⟨Step.dirJ_refl k P d p bdd hpos, htick⟩

/-- Tick-spine `dirJ`. The spine sits at `⟨0, m⟩ ≠ ⟨0, 0⟩`, so the guard removes `z` from `P`. -/
theorem DHasType.subject_migration_dirJ_refl_tick
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k k₀ m : Nat} {A P : Ty} {p q d phi p₀ : Term}
    {dp dq : Nat} {bdd bdφ : Bidegree}
    (hk : 1 ≤ k) (hP : Ty.Scoped (Γ.length + 2) P)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hd : DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd)
    (hphi : DHasType μ Γ₂ phi (.hom k A p q) bdφ)
    (hpeel : Term.peelTicks phi = (m, .refl k₀ p₀)) (hm : 1 ≤ m)
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hguard : bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 P) :
    bdφ = ⟨0, m⟩ ∧
    Step (.dirJ P d phi)
        (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)
        (.tick (m + 1) d)
        (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) ∧
    DHasType μ Γ (.tick (m + 1) d) (Ty.subst2 q phi P)
      (Bidegree.shift 1 (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos)) := by
  obtain ⟨hpq, hbd⟩ := hphi.peelTicks_refl_inversion hpeel
  subst q
  have hP0 : ¬ Ty.Occurs 0 P := hguard (by
    rw [hbd]
    intro h
    cases h
    omega)
  have hpos : 1 ≤ (bdd + (⟨0, m⟩ : Bidegree) + Bidegree.onePos).pos := by
    simp [Bidegree.add_def, Bidegree.onePos_def]
  have htick := DHasType.tick μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd (m + 1) hd
  have hΓ : Γ₁ = Γ := by
    exact ((CtxAdd.iff.mp hadd).zero_right_one
      (hphi.peelTicks_refl_context_zero hpeel)).symm
  subst Γ₁
  rw [comp_tick_degree_right m bdd] at htick
  rw [Ty.subst2_cell_irrel hP0 (q := p) (phi := phi) (psi := .refl k p)]
  exact ⟨hbd, Step.dirJ_refl_tick k₀ m P d phi p₀ bdd hpeel hm hpos, htick⟩

theorem DHasType.subject_migration_congTransport
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {A B : Ty} {p q phi' u : Term}
    {dp dq : Nat} {bdφ bdu : Bidegree} {Δ : Nat}
    (hB : Ty.Scoped (Γ.length + 1) B)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hphi' : DHasType μ Γ₁ phi' (.hom 1 A p q) (Bidegree.shift Δ bdφ))
    (hu : DHasType μ Γ₂ u (Ty.subst0 p B) bdu)
    (hadd : CtxAdd Γ₁ Γ₂ Γ) (hΔ : Δ ≤ bdφ.pos) :
    DHasType μ Γ (.transport phi' u) (Ty.subst0 q B)
      (Bidegree.shift Δ (bdφ + bdu + Bidegree.onePos)) := by
  have h := DHasType.transport μ Γ₁ Γ₂ Γ A B p q phi' u dp dq
    (Bidegree.shift Δ bdφ) bdu hB hp hq hpol hphi' hu hadd
  have heq : Bidegree.shift Δ bdφ + bdu + Bidegree.onePos =
      Bidegree.shift Δ (bdφ + bdu + Bidegree.onePos) := by
    cases bdφ
    cases bdu
    apply Bidegree.ext <;>
      simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔ ⊢ <;>
      omega
  rwa [heq] at h

theorem DHasType.subject_migration_congDirJ
    {μ : Mode} {Γ₁ Γ₂ Γ : Ctx} {k : Nat} {A P : Ty} {p q d phi phi' : Term}
    {dp dq : Nat} {bdd bdφ : Bidegree} {Δ : Nat}
    (hk : 1 ≤ k) (hP : Ty.Scoped (Γ.length + 2) P)
    (hp : DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩)
    (hq : DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩)
    (hpol : dp ≤ dq)
    (hd : DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd)
    (hphi' : DHasType μ Γ₂ phi' (.hom k A p q) (Bidegree.shift Δ bdφ))
    (hadd : CtxAdd Γ₁ Γ₂ Γ)
    (hguard : bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 P)
    (hs : Step phi bdφ phi' (Bidegree.shift Δ bdφ))
    (hΔφ : Δ ≤ bdφ.pos)
    (hΔ : Δ ≤ (bdd + bdφ + Bidegree.onePos).pos) :
    DHasType μ Γ (.dirJ P d phi') (Ty.subst2 q phi P)
      (Bidegree.shift Δ (bdd + bdφ + Bidegree.onePos)) := by
  have hP0 : ¬ Ty.Occurs 0 P := hguard (by
    intro h
    have hp := hs.pos
    rw [h] at hp
    exact absurd hp (by decide))
  have hguard' : Bidegree.shift Δ bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 P :=
    fun _ => hP0
  have h := DHasType.dirJ μ Γ₁ Γ₂ Γ k A P p q d phi' dp dq bdd
    (Bidegree.shift Δ bdφ) hk hP hp hq hpol hd hphi' hadd hguard'
  rw [Ty.subst2_cell_irrel hP0 (q := q) (phi := phi') (psi := phi)] at h
  have heq : bdd + Bidegree.shift Δ bdφ + Bidegree.onePos =
      Bidegree.shift Δ (bdd + bdφ + Bidegree.onePos) := by
    cases bdd
    cases bdφ
    apply Bidegree.ext <;>
      simp only [Bidegree.shift_def, Bidegree.add_def, Bidegree.onePos_def] at hΔφ ⊢ <;>
      omega
  rwa [heq] at h

end QCDTT
