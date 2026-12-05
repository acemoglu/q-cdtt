/-
  Dependent core of Q-CDTT, side by side with `HasType`.

  `DHasType` contains the dependent core, cubes, and Hom rules. Π-codomains,
  cube types, Hom carriers, and endpoints may be open. Application concludes
  `Ty.subst0 a B`. Transport and dirJ have dependent motives.
-/
import LeanProof.QCDTT.Typing

namespace QCDTT

inductive DHasType : Mode → Ctx → Term → Ty → Bidegree → Prop where
  | const (μ : Mode) (ℓ dc : Nat) :
      DHasType μ [] (.const dc) (.base ℓ) ⟨0, dc⟩
  /-- Stored tail type `A₀`, weakened into `Γ` by `shiftN (i+1)`. Degree is the declared `d`. -/
  | var (μ : Mode) (Γ : Ctx) (i : Nat) (A₀ : Ty) (d : Bidegree) :
      Ctx.WF Γ →
      Ctx.VarAt Γ i A₀ d →
      DHasType μ Γ (.var i) (Ty.shiftN (i + 1) A₀) d
  /-- Erased crystal: zero context, `d⁺ = 0`, degree `⟨0, d⁻⟩`. -/
  | varZero (Γ : Ctx) (i : Nat) (A₀ : Ty) (d : Bidegree) :
      Ctx.WF Γ →
      Ctx.isZero Γ →
      Ctx.Lookup Γ i A₀ d →
      d.pos = 0 →
      DHasType Mode.erased Γ (.var i) (Ty.shiftN (i + 1) A₀) ⟨0, d.neg⟩
  /-- Unused binder. `B` is scoped in `Γ`; the result type is shifted. -/
  | weaken0 (μ : Mode) (Γ : Ctx) (B : Ty) (dB : Bidegree) (t t' : Term) (A : Ty)
      (d : Bidegree) :
      Ty.Scoped Γ.length B →
      DHasType μ Γ t A d →
      t' = Term.shift 0 t →
      DHasType μ (⟨0, B, dB⟩ :: Γ) t' (Ty.shift 0 A) d
  | tick (μ : Mode) (Γ : Ctx) (t : Term) (A : Ty) (d : Bidegree) (Δ : Nat) :
      DHasType μ Γ t A d →
      DHasType μ Γ (.tick Δ t) A ⟨d.pos, d.neg + Δ⟩
  /-- Body at `d₂ + r·d₁`. A positive `d₁⁺` forbids the bound variable in `B`. -/
  | lam (μ : Mode) (Γ : Ctx) (r : Nat) (A B : Ty) (t : Term) (d₁ d₂ : Bidegree) :
      Ty.Scoped Γ.length A →
      DHasType μ (⟨r, A, d₁⟩ :: Γ) t B (d₂ + r * d₁) →
      (1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) →
      DHasType μ Γ (.lam r d₁ A t) (.pi r d₁ A B) d₂
  /-- Argument at `shift Δ d₁`. Conclusion type is `B[a/0]`. -/
  | app (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (r : Nat) (A B : Ty) (f a : Term)
      (d₁ d₂ : Bidegree) (Δ : Nat) :
      DHasType μ Γ₁ f (.pi r d₁ A B) d₂ →
      DHasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δ d₁) →
      CtxAddMul Γ₁ Γ₂ Γ r →
      (r = 0 → Ctx.isZero Γ₂) →
      Δ ≤ d₁.pos →
      (1 ≤ d₁.pos → ¬ Ty.Occurs 0 B) →
      DHasType μ Γ (.app r (Bidegree.shift Δ d₁) f a) (Ty.subst0 a B)
        (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos)
  | pair (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (a b : Term) (d₁ d₂ : Bidegree) :
      DHasType μ Γ₁ a A d₁ →
      DHasType μ Γ₂ b B d₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.pair a b) (.tensor A B) (d₁ + d₂)
  /--
  Non-dependent tensor eliminator. `A` and `B` are both scoped in `Γ₂`:
  the tensor `A ⊗ B` does not depend on a bound variable. The inner binder
  sits under `x : A`, so its stored type is `Ty.shift 0 B`. For a closed `B`,
  `Ty.shift 0 B = B`. The body is typed at `shiftN 2 C`, and `C` is scoped in `Γ`.
  -/
  | letPair (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B C : Ty) (u v : Term)
      (dx dy dv : Bidegree) :
      Ty.Scoped Γ₂.length A →
      Ty.Scoped Γ₂.length B →
      DHasType μ Γ₁ u (.tensor A B) (dx + dy) →
      DHasType μ (⟨1, Ty.shift 0 B, dy⟩ :: ⟨1, A, dx⟩ :: Γ₂) v (Ty.shiftN 2 C)
        (dv + dx + dy) →
      CtxAdd Γ₁ Γ₂ Γ →
      Ty.Scoped Γ.length C →
      DHasType μ Γ (.letPair u v) C (dx + dy + dv + Bidegree.onePos)
  | iLam (μ : Mode) (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 : Term) (d : Bidegree) :
      Δ ≤ d.pos →
      Ty.Scoped Γ.length A →
      DHasType μ Γ t0 A d →
      DHasType μ Γ t1 A (Bidegree.shift Δ d) →
      RedWitness t0 d t1 (Bidegree.shift Δ d) Δ →
      DHasType μ Γ (.iLam Δ t0 t1) (.iPath Δ A t0 t1) d
  | iApp0 (μ : Mode) (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 e : Term) (d : Bidegree) :
      DHasType μ Γ e (.iPath Δ A t0 t1) d →
      DHasType μ Γ (.iApp0 e) A (d + Bidegree.onePos)
  | iApp1 (μ : Mode) (Γ : Ctx) (Δ : Nat) (A : Ty) (t0 t1 e : Term) (d : Bidegree) :
      Δ ≤ d.pos →
      DHasType μ Γ e (.iPath Δ A t0 t1) d →
      DHasType μ Γ (.iApp1 e) A (Bidegree.shift Δ d + Bidegree.onePos)
  /-- Transport in a family over the endpoint. -/
  | transport (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (p q phi u : Term)
      (dp dq : Nat) (bdφ bdu : Bidegree) :
      Ty.Scoped (Γ.length + 1) B →
      DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
      DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ →
      dp ≤ dq →
      DHasType μ Γ₁ phi (.hom 1 A p q) bdφ →
      DHasType μ Γ₂ u (Ty.subst0 p B) bdu →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.transport phi u) (Ty.subst0 q B)
        (bdφ + bdu + Bidegree.onePos)
  /--
  Directed path induction with a motive over the endpoint and cell. The motive may
  mention the cell variable only for a neutral cell (`bdφ = ⟨0,0⟩`). A tick spine
  `tick^m (refl k p)` sits at `⟨0, m⟩`, and `P[p, tick^m (refl k p)]` is not
  `P[p, refl k p]`, so a crystal guard (`bdφ⁺ = 0`) is too weak for `dirJ_refl_tick`.
  -/
  | dirJ (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A P : Ty) (p q d phi : Term)
      (dp dq : Nat) (bdd bdφ : Bidegree) :
      1 ≤ k →
      Ty.Scoped (Γ.length + 2) P →
      DHasType Mode.erased (Ctx.zeroCtx Γ) p A ⟨0, dp⟩ →
      DHasType Mode.erased (Ctx.zeroCtx Γ) q A ⟨0, dq⟩ →
      dp ≤ dq →
      DHasType μ Γ₁ d (Ty.subst2 p (.refl k p) P) bdd →
      DHasType μ Γ₂ phi (.hom k A p q) bdφ →
      CtxAdd Γ₁ Γ₂ Γ →
      (bdφ ≠ ⟨0, 0⟩ → ¬ Ty.Occurs 0 P) →
      DHasType μ Γ (.dirJ P d phi) (Ty.subst2 q phi P)
        (bdd + bdφ + Bidegree.onePos)
  /-- Cell generator with open carrier and endpoints. -/
  | cell (μ : Mode) (Γ : Ctx) (k : Nat) (A : Ty) (p q : Term) (dp dq dneg : Nat) :
      1 ≤ k →
      Ty.Scoped Γ.length A →
      DHasType Mode.erased Γ p A ⟨0, dp⟩ →
      DHasType Mode.erased Γ q A ⟨0, dq⟩ →
      Ctx.isZero Γ →
      deltaMin k ≤ dneg →
      dp + deltaMin k ≤ dq →
      DHasType μ Γ (.cell k A p q dneg) (.hom k A p q) ⟨0, dneg⟩
  /-- Reflexivity cell in a zero context. -/
  | refl (μ : Mode) (Γ : Ctx) (k : Nat) (A : Ty) (p : Term) (dp : Nat) :
      1 ≤ k →
      Ty.Scoped Γ.length A →
      DHasType Mode.erased Γ p A ⟨0, dp⟩ →
      Ctx.isZero Γ →
      DHasType μ Γ (.refl k p) (.hom k A p p) ⟨0, 0⟩
  | comp (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A : Ty) (p q w phi1 phi2 : Term)
      (bd₁ bd₂ : Bidegree) :
      1 ≤ k →
      DHasType μ Γ₁ phi1 (.hom k A p q) bd₁ →
      DHasType μ Γ₂ phi2 (.hom k A q w) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.comp k phi1 phi2) (.hom k A p w)
        (bd₁ + bd₂ + Bidegree.onePos)
  | inv (μ : Mode) (Γ : Ctx) (k : Nat) (A : Ty) (p q phi : Term) (bd : Bidegree) :
      4 ≤ k →
      Ctx.isZero Γ →
      DHasType μ Γ phi (.hom k A p q) bd →
      DHasType μ Γ (.inv k phi) (.hom k A q p) bd
  | whiskerL (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A : Ty) (p q w f alpha : Term)
      (bdF bdA : Bidegree) :
      DHasType μ Γ₁ f (.hom k A p q) bdF →
      DHasType μ Γ₂ alpha (.hom (k + 1) A q w) bdA →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.whiskerL k f alpha) (.hom (k + 1) A p w)
        (bdF + bdA + Bidegree.onePos)
  | whiskerR (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (k : Nat) (A : Ty) (p q w alpha f : Term)
      (bdA bdF : Bidegree) :
      DHasType μ Γ₁ alpha (.hom (k + 1) A p q) bdA →
      DHasType μ Γ₂ f (.hom k A q w) bdF →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.whiskerR k alpha f) (.hom (k + 1) A p w)
        (bdA + bdF + Bidegree.onePos)
  | hcomp2 (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (p1 q1 p2 q2 alpha psi : Term)
      (bd₁ bd₂ : Bidegree) :
      DHasType μ Γ₁ alpha (.hom 2 A p1 q1) bd₁ →
      DHasType μ Γ₂ psi (.hom 2 B p2 q2) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.hcomp2 alpha psi)
        (.hom 2 (.tensor A B) (.pair p1 p2) (.pair q1 q2)) (bd₁ + bd₂)
  | assocCell (μ : Mode) (Γ₁ Γ₂ Γ₃ Γ₁₂ Γ : Ctx) (k : Nat) (A : Ty)
      (p1 p2 p3 p4 phi1 phi2 phi3 : Term) (bd1 bd2 bd3 : Bidegree) :
      DHasType μ Γ₁ phi1 (.hom k A p1 p2) bd1 →
      DHasType μ Γ₂ phi2 (.hom k A p2 p3) bd2 →
      DHasType μ Γ₃ phi3 (.hom k A p3 p4) bd3 →
      CtxAdd Γ₁ Γ₂ Γ₁₂ →
      CtxAdd Γ₁₂ Γ₃ Γ →
      DHasType μ Γ (.assocCell k phi1 phi2 phi3) (.hom (k + 1) A p1 p4)
        (bd1 + bd2 + bd3 + ⟨2, 0⟩)
  | interchangeCell (μ : Mode) (Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ : Ctx) (A B : Ty)
      (p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 : Term)
      (bda1 bda2 bdb1 bdb2 : Bidegree) :
      DHasType μ Γ₁ a1 (.hom 2 A p1 q1) bda1 →
      DHasType μ Γ₂ a2 (.hom 2 A q1 w1) bda2 →
      DHasType μ Γ₃ b1 (.hom 2 B p2 q2) bdb1 →
      DHasType μ Γ₄ b2 (.hom 2 B q2 w2) bdb2 →
      CtxAdd Γ₁ Γ₂ Γ₁₂ →
      CtxAdd Γ₁₂ Γ₃ Γ₁₂₃ →
      CtxAdd Γ₁₂₃ Γ₄ Γ →
      DHasType μ Γ (.interchangeCell a1 a2 b1 b2)
        (.hom 3 (.tensor A B) (.pair p1 p2) (.pair w1 w2))
        (bda1 + bda2 + bdb1 + bdb2 + ⟨2, 0⟩)
  | pentagonCell (μ : Mode) (Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ : Ctx) (k : Nat) (A : Ty)
      (p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 : Term) (bd1 bd2 bd3 bd4 : Bidegree) :
      DHasType μ Γ₁ phi1 (.hom k A p1 p2) bd1 →
      DHasType μ Γ₂ phi2 (.hom k A p2 p3) bd2 →
      DHasType μ Γ₃ phi3 (.hom k A p3 p4) bd3 →
      DHasType μ Γ₄ phi4 (.hom k A p4 p5) bd4 →
      CtxAdd Γ₁ Γ₂ Γ₁₂ →
      CtxAdd Γ₁₂ Γ₃ Γ₁₂₃ →
      CtxAdd Γ₁₂₃ Γ₄ Γ →
      DHasType μ Γ (.pentagonCell k phi1 phi2 phi3 phi4) (.hom (k + 2) A p1 p5)
        (bd1 + bd2 + bd3 + bd4 + ⟨3, 0⟩)
  | diamond3 (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A : Ty) (p q sL sR : Term)
      (bd₁ bd₂ : Bidegree) :
      DHasType μ Γ₁ sL (.hom 3 A p q) bd₁ →
      DHasType μ Γ₂ sR (.hom 3 A p q) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.diamond3 sL sR) (.hom 4 A p q) (bd₁ + bd₂)
  | zamolodchikovCell (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A : Ty) (p q sL sR : Term)
      (bd₁ bd₂ : Bidegree) :
      DHasType μ Γ₁ sL (.hom 3 A p q) bd₁ →
      DHasType μ Γ₂ sR (.hom 3 A p q) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.zamolodchikovCell sL sR) (.hom 4 A p q) (bd₁ + bd₂)
  | graySwap (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (A B : Ty) (p1 q1 p2 q2 psi1 psi2 : Term)
      (bd₁ bd₂ : Bidegree) :
      DHasType μ Γ₁ psi1 (.hom 2 A p1 q1) bd₁ →
      DHasType μ Γ₂ psi2 (.hom 2 B p2 q2) bd₂ →
      CtxAdd Γ₁ Γ₂ Γ →
      DHasType μ Γ (.graySwap psi1 psi2)
        (.hom 3 (.tensor A B) (.pair p1 p2) (.pair q1 q2)) (bd₁ + bd₂)

/-- Replay a derivation in erased mode. -/
theorem DHasType.toErased {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t A d) : DHasType Mode.erased Γ t A d := by
  induction ht with
  | const _ ℓ dc => exact DHasType.const Mode.erased ℓ dc
  | var _ Γ i A d hWF hv => exact DHasType.var Mode.erased Γ i A d hWF hv
  | varZero Γ i A d hWF hz hlk hd0 =>
      exact DHasType.varZero Γ i A d hWF hz hlk hd0
  | weaken0 _ Γ B dB t t' A d hB _ heq ih =>
      exact DHasType.weaken0 Mode.erased Γ B dB t t' A d hB ih heq
  | tick _ Γ t A d Δ _ ih => exact DHasType.tick Mode.erased Γ t A d Δ ih
  | lam _ Γ r A B t d₁ d₂ hA _ hguard ih =>
      exact DHasType.lam Mode.erased Γ r A B t d₁ d₂ hA ih hguard
  | app _ Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ _ _ hadd hz hΔ hguard ihf iha =>
      have iha' : DHasType (piArgMode Mode.erased r) Γ₂ a A (Bidegree.shift Δ d₁) := by
        simpa [piArgMode_erased] using iha
      exact DHasType.app Mode.erased Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ ihf iha' hadd hz hΔ hguard
  | pair _ Γ₁ Γ₂ Γ A B a b d₁ d₂ _ _ hadd iha ihb =>
      exact DHasType.pair Mode.erased Γ₁ Γ₂ Γ A B a b d₁ d₂ iha ihb hadd
  | letPair _ Γ₁ Γ₂ Γ A B C u v dx dy dv hA hB _ _ hadd hC ihu ihv =>
      exact DHasType.letPair Mode.erased Γ₁ Γ₂ Γ A B C u v dx dy dv hA hB ihu ihv hadd hC
  | iLam _ Γ Δ A t0 t1 d hΔ hA _ _ hw ih0 ih1 =>
      exact DHasType.iLam Mode.erased Γ Δ A t0 t1 d hΔ hA ih0 ih1 hw
  | iApp0 _ Γ Δ A t0 t1 e d _ ih =>
      exact DHasType.iApp0 Mode.erased Γ Δ A t0 t1 e d ih
  | iApp1 _ Γ Δ A t0 t1 e d hΔ _ ih =>
      exact DHasType.iApp1 Mode.erased Γ Δ A t0 t1 e d hΔ ih
  | transport _ Γ₁ Γ₂ Γ A B p q phi u dp dq bdφ bdu hB _ _ hpq _ _ hadd
      ihp ihq ihφ ihu =>
      exact DHasType.transport Mode.erased Γ₁ Γ₂ Γ A B p q phi u dp dq bdφ bdu
        hB ihp ihq hpq ihφ ihu hadd
  | dirJ _ Γ₁ Γ₂ Γ k A P p q d phi dp dq bdd bdφ hk hP _ _ hpq _ _ hadd hguard
      ihp ihq ihd ihφ =>
      exact DHasType.dirJ Mode.erased Γ₁ Γ₂ Γ k A P p q d phi dp dq bdd bdφ
        hk hP ihp ihq hpq ihd ihφ hadd hguard
  | cell _ Γ k A p q dp dq dneg hk hA _ _ hz hfloor hpol ihp ihq =>
      exact DHasType.cell Mode.erased Γ k A p q dp dq dneg hk hA ihp ihq hz hfloor hpol
  | refl _ Γ k A p dp hk hA _ hz ih =>
      exact DHasType.refl Mode.erased Γ k A p dp hk hA ih hz
  | comp _ Γ₁ Γ₂ Γ k A p q w phi1 phi2 bd₁ bd₂ hk _ _ hadd ih1 ih2 =>
      exact DHasType.comp Mode.erased Γ₁ Γ₂ Γ k A p q w phi1 phi2 bd₁ bd₂
        hk ih1 ih2 hadd
  | inv _ Γ k A p q phi bd hk hz _ ih =>
      exact DHasType.inv Mode.erased Γ k A p q phi bd hk hz ih
  | whiskerL _ Γ₁ Γ₂ Γ k A p q w f alpha bdF bdA _ _ hadd ih1 ih2 =>
      exact DHasType.whiskerL Mode.erased Γ₁ Γ₂ Γ k A p q w f alpha bdF bdA
        ih1 ih2 hadd
  | whiskerR _ Γ₁ Γ₂ Γ k A p q w alpha f bdA bdF _ _ hadd ih1 ih2 =>
      exact DHasType.whiskerR Mode.erased Γ₁ Γ₂ Γ k A p q w alpha f bdA bdF
        ih1 ih2 hadd
  | hcomp2 _ Γ₁ Γ₂ Γ A B p1 q1 p2 q2 alpha psi bd₁ bd₂ _ _ hadd ih1 ih2 =>
      exact DHasType.hcomp2 Mode.erased Γ₁ Γ₂ Γ A B p1 q1 p2 q2 alpha psi bd₁ bd₂
        ih1 ih2 hadd
  | assocCell _ Γ₁ Γ₂ Γ₃ Γ₁₂ Γ k A p1 p2 p3 p4 phi1 phi2 phi3 bd1 bd2 bd3
      _ _ _ h12 h123 ih1 ih2 ih3 =>
      exact DHasType.assocCell Mode.erased Γ₁ Γ₂ Γ₃ Γ₁₂ Γ k A p1 p2 p3 p4
        phi1 phi2 phi3 bd1 bd2 bd3 ih1 ih2 ih3 h12 h123
  | interchangeCell _ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B p1 q1 w1 p2 q2 w2 a1 a2 b1 b2
      bda1 bda2 bdb1 bdb2 _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      exact DHasType.interchangeCell Mode.erased Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ A B
        p1 q1 w1 p2 q2 w2 a1 a2 b1 b2 bda1 bda2 bdb1 bdb2
        ih1 ih2 ih3 ih4 h12 h123 h4
  | pentagonCell _ Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ k A p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4
      bd1 bd2 bd3 bd4 _ _ _ _ h12 h123 h4 ih1 ih2 ih3 ih4 =>
      exact DHasType.pentagonCell Mode.erased Γ₁ Γ₂ Γ₃ Γ₄ Γ₁₂ Γ₁₂₃ Γ k A
        p1 p2 p3 p4 p5 phi1 phi2 phi3 phi4 bd1 bd2 bd3 bd4
        ih1 ih2 ih3 ih4 h12 h123 h4
  | diamond3 _ Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ _ _ hadd ih1 ih2 =>
      exact DHasType.diamond3 Mode.erased Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ ih1 ih2 hadd
  | zamolodchikovCell _ Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂ _ _ hadd ih1 ih2 =>
      exact DHasType.zamolodchikovCell Mode.erased Γ₁ Γ₂ Γ A p q sL sR bd₁ bd₂
        ih1 ih2 hadd
  | graySwap _ Γ₁ Γ₂ Γ A B p1 q1 p2 q2 psi1 psi2 bd₁ bd₂ _ _ hadd ih1 ih2 =>
      exact DHasType.graySwap Mode.erased Γ₁ Γ₂ Γ A B p1 q1 p2 q2 psi1 psi2 bd₁ bd₂
        ih1 ih2 hadd

namespace Ctx

/-- Every multiplicity in the telescope is zero. -/
def AllZeroMult : Ctx → Prop
  | [] => True
  | e :: Γ => e.r = 0 ∧ AllZeroMult Γ

theorem wf_of_shape {Γ Γ' : Ctx} (h : WF Γ) (hs : shape Γ' = shape Γ) : WF Γ' := by
  induction Γ generalizing Γ' with
  | nil =>
      cases Γ' with
      | nil => trivial
      | cons _ _ => simp [shape_nil, shape_cons] at hs
  | cons e Γ ih =>
      cases Γ' with
      | nil => simp [shape_nil, shape_cons] at hs
      | cons e' Γ' =>
          simp only [shape_cons, List.cons.injEq, Prod.mk.injEq] at hs
          have hlen : Γ'.length = Γ.length := by
            simpa [shape_length] using congrArg List.length hs.2
          exact ⟨hlen ▸ (hs.1.1.symm ▸ h.1), ih h.2 hs.2⟩

theorem wf_of_closed {Γ : Ctx} (h : Closed Γ) : WF Γ := by
  induction Γ with
  | nil => trivial
  | cons e Γ ih =>
      exact ⟨Ty.scoped_mono e.A (Nat.zero_le _) (Ty.closed_imp_scoped0 (Closed.head h)),
        ih (Closed.tail h)⟩

end Ctx

/-- A derivable context is well-formed. Only `weaken0` and `lam` extend it, and both carry `Ty.Scoped`. -/
theorem DHasType.ctx_wf {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t A d) : Ctx.WF Γ := by
  induction ht with
  | const => trivial
  | var _ _ _ _ _ hWF _ => exact hWF
  | varZero _ _ _ _ hWF _ _ _ => exact hWF
  | weaken0 _ _ _ _ _ _ _ _ hB _ _ ih => exact ⟨hB, ih⟩
  | tick _ _ _ _ _ _ _ ih => exact ih
  | lam _ _ _ _ _ _ _ _ _ _ _ ih => exact ih.2
  | app _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd _ _ _ ihf _ =>
      exact Ctx.wf_of_shape ihf (CtxAddU.shape_eq (CtxAddMul.iff.mp hadd)).2.symm
  | pair _ _ _ _ _ _ _ _ _ _ _ _ hadd iha _ =>
      exact Ctx.wf_of_shape iha (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | letPair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd _ ihu _ =>
      exact Ctx.wf_of_shape ihu (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | iLam _ _ _ _ _ _ _ _ _ _ _ _ ih _ => exact ih
  | iApp0 _ _ _ _ _ _ _ _ _ ih => exact ih
  | iApp1 _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd _ _ ihφ _ =>
      exact Ctx.wf_of_shape ihφ (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | dirJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd _ _ _ ihd _ =>
      exact Ctx.wf_of_shape ihd (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp _ => exact ihp
  | refl _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | inv _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | whiskerL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | whiskerR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | hcomp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | assocCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h12 h123 ih1 _ _ =>
      have hw12 := Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp h12)).2.symm
      exact Ctx.wf_of_shape hw12 (CtxAddU.shape_eq (CtxAdd.iff.mp h123)).2.symm
  | interchangeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ h12 h123 h4 ih1 _ _ _ =>
      have hw12 := Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp h12)).2.symm
      have hw123 := Ctx.wf_of_shape hw12 (CtxAddU.shape_eq (CtxAdd.iff.mp h123)).2.symm
      exact Ctx.wf_of_shape hw123 (CtxAddU.shape_eq (CtxAdd.iff.mp h4)).2.symm
  | pentagonCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ h12 h123 h4 ih1 _ _ _ =>
      have hw12 := Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp h12)).2.symm
      have hw123 := Ctx.wf_of_shape hw12 (CtxAddU.shape_eq (CtxAdd.iff.mp h123)).2.symm
      exact Ctx.wf_of_shape hw123 (CtxAddU.shape_eq (CtxAdd.iff.mp h4)).2.symm
  | diamond3 _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | zamolodchikovCell _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm
  | graySwap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hadd ih1 _ =>
      exact Ctx.wf_of_shape ih1 (CtxAddU.shape_eq (CtxAdd.iff.mp hadd)).2.symm

/-- Runtime crystal in an already-zero context, replayed in erased mode. -/
theorem DHasType.eraseVal {Γ : Ctx} {t : Term} {A : Ty} {dneg : Nat}
    (ht : DHasType Mode.runtime Γ t A ⟨0, dneg⟩) (hz : Ctx.isZero Γ) :
    DHasType Mode.erased (Ctx.zeroCtx Γ) t A ⟨0, dneg⟩ := by
  have hΓ : Ctx.zeroCtx Γ = Γ := Ctx.zeroify_eq_of_isZero hz
  rw [hΓ]
  exact ht.toErased

/-- Without `iApp1` (none of these terms have it), the degree is a residual plus the context dot. -/
theorem DHasType.degree_additive {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {D : Bidegree}
    (ht : DHasType μ Γ t A D) (hn : Term.noIApp1 t) :
    ∃ dres, D = dres + Ctx.dot Γ := by
  induction ht with
  | const _ _ dc =>
      exact ⟨⟨0, dc⟩, by simp [Ctx.dot_nil, Bidegree.add_zero]⟩
  | var _ _ _ _ _ _ hv =>
      refine ⟨0, ?_⟩
      rw [Bidegree.zero_add, Ctx.VarAt.dot_eq hv]
  | varZero _ _ _ d _ hz _ _ =>
      refine ⟨⟨0, d.neg⟩, ?_⟩
      simp [Ctx.isZero_dot hz, Bidegree.add_zero]
  | weaken0 _ _ _ _ t _ _ d _ _ heq ih =>
      have hn' : Term.noIApp1 t :=
        Term.noIApp1.of_shift t 0 (by simpa [heq] using hn)
      obtain ⟨dres, hd⟩ := ih hn'
      refine ⟨dres, ?_⟩
      simpa [Ctx.dot_cons, Bidegree.smul_zero_left, Bidegree.zero_add] using hd
  | tick _ _ t _ d Δ _ ih =>
      obtain ⟨dres, hd⟩ := ih (by simpa [Term.noIApp1] using hn)
      refine ⟨⟨dres.pos, dres.neg + Δ⟩, ?_⟩
      rw [hd]
      cases dres
      apply Bidegree.ext
      · simp [Bidegree.add_def]
      · simp only [Bidegree.add_def]; omega
  | lam _ Γ r _ _ _ d₁ d₂ _ _ _ ih =>
      obtain ⟨dres, hd⟩ := ih (by simpa [Term.noIApp1] using hn)
      have hd' : d₂ + r * d₁ = (dres + Ctx.dot Γ) + r * d₁ := by
        have h := hd
        simp only [Ctx.dot_cons] at h
        calc
          d₂ + r * d₁ = dres + (r * d₁ + Ctx.dot Γ) := h
          _ = dres + r * d₁ + Ctx.dot Γ := by
            simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
          _ = (dres + Ctx.dot Γ) + r * d₁ := by
            simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
      exact ⟨dres, Bidegree.add_right_cancel hd'⟩
  | app _ Γ₁ Γ₂ Γ r _ _ f a _ d₂ _ _ _ hadd hz _ _ ihf iha =>
      have hn' : Term.noIApp1 f ∧ Term.noIApp1 a := by simpa [Term.noIApp1] using hn
      obtain ⟨df, hdf⟩ := ihf hn'.1
      obtain ⟨da, hda⟩ := iha hn'.2
      have hdot := CtxAddU.dot_eq (CtxAddMul.iff.mp hadd)
      by_cases hr : r = 0
      · subst hr
        have hdot2 : Ctx.dot Γ₂ = 0 := Ctx.isZero_dot (hz rfl)
        refine ⟨df + da + Bidegree.onePos, ?_⟩
        simp only [rhat_zero, Bidegree.smul_one, hdot, hdot2, Bidegree.smul_zero_left,
          Bidegree.add_zero, Bidegree.zero_add, hdf, hda, Bidegree.add_assoc,
          Bidegree.add_left_comm, Bidegree.add_comm]
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
        have hrhat : rhat r = r := rhat_of_pos hr1
        refine ⟨df + r * da + Bidegree.onePos, ?_⟩
        simp only [hrhat, hdot, hdf, hda, Bidegree.smul_add, Bidegree.add_assoc,
          Bidegree.add_left_comm, Bidegree.add_comm]
  | pair _ Γ₁ Γ₂ Γ _ _ a b _ _ _ _ hadd iha ihb =>
      have hn' : Term.noIApp1 a ∧ Term.noIApp1 b := by simpa [Term.noIApp1] using hn
      obtain ⟨da, ha⟩ := iha hn'.1
      obtain ⟨db, hb⟩ := ihb hn'.2
      refine ⟨da + db, ?_⟩
      simp only [CtxAdd.dot_eq hadd, ha, hb, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | letPair _ Γ₁ Γ₂ Γ _ _ _ u v dx dy dv _ _ _ _ hadd _ ihu ihv =>
      have hn' : Term.noIApp1 u ∧ Term.noIApp1 v := by simpa [Term.noIApp1] using hn
      obtain ⟨du, hu⟩ := ihu hn'.1
      obtain ⟨dresv, hv⟩ := ihv hn'.2
      have hdv : dv = dresv + Ctx.dot Γ₂ := by
        simp only [Ctx.dot_cons, Bidegree.smul_one] at hv
        have hvEq : dv + (dx + dy) = (dresv + Ctx.dot Γ₂) + (dx + dy) := by
          calc
            dv + (dx + dy) = dv + dx + dy := by simp [Bidegree.add_assoc]
            _ = dresv + (dy + (dx + Ctx.dot Γ₂)) := hv
            _ = (dresv + Ctx.dot Γ₂) + (dx + dy) := by
              simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
        exact Bidegree.add_right_cancel hvEq
      refine ⟨du + dresv + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, hu, hdv, Bidegree.add_assoc,
        Bidegree.add_left_comm, Bidegree.add_comm]
  | iLam _ _ _ _ t0 t1 _ _ _ _ _ _ ih0 _ =>
      have hn' : Term.noIApp1 t0 ∧ Term.noIApp1 t1 := by simpa [Term.noIApp1] using hn
      obtain ⟨dres, hd⟩ := ih0 hn'.1
      exact ⟨dres, hd⟩
  | iApp0 _ _ _ _ _ _ _ _ _ ih =>
      obtain ⟨dres, hd⟩ := ih (by simpa [Term.noIApp1] using hn)
      refine ⟨dres + Bidegree.onePos, ?_⟩
      rw [hd]
      simp [Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | iApp1 _ _ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (by simpa [Term.noIApp1] using hn)
  | transport _ _ _ _ _ _ _ _ phi u _ _ _ _ _ _ _ _ _ _ hadd _ _ ihφ ihu =>
      have hn' : Term.noIApp1 phi ∧ Term.noIApp1 u := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ihφ hn'.1
      obtain ⟨d2, h2⟩ := ihu hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | dirJ _ _ _ _ _ _ _ _ _ d phi _ _ _ _ _ _ _ _ _ _ _ hadd _ _ _ ihd ihφ =>
      have hn' : Term.noIApp1 d ∧ Term.noIApp1 phi := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ihd hn'.1
      obtain ⟨d2, h2⟩ := ihφ hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | cell _ Γ _ _ _ _ _ _ dneg _ _ _ _ hz _ _ _ _ =>
      refine ⟨⟨0, dneg⟩, ?_⟩
      simp [Ctx.isZero_dot hz, Bidegree.add_zero]
  | refl _ Γ _ _ _ _ _ _ _ hz _ =>
      refine ⟨0, ?_⟩
      rw [Ctx.isZero_dot hz, Bidegree.zero_add]
      rfl
  | comp _ _ _ _ _ _ _ _ _ phi1 phi2 _ _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | inv _ _ _ _ _ _ phi _ _ _ _ ih =>
      exact ih (by simpa [Term.noIApp1] using hn)
  | whiskerL _ _ _ _ _ _ _ _ _ f alpha _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 f ∧ Term.noIApp1 alpha := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | whiskerR _ _ _ _ _ _ _ _ _ alpha f _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 alpha ∧ Term.noIApp1 f := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2 + Bidegree.onePos, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | hcomp2 _ _ _ _ _ _ _ _ _ _ alpha psi _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 alpha ∧ Term.noIApp1 psi := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | assocCell _ _ _ _ _ _ _ _ _ _ _ _ phi1 phi2 phi3 _ _ _ _ _ _ h12 h123 ih1 ih2 ih3 =>
      have hn' : Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 ∧ Term.noIApp1 phi3 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2.1
      obtain ⟨d3, h3⟩ := ih3 hn'.2.2
      refine ⟨d1 + d2 + d3 + ⟨2, 0⟩, ?_⟩
      simp only [CtxAdd.dot_eq h12, CtxAdd.dot_eq h123, h1, h2, h3,
        Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | interchangeCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 b1 b2 _ _ _ _
      _ _ _ _ h12 h123 hAdd ih1 ih2 ih3 ih4 =>
      have hn' : Term.noIApp1 a1 ∧ Term.noIApp1 a2 ∧ Term.noIApp1 b1 ∧ Term.noIApp1 b2 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2.1
      obtain ⟨d3, h3⟩ := ih3 hn'.2.2.1
      obtain ⟨d4, h4⟩ := ih4 hn'.2.2.2
      refine ⟨d1 + d2 + d3 + d4 + ⟨2, 0⟩, ?_⟩
      simp only [CtxAdd.dot_eq h12, CtxAdd.dot_eq h123, CtxAdd.dot_eq hAdd, h1, h2, h3, h4,
        Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | pentagonCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ phi1 phi2 phi3 phi4 _ _ _ _
      _ _ _ _ h12 h123 hAdd ih1 ih2 ih3 ih4 =>
      have hn' : Term.noIApp1 phi1 ∧ Term.noIApp1 phi2 ∧ Term.noIApp1 phi3 ∧
          Term.noIApp1 phi4 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2.1
      obtain ⟨d3, h3⟩ := ih3 hn'.2.2.1
      obtain ⟨d4, h4⟩ := ih4 hn'.2.2.2
      refine ⟨d1 + d2 + d3 + d4 + ⟨3, 0⟩, ?_⟩
      simp only [CtxAdd.dot_eq h12, CtxAdd.dot_eq h123, CtxAdd.dot_eq hAdd, h1, h2, h3, h4,
        Bidegree.add_assoc, Bidegree.add_left_comm, Bidegree.add_comm]
  | diamond3 _ _ _ _ _ _ _ sL sR _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 sL ∧ Term.noIApp1 sR := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | zamolodchikovCell _ _ _ _ _ _ _ sL sR _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 sL ∧ Term.noIApp1 sR := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]
  | graySwap _ _ _ _ _ _ _ _ _ _ psi1 psi2 _ _ _ _ hadd ih1 ih2 =>
      have hn' : Term.noIApp1 psi1 ∧ Term.noIApp1 psi2 := by
        simpa [Term.noIApp1] using hn
      obtain ⟨d1, h1⟩ := ih1 hn'.1
      obtain ⟨d2, h2⟩ := ih2 hn'.2
      refine ⟨d1 + d2, ?_⟩
      simp only [CtxAdd.dot_eq hadd, h1, h2, Bidegree.add_assoc, Bidegree.add_left_comm,
        Bidegree.add_comm]

/-- One unused binder. This is `weaken0` with the shift index filled in. -/
theorem DHasType.weaken {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t A d) {B : Ty} {dB : Bidegree} (hB : Ty.Scoped Γ.length B) :
    DHasType μ (⟨0, B, dB⟩ :: Γ) (Term.shift 0 t) (Ty.shift 0 A) d :=
  DHasType.weaken0 μ Γ B dB t (Term.shift 0 t) A d hB ht rfl

/-- A constant pushed under one unused declaration. -/
theorem DHasType.const_unused {μ : Mode} (ℓ dc : Nat) (B : Ty) (dB : Bidegree)
    (hB : Ty.Scoped 0 B) :
    DHasType μ [⟨0, B, dB⟩] (.const dc) (.base ℓ) ⟨0, dc⟩ := by
  have h := DHasType.weaken (dB := dB) (DHasType.const μ ℓ dc) hB
  simpa [Term.shift, Ty.shift] using h

/--
Weaken by a zero-multiplicity telescope `Ξ` sitting above `Γ`.
`Ctx.WF (Ξ ++ Γ)` is well-formedness of that telescope over `Γ`.
-/
theorem DHasType.weakenTel {μ : Mode} {Γ : Ctx} {t : Term} {A : Ty} {d : Bidegree}
    (ht : DHasType μ Γ t A d) :
    ∀ {Ξ : Ctx}, Ctx.AllZeroMult Ξ → Ctx.WF (Ξ ++ Γ) →
      DHasType μ (Ξ ++ Γ) (Term.shiftN Ξ.length t) (Ty.shiftN Ξ.length A) d := by
  intro Ξ
  induction Ξ with
  | nil =>
      intro _ _
      simpa [List.nil_append, Term.shiftN, Ty.shiftN] using ht
  | cons e Ξ ih =>
      intro hz hWF
      have ih' := ih hz.2 hWF.2
      have hB : Ty.Scoped (Ξ ++ Γ).length e.A := hWF.1
      have hw := DHasType.weaken (dB := e.d) ih' hB
      have hr : e.r = 0 := hz.1
      cases e with
      | mk r Av dv =>
          simp only at hr
          subst hr
          simpa [List.cons_append, Term.shiftN_succ, Ty.shiftN_succ] using hw

/-! ## Where closed types make the two judgments agree

`HasType` still has the closed fragment (cells, transport, `dirJ`) and `conv`,
so a derivation cannot be inverted down to `var` just from the term `.var i`.
The lemmas below rebuild the shared conclusion from the same premises.
`shiftN` on a closed type is the identity, and `subst0` on a closed codomain is
the identity, so the dependent rules specialise to the closed ones.
A full `HasType → DHasType` translation is not stated: `HasType.lam` does not
record `Ty.Closed B`, and the non-core rules are not in this inductive.
-/

theorem Ty.shiftN_of_closed {A : Ty} (h : Ty.Closed A) : ∀ m, Ty.shiftN m A = A
  | 0 => rfl
  | m + 1 => by simp [Ty.shiftN_succ, Ty.shiftN_of_closed h m, Ty.shift_closed h]

/-- Closed stored type: `DHasType.var` concludes the same `A` as `HasType.var`. -/
theorem DHasType.var_closed {μ : Mode} {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (hA : Ty.Closed A) (hWF : Ctx.WF Γ) (hv : Ctx.VarAt Γ i A d) :
    DHasType μ Γ (.var i) A d := by
  have hv' := DHasType.var μ Γ i A d hWF hv
  rw [Ty.shiftN_of_closed hA (i + 1)] at hv'
  exact hv'

theorem DHasType.varZero_closed {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (hA : Ty.Closed A) (hWF : Ctx.WF Γ) (hz : Ctx.isZero Γ)
    (hlk : Ctx.Lookup Γ i A d) (hd0 : d.pos = 0) :
    DHasType Mode.erased Γ (.var i) A ⟨0, d.neg⟩ := by
  have hv' := DHasType.varZero Γ i A d hWF hz hlk hd0
  rw [Ty.shiftN_of_closed hA (i + 1)] at hv'
  exact hv'

/-- Same premises as `HasType.var`, plus the well-formedness `DHasType.var` asks for. -/
theorem DHasType.closed_var_agrees {μ : Mode} {Γ : Ctx} {i : Nat} {A : Ty} {d : Bidegree}
    (hA : Ty.Closed A) (hWF : Ctx.WF Γ) (hv : Ctx.VarAt Γ i A d) :
    HasType μ Γ (.var i) A d ∧ DHasType μ Γ (.var i) A d :=
  ⟨HasType.var μ Γ i A d hA hv, DHasType.var_closed hA hWF hv⟩

mutual
theorem Ty.not_occurs_closedAt (A : Ty) {n k : Nat}
    (h : Ty.closedAt n A = true) (hk : n ≤ k) : Ty.occurs k A = false := by
  cases A with
  | univ _ => rfl
  | base _ => rfl
  | pi _ _ A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simpa [Ty.occurs, Ty.not_occurs_closedAt A h.1 hk,
        Ty.not_occurs_closedAt B h.2 (Nat.le_succ_of_le hk), Bool.or_false]
  | tensor A B =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simpa [Ty.occurs, Ty.not_occurs_closedAt A h.1 hk,
        Ty.not_occurs_closedAt B h.2 hk, Bool.or_false]
  | iPath _ A t0 t1 =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simpa [Ty.occurs, Ty.not_occurs_closedAt A h.1.1 hk,
        Term.not_occurs_closedAt t0 h.1.2 hk, Term.not_occurs_closedAt t1 h.2 hk, Bool.or_false]
  | hom _ A p q =>
      simp only [Ty.closedAt, Bool.and_eq_true] at h
      simpa [Ty.occurs, Ty.not_occurs_closedAt A h.1.1 hk,
        Term.not_occurs_closedAt p h.1.2 hk, Term.not_occurs_closedAt q h.2 hk, Bool.or_false]

theorem Term.not_occurs_closedAt (t : Term) {n k : Nat}
    (h : Term.closedAt n t = true) (hk : n ≤ k) : Term.occurs k t = false := by
  cases t with
  | var i =>
      simp only [Term.closedAt, decide_eq_true_eq] at h
      have hne : i ≠ k := by omega
      simp [Term.occurs, hne]
  | const _ => rfl
  | lam _ _ A body =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Ty.not_occurs_closedAt A h.1 hk,
        Term.not_occurs_closedAt body h.2 (Nat.succ_le_succ hk), Bool.or_false]
  | app _ _ f a =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt f h.1 hk,
        Term.not_occurs_closedAt a h.2 hk, Bool.or_false]
  | pair a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | letPair u b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt u h.1 hk,
        Term.not_occurs_closedAt b h.2 (Nat.add_le_add_right hk 2), Bool.or_false]
  | tick _ u =>
      simpa [Term.occurs] using Term.not_occurs_closedAt u (by simpa [Term.closedAt] using h) hk
  | iLam _ t0 t1 =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt t0 h.1 hk,
        Term.not_occurs_closedAt t1 h.2 hk, Bool.or_false]
  | iApp0 e =>
      simpa [Term.occurs] using Term.not_occurs_closedAt e (by simpa [Term.closedAt] using h) hk
  | iApp1 e =>
      simpa [Term.occurs] using Term.not_occurs_closedAt e (by simpa [Term.closedAt] using h) hk
  | cell _ A p q _ =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Ty.not_occurs_closedAt A h.1.1 hk,
        Term.not_occurs_closedAt p h.1.2 hk, Term.not_occurs_closedAt q h.2 hk, Bool.or_false]
  | refl _ p =>
      simpa [Term.occurs] using Term.not_occurs_closedAt p (by simpa [Term.closedAt] using h) hk
  | comp _ a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | inv _ p =>
      simpa [Term.occurs] using Term.not_occurs_closedAt p (by simpa [Term.closedAt] using h) hk
  | whiskerL _ f alpha =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt f h.1 hk,
        Term.not_occurs_closedAt alpha h.2 hk, Bool.or_false]
  | whiskerR _ alpha f =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt alpha h.1 hk,
        Term.not_occurs_closedAt f h.2 hk, Bool.or_false]
  | hcomp2 a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | assocCell _ a b c =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1.1 hk,
        Term.not_occurs_closedAt b h.1.2 hk, Term.not_occurs_closedAt c h.2 hk, Bool.or_false]
  | interchangeCell a b c d =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1.1.1 hk,
        Term.not_occurs_closedAt b h.1.1.2 hk, Term.not_occurs_closedAt c h.1.2 hk,
        Term.not_occurs_closedAt d h.2 hk, Bool.or_false]
  | pentagonCell _ a b c d =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1.1.1 hk,
        Term.not_occurs_closedAt b h.1.1.2 hk, Term.not_occurs_closedAt c h.1.2 hk,
        Term.not_occurs_closedAt d h.2 hk, Bool.or_false]
  | diamond3 a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | zamolodchikovCell a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | graySwap a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | transport a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs, Term.not_occurs_closedAt a h.1 hk,
        Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
  | dirJ P a b =>
      simp only [Term.closedAt, Bool.and_eq_true] at h
      simpa [Term.occurs,
        Ty.not_occurs_closedAt P h.1.1 (Nat.add_le_add_right hk 2),
        Term.not_occurs_closedAt a h.1.2 hk, Term.not_occurs_closedAt b h.2 hk, Bool.or_false]
end

theorem Ty.not_occurs_of_closed {A : Ty} (h : Ty.Closed A) (k : Nat) : ¬ Ty.Occurs k A := by
  simpa [Ty.Occurs, Bool.not_eq_true] using Ty.not_occurs_closedAt A h (Nat.zero_le k)

/-- Closed codomain: `B[a/0] = B`, matching `HasType.app`. -/
theorem DHasType.app_closed (μ : Mode) (Γ₁ Γ₂ Γ : Ctx) (r : Nat) (A B : Ty)
    (f a : Term) (d₁ d₂ : Bidegree) (Δ : Nat)
    (hf : DHasType μ Γ₁ f (.pi r d₁ A B) d₂)
    (ha : DHasType (piArgMode μ r) Γ₂ a A (Bidegree.shift Δ d₁))
    (hadd : CtxAddMul Γ₁ Γ₂ Γ r) (hz : r = 0 → Ctx.isZero Γ₂) (hΔ : Δ ≤ d₁.pos)
    (hB : Ty.Closed B) :
    DHasType μ Γ (.app r (Bidegree.shift Δ d₁) f a) B
      (d₂ + rhat r * Bidegree.shift Δ d₁ + Bidegree.onePos) := by
  have happ := DHasType.app μ Γ₁ Γ₂ Γ r A B f a d₁ d₂ Δ hf ha hadd hz hΔ
    (fun _ => Ty.not_occurs_of_closed hB 0)
  simpa [Ty.subst0, Ty.Closed.subst hB] using happ

/-! ## Sanity derivations -/

section Examples

def Ex.A : Ty := .base 1
def Ex.d00 : Bidegree := ⟨0, 0⟩
def Ex.d01 : Bidegree := ⟨0, 1⟩
def Ex.d11 : Bidegree := ⟨1, 1⟩
def Ex.c : Term := .const 1

theorem Ex.c_typed : DHasType Mode.runtime [] Ex.c Ex.A Ex.d01 :=
  DHasType.const Mode.runtime 1 1

theorem Ex.A_scoped : Ty.Scoped 0 Ex.A := trivial

theorem Ex.var_id :
    DHasType Mode.runtime [⟨1, Ex.A, Ex.d01⟩] (.var 0) Ex.A Ex.d01 :=
  DHasType.var_closed (by rfl : Ty.Closed Ex.A) ⟨trivial, trivial⟩
    (Ctx.VarAt.here_nil Ex.A Ex.d01)

/-- `λ_1 (x : A @ ⟨0,1⟩). x : Π_1^{⟨0,1⟩} A. A`. -/
theorem Ex.lam_id_typed :
    DHasType Mode.runtime [] (.lam 1 Ex.d01 Ex.A (.var 0))
      (.pi 1 Ex.d01 Ex.A Ex.A) Ex.d00 :=
  DHasType.lam Mode.runtime [] 1 Ex.A Ex.A (.var 0) Ex.d01 Ex.d00
    Ex.A_scoped Ex.var_id (fun h => absurd h (by decide : ¬ (1 ≤ Ex.d01.pos)))

/-- Closed identity β, the inner redex of T1. -/
theorem Ex.inner_typed :
    DHasType Mode.runtime [] (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c)
      Ex.A Ex.d11 :=
  DHasType.app_closed Mode.runtime [] [] [] 1 Ex.A Ex.A
    (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c Ex.d01 Ex.d00 0
    Ex.lam_id_typed Ex.c_typed (CtxAddMul.nil 1) (fun h => by omega) (Nat.zero_le _) rfl

def Ex.TA : Ty := .tensor Ex.A Ex.A

theorem Ex.body_xx :
    DHasType Mode.runtime [⟨2, Ex.A, Ex.d11⟩] (.pair (.var 0) (.var 0)) Ex.TA
      (Ex.d11 + Ex.d11) := by
  have hL : DHasType Mode.runtime [⟨1, Ex.A, Ex.d11⟩] (.var 0) Ex.A Ex.d11 :=
    DHasType.var_closed (by rfl : Ty.Closed Ex.A) ⟨trivial, trivial⟩
      (Ctx.VarAt.here_nil Ex.A Ex.d11)
  have hadd : CtxAdd [⟨1, Ex.A, Ex.d11⟩] [⟨1, Ex.A, Ex.d11⟩] [⟨2, Ex.A, Ex.d11⟩] :=
    CtxAdd.cons CtxAdd.nil
  exact DHasType.pair Mode.runtime _ _ _ Ex.A Ex.A (.var 0) (.var 0) Ex.d11 Ex.d11
    hL hL hadd

/-- T1's λ: `λ_2 (x : A @ ⟨1,1⟩). x ⊗ x`. -/
theorem Ex.lam_xx_typed :
    DHasType Mode.runtime [] (.lam 2 Ex.d11 Ex.A (.pair (.var 0) (.var 0)))
      (.pi 2 Ex.d11 Ex.A Ex.TA) Ex.d00 :=
  DHasType.lam Mode.runtime [] 2 Ex.A Ex.TA (.pair (.var 0) (.var 0)) Ex.d11 Ex.d00
    Ex.A_scoped Ex.body_xx (fun _ => by decide)

/-- T1: apply that λ at multiplicity 2 to the identity β. -/
theorem Ex.T1_typed :
    DHasType Mode.runtime []
      (.app 2 Ex.d11 (.lam 2 Ex.d11 Ex.A (.pair (.var 0) (.var 0)))
        (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c))
      Ex.TA (Ex.d00 + rhat 2 * Ex.d11 + Bidegree.onePos) :=
  DHasType.app_closed Mode.runtime [] [] [] 2 Ex.A Ex.TA
    (.lam 2 Ex.d11 Ex.A (.pair (.var 0) (.var 0)))
    (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c)
    Ex.d11 Ex.d00 0 Ex.lam_xx_typed Ex.inner_typed (CtxAddMul.nil 2)
    (fun h => by omega) (Nat.zero_le _) rfl

/-- Codomain `Hom¹(x, x)` is scoped under the Π binder. -/
def Ex.PiHom : Ty :=
  .pi 1 ⟨0, 0⟩ (.base 0) (.hom 1 (.base 0) (.var 0) (.var 0))

theorem Ex.piHom_scoped : Ty.Scoped 0 Ex.PiHom := by
  simp [Ex.PiHom, Ty.Scoped, Term.Scoped]

def Ex.Γf : Ctx := [⟨1, Ex.PiHom, ⟨0, 0⟩⟩]
def Ex.Γa : Ctx := [⟨0, Ex.PiHom, ⟨0, 0⟩⟩]

theorem Ex.f_typed :
    DHasType Mode.runtime Ex.Γf (.var 0) Ex.PiHom ⟨0, 0⟩ := by
  have h := DHasType.var Mode.runtime Ex.Γf 0 Ex.PiHom ⟨0, 0⟩
    ⟨Ex.piHom_scoped, trivial⟩ (Ctx.VarAt.here (A := Ex.PiHom) (d := ⟨0, 0⟩) trivial)
  simpa [Ex.PiHom, Ty.shiftN, Ty.shift, Term.shift] using h

theorem Ex.c0_weak :
    DHasType Mode.runtime Ex.Γa (.const 0) (.base 0) ⟨0, 0⟩ := by
  have hc := DHasType.const Mode.runtime 0 0
  have hw := DHasType.weaken (dB := ⟨0, 0⟩) hc Ex.piHom_scoped
  simpa [Ex.Γa, Term.shift, Ty.shift] using hw

theorem Ex.dep_add :
    CtxAddMul Ex.Γf Ex.Γa Ex.Γf 1 := by
  simpa [CtxAddMul, Ctx.smul_one, Ex.Γf, Ex.Γa] using
    (CtxAdd.cons (r := 1) (s := 0) (A := Ex.PiHom) (d := ⟨0, 0⟩) CtxAdd.nil)

/-- `f : Π_1^{⟨0,0⟩} A. Hom¹(x,x)` applied to `c` yields `Hom¹(c, c)`. -/
theorem Ex.dep_app :
    DHasType Mode.runtime Ex.Γf (.app 1 ⟨0, 0⟩ (.var 0) (.const 0))
      (.hom 1 (.base 0) (.const 0) (.const 0)) Bidegree.onePos := by
  have h := DHasType.app Mode.runtime Ex.Γf Ex.Γa Ex.Γf 1 (.base 0)
      (.hom 1 (.base 0) (.var 0) (.var 0)) (.var 0) (.const 0) ⟨0, 0⟩ ⟨0, 0⟩ 0
      Ex.f_typed Ex.c0_weak Ex.dep_add (fun h => by omega)
      (Nat.zero_le _)
      (fun h => absurd h (by decide : ¬ (1 ≤ (⟨0, 0⟩ : Bidegree).pos)))
  simp [Ty.subst0, Ty.subst, Term.subst, Bidegree.shift, rhat, Bidegree.smul,
    Bidegree.add, Bidegree.onePos] at h
  exact h

theorem Ex.inner_step :
    Step (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c) Ex.d11
      (.tick 1 Ex.c) (Bidegree.shift 1 Ex.d11) := by
  have h := Step.beta 1 Ex.d01 Ex.d01 Ex.A (.var 0) Ex.c Ex.d00
    (by decide)
  rw [Term.subst0_var0] at h
  exact h

theorem Ex.c_tick_typed :
    DHasType Mode.runtime [] (.tick 1 Ex.c) Ex.A (Bidegree.shift 1 Ex.d11) := by
  simpa [Ex.d01, Ex.d11, Bidegree.shift] using
    DHasType.tick Mode.runtime [] Ex.c Ex.A Ex.d01 1 Ex.c_typed

/-- Closed directed path from a β-redex to its migrated result. -/
theorem Ex.iPath1_typed :
    DHasType Mode.runtime []
      (.iLam 1 (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c) (.tick 1 Ex.c))
      (.iPath 1 Ex.A
        (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c) (.tick 1 Ex.c)) Ex.d11 :=
  DHasType.iLam Mode.runtime [] 1 Ex.A
    (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.var 0)) Ex.c) (.tick 1 Ex.c) Ex.d11
    (by decide) Ex.A_scoped Ex.inner_typed Ex.c_tick_typed
    (RedWitness.of_step_shift Ex.inner_step)

def Ex.Γcube : Ctx := [⟨1, Ex.A, Ex.d01⟩]

/-- An open cube whose endpoints are the context variable. -/
theorem Ex.open_iPath_typed :
    DHasType Mode.runtime Ex.Γcube (.iLam 0 (.var 0) (.var 0))
      (.iPath 0 Ex.A (.var 0) (.var 0)) Ex.d01 :=
  DHasType.iLam Mode.runtime Ex.Γcube 0 Ex.A (.var 0) (.var 0) Ex.d01
    (Nat.zero_le _) (by simp [Ex.Γcube, Ex.A, Ty.Scoped]) Ex.var_id Ex.var_id
    (RedWitness.refl (.var 0) Ex.d01)

/-- A Π-codomain containing the bound variable as both cube endpoints. -/
theorem Ex.dep_iPath_lam_typed :
    DHasType Mode.runtime [] (.lam 1 Ex.d01 Ex.A (.iLam 0 (.var 0) (.var 0)))
      (.pi 1 Ex.d01 Ex.A (.iPath 0 Ex.A (.var 0) (.var 0))) Ex.d00 :=
  DHasType.lam Mode.runtime [] 1 Ex.A (.iPath 0 Ex.A (.var 0) (.var 0))
    (.iLam 0 (.var 0) (.var 0)) Ex.d01 Ex.d00 Ex.A_scoped Ex.open_iPath_typed
    (fun h => absurd h (by decide : ¬ (1 ≤ Ex.d01.pos)))

/-- Applying the dependent cube family substitutes the argument into both endpoints. -/
theorem Ex.dep_iPath_app_typed :
    DHasType Mode.runtime []
      (.app 1 Ex.d01 (.lam 1 Ex.d01 Ex.A (.iLam 0 (.var 0) (.var 0))) Ex.c)
      (.iPath 0 Ex.A Ex.c Ex.c) Ex.d11 := by
  have h := DHasType.app Mode.runtime [] [] [] 1 Ex.A
    (.iPath 0 Ex.A (.var 0) (.var 0))
    (.lam 1 Ex.d01 Ex.A (.iLam 0 (.var 0) (.var 0))) Ex.c
    Ex.d01 Ex.d00 0 Ex.dep_iPath_lam_typed Ex.c_typed (CtxAddMul.nil 1)
    (fun h => by omega) (Nat.zero_le _)
    (fun h => absurd h (by decide : ¬ (1 ≤ Ex.d01.pos)))
  simpa [Ex.A, Ty.subst0, Ty.subst, Term.subst, Ex.d00, Ex.d01, Ex.d11, rhat,
    Bidegree.shift, Bidegree.smul_def, Bidegree.add_def, Bidegree.onePos] using h

def Ex.homCell : Term := .cell 1 Ex.A Ex.c (.tick 1 Ex.c) 1

theorem Ex.homCell_typed :
    DHasType Mode.runtime [] Ex.homCell (.hom 1 Ex.A Ex.c (.tick 1 Ex.c)) Ex.d01 :=
  DHasType.cell Mode.runtime [] 1 Ex.A Ex.c (.tick 1 Ex.c) 1 2 1
    (by decide) Ex.A_scoped Ex.c_typed.toErased
    (DHasType.tick Mode.erased [] Ex.c Ex.A Ex.d01 1 Ex.c_typed.toErased)
    trivial (by decide) (by decide)

def Ex.homRefl : Term := .refl 1 Ex.c

theorem Ex.homRefl_typed :
    DHasType Mode.runtime [] Ex.homRefl (.hom 1 Ex.A Ex.c Ex.c) Ex.d00 :=
  DHasType.refl Mode.runtime [] 1 Ex.A Ex.c 1
    (by decide) Ex.A_scoped Ex.c_typed.toErased trivial

theorem Ex.homComp_typed :
    DHasType Mode.runtime [] (.comp 1 Ex.homRefl Ex.homCell)
      (.hom 1 Ex.A Ex.c (.tick 1 Ex.c))
      (Ex.d00 + Ex.d01 + Bidegree.onePos) :=
  DHasType.comp Mode.runtime [] [] [] 1 Ex.A Ex.c Ex.c (.tick 1 Ex.c)
    Ex.homRefl Ex.homCell Ex.d00 Ex.d01 (by decide)
    Ex.homRefl_typed Ex.homCell_typed CtxAdd.nil

def Ex.Γhom0 : Ctx := [⟨0, Ex.A, Ex.d00⟩]

theorem Ex.openEndpoint :
    DHasType Mode.erased Ex.Γhom0 (.var 0) (Ty.shift 0 Ex.A) Ex.d00 :=
  DHasType.varZero Ex.Γhom0 0 Ex.A Ex.d00
    ⟨Ex.A_scoped, trivial⟩ ⟨rfl, trivial⟩ Ctx.Lookup.here rfl

theorem Ex.openHomRefl :
    DHasType Mode.runtime Ex.Γhom0 (.refl 4 (.var 0))
      (.hom 4 (Ty.shift 0 Ex.A) (.var 0) (.var 0)) Ex.d00 :=
  DHasType.refl Mode.runtime Ex.Γhom0 4 (Ty.shift 0 Ex.A) (.var 0) 0
    (by decide) (by simpa [Ex.Γhom0] using Ty.shift_scoped Ex.A 0 0 Ex.A_scoped)
    Ex.openEndpoint ⟨rfl, trivial⟩

theorem Ex.openHomCell :
    DHasType Mode.runtime Ex.Γhom0 (.cell 4 (Ty.shift 0 Ex.A) (.var 0) (.var 0) 0)
      (.hom 4 (Ty.shift 0 Ex.A) (.var 0) (.var 0)) Ex.d00 :=
  DHasType.cell Mode.runtime Ex.Γhom0 4 (Ty.shift 0 Ex.A) (.var 0) (.var 0) 0 0 0
    (by decide) (by simpa [Ex.Γhom0] using Ty.shift_scoped Ex.A 0 0 Ex.A_scoped)
    Ex.openEndpoint Ex.openEndpoint ⟨rfl, trivial⟩
    (by simp [deltaMin_ge4 (by decide : 4 ≤ 4)])
    (by simp [deltaMin_ge4 (by decide : 4 ≤ 4)])

def Ex.c0 : Term := .const 0

theorem Ex.c0_typed : DHasType Mode.erased [] Ex.c0 Ex.A Ex.d00 :=
  DHasType.const Mode.erased 1 0

theorem Ex.depHomBody :
    DHasType Mode.runtime [⟨0, Ex.A, Ex.d00⟩] (.refl 1 (.var 0))
      (.hom 1 (Ty.shift 0 Ex.A) (.var 0) (.var 0)) Ex.d00 :=
  DHasType.refl Mode.runtime [⟨0, Ex.A, Ex.d00⟩] 1
    (Ty.shift 0 Ex.A) (.var 0) 0 (by decide)
    (by simpa using Ty.shift_scoped Ex.A 0 0 Ex.A_scoped)
    Ex.openEndpoint ⟨rfl, trivial⟩

theorem Ex.depHomLam :
    DHasType Mode.runtime [] (.lam 0 Ex.d00 Ex.A (.refl 1 (.var 0)))
      (.pi 0 Ex.d00 Ex.A (.hom 1 (Ty.shift 0 Ex.A) (.var 0) (.var 0))) Ex.d00 :=
  DHasType.lam Mode.runtime [] 0 Ex.A
    (.hom 1 (Ty.shift 0 Ex.A) (.var 0) (.var 0)) (.refl 1 (.var 0))
    Ex.d00 Ex.d00 Ex.A_scoped
    (by simpa [Ex.d00, Bidegree.add_def, Bidegree.smul_def] using Ex.depHomBody)
    (fun h => absurd h (by decide))

theorem Ex.depHomApp :
    DHasType Mode.runtime [] (.app 0 Ex.d00
      (.lam 0 Ex.d00 Ex.A (.refl 1 (.var 0))) Ex.c0)
      (.hom 1 Ex.A Ex.c0 Ex.c0) Bidegree.onePos := by
  have h := DHasType.app Mode.runtime [] [] [] 0 Ex.A
    (.hom 1 (Ty.shift 0 Ex.A) (.var 0) (.var 0))
    (.lam 0 Ex.d00 Ex.A (.refl 1 (.var 0))) Ex.c0
    Ex.d00 Ex.d00 0 Ex.depHomLam Ex.c0_typed (CtxAddMul.nil 0)
    (fun _ => trivial) (Nat.zero_le _) (fun h => absurd h (by decide))
  simpa [Ex.A, Ex.c0, Ex.d00, Ty.subst0, Ty.subst, Term.subst, Ty.shift,
    Bidegree.shift, rhat, Bidegree.smul_def, Bidegree.add_def, Bidegree.onePos] using h

end Examples

end QCDTT
