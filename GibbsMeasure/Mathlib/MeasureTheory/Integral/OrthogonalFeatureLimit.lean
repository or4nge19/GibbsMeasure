/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.AveragedFeatureChain
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ExpGramSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Orthogonal feature limits of kernels

A family of kernels `k_t : X → X → ℝ` is an **orthogonal feature limit** over the kernel `C`
(`MeasureTheory.HasOrthogonalFeatureLimit k C`) if there are finite measurable bounded features
`r^N : X → ℝ^{κ_N}` and orthogonal matrices `O^N_t` with `⟨r^N(a), O^N_t r^N(b)⟩ → k_t(a, b)` and
`⟨r^N(a), r^N(b)⟩ → C(a, b)` uniformly. Then the chain integrals of gauge-averaged kernels satisfy
`|Z(k)| ≤ Z(C)` (`HasOrthogonalFeatureLimit.abs_averagedChainIntegral_le`, the abstract
inequality behind YM4/LP (eq:lp-transfer-contraction), `YM4/LP/YM4_LP.tex` L796–800, upstream
`58f1e2e`; on the Wilson torus: `LatticeGauge.abs_integral_wilsonTorusWeight_mul_prod_anchored_le`,
Model/LatticeGauge/AnchoredChain).

The class is closed under pointwise products (`HasOrthogonalFeatureLimit.mul`, Kronecker products
of the features and of the orthogonal matrices), finite products
(`HasOrthogonalFeatureLimit.prod`) and pullbacks along measurable maps
(`HasOrthogonalFeatureLimit.comp`); the constant kernel `1` is one
(`hasOrthogonalFeatureLimit_one`).
These are the operations by which LP's time-step operator `⊗_e Ξ_e` of
(eq:lp-transfer-contraction) is assembled from the contractions inserted at the anchored blocks.

The **exponential Gram kernel** `e^{β ⟨S x, S y⟩}` (`|S| ≤ 1`, `β ≥ 0`; the Wilson time-step
kernel of LP L759, in the real coordinates of the links) is the uniform limit of
`⟨f_N(x), f_N(y)⟩` for the graded features `f_N = √(β^m/m!) S^α`, `|α| = m < N`
(`expGramFeature`, `expGramFeature_dotProduct`, `tendstoUniformly_sum_range_expGram`), and an
orthogonal `E_t` acting on the features `q` of degree `≤ N₀` gives the orthogonal feature limit
`e^{β ⟨S x, S y⟩} - ⟨q x, q y⟩ + ⟨q x, E_t q y⟩` (`hasOrthogonalFeatureLimit_expGram`; the matrices
are `E_t ⊕ 1`).
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped Topology Kronecker

namespace MeasureTheory

variable {X T : Type*} [MeasurableSpace X]

/-- **An orthogonal feature limit**: the kernels `k_t` and `C` are uniform limits of
`⟨r^N(a), O^N_t r^N(b)⟩` and `⟨r^N(a), r^N(b)⟩` for finite measurable bounded features `r^N` and
orthogonal matrices `O^N_t`. -/
def HasOrthogonalFeatureLimit (k : T → X → X → ℝ) (C : X → X → ℝ) : Prop :=
  ∃ (κ : ℕ → Type) (_ : ∀ N, Fintype (κ N)) (_ : ∀ N, DecidableEq (κ N))
    (r : ∀ N, X → κ N → ℝ) (O : ∀ N, T → Matrix (κ N) (κ N) ℝ),
    (∀ N α, Measurable fun u ↦ r N u α) ∧ (∀ N, ∃ c, ∀ u α, |r N u α| ≤ c) ∧
    (∀ N t, O N t ∈ orthogonalGroup (κ N) ℝ) ∧
    (∀ t, TendstoUniformly (fun N (p : X × X) ↦ r N p.1 ⬝ᵥ (O N t *ᵥ r N p.2))
      (fun p ↦ k t p.1 p.2) atTop) ∧
    TendstoUniformly (fun N (p : X × X) ↦ r N p.1 ⬝ᵥ r N p.2) (fun p ↦ C p.1 p.2) atTop

/-- **Witness**: the constant kernels `1` (one feature equal to `1`). -/
theorem hasOrthogonalFeatureLimit_one :
    HasOrthogonalFeatureLimit (fun (_ : T) (_ _ : X) ↦ (1 : ℝ)) fun _ _ ↦ 1 := by
  refine ⟨fun _ ↦ Unit, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ _ ↦ 1,
    fun _ _ ↦ 1, fun _ _ ↦ measurable_const, fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩,
    fun _ _ ↦ one_mem _, fun _ ↦ ?_, ?_⟩ <;>
  exact Metric.tendstoUniformly_iff.2 fun ε hε ↦ Eventually.of_forall fun _ _ ↦ by
    simp [dotProduct, hε]

/-- A uniformly convergent sequence of bounded functions is eventually uniformly bounded. -/
theorem _root_.TendstoUniformly.eventually_abs_le {Y : Type*} {F : ℕ → Y → ℝ} {f : Y → ℝ} {B : ℝ}
    (h : TendstoUniformly F f atTop) (hf : ∀ y, |f y| ≤ B) :
    ∀ᶠ N in atTop, ∀ y, |F N y| ≤ B + 1 := by
  filter_upwards [Metric.tendstoUniformly_iff.1 h 1 one_pos] with N hN y
  have := hN y
  rw [Real.dist_eq] at this
  calc |F N y| = |f y + (F N y - f y)| := by ring_nf
    _ ≤ |f y| + |F N y - f y| := abs_add_le _ _
    _ ≤ B + 1 := add_le_add (hf y) (by rw [abs_sub_comm]; exact this.le)

/-- **Products of uniformly convergent sequences with bounded limits converge uniformly.** -/
theorem _root_.TendstoUniformly.mul_of_abs_le {Y : Type*} {F G : ℕ → Y → ℝ} {f g : Y → ℝ}
    {Bf Bg : ℝ}
    (hF : TendstoUniformly F f atTop) (hG : TendstoUniformly G g atTop) (hf : ∀ y, |f y| ≤ Bf)
    (hg : ∀ y, |g y| ≤ Bg) :
    TendstoUniformly (fun N y ↦ F N y * G N y) (fun y ↦ f y * g y) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set c := |Bf| + |Bg| + 1 with hc
  have hcpos : 0 < c := by positivity
  have hc1 : |Bf| ≤ c := by rw [hc]; linarith [abs_nonneg Bg]
  have hc2 : |Bg| + 1 ≤ c := by rw [hc]; linarith [abs_nonneg Bf]
  set δ := ε / (4 * c) with hδ
  have hδpos : 0 < δ := by positivity
  have hδc : δ * c + c * δ = ε / 2 := by rw [hδ]; field_simp; ring
  filter_upwards [Metric.tendstoUniformly_iff.1 hF δ hδpos,
    Metric.tendstoUniformly_iff.1 hG δ hδpos,
    hG.eventually_abs_le (fun y ↦ (hg y).trans (le_abs_self Bg))] with N h1 h2 h3 y
  have e1 := h1 y
  have e2 := h2 y
  rw [Real.dist_eq] at e1 e2
  rw [Real.dist_eq]
  calc |f y * g y - F N y * G N y| = |(f y - F N y) * G N y + f y * (g y - G N y)| := by ring_nf
    _ ≤ |f y - F N y| * |G N y| + |f y| * |g y - G N y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ δ * c + c * δ := by
        gcongr
        · exact (h3 y).trans hc2
        · exact (hf y).trans ((le_abs_self Bf).trans hc1)
    _ < ε := by rw [hδc]; linarith

namespace HasOrthogonalFeatureLimit

/-- **The chain contraction bound for an orthogonal feature limit** (the abstract inequality
behind YM4/LP (eq:lp-transfer-contraction) L796–800): `|Z(k)| ≤ Z(C)`. -/
theorem abs_averagedChainIntegral_le {𝒢 : Type*} [MeasurableSpace 𝒢] [Group 𝒢]
    [MeasurableMul 𝒢] {μ : Measure X} [IsProbabilityMeasure μ] {γ : Measure 𝒢}
    [IsProbabilityMeasure γ] [γ.IsMulRightInvariant] {act : 𝒢 → X → X}
    (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2) (hμ : ∀ g, MeasurePreserving (act g) μ μ)
    (hmul : ∀ g h u, act g (act h u) = act (g * h) u) {M : X → ℝ} (hM : Measurable M) {CM : ℝ}
    (hMb : ∀ u, |M u| ≤ CM) (hM0 : ∀ u, 0 ≤ M u) (hMg : ∀ g u, M (act g u) = M u) {n : ℕ}
    {k : Fin (n + 2) → X → X → ℝ} {C : X → X → ℝ} (h : HasOrthogonalFeatureLimit k C) {B : ℝ}
    (hkb : ∀ t a b, |k t a b| ≤ B) {BC : ℝ} (hCb : ∀ a b, |C a b| ≤ BC) :
    |averagedChainIntegral μ γ act M k| ≤
      averagedChainIntegral μ γ act M fun _ : Fin (n + 2) ↦ C := by
  obtain ⟨κ, _, _, r, O, hr, hrb, hO, hk, hC⟩ := h
  exact abs_averagedChainIntegral_le_of_tendstoUniformly hact hμ hmul hM hMb hM0 hMg hkb hCb r hr
    hrb O hO hk hC

/-- **Pullback along a measurable map.** -/
theorem comp {Y : Type*} [MeasurableSpace Y] {k : T → Y → Y → ℝ} {C : Y → Y → ℝ}
    (h : HasOrthogonalFeatureLimit k C) {π : X → Y} (hπ : Measurable π) :
    HasOrthogonalFeatureLimit (fun t a b ↦ k t (π a) (π b)) fun a b ↦ C (π a) (π b) := by
  obtain ⟨κ, i1, i2, r, O, hr, hrb, hO, hk, hC⟩ := h
  refine ⟨κ, i1, i2, fun N u ↦ r N (π u), O, fun N α ↦ (hr N α).comp hπ,
    fun N ↦ (hrb N).imp fun c hc u α ↦ hc (π u) α, hO, fun t ↦ ?_, ?_⟩
  · exact (hk t).comp (Prod.map π π)
  · exact hC.comp (Prod.map π π)

/-- **Switching the perturbation on at some parameters**: the family `t' ↦ k (f t')` where `p t'`
holds and `C` elsewhere is again an orthogonal feature limit over `C` (the same features; the
matrices `O (f t')` where `p t'` holds, `1` elsewhere). -/
theorem ite {k : T → X → X → ℝ} {C : X → X → ℝ} (h : HasOrthogonalFeatureLimit k C)
    {T' : Type*} (p : T' → Prop) [DecidablePred p] (f : T' → T) :
    HasOrthogonalFeatureLimit (fun t' a b ↦ if p t' then k (f t') a b else C a b) C := by
  obtain ⟨κ, i1, i2, r, O, hr, hrb, hO, hk, hC⟩ := h
  refine ⟨κ, i1, i2, r, fun N t' ↦ if p t' then O N (f t') else 1, hr, hrb,
    fun N t' ↦ ?_, fun t' ↦ ?_, hC⟩
  · beta_reduce
    split_ifs
    · exact hO N (f t')
    · exact one_mem _
  · by_cases ht : p t'
    · simp only [ht, ↓reduceIte]
      exact hk (f t')
    · simp only [ht, ↓reduceIte, one_mulVec]
      exact hC

/-- **The limit kernel at every parameter** (the identity matrices). -/
theorem self {k : T → X → X → ℝ} {C : X → X → ℝ} (h : HasOrthogonalFeatureLimit k C)
    (T' : Type*) : HasOrthogonalFeatureLimit (fun (_ : T') a b ↦ C a b) C := by
  obtain ⟨κ, i1, i2, r, O, hr, hrb, hO, hk, hC⟩ := h
  exact ⟨κ, i1, i2, r, fun _ _ ↦ 1, hr, hrb, fun _ _ ↦ one_mem _,
    fun _ ↦ by simpa only [one_mulVec] using hC, hC⟩

omit [MeasurableSpace X] in
/-- The kernel of Kronecker features: `⟨u ⊗ v, (A ⊗ B)(u' ⊗ v')⟩ = ⟨u, A u'⟩ ⟨v, B v'⟩`. -/
theorem _root_.Matrix.dotProduct_kronecker_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u u' : ι₁ → ℝ) (v v' : ι₂ → ℝ) (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₂ ℝ) :
    (fun p : ι₁ × ι₂ ↦ u p.1 * v p.2) ⬝ᵥ ((A ⊗ₖ B) *ᵥ fun p ↦ u' p.1 * v' p.2) =
      (u ⬝ᵥ (A *ᵥ u')) * (v ⬝ᵥ (B *ᵥ v')) := by
  have e : ∀ p : ι₁ × ι₂, ((A ⊗ₖ B) *ᵥ fun q ↦ u' q.1 * v' q.2) p =
      (A *ᵥ u') p.1 * (B *ᵥ v') p.2 := by
    intro p
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  rw [dotProduct]
  simp only [e]
  rw [Fintype.sum_prod_type, dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

omit [MeasurableSpace X] in
/-- The Kronecker product of orthogonal matrices is orthogonal. -/
theorem _root_.Matrix.kronecker_mem_orthogonalGroup {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : A ∈ orthogonalGroup ι₁ ℝ) (hB : B ∈ orthogonalGroup ι₂ ℝ) :
    A ⊗ₖ B ∈ orthogonalGroup (ι₁ × ι₂) ℝ := by
  have hstar : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hstar, ← mul_kronecker_mul, Unitary.star_mul_self_of_mem hA,
      Unitary.star_mul_self_of_mem hB, one_kronecker_one]
  · rw [hstar, ← mul_kronecker_mul, Unitary.mul_star_self_of_mem hA,
      Unitary.mul_star_self_of_mem hB, one_kronecker_one]

/-- **Pointwise products** (Kronecker products of the features and of the orthogonal
matrices), for bounded limits. -/
theorem mul {k₁ k₂ : T → X → X → ℝ} {C₁ C₂ : X → X → ℝ} (h₁ : HasOrthogonalFeatureLimit k₁ C₁)
    (h₂ : HasOrthogonalFeatureLimit k₂ C₂) {B₁ B₂ D₁ D₂ : ℝ} (hk₁ : ∀ t a b, |k₁ t a b| ≤ B₁)
    (hk₂ : ∀ t a b, |k₂ t a b| ≤ B₂) (hC₁ : ∀ a b, |C₁ a b| ≤ D₁) (hC₂ : ∀ a b, |C₂ a b| ≤ D₂) :
    HasOrthogonalFeatureLimit (fun t a b ↦ k₁ t a b * k₂ t a b) fun a b ↦ C₁ a b * C₂ a b := by
  obtain ⟨κ₁, _, _, r₁, O₁, hr₁, hrb₁, hO₁, hk₁', hC₁'⟩ := h₁
  obtain ⟨κ₂, _, _, r₂, O₂, hr₂, hrb₂, hO₂, hk₂', hC₂'⟩ := h₂
  refine ⟨fun N ↦ κ₁ N × κ₂ N, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun N u p ↦ r₁ N u p.1 * r₂ N u p.2, fun N t ↦ O₁ N t ⊗ₖ O₂ N t,
    fun N p ↦ (hr₁ N p.1).mul (hr₂ N p.2), fun N ↦ ?_,
    fun N t ↦ kronecker_mem_orthogonalGroup (hO₁ N t) (hO₂ N t), fun t ↦ ?_, ?_⟩
  · obtain ⟨c₁, hc₁⟩ := hrb₁ N
    obtain ⟨c₂, hc₂⟩ := hrb₂ N
    refine ⟨c₁ * c₂, fun u p ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hc₁ u p.1) (hc₂ u p.2) (abs_nonneg _) ((abs_nonneg _).trans (hc₁ u p.1))
  · have h := (hk₁' t).mul_of_abs_le (hk₂' t) (fun p ↦ hk₁ t p.1 p.2) (fun p ↦ hk₂ t p.1 p.2)
    convert h using 1
    funext N p
    exact dotProduct_kronecker_mulVec _ _ _ _ _ _
  · have h := hC₁'.mul_of_abs_le hC₂' (fun p ↦ hC₁ p.1 p.2) (fun p ↦ hC₂ p.1 p.2)
    convert h using 1
    funext N p
    have e := dotProduct_kronecker_mulVec (r₁ N p.1) (r₁ N p.2) (r₂ N p.1) (r₂ N p.2) 1 1
    rw [one_kronecker_one, one_mulVec, one_mulVec, one_mulVec] at e
    exact e

/-- **Finite products.** -/
theorem prod {I : Type*} [Fintype I] {k : I → T → X → X → ℝ} {C : I → X → X → ℝ}
    (h : ∀ i, HasOrthogonalFeatureLimit (k i) (C i)) {B D : I → ℝ}
    (hk : ∀ i t a b, |k i t a b| ≤ B i) (hC : ∀ i a b, |C i a b| ≤ D i) :
    HasOrthogonalFeatureLimit (fun t a b ↦ ∏ i, k i t a b) fun a b ↦ ∏ i, C i a b := by
  classical
  suffices H : ∀ s : Finset I, HasOrthogonalFeatureLimit (fun t a b ↦ ∏ i ∈ s, k i t a b)
      fun a b ↦ ∏ i ∈ s, C i a b from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hasOrthogonalFeatureLimit_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine (h i).mul ih (hk i) (B₂ := ∏ j ∈ s, |B j|) ?_ (hC i) (D₂ := ∏ j ∈ s, |D j|) ?_
    · intro t a b
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        (hk j t a b).trans (le_abs_self _)
    · intro a b
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        (hC j a b).trans (le_abs_self _)

end HasOrthogonalFeatureLimit

/-! ### The exponential Gram kernel and its perturbations on the low-degree features -/

section ExpGram

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The index of the graded exponential Gram features of degrees `deg d`: a degree label `d` and a
word of length `deg d` in `J`. -/
abbrev expGramIndex (J : Type*) {D : Type*} (deg : D → ℕ) : Type _ := Σ d : D, (Fin (deg d) → J)

/-- **The exponential Gram features** of degrees `deg d`:
`x ↦ √(β^m / m!) ∏ᵢ S(x)_{α i}` at the word `α` of length `m = deg d`. -/
def expGramFeature (β : ℝ) (S : X → J → ℝ) {D : Type*} (deg : D → ℕ) (x : X)
    (i : expGramIndex J deg) : ℝ :=
  √(β ^ deg i.1 / (deg i.1).factorial) * ∏ j, S x (i.2 j)

omit [MeasurableSpace X] [DecidableEq J] in
/-- `⟨f(x), f(y)⟩ = ∑_d (β ⟨S x, S y⟩)^{deg d} / (deg d)!` for the exponential Gram features. -/
theorem expGramFeature_dotProduct {β : ℝ} (hβ : 0 ≤ β) (S : X → J → ℝ) {D : Type*} [Fintype D]
    (deg : D → ℕ) (x y : X) :
    expGramFeature β S deg x ⬝ᵥ expGramFeature β S deg y =
      ∑ d, (β * (S x ⬝ᵥ S y)) ^ deg d / (deg d).factorial := by
  rw [dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc : 0 ≤ β ^ deg d / (deg d).factorial := by positivity
  have hw : ∀ α : Fin (deg d) → J, expGramFeature β S deg x ⟨d, α⟩ *
      expGramFeature β S deg y ⟨d, α⟩ =
        β ^ deg d / (deg d).factorial * ∏ i, (S x (α i) * S y (α i)) := fun α ↦ by
    simp only [expGramFeature, Finset.prod_mul_distrib]
    rw [show √(β ^ deg d / (deg d).factorial) * (∏ i, S x (α i)) *
        (√(β ^ deg d / (deg d).factorial) * ∏ i, S y (α i)) =
        (√(β ^ deg d / (deg d).factorial) * √(β ^ deg d / (deg d).factorial)) *
          ((∏ i, S x (α i)) * ∏ i, S y (α i)) by ring, Real.mul_self_sqrt hc]
  simp only [hw]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin (deg d)) (j : J) ↦ S x j * S y j),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, dotProduct]
  ring

omit [MeasurableSpace X] [Fintype J] [DecidableEq J] in
theorem abs_expGramFeature_le {β : ℝ} (hβ : 0 ≤ β) {S : X → J → ℝ} (hS1 : ∀ x j, |S x j| ≤ 1)
    {D : Type*} (deg : D → ℕ) (x : X) (i : expGramIndex J deg) :
    |expGramFeature β S deg x i| ≤ √(Real.exp β) := by
  rw [expGramFeature, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_prod_le_one_of_abs_le_one
    (s := fun j x ↦ S x j) (fun j x ↦ hS1 x j) i.2 x)).trans ?_
  exact Real.sqrt_le_sqrt (Real.pow_div_factorial_le_exp _ hβ _)

omit [Fintype J] [DecidableEq J] in
theorem measurable_expGramFeature (β : ℝ) {S : X → J → ℝ} (hS : ∀ j, Measurable fun x ↦ S x j)
    {D : Type*} (deg : D → ℕ) (i : expGramIndex J deg) :
    Measurable fun x ↦ expGramFeature β S deg x i :=
  measurable_const.mul (Finset.measurable_prod _ fun _ _ ↦ hS _)

omit [MeasurableSpace X] [DecidableEq J] in
/-- **The partial sums of the exponential series of a bounded Gram form converge uniformly**:
`∑_{m < K} (β ⟨S x, S y⟩)^m / m! → e^{β ⟨S x, S y⟩}` uniformly on `X × X` (`|S| ≤ 1`). -/
theorem tendstoUniformly_sum_range_expGram (β : ℝ) {S : X → J → ℝ}
    (hS1 : ∀ x j, |S x j| ≤ 1) :
    TendstoUniformly (fun K (p : X × X) ↦
      ∑ m ∈ Finset.range K, (β * (S p.1 ⬝ᵥ S p.2)) ^ m / m.factorial)
      (fun p ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2))) atTop := by
  set R := |β| * Fintype.card J
  have hz : ∀ p : X × X, |β * (S p.1 ⬝ᵥ S p.2)| ≤ R := fun p ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_mul_le_card (s := fun j x ↦ S x j)
      (fun j x ↦ hS1 x j) p.1 p.2) (abs_nonneg β)
  have h := tendstoUniformlyOn_tsum_nat (f := fun (m : ℕ) (w : ℝ) ↦ w ^ m / m.factorial)
    (u := fun m ↦ R ^ m / m.factorial) (Real.summable_pow_div_factorial R)
    (s := {w | |w| ≤ R}) fun m w hw ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      gcongr
      exact hw
  have h' := h.comp fun p : X × X ↦ β * (S p.1 ⬝ᵥ S p.2)
  have hpre : (fun p : X × X ↦ β * (S p.1 ⬝ᵥ S p.2)) ⁻¹' {w | |w| ≤ R} = Set.univ :=
    Set.eq_univ_of_forall hz
  rw [hpre, tendstoUniformlyOn_univ] at h'
  have e : (fun p : X × X ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2))) =
      (fun w : ℝ ↦ ∑' m, w ^ m / m.factorial) ∘ fun p : X × X ↦ β * (S p.1 ⬝ᵥ S p.2) :=
    funext fun p ↦ congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) _
  rw [e]
  exact h'

omit [MeasurableSpace X] in
/-- The block-diagonal perturbation `E ⊕ 1` of two families of features. -/
theorem _root_.Matrix.sumElim_dotProduct_fromBlocks_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (a a' : ι₁ → ℝ) (b b' : ι₂ → ℝ) (E : Matrix ι₁ ι₁ ℝ) :
    Sum.elim a b ⬝ᵥ (fromBlocks E 0 0 1 *ᵥ Sum.elim a' b') = a ⬝ᵥ (E *ᵥ a') + b ⬝ᵥ b' := by
  rw [fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add,
    one_mulVec]
  exact sumElim_dotProduct_sumElim _ _ _ _

omit [MeasurableSpace X] in
/-- `E ⊕ 1` is orthogonal when `E` is. -/
theorem _root_.Matrix.fromBlocks_one_mem_orthogonalGroup {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {E : Matrix ι₁ ι₁ ℝ} (hE : E ∈ orthogonalGroup ι₁ ℝ) :
    fromBlocks E 0 0 (1 : Matrix ι₂ ι₂ ℝ) ∈ orthogonalGroup (ι₁ ⊕ ι₂) ℝ := by
  have hs : star (fromBlocks E 0 0 (1 : Matrix ι₂ ι₂ ℝ)) = fromBlocks (star E) 0 0 1 := by
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      conjTranspose_one, ← star_eq_conjTranspose]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hs, fromBlocks_multiply, Unitary.star_mul_self_of_mem hE]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    exact fromBlocks_one
  · rw [hs, fromBlocks_multiply, Unitary.mul_star_self_of_mem hE]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    exact fromBlocks_one

/-- **Witness: the exponential Gram kernel with an orthogonal perturbation of its low-degree
features** (the time-step kernel `e^{β ⟨s(u), s(v)⟩}` of YM4/LP L759 with LP's contraction `Ξ`
of (eq:lp-transfer-perturbation) L767–779 inserted on the features of degree `≤ N₀`): for `|S| ≤ 1`,
`β ≥ 0` and orthogonal `E_t` on the low features `q`, the kernels
`e^{β ⟨S x, S y⟩} - ⟨q x, q y⟩ + ⟨q x, E_t q y⟩` are an orthogonal feature limit over
`e^{β ⟨S x, S y⟩}` (features `q ⊕` the features of degrees `N₀ + 1, …, N₀ + N`, matrices
`E_t ⊕ 1`). -/
theorem hasOrthogonalFeatureLimit_expGram {J : Type} [Fintype J] [DecidableEq J]
    {S : X → J → ℝ} (hS : ∀ j, Measurable fun x ↦ S x j)
    (hS1 : ∀ x j, |S x j| ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (N₀ : ℕ)
    (E : T → Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
      (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ) (hE : ∀ t, E t ∈ orthogonalGroup _ ℝ) :
    HasOrthogonalFeatureLimit (fun t x y ↦ Real.exp (β * (S x ⬝ᵥ S y)) -
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) x ⬝ᵥ
          expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) y +
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) x ⬝ᵥ
          (E t *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) y))
      fun x y ↦ Real.exp (β * (S x ⬝ᵥ S y)) := by
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) with hq
  set h : ∀ N, X → expGramIndex J (fun m : Fin N ↦ N₀ + 1 + (m : ℕ)) → ℝ := fun N ↦
    expGramFeature β S (fun m : Fin N ↦ N₀ + 1 + (m : ℕ)) with hh
  set P : ℕ → X × X → ℝ := fun K p ↦
    ∑ m ∈ Finset.range K, (β * (S p.1 ⬝ᵥ S p.2)) ^ m / m.factorial with hP
  have hsum : ∀ N (p : X × X), q p.1 ⬝ᵥ q p.2 + h N p.1 ⬝ᵥ h N p.2 = P (N₀ + 1 + N) p := by
    intro N p
    rw [hq, hh, expGramFeature_dotProduct hβ, expGramFeature_dotProduct hβ,
      Fin.sum_univ_eq_sum_range (fun m ↦ (β * (S p.1 ⬝ᵥ S p.2)) ^ m / m.factorial),
      Fin.sum_univ_eq_sum_range (fun m ↦ (β * (S p.1 ⬝ᵥ S p.2)) ^ (N₀ + 1 + m) /
        (N₀ + 1 + m).factorial), ← Finset.sum_range_add]
  have hconv : TendstoUniformly (fun N ↦ P (N₀ + 1 + N))
      (fun p ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2))) atTop := by
    have h0 := tendstoUniformly_sum_range_expGram β hS1
    rw [Metric.tendstoUniformly_iff] at h0 ⊢
    intro ε hε
    exact (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
      Tendsto (fun N ↦ N₀ + 1 + N) atTop atTop).eventually (h0 ε hε)
  refine ⟨fun N ↦ expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ) ⊕
      expGramIndex J (fun m : Fin N ↦ N₀ + 1 + (m : ℕ)), fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun N x ↦ Sum.elim (q x) (h N x), fun N t ↦ fromBlocks (E t) 0 0 1,
    fun N α ↦ ?_, fun N ↦ ⟨√(Real.exp β), fun u α ↦ ?_⟩,
    fun N t ↦ fromBlocks_one_mem_orthogonalGroup (hE t), fun t ↦ ?_, ?_⟩
  · rcases α with i | i
    · exact measurable_expGramFeature β hS _ i
    · exact measurable_expGramFeature β hS _ i
  · rcases α with i | i
    · exact abs_expGramFeature_le hβ hS1 _ u i
    · exact abs_expGramFeature_le hβ hS1 _ u i
  · rw [Metric.tendstoUniformly_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε] with N hN p
    have e := hN p
    rw [Real.dist_eq] at e ⊢
    rw [sumElim_dotProduct_fromBlocks_mulVec]
    have e' := hsum N p
    convert e using 2
    linarith
  · rw [Metric.tendstoUniformly_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε] with N hN p
    rw [sumElim_dotProduct_sumElim, hsum N p]
    exact hN p

end ExpGram

end MeasureTheory
