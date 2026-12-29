/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TransferPerturbation
public import GibbsMeasure.Mathlib.Topology.ContinuousMap.ExpGramPolynomial

/-!
# The comparison of two adjacent layers

YM4/LP (eq:lp-adjacent-antisymmetry) (`YM4/LP/YM4_LP.tex` L806–845, upstream `58f1e2e`): for a
periodic Wilson DLR state `ν` at `β > 0` and a real continuous function `Y` of the two arrays of a
finite spatial block, antisymmetric under the exchange of the arrays, `ν(Y) = 0`, the upper array
transported by the intervening time links (`transportedPair`).

* `blockRealCoord ρ x`: the real coordinates `s(x)` of the `ρ(x_b)`, in which the Wilson block
  kernel is `C_𝓑(x, y) = e^{β ⟨s(x), s(y)⟩}` (`prod_bondWeight_eq_exp_blockRealCoord`).
* `integral_transportedPair_div_expGram_eq_zero` (**the polynomial case**, L815–837): for a real
  skew-symmetric `D` on the exponential Gram features `q` of degree `≤ N₀` of `s`,
  `ν(⟨q, D q⟩ / C_𝓑) = 0`: `Ξ_ε = e^{εD}` is orthogonal, the perturbed kernel
  `C_𝓑 - ⟨q, q⟩ + ⟨q, e^{εD} q⟩` is an orthogonal feature limit over `C_𝓑` and stays positive for
  small `ε`, the pressure comparison gives `ν(φ_{Ξ_ε}) ≤ 0`
  (`TransferPerturbation.integral_transportedPair_le_zero`), and the first-order expansion with
  the two signs of `ε` gives `ν(⟨q, D q⟩ / C_𝓑) = 0`
  (`MeasureTheory.integral_div_expGram_eq_zero_of_integral_log_le_zero`).
* `integral_transportedPair_eq_zero_of_antisymm` (**(eq:lp-adjacent-antisymmetry)**, L839–845):
  for a compact Hausdorff group with a faithful continuous unitary representation, `Y C_𝓑` is a
  uniform limit of skew feature kernels (Stone–Weierstrass,
  `MeasureTheory.exists_skew_dotProduct_mulVec_expGramFeature_sub_lt`), so `Y` is a uniform limit
  of the `⟨q, D q⟩ / C_𝓑` of the polynomial case.

LP assumes `Y` invariant under a common vertex gauge; the proof here does not use it (the
contraction bound needs the gauge invariance of the spatial Wilson factor only), so the statement
holds for every continuous antisymmetric `Y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Filter Matrix
open scoped Topology

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type} [Fintype n'] [DecidableEq n']

/-- **The real coordinates of a block field**: `s(x)_{(b, j)} = realCoord (ρ(x_b)) j`, the real and
imaginary parts of the entries of the `ρ(x_b)`. -/
def blockRealCoord {B : Type*} (ρ : G →* unitaryGroup n' ℂ) (x : B → G)
    (j : B × ((n' × n') ⊕ (n' × n'))) : ℝ :=
  realCoord (ρ (x j.1) : Matrix n' n' ℂ) j.2

theorem abs_blockRealCoord_le_one {B : Type*} (ρ : G →* unitaryGroup n' ℂ) (x : B → G)
    (j : B × ((n' × n') ⊕ (n' × n'))) : |blockRealCoord ρ x j| ≤ 1 :=
  abs_realCoord_le_one ρ _ _

/-- **The Wilson block kernel in the real coordinates**: `∏_b e^{β Re tr ρ(y_b x_b⁻¹)} =
e^{β ⟨s(x), s(y)⟩}`. -/
theorem prod_bondWeight_eq_exp_blockRealCoord {B : Type*} [Fintype B]
    (ρ : G →* unitaryGroup n' ℂ) (β : ℝ) (x y : B → G) :
    ∏ b, bondWeight ρ β (y b * (x b)⁻¹) =
      Real.exp (β * (blockRealCoord ρ x ⬝ᵥ blockRealCoord ρ y)) := by
  rw [prod_bondWeight_mul_inv_eq_exp, dotProduct]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **The real coordinates are injective** for a faithful representation. -/
theorem blockRealCoord_injective {B : Type*} {ρ : G →* unitaryGroup n' ℂ}
    (hρ : Function.Injective ρ) : Function.Injective (blockRealCoord (B := B) ρ) := by
  intro x y h
  funext b
  refine hρ (Subtype.ext (Matrix.ext fun k l ↦ Complex.ext ?_ ?_))
  · exact congrFun h (b, Sum.inl (k, l))
  · exact congrFun h (b, Sum.inr (k, l))

theorem continuous_blockRealCoord_apply {B : Type*} [TopologicalSpace G]
    (ρ : G →ₜ* unitaryGroup n' ℂ) (j : B × ((n' × n') ⊕ (n' × n'))) :
    Continuous fun x : B → G ↦ blockRealCoord (ρ : G →* unitaryGroup n' ℂ) x j := by
  have hc : Continuous fun x : B → G ↦ ((ρ (x j.1) : unitaryGroup n' ℂ) : Matrix n' n' ℂ) :=
    continuous_subtype_val.comp (ρ.continuous.comp (continuous_apply j.1))
  rcases j with ⟨b, kl | kl⟩
  · exact Complex.continuous_re.comp (hc.matrix_elem kl.1 kl.2)
  · exact Complex.continuous_im.comp (hc.matrix_elem kl.1 kl.2)

theorem measurable_blockRealCoord_apply {B : Type*} [MeasurableSpace G]
    {ρ : G →* unitaryGroup n' ℂ} (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j)
    (j : B × ((n' × n') ⊕ (n' × n'))) :
    Measurable fun x : B → G ↦ blockRealCoord ρ x j :=
  (measurable_realCoord ρ hρ j.2).comp (measurable_pi_apply j.1)

/-- **The perturbed kernel stays within a factor `1 ± 1/2` of the exponential Gram kernel** for
small `t ≠ 0`: `|(C - ⟨q, q⟩ + ⟨q, e^{tD} q⟩)/C - 1| ≤ 1/2`. -/
theorem eventually_abs_div_expGram_sub_one_le {X : Type*} {J : Type} [Fintype J] [DecidableEq J]
    {S : X → J → ℝ} (hS1 : ∀ x j, |S x j| ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ}
    (D : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
      (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x y, |(Real.exp (β * (S x ⬝ᵥ S y)) -
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) x ⬝ᵥ
          expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) y +
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) x ⬝ᵥ
          (NormedSpace.exp (t • D) *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) y)) /
          Real.exp (β * (S x ⬝ᵥ S y)) - 1| ≤ 1 / 2 := by
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) with hqdef
  have hq : ∀ x i, |q x i| ≤ √(Real.exp β) := fun x i ↦ abs_expGramFeature_le hβ hS1 _ x i
  have h := Matrix.tendstoUniformly_dotProduct_slope_exp_smul (a := fun p : X × X ↦ q p.1)
    (b := fun p : X × X ↦ q p.2) (fun p i ↦ hq p.1 i) (fun p i ↦ hq p.2 i) D
  set c₀ := Real.exp (-(β * Fintype.card J)) with hc₀
  have hc₀pos : 0 < c₀ := Real.exp_pos _
  have hC : ∀ x y, c₀ ≤ Real.exp (β * (S x ⬝ᵥ S y)) := fun x y ↦ by
    refine Real.exp_le_exp.2 ?_
    have h := abs_sum_mul_le_card (s := fun j x ↦ S x j) (fun j x ↦ hS1 x j) x y
    have h' : -(Fintype.card J : ℝ) ≤ S x ⬝ᵥ S y := (abs_le.1 h).1
    nlinarith
  set B := √(Real.exp β) * √(Real.exp β) * ∑ i, ∑ j, |D i j| with hB
  have hB0 : 0 ≤ B := by positivity
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < c₀ / (2 * (B + 1)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hpos : 0 < c₀ / (2 * (B + 1)) := div_pos hc₀pos (by linarith)
    filter_upwards [(Metric.tendsto_nhds.1 h0) _ hpos] with t ht
    simpa [Real.dist_eq] using ht
  filter_upwards [Metric.tendstoUniformly_iff.1 h 1 one_pos, hsmall, self_mem_nhdsWithin]
    with t h1 h2 ht x y
  have htne : t ≠ 0 := ht
  have e := h1 (x, y)
  simp only at e
  rw [Real.dist_eq] at e
  have hK := Matrix.abs_dotProduct_mulVec_le (hq x) (hq y) D
  set g := q x ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q y) - q x ⬝ᵥ q y with hg
  have hgt : |g / t| ≤ B + 1 := by
    have : |g / t| ≤ |q x ⬝ᵥ (D *ᵥ q y)| + |q x ⬝ᵥ (D *ᵥ q y) - g / t| := by
      calc |g / t| = |q x ⬝ᵥ (D *ᵥ q y) - (q x ⬝ᵥ (D *ᵥ q y) - g / t)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  have hgabs : |g| ≤ c₀ / 2 := by
    have hgg : g = t * (g / t) := by field_simp
    rw [hgg, abs_mul]
    have hB1 : B + 1 ≠ 0 := by positivity
    calc |t| * |g / t| ≤ c₀ / (2 * (B + 1)) * (B + 1) :=
          mul_le_mul h2.le hgt (abs_nonneg _) (by positivity)
      _ = c₀ / 2 := by field_simp
  have hCx := hC x y
  have hCpos : 0 < Real.exp (β * (S x ⬝ᵥ S y)) := Real.exp_pos _
  have hid : (Real.exp (β * (S x ⬝ᵥ S y)) - q x ⬝ᵥ q y + q x ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q y)) /
      Real.exp (β * (S x ⬝ᵥ S y)) - 1 = g / Real.exp (β * (S x ⬝ᵥ S y)) := by
    rw [hg]
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hCpos, div_le_iff₀ hCpos]
  linarith

section Antisymmetry

variable [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] {d : ℕ}

/-- **YM4/LP L815–837, the polynomial case of (eq:lp-adjacent-antisymmetry)**: for a periodic
Wilson DLR state `ν` (`β ≥ 0`), a block of spatial bonds in the layer `x_μ = 0`, measurable
coordinates `s` of the block arrays, `|s| ≤ 1`, in which the Wilson block kernel is
`C_𝓑(u, w) = e^{β ⟨s(u), s(w)⟩}` (the real coordinates `blockRealCoord`,
`prod_bondWeight_eq_exp_blockRealCoord`), and a real skew-symmetric matrix `D` on the exponential
Gram features `q` of degree `≤ N₀` of `s`, `ν(⟨q(u), D q(w)⟩ / C_𝓑(u, w)) = 0`, `(u, w)` the
lower array and the transported upper array (`transportedPair`). -/
theorem integral_transportedPair_div_expGram_eq_zero (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {β : ℝ} (hβ : 0 ≤ β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) {B : Type} [Fintype B]
    (bond : B → LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (hinj : Function.Injective bond)
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ) {J : Type} [Fintype J]
    {S : (B → G) → J → ℝ} (hSm : ∀ j, Measurable fun x ↦ S x j) (hS1 : ∀ x j, |S x j| ≤ 1)
    (hSC : ∀ x y, ∏ b, bondWeight (ρ : G →* unitaryGroup n' ℂ) β (y b * (x b)⁻¹) =
      Real.exp (β * (S x ⬝ᵥ S y))) {N₀ : ℕ}
    (D : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
      (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ) (hD : Dᵀ = -D) :
    ∫ U, expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ)
          (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U).1 ⬝ᵥ
        (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ)
          (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U).2) /
        Real.exp (β * (S (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U).1 ⬝ᵥ
          S (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U).2))
      ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) = 0 := by
  classical
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) with hqdef
  have hqm : ∀ i, Measurable fun x ↦ q x i := fun i ↦ measurable_expGramFeature β hSm _ i
  have hdot : ∀ M : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
      (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ,
      Measurable fun p : (B → G) × (B → G) ↦ q p.1 ⬝ᵥ (M *ᵥ q p.2) := fun M ↦
    measurable_dotProduct_mulVec_uncurry hqm M
  have hSS : Measurable fun p : (B → G) × (B → G) ↦ S p.1 ⬝ᵥ S p.2 := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ ((hSm j).comp measurable_fst).mul
      ((hSm j).comp measurable_snd)
  have hCm : Measurable fun p : (B → G) × (B → G) ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul hSS)
  have hqq : Measurable fun p : (B → G) × (B → G) ↦ q p.1 ⬝ᵥ q p.2 := by
    have := hdot 1
    simpa only [one_mulVec] using this
  have htpm := measurable_transportedPair (G := G) (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) μ
    bond
  have hCJ : ∀ p : (B → G) × (B → G), Real.exp (β * (S p.1 ⬝ᵥ S p.2)) ≤
      Real.exp (β * Fintype.card J) := fun p ↦ by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ)
    exact (le_abs_self _).trans (abs_sum_mul_le_card (s := fun j x ↦ S x j)
      (fun j x ↦ hS1 x j) p.1 p.2)
  refine integral_div_expGram_eq_zero_of_integral_log_le_zero hS1 hβ D
    (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond) (fun t ↦ ?_) ?_ ?_
  · exact (Real.measurable_log.comp ((((hCm.sub hqq).add (hdot _)).div hCm))).comp htpm
  · exact ((hdot D).div hCm).comp htpm
  filter_upwards [eventually_abs_div_expGram_sub_one_le hS1 hβ D] with t ht
  have hpos : ∀ p : (B → G) × (B → G), (1 / 2 : ℝ) ≤ (Real.exp (β * (S p.1 ⬝ᵥ S p.2)) -
      q p.1 ⬝ᵥ q p.2 + q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2)) /
        Real.exp (β * (S p.1 ⬝ᵥ S p.2)) ∧ (Real.exp (β * (S p.1 ⬝ᵥ S p.2)) -
      q p.1 ⬝ᵥ q p.2 + q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2)) /
        Real.exp (β * (S p.1 ⬝ᵥ S p.2)) ≤ 2 := fun p ↦ by
    have h := abs_le.1 (ht p.1 p.2)
    constructor <;> linarith [h.1, h.2]
  have hK := hasOrthogonalFeatureLimit_expGram (T := Unit) hSm hS1 hβ N₀
    (fun _ ↦ NormedSpace.exp (t • D)) fun _ ↦ Matrix.exp_smul_mem_orthogonalGroup hD t
  refine integral_transportedPair_le_zero ρ ν hβ hμG hper μ bond hinj hbond
    (K := fun p ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - q p.1 ⬝ᵥ q p.2 +
      q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2))
    (φ := fun p ↦ Real.log ((Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - q p.1 ⬝ᵥ q p.2 +
      q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2)) / Real.exp (β * (S p.1 ⬝ᵥ S p.2))))
    ((hCm.sub hqq).add (hdot _)) (c := 2 * Real.exp (β * Fintype.card J)) (fun p ↦ ?_) ?_
    (Real.measurable_log.comp ((((hCm.sub hqq).add (hdot _)).div hCm))) (cφ := Real.log 2)
    (fun p ↦ ?_) fun p ↦ ?_
  · -- `|k| ≤ 2 C ≤ 2 e^{β |J|}`
    have h := hpos p
    have hC0 := Real.exp_pos (β * (S p.1 ⬝ᵥ S p.2))
    have hk0 : 0 ≤ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - q p.1 ⬝ᵥ q p.2 +
        q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2) := by
      have := h.1
      rw [le_div_iff₀ hC0] at this
      linarith
    have hk2 := h.2
    rw [div_le_iff₀ hC0] at hk2
    rw [abs_of_nonneg hk0]
    linarith [hCJ p]
  · -- the feature limit over the Wilson block kernel
    have e : (fun x y : B → G ↦ ∏ b, bondWeight (ρ : G →* unitaryGroup n' ℂ) β (y b * (x b)⁻¹)) =
        fun x y ↦ Real.exp (β * (S x ⬝ᵥ S y)) :=
      funext₂ hSC
    rw [e]
    exact hK
  · -- `|log (k / C)| ≤ log 2`
    have h := hpos p
    have hpos' : 0 < (Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - q p.1 ⬝ᵥ q p.2 +
        q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2)) / Real.exp (β * (S p.1 ⬝ᵥ S p.2)) :=
      lt_of_lt_of_le (by norm_num) h.1
    rw [abs_le]
    constructor
    · have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [← h2]
      exact Real.log_le_log (by norm_num) h.1
    · exact Real.log_le_log hpos' h.2
  · -- `e^{log (k / C)} C = k`
    have h := hpos p
    have hC0 := Real.exp_pos (β * (S p.1 ⬝ᵥ S p.2))
    have hpos' : 0 < (Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - q p.1 ⬝ᵥ q p.2 +
        q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2)) / Real.exp (β * (S p.1 ⬝ᵥ S p.2)) :=
      lt_of_lt_of_le (by norm_num) h.1
    rw [hSC, Real.exp_log hpos', div_mul_cancel₀ _ hC0.ne']

/-- **YM4/LP (eq:lp-adjacent-antisymmetry)** (L806–845): let `G` be a compact Hausdorff group with
a faithful continuous unitary representation `ρ` and an invariant probability `ν` (the Haar
probability), `β > 0`, `ν_G` a periodic Wilson DLR state on the bonds of `ℤ^{d+1}`, and let the
bonds `bond b` of a finite block lie in the layer `x_μ = 0` and point in spatial directions. For
every real continuous `Y` on the two arrays of the block, antisymmetric under their exchange,
`ν_G(Y(u, w)) = 0`, `u` the lower array and `w` the upper array transported by the intervening
time links (`transportedPair`). LP also assumes `Y` invariant under a common vertex gauge; this is
not needed (module docstring). -/
theorem integral_transportedPair_eq_zero_of_antisymm [CompactSpace G] [T2Space G]
    (ρ : G →ₜ* unitaryGroup n' ℂ) (hρ : Function.Injective ρ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {β : ℝ} (hβ : 0 < β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) {B : Type} [Finite B]
    (bond : B → LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (hinj : Function.Injective bond)
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ)
    (Y : C((B → G) × (B → G), ℝ)) (hY : ∀ x y, Y (x, y) = -Y (y, x)) :
    ∫ U, Y (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U)
      ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) = 0 := by
  classical
  have := Fintype.ofFinite B
  set S := blockRealCoord (B := B) (ρ : G →* unitaryGroup n' ℂ) with hSdef
  set tp := transportedPair (G := G) (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) μ bond with htp
  have hρm : ∀ i j, Measurable fun g ↦ ((ρ : G →* unitaryGroup n' ℂ) g : Matrix n' n' ℂ) i j :=
    fun i j ↦ ((continuous_subtype_val.comp ρ.continuous).matrix_elem i j).measurable
  have hSm : ∀ j, Measurable fun x ↦ S x j := measurable_blockRealCoord_apply hρm
  have hSc : ∀ j, Continuous fun x ↦ S x j := continuous_blockRealCoord_apply ρ
  have hSi : Function.Injective S :=
    blockRealCoord_injective (ρ := (ρ : G →* unitaryGroup n' ℂ)) fun g h e ↦ hρ e
  have htpm : Measurable tp := measurable_transportedPair _ _ _
  set c₀ := Real.exp (-(β * Fintype.card (B × ((n' × n') ⊕ (n' × n'))))) with hc₀
  have hc₀pos : 0 < c₀ := Real.exp_pos _
  have hC : ∀ x y, c₀ ≤ Real.exp (β * (S x ⬝ᵥ S y)) := fun x y ↦ by
    refine Real.exp_le_exp.2 ?_
    have h := abs_sum_mul_le_card (s := fun j x ↦ S x j)
      (fun j x ↦ abs_blockRealCoord_le_one _ x j) x y
    have h' : -(Fintype.card (B × ((n' × n') ⊕ (n' × n'))) : ℝ) ≤ S x ⬝ᵥ S y := (abs_le.1 h).1
    nlinarith
  have hSS : Measurable fun p : (B → G) × (B → G) ↦ S p.1 ⬝ᵥ S p.2 := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ ((hSm j).comp measurable_fst).mul
      ((hSm j).comp measurable_snd)
  have hCm : Measurable fun p : (B → G) × (B → G) ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul hSS)
  have hCc : Continuous fun p : (B → G) × (B → G) ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    simp only [dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ ((hSc j).comp continuous_fst).mul
      ((hSc j).comp continuous_snd)
  set F : C((B → G) × (B → G), ℝ) := ⟨fun p ↦ Y p * Real.exp (β * (S p.1 ⬝ᵥ S p.2)),
    Y.continuous.mul hCc⟩ with hFdef
  have hF : ∀ x y, F (x, y) = -F (y, x) := fun x y ↦ by
    simp only [hFdef, ContinuousMap.coe_mk, hY x y, dotProduct_comm (S x)]
    ring
  -- the approximants `⟨q, D q⟩ / C` of `Y`
  have happrox : ∀ ε > 0, ∃ N₀ : ℕ, ∃ D : Matrix (expGramIndex (B × ((n' × n') ⊕ (n' × n')))
      (Fin.val : Fin (N₀ + 1) → ℕ)) (expGramIndex (B × ((n' × n') ⊕ (n' × n')))
        (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ, Dᵀ = -D ∧ ∀ p : (B → G) × (B → G),
      |expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.2) /
        Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - Y p| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, D, hD, hDF⟩ := exists_skew_dotProduct_mulVec_expGramFeature_sub_lt hSc hSi hβ F
      hF (mul_pos hε hc₀pos)
    refine ⟨N₀, D, hD, fun p ↦ ?_⟩
    have h := hDF p.1 p.2
    have hCp := hC p.1 p.2
    have hCpos : 0 < Real.exp (β * (S p.1 ⬝ᵥ S p.2)) := Real.exp_pos _
    have hid : expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.2) /
        Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - Y p =
        (expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.2) - F (p.1, p.2)) /
        Real.exp (β * (S p.1 ⬝ᵥ S p.2)) := by
      simp only [hFdef, ContinuousMap.coe_mk]
      field_simp
    rw [hid, abs_div, abs_of_pos hCpos, div_le_iff₀ hCpos]
    calc _ ≤ ε * c₀ := h.le
      _ ≤ ε * Real.exp (β * (S p.1 ⬝ᵥ S p.2)) := mul_le_mul_of_nonneg_left hCp hε.le
  have hPm : ∀ (N₀ : ℕ) (D : Matrix (expGramIndex (B × ((n' × n') ⊕ (n' × n')))
      (Fin.val : Fin (N₀ + 1) → ℕ)) (expGramIndex (B × ((n' × n') ⊕ (n' × n')))
        (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ), Measurable fun U ↦
      expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).2) /
        Real.exp (β * (S (tp U).1 ⬝ᵥ S (tp U).2)) := fun N₀ D ↦
    ((measurable_dotProduct_mulVec_uncurry (fun i ↦ measurable_expGramFeature β hSm _ i)
      D).div hCm).comp htpm
  -- `Y ∘ pair` is measurable, as a limit of the approximants
  have hYm : Measurable fun U ↦ Y (tp U) := by
    choose N₀ D hD happ using fun n : ℕ ↦ happrox (1 / ((n : ℝ) + 1)) (by positivity)
    refine measurable_of_tendsto_metrizable (fun n ↦ hPm (N₀ n) (D n))
      (tendsto_pi_nhds.2 fun U ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc _ ≤ 1 / ((n : ℝ) + 1) := happ n (tp U)
      _ ≤ 1 / ((n₀ : ℝ) + 1) := by gcongr
      _ < ε := hn₀
  have hYb : ∀ p, |Y p| ≤ ‖Y‖ := fun p ↦ by
    simpa [Real.norm_eq_abs] using Y.norm_coe_le_norm p
  have hYi : Integrable (fun U ↦ Y (tp U))
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
    Integrable.of_bound hYm.aestronglyMeasurable ‖Y‖
      (ae_of_all _ fun U ↦ (Real.norm_eq_abs _).trans_le (hYb _))
  suffices h : ∀ ε > 0, |∫ U, Y (tp U)
      ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))| ≤ ε by
    by_contra hne
    have h1 := h _ (half_pos (abs_pos.2 hne))
    linarith [abs_pos.2 hne]
  intro ε hε
  obtain ⟨N₀, D, hD, happ⟩ := happrox ε hε
  have hpoly : ∫ U, expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).1 ⬝ᵥ
        (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).2) /
      Real.exp (β * (S (tp U).1 ⬝ᵥ S (tp U).2))
        ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) = 0 :=
    integral_transportedPair_div_expGram_eq_zero ρ ν hβ.le hμG hper μ bond hinj hbond hSm
      (fun x j ↦ abs_blockRealCoord_le_one _ x j)
      (fun x y ↦ prod_bondWeight_eq_exp_blockRealCoord _ β x y) D hD
  have hPi : Integrable (fun U ↦ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).1 ⬝ᵥ
        (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).2) /
      Real.exp (β * (S (tp U).1 ⬝ᵥ S (tp U).2)))
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
    refine Integrable.of_bound (hPm N₀ D).aestronglyMeasurable (‖Y‖ + ε)
      (ae_of_all _ fun U ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := happ (tp U)
    have h2 := hYb (tp U)
    have h3 := abs_sub_abs_le_abs_sub (expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).1 ⬝ᵥ
        (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).2) /
      Real.exp (β * (S (tp U).1 ⬝ᵥ S (tp U).2))) (Y (tp U))
    linarith
  have hsplit : ∫ U, Y (tp U) ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      ∫ U, (Y (tp U) - expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).1 ⬝ᵥ
        (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (tp U).2) /
      Real.exp (β * (S (tp U).1 ⬝ᵥ S (tp U).2)))
        ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
    rw [integral_sub hYi hPi, hpoly, sub_zero]
  rw [hsplit]
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ _U, ε ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun U ↦ (abs_sub_comm _ _).trans_le (happ (tp U)))
    _ = ε := by simp

end Antisymmetry

end LatticeGauge
