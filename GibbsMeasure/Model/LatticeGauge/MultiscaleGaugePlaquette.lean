/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalCoulombGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobal
public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Distance
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate

/-!
# The multiscale Green function bounds under plaquette smallness

rs17 solution §51.5: the local hypotheses of the multiscale bounds of
`LatticeGauge.Multiscale.MultiscaleGauge` (near every site `x`, in some gauge, the links within
`3 R₀ ℓ(x)` within `α ℓ(x)⁻¹` of `1` and their divergence within `α ℓ(x)⁻²` of `0`) follow from
the variable-scale plaquette condition `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ℓ(p)` the scale of the layer of
the base site of `p`: a separated geometry has layer at least `j(x) - 1` on a box of side of
order `ℓ(x)` around `x` (`local_layers_radius`), so the plaquettes there are within `L² ε ℓ(x)⁻²`
of `1`, and the local Coulomb gauge of that box (`exists_local_gauge_linkDivergence_le`, rs17
§51.4) gives both bounds with `α = C ε`.

## Main statements

* `exists_local_adjoint_gauge_of_norm_plaquette_le`: the same original gauge controls the
  original connection and the induced `selfAdjoint.adjointColour` connection;
* `exists_local_gauge_of_norm_plaquette_le`: **rs17 §51.5**, the local gauges at every site from
  the variable-scale plaquette condition, on a torus of side at least `ν₁ L^k`;
* `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`: scalar cell-kernel value and
  gradient estimates under plaquette smallness, for a kernel near the axial cell sum;
* `exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette`: the same for the
  identity-transport contour kernel, with no link or divergence hypothesis.
* `exists_isCellAverage_gaugeAverageKernel_of_plaquette`: the cell lower bound on every volume;
* `exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette`: both
  mixed patch energies for the identity-transport contour kernel on every volume.

The pointwise, scale-weighted and mixed Hilbert estimates hold for representations acting
on the original transports before contour averaging, including the physical adjoint kernel.
The coarse inverse uses that same kernel on every volume. Its change from cell sums to means
is exact, including the printed `(d - 4) / 2` powers. The physical mixed scalar endpoint
(52.14) is proved in `MultiscaleGaugeMixed.exists_mixed_adjointColour_bounds_of_plaquette`;
both actual Landau bounds (52.20) are proved in `MultiscaleGaugeLandau`.

The estimates hold for every `L ≥ 2`. The general cell-kernel theorem requires a torus of
side at least `ν₀ L^k`; the actual gauge-average theorem removes this size restriction by
the periodic lift rs17 (51.19). The mixed Landau endpoint is in `MultiscaleGaugeLandau`. This file
proves scalar analogues of the value and covariant-gradient estimates rs17 (51.18), and
of the mixed Hilbert estimates (52.2).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-- The adjoint divergence retains the original divergence cancellation. -/
theorem norm_divergence_adjointColour_le {X ι A κ : Type*}
    [AddCommGroup X] [Fintype ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (e : ι → X) (U : LatticeLink X ι → unitary A) (x : X) {α β : ℝ}
    (hU : ∀ μ, ‖(U ⟨x - e μ, μ⟩ : A) - 1‖ ≤ α ∧ ‖(U ⟨x, μ⟩ : A) - 1‖ ≤ α)
    (hdiv : ‖divergence e (fun l ↦ (U l : A)) x‖ ≤ β) :
    ‖divergence e (fun l ↦ (selfAdjoint.adjointColour b τ hτ hb (U l) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 * β + 2 * Fintype.card ι * α ^ 2) := by
  rw [divergence_apply] at hdiv ⊢
  refine (selfAdjoint.norm_sum_adjointColour_sub_le b hτ hb univ
    (fun μ ↦ U ⟨x - e μ, μ⟩) (fun μ ↦ U ⟨x, μ⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
  apply add_le_add (mul_le_mul_of_nonneg_left hdiv zero_le_two)
  calc
    _ ≤ ∑ _ : ι, (α ^ 2 + α ^ 2) := by
      exact sum_le_sum fun μ _ ↦ add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (hU μ).1 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hU μ).2 2)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

section Local

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- The plaquettes of the box of side `2 K + 2` with corner `x - K` lie within `d (3 K + 2)` of
`x`. -/
theorem torusDist_site_le_of_inCornerBox_sub [LT ι] {n : ℕ} [NeZero n]
    {p : LatticePlaquette (ι → ZMod n) ι} {x : ι → ZMod n} {K : ℕ}
    (hp : p.InCornerBox (fun ν ↦ x ν - (K : ZMod n)) (2 * K + 2)) :
    torusDist x p.site ≤ Fintype.card ι * (3 * K + 2) := by
  have h1 := torusDist_site_le_of_inCornerBox hp
  have e : (fun ν ↦ x ν - (K : ZMod n)) = x + fun _ ↦ ((-(K : ℤ) : ℤ) : ZMod n) := by
    funext ν
    simp [sub_eq_add_neg]
  have h2 := torusDist_add_intCast_le x fun _ ↦ -(K : ℤ)
  rw [← e] at h2
  have h3 := torusDist_triangle x (fun ν ↦ x ν - (K : ZMod n)) p.site
  have h4 := torusDist_comm x (fun ν ↦ x ν - (K : ZMod n))
  have h5 := torusDist_comm (fun ν ↦ x ν - (K : ZMod n)) p.site
  simp only [Int.natAbs_neg, Int.natAbs_natCast, sum_const, card_univ, nsmul_eq_mul] at h2
  push_cast at h1
  linarith only [h1, h2, h3, h4, h5]

/-- A plaquette within `r ℓ(x)` of `x`, for a geometry separated by `2 r L`, has scale at least
`ℓ(x) / L`: `ε ℓ(p)⁻² ≤ L² ε ℓ(x)⁻²` (rs17 §51.5). -/
theorem div_layerScale_sq_le_of_torusDist_le {n : ℕ} [NeZero n] {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ r : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hr : 0 ≤ r) (hϱ : 2 * r * L ≤ ϱ) {x y : ι → ZMod n}
    (hy : torusDist x y ≤ r * layerScale L k Ω x) {ε : ℝ} (hε : 0 ≤ ε) :
    ε / layerScale L k Ω y ^ 2 ≤ L ^ 2 * ε / layerScale L k Ω x ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨h1, -, -⟩ := local_layers_radius hL hΩ hsep hr hϱ hy
  have hy0 : 0 < layerScale L k Ω y := layerScale_pos (by omega) y
  have hx0 : 0 < layerScale L k Ω x := layerScale_pos (by omega) x
  have hxy : layerScale L k Ω x ≤ L * layerScale L k Ω y :=
    (pow_le_mul_pow_sub_one hL1 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h1) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : layerScale L k Ω x ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω y ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx0.le hxy 2
  nlinarith only [mul_le_mul_of_nonneg_left hsq hε]

variable (ι) in
/-- **rs17 §51.5: the local gauges of the multiscale bounds from plaquette smallness.** For
`L ≥ 1` and a radius factor `r₀` there are `ε₁ > 0`, `C`, a separation `ϱ₁` and `ν₁` such that on
every torus `(ℤ/n)^ι` with `n ≥ ν₁ L^k`, for nested domains separated by `ϱ₁` and every gauge
field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for every plaquette (`ℓ(p)` the scale of its base site),
`ε ≤ ε₁`, near every site `x` there is a gauge `g` with `‖U^g(l) - 1‖ ≤ C ε ℓ(x)⁻¹` on the links
within `r₀ ℓ(x)` of `x` and `‖d₀* U^g‖ ≤ C ε ℓ(x)⁻²` there: the box of side of order `ℓ(x)`
around `x` has plaquettes within `L² ε ℓ(x)⁻²` of `1`
(`div_layerScale_sq_le_of_torusDist_le`), and its local Coulomb gauge
(`exists_local_gauge_linkDivergence_le`) gives the bounds. -/
theorem exists_local_gauge_of_norm_plaquette_le (A : Type*) [CStarAlgebra A]
    [FiniteDimensional ℂ A] {L : ℕ} (hL : 1 ≤ L) (r₀ : ℝ) :
    ∃ ε₁ > 0, ∃ C ≥ 0, ∃ ϱ₁ : ℝ, ∃ ν₁ : ℕ, ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)), (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ν₁ * L ^ k ≤ n →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ x : ι → ZMod n, ∃ g : (ι → ZMod n) → unitary A,
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ r₀ * layerScale L k Ω x →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) - 1‖ ≤ C * ε / layerScale L k Ω x) ∧
        ∀ z, torusDist x z ≤ r₀ * layerScale L k Ω x →
          ‖divergence (Pi.single · 1) (fun l ↦ ((gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g U l : unitary A) : A)) z‖ ≤
            C * ε / layerScale L k Ω x ^ 2 := by
  classical
  set d := Fintype.card ι
  set R := ⌈r₀⌉₊
  obtain ⟨ε₀, hε₀, C₀, hC₀, h⟩ := exists_local_gauge_linkDivergence_le A (ι := ι) R
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set r₁ : ℝ := d * (3 * R + 8)
  refine ⟨min (ε₀ / L ^ 2) (1 / L ^ 2), by positivity, C₀ * L ^ 2, by positivity, 2 * r₁ * L,
    2 * (R + 2) + 4, fun n _ k Ω hΩ hsep hn U ε hε0 hε hU x ↦ ?_⟩
  set m : ℕ := L ^ layer k Ω x
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (m : ℝ) = layerScale L k Ω x := by simp [m, layerScale]
  have hmk : m ≤ L ^ k := Nat.pow_le_pow_right (by omega) (layer_le k Ω x)
  have hk1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
  have hn' : 2 * ((R + 2) * m) + 4 ≤ n := by nlinarith only [hn, hmk, hk1]
  have hε1 : L ^ 2 * ε ≤ ε₀ := by
    have := hε.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hε2 : L ^ 2 * ε ≤ 1 := by
    have := hε.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (fun ν ↦ x ν - (((R + 2) * m : ℕ) : ZMod n)) (2 * ((R + 2) * m) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ L ^ 2 * ε / m ^ 2 := by
    intro p hp
    have h1 := torusDist_site_le_of_inCornerBox_sub hp
    have hp' : torusDist x p.site ≤ r₁ * layerScale L k Ω x := by
      rw [← hmR]
      push_cast at h1
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      simp only [r₁]
      nlinarith only [h1, hd, hm1]
    refine (hU p).trans ?_
    rw [hmR]
    exact div_layerScale_sq_le_of_torusDist_le hL hΩ hsep (by positivity) le_rfl hp' hε0
  obtain ⟨g, hg1, hg2⟩ := h n m hm hn' x U (L ^ 2 * ε) (by positivity) hε1 hbox
  have hx := layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) x
  refine ⟨g, fun l hl ↦ ?_, fun z hz ↦ ?_⟩
  · have hl' : torusDist l.site x ≤ R * m + 1 := by
      rw [torusDist_comm, hmR]
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil r₀) hx.le
      linarith only [hl, this]
    refine (hg1 l hl').trans (le_of_eq ?_)
    rw [hmR]
    ring
  · have hz' : torusDist z x ≤ R * m := by
      rw [torusDist_comm, hmR]
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil r₀) hx.le
      linarith only [hz, this]
    refine (hg2 z hz').trans ?_
    rw [hmR]
    have hsq : (L ^ 2 * ε) ^ 2 ≤ L ^ 2 * ε := by
      nlinarith only [hε2, mul_nonneg (sq_nonneg (L : ℝ)) hε0]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hC₀]

/-- The original local Coulomb gauges induce adjoint colour gauges with both link and
inverse-square divergence bounds. Constants are fixed before volume, depth and domains.
The original connection is also controlled on the extra collar needed for holonomy curls.
This supplies the representation input to the mixed endpoint in `MultiscaleGaugeLandau`. -/
theorem exists_local_adjoint_gauge_of_norm_plaquette_le
    (A : Type*) [CStarAlgebra A]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L : ℕ} (hL : 1 ≤ L) (r₀ : ℝ) :
    ∃ ε₁ > 0, ∃ C ≥ 0, ∃ D ≥ 0, ∃ ϱ₁ : ℝ, ∃ ν₁ : ℕ,
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ν₁ * L ^ k ≤ n →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ x : ι → ZMod n, ∃ g : (ι → ZMod n) → unitary A,
        let Ug := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
        let R := selfAdjoint.adjointColour b τ hτ hb
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist x l.site ≤ (r₀ + 1) * layerScale L k Ω x →
          ‖(Ug l : A) - 1‖ ≤ C * ε / layerScale L k Ω x) ∧
        (∀ z, torusDist x z ≤ (r₀ + 1) * layerScale L k Ω x →
          ‖divergence (Pi.single · 1) (fun l ↦ (Ug l : A)) z‖ ≤
            C * ε / layerScale L k Ω x ^ 2) ∧
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist x l.site ≤ r₀ * layerScale L k Ω x →
          ‖(gaugeLink (R ∘ g) (R ∘ U) l :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            D * ε / layerScale L k Ω x) ∧
        ∀ z, torusDist x z ≤ r₀ * layerScale L k Ω x →
          ‖divergence (Pi.single · 1) (fun l ↦ (gaugeLink (R ∘ g) (R ∘ U) l :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z‖ ≤
            D * ε / layerScale L k Ω x ^ 2 := by
  let : FiniteDimensional ℝ (selfAdjoint A) := b.finiteDimensional_of_finite
  let : FiniteDimensional ℂ A := selfAdjoint.finiteDimensional_of_finiteDimensional
  obtain ⟨ε₀, hε₀, C, hC, ϱ, ν, hlocal⟩ :=
    exists_local_gauge_of_norm_plaquette_le (ι := ι) A hL (r₀ + 1)
  let K := ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖
  have hK : 0 ≤ K := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  let D := K * (2 * C + (2 * Fintype.card ι + 1) * C ^ 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, C, hC, D, hD, ϱ, ν,
    fun n _ k Ω hΩ hsep hn U ε hε0 hε hU x ↦ ?_⟩
  obtain ⟨g, hlink, hdiv⟩ := hlocal n k Ω hΩ hsep hn U ε hε0
    (hε.trans (min_le_left _ _)) hU x
  let Ug := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
  let R := selfAdjoint.adjointColour b τ hτ hb
  have hmap (l) : gaugeLink (R ∘ g) (R ∘ U) l = R (Ug l) := by
    exact (congrFun (map_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) R g U) l).symm
  let m := layerScale L k Ω x
  have hm : 1 ≤ m := one_le_layerScale hL x
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hε1 : ε ≤ 1 := hε.trans (min_le_right _ _)
  have hsq : (C * ε / m) ^ 2 ≤ C ^ 2 * ε / m ^ 2 := by
    rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [hε0, hε1] : ε ^ 2 ≤ ε) (sq_nonneg C))
      (sq_nonneg m)
  have hmono {z} (hz : torusDist x z ≤ r₀ * m) : torusDist x z ≤ (r₀ + 1) * m := by
    linarith only [hz, hm0]
  refine ⟨g, hlink, hdiv, ?_, ?_⟩
  · intro l hl
    change _ ≤ D * ε / m
    rw [hmap]
    refine (selfAdjoint.norm_adjointColour_sub_one_le b hτ hb (Ug l)).trans ?_
    have hsmall := hlink l (hmono hl)
    have hscale : ε / m ^ 2 ≤ ε / m := div_le_div_of_nonneg_left hε0 hm0 (by nlinarith)
    have hsq' : (C * ε / m) ^ 2 ≤ C ^ 2 * (ε / m) := hsq.trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hscale (sq_nonneg C))
    have hbound := add_le_add (mul_le_mul_of_nonneg_left hsmall zero_le_two)
      ((pow_le_pow_left₀ (norm_nonneg _) hsmall 2).trans hsq')
    have hbound' := mul_le_mul_of_nonneg_left hbound hK
    dsimp only [D]
    calc
      _ ≤ K * (2 * (C * ε / m) + C ^ 2 * (ε / m)) := by
        exact hbound'
      _ ≤ _ := by
        have hc : C ^ 2 ≤ (2 * Fintype.card ι + 1) * C ^ 2 := by
          nlinarith only [sq_nonneg C, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hc (div_nonneg hε0 hm0.le)) hK
        calc
          _ ≤ K * (2 * (C * ε / m) +
              ((2 * Fintype.card ι + 1) * C ^ 2) * (ε / m)) := by
            gcongr
          _ = _ := by ring
  · intro z hz
    change _ ≤ D * ε / m ^ 2
    have heq : (fun l ↦ (gaugeLink (R ∘ g) (R ∘ U) l :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
        fun l ↦ (R (Ug l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      funext fun l ↦ congrArg Subtype.val (hmap l)
    rw [heq]
    refine (norm_divergence_adjointColour_le b τ hτ hb (Pi.single · 1) Ug z
      (α := C * ε / m) (β := C * ε / m ^ 2) ?_ (hdiv z (hmono hz))).trans ?_
    · intro μ
      refine ⟨hlink _ ?_, hlink _ (hmono hz)⟩
      have hstep := torusDist_add_single_le (M := n) (z - Pi.single μ 1) μ
      rw [sub_add_cancel, torusDist_comm] at hstep
      have hdist := (torusDist_triangle x z (z - Pi.single μ 1)).trans
        (add_le_add le_rfl hstep)
      change torusDist x (z - Pi.single μ 1) ≤ (r₀ + 1) * m
      linarith only [hdist, hz, hm]
    · have h := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ (2 : ℝ) * Fintype.card ι by positivity)
      have h' := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (2 * (C * ε / m ^ 2))) h) hK
      have hmore : 0 ≤ K * (C ^ 2 * ε / m ^ 2) := by positivity
      change K * (2 * (C * ε / m ^ 2) +
        2 * Fintype.card ι * (C * ε / m) ^ 2) ≤ D * ε / m ^ 2
      calc
        _ ≤ K * (2 * (C * ε / m ^ 2) +
            2 * Fintype.card ι * (C ^ 2 * ε / m ^ 2)) := h'
        _ ≤ K * (2 * (C * ε / m ^ 2) +
            2 * Fintype.card ι * (C ^ 2 * ε / m ^ 2)) +
            K * (C ^ 2 * ε / m ^ 2) := le_add_of_nonneg_right hmore
        _ = _ := by dsimp only [D]; ring

end Local

/-! ### Scalar Green bounds under plaquette smallness -/

section Main

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- Scalar cell-kernel value and gradient bounds under plaquette smallness: a reduction of
T. Bałaban, CMP 99 (1985) (3.42), Corollaries 3.5–3.6, for an averaging kernel within
`δ` of the axial cell sum. For every `L ≥ 2`, `a > 0` and `γ > 0` there are `B`, `δ' > 0`, `ϱ₀`,
`δ₀ > 0`, `ε₁ > 0` and `ν₀` such that on every torus `(ℤ/n)^ι` with `n ≥ ν₀ L^k`, for every
multiscale geometry separated by `ϱ₀`, every averaging kernel within `δ ≤ δ₀` of the axial cell
sum with cell lower bound `γ`, and every gauge field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₁`,
`G'(U) = B_U⁻¹` satisfies, for `f` on the cell of a corner `c` with `‖f‖ ≤ m₀`,
`‖(G'(U) f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀` and `‖(D_U G'(U) f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`.
The local gauges of `exists_norm_inv_multiscaleOperator_cellKernel_le` are supplied by
`exists_local_gauge_of_norm_plaquette_le`. This general-kernel reduction keeps `n ≥ ν₀ L^k`;
the actual contour-average theorem below removes that restriction by rs17 (51.19). -/
theorem exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  obtain ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, hmain⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le ι κ hL ha hγ
  obtain ⟨ε₂, hε₂, C, hC, ϱ₁, ν₁, hloc⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (by omega : 1 ≤ L)
    (3 * comparisonRadius (Fintype.card ι) L)
  refine ⟨B, δ', max ϱ₀ ϱ₁, α₀ / 2, min ε₂ (α₀ / (2 * (C + 1))), ν₁, hB, hδ', by positivity,
    by positivity, fun n _ k Ω hgeom hn hsep o ho ho' U M δ hM hδ hδ₀ hQ ε hε0 hε hU ↦ ?_⟩
  have hsep' {ϱ : ℝ} (hϱ : ϱ ≤ max ϱ₀ ϱ₁) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hCε : C * ε ≤ α₀ / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1
      (hε.trans (min_le_right _ _))
    nlinarith only [h1, hε0]
  exact hmain n k Ω hgeom (hsep' (le_max_left _ _)) o ho ho' U M δ hM hδ hQ
    (C * ε) (by positivity) (by linarith only [hCε, hδ₀]) fun x ↦
      hloc n k Ω hgeom.nested (hsep' (le_max_right _ _)) hn U ε hε0
        (hε.trans (min_le_left _ _)) hU x

/-- Scalar Green bounds for represented original contour transports on large tori, analogous to
T. Bałaban, CMP 99 (1985) (3.19), (3.42), Corollaries 3.5–3.6, and rs17 §51.4–51.5.
For every `L ≥ 2` and `a > 0` there are `B`, `δ' > 0`, `ϱ₀`, `ε₁ > 0` and `N₀` such that on the
finest torus `(ℤ/L^K N)^ι` of the tower, `N ≥ N₀`, for every multiscale geometry of depth `k ≤ K`
separated by `ϱ₀` and every gauge field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for every plaquette (`ℓ(p)`
the scale of its base site), `ε ≤ ε₁`, the operator `B` with the gauge average over any choice of
contours is invertible and `G'(U) = B⁻¹` satisfies `‖(G'(U) f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀` and
`‖(D_U G'(U) f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀` for `f` on the cell of a corner `c`, `‖f‖ ≤ m₀`.
No link or divergence hypothesis: the local gauges of
`exists_norm_inv_multiscaleOperator_gaugeAverage_le` are supplied by
`exists_local_gauge_of_norm_plaquette_le`, its corner plaquette bound with `ε₀ = L² ε` by
`div_layerScale_sq_le_of_torusDist_le`. The size `N ≥ N₀` is removed in
`exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette`. -/
theorem exists_isUnit_multiscaleOperator_gaugeAverage_of_plaquette_of_le_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ ε₁ : ℝ, ∃ N₀ : ℕ, 0 ≤ B ∧ 0 < δ' ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → N₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsUnit (multiscaleOperator L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a) ∧
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ
            f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ ((multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ
            f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  set d := Fintype.card ι
  obtain ⟨B, δ', ϱ₀, α₀, ε₁, hB, hδ', hα₀, hε₁, hmain⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverage_le_map ι κ ρ hCρ hρ hL ha
  obtain ⟨γ₁, ε₃, hγ₁, hε₃, hcell⟩ := exists_isCellAverage_gaugeAverageKernel_map ι κ ρ hCρ hρ hL ha
  obtain ⟨ε₂, hε₂, C, hC, ϱ₁, ν₁, hloc⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (by omega : 1 ≤ L) (3 * comparisonRadius d L)
  set Cd := Cρ * gaugeAverageConst d
  have hCd : 0 ≤ Cd := mul_nonneg hCρ (by simp only [gaugeAverageConst]; positivity)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set r₂ : ℝ := 4 * (d + 1) * L
  set ϱ₂ := max (max ϱ₀ ϱ₁) (2 * r₂ * L)
  refine ⟨B, δ', ϱ₂, min (min (ε₂ / (Cρ + 1)) (min ε₁ ε₃ / L ^ 2))
      (α₀ / (C * Cρ + Cd * L ^ 2 + 1)),
    max ν₁ (2 * ((2 * d + 3) * L + 1)), hB, hδ', by positivity,
    fun N K _ k Ω hgeom hkK hN hsep o ho ho' F hF U ε hε0 hε hU ↦ ?_⟩
  have hsep' {ϱ : ℝ} (hϱ : ϱ ≤ ϱ₂) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hN1 : 2 * ((2 * d + 3) * L + 1) ≤ L * N :=
    ((le_max_right _ _).trans hN).trans (Nat.le_mul_of_pos_left N (by omega))
  have hn : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkK) ((le_max_left _ _).trans hN)
  have hε₀ : L ^ 2 * ε ≤ min ε₁ ε₃ := by
    have := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hα : C * (Cρ * ε) + Cd * (L ^ 2 * ε) ≤ α₀ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < C * Cρ + Cd * L ^ 2 + 1)).1
      (hε.trans (min_le_right _ _))
    nlinarith only [h1, hε0]
  have hε₂ : Cρ * ε ≤ ε₂ := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1
      (hε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    nlinarith only [hh, hε0]
  have hUρ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p =
        ρ (plaquetteHolonomy (Pi.single · 1) U p) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
        map_pathHolonomy]
    rw [he]
    exact (hρ _).trans ((mul_le_mul_of_nonneg_left (hU p) hCρ).trans_eq (by ring))
  have hcorner : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (d + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          L ^ 2 * ε / layerScale L k Ω c ^ 2 := fun c _ p hp ↦ by
    refine (hU p).trans ?_
    rw [torusDist_comm] at hp
    exact div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested (hsep' (le_max_right _ _))
      (by positivity) le_rfl hp hε0
  obtain ⟨-, hQ⟩ := hcell N K k Ω hgeom hkK hN1 o ho ho' F hF U (L ^ 2 * ε) (by positivity)
    (hε₀.trans (min_le_right _ _)) hcorner
  refine ⟨hQ.isUnit_multiscaleOperator hgeom ha.le hγ₁, fun c hc f m₀ hfc hm x ↦ ?_⟩
  exact hmain N K k Ω hgeom hkK hN1 (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho'
    F hF U (L ^ 2 * ε) (by positivity) (hε₀.trans (min_le_left _ _)) hcorner (C * (Cρ * ε))
    (by positivity) hα (fun x ↦ hloc (towerSize L N K) k Ω hgeom.nested
      (hsep' ((le_max_right _ _).trans (le_max_left _ _))) hn (ρ ∘ U) (Cρ * ε)
      (mul_nonneg hCρ hε0) hε₂ hUρ x) c hc f m₀ hfc hm x

/-- The identity representation specialization, with its original statement. -/
theorem exists_isUnit_multiscaleOperator_gaugeAverage_of_plaquette_of_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ ε₁ : ℝ, ∃ N₀ : ℕ, 0 ≤ B ∧ 0 < δ' ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → N₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsUnit (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a) ∧
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  have h := exists_isUnit_multiscaleOperator_gaugeAverage_of_plaquette_of_le_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  exact h

open Abelian in
/-- Scalar Green bounds for represented original contour transports on every torus of the tower,
analogous to T. Bałaban, CMP 99 (1985) (3.19), (3.42), Corollaries 3.5–3.6, and rs17 §51.4–51.6.
For every `L ≥ 2` and `a > 0` there are `B`,
`δ' > 0`, `ϱ₀` and `ε₁ > 0` such that on the finest torus `(ℤ/L^K N)^ι` of the tower, for every
`N ≥ 1`, every multiscale geometry of depth `k ≤ K` separated by `ϱ₀` and every gauge field with
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for every plaquette (`ℓ(p)` the scale of its base site), `ε ≤ ε₁`, the
operator `G'(U)` with the gauge average over any choice of contours satisfies
`‖(G'(U) f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀` and `‖(D_U G'(U) f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`
for `f` on the cell of a corner `c`, `‖f‖ ≤ m₀`. Small tori by the periodic lift rs17 (51.19)
(`Model/LatticeGauge/MultiscaleCover`): on `(ℤ/L^K q N)^ι`, `q = N₀ + 1`
(`exists_isUnit_multiscaleOperator_gaugeAverage_of_plaquette_of_le`), the operator of the
pulled-back domains and field intertwines with `B` (`multiscaleOperator_filter_torusReduce_mulVec`,
`gaugeAverageKernel_filter_torusReduce`), the pulled-back source is the sum of its restrictions to
the `≤ q^d` lifted cells (`card_filter_torusReduce_le`), and the layer distance to a lifted cell
is at least the distance to the cell (`infLayerDist_le_infLayerDist_filter_torusReduce`).
This gives the scalar identity-transport analogue of rs17 (51.18) on every periodic volume.
The physical mixed Landau endpoint of §52 is proved in `MultiscaleGaugeLandau`. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ
            f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ ((multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ
            f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  obtain ⟨B, δ', ϱ₀, ε₁, N₀, hB, hδ', hε₁, hmain⟩ :=
    exists_isUnit_multiscaleOperator_gaugeAverage_of_plaquette_of_le_map ι κ ρ hCρ hρ hL ha
  refine ⟨((N₀ + 1 : ℕ) : ℝ) ^ Fintype.card ι * B, δ', ϱ₀, ε₁, by positivity, hδ', hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε0 hε hU c hc f m₀ hfc hm x ↦ ?_⟩
  have hNP : N ∣ (N₀ + 1) * N := Dvd.intro_left _ rfl
  have : NeZero ((N₀ + 1) * N) := ⟨Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne N)⟩
  have hK : towerSize L N K ∣ towerSize L ((N₀ + 1) * N) K := towerSize_dvd_towerSize hNP K
  have hq : towerSize L ((N₀ + 1) * N) K = (N₀ + 1) * towerSize L N K := by
    rw [towerSize_eq, towerSize_eq]
    ring
  have hL0 : 0 < L := by omega
  have hLk : L ^ k ∣ towerSize L N K := hgeom.pow_dvd
  have hN₀ : N₀ ≤ (N₀ + 1) * N :=
    (Nat.le_succ N₀).trans (Nat.le_mul_of_pos_right _ (NeZero.pos N))
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm x)
  -- the data pulled back to `(ℤ/L^K (N₀ + 1) N)^ι`
  have hgeom' := hgeom.filter_torusReduce hK
  have hsep' : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) j,
      ∀ y ∈ (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L ((N₀ + 1) * N) K)))).dist x y :=
    fun j hj hjk x hx y hy ↦ (hsep j hj hjk _ (by simpa using hx) _ (by simpa using hy)).trans_le
      (by exact_mod_cast dist_torusReduce_le hK x y)
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ U ⟨torusReduce ι hK l.site, l.dir⟩) p :
        unitary A) : A) - 1‖ ≤
          ε / layerScale L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) p.site ^ 2 := by
    intro p
    rw [plaquetteHolonomy_comp_map (torusReduce ι hK) (torusReduce_single hK) U p]
    simp only [layerScale, layer_filter_torusReduce]
    exact hU _
  obtain ⟨hBu, hbd⟩ := hmain ((N₀ + 1) * N) K k _ hgeom' hkK hN₀ hsep' o ho ho' F hF _ ε hε0 hε hU'
  have hcomm : ∀ v : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      (multiscaleOperator L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j))
          (fun l ↦ ρ (U ⟨torusReduce ι hK l.site, l.dir⟩))
          (cellKernelMatrix L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j))
            (fun c x ↦ gaugeAverageKernel L ((N₀ + 1) * N) K F k
              (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j))
              (fun l ↦ U ⟨torusReduce ι hK l.site, l.dir⟩) c x ρ)) a *ᵥ
          fun s ↦ v (torusReduce ι hK s.1, s.2)) =
        fun s ↦ (multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a *ᵥ v)
          (torusReduce ι hK s.1, s.2) := fun v ↦ by
    have hcover := multiscaleOperator_filter_torusReduce_mulVec hK hL0 hLk Ω (ρ ∘ U)
      (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) a v
    exact (congrArg (fun M : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) →
      (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) →
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦ multiscaleOperator L k
      (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j))
      (fun l ↦ ρ (U ⟨torusReduce ι hK l.site, l.dir⟩))
      (cellKernelMatrix L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) M) a *ᵥ
        fun s ↦ v (torusReduce ι hK s.1, s.2))
      (gaugeAverageKernel_filter_torusReduce (κ := κ) hNP F hkK Ω U
        ρ)).trans hcover
  -- the pulled-back source on the lifted cells
  have hfg : (fun s : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ ↦
      f (torusReduce ι hK s.1, s.2)) =
      ∑ c' ∈ univ.filter (torusReduce ι hK · = c),
        fun s : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ ↦
        if layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) s.1 = c' then
          f (torusReduce ι hK s.1, s.2) else 0 := by
    funext s
    rw [Finset.sum_apply, sum_ite_eq]
    simp only [mem_filter, mem_univ, true_and, torusReduce_layerCorner hK hLk]
    split_ifs with h1
    · rfl
    · by_contra h2
      exact h1 (hfc _ h2)
  obtain ⟨x, rfl⟩ := exists_torusReduce_eq hK x
  have hcard : (#(univ.filter (torusReduce ι hK · = c)) : ℝ) ≤
      ((N₀ + 1 : ℕ) : ℝ) ^ Fintype.card ι := by
    exact_mod_cast card_filter_torusReduce_le hK hq c
  have hscale : layerScale L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) x =
      layerScale L k Ω (torusReduce ι hK x) := by
    simp only [layerScale, layer_filter_torusReduce]
  -- the bounds on each lifted cell
  have hcell : ∀ c' ∈ univ.filter (torusReduce ι hK · = c),
      ∃ hc' : layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c' = c',
      Real.exp (-(δ' * infLayerDist L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j))
        (cellSites L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c')
        (cellSites_nonempty hc') x)) ≤
      Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
        (torusReduce ι hK x))) := by
    intro c' hc'
    obtain ⟨-, rfl⟩ := mem_filter.1 hc'
    have hc'' := layerCorner_filter_torusReduce_eq_self hK hL0 hLk Ω hc
    refine ⟨hc'', Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ'.le))⟩
    exact infLayerDist_le_infLayerDist_filter_torusReduce hK hLk Ω hc'' hc x
  have hsrc : ∀ c' : ι → ZMod (towerSize L ((N₀ + 1) * N) K),
      (∀ y : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ,
        (fun s : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ ↦
        if layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) s.1 =
        c' then f (torusReduce ι hK s.1, s.2) else 0) y ≠ 0 →
        layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) y.1 = c') ∧
      ∀ y, ‖euclideanField (fun s : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ ↦
        if layerCorner L k
        (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) s.1 = c' then
          f (torusReduce ι hK s.1, s.2) else 0) y‖ ≤ m₀ := fun c' ↦ by
    refine ⟨fun y hy ↦ by_contra fun hne ↦ hy (by simp [hne]), fun y ↦ ?_⟩
    by_cases hy : layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) y = c'
    · have e : euclideanField (fun s : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ ↦
          if layerCorner L k
          (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) s.1 = c' then
            f (torusReduce ι hK s.1, s.2) else 0) y = euclideanField f (torusReduce ι hK y) := by
        ext i
        simp [euclideanField, hy]
      rw [e]
      exact hm _
    · have e : euclideanField (fun s : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × κ ↦
          if layerCorner L k
          (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) s.1 = c' then
            f (torusReduce ι hK s.1, s.2) else 0) y = 0 := by
        ext i
        simp [euclideanField, hy]
      rw [e, norm_zero]
      exact hm0
  have hsurj : Function.Surjective (torusReduce ι hK) := fun y ↦ exists_torusReduce_eq hK y
  have hscale0 : 0 ≤ layerScale L k Ω (torusReduce ι hK x) := (layerScale_pos hL0 _).le
  constructor
  · refine (norm_euclideanField_inv_mulVec_le_of_comp hsurj hcomm hBu hfg (β := B *
      layerScale L k Ω (torusReduce ι hK x) ^ 2 * Real.exp (-(δ' * infLayerDist L k Ω
        (cellSites L k Ω c) (cellSites_nonempty hc) (torusReduce ι hK x))) * m₀)
      fun c' hc' ↦ ?_).trans ?_
    · obtain ⟨hc'', hexp⟩ := hcell c' hc'
      refine ((hbd c' hc'' _ m₀ (hsrc c').1 (hsrc c').2 x).1).trans ?_
      rw [hscale]
      gcongr
    · have : 0 ≤ B * layerScale L k Ω (torusReduce ι hK x) ^ 2 * Real.exp (-(δ' * infLayerDist
          L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) (torusReduce ι hK x))) * m₀ := by
        positivity
      nlinarith only [mul_le_mul_of_nonneg_right hcard this]
  · intro μ
    refine (norm_euclideanField_mulVec_inv_mulVec_le_of_comp (r := (x, μ))
      (ρ := fun p : (ι → ZMod (towerSize L ((N₀ + 1) * N) K)) × ι ↦ (torusReduce ι hK p.1, p.2))
      hsurj hcomm hBu
      (covariantDiffMatrix_comp_map_mulVec (torusReduce ι hK) (torusReduce_single hK) (ρ ∘ U)) hfg
      (β := B * layerScale L k Ω (torusReduce ι hK x) * Real.exp (-(δ' * infLayerDist L k Ω
        (cellSites L k Ω c) (cellSites_nonempty hc) (torusReduce ι hK x))) * m₀)
      fun c' hc' ↦ ?_).trans ?_
    · obtain ⟨hc'', hexp⟩ := hcell c' hc'
      refine ((hbd c' hc'' _ m₀ (hsrc c').1 (hsrc c').2 x).2 μ).trans ?_
      rw [hscale]
      gcongr
    · have : 0 ≤ B * layerScale L k Ω (torusReduce ι hK x) * Real.exp (-(δ' * infLayerDist
          L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) (torusReduce ι hK x))) * m₀ := by
        positivity
      nlinarith only [mul_le_mul_of_nonneg_right hcard this]

/-- The identity representation specialization, with its original statement. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  have h := exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  exact h

/-- Scalar value and covariant-gradient bounds with both scale powers and an exponential
weight, at the original represented contour kernel on every periodic volume. The constants
precede the volume, depth, domains, rate and weight. This supplies (52.18), in particular
its two required powers `m = 0` and `m = 2`. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_weighted_le_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ B t₀ ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ x y, w x ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x y + w y) →
      ∀ (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (H : ℝ),
      (∀ y, layerScale L k Ω y ^ (m + 2) * ‖euclideanField f y‖ ≤
        H * Real.exp (-(t * w y))) → ∀ x : ι → ZMod (towerSize L N K),
      let G := (multiscaleOperator L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)) a)⁻¹
      layerScale L k Ω x ^ m * ‖euclideanField (G *ᵥ f) x‖ ≤
        B * H * Real.exp (-(t * w x)) ∧
      ∀ μ, layerScale L k Ω x ^ (m + 1) *
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ (G *ᵥ f)) (x, μ)‖ ≤
          B * H * Real.exp (-(t * w x)) := by
  classical
  obtain ⟨B₀, δ, ϱ₀, ε₁, hB₀, hδ, hε₁, hmain⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette_map ι κ ρ hCρ hρ hL ha
  set d := Fintype.card ι
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  set ϱ₁ := max ϱ₀ (2 + 4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ)
  have hϱ' : 2 + 4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ ≤ ϱ₁ := le_max_right _ _
  have hX : 0 ≤ 4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ := by positivity
  have hϱ : 1 < ϱ₁ := by linarith only [hϱ', hX]
  have hkey : (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L ≤ δ / 4 * (ϱ₁ - 1) := by
    have he : δ / 4 * (4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ) =
        (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L := by field_simp
    have hh := mul_le_mul_of_nonneg_left (by linarith only [hϱ'] :
      4 * (((m + 2 : ℕ) : ℝ) + 8 * d) * Real.log L / δ ≤ ϱ₁ - 1) (by positivity : 0 ≤ δ / 4)
    rwa [he] at hh
  have hq : ((m + 2 : ℕ) : ℝ) * Real.log L ≤ δ / 2 / 2 * (ϱ₁ - 1) := by
    have hh : 0 ≤ 8 * (d : ℝ) * Real.log L := by positivity
    linarith only [hkey, hh]
  have hsum : 2 * (d : ℝ) * Real.log L ≤ δ / 2 / 2 / 2 * (ϱ₁ - 1) := by
    have hh : 0 ≤ ((m + 2 : ℕ) : ℝ) * Real.log L := by positivity
    have hh' : 0 ≤ (d : ℝ) * Real.log L := by positivity
    linarith only [hkey, hh, hh']
  let C := B₀ * Real.exp (δ * d) * (L : ℝ) ^ (m + 2) *
    (Real.exp (δ / 2 / 2 * d) * layerSumConst d L (δ / 2 / 2))
  have hS : 0 < layerSumConst d L (δ / 2 / 2) :=
    layerSumConst_pos d L (by omega) (by positivity)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, δ / 2, ϱ₁, ε₁, hC, by positivity, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htδ w hw f H hf x ↦ ?_⟩
  have hsep₀ := fun j hj hjk y hy z hz ↦
    (mul_le_mul_of_nonneg_right (le_max_left ϱ₀ _) (by positivity :
      (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt (hsep j hj hjk y hy z hz)
  have hcell := hmain N K k Ω hgeom hkK hsep₀ o ho ho' F hF U ε hε hε₁ hU
  let G := (multiscaleOperator L k Ω (ρ ∘ U)
    (cellKernelMatrix L k Ω (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)) a)⁻¹
  have hH : 0 ≤ H := by
    have hh := hf x
    exact nonneg_of_mul_nonneg_left
      ((mul_nonneg (pow_nonneg (layerScale_pos hgeom.one_le _).le _) (norm_nonneg _)).trans hh)
      (Real.exp_pos _)
  have hconst : (B₀ * Real.exp (2 * t * d)) * (L : ℝ) ^ (m + 2) *
      (Real.exp (δ / 2 / 2 * d) * layerSumConst d L (δ / 2 / 2)) ≤ C := by
    dsimp only [C]
    gcongr
    nlinarith only [htδ, mul_le_mul_of_nonneg_right htδ (Nat.cast_nonneg d)]
  constructor
  · have hh := norm_apply_le_of_forall_cell_of_weight hgeom hsep hϱ
      (euclideanFieldLinearMap _ κ ∘ₗ G.mulVecLin) id hB₀
      (fun c hc f m₀ hfc hm z ↦ (hcell c hc f m₀ hfc hm z).1)
      ht (half_pos hδ) (by linarith only [htδ]) w hw m hq hsum f hf x
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst hH) (Real.exp_pos _).le)
  · intro μ
    have hh := norm_apply_le_of_forall_cell_of_weight hgeom hsep hϱ
      (euclideanFieldLinearMap _ κ ∘ₗ (torusDiffMatrix (ρ ∘ U)).mulVecLin ∘ₗ G.mulVecLin)
      Prod.fst hB₀ (p := 1)
      (fun c hc f m₀ hfc hm z ↦ by rw [pow_one]; exact (hcell c hc f m₀ hfc hm z.1).2 z.2)
      ht (half_pos hδ) (by linarith only [htδ]) w hw (m + 1) hq
      hsum f hf (x, μ)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst hH)
      (Real.exp_pos _).le)

/-- Cell coercivity on every periodic volume from plaquette control near positive-layer
corners. A periodic cover only enlarges these local reads. Layer-zero cells need no
plaquette bound, so no regularity outside an outer Dirichlet domain is required. -/
theorem exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * ε) ∧
        IsCellAverage L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  obtain ⟨γ, ε₀, hγ, hε₀, hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_map_of_pos_layer ι κ ρ hCρ hρ hL ha
  let d := Fintype.card ι
  let q := 2 * ((2 * d + 3) * L + 1) + 1
  refine ⟨γ, ε₀, hγ, hε₀,
    fun N K _ k Ω hgeom hkK o ho ho' F hF U ε hε hε₁ hU ↦ ?_⟩
  have : NeZero (q * N) := ⟨Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne N)⟩
  have hNP : N ∣ q * N := Dvd.intro_left _ rfl
  have hK := towerSize_dvd_towerSize (L := L) hNP K
  have hgeom' := hgeom.filter_torusReduce hK
  have hN : 2 * ((2 * d + 3) * L + 1) ≤ L * (q * N) := by
    have hq : 2 * ((2 * d + 3) * L + 1) ≤ q := by dsimp only [q]; omega
    exact hq.trans ((Nat.le_mul_of_pos_right q (NeZero.pos N)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have hcorner : ∀ c,
      layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c = c →
      0 < layer k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L (q * N) K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L *
        layerScale L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c →
      ‖((plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U ⟨torusReduce ι hK l.site, l.dir⟩) p : unitary B) : B) - 1‖ ≤
        ε / layerScale L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c ^ 2 := by
    intro c hc hj p hp
    have hc' : layerCorner L k Ω (torusReduce ι hK c) = torusReduce ι hK c := by
      rw [← torusReduce_layerCorner hK hgeom.pow_dvd, hc]
    have hdist : torusDist (torusReduce ι hK p.site) (torusReduce ι hK c) ≤
        torusDist p.site c := by
      simpa only [torusDist_eq_dist] using
        (show ((cubeWallGraph ι (ZMod (towerSize L N K))).dist
          (torusReduce ι hK p.site) (torusReduce ι hK c) : ℝ) ≤
          (cubeWallGraph ι (ZMod (towerSize L (q * N) K))).dist p.site c by
            exact_mod_cast dist_torusReduce_le hK p.site c)
    rw [plaquetteHolonomy_comp_map (torusReduce ι hK) (torusReduce_single hK) U p]
    simp only [layerScale, layer_filter_torusReduce] at hp hj ⊢
    exact hU _ hc' hj _ (hdist.trans hp)
  obtain ⟨hM, hQ⟩ := hcell (q * N) K k _ hgeom' hkK hN o ho ho' F hF
    (fun l ↦ U ⟨torusReduce ι hK l.site, l.dir⟩) ε hε hε₁ hcorner
  rw [gaugeAverageKernel_filter_torusReduce (κ := κ) hNP F hkK Ω U ρ] at hM hQ
  exact ⟨hM.of_filter_torusReduce hK hgeom, hQ.of_filter_torusReduce hK hgeom⟩

/-- Uniform represented cell coercivity on every periodic volume. The original
background tower and its transport map descend from a cover of fixed multiplicity. -/
theorem exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          B) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * (L ^ 2 * ε)) ∧
        IsCellAverage L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  obtain ⟨γ, ε₀, hγ, hε₀, hcell⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map
      ι κ ρ hCρ hρ hL ha
  let r : ℝ := 4 * (Fintype.card ι + 1) * L
  refine ⟨γ, ε₀ / (L : ℝ) ^ 2, 2 * r * L, hγ, by positivity,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU ↦ ?_⟩
  refine hcell N K k Ω hgeom hkK o ho ho' F hF U (L ^ 2 * ε)
    (by positivity) (by rwa [le_div_iff₀ (by positivity), mul_comm] at hε₁)
    (fun c _ _ p hp ↦ ?_)
  refine (hU p).trans ?_
  rw [torusDist_comm] at hp
  exact div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested hsep
    (by dsimp only [r]; positivity) le_rfl hp hε

/-- The cell lower bound obtained from the represented comparison theorem. -/
theorem exists_isCellAverage_gaugeAverageKernel_of_plaquette_map {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          B) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsCellAverage L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hmain⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map
      ι κ ρ hCρ hρ hL ha
  refine ⟨γ, ε₁, ϱ, hγ, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU ↦ ?_⟩
  exact (hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU).2

/-- The identity-transport contour average controls every cell on every periodic volume.
The lower bound descends from a large torus before any weight or source is chosen. -/
theorem exists_isCellAverage_gaugeAverageKernel_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsCellAverage L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a γ := by
  have h := exists_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  exact h

/-- Coercivity of the physical adjoint contour average on every periodic volume.
The positive lower bound, smallness and separation precede the volume, depth and domains.
The original plaquette bound is the only small-field hypothesis. -/
theorem exists_isCellAverage_gaugeAverageKernel_adjointColour_of_plaquette
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsCellAverage L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  dsimp only
  exact exists_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (selfAdjoint.adjointColour b τ hτ hb)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha

/-- Both represented mixed patch energies for arbitrary layer-Lipschitz logarithmic weights,
on every periodic volume. The representation acts on original transports before contour
averaging. This includes the base quotient weight on a finite cover and the full source. -/
theorem
    exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (w : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ y z, w y ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z) →
      ∀ (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * w z))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
          ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod (towerSize L N K) ↦ torusDist x y ≤ R * m)
      let E := Real.exp (-(b * w x))
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod (towerSize L N K)) × κ ↦ y.1 ∈ P),
          ‖u y‖ ^ 2) ≤ C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        m * Real.sqrt (∑ e ∈ univ.filter
          (fun e : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix (ρ ∘ U) *ᵥ u) e‖ ^ 2) ≤
            C * H * Real.sqrt (m ^ Fintype.card ι) * E := by
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ ρ hCρ hρ hL ha
  obtain ⟨b₀, C, ϱ₂, hb₀, hC, hmain⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperator_conjTranspose_weighted_le_of_weight
      ι κ hL a ha.le
      hγ R hR
  refine ⟨b₀, C, max ϱ₁ ϱ₂, ε₁, hb₀, hC, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU b hb hbb₀ w hw h H hH hh x ↦ ?_⟩
  have hsep' {ϱ : ℝ} (hϱ : ϱ ≤ max ϱ₁ ϱ₂) := fun j hj hjk z hz y hy ↦
    (mul_le_mul_of_nonneg_right hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk z hz y hy)
  have hQ := hcell N K k Ω hgeom hkK (hsep' (le_max_left _ _)) o ho ho' F hF U ε hε hε₁ hU
  exact hmain (towerSize L N K) k Ω (ρ ∘ U) _ hgeom hQ (hsep' (le_max_right _ _))
    b hb hbb₀ w hw h H hH hh x

/-- The same estimate for the identity transport map; its full statement is retained. -/
theorem exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (w : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ y z, w y ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z) →
      ∀ (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * w z))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ
          ((torusDiffMatrix U)ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod (towerSize L N K) ↦ torusDist x y ≤ R * m)
      let E := Real.exp (-(b * w x))
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod (towerSize L N K)) × κ ↦ y.1 ∈ P),
          ‖u y‖ ^ 2) ≤ C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        m * Real.sqrt (∑ e ∈ univ.filter
          (fun e : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) e‖ ^ 2) ≤
            C * H * Real.sqrt (m ^ Fintype.card ι) * E := by
  exact
    exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight_map
      ι κ (MonoidHom.id _) (Cρ := 1) zero_le_one (fun _ ↦ by simp) hL ha R hR

/-- Mixed patch energies for the identity-transport contour kernel on every periodic volume,
analogous to rs17 (52.2). Constants precede the lattice, depth, domains, weight anchor and source.
Only the weighted source values enter these Hilbert estimates; the holonomy curl is used
in the subsequent pointwise estimate. -/
theorem exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (v : ι → ZMod (towerSize L N K))
        (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ
          ((torusDiffMatrix U)ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod (towerSize L N K) ↦ torusDist x y ≤ R * m)
      let E := Real.exp (-(b * layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x v))
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod (towerSize L N K)) × κ ↦ y.1 ∈ P),
          ‖u y‖ ^ 2) ≤ C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        m * Real.sqrt (∑ e ∈ univ.filter
          (fun e : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) e‖ ^ 2) ≤
            C * H * Real.sqrt (m ^ Fintype.card ι) * E := by
  obtain ⟨b₀, C, ϱ, ε₁, hb₀, hC, hε₁, hmain⟩ :=
    exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight
      ι κ hL ha R hR
  refine ⟨b₀, C, ϱ, ε₁, hb₀, hC, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU b hb hbb₀ v h H hH hh x ↦ ?_⟩
  exact hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU b hb hbb₀
    (fun z ↦ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v)
    (fun y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) y z v) h H hH hh x

/-- The mixed cell mass has weight `ℓ⁻²` for every layer-Lipschitz logarithmic weight,
including the base quotient weight on a finite cover. Constants precede the geometry. -/
theorem exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    :
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (w : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ y z, w y ≤ layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z) →
      ∀ (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * w z))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      ‖euclideanField ((Qᴴ * diagonal (fun c ↦ (cellWeight L k Ω a c.1 : ℂ)) * Q) *ᵥ u) x‖ ≤
        C * H / layerScale L k Ω x ^ 2 * Real.exp (-(b * w x)) := by
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ ρ hCρ hρ hL ha
  obtain ⟨b₀, C, ϱ₂, hb₀, hC, hmain⟩ :=
    exists_norm_cellKernelMatrix_mass_inv_multiscaleOperator_conjTranspose_weighted_le_of_weight
      ι κ hL a ha.le hγ
  refine ⟨b₀, C, max ϱ₁ ϱ₂, ε₁, hb₀, hC, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU b hb hbb₀ w hw h H hH hh x ↦ ?_⟩
  have hsep' {ϱ : ℝ} (hϱ : ϱ ≤ max ϱ₁ ϱ₂) := fun j hj hjk z hz y hy ↦
    (mul_le_mul_of_nonneg_right hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk z hz y hy)
  have hQ := hcell N K k Ω hgeom hkK (hsep' (le_max_left _ _)) o ho ho' F hF U ε hε hε₁ hU
  have hnorm : ∀ c z, ‖gaugeAverageKernel L N K F k Ω U c z ρ‖ ≤ 1 :=
    fun c z ↦ norm_gaugeAverageKernel_le_one F k Ω U c z ρ
  exact hmain (towerSize L N K) k Ω (ρ ∘ U)
    (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ) hgeom hnorm hQ
    (hsep' (le_max_right _ _)) b hb hbb₀ w hw h H hH hh x

/-- The same estimate for the identity transport map; its full statement is retained. -/
theorem exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    :
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (w : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ y z, w y ≤ layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z) →
      ∀ (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * w z))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
      ‖euclideanField ((Qᴴ * diagonal (fun c ↦ (cellWeight L k Ω a c.1 : ℂ)) * Q) *ᵥ u) x‖ ≤
        C * H / layerScale L k Ω x ^ 2 * Real.exp (-(b * w x)) := by
  exact exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight_map ι κ
    (MonoidHom.id _) (Cρ := 1) zero_le_one (fun _ ↦ by simp) hL ha

/-- The identity-transport contour-average mass of the mixed solution has weight `ℓ⁻²`,
on every periodic volume and every `L ≥ 2`. The interval of rates and all constants
are chosen before the volume, depth and domains. -/
theorem exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    :
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (v : ι → ZMod (towerSize L N K))
        (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
      ‖euclideanField ((Qᴴ * diagonal (fun c ↦ (cellWeight L k Ω a c.1 : ℂ)) * Q) *ᵥ u) x‖ ≤
        C * H / layerScale L k Ω x ^ 2 * Real.exp (-(b * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x v)) := by
  obtain ⟨b₀, C, ϱ, ε₁, hb₀, hC, hε₁, hmain⟩ :=
    exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight
      ι κ hL ha
  refine ⟨b₀, C, ϱ, ε₁, hb₀, hC, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU b hb hbb₀ v h H hH hh x ↦ ?_⟩
  exact hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU b hb hbb₀
    (fun z ↦ layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v)
    (fun y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) y z v) h H hH hh x

open scoped ComplexOrder in
/-- Uniform coarse-inverse entry decay at the represented original contour average, on
every periodic volume and every union of cells. Only source plaquette smallness is assumed.
This is the sum-normalized input to the mean-normalized estimate (52.15). -/
theorem exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B β ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      IsUnit (cornerGreenSq S L k Ω (ρ ∘ U) Q a) ∧
      ∀ i j : CornerIndex L k Ω S κ,
      ‖(cornerGreenSq S L k Ω (ρ ∘ U) Q a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  classical
  cases isEmpty_or_nonempty κ
  · refine ⟨0, 1, 0, 1, le_rfl, zero_lt_one, zero_lt_one,
      fun N K _ k Ω _ _ _ o _ _ F _ U ε _ _ _ S _ ↦ ?_⟩
    have : IsEmpty (CornerIndex L k Ω S κ) := inferInstance
    exact ⟨(isUnit_iff_isUnit_det _).2 (by simp), fun i ↦ isEmptyElim i.1.2⟩
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hmain⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map
      ι κ ρ hCρ hρ hL ha
  obtain ⟨B, β, ϱ₂, hB, hβ, hinv⟩ :=
    exists_norm_inv_cornerGreenSq_apply_le_of_lower (ι := ι) (κ := κ) (L := L)
      (by omega) ha hγ (4 + a)
  let d := Fintype.card ι
  let C := Cρ * gaugeAverageConst d * (L : ℝ) ^ 2
  let D := Cρ * (L : ℝ) ^ 2
  have hCd : 0 ≤ gaugeAverageConst d := by unfold gaugeAverageConst; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let ϱ₀ := max (max ϱ₁ ϱ₂) (2 * d * L)
  refine ⟨B, β, ϱ₀, min ε₁ (min (1 / (16 * (C + 1))) (1 / (D + 1))), hB, hβ,
    by positivity, fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₀ hU S hS ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  obtain ⟨hM, hQ⟩ := hmain N K k Ω hgeom hkK
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε
    (hε₀.trans (min_le_left _ _)) hU
  let δ := Cρ * gaugeAverageConst d * (L ^ 2 * ε)
  have hδ : δ ≤ 1 / 16 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (C + 1))).1
      (hε₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp only [δ, C] at *
    nlinarith only [hh, hε]
  have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hsmall : D * ε ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).1
      (hε₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh, hε]
  have hcorner : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          1 / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    have he : plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p =
        ρ (plaquetteHolonomy (Pi.single · 1) U p) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
        map_pathHolonomy]
    rw [he]
    have hd : torusDist c p.site ≤ (d : ℝ) * layerScale L k Ω c := by
      rw [torusDist_comm]
      simpa only [d, layerScale, Nat.cast_pow] using torusDist_site_le_of_inCornerBox hp
    have hh := div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested
      (hsep' (le_max_right _ _)) (by dsimp only [d]; positivity) le_rfl hd hε
    calc
      _ ≤ Cρ * ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ := hρ _
      _ ≤ Cρ * ((L : ℝ) ^ 2 * ε / layerScale L k Ω c ^ 2) :=
          mul_le_mul_of_nonneg_left ((hU p).trans hh) hCρ
      _ = D * ε / layerScale L k Ω c ^ 2 := by dsimp only [D]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hsmall (sq_nonneg _)
  have hcoef : cornerLowerConst d (4 + a) a ≤ (1 - 4 * δ - δ ^ 2) *
      cornerLowerConst d 1 a := by
    have h₁ := cornerLowerConst_add_le_half (d := d) Fintype.card_pos ha.le
    have h₂ : 1 / 2 ≤ 1 - 4 * δ - δ ^ 2 := by nlinarith only [hδ, hδ₀]
    have hc : 0 ≤ cornerLowerConst d 1 a := by unfold cornerLowerConst; positivity
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ hc]
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho'
    (by norm_num : (0 : ℝ) ≤ 1) hcorner hM hδ₀ (by nlinarith only [hδ, hδ₀]) ha hγ hQ S hS
  let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
  let T := averageOn S L k Ω Q
  let G := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q a)⁻¹
  have hfactor : 0 < 1 - 4 * δ - δ ^ 2 := by nlinarith only [hδ, hδ₀]
  have hCG : IsUnit (cornerGreen S L k Ω (ρ ∘ U) Q a) := by
    apply isUnit_of_sum_mul_norm_sq_le (Γ := fun b ↦
      (1 - 4 * δ - δ ^ 2) / (36 ^ d * (4 * d * (6 + d ^ 2) + a)) *
        layerScale L k Ω b.1.1 ^ (d + 2))
    · intro b
      have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos (α := ι)
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1
      positivity
    · intro v
      convert hlow v using 1
      apply sum_congr rfl
      intro i _
      dsimp only [d, δ]
      ring
  have hX : Function.Injective (G * Tᴴ).mulVec := by
    intro v w he
    apply (mulVec_injective_iff_isUnit.2 hCG)
    change (T * G * Tᴴ) *ᵥ v = (T * G * Tᴴ) *ᵥ w
    simpa only [← mulVec_mulVec] using congrArg T.mulVec he
  have hG : Gᴴ = G := ((isHermitian_multiscaleOperator (L := L) (k := k) (Ω := Ω)
    (U := ρ ∘ U) (Q := Q) (a := a)).submatrix Subtype.val).inv.eq
  have hgram : (G * Tᴴ)ᴴ * (G * Tᴴ) = cornerGreenSq S L k Ω (ρ ∘ U) Q a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hG]
    simp only [cornerGreenSq, T, G, Matrix.mul_assoc]
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [← hgram]
    exact (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self _ hX).det_pos.ne'.isUnit
  refine hinv (towerSize L N K) k Ω (ρ ∘ U) _ hgeom hQ
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) S (fun v ↦ ?_) i j
  refine (sum_le_sum fun b _ ↦ ?_).trans (hlow v)
  calc
    _ ≤ ((1 - 4 * δ - δ ^ 2) * cornerLowerConst d 1 a) *
        layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2) * ‖v b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (layerScale_pos hgeom.one_le _).le _)) (sq_nonneg _)
    _ = _ := by dsimp only [d, δ, cornerLowerConst]; ring

/-- Uniform coarse-inverse entry decay for the represented contour kernel. Its
invertibility is supplied by the first conjunct of
`exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map`. -/
theorem exists_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B β ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ i j : CornerIndex L k Ω S κ,
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      ‖(cornerGreenSq S L k Ω (ρ ∘ U) Q a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨B, β, ϱ, ε₁, hB, hβ, hε₁, hmain⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map
      ι κ ρ hCρ hρ hL ha
  refine ⟨B, β, ϱ, ε₁, hB, hβ, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU S hS i j ↦ ?_⟩
  exact (hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU S hS).2 i j

/-- Mean normalization of the represented coarse inverse. Each row changes from a sum to
a mean by its own cell volume; the displayed powers are exactly `(d - 4) / 2`. -/
theorem exists_norm_mean_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B β ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ i j : CornerIndex L k Ω S κ,
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      let V := diagonal fun b : CornerIndex L k Ω S κ ↦
        ((layerScale L k Ω b.1.1 ^ Fintype.card ι : ℝ) : ℂ)
      let G := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q a)⁻¹
      let q := V⁻¹ * averageOn S L k Ω Q
      ‖((q * G * G * qᴴ)⁻¹) i j‖ ≤
        B * layerScale L k Ω i.1.1 ^ (((Fintype.card ι : ℝ) - 4) / 2) *
          layerScale L k Ω j.1.1 ^ (((Fintype.card ι : ℝ) - 4) / 2) *
            Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨B, β, ϱ, ε₁, hB, hβ, hε₁, hmain⟩ :=
    exists_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map ι κ ρ hCρ hρ hL ha
  refine ⟨B, β, ϱ, ε₁, hB, hβ, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU S hS i j ↦ ?_⟩
  have hh := hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU S hS i j
  let K₂ := (cornerGreenSq S L k Ω (ρ ∘ U)
    (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹
  let d := Fintype.card ι
  let wi := Real.sqrt (layerScale L k Ω i.1.1 ^ (d + 4))
  let wj := Real.sqrt (layerScale L k Ω j.1.1 ^ (d + 4))
  have hi := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le i.1.1
  have hj := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le j.1.1
  have hwi : 0 < wi := Real.sqrt_pos.2 (pow_pos hi _)
  have hwj : 0 < wj := Real.sqrt_pos.2 (pow_pos hj _)
  have hscale (u : ℝ) (hu : 0 < u) :
      u ^ d / Real.sqrt (u ^ (d + 4)) = u ^ (((d : ℝ) - 4) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u (d + 4), ← Real.rpow_mul hu.le,
      ← Real.rpow_natCast u d, ← Real.rpow_sub hu]
    congr 1
    push_cast
    ring
  have hh' : ‖K₂ i j‖ ≤ B * Real.exp (-(β * layerDist
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) /
          (wi * wj) := (le_div_iff₀ (mul_pos hwi hwj)).2 hh
  let V := diagonal fun b : CornerIndex L k Ω S κ ↦
    ((layerScale L k Ω b.1.1 ^ Fintype.card ι : ℝ) : ℂ)
  have hV : IsUnit V.det := by
    rw [det_diagonal]
    apply isUnit_iff_ne_zero.2
    apply Finset.prod_ne_zero_iff.2
    intro b _
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1).ne')
  have hVH : V.IsHermitian := isHermitian_diagonal_iff.2 fun b ↦ by
    change star ((layerScale L k Ω b.1.1 ^ Fintype.card ι : ℝ) : ℂ) = _
    exact Complex.conj_ofReal _
  have hGram : ((V⁻¹ * averageOn S L k Ω
      (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ))) *
      (multiscaleOperatorOn S L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *
      (multiscaleOperatorOn S L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *
      (V⁻¹ * averageOn S L k Ω
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)))ᴴ)⁻¹ =
        V * K₂ * V := by
    rw [conjTranspose_mul, hVH.inv.eq]
    calc
      _ = (V⁻¹ * (cornerGreenSq S L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a) *
          V⁻¹)⁻¹ := by congr 1; simp only [cornerGreenSq, Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hV]
        exact (Matrix.mul_assoc V K₂ V).symm
  dsimp only
  rw [hGram]
  dsimp only [V]
  rw [mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hi.le _),
    Real.norm_of_nonneg (pow_nonneg hj.le _)]
  calc
    _ ≤ layerScale L k Ω i.1.1 ^ d *
        (B * Real.exp (-(β * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) /
          (wi * wj)) * layerScale L k Ω j.1.1 ^ d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh' (pow_nonneg hi.le _)) (pow_nonneg hj.le _)
    _ = B * (layerScale L k Ω i.1.1 ^ d / wi) *
        (layerScale L k Ω j.1.1 ^ d / wj) * Real.exp (-(β * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
      field_simp
    _ = _ := by rw [hscale _ hi, hscale _ hj]

/-- Entries of the physical mean-normalized coarse inverse; the block bound is below. -/
theorem exists_norm_mean_inv_cornerGreenSq_adjointColour_le_of_plaquette_entry
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ B β ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ i j : CornerIndex L k Ω S κ,
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      let V := diagonal fun b : CornerIndex L k Ω S κ ↦
        ((layerScale L k Ω b.1.1 ^ Fintype.card ι : ℝ) : ℂ)
      let G := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q a)⁻¹
      let q := V⁻¹ * averageOn S L k Ω Q
      ‖((q * G * G * qᴴ)⁻¹) i j‖ ≤
        B * layerScale L k Ω i.1.1 ^ (((Fintype.card ι : ℝ) - 4) / 2) *
          layerScale L k Ω j.1.1 ^ (((Fintype.card ι : ℝ) - 4) / 2) *
            Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  dsimp only
  exact exists_norm_mean_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map ι κ
    (selfAdjoint.adjointColour b τ hτ hb)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha

open scoped Matrix.Norms.L2Operator in
/-- The Hilbert operator norm of the physical mean coarse inverse, rs17 (52.15).
The same constants work on every periodic volume and every union of cells. -/
theorem exists_norm_mean_inv_cornerGreenSq_adjointColour_le_of_plaquette
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ B β ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ (c c' : ι → ZMod (towerSize L N K))
        (hc : layerCorner L k Ω c = c) (hc' : layerCorner L k Ω c' = c')
        (hSc : c ∈ S) (hSc' : c' ∈ S),
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      let V := diagonal fun b : CornerIndex L k Ω S κ ↦
        ((layerScale L k Ω b.1.1 ^ Fintype.card ι : ℝ) : ℂ)
      let G := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q a)⁻¹
      let q := V⁻¹ * averageOn S L k Ω Q
      let I : κ → CornerIndex L k Ω S κ := fun i ↦ ⟨(c, i), hc, hSc⟩
      let I' : κ → CornerIndex L k Ω S κ := fun i ↦ ⟨(c', i), hc', hSc'⟩
      ‖((q * G * G * qᴴ)⁻¹).submatrix I I'‖ ≤
        B * layerScale L k Ω c ^ (((Fintype.card ι : ℝ) - 4) / 2) *
          layerScale L k Ω c' ^ (((Fintype.card ι : ℝ) - 4) / 2) *
            Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω c c')) := by
  classical
  dsimp only
  obtain ⟨B, β, ϱ, ε₁, hB, hβ, hε₁, hmain⟩ :=
    exists_norm_mean_inv_cornerGreenSq_adjointColour_le_of_plaquette_entry ι κ b τ hτ hb hL ha
  refine ⟨Fintype.card κ * B, β, ϱ, ε₁, mul_nonneg (Nat.cast_nonneg _) hB, hβ, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU S hS c c' hc hc' hSc hSc' ↦ ?_⟩
  have hcpos := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
  have hcpos' := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c'
  have hh := Matrix.l2_opNorm_le_card_mul
    (by positivity : 0 ≤ B * layerScale L k Ω c ^ (((Fintype.card ι : ℝ) - 4) / 2) *
      layerScale L k Ω c' ^ (((Fintype.card ι : ℝ) - 4) / 2) *
        Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω c c')))
    (fun i j : κ ↦ hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU S hS
      ⟨(c, i), hc, hSc⟩ ⟨(c', j), hc', hSc'⟩)
  exact hh.trans_eq (by ring)

end Main

end LatticeGauge.Multiscale
