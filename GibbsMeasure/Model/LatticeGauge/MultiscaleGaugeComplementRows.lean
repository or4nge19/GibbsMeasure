/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CoerciveSub
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorRows

/-!
# The premises of the closed form of `G` for rows in the class

T. Bałaban, CMP 99 (1985), 389: the premises of `G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122),
p. 420) for a uniformly averaging frame family at the adjoint representation and rows `Qb` in
`IsLevelBondRows`, at small plaquettes, the constants first.

* `Multiscale.exists_mul_eq_one_of_isLevelBondRows`: the rows have a right inverse;
* `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_of_rows`: `Δ_a` is
  bounded below in the scale norm;
* `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect`,
  `IsUniformAveragingFrame.exists_premises_of_rows_of_curlDefect`: the same for a colour
  representation `ρ` and a Hermitian `H` whose curl defect `H - ½ Cᴴ C` is small in form; the two
  finals at the adjoint colour and the torus Hessian below are their instances;
* `IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows`: `hB`, `hK`, `hQD`,
  `hT` and `hS` hold together; at the frames and averages of the tower over (0.4) of CMP 109 this
  gives `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` (the `example` below).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- **Rows in the class have a right inverse at small plaquettes**: for every radius `R` there are
`ϱ₀`, `ε₀ > 0` and `q₀ > 0` such that on every multiscale geometry of a torus of side
`n ≥ 12 L^{k+1} + 2` separated by `ϱ ≥ ϱ₀`, at every colour field `U` with
`‖U(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²`, rows in `IsLevelBondRows` at radius `R` and `|q| ≤ q₀` have a right
inverse on all links (`near` is the row hypothesis of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows`, at the rate `1`). -/
theorem Multiscale.exists_mul_eq_one_of_isLevelBondRows {L : ℕ} (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω → 12 * L ^ (k + 1) + 2 ≤ n →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
        (((ι → ZMod n) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o U Q' a R q KQ Qb →
      ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
          (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
        Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ →
          ((ι → ZMod n) × ι) × κ) * T = 1 := by
  obtain ⟨qS, εS, hqS, hεS, Hδ⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L R 1 1
  refine ⟨max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3) (max (4 * Fintype.card ι * L)
      (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (max (2 * ((R : ℝ) + 1) * L) (4 * Fintype.card ι * Real.log L + 1)))),
    εS, qS, hεS, hqS, fun n _ k Ω hgeom hn ϱ hϱ hsep o ho ho' U hU Q' a q KQ hq Qb h ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ3, hϱ4, hϱ5, hϱ6, hϱ7⟩ := hϱ
  have hrows : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖WithLp.toLp 2 (fun i ↦ (Qb *ᵥ v) (c, i)) -
            (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i)))‖ ^ 2 ≤
          |q| ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
              ‖euclideanField v x‖ ^ 2 := fun c ↦
    (h.near c).imp fun Wc hWc v ↦ (hWc v).trans_eq (by rw [sq_abs])
  have hδ := Hδ εS hεS.le le_rfl
  obtain ⟨T, hT, -⟩ := exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows ho ho' hgeom
    (by linarith) hϱ4 hϱ5 hsep U (κ₀ := 1 * εS) (mul_nonneg zero_le_one hεS.le)
    (fun p ↦ (hU p).trans_eq (by rw [one_mul])) hn 0 Qb zero_le_one R hϱ6 one_pos
    (by linarith) (abs_nonneg q) hrows rfl rfl
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _))).trans_lt hδ)
  exact ⟨T, hT⟩

section Colour

variable {G B : Type*} [Group G] [CStarAlgebra B]

/-- **`Δ_a` is bounded below for a uniformly averaging frame, rows in the class and a Hessian
with a small curl defect**: for `Φ` uniformly averaging at a colour representation `ρ` with
`‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, `ε₁ > 0`, `C₀ ≥ 0`, `L ≥ 2`, `a > 0`, a radius `R` and `c_H ≥ 0` there
are `K₃ > 0`, `ϱ₀`, `ε₀ > 0` and `q₀ > 0`, bound before the volume, the geometry, the order, the
contour choice, the background `W`, the rows and `H`, with
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (H + D R Dᴴ + Qbᴴ Wb Qb) v⟩` whenever `‖φ W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²`, `Qb` is
in `IsLevelBondRows` at the kernel of `Φ` with `|q| ≤ q₀` and
`|Re ⟨w, (H - ½ Cᴴ C) w⟩| ≤ c_H ε₀ ∑ ℓ⁻² ‖w‖²`, `C` the covariant curl at `ρ ∘ φ ∘ W`. -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ}
    {γ ε₁ ϱ₁ C₀ : ℝ} {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) {cH : ℝ} (hcH : 0 ≤ cH) (R : ℕ) :
    ∃ K₃ ϱ₀ ε₀ q₀ : ℝ, 0 < K₃ ∧ 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) W p) : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ ρ (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        |RCLike.re (star w ⬝ᵥ ((H - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (W l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (W l))))) *ᵥ w))| ≤
          cH * ε₀ * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((H +
              (torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (W l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
                ((torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id Subtype.val)ᴴ +
              Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₀, ϱ₃, ε₂, hK₀, hε₂, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
      Real.exp (1 * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (4 * K₀)⁻¹ / 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    have := layerSumConst_nonneg (Fintype.card ι) L 1
    positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have hA : 0 < a * X + 1 := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hX0) one_pos
  have hc1 : 0 < cH + 1 := add_pos_of_nonneg_of_pos hcH one_pos
  obtain ⟨ε₀, hε₀⟩ : ∃ e : ℝ, e = min ε₂ (D * (cH + 1)⁻¹) := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℝ, q = min 1 (D * (a * X + 1)⁻¹) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; exact lt_min hε₂ (mul_pos hD0 (inv_pos.2 hc1))
  have hq₀0 : 0 < q₀ := by rw [hq₀]; exact lt_min one_pos (mul_pos hD0 (inv_pos.2 hA))
  have he : cH * ε₀ ≤ D :=
    calc cH * ε₀ ≤ (cH + 1) * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀0.le
      _ ≤ (cH + 1) * (D * (cH + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left (hε₀.trans_le (min_le_right _ _)) hc1.le
      _ = D := by rw [mul_left_comm, mul_inv_cancel₀ hc1.ne', mul_one]
  have hbud : ∀ q : ℝ, |q| ≤ q₀ → a * (|q| ^ 2 * X) + cH * ε₀ ≤ (4 * K₀)⁻¹ := fun q hq ↦ by
    have h1 : |q| ≤ 1 := hq.trans (hq₀.trans_le (min_le_left _ _))
    have h2 : |q| ≤ D * (a * X + 1)⁻¹ := hq.trans (hq₀.trans_le (min_le_right _ _))
    have h3 : |q| ^ 2 ≤ |q| := by rw [sq]; exact mul_le_of_le_one_left (abs_nonneg q) h1
    have h4 : a * (|q| ^ 2 * X) ≤ D :=
      calc a * (|q| ^ 2 * X) = (a * X) * |q| ^ 2 := by ring
        _ ≤ (a * X) * |q| := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha.le hX0)
        _ ≤ (a * X + 1) * |q| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg q)
        _ ≤ (a * X + 1) * (D * (a * X + 1)⁻¹) := mul_le_mul_of_nonneg_left h2 hA.le
        _ = D := by rw [mul_left_comm, mul_inv_cancel₀ hA.ne', mul_one]
    have h5 : D + D = (4 * K₀)⁻¹ := by rw [hD]; exact add_halves _
    linarith
  refine ⟨4 * K₀, max ϱ₃ (max (2 * ((R : ℝ) + 1) * L) (4 * Fintype.card ι * Real.log L + 1)),
    ε₀, q₀, by linarith, hε₀0, hq₀0,
    fun N K _ hM₀ k Ω hkK hgeom h4L ϱ hϱ hsep o ho ho' F hF W hW q KQ hq Qb h Hm hE v ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ3, hϱ5, hϱ6⟩ := hϱ
  have hrows : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖WithLp.toLp 2 (fun i ↦ (Qb *ᵥ w) (c, i)) -
            (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (W l))) *ᵥ w) (c, i)))‖ ^ 2 ≤
          |q| ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
              ‖euclideanField w x‖ ^ 2 := fun c ↦
    (h.near c).imp fun Wc hWc w ↦ (hWc w).trans_eq (by rw [sq_abs])
  have hb2 : a * (|q| ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
      Real.exp (1 * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) + cH * ε₀ ≤ (4 * K₀)⁻¹ := by
    rw [← hX]
    exact hbud q hq
  have H0 := H N K k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ3 hsep F hF W ε₀ hε₀0.le
    (hε₀.trans_le (min_le_left _ _)) hW R hϱ5 1 one_pos (by linarith) Qb |q| hrows
    (Hm - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (W l))))ᴴ *
      covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (W l))))) (cH * ε₀) hE hb2 v
  have e : (Hm +
        (torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (W l)))
            (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
          ((torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix
        Subtype.val Subtype.val =
      multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (W l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) Qb a +
        (Hm - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ ρ (φ (W l))))ᴴ * covariantCurlMatrix (Pi.single · 1)
            (fun l ↦ ρ (φ (W l))))).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply, submatrix_apply]
    ring
  rw [e]
  exact H0

/-- **The premises of the closed form of `G` for a uniformly averaging frame, rows in the class
and a Hermitian Hessian with a small curl defect**: for `Φ` uniformly averaging at a colour
representation `ρ` with `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, `γ, ε₁ > 0`, `C₀ ≥ 0`, `L ≥ 2`, `a > 0`, a
radius `R` and `c_H ≥ 0` there are `ϱ₀`, `ε₀ > 0`, `q₀ > 0` and `ν₀`, bound before the volume, the
geometry, the order, the contour choice, the background `W` and the rows, such that for `N ≥ ν₀`,
`ϱ ≥ ϱ₀`, `‖φ W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²` and `Qb` in `IsLevelBondRows` at the kernel `Q'` of `Φ` with
`|q| ≤ q₀`: `G'` and `Q' G'² Q'*` are invertible, `Qb (D v) = 0` whenever `Q' v = 0`, and for
every Hermitian `H` with `|Re ⟨w, (H - ½ Cᴴ C) w⟩| ≤ c_H ε₀ ∑ ℓ⁻² ‖w‖²` the operator
`T = H + D R Dᴴ + Qbᴴ Wb Qb` is positive definite with `Qb T⁻¹ Qbᴴ` invertible. -/
theorem IsUniformAveragingFrame.exists_premises_of_rows_of_curlDefect [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) {cH : ℝ} (hcH : 0 ≤ cH) (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) W p) : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ ρ (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) *ᵥ
            v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ, H.IsHermitian →
      (∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        |RCLike.re (star w ⬝ᵥ ((H - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (W l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (W l))))) *ᵥ w))| ≤
          cH * ε₀ * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2) →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        T = H +
          (torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (W l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
            ((torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
        T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  obtain ⟨_B₀, _β, ϱK, εK, -, -, hεK, HK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₃, ϱT, εT, qT, hK₃, hεT, hqT, HT⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect hL ha hε₁ hC₀ hCρ hρ hcH R
  obtain ⟨ϱS, εS, qS, hεS, hqS, HS⟩ :=
    exists_mul_eq_one_of_isLevelBondRows (ι := ι) (κ := κ) (L := L) R
  obtain ⟨ε₀, hε₀⟩ : ∃ e : ℝ, e = min (min εK ε₁) (min εT (εS / (Cρ + 1))) := ⟨_, rfl⟩
  have hcb1 : 0 < Cρ + 1 := add_pos_of_nonneg_of_pos hCρ one_pos
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    exact lt_min (lt_min hεK hε₁) (lt_min hεT (div_pos hεS hcb1))
  have hεS' : Cρ * ε₀ ≤ εS := by
    have h1 : ε₀ * (Cρ + 1) ≤ εS := (le_div_iff₀ hcb1).1
      (hε₀.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    calc Cρ * ε₀ ≤ (Cρ + 1) * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀0.le
      _ = ε₀ * (Cρ + 1) := mul_comm _ _
      _ ≤ εS := h1
  refine ⟨max (max ϱK ϱ₁) (max ϱT ϱS), ε₀, min qT qS, M₀ + 12 * L + 16 * Fintype.card ι + 16,
    hε₀0, lt_min hqT hqS,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq Qb h ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨hϱK, hϱ₁⟩, hϱT, hϱS⟩ := hϱ
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK (by omega)
  have hM₀ : M₀ ≤ L * N :=
    (by omega : M₀ ≤ N).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hε₀K : ε₀ ≤ εK := hε₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε₀1 : ε₀ ≤ ε₁ := hε₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε₀T : ε₀ ≤ εT := hε₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hB : IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (W l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) :=
    isUnit_multiscaleOperatorOn hgeom ha.le hγ
      (hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱ₁) o ho ho' F hF W ε₀ hε₀0.le hε₀1 hW).2 univ
  have hK := (HK N K k Ω hgeom hkK hM₀ (hsep' hϱK) o ho ho' F hF W ε₀ hε₀0.le hε₀K hW univ
    (fun x _ ↦ mem_univ x)).1
  have hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (W l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          εS / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    have hmap : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (W l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) W p)) := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [hmap]
    refine (hρ _).trans ((mul_le_mul_of_nonneg_left (hW p) hCρ).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hεS' (sq_nonneg _)
  obtain ⟨Tr, hTr⟩ := HS (towerSize L N K) k Ω hgeom hV.2.2.2 ϱ hϱS hsep o ho ho'
    (fun l ↦ ρ (φ (W l))) hU _ a q KQ (hq.trans (min_le_right _ _)) Qb h
  have hinj0 := Matrix.injective_vecMul_of_mul_eq_one hTr
  have hinj : Function.Injective Qb.vecMul := fun x y hxy ↦ hinj0 (funext fun j ↦ by
    simpa only [vecMul, dotProduct, submatrix_apply, id] using congrFun hxy j.1)
  have hP := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ ρ (φ (W l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a
  have hWd : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.2 fun r ↦ Complex.zero_le_real.2
      (by unfold levelBondWeight; exact div_nonneg ha.le (by positivity))
  refine ⟨hB, hK, fun v hv ↦ h.mulVec_torusDiffMatrix_eq_zero hB v hv, fun Hm hHm hE T hT ↦ ?_⟩
  have hlow := HT N K hM₀ k Ω hkK hgeom hV.2.2.1 ϱ hϱT hsep o ho ho' F hF W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₀T (sq_nonneg _))) q KQ
    (hq.trans (min_le_left _ _)) Qb h Hm
    (fun w ↦ (hE w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hε₀T hcH) (by positivity)))
  have hHerm := (hHm.add (isHermitian_mul_mul_conjTranspose
      ((torusDiffMatrix (fun l ↦ ρ (φ (W l)))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)) hP.isSelfAdjoint)).add
    (hWd.conjTranspose_mul_mul_same Qb).isHermitian
  have hPD := posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ hHerm
    (fun x ↦ layerScale_pos (by omega) x) hK₃ hlow
  subst hT
  exact ⟨hPD, hPD.isUnit_det_mul_inv_mul_conjTranspose hinj⟩

end Colour

section Subspace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

local notation "𝒱" W:arg h:arg => fun l ↦
  LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (h l)) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (h l))

local notation "ℋ" W:arg =>
  torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W

/-- The weighted error of replacing the Hessian on the chosen colours by half the
ordered curl square, in the coordinates used by the averaging frame. -/
theorem abs_re_star_dotProduct_torusHessianMatrixOfFamily_sub_mulVec_le_sum {n : ℕ} [NeZero n]
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hAd : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    let C := covariantCurlMatrix (Pi.single · 1) (𝒱 W hAd)
    |RCLike.re (star w ⬝ᵥ ((ℋ W - ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ w))| ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
  intro C
  refine (RCLike.abs_re_le_norm _).trans
    ((norm_star_dotProduct_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le
      L k Ω b h𝔤 τ htr hb W hAd hκ₁ hL hΩ hsep hϱ hW w).trans (le_of_eq ?_))
  congr 1
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
  rw [div_eq_inv_mul, Finset.mul_sum]
  rfl

variable {G B : Type*} [Group G] [CStarAlgebra B] {φ : G →* unitary B}
  {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
  (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
    Cρ * ‖(u : B) - 1‖)

include hCρ hρ in
/-- Uniform weighted coercivity of the gauge-fixed Hessian on a real colour subspace.
The frame can be read through any representation giving the prescribed action on these links.
The frame background and the physical background may coincide. -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_torusHessianMatrixOfFamily_add_of_rows
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ}
    {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ)
    (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ K₃ ϱ₀ ε₀ q₀ : ℝ, 0 < K₃ ∧ 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) V p) : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ hAd : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)),
      (fun l ↦ ρ (φ (V l))) = (𝒱 W hAd) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ ρ (φ (V l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a R q KQ Qb →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((ℋ W +
              (torusDiffMatrix (fun l ↦ ρ (φ (V l)))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (V l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a *
                ((torusDiffMatrix (fun l ↦ ρ (φ (V l)))).submatrix id Subtype.val)ᴴ +
              Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨c₈, hc₈⟩ : ∃ c : ℝ, c = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hc₈0 : 0 ≤ c₈ := by rw [hc₈]; positivity
  obtain ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect hL ha hε₁ hC₀
      hCρ hρ hc₈0 R
  refine ⟨K₃, max ϱ₀ (4 * (L : ℝ)), ε₀, q₀, hK₃, hε₀, hq₀,
    fun N K _ hM₀ k Ω hkK hgeom h4L ϱ hϱ hsep o ho ho' F hF V hV W hAd he hW q KQ hq Qb h ↦ ?_⟩
  refine H N K hM₀ k Ω hkK hgeom h4L ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF V hV q
    KQ hq Qb h (ℋ W) fun w ↦ ?_
  rw [hc₈, he]
  exact abs_re_star_dotProduct_torusHessianMatrixOfFamily_sub_mulVec_le_sum b h𝔤 τ htr hb
    L k Ω W hAd hε₀.le (by omega) hgeom.nested hsep ((le_max_right _ _).trans hϱ) hW w

include hCρ hρ in
/-- Uniform weighted energy bound for the Green operator on the joint constraint space
of (100). On this space the Landau pullback fixes the vector and both penalties vanish.
The perturbation only enters through its real quadratic form there. In particular taking
`Ξ = 0` and `e = 0` gives the bound for the pulled Hessian itself. -/
theorem IsUniformAveragingFrame.exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le_of_rows
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ}
    {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ)
    (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ K₃ ϱ₀ ε₀ q₀ : ℝ, 0 < K₃ ∧ 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) V p) : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ hAd : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)),
      (fun l ↦ ρ (φ (V l))) = (𝒱 W hAd) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ ρ (φ (V l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a R q KQ Qb →
      let U := fun l ↦ ρ (φ (V l))
      let Q' := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
      let Rℓ := multiscaleLandauProjection univ L k Ω U Q' a
      let Sπ := 1 - D * multiscaleLandauGauge univ L k Ω U Q' a
      let Δπ := Sπᴴ * ℋ W * Sπ
      let Z := LinearMap.ker (Qb.toEuclideanLin.restrictScalars ℝ) ⊓
        LinearMap.ker ((Rℓ * Dᴴ).toEuclideanLin.restrictScalars ℝ)
      let Γ := fun i : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (layerScale L k Ω i.1.1 ^ 2)⁻¹
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), K₃ * e < 1 →
        (∀ v ∈ Z, RCLike.re (star v.ofLp ⬝ᵥ (Ξ *ᵥ v.ofLp)) ≤ e * ∑ i, Γ i * ‖v i‖ ^ 2) →
        ∃ hp : Z.IsPosOn ((Δπ - Ξ).toEuclideanLin.restrictScalars ℝ),
          ∀ f : EuclideanSpace ℂ (((ι → ZMod (towerSize L N K)) × ι) × κ),
            let u : EuclideanSpace ℂ (((ι → ZMod (towerSize L N K)) × ι) × κ) :=
              Z.constrainedGreen ((Δπ - Ξ).toEuclideanLin.restrictScalars ℝ) hp f
            ∑ i, Γ i * ‖u i‖ ^ 2 ≤ (K₃ / (1 - K₃ * e)) ^ 2 * ∑ i, ‖f i‖ ^ 2 / Γ i := by
  obtain ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_torusHessianMatrixOfFamily_add_of_rows
      b h𝔤 τ htr hb hCρ hρ hL ha hε₁ hC₀ R
  refine ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀,
    fun N K _ hM k Ω hk hgeom h4L ϱ hϱ hs o ho ho' F hF V hV W hAd he hW q KQ hq Qb hr ↦ ?_⟩
  intro U Q' D Rℓ Sπ Δπ Z Γ Ξ e he' hΞ
  have hΓ (i) : 0 < Γ i := inv_pos.2 (pow_pos (layerScale_pos (NeZero.pos L) _) 2)
  refine Matrix.exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le Z
    (M := Δπ) hΓ hK₃ he' (fun v hv ↦ ?_) hΞ
  have hQ' : Qb.toEuclideanLin v = 0 := hv.1
  have hR' : (Rℓ * Dᴴ).toEuclideanLin v = 0 := hv.2
  have hQ : Qb *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hQ'
  have hR : (Rℓ * Dᴴ) *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hR'
  have hfix : Sπ *ᵥ v.ofLp = v.ofLp := by
    let B := (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹
    change (1 - D * (B * Rℓ * Dᴴ)) *ᵥ v.ofLp = _
    rw [Matrix.mul_assoc B, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hR, mulVec_zero, mulVec_zero, sub_zero]
  let Wb := diagonal (fun r : LevelBond univ L k Ω × κ ↦
    ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))
  let T := ℋ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb
  have hform : star v.ofLp ⬝ᵥ (T *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ (Δπ *ᵥ v.ofLp) := by
    unfold T Δπ
    rw [add_mulVec, add_mulVec, Matrix.mul_assoc D Rℓ, ← mulVec_mulVec, hR, mulVec_zero,
      ← mulVec_mulVec, hQ, mulVec_zero, add_zero, add_zero,
      ← mulVec_mulVec, hfix, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, hfix]
  have hinj : Function.Injective (Subtype.val :
      BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) := Subtype.val_injective
  have hw := H N K hM k Ω hk hgeom h4L ϱ hϱ hs o ho ho' F hF V hV W hAd he hW q KQ hq Qb hr
    (fun i ↦ v.ofLp i.1)
  have hsum := sum_mul_norm_sq_extend hinj Γ (fun i ↦ v.ofLp i.1)
  rw [extend_val_bondOn_univ] at hsum
  have hw' : ∑ i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ,
      Γ i.1 * ‖v.ofLp i.1‖ ^ 2 ≤ K₃ * RCLike.re (star (fun i : BondOn
        (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ v.ofLp i.1) ⬝ᵥ
        (T.submatrix Subtype.val Subtype.val *ᵥ fun i : BondOn
          (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ v.ofLp i.1)) := hw
  rw [star_dotProduct_submatrix_mulVec hinj T, extend_val_bondOn_univ, hform] at hw'
  exact hsum.le.trans hw'

include hCρ hρ in
/-- At small curvature the scalar inverses, gauge compatibility, positive definiteness
and invertibility of the Schur complement hold on the physical colour indices. -/
theorem IsUniformAveragingFrame.exists_premises_of_rows_conjRep
    [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) V p) : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ hAd : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)),
      (fun l ↦ ρ (φ (V l))) = (𝒱 W hAd) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ ρ (φ (V l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a R q KQ Qb →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (V l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (V l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) *ᵥ
            v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ ρ (φ (V l)))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        T = ℋ W +
          (torusDiffMatrix (fun l ↦ ρ (φ (V l)))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (V l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F V (layer k Ω c) x)) a *
            ((torusDiffMatrix (fun l ↦ ρ (φ (V l)))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
        T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  obtain ⟨c₈, hc₈⟩ : ∃ c : ℝ, c = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hc₈0 : 0 ≤ c₈ := by rw [hc₈]; positivity
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    hΦ.exists_premises_of_rows_of_curlDefect hL ha hγ hε₁ hC₀
      hCρ hρ hc₈0 R
  refine ⟨max ϱ₀ (4 * (L : ℝ)), ε₀, q₀, ν₀, hε₀, hq₀,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF V hV W hAd he hW q KQ hq Qb h ↦ ?_⟩
  have H1 := H N K hN k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF V hV q KQ
    hq Qb h
  refine ⟨H1.1, H1.2.1, H1.2.2.1, H1.2.2.2 (ℋ W)
    (isHermitian_torusHessianMatrixOfFamily _ _ _ _) fun w ↦ ?_⟩
  rw [hc₈, he]
  exact abs_re_star_dotProduct_torusHessianMatrixOfFamily_sub_mulVec_le_sum b h𝔤 τ htr hb
    L k Ω W hAd hε₀.le (by omega) hgeom.nested hsep ((le_max_right _ _).trans hϱ) hW w

end Subspace

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The curl defect of the torus Hessian in coordinates**: under the hypotheses of
`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`, the real part of the form of
`H - ½ Cᴴ C` is at most `8 (d - 1) L² κ₁ ∑ ℓ⁻² ‖w‖²` over the coordinates of the links. -/
theorem abs_re_star_dotProduct_hessianCurlDefect_mulVec_le_sum {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A) {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star w ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ w))| ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 :=
  abs_re_star_dotProduct_torusHessianMatrixOfFamily_sub_mulVec_le_sum
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb L k Ω W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hκ₁ hL hΩ hsep hϱ hW w

/-- **`Δ_a` is bounded below for a uniformly averaging frame and rows in the class**: for `Φ`
uniformly averaging at `Ad` with `ε₁ > 0`, `C₀ ≥ 0`, `L ≥ 2`, `a > 0` and a radius `R` there are
`K₃ > 0`, `ϱ₀`, `ε₀ > 0` and `q₀ > 0`, bound before the volume, the geometry, the order, the
contour choice, the background `W` and the rows, with `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, Δ_a v⟩` on the
`1`-forms of the torus, `Δ_a = H + D R Dᴴ + Qbᴴ Wb Qb` ((3.111) of T. Bałaban, CMP 99 (1985), 389),
whenever `‖W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²` and `Qb` is in `IsLevelBondRows` at the kernel of `Φ` with
`|q| ≤ q₀`. The instance of
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect` at `ρ = Ad` and
`H` the torus Hessian, with the form bound of `Δ' = H - ½ Cᴴ C`
(`abs_re_star_dotProduct_hessianCurlDefect_mulVec_le_sum`). -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_of_rows
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ}
    {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ K₃ ϱ₀ ε₀ q₀ : ℝ, 0 < K₃ ∧ 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((torusHessianMatrix b τᵣ W +
              (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
                ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
              Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_torusHessianMatrixOfFamily_add_of_rows
      (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb
      (by positivity : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) hL ha hε₁ hC₀ R
  exact ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀,
    fun N K _ hM₀ k Ω hkK hgeom h4L ϱ hϱ hsep o ho ho' F hF W hW ↦
      H N K hM₀ k Ω hkK hgeom h4L ϱ hϱ hsep o ho ho' F hF W hW W
        (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) rfl hW⟩

/-- **The premises of the closed form of `G` for a uniformly averaging frame and rows in the
class**: for `Φ` uniformly averaging at `Ad` with `γ, ε₁ > 0`, `C₀ ≥ 0`, `L ≥ 2`, `a > 0` and a
radius `R` there are `ϱ₀`, `ε₀ > 0`, `q₀ > 0` and `ν₀`, bound before the volume, the geometry, the
order, the contour choice, the background `W` and the rows, such that for `N ≥ ν₀`, `ϱ ≥ ϱ₀`,
`‖W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²`, `Q'` the kernel of `Φ` and `Qb` in `IsLevelBondRows` with `|q| ≤ q₀`:
`G'` and `Q' G'² Q'*` are invertible, `Qb (D v) = 0` whenever `Q' v = 0` (the kernel form of
(3.115) of T. Bałaban, CMP 99 (1985), 389), and `T = Δ_a` is positive definite with `Qb T⁻¹ Qbᴴ`
invertible: the premises `hB`, `hK`, `hQD`, `hT`, `hS` of `posDef_gaugeComplementHessian_add`,
`inv_gaugeComplementHessian_add_eq` and
`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq`. -/
theorem IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) *ᵥ
            v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        T = torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
        T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    hΦ.exists_premises_of_rows_conjRep
      (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb
      (by positivity : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) hL ha hγ hε₁ hC₀ R
  exact ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW ↦
      H N K hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW W
        (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) rfl hW⟩

/-- The (0.4) instance, as a regression:
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` from the class form at the frames
of the tower (`exists_isUniformAveragingFrame_contourFrame`), the contour family and the averages of
the tower (`exists_isLevelBondRows_towerLevelLineSum_of_plaquette`, at `q = q₀`). -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) *ᵥ v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        T = torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
        T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ := hΦ.exists_gaugeComplementHessian_premises_of_rows b τ htr
    hb (by omega) ha hγ hε₁ hC (2 * (Fintype.card ι + 1) * L)
  obtain ⟨KQ, -, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨max ϱ₀ ϱ₂, min ε₀ α₁, ν₀ + ν₁, lt_min hε₀ hα₁,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  exact H N K (by omega) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily
    W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀ KQ
    (abs_of_pos hq₀).le Qb hrows

end Regime

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_of_isLevelBondRows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_mul_eq_one_of_isLevelBondRows

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_of_rows

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_add_of_rows_of_curlDefect

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_premises_of_rows_of_curlDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_premises_of_rows_of_curlDefect

/-- info:
'LatticeGauge.abs_re_star_dotProduct_hessianCurlDefect_mulVec_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_re_star_dotProduct_hessianCurlDefect_mulVec_le_sum
