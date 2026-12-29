/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Distance
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauGradient
public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTestWeighted
public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockGreen

/-!
# Local matrices on the links of the torus in the sup form

A matrix `M` on the colour coordinates of the links of the torus `(ℤ/n)^ι` is in the SUP FORM
with constant `c(x)` over the sets `B(x)` if `‖(M v)(x)‖ ≤ c(x) sup_{y ∈ B(x)} ‖v(y)‖` for every
vector `v` and every link `x` (`‖·‖` the colour norm of a link). The two directions:

* `norm_euclideanField_mulVec_le_iSup_of_local`: a row of `ℓ¹` range `ρ ≥ 1` whose entries are
  at most `c` is in the sup form over any set containing the range, with constant
  `#κ · d · e 4^d ρ^d · c` (`d = #ι`);
* `apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup`,
  `sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup`: conversely a row in the sup form
  vanishes outside `B(x)` and has scalar row sums at most `√#κ c(x)`;
* `sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup`,
  `layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup`: at `c(x) = e ℓ(x)⁻²` and the
  balls `dist(y, x) ≤ R ℓ(x)` of the graph distance, on nested domains separated by `ϱ ≥ 2 R L`,
  the scale-weighted row sums `∑_{b'} ‖E(b, b')‖ ℓ(b')² ≤ √#κ L² e` and the range
  `D(r(b), r(b')) ≤ R L + 2 d` in the layer distance of the corners: the two premises on the local
  part of the operator in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`;
* `blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`: for a Hermitian `E`
  in that sup form, the block Schur norm of `S E S` (`S = diag ℓ`, labels the corners of the cells,
  weight `e^{σ D}`) is at most `L √#κ e · e^{2 σ (R L + 2 d)} κ_σ`: the premise on the block Schur
  norm of the part in the same theorem (with `layerScale_le_mul_of_apply_ne_zero_of_..._le_iSup`,
  `l2_blockNorm_scale_mul_scale_le_of_..._le_iSup`,
  `blockNorm_scale_mul_scale_eq_zero_of_..._le_iSup`);
* `sum_scale_mul_norm_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`: in that sup form the
  scale-weighted scalar row sums `∑_{b'} ℓ(b) ‖E(b, b')‖ ℓ(b') ≤ L √#κ e`;
* `norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup`: for a Hermitian `E`
  in that sup form, `‖⟨w, E w⟩‖ ≤ L √#κ e ∑ ℓ⁻² ‖w‖²` (the weighted Schur test with the weights
  `ℓ`).
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] {n : ℕ} [NeZero n]

/-- **A local row with bounded entries is bounded by the supremum of the field over its range**:
if the row of `M` at the link `x` vanishes at the links whose base sites are more than `ρ ≥ 1`
from that of `x` in the `ℓ¹` distance of the torus, and its entries are at most `c`, then the
colour vector of `M v` at `x` is at most `#κ · d · e 4^d ρ^d · c` (`d = #ι`) times the supremum
of the colour vectors of `v` over any set of links that contains that range. The colour blocks are
bounded by their entries (`l2_opNorm_le_card_mul`), the ball by
`card_filter_torusDist_le_pow`. -/
theorem norm_euclideanField_mulVec_le_iSup_of_local
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) {ρ c : ℝ} (hρ : 1 ≤ ρ)
    (hc : 0 ≤ c) (hloc : ∀ y : (ι → ZMod n) × ι, ρ < torusDist x.1 y.1 → ∀ i j : κ,
      M (x, i) (y, j) = 0)
    (hent : ∀ (y : (ι → ZMod n) × ι) (i j : κ), ‖M (x, i) (y, j)‖ ≤ c)
    (P : (ι → ZMod n) × ι → Prop) (hP : ∀ y, torusDist x.1 y.1 ≤ ρ → P y) :
    ‖euclideanField (M *ᵥ v) x‖ ≤
      Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        ρ ^ Fintype.card ι)) * c *
          ⨆ y : {y : (ι → ZMod n) × ι // P y}, ‖euclideanField v y.1‖ := by
  classical
  have hbdd : BddAbove (Set.range fun y : {y : (ι → ZMod n) × ι // P y} ↦
      ‖euclideanField v y.1‖) := (Set.finite_range _).bddAbove
  have hS0 : 0 ≤ ⨆ y : {y : (ι → ZMod n) × ι // P y}, ‖euclideanField v y.1‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hblock (y : (ι → ZMod n) × ι) :
      ‖M.submatrix (fun i ↦ (x, i)) (fun j ↦ (y, j))‖ * ‖euclideanField v y‖ ≤
        if torusDist x.1 y.1 ≤ ρ then
          Fintype.card κ * c * ⨆ y : {y : (ι → ZMod n) × ι // P y}, ‖euclideanField v y.1‖
        else 0 := by
    split_ifs with hy
    · exact mul_le_mul (l2_opNorm_le_card_mul hc fun i j ↦ hent y i j)
        (le_ciSup hbdd ⟨y, hP y hy⟩) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc)
    · have h0 : M.submatrix (fun i ↦ (x, i)) (fun j ↦ (y, j)) = 0 := by
        ext i j
        exact hloc y (not_le.1 hy) i j
      rw [h0, norm_zero, zero_mul]
  have hcard : (#(univ.filter fun y : (ι → ZMod n) × ι ↦ torusDist x.1 y.1 ≤ ρ) : ℝ) ≤
      Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * ρ ^ Fintype.card ι) := by
    rw [← Finset.univ_product_univ,
      Finset.filter_product_left (fun z : ι → ZMod n ↦ torusDist x.1 z ≤ ρ), Finset.card_product,
      Finset.card_univ, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (card_filter_torusDist_le_pow x.1 hρ) (Nat.cast_nonneg _)
  refine (norm_euclideanField_mulVec_le_sum_block M v x).trans
    ((Finset.sum_le_sum fun y _ ↦ hblock y).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * ρ ^ Fintype.card ι)) *
        (Fintype.card κ * c * ⨆ y : {y : (ι → ZMod n) × ι // P y}, ‖euclideanField v y.1‖) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc) hS0)
    _ = _ := by ring

/-- **A row in a sup form has finite range**: if `‖(E v)(x)‖ ≤ c(x) sup_{y ∈ B(x)} ‖v(y)‖` for
every vector `v` and every link `x`, then `E((x, i), (y, j)) = 0` for every link `y ∉ B(x)`
(test vector `δ_{(y, j)}`). -/
theorem apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (B : (ι → ZMod n) × ι → (ι → ZMod n) × ι → Prop) (c : (ι → ZMod n) × ι → ℝ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤
        c x * ⨆ y : {y : (ι → ZMod n) × ι // B x y}, ‖euclideanField v y.1‖)
    {x y : (ι → ZMod n) × ι} (hy : ¬ B x y) (i j : κ) : E (x, i) (y, j) = 0 := by
  classical
  have h0 : ⨆ z : {z : (ι → ZMod n) × ι // B x z},
      ‖euclideanField (Pi.single (y, j) (1 : ℂ)) z.1‖ = 0 := by
    refine le_antisymm (Real.iSup_le (fun z ↦ le_of_eq ?_) le_rfl)
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    have hf : (fun i' ↦ (Pi.single (y, j) (1 : ℂ) : ((ι → ZMod n) × ι) × κ → ℂ) (z.1, i')) =
        0 := by
      funext i'
      have hne : ((z.1, i') : ((ι → ZMod n) × ι) × κ) ≠ (y, j) := fun h ↦
        hy ((Prod.mk.inj h).1 ▸ z.2)
      exact Pi.single_eq_of_ne hne 1
    rw [norm_eq_zero, euclideanField, hf, WithLp.toLp_zero]
  have h := hE (Pi.single (y, j) 1) x
  rw [h0, mul_zero] at h
  have h2 := norm_le_zero_iff.1
    ((PiLp.norm_apply_le (euclideanField (E *ᵥ Pi.single (y, j) 1) x) i).trans h)
  rw [euclideanField, PiLp.toLp_apply, mulVec_single_one] at h2
  exact h2

/-- **A row in a sup form has bounded scalar row sums**: if
`‖(E v)(x)‖ ≤ c(x) sup_{y ∈ B(x)} ‖v(y)‖` for every vector `v` and every link `x`, with
`c(x) ≥ 0`, then `∑_{b'} ‖E((x, i), b')‖ ≤ √#κ c(x)` (test vector: the conjugate phases of the
row, of colour norm at most `√#κ`). -/
theorem sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (B : (ι → ZMod n) × ι → (ι → ZMod n) × ι → Prop) (c : (ι → ZMod n) × ι → ℝ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤
        c x * ⨆ y : {y : (ι → ZMod n) × ι // B x y}, ‖euclideanField v y.1‖)
    (x : (ι → ZMod n) × ι) (hc : 0 ≤ c x) (i : κ) :
    ∑ b', ‖E (x, i) b'‖ ≤ √(Fintype.card κ) * c x := by
  have hph (z : ℂ) : z * star (z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two, mul_div_assoc, div_self hn,
        mul_one]
  have hph1 (z : ℂ) : ‖star (z / (‖z‖ : ℂ))‖ ≤ 1 := by
    rw [norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self_le_one _
  set v : ((ι → ZMod n) × ι) × κ → ℂ := fun b' ↦ star (E (x, i) b' / (‖E (x, i) b'‖ : ℂ))
  have hrow : (E *ᵥ v) (x, i) = ((∑ b', ‖E (x, i) b'‖ : ℝ) : ℂ) := by
    rw [mulVec, dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ hph _
  have hvn (z : (ι → ZMod n) × ι) : ‖euclideanField v z‖ ≤ √(Fintype.card κ) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i', ‖euclideanField v z i'‖ ^ 2 ≤ ∑ _i' : κ, (1 : ℝ) :=
          Finset.sum_le_sum fun i' _ ↦ pow_le_one₀ (norm_nonneg _) (hph1 (E (x, i) (z, i')))
      _ = Fintype.card κ := by simp
  have hsup : ⨆ y : {y : (ι → ZMod n) × ι // B x y}, ‖euclideanField v y.1‖ ≤
      √(Fintype.card κ) := Real.iSup_le (fun y ↦ hvn y.1) (Real.sqrt_nonneg _)
  calc ∑ b', ‖E (x, i) b'‖ = ‖(E *ᵥ v) (x, i)‖ := by
        rw [hrow, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ ≤ ‖euclideanField (E *ᵥ v) x‖ := PiLp.norm_apply_le (euclideanField (E *ᵥ v) x) i
    _ ≤ c x * ⨆ y : {y : (ι → ZMod n) × ι // B x y}, ‖euclideanField v y.1‖ := hE v x
    _ ≤ c x * √(Fintype.card κ) := mul_le_mul_of_nonneg_left hsup hc
    _ = √(Fintype.card κ) * c x := mul_comm _ _

/-- **The scale-weighted row sums of a matrix in the sup form** (the premise on the scalar row sums
of the local part in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`): if
`‖(E v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖` for every vector `v` and every link `x`
(`dist` the graph distance of the torus, `ℓ` the scale of the base site), for nested domains
separated by `ϱ ≥ 2 R L`, then `∑_{b'} ‖E(b, b')‖ ℓ(b')² ≤ √#κ L² e` for every row `b`: the row
has range `R ℓ(b)` (`apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup`), on which
`ℓ(b') ≤ L ℓ(b)` (`local_layers_radius`), and scalar row sums at most `√#κ e ℓ(b)⁻²`
(`sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup`). -/
theorem sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (b : ((ι → ZMod n) × ι) × κ) :
    ∑ b', ‖E b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ √(Fintype.card κ) * (L : ℝ) ^ 2 * e := by
  obtain ⟨x, i⟩ := b
  have hx0 : 0 < layerScale L k Ω x.1 := layerScale_pos (by omega) x.1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hterm (b' : ((ι → ZMod n) × ι) × κ) :
      ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤
        ‖E (x, i) b'‖ * ((L : ℝ) ^ 2 * layerScale L k Ω x.1 ^ 2) := by
    rcases eq_or_ne (E (x, i) b') 0 with h0 | h0
    · rw [h0, norm_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨⟨y, μ⟩, j⟩ := b'
    have hd : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
        y x.1 : ℝ) ≤ R * layerScale L k Ω x.1 := by
      by_contra hfar
      exact h0 (apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup E _ _ hE hfar i j)
    have ht : torusDist x.1 y ≤ R * (L : ℝ) ^ layer k Ω x.1 := by
      rw [torusDist_eq_dist, SimpleGraph.dist_comm]
      exact hd
    have hlay := (local_layers_radius hL hΩ hsep hR hϱ ht).2.1
    have hy : layerScale L k Ω y ≤ L * layerScale L k Ω x.1 := by
      simp only [layerScale]
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL1 hlay
    calc layerScale L k Ω y ^ 2 ≤ ((L : ℝ) * layerScale L k Ω x.1) ^ 2 :=
          pow_le_pow_left₀ (layerScale_pos (by omega) y).le hy 2
      _ = (L : ℝ) ^ 2 * layerScale L k Ω x.1 ^ 2 := mul_pow _ _ _
  have hsum := sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup E _ _ hE x
    (div_nonneg he (by positivity)) i
  have hx2 : layerScale L k Ω x.1 ^ 2 ≠ 0 := by positivity
  calc ∑ b', ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1 ^ 2
      ≤ ∑ b', ‖E (x, i) b'‖ * ((L : ℝ) ^ 2 * layerScale L k Ω x.1 ^ 2) :=
        Finset.sum_le_sum fun b' _ ↦ hterm b'
    _ = (∑ b', ‖E (x, i) b'‖) * ((L : ℝ) ^ 2 * layerScale L k Ω x.1 ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ (√(Fintype.card κ) * (e / layerScale L k Ω x.1 ^ 2)) *
          ((L : ℝ) ^ 2 * layerScale L k Ω x.1 ^ 2) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = √(Fintype.card κ) * (L : ℝ) ^ 2 * e *
          (layerScale L k Ω x.1 ^ 2 * (layerScale L k Ω x.1 ^ 2)⁻¹) := by ring
    _ = √(Fintype.card κ) * (L : ℝ) ^ 2 * e := by rw [mul_inv_cancel₀ hx2, mul_one]

/-- **The range of a matrix in the sup form, in the layer distance of the corners** (the premise
on the range of the local part in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`):
under the sup form of `sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup`,
on a multiscale geometry separated by `ϱ ≥ 2 R L`, `E(b, b') ≠ 0` implies
`D(r(b), r(b')) ≤ R L + 2 d` (`r` the corner of the cell of the base site, `D` the layer
distance, `d = #ι`): `D(b, b') ≤ R L` (`local_layers_radius`) and `D(r(x), x) ≤ d`
(`layerDist_layerCorner_le`). -/
theorem layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (b b' : ((ι → ZMod n) × ι) × κ) (h : E b b' ≠ 0) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤
        R * L + 2 * Fintype.card ι := by
  obtain ⟨x, i⟩ := b
  obtain ⟨⟨y, μ⟩, j⟩ := b'
  have hd : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
      y x.1 : ℝ) ≤ R * layerScale L k Ω x.1 := by
    by_contra hfar
    exact h (apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup E _ _ hE hfar i j)
  have ht : torusDist x.1 y ≤ R * (L : ℝ) ^ layer k Ω x.1 := by
    rw [torusDist_eq_dist, SimpleGraph.dist_comm]
    exact hd
  have hxy := (local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱ ht).2.2
  have hG := SimpleGraph.addCayley_connected
    (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x.1
  have h2 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
  rw [layerDist_comm hL0] at h2
  have t1 := layerDist_triangle (k := k) (Ω := Ω) hG hL0 (layerCorner L k Ω x.1) x.1
    (layerCorner L k Ω y)
  have t2 := layerDist_triangle (k := k) (Ω := Ω) hG hL0 x.1 y (layerCorner L k Ω y)
  change layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω (layerCorner L k Ω x.1) (layerCorner L k Ω y) ≤ R * L + 2 * Fintype.card ι
  linarith only [t1, t2, h1, h2, hxy]

/-- **The scales on the range of a row in the sup form**: under the sup form of
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup`, on nested domains
separated by `ϱ ≥ 2 R L`, `E(b, b') ≠ 0` implies `ℓ(b') ≤ L ℓ(b)` (the range is `R ℓ(b)`,
`apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup`; `local_layers_radius`). -/
theorem layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    {b b' : ((ι → ZMod n) × ι) × κ} (h : E b b' ≠ 0) :
    layerScale L k Ω b'.1.1 ≤ L * layerScale L k Ω b.1.1 := by
  obtain ⟨x, i⟩ := b
  obtain ⟨⟨y, μ⟩, j⟩ := b'
  have hd : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
      y x.1 : ℝ) ≤ R * layerScale L k Ω x.1 := by
    by_contra hfar
    exact h (apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup E _ _ hE hfar i j)
  have ht : torusDist x.1 y ≤ R * (L : ℝ) ^ layer k Ω x.1 := by
    rw [torusDist_eq_dist, SimpleGraph.dist_comm]
    exact hd
  have hlay := (local_layers_radius hL hΩ hsep hR hϱ ht).2.1
  simp only [layerScale]
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by exact_mod_cast hL) hlay

/-- **The cell blocks of `S E S` from the sup form** (`S = diag ℓ`): under the sup form of
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup` for a HERMITIAN `E`, on
nested domains separated by `ϱ ≥ 2 R L`, for any labels `p` of the links, every block of `S E S`
has `L²` norm at most `L √#κ e`: the Schur test inside the block, with the scalar row sums
`∑_{b'} ℓ(b) ‖E(b, b')‖ ℓ(b') ≤ L ℓ(b)² √#κ e ℓ(b)⁻²`
(`sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup`,
`layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup`) and the same column
sums (`E` Hermitian). -/
theorem l2_blockNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup [DecidableEq κ]
    {Y : Type*} [DecidableEq Y] (p : ((ι → ZMod n) × ι) × κ → Y) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    {ϱ R e : ℝ} (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hH : E.IsHermitian)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (z z' : Y) :
    blockNorm p p (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) z z' ≤
        L * √(Fintype.card κ) * e := by
  have hβ : 0 ≤ (L : ℝ) * √(Fintype.card κ) * e := mul_nonneg (by positivity) he
  have hent (b b' : ((ι → ZMod n) × ι) × κ) :
      ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) b b'‖ =
        layerScale L k Ω b.1.1 * ‖E b b'‖ * layerScale L k Ω b'.1.1 := by
    simp only [mul_diagonal, diagonal_mul]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (layerScale_pos (L := L) (k := k) (Ω := Ω) (by omega) b.1.1).le,
      Real.norm_of_nonneg (layerScale_pos (L := L) (k := k) (Ω := Ω) (by omega) b'.1.1).le]
  have hrow (b : ((ι → ZMod n) × ι) × κ) :
      ∑ b', ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) b b'‖ ≤
        L * √(Fintype.card κ) * e := by
    obtain ⟨x, i⟩ := b
    have hx0 : 0 < layerScale L k Ω x.1 := layerScale_pos (by omega) x.1
    have hsum := sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup E _ _ hE x
      (div_nonneg he (by positivity)) i
    have hterm (b' : ((ι → ZMod n) × ι) × κ) :
        layerScale L k Ω x.1 * ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1 ≤
          L * layerScale L k Ω x.1 ^ 2 * ‖E (x, i) b'‖ := by
      rcases eq_or_ne (E (x, i) b') 0 with h0 | h0
      · rw [h0, norm_zero, mul_zero, zero_mul, mul_zero]
      have hs : layerScale L k Ω b'.1.1 ≤ L * layerScale L k Ω x.1 :=
        layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup hL hΩ hsep hR
          hϱ E hE h0
      calc layerScale L k Ω x.1 * ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1
          ≤ layerScale L k Ω x.1 * ‖E (x, i) b'‖ * (L * layerScale L k Ω x.1) :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg hx0.le (norm_nonneg _))
        _ = L * layerScale L k Ω x.1 ^ 2 * ‖E (x, i) b'‖ := by ring
    calc ∑ b', ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) (x, i) b'‖
        ≤ ∑ b', L * layerScale L k Ω x.1 ^ 2 * ‖E (x, i) b'‖ :=
          Finset.sum_le_sum fun b' _ ↦ (hent (x, i) b').trans_le (hterm b')
      _ = L * layerScale L k Ω x.1 ^ 2 * ∑ b', ‖E (x, i) b'‖ := by rw [Finset.mul_sum]
      _ ≤ L * layerScale L k Ω x.1 ^ 2 *
            (√(Fintype.card κ) * (e / layerScale L k Ω x.1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg L) (sq_nonneg _))
      _ = L * √(Fintype.card κ) * e *
            (layerScale L k Ω x.1 ^ 2 * (layerScale L k Ω x.1 ^ 2)⁻¹) := by ring
      _ = L * √(Fintype.card κ) * e := by rw [mul_inv_cancel₀ (pow_pos hx0 2).ne', mul_one]
  have hcol (b' : ((ι → ZMod n) × ι) × κ) :
      ∑ b, ‖(diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) b b'‖ ≤
        L * √(Fintype.card κ) * e := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun b _ ↦ ?_) (hrow b')
    rw [hent, hent, ← hH.apply b b', norm_star]
    ring
  rw [blockNorm]
  refine (l2_opNorm_le_sqrt_mul_of_row_col_sum_le hβ hβ (fun a ↦ ?_) (fun c ↦ ?_)).trans
    (le_of_eq (Real.sqrt_mul_self hβ))
  · refine (Finset.sum_le_sum fun c _ ↦ ?_).trans (hrow a)
    rw [blockIndicator_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (hcol c)
    rw [blockIndicator_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

/-- **The cell blocks of `S E S` vanish off the corners and beyond the range** (`S = diag ℓ`,
labels the corners `r(b)` of the cells of the base sites): under the sup form of
`layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup` on a multiscale geometry, the
block of `S E S` between `z` and `z'` is `0` unless both are corners (`r ∘ r = r`) and
`D(z, z') ≤ R L + 2 d`. -/
theorem blockNorm_scale_mul_scale_eq_zero_of_norm_euclideanField_mulVec_le_iSup [DecidableEq κ]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    {z z' : ι → ZMod n}
    (h : ¬ (layerCorner L k Ω z = z ∧ layerCorner L k Ω z' = z' ∧
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω z z' ≤ R * L + 2 * Fintype.card ι)) :
    blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) z z' = 0 := by
  have hcor := layerCorner_layerCorner (by have := hgeom.one_le; omega) hgeom.nested hgeom.block
  have h0 : blockIndicator (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) z z' = 0 := by
    ext a c
    rw [blockIndicator_apply, Matrix.zero_apply]
    split_ifs with hac
    · rcases eq_or_ne (E a c) 0 with hE0 | hE0
      · simp only [mul_diagonal, diagonal_mul, hE0, mul_zero, zero_mul]
      · exfalso
        obtain ⟨ha, hc⟩ : layerCorner L k Ω a.1.1 = z ∧ layerCorner L k Ω c.1.1 = z' := hac
        have hD := layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup hgeom hsep hR
          hϱ E hE a c hE0
        refine h ⟨?_, ?_, ?_⟩
        · rw [← ha, hcor]
        · rw [← hc, hcor]
        · rw [← ha, ← hc]
          exact hD
    · rfl
  rw [blockNorm, h0, norm_zero]

/-- **The block Schur norm of `S E S` from the sup form** (the premise on the block Schur norm of
the part of the operator in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`,
`S = diag ℓ`, labels the corners of the cells, weight `e^{σ D}`): under the sup form of
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup` for a HERMITIAN `E`,
on a multiscale geometry separated by `ϱ > 1`, `ϱ ≥ 2 R L`, at a rate `σ > 0` with the counting
condition `2 d log L ≤ (σ / 2) (ϱ - 1)`, the block Schur norm of `S E S` is at most
`L √#κ e · e^{2 σ (R L + 2 d)} κ_σ` (`κ_σ = layerSumConst d L σ`): every block is at most
`L √#κ e` (`l2_blockNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`), vanishes off
the corners and beyond `D = R L + 2 d`
(`blockNorm_scale_mul_scale_eq_zero_of_norm_euclideanField_mulVec_le_iSup`), and the corners are
summed by `sum_exp_neg_layerDist_corner_le`. -/
theorem blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup [DecidableEq κ]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e σ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e) (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hH : E.IsHermitian)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) :
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      L * √(Fintype.card κ) * e * Real.exp (2 * σ * (R * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L σ := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hβ : 0 ≤ (L : ℝ) * √(Fintype.card κ) * e := mul_nonneg (by positivity) he
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hb := l2_blockNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup
    (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) hgeom.one_le hgeom.nested
    hsep hR hϱ he E hH hE
  have hz0 := fun z z' : ι → ZMod n ↦
    blockNorm_scale_mul_scale_eq_zero_of_norm_euclideanField_mulVec_le_iSup (z := z) (z' := z')
      hgeom hsep hR hϱ E hE
  have hsum (x : ι → ZMod n) := sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep hσ le_rfl hcond x
  set D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω with hD
  set M := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) with hM
  set p := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 with hp
  set Rl := R * L + 2 * (Fintype.card ι : ℝ) with hRl
  obtain ⟨F, hFdef⟩ : ∃ F : (ι → ZMod n) → (ι → ZMod n) → ℝ, F = fun z z' ↦
      (L : ℝ) * √(Fintype.card κ) * e * Real.exp (2 * σ * Rl) * Real.exp (-(σ * D z z')) :=
    ⟨_, rfl⟩
  have hF (z z' : ι → ZMod n) : 0 ≤ F z z' := by
    rw [hFdef]
    exact mul_nonneg (mul_nonneg hβ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hterm (z z' : ι → ZMod n) : (expWeight σ D z z' : ℝ) * blockNorm p p M z z' ≤
      if layerCorner L k Ω z = z ∧ layerCorner L k Ω z' = z' then F z z' else 0 := by
    rw [coe_expWeight]
    by_cases hz : layerCorner L k Ω z = z ∧ layerCorner L k Ω z' = z' ∧ D z z' ≤ Rl
    · rw [ite_eq_left ⟨hz.1, hz.2.1⟩]
      have hσD := mul_le_mul_of_nonneg_left hz.2.2 hσ.le
      calc Real.exp (σ * D z z') * blockNorm p p M z z'
          ≤ Real.exp (σ * D z z') * ((L : ℝ) * √(Fintype.card κ) * e) :=
            mul_le_mul_of_nonneg_left (hb z z') (Real.exp_pos _).le
        _ ≤ (L : ℝ) * √(Fintype.card κ) * e * Real.exp (2 * σ * Rl + -(σ * D z z')) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hσD])) hβ
        _ = F z z' := by
            simp only [hFdef]
            rw [Real.exp_add]
            ring
    · rw [hz0 z z' hz, mul_zero]
      split_ifs
      · exact hF z z'
      · exact le_rfl
  refine l2_blockSchurNorm_le_of_sum_mul_le (mul_nonneg (mul_nonneg hβ (Real.exp_pos _).le) hκσ)
    (fun z ↦ ?_) fun z' ↦ ?_
  · have h1 (z' : ι → ZMod n) : (expWeight σ D z z' : ℝ) * blockNorm p p M z z' ≤
        if layerCorner L k Ω z' = z' then F z z' else 0 := by
      refine (hterm z z').trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact hF z z'
      · exact le_rfl
    refine (Finset.sum_le_sum fun z' _ ↦ h1 z').trans ?_
    rw [← Finset.sum_filter]
    simp only [hFdef]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum z) (mul_nonneg hβ (Real.exp_pos _).le)
  · have h1 (z : ι → ZMod n) : (expWeight σ D z z' : ℝ) * blockNorm p p M z z' ≤
        if layerCorner L k Ω z = z then F z' z else 0 := by
      refine (hterm z z').trans ?_
      split_ifs with h1 h2
      · simp only [hFdef]
        rw [hD, layerDist_comm hL0 z z']
      · exact absurd h1.1 h2
      · exact hF z' z
      · exact le_rfl
    refine (Finset.sum_le_sum fun z _ ↦ h1 z).trans ?_
    rw [← Finset.sum_filter]
    simp only [hFdef]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum z') (mul_nonneg hβ (Real.exp_pos _).le)

/-- **The scale-weighted scalar row sums of a matrix in the sup form**: under the sup form of
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup`, on nested domains
separated by `ϱ ≥ 2 R L`, `∑_{b'} ℓ(b) ‖E(b, b')‖ ℓ(b') ≤ L √#κ e` for every row `b`: the row has
scalar row sums at most `√#κ e ℓ(b)⁻²` (`sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup`)
and `ℓ(b') ≤ L ℓ(b)` where `E(b, b') ≠ 0`
(`layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup`). -/
theorem sum_scale_mul_norm_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (b : ((ι → ZMod n) × ι) × κ) :
    ∑ b', layerScale L k Ω b.1.1 * ‖E b b'‖ * layerScale L k Ω b'.1.1 ≤
      L * √(Fintype.card κ) * e := by
  obtain ⟨x, i⟩ := b
  have hx0 : 0 < layerScale L k Ω x.1 := layerScale_pos (by omega) x.1
  have hsum := sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup E _ _ hE x
    (div_nonneg he (by positivity)) i
  have hterm (b' : ((ι → ZMod n) × ι) × κ) :
      layerScale L k Ω x.1 * ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1 ≤
        L * layerScale L k Ω x.1 ^ 2 * ‖E (x, i) b'‖ := by
    rcases eq_or_ne (E (x, i) b') 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero, zero_mul, mul_zero]
    have hs : layerScale L k Ω b'.1.1 ≤ L * layerScale L k Ω x.1 :=
      layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup hL hΩ hsep hR
        hϱ E hE h0
    calc layerScale L k Ω x.1 * ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1
        ≤ layerScale L k Ω x.1 * ‖E (x, i) b'‖ * (L * layerScale L k Ω x.1) :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg hx0.le (norm_nonneg _))
      _ = L * layerScale L k Ω x.1 ^ 2 * ‖E (x, i) b'‖ := by ring
  calc ∑ b', layerScale L k Ω x.1 * ‖E (x, i) b'‖ * layerScale L k Ω b'.1.1
      ≤ ∑ b', L * layerScale L k Ω x.1 ^ 2 * ‖E (x, i) b'‖ :=
        Finset.sum_le_sum fun b' _ ↦ hterm b'
    _ = L * layerScale L k Ω x.1 ^ 2 * ∑ b', ‖E (x, i) b'‖ := by rw [Finset.mul_sum]
    _ ≤ L * layerScale L k Ω x.1 ^ 2 *
          (√(Fintype.card κ) * (e / layerScale L k Ω x.1 ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg L) (sq_nonneg _))
    _ = L * √(Fintype.card κ) * e *
          (layerScale L k Ω x.1 ^ 2 * (layerScale L k Ω x.1 ^ 2)⁻¹) := by ring
    _ = L * √(Fintype.card κ) * e := by rw [mul_inv_cancel₀ (pow_pos hx0 2).ne', mul_one]

/-- **The form of a Hermitian matrix in the sup form, in the scale norm**: under the sup form of
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup` for a HERMITIAN `E`,
on nested domains separated by `ϱ ≥ 2 R L`, `‖⟨w, E w⟩‖ ≤ L √#κ e ∑_b ℓ(b)⁻² ‖w_b‖²` for every
vector `w`: the weighted Schur test
(`Matrix.norm_star_dotProduct_mulVec_le_of_weighted_row_col_sum_le`) with the weights `ℓ`, the
row sums `sum_scale_mul_norm_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup` and the same
column sums (`E` Hermitian). -/
theorem norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hH : E.IsHermitian)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ‖star w ⬝ᵥ (E *ᵥ w)‖ ≤
      L * √(Fintype.card κ) * e * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 := by
  have hβ : 0 ≤ (L : ℝ) * √(Fintype.card κ) * e := mul_nonneg (by positivity) he
  have hrow := sum_scale_mul_norm_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hL hΩ hsep
    hR hϱ he E hE
  have hcol (b' : ((ι → ZMod n) × ι) × κ) :
      ∑ b, layerScale L k Ω b.1.1 * ‖E b b'‖ * layerScale L k Ω b'.1.1 ≤
        L * √(Fintype.card κ) * e := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun b _ ↦ ?_) (hrow b')
    rw [← hH.apply b b', norm_star]
    ring
  have hω : ∀ b : ((ι → ZMod n) × ι) × κ, 0 < layerScale L k Ω b.1.1 := fun b ↦
    layerScale_pos (by omega) b.1.1
  have key := norm_star_dotProduct_mulVec_le_of_weighted_row_col_sum_le (𝕜 := ℂ) (A := E)
    (ω := fun b : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω b.1.1) hω hβ hrow hcol w
  rw [Real.sqrt_mul_self hβ] at key
  exact key

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_iSup_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_iSup_of_local

/-- info:
'LatticeGauge.Multiscale.apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.apply_eq_zero_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.l2_blockNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.l2_blockNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_mul_scale_eq_zero_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_scale_mul_scale_eq_zero_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.sum_scale_mul_norm_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_scale_mul_norm_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
