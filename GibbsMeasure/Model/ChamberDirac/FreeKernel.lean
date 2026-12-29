/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ComplexSymbol
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Coeff
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.SingularDecay
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripShift

/-!
# The free chamber Green kernel

The free chamber operator `D₀ + m` on the infinite lattice `ℤ^(n+1)` is diagonalized by the
Fourier transform; its Green kernel is the Fourier coefficient of the inverse symbol
(FBM1 §2.3):

  `G_m(c) = ∫_{(ℝ/ℤ)^(n+1)} e^{2πi c·x} 𝒟_m(2πx)⁻¹ dx` (`freeChamberKernel`),

the kernel from `(c', g', β)` to `(c' + c, g, α)` being the `((g, α), (g', β))` entry. This file
owns the kernel, its light part `G_m^l(c) = J (B_m^{-1})^(c) J*` (`freeLightKernel`) and heavy
part `G_m^h = G_m - G_m^l` (`freeHeavyKernel`), and their decay (FBM1 Proposition 2.3).

## Main results

* `torusChamberSymbol_coe`, `torusSchurSymbol_coe`: the symbols on the momentum torus are
  `𝒟_m(2πx)`, `B_m(2πx)`.
* `l2_opNorm_one_sub_mul_chamberSymbol_mul_le`, `l2_opNorm_mul_chamberSymbol_mul_one_sub_le`:
  the cross blocks `Q𝒟P`, `P𝒟Q` are `O(|q|)`; `norm_complexHeavySymbol_mul_mul_le`,
  `norm_mul_complexChamberSymbol_mul_complexHeavySymbol_le`: at complex momenta `z` in the strip
  `|Im z_μ| ≤ θ₀`, `R = H𝒟P` and `R' = P𝒟H` are `O(|Re z| + |Im z|)`.
* `complexHeavyRemainder_eq`: on the invertible domain, the heavy remainder
  `𝒟⁻¹ - J B⁻¹ J* = -L R' - R L + R L R' + H`.
* `exists_norm_iteratedFDeriv_complexHeavyRemainder_le`,
  `exists_norm_iteratedFDeriv_bond_inverse_le`: the heavy remainder and `(e^{iσz_μ} - 1) B⁻¹` have
  order `0` on the strip `|Im z_μ| ≤ κ m`, `‖Dᵏ‖ ≤ C (|Re z|² + m²)^{-k/2}`.
* `exists_norm_iteratedFDeriv_inverse_complexChamberSymbol_le`: the full inverse symbol has order
  `-1` on the strip, including all derivatives through any fixed order.
* `exists_norm_mFourierCoeff_le_of_order`: a holomorphic symbol of order `α` at real momenta
  gives Fourier coefficients `O((1 + |c|)^{-(n+1+α)})` on the torus, uniformly in `m`;
  `exists_norm_mFourierCoeff_le_exp_of_order`: with the order bound on the strip
  `|Im z_μ| ≤ κ m`, periodicity and holomorphy there, `O(e^{-κ m |c|} (1 + |c|)^{-(n+1+α)})`
  (contour shift, `UnitAddTorus.mFourierCoeff_eq_exp_mul_of_strip`).

The decay of the kernels themselves is in `Model/ChamberDirac/FreeKernelDecay`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix SemidirectProduct CubicalCell MeasureTheory
open scoped Matrix.Norms.L2Operator Interval

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleFreeKernel : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### The symbol on the momentum torus -/

/-- **The free chamber symbol on the momentum torus** `(ℝ/ℤ)^(n+1)`: the external phase of `x` is
`e^{2πi σ x_μ}` (`fourier σ`), so that at `x = q / 2π` it is `𝒟_m(q)` (`torusChamberSymbol_coe`). -/
noncomputable def torusChamberSymbol (m : ℂ) (x : UnitAddTorus (Fin (n + 1))) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (m + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)) • 1 - ∑ j : Fin (n + 1), symbolHopping γ w ρ j.castSucc -
    diagonal (fun a ↦ fourier ((a.1.2.left (a.1.2.right 0) : ℤˣ) : ℤ) (x (a.1.2.right 0))) *
      symbolHopping γ w ρ (Fin.last (n + 1))

theorem torusChamberSymbol_coe (m : ℂ) (p : Fin (n + 1) → ℝ) :
    torusChamberSymbol γ w ρ m (fun μ ↦ (p μ : UnitAddCircle)) =
      complexChamberSymbol γ w ρ m (fun μ ↦ ((2 * Real.pi * p μ : ℝ) : ℂ)) := by
  rw [torusChamberSymbol, complexChamberSymbol]
  congr 3
  funext a
  rw [fourier_coe_apply, momentumPhase]
  push_cast
  ring_nf

/-- The Schur symbol on the momentum torus. -/
noncomputable def torusSchurSymbol (m : ℂ) (x : UnitAddTorus (Fin (n + 1))) :
    Matrix (Unit × s) (Unit × s) ℂ :=
  splitSchur (clusterLiftMatrix (n := n)) clusterMeanMatrix (torusChamberSymbol γ w ρ m x)

theorem torusSchurSymbol_coe (m : ℂ) (p : Fin (n + 1) → ℝ) :
    torusSchurSymbol γ w ρ m (fun μ ↦ (p μ : UnitAddCircle)) =
      complexSchurSymbol γ w ρ m (fun μ ↦ ((2 * Real.pi * p μ : ℝ) : ℂ)) := by
  rw [torusSchurSymbol, torusChamberSymbol_coe, complexSchurSymbol]

/-! ### The kernels -/

/-- The lift `X ↦ J X J*` from the light space. -/
noncomputable def lightLift :
    Matrix (Unit × s) (Unit × s) ℂ →L[ℂ]
      Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  LinearMap.toContinuousLinearMap ((mulRightLinearMap _ ℂ clusterMeanMatrix).comp
    (mulLeftLinearMap _ ℂ (clusterLiftMatrix (n := n))))

theorem lightLift_apply (X : Matrix (Unit × s) (Unit × s) ℂ) :
    lightLift X = clusterLiftMatrix (n := n) * X * clusterMeanMatrix :=
  rfl

/-- `‖J X J*‖ ≤ ‖X‖`: `‖J ξ‖² = |O| ‖ξ‖²` and `|O| ‖J* f‖² ≤ ‖f‖²`. -/
theorem l2_opNorm_lightLift_apply_le (X : Matrix (Unit × s) (Unit × s) ℂ) :
    ‖lightLift (n := n) X‖ ≤ ‖X‖ := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg _) fun v ↦ ?_
  rw [lightLift_apply, ← mulVec_mulVec, ← mulVec_mulVec, clusterMeanMatrix_mulVec,
    clusterLiftMatrix_mulVec, sum_norm_clusterLift_sq]
  have h1 := sum_norm_mulVec_sq_le X (clusterMean v)
  have h2 := sum_norm_sq_eq_card_mul_add v
  have h3 : 0 ≤ ∑ a, ‖clusterRemainder v a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hO : (0 : ℝ) ≤ Fintype.card (SignedPerm (Fin (n + 1))) := Nat.cast_nonneg _
  calc (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) * ∑ b, ‖(X *ᵥ clusterMean v) b‖ ^ 2
      ≤ Fintype.card (SignedPerm (Fin (n + 1))) * (‖X‖ ^ 2 * ∑ b, ‖clusterMean v b‖ ^ 2) := by
        gcongr
    _ = ‖X‖ ^ 2 * (Fintype.card (SignedPerm (Fin (n + 1))) * ∑ b, ‖clusterMean v b‖ ^ 2) := by
        ring
    _ ≤ ‖X‖ ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        gcongr
        linarith

theorem l2_opNorm_lightLift_le : ‖lightLift (n := n) (s := s)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    rw [one_mul]
    exact l2_opNorm_lightLift_apply_le X

/-- **The free chamber Green kernel** (FBM1 Proposition 2.3):
`G_m(c) = ∫ e^{2πi c·x} 𝒟_m(2πx)⁻¹ dx`, the Fourier coefficient of the inverse symbol at `-c`.
Its `((g, α), (g', β))` entry is the kernel from `(c', g', β)` to `(c' + c, g, α)` in counting
measure (FBM1's kernel, relative to the label measure `|O|⁻¹ ∑_g`, is `|O|` times it). At `m = 0`
the inverse symbol (`Ring.inverse`, `0` where singular) is integrable
(`integrable_freeChamberSymbolInverse`). -/
noncomputable def freeChamberKernel (m : ℂ) (c : Fin (n + 1) → ℤ) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  UnitAddTorus.mFourierCoeff (fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)) (-c)

/-- **The light part of the free kernel** on the light space: `G_m^l(c) = (B_m⁻¹)^(-c)`; its lift
`J G_m^l(c) J*` (`lightLift`) does not depend on the chamber labels. -/
noncomputable def freeLightKernel (m : ℂ) (c : Fin (n + 1) → ℤ) : Matrix (Unit × s) (Unit × s) ℂ :=
  UnitAddTorus.mFourierCoeff (fun x ↦ Ring.inverse (torusSchurSymbol γ w ρ m x)) (-c)

/-- **The heavy part of the free kernel**: `G_m^h = G_m - J G_m^l J*`. -/
noncomputable def freeHeavyKernel (m : ℂ) (c : Fin (n + 1) → ℤ) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  freeChamberKernel γ w ρ m c - lightLift (freeLightKernel γ w ρ m c)

/-! ### The cross blocks vanish at zero momentum -/

theorem wilsonT_le_sum_sq (q : Fin (n + 1) → ℝ) : 2 * wilsonT q ≤ ∑ μ, q μ ^ 2 := by
  rw [wilsonT, mul_sum]
  exact sum_le_sum fun μ _ ↦ by nlinarith [Real.one_sub_sq_div_two_le_cos (x := q μ)]

/-- **The block `D_hl = Q 𝒟 P` in operator norm**: `‖Q 𝒟_m(q) P‖² ≤ c_lh² · 2 t(q)`. -/
theorem l2_opNorm_one_sub_mul_chamberSymbol_mul_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (m : ℝ) (q : Fin (n + 1) → ℝ) :
    ‖(1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) * chamberSymbol γ w ρ m q *
        (clusterLiftMatrix * clusterMeanMatrix)‖ ≤
      |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * √(∑ μ, q μ ^ 2) := by
  have hO : (0 : ℝ) < Fintype.card (SignedPerm (Fin (n + 1))) := Nat.cast_pos.2 Fintype.card_pos
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity) fun v ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, one_sub_clusterLiftMatrix_mul_mulVec,
    clusterLiftMatrix_mul_clusterMeanMatrix_mulVec]
  have h1 := sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le (ρ := ρ) (m := m) hγ
    hγγ hw q (clusterMean v)
  have h2 := sum_norm_sq_eq_card_mul_add v
  have h3 : 0 ≤ ∑ a, ‖clusterRemainder v a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have h4 := wilsonT_le_sum_sq q
  have h5 : (0 : ℝ) ≤ ∑ b, ‖clusterMean v b‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hn : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  set c := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1)
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun μ _ ↦ sq_nonneg (q μ))]
  rw [inv_mul_le_iff₀ hO] at h1
  have ht0 : 0 ≤ 2 * wilsonT q := by have := wilsonT_nonneg q; linarith
  have h6 : c ^ 2 / (n + 1) * (2 * wilsonT q * ∑ b, ‖clusterMean v b‖ ^ 2) ≤
      c ^ 2 * ((∑ μ, q μ ^ 2) * ∑ b, ‖clusterMean v b‖ ^ 2) := by
    have : c ^ 2 / (n + 1) ≤ c ^ 2 := div_le_self (sq_nonneg c) hn
    gcongr
  calc ∑ a, ‖clusterRemainder (chamberSymbol γ w ρ m q *ᵥ clusterLift (clusterMean v)) a‖ ^ 2
      ≤ Fintype.card (SignedPerm (Fin (n + 1))) *
          (c ^ 2 * ((∑ μ, q μ ^ 2) * ∑ b, ‖clusterMean v b‖ ^ 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h6 hO.le)
    _ = c ^ 2 * (∑ μ, q μ ^ 2) * (Fintype.card (SignedPerm (Fin (n + 1))) *
          ∑ b, ‖clusterMean v b‖ ^ 2) := by ring
    _ ≤ c ^ 2 * (∑ μ, q μ ^ 2) * ∑ a, ‖v a‖ ^ 2 := by
        gcongr
        linarith

/-- **The block `D_lh = P 𝒟 Q` in operator norm**: `‖P 𝒟_m(q) Q‖² ≤ c_lh² · 2 t(q)`. -/
theorem l2_opNorm_mul_chamberSymbol_mul_one_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (m : ℝ) (q : Fin (n + 1) → ℝ) :
    ‖clusterLiftMatrix (n := n) * clusterMeanMatrix * chamberSymbol γ w ρ m q *
        (1 - clusterLiftMatrix * clusterMeanMatrix)‖ ≤
      |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * √(∑ μ, q μ ^ 2) := by
  have hO : (0 : ℝ) < Fintype.card (SignedPerm (Fin (n + 1))) := Nat.cast_pos.2 Fintype.card_pos
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity) fun v ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, one_sub_clusterLiftMatrix_mul_mulVec,
    clusterLiftMatrix_mul_clusterMeanMatrix_mulVec, sum_norm_clusterLift_sq]
  have h1 := sum_norm_clusterMean_chamberSymbol_mulVec_clusterRemainder_sq_le (ρ := ρ) (m := m) hγ
    hγγ hw q v
  have h4 := wilsonT_le_sum_sq q
  have hn : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hv : (0 : ℝ) ≤ ∑ a, ‖v a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  set c := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1)
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun μ _ ↦ sq_nonneg (q μ))]
  calc (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) *
        ∑ b, ‖clusterMean (chamberSymbol γ w ρ m q *ᵥ clusterRemainder v) b‖ ^ 2
      ≤ Fintype.card (SignedPerm (Fin (n + 1))) * (c ^ 2 / (n + 1) * (2 * wilsonT q) *
          ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * ∑ a, ‖v a‖ ^ 2)) := by gcongr
    _ = c ^ 2 / (n + 1) * (2 * wilsonT q) * ∑ a, ‖v a‖ ^ 2 := by field_simp
    _ ≤ c ^ 2 * (∑ μ, q μ ^ 2) * ∑ a, ‖v a‖ ^ 2 := by
        have : c ^ 2 / (n + 1) ≤ c ^ 2 := div_le_self (sq_nonneg c) hn
        have h0 : 0 ≤ 2 * wilsonT q := by have := wilsonT_nonneg q; linarith
        gcongr

/-! ### The inverse symbol through the Schur complement -/

/-- The open set of `(m, z)` at which the heavy block and `B_m(z)` are invertible; there
`𝒟_m(z)` is invertible (`isUnit_complexChamberSymbol_of_mem`). -/
def complexInvertibleDomain : Set (ℂ × (Fin (n + 1) → ℂ)) :=
  complexHeavyDomain γ w ρ ∩ (fun p ↦ complexSchurSymbol γ w ρ p.1 p.2) ⁻¹' {X | IsUnit X}

theorem complexInvertibleDomain_subset :
    complexInvertibleDomain (n := n) γ w ρ ⊆ complexHeavyDomain γ w ρ :=
  Set.inter_subset_left

theorem isOpen_complexInvertibleDomain : IsOpen (complexInvertibleDomain γ w ρ) :=
  (contDiffOn_complexSchurSymbol γ w ρ (N := 0)).continuousOn.isOpen_inter_preimage
    (isOpen_complexHeavyDomain γ w ρ) Units.isOpen

theorem isUnit_complexChamberSymbol_of_mem {p : ℂ × (Fin (n + 1) → ℂ)}
    (hp : p ∈ complexInvertibleDomain γ w ρ) : IsUnit (complexChamberSymbol γ w ρ p.1 p.2) := by
  have h := mul_eq_one_of_splitSchur (J := clusterLiftMatrix (n := n) (X := Unit) (s := s))
    clusterMeanMatrix_mul_clusterLiftMatrix_unit hp.1 ((isUnit_iff_isUnit_det _).1 hp.2)
  exact (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse h)

/-- **The heavy remainder of the inverse symbol** on the invertible domain: with `L = J B⁻¹ J*`,
`R = H 𝒟 P`, `R' = P 𝒟 H`, `𝒟⁻¹ - L = -L R' - R L + R L R' + H`. -/
theorem ringInverse_sub_lightLift_eq {p : ℂ × (Fin (n + 1) → ℂ)}
    (hp : p ∈ complexInvertibleDomain γ w ρ) :
    Ring.inverse (complexChamberSymbol γ w ρ p.1 p.2) -
        lightLift (Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) =
      -(lightLift (Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) *
          (clusterLiftMatrix (n := n) * clusterMeanMatrix * complexChamberSymbol γ w ρ p.1 p.2 *
            complexHeavySymbol γ w ρ p.1 p.2)) -
        complexHeavySymbol γ w ρ p.1 p.2 * complexChamberSymbol γ w ρ p.1 p.2 *
            (clusterLiftMatrix * clusterMeanMatrix) *
          lightLift (Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) +
        complexHeavySymbol γ w ρ p.1 p.2 * complexChamberSymbol γ w ρ p.1 p.2 *
            (clusterLiftMatrix * clusterMeanMatrix) *
          lightLift (Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) *
          (clusterLiftMatrix * clusterMeanMatrix * complexChamberSymbol γ w ρ p.1 p.2 *
            complexHeavySymbol γ w ρ p.1 p.2) + complexHeavySymbol γ w ρ p.1 p.2 := by
  have h := inv_sub_eq_of_splitSchur (J := clusterLiftMatrix (n := n) (X := Unit) (s := s))
    clusterMeanMatrix_mul_clusterLiftMatrix_unit hp.1 ((isUnit_iff_isUnit_det _).1 hp.2)
  rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, lightLift_apply]
  exact h

/-! ### Orders of singularity at real momenta -/

omit [DecidableEq s] [Fintype s] in
/-- For `0 < t ≤ T₀`, `1 ≤ T₀` and `-N ≤ α - i ≤ 0`: `1 ≤ T₀ᴺ t^(α - i)`. -/
theorem one_le_pow_mul_zpow {t T₀ : ℝ} (ht : 0 < t) (htT : t ≤ T₀) (hT : 1 ≤ T₀) {N i : ℕ}
    (hi : i ≤ N) {α : ℤ} (hα0 : 0 ≤ α) (hαi : α ≤ i) : 1 ≤ T₀ ^ N * t ^ (α - i) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, α - i = -(j : ℤ) := ⟨(i - α).toNat, by omega⟩
  have hjN : j ≤ N := by omega
  rw [hj, _root_.zpow_neg, zpow_natCast]
  have h1 : t ^ j ≤ T₀ ^ j := pow_le_pow_left₀ ht.le htT j
  have h2 : T₀ ^ j ≤ T₀ ^ N := pow_le_pow_right₀ hT hjN
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact h1.trans h2

/-- The light inverse `J B⁻¹ J*` has order `-1` at real momenta: `‖Dⁱ (J B⁻¹ J*)‖ ≤ C t^{-1-i}`,
`t = (|q|² + m²)^{1/2}`. -/
theorem norm_iteratedFDeriv_lightLift_inverse_le {C : ℝ} {p : ℂ × (Fin (n + 1) → ℂ)}
    (hp : p ∈ complexInvertibleDomain γ w ρ) {i : ℕ} {t : ℝ}
    (h : ‖iteratedFDeriv ℂ i (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) p‖ ≤ C * t ^ ((-1 : ℤ) - i)) :
    ‖iteratedFDeriv ℂ i (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      lightLift (n := n) (Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2))) p‖ ≤
        C * t ^ ((-1 : ℤ) - i) := by
  have hS := isOpen_complexInvertibleDomain γ w ρ
  have hg : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (complexInvertibleDomain γ w ρ) :=
    ((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun p hp ↦ hp.2
  rw [← iteratedFDerivWithin_of_isOpen i hS hp] at h ⊢
  refine ((lightLift (n := n) (s := s)).norm_iteratedFDerivWithin_comp_left (hg p hp)
    hS.uniqueDiffOn hp (by exact_mod_cast le_top)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) l2_opNorm_lightLift_le).trans h

theorem l2_opNorm_clusterLiftMatrix_mul_clusterMeanMatrix_le :
    ‖clusterLiftMatrix (n := n) (X := Unit) (s := s) *
      clusterMeanMatrix (n := n) (X := Unit) (s := s)‖ ≤ 1 := by
  have h := l2_opNorm_lightLift_apply_le (n := n) (s := s) 1
  rw [lightLift_apply, Matrix.mul_one] at h
  exact h.trans l2_opNorm_one_le

theorem l2_opNorm_one_sub_clusterLiftMatrix_mul_clusterMeanMatrix_le :
    ‖1 - clusterLiftMatrix (n := n) (X := Unit) (s := s) *
      clusterMeanMatrix (n := n) (X := Unit) (s := s)‖ ≤ 2 := by
  have h1 : ‖(1 : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
      ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ)‖ ≤ 1 := l2_opNorm_one_le
  have h2 := l2_opNorm_clusterLiftMatrix_mul_clusterMeanMatrix_le (n := n) (s := s)
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The strip bound in the imaginary part**: for `|Im z_μ| ≤ θ₀`,
`‖𝒟_m(z) - 𝒟_m(Re z)‖ ≤ c_lh' e^{θ₀} |Im z|_∞`, `c_lh' = (|w_{n+1}|/2)(|ρ| + 1)`. -/
theorem norm_complexChamberSymbol_sub_re_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (m : ℂ)
    {z : Fin (n + 1) → ℂ} {θ : ℝ} (hz : ∀ μ, |(z μ).im| ≤ θ) :
    ‖complexChamberSymbol γ w ρ m z - complexChamberSymbol γ w ρ m (fun μ ↦ ((z μ).re : ℂ))‖ ≤
      |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (Real.exp θ * ‖fun μ ↦ (z μ).im‖) := by
  set y : Fin (n + 1) → ℝ := fun μ ↦ (z μ).im
  have hy : ∀ μ, |y μ| ≤ ‖y‖ := fun μ ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y μ
  have hzre : z = fun μ ↦ ((z μ).re : ℂ) + (y μ : ℂ) * Complex.I := funext fun μ ↦
    (Complex.re_add_im (z μ)).symm
  have h := norm_complexChamberSymbol_sub_le γ w ρ hγ hγγ m (fun μ ↦ (z μ).re) y hy
  rw [← hzre] at h
  refine h.trans ?_
  have hθ : ‖y‖ ≤ θ := (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hz 0))).2 fun μ ↦ by
    rw [Real.norm_eq_abs]
    exact hz μ
  have h1 : Real.exp ‖y‖ - 1 ≤ ‖y‖ * Real.exp ‖y‖ := by
    have := Real.add_one_le_exp (-‖y‖)
    rw [Real.exp_neg] at this
    have hpos := Real.exp_pos ‖y‖
    rw [← sub_nonneg] at this ⊢
    have : 0 ≤ (Real.exp ‖y‖)⁻¹ - (-‖y‖ + 1) := this
    have e : ‖y‖ * Real.exp ‖y‖ - (Real.exp ‖y‖ - 1) =
        Real.exp ‖y‖ * ((Real.exp ‖y‖)⁻¹ - (-‖y‖ + 1)) := by
      field_simp
      ring
    rw [e]
    positivity
  have h2 : ‖y‖ * Real.exp ‖y‖ ≤ Real.exp θ * ‖y‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hθ) (norm_nonneg _)
  gcongr
  exact h1.trans h2

/-- **`R = H 𝒟 P` vanishes at zero momentum, on the strip**: for `m ≥ 0`, `|Im z_μ| ≤ θ₀`,
`‖H_m(z) 𝒟_m(z) P‖ ≤ (g_h/2)⁻¹ c_lh' (|Re z| + 2 e^{θ₀} |Im z|_∞)`. -/
theorem norm_complexHeavySymbol_mul_mul_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) {z : Fin (n + 1) → ℂ} (hz : ∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ) :
    ‖complexHeavySymbol γ w ρ m z * complexChamberSymbol γ w ρ m z *
        (clusterLiftMatrix (n := n) * clusterMeanMatrix)‖ ≤
      (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
        (√(∑ μ, (z μ).re ^ 2) + 2 * (Real.exp (heavyStripWidth w ρ) *
          ‖fun μ ↦ (z μ).im‖))) := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  set H := complexHeavySymbol γ w ρ m z with hHdef
  set A := complexChamberSymbol γ w ρ m z
  set A₀ := complexChamberSymbol γ w ρ m (fun μ ↦ ((z μ).re : ℂ)) with hA₀def
  set P := clusterLiftMatrix (n := n) (X := Unit) (s := s) * clusterMeanMatrix
  have hHP : H * P = 0 := by
    rw [← Matrix.mul_assoc, hHdef, complexHeavySymbol, splitHeavyInverse_mul _ hJ, Matrix.zero_mul]
  have heq : H * A * P = H * ((1 - P) * A₀ * P + (1 - P) * (A - A₀) * P) := by
    have h : H * ((1 - P) * A₀ * P + (1 - P) * (A - A₀) * P) = H * A * P - H * P * A * P := by
      noncomm_ring
    rw [h, hHP, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [heq]
  refine (l2_opNorm_mul _ _).trans ?_
  have hH : ‖H‖ ≤ (ρ * internalGap w / 4)⁻¹ :=
    (isUnit_det_complexChamberSymbol_heavy γ w ρ hγ hγγ hρ hw0 hm hz).2.trans
      (inv_anti₀ (by positivity) (by linarith))
  have h0 : ‖(1 - P) * A₀ * P‖ ≤ |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
      √(∑ μ, (z μ).re ^ 2) := by
    rw [hA₀def, complexChamberSymbol_ofReal]
    exact l2_opNorm_one_sub_mul_chamberSymbol_mul_le γ w ρ hγ hγγ hw m _
  have h1 : ‖(1 - P) * (A - A₀) * P‖ ≤ 2 * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
      (Real.exp (heavyStripWidth w ρ) * ‖fun μ ↦ (z μ).im‖)) := by
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      l2_opNorm_clusterLiftMatrix_mul_clusterMeanMatrix_le).trans ?_
    refine (l2_opNorm_mul _ _).trans ?_
    exact mul_le_mul l2_opNorm_one_sub_clusterLiftMatrix_mul_clusterMeanMatrix_le
      (norm_complexChamberSymbol_sub_re_le γ w ρ hγ hγγ _ hz) (norm_nonneg _) zero_le_two
  calc ‖H‖ * ‖(1 - P) * A₀ * P + (1 - P) * (A - A₀) * P‖
      ≤ (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
          √(∑ μ, (z μ).re ^ 2) + 2 * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
            (Real.exp (heavyStripWidth w ρ) * ‖fun μ ↦ (z μ).im‖))) :=
        mul_le_mul hH ((norm_add_le _ _).trans (add_le_add h0 h1)) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- **`R' = P 𝒟 H` vanishes at zero momentum, on the strip**. -/
theorem norm_mul_complexChamberSymbol_mul_complexHeavySymbol_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) {z : Fin (n + 1) → ℂ} (hz : ∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ) :
    ‖clusterLiftMatrix (n := n) * clusterMeanMatrix * complexChamberSymbol γ w ρ m z *
        complexHeavySymbol γ w ρ m z‖ ≤
      (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
        (√(∑ μ, (z μ).re ^ 2) + 2 * (Real.exp (heavyStripWidth w ρ) *
          ‖fun μ ↦ (z μ).im‖))) := by
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  set H := complexHeavySymbol γ w ρ m z with hHdef
  set A := complexChamberSymbol γ w ρ m z
  set A₀ := complexChamberSymbol γ w ρ m (fun μ ↦ ((z μ).re : ℂ)) with hA₀def
  set P := clusterLiftMatrix (n := n) (X := Unit) (s := s) * clusterMeanMatrix
  have hPH : P * H = 0 := by
    rw [Matrix.mul_assoc, hHdef, complexHeavySymbol, mul_splitHeavyInverse _ hJ, Matrix.mul_zero]
  have heq : P * A * H = (P * A₀ * (1 - P) + P * (A - A₀) * (1 - P)) * H := by
    have h : (P * A₀ * (1 - P) + P * (A - A₀) * (1 - P)) * H = P * A * H - P * A * (P * H) := by
      noncomm_ring
    rw [h, hPH, Matrix.mul_zero, sub_zero]
  rw [heq]
  refine (l2_opNorm_mul _ _).trans ?_
  have hH : ‖H‖ ≤ (ρ * internalGap w / 4)⁻¹ :=
    (isUnit_det_complexChamberSymbol_heavy γ w ρ hγ hγγ hρ hw0 hm hz).2.trans
      (inv_anti₀ (by positivity) (by linarith))
  have h0 : ‖P * A₀ * (1 - P)‖ ≤ |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
      √(∑ μ, (z μ).re ^ 2) := by
    rw [hA₀def, complexChamberSymbol_ofReal]
    exact l2_opNorm_mul_chamberSymbol_mul_one_sub_le γ w ρ hγ hγγ hw m _
  have h1 : ‖P * (A - A₀) * (1 - P)‖ ≤ 2 * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
      (Real.exp (heavyStripWidth w ρ) * ‖fun μ ↦ (z μ).im‖)) := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul l2_opNorm_one_sub_clusterLiftMatrix_mul_clusterMeanMatrix_le ?_
      (norm_nonneg _) zero_le_two
    refine (l2_opNorm_mul _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _)
      l2_opNorm_clusterLiftMatrix_mul_clusterMeanMatrix_le).trans
        (norm_complexChamberSymbol_sub_re_le γ w ρ hγ hγγ _ hz)
  calc ‖P * A₀ * (1 - P) + P * (A - A₀) * (1 - P)‖ * ‖H‖
      ≤ (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * √(∑ μ, (z μ).re ^ 2) +
          2 * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
            (Real.exp (heavyStripWidth w ρ) * ‖fun μ ↦ (z μ).im‖))) *
          (ρ * internalGap w / 4)⁻¹ :=
        mul_le_mul ((norm_add_le _ _).trans (add_le_add h0 h1)) hH (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

omit [DecidableEq s] [Fintype s] in
/-- An order-`1` bound from a zeroth-order bound `a₀ ≤ c₀ t` and a uniform bound `aᵢ ≤ K`:
`aᵢ ≤ max c₀ (max K 0 · T₀ᴺ) t^(1 - i)` for `i ≤ N`, `0 < t ≤ T₀`, `1 ≤ T₀`. -/
theorem le_mul_zpow_one_sub_of_le {a : ℕ → ℝ} {N : ℕ} {c₀ K t T₀ : ℝ} (ht : 0 < t)
    (htT : t ≤ T₀) (hT : 1 ≤ T₀) (h0 : a 0 ≤ c₀ * t) (hK : ∀ i ≤ N, a i ≤ K) :
    ∀ i ≤ N, a i ≤ max c₀ (max K 0 * T₀ ^ N) * t ^ ((1 : ℤ) - i) := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [Nat.cast_zero, sub_zero, zpow_one]
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  · have h2 := one_le_pow_mul_zpow ht htT hT hi (α := 1) zero_le_one (by exact_mod_cast hi0)
    calc a i ≤ max K 0 := (hK i hi).trans (le_max_left _ _)
      _ ≤ max K 0 * (T₀ ^ N * t ^ ((1 : ℤ) - i)) := le_mul_of_one_le_right (le_max_right _ _) h2
      _ ≤ max c₀ (max K 0 * T₀ ^ N) * t ^ ((1 : ℤ) - i) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [DecidableEq s] [Fintype s] in
/-- An order-`0` bound from a uniform bound: `aᵢ ≤ max K 0 · T₀ᴺ t^(-i)`. -/
theorem le_mul_zpow_zero_sub_of_le {a : ℕ → ℝ} {N : ℕ} {K t T₀ : ℝ} (ht : 0 < t)
    (htT : t ≤ T₀) (hT : 1 ≤ T₀) (hK : ∀ i ≤ N, a i ≤ K) :
    ∀ i ≤ N, a i ≤ max K 0 * T₀ ^ N * t ^ ((0 : ℤ) - i) := by
  intro i hi
  have h2 := one_le_pow_mul_zpow ht htT hT hi (α := 0) le_rfl (by positivity)
  calc a i ≤ max K 0 := (hK i hi).trans (le_max_left _ _)
    _ ≤ max K 0 * (T₀ ^ N * t ^ ((0 : ℤ) - i)) := le_mul_of_one_le_right (le_max_right _ _) h2
    _ = max K 0 * T₀ ^ N * t ^ ((0 : ℤ) - i) := by ring

/-- `L(m, z) = J B_m(z)⁻¹ J*`, the inverse Schur symbol lifted to the chamber labels. -/
noncomputable def complexLightInverse (p : ℂ × (Fin (n + 1) → ℂ)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  lightLift (Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2))

/-- `R(m, z) = H_m(z) 𝒟_m(z) P`, `P = J J*`. -/
noncomputable def complexHeavyLight (p : ℂ × (Fin (n + 1) → ℂ)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  complexHeavySymbol γ w ρ p.1 p.2 * complexChamberSymbol γ w ρ p.1 p.2 *
    (clusterLiftMatrix (n := n) * clusterMeanMatrix)

/-- `R'(m, z) = P 𝒟_m(z) H_m(z)`. -/
noncomputable def complexLightHeavy (p : ℂ × (Fin (n + 1) → ℂ)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  clusterLiftMatrix (n := n) * clusterMeanMatrix * complexChamberSymbol γ w ρ p.1 p.2 *
    complexHeavySymbol γ w ρ p.1 p.2

/-- The **heavy remainder** `𝒟_m(z)⁻¹ - J B_m(z)⁻¹ J*` of the inverse symbol. -/
noncomputable def complexHeavyRemainder (p : ℂ × (Fin (n + 1) → ℂ)) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  Ring.inverse (complexChamberSymbol γ w ρ p.1 p.2) - complexLightInverse γ w ρ p

theorem complexHeavyRemainder_eq {p : ℂ × (Fin (n + 1) → ℂ)}
    (hp : p ∈ complexInvertibleDomain γ w ρ) :
    complexHeavyRemainder γ w ρ p = -(complexLightInverse γ w ρ p * complexLightHeavy γ w ρ p) -
      complexHeavyLight γ w ρ p * complexLightInverse γ w ρ p +
        complexHeavyLight γ w ρ p * complexLightInverse γ w ρ p * complexLightHeavy γ w ρ p +
          complexHeavySymbol γ w ρ p.1 p.2 :=
  ringInverse_sub_lightLift_eq γ w ρ hp

theorem contDiffOn_complexLightInverse {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (complexLightInverse (n := n) γ w ρ) (complexInvertibleDomain γ w ρ) :=
  lightLift.contDiff.comp_contDiffOn
    (((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun _ hp ↦ hp.2)

theorem contDiffOn_complexHeavyLight {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (complexHeavyLight (n := n) γ w ρ) (complexHeavyDomain γ w ρ) :=
  ((contDiffOn_complexHeavySymbol γ w ρ).mul
    (contDiff_complexChamberSymbol γ w ρ).contDiffOn).mul contDiffOn_const

theorem contDiffOn_complexLightHeavy {N : WithTop ℕ∞} :
    ContDiffOn ℂ N (complexLightHeavy (n := n) γ w ρ) (complexHeavyDomain γ w ρ) :=
  (contDiffOn_const.mul (contDiff_complexChamberSymbol γ w ρ).contDiffOn).mul
    (contDiffOn_complexHeavySymbol γ w ρ)

/-- **The factors of the heavy remainder on the strip**: there is `κ_strip ∈ (0, θ₀]` such that,
with `t = (|Re z|² + m²)^{1/2} > 0`, `0 ≤ m ≤ 1`, `|Re z_μ| ≤ 3π/2`, `|Im z_μ| ≤ κ_strip m`:
`L` has order `-1`, `R` and `R'` order `1`, `H` order `0`, up to `N` derivatives, and `t ≤ T₀`. -/
theorem exists_complexHeavyRemainder_factor_bounds (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧ ∀ N : ℕ, ∃ CL CR CH T₀ : ℝ, 0 ≤ CL ∧ 0 ≤ CR ∧ 1 ≤ T₀ ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) →
      (∀ μ, |(z μ).im| ≤ κ * m) → 0 < ∑ μ, (z μ).re ^ 2 + m ^ 2 →
      ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ ∧
        √(∑ μ, (z μ).re ^ 2 + m ^ 2) ≤ T₀ ∧ ∀ i ≤ N,
        ‖iteratedFDeriv ℂ i (complexLightInverse (n := n) γ w ρ) ((m : ℂ), z)‖ ≤
            CL * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((-1 : ℤ) - i) ∧
        ‖iteratedFDeriv ℂ i (complexHeavyLight (n := n) γ w ρ) ((m : ℂ), z)‖ ≤
            CR * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((1 : ℤ) - i) ∧
        ‖iteratedFDeriv ℂ i (complexLightHeavy (n := n) γ w ρ) ((m : ℂ), z)‖ ≤
            CR * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((1 : ℤ) - i) ∧
        ‖iteratedFDeriv ℂ i (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexHeavySymbol γ w ρ p.1 p.2)
            ((m : ℂ), z)‖ ≤ CH * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((0 : ℤ) - i) := by
  obtain ⟨κ, hκ, hκθ, hB⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le γ w ρ hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, hκθ, fun N ↦ ?_⟩
  obtain ⟨C1, hC1⟩ := hB N
  obtain ⟨KH, hKH⟩ := exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ
    hρ hw0 N (contDiffOn_complexHeavySymbol γ w ρ)
  obtain ⟨KR, hKR⟩ := exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ
    hρ hw0 N (contDiffOn_complexHeavyLight γ w ρ)
  obtain ⟨KR', hKR'⟩ := exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ
    hρ hw0 N (contDiffOn_complexLightHeavy γ w ρ)
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  set T₀ := √((n + 1) * (3 * Real.pi / 2) ^ 2 + 1)
  have hT₀ : 1 ≤ T₀ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (3 * Real.pi / 2)])
  set θ := heavyStripWidth w ρ
  set c₀ := (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) *
    (1 + 2 * (Real.exp θ * κ))
  have hc₀ : 0 ≤ c₀ := by positivity
  set K := max KR KR'
  refine ⟨max C1 0, max c₀ (max K 0 * T₀ ^ N), max KH 0 * T₀ ^ N, T₀, le_max_right _ _,
    hc₀.trans (le_max_left _ _), hT₀, fun m hm0 hm1 z hre him ht ↦ ?_⟩
  set t := √(∑ μ, (z μ).re ^ 2 + m ^ 2)
  have htpos : 0 < t := Real.sqrt_pos.2 ht
  have hq0 : 0 ≤ ∑ μ, (z μ).re ^ 2 := Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
  have htT : t ≤ T₀ := by
    refine Real.sqrt_le_sqrt ?_
    have : ∑ μ, (z μ).re ^ 2 ≤ (n + 1) * (3 * Real.pi / 2) ^ 2 := by
      calc ∑ μ, (z μ).re ^ 2 ≤ ∑ _μ : Fin (n + 1), (3 * Real.pi / 2) ^ 2 :=
            sum_le_sum fun μ _ ↦ sq_le_sq' (abs_le.1 (hre μ)).1 (abs_le.1 (hre μ)).2
        _ = (n + 1) * (3 * Real.pi / 2) ^ 2 := by simp
    nlinarith
  have hqt : √(∑ μ, (z μ).re ^ 2) ≤ t := Real.sqrt_le_sqrt (by nlinarith)
  have hmt : m ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have himt : ‖fun μ ↦ (z μ).im‖ ≤ κ * t :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
      rw [Real.norm_eq_abs]
      exact (him μ).trans (mul_le_mul_of_nonneg_left hmt hκ.le)
  have hzθ : ∀ μ, |(z μ).im| ≤ θ := fun μ ↦
    (him μ).trans ((mul_le_of_le_one_right hκ.le hm1).trans hκθ)
  obtain ⟨hBu, hBd⟩ := hC1 m hm0 hm1 z hre him ht
  have hP0S : ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ :=
    ⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 hzθ, hBu⟩
  have hbox : ∀ μ, |(z μ).re| ≤ 2 * Real.pi := fun μ ↦ by linarith [hre μ, Real.pi_pos]
  have hzero : ∀ X : ℝ, X ≤ (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 *
      (|ρ| + 1) * (√(∑ μ, (z μ).re ^ 2) + 2 * (Real.exp θ * ‖fun μ ↦ (z μ).im‖))) →
        X ≤ c₀ * t := fun X hX ↦ by
    refine hX.trans ?_
    have h1 : √(∑ μ, (z μ).re ^ 2) + 2 * (Real.exp θ * ‖fun μ ↦ (z μ).im‖) ≤
        (1 + 2 * (Real.exp θ * κ)) * t := by
      have := mul_le_mul_of_nonneg_left himt (Real.exp_pos θ).le
      nlinarith
    calc (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
          (√(∑ μ, (z μ).re ^ 2) + 2 * (Real.exp θ * ‖fun μ ↦ (z μ).im‖)))
        ≤ (ρ * internalGap w / 4)⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1) *
            ((1 + 2 * (Real.exp θ * κ)) * t)) := by gcongr
      _ = c₀ * t := by ring
  have hR0 := hzero _ (norm_complexHeavySymbol_mul_mul_le γ w ρ hγ hγγ hw hρ hw0 hm0 hzθ)
  have hR'0 := hzero _
    (norm_mul_complexChamberSymbol_mul_complexHeavySymbol_le γ w ρ hγ hγγ hw hρ hw0 hm0 hzθ)
  have bR := le_mul_zpow_one_sub_of_le (K := K) (a := fun i ↦ ‖iteratedFDeriv ℂ i
    (complexHeavyLight (n := n) γ w ρ) ((m : ℂ), z)‖) htpos htT hT₀
    (by simpa [complexHeavyLight] using hR0) fun i hi ↦
      (hKR m hm0 hm1 _ hbox hzθ i hi).trans (le_max_left KR KR')
  have bR' := le_mul_zpow_one_sub_of_le (K := K) (a := fun i ↦ ‖iteratedFDeriv ℂ i
    (complexLightHeavy (n := n) γ w ρ) ((m : ℂ), z)‖) htpos htT hT₀
    (by simpa [complexLightHeavy] using hR'0) fun i hi ↦
      (hKR' m hm0 hm1 _ hbox hzθ i hi).trans (le_max_right KR KR')
  have bH := le_mul_zpow_zero_sub_of_le (K := KH) (a := fun i ↦ ‖iteratedFDeriv ℂ i
    (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ complexHeavySymbol γ w ρ p.1 p.2) ((m : ℂ), z)‖)
    htpos htT hT₀ fun i hi ↦ hKH m hm0 hm1 _ hbox hzθ i hi
  refine ⟨hP0S, htT, fun i hi ↦ ⟨?_, bR i hi, bR' i hi, bH i hi⟩⟩
  refine (norm_iteratedFDeriv_lightLift_inverse_le γ w ρ hP0S (hBd i hi)).trans ?_
  gcongr
  exact le_max_left _ _

/-- **The heavy remainder of the inverse symbol has order `0` on the strip**: there is
`κ_strip > 0` and, for every `N`, `C` with `‖Dᵏ(𝒟⁻¹ - J B⁻¹ J*)(m, z)‖ ≤ C t^{-k}`, `k ≤ N`,
`t = (|Re z|² + m²)^{1/2} > 0`, `0 ≤ m ≤ 1`, `|Re z_μ| ≤ 3π/2`, `|Im z_μ| ≤ κ_strip m`. From
`𝒟⁻¹ - L = -L R' - R L + R L R' + H`
(`complexHeavyRemainder_eq`), orders add under products
(`norm_iteratedFDeriv_mul_le_of_le_zpow`): `-1 + 1 = 0`, and `R L R'` has order `1`. -/
theorem exists_norm_iteratedFDeriv_complexHeavyRemainder_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧ ∀ N : ℕ, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) → (∀ μ, |(z μ).im| ≤ κ * m) →
      0 < ∑ μ, (z μ).re ^ 2 + m ^ 2 →
      ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ ∧ ∀ k ≤ N,
        ‖iteratedFDeriv ℂ k (complexHeavyRemainder (n := n) γ w ρ) ((m : ℂ), z)‖ ≤
          C * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ (-(k : ℤ)) := by
  obtain ⟨κ, hκ, hκθ, hfac⟩ := exists_complexHeavyRemainder_factor_bounds γ w ρ hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, hκθ, fun N ↦ ?_⟩
  obtain ⟨CL, CR, CH, T₀, hCL, hCR, hT₀, hb⟩ := hfac N
  refine ⟨2 ^ N * (CL * CR) + 2 ^ N * (CR * CL) + 2 ^ N * (2 ^ N * (CR * CL) * CR) * T₀ + CH,
    fun m hm0 hm1 z hre him ht ↦ ?_⟩
  obtain ⟨hS0, htT, hbd⟩ := hb m hm0 hm1 z hre him ht
  refine ⟨hS0, fun k hk ↦ ?_⟩
  have hS := isOpen_complexInvertibleDomain γ w ρ
  have hL := contDiffOn_complexLightInverse (n := n) γ w ρ (N := ⊤)
  have hR := (contDiffOn_complexHeavyLight (n := n) γ w ρ (N := ⊤)).mono
    (complexInvertibleDomain_subset γ w ρ)
  have hR' := (contDiffOn_complexLightHeavy (n := n) γ w ρ (N := ⊤)).mono
    (complexInvertibleDomain_subset γ w ρ)
  have hH := (contDiffOn_complexHeavySymbol (n := n) γ w ρ (N := ⊤)).mono
    (complexInvertibleDomain_subset γ w ρ)
  have hle : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ⊤ := fun j ↦ by exact_mod_cast le_top
  have htpos : 0 < √(∑ μ, (z μ).re ^ 2 + m ^ 2) := Real.sqrt_pos.2 ht
  have b1 := norm_iteratedFDeriv_mul_le_of_le_zpow hS hL hR' hS0 (hle k) htpos
    (fun i hi ↦ (hbd i (hi.trans hk)).1) (fun i hi ↦ (hbd i (hi.trans hk)).2.2.1)
  have b12 : ∀ i ≤ N, ‖iteratedFDeriv ℂ i (fun y ↦ complexHeavyLight γ w ρ y *
      complexLightInverse γ w ρ y) ((m : ℂ), z)‖ ≤
        2 ^ N * (CR * CL) * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((0 : ℤ) - i) := by
    intro i hi
    have h := norm_iteratedFDeriv_mul_le_of_le_zpow hS hR hL hS0 (hle i) htpos
      (fun j hj ↦ (hbd j (hj.trans hi)).2.1) (fun j hj ↦ (hbd j (hj.trans hi)).1)
    rw [show (1 : ℤ) + -1 - i = 0 - i by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two hi) (by positivity)) (by positivity))
  have b3 := norm_iteratedFDeriv_mul_le_of_le_zpow hS (hR.mul hL) hR' hS0 (hle k) htpos
    (fun i hi ↦ b12 i (hi.trans hk)) (fun i hi ↦ (hbd i (hi.trans hk)).2.2.1)
  have heq : complexHeavyRemainder (n := n) γ w ρ =ᶠ[nhds ((m : ℂ), z)]
      fun y ↦ -(complexLightInverse γ w ρ y * complexLightHeavy γ w ρ y) -
        complexHeavyLight γ w ρ y * complexLightInverse γ w ρ y +
        complexHeavyLight γ w ρ y * complexLightInverse γ w ρ y * complexLightHeavy γ w ρ y +
          complexHeavySymbol γ w ρ y.1 y.2 :=
    Filter.eventually_of_mem (hS.mem_nhds hS0) fun p hp ↦ complexHeavyRemainder_eq γ w ρ hp
  have hca : ∀ {G : ℂ × (Fin (n + 1) → ℂ) → Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
      ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ}, ContDiffOn ℂ ⊤ G (complexInvertibleDomain γ w ρ) →
      ContDiffAt ℂ k G ((m : ℂ), z) := fun hG ↦
    (hG.contDiffAt (hS.mem_nhds hS0)).of_le (hle k)
  have c1 := hca (hL.mul hR')
  have c2 := hca (hR.mul hL)
  have c3 := hca ((hR.mul hL).mul hR')
  have c4 := hca hH
  rw [(heq.iteratedFDeriv ℂ k).eq_of_nhds]
  have t1 := norm_iteratedFDeriv_add_le ((c1.neg.sub c2).add c3) c4
  have t2 := norm_iteratedFDeriv_add_le (c1.neg.sub c2) c3
  have t3 := norm_iteratedFDeriv_sub_le c1.neg c2
  have t4 := norm_iteratedFDeriv_neg (𝕜 := ℂ) (n := k) (x := ((m : ℂ), z))
    (f := fun y ↦ complexLightInverse γ w ρ y * complexLightHeavy γ w ρ y)
  set t := √(∑ μ, (z μ).re ^ 2 + m ^ 2)
  set τ := t ^ (-(k : ℤ))
  have hτ : 0 ≤ τ := by positivity
  have e1 : t ^ ((-1 : ℤ) + 1 - k) = τ := by congr 1; ring
  have e2 : t ^ ((0 : ℤ) + 1 - k) = t * τ := by
    rw [show ((0 : ℤ) + 1 - k) = 1 + -(k : ℤ) by ring, zpow_add₀ htpos.ne', zpow_one]
  have e3 : t ^ ((0 : ℤ) - k) = τ := by congr 1; ring
  rw [e1] at b1
  rw [e2] at b3
  have b2 := b12 k hk
  have b4 := (hbd k hk).2.2.2
  rw [e3] at b2 b4
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hk
  have a1 : ‖iteratedFDeriv ℂ k (fun y ↦ complexLightInverse γ w ρ y * complexLightHeavy γ w ρ y)
      ((m : ℂ), z)‖ ≤ 2 ^ N * (CL * CR) * τ :=
    b1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k (by positivity)) hτ)
  have a3 : ‖iteratedFDeriv ℂ k (fun y ↦ complexHeavyLight γ w ρ y *
      complexLightInverse γ w ρ y * complexLightHeavy γ w ρ y) ((m : ℂ), z)‖ ≤
        2 ^ N * (2 ^ N * (CR * CL) * CR) * T₀ * τ := by
    refine b3.trans ?_
    have hX : 0 ≤ 2 ^ N * (CR * CL) * CR := by positivity
    calc 2 ^ k * (2 ^ N * (CR * CL) * CR) * (t * τ)
        = 2 ^ k * (2 ^ N * (CR * CL) * CR) * t * τ := by ring
      _ ≤ 2 ^ N * (2 ^ N * (CR * CL) * CR) * T₀ * τ := by gcongr
  linarith

/-- **The full inverse chamber symbol has order `-1` on the strip**: for every derivative order
`N`, `‖Dᵏ 𝒟_m(z)⁻¹‖ ≤ C t⁻¹⁻ᵏ`, `k ≤ N`, where
`t = (|Re z|² + m²)¹ᐟ²`. This is the native resolvent bound obtained by adding the order `-1`
light inverse and the order `0` heavy remainder. -/
theorem exists_norm_iteratedFDeriv_inverse_complexChamberSymbol_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧
      ∀ N : ℕ, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ z : Fin (n + 1) → ℂ,
      (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) →
      (∀ μ, |(z μ).im| ≤ κ * m) → 0 < ∑ μ, (z μ).re ^ 2 + m ^ 2 →
      ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ ∧ ∀ k ≤ N,
        ‖iteratedFDeriv ℂ k (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
          Ring.inverse (complexChamberSymbol γ w ρ p.1 p.2)) ((m : ℂ), z)‖ ≤
            C * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ ((-1 : ℤ) - k) := by
  obtain ⟨κ₁, hκ₁, hκ₁θ, hfac⟩ :=
    exists_complexHeavyRemainder_factor_bounds γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨κ₂, hκ₂, -, hrem⟩ :=
    exists_norm_iteratedFDeriv_complexHeavyRemainder_le γ w ρ hγ hγγ hw hρ hw0
  set κ := min κ₁ κ₂
  refine ⟨κ, lt_min hκ₁ hκ₂, (min_le_left _ _).trans hκ₁θ, fun N ↦ ?_⟩
  obtain ⟨CL, CR, CH, T₀, hCL, hCR, hT₀, hb⟩ := hfac N
  obtain ⟨Cr, hCr⟩ := hrem N
  set C := CL + max Cr 0 * T₀
  refine ⟨C, fun m hm0 hm1 z hre him ht ↦ ?_⟩
  have him₁ : ∀ μ, |(z μ).im| ≤ κ₁ * m := fun μ ↦
    (him μ).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0)
  have him₂ : ∀ μ, |(z μ).im| ≤ κ₂ * m := fun μ ↦
    (him μ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0)
  obtain ⟨hS0, htT, hbd⟩ := hb m hm0 hm1 z hre him₁ ht
  obtain ⟨-, hRb⟩ := hCr m hm0 hm1 z hre him₂ ht
  refine ⟨hS0, fun k hk ↦ ?_⟩
  set t := √(∑ μ, (z μ).re ^ 2 + m ^ 2)
  have htpos : 0 < t := Real.sqrt_pos.2 ht
  have hS := isOpen_complexInvertibleDomain γ w ρ
  have hle : (k : WithTop ℕ∞) ≤ ⊤ := by exact_mod_cast le_top
  have hLc := (contDiffOn_complexLightInverse (n := n) γ w ρ (N := ⊤)).contDiffAt
    (hS.mem_nhds hS0)
  have hInvC : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2))
      (complexInvertibleDomain γ w ρ) :=
    ((contDiff_complexChamberSymbol γ w ρ).contDiffOn).ringInverse
      fun _ hp ↦ isUnit_complexChamberSymbol_of_mem γ w ρ hp
  have hRc := (hInvC.sub (contDiffOn_complexLightInverse (n := n) γ w ρ (N := ⊤))).contDiffAt
    (hS.mem_nhds hS0)
  have hInvEq : (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexChamberSymbol (s := s) γ w ρ p.1 p.2)) =
      fun p ↦ complexLightInverse γ w ρ p + complexHeavyRemainder γ w ρ p := by
    funext p
    rw [complexHeavyRemainder]
    abel
  rw [hInvEq]
  refine (norm_iteratedFDeriv_add_le (hLc.of_le hle) (hRc.of_le hle)).trans ?_
  have h1 := (hbd k hk).1
  have h2 := hRb k hk
  have e : t ^ (-(k : ℤ)) = t * t ^ ((-1 : ℤ) - k) := by
    rw [show (-(k : ℤ)) = 1 + ((-1 : ℤ) - k) by ring, zpow_add₀ htpos.ne', zpow_one]
  have h3 : Cr * t ^ (-(k : ℤ)) ≤
      max Cr 0 * T₀ * t ^ ((-1 : ℤ) - k) := by
    rw [e]
    have hz : 0 ≤ t ^ ((-1 : ℤ) - k) := by positivity
    calc Cr * (t * t ^ ((-1 : ℤ) - k))
        ≤ max Cr 0 * (t * t ^ ((-1 : ℤ) - k)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max Cr 0 * (T₀ * t ^ ((-1 : ℤ) - k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT hz)
            (le_max_right _ _)
      _ = max Cr 0 * T₀ * t ^ ((-1 : ℤ) - k) := by ring
  calc
    _ ≤ CL * t ^ ((-1 : ℤ) - k) + Cr * t ^ (-(k : ℤ)) := add_le_add h1 h2
    _ ≤ CL * t ^ ((-1 : ℤ) - k) + max Cr 0 * T₀ * t ^ ((-1 : ℤ) - k) :=
      add_le_add le_rfl h3
    _ = C * t ^ ((-1 : ℤ) - k) := by simp only [C]; ring

omit [DecidableEq s] [Fintype s] in
/-- `|e^{iσw} - 1| ≤ |Re w| + (e^{|Im w|} - 1)` for `σ = ±1`. -/
theorem norm_cexp_units_mul_I_sub_one_le (σ : ℤˣ) (w : ℂ) :
    ‖Complex.exp ((σ : ℂ) * w * Complex.I) - 1‖ ≤ |w.re| + (Real.exp |w.im| - 1) := by
  have hσ : |((σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]
  have hsplit : Complex.exp ((σ : ℂ) * w * Complex.I) =
      Complex.exp (Complex.I * ((σ * w.re : ℝ) : ℂ)) * ((Real.exp (-(σ * w.im)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have habs : ∀ u : ℝ, |Real.exp u - 1| ≤ Real.exp |u| - 1 := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith [Real.add_one_le_exp u])]
    · rw [abs_of_nonpos hu, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hu])]
      have hab : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp u - 1), Real.exp_pos u, Real.exp_pos (-u)]
  have hnorm1 : ‖Complex.exp (Complex.I * ((σ * w.re : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hsplit, show ∀ a b : ℂ, a * b - 1 = a * (b - 1) + (a - 1) from fun a b ↦ by ring]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖((Real.exp (-(σ * w.im)) : ℝ) : ℂ) - 1‖ = |Real.exp (-(σ * w.im)) - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, hnorm1, one_mul, h3]
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (σ : ℝ) * w.re)
  rw [Real.norm_eq_abs, abs_mul, hσ, one_mul] at h1
  have h2 := habs (-(σ * w.im))
  rw [abs_neg, abs_mul, hσ, one_mul] at h2
  linarith

omit [DecidableEq s] [Fintype s] in
theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have hpos := Real.exp_pos x
  have : 1 - x ≤ (Real.exp x)⁻¹ := by linarith
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  nlinarith

/-- **The bond difference of the light inverse has order `0` on the strip**: for `σ = ±1`,
`‖Dᵏ((e^{iσ z_μ} - 1) B⁻¹)(m, z)‖ ≤ C t^{-k}`, `k ≤ N`, `t = (|Re z|² + m²)^{1/2} > 0`,
`|Re z_μ| ≤ 3π/2`, `|Im z_μ| ≤ κ_strip m`: the factor `e^{iσ z_μ} - 1` has order `1`. -/
theorem exists_norm_iteratedFDeriv_bond_inverse_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, κ ≤ heavyStripWidth w ρ ∧ ∀ N : ℕ, ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).re| ≤ 3 * Real.pi / 2) → (∀ μ, |(z μ).im| ≤ κ * m) →
      0 < ∑ μ, (z μ).re ^ 2 + m ^ 2 → ∀ (σ : ℤˣ) (μ : Fin (n + 1)), ∀ k ≤ N,
        ‖iteratedFDeriv ℂ k (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
          (Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1) •
            Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) ((m : ℂ), z)‖ ≤
          C * √(∑ μ, (z μ).re ^ 2 + m ^ 2) ^ (-(k : ℤ)) := by
  obtain ⟨κ, hκ, hκθ, hB⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le γ w ρ hγ hγγ hw hρ hw0
  refine ⟨κ, hκ, hκθ, fun N ↦ ?_⟩
  obtain ⟨C1, hC1⟩ := hB N
  set e : ℤˣ → Fin (n + 1) → ℂ × (Fin (n + 1) → ℂ) → Matrix (Unit × s) (Unit × s) ℂ :=
    fun σ μ p ↦ (Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1) •
      (1 : Matrix (Unit × s) (Unit × s) ℂ)
  have he : ∀ σ μ, ContDiff ℂ ⊤ (e σ μ) := fun σ μ ↦ by
    simp only [e]
    fun_prop
  have hK : ∀ σ μ, ∃ K, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ z : Fin (n + 1) → ℂ,
      (∀ μ, |(z μ).re| ≤ 2 * Real.pi) → (∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ) → ∀ i ≤ N,
        ‖iteratedFDeriv ℂ i (e σ μ) ((m : ℂ), z)‖ ≤ K := fun σ μ ↦
    exists_bound_iteratedFDeriv_of_contDiffOn_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 N
      ((he σ μ).contDiffOn.of_le le_top)
  choose K hK using hK
  set Kmax := ∑ σ : ℤˣ, ∑ μ : Fin (n + 1), |K σ μ|
  have hKmax : ∀ σ μ, K σ μ ≤ Kmax := fun σ μ ↦ (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun μ ↦ |K σ μ|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ μ)).trans
      (Finset.single_le_sum (f := fun σ ↦ ∑ μ, |K σ μ|) (fun _ _ ↦ by positivity)
        (Finset.mem_univ σ)))
  set T₀ := √((n + 1) * (3 * Real.pi / 2) ^ 2 + 1)
  have hT₀ : 1 ≤ T₀ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (3 * Real.pi / 2)])
  set c₁ := 1 + Real.exp (heavyStripWidth w ρ) * κ
  have hc₁ : 0 ≤ c₁ := by positivity
  set Ce := max c₁ (max Kmax 0 * T₀ ^ N)
  refine ⟨2 ^ N * (Ce * max C1 0), fun m hm0 hm1 z hre him ht σ μ k hk ↦ ?_⟩
  set t := √(∑ μ, (z μ).re ^ 2 + m ^ 2)
  have htpos : 0 < t := Real.sqrt_pos.2 ht
  have hq0 : 0 ≤ ∑ μ, (z μ).re ^ 2 := Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
  have htT : t ≤ T₀ := by
    refine Real.sqrt_le_sqrt ?_
    have : ∑ μ, (z μ).re ^ 2 ≤ (n + 1) * (3 * Real.pi / 2) ^ 2 := by
      calc ∑ μ, (z μ).re ^ 2 ≤ ∑ _μ : Fin (n + 1), (3 * Real.pi / 2) ^ 2 :=
            sum_le_sum fun μ _ ↦ sq_le_sq' (abs_le.1 (hre μ)).1 (abs_le.1 (hre μ)).2
        _ = (n + 1) * (3 * Real.pi / 2) ^ 2 := by simp
    nlinarith
  have hmt : m ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hzθ : ∀ μ, |(z μ).im| ≤ heavyStripWidth w ρ := fun μ ↦
    (him μ).trans ((mul_le_of_le_one_right hκ.le hm1).trans hκθ)
  obtain ⟨hBu, hBd⟩ := hC1 m hm0 hm1 z hre him ht
  have hS0 : ((m : ℂ), z) ∈ complexInvertibleDomain γ w ρ :=
    ⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 hzθ, hBu⟩
  have hbox : ∀ μ, |(z μ).re| ≤ 2 * Real.pi := fun μ ↦ by linarith [hre μ, Real.pi_pos]
  have he0 : ‖e σ μ ((m : ℂ), z)‖ ≤ c₁ * t := by
    simp only [e]
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le).trans ?_
    refine (norm_cexp_units_mul_I_sub_one_le σ (z μ)).trans ?_
    have hre' : |(z μ).re| ≤ t := by
      calc |(z μ).re| = √((z μ).re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ t := Real.sqrt_le_sqrt (by
            have := Finset.single_le_sum (f := fun μ ↦ (z μ).re ^ 2) (fun μ _ ↦ sq_nonneg _)
              (Finset.mem_univ μ)
            nlinarith)
    have him' : Real.exp |(z μ).im| - 1 ≤ Real.exp (heavyStripWidth w ρ) * κ * t := by
      refine (exp_sub_one_le_mul_exp _).trans ?_
      calc |(z μ).im| * Real.exp |(z μ).im| ≤ (κ * t) * Real.exp (heavyStripWidth w ρ) :=
            mul_le_mul ((him μ).trans (mul_le_mul_of_nonneg_left hmt hκ.le))
              (Real.exp_le_exp.2 (hzθ μ)) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (heavyStripWidth w ρ) * κ * t := by ring
    calc |(z μ).re| + (Real.exp |(z μ).im| - 1) ≤ t + Real.exp (heavyStripWidth w ρ) * κ * t :=
          add_le_add hre' him'
      _ = c₁ * t := by ring
  have bE := le_mul_zpow_one_sub_of_le (K := Kmax) (c₀ := c₁) (a := fun i ↦ ‖iteratedFDeriv ℂ i
    (e σ μ) ((m : ℂ), z)‖) htpos htT hT₀
    (by simp only [norm_iteratedFDeriv_zero]; exact he0)
    fun i hi ↦ (hK σ μ m hm0 hm1 _ hbox hzθ i hi).trans (hKmax σ μ)
  have hS := isOpen_complexInvertibleDomain γ w ρ
  have hinv : ContDiffOn ℂ ⊤ (fun p : ℂ × (Fin (n + 1) → ℂ) ↦
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) (complexInvertibleDomain γ w ρ) :=
    ((contDiffOn_complexSchurSymbol γ w ρ).mono Set.inter_subset_left).ringInverse
      fun p hp ↦ hp.2
  have h := norm_iteratedFDeriv_mul_le_of_le_zpow hS (he σ μ).contDiffOn hinv hS0
    (n := k) (Cg := max C1 0) (by exact_mod_cast le_top) htpos
    (fun i hi ↦ bE i (hi.trans hk)) (fun i hi ↦ (hBd i (hi.trans hk)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C1 0) (by positivity)))
  have heq : (fun p : ℂ × (Fin (n + 1) → ℂ) ↦ (Complex.exp ((σ : ℂ) * p.2 μ * Complex.I) - 1) •
      Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2)) =
        fun p ↦ e σ μ p * Ring.inverse (complexSchurSymbol γ w ρ p.1 p.2) := by
    funext p
    simp only [e, smul_mul_assoc, Matrix.one_mul]
  rw [heq]
  refine h.trans ?_
  rw [show (1 : ℤ) + -1 - k = -(k : ℤ) by ring]
  have hc : 0 ≤ max c₁ (max Kmax 0 * T₀ ^ N) * max C1 0 := by positivity
  gcongr
  exact one_le_two

/-! ### From complex symbol bounds to Fourier decay -/

omit [DecidableEq s] [Fintype s] in
/-- `t^β ≤ a^β` for `0 < a ≤ t` and `β ≤ 0`. -/
theorem zpow_le_zpow_of_nonpos {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) {β : ℤ} (hβ : β ≤ 0) :
    t ^ β ≤ a ^ β := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, β = -(j : ℤ) := ⟨(-β).toNat, by omega⟩
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hat j)

omit [DecidableEq s] [Fintype s] in
/-- `2π ‖y‖ ≤ (|2πy|² + m²)^{1/2}` in the sup norm. -/
theorem two_pi_mul_norm_le_sqrt (y : Fin (n + 1) → ℝ) (m : ℝ) :
    2 * Real.pi * ‖y‖ ≤ √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) := by
  have hπ := Real.pi_pos
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ ?_
  rw [le_div_iff₀' (by positivity), Real.norm_eq_abs]
  calc 2 * Real.pi * |y μ| = √((2 * Real.pi * y μ) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) := Real.sqrt_le_sqrt (by
        have := Finset.single_le_sum (f := fun μ ↦ (2 * Real.pi * y μ) ^ 2)
          (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
        nlinarith [sq_nonneg m])

/-- The real momentum line `y ↦ (0, 2πy)` in `ℂ × ℂ^(n+1)`. -/
noncomputable def realMomentumCLM : (Fin (n + 1) → ℝ) →L[ℝ] ℂ × (Fin (n + 1) → ℂ) :=
  (ContinuousLinearMap.inr ℝ ℂ (Fin (n + 1) → ℂ)).comp
    ((2 * Real.pi) • ContinuousLinearMap.pi fun μ ↦
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj μ))

theorem realMomentumCLM_apply (y : Fin (n + 1) → ℝ) :
    realMomentumCLM y = (0, fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) := by
  refine Prod.ext rfl ?_
  funext μ
  simp [realMomentumCLM, Complex.real_smul]

theorem norm_realMomentumCLM_le : ‖realMomentumCLM (n := n)‖ ≤ 2 * Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [realMomentumCLM_apply, Prod.norm_mk, norm_zero]
  refine max_le (by positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  gcongr
  exact norm_le_pi_norm y μ

omit [DecidableEq s] [Fintype s] in
/-- **Real derivatives along the momentum line**: for `F` holomorphic on an open `S`,
`‖Dᵏ_y F(m, 2πy)‖ ≤ ‖Dᵏ F(m, 2πy)‖ (2π)ᵏ`. -/
theorem norm_iteratedFDeriv_real_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × (Fin (n + 1) → ℂ) → G} {S : Set (ℂ × (Fin (n + 1) → ℂ))} (hS : IsOpen S)
    (hF : ContDiffOn ℂ ⊤ F S) (m : ℝ) {y : Fin (n + 1) → ℝ}
    (hy : ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) ∈ S) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : Fin (n + 1) → ℝ ↦
        F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))) y‖ ≤
      ‖iteratedFDeriv ℂ k F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))‖ *
        (2 * Real.pi) ^ k := by
  have hfun : (fun y : Fin (n + 1) → ℝ ↦ F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))) =
      fun y ↦ F (((m : ℂ), 0) + realMomentumCLM y) := by
    funext y
    rw [realMomentumCLM_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hpt : ((m : ℂ), (0 : Fin (n + 1) → ℂ)) + realMomentumCLM y =
      ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) := by
    rw [realMomentumCLM_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [hfun]
  have hFR : ContDiffOn ℝ ⊤ F S := hF.restrict_scalars ℝ
  refine (norm_iteratedFDeriv_comp_add_continuousLinearMap_le hS hFR _ realMomentumCLM
    (hpt ▸ hy) (by exact_mod_cast le_top)).trans ?_
  rw [hpt]
  have hca : ContDiffAt ℂ k F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) :=
    (hF.contDiffAt (hS.mem_nhds hy)).of_le (by exact_mod_cast le_top)
  rw [← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) hca, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars]
  gcongr
  exact norm_realMomentumCLM_le

omit [DecidableEq s] [Fintype s] in
/-- **Fourier decay from bounds of a holomorphic symbol at real momenta**, with a constant
independent of the symbol: for `α ≤ 0`, `-α < n + 1 < -α + k` there is `C₀` such that, whenever
`F` is holomorphic on an open `S` containing the points `(m, 2πy)`, `0 < ‖y‖ < 3/4`, with
`‖F‖ ≤ C t^α` and `‖Dᵏ F‖ ≤ C t^{α-k}` there, `t = (|2πy|² + m²)^{1/2}`, every torus function `g`
lifting to `y ↦ F(m, 2πy)` is integrable and
`‖ĝ(c)‖ ≤ C₀ max(C, 0) (2π)^α (1 + ‖c‖)^{-(n + 1 + α)}`
(`UnitAddTorus.exists_norm_mFourierCoeff_le_of_singular`). -/
theorem exists_norm_mFourierCoeff_le_of_order {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (k : ℕ) {α : ℤ} (hα : α ≤ 0)
    (hq : ((-α : ℤ) : ℝ) < n + 1) (hqk : (n + 1 : ℝ) < ((-α : ℤ) : ℝ) + k) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {F : ℂ × (Fin (n + 1) → ℂ) → G} {S : Set (ℂ × (Fin (n + 1) → ℂ))},
      IsOpen S → ContDiffOn ℂ ⊤ F S → ∀ m C : ℝ,
      (∀ y : Fin (n + 1) → ℝ, y ≠ 0 → ‖y‖ < 3 / 4 →
        ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) ∈ S ∧
        ‖F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))‖ ≤
          C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ α ∧
        ‖iteratedFDeriv ℂ k F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))‖ ≤
          C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ (α - k)) →
      ∀ g : UnitAddTorus (Fin (n + 1)) → G,
      (∀ y : Fin (n + 1) → ℝ,
        g (fun μ ↦ (y μ : UnitAddCircle)) = F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))) →
      Integrable g ∧ ∀ c, ‖UnitAddTorus.mFourierCoeff g c‖ ≤
        C₀ * (max C 0 * (2 * Real.pi) ^ α) * (1 + ‖c‖) ^ (-((n + 1 : ℝ) + α)) := by
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  obtain ⟨C0, hC0, hdec⟩ := UnitAddTorus.exists_norm_mFourierCoeff_le_of_singular (E := G)
    (Fin (n + 1)) k (q := ((-α : ℤ) : ℝ)) (by rwa [hcard]) (by rwa [hcard])
    (r := 3 / 4) (by norm_num) (by norm_num)
  have hπ := Real.pi_pos
  refine ⟨C0, hC0, fun {F} {S} hS hF m C hb g hg ↦ ?_⟩
  set A := max C 0 * (2 * Real.pi) ^ α
  set T := fun y : Fin (n + 1) → ℝ ↦ F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))
  set U : Set (Fin (n + 1) → ℝ) := {y | y ≠ 0 ∧ ‖y‖ < 3 / 4}
  have hmaps : Set.MapsTo (fun y : Fin (n + 1) → ℝ ↦
      ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))) U S := fun y hy ↦
    (hb y hy.1 hy.2).1
  have hTc : ContDiffOn ℝ k T U := by
    have h1 : ContDiff ℝ ⊤ fun y : Fin (n + 1) → ℝ ↦
        ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) := by
      refine contDiff_const.prodMk (contDiff_pi.2 fun μ ↦ ?_)
      exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) μ))
    exact ((hF.restrict_scalars ℝ).comp h1.contDiffOn hmaps).of_le (by exact_mod_cast le_top)
  have hcast : ∀ (x : ℝ) (j : ℤ), 0 < x → x ^ ((j : ℤ) : ℝ) = x ^ j := fun x j _ ↦
    Real.rpow_intCast x j
  have hT0 : ∀ y : Fin (n + 1) → ℝ, y ≠ 0 → ‖y‖ < 3 / 4 →
      ‖T y‖ ≤ A * ‖y‖ ^ (-((-α : ℤ) : ℝ)) := by
    intro y hy0 hy
    have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨-, h0, -⟩ := hb y hy0 hy
    have ht := two_pi_mul_norm_le_sqrt y m
    rw [show (-((-α : ℤ) : ℝ)) = ((α : ℤ) : ℝ) by push_cast; ring, hcast _ _ hy0']
    calc ‖T y‖ ≤ C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ α := h0
      _ ≤ max C 0 * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ α := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (2 * Real.pi * ‖y‖) ^ α := by
          gcongr
          exact zpow_le_zpow_of_nonpos (by positivity) ht hα
      _ = A * ‖y‖ ^ α := by rw [mul_zpow]; ring
  have hTk : ∀ y : Fin (n + 1) → ℝ, y ≠ 0 → ‖y‖ < 3 / 4 →
      ‖iteratedFDeriv ℝ k T y‖ ≤ A * ‖y‖ ^ (-(((-α : ℤ) : ℝ) + k)) := by
    intro y hy0 hy
    have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨hS0, -, hk⟩ := hb y hy0 hy
    have ht := two_pi_mul_norm_le_sqrt y m
    rw [show (-(((-α : ℤ) : ℝ) + k)) = ((α - k : ℤ) : ℝ) by push_cast; ring, hcast _ _ hy0']
    calc ‖iteratedFDeriv ℝ k T y‖
        ≤ ‖iteratedFDeriv ℂ k F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))‖ *
            (2 * Real.pi) ^ k := norm_iteratedFDeriv_real_le hS hF m hS0 k
      _ ≤ max C 0 * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ (α - k) * (2 * Real.pi) ^ k := by
          gcongr
          exact hk.trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C 0 * (2 * Real.pi * ‖y‖) ^ (α - k) * (2 * Real.pi) ^ k := by
          gcongr
          exact zpow_le_zpow_of_nonpos (by positivity) ht (by omega)
      _ = A * ‖y‖ ^ (α - k) := by
          have e : (2 * Real.pi * ‖y‖) ^ (α - k) * (2 * Real.pi) ^ k =
              (2 * Real.pi) ^ α * ‖y‖ ^ (α - k) := by
            rw [mul_zpow, mul_right_comm, ← zpow_natCast (2 * Real.pi) k,
              ← zpow_add₀ (by positivity), sub_add_cancel]
          rw [mul_assoc, e]
          ring
  refine ⟨UnitAddTorus.integrable_of_norm_le_rpow (Fin (n + 1)) (by rwa [hcard])
    (by norm_num : (1 : ℝ) / 2 < 3 / 4) hg hTc.continuousOn hT0, fun c ↦ ?_⟩
  refine (hdec g T A hg hTc hT0 hTk c).trans (le_of_eq ?_)
  rw [hcard]
  congr 2
  push_cast
  ring

omit [DecidableEq s] [Fintype s] in
theorem comp_insertNth {α β : Type*} (f : α → β) (μ : Fin (n + 1)) (x : α) (y : Fin n → α) :
    (fun i ↦ f (Fin.insertNth (α := fun _ ↦ α) μ x y i)) =
      Fin.insertNth (α := fun _ ↦ β) μ (f x) (f ∘ y) := by
  funext i
  refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) i <;> simp

omit [DecidableEq s] [Fintype s] in
/-- **Fourier decay with the strip factor**: under the hypotheses of
`exists_norm_mFourierCoeff_le_of_order` at all shifted points `(m, 2πy + is)`, `|s_μ| ≤ κ m`,
for a symbol `F` that is `2πℤ^(n+1)`-periodic and holomorphic on the strip
`|Im z_μ| ≤ κ m` (`m > 0`), the Fourier coefficients carry the factor `e^{-κ m ‖c‖}`: shift the
contour of the largest coordinate of `c` by `-κ m sgn c_μ`
(`UnitAddTorus.mFourierCoeff_eq_exp_mul_of_strip`). -/
theorem exists_norm_mFourierCoeff_le_exp_of_order {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (k : ℕ) {α : ℤ} (hα : α ≤ 0)
    (hq : ((-α : ℤ) : ℝ) < n + 1) (hqk : (n + 1 : ℝ) < ((-α : ℤ) : ℝ) + k) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {F : ℂ × (Fin (n + 1) → ℂ) → G} {S : Set (ℂ × (Fin (n + 1) → ℂ))},
      IsOpen S → ContDiffOn ℂ ⊤ F S →
      (∀ (m : ℂ) (z : Fin (n + 1) → ℂ) (j : Fin (n + 1) → ℤ),
        F (m, z + fun μ ↦ 2 * Real.pi * (j μ : ℂ)) = F (m, z)) →
      ∀ κ m C : ℝ, 0 ≤ κ → 0 ≤ m →
      (0 < m → ∀ z : Fin (n + 1) → ℂ, (∀ μ, |(z μ).im| ≤ κ * m) → ((m : ℂ), z) ∈ S) →
      (∀ sh : Fin (n + 1) → ℝ, (∀ μ, |sh μ| ≤ κ * m) → ∀ y : Fin (n + 1) → ℝ, y ≠ 0 →
        ‖y‖ < 3 / 4 →
        ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) + (sh μ : ℂ) * Complex.I) ∈ S ∧
        ‖F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) + (sh μ : ℂ) * Complex.I)‖ ≤
          C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ α ∧
        ‖iteratedFDeriv ℂ k F
          ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ) + (sh μ : ℂ) * Complex.I)‖ ≤
          C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ (α - k)) →
      ∀ g : UnitAddTorus (Fin (n + 1)) → G,
      (∀ y : Fin (n + 1) → ℝ,
        g (fun μ ↦ (y μ : UnitAddCircle)) = F ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))) →
      Integrable g ∧ ∀ c, ‖UnitAddTorus.mFourierCoeff g c‖ ≤
        C₀ * (max C 0 * (2 * Real.pi) ^ α) * Real.exp (-(κ * m * ‖c‖)) *
          (1 + ‖c‖) ^ (-((n + 1 : ℝ) + α)) := by
  obtain ⟨C₀, hC₀, hT⟩ := exists_norm_mFourierCoeff_le_of_order (G := G) (n := n) k hα hq hqk
  have hπ := Real.pi_pos
  refine ⟨C₀, hC₀, fun {F} {S} hS hF hper κ m C hκ hm hmem hb g hg ↦ ?_⟩
  have hb0 := hb 0 (fun μ ↦ by rw [Pi.zero_apply, abs_zero]; positivity)
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero] at hb0
  obtain ⟨hint, hdec⟩ := hT hS hF m C hb0 g hg
  refine ⟨hint, fun c ↦ ?_⟩
  have hX : 0 ≤ C₀ * (max C 0 * (2 * Real.pi) ^ α) * (1 + ‖c‖) ^ (-((n + 1 : ℝ) + α)) := by
    positivity
  rcases hm.eq_or_lt with rfl | hmpos
  · simpa using hdec c
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hdec 0
  -- the coordinate of largest modulus
  obtain ⟨μ, hμ⟩ : ∃ μ, ‖c‖ = |(c μ : ℝ)| := by
    obtain ⟨μ, -, hμ⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖c i‖) Finset.univ_nonempty
    refine ⟨μ, ?_⟩
    rw [← Int.norm_eq_abs]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      hμ i (Finset.mem_univ i)) (norm_le_pi_norm c μ)
  set σ : ℝ := if 0 < c μ then 1 else -1
  have hσc : (c μ : ℝ) * σ = |(c μ : ℝ)| := by
    simp only [σ]
    split_ifs with h
    · rw [mul_one, abs_of_pos (by exact_mod_cast h)]
    · rw [mul_neg_one, abs_of_nonpos (by exact_mod_cast not_lt.1 h)]
  have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
  set t₀ : ℝ := -(κ * m * σ) / (2 * Real.pi)
  set sh : Fin (n + 1) → ℝ := Pi.single μ (2 * Real.pi * t₀)
  have hsh : ∀ ν, |sh ν| ≤ κ * m := fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simp only [sh, Pi.single_eq_same, t₀]
      rw [mul_div_cancel₀ _ (by positivity), abs_neg, abs_mul, hσ, mul_one,
        abs_of_nonneg (by positivity)]
    · simp only [sh, Pi.single_eq_of_ne hν, abs_zero]; positivity
  -- the shifted symbol and its torus function
  set a : ℂ × (Fin (n + 1) → ℂ) := ((0 : ℂ), fun ν ↦ (sh ν : ℂ) * Complex.I)
  set F' : ℂ × (Fin (n + 1) → ℂ) → G := fun p ↦ F (p + a)
  set S' : Set (ℂ × (Fin (n + 1) → ℂ)) := (fun p ↦ p + a) ⁻¹' S
  have hS' : IsOpen S' := hS.preimage (continuous_id.add continuous_const)
  have hF' : ContDiffOn ℂ ⊤ F' S' :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hp ↦ hp
  have hpa : ∀ y : Fin (n + 1) → ℝ, ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ)) + a =
      ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + (sh ν : ℂ) * Complex.I) := fun y ↦ by
    simp only [a, Prod.mk_add_mk, add_zero]
    rfl
  set Fy : (Fin (n + 1) → ℝ) → G := fun y ↦
    F ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + (sh ν : ℂ) * Complex.I)
  have hFy_per : ∀ (y : Fin (n + 1) → ℝ) (j : Fin (n + 1) → ℤ),
      Fy (y + fun i ↦ (j i : ℝ)) = Fy y := fun y j ↦ by
    have e : (fun ν ↦ ((2 * Real.pi * (y + fun i ↦ (j i : ℝ)) ν : ℝ) : ℂ) +
        (sh ν : ℂ) * Complex.I) = (fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) +
          (sh ν : ℂ) * Complex.I) + fun ν ↦ 2 * Real.pi * (j ν : ℂ) := by
      funext ν
      simp only [Pi.add_apply]
      push_cast
      ring
    simp only [Fy]
    rw [e, hper]
  set g' := UnitAddTorus.descend Fy with hg'def
  have hg' : ∀ y : Fin (n + 1) → ℝ, g' (fun ν ↦ (y ν : UnitAddCircle)) =
      F' ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ)) := fun y ↦ by
    rw [hg'def, UnitAddTorus.descend_coe hFy_per]
    simp only [F', hpa, Fy]
  have hb' : ∀ y : Fin (n + 1) → ℝ, y ≠ 0 → ‖y‖ < 3 / 4 →
      ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) ∈ S' ∧
      ‖F' ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))‖ ≤
        C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ α ∧
      ‖iteratedFDeriv ℂ k F' ((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ))‖ ≤
        C * √(∑ μ, (2 * Real.pi * y μ) ^ 2 + m ^ 2) ^ (α - k) := by
    intro y hy0 hy
    obtain ⟨h1, h2, h3⟩ := hb sh hsh y hy0 hy
    refine ⟨?_, ?_, ?_⟩
    · change _ + a ∈ S
      rwa [hpa]
    · change ‖F (_ + a)‖ ≤ _
      rwa [hpa]
    · rw [show F' = fun p ↦ F (p + a) from rfl, iteratedFDeriv_comp_add_right']
      change ‖iteratedFDeriv ℂ k F (((m : ℂ), fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) + a)‖ ≤ _
      rw [hpa]
      exact h3
  have hdec' := (hT hS' hF' m C hb' g' hg').2 c
  -- continuity of `g` and `g'`
  have hmemR : ∀ (y : Fin (n + 1) → ℝ) (sh' : Fin (n + 1) → ℝ), (∀ ν, |sh' ν| ≤ κ * m) →
      ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + (sh' ν : ℂ) * Complex.I) ∈ S :=
    fun y sh' h ↦ hmem hmpos _ fun ν ↦ by simpa using h ν
  have hcontR : ∀ sh' : Fin (n + 1) → ℝ, (∀ ν, |sh' ν| ≤ κ * m) →
      Continuous fun y : Fin (n + 1) → ℝ ↦
        F ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + (sh' ν : ℂ) * Complex.I) := by
    intro sh' h
    have hc : Continuous fun y : Fin (n + 1) → ℝ ↦
        ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + (sh' ν : ℂ) * Complex.I) := by fun_prop
    exact hF.continuousOn.comp_continuous hc fun y ↦ hmemR y sh' h
  have hgc : Continuous g := by
    have hq' : IsOpenQuotientMap (Pi.map fun (_ : Fin (n + 1)) (t : ℝ) ↦ (t : UnitAddCircle)) :=
      IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
    rw [hq'.isQuotientMap.continuous_iff]
    have : g ∘ Pi.map (fun (_ : Fin (n + 1)) (t : ℝ) ↦ (t : UnitAddCircle)) =
        fun y ↦ F ((m : ℂ), fun ν ↦ ((2 * Real.pi * y ν : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) :=
      funext fun y ↦ by
        simp only [Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero]
        exact hg y
    rw [this]
    exact hcontR 0 fun ν ↦ by rw [Pi.zero_apply, abs_zero]; positivity
  have hg'c : Continuous g' := UnitAddTorus.continuous_descend hFy_per (hcontR sh hsh)
  -- the one-variable slices
  set ins : (Fin n → ℝ) → ℂ → Fin (n + 1) → ℂ := fun y w ↦
    Fin.insertNth (α := fun _ ↦ ℂ) μ w (fun j ↦ (y j : ℂ))
  set Fs : (Fin n → ℝ) → ℂ → G := fun y w ↦
    F ((m : ℂ), fun ν ↦ 2 * Real.pi * ins y w ν)
  have hcoe : ∀ (y : Fin n → ℝ) (x : ℝ),
      (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) =
        fun ν ↦ ((Fin.insertNth (α := fun _ ↦ ℝ) μ x y ν : ℝ) : UnitAddCircle) := fun y x ↦ by
    rw [comp_insertNth (fun t : ℝ ↦ (t : UnitAddCircle))]
    rfl
  have hFsS : ∀ (y : Fin n → ℝ) (w : ℂ), |w.im| ≤ |t₀| →
      ((m : ℂ), fun ν ↦ 2 * Real.pi * ins y w ν) ∈ S :=
    fun y w hw ↦ hmem hmpos _ fun ν ↦ by
      refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) ν
      · simp only [ins, Fin.insertNth_apply_same]
        rw [show (2 * Real.pi * w : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * w by push_cast; ring,
          Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc 2 * Real.pi * |w.im| ≤ 2 * Real.pi * |t₀| := by gcongr
          _ = κ * m := by
              simp only [t₀]
              rw [abs_div, abs_neg, abs_mul, hσ, mul_one, abs_of_nonneg (by positivity),
                abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              field_simp
      · simp only [ins, Fin.insertNth_apply_succAbove]
        simp only [Complex.mul_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re]
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
          Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, abs_zero]
        positivity
  have hcd : ∀ y : Fin n → ℝ, Differentiable ℂ fun w : ℂ ↦
      ((m : ℂ), fun ν ↦ 2 * Real.pi * ins y w ν) := fun y ↦ by
    refine (differentiable_const _).prodMk (differentiable_pi.2 fun ν ↦ ?_)
    refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) ν
    · simp only [ins, Fin.insertNth_apply_same]
      fun_prop
    · simp only [ins, Fin.insertNth_apply_succAbove]
      fun_prop
  have hd : ∀ y, DifferentiableOn ℂ (Fs y) ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), t₀]]) := by
    intro y w hw
    have hw' : |w.im| ≤ |t₀| := by
      have := hw.2
      simp only [Set.mem_preimage] at this
      rcases le_total 0 t₀ with h0 | h0
      · rw [Set.uIcc_of_le h0] at this
        rw [abs_of_nonneg this.1, abs_of_nonneg h0]
        exact this.2
      · rw [Set.uIcc_of_ge h0] at this
        rw [abs_of_nonpos this.2, abs_of_nonpos h0]
        linarith [this.1]
    exact (((hF.differentiableOn (by norm_num)).differentiableAt
      (hS.mem_nhds (hFsS y w hw'))).comp w (hcd y w)).differentiableWithinAt
  have hFg : ∀ (y : Fin n → ℝ) (x : ℝ),
      g (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = Fs y x := by
    intro y x
    rw [hcoe, hg]
    simp only [Fs]
    congr 2
    funext ν
    refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) ν <;> simp [ins]
  have hFg' : ∀ (y : Fin n → ℝ) (x : ℝ),
      g' (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) =
        Fs y (x + t₀ * Complex.I) := by
    intro y x
    rw [hcoe, hg']
    simp only [Fs, F', hpa]
    congr 2
    funext ν
    refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) ν
    · simp [ins, sh]
      ring
    · simp [ins, sh]
  have hFs_per : ∀ y (w : ℂ), Fs y (w + 1) = Fs y w := by
    intro y w
    simp only [Fs]
    rw [← hper (m : ℂ) (fun ν ↦ 2 * Real.pi * ins y w ν) (Pi.single μ 1)]
    congr 2
    funext ν
    refine Fin.succAboveCases μ ?_ (fun j ↦ ?_) ν
    · simp [ins]
      ring
    · simp [ins]
  have hid := UnitAddTorus.mFourierCoeff_eq_exp_mul_of_strip hgc hg'c μ t₀ hFg hFg' hFs_per hd c
  rw [hid, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : 2 * Real.pi * (c μ : ℝ) * t₀ = -(κ * m * ‖c‖) := by
    simp only [t₀]
    rw [hμ, ← hσc]
    field_simp
  rw [hexp]
  calc Real.exp (-(κ * m * ‖c‖)) * ‖UnitAddTorus.mFourierCoeff g' c‖
      ≤ Real.exp (-(κ * m * ‖c‖)) * (C₀ * (max C 0 * (2 * Real.pi) ^ α) *
          (1 + ‖c‖) ^ (-((n + 1 : ℝ) + α))) :=
        mul_le_mul_of_nonneg_left hdec' (Real.exp_pos _).le
    _ = _ := by ring

end AffineSignedPerm
