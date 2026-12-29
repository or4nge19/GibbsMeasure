/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBound
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageCellSumComparison
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeUnitary
public import GibbsMeasure.Mathlib.Analysis.Matrix.Pauli

/-!
# A two-layer, non-abelian, non-flat witness of the comparison and of the level bounds

Witnesses (no printed counterpart) for the comparison of the print's average of gauge
transformations with the covariant cell sum
(`exists_norm_smul_toLp_towerGaugeAverage_sub_layerCellSumMatrix_mulVec_le`) and for the level
bounds at a layer
(`Multiscale.exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`).

* The background is constant along every direction and takes the values `e^{isσ¹}` along `μ₀` and
  `e^{isσ²}` along `ν₀` in `SU(2) ⊂ U(2)` (`Matrix.pauliChar`, unitary in the `L²` operator norm).
  These two values do not commute for `0 < s ≤ 1`, so the plaquettes in the plane `(μ₀, ν₀)` are not
  `1`. Every plaquette is the group commutator of two values, within `8 s²` of `1`.
* The adjoint action is in the coordinates of the trace-orthonormal basis `√2 · hermitianBasis` of
  the Hermitian `2 × 2` matrices for `Re tr / 2` (`normalized_reTrace_hermitianBasis_mul`).
  At this background it acts non-trivially.
* The geometry has two layers: `Ω 1` is the block of side `L` of the origin, so the origin has layer
  `1` and is a corner, and `(L, …, L)` has layer `0`.

What stays degenerate is said here: the geometry has depth `k = 1`, so the level bounds see one
averaging step at its layer-`1` cell. The level-bound witness
`exists_nonabelian_hypotheses_levelFieldN_of_layer` is at the depth `K` of the uniform geometry
(one layer). The objects are the carrier's (`levelFieldN`, `towerGaugeAverage` over the block
average (0.4) of CMP 109), a READING of the print's operators over CMP 98 (42).
The background is constant along each direction; it is not a solution of any field equation.

* `norm_plaquetteHolonomy_const_sub_one_le`: a field constant along each direction with values
  within `t` of `1` has every plaquette within `2 t²` of `1`;
* `Matrix.norm_pauliChar_sub_one_le`, `Matrix.pauliChar_zero_mul_pauliChar_one_ne`: the values;
* `exists_const_plaquetteHolonomy_le_and_ne`: the background on any lattice;
* `Multiscale.isMultiscaleGeometry_blockOfOrigin` and the layers of the two-layer geometry;
* `Multiscale.exists_twoLayer_nonabelian_comparison`: the comparison at the layer-`1` corner;
* `Multiscale.exists_nonabelian_hypotheses_levelFieldN_of_layer`,
  `Multiscale.exists_twoLayer_nonabelian_hypotheses_levelFieldN_of_layer`: the hypotheses of the
  level bounds at every site, at depth `K` (one layer) and with two layers.
-/

@[expose] public section

open Finset
open scoped Real Matrix Matrix.Norms.L2Operator

namespace Matrix

/-- `σ^b` has operator norm `1`: it is self-adjoint and squares to `1`, so it is unitary. -/
theorem norm_pauli (b : Fin 3) : ‖pauli b‖ = 1 := by
  have hs : star (pauli b) = pauli b := by
    rw [star_eq_conjTranspose]
    exact (isHermitian_pauli b).eq
  refine CStarRing.norm_of_mem_unitary ?_
  rw [Unitary.mem_iff, hs, pauli_mul_self]
  exact ⟨rfl, rfl⟩

/-- **`e^{isσ^b}` is within `2 s` of `1`** for `0 ≤ s ≤ 1`, in the operator norm:
`e^{isσ^b} - 1 = (cos s - 1) + sin s · iσ^b`, `1 - cos s ≤ s² / 2` and `|sin s| ≤ s`. -/
theorem norm_pauliChar_sub_one_le (b : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖(pauliChar b s : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * s := by
  rw [coe_pauliChar]
  have e : (Real.cos s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sin s : ℂ) • (Complex.I • pauli b) - 1 =
      ((Real.cos s - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin s : ℂ) • (Complex.I • pauli b) := by
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_one, norm_pauli, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
  have h2 := Real.cos_le_one s
  have h3 : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hs0] at h3
  rw [abs_of_nonpos (by linarith)]
  nlinarith

/-- **`e^{isσ¹}` and `e^{isσ²}` do not commute** when `sin s ≠ 0`: the `(0, 0)` entries of the
two products are `cos² s ∓ i sin² s`. -/
theorem pauliChar_zero_mul_pauliChar_one_ne {s : ℝ} (hs : Real.sin s ≠ 0) :
    (pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) * pauliChar 1 s ≠
      (pauliChar 1 s : Matrix (Fin 2) (Fin 2) ℂ) * pauliChar 0 s := by
  have hpos : 0 < Real.sin s * Real.sin s := mul_self_pos.2 hs
  intro h
  have e1 : (((pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) * pauliChar 1 s) 0 0).im =
      -(Real.sin s * Real.sin s) := by
    simp [coe_pauliChar, Matrix.mul_apply, Fin.sum_univ_two, pauli, Complex.sin_ofReal_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im]
  have e2 : (((pauliChar 1 s : Matrix (Fin 2) (Fin 2) ℂ) * pauliChar 0 s) 0 0).im =
      Real.sin s * Real.sin s := by
    simp [coe_pauliChar, Matrix.mul_apply, Fin.sum_univ_two, pauli, Complex.sin_ofReal_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im]
  rw [h] at e1
  linarith

end Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **A field constant along each direction has every plaquette within `2 t²` of `1`** when its
values are within `t` of `1`: the plaquette at `x` spanned by `α < β` is the group commutator
`F α F β (F α)⁻¹ (F β)⁻¹`, and `‖u v - v u‖ ≤ 2 ‖u - 1‖ ‖v - 1‖`. -/
theorem norm_plaquetteHolonomy_const_sub_one_le {X : Type*} [AddCommGroup X] (e : ι → X)
    (F : ι → unitary A) {t : ℝ} (hF : ∀ γ, ‖((F γ : unitary A) : A) - 1‖ ≤ t)
    (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (fun l : LatticeLink X ι ↦ F l.dir) p : unitary A) : A) - 1‖ ≤
      2 * t ^ 2 := by
  have hP : plaquetteHolonomy e (fun l : LatticeLink X ι ↦ F l.dir) p =
      (F p.dir1 * F p.dir2) * (F p.dir2 * F p.dir1)⁻¹ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    group
  rw [hP, ← CStarRing.norm_coe_unitary_sub]
  have e1 : ((F p.dir1 * F p.dir2 : unitary A) : A) - ((F p.dir2 * F p.dir1 : unitary A) : A) =
      ((F p.dir1 : A) - 1) * ((F p.dir2 : A) - 1) -
        ((F p.dir2 : A) - 1) * ((F p.dir1 : A) - 1) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [e1]
  have h1 := norm_mul_le ((F p.dir1 : A) - 1) ((F p.dir2 : A) - 1)
  have h2 := norm_mul_le ((F p.dir2 : A) - 1) ((F p.dir1 : A) - 1)
  have h3 := mul_le_mul (hF p.dir1) (hF p.dir2) (norm_nonneg _)
    ((norm_nonneg _).trans (hF p.dir1))
  refine (norm_sub_le _ _).trans ?_
  nlinarith

omit [Fintype ι] in
/-- **A non-abelian, non-flat field with small plaquettes on every lattice** (a witness): for
directions `μ₀ < ν₀` and `η > 0` there is a field of unitary `2 × 2` matrices (operator norm) on
any lattice, constant along each direction, with every plaquette within `η` of `1`, whose values
along `μ₀` and `ν₀` do not commute at any site, and whose plaquette in the plane `(μ₀, ν₀)` is
not `1` at any site. The values are `e^{isσ¹}`, `e^{isσ²}`, `s = min 1 (η / 8)`. -/
theorem exists_const_plaquetteHolonomy_le_and_ne {X : Type*} [AddCommGroup X] (e : ι → X)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {η : ℝ} (hη : 0 < η) :
    ∃ U : LatticeLink X ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette X ι,
        ‖((plaquetteHolonomy e U p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ η) ∧
      (∀ x : X, ((U ⟨x, μ₀⟩ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * U ⟨x, ν₀⟩ ≠
        U ⟨x, ν₀⟩ * U ⟨x, μ₀⟩) ∧
      ∀ x : X, plaquetteHolonomy e U ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hs0 : 0 < min 1 (η / 8) := lt_min one_pos (by positivity)
  have hs1 : min 1 (η / 8) ≤ 1 := min_le_left _ _
  have hsη : min 1 (η / 8) ≤ η / 8 := min_le_right _ _
  have hsin : Real.sin (min 1 (η / 8)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])).ne'
  let g : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 (Matrix.pauliChar 0 (min 1 (η / 8))).2).1⟩
  let h : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 (Matrix.pauliChar 1 (min 1 (η / 8))).2).1⟩
  let F : ι → unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun γ ↦
    if γ = μ₀ then g else if γ = ν₀ then h else 1
  have hν : ν₀ ≠ μ₀ := hμν.ne'
  have hFμ : F μ₀ = g := ite_eq_left rfl
  have hFν : F ν₀ = h := (ite_eq_right hν).trans (ite_eq_left rfl)
  have hF : ∀ γ, ‖((F γ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * min 1 (η / 8) := by
    intro γ
    by_cases h1 : γ = μ₀
    · rw [show F γ = g from ite_eq_left h1]
      exact Matrix.norm_pauliChar_sub_one_le 0 hs0.le hs1
    · by_cases h2 : γ = ν₀
      · rw [show F γ = h from (ite_eq_right h1).trans (ite_eq_left h2)]
        exact Matrix.norm_pauliChar_sub_one_le 1 hs0.le hs1
      · rw [show F γ = 1 from (ite_eq_right h1).trans (ite_eq_right h2), OneMemClass.coe_one,
          sub_self, norm_zero]
        positivity
  have hne : ((g : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * h ≠ h * g :=
    Matrix.pauliChar_zero_mul_pauliChar_one_ne hsin
  refine ⟨fun l ↦ F l.dir, fun p ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · refine (norm_plaquetteHolonomy_const_sub_one_le e F hF p).trans ?_
    nlinarith
  · change ((F μ₀ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * F ν₀ ≠ F ν₀ * F μ₀
    rw [hFμ, hFν]
    exact hne
  · have hP : plaquetteHolonomy e (fun l ↦ F l.dir) ⟨x, μ₀, ν₀, hμν⟩ = g * h * g⁻¹ * h⁻¹ := by
      simp only [plaquetteHolonomy, squareHolonomy]
      rw [hFμ, hFν]
    rw [hP] at hx
    have hgh : g * h = h * g := by
      calc g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
        _ = h * g := by rw [hx, one_mul]
    exact hne (by rw [← Submonoid.coe_mul, hgh, Submonoid.coe_mul])

namespace Multiscale

/-- **The block of side `L` of the origin is a multiscale geometry of depth `1`**: `Ω 1` is the
block of side `L` of the origin (a union of blocks of side `L`), every other domain the whole
torus. -/
theorem isMultiscaleGeometry_blockOfOrigin {n L : ℕ} [NeZero n] (hL : 1 ≤ L) (hLn : L ∣ n) :
    IsMultiscaleGeometry L 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) := by
  refine ⟨hL, by simpa using hLn, fun j h1 h2 ↦ absurd h2 (by omega), ?_⟩
  intro j hj1 hj2 x y hxy hx
  obtain rfl : j = 1 := by omega
  rw [ite_eq_left rfl, mem_filter] at hx ⊢
  exact ⟨mem_univ y, hxy ▸ hx.2⟩

/-- **The layers of the geometry of the block of the origin**: the origin has layer `1` and is
its own corner; on a torus of side `n > L`, the site `(L, …, L)` has layer `0`. -/
theorem layer_blockOfOrigin {n L : ℕ} [NeZero n] (hL : 1 ≤ L) (hLn : L < n) [Nonempty ι] :
    layer 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) 0 = 1 ∧
      layerCorner L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) 0 = 0 ∧
      layer 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) (fun _ ↦ (L : ZMod n)) = 0 := by
  have h0 : blockCorner L 1 (0 : ι → ZMod n) = 0 := by
    funext μ
    simp [blockCorner]
  have hy : blockCorner L 1 (fun _ ↦ (L : ZMod n) : ι → ZMod n) ≠ 0 := by
    intro h
    obtain ⟨μ⟩ := ‹Nonempty ι›
    have hv := congrArg (fun z : ι → ZMod n ↦ (z μ).val) h
    rw [val_blockCorner, ZMod.val_natCast_of_lt hLn, pow_one, Nat.div_self (by omega), one_mul,
      Pi.zero_apply, ZMod.val_zero] at hv
    omega
  have hl0 : layer 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) 0 = 1 := by
    refine Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ ↦ ?_, by intro k hk hk'; omega⟩
    simp only [↓reduceIte, mem_filter, mem_univ, true_and]
    exact h0
  refine ⟨hl0, ?_, ?_⟩
  · rw [layerCorner, hl0]
    exact h0
  · refine Nat.findGreatest_eq_iff.2 ⟨Nat.zero_le _, fun h ↦ absurd rfl h, ?_⟩
    intro k hk hk'
    obtain rfl : k = 1 := by omega
    simp only [↓reduceIte, mem_filter, mem_univ, true_and]
    exact hy

/-- Said first: about the carrier's `towerGaugeAverage` at the averaged fields `levelFieldN` (the
(0.4) block average of CMP 109, a READING of the print's `Q'_j(U)` of CMP 99 (3.19), which is over
CMP 98 (42)) against the lane's covariant cell sum (ANOTHER OBJECT); no printed counterpart for
the comparison with the model; the constant depends on the basis and the trace
(`4 ∑∑ ‖τ‖ ‖b a‖ ‖b a'‖`), so "of `d` and `L` only" is PART; degenerate in the depth (`k = 1`: the
cell of the origin has side `L`, one averaging step).

**The comparison of the print's average of gauge transformations with the covariant cell sum
at a non-abelian, non-flat background, with two layers** (a witness of
`exists_norm_smul_toLp_towerGaugeAverage_sub_layerCellSumMatrix_mulVec_le`). For `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `K ≥ 1`, directions `μ₀ < ν₀`, `ε₀ > 0` with
`432 κ² ε₀ ≤ 1/3`, in `U(2)` with the trace `Re tr / 2` and the basis `√2 · hermitianBasis`,
there are domains and a field on the finest torus with: the
geometry of the block of the origin (two layers, the origin a corner of layer `1`, `(L, …, L)` of
layer `0`); values along `μ₀` and `ν₀` at the origin that do not commute; the plaquette of
`(μ₀, ν₀)` at the origin not `1`; and, for every order of the directions and every choice of
contours, the comparison on the cell of the origin in the adjoint colours. -/
theorem exists_twoLayer_nonabelian_comparison {L N K : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (hK : 1 ≤ K) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3) :
    let r : ℝˣ := Units.mk0 (Real.sqrt (Fintype.card (Fin 2)))
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    let b := (Matrix.hermitianBasis (n := Fin 2)).unitsSMul (fun _ ↦ r)
    let τ := (Fintype.card (Fin 2) : ℝ)⁻¹ • reTrace (Fin 2)
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ layerCorner L 1 Ω 0 = 0 ∧
      (∃ y, layer 1 Ω y = 0) ∧
      ((U ⟨0, μ₀⟩ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * U ⟨0, ν₀⟩ ≠
        U ⟨0, ν₀⟩ * U ⟨0, μ₀⟩ ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      ∀ (o : List ι) (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F → o.Nodup →
        (∀ μ, μ ∈ o) →
        ∃ W : unitary (EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)),
          ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
          ‖((L : ℝ) ^ (Fintype.card ι * layer 1 Ω 0)) • WithLp.toLp 2 (fun a ↦
                (b.repr (towerGaugeAverage F U (K - layer 1 Ω 0) ω
                  (towerIndex L N K (K - layer 1 Ω 0) 0)) a : ℂ)) -
              (W : EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2))
                (euclideanField (layerCellSumMatrix o L 1 Ω
                  (selfAdjoint.adjointColour b τ (normalized_reTrace_mul_comm (Fin 2))
                    (normalized_reTrace_hermitianBasis_mul (Fin 2)) ∘ U) *ᵥ
                  (fun p ↦ (b.repr (ω p.1) p.2 : ℂ))) 0)‖ ≤
            (4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : Matrix (Fin 2) (Fin 2) ℂ)‖ *
              ‖(b a' : Matrix (Fin 2) (Fin 2) ℂ)‖) *
              (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) *
              ∑ x ∈ univ.filter (fun x ↦ layerCorner L 1 Ω x = 0),
                ‖euclideanField (fun p ↦ (b.repr (ω p.1) p.2 : ℂ)) x‖ := by
  intro r b τ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hN2 : 2 ≤ N := by
    have h1 : L * 1 < L * N := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hLn : L < towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ≤ L ^ K := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ K := Nat.pow_le_pow_right (by omega) hK
    nlinarith
  have hLd : L ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) N
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨U, hUp, hUc, hUne⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hμν
    (η := ε₀ / (L : ℝ) ^ 2) (by positivity)
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLd
  obtain ⟨hl0, hc0, hy⟩ := layer_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLn
  refine ⟨_, U, hgeom, hl0, hc0, ⟨_, hy⟩, hUc 0, hUne 0, fun o F hF ho ho' ↦ ?_⟩
  refine exists_norm_smul_toLp_towerGaugeAverage_sub_layerCellSumMatrix_mulVec_le b τ
    (normalized_reTrace_mul_comm (Fin 2)) (normalized_reTrace_hermitianBasis_mul (Fin 2)) hF
    hgeom hK hL hN ho ho' hε₀.le hC (fun c _ p _ ↦ (hUp p).trans ?_) hc0
  have hℓ : layerScale L 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c ≤ L := by
    calc layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c =
        (L : ℝ) ^ layer 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c := rfl
      _ ≤ (L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 (layer_le _ _ _)
      _ = L := pow_one _
  have hℓ0 := layerScale_pos (L := L) (k := 1) (Ω := fun j ↦ if j = 1 then univ.filter
    (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) (by omega) c
  exact div_le_div_of_nonneg_left hε₀.le (pow_pos hℓ0 2) (by nlinarith)

/-- Said first: a witness of a hypothesis about the carrier's `levelFieldN` (a READING of the
print's `Ū^n`); one layer, at the full depth `K`. NOT WITNESSED: a layered background. The field is
constant along each direction and meets the plaquette bound of the TOP layer at every site, so it
also satisfies the global plaquette hypothesis of the uniform-tower statements; the hypothesis at a
layer is not separated from the global one. A layered witness:
`exists_layered_hypotheses_levelFieldN_and_not_top` (MultiscaleLayeredWitness).

**The hypotheses of the level bounds at a layer hold at every site of a non-abelian, non-flat
background, at the full depth** (a witness of the hypothesis of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`). On the finest torus of the
tower, with the uniform geometry of depth `K` (every site of layer `K`, `ℓ = L^K`), for directions
`μ₀ < ν₀`, `ε₀ > 0` and every radius parameter `s`, there is a field whose values along `μ₀` and
`ν₀` at the origin do not commute, whose plaquette of `(μ₀, ν₀)` at the origin is not `1`, and
whose plaquettes within `(d + 1) (3 s + 5 L + 2) ℓ(c)` of every site `c` are within `ε₀ ℓ(c)⁻²`
of `1`. -/
theorem exists_nonabelian_hypotheses_levelFieldN_of_layer {L N K : ℕ} [NeZero L] [NeZero N]
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (s : ℕ) :
    ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      ((U ⟨0, μ₀⟩ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * U ⟨0, ν₀⟩ ≠
        U ⟨0, ν₀⟩ * U ⟨0, μ₀⟩ ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      (∀ c, layer K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c = K) ∧
      ∀ (c : ι → ZMod (towerSize L N K)) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
        torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) *
          layerScale L K (fun _ ↦ univ) c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε₀ / layerScale L K (fun _ ↦ univ) c ^ 2 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨U, hUp, hUc, hUne⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hμν
    (η := ε₀ / ((L : ℝ) ^ K) ^ 2) (by positivity)
  have hl : ∀ c, layer K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c = K := fun c ↦
    Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ ↦ mem_univ c, by intro k hk hk'; omega⟩
  refine ⟨U, hUc 0, hUne 0, hl, fun c p _ ↦ (hUp p).trans_eq ?_⟩
  rw [layerScale, hl c]

/-- Said first: a witness of a hypothesis about the carrier's `levelFieldN` (a READING of the
print's `Ū^n`); two layers, degenerate in the depth (`k = 1`). NOT WITNESSED: a layered background.
The field is constant along each direction and meets the plaquette bound of the TOP layer at every
site, so it also satisfies the global plaquette hypothesis of the uniform-tower statements; the
hypothesis at a layer is not separated from the global one. A layered witness:
`exists_layered_hypotheses_levelFieldN_and_not_top` (MultiscaleLayeredWitness).

**The hypotheses of the level bounds at a layer hold at every site of a non-abelian, non-flat
background with two layers** (a witness of the hypothesis of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`). For `L ≥ 2`, `N ≥ 2`,
`K ≥ 1`, directions `μ₀ < ν₀`, `ε₀ > 0` and every radius parameter `s`, there are domains and a
field on the finest torus with: the geometry of the block of the origin (the origin of layer `1`,
`(L, …, L)` of layer `0`); values along `μ₀` and `ν₀` at the origin that do not commute; the
plaquette of `(μ₀, ν₀)` at the origin not `1`; and, at every site `c`, the plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(c)` of `c` within `ε₀ ℓ(c)⁻²` of `1`. -/
theorem exists_twoLayer_nonabelian_hypotheses_levelFieldN_of_layer {L N K : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (hN : 2 ≤ N) (hK : 1 ≤ K) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (s : ℕ) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
      ((U ⟨0, μ₀⟩ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * U ⟨0, ν₀⟩ ≠
        U ⟨0, ν₀⟩ * U ⟨0, μ₀⟩ ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      ∀ (c : ι → ZMod (towerSize L N K)) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
        torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L 1 Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε₀ / layerScale L 1 Ω c ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hLn : L < towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ≤ L ^ K := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ K := Nat.pow_le_pow_right (by omega) hK
    nlinarith
  have hLd : L ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) N
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨U, hUp, hUc, hUne⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hμν
    (η := ε₀ / (L : ℝ) ^ 2) (by positivity)
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLd
  obtain ⟨hl0, -, hy⟩ := layer_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLn
  refine ⟨_, U, hgeom, hl0, ⟨_, hy⟩, hUc 0, hUne 0, fun c p _ ↦ (hUp p).trans ?_⟩
  have hℓ : layerScale L 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c ≤ L := by
    calc layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c =
        (L : ℝ) ^ layer 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c := rfl
      _ ≤ (L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 (layer_le _ _ _)
      _ = L := pow_one _
  have hℓ0 := layerScale_pos (L := L) (k := 1) (Ω := fun j ↦ if j = 1 then univ.filter
    (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) (by omega) c
  exact div_le_div_of_nonneg_left hε₀.le (pow_pos hℓ0 2) (by nlinarith)

end Multiscale

end LatticeGauge
