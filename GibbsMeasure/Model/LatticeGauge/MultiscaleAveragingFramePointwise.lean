/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseBackground

/-!
# The pointwise endpoints of the `1`-form Green operator for uniformly averaging frames

AGAINST THE PRINT'S SETTING, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states
(3.42) (p. 397) for `G = Δ_a⁻¹` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the domain
is the torus `(ℤ/L^K N)^ι` of the frame, the background enters through its plaquettes only (in the
place of (3.35)), and the part `Δ' - Δ'_π` of the print's operator is a binder `E`. The first two
inequalities of (3.42) (the value and the covariant gradient of `G` on a source in one cell) are
proved here for the operator of record of a uniformly averaging frame family
(`IsUniformAveragingFrame`), GENERIC in the matrix `Q` of the averages of the `1`-forms (REDUCTION
on named premises on Q and E; BY SETTING at the instance); at every `E` a REDUCTION on (a'_E); the
local part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k (RV350, ruling 748: at the local part
of the print's `E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an
`E` with an averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it):

* `Multiscale.blockNorm_le_mul_exp_of_blockSchurNorm_le`: a block Schur bound with the weight
  `e^{ν D}` gives the decay `|A|(y, y') ≤ N e^{-ν D(y, y')}` of every block.
* `IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` (REDUCTION on named premises
  on Q and E; BY SETTING at the instance; the premises on `Q` and `E` named first: their block Schur
  bounds, the lower bound `K₃` of the operator of record, and their row-to-cell bounds (a') at the
  rate `μ`): the value and covariant gradient bounds of `T⁻¹ f` for `f` on one cell, the frame's
  constants (the scalar pointwise constants `c_p, δ` and the volume `ν₀` of
  `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`, the Landau constants of
  `IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`) chosen first; REGIME-DEPENDENT: `ϱ`
  large, `ε` small (the smallness of the curvature term of the bootstrap).
* `IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette`: the instance
  at the covariant line sums `levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)`), the
  premises on `Q` discharged (`blockSchurNorm_scale_lineMass_scale_le`,
  `norm_euclideanField_scale_lineMass_scale_mulVec_le`,
  `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`); the premises on
  `E` stay named (REDUCTION on (a'_E); the local part Δ'(U) of (3.10) does not meet (a'_E) uniformly
  in k).
* `IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le` and its instance
  `IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le_of_plaquette` (REDUCTION on
  named premises on Q and E; BY SETTING at the instance; REDUCTION on (a'_E); the local part Δ'(U)
  of (3.10) does not meet (a'_E) uniformly in k; the entries 1, 2 and 4 of (3.42)): the same
  constants, hypotheses and regime, the two bounds above and `‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀
  e^{-(μ/4) D}` (the `Δ_U G` entry, with no scale factor;
  `norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel`). PP. 421-422 LABEL: the
  print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it
  does not hold for `G`, `G₁` (Theorem 3.12, p. 423); these forms go beyond the print at every
  `E ≠ 0` (ruling 756).
* `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local` and its instance
  `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette` (the ROUTE FIX of ruling
  748): the same with the part split as `E + E_loc`, (a'_E) asked of the averaged part `E` only, the
  local part `E_loc` (locality `R`, row sums `e`; for the print's `Δ'(U)` EXPECTED, `R = 2 d + 2`,
  `e ≤ c(d, G) (κ₀ + κ₀²) L²`, the bridge from the curvature row to `‖E_loc(b, b')‖` owed) absorbed
  in the bootstrap under
  `c_p κ_{μ/4} (d L² Cρ ε e^{(μ/4)(2 d + 2)} + |κ| e e^{(μ/4) R}) ≤ 1/2`.
* `IsUniformAveragingFrame.exists_laplacian_inv_add_le_local` and its instance
  `IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette` (the `Δ_U G` entry on the
  FIXED ROUTE; PP. 421-422 LABEL: the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹`
  (CMP 99b pp. 421-422) and says it does not hold for `G`, `G₁` (Theorem 3.12, p. 423); beyond
  the print at every `E + E_loc ≠ 0`, ruling 756): the fixed-route constants, premises
  and bounds and `‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4) D}`, the local part entering `F₄` through
  the value bound (`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local`).
* `bootstrapSmallness_le_of_le`, `Multiscale.bootstrap_rate_conditions_of_one_add_le`: the
  regime-dependent premises of the bootstrap (its smallness for `ε` small; `(d/2 + 1) θ ≤ μ/4` and
  the counting condition at `μ/4` for `ϱ ≥ 1 + 16 d log L / μ`).
* `bootstrapSmallness_local_le_of_le`: the smallness of the bootstrap on the fixed route (the local
  part `E_loc` included) for `ε` and `e` small and `R ≤ 2 d + 2`, each part at most `1/4`.
* `Multiscale.norm_euclideanField_diagonal_single_mulVec_le`: the row-to-cell bound (a') of a
  matrix with one diagonal entry (the premise on `E` at a perturbation on one bond).
-/

@[expose] public section

open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

/-- **The blocks decay under a block Schur bound with an exponential weight**: if
`𝒩_w(A) ≤ N` for the weight `w = e^{ν D}`, then `|A|(y, y') ≤ N e^{-ν D(y, y')}` for every pair of
blocks (one term of a weighted block row, `sum_mul_blockNorm_le_blockSchurNorm`). -/
theorem Multiscale.blockNorm_le_mul_exp_of_blockSchurNorm_le {m n Y : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype Y] [DecidableEq Y] (p : m → Y) (q : n → Y)
    (A : Matrix m n ℂ) {ν N : ℝ} {D : Y → Y → ℝ}
    (h : (blockSchurNorm (expWeight ν D) p q A : ℝ) ≤ N) (y y' : Y) :
    blockNorm p q A y y' ≤ N * Real.exp (-(ν * D y y')) := by
  have h0 : ∀ X : Matrix m n ℂ, 0 ≤ ‖X‖ := fun X ↦ norm_nonneg X
  have hs := sum_mul_blockNorm_le_blockSchurNorm (w := expWeight ν D) h0 p q A y
  have hsingle := single_le_sum (f := fun y'' ↦ (expWeight ν D y y'' : ℝ) * blockNorm p q A y y'')
    (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (blockNorm_nonneg h0 _ _ _ _ _)) (mem_univ y')
  have h1 : Real.exp (ν * D y y') * blockNorm p q A y y' ≤ N := by
    have h2 := hsingle.trans (hs.trans h)
    rwa [coe_expWeight] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-- **The first two inequalities of CMP 99b (3.42) for every uniformly averaging frame family,
GENERIC in the matrix of the `1`-form averages** (REDUCTION on named premises on Q and E; BY SETTING
at the instance; REDUCTION on (a'_E); the local part Δ'(U) of (3.10) does not meet (a'_E) uniformly
in k (RV350, ruling 748: at the local part of the print's `E` the constant `v_E` grows like `ε
L^{kd/2}` and `F₀` is linear in `v_E`; only an `E` with an averaging gain, the print's `Δ'_π` via
`G' R D*` (3.120), can meet it); the premises on `Q` and `E`, named first, are the block Schur
bounds `𝒩_ν(S Qᴴ W Q S) ≤ m_Q`, `𝒩_ν(S E S) ≤ e₀`, the lower bound `K₃` of the operator of record,
and the row-to-cell bounds (a') of `S Qᴴ W Q S` and `S E S` at the rate `μ`; AGAINST THE PRINT,
FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397) for `G` on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, here the torus; the plaquettes only, in the place of
(3.35); the value and covariant gradient entries of (3.42)): the constants `c_p, δ` of the scalar
pointwise bounds at the frame's kernel
(`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`, with the corner conversion `e^{2 d
δ}`), the volume `ν₀`, and `c_g, c_K, λ, λ_K, ϱK, εK` are chosen from the frame's data, `Cρ`, `L`
and `a`, before the rates, `K₃, m_Q, e₀, t`, the volume `N ≥ ν₀`, the depth, the domains, the field,
`E` and `Q`; then for every field whose plaquettes are within `ε ℓ(p)⁻²` of `1` (read through `φ`),
`ε ≤ εK`, every rate `ν` of the frame's Landau bounds, every `t` with the conjugation budget, every
`μ ≤ t` with `8 μ ≤ δ`, `2 μ ≤ ν`, `(d/2 + 1) θ ≤ μ/4`, the counting condition at `μ/4` and the
smallness `c_p κ_{μ/4} d L² Cρ ε e^{(μ/4)(2 d + 2)} ≤ 1/2` (REGIME-DEPENDENT: `ϱ` large, `ε` small),
the inverse of `T = G⁻¹ + E` (the operator of record with the kernel of the frame, the averages `Q`,
at `ρ ∘ φ ∘ U`, on `BondOn univ κ`) satisfies, for `f` on the cell of a corner `c` with colour
vectors of norm at most `M₀`: `‖(T⁻¹ f)(x, ν')‖ ≤ 2 c_p κ_{μ/4} F₀ M₀ ℓ(x)² e^{-(μ/4) D}` and the
same with `ℓ(x)` for `∇_U`, `F₀ = 1 + √d (2 K₃) e^{2 d t} v κ_{μ/2} L^{(d+2)/2}`, `v = v_Q + p_μ +
v_E + a`, `p_μ = c_p L^{(d+4)/2} (c_K κ_ν) (c_g L κ_ν) κ_μ²`
(`norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel`; the weighted `L²` bound
and the invertibility of `T` from `norm_star_dotProduct_inv_oneFormLaplacian_add_le` and
`isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le` at `γ = K₃⁻¹`; the blocks of `J`
and `B` from `IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`). The invertibility `IsUnit
T` of the operator is exported (ruling 748, F2). -/
theorem IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
    0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ K₃ mQ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Qd : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ mQ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a + E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      ∀ vQ vE μ : ℝ, 0 ≤ vQ → 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2))) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨Bs, δ', ϱ₀, δ₀, εs, ν₀, hBs, hδ', hδ₀, hεs, HS⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landau_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨Bs * Real.exp (2 * Fintype.card ι * δ'), δ', c_g, c_K, lam, lamK, max (max ϱK ϱ₀) ϱ₁,
    min (min εK ε₁) (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity, hδ', h1, h3, h4, h5,
    h6.trans_le ((le_max_left _ _).trans (le_max_left _ _)), by positivity,
    fun N K _ k Ω hgeom hkK hM' hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE Qd hQd ↦ ?_⟩
  intro Q hK3 vQ vE μ hvQ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hQr hEr T F₀
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱK : ϱK ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε1 : ε ≤ εK := hεK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₁ := hεK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : Cρ * ε ≤ εs := by
    have h := (le_div_iff₀ (by linarith only [hCρ] : (0 : ℝ) < Cρ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hε]
  have hε4 : C₀ * ε ≤ δ₀ := by
    have h := (le_div_iff₀ (by linarith only [hC₀] : (0 : ℝ) < C₀ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h, hε]
  have hfr := hΦ N K k Ω hgeom hkK hM' (hsep' hϱ₁) o ho ho' F hF U ε hε hε2 hU
  have HL := H N K k Ω hgeom hkK hM' ϱ hϱK hsep o ho ho' F hF U ε hε hε1 hU ν hν hνl hνK hθ hcond
    univ (fun _ _ ↦ mem_univ _)
  have hPr := (blockSchurNorm_landauProjection_le_of_le hgeom univ hν.le HL.1 HL.2.2.1
    HL.2.2.2).1
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l))) Q Qd a hQd
    (by convert hPr) E hE
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (fun l ↦ ρ (φ (U l))) Q Qd a E
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le hK3 hK₃ hId
  have hϱ1 : 1 < ϱ := h6.trans_le hϱK
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have hK : (0 : ℝ) < K₃⁻¹ := inv_pos.2 hK₃
  have hTu := (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le hB hK hgeom hadj
    (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud).1
  rw [hId] at hTu
  refine ⟨hTu, fun c hc f hf M₀ hM x ν' ↦ ?_⟩
  have hvol : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact (Nat.mul_le_mul hN (Nat.pow_le_pow_right (by omega) hkK)).trans_eq (mul_comm _ _)
  have hG : ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g) x‖ ≤
          Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m := by
    intro c' hc' g m hg hm x
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
    have hS := HS (towerSize L N K) k Ω hgeom hvol (hsep' hϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
      (fun c x ↦ Φ N K F U (layer k Ω c) x) (C₀ * ε) hfr.1 (mul_nonneg hC₀ hε) hε4 hfr.2
      (Cρ * ε) (mul_nonneg hCρ hε) hε3 hU' c' hc' g m hg hm x
    have hx := exp_neg_mul_infLayerDist_cellSites_le hgeom hc' hδ'.le x
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le
    refine ⟨hS.1.trans ?_, fun μ ↦ (hS.2 μ).trans ?_⟩
    · calc _ ≤ Bs * layerScale L k Ω x ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
    · calc _ ≤ Bs * layerScale L k Ω x * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν :=
    (layerSumConst_pos _ _ (by omega) hν).le
  have hJ := fun c c' ↦ blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.2.2.2 c c'
  have hBl := fun y c (_ : layerCorner L k Ω y = y) (_ : layerCorner L k Ω c = c) ↦
    blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.1 y c
  have hfin := norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel hgeom hadj
    hϱ1 hsep (mul_nonneg hCρ hε) hU' hfr.1.norm_le ha.le
    (hfr.2.isUnit_multiscaleOperator hgeom ha.le hγ) ((Matrix.isUnit_iff_isUnit_det _).1 hTu)
    (C := 2 / K₃⁻¹) (by positivity) (fun F' hF' D₀ f' g' hf' hg' ↦ by
      have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hK hgeom hadj
        (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hF' hf' hg'
      rw [hId] at h
      exact h) (by positivity) hG hvQ hvE hμ hμt hQr hEr (mul_nonneg h3 hκν)
    (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν) hJ hBl (by linarith only [hμν])
    (by linarith only [hμν]) hμδ hθμ hcondμ hsmall hc hf hM x ν'
  exact hfin

/-- **The first two inequalities of CMP 99b (3.42) for every uniformly averaging frame family at the
covariant line sums, the premises on `Q` discharged** (the instance of
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` at `Q` the covariant line sums
`levelLineSumMatrix` at `ρ ∘ φ ∘ U`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15): the
line-mass block Schur bound `blockSchurNorm_scale_lineMass_scale_le` (`m_Q = a y₀²`), its
row-to-cell bound (a') `norm_euclideanField_scale_lineMass_scale_mulVec_le` (`v_Q = 8 d a e^{2 μ (4
d L + 4)}`, for every field) and the lower bound
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`, doubled for the
part `E` with `e₀ ≤ K₃⁻¹`; the premises on `E` (its block Schur bound and its row-to-cell bound (a')
at the rate `μ`) stay named; AGAINST THE PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet
conditions, T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, the plaquettes only in the place of
(3.35), the volume hypotheses `4 L^k ≤ L^K N` of the lower bound and `ν₀ ≤ N` of the scalar
pointwise bounds; BY SETTING at the instance; REDUCTION on (a'_E); the local part Δ'(U) of (3.10)
does not meet (a'_E) uniformly in k (RV350, ruling 748: at the local part of the print's `E` the
constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an `E` with an averaging
gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it); the value and covariant gradient
entries of (3.42), p. 397): the constants are chosen as in the generic theorem, `K₃ = 2 K₀`; then
under its regime (REGIME-DEPENDENT: `ϱ` large against the constants, `ε` small, `4 d L ≤ ϱ`) the
inverse of the operator of record `G⁻¹ + E` with the covariant line sums has the pointwise value and
covariant gradient bounds, `v = v_Q + p_μ + v_E + a`. The invertibility `IsUnit T` of the operator
is exported (ruling 748, F2). -/
theorem IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 < K₃ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2))) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_pointwise_inv_oneFormOperator_add_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_p, δ, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, ν₀, by positivity, h0, h1,
    h2, h3, h4, h5, h6.trans_le (le_max_left _ _), lt_min h7 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ
      hcond hϱL e₀ t he₀ ht ht1 htν hbud E hE ↦ ?_⟩
  intro Q vE μ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hEr
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  refine H N K k Ω hgeom hkK hM' hN ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond (2 * K₀) _ e₀ t (by positivity) ht ht1
    htν hbud E hE (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) (by convert hQd)
    (fun v ↦ ?_) _ vE μ (by positivity) hvE hμ hμt hμδ hμν hθμ hcondμ hsmall
    (fun w x ν' ↦ norm_euclideanField_scale_lineMass_scale_mulVec_le o hgeom hϱL hsep
      (fun l ↦ ρ (φ (U l))) ha.le hμ.le w x ν') hEr
  have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U ε
    hε (hεK.trans (min_le_right _ _)) hU v
  have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₀ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
    rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
  have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
  have k3 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

/-- **The value, covariant gradient and `Δ_U G` inequalities of CMP 99b (3.42) (its entries 1, 2 and
4) for every uniformly averaging frame family, GENERIC in the matrix of the `1`-form averages**
(the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says
it does not hold for `G`, `G₁` (Theorem 3.12, p. 423): this form goes beyond the print at every
`E ≠ 0`, ruling 756; REDUCTION on named
premises on Q and E; BY SETTING at the instance; REDUCTION on (a'_E); the local
part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k (RV350, ruling 748: at the local part of
the print's `E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an `E`
with an averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it); the premises on `Q`
and `E`, named first, are those of
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le`; AGAINST THE PRINT, FIRST: T.
Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397) for `G` on a domain `Ω₀`
with Dirichlet conditions on `Ω₀ᶜ`, here the torus; the plaquettes only, in the place of (3.35); the
entries `|G J|`, `|∇_U G J|` and `|Δ_U G J|` of (3.42), the third printed entry `|G ∇_U* J|` not
included): the constants and the hypotheses of that theorem (the constants chosen first in the same
order, the same regime), and its two bounds together with `‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4)
D}`, `Δ₁(U) = ½ curlᴴ curl + D Dᴴ` at `ρ ∘ φ ∘ U`, `F₄ = 1 + √d (2 K₃) e^{2 d t} (v_Q + p_μ + v_E)
κ_{μ/2} L^{(d+2)/2}` (with no scale factor and no smallness of the curvature:
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel` at the frame's data, the
scalar covariant-gradient bound for the Landau rows). COLLAPSE owed:
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` is its first two conjuncts.
The invertibility `IsUnit T` of the operator is exported (ruling 748, F2). -/
theorem IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
    0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ K₃ mQ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Qd : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ mQ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a + E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      ∀ vQ vE μ : ℝ, 0 ≤ vQ → 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2))) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let F₄ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l)))) +
          torusDiffMatrix (fun l ↦ ρ (φ (U l))) * (torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨Bs, δ', ϱ₀, δ₀, εs, ν₀, hBs, hδ', hδ₀, hεs, HS⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landau_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨Bs * Real.exp (2 * Fintype.card ι * δ'), δ', c_g, c_K, lam, lamK, max (max ϱK ϱ₀) ϱ₁,
    min (min εK ε₁) (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity, hδ', h1, h3, h4, h5,
    h6.trans_le ((le_max_left _ _).trans (le_max_left _ _)), by positivity,
    fun N K _ k Ω hgeom hkK hM' hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE Qd hQd ↦ ?_⟩
  intro Q hK3 vQ vE μ hvQ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hQr hEr T F₀ F₄
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱK : ϱK ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε1 : ε ≤ εK := hεK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₁ := hεK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : Cρ * ε ≤ εs := by
    have h := (le_div_iff₀ (by linarith only [hCρ] : (0 : ℝ) < Cρ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hε]
  have hε4 : C₀ * ε ≤ δ₀ := by
    have h := (le_div_iff₀ (by linarith only [hC₀] : (0 : ℝ) < C₀ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h, hε]
  have hfr := hΦ N K k Ω hgeom hkK hM' (hsep' hϱ₁) o ho ho' F hF U ε hε hε2 hU
  have HL := H N K k Ω hgeom hkK hM' ϱ hϱK hsep o ho ho' F hF U ε hε hε1 hU ν hν hνl hνK hθ hcond
    univ (fun _ _ ↦ mem_univ _)
  have hPr := (blockSchurNorm_landauProjection_le_of_le hgeom univ hν.le HL.1 HL.2.2.1
    HL.2.2.2).1
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l))) Q Qd a hQd
    (by convert hPr) E hE
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (fun l ↦ ρ (φ (U l))) Q Qd a E
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le hK3 hK₃ hId
  have hϱ1 : 1 < ϱ := h6.trans_le hϱK
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have hK : (0 : ℝ) < K₃⁻¹ := inv_pos.2 hK₃
  have hTu := (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le hB hK hgeom hadj
    (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud).1
  rw [hId] at hTu
  refine ⟨hTu, fun c hc f hf M₀ hM x ν' ↦ ?_⟩
  have hvol : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact (Nat.mul_le_mul hN (Nat.pow_le_pow_right (by omega) hkK)).trans_eq (mul_comm _ _)
  have hG : ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g) x‖ ≤
          Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m := by
    intro c' hc' g m hg hm x
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
    have hS := HS (towerSize L N K) k Ω hgeom hvol (hsep' hϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
      (fun c x ↦ Φ N K F U (layer k Ω c) x) (C₀ * ε) hfr.1 (mul_nonneg hC₀ hε) hε4 hfr.2
      (Cρ * ε) (mul_nonneg hCρ hε) hε3 hU' c' hc' g m hg hm x
    have hx := exp_neg_mul_infLayerDist_cellSites_le hgeom hc' hδ'.le x
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le
    refine ⟨hS.1.trans ?_, fun μ ↦ (hS.2 μ).trans ?_⟩
    · calc _ ≤ Bs * layerScale L k Ω x ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
    · calc _ ≤ Bs * layerScale L k Ω x * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν :=
    (layerSumConst_pos _ _ (by omega) hν).le
  have hJ := fun c c' ↦ blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.2.2.2 c c'
  have hBl := fun y c (_ : layerCorner L k Ω y = y) (_ : layerCorner L k Ω c = c) ↦
    blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.1 y c
  have hfin := norm_euclideanField_inv_multiscaleOneFormOperator_add_le_of_cellKernel hgeom hadj
    hϱ1 hsep (mul_nonneg hCρ hε) hU' hfr.1.norm_le ha.le
    (hfr.2.isUnit_multiscaleOperator hgeom ha.le hγ) ((Matrix.isUnit_iff_isUnit_det _).1 hTu)
    (C := 2 / K₃⁻¹) (by positivity) (fun F' hF' D₀ f' g' hf' hg' ↦ by
      have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hK hgeom hadj
        (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hF' hf' hg'
      rw [hId] at h
      exact h) (by positivity) hG hvQ hvE hμ hμt hQr hEr (mul_nonneg h3 hκν)
    (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν) hJ hBl (by linarith only [hμν])
    (by linarith only [hμν]) hμδ hθμ hcondμ hsmall hc hf hM x ν'
  have hfin4 := norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel hgeom hϱ1 hsep
    hfr.1.norm_le ((Matrix.isUnit_iff_isUnit_det _).1 hTu) (C := 2 / K₃⁻¹) (by positivity)
    (fun F' hF' D₀ f' g' hf' hg' ↦ by
      have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hK hgeom hadj
        (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hF' hf' hg'
      rw [hId] at h
      exact h) (by positivity) (fun c' hc' g m hg hm x' μ' ↦ (hG c' hc' g m hg hm x').2 μ')
    hvQ hvE hμ hμt hQr hEr (mul_nonneg h3 hκν) (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν)
    hJ hBl (by linarith only [hμν]) (by linarith only [hμν]) hμδ hθμ hcondμ hc hf hM x ν'
  exact ⟨hfin.1, hfin.2, hfin4⟩

/-- **The value, covariant gradient and `Δ_U G` inequalities of CMP 99b (3.42) (its entries 1, 2 and
4) for every uniformly averaging frame family at the covariant line sums, the premises on `Q`
discharged** (the print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹`
(CMP 99b pp. 421-422) and says it does not hold for `G`, `G₁` (Theorem 3.12, p. 423): this form
goes beyond the print at every `E ≠ 0`, ruling 756; the frame theorem
`IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le` taken at `Q` the covariant
line sums `levelLineSumMatrix` at `ρ ∘ φ ∘ U`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15),
exactly as
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette`: `m_Q = a y₀²`,
`v_Q = 8 d a e^{2 μ (4 d L + 4)}`, `K₃ = 2 K₀`; the premises on `E` stay named; AGAINST THE PRINT,
FIRST: the torus in the place of `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
Theorem 3.3, p. 399, the plaquettes only in the place of (3.35); BY SETTING at the instance;
REDUCTION on (a'_E); the local part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k (RV350,
ruling 748: at the local part of the print's `E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀`
is linear in `v_E`; only an `E` with an averaging gain, the print's `Δ'_π` via `G' R D*` (3.120),
can meet it); the entries 1, 2 and 4 of (3.42), p. 397): the bounds of that instance and `‖(Δ₁(U)
T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4) D}`, `F₄ = 1 + √d (2 K₃) e^{2 d t} (v_Q + p_μ + v_E) κ_{μ/2}
L^{(d+2)/2}`. COLLAPSE owed: the instance with two entries is its first two conjuncts. The
invertibility `IsUnit T` of the operator is exported (ruling 748, F2). -/
theorem IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le_of_plaquette
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 < K₃ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2))) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let F₄ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l)))) +
          torusDiffMatrix (fun l ↦ ρ (φ (U l))) * (torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_laplacian_inv_oneFormOperator_add_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_p, δ, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, ν₀, by positivity, h0, h1,
    h2, h3, h4, h5, h6.trans_le (le_max_left _ _), lt_min h7 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ
      hcond hϱL e₀ t he₀ ht ht1 htν hbud E hE ↦ ?_⟩
  intro Q vE μ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hEr
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  refine H N K k Ω hgeom hkK hM' hN ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond (2 * K₀) _ e₀ t (by positivity) ht ht1
    htν hbud E hE (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) (by convert hQd)
    (fun v ↦ ?_) _ vE μ (by positivity) hvE hμ hμt hμδ hμν hθμ hcondμ hsmall
    (fun w x ν' ↦ norm_euclideanField_scale_lineMass_scale_mulVec_le o hgeom hϱL hsep
      (fun l ↦ ρ (φ (U l))) ha.le hμ.le w x ν') hEr
  have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U ε
    hε (hεK.trans (min_le_right _ _)) hU v
  have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₀ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
    rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
  have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
  have k3 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

/-- **The first two inequalities of CMP 99b (3.42) for every uniformly averaging frame family with
the part of the operator split into an averaged part `E` and a local part `E_loc`, GENERIC in the
matrix of the `1`-form averages** (the ROUTE FIX of ruling 748; REDUCTION on named premises on Q and
E; BY SETTING at the instance; REDUCTION on (a'_E) for the averaged part only: the premises of
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` with `E + E_loc` in the place
of `E` (the block Schur bound `𝒩_ν(S (E + E_loc) S) ≤ e₀`, the lower bound, `T = G⁻¹ + E + E_loc`),
the row-to-cell bound (a') asked of the averaged part `E` only (the print's `Δ'_π`, (3.120)), the
local part `E_loc` (the print's `Δ'(U)` of (3.10)) vanishing between bonds whose corners are at
layer distance more than `R` and with row sums `∑_{b'} ‖E_loc(b, b')‖ ℓ(b')² ≤ e` (EXPECTED for
the print's `Δ'(U)`: `R = 2 d + 2` by `layerDist_layerCorner_le`, `e ≤ c(d, G) (κ₀ + κ₀²) L²`; the
bridge from the curvature row (HessianCurvatureRow) to `‖E_loc(b, b')‖` owed), and the smallness
`c_p κ_{μ/4} (d L² Cρ ε e^{(μ/4)(2 d + 2)} + |κ| e e^{(μ/4) R}) ≤ 1/2`; the constants are those
of that theorem (the same choice), and so are the bounds (`IsUnit T`, value, covariant gradient),
with `v_E` the constant of (a') of `E` only
(`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local`). AGAINST THE PRINT, FIRST: T.
Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states (3.42) (p. 397) for `G` on a domain `Ω₀`
with Dirichlet conditions on `Ω₀ᶜ`, here the torus; the plaquettes only, in the place of (3.35). -/
theorem IsUniformAveragingFrame.exists_pointwise_inv_add_le_local [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
    0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ K₃ mQ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E Eloc : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * (E + Eloc) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      ∀ Qd : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ mQ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a + (E + Eloc).submatrix Subtype.val Subtype.val) *ᵥ v))) →
      ∀ vQ vE μ : ℝ, 0 ≤ vQ → 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        (E + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨Bs, δ', ϱ₀, δ₀, εs, ν₀, hBs, hδ', hδ₀, hεs, HS⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landau_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨Bs * Real.exp (2 * Fintype.card ι * δ'), δ', c_g, c_K, lam, lamK, max (max ϱK ϱ₀) ϱ₁,
    min (min εK ε₁) (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity, hδ', h1, h3, h4, h5,
    h6.trans_le ((le_max_left _ _).trans (le_max_left _ _)), by positivity,
    fun N K _ k Ω hgeom hkK hM' hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E Eloc hE Rl e he hsupp hrow Qd hQd ↦ ?_⟩
  intro Q hK3 vQ vE μ hvQ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hQr hEr T F₀
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱK : ϱK ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε1 : ε ≤ εK := hεK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₁ := hεK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : Cρ * ε ≤ εs := by
    have h := (le_div_iff₀ (by linarith only [hCρ] : (0 : ℝ) < Cρ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hε]
  have hε4 : C₀ * ε ≤ δ₀ := by
    have h := (le_div_iff₀ (by linarith only [hC₀] : (0 : ℝ) < C₀ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h, hε]
  have hfr := hΦ N K k Ω hgeom hkK hM' (hsep' hϱ₁) o ho ho' F hF U ε hε hε2 hU
  have HL := H N K k Ω hgeom hkK hM' ϱ hϱK hsep o ho ho' F hF U ε hε hε1 hU ν hν hνl hνK hθ hcond
    univ (fun _ _ ↦ mem_univ _)
  have hPr := (blockSchurNorm_landauProjection_le_of_le hgeom univ hν.le HL.1 HL.2.2.1
    HL.2.2.2).1
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l))) Q Qd a hQd
    (by convert hPr) (E + Eloc) hE
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (fun l ↦ ρ (φ (U l))) Q Qd a (E + Eloc)
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le hK3 hK₃ hId
  have hϱ1 : 1 < ϱ := h6.trans_le hϱK
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have hK : (0 : ℝ) < K₃⁻¹ := inv_pos.2 hK₃
  have hTu := (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le hB hK hgeom hadj
    (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud).1
  rw [hId] at hTu
  refine ⟨hTu, fun c hc f hf M₀ hM x ν' ↦ ?_⟩
  have hvol : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact (Nat.mul_le_mul hN (Nat.pow_le_pow_right (by omega) hkK)).trans_eq (mul_comm _ _)
  have hG : ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g) x‖ ≤
          Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m := by
    intro c' hc' g m hg hm x
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
    have hS := HS (towerSize L N K) k Ω hgeom hvol (hsep' hϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
      (fun c x ↦ Φ N K F U (layer k Ω c) x) (C₀ * ε) hfr.1 (mul_nonneg hC₀ hε) hε4 hfr.2
      (Cρ * ε) (mul_nonneg hCρ hε) hε3 hU' c' hc' g m hg hm x
    have hx := exp_neg_mul_infLayerDist_cellSites_le hgeom hc' hδ'.le x
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le
    refine ⟨hS.1.trans ?_, fun μ ↦ (hS.2 μ).trans ?_⟩
    · calc _ ≤ Bs * layerScale L k Ω x ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
    · calc _ ≤ Bs * layerScale L k Ω x * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν :=
    (layerSumConst_pos _ _ (by omega) hν).le
  have hJ := fun c c' ↦ blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.2.2.2 c c'
  have hBl := fun y c (_ : layerCorner L k Ω y = y) (_ : layerCorner L k Ω c = c) ↦
    blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.1 y c
  have hfin := norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local hgeom
    hadj
    hϱ1 hsep (mul_nonneg hCρ hε) hU' hfr.1.norm_le ha.le
    (hfr.2.isUnit_multiscaleOperator hgeom ha.le hγ) ((Matrix.isUnit_iff_isUnit_det _).1 hTu)
    (C := 2 / K₃⁻¹) (by positivity) (fun F' hF' D₀ f' g' hf' hg' ↦ by
      have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hK hgeom hadj
        (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hF' hf' hg'
      rw [hId] at h
      exact h) (by positivity) hG hvQ hvE hμ hμt hQr hEr he hsupp hrow (mul_nonneg h3 hκν)
    (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν) hJ hBl (by linarith only [hμν])
    (by linarith only [hμν]) hμδ hθμ hcondμ hsmall hc hf hM x ν'
  exact hfin

/-- **The first two inequalities of CMP 99b (3.42) for every uniformly averaging frame family at the
covariant line sums, the part split into an averaged part `E` and a local part `E_loc`** (the
instance of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local` at the covariant line sums
`levelLineSumMatrix`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15), exactly as
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette`; BY SETTING at
the instance; REDUCTION on (a'_E) for the averaged part only; the premises on `E` and `E_loc` named;
the ROUTE FIX of ruling 748; AGAINST THE PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet
conditions, T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, the plaquettes only in the place of
(3.35)). -/
theorem IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 < K₃ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E Eloc : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * (E + Eloc) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        (E + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_pointwise_inv_add_le_local hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_p, δ, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, ν₀, by positivity, h0, h1,
    h2, h3, h4, h5, h6.trans_le (le_max_left _ _), lt_min h7 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ
      hcond hϱL e₀ t he₀ ht ht1 htν hbud E Eloc hE Rl e he hsupp hrow ↦ ?_⟩
  intro Q vE μ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hEr
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  refine H N K k Ω hgeom hkK hM' hN ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond (2 * K₀) _ e₀ t (by positivity) ht ht1
    htν hbud E Eloc hE Rl e he hsupp hrow
    (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) (by convert hQd)
    (fun v ↦ ?_) _ vE μ (by positivity) hvE hμ hμt hμδ hμν hθμ hcondμ hsmall
    (fun w x ν' ↦ norm_euclideanField_scale_lineMass_scale_mulVec_le o hgeom hϱL hsep
      (fun l ↦ ρ (φ (U l))) ha.le hμ.le w x ν') hEr
  have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U ε
    hε (hεK.trans (min_le_right _ _)) hU v
  have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le (E + Eloc) v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₀ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
    rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
  have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
  have k3 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

/-- **The value, covariant gradient and `Δ_U G` inequalities of CMP 99b (3.42) (its entries 1, 2 and
4) for every uniformly averaging frame family on the FIXED ROUTE, the part split into an averaged
part `E` and a local part `E_loc`, GENERIC in the matrix of the `1`-form averages** (the print
states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it does not
hold for `G`, `G₁` (Theorem 3.12, p. 423): the `Δ_U G` bound goes beyond the print at every
`E + E_loc ≠ 0`, ruling 756; the ROUTE FIX of ruling 748;
REDUCTION on named premises on Q and E; BY SETTING at the instance; REDUCTION on (a'_E) for the
averaged part only; AGAINST THE PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399,
states (3.42) (p. 397) for `G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, here the torus;
the plaquettes only, in the place of (3.35); the third printed entry `|G ∇_U* J|` not included):
the constants, hypotheses and regime of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`
(the same choice, the same premises on `E` and `E_loc`), its bounds (`IsUnit T`, value, covariant
gradient) and `‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4) D}`, `Δ₁(U) = ½ curlᴴ curl + D Dᴴ` at
`ρ ∘ φ ∘ U`, `F₄ = 1 + √d (2 K₃) e^{2 d t} (v_Q + p_μ + v_E) κ_{μ/2} L^{(d+2)/2} + |κ| e e^{(μ/4)
R} 2 c_p κ_{μ/4} F₀` (no scale factor; the local part enters through the value bound:
`norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local` at the frame's data).
COLLAPSE owed: `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local` is its first
conjuncts. -/
theorem IsUniformAveragingFrame.exists_laplacian_inv_add_le_local [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
    0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ K₃ mQ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E Eloc : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * (E + Eloc) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      ∀ Qd : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ mQ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a + (E + Eloc).submatrix Subtype.val Subtype.val) *ᵥ v))) →
      ∀ vQ vE μ : ℝ, 0 ≤ vQ → 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vQ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        (E + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (vQ + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let F₄ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (vQ +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l)))) +
          torusDiffMatrix (fun l ↦ ρ (φ (U l))) * (torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨Bs, δ', ϱ₀, δ₀, εs, ν₀, hBs, hδ', hδ₀, hεs, HS⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landau_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨Bs * Real.exp (2 * Fintype.card ι * δ'), δ', c_g, c_K, lam, lamK, max (max ϱK ϱ₀) ϱ₁,
    min (min εK ε₁) (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity, hδ', h1, h3, h4, h5,
    h6.trans_le ((le_max_left _ _).trans (le_max_left _ _)), by positivity,
    fun N K _ k Ω hgeom hkK hM' hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E Eloc hE Rl e he hsupp hrow Qd hQd ↦ ?_⟩
  intro Q hK3 vQ vE μ hvQ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hQr hEr T F₀ F₄
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱK : ϱK ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε1 : ε ≤ εK := hεK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₁ := hεK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : Cρ * ε ≤ εs := by
    have h := (le_div_iff₀ (by linarith only [hCρ] : (0 : ℝ) < Cρ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hε]
  have hε4 : C₀ * ε ≤ δ₀ := by
    have h := (le_div_iff₀ (by linarith only [hC₀] : (0 : ℝ) < C₀ + 1)).1
      (hεK.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h, hε]
  have hfr := hΦ N K k Ω hgeom hkK hM' (hsep' hϱ₁) o ho ho' F hF U ε hε hε2 hU
  have HL := H N K k Ω hgeom hkK hM' ϱ hϱK hsep o ho ho' F hF U ε hε hε1 hU ν hν hνl hνK hθ hcond
    univ (fun _ _ ↦ mem_univ _)
  have hPr := (blockSchurNorm_landauProjection_le_of_le hgeom univ hν.le HL.1 HL.2.2.1
    HL.2.2.2).1
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l))) Q Qd a hQd
    (by convert hPr) (E + Eloc) hE
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (fun l ↦ ρ (φ (U l))) Q Qd a (E + Eloc)
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le hK3 hK₃ hId
  have hϱ1 : 1 < ϱ := h6.trans_le hϱK
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have hK : (0 : ℝ) < K₃⁻¹ := inv_pos.2 hK₃
  have hTu := (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le hB hK hgeom hadj
    (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud).1
  rw [hId] at hTu
  refine ⟨hTu, fun c hc f hf M₀ hM x ν' ↦ ?_⟩
  have hvol : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact (Nat.mul_le_mul hN (Nat.pow_le_pow_right (by omega) hkK)).trans_eq (mul_comm _ _)
  have hG : ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g) x‖ ≤
          Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m := by
    intro c' hc' g m hg hm x
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
    have hS := HS (towerSize L N K) k Ω hgeom hvol (hsep' hϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
      (fun c x ↦ Φ N K F U (layer k Ω c) x) (C₀ * ε) hfr.1 (mul_nonneg hC₀ hε) hε4 hfr.2
      (Cρ * ε) (mul_nonneg hCρ hε) hε3 hU' c' hc' g m hg hm x
    have hx := exp_neg_mul_infLayerDist_cellSites_le hgeom hc' hδ'.le x
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le
    refine ⟨hS.1.trans ?_, fun μ ↦ (hS.2 μ).trans ?_⟩
    · calc _ ≤ Bs * layerScale L k Ω x ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
    · calc _ ≤ Bs * layerScale L k Ω x * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν :=
    (layerSumConst_pos _ _ (by omega) hν).le
  have hJ := fun c c' ↦ blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.2.2.2 c c'
  have hBl := fun y c (_ : layerCorner L k Ω y = y) (_ : layerCorner L k Ω c = c) ↦
    blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.1 y c
  have hfin := norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local hgeom
    hadj
    hϱ1 hsep (mul_nonneg hCρ hε) hU' hfr.1.norm_le ha.le
    (hfr.2.isUnit_multiscaleOperator hgeom ha.le hγ) ((Matrix.isUnit_iff_isUnit_det _).1 hTu)
    (C := 2 / K₃⁻¹) (by positivity) (fun F' hF' D₀ f' g' hf' hg' ↦ by
      have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hK hgeom hadj
        (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hF' hf' hg'
      rw [hId] at h
      exact h) (by positivity) hG hvQ hvE hμ hμt hQr hEr he hsupp hrow (mul_nonneg h3 hκν)
    (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν) hJ hBl (by linarith only [hμν])
    (by linarith only [hμν]) hμδ hθμ hcondμ hsmall hc hf hM x ν'
  have hfin4 := norm_euclideanField_oneFormLaplacian_mulVec_inv_add_le_of_cellKernel_local
    hgeom
    hadj
    hϱ1 hsep (mul_nonneg hCρ hε) hU' hfr.1.norm_le ha.le
    (hfr.2.isUnit_multiscaleOperator hgeom ha.le hγ) ((Matrix.isUnit_iff_isUnit_det _).1 hTu)
    (C := 2 / K₃⁻¹) (by positivity) (fun F' hF' D₀ f' g' hf' hg' ↦ by
      have h := norm_star_dotProduct_inv_oneFormLaplacian_add_le hB hK hgeom hadj
        (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hF' hf' hg'
      rw [hId] at h
      exact h) (by positivity) hG hvQ hvE hμ hμt hQr hEr he hsupp hrow (mul_nonneg h3 hκν)
    (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν) hJ hBl (by linarith only [hμν])
    (by linarith only [hμν]) hμδ hθμ hcondμ hsmall hc hf hM x ν'
  exact ⟨hfin.1, hfin.2, hfin4⟩

/-- **The value, covariant gradient and `Δ_U G` inequalities of CMP 99b (3.42) (its entries 1, 2 and
4) for every uniformly averaging frame family at the covariant line sums on the FIXED ROUTE** (the
print states this entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it does
not hold for `G`, `G₁` (Theorem 3.12, p. 423): the `Δ_U G` bound goes beyond the print at every
`E + E_loc ≠ 0`, ruling 756; the instance of
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_local` at the covariant line sums
`levelLineSumMatrix`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15), exactly as
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette`; BY SETTING at the
instance; REDUCTION on (a'_E) for the averaged part only; the premises on `E` and `E_loc` named;
the ROUTE FIX of ruling 748; AGAINST THE PRINT, FIRST: the torus in the place of `Ω₀` with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, the plaquettes only in
the place of (3.35)): the bounds of that instance and `‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4)
D}` with `v_Q = 8 d a e^{2 μ (4 d L + 4)}` in `F₄`. COLLAPSE owed: the two-entry instance is its
first conjuncts. -/
theorem IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₃ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 < K₃ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E Eloc : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * (E + Eloc) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν' : ι),
        ‖euclideanField ((diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        (E + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let F₄ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l)))) +
          torusDiffMatrix (fun l ↦ ρ (φ (U l))) * (torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_laplacian_inv_add_le_local hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_p, δ, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, ν₀, by positivity, h0, h1,
    h2, h3, h4, h5, h6.trans_le (le_max_left _ _), lt_min h7 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ
      hcond hϱL e₀ t he₀ ht ht1 htν hbud E Eloc hE Rl e he hsupp hrow ↦ ?_⟩
  intro Q vE μ hvE hμ hμt hμδ hμν hθμ hcondμ hsmall hEr
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  refine H N K k Ω hgeom hkK hM' hN ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond (2 * K₀) _ e₀ t (by positivity) ht ht1
    htν hbud E Eloc hE Rl e he hsupp hrow
    (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) (by convert hQd)
    (fun v ↦ ?_) _ vE μ (by positivity) hvE hμ hμt hμδ hμν hθμ hcondμ hsmall
    (fun w x ν' ↦ norm_euclideanField_scale_lineMass_scale_mulVec_le o hgeom hϱL hsep
      (fun l ↦ ρ (φ (U l))) ha.le hμ.le w x ν') hEr
  have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U ε
    hε (hεK.trans (min_le_right _ _)) hU v
  have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le (E + Eloc) v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₀ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
    rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
  have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
  have k3 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

/-- **The smallness of the bootstrap at a small plaquette constant** (the regime-dependent premise
`c_p κ_{μ/4} d L² Cρ ε e^{(μ/4)(2 d + 2)} ≤ 1/2` of
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` and its instance at the
covariant line sums, met for `ε` small): for `c, κ, d, L₂, Cρ ≥ 0` and
`0 ≤ ε ≤ 1 / (2 (c κ (d L₂ Cρ e^x) + 1))`, `c κ (d L₂ (Cρ ε) e^x) ≤ 1/2`. -/
theorem bootstrapSmallness_le_of_le {c κ d L₂ Cρ x ε : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hd : 0 ≤ d) (hL₂ : 0 ≤ L₂) (hCρ : 0 ≤ Cρ) (hε : 0 ≤ ε)
    (hεS : ε ≤ 1 / (2 * (c * κ * (d * L₂ * Cρ * Real.exp x) + 1))) :
    c * κ * (d * L₂ * (Cρ * ε) * Real.exp x) ≤ 1 / 2 := by
  have hX : 0 ≤ c * κ * (d * L₂ * Cρ * Real.exp x) := by positivity
  have e : c * κ * (d * L₂ * (Cρ * ε) * Real.exp x) = c * κ * (d * L₂ * Cρ * Real.exp x) * ε := by
    ring
  rw [e]
  generalize c * κ * (d * L₂ * Cρ * Real.exp x) = X at hX hεS ⊢
  have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (X + 1))).1 hεS
  nlinarith [mul_nonneg hX hε]

/-- **The smallness of the bootstrap at a small plaquette constant and a small local part** (the
regime-dependent premise `c_p κ_{μ/4} (d L² Cρ ε e^{(μ/4)(2 d + 2)} + |κ| e e^{(μ/4) R}) ≤ 1/2`
of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local` and its instance at the covariant
line sums, met for `ε` and `e` small and `R ≤ 2 d + 2`): for `c, κ, d, L₂, Cρ, m ≥ 0`, `y ≤ x`,
`0 ≤ ε ≤ 1 / (4 (c κ (d L₂ Cρ e^x) + 1))` and `0 ≤ e ≤ 1 / (4 (c κ (m e^x) + 1))`,
`c κ (d L₂ (Cρ ε) e^x + m e e^y) ≤ 1/2` (each part at most `1/4`). -/
theorem bootstrapSmallness_local_le_of_le {c κ d L₂ Cρ x m y ε e : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hd : 0 ≤ d) (hL₂ : 0 ≤ L₂) (hCρ : 0 ≤ Cρ) (hm : 0 ≤ m) (hy : y ≤ x) (hε : 0 ≤ ε)
    (he : 0 ≤ e) (hεS : ε ≤ 1 / (4 * (c * κ * (d * L₂ * Cρ * Real.exp x) + 1)))
    (heS : e ≤ 1 / (4 * (c * κ * (m * Real.exp x) + 1))) :
    c * κ * (d * L₂ * (Cρ * ε) * Real.exp x + m * e * Real.exp y) ≤ 1 / 2 := by
  have hX : 0 ≤ c * κ * (d * L₂ * Cρ * Real.exp x) := by positivity
  have hY : 0 ≤ c * κ * (m * Real.exp x) := by positivity
  have hey := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy)
    (by positivity : (0 : ℝ) ≤ c * κ * (m * e))
  have e1 : c * κ * (d * L₂ * (Cρ * ε) * Real.exp x + m * e * Real.exp y) =
      c * κ * (d * L₂ * Cρ * Real.exp x) * ε + c * κ * (m * e) * Real.exp y := by ring
  have e2 : c * κ * (m * e) * Real.exp x = c * κ * (m * Real.exp x) * e := by ring
  rw [e1]
  rw [e2] at hey
  generalize c * κ * (d * L₂ * Cρ * Real.exp x) = X at hX hεS ⊢
  generalize c * κ * (m * Real.exp x) = Y at hY heS hey
  generalize c * κ * (m * e) * Real.exp y = Z at hey ⊢
  have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (X + 1))).1 hεS
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Y + 1))).1 heS
  nlinarith [mul_nonneg hX hε, mul_nonneg hY he]

/-- **The rate conditions of the bootstrap at a large separation** (the regime-dependent premises
`(d/2 + 1) θ ≤ μ/4` and `2 d log L ≤ (μ/4)/2 (ϱ - 1)`, `θ = log L / (ϱ - 1)`, of
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` and its instance at the
covariant line sums, met for `ϱ` large): for `d ≥ 1`, `L > 1`, `μ > 0` and
`ϱ ≥ 1 + 16 d log L / μ` (`16 d θ ≤ μ`, and `d/2 + 1 ≤ 4 d`). -/
theorem Multiscale.bootstrap_rate_conditions_of_one_add_le {d : ℕ} (hd : 1 ≤ d) {L μ ϱ : ℝ}
    (hL : 1 < L) (hμ : 0 < μ) (hϱ : 1 + 16 * d * Real.log L / μ ≤ ϱ) :
    ((d : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
      2 * d * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) := by
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 16 * (d : ℝ) * Real.log L / μ := by positivity
  have hϱ1 : 0 < ϱ - 1 := by linarith
  have h1 : 16 * d * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 (by linarith)
  refine ⟨?_, by linarith⟩
  rw [mul_div_assoc', div_le_iff₀ hϱ1]
  nlinarith [mul_nonneg (sub_nonneg.2 hd') hlog.le]

/-- **The row-to-cell bound (a') of a matrix with one diagonal entry** (the premise on `E` of
`IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le` and its instance at the
covariant line sums, for a perturbation on one bond): for `D = diagonal (Pi.single b₀ c)` on the
`1`-forms of the torus, every `C ≥ ‖c‖ ℓ(x₀)^{d/2}` (`x₀` the site of `b₀`), every `w`, every bond
`(x, ν')` and every rate `μ`, `‖(D w)(x, ν')‖ ≤ C ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖` (`y` the
corner of `x`, `w_z` the restriction of `w` to the cell of `z`): the row vanishes off the bond of
`b₀`, and at it the corner term `z = y` has weight one. -/
theorem Multiscale.norm_euclideanField_diagonal_single_mulVec_le {n k : ℕ} [NeZero n]
    {Ω : ℕ → Finset (ι → ZMod n)} (hL : 0 < L) (μ : ℝ) (b₀ : ((ι → ZMod n) × ι) × κ) (c : ℂ)
    {C : ℝ} (hC : ‖c‖ * √(layerScale L k Ω b₀.1.1 ^ Fintype.card ι) ≤ C)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (diagonal (Pi.single b₀ c) *ᵥ w) (x, ν')‖ ≤
      C * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
            layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) := by
  have hrow : ∀ i : κ, (diagonal (Pi.single b₀ c) *ᵥ w) ((x, ν'), i) =
      (Pi.single b₀ c : ((ι → ZMod n) × ι) × κ → ℂ) ((x, ν'), i) * w ((x, ν'), i) :=
    fun i ↦ mulVec_diagonal _ _ _
  have hsum : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖euclideanField v (x, ν')‖ ≤ ∑ i, ‖v ((x, ν'), i)‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ ↦ norm_nonneg _,
      sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _⟩
  have hS : 0 ≤ ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
        √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
          layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) :=
    sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg c) (Real.sqrt_nonneg _)).trans hC
  by_cases hb : (x, ν') = b₀.1
  · have hx : x = b₀.1.1 := congrArg Prod.fst hb
    have hb' : ((x, ν'), b₀.2) = b₀ := Prod.ext hb rfl
    have hℓ : 0 < √(layerScale L k Ω x ^ Fintype.card ι) :=
      Real.sqrt_pos.2 (pow_pos (layerScale_pos hL x) _)
    have hz : ∀ i, i ≠ b₀.2 → ‖(diagonal (Pi.single b₀ c) *ᵥ w) ((x, ν'), i)‖ = 0 :=
      fun i hi ↦ by
        have hne : ((x, ν'), i) ≠ b₀ := fun h ↦ hi (congrArg Prod.snd h)
        rw [hrow, Pi.single_eq_of_ne hne, zero_mul, norm_zero]
    have h1 : ‖euclideanField (diagonal (Pi.single b₀ c) *ᵥ w) (x, ν')‖ ≤ ‖c‖ * ‖w b₀‖ := by
      refine (hsum _).trans_eq ?_
      rw [Fintype.sum_eq_single b₀.2 hz, hrow, hb', Pi.single_eq_same, norm_mul]
    have hmem : b₀ ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
        layerCorner L k Ω b.1.1 = layerCorner L k Ω x) := by
      rw [mem_filter, hx]
      exact ⟨mem_univ _, rfl⟩
    have h2 : ‖w b₀‖ ≤ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
        layerCorner L k Ω b.1.1 = layerCorner L k Ω x), ‖w b‖ ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt
        (single_le_sum (f := fun b ↦ ‖w b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem))
    have h3 : Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (layerCorner L k Ω x))) *
        √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
          layerCorner L k Ω b.1.1 = layerCorner L k Ω x), ‖w b‖ ^ 2) ≤
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
            layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) :=
      single_le_sum (f := fun z ↦ Real.exp (-(μ * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (layerCorner L k Ω x) z)) * √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
          layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2))
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (mem_univ _)
    rw [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, one_mul] at h3
    have hc1 : ‖c‖ ≤ C * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
      rw [le_mul_inv_iff₀ hℓ, hx]
      exact hC
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg c))).trans
      (mul_le_mul_of_nonneg_right hc1 hS)
  · refine ((hsum _).trans_eq (sum_eq_zero fun i _ ↦ ?_)).trans
      (mul_nonneg (mul_nonneg hC0 (inv_nonneg.2 (Real.sqrt_nonneg _))) hS)
    have hne : ((x, ν'), i) ≠ b₀ := fun h ↦ hb (congrArg Prod.fst h)
    rw [hrow, Pi.single_eq_of_ne hne, zero_mul, norm_zero]

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.blockNorm_le_mul_exp_of_blockSchurNorm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_le_mul_exp_of_blockSchurNorm_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette

/-- info:
'LatticeGauge.bootstrapSmallness_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.bootstrapSmallness_le_of_le

/-- info:
'LatticeGauge.bootstrapSmallness_local_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.bootstrapSmallness_local_le_of_le

/-- info:
'LatticeGauge.Multiscale.bootstrap_rate_conditions_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.bootstrap_rate_conditions_of_one_add_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_diagonal_single_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_diagonal_single_mulVec_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_oneFormOperator_add_le_of_plaquette

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_add_le_local

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_add_le_local

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette
