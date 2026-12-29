/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorBackground
public import GibbsMeasure.Mathlib.Analysis.Matrix.SingletonBlock

/-!
# The Landau projection and the `1`-form Green function for uniformly averaging frames

The block bounds of rs17 §25 for the Landau projection (`MultiscaleBlockGreen.lean`) and the
background Green decay of the `1`-form operator (`MultiscaleOneFormOperatorBackground.lean`) are
stated there at the covariant model of the averages (`layerCellSumMatrix`). This file states them
for the kernel `cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)` of every uniformly
averaging frame family `Φ` (`IsUniformAveragingFrame`; the abstract form of the average of gauge
transformations of T. Bałaban, CMP 99 (1985), 389, (3.19), whose instance for the leaf's tower is
the package `eventually_exists_nonneg_isUniformAveragingFrame_extended`), on the tori
`(ℤ/L^K N)^ι` of the frame:

* `Multiscale.blockNorm_scaled_le_of_norm_apply_mul_le`: entry decay of a coarse matrix `K` gives
  block decay of `ℓ^{(d+4)/2} K ℓ^{(d+4)/2}` with the factor `m²` of the colours;
* `IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`: rs17 (25.5) (the four block Schur
  bounds of `B`, `U`, `Z`, `J`) at the kernel of the frame, constants fixed before the rate, the
  separation, the volume, the depth, the domains, the field and `S`;
* `Multiscale.exists_rate_of_one_add_le`: an admissible rate `ν = min λ λ_K / 4` at every
  separation `ϱ ≥ 1 + 16 d log L / min λ λ_K`;
* `IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le`: rs17 (25.7)
  (`𝒩_ν(S P S) ≤ b₀² j₀`, `𝒩_ν(R) ≤ 1 + z₀² j₀`) at the kernel of the frame;
* `IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le`: the block Schur bound
  `m₀ + p₀ + e₀` of the mass part of the `1`-form operator with the frame's `Q'` (the `1`-form
  averages still the covariant line sums at the represented field; the part `E` a binder whose
  bound is a premise);
* `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le` (REDUCTION, the
  premise named first the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` of the operator of
  record): invertibility and the background Green decay `2 K₃ e^{2 d t} e^{-t D}` of the `1`-form
  operator with the frame's `Q'`, uniformly.

## References

* rs17 `solution-r7.md`, §25.1-25.2, (25.1)-(25.7).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389.
-/

@[expose] public section

open Real Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **Entry decay of a coarse matrix gives block decay of its scaled form**: if a matrix `K` on the
coarse indices has `‖K(i, j)‖ ℓ(i)^{(d+4)/2} ℓ(j)^{(d+4)/2} ≤ B₀ e^{-β D(i, j)}`, `B₀ ≥ 0`, then
`J = ℓ^{(d+4)/2} K ℓ^{(d+4)/2}` has `|J|(c, c') ≤ m² B₀ e^{-β D(c, c')}` between the corners `c`,
`c'`, `m` the number of colours (a block has at most `m` rows and `m` columns). -/
theorem Multiscale.blockNorm_scaled_le_of_norm_apply_mul_le {n : ℕ} [NeZero n] {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
    (K : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ)
    (D : (ι → ZMod n) → (ι → ZMod n) → ℝ) {B₀ β : ℝ} (hB₀ : 0 ≤ B₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ,
      ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(β * D i.1.1 j.1.1)))
    (c c' : ι → ZMod n) :
    blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) * K *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
      (Fintype.card κ : ℝ) ^ 2 * B₀ * Real.exp (-(β * D c c')) := by
  have hcard (y : ι → ZMod n) :
      #(univ.filter fun i : CornerIndex L k Ω S κ ↦ i.1.1 = y) ≤ Fintype.card κ := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun i ↦ i.1.2) (fun _ _ ↦ mem_univ _) fun i hi j hj hij ↦ ?_
    have hi' : i.1.1 = y := (mem_filter.1 hi).2
    have hj' : j.1.1 = y := (mem_filter.1 hj).2
    exact Subtype.ext (Prod.ext (hi'.trans hj'.symm) hij)
  have he (i j : CornerIndex L k Ω S κ) :
      ‖(diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) * K *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) i j‖ =
        ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) := by
    rw [mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have hE : 0 ≤ B₀ * Real.exp (-(β * D c c')) := mul_nonneg hB₀ (Real.exp_pos _).le
  refine (l2_blockNorm_le_sum_norm _ _ _ c c').trans ?_
  calc ∑ i ∈ univ.filter (fun i : CornerIndex L k Ω S κ ↦ i.1.1 = c),
        ∑ j ∈ univ.filter (fun j : CornerIndex L k Ω S κ ↦ j.1.1 = c'),
          ‖(diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) * K *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) i j‖
      ≤ ∑ i ∈ univ.filter (fun i : CornerIndex L k Ω S κ ↦ i.1.1 = c),
        ∑ j ∈ univ.filter (fun j : CornerIndex L k Ω S κ ↦ j.1.1 = c'),
          B₀ * Real.exp (-(β * D c c')) := by
        refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
        rw [he, ← (mem_filter.1 hi).2, ← (mem_filter.1 hj).2]
        exact hK i j
    _ = (#(univ.filter fun i : CornerIndex L k Ω S κ ↦ i.1.1 = c) : ℝ) *
          (#(univ.filter fun j : CornerIndex L k Ω S κ ↦ j.1.1 = c') : ℝ) *
          (B₀ * Real.exp (-(β * D c c'))) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ (Fintype.card κ : ℝ) * (Fintype.card κ : ℝ) * (B₀ * Real.exp (-(β * D c c'))) := by
        gcongr
        · exact_mod_cast hcard c
        · exact_mod_cast hcard c'
    _ = (Fintype.card κ : ℝ) ^ 2 * B₀ * Real.exp (-(β * D c c')) := by ring

/-- **The block Schur bounds of rs17 (25.5) for every uniformly averaging frame family** (the
abstract form of `Multiscale.exists_blockSchurNorm_landau_le` with the averaging `Q'` the kernel of
a frame, `cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)`; the norms are block `ℓ²`
norms, not those of T. Bałaban, CMP 99 (1985), 389, (3.42)-(3.47)): if `Φ` is uniformly averaging at
`(M', a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for
`L ≥ 2`, `a > 0` there are constants `c_g, c₀, c_K ≥ 0`, rates `λ, λ_K > 0`, a separation `ϱK > 1`
and a smallness `εK > 0` such that on every torus with `M' ≤ L N`, for every geometry separated by
some `ϱ ≥ ϱK`, axial order, contour choice and field whose plaquettes are within `ε ℓ(p)^{-2}` of
`1` (read through `φ`), `ε ≤ εK`, for every rate `ν > 0` with `4 ν ≤ λ`, `4 ν ≤ λ_K`,
`θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`, and every union of cells `S`:
`𝒩_ν(B) ≤ c_g L κ_ν`, `𝒩_ν(U) ≤ c_g L κ_ν`, `𝒩_ν(Z) ≤ c₀ L κ_ν`, `𝒩_ν(J) ≤ c_K κ_ν`,
`κ_ν = layerSumConst d L ν`, for the represented field `ρ ∘ φ ∘ U` (`B`, `U`, `Z`, `J` the
normalised operators of rs17 (25.4), as in the covariant statement). The frame's averaging kernel
has contraction blocks (`blockNorm_averageOn_cellKernelMatrix_le`) and the frame's kernel is an
averaging of the cells, so the generic bounds
`blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'`,
`blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le`,
`blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le'` apply; the bound of `J` is read from the
frame's coarse-inverse entry decay
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` by
`Multiscale.blockNorm_scaled_le_of_norm_apply_mul_le` (`c_K = m² B₀`, `m` the number of colours;
the covariant statement has no colour factor). -/
theorem IsUniformAveragingFrame.exists_blockSchurNorm_landau_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_g c₀ c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c₀ ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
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
      ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val *
            (multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *
            (averageOn S L k Ω Q)ᴴ *
            diagonal fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
        c_g * L * layerSumConst (Fintype.card ι) L ν ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
            (torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val *
            (multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹) : ℝ) ≤
        c_g * L * layerSumConst (Fintype.card ι) L ν ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          ((multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
            diagonal fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
        c₀ * L * layerSumConst (Fintype.card ι) L ν ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) : ℝ) ≤
        c_K * layerSumConst (Fintype.card ι) L ν := by
  obtain ⟨B₀, β, ϱJ, ε₂, hB₀, hβ, hε₂, hJ⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hK0 : 0 ≤ (Fintype.card κ : ℝ) ^ 2 * B₀ := mul_nonneg (sq_nonneg _) hB₀
  refine ⟨Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ,
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) / γ, (Fintype.card κ : ℝ) ^ 2 * B₀, ε, β,
    max (max ϱ₁ ϱJ) 2, min ε₁ ε₂, by positivity, by positivity, hK0, hε, hβ,
    lt_of_lt_of_le one_lt_two (le_max_right _ _), lt_min hε₁ hε₂,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε' hε' hε'K hU ν hν hνl hνK hθ hcond
      S hS ↦ ?_⟩
  intro Q
  have hϱ1 : 1 < ϱ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hϱ)
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hfr := hΦ N K k Ω hgeom hkK hM'
    (hsep' ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ))) o ho ho' F hF U ε' hε'
    (hε'K.trans (min_le_left _ _)) hU
  have hP : ∀ c, blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
      (fun x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
      (averageOn S L k Ω Q) c c ≤ Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) :=
    fun c ↦ blockNorm_averageOn_cellKernelMatrix_le hgeom hfr.1.norm_le S c c
  have hJe := (hJ N K k Ω hgeom hkK hM'
    (hsep' ((le_max_right _ _).trans ((le_max_left _ _).trans hϱ))) o ho ho' F hF U ε' hε'
    (hε'K.trans (min_le_right _ _)) hU S hS).2
  refine ⟨blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le' hgeom ha.le hγ
      hfr.2 S hP hε.le hε1 hs hϱ1 hsep hν hνl hθ hcond,
    blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le hgeom ha.le hγ hfr.2 S hε.le
      hε1 hs hϱ1 hsep hν hνl hθ hcond,
    blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le' hgeom ha.le hγ hfr.2 S hP hε.le hs hϱ1
      hsep hν hνl hθ hcond,
    blockSchurNorm_expWeight_layerDist_le hgeom hϱ1 hsep hν (by linarith) hcond hK0
      (fun i ↦ i.2.1) (fun i ↦ i.2.1) fun c c' _ _ ↦
        blockNorm_scaled_le_of_norm_apply_mul_le _ _ hB₀ hJe c c'⟩

/-- **An admissible rate at every large separation** (the conditions on the rate `ν` in
`IsUniformAveragingFrame.exists_blockSchurNorm_landau_le` and the frame forms after it): for
`d ≥ 1`, `L > 1`, rates `λ, λ_K > 0` and a separation `ϱ ≥ 1 + 16 d log L / min λ λ_K`, the rate
`ν = min λ λ_K / 4` has `ν > 0`, `4 ν ≤ λ`, `4 ν ≤ λ_K`, `log L / (ϱ - 1) ≤ ν` and the counting
condition `2 d log L ≤ (ν / 2) (ϱ - 1)`. -/
theorem Multiscale.exists_rate_of_one_add_le {d : ℕ} (hd : 1 ≤ d) {L lam lamK ϱ : ℝ} (hL : 1 < L)
    (hlam : 0 < lam) (hlamK : 0 < lamK) (hϱ : 1 + 16 * d * Real.log L / min lam lamK ≤ ϱ) :
    ∃ ν : ℝ, 0 < ν ∧ 4 * ν ≤ lam ∧ 4 * ν ≤ lamK ∧ Real.log L / (ϱ - 1) ≤ ν ∧
      2 * d * Real.log L ≤ ν / 2 * (ϱ - 1) := by
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 16 * d * Real.log L ≤ (ϱ - 1) * min lam lamK :=
    (div_le_iff₀ hm).1 (by linarith)
  have hpos : 0 < 16 * (d : ℝ) * Real.log L := by positivity
  have hϱ1 : 0 < ϱ - 1 := by
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hm.le]
  have hdl : Real.log L ≤ d * Real.log L := by nlinarith
  refine ⟨min lam lamK / 4, by positivity, by linarith [min_le_left lam lamK],
    by linarith [min_le_right lam lamK], ?_, ?_⟩
  · rw [div_le_iff₀ hϱ1]
    nlinarith
  · nlinarith

/-- **The actual nonlocal projection term for every uniformly averaging frame family** (rs17 (25.7)
at the kernel of a frame; the abstract form of
`Multiscale.exists_blockSchurNorm_landauProjection_le`):
with the constants of `IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`, under its
hypotheses, `𝒩_ν(S P S) ≤ p₀ = b₀² j₀` for `P = d₀ (I - R) d₀*` and `𝒩_ν(R) ≤ r₀ = 1 + z₀² j₀`,
`b₀ = c_g L κ_ν`, `z₀ = c₀ L κ_ν`, `j₀ = c_K κ_ν`, `R` the Landau projection of the kernel of the
frame at the represented field and `S` the scale of the base site of a bond
(`blockSchurNorm_landauProjection_le_of_le`); no locality of `R` is assumed. -/
theorem IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_g c₀ c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c₀ ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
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
      ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val *
            (1 - multiscaleLandauProjection S L k Ω (fun l ↦ ρ (φ (U l))) Q a) *
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
                (ι → ZMod (towerSize L N K)) × κ))ᴴ *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (fun x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (multiscaleLandauProjection S L k Ω (fun l ↦ ρ (φ (U l))) Q a) : ℝ) ≤
        1 + (c₀ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landau_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      S hS ↦ ?_⟩
  intro Q
  have h := H N K k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
    S hS
  exact blockSchurNorm_landauProjection_le_of_le hgeom S hν.le h.1 h.2.2.1 h.2.2.2

attribute [local instance] instDecidableEqLevelBondRows

/-- **The block Schur norm of the mass part of the `1`-form operator for every uniformly averaging
frame family** (the abstract form of `Multiscale.exists_blockSchurNorm_scale_oneFormMass_le` with
the averaging `Q'` the kernel of a frame; AGAINST THE PRINT'S SETTING, FIRST: the print's operator
is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here
the torus; the `1`-form averages are the covariant line sums `levelLineSumMatrix` at the represented
field, ANOTHER OBJECT than the print's (3.15); the part `E` is a binder whose block Schur bound
`𝒩_ν(S E S) ≤ e₀` is a PREMISE; NO PRINTED COUNTERPART: the print bounds the perturbation `Δ'_π` in
(3.131), p. 422): with the constants `c_g, c_K, λ, λ_K, ϱK, εK` of
`IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le`, under its hypotheses and
`4 d L ≤ ϱ`, the mass part `M = Qᴴ W Q - X (1 - R) Xᴴ + E` (`Q` the line sums of the bonds of the
levels at the represented field `ρ ∘ φ ∘ U`, `R` the Landau projection of the kernel of the frame at
the coupling `a`) has `𝒩_ν(S M S) ≤ m₀ + p₀ + e₀`, `m₀ = a y₀²`
(`blockSchurNorm_scale_lineMass_scale_le`) and `p₀ = (c_g L κ_ν)² c_K κ_ν`, `S` the scale of the
base site (`blockSchurNorm_scale_oneFormMass_le_of_le`). -/
theorem IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_g c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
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
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e₀ : ℝ),
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            ((levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))))ᴴ *
                diagonal (fun r : LevelBond univ L k Ω × κ ↦
                  ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
                levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) -
              (torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
                  (ι → ZMod (towerSize L N K)) × κ) *
              (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) *
              ((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
                  (ι → ZMod (towerSize L N K)) × κ))ᴴ + E) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
            (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
              (c_K * layerSumConst (Fintype.card ι) L ν) + e₀ := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landauProjection_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond hϱL
      E e₀ hE ↦ ?_⟩
  intro Q
  have hP := (H N K k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
    univ (fun _ _ ↦ mem_univ _)).1
  exact blockSchurNorm_scale_oneFormMass_le_of_le o hgeom hϱL hsep _ _ ha.le hν.le
    (by convert hP) E hE


/-- **Statement 4 on the operator of record for every uniformly averaging frame family, GENERIC in
the matrix of the `1`-form averages** (REDUCTION; the premises on `Qd` named first: the line-mass
bound (a) `𝒩_ν(S Qdᴴ W Qd S) ≤ m_Q` and the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩`;
RV342 F5; the print's `Q_j(U)` of (3.15) is to be plugged in at Stage B3; AGAINST THE PRINT,
FIRST: the torus in the place of `Ω₀` with Dirichlet conditions, CMP 99 (1985), 389, p. 417; the
part `E` a binder with `𝒩_ν(S E S) ≤ e₀`; the plaquettes only; NO PRINTED COUNTERPART: toward
Theorem 3.12, p. 423, (3.133), p. 422): the constants `c_g, c_K, λ, λ_K, ϱK, εK` of
`IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le` are chosen first; then under
the budget `2 d e t² + 4 d L² Cρ ε t + t c_ν (m_Q + p₀ + e₀) ≤ K₃⁻¹ / 4` the operator `G⁻¹ + E`
with the averages `Qd` is invertible and the blocks of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of
the corners `y`, `z` are at most `2 K₃ e^{2 d t} e^{-t D(y, z)}`
(`blockSchurNorm_scale_oneFormMass_le_of_lineMass_le`,
`isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le`). The covariant line sums
are the instance
`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_g c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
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
            (mQ +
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
            Qd a +
            E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a +
            E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landauProjection_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE Qd hQd ↦ ?_⟩
  intro Q h3
  have hP := (H N K k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ
    hcond univ (fun _ _ ↦ mem_univ _)).1
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l))) Q Qd a hQd
    (by convert hP) E hE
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
  exact isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le h3 hK₃
    (submatrix_oneFormLaplacian_add_oneFormMass_eq _ _ _ a E) hgeom
    (layer_add_single_le hgeom hsep (h6.trans_le hϱ).le) (mul_nonneg hCρ hε) hU' hν hMb ht ht1
    htν hbud

/-- **Statement 4 on the operator of record for every uniformly averaging frame family, uniformly**
(REDUCTION; the premise named first is the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` on
`BondOn univ κ` of the operator of record `G⁻¹ + E` at each geometry; the abstract form of
`Multiscale.exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` with
the averaging `Q'` the kernel of a frame; AGAINST THE PRINT, FIRST: the print's operator is on a
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here the
torus; the `1`-form averages are the covariant line sums `levelLineSumMatrix` at the represented
field, ANOTHER OBJECT than the print's (3.15); the part `E` is a binder whose block Schur bound
`𝒩_ν(S E S) ≤ e₀` is a premise; NO PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133),
p. 422): the constants `c_g, c_K, λ, λ_K, ϱK, εK` of
`IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le` are chosen from the frame's
data, `Cρ`, `L` and `a`, before `ν, ϱ`, the constants `K₃, e₀, t`, the volume, the depth, the
domains, the field and `E`; then for every field whose plaquettes are within `ε ℓ(p)⁻²` of `1`
(read through `φ`; the represented field `ρ ∘ φ ∘ U` is then within `Cρ ε ℓ(p)⁻²`), every `E` with
`𝒩_ν(S E S) ≤ e₀` and the lower bound with `K₃`, under the budget
`2 d e t² + 4 d L² Cρ ε t + t c_ν (m₀ + p₀ + e₀) ≤ K₃⁻¹ / 4`, the operator `G⁻¹ + E` (the
`1`-form operator of the kernel of the frame and the line sums at `ρ ∘ φ ∘ U`) is invertible and
the blocks of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of the corners `y`, `z` are at most
`2 K₃ e^{2 d t} e^{-t D(y, z)}`
(`isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` at one geometry). -/
theorem IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_g c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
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
      ∀ K₃ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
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
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
            E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
            E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6, H⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond hϱL
      K₃ e₀ t hK₃ ht ht1 htν hbud E hE ↦ ?_⟩
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  exact H N K k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond K₃ _ e₀
    t hK₃ ht ht1 htν hbud E hE (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))))
    (by convert hQd)
end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.blockNorm_scaled_le_of_norm_apply_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_scaled_le_of_norm_apply_mul_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_landau_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_landau_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le

/-- info:
'LatticeGauge.Multiscale.exists_rate_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_of_one_add_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass
