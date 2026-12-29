/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameCovariantHolder

/-!
# Transported Hölder bounds of the `1`-form Green operator on the leaf's torus

The frame theorems of `MultiscaleAveragingFrameCovariantHolder` (the entries of (3.43), p. 398, of
T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, for a uniformly averaging frame family, at the
local part only: the averaged part of the Hessian (CMP 99 (1985), 389, (3.131), p. 422) needs a
separate argument, not given here) on the torus `(ℤ/2L^p)⁴` of the leaf, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`MemberLeafTorusPointwise.lean`, with the regime of every regime-dependent premise exported:

* `EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le`: the guard lemma
  `EventuallyChosenAt.of_eventually_le_pow_m₁'` with a smallness `c εᵥ ≤ g` of the class constant,
  for `c ≥ 0` and `g > 0` chosen from `L`, `rBary`, `εBary`.
* `exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local`: the leaf form of
  the first entry, with the two further regime conditions of its frame theorem exported,
  `L² Cρ εᵥ ≤ ε₀` and `2 r_* L ≤ L^{m'₁}`, both from the order of choice.
* the first `example`: its joint example at depth two, at a curved `SU(N)`-field (holonomy `≠ 1` at
  one plaquette) and a nonzero local part (a diagonal single), every premise together.
* `bootstrapSmallness_codiff_local_le_of_le`: the smallness of the bootstrap of the second entry
  (with its factors `L` and `e^{θ R}`, `θ = log L / (ϱ - 1)`) from
  `bootstrapSmallness_local_le_of_le`.
* `exists_fun_eventuallyChosenAt_pathHolonomy_smul_inv_codiff_add_le_local`: the leaf form of the
  second entry, with the rate `δ` cut down to `32 δ_s` and that smallness in the exported regime.
* the second `example`: its joint example at the same curved field and a nonzero Hermitian local
  part, every premise together.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Filter Topology in
/-- **Every guard on constants chosen from `L`, `rBary`, `εBary`, with a smallness `c εᵥ ≤ g` of the
class constant**: `EventuallyChosenAt.of_eventually_le_pow_m₁'` where, besides `D ≤ L^{m'₁}`,
`m'₁ ≤ m'` and `εᵥ ≤ e`, the property `R` may also use `c εᵥ ≤ g`, for `c ≥ 0` and `g > 0` chosen
from `L`, `rBary`, `εBary` only (with `P`, at `L ≥ 2`): the class constant `εᵥ` is chosen in
`(0, min e (g / (c + 1)))`, after `L`, `rBary`, `εBary` and before `m'` (the order of
`EventuallyChosenAt`). At `c = L² Cρ`, `g = ε₀` it is the smallness `L² Cρ εᵥ ≤ ε₀` of the cutoff
lift of the covariant gradient at a representation `ρ` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`. -/
theorem EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le {P : ℕ → ℝ → ℝ → Prop}
    {R : ℕ → BalabanParameters → ℝ → ℝ → Prop} {c g : ℕ → ℝ → ℝ → ℝ}
    (hP : ∀ᶠ L in atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), P L rB εB)
    (hR : ∀ L rB εB, P L rB εB → 2 ≤ L → 0 ≤ c L rB εB ∧ 0 < g L rB εB ∧ ∃ D e : ℝ, 0 < e ∧
      ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ), 𝔭.rBary = rB → 𝔭.εBary = εB →
        D ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → εᵥ ≤ e → c L rB εB * εᵥ ≤ g L rB εB →
          R L 𝔭 εᵥ γ) :
    EventuallyChosenAt R := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hP, eventually_ge_atTop 2] with L hP hL2 hL
  filter_upwards [hP hL] with rB hP
  filter_upwards [hP] with εB hP
  obtain ⟨hc, hg, D, e, he, hD⟩ := hR L rB εB hP hL2
  have hc1 : 0 < c L rB εB + 1 := by linarith only [hc]
  refine Eventually.of_forall fun _ ↦ ?_
  have hm : ∀ᶠ m : ℕ in atTop, D ≤ (L : ℝ) ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).eventually_ge_atTop D
  filter_upwards [hm] with m₁ hm₁
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min he (div_pos hg hc1))] with εᵥ hεᵥ
  filter_upwards [eventually_ge_atTop m₁] with m' hm'
  iterate 9 refine Eventually.of_forall fun _ ↦ ?_
  have h1 : (c L rB εB + 1) * εᵥ ≤ g L rB εB := by
    have h2 := hεᵥ.2.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hc1, mul_comm] at h2
  refine hD _ _ _ rfl rfl (by rw [Nat.cast_pow]; exact hm₁) hm'
    (hεᵥ.2.le.trans (min_le_left _ _)) ?_
  calc c L rB εB * εᵥ ≤ c L rB εB * εᵥ + εᵥ := le_add_of_nonneg_right hεᵥ.1.le
    _ = (c L rB εB + 1) * εᵥ := by ring
    _ ≤ g L rB εB := h1

open Real Finset Matrix in
/-- **The transported Hölder bound of the cut covariant gradient of `T⁻¹ f` on the leaf's torus,
at the local part only, with the constants as functions of `(L, rBary, εBary)` and the regime of
every frame premise** (the frame theorem
`IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantDiff_inv_add_le_local` at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended` and the observation radius
`R`; the averaged part `E = 0`: the averaged part of the Hessian (T. Bałaban, CMP 99 (1985), 389,
(3.131), p. 422) needs a separate argument, not given here; REDUCTION on the block Schur, range
and row premises of the local part `E_loc`; BY SETTING at the instance; AGAINST THE PRINT, FIRST:
T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states the first entry of (3.43) (p. 398) for
`G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` under the regularity conditions (3.35);
here the torus `(ℤ/2L^p)⁴` of the leaf, the plaquettes only, the covariant line sums
`levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)` of (3.15)) and no averaged part):
the functions `K₃, …, e_K`, `ν₀`, the bounds on them and the exported REGIME conjunct are as in
`exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local` (the same construction and proof, at the
frame theorem above), with the constants `ε₀ > 0`, `C ≥ 0` of the cutoff lift
(`exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le` at `R`) and the two further regime
conditions of the frame theorem exported: `L² Cρ εᵥ ≤ ε₀` and `2 r_* L ≤ L^{m'₁}` with `r_* = d (3
(d (R + 3) + 6) + 2)`, both from the order of choice
(`EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le`: `εᵥ` is chosen small and `m'₁` large
after `L`, `rBary`, `εBary`). For every level `k` read by the leaf, domain sequence `Ω`,
`SU(N)`-field `U` in the plaquette class at `ε ≤ εᵥ`, local part `E_loc` with `𝒩_ν(S E_loc S) ≤ e₀
≤ K₃⁻¹`, range `R_l` and row sums `e`, and rates `ν`, `t`, `μ` as in the frame theorem: its two
premises `L² Cρ ε ≤ ε₀` and `2 r_* L ≤ ϱ` hold (from `ε ≤ εᵥ` and `L^{m'₁} ≤ ϱ`), `T = G⁻¹ +
E_loc` is invertible and every cut covariant gradient of `T⁻¹ f` is transported-Hölder with the
frame theorem's constant, on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` with
the kernel of the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`. -/
theorem exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local (N : ℕ)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ (K₃ c_p δ c_g c_K lam lamK ϱK εK sB eK ε₀ C : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_p L 𝔭.rBary 𝔭.εBary ∧ 0 < δ L 𝔭.rBary 𝔭.εBary ∧
      0 ≤ c_g L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_K L 𝔭.rBary 𝔭.εBary ∧ 0 < lam L 𝔭.rBary 𝔭.εBary ∧
      0 < lamK L 𝔭.rBary 𝔭.εBary ∧ 1 < ϱK L 𝔭.rBary 𝔭.εBary ∧ 0 < εK L 𝔭.rBary 𝔭.εBary ∧
      0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      0 < ε₀ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ C L 𝔭.rBary 𝔭.εBary ∧
      ϱK L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      ((ν₀ L 𝔭.rBary 𝔭.εBary : ℕ) : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ εK L 𝔭.rBary 𝔭.εBary ∧
      𝔭.m₁' ≤ 𝔭.m' ∧
      (L : ℝ) ^ 2 * (Cρ * εᵥ) ≤ ε₀ L 𝔭.rBary 𝔭.εBary ∧
      2 * ((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
        ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      (∀ ϱ t ε e₀ e Rl : ℝ, ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
        min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ t →
        t ≤ sB L 𝔭.rBary 𝔭.εBary → 0 ≤ ε → ε ≤ εK L 𝔭.rBary 𝔭.εBary →
        e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ e → e ≤ eK L 𝔭.rBary 𝔭.εBary →
        Rl ≤ 2 * Fintype.card (Fin 4) + 2 →
        let ν : ℝ := min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4
        let μ : ℝ := min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)
        0 < ν ∧ 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary ∧ 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary ∧
        Real.log L / (ϱ - 1) ≤ ν ∧ 2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        4 * Fintype.card (Fin 4) * L ≤ ϱ ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧
        2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀) ≤
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 ∧
        0 < μ ∧ μ ≤ t ∧ 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary ∧ 2 * μ ≤ ν ∧
        ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) ∧
        c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
            Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
            Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2) ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω → ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε → ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary → 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary →
          Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) +
                    e₀) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 →
      ∀ Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
        (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'))
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ)) * Eloc *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
          (layerCorner L k Ω' b.1.1) (layerCorner L k Ω' b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω' b'.1.1 ^ 2 ≤ e) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary → 2 * μ ≤ ν →
      ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a +
        Eloc.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      let F₄ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
          (2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' k)), layerCorner L k Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : Fin 4 → ZMod (towerSize L N' k)) (ζ : (Fin 4 → ZMod (towerSize L N' k)) → ℂ)
          (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω' y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω' y →
          layerScale L k Ω' y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' μ' : Fin 4) (x : Fin 4 → ZMod (towerSize L N' k)) (w : List (Fin 4 × Bool)),
        let Fv : ℝ := 2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
            (F₀ * M₀)
        let N₀ : ℝ := F₄ * M₀
        let κ₀ : ℝ := Cρ * ε
        let u : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ → ℂ :=
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' k))
              Uρ x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' k)) x w) •
              euclideanField (torusDiffMatrix Uρ *ᵥ
                  fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' k)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix Uρ *ᵥ
              fun s ↦ u ((s.1, ν'), s.2)) (x, μ')‖ ≤
        ((32 / (1 - β) * ((N₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) * Fv) +
            2 * Fintype.card (Fin 4) * (1 + C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) * (Fv * L) +
            (1 + 2 * Fintype.card (Fin 4) + 2 * Fintype.card (Fin 4) * 1 * (C L 𝔭.rBary 𝔭.εBary *
                ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (Fv *
                  (L : ℝ) ^ 2)) +
          2 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) * (Fv * L) +
          ((C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card (Fin 4) * (32 / (1 -
              β)) +
              6 * (1 + 2 * Fintype.card (Fin 4))) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card (Fin 4) * (32 / (1 - β)) + 6 * Fintype.card (Fin 4)) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (Fv *
                  (L : ℝ) ^ 2)) +
          2 * (Fv * L)) *
          (Zβ + Z) * layerScale L k Ω' y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 *
            (((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) * L +
              2 * Fintype.card (Fin 4))) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' y) c))) := by
  classical
  choose! K₃ c_p δ c_g c_K lam lamK ϱK εK ε₀ C ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_norm_pathHolonomy_smul_covariantDiff_inv_add_le_local h.1 h.2.1 h.2.2.1
        hCρ hρ hL ha R
  obtain ⟨sB, hsB⟩ : ∃ sB : ℕ → ℝ → ℝ → ℝ, sB = fun L rB εB ↦
      min (min (1 / 2) (min (lam L rB εB) (lamK L rB εB) / 4 / 2))
        ((K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
            4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
            Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                  Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) *
                      L + 4))) ^ 2 +
                (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK
                    L rB εB) / 4)) ^ 2 *
                  (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                      rB εB) / 4)) +
                (K₃ L rB εB)⁻¹)))) :=
    ⟨_, rfl⟩
  refine ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, fun L rB εB ↦ min (εK L rB εB)
      (1 / (4 * (c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L
          rB εB / 8) / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
            Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
                2))) + 1))), sB,
    fun L rB εB ↦ 1 / (4 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) + 1)), ε₀, C, ν₀,
    EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le (c := fun L _ _ ↦ (L : ℝ) ^ 2 * Cρ)
    (g := ε₀) (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L rB εB hpk hL ↦ ?_⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, hc5, hε0, hCC, HM⟩ :=
    hspec L rB εB hpk this hL
  refine ⟨mul_nonneg (sq_nonneg _) hCρ, hε0, ?_⟩
  have hν₀ : 0 < min (lam L rB εB) (lamK L rB εB) / 4 := div_pos (lt_min hc2 hc3) four_pos
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
        (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν₀.le))
  have hm₁ : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
      Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
              4))) ^ 2 +
        (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
            εB) / 4)) ^ 2 *
          (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB εB)
              / 4)) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hc1 (layerSumConst_nonneg _ _ _)))
  have hd : (0 : ℝ) < Fintype.card (Fin 4) := by simp
  have hC : 0 < 2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))
      (mul_nonneg (by positivity) (mul_nonneg hCρ hc5.le)))
      (mul_nonneg hcν (add_nonneg hm₁ (inv_pos.2 hK₃).le))
  have hSB := conjugationBudget_rate_pos hd (sq_nonneg (L : ℝ)) hCρ hc5.le hcν hm₁ hK₃ hν₀
  have hsB0 : 0 < sB L rB εB := by
    rw [hsB]
    exact hSB
  have hsB1 : sB L rB εB ≤ 1 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hsB2 : sB L rB εB ≤ min (lam L rB εB) (lamK L rB εB) / 4 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hsB3 : sB L rB εB ≤ (K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹))) := by
    rw [hsB]
    exact min_le_right _ _
  have hμ0 : 0 < min (sB L rB εB / 2) (δ L rB εB / 8) := lt_min (half_pos hsB0) (div_pos hδ (by
      norm_num))
  have hX : 0 ≤ c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB
      εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) hCρ) (Real.exp_pos _).le)
  have hεS : 0 < 1 / (4 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1)) :=
    div_pos one_pos (by linarith only [hX])
  have hY : 0 ≤ c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have heS : 0 < 1 / (4 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) + 1)) :=
    div_pos one_pos (by linarith only [hY])
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  refine ⟨max (max (max (max (ϱK L rB εB) (ν₀ L rB εB : ℝ))
        (max (1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L rB εB))
          (1 + 16 * Fintype.card (Fin 4) * Real.log L / (min (sB L rB εB / 2) (δ L rB εB / 8)))))
        (4 * Fintype.card (Fin 4) * (L : ℝ)))
        (2 * ((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          L),
    min (εK L rB εB) (1 / (4 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1))),
    lt_min hc5 hεS, fun 𝔭 εᵥ _ hrB hεB hD' hm₁' hev hcε _ _ ↦ ?_⟩
  subst hrB hεB
  have hD := (le_max_left _ _).trans hD'
  have hrs := (le_max_right _ _).trans hD'
  have hcε' : (L : ℝ) ^ 2 * (Cρ * εᵥ) ≤ ε₀ L 𝔭.rBary 𝔭.εBary := by
    rw [← mul_assoc]
    exact hcε
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hϱK1 := (le_max_left _ _).trans ((le_max_left _ _).trans hD1)
  have hν₀1 := (le_max_right _ _).trans ((le_max_left _ _).trans hD1)
  have hνR := (le_max_left _ _).trans ((le_max_right _ _).trans hD1)
  have hμR := (le_max_right _ _).trans ((le_max_right _ _).trans hD1)
  refine ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, lt_min hc5 hεS, hsB0, heS, hε0, hCC, hϱK1, hν₀1,
    hev, hm₁', hcε', hrs, fun ϱ t ε e₀ e Rl hϱ hμt htB hε hεK he₀ he heK hRl ↦ ?_,
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  · intro ν μ
    obtain ⟨h1, h2, h3, h4, h5⟩ := rate_conditions_min_div_four_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hc2 hc3 (hνR.trans hϱ)
    obtain ⟨h6, h7⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hμ0 (hμR.trans hϱ)
    have ht0 : 0 ≤ t := hμ0.le.trans hμt
    have hbud := conjugationBudget_le_of_le hd.le (sq_nonneg (L : ℝ)) hCρ hcν
      (hεK.trans (min_le_left _ _)) he₀ ht0 (by linarith only [htB, hsB1]) hC (htB.trans hsB3)
    have hsm := bootstrapSmallness_local_le_of_le hcp (layerSumConst_nonneg _ _ _) hd.le
      (sq_nonneg (L : ℝ)) hCρ (Nat.cast_nonneg (Fintype.card κ))
      (mul_le_mul_of_nonneg_left hRl (div_nonneg hμ0.le zero_le_four)) hε he
      (hεK.trans (min_le_right _ _)) heK
    have h8 : t ≤ 1 / 2 := by linarith only [htB, hsB1]
    have h9 : t ≤ min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 / 2 := htB.trans hsB2
    have h10 : 8 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ δ L 𝔭.rBary 𝔭.εBary
        := by
      linarith only [min_le_right (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)]
    have h11 : 2 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤
        min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 := by
      linarith only [min_le_left (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8), hsB2, h1]
    exact ⟨h1, h2, h3, h4, h5, hD2.trans hϱ, h8, h9, hbud, hμ0, hμt, h10, h11, h6, h7, hsm⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp' := 𝔭.add_le_of_volumeFloor_add_le hguard
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h4 : 4 * L ^ k ≤ towerSize L (towerSize L 2 (p - k)) k := by
    have hpk : 2 ≤ L ^ (p - k) := hL.trans (Nat.le_self_pow (by omega) L)
    rw [towerSize_eq, towerSize_eq]
    calc 4 * L ^ k = L ^ k * (2 * 2) := by ring
      _ ≤ L ^ k * (L ^ (p - k) * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hpk)
  have hΩ' := hΩ.image_castSite hkp hT
  have hN : ν₀ L 𝔭.rBary 𝔭.εBary ≤ towerSize L 2 (p - k) := by
    have h1 : ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := by exact_mod_cast hν₀1
    rw [towerSize_eq]
    calc ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := h1
      _ ≤ L ^ (p - k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L ^ (p - k) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 hN ϱ
    (hϱK1.trans hϱm) (hrs.trans hϱm)
    hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε ((hεv.trans hev).trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεv hCρ) (sq_nonneg _)).trans hcε')
        (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Real Finset Matrix in
/-- **Every hypothesis of the leaf form of the first entry of (3.43) at the local part, jointly, at
depth two, at a curved field and a nonzero local part, every regime premise from the exported
regime** (the joint example for
`exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local`; REDUCTION of the
first entry of (3.43) of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, BY SETTING at the
instance; the averaged part of the Hessian (CMP 99 (1985), 389, (3.131), p. 422) is absent): at the
data of the joint example of `exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local` (level `k =
2`, `Ω₂` nonempty and `Ω₁` proper, the one-link `SU(N)`-field with holonomy `≠ 1` at the plaquette
`⟨0, 0, 1⟩`, `ϱ = R₁ = L^{r'₁}`, `t = s_B / 2`, `ε = εᵥ`, `ν = min λ λ_K / 4`, `μ = min (s_B / 2) (δ
/ 8) > 0`, `e₀ = min K₃⁻¹ e_K > 0` and the local part `E_loc ≠ 0` the diagonal single `e₀ ℓ(0)⁻²` at
the bond `((0, 0), κ₀)` with range `R_l = 0` and row sums `e = e₀`), the two further regime
conditions hold, `L² Cρ εᵥ ≤ ε₀` and `2 r_* L ≤ R₁`, every premise of the leaf form holds together,
and there `T = G⁻¹ + E_loc` is invertible and the transported Hölder bound of the cut covariant
gradient holds with the frame theorem's constant. The regime-dependent hypotheses and the facts that
give them: the exported regime conjunct at `ϱ = R₁`, `t = s_B / 2`, `εᵥ ≤ εK`, `e₀ ≤ K₃⁻¹`, `e = e₀
≤ e_K`, `R_l = 0 ≤ 2 d + 2`; `L² Cρ εᵥ ≤ ε₀` exported by the leaf form; `2 r_* L ≤ L^{m'₁} ≤
L^{r'₁}` (`m'₁ + 7 ≤ r'₁` along the order); the volume inside the leaf form. No premise of the leaf
form is vacuous at these data: the local part has one nonzero entry and block Schur norm `e₀ > 0`,
and the separation of the nesting is read at `Ω₂ ≠ ∅` with `Ω₁` proper. Exercises: (iii)
NON-DEGENERACY: the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`) and `E_loc ≠ 0`, both
stated in this example; (i) PREMISE SATISFIABILITY for the rest. -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ K₃ c_p c_g c_K sB eK ε₀ C : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L],
      2 ≤ L →
      ∃ (ν μ e₀ : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < μ ∧
      μ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      e₀ = min (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ (eK L 𝔭.rBary 𝔭.εBary) ∧ 0 < e₀ ∧
      towerSize L 2 (p - 2) = N' ∧ p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      (L : ℝ) ^ 2 * (Cρ * εᵥ) ≤ ε₀ L 𝔭.rBary 𝔭.εBary ∧
      2 * ((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
        ((L ^ 𝔭.r₁' : ℕ) : ℝ) ∧
      Eloc ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * Eloc *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * Eloc *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ ∧
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
          (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0) ∧
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀) ∧
      let t : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let o : List (Fin 4) := Finset.univ.toList
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        Eloc.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      let F₄ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2)) +
        Fintype.card κ * e₀ * Real.exp (μ / 4 * 0) *
          (2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' 2)), layerCorner L 2 Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 2 Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : Fin 4 → ZMod (towerSize L N' 2)) (ζ : (Fin 4 → ZMod (towerSize L N' 2)) → ℂ)
          (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 2 Ω' y) →
        (∀ z z', torusDist z z' ≤ layerScale L 2 Ω' y →
          layerScale L 2 Ω' y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' μ' : Fin 4) (x : Fin 4 → ZMod (towerSize L N' 2)) (w : List (Fin 4 × Bool)),
        let Fv : ℝ := 2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
            (F₀ * M₀)
        let N₀ : ℝ := F₄ * M₀
        let κ₀ : ℝ := Cρ * εᵥ
        let u : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ → ℂ :=
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' 2))
              Uρ x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' 2)) x w) •
              euclideanField (torusDiffMatrix Uρ *ᵥ
                  fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' 2)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix Uρ *ᵥ
              fun s ↦ u ((s.1, ν'), s.2)) (x, μ')‖ ≤
        ((32 / (1 - β) * ((N₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) * Fv) +
            2 * Fintype.card (Fin 4) * (1 + C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) * (Fv * L) +
            (1 + 2 * Fintype.card (Fin 4) + 2 * Fintype.card (Fin 4) * 1 * (C L 𝔭.rBary 𝔭.εBary *
                ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (Fv *
                  (L : ℝ) ^ 2)) +
          2 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) * (Fv * L) +
          ((C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card (Fin 4) * (32 / (1 -
              β)) +
              6 * (1 + 2 * Fintype.card (Fin 4))) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card (Fin 4) * (32 / (1 - β)) + 6 * Fintype.card (Fin 4)) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (Fv *
                  (L : ℝ) ^ 2)) +
          2 * (Fv * L)) *
          (Zβ + Z) * layerScale L 2 Ω' y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 *
            (((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) * L +
              2 * Fintype.card (Fin 4))) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' y) c))) := by
  classical
  obtain ⟨fK₃, fc_p, fδ, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, feK, fε₀, fC, fν₀, H⟩ :=
    exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local N ρ hCρ hρ ha R
  refine ⟨fK₃, fc_p, fc_g, fc_K, fsB, feK, fε₀, fC,
    (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_p L 𝔭.rBary 𝔭.εBary = c_p at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize feK L 𝔭.rBary 𝔭.εBary = eK at HH ⊢
  generalize fε₀ L 𝔭.rBary 𝔭.εBary = ε₀ at HH ⊢
  generalize fC L 𝔭.rBary 𝔭.εBary = C at HH ⊢
  generalize fδ L 𝔭.rBary 𝔭.εBary = δ at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, -, -, -, -, -, -, -, -, hsB, heK, -, -, -, -, hεvK, -, hcε, hrs, HR, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the regime at `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = e = min K₃⁻¹ e_K`, `R = 0`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hμs : min (sB / 2) (δ / 8) ≤ sB / 2 := min_le_left _ _
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : ℝ, min K₃⁻¹ eK = e₀ := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := he₀def ▸ lt_min (inv_pos.2 hK₃) heK
  have he₀K : e₀ ≤ K₃⁻¹ := he₀def ▸ min_le_left _ _
  have he₀e : e₀ ≤ eK := he₀def ▸ min_le_right _ _
  obtain ⟨hν, hνl, hνK, hθ, hcount, h4dL, ht1, htν, hbud, hμ0, hμt, hμδ, hμν, hθμ, hcountμ,
    hsmall⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ e₀ e₀ 0 hϱm hμs (half_le_self hsB.le) hεᵥ.le
    hεvK he₀K he₀0.le he₀e (by positivity)
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount htν hbud hμν
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, min (sB / 2) (δ / 8) = μ := ⟨_, rfl⟩
  rw [hμdef] at hμs hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  -- the local part `E_loc` on the bond `((0, 0), κ₀)`: Hermitian, nonzero, `𝒩(S E_loc S) = e₀`,
  -- locality `0`, row sums `e₀`; the averaged part `E = 0`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨Eloc, hE⟩ : ∃ Eloc : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      Eloc = diagonal (Pi.single ((0, 0), κ₀) (((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < e₀ / layerScale L 2 Ω' 0 ^ 2 := div_pos he₀0 (pow_pos hℓ 2)
  have hE0 : Eloc ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hnorm : ‖(layerScale L 2 Ω' 0 : ℂ) * ((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = e₀ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (e₀ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * Eloc *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = e₀ := by
    rw [hE, diagonal_mul_diagonal_single_mul_diagonal,
      l2_blockSchurNorm_diagonal_single hw₁ hw]
    exact hnorm
  have hsupp : ∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω' (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0 := by
    intro b b' hbb
    by_cases h : b = b'
    · subst h
      exact (layerDist_self (Nat.cast_nonneg L) _).le
    · exact (hbb (by rw [hE]; exact diagonal_apply_ne _ h)).elim
  have hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀ := by
    intro b
    have hz : ∀ b' ∈ (univ : Finset (((Fin 4 →
        ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)), b' ≠ b →
        ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 = 0 := fun b' _ hb' ↦ by
      rw [hE, diagonal_apply_ne _ (Ne.symm hb'), norm_zero, zero_mul]
    rw [Finset.sum_eq_single_of_mem b (mem_univ b) hz, hE, diagonal_apply_eq]
    by_cases h : b = ((0, 0), κ₀)
    · subst h
      rw [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      refine le_of_eq ?_
      calc e₀ / layerScale L 2 Ω' 0 ^ 2 * layerScale L 2 Ω' 0 ^ 2
          = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
        _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
    · rw [Pi.single_eq_of_ne h, norm_zero, zero_mul]
      exact he₀0.le
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL e₀ (sB / 2) he₀K
    (half_pos hsB).le ht1 htν hbud Eloc hSES.le 0 e₀ he₀0.le hsupp hrow μ hμ0 hμt hμδ
    hμν hθμ hcountμ hsmall
  exact ⟨ν, μ, e₀, p, towerSize L 2 (p - 2), inferInstance, Ω, U, Eloc, hK₃, hν, hsB, hμ0, hμs,
    heK, he₀def.symm, he₀0, rfl, hp, hΩds, hΩ2, hΩ1', hU, hne, hcε, hrs.trans hϱm, hE0,
    he₀0.trans_eq hSES.symm, hSES.le, hsupp, hrow, key⟩

/-- **The smallness of the bootstrap of the derivative-source entry at a small plaquette constant
and a small local part**: the regime-dependent premise
`c_p L κ_{μ/4} (d L² Cρ ε e^{(μ/4)(2 d + 2)} + |κ| e L e^{θ R} e^{(μ/4) R}) ≤ 1/2`,
`θ = log L / (ϱ - 1)`, of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local`, met for `ε` and `e`
small, `0 ≤ θ ≤ μ/4` and `R ≤ 2 d + 2`. For `c, κ, d, L₂, Cρ, m, L ≥ 0`, `0 ≤ θ ≤ s`, `R ≤ R₀`,
`0 ≤ R₀`, `0 ≤ ε ≤ 1 / (4 (c L κ (d L₂ Cρ e^{2 s R₀}) + 1))` and
`0 ≤ e ≤ 1 / (4 (c L κ (m L e^{2 s R₀}) + 1))`:
`c L κ (d L₂ (Cρ ε) e^{s R₀} + m e L e^{θ R} e^{s R}) ≤ 1/2` (`bootstrapSmallness_local_le_of_le` at
`c L`, `m L` and the exponent `2 s R₀`, which bounds both `s R₀` and `θ R + s R`). -/
theorem bootstrapSmallness_codiff_local_le_of_le {c κ d L₂ Cρ m L θ s R R₀ ε e : ℝ} (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hL₂ : 0 ≤ L₂) (hCρ : 0 ≤ Cρ) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) (hθs : θ ≤ s) (hR : R ≤ R₀) (hR₀ : 0 ≤ R₀) (hε : 0 ≤ ε) (he : 0 ≤ e)
    (hεS : ε ≤ 1 / (4 * (c * L * κ * (d * L₂ * Cρ * Real.exp (2 * s * R₀)) + 1)))
    (heS : e ≤ 1 / (4 * (c * L * κ * (m * L * Real.exp (2 * s * R₀)) + 1))) :
    c * L * κ * (d * L₂ * (Cρ * ε) * Real.exp (s * R₀) +
      m * e * L * Real.exp (θ * R) * Real.exp (s * R)) ≤ 1 / 2 := by
  have hs : 0 ≤ s := hθ.trans hθs
  have h1 : Real.exp (s * R₀) ≤ Real.exp (2 * s * R₀) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hs hR₀])
  have h2 : Real.exp (θ * R) * Real.exp (s * R) ≤ Real.exp (2 * s * R₀) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rcases le_or_gt 0 R with hR0 | hR0
    · nlinarith [mul_le_mul_of_nonneg_right hθs hR0, mul_le_mul_of_nonneg_left hR hs]
    · nlinarith [mul_nonneg hs hR₀, mul_nonpos_of_nonneg_of_nonpos hθ hR0.le,
        mul_nonpos_of_nonneg_of_nonpos hs hR0.le]
  have key := bootstrapSmallness_local_le_of_le (c := c * L) (κ := κ) (d := d) (L₂ := L₂)
    (Cρ := Cρ) (x := 2 * s * R₀) (m := m * L) (y := 2 * s * R₀) (ε := ε) (e := e)
    (mul_nonneg hc hL) hκ hd hL₂ hCρ (mul_nonneg hm hL) le_rfl hε he hεS heS
  have t1 : d * L₂ * (Cρ * ε) * Real.exp (s * R₀) ≤ d * L₂ * (Cρ * ε) * Real.exp (2 * s * R₀) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : m * e * L * Real.exp (θ * R) * Real.exp (s * R) ≤
      m * L * e * Real.exp (2 * s * R₀) := by
    have h3 : m * e * L * Real.exp (θ * R) * Real.exp (s * R) =
        (m * L * e) * (Real.exp (θ * R) * Real.exp (s * R)) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)).trans key

open Real Finset Matrix in
/-- **The transported Hölder bound of a cut component of `T⁻¹ ∇_U* J` on the leaf's torus, at
the local part only, with the constants as functions of `(L, rBary, εBary)` and the regime of
every frame premise** (the frame theorem
`IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local` at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended` and the observation radius `R`; the
averaged part `E = 0`: the averaged part of the Hessian (T. Bałaban, CMP 99 (1985), 389,
(3.131), p. 422) needs a separate argument, not given here; REDUCTION on the block Schur, range
and row premises of the Hermitian local part `E_loc`; BY SETTING at the instance; AGAINST THE
PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states the second entry of
(3.43) (p. 398) for `G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` under the regularity
conditions (3.35); here the torus `(ℤ/2L^p)⁴` of the leaf, the plaquettes only, the covariant
line sums `levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)` of (3.15)) and no
averaged part): the form of
`exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local` (the same
construction, at this frame theorem), with three changes forced by its premises: the exported
rate `δ` is the frame's `δ` cut down to `32 δ_s` (so `8 μ ≤ δ` gives the frame's `8 μ ≤ δ` and
`μ/4 ≤ δ_s`); the smallness of the bootstrap is the frame's form `c_p L κ_{μ/4} (d L² Cρ ε
e^{(μ/4)(2 d + 2)} + |κ| e L e^{θ R_l} e^{(μ/4) R_l}) ≤ 1/2`, `θ = log L / (ϱ - 1)`, exported in
the REGIME conjunct (`bootstrapSmallness_codiff_local_le_of_le`, with `εK` and `e_K` cut down
for it); and the constant `B_s ≥ 0` of the scalar Green operator is exported with `ε₀ > 0`, `C ≥
0`. The two further regime conditions `L² Cρ εᵥ ≤ ε₀` and `2 r_* L ≤ L^{m'₁}` are exported and
derived from the order of choice (`EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le`). For
every level `k` read by the leaf, domain sequence `Ω`, `SU(N)`-field `U` in the plaquette class
at `ε ≤ εᵥ`, Hermitian local part `E_loc` with `𝒩_ν(S E_loc S) ≤ e₀ ≤ K₃⁻¹`, range `R_l` and row
sums `e`, and rates as in the frame theorem: `T = G⁻¹ + E_loc` is invertible and every cut
component of `T⁻¹ ∇_U* J`, for a two-index source `J` on one cell, is transported-Hölder with
the frame theorem's constant, on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}`
with the kernel of the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`. -/
theorem exists_fun_eventuallyChosenAt_pathHolonomy_smul_inv_codiff_add_le_local (N : ℕ)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ (K₃ c_p δ c_g c_K lam lamK ϱK εK sB eK ε₀ C B_s : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_p L 𝔭.rBary 𝔭.εBary ∧ 0 < δ L 𝔭.rBary 𝔭.εBary ∧
      0 ≤ c_g L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_K L 𝔭.rBary 𝔭.εBary ∧ 0 < lam L 𝔭.rBary 𝔭.εBary ∧
      0 < lamK L 𝔭.rBary 𝔭.εBary ∧ 1 < ϱK L 𝔭.rBary 𝔭.εBary ∧ 0 < εK L 𝔭.rBary 𝔭.εBary ∧
      0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      0 < ε₀ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ C L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ B_s L 𝔭.rBary 𝔭.εBary ∧
      ϱK L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      ((ν₀ L 𝔭.rBary 𝔭.εBary : ℕ) : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ εK L 𝔭.rBary 𝔭.εBary ∧
      𝔭.m₁' ≤ 𝔭.m' ∧
      (L : ℝ) ^ 2 * (Cρ * εᵥ) ≤ ε₀ L 𝔭.rBary 𝔭.εBary ∧
      2 * ((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
        ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      (∀ ϱ t ε e₀ e Rl : ℝ, ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
        min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ t →
        t ≤ sB L 𝔭.rBary 𝔭.εBary → 0 ≤ ε → ε ≤ εK L 𝔭.rBary 𝔭.εBary →
        e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ e → e ≤ eK L 𝔭.rBary 𝔭.εBary →
        Rl ≤ 2 * Fintype.card (Fin 4) + 2 →
        let ν : ℝ := min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4
        let μ : ℝ := min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)
        0 < ν ∧ 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary ∧ 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary ∧
        Real.log L / (ϱ - 1) ≤ ν ∧ 2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        4 * Fintype.card (Fin 4) * L ≤ ϱ ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧
        2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀) ≤
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 ∧
        0 < μ ∧ μ ≤ t ∧ 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary ∧ 2 * μ ≤ ν ∧
        ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) ∧
        c_p L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
            Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
            Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
              Real.exp (μ / 4 * Rl)) ≤ 1 / 2) ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω → ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε → ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary → 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary →
          Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) +
                    e₀) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 →
      ∀ Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
        (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ, Eloc.IsHermitian →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'))
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ)) * Eloc *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
          (layerCorner L k Ω' b.1.1) (layerCorner L k Ω' b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω' b'.1.1 ^ 2 ≤ e) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary → 2 * μ ≤ ν →
      ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
          Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
            Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a +
        Eloc.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' k)), layerCorner L k Ω' c = c →
      ∀ J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω' q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : Fin 4) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : Fin 4 → ZMod (towerSize L N' k)) (ζ : (Fin 4 → ZMod (towerSize L N' k)) → ℂ)
          (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω' y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω' y →
          layerScale L k Ω' y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : Fin 4) (x : Fin 4 → ZMod (towerSize L N' k)) (w : List (Fin 4 × Bool)),
        let κ₀ : ℝ := Cρ * ε
        let m₀ : ℝ := a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card
            (Fin 4)) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
              (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀
        let F_E : ℝ := 2 * (√(1 + (m₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 * κ₀) /
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) +
            √(Fintype.card (Fin 4)) * Real.exp 1 *
                t / √(K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) / √(K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ *
          Real.exp (2 * Fintype.card (Fin 4) * t) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card (Fin 4)) * (Fintype.card (Fin 4) * H)
        let U₁ : ℝ := 2 * (B_s L 𝔭.rBary 𝔭.εBary * H + c_p L 𝔭.rBary 𝔭.εBary * L * layerSumConst
            (Fintype.card (Fin 4)) L (μ / 4) * F_E)
        let F_M : ℝ := F_E + (Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
          Real.exp (μ / 4 * Rl) + a) * U₁
        let u : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ → ℂ := fun b ↦ (T⁻¹ *ᵥ
          (((of fun (r : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ))
              (b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ↦
            if r.1 = b.1.2 then torusDiffMatrix Uρ r.2 (b.1.1, b.2) else 0 :
              Matrix _ _ ℂ).submatrix id (Subtype.val : BondOn (univ : Finset
                (Fin 4 → ZMod (towerSize L N' k))) κ → ((Fin 4 → ZMod
                    (towerSize L N' k)) × Fin 4) × κ))ᴴ *ᵥ
            J)) ⟨b, Or.inl (mem_univ _)⟩
        let F' : ℝ := F_M + Fintype.card (Fin 4) * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) * U₁
        ‖((pathHolonomy (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' k))
              Uρ x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' k)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' k)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        (((Fintype.card (Fin 4) * (32 / (1 - β)) * (2 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 *
            κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card (Fin 4) + Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary *
                ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card (Fin 4) * 1 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀))) +
                  C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) *
            (U₁ * L) +
          (Fintype.card (Fin 4) * (32 / (1 - β)) +
            6 * Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 *
                (F' * L)) +
          2 * (U₁ * L)) *
          (Zβ + Z) * layerScale L k Ω' y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 * (((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) +
              2) : ℕ) :
            ℝ) * L + 2 * Fintype.card (Fin 4))) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' y) c))) := by
  classical
  choose! K₃ c_p δ c_g c_K lam lamK ϱK εK ε₀ C B_s δ_s ν₀ hspec using
    forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local h.1 h.2.1 h.2.2.1
        hCρ hρ hL ha R
  obtain ⟨sB, hsB⟩ : ∃ sB : ℕ → ℝ → ℝ → ℝ, sB = fun L rB εB ↦
      min (min (1 / 2) (min (lam L rB εB) (lamK L rB εB) / 4 / 2))
        ((K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
            4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
            Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                  Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) *
                      L + 4))) ^ 2 +
                (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK
                    L rB εB) / 4)) ^ 2 *
                  (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                      rB εB) / 4)) +
                (K₃ L rB εB)⁻¹)))) :=
    ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ → ℝ → ℝ → ℝ,
      δ' = fun L rB εB ↦ min (δ L rB εB) (32 * δ_s L rB εB) := ⟨_, rfl⟩
  obtain ⟨Xε, hXε⟩ : ∃ X : ℕ → ℝ → ℝ → ℝ, X = fun L rB εB ↦ c_p L rB εB * L *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ' L rB εB / 8) / 4) *
      (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
        Real.exp (2 * (min (sB L rB εB / 2) (δ' L rB εB / 8) / 4) *
          (2 * Fintype.card (Fin 4) + 2))) := ⟨_, rfl⟩
  obtain ⟨Xe, hXe⟩ : ∃ X : ℕ → ℝ → ℝ → ℝ, X = fun L rB εB ↦ c_p L rB εB * L *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ' L rB εB / 8) / 4) *
      (Fintype.card κ * L *
        Real.exp (2 * (min (sB L rB εB / 2) (δ' L rB εB / 8) / 4) *
          (2 * Fintype.card (Fin 4) + 2))) := ⟨_, rfl⟩
  refine ⟨K₃, c_p, δ', c_g, c_K, lam, lamK, ϱK, fun L rB εB ↦ min (εK L rB εB)
      (1 / (4 * (Xε L rB εB + 1))), sB,
    fun L rB εB ↦ 1 / (4 * (Xe L rB εB + 1)), ε₀, C, B_s, ν₀,
    EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le (c := fun L _ _ ↦ (L : ℝ) ^ 2 * Cρ)
    (g := ε₀) (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L rB εB hpk hL ↦ ?_⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, hc5, hε0, hCC, hBs, hδs, HM⟩ :=
    hspec L rB εB hpk this hL
  refine ⟨mul_nonneg (sq_nonneg _) hCρ, hε0, ?_⟩
  have hδ'0 : 0 < δ' L rB εB := by
    rw [hδ']
    exact lt_min hδ (by linarith only [hδs])
  have hν₀ : 0 < min (lam L rB εB) (lamK L rB εB) / 4 := div_pos (lt_min hc2 hc3) four_pos
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
        (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν₀.le))
  have hm₁ : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
      Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
              4))) ^ 2 +
        (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
            εB) / 4)) ^ 2 *
          (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB εB)
              / 4)) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hc1 (layerSumConst_nonneg _ _ _)))
  have hd : (0 : ℝ) < Fintype.card (Fin 4) := by simp
  have hC : 0 < 2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))
      (mul_nonneg (by positivity) (mul_nonneg hCρ hc5.le)))
      (mul_nonneg hcν (add_nonneg hm₁ (inv_pos.2 hK₃).le))
  have hSB := conjugationBudget_rate_pos hd (sq_nonneg (L : ℝ)) hCρ hc5.le hcν hm₁ hK₃ hν₀
  have hsB0 : 0 < sB L rB εB := by
    rw [hsB]
    exact hSB
  have hsB1 : sB L rB εB ≤ 1 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hsB2 : sB L rB εB ≤ min (lam L rB εB) (lamK L rB εB) / 4 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hsB3 : sB L rB εB ≤ (K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹))) := by
    rw [hsB]
    exact min_le_right _ _
  have hμ0 : 0 < min (sB L rB εB / 2) (δ' L rB εB / 8) := lt_min (half_pos hsB0) (div_pos hδ'0 (by
      norm_num))
  have hX : 0 ≤ Xε L rB εB := by
    rw [hXε]
    exact mul_nonneg (mul_nonneg (mul_nonneg hcp (Nat.cast_nonneg _)) (layerSumConst_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) hCρ) (Real.exp_pos _).le)
  have hεS : 0 < 1 / (4 * (Xε L rB εB + 1)) := div_pos one_pos (by linarith only [hX])
  have hY : 0 ≤ Xe L rB εB := by
    rw [hXe]
    exact mul_nonneg (mul_nonneg (mul_nonneg hcp (Nat.cast_nonneg _)) (layerSumConst_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  have heS : 0 < 1 / (4 * (Xe L rB εB + 1)) := div_pos one_pos (by linarith only [hY])
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  refine ⟨max (max (max (max (ϱK L rB εB) (ν₀ L rB εB : ℝ))
        (max (1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L rB εB))
          (1 + 16 * Fintype.card (Fin 4) * Real.log L / (min (sB L rB εB / 2) (δ' L rB εB / 8)))))
        (4 * Fintype.card (Fin 4) * (L : ℝ)))
        (2 * ((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          L),
    min (εK L rB εB) (1 / (4 * (Xε L rB εB + 1))),
    lt_min hc5 hεS, fun 𝔭 εᵥ _ hrB hεB hD' hm₁' hev hcε _ _ ↦ ?_⟩
  subst hrB hεB
  have hD := (le_max_left _ _).trans hD'
  have hrs := (le_max_right _ _).trans hD'
  have hcε' : (L : ℝ) ^ 2 * (Cρ * εᵥ) ≤ ε₀ L 𝔭.rBary 𝔭.εBary := by
    rw [← mul_assoc]
    exact hcε
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hϱK1 := (le_max_left _ _).trans ((le_max_left _ _).trans hD1)
  have hν₀1 := (le_max_right _ _).trans ((le_max_left _ _).trans hD1)
  have hνR := (le_max_left _ _).trans ((le_max_right _ _).trans hD1)
  have hμR := (le_max_right _ _).trans ((le_max_right _ _).trans hD1)
  refine ⟨hK₃, hcp, hδ'0, hc0, hc1, hc2, hc3, hc4, lt_min hc5 hεS, hsB0, heS, hε0, hCC,
    hBs, hϱK1, hν₀1, hev, hm₁', hcε', hrs, fun ϱ t ε e₀ e Rl hϱ hμt htB hε hεK he₀ he heK hRl ↦ ?_,
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  · intro ν μ
    obtain ⟨h1, h2, h3, h4, h5⟩ := rate_conditions_min_div_four_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hc2 hc3 (hνR.trans hϱ)
    obtain ⟨h6, h7⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hμ0 (hμR.trans hϱ)
    have ht0 : 0 ≤ t := hμ0.le.trans hμt
    have hbud := conjugationBudget_le_of_le hd.le (sq_nonneg (L : ℝ)) hCρ hcν
      (hεK.trans (min_le_left _ _)) he₀ ht0 (by linarith only [htB, hsB1]) hC (htB.trans hsB3)
    have hϱ1 : 1 ≤ ϱ := by
      have h0 := hD2.trans hϱ
      simp only [Fintype.card_fin, Nat.cast_ofNat] at h0
      linarith only [h0, hL1]
    have hθ0 : 0 ≤ Real.log L / (ϱ - 1) :=
      div_nonneg (Real.log_nonneg hL1.le) (by linarith only [hϱ1])
    have hd1 : (1 : ℝ) ≤ (Fintype.card (Fin 4) : ℝ) / 2 + 1 := by
      have h0 : (0 : ℝ) ≤ (Fintype.card (Fin 4) : ℝ) / 2 := by positivity
      linarith only [h0]
    have hθs := (le_mul_of_one_le_left hθ0 hd1).trans h6
    have hε1 := hεK.trans (min_le_right _ _)
    have he1 := heK
    rw [hXε] at hε1
    rw [hXe] at he1
    have hsm := bootstrapSmallness_codiff_local_le_of_le hcp (layerSumConst_nonneg _ _ _) hd.le
      (sq_nonneg (L : ℝ)) hCρ (Nat.cast_nonneg (Fintype.card κ)) (Nat.cast_nonneg L) hθ0 hθs hRl
      (by positivity) hε he hε1 he1
    have h8 : t ≤ 1 / 2 := by linarith only [htB, hsB1]
    have h9 : t ≤ min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 / 2 := htB.trans hsB2
    have h10 : 8 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ' L 𝔭.rBary 𝔭.εBary / 8) ≤ δ' L 𝔭.rBary 𝔭.εBary
        := by
      linarith only [min_le_right (sB L 𝔭.rBary 𝔭.εBary / 2) (δ' L 𝔭.rBary 𝔭.εBary / 8)]
    have h11 : 2 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ' L 𝔭.rBary 𝔭.εBary / 8) ≤
        min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 := by
      linarith only [min_le_left (sB L 𝔭.rBary 𝔭.εBary / 2) (δ' L 𝔭.rBary 𝔭.εBary / 8), hsB2, h1]
    exact ⟨h1, h2, h3, h4, h5, hD2.trans hϱ, h8, h9, hbud, hμ0, hμt, h10, h11, h6, h7, hsm⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp' := 𝔭.add_le_of_volumeFloor_add_le hguard
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h4 : 4 * L ^ k ≤ towerSize L (towerSize L 2 (p - k)) k := by
    have hpk : 2 ≤ L ^ (p - k) := hL.trans (Nat.le_self_pow (by omega) L)
    rw [towerSize_eq, towerSize_eq]
    calc 4 * L ^ k = L ^ k * (2 * 2) := by ring
      _ ≤ L ^ k * (L ^ (p - k) * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hpk)
  have hΩ' := hΩ.image_castSite hkp hT
  have hN : ν₀ L 𝔭.rBary 𝔭.εBary ≤ towerSize L 2 (p - k) := by
    have h1 : ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := by exact_mod_cast hν₀1
    rw [towerSize_eq]
    calc ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := h1
      _ ≤ L ^ (p - k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L ^ (p - k) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 hN ϱ
    (hϱK1.trans hϱm) (hrs.trans hϱm)
    hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε ((hεv.trans hev).trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεv hCρ) (sq_nonneg _)).trans hcε')
        (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  intro ν hν hνl hνK hθ hcount h4dL e₀ t he₀ ht0 ht1 htν hbud Eloc hEH hSES Rl e he hsupp hrow Q μ
    hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  have hδ1 : 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary := hμδ.trans (by rw [hδ']; exact min_le_left _ _)
  have hδ2 : μ / 4 ≤ δ_s L 𝔭.rBary 𝔭.εBary := by
    have h32 : 8 * μ ≤ 32 * δ_s L 𝔭.rBary 𝔭.εBary :=
      hμδ.trans (by rw [hδ']; exact min_le_right _ _)
    linarith only [h32]
  exact key ν hν hνl hνK hθ hcount h4dL e₀ t he₀ ht0 ht1 htν hbud Eloc hEH hSES Rl e he hsupp hrow
    μ hμ0 hμt hδ1 hμν hθμ hcountμ hδ2 hsmall

open Real Finset Matrix in
/-- **Every hypothesis of the leaf form of the second entry of (3.43) at the local part, jointly, at
depth two, at a curved field and a nonzero Hermitian local part, every regime premise from the
exported regime** (the joint example for
`exists_fun_eventuallyChosenAt_pathHolonomy_smul_inv_codiff_add_le_local`; REDUCTION of the second
entry of (3.43) of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, BY SETTING at the instance;
the averaged part of the Hessian (CMP 99 (1985), 389, (3.131), p. 422) is absent): at the data of
the joint example of `exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local` (level `k = 2`, `Ω₂`
nonempty and `Ω₁` proper, the one-link `SU(N)`-field with holonomy `≠ 1` at the plaquette `⟨0, 0,
1⟩`, `ϱ = R₁ = L^{r'₁}`, `t = s_B / 2`, `ε = εᵥ`, `ν = min λ λ_K / 4`, `μ = min (s_B / 2) (δ / 8) >
0`, `e₀ = min K₃⁻¹ e_K > 0` and the Hermitian local part `E_loc ≠ 0` the real diagonal single `e₀
ℓ(0)⁻²` at the bond `((0, 0), κ₀)` with range `R_l = 0` and row sums `e = e₀`), the two further
regime conditions hold, `L² Cρ εᵥ ≤ ε₀` and `2 r_* L ≤ R₁`, every premise of the leaf form holds
together, and there `T = G⁻¹ + E_loc` is invertible and the transported Hölder bound of every cut
component of `T⁻¹ ∇_U* J` holds with the frame theorem's constant. The regime-dependent hypotheses
and the facts that give them: the exported regime conjunct at `ϱ = R₁`, `t = s_B / 2`, `εᵥ ≤ εK`,
`e₀ ≤ K₃⁻¹`, `e = e₀ ≤ e_K`, `R_l = 0 ≤ 2 d + 2` (with the smallness of the bootstrap of this
entry); `L² Cρ εᵥ ≤ ε₀` exported by the leaf form; `2 r_* L ≤ L^{m'₁} ≤ L^{r'₁}` (`m'₁ + 7 ≤ r'₁`
along the order); the volume inside the leaf form. No premise of the leaf form is vacuous at these
data: the local part has one nonzero entry and block Schur norm `e₀ > 0`, and the separation of the
nesting is read at `Ω₂ ≠ ∅` with `Ω₁` proper. Exercises: (iii) NON-DEGENERACY: the field is curved
(`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`) and `E_loc ≠ 0`, both stated in this example; (i) PREMISE
SATISFIABILITY for the rest. -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ K₃ c_p c_g c_K sB eK ε₀ C B_s : ℕ → ℝ → ℝ → ℝ,
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L],
      2 ≤ L →
      ∃ (ν μ e₀ : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < μ ∧
      μ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      e₀ = min (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ (eK L 𝔭.rBary 𝔭.εBary) ∧ 0 < e₀ ∧
      towerSize L 2 (p - 2) = N' ∧ p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      (L : ℝ) ^ 2 * (Cρ * εᵥ) ≤ ε₀ L 𝔭.rBary 𝔭.εBary ∧
      2 * ((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
        ((L ^ 𝔭.r₁' : ℕ) : ℝ) ∧
      Eloc.IsHermitian ∧ Eloc ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * Eloc *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * Eloc *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ ∧
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
          (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0) ∧
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀) ∧
      let t : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let o : List (Fin 4) := Finset.univ.toList
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        Eloc.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' 2)), layerCorner L 2 Ω' c = c →
      ∀ J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L 2 Ω' q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : Fin 4) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : Fin 4 → ZMod (towerSize L N' 2)) (ζ : (Fin 4 → ZMod (towerSize L N' 2)) → ℂ)
          (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 2 Ω' y) →
        (∀ z z', torusDist z z' ≤ layerScale L 2 Ω' y →
          layerScale L 2 Ω' y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : Fin 4) (x : Fin 4 → ZMod (towerSize L N' 2)) (w : List (Fin 4 × Bool)),
        let κ₀ : ℝ := Cρ * εᵥ
        let m₀ : ℝ := a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card
            (Fin 4)) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
              (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀
        let F_E : ℝ := 2 * (√(1 + (m₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 * κ₀) /
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) +
            √(Fintype.card (Fin 4)) * Real.exp 1 *
                t / √(K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) / √(K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ *
          Real.exp (2 * Fintype.card (Fin 4) * t) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card (Fin 4)) * (Fintype.card (Fin 4) * H)
        let U₁ : ℝ := 2 * (B_s L 𝔭.rBary 𝔭.εBary * H + c_p L 𝔭.rBary 𝔭.εBary * L * layerSumConst
            (Fintype.card (Fin 4)) L (μ / 4) * F_E)
        let F_M : ℝ := F_E + (Fintype.card κ * e₀ * L * Real.exp (Real.log L /
            (((L ^ 𝔭.r₁' : ℕ) : ℝ) - 1) * 0) *
          Real.exp (μ / 4 * 0) + a) * U₁
        let u : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ → ℂ := fun b ↦ (T⁻¹ *ᵥ
          (((of fun (r : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ))
              (b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ↦
            if r.1 = b.1.2 then torusDiffMatrix Uρ r.2 (b.1.1, b.2) else 0 :
              Matrix _ _ ℂ).submatrix id (Subtype.val : BondOn (univ : Finset
                (Fin 4 → ZMod (towerSize L N' 2))) κ → ((Fin 4 → ZMod
                    (towerSize L N' 2)) × Fin 4) × κ))ᴴ *ᵥ
            J)) ⟨b, Or.inl (mem_univ _)⟩
        let F' : ℝ := F_M + Fintype.card (Fin 4) * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) * U₁
        ‖((pathHolonomy (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' 2))
              Uρ x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' 2)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : Fin 4 → Fin 4 → ZMod (towerSize L N' 2)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        (((Fintype.card (Fin 4) * (32 / (1 - β)) * (2 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 *
            κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card (Fin 4) + Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary *
                ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card (Fin 4) * 1 * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀))) +
                  C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀)) *
            (U₁ * L) +
          (Fintype.card (Fin 4) * (32 / (1 - β)) +
            6 * Fintype.card (Fin 4) * (C L 𝔭.rBary 𝔭.εBary * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 *
                (F' * L)) +
          2 * (U₁ * L)) *
          (Zβ + Z) * layerScale L 2 Ω' y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 * (((Fintype.card (Fin 4) * (3 * (Fintype.card (Fin 4) * (R + 3) + 6) +
              2) : ℕ) :
            ℝ) * L + 2 * Fintype.card (Fin 4))) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' y) c))) := by
  classical
  obtain ⟨fK₃, fc_p, fδ, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, feK, fε₀, fC, fB_s, fν₀, H⟩ :=
    exists_fun_eventuallyChosenAt_pathHolonomy_smul_inv_codiff_add_le_local N ρ hCρ hρ ha R
  refine ⟨fK₃, fc_p, fc_g, fc_K, fsB, feK, fε₀, fC, fB_s,
    (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_p L 𝔭.rBary 𝔭.εBary = c_p at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize feK L 𝔭.rBary 𝔭.εBary = eK at HH ⊢
  generalize fε₀ L 𝔭.rBary 𝔭.εBary = ε₀ at HH ⊢
  generalize fC L 𝔭.rBary 𝔭.εBary = C at HH ⊢
  generalize fB_s L 𝔭.rBary 𝔭.εBary = B_s at HH ⊢
  generalize fδ L 𝔭.rBary 𝔭.εBary = δ at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, -, -, -, -, -, -, -, -, hsB, heK, -, -, -, -, -, hεvK, -, hcε, hrs, HR, HL⟩ :=
    HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the regime at `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = e = min K₃⁻¹ e_K`, `R = 0`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hμs : min (sB / 2) (δ / 8) ≤ sB / 2 := min_le_left _ _
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : ℝ, min K₃⁻¹ eK = e₀ := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := he₀def ▸ lt_min (inv_pos.2 hK₃) heK
  have he₀K : e₀ ≤ K₃⁻¹ := he₀def ▸ min_le_left _ _
  have he₀e : e₀ ≤ eK := he₀def ▸ min_le_right _ _
  obtain ⟨hν, hνl, hνK, hθ, hcount, h4dL, ht1, htν, hbud, hμ0, hμt, hμδ, hμν, hθμ, hcountμ,
    hsmall⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ e₀ e₀ 0 hϱm hμs (half_le_self hsB.le) hεᵥ.le
    hεvK he₀K he₀0.le he₀e (by positivity)
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount htν hbud hμν
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, min (sB / 2) (δ / 8) = μ := ⟨_, rfl⟩
  rw [hμdef] at hμs hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  -- the local part `E_loc` on the bond `((0, 0), κ₀)`: Hermitian, nonzero, `𝒩(S E_loc S) = e₀`,
  -- locality `0`, row sums `e₀`; the averaged part `E = 0`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨Eloc, hE⟩ : ∃ Eloc : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      Eloc = diagonal (Pi.single ((0, 0), κ₀) (((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < e₀ / layerScale L 2 Ω' 0 ^ 2 := div_pos he₀0 (pow_pos hℓ 2)
  have hEH : Eloc.IsHermitian := by
    rw [hE]
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    change star _ = _
    funext b
    rw [Pi.star_apply, Pi.single_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hE0 : Eloc ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hnorm : ‖(layerScale L 2 Ω' 0 : ℂ) * ((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = e₀ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (e₀ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * Eloc *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = e₀ := by
    rw [hE, diagonal_mul_diagonal_single_mul_diagonal,
      l2_blockSchurNorm_diagonal_single hw₁ hw]
    exact hnorm
  have hsupp : ∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω' (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0 := by
    intro b b' hbb
    by_cases h : b = b'
    · subst h
      exact (layerDist_self (Nat.cast_nonneg L) _).le
    · exact (hbb (by rw [hE]; exact diagonal_apply_ne _ h)).elim
  have hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀ := by
    intro b
    have hz : ∀ b' ∈ (univ : Finset (((Fin 4 →
        ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)), b' ≠ b →
        ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 = 0 := fun b' _ hb' ↦ by
      rw [hE, diagonal_apply_ne _ (Ne.symm hb'), norm_zero, zero_mul]
    rw [Finset.sum_eq_single_of_mem b (mem_univ b) hz, hE, diagonal_apply_eq]
    by_cases h : b = ((0, 0), κ₀)
    · subst h
      rw [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      refine le_of_eq ?_
      calc e₀ / layerScale L 2 Ω' 0 ^ 2 * layerScale L 2 Ω' 0 ^ 2
          = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
        _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
    · rw [Pi.single_eq_of_ne h, norm_zero, zero_mul]
      exact he₀0.le
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL e₀ (sB / 2) he₀K
    (half_pos hsB).le ht1 htν hbud Eloc hEH hSES.le 0 e₀ he₀0.le hsupp hrow μ hμ0 hμt hμδ
    hμν hθμ hcountμ hsmall
  exact ⟨ν, μ, e₀, p, towerSize L 2 (p - 2), inferInstance, Ω, U, Eloc, hK₃, hν, hsB, hμ0, hμs,
    heK, he₀def.symm, he₀0, rfl, hp, hΩds, hΩ2, hΩ1', hU, hne, hcε, hrs.trans hϱm, hEH,
    hE0,
    he₀0.trans_eq hSES.symm, hSES.le, hsupp, hrow, key⟩

end LatticeGauge

/-- info: 'LatticeGauge.EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.EventuallyChosenAt.of_eventually_le_pow_m₁'_of_mul_le

/--
info: 'LatticeGauge.exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_fun_eventuallyChosenAt_pathHolonomy_smul_covariantDiff_inv_add_le_local

/-- info: 'LatticeGauge.bootstrapSmallness_codiff_local_le_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.bootstrapSmallness_codiff_local_le_of_le

/--
info: 'LatticeGauge.exists_fun_eventuallyChosenAt_pathHolonomy_smul_inv_codiff_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_fun_eventuallyChosenAt_pathHolonomy_smul_inv_codiff_add_le_local
