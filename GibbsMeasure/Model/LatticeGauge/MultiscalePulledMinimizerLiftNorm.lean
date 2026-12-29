/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapKernel

/-!
# The value bound (46) of the lift of the constrained minimiser of the pulled form

T. Bałaban, CMP 102 (1985), 277, (46), p. 285: the operator `H` of the chart has
`|H B| ≤ B₀ (L^j η)⁻¹ |B|` on `Ω_j`. Here `H` is the lift `retainedLift S b R H₀` of the
constrained minimiser `H_π` of the pulled form of T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420,
on the retained rows of a domain sequence (its kernel is
`exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette`), and the bound is read in the
layered units `ℓ(l) = L^{j(l)}`.

* `exists_norm_retainedLift_pullbackGauge_le_of_plaquette`: `ℓ(l) ‖(H w)(l)‖ ≤ (η₀ + η₁ ε_J) ‖w‖`
  on every scaled space, and `‖H‖ ≤ η₀ + η₁ ε_J` on every scaled space without derivative part
  whose link weights are at most `ℓ`, with the constants chosen before the volume, the depth, the
  domains and the background;
* `exists_curved_plaquette_current_const_univ`: a curved background with small plaquettes and a
  small current on the geometry of depth `1` whose domains are the whole torus (a domain sequence);
* `retainedLift_pullbackGauge_chart_premises_curved_witness`: the block-sum form of the first clause
  of (45), (46) and the kernel bound of the lift hold together at that curved background.

AGAINST THE PRINT, FIRST: the readings of
`exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` (the averages a READING of
`Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35) with the bound
`ε_J ℓ⁻³` of the current; `L ≥ 3`). The derivative part of (46), `|∇ H B| ≤ B₀ (L^j η)⁻² |B|`,
is not stated here.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.126), p. 420.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (45)–(46), p. 285.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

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

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` (the averages
a READING of `Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35), with the
bound `ε_J ℓ⁻³` of the current; `L ≥ 3`), at the depth `K` of a domain sequence; the VALUE part of
(46) only, read in the layered units `ℓ(l) = L^{j(l)}`; the operator norm is on the scaled spaces
without derivative part whose link weights are at most `ℓ` (among them the one with the link
weights `ℓ`, which `exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer`
reads). The derivative part of (46) is not stated here.

**The value part of (46) for the lift of the constrained minimiser of the pulled form, with the
constants chosen before the plaquette constant and the constant of the current** (T. Bałaban,
CMP 102 (1985), 277, (46), p. 285, `|H B| ≤ B₀ (L^j η)⁻¹ |B|` on `Ω_j`, for `H = H_π` of CMP 99
(1985), 389, (3.126), p. 420, on the retained rows): for `L ≥ 3` and `a > 0` there are
`η₀, η₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour
algebra with `b`, `τ`, `proj`, such that on every domain sequence `Ω` of depth `K` with `N ≥ ν_*`,
`ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at
most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with the print's objects at the depth `K` and `H₀` the matrix of
`H_π` on the columns of the retained rows times `diag(L^{d (K - j)})`, the lift
`H = retainedLift S b (retainedBonds L N K Ω) H₀` has `ℓ(l) ‖(H w)(l)‖ ≤ (η₀ + η₁ ε_J) ‖w‖` on
every scaled space `S`, for every datum `w` and fine link `l`, and `‖H‖ ≤ η₀ + η₁ ε_J` on every
scaled space `S` with `S.weight ≤ ℓ` and `S.derWeight = 0`. Proof: the kernel bound
`exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` at its largest rate `μ₀`, so
`δ₀ = μ₀ / 256`; `norm_layerScale_smul_toFun_le_of_rate_of_entry` at the rate `δ₀ / 2` and the sum
over the retained rows `sum_exp_neg_layerDist_retainedAnchor_le` at `δ₀ / 2`, with the separation
`ϱ_* ≥ 2 + 64 (d + 1) log L / δ₀`; the values of the lift do not depend on `S`
(`retainedLift_apply`); `ScaledSup.norm_le_iff`. -/
theorem exists_norm_retainedLift_pullbackGauge_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ η₀ ∧ 0 ≤ η₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      (∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        layerScale L K Ω l.site *
            ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l‖ ≤
          (η₀ + η₁ * εJ) * ‖w‖) ∧
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ l, S.weight l ≤ layerScale L K Ω l.site) → (∀ p, S.derWeight p = 0) →
        ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ := by
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := hL0
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  refine (exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ?_
  refine (h.2 μ₀ h.1 le_rfl).elim fun B₀ h' ↦ h'.elim fun B₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  have hδ : 0 < μ₀ / 8 / 32 := div_pos (div_pos h.1 (by norm_num)) (by norm_num)
  have hb2 : 0 < μ₀ / 8 / 32 / 2 := half_pos hδ
  have hb4 : 0 < μ₀ / 8 / 32 / 2 / 2 := half_pos hb2
  have hb8 : 0 < μ₀ / 8 / 32 / 2 / 2 / 4 := div_pos hb4 (by norm_num)
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = (L : ℝ) * (2 * Fintype.card ι * ((L : ℝ) *
      (1 + 2 / (μ₀ / 8 / 32 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (μ₀ / 8 / 32 / 2 / 2 / 4))) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    have h2b : 0 ≤ 1 + 2 / (μ₀ / 8 / 32 / 2 / 2) := by
      have := div_pos (two_pos : (0 : ℝ) < 2) hb4
      linarith
    exact mul_nonneg hLr.le (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hLr.le h2b) (layerSumConst_pos _ _ hL1 hb8).le))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (by positivity) hlog
  have hc : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  refine ⟨B₀ * L * Cs, B₁ * L * Cs, εs, εJs, max ϱs (2 + Y / (μ₀ / 8 / 32)), νs,
    mul_nonneg (mul_nonneg H.1 hLr.le) hCs0, mul_nonneg (mul_nonneg H.2.1 hLr.le) hCs0,
    H.2.2.1, H.2.2.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb
      Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ ↦ ?_⟩
  have hker := H.2.2.2.2 N K Mc hN ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε hε0 hεs hW εJ hεJ
    hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀
  have hρ2 : 2 + Y / (μ₀ / 8 / 32) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hX : μ₀ / 8 / 32 + Y ≤ μ₀ / 8 / 32 * (ϱ - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hρ2 hδ.le
    rw [mul_add, mul_div_cancel₀ Y hδ.ne'] at h1
    linarith only [h1]
  have hϱ1 : 1 < ϱ := by
    have : 0 ≤ Y / (μ₀ / 8 / 32) := div_nonneg hY0 hδ.le
    linarith only [hρ2, this]
  have hpos : 0 < ϱ - 1 := by linarith only [hϱ1]
  have hθ : Real.log L / (ϱ - 1) ≤ μ₀ / 8 / 32 - μ₀ / 8 / 32 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith only [hX, hY, hc, hlog, hδ]
  have hθ' : Real.log L / (ϱ - 1) ≤ μ₀ / 8 / 32 / 2 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith only [hX, hY, hc, hlog, hδ]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ₀ / 8 / 32 / 2 / 2 / 4 / 2 * (ϱ - 1) := by
    linarith only [hX, hY, hc, hlog, hδ]
  have hval : ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      layerScale L K Ω l.site *
          ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l‖ ≤
        (B₀ * L * Cs + B₁ * L * Cs * εJ) * ‖w‖ := by
    intro S w l
    have hℓ0 : 0 ≤ layerScale L K Ω l.site := (layerScale_pos hL0 _).le
    have hS : ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l =
        ScaledSup.toFun (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀
          w) l := by
      rw [retainedLift_apply, retainedLift_apply]
    obtain ⟨e, he⟩ : ∃ e : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ, e = fun p ↦
        Real.exp (-(μ₀ / 8 / 32 / 2 * layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
    have he0 : ∀ p, 0 ≤ e p := fun p ↦ by
      rw [he]
      exact (Real.exp_pos _).le
    have h1 : ‖((layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun (retainedLift
        (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀ w) l‖ ≤
        (B₀ + B₁ * εJ) * L * ∑ p, e p * ‖w p.1 p.2‖ := by
      rw [he]
      exact norm_layerScale_smul_toFun_le_of_rate_of_entry hΩ hϱ1
        (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀)
        (add_nonneg H.1 (mul_nonneg H.2.1 hεJ)) hθ (hker (layerCurlScaling A L K N Ω))
        (fun p ↦ w p.1 p.2) l
    have h2 : ∑ p, e p ≤ Cs := by
      rw [he]
      exact (sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hb2 hθ' hcond l.site).trans_eq
        hCs.symm
    have hc0 : 0 ≤ (B₀ + B₁ * εJ) * (L : ℝ) :=
      mul_nonneg (add_nonneg H.1 (mul_nonneg H.2.1 hεJ)) hLr.le
    calc layerScale L K Ω l.site *
          ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l‖
        = ‖((layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun (retainedLift
            (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀ w) l‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ0, hS]
      _ ≤ (B₀ + B₁ * εJ) * L * ∑ p, e p * ‖w p.1 p.2‖ := h1
      _ ≤ (B₀ + B₁ * εJ) * L * ∑ p, e p * ‖w‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (w p.1) p.2).trans (norm_le_pi_norm w p.1)) (he0 p)) hc0
      _ = (B₀ + B₁ * εJ) * L * (∑ p, e p) * ‖w‖ := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (B₀ + B₁ * εJ) * L * Cs * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc0) (norm_nonneg w)
      _ = (B₀ * L * Cs + B₁ * L * Cs * εJ) * ‖w‖ := by ring
  have hη : 0 ≤ B₀ * L * Cs + B₁ * L * Cs * εJ :=
    add_nonneg (mul_nonneg (mul_nonneg H.1 hLr.le) hCs0)
      (mul_nonneg (mul_nonneg (mul_nonneg H.2.1 hLr.le) hCs0) hεJ)
  refine ⟨hval, fun S hSw hSd ↦ ContinuousLinearMap.opNorm_le_bound _ hη fun w ↦ ?_⟩
  refine (ScaledSup.norm_le_iff (mul_nonneg hη (norm_nonneg w))).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hSw l) (norm_nonneg _)).trans (hval S w l)
  · rw [hSd p, zero_mul]
    exact mul_nonneg hη (norm_nonneg w)

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

/-- **A curved background of the uniform geometry of depth `1` with small plaquettes and a small
current**: for directions `μ₀ < ν₀`, every torus `(ℤ/n)^ι`, every `ε_* > 0` and every `π`, the
field of `exists_const_plaquetteHolonomy_le_and_ne` at `η = ε' L⁻²`,
`ε' = ε_* / (2 d ‖π‖ L³ + 1)`, has plaquettes within `ε' ℓ(p)⁻²` of `1` and current at most
`ε_J ℓ(l)⁻³`, `ε_J = 2 d ‖π‖ L³ ε' ≤ ε_*` (`norm_current_le_of_plaquette_layerScale_pow` at
`k = 1`), in the geometry of depth `1` whose domains are the whole torus (`ℓ = L`,
`layer_const_univ`), and its plaquette in the plane `(μ₀, ν₀)` is not `1` at any site. -/
theorem exists_curved_plaquette_current_const_univ {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {εs : ℝ} (hεs : 0 < εs) (proj : 𝕄 →L[ℂ] 𝕄) :
    ∃ (W : LatticeLink (ι → ZMod n) ι → unitary 𝕄) (ε εJ : ℝ),
      0 < ε ∧ ε ≤ εs ∧ 0 ≤ εJ ∧ εJ ≤ εs ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod n))) p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
          εJ / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod n))) l.site ^ 3) ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hc0 : 0 ≤ 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) := by positivity
  have hc1 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1 := by linarith
  have hε' : 0 < εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) := div_pos hεs hc1
  have hls : ∀ x : ι → ZMod n,
      layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod n))) x = (L : ℝ) ^ 1 := fun x ↦ by
    unfold layerScale
    rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod n) (Pi.single · 1) hμν
    (η := εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) / ((L : ℝ) ^ 1) ^ 2)
    (div_pos hε' (pow_pos (pow_pos hLr _) 2))
  have hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
        εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) /
          layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod n))) p.site ^ 2 := fun p ↦ by
    rw [hls]
    exact h1 p
  refine ⟨W, εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1),
    2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) *
      (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)), hε',
    div_le_self hεs.le (by linarith), mul_nonneg hc0 hε'.le, ?_, hW, fun l ↦ ?_, h3⟩
  · rw [mul_div_assoc', div_le_iff₀ hc1]
    linarith
  · exact norm_current_le_of_plaquette_layerScale_pow hL1 (k := 1)
      (Ω := fun _ ↦ (univ : Finset (ι → ZMod n))) (ϱ := 4 * L)
      (fun _ h1j hj1 ↦ absurd (h1j.trans_lt hj1) (lt_irrefl 1))
      (fun _ h1j hj1 ↦ absurd (h1j.trans_lt hj1) (lt_irrefl 1)) le_rfl proj W hε'.le hW l

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_const_univ`
(the `2 × 2` matrices; depth `K = 1`, the domains `Ω j = univ`, a domain sequence at every `M`,
`ϱ`), at the thresholds of the three theorems and the largest rate of the kernel theorem.

**The three properties of the lift of the constrained minimiser of the pulled form that the chart
theorem reads hold together at a curved background**: on a scaled space with the link weights `ℓ`
and no derivative part (one exists), the block-sum form of the first clause of (45)
(`exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette`), `‖H‖ ≤ η₀ + η₁ ε_J`
(`exists_norm_retainedLift_pullbackGauge_le_of_plaquette`) and the kernel bound
(`exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette`), in the premise shapes of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` (with `η = η₀ + η₁ ε_J`,
the constant `B₀ + B₁ ε_J` and the rate `μ / 256`).

Exercises: (i) premise satisfiability of the three theorems' hypotheses on the background and the
objects, jointly, at one curved background; their numeric regimes are compiled in their proofs;
(iii) non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site)
and `ε > 0` are stated in the same example. Not (ii). NOT shown: a retained row, a nonzero `H`,
`ε_J > 0`, or the conditions of the chart theorem on its radius. -/
theorem retainedLift_pullbackGauge_chart_premises_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ : ℝ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    ∃ (N : ℕ) (ϱ : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄)
      (ε εJ : ℝ), (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < ε ∧
      0 ≤ εJ ∧ ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∃ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι) 𝕄,
        (∀ l, S.weight l = layerScale L 1 Ω l.site) ∧ ∀ p, S.derWeight p = 0) ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 1 1 ϱ Ω,
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 1)
          ((Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι) 𝕄,
        (∀ l, S.weight l = layerScale L 1 Ω l.site) → (∀ p, S.derWeight p = 0) →
        (∀ (w : (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j → 𝕄) (j : Fin (1 + 1))
          (c : retainedBonds L (N + 1) 1 Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ w) l)) c.1 : selfAdjoint 𝕄) : 𝕄) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ w) l)) c.1 :
              selfAdjoint 𝕄) : 𝕄) = w j c) ∧
        ‖retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        ∀ (p : Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) (w : 𝕄)
          (l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) → 𝕄) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω l.site)
            (if layer 1 Ω (towerCorner L (N + 1) 1 p.1 p.2.1.site) = 1 - p.1 then
              towerCorner L (N + 1) 1 p.1 p.2.1.site
            else towerCorner L (N + 1) 1 p.1 p.2.1.site + (L ^ (1 - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            ((L : ℝ) ^ (1 - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun B₀ h' ↦ h'.elim fun B₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H4 ↦ ?_
  refine (exists_norm_retainedLift_pullbackGauge_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj).elim fun η₀ h' ↦ h'.elim fun η₁ h' ↦ h'.elim fun εs' h' ↦
      h'.elim fun εJs' h' ↦ h'.elim fun ϱs' h' ↦ h'.elim fun νs' H3 ↦ ?_
  obtain ⟨ϱc, εc, νc, hεc, H2⟩ :=
    exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hm : 0 < min (min εs εs') (min (min εJs εJs') εc) :=
    lt_min (lt_min H4.2.2.1 H3.2.2.1) (lt_min (lt_min H4.2.2.2.1 H3.2.2.2.1) hεc)
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L (max (max νs νs') νc + 1) 1)
      (L := L) hμν hm proj
  have hL0 : 0 < L := by omega
  refine ⟨μ, B₀, B₁, η₀, η₁, h.1, H4.1, H4.2.1, H3.1, H3.2.1, max (max νs νs') νc,
    max (max ϱs ϱs') ϱc, W, ε, εJ, hcurv, hε, hJ0, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hW, hJ,
    ⟨⟨fun l ↦ layerScale L 1 (fun _ ↦ univ) l.site, fun l ↦ layerScale_pos hL0 _, fun _ ↦ 0,
      fun _ ↦ le_rfl, 0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSw hSd ↦ ⟨?_, ?_, ?_⟩⟩
  · exact H2 (max (max νs νs') νc + 1) 1 1 ((le_max_right _ _).trans (Nat.le_succ _)) _ _ hΩ
      (le_max_right _ _) W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
        (hεm.trans ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _))) Qb hQb Wb hWb
      Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S
  · exact (H3.2.2.2.2 (max (max νs νs') νc + 1) 1 1
      (((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)) _ _ hΩ
      ((le_max_right _ _).trans (le_max_left _ _)) W ε hε.le
      (hεm.trans ((min_le_left _ _).trans (min_le_right _ _))) hW εJ hJ0
      (hJm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hJ Qb
      hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀).2 S (fun l ↦ (hSw l).le) hSd
  · exact H4.2.2.2.2 (max (max νs νs') νc + 1) 1 1
      (((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)) _ _ hΩ
      ((le_max_left _ _).trans (le_max_left _ _)) W ε hε.le
      (hεm.trans ((min_le_left _ _).trans (min_le_left _ _))) hW εJ hJ0
      (hJm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hJ Qb
      hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S

end Witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_retainedLift_pullbackGauge_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_retainedLift_pullbackGauge_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_curved_plaquette_current_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_curved_plaquette_current_const_univ

/-- info:
'LatticeGauge.Multiscale.retainedLift_pullbackGauge_chart_premises_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedLift_pullbackGauge_chart_premises_curved_witness

end LatticeGauge.Multiscale
