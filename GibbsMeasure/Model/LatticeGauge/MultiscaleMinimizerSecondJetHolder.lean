/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementGradientHolder

/-!
# The transported Hölder bounds for `(Δ_a - Δ^{(2)})⁻¹` and its constrained minimiser

T. Bałaban, CMP 99 (1985), 389. With `Ξ` the carrier's matrix of second jets of the averages at a
real multiplier (the print's `Δ^{(2)}` of (3.134), (3.136), p. 422) and
`T = G⁻¹(Qb) + Δ' - Ξ = Δ_a - Δ^{(2)}`, this file proves the first entry of (3.43), p. 398, for
`T⁻¹` and the third entry of (3.133), p. 422, for the density kernel of the constrained minimiser
`H = constrainedMinimizer T⁻¹ Qb`, at every small real multiplier, each with one constant for all
`0 ≤ β ≤ β₀ < 1` (the print's `B₀(β₀)`):

* `exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le`: on a source in one
  cell, `C(β₀) (Z_β + Z) ℓ(y)^{1-β} |w|^β M₀ e^{-δ₀ D(r(y), c)}`, from the value, covariant gradient
  and Hodge-Laplace bounds of `T⁻¹` at `Ξ` (`exists_laplacian_inv_hessianCurlDefect_sub_le`);
* `exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le`: on a source of `X_p`;
* `exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le`: on `Qbᴴ g`, `g` on one
  coarse bond;
* `exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le`: the density kernel `H m g`,
  in the weights of the third entry of (3.133),
  `C(β₀) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-λ D(y, a_c)} ‖g‖`;
* `pathHolonomy_grad_constrainedMinimizer_mul_sub_curved_witness`: its hypotheses and conclusion
  together at a curved background with a nonvanishing real multiplier.

Each is the bound at `Ξ = 0` of `MultiscaleGaugeComplementGradientHolder` (its `_of_le` form) with
the multiplier threaded through: the Hodge-Laplace bound of `T⁻¹` holds at `Ξ`, which the print
excludes only for the pulled operators `G`, `G₁` (Theorem 3.12, p. 423).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes, in the
place of (3.35); the averages are a READING of `Q_j(U)` of (3.15), and `Ξ` is built from the second
jets of the carrier's coordinate `towerNewCoord`, a READING of `C^{(2)}_j` of (3.136); the
multiplier is any real one in the class `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `B_φ ≤ B_*`. NOT
stated here: the third entry of (3.133) for the columns of the print's `H₁` (the constrained
minimiser of the PULLED form at `Δ - Δ^{(2)}`, (3.128)-(3.129), p. 421).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40)–(3.45), pp. 397–398, (3.111)–(3.138), pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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
/-- Said first: as `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le` (its
readings of the print, its one constant `C(β₀)` for `0 ≤ β ≤ β₀ < 1`); `Ξ` and the multiplier class
as in `exists_pointwise_inv_hessianCurlDefect_sub_le` (a READING of `C^{(2)}_j` of (3.136)).

**The first entry of (3.43) for `(G⁻¹(Qb) + Δ' - Ξ)⁻¹` at the print's objects, on a source in one
cell, at every small real multiplier, with one constant for all `0 ≤ β ≤ β₀ < 1`** (T. Bałaban,
CMP 99 (1985), 389, (3.43), p. 398): for `L ≥ 3`, `a > 0` and an observation radius `R` there are
constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `δ₀ > 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound
before the volume, the depth, the geometry, the separation, the background, the multiplier, `β₀`
and `β`, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le`, for every real
multiplier `φ` with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `0 ≤ B_φ ≤ B_*`, and `Ξ` its matrix of
second jets, `T = G⁻¹(Qb) + Δ' - Ξ` is invertible and its bound holds with `C(β₀)`. Proof: that
proof, with the value, covariant-gradient and Hodge-Laplace bounds of
`exists_laplacian_inv_hessianCurlDefect_sub_le` at `φ` in the place of those at `Ξ = 0`. -/
theorem exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le
    [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < Bs ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨C₀, C₄, δ₀, hC₀, hC₄, hδ₀, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_laplacian_inv_hessianCurlDefect_sub_le b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨ε₀, hε₀, Cq, hCq, HL⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le (κ := κ) (ι := ι) R
  obtain ⟨Cρ, hCρ, hρ⟩ : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ u : unitary A,
      ‖(𝒜 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : A) - 1‖ :=
    ⟨_, by positivity, selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb⟩
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨ε₁, hε₁, hε₁s, hε₁0⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ εs ∧ (L : ℝ) ^ 2 * (Cρ * ε₁) ≤ ε₀ := by
    have hm0 : 0 < min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1))) :=
      lt_min hεs (div_pos hε₀ (by positivity))
    refine ⟨min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1))), hm0, min_le_left _ _, ?_⟩
    have hm := min_le_right εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1)))
    calc (L : ℝ) ^ 2 * (Cρ * min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1)))) ≤
          (L : ℝ) ^ 2 * (Cρ + 1) * min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le)
            hLsq.le
      _ ≤ ε₀ := (le_div_iff₀' (by positivity)).1 hm
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hκr : 0 ≤ Cρ * ε₁ := mul_nonneg hCρ hε₁.le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β =
      ((32 / (1 - β) * ((C₄ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε₁) *
      Real.exp (δ₀ * (2 * Fintype.card ι + 2)) * C₀) +
      2 * Fintype.card ι * (1 + Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) * (C₀ * L) +
      (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) +
      Fintype.card ι * (Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁)) ^ 2) +
      3 * Fintype.card ι * (Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) ^ 2) * (C₀ * (L : ℝ) ^ 2)) +
      2 * (Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) * (C₀ * L) +
      ((Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
      6 * (1 + 2 * Fintype.card ι)) * (Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) +
      (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
      ((L : ℝ) ^ 2 * (Cρ * ε₁) + 12 * (Cq * ((L : ℝ) ^ 2 * (Cρ * ε₁))) ^ 2))) * (C₀ *
        (L : ℝ) ^ 2)) +
      2 * (C₀ * L)) *
      Real.exp (δ₀ * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        L + 2 * Fintype.card ι)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, δ₀, Bs, ε₁, max ϱs (max 1 (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) +
      6) + 2) : ℕ) : ℝ) * L)), νs, hδ₀, hBs, hε₁, fun β hβ0 hβ1 ↦ ?_,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg (covariantDiff_holder_const_nonneg hd hL0 hκr hCq hC₄ hC₀ hC₀
      (div_nonneg (by norm_num) (by linarith))) (Real.exp_pos _).le
  intro T
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : 1 ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱr : 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
      ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have HT := H N K k Ω hgeom hkK hN ϱ hϱs hsep W ε hε0 (hε.trans hε₁s) hW Qb hQb
    φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ
  refine ⟨HT.1, fun c hc f hf M₀ hM₀ β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦
    ?_⟩
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (0, Classical.arbitrary ι))
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε₁ / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl =
        𝒜 (plaquetteHolonomy (Pi.single · 1) W pl) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ 𝒜 _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ := hρ _
      _ ≤ Cρ * (ε₁ / layerScale L k Ω pl.site ^ 2) :=
          mul_le_mul_of_nonneg_left ((hW pl).trans
            (div_le_div_of_nonneg_right hε (sq_nonneg _))) hCρ
      _ = Cρ * ε₁ / layerScale L k Ω pl.site ^ 2 := by ring
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 :=
    fun x μ ↦ layer_add_single_le hgeom hsep hϱ1 x μ
  have HTc := HT.2 c hc f hf M₀ hM₀
  have key := HL L β₀ β hβ0 hββ₀ hβ₀1 (towerSize L N K) k Ω ϱ hgeom hadj hϱr hsep
    (fun l ↦ 𝒜 (W l))
    (Cρ * ε₁) hκr hε₁0 hUρ (fun s ↦ (T⁻¹ *ᵥ f) ⟨s, Or.inl (mem_univ _)⟩) c δ₀ (C₄ * M₀)
    (C₀ * M₀) (C₀ * M₀) hδ₀.le (mul_nonneg hC₀ hM0) (mul_nonneg hC₀ hM0)
    (fun z μ ↦ (HTc z μ).1) (fun z ν' μ ↦ (HTc z ν').2.1 μ) (fun z ν' ↦ (HTc z ν').2.2)
    y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  rw [hCf β₀]
  exact key.trans_eq (covariantDiff_holder_bound_eq_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le` (its
readings of the print, its multiplier class, its one constant `C(β₀)`).

**The first entry of (3.43) for `(G⁻¹(Qb) + Δ' - Ξ)⁻¹` at the print's objects, on a source of
`X_p`, at every small real multiplier, with one constant for all `0 ≤ β ≤ β₀ < 1`**: the bound of
`exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le` for
`T = G⁻¹(Qb) + Δ' - Ξ`, its rate `δ₀ / 4` and its constant built from that of
`exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le`, `B_*` that of the
latter. Proof: the cell sum of that proof, with the one-cell bound at `φ`. -/
theorem exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < Bs ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlg0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  obtain ⟨Cf₁, δ₀, Bs, εs, ϱs, νs, hδ₀, hBs, hεs, hCf₁, H⟩ :=
    exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le b τ htr hb
      (ι := ι) (κ := κ) hL ha R
  have ha₁ : 0 ≤ 2 * (p.natAbs : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hlg0) hδ₀.le
  have ha₂ : 0 ≤ 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hlg0) hδ₀.le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Fintype.card ι * (Cf₁ β *
      Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
      Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, δ₀ / 4, Bs, εs,
    max ϱs (2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀), νs, div_pos hδ₀ (by norm_num),
    hBs, hεs,
    fun β hβ0 hβ1 ↦ ?_, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb
      φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf₁ β hβ0 hβ1)
      (Real.exp_pos _).le) (pow_nonneg hL0 _)) (Real.exp_pos _).le) (layerSumConst_nonneg _ _ _))
  intro T
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have HT := H N K k Ω hgeom hkK hN ϱ hϱs hsep W ε hε0 hε hW Qb hQb φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ
  refine ⟨HT.1, fun lam hlam0 hlam c₀ s A' hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν
    μ' x w ↦ ?_⟩
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  have hA' : 0 ≤ A' := by
    have h0 := (norm_nonneg _).trans (hs 0 (Classical.arbitrary ι))
    have h1 : 0 < layerScale L k Ω 0 ^ p := zpow_pos (layerScale_pos hgeom.one_le 0) p
    exact (mul_nonneg_iff_of_pos_right h1).1
      ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0)
  have hconv : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c),
      Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) ≤
        Real.exp (δ₀ * Fintype.card ι) *
          Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) := by
    intro c hc
    have h1 := infLayerDist_cellSites_le hc y
    have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (layerCorner L k Ω y) c
    have h3 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
    rw [layerDist_comm hL0] at h3
    have h5 : infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y ≤
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) c +
          Fintype.card ι := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hδ₀.le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  let V : ((((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod (towerSize L N K) ↦ (z, μ')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).mulVecLin ∘ₗ
          LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩ :
              BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) ∘ₗ
            (T⁻¹).mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
                ((ι → ZMod (towerSize L N K)) × ι) × κ)
  have hcell : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → (∀ q, ‖euclideanField f q‖ ≤ m₀) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              V f (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • V f x‖ ≤
          Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (δ₀ * Fintype.card ι) *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) *
            m₀ := by
    intro c hc f m₀ hf hm
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm (0, Classical.arbitrary ι))
    have Hc := HT.2 c hc (fun b ↦ f b.1) (fun i hi ↦ hf i.1 hi) m₀ (fun q ↦ hm q) β₀ β hβ0
      hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
    have hX : 0 ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf₁ β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ))
        (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hm0
    calc _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := Hc
      _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          (Real.exp (δ₀ * Fintype.card ι) *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              y))) :=
        mul_le_mul_of_nonneg_left (hconv c hc) hX
      _ = _ := by ring
  have hsum : 2 * (Fintype.card ι : ℝ) * Real.log L ≤ δ₀ / 4 / 2 * (ϱ - 1) := by
    have h1 : 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    have e : δ₀ / 4 / 2 * (16 * (Fintype.card ι : ℝ) * Real.log L / δ₀) =
        2 * (Fintype.card ι : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ₀ - lam - δ₀ / 4) * (ϱ - 1) := by
    have h1 : 2 * (p.natAbs : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    have e : δ₀ / 2 * (2 * (p.natAbs : ℝ) * Real.log L / δ₀) =
        (p.natAbs : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hK : 0 ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
      Real.exp (δ₀ * Fintype.card ι) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf₁ β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ))
      (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le
  have key := norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow hgeom hsep hϱ1 V
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ζ x
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) y hK hcell p hlam0
    (b := δ₀ / 4) (div_pos hδ₀ (by norm_num)) hrate hsum c₀
    (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) hA' hs
  refine key.trans ?_
  have hex : Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hY : 0 ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
      (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
      layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) :=
    mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (pow_nonneg hL0 _)) (layerSumConst_nonneg _ _ _)) hA') (zpow_nonneg hℓ.le p))
      (Real.exp_pos _).le)
  rw [hCf β₀]
  calc _ = (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hex hY
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le` (its
readings of the print, its multiplier class, its one constant `C(β₀)`).

**The transported Hölder bound of the covariant differences of `T⁻¹ Q_meanᴴ g`, `g` on one coarse
bond, for `T = G⁻¹(Qb) + Δ' - Ξ` at the print's objects, at every small real multiplier, with one
constant for all `0 ≤ β ≤ β₀ < 1`**: the bound of
`exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le` at this `T`. Proof:
that proof, with `exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le` at `p = 0`
and at `φ`. -/
theorem exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₁ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₁ ∧ 0 < Bs ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
                  (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
                  Qb).submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
              (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
              Qb).submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨Cf₂, lam₀, Bs, εs₂, ϱs₂, νs₂, hlam₀, hBs, hεs₂, hCf₂, H2⟩ :=
    exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha R 0
  obtain ⟨KQ, _CΞ, hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 1 one_pos
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Cf₂ β * (KQ *
      Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        2 * Fintype.card ι))) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, lam₀, Bs, min εs₂ α₂, max (max ϱs₂ ϱ₃)
      (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L), max νs₂ ν₂, hlam₀,
    hBs, lt_min hεs₂ hα₂, fun β hβ0 hβ1 ↦ ?_,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg (hCf₂ β hβ0 hβ1) (mul_nonneg hKQ (Real.exp_pos _).le)
  intro T u g hg β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hϱ₂ : ϱs₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱ₃ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱR : 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hN₂ : νs₂ ≤ N := (le_max_left _ _).trans hN
  have hN₃ : ν₂ ≤ N := (le_max_right _ _).trans hN
  have hεα : ε ≤ α₂ := hε.trans (min_le_right _ _)
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have HT := H2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 (hε.trans (min_le_left _ _)) hW Qb hQb
    φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (by exact_mod_cast hL1) _
  have hG0 : 0 ≤ √(∑ r', ‖g r'‖ ^ 2) := Real.sqrt_nonneg _
  have hdg : diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *ᵥ g =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) • g := by
    funext r'
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hr' : g r' = 0
    · simp [hr']
    · rw [hg r' hr']
  have hQm : ∀ q : (ι → ZMod (towerSize L N K)) × ι,
      euclideanField ((diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K)))
        L k Ω × κ ↦ (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          Qb)ᴴ *ᵥ g) q =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) •
        euclideanField (Qbᴴ *ᵥ g) q := by
    intro q
    rw [conjTranspose_lineMean_eq, ← mulVec_mulVec, hdg, mulVec_smul]
    ext i
    simp [euclideanField]
  have hcol : ∀ q : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (Qbᴴ *ᵥ g) q‖ ≤
      KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) *
        Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          2 * Fintype.card ι)) *
        Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
              (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
        √(∑ r', ‖g r'‖ ^ 2) := by
    intro q
    have hpos : 0 ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) := mul_nonneg hKQ hm.le
    by_cases hq : (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * (L : ℝ) ^ (u.1.1.1 : ℕ) <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist q.1 u.1.1.2 : ℝ)
    · have h0 := norm_euclideanField_conjTranspose_mulVec_le_of_block Qb u hg q (K := 0)
        (le_of_eq (by rw [Hc.1 u q hq, _root_.norm_zero]))
      rw [zero_mul] at h0
      exact h0.trans (mul_nonneg (mul_nonneg (mul_nonneg hpos (Real.exp_pos _).le)
        (Real.exp_pos _).le) hG0)
    · have hgeo := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hϱR u
        (not_lt.1 hq)).2
      rw [layerDist_comm hL0] at hgeo
      have h3 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block q.1
      rw [layerDist_comm hL0] at h3
      have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 q.1
        (layerCorner L k Ω q.1) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
          else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
            (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))
      have hD : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
              (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) ≤
          (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L + 2 * Fintype.card ι := by
        linarith
      have h1 := norm_euclideanField_conjTranspose_mulVec_le_of_block Qb u hg q (Hc.2.2.1 u q)
      have hlD := mul_le_mul_of_nonneg_left hD hlam₀.le
      have he : 1 ≤ Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
            2 * Fintype.card ι)) *
          Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        linarith
      calc ‖euclideanField (Qbᴴ *ᵥ g) q‖
          ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) := h1
        _ ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) *
            (Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              2 * Fintype.card ι)) *
            Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))))) :=
          le_mul_of_one_le_right (mul_nonneg hpos hG0) he
        _ = _ := by ring
  have hkey : (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ * (L : ℝ) ^ (u.1.1.1 : ℕ) =
      (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
  have hs : ∀ (z : ι → ZMod (towerSize L N K)) (ν₀ : ι),
      ‖euclideanField (fun q ↦ ((((diagonal (fun r' : LevelBond (univ : Finset
          (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Qb).submatrix
              id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ
              g) ⟨q, Or.inl (mem_univ _)⟩) (z, ν₀)‖ ≤
        KQ * Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          2 * Fintype.card ι)) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          √(∑ r', ‖g r'‖ ^ 2) * layerScale L k Ω z ^ (0 : ℤ) *
          Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
    intro z ν₀
    rw [zpow_zero, mul_one]
    change ‖euclideanField ((diagonal (fun r' : LevelBond (univ : Finset
        (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Qb)ᴴ *ᵥ g)
      (z, ν₀)‖ ≤ _
    rw [hQm (z, ν₀), norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc := hcol (z, ν₀)
    dsimp only at hc
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
    rw [← hkey]
    ring
  have key := HT.2 lam₀ hlam₀.le le_rfl
    (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))
    ((((diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Qb).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
    (KQ * Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      2 * Fintype.card ι)) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      √(∑ r', ‖g r'‖ ^ 2)) hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  rw [← mulVec_mulVec, hCf β₀]
  refine key.trans_eq ?_
  rw [zpow_zero, mul_one]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le` (its
readings of the print, its multiplier class, its one constant `C(β₀)`). The operator is the
un-pulled `T = Δ_a - Δ^{(2)}`: this bounds the density kernel of its constrained minimiser, the
first term of the columns of the print's `H₁` ((3.129), p. 421) through `G₀ = T⁻¹`; the Ward
correction of the pulled form at `Δ - Δ^{(2)}` is not bounded here.

**The third entry of (3.133) for the density kernel of the constrained minimiser of
`Δ_a - Δ^{(2)}` at the print's objects, at every small real multiplier, with one constant for all
`0 ≤ β ≤ β₀ < 1`** (T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422, in the weights
`(‖ζ‖^ξ_β + |ζ|) (L^jη)^{-1-β} (L^{j'}η)^{-d}`, the carrier's normalisation `m_c = L^{j(c)}`): for
`L ≥ 3`, `a > 0` and an observation radius `R` there are `C(β) ≥ 0` (`0 ≤ β < 1`), a rate
`λ > 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry,
the separation, the background, the multiplier, `β₀` and `β`, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le` and for every real
multiplier `φ` with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `0 ≤ B_φ ≤ B_*`, its bound holds for
`H = constrainedMinimizer T⁻¹ Qb`, `T = G⁻¹(Qb) + Δ' - Ξ`, with `C(β₀)`. Proof: that proof, with
`exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le` and the blocks of
`m (Qb T⁻¹ Qbᴴ)⁻¹ m` by `exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le`, both
at `φ`; `B_*` the smaller of their two budgets. -/
theorem exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₂ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₂ ∧ 0 < Bs ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = c) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                    κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨Cf₃, lam₁, Bs₃, εs₃, ϱs₃, νs₃, hlam₁, hBs₃, hεs₃, hCf₃, H3⟩ :=
    exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le b τ htr hb
      (ι := ι) (κ := κ) hL ha R
  obtain ⟨C₉, δ₉, hC₉, hδ₉, Bs₉, εs₉, ϱs₉, νs₉, hBs₉, hεs₉, H9⟩ :=
    exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hr₀ : 0 < min lam₁ δ₉ := lt_min hlam₁ hδ₉
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hXd : 0 ≤ 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlg) hr₀.le
  have hX1 : 0 ≤ 8 * Real.log L / min lam₁ δ₉ :=
    div_nonneg (mul_nonneg (by norm_num) hlg) hr₀.le
  have hB₉ : 0 ≤ C₉ * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    mul_nonneg hC₉ (Real.rpow_nonneg (Nat.cast_nonneg L) _)
  have hK₉ : 0 ≤ 2 * (Fintype.card ι : ℝ) *
      layerSumConst (Fintype.card ι) L (min lam₁ δ₉ / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (layerSumConst_nonneg _ _ _)
  refine ⟨fun β ↦ Cf₃ β * (C₉ * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min lam₁ δ₉ / 2)),
    min lam₁ δ₉ / 4, min Bs₃ Bs₉, min εs₃ εs₉,
    max (max ϱs₃ ϱs₉) (2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ +
      8 * Real.log L / min lam₁ δ₉), max νs₃ νs₉, div_pos hr₀ (by norm_num),
    lt_min hBs₃ hBs₉, lt_min hεs₃ hεs₉, fun β hβ0 hβ1 ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hCf₃ β hβ0 hβ1) hB₉) (sq_nonneg _)) hK₉,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ ↦ ?_⟩
  intro T c g hg β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₉ : ϱs₉ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱr : 2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ +
      8 * Real.log L / min lam₁ δ₉ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hN₃ : νs₃ ≤ N := (le_max_left _ _).trans hN
  have hN₉ : νs₉ ≤ N := (le_max_right _ _).trans hN
  have hϱ1 : 1 < ϱ := by linarith only [hϱr, hXd, hX1]
  have hpos1 : (0 : ℝ) < ϱ - 1 := by linarith only [hϱ1]
  have h8a : 8 * Real.log L / min lam₁ δ₉ ≤ ϱ - 1 := by linarith only [hϱr, hXd]
  have h8d : 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ ≤ ϱ - 1 := by
    linarith only [hϱr, hX1]
  have hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min lam₁ δ₉ := by
    rw [← mul_div_assoc, div_le_iff₀ hpos1]
    exact (div_le_iff₀' hr₀).1 h8a
  have hcond : 2 * Fintype.card ι * Real.log L ≤ min lam₁ δ₉ / 2 / 2 * (ϱ - 1) := by
    have h := (div_le_iff₀' hr₀).1 h8d
    calc 2 * (Fintype.card ι : ℝ) * Real.log L = 8 * Fintype.card ι * Real.log L / 4 := by ring
      _ ≤ min lam₁ δ₉ * (ϱ - 1) / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = min lam₁ δ₉ / 2 / 2 * (ϱ - 1) := by ring
  have HT3 := H3 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 (hε.trans (min_le_left _ _)) hW Qb hQb
    φm Bφ hBφ0 (hBφs.trans (min_le_left _ _)) hφ hφr Ξ hΞ
  have H9' := H9 N K k Ω hgeom hkK hN₉ ϱ hϱ₉ hsep W ε hε0 (hε.trans (min_le_right _ _)) hW Qb
    hQb φm Bφ hBφ0 (hBφs.trans (min_le_right _ _)) hφ hφr Ξ hΞ
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  exact norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows hgeom hϱ1 hsep T⁻¹ Qb
    (fun l ↦ 𝒜 (W l)) ζ ν μ' x w (β := β) (hCf₃ β₀ hβ₀0 hβ₀1) hB₉ (add_nonneg hZβ hZ) hlam₁ hδ₉
    hθ hcond y (fun u g' hg' ↦ HT3 u g' hg' β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x
      w) H9' c hg

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb


/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_curved_witness`; depth `K = k = 1`; the
data of `towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of `exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le` hold
together at a curved background with a nonvanishing real multiplier, and its conclusion holds
there**: for `L ≥ 3`, directions `μ₀ < ν₀`, `a > 0` and an observation radius `R`, with the
theorem's `C(β)` and rate `λ > 0`, there are a base `N + 1`, a geometry `Ω` with a coarse bond, a
background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site,
and a real multiplier `φ` that vanishes nowhere, such that the transported Hölder bound of the
covariant differences of `H m g`, `H = constrainedMinimizer T⁻¹ Qb`, `T = G⁻¹(Qb) + Δ' - Ξ`, holds
with `C(β₀)` for every `g` on one coarse bond, every `0 ≤ β ≤ β₀ < 1`, cutoff, word and site. The
theorem is applied at `N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*` and `B_φ = B_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background with a
nonvanishing multiplier at the bound `B_*`; its regime-dependent hypotheses are compiled
implications inside the theorem; (iii) non-degeneracy: the curvature, a coarse bond and the
nonvanishing of the multiplier are stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0`, a
nonzero `H m g` or a lower bound. -/
theorem pathHolonomy_grad_constrainedMinimizer_mul_sub_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₂ : ℝ, 0 < lam₂ ∧ (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω
            (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) (g : LevelBond
        (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = c)
        → ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 → ∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ζ : (ι →
        ZMod (towerSize L (N + 1) 1)) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) → (∀ z, ζ z ≠ 0 →
        torusDist y z ≤ R * layerScale L 1 Ω y) → (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
        layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) → ∀ (ν μ' : ι) (x : ι →
        ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)), ‖((pathHolonomy (Pi.single · 1 : ι → ι
        → ZMod (towerSize L (N + 1) 1)) (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ]
        EuclideanSpace ℂ κ)) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (ζ (pathEnd (Pi.single ·
        1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w) • euclideanField (torusDiffMatrix (fun l ↦ 𝒜
        (W l)) *ᵥ fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val : BondOn (univ :
        Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) * diagonal (fun r : LevelBond (univ :
        Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) :
        ℂ))) *ᵥ g) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (pathEnd (Pi.single · 1 : ι → ι → ZMod
        (towerSize L (N + 1) 1)) x w, μ')) - ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l))
        *ᵥ fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val : BondOn (univ : Finset
        (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) * diagonal (fun r : LevelBond (univ : Finset (ι
        → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
        ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ Cf β₀ * (Zβ + Z) * layerScale L 1 Ω y ^
        (1 - β) * (w.length : ℝ) ^ β * (layerScale L 1 Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^
        Fintype.card ι)⁻¹ * Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι
        ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y (if layer 1 Ω c.1.1.2 =
        c.1.1.1 then c.1.1.2 else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod
        (towerSize L (N + 1) 1))))) * √(∑ r, ‖g r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨Cf, lam₂, Bs, εs, ϱs, νs, hlam₂, hBs, hεs, hCf, H⟩ :=
    exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha R
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, hne, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨Cf, lam₂, hlam₂, hCf, νs, Ω, W, φm, hcurv, hne, hφ0, hφr, ?_⟩
  intro Qb Ξ
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_hessianCurlDefect_sub_le_zpow_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_grad_constrainedMinimizer_mul_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pathHolonomy_grad_constrainedMinimizer_mul_sub_curved_witness
