/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauSup

/-!
# The rough divergence `G′ D*` in weighted sup norms

The cell bound of `G′ D*` summed over the cells: `G′ D*` sends bond fields of size
`ℓ^q e^{-λ D(·, c₀)}` to site fields of size `ℓ^{q+1} e^{-λ D(·, c₀)}`.

* `Multiscale.norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells`: one geometry.
* `IsUniformAveragingFrame.exists_norm_landau_inv_conjTranspose_zpow_le`: `R G′ D*` for every
  uniformly averaging frame family, one constant for every geometry, field with small
  plaquettes and rate `λ ≤ λ₀`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **`G′ D* : X_q → Y_{q+1}` at one geometry**: if `G′ D*` sends every bond field read only on
the bonds leaving the cell of a corner `c`, with colour vectors of norm at most `m₀`, to a field of
size `B₁ ℓ(x) e^{-δ ρ_c(x)} m₀`, then it sends a bond field of size `A ℓ(y)^q e^{-λ D(y, c₀)}` to
one of size `B₁ L^{|q|} e^{(2λ + b) d} S(d, L, b) √d A ℓ(x)^{q+1} e^{-λ D(x, c₀)}`. -/
theorem norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (Dm : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ : ℝ} (hB₁ : 0 ≤ B₁)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ∀ x, ‖euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (q : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (q.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ l : (ι → ZMod n) × ι, ‖euclideanField J l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (x : ι → ZMod n) :
    ‖euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤
      B₁ * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * (√(Fintype.card ι) * A) *
          layerScale L k Ω x ^ (q + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hle : ∀ (g : (ι → ZMod n) × (ι × κ) → ℂ) (l : (ι → ZMod n) × ι),
      ‖euclideanField (fun m : ((ι → ZMod n) × ι) × κ ↦ g (m.1.1, (m.1.2, m.2))) l‖ ≤
        ‖euclideanField g l.1‖ := fun g l ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [euclideanField, PiLp.toLp_apply]
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun ν ↦ ∑ i : κ, ‖g (l.1, (ν, i))‖ ^ 2)
      (fun ν _ ↦ sum_nonneg fun i _ ↦ sq_nonneg _) (mem_univ l.2)
  have hf : ∀ y, ‖euclideanField (fun p : (ι → ZMod n) × (ι × κ) ↦ J ((p.1, p.2.1), p.2.2)) y‖ ≤
      √(Fintype.card ι) * A * layerScale L k Ω y ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = A * layerScale L k Ω y ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact mul_nonneg (mul_nonneg hA (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω)
        hgeom.one_le y).le q)) (Real.exp_pos _).le
    have hJy : ∀ ν : ι, ‖euclideanField J (y, ν)‖ ≤ X := fun ν ↦ by
      rw [hX]
      exact hJ (y, ν)
    have e1 : √(Fintype.card ι) * A * layerScale L k Ω y ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) = √(Fintype.card ι * X ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hX0, hX]
      ring
    rw [e1, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [euclideanField, PiLp.toLp_apply]
    rw [Fintype.sum_prod_type]
    calc ∑ ν : ι, ∑ i : κ, ‖J ((y, ν), i)‖ ^ 2 = ∑ ν : ι, ‖euclideanField J (y, ν)‖ ^ 2 := by
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          rfl
      _ ≤ ∑ _ν : ι, X ^ 2 := sum_le_sum fun ν _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hJy ν) 2
      _ = Fintype.card ι * X ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hB : 0 ≤ √(Fintype.card ι) * A := mul_nonneg (Real.sqrt_nonneg _) hA
  have h := norm_apply_le_of_forall_cell_zpow (κ := ι × κ) hgeom hsep hϱ
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin ∘ₗ Dmᴴ.mulVecLin ∘ₗ
      LinearMap.funLeft ℂ ℂ (fun m : ((ι → ZMod n) × ι) × κ ↦ (m.1.1, (m.1.2, m.2))))
    id (s := 1) hB₁ (fun c hc g m₀ hgc hgm z ↦ by
      have e : (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin ∘ₗ Dmᴴ.mulVecLin ∘ₗ
          LinearMap.funLeft ℂ ℂ (fun m : ((ι → ZMod n) × ι) × κ ↦ (m.1.1, (m.1.2, m.2)))) g z =
          euclideanField (G' *ᵥ (Dmᴴ *ᵥ fun m ↦ g (m.1.1, (m.1.2, m.2)))) z := rfl
      rw [e, id, _root_.zpow_one]
      exact hD c hc _ m₀ (fun l hl ↦ hgc _ hl) (fun l ↦ (hle g l).trans (hgm l.1)) z)
    q hlam hb hrate hsum c₀ (fun p : (ι → ZMod n) × (ι × κ) ↦ J ((p.1, p.2.1), p.2.2)) hB hf x
  have e2 : (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin ∘ₗ Dmᴴ.mulVecLin ∘ₗ
      LinearMap.funLeft ℂ ℂ (fun m : ((ι → ZMod n) × ι) × κ ↦ (m.1.1, (m.1.2, m.2))))
        (fun p : (ι → ZMod n) × (ι × κ) ↦ J ((p.1, p.2.1), p.2.2)) x =
      euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x := rfl
  rw [← e2]
  exact h

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **`R G′ D* : X_q → Y_{q+1}` at every uniformly averaging frame family**: if `Φ` is uniformly
averaging for `(φ, ρ)` at `(M₀, a, γ, ε₁, ϱ, C₀)`, `γ, ε₁ > 0`, `C₀ ≥ 0`, and
`‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` and every integer `q` there are `C ≥ 0`,
`λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that, for every geometry separated by `ϱ₀`, field with
plaquettes within `ε ℓ⁻²` of `1`, `ε ≤ ε₂`, rate `0 ≤ λ ≤ λ₀` and bond field `J` with
`‖J(y, ν)‖ ≤ A ℓ(y)^q e^{-λ D(y, c₀)}`, `‖(R G′ D* J)(x)‖ ≤ C A ℓ(x)^{q+1} e^{-λ D(x, c₀)}`. -/
theorem IsUniformAveragingFrame.exists_norm_landau_inv_conjTranspose_zpow_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (q : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField J l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J)) y.1) ⟨w, mem_univ _⟩) x‖ ≤
        C * A * layerScale L k Ω x ^ (q + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (q + 1)
  obtain ⟨Bc, δ, ϱe, hBc, hδ, HE⟩ :=
    hΦ.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell ha.le hγ (le_refl a)
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱe)
      (max ϱ (2 + (2 * q.natAbs + 16 * Fintype.card ι) * Real.log L / δ)) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (δ / 4) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱeϱ₀ : ϱe ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱr : 2 + (2 * q.natAbs + 16 * Fintype.card ι) * Real.log L / δ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * q.natAbs + 16 * Fintype.card ι) * Real.log L / δ := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * q.natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  have hlam₀δ : lam₀ ≤ δ / 4 := by
    rw [hlam₀]
    exact min_le_right _ _
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (by positivity)
  have hm : 0 ≤ (δ / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hpl : 0 ≤ (q.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrate : (q.natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  refine ⟨(1 + C₇) * (Bc * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι)), lam₀, ϱ₀, min ε₁ ε₇, ν₇,
    by positivity, hlam₀0, lt_min hε₁ hε₇, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε
      hεε hU lam hlam hlamle c₀ J A hJ x ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans (min_le_left _ _)
  have hεb : ε ≤ ε₇ := hεε.trans (min_le_right _ _)
  have hL0 : 0 < L := by omega
  have hD : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (J' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J' l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J' l‖ ≤ m₀) →
      ∀ x', ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J')) x'‖ ≤
        Bc * layerScale L k Ω x' * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x')) * m₀ := fun c hc J' m₀ hJc hJm x' ↦ by
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hJm (c, Classical.arbitrary ι))
    have h : ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
        ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          fun y ↦ ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J') y.1) 0) x'‖ ≤
        Bc * layerScale L k Ω x' * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x')) * m₀ :=
      HE N K k Ω hgeom hkK hM₀ ϱ₀ hϱeϱ₀ hϱϱ₀ hsep o ho ho' F hF U ε hε hεa hU
        (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) univ c (cellSites_nonempty hc) J'
        m₀ hm0 hJc hJm x'
    have e := inv_multiscaleOperatorOn_univ_mulVec (L := L) (k := k) (Ω := Ω)
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a
      ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J')
    rw [e] at h
    refine le_of_eq_of_le ?_ h
    congr 2
    generalize (multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J') = f
    funext z
    exact (Subtype.val_injective.extend_apply (fun y : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦ f y.1) 0 ⟨z, mem_univ z.1⟩).symm
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hJ (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 x) q)
      (Real.exp_pos _))
  have hrate' : (q.natAbs : ℝ) * Real.log L ≤ (δ - lam - δ / 4) * (ϱ₀ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hG := fun y ↦ Multiscale.norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells hgeom
    hϱ₀1 hsep (torusDiffMatrix (fun l ↦ ρ (φ (U l))))
    ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hBc hD q hlam
    (by positivity : (0 : ℝ) < δ / 4) hrate' hsum c₀ J hA hJ y
  generalize (multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
        ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J) = g at hG ⊢
  have hE := (H7 N K k Ω hgeom hkK hM₀ hν (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε hεb hU lam hlam
    (hlamle.trans hlam₀₇) c₀ g _ hG x).1
  generalize multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a = Rm at hE ⊢
  have he : euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
      (Rm *ᵥ fun y ↦ g y.1) ⟨w, mem_univ _⟩) x =
      euclideanField g x - euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
        ((1 - Rm) *ᵥ fun y ↦ g y.1) ⟨w, mem_univ _⟩) x := by
    ext i
    simp [euclideanField, sub_mulVec, one_mulVec]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hx := hG x
  have hEx := Real.exp_pos (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀))
  have hSx := zpow_pos (layerScale_pos (k := k) (Ω := Ω) hL0 x) (q + 1)
  have hexp : Real.exp ((2 * lam + δ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  generalize Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) = Ex at hx hE hEx ⊢
  generalize layerScale L k Ω x ^ (q + 1) = Sx at hx hE hSx ⊢
  generalize Real.exp ((2 * lam + δ / 4) * Fintype.card ι) = e₁ at hx hE hexp
  generalize Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) = e₂ at hexp ⊢
  have hK : 0 ≤ (1 + C₇) * (Bc * (L : ℝ) ^ q.natAbs * layerSumConst (Fintype.card ι) L (δ / 4) *
      √(Fintype.card ι) * A * Sx * Ex) := by
    have := hSx.le
    have := hEx.le
    positivity
  calc _ ≤ Bc * (L : ℝ) ^ q.natAbs * e₁ * layerSumConst (Fintype.card ι) L (δ / 4) *
          (√(Fintype.card ι) * A) * Sx * Ex + C₇ * (Bc * (L : ℝ) ^ q.natAbs * e₁ *
            layerSumConst (Fintype.card ι) L (δ / 4) * (√(Fintype.card ι) * A)) * Sx * Ex :=
        add_le_add hx hE
    _ = (1 + C₇) * (Bc * (L : ℝ) ^ q.natAbs * layerSumConst (Fintype.card ι) L (δ / 4) *
          √(Fintype.card ι) * A * Sx * Ex) * e₁ := by ring
    _ ≤ (1 + C₇) * (Bc * (L : ℝ) ^ q.natAbs * layerSumConst (Fintype.card ι) L (δ / 4) *
          √(Fintype.card ι) * A * Sx * Ex) * e₂ := mul_le_mul_of_nonneg_left hexp hK
    _ = _ := by ring

end LatticeGauge

/-- info: 'LatticeGauge.Multiscale.norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells

/-- info: 'LatticeGauge.IsUniformAveragingFrame.exists_norm_landau_inv_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_landau_inv_conjTranspose_zpow_le
