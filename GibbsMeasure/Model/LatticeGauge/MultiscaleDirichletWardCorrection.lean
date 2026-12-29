/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectContraction

/-!
# The Ward correction with Dirichlet conditions in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, pp. 417–419, on `S = Ω₀` with Dirichlet conditions: the map
`A_S = D_S G′_S R_S` from the site fields of `S` to the `1`-forms on the links with an end point
in `S`, and, on the solutions of `t = s + Θ_S t`, the values of the two terms `A_S t` and
`G 𝒲_S t` of the correction, with `𝒲_S = (H - Ξ)_S D_S G′_S R_S` and a map `G` of the `1`-forms
of `S` whose cell-weighted bound is a named premise (as in
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le`).

## Main statements

* `Multiscale.norm_euclideanField_extend_torusDiffMatrix_on_inv_landau_le_of_cells`: `A_S` on
  `Y_p`, at one geometry.
* `IsUniformAveragingFrame.exists_norm_extend_torusDiff_on_inv_landau_zpow_le`: `A_S` on `Y_p`,
  at every uniformly averaging frame family.
* `IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub`: the values
  of `t`, `A_S t` and `G 𝒲_S t` on the solutions of `t = s + Θ_S t`, a reduction on the bound of
  `G`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **`A_S = D_S G′_S R_S : Y_p → X_{p+1}` with Dirichlet conditions, at one geometry** (CMP 99
(1985), 389, p. 417, on `Ω₀ = S`; `A_S s` extended by zero): if `D_U G′_S` has the cell bound of
CMP 99 (3.42) on `S` and `‖((1 - R_S) s|_S)(y)‖ ≤ C_P A ℓ(y)^p e^{-λ D(y, c₀)}`, then a source
with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` has
`‖(A_S s)(x, μ)‖ ≤ C_A (1 + C_P) A ℓ(x)^{p+1} e^{-λ D(x, c₀)}`,
`C_A = B₁ L^{|p|} e^{(2λ₀ + b) d} S(d, L, b)`. -/
theorem norm_euclideanField_extend_torusDiffMatrix_on_inv_landau_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f) (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hP : ∀ y, ‖euclideanField (Function.extend Subtype.val
      ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
        fun z : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s z.1) 0) y‖ ≤
        CP * A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (l : (ι → ZMod n) × ι) :
    ‖euclideanField (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (multiscaleLandauProjection S L k Ω U Q a *ᵥ
            fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ s y.1))) 0) l‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω l.1 ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) := by
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ,
      ∀ g, Gm *ᵥ g = dirichletSolution S L k Ω U Q a g :=
    ⟨LinearMap.toMatrix' (Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)),
      fun g ↦ LinearMap.toMatrix'_mulVec _ g⟩
  obtain ⟨w, hw⟩ : ∃ w : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      w = multiscaleLandauProjection S L k Ω U Q a *ᵥ fun y ↦ s y.1 := ⟨_, rfl⟩
  rw [← hw]
  have hext : Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ w)) 0 =
      torusDiffMatrix U *ᵥ (Gm *ᵥ Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) w 0) := by
    have hw' : (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        Function.extend Subtype.val w 0 q.1) = w :=
      funext fun q ↦ Subtype.val_injective.extend_apply _ _ _
    rw [extend_torusDiffMatrix_submatrix_mulVec_eq, hGm, dirichletSolution, hw']
  rw [hext, hw]
  exact norm_euclideanField_torusDiffMatrix_mulVec_mulVec_extend_le_of_cells hgeom hϱ hsep S U
    Gm hB₁ (fun c hc f m₀ h1 h2 x μ ↦ by rw [hGm]; exact hG c hc f m₀ h1 h2 x μ)
    (multiscaleLandauProjection S L k Ω U Q a) p hlam hlam₀ hb hCP hrate hsum c₀ s hA hs hP
    l.1 l.2

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **`A_S = D_S G′_S R_S : Y_p → X_{p+1}` with Dirichlet conditions, at every uniformly averaging
frame family** (the form of `IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le` on a
domain `S`, CMP 99 (1985), 389, (3.25), (3.42) on `Ω₀ = S`, p. 417; `A_S s` extended by zero): the
same constants serve every `S` whose complement is `ϱ₀`-far from `Ω₁`. VALUE norms of the source
only. Proof: `Multiscale.exists_norm_dirichletSolution_cellKernel_le_of_plaquette`,
`IsUniformAveragingFrame.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le` and
`Multiscale.norm_euclideanField_extend_torusDiffMatrix_on_inv_landau_le_of_cells`. -/
theorem IsUniformAveragingFrame.exists_norm_extend_torusDiff_on_inv_landau_zpow_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        ((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix (Subtype.val : BondOn S κ → _)
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
          ((multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            (multiscaleLandauProjection S L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ s y.1))) 0) (x, μ)‖ ≤
        C * A * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_dirichletSolution_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (δ' / 4) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱr : 2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hlam₀δ : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact min_le_right _ _
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (by positivity)
  have hm : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hpl : 0 ≤ (p.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 4) * (1 + C₇), lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F hF U ε hε hεε
        hU lam hlam hlamle c₀ s A hs x μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₇ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_right ν₇ ν₁).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) S
    (fun x hx y hy ↦ hϱ₁ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun y ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) S
    (fun x hx y hy ↦ hϱ₇ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hεb hU lam hlam
    (hlamle.trans hlam₀₇) c₀ s A hs y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs x)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 x) p)
      (Real.exp_pos _))
  have hW := Multiscale.norm_euclideanField_extend_torusDiffMatrix_on_inv_landau_le_of_cells
    hgeom hϱ₀1 hsep S (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a hB₁
    (fun c hc f m₀ h1 h2 x μ ↦ (hG c hc f m₀ h1 h2 x).2 μ) p hlam hlamle
    (by positivity : (0 : ℝ) < δ' / 4) hC₇ hrate hsum c₀ s hA hs hP (x, μ)
  refine hW.trans_eq ?_
  ring

/-- **The correction `(A_S - G 𝒲_S) t` on the a priori solution of `t = s + Θ_S t` with Dirichlet
conditions, at every uniformly averaging frame family of the adjoint representation** (the form of
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub` on a domain
`S`; T. Bałaban, CMP 99 (1985), 389, pp. 417–419, on `Ω₀ = S`). REDUCTION on the cell-weighted
bound of `G` (the premise of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub`, with the
same constants `C₁, C₁Ξ, C₂, C₂Ξ`): if `θ ≤ 1/2`, every solution with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has `‖t(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`,
`‖(A_S t)(x, μ)‖ ≤ C₃ (2 A) ℓ(x)^{p+1} e^{-r₀ D(x, c₀)}` and
`‖(G 𝒲_S t)(x, μ)‖ ≤ e^{2 r₀ d} C_G (C₄ ε_J + C₄Ξ e) (2 A) ℓ(x)^{p+1} e^{-r₀ D(x, c₀)}` (both
extended by zero). VALUE norms only. -/
theorem IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub
    [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (p : ℤ) :
    ∃ C₁ C₁Ξ C₂ C₂Ξ C₃ C₄ C₄Ξ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₄Ξ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (Tm : Matrix (BondOn S κ) (BondOn S κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn S κ → ℂ) (B' r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) f 0) (z, ν)‖ ≤
            B' * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (Tm *ᵥ f) 0)
            (x, ν)‖ ≤
            CG * B' * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      (C₁ * εJ + C₁Ξ * e) *
          (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ t y.1))))) -
          multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (Tm *ᵥ (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                    (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                    (Subtype.val : BondOn S κ → _)
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦
                        t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField t z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
        ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
              (Subtype.val : BondOn S κ → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (multiscaleLandauProjection S L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ t y.1))) 0) (x, μ)‖ ≤
          C₃ * (2 * A) * layerScale L k Ω x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
        ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (Tm *ᵥ (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
            ((multiscaleOperatorOn S L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (multiscaleLandauProjection S L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ t y.1)))) 0)
            (x, μ)‖ ≤
          Real.exp ((r₀ + r₀) * Fintype.card ι) * CG * ((C₄ * εJ + C₄Ξ * e) * (2 * A)) *
            layerScale L k Ω x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₁, ϱ₁, ε₂₁, ν₁, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₁, hε₂₁, H1⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub b hτ hτs hb proj hproj hγ hε₁
      hC₀ hL ha hr p
  obtain ⟨C₄, C₄Ξ, lam₄, ϱ₄, ε₄, ν₄, hC₄, hC₄Ξ, hlam₄, hε₄, H4⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha hr p
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H3⟩ :=
    hΦ.exists_norm_extend_torusDiff_on_inv_landau_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, C₃, C₄, C₄Ξ, min lam₁ (min lam₃ lam₄), max ϱ₁ (max ϱ₃ ϱ₄),
    min ε₂₁ (min ε₃ ε₄), max ν₁ (max ν₃ ν₄), hC₁, hC₁Ξ, hC₂, hC₂Ξ, hC₃, hC₄, hC₄Ξ,
    lt_min hlam₁ (lt_min hlam₃ hlam₄), lt_min hε₂₁ (lt_min hε₃ hε₄),
    fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ
      c₀ Tm CG r₀ hCG hr₀ hr₀l hT hθ t s A hts hs ↦ ?_⟩
  have hsep' {r' : ℝ} (hr' : r' ≤ max ϱ₁ (max ϱ₃ ϱ₄)) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr' (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱ₁ : ϱ₁ ≤ max ϱ₁ (max ϱ₃ ϱ₄) := le_max_left _ _
  have hϱ₃ : ϱ₃ ≤ max ϱ₁ (max ϱ₃ ϱ₄) := (le_max_left _ _).trans (le_max_right _ _)
  have hϱ₄ : ϱ₄ ≤ max ϱ₁ (max ϱ₃ ϱ₄) := (le_max_right _ _).trans (le_max_right _ _)
  have hν₁ : ν₁ ≤ N := (le_max_left _ _).trans hν
  have hν₃ : ν₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have hν₄ : ν₄ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hν
  have hε₁' : ε ≤ ε₂₁ := hεε.trans (min_le_left _ _)
  have hε₃' : ε ≤ ε₃ := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄' : ε ≤ ε₄ := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hl₁ : r₀ ≤ lam₁ := hr₀l.trans (min_le_left _ _)
  have hl₃ : r₀ ≤ lam₃ := hr₀l.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hl₄ : r₀ ≤ lam₄ := hr₀l.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL0 : 0 < L := by omega
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs 0)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 0) p)
      (Real.exp_pos _))
  have ht := H1 N K k Ω hgeom hkK hM₀ hν₁ (hsep' hϱ₁) S
    (fun x hx y hy ↦ hϱ₁.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hε₁' hU εJ hεJ hJ Ξ e
    hΞh he hΞ c₀ Tm CG r₀ hCG hr₀ hl₁ hT hθ t s A hts hs
  have hA' : 0 ≤ (C₄ * εJ + C₄Ξ * e) * (2 * A) :=
    mul_nonneg (add_nonneg (mul_nonneg hC₄ hεJ) (mul_nonneg hC₄Ξ he)) (mul_nonneg zero_le_two hA)
  refine ⟨ht, fun x μ ↦ ⟨H3 N K k Ω hgeom hkK hM₀ hν₃ (hsep' hϱ₃) S
    (fun x hx y hy ↦ hϱ₃.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hε₃' hU r₀ hr₀ hl₃ c₀ t
    (2 * A) ht x μ, ?_⟩⟩
  have h := norm_euclideanField_extend_bondOn_mulVec_le_of_layerCorner hgeom S Tm (p - 1) hCG hr₀
    c₀ hT _ hA' le_rfl (fun l ↦ H4 N K k Ω hgeom hkK hM₀ hν₄ (hsep' hϱ₄) S
      (fun x hx y hy ↦ hϱ₄.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hε₄' hU εJ hεJ hJ Ξ e
      he hΞ r₀ hr₀ hl₄ c₀ t (2 * A) ht l.1 l.2) x μ
  have e1 : p - 1 + 2 = p + 1 := by ring
  rw [e1] at h
  exact h

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_torusDiffMatrix_on_inv_landau_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_torusDiffMatrix_on_inv_landau_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_torusDiff_on_inv_landau_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_torusDiff_on_inv_landau_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub
