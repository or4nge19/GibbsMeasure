/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectValueCurved

/-!
# The scalar Green operator and the Landau projection at an arbitrary colour

At the contour frame of a unitary colour `ρ` with `‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, the inverse `G'` of
the multiscale operator and the Landau projection `R` compose in both orders to operators of the
scale-weighted sup norms: `G' R` and `R G'` raise the power of the scale by two, and their covariant
gradients by one.

* `exists_norm_inv_multiscaleOperator_landau_zpow_le_contourFrame`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [CStarAlgebra A]

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **`G' R` and `R G'` in the scale-weighted sup norms, at any colour**: `ρ` is a unitary
representation of `unitary A` with `‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2`, `a > 0` and `p` an integer.
There are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`, bound before the volume, the depth, the
geometry and the background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₂`,
for every rate `0 ≤ λ ≤ λ₀` and every site field with `‖s(y)‖ ≤ A₀ ℓ(y)^p e^{-λ D(y, c₀)}`, the
fields `G' R s` and `R G' s` are at most `C A₀ ℓ(x)^{p+2} e^{-λ D(x, c₀)}` and their covariant
gradients at most the same with `ℓ(x)^{p+1}`; `G'` is the inverse of the multiscale operator of the
contour averages at `ρ ∘ W` and `R` its Landau projection. Values of the source only are read. -/
theorem exists_norm_inv_multiscaleOperator_landau_zpow_le_contourFrame [Nonempty ι]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
    ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A₀ : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a
    ∀ t ∈ ({G' *ᵥ fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩,
        fun q ↦ (R *ᵥ fun y ↦ (G' *ᵥ s) y.1) ⟨q, mem_univ _⟩} : Set _),
    ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField t x‖ ≤ C * A₀ * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (W l)) *ᵥ t) (x, μ)‖ ≤
        C * A₀ * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC₀ : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨C₈, lam₈, ϱ₈, ε₈, ν₈, hC₈, hlam₈, hε₈, H8⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (p + 2)
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨C₀, hC₀d⟩ : ∃ C₀ : ℝ, C₀ = Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hC₀d] at hC₀ hΦ
  have hL0 : 0 < L := by omega
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max (max ϱ₇ ϱ₈) ϱ₁)
      (max ϱ (2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
  have hϱ₀' := hϱ₀.ge
  simp only [max_le_iff] at hϱ₀'
  obtain ⟨⟨⟨hϱ₇, hϱ₈⟩, hϱ₁⟩, hϱϱ₀, hϱr⟩ := hϱ₀'
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min (min lam₇ lam₈) (δ' / 4) := ⟨_, rfl⟩
  have hlam₀' := hlam₀.le
  simp only [le_min_iff] at hlam₀'
  obtain ⟨⟨hlam₀₇, hlam₀₈⟩, hlam₀δ⟩ := hlam₀'
  have hlam₀0 : 0 < lam₀ := by rw [hlam₀]; exact lt_min (lt_min hlam₇ hlam₈) (by positivity)
  have hX0 : 0 ≤ (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hm : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hpl : 0 ≤ (p.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  obtain ⟨CG, hCGd⟩ : ∃ CG : ℝ, CG = B₁ * (L : ℝ) ^ p.natAbs *
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ' / 4) :=
    ⟨_, rfl⟩
  have hCG : 0 ≤ CG := by rw [hCGd]; positivity
  refine ⟨CG * (1 + C₇ + C₈), lam₀, ϱ₀,
    min (min ε₁ (min ε₇ ε₈)) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max (max ν₇ ν₈) ν₁,
    by positivity, hlam₀0, by positivity,
    fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW lam hlam hlamle c₀ s A₀ hs ↦ ?_⟩
  simp only [max_le_iff] at hν
  simp only [le_min_iff] at hεε
  obtain ⟨⟨hεa, hεb, hεb'⟩, hεc, hεd⟩ := hεε
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεc' : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1 hεc)
  have hεd' : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1 hεd)
  have ho (μ : ι) : μ ∈ (univ : Finset ι).toList := mem_toList.2 (mem_univ μ)
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK (Nat.zero_le _) (hsep' hϱϱ₀) univ.toList
    (nodup_toList _) ho contourFamily isContourChoice_contourFamily W ε hε hεa hW
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K := Nat.mul_le_mul hν.2 (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (W l)) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (W l)) pl =
        ρ (plaquetteHolonomy (Pi.single · 1) W pl) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ρ _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hW pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁) univ.toList (nodup_toList _) ho
    (fun l ↦ ρ (W l)) _ (C₀ * ε) hMk (by positivity) hεd' hQ (Cρ * ε) (by positivity) hεc' hUρ
  intro G' R
  have hrate' : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - δ' / 4) * (ϱ₀ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hexp : Real.exp ((2 * lam + δ' / 4) * Fintype.card ι) ≤
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) := by gcongr
  -- the Green operator on `Y_p`, value and gradient
  have hGv : ∀ (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ y, ‖euclideanField t y‖ ≤ M * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) → ∀ x,
      ‖euclideanField (G' *ᵥ t) x‖ ≤ CG * M * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (W l)) *ᵥ (G' *ᵥ t)) (x, μ)‖ ≤
        CG * M * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    intro t M hM ht x
    have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
    have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ₀1
      (euclideanFieldLinearMap (ι → ZMod (towerSize L N K)) κ ∘ₗ G'.mulVecLin) (fun x ↦ x)
      (s := 2) hB₁ (fun c hc f m₀ h1 h2 x ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
          Matrix.mulVecLin_apply, zpow_ofNat]
        exact (hG c hc f m₀ h1 h2 x).1) p hlam
      (by positivity : 0 < δ' / 4) hrate' hsum c₀ t hM ht x
    have hd := fun μ ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ₀1
      (euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (fun l ↦ ρ (W l)) * G').mulVecLin) Prod.fst
      (s := 1) hB₁ (fun c hc f m₀ h1 h2 l ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
          Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, zpow_one]
        exact (hG c hc f m₀ h1 h2 l.1).2 l.2) p hlam
      (by positivity : 0 < δ' / 4) hrate' hsum c₀ t hM ht (x, μ)
    simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hv hd
    subst hCGd
    exact ⟨hv.trans (by gcongr), fun μ ↦ (hd μ).trans (by gcongr)⟩
  have hA₀ : 0 ≤ A₀ := by
    have h1 := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) p)
      (Real.exp_pos _))
  have hsplit : ∀ v : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ (R *ᵥ fun y ↦ v y.1) ⟨q, mem_univ _⟩) =
        v - fun q ↦ ((1 - R) *ᵥ fun y ↦ v y.1) ⟨q, mem_univ _⟩ := fun v ↦
    funext fun q ↦ by simp only [sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  have key : ∀ {n M X Z E : ℝ}, 0 ≤ M → 0 ≤ Z → 0 ≤ E → X ≤ 1 + C₇ + C₈ →
      n ≤ CG * (X * M) * Z * E → n ≤ CG * (1 + C₇ + C₈) * M * Z * E := by
    intro n M X Z E hM hZ hE hX h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hZ) hE)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX hM) hCG
  have hz : ∀ (q : ℤ) x, 0 ≤ layerScale L k Ω x ^ q := fun q x ↦
    zpow_nonneg (layerScale_pos hL0 x).le q
  rintro t (rfl | rfl) x
  · have hP := fun y ↦ (H7 N K k Ω hgeom hkK (Nat.zero_le _) hν.1.1 (hsep' hϱ₇) univ.toList
      (nodup_toList _) ho contourFamily isContourChoice_contourFamily W ε hε hεb hW lam hlam
      (hlamle.trans hlam₀₇) c₀ s A₀ hs y).1
    have hRs : ∀ y, ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
        (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) y‖ ≤ (1 + C₇) * A₀ * layerScale L k Ω y ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
      rw [hsplit, euclideanField_sub]
      exact (norm_sub_le _ _).trans ((add_le_add (hs y) (hP y)).trans_eq (by ring))
    obtain ⟨h1, h2⟩ := hGv _ _ (by positivity) hRs x
    exact ⟨key hA₀ (hz _ x) (Real.exp_pos _).le (by linarith) h1,
      fun μ ↦ key hA₀ (hz _ x) (Real.exp_pos _).le (by linarith) (h2 μ)⟩
  · have hv := hGv s A₀ hA₀ hs
    obtain ⟨hP, hP'⟩ := H8 N K k Ω hgeom hkK (Nat.zero_le _) hν.1.2 (hsep' hϱ₈) univ.toList
      (nodup_toList _) ho contourFamily isContourChoice_contourFamily W ε hε hεb' hW lam hlam
      (hlamle.trans hlam₀₈) c₀ (G' *ᵥ s) (CG * A₀) (fun y ↦ (hv y).1) x
    have e1 : p + 2 - 1 = p + 1 := by ring
    rw [e1] at hP'
    rw [hsplit]
    refine ⟨?_, fun μ ↦ ?_⟩
    · rw [euclideanField_sub]
      exact key (X := 1 + C₈) hA₀ (hz _ x) (Real.exp_pos _).le (by linarith)
        ((norm_sub_le _ _).trans ((add_le_add (hv x).1 hP).trans_eq (by ring)))
    · rw [mulVec_sub, euclideanField_sub]
      exact key (X := 1 + C₈) hA₀ (hz _ x) (Real.exp_pos _).le (by linarith)
        ((norm_sub_le _ _).trans ((add_le_add ((hv x).2 μ) (hP' μ)).trans_eq (by ring)))

end LatticeGauge.Multiscale
