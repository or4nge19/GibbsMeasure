/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedClass

/-!
# The Schauder step with a Hölder source on the range of the Landau projection

* `IsUniformAveragingFrame.exists_norm_covariantStep_inv_landau_le_of_holder`: at every uniformly
  averaging frame family, the second covariant differences of the scalar Green function on `t = R s`
  are in `X_p` for a Hölder source `s ∈ Y_p`, `R` the Landau projection;
* `Multiscale.landauHolderBound_le`: the real algebra of its constant.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- The constant of the Schauder step on the range of the Landau projection: for `Xl ≤ X` and
nonnegative data, `Cs ((1 + C₂) A + (A₁ + C₂ A Xl)) Z E ≤ Cs (2 + C₂ + C₂ X) (A + A₁) Z E`. -/
theorem landauHolderBound_le {Cs C₂ X A A₁ Xl Z E : ℝ} (hCs : 0 ≤ Cs) (hC₂ : 0 ≤ C₂)
    (hX0 : 0 ≤ X) (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁) (hXl : Xl ≤ X) (hZ : 0 ≤ Z) (hE : 0 ≤ E) :
    Cs * ((1 + C₂) * A + (A₁ + C₂ * A * Xl)) * Z * E ≤
      Cs * (2 + C₂ + C₂ * X) * (A + A₁) * Z * E := by
  have h1 : (1 + C₂) * A + (A₁ + C₂ * A * Xl) ≤ (2 + C₂ + C₂ * X) * (A + A₁) := by
    have h2 := mul_le_mul_of_nonneg_left hXl (mul_nonneg hC₂ hA)
    have h3 := mul_nonneg hC₂ hA₁
    have h4 := mul_nonneg (mul_nonneg hC₂ hX0) hA₁
    linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 hCs) hZ) hE).trans_eq (by ring)

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

section Frame

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The Schauder step for a Hölder source on the range of the Landau projection, at every
uniformly averaging frame family** (the second covariant differences of the scalar Green function,
T. Bałaban, CMP 99 (1985), 389). Under the premises of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le`, with the bound of
the covariant differences of the source `s` replaced by its transported Hölder bound
`‖T_q s(y_q) - s(y)‖ ≤ A₁ ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}` for the words of length at most
`ℓ(y)`, the field `t = R s` has `‖(∇_μ ∇_ν G′ t)(x)‖ ≤ C (A + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`, the
constants other than `C` chosen before `β`. Proof: as that theorem, with
`Multiscale.exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder`; the Hölder
bound of `t = s - (1 - R) s` adds the one of `(1 - R) s`, whose covariant differences are in
`X_{p-1}` (`Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le`). -/
theorem IsUniformAveragingFrame.exists_norm_covariantStep_inv_landau_le_of_holder [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < ε₂ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0,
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
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (φ (U l))) l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ ρ (φ (U l))) y q : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y q)) -
          euclideanField s y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                    fun y ↦ s y.1) ⟨q, mem_univ _⟩))) (x, μ)‖ ≤
        C * (A + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨δ', ϱs, δ₀, εs, νs, hδ', -, hδ₀, hεs, HS⟩ :=
    exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder ι κ hL ha hγ p
  obtain ⟨C₂, lam₂, ϱ₂, e₂, ν₂, hC₂, hlam₂, he₂, H2⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₃, β₃, ϱ₃, ε₃, -, -, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  refine ⟨min (δ' / 2) lam₂, max (max ϱ ϱs) (max (max ϱ₂ ϱ₃) (2 * L)),
    min (min ε₁ e₂) (min ε₃ (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1)))), max νs ν₂,
    lt_min (half_pos hδ') hlam₂, by positivity, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨Cs, hCs, HSβ⟩ := HS β hβ0 hβ1
  obtain ⟨X, hX⟩ : ∃ r : ℝ, r = (L : ℝ) ^ (p - 1).natAbs *
      Real.exp (min (δ' / 2) lam₂ * (1 * L)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨Cs * (2 + C₂ + C₂ * X), by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU hdiv lam hlam hlamle c₀ s A A₁
      hA hA₁ hs hHs ν x μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max (max ϱ ϱs) (max (max ϱ₂ ϱ₃) (2 * L))) :=
    fun t ht htk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
        (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ e₂ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε ≤ ε₃ := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : (Cρ + 1) * ε ≤ εs := (le_div_iff₀' (by positivity)).1
    (hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεe : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε hεa hU
  have hνk : νs * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc νs * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_left _ _).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          (Cρ + 1) * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    have hℓ := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le pl.site) 2
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ ≤ (Cρ + 1) * ε / layerScale L k Ω pl.site ^ 2 := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (div_nonneg hε hℓ.le)
  have hdiv' : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (φ (U l))) l‖ ≤
        (Cρ + 1) * ε / layerScale L k Ω l.site ^ 3 := fun l ↦
    (hdiv l).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hε
      (le_add_of_nonneg_left hCρ)) (pow_pos (layerScale_pos hgeom.one_le l.site) 3).le)
  have hBu : IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) := by
    open scoped ComplexOrder in
    exact (posDef_multiscaleOperatorOn_of_isCellAverage hgeom ha.le hγ hQ univ).isUnit
  have hKu := (hK N K k Ω hgeom hkK hM₀
    (hsep' ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    o ho ho' F hF U ε hε hεc hU univ (fun x _ ↦ mem_univ x)).1
  have hΔ := conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau hgeom hQ.supp hBu hKu
    (fun y ↦ s y.1)
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν)
    (hsep' ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))) o ho ho' F hF
    U ε hε hεb hU lam hlam (hlamle.trans (min_le_right _ _)) c₀ s A hs
  generalize multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a = R at hΔ h2 ⊢
  have hP : ∀ q : (ι → ZMod (towerSize L N K)) × κ, (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ =
      s q - ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ := fun q ↦ by
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  have hev : ∀ z : ι → ZMod (towerSize L N K),
      euclideanField (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) z =
        euclideanField s z -
          euclideanField (fun q ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) z := fun z ↦ by
    ext i
    exact hP (z, i)
  have h2L : 2 * (L : ℝ) ≤ max (max ϱ ϱs) (max (max ϱ₂ ϱ₃) (2 * L)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hv : ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
        fun w ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩) (z, μ')‖ ≤
        C₂ * A * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) :=
    fun z μ' ↦ (h2 z).2 μ'
  have hHt : ∀ (y : ι → ZMod (towerSize L N K)) (q : List (ι × Bool)),
      (q.length : ℝ) ≤ layerScale L k Ω y →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
          (fun l ↦ ρ (φ (U l))) y q : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (fun w ↦ (R *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y q)) -
          euclideanField (fun w ↦ (R *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩) y‖ ≤
        (A₁ + C₂ * A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L)))) *
          layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) :=
    norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub (L := L) (k := k) (Ω := Ω) hgeom hsep h2L
      (fun l ↦ ρ (φ (U l))) s _ _ hev p hlam (mul_nonneg hC₂ hA) hβ1.le c₀ hHs hv
  refine (HSβ (towerSize L N K) k Ω hgeom hνk
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεe hQ ((Cρ + 1) * ε)
    (by positivity) hεd hUρ hdiv' lam hlam (hlamle.trans (min_le_left _ _)) c₀
    (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) ((1 + C₂) * A)
    (A₁ + C₂ * A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L))))
    (by positivity) (by positivity) (fun y ↦ ?_)
    hHt hΔ ν x μ).trans
    (landauHolderBound_le hCs hC₂ hX0 hA hA₁ ?_ (zpow_nonneg (layerScale_pos hgeom.one_le x).le _)
      (Real.exp_pos _).le)
  · rw [hev]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (h2 y).1).trans_eq (by ring))
  · rw [hX]
    gcongr

end Frame

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.landauHolderBound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.landauHolderBound_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_covariantStep_inv_landau_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_covariantStep_inv_landau_le_of_holder
