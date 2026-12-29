/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceHolderSup

/-!
# The transported Hölder bound of the adjoint gauge defect in weighted sup norms

At a uniformly averaging frame family of the adjoint representation, the adjoint gauge defect
`𝒲ᴴ = R G′ (H D)ᴴ` and its shift `𝒲₁ᴴ = R G′ ((H - Ξ) D)ᴴ` by a Hermitian `Ξ` send a `1`-form of
size `ℓ^q e^{-λ D(·, c₀)}` to a site field `u` with
`‖T_w u(x_w) - u(x)‖ ≤ C ℓ(x)^{q-1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` along the words `w` of length
at most `ℓ(x)`; `𝒲₁ᴴ` is the leading factor of the solutions of `u = s₁ + Θ₁ u` in the columns of
`H₁` (T. Bałaban, CMP 99 (1985), (3.128)–(3.133)).

* `IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le`: `𝒲ᴴ`, from
  its covariant differences.
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le`: `𝒲₁ᴴ` for a Hermitian
  `Ξ` of size `e ℓ⁻²` on balls of radius `R ℓ`.
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_conjTranspose_zpow_le`: the values of `𝒲₁ᴴ`,
  `X_q → Y_{q-1}`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- `R G (((H - Ξ) D)ᴴ Y) = R G ((H D)ᴴ Y) - R G (Dᴴ (Ξ Y))` site by site, for a Hermitian `Ξ`. -/
theorem euclideanField_landau_sub_conjTranspose_mulVec_eq {X κ β : Type*} [Fintype X]
    [DecidableEq X] [Fintype κ] [Fintype β]
    (R : Matrix {x : X × κ // x.1 ∈ (univ : Finset X)} {x : X × κ // x.1 ∈ (univ : Finset X)} ℂ)
    (G : Matrix (X × κ) (X × κ) ℂ) (H Ξ : Matrix β β ℂ) (D : Matrix β (X × κ) ℂ)
    (hΞ : Ξ.IsHermitian) (Y : β → ℂ) (z : X) :
    euclideanField (fun p ↦ (R *ᵥ fun y ↦ (G *ᵥ (((H - Ξ) * D)ᴴ *ᵥ Y)) y.1) ⟨p, mem_univ _⟩) z =
      euclideanField (fun p ↦ (R *ᵥ fun y ↦ (G *ᵥ ((H * D)ᴴ *ᵥ Y)) y.1) ⟨p, mem_univ _⟩) z -
        euclideanField (fun p ↦ (R *ᵥ fun y ↦ (G *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ Y))) y.1) ⟨p, mem_univ _⟩)
          z := by
  have h1 : G *ᵥ (((H - Ξ) * D)ᴴ *ᵥ Y) = G *ᵥ ((H * D)ᴴ *ᵥ Y) - G *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ Y)) := by
    rw [Matrix.sub_mul, conjTranspose_sub, sub_mulVec, conjTranspose_mul Ξ D, hΞ.eq,
      ← mulVec_mulVec, mulVec_sub]
  have h2 : (fun y : {x : X × κ // x.1 ∈ (univ : Finset X)} ↦ (G *ᵥ (((H - Ξ) * D)ᴴ *ᵥ Y)) y.1) =
      (fun y ↦ (G *ᵥ ((H * D)ᴴ *ᵥ Y)) y.1) - fun y ↦ (G *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ Y))) y.1 := by
    funext y
    simp only [h1, Pi.sub_apply]
  rw [h2, mulVec_sub]
  ext i
  simp [euclideanField]

/-- The constant of the transported Hölder bound of `R G′ ((H - Ξ) D)ᴴ`: for `e₁ ≤ e₂` and
nonnegative data, `C₁ ε A ℓ r E + C₂ (P e₁ e A) ℓ r E ≤ (C₁ ε + C₂ P e₂ e) A ℓ r E`. -/
theorem gaugeDefectHolderBound_le {C₁ C₂ εJ e A P e₁ e₂ ℓ r E : ℝ} (hC₂ : 0 ≤ C₂) (he : 0 ≤ e)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (he₁₂ : e₁ ≤ e₂) (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) (hE : 0 ≤ E) :
    C₁ * εJ * A * ℓ * r * E + C₂ * (P * e₁ * e * A) * ℓ * r * E ≤
      (C₁ * εJ + C₂ * (P * e₂) * e) * A * ℓ * r * E := by
  have h1 : C₂ * (P * e₁ * e * A) ≤ C₂ * (P * e₂) * e * A :=
    calc C₂ * (P * e₁ * e * A) = C₂ * P * e₁ * (e * A) := by ring
      _ ≤ C₂ * P * e₂ * (e * A) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he₁₂ (mul_nonneg hC₂ hP)) (mul_nonneg he hA)
      _ = C₂ * (P * e₂) * e * A := by ring
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hℓ) hr) hE
  exact (add_le_add le_rfl h2).trans_eq (by ring)

/-- The constant of the values of `R G′ ((H - Ξ) D)ᴴ`: for `e₁ ≤ e₂` and nonnegative data,
`C₁ ε A ℓ E + C₂ (P e₁ e A) ℓ E ≤ (C₁ ε + C₂ P e₂ e) A ℓ E`. -/
theorem gaugeDefectBound_le {C₁ C₂ εJ e A P e₁ e₂ ℓ E : ℝ} (hC₂ : 0 ≤ C₂) (he : 0 ≤ e)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (he₁₂ : e₁ ≤ e₂) (hℓ : 0 ≤ ℓ) (hE : 0 ≤ E) :
    C₁ * εJ * A * ℓ * E + C₂ * (P * e₁ * e * A) * ℓ * E ≤
      (C₁ * εJ + C₂ * (P * e₂) * e) * A * ℓ * E := by
  have h := gaugeDefectHolderBound_le (C₁ := C₁) (εJ := εJ) hC₂ he hA hP he₁₂ hℓ zero_le_one hE
  simp only [mul_one] at h
  exact h

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The transported Hölder bound of the adjoint gauge defect `𝒲ᴴ = R G′ (H D)ᴴ` on `X_q`, at
every uniformly averaging frame family of the adjoint representation**: under the premises of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le` there are
`C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that for a `1`-form `a` of size
`A ℓ(y)^q e^{-λ D(y, c₀)}`, `‖T_w (𝒲ᴴ a)(x_w) - (𝒲ᴴ a)(x)‖ ≤
C ε_J A ℓ(x)^{q-1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` for every word `w` from `x` of length at most
`ℓ(x)` and every `β ≤ 1`. Proof: that theorem (`D 𝒲ᴴ a ∈ X_{q-2}`) and
`Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (q : ℤ) :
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
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, β ≤ 1 →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                      a')) y.1) ⟨z, mem_univ _⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
        euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    a')) y.1) ⟨z, mem_univ _⟩) x‖ ≤
        C * εJ * A * layerScale L k Ω x ^ (q - 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ
      hε₁ hC₀ hL ha q
  refine ⟨C * ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L))), lam₀, max ϱ₀ (2 * L), ε₂,
    ν₀, by positivity, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU
      εJ hεJ hJ lam hlam hlamle c₀ a' A hA x w hw β hβ ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hA0 : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hA (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos hℓ q) (Real.exp_pos _))
  have hD := H N K k Ω hgeom hkK hM₀ hν hsep₀ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ lam hlam
    hlamle c₀ a' A hA
  have hCεA : 0 ≤ C * εJ * A := mul_nonneg (mul_nonneg hC hεJ) hA0
  have h := norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le hgeom hsep (le_max_right _ _)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) _ (q - 1) hlam hCεA hβ c₀
    (fun z μ ↦ (hD z μ).trans_eq (by rw [show q - 1 - 1 = q - 2 by ring])) x w hw
  rw [show q - 1 - 1 = q - 2 by ring] at h
  have hX : (L : ℝ) ^ (q - 2).natAbs * Real.exp (lam * (1 * L)) ≤
      (L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle
      (by positivity))) (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hCεA) (zpow_nonneg hℓ.le _))
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hℓ.le) β)) (Real.exp_pos _).le).trans_eq ?_)
  ring

/-- **The transported Hölder bound of `𝒲₁ᴴ = R G′ ((H - Ξ) D)ᴴ` on `X_q`, at every uniformly
averaging frame family of the adjoint representation** (the leading factor of the solution `u` of
`u = s₁ + Θ₁ u` in the columns of `H₁`, T. Bałaban, CMP 99 (1985), 389, (3.128)–(3.133)): under
the premises of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le`, `R ≥ 0` and
`β₀ < 1` there are `C₁, C₂ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that for every
Hermitian `Ξ` with `‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖` and every `1`-form `a`
of size `A ℓ(y)^q e^{-λ D(y, c₀)}`, `‖T_w (𝒲₁ᴴ a)(x_w) - (𝒲₁ᴴ a)(x)‖ ≤
(C₁ ε_J + C₂ e) A ℓ(x)^{q-1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` for every word `w` from `x` of length
at most `ℓ(x)` and every `0 ≤ β ≤ β₀`. Proof: `𝒲₁ᴴ a = 𝒲ᴴ a - R G′ Dᴴ (Ξ a)`
(`euclideanField_landau_sub_conjTranspose_mulVec_eq`), the bound of `𝒲ᴴ`, and that of `R G′ Dᴴ`
(`IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le`) at
`Ξ a ∈ X_{q-2}` (`Multiscale.norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup`). -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {R : ℝ} (hR : 0 ≤ R) (q : ℤ) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
              ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                      a')) y.1) ⟨z, mem_univ _⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
        euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    a')) y.1) ⟨z, mem_univ _⟩) x‖ ≤
        (C₁ * εJ + C₂ * e) * A * layerScale L k Ω x ^ (q - 1) *
          ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₁, lam₁, ϱ₁, ε₃, ν₁, hC₁, hlam₁, hε₃, H1⟩ :=
    hΦ.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₁
      hC₀ hL ha q
  obtain ⟨C₂, lam₂, ϱ₂, ε₄, ν₂, hC₂, hlam₂, hε₄, H2⟩ :=
    hΦ.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha
      (q - 2) hβ₀
  obtain ⟨lam₀, hlam₀⟩ : ∃ r : ℝ, r = min lam₁ lam₂ := ⟨_, rfl⟩
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ r : ℝ, r = max (max ϱ₁ ϱ₂) (2 * R * L) := ⟨_, rfl⟩
  refine ⟨C₁, C₂ * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (R * L))), lam₀, ϱ₀, min ε₃ ε₄,
    max ν₁ ν₂, hC₁, by positivity, by rw [hlam₀]; exact lt_min hlam₁ hlam₂, lt_min hε₃ hε₄,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞ he hΞe lam
      hlam hlamle c₀ a' A hA x w hw β hβ hββ₀ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hϱ₁ : ϱ₁ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₂ : ϱ₂ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱR : 2 * R * L ≤ ϱ₀ := by rw [hϱ₀]; exact le_max_right _ _
  have hl₁ : lam ≤ lam₁ := hlamle.trans (by rw [hlam₀]; exact min_le_left _ _)
  have hl₂ : lam ≤ lam₂ := hlamle.trans (by rw [hlam₀]; exact min_le_right _ _)
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hA0 : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hA (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos hℓ q) (Real.exp_pos _))
  have h1 := H1 N K k Ω hgeom hkK hM₀ ((le_max_left _ _).trans hν) (hsep' hϱ₁) o ho ho' F hF U ε
    hε (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ lam hlam hl₁ c₀ a' A hA x w hw β
    (hββ₀.trans hβ₀.le)
  have hΞv := fun l ↦ norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep hR hϱR he Ξ
    hΞe q hlam c₀ a' hA0 hA l
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν) (hsep' hϱ₂) o ho ho' F hF U ε
    hε (hεε.trans (min_le_right _ _)) hU lam hlam hl₂ c₀ (Ξ *ᵥ a') _ hΞv x w hw β hβ hββ₀
  rw [show q - 2 + 1 = q - 1 by ring] at h2
  have ht := euclideanField_landau_sub_conjTranspose_mulVec_eq
    (multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹)
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hΞ a'
  have e4 : ∀ a₁ b₁ c₁ d₁ : EuclideanSpace ℂ κ, (a₁ - b₁) - (c₁ - d₁) = (a₁ - c₁) - (b₁ - d₁) :=
    fun _ _ _ _ ↦ by abel
  rw [ht, ht, map_sub, e4]
  have hX : Real.exp (lam * (R * L)) ≤ Real.exp (lam₀ * (R * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (gaugeDefectHolderBound_le hC₂ he hA0
    (by positivity) hX (zpow_nonneg hℓ.le _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hℓ.le) β) (Real.exp_pos _).le))

/-- **`𝒲₁ᴴ = R G′ ((H - Ξ) D)ᴴ : X_q → Y_{q-1}` at every uniformly averaging frame family of the
adjoint representation**, for a Hermitian `Ξ` with
`‖(Ξ v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖`: under the premises of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le` and `R ≥ 0`, a `1`-form of
size `A ℓ(y)^q e^{-λ D(y, c₀)}` is sent to one of size
`(C₁ ε_J + C₂ e) A ℓ(x)^{q-1} e^{-λ D(x, c₀)}`. Proof: `𝒲₁ᴴ a = 𝒲ᴴ a - R G′ Dᴴ (Ξ a)`, the
bound of `𝒲ᴴ` there and `IsUniformAveragingFrame.exists_norm_landau_inv_conjTranspose_zpow_le` at
`Ξ a ∈ X_{q-2}`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_conjTranspose_zpow_le [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {R : ℝ} (hR : 0 ≤ R) (q : ℤ) :
    ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
              ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    a')) y.1) ⟨z, mem_univ _⟩) x‖ ≤
        (C₁ * εJ + C₂ * e) * A * layerScale L k Ω x ^ (q - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₁, lam₁, ϱ₁, ε₃, ν₁, hC₁, hlam₁, hε₃, H1⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha q
  obtain ⟨C₂, lam₂, ϱ₂, ε₄, ν₂, hC₂, hlam₂, hε₄, H2⟩ :=
    hΦ.exists_norm_landau_inv_conjTranspose_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (q - 2)
  obtain ⟨lam₀, hlam₀⟩ : ∃ r : ℝ, r = min lam₁ lam₂ := ⟨_, rfl⟩
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ r : ℝ, r = max (max ϱ₁ ϱ₂) (2 * R * L) := ⟨_, rfl⟩
  refine ⟨C₁, C₂ * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (R * L))), lam₀, ϱ₀, min ε₃ ε₄,
    max ν₁ ν₂, hC₁, by positivity, by rw [hlam₀]; exact lt_min hlam₁ hlam₂, lt_min hε₃ hε₄,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞ he hΞe lam
      hlam hlamle c₀ a' A hA x ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hϱ₁ : ϱ₁ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₂ : ϱ₂ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱR : 2 * R * L ≤ ϱ₀ := by rw [hϱ₀]; exact le_max_right _ _
  have hl₁ : lam ≤ lam₁ := hlamle.trans (by rw [hlam₀]; exact min_le_left _ _)
  have hl₂ : lam ≤ lam₂ := hlamle.trans (by rw [hlam₀]; exact min_le_right _ _)
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hA0 : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hA (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos hℓ q) (Real.exp_pos _))
  have h1 := H1 N K k Ω hgeom hkK hM₀ ((le_max_left _ _).trans hν) (hsep' hϱ₁) o ho ho' F hF U ε
    hε (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ lam hlam hl₁ c₀ a' A hA x
  have hΞv := fun l ↦ norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep hR hϱR he Ξ
    hΞe q hlam c₀ a' hA0 hA l
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν) (hsep' hϱ₂) o ho ho' F hF U ε
    hε (hεε.trans (min_le_right _ _)) hU lam hlam hl₂ c₀ (Ξ *ᵥ a') _ hΞv x
  rw [show q - 2 + 1 = q - 1 by ring] at h2
  rw [euclideanField_landau_sub_conjTranspose_mulVec_eq
    (multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹)
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hΞ a']
  have hX : Real.exp (lam * (R * L)) ≤ Real.exp (lam₀ * (R * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (gaugeDefectBound_le hC₂ he hA0
    (by positivity) hX (zpow_nonneg hℓ.le _) (Real.exp_pos _).le))

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le

/-- info:
'LatticeGauge.Multiscale.euclideanField_landau_sub_conjTranspose_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_landau_sub_conjTranspose_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.gaugeDefectHolderBound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeDefectHolderBound_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le

/-- info:
'LatticeGauge.Multiscale.gaugeDefectBound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeDefectBound_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_conjTranspose_zpow_le
