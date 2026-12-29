/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectHolderSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectSecondJetValue

/-!
# The transported Hölder bound of the a priori solution at `H - Ξ`

The solutions of `t = s + Θ t`, `Θ = 𝒲₁ᴴ A - 𝒲₁ᴴ G 𝒲₁`, `𝒲₁ = (H - Ξ) D G′ R`, at every uniformly
averaging frame family of the adjoint representation: `t - s = 𝒲₁ᴴ (A t - G 𝒲₁ t)` with
`A t - G 𝒲₁ t` in `X_{p+1}`, so the transported Hölder bound of `s` passes to `t` (the step of
T. Bałaban, CMP 99 (1985), 389, (3.128)–(3.133) at the solutions of the columns of `H₁`).

* `Multiscale.norm_map_euclideanField_sub_le_of_eq_add_landau_sub`: the transported difference of
  `t = s + (P a - P b)` is at most those of `s` and of `P (a - b)`.
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub`: the
  transported Hölder bound of the solution.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- The norm of a difference of fields at one site is at most the sum of the two bounds. -/
theorem norm_euclideanField_sub_le_add {Y κ : Type*} [Fintype κ] (f g : Y × κ → ℂ) (l : Y)
    {A₁ A₂ X E : ℝ} (h₁ : ‖euclideanField f l‖ ≤ A₁ * X * E)
    (h₂ : ‖euclideanField g l‖ ≤ A₂ * X * E) :
    ‖euclideanField (f - g) l‖ ≤ (A₁ + A₂) * X * E := by
  have e : euclideanField (f - g) l = euclideanField f l - euclideanField g l := by
    ext i
    rfl
  rw [e]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- **The transported difference of `t = s + (P a - P b)`**, `P v = R G (M v)` read on the whole
torus: it is at most the transported differences of `s` and of `P (a - b)`. -/
theorem norm_map_euclideanField_sub_le_of_eq_add_landau_sub {X κ β : Type*} [Fintype X]
    [DecidableEq X] [Fintype κ] [Fintype β]
    (R : Matrix {x : X × κ // x.1 ∈ (univ : Finset X)} {x : X × κ // x.1 ∈ (univ : Finset X)} ℂ)
    (G : Matrix (X × κ) (X × κ) ℂ) (M : Matrix (X × κ) β ℂ) (a b : β → ℂ) (t s : X × κ → ℂ)
    (ht : t = s + fun w : X × κ ↦ (R *ᵥ fun y ↦ (G *ᵥ (M *ᵥ a)) y.1) ⟨w, mem_univ _⟩ -
      (R *ᵥ fun y ↦ (G *ᵥ (M *ᵥ b)) y.1) ⟨w, mem_univ _⟩)
    (T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (z₁ z₂ : X) :
    ‖T (euclideanField t z₁) - euclideanField t z₂‖ ≤
      ‖T (euclideanField s z₁) - euclideanField s z₂‖ +
        ‖T (euclideanField (fun w : X × κ ↦
            (R *ᵥ fun y ↦ (G *ᵥ (M *ᵥ (a - b))) y.1) ⟨w, mem_univ _⟩) z₁) -
          euclideanField (fun w : X × κ ↦
            (R *ᵥ fun y ↦ (G *ᵥ (M *ᵥ (a - b))) y.1) ⟨w, mem_univ _⟩) z₂‖ := by
  have e1 : (fun y : {x : X × κ // x.1 ∈ (univ : Finset X)} ↦ (G *ᵥ (M *ᵥ (a - b))) y.1) =
      (fun y ↦ (G *ᵥ (M *ᵥ a)) y.1) - fun y ↦ (G *ᵥ (M *ᵥ b)) y.1 :=
    funext fun y ↦ by simp only [mulVec_sub, Pi.sub_apply]
  have hQ : ∀ z, euclideanField t z = euclideanField s z + euclideanField (fun w : X × κ ↦
      (R *ᵥ fun y ↦ (G *ᵥ (M *ᵥ (a - b))) y.1) ⟨w, mem_univ _⟩) z := fun z ↦ by
    rw [ht, e1, mulVec_sub]
    ext i
    simp [euclideanField]
  have e : ∀ a₁ b₁ c₁ d₁ : EuclideanSpace ℂ κ, (a₁ + b₁) - (c₁ + d₁) = (a₁ - c₁) + (b₁ - d₁) :=
    fun _ _ _ _ ↦ by abel
  rw [hQ, hQ, map_add, e]
  exact norm_add_le _ _

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The transported Hölder bound of the a priori solution of `t = s + Θ t` at `H - Ξ`** (the
Hölder form of
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub`, under its
premises and with its constants `C₁, …, C₅`; REDUCTION on the bound of `G`, as there): for
`β₀ < 1` there are `C₆, C₇ ≥ 0` such that, if the transported differences of the source along the
words `w` of length at most `ℓ(y)` are at most `A₁ ℓ(y)^p (|w| / ℓ(y))^β e^{-r₀ D(y, c₀)}`,
`0 ≤ β ≤ β₀`, then those of `t` are at most
`(A₁ + (C₆ ε_J + C₇ e) (C₃ + τ (C₄ ε_J + C₅ e')) 2 A) ℓ(y)^p (|w| / ℓ(y))^β e^{-r₀ D(y, c₀)}`,
`τ = e^{2 r₀ d} C_G`, `e' = e^{r₀ R L} e`. Proof: `t - s = 𝒲₁ᴴ (A t - G 𝒲₁ t)`
(`Multiscale.norm_map_euclideanField_sub_le_of_eq_add_landau_sub`), the values of `A t` and
`G 𝒲₁ t` in `X_{p+1}` from that theorem, and
`IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le` at `q = p + 1`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub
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
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {R : ℝ} (hR : 0 ≤ R) (p : ℤ) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ C₁ C₂ C₃ C₄ C₅ C₆ C₇ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      0 ≤ C₅ ∧ 0 ≤ C₆ ∧ 0 ≤ C₇ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
        C₅ * (Real.exp (r₀ * (R * L)) * e) *
          (1 + εJ * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) +
            Real.exp (r₀ * (R * L)) * e * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (A₁ β : ℝ), 0 ≤ β → β ≤ β₀ →
      (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) y w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
          euclideanField s y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω y →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) y w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
        euclideanField t y‖ ≤
        (A₁ + (C₆ * εJ + C₇ * e) * ((C₃ + Real.exp ((r₀ + r₀) * Fintype.card ι) * CG *
          (C₄ * εJ + C₅ * (Real.exp (r₀ * (R * L)) * e))) * (2 * A))) *
          layerScale L k Ω y ^ p * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
  obtain ⟨C₁, C₂, C₃, C₄, C₅, lam₁, ϱ₁, ε₃, ν₁, hC₁, hC₂, hC₃, hC₄, hC₅, hlam₁, hε₃, H1⟩ :=
    hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub b hτ hτs hb proj hproj hγ hε₁
      hC₀ hL ha hR p
  obtain ⟨C₆, C₇, lam₂, ϱ₂, ε₄, ν₂, hC₆, hC₇, hlam₂, hε₄, H2⟩ :=
    hΦ.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha
      hR (p + 1) hβ₀
  refine ⟨C₁, C₂, C₃, C₄, C₅, C₆, C₇, min lam₁ lam₂, max ϱ₁ ϱ₂, min ε₃ ε₄, max ν₁ ν₂, hC₁, hC₂,
    hC₃, hC₄, hC₅, hC₆, hC₇, lt_min hlam₁ hlam₂, lt_min hε₃ hε₄, fun N K _ k Ω hgeom hkK hM₀ hν
      hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀ hr₀l hT Ξ e hΞ he hΞe
      hsmall t s A hts hs A₁ β hβ hββ₀ hH y w hw ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max ϱ₁ ϱ₂) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have key := H1 N K k Ω hgeom hkK hM₀ ((le_max_left _ _).trans hν) (hsep' (le_max_left _ _)) o
    ho ho' F hF U ε hε (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    (hr₀l.trans (min_le_left _ _)) hT Ξ e hΞ he hΞe hsmall t s A hts hs
  rw [show p - 1 + 2 = p + 1 by ring] at key
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν) (hsep' (le_max_right _ _)) o
    ho ho' F hF U ε hε (hεε.trans (min_le_right _ _)) hU εJ hεJ hJ Ξ e hΞ he hΞe r₀ hr₀
    (hr₀l.trans (min_le_right _ _)) c₀ _ _
    (fun l ↦ norm_euclideanField_sub_le_add _ _ l (key.2 l.1 l.2).1 (key.2 l.1 l.2).2) y w hw β
    hβ hββ₀
  rw [show p + 1 - 1 = p by ring] at h2
  exact (norm_map_euclideanField_sub_le_of_eq_add_landau_sub _ _ _ _ _ t s hts _ _ _).trans
    ((add_le_add (hH y w hw) h2).trans_eq (by ring))

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_sub_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_sub_le_add

/-- info:
'LatticeGauge.Multiscale.norm_map_euclideanField_sub_le_of_eq_add_landau_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_map_euclideanField_sub_le_of_eq_add_landau_sub

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub
