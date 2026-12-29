/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauDivergence
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradient

/-!
# The fields `t₂` and `w` of `G` at a derivative source

T. Bałaban, CMP 99 (1985), 389. The fields `t₂ = 𝒲ᴴ G₀ ∇_U* J` and `w = G₀ ∇_U* J` of the print's
`G` (below (3.122), p. 420) at a source on one cell, in the scale-weighted sup norms. Each class
theorem is followed by its instance at the carrier's objects (an `example`).

* `gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec`: the functional form of `𝒲ᴴ` is the
  matrix `(Δ P)ᴴ`;
* `exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le`: `t₂ = 𝒲ᴴ G₀ ∇_U* J`
  in `Y₀` at a source on one cell;
* `exists_rate_norm_inv_torusHessian_add_codiff_le`: `w = G₀ ∇_U* J` in `X₁` at every rate below
  `δ₀`, read at the site (`le_max_mul_mul_mul_zpow_one_of_le`, `mul_mul_mul_zpow_sub_self_le`,
  `mul_mul_mul_mul_le_mul_mul_mul_mul`: the arithmetic of the constants).

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementCodiff` (AGAINST THE PRINT there).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.42)–(3.49), pp. 397–399, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The functional form of the adjoint defect `𝒲ᴴ = R Δ′ₐ⁻¹ (Δ D)ᴴ` is `(Δ P)ᴴ`, read at the
sites** (`gaugeDefect_conjTranspose_eq_submatrix_mulVec` with the reindexing read off; the two
forms of the adjoint defect of the pulled form of T. Bałaban, CMP 99 (1985), 389, pp. 418–420, on
the whole torus): with `R`, `Δ′ₐ`, `Δ`, `D`, `P = D_univ (Δ′ₐ_univ)⁻¹ R` as there,
`(R Δ′ₐ⁻¹ (Δ D)ᴴ v)(w) = ((Δ P)ᴴ v)(w)` at every site `w` of `univ` (`Δ′ₐ⁻¹` is the print's `Δ′ₐ`,
as there). -/
theorem gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec {n : ℕ} [NeZero n]
    (Rl Gon : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (hR : Rlᴴ = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs) (hDs : Ds = D.submatrix id Subtype.val)
    (hGon : Gon = G'.submatrix Subtype.val Subtype.val) (hP : P = Ds * Gon⁻¹ * Rl)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ v)) y.1) ⟨w, mem_univ _⟩) =
      fun w : (ι → ZMod n) × κ ↦ ((Hs * P)ᴴ *ᵥ v) ⟨w, mem_univ _⟩ := by
  rw [gaugeDefect_conjTranspose_eq_submatrix_mulVec Rl Gon G' Hs D Ds P hR hG hH hDs hGon hP v]
  funext w
  simp only [mulVec, dotProduct, submatrix_apply, id]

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

/-- **The source of the corner reading, at a larger rate**: for reals with `n ≤ C H l e₁`,
`H, l, e₁ ≥ 0` and `e₁ ≤ x e₂`, `n ≤ max C 0 · H · x · l¹ · e₂`. -/
theorem le_max_mul_mul_mul_zpow_one_of_le {n C H l e₁ x e₂ : ℝ} (hn : n ≤ C * H * l * e₁)
    (hH : 0 ≤ H) (hl : 0 ≤ l) (he : e₁ ≤ x * e₂) (he₁ : 0 ≤ e₁) :
    n ≤ max C 0 * H * x * l ^ (1 : ℤ) * e₂ := by
  calc n ≤ C * H * l * e₁ := hn
    _ ≤ max C 0 * H * l * e₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hH) hl) he₁
    _ ≤ max C 0 * H * l * (x * e₂) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg (le_max_right _ _) hH) hl)
    _ = max C 0 * H * x * l ^ (1 : ℤ) * e₂ := by rw [zpow_one]; ring

/-- **The constant of `𝒲ᴴ` on a source of `X₁` read at a larger rate**: for nonnegative `C_H`,
`ε_J`, `M`, `H`, `e`, `l > 0` and `X ≤ X₀`,
`C_H ε_J (M H X) l^{1-1} e ≤ C_H M X₀ ε_J H l⁰ e`. -/
theorem mul_mul_mul_zpow_sub_self_le {CH εJ M H X X₀ l e : ℝ} (hCH : 0 ≤ CH) (hεJ : 0 ≤ εJ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hX : X ≤ X₀) (he : 0 ≤ e) :
    CH * εJ * (M * H * X) * l ^ ((1 : ℤ) - 1) * e ≤ CH * M * X₀ * εJ * H * l ^ (0 : ℤ) * e := by
  rw [sub_self, zpow_zero]
  calc CH * εJ * (M * H * X) * 1 * e = (CH * εJ * M * H * e) * X := by ring
    _ ≤ (CH * εJ * M * H * e) * X₀ := mul_le_mul_of_nonneg_left hX
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCH hεJ) hM) hH) he)
    _ = CH * M * X₀ * εJ * H * 1 * e := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The field `t₂ = 𝒲ᴴ G₀ ∇_U* J` at a source on one cell, in `Y₀`, for a uniformly averaging
frame and rows in the class (as in `exists_norm_inv_torusHessian_add_codiff_le`), with the
constants chosen before the plaquette constant** (the field `𝒲ᴴ w` of
`inv_gaugeComplementHessian_add_mulVec_eq` at the derivative source `f = ∇_U* J`, T. Bałaban,
CMP 99 (1985), 389, below (3.122), p. 420; `𝒲 = Δ P`, `P = D G′ R`): for `L ≥ 3` and `a > 0` there
are `C ≥ 0`, a rate `λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, for every rate
`0 ≤ λ ≤ λ₀`, corner `c` and `J` supported in the cell of `c` with `‖J‖ ≤ H`:
`‖(𝒲ᴴ T⁻¹ ∇_U* J)(z)‖ ≤ C ε_J H ℓ(z)⁰ e^{-λ D(z, c)}`. Proof: `w = T⁻¹ ∇_U* J` in `X₁`
(`exists_norm_inv_torusHessian_add_codiff_le`, the decay `e^{-δ₀ D(r(x), c)}` read at the site at
the rate `λ ≤ δ₀` by `exp_neg_mul_layerDist_layerCorner_le`), `𝒲ᴴ : X₁ → Y₀`
(`exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette` at `q = 1`), read on `(Δ P)ᴴ` by
`gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec`. -/
theorem exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c x ↦ Φ N K F W (layer k Ω c) x) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ (T⁻¹ *ᵥ
              ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                  (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
                  Matrix _ _ ℂ)ᴴ *ᵥ J))) ⟨q, mem_univ _⟩) z‖ ≤
          C * εJ * H * layerScale L k Ω z ^ (0 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  obtain ⟨CV, δ₀, εV, ϱV, qV, νV, hδ₀, hεV, hqV, HV⟩ :=
    exists_norm_inv_torusHessian_add_codiff_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hKQ
  obtain ⟨CH, lamH, ϱH, εH, νH, hCH, hlamH, hεH, HH⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le
      b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₁ hC₀ hL ha 1
  refine ⟨CH * max CV 0 * Real.exp (min δ₀ lamH * Fintype.card ι), min δ₀ lamH, min εV εH,
    max ϱV ϱH, qV, max νV (max νH M₀),
    mul_nonneg (mul_nonneg hCH (le_max_right _ _)) (Real.exp_pos _).le, lt_min hδ₀ hlamH,
    lt_min hεV hεH, hqV, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ hJ
      q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT lam hlam hlamle c hc J hJc H hJH z ↦ ?_⟩
  have hH : 0 ≤ H := by
    obtain ⟨η⟩ := (inferInstance : Nonempty ι)
    exact (norm_nonneg _).trans (hJH η (z, η))
  have hw : ∀ l : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)) l‖ ≤
        max CV 0 * H * Real.exp (lam * Fintype.card ι) * layerScale L k Ω l.1 ^ (1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦
    le_max_mul_mul_mul_zpow_one_of_le
      (HV N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep
        o ho ho' F hF W
        (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hε.trans (min_le_left _ _))
          (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le p.site).le 2)))
        q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT c hc J hJc H hJH l.2 l.1) hH
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le l.1).le
      (exp_neg_mul_layerDist_layerCorner_le hgeom hlam (hlamle.trans (min_le_left _ _)) l.1 c)
      (Real.exp_pos _).le
  subst hQ' hRℓ
  have ht := HH N K k Ω hgeom hkK
    (((le_max_right _ _).trans ((le_max_right _ _).trans hN)).trans
      (le_mul_of_one_le_left (Nat.zero_le N) (by omega)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    (fun j hj hjk x' hx y' hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hϱ) (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x' hx y' hy))
    o ho ho' F hF W ε hε0 (hε.trans (min_le_right _ _)) hW εJ hεJ hJ lam hlam
    (hlamle.trans (min_le_right _ _)) c _ (max CV 0 * H * Real.exp (lam * Fintype.card ι)) hw z
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a
  refine (congrArg (fun f ↦ ‖euclideanField f z‖)
    (gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec
      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c x ↦ Φ N K F W (layer k Ω c) x)) a)
      (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c x ↦ Φ N K F W (layer k Ω c) x)) a)
      (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c x ↦ Φ N K F W (layer k Ω c) x)) a)
      (torusHessianMatrix b τᵣ W) (torusDiffMatrix (fun l ↦ 𝒜 (W l))) D P hRp.isSelfAdjoint
      isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) hD rfl hP
      _)).symm.trans_le (ht.trans ?_)
  exact mul_mul_mul_zpow_sub_self_le hCH hεJ (le_max_right _ _) hH
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle (Nat.cast_nonneg _)))
    (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ (T⁻¹ *ᵥ
              ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                  (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
                  Matrix _ _ ℂ)ᴴ *ᵥ J))) ⟨q, mem_univ _⟩) z‖ ≤
          C * εJ * H * layerScale L k Ω z ^ (0 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, lam₀, εs, ϱs, q₀, νs, hC0, hlam₀, hεs, hq₀, H⟩ :=
    exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L) hKQ proj hproj
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC0, hlam₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hJ Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hε.trans (min_le_right _ _))
      (sq_nonneg _))) Qb hQb
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hε.trans (min_le_left _ _)) hW εJ hεJ hJ
    q₀ (abs_of_pos hq₀).le Qb hrows

/-- **A rate factor moved into the constant**: for `M, H, l, e ≥ 0` and `X ≤ X₀`,
`M H X l e ≤ M X₀ H l e`. -/
theorem mul_mul_mul_mul_le_mul_mul_mul_mul {M H X X₀ l e : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hX : X ≤ X₀) (hl : 0 ≤ l) (he : 0 ≤ e) : M * H * X * l * e ≤ M * X₀ * H * l * e := by
  calc M * H * X * l * e = (M * H * (l * e)) * X := by ring
    _ ≤ (M * H * (l * e)) * X₀ :=
      mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg hM hH) (mul_nonneg hl he))
    _ = M * X₀ * H * l * e := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The field `w = G₀ ∇_U* J` at a source on one cell in `X₁`, at every rate below `δ₀`, the decay
read at the site, for a uniformly averaging frame and rows in the class** (`T` on all links of the
torus, the inverse of `G₀`, T. Bałaban, CMP 99 (1985), 389, p. 421): there are `C ≥ 0`, a rate
`δ₀ > 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry,
the separation, the background and the rows (as in `exists_norm_inv_torusHessian_add_codiff_le`),
such that at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, for every rate `0 ≤ λ ≤ δ₀`, corner `c`
and `J` supported in the cell of `c` with `‖J‖ ≤ H`, on every link `(x, ν)`:
`‖(T⁻¹ ∇_U* J)(x, ν)‖ ≤ C H ℓ(x)¹ e^{-λ D(x, c)}`. Proof:
`exists_norm_inv_torusHessian_add_codiff_le` (the decay `e^{-δ₀ D(r(x), c)}` from the corner of the
cell of `x`), read at the site at the rate `λ ≤ δ₀` (`exp_neg_mul_layerDist_layerCorner_le`), with
`C = max(C_V, 0) e^{δ₀ d}`. -/
theorem exists_rate_norm_inv_torusHessian_add_codiff_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ C δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ δ₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField (T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)) l‖ ≤
        C * H * layerScale L k Ω l.1 ^ (1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := by
  obtain ⟨CV, δ₀, εV, ϱV, q₀, νV, hδ₀, hεV, hq₀, HV⟩ :=
    exists_norm_inv_torusHessian_add_codiff_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hKQ
  refine ⟨max CV 0 * Real.exp (δ₀ * Fintype.card ι), δ₀, εV, ϱV, q₀, νV,
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le, hδ₀, hεV, hq₀, fun N K _ k Ω hgeom hkK hN
      ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT lam hlam
      hlamle c hc J hJc H hJH l ↦ ?_⟩
  have hH : 0 ≤ H := (norm_nonneg _).trans (hJH l.2 l)
  have hl := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le l.1
  exact (le_max_mul_mul_mul_zpow_one_of_le
    (HV N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε
        (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le p.site).le 2)))
      q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT c hc J hJc H hJH l.2 l.1) hH hl.le
    (exp_neg_mul_layerDist_layerCorner_le hgeom hlam hlamle l.1 c) (Real.exp_pos _).le).trans
    (mul_mul_mul_mul_le_mul_mul_mul_mul (le_max_right _ _) hH
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle (Nat.cast_nonneg _)))
      (_root_.zpow_pos hl _).le (Real.exp_pos _).le)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_rate_norm_inv_torusHessian_add_codiff_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < δ₀ ∧ 0 < εs ∧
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
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ δ₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField (T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)) l‖ ≤
        C * H * layerScale L k Ω l.1 ^ (1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, δ₀, εs, ϱs, q₀, νs, hC0, hδ₀, hεs, hq₀, H⟩ :=
    exists_rate_norm_inv_torusHessian_add_codiff_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC0, hδ₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hε.trans (min_le_right _ _))
      (sq_nonneg _))) Qb hQb
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hε.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb hrows

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec

/-- info:
'LatticeGauge.Multiscale.le_max_mul_mul_mul_zpow_one_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_max_mul_mul_mul_zpow_one_of_le

/-- info:
'LatticeGauge.Multiscale.mul_mul_mul_zpow_sub_self_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_mul_zpow_sub_self_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_inv_torusHessian_add_codiff_le

/-- info:
'LatticeGauge.Multiscale.mul_mul_mul_mul_le_mul_mul_mul_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_mul_mul_le_mul_mul_mul_mul

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_inv_torusHessian_add_codiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_inv_torusHessian_add_codiff_le
