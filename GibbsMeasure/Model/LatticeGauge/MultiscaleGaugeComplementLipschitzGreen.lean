/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCodiff
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardHolder

/-!
# The field `w = G₀ f` and the gauge directions at a source on one cell

T. Bałaban, CMP 99 (1985), 389. For the print's `G` (below (3.122), p. 420) at a source `f` on one
cell (`MultiscaleGaugeComplementLipschitz`). Each class theorem is followed by its instance at the
carrier's objects (an `example`).

* `mulVec_eq_mulVec_inv_mulVec_of_eq_mul`: the gauge directions `P = D G′ R`, read on the sites;
* `exists_rate_norm_inv_torusHessian_add_le`: the field `w = G₀ f` at a source on one cell in
  `X₂`, at every rate below `δ₀`, the decay read at the site;
* `exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current`: the transported Hölder
  bound of the cut covariant differences of the gauge directions `P t` for a site field `t` with
  bounded values and covariant differences.

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementLipschitz` (AGAINST THE PRINT there).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.42)–(3.43), pp. 397–398, (3.111)–(3.132), pp. 417–422.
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

/-- **The gauge directions `P = D G′ R`, read on the sites** (`G′ = Δ′ₐ⁻¹` the print's inverse,
p. 394, `Δ′ₐ` the matrix `G'` of the statement): with `D_univ`, `Δ′ₐ_univ` the restrictions of
`D`, `Δ′ₐ` to the sites of `univ` and `P = D_univ (Δ′ₐ_univ)⁻¹ R`, for every field `t` on the
sites of `univ`, `P t = D (Δ′ₐ⁻¹ (R t))` with `R t` read on the sites (the step of
`gaugeDefect_eq_mul_mulVec` before `Δ`; `Matrix.inv_submatrix_equiv`,
`Matrix.submatrix_mulVec_equiv`). -/
theorem mulVec_eq_mulVec_inv_mulVec_of_eq_mul {n : ℕ} [NeZero n]
    (Rl Gon : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (t : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    P *ᵥ t = D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) := by
  have hinv : Gon⁻¹ = G'⁻¹.submatrix Subtype.val Subtype.val := by
    rw [hGon]
    exact inv_submatrix_equiv G' (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hG1 : Gon⁻¹ *ᵥ (Rl *ᵥ t) =
      fun y ↦ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) y.1 := by
    rw [hinv]
    exact submatrix_mulVec_equiv G'⁻¹ (Rl *ᵥ t) Subtype.val
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hD1 : Ds *ᵥ (Gon⁻¹ *ᵥ (Rl *ᵥ t)) =
      D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) := by
    rw [hDs, hG1]
    exact submatrix_mulVec_equiv D _ id
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  rw [hP, ← mulVec_mulVec, ← mulVec_mulVec]
  exact hD1

open scoped Matrix.Norms.L2Operator in
/-- **The field `w = G₀ f` at a source on one cell in `X₂` for a uniformly averaging frame and rows
in the class, at every rate below `δ₀`, the decay read at the site**: for `Φ` uniformly averaging at
`Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0` there are `C ≥ 0`, a rate `δ₀ > 0`, `ε_* > 0`, `ϱ_*`,
`q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the background
and the rows, such that for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel
of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`,
for every rate `0 ≤ λ ≤ δ₀`, corner `c` and `f` supported on the links based in the cell of `c` with
`‖f‖ ≤ H`, on every link `(x, ν)`: `‖(T⁻¹ f)(x, ν)‖ ≤ C H ℓ(x)² e^{-λ D(x, c)}` (the first entry of
(3.42), p. 397, for `G₀`, read at the site). Proof: the value bound of
`exists_pointwise_inv_hessianCurlDefect_le` on the bonds, read on the links
(`multiscaleOneFormOperator_add_submatrix_eq`, `inv_submatrix_val_mulVec_apply`), its decay moved
from the corner of the cell of `x` to `x` at the rate `λ ≤ δ₀`
(`exp_neg_mul_layerDist_layerCorner_le`); `C = C₀ e^{δ₀ d}`. -/
theorem exists_rate_norm_inv_torusHessian_add_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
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
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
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
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField (T⁻¹ *ᵥ f) l‖ ≤
        C * H * layerScale L k Ω l.1 ^ (2 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := by
  obtain ⟨C0, δ₀, hC0, hδ₀, εs, ϱs, q₀, νs, hεs, hq₀, H0⟩ :=
    exists_pointwise_inv_hessianCurlDefect_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hR hKQ
  refine ⟨C0 * Real.exp (δ₀ * Fintype.card ι), δ₀, εs, ϱs, q₀, νs,
    mul_nonneg hC0 (Real.exp_pos _).le, hδ₀, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho'
      F hF W ε hε0 hε hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT lam hlam hlamle c hc f hfc H hfH
          l ↦ ?_⟩
  have hH : 0 ≤ H := (norm_nonneg _).trans (hfH l)
  subst hWb hQ' hD hRℓ
  have key := ((H0 N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb).2 c hc
    (fun q : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f q.1)
    (fun i hi ↦ hfc i.1 hi) H hfH l.1 l.2).1
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  have hv : (fun y ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
        fun q : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f q.1)
          ⟨y, Or.inl (mem_univ _)⟩) = T⁻¹ *ᵥ f := by
    rw [hTc]
    funext y
    exact inv_submatrix_val_mulVec_apply T f y
  rw [hv] at key
  have hDc := exp_neg_mul_layerDist_layerCorner_le hgeom hlam hlamle l.1 c
  have hl := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le l.1
  have hX : 0 ≤ C0 * H * layerScale L k Ω l.1 ^ 2 :=
    mul_nonneg (mul_nonneg hC0 hH) (pow_nonneg hl.le 2)
  have he : Real.exp (lam * Fintype.card ι) ≤ Real.exp (δ₀ * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle (Nat.cast_nonneg _))
  have e2 : layerScale L k Ω l.1 ^ (2 : ℤ) = layerScale L k Ω l.1 ^ 2 := by norm_num
  exact key.trans ((mul_le_mul_of_nonneg_left hDc hX).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) hX).trans_eq
      (by rw [e2]; ring)))

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_rate_norm_inv_torusHessian_add_le`. -/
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
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField (T⁻¹ *ᵥ f) l‖ ≤
        C * H * layerScale L k Ω l.1 ^ (2 : ℤ) *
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
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨C, δ₀, εs, ϱs, q₀, νs, hC0, hδ₀, hεs, hq₀, H⟩ := exists_rate_norm_inv_torusHessian_add_le
      b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC0, hδ₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
        (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of the cut covariant differences of the gauge directions `P t`
for a uniformly averaging frame, for a site field `t` with bounded values and covariant
differences** (the term `P t` of the print's `G` in the first entry of T. Bałaban, CMP 99 (1985),
389, (3.43), p. 398; the gauge directions written `P = D G′ R` on the sites of `univ`): with the
constants of `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current` at `Φ`, for every
order and contour choice, `Q'` the kernel of `Φ`, `D`, `R` and `P = D G′ R`, every rate `0 ≤ λ ≤ λ₀`
and every field `t` on the sites with `‖t(y)‖ ≤ A₀ ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(D t)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}`: `‖T_w (ζ D_{μ'} (P t)(·, ν))(x_w) - (ζ D_{μ'} (P
t)(·, ν))(x)‖ ≤ C(β, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A₀ + A₁) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`. Proof:
`P t = D Δ′ₐ⁻¹ (R t)`, `Δ′ₐ⁻¹ = G′` (`mulVec_eq_mulVec_inv_mulVec_of_eq_mul`) and that theorem at
the site reading of `t`. -/
theorem exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ)
    (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (t : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A₀ A₁ : ℝ),
      0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q, mem_univ _⟩) y‖ ≤
        A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q, mem_univ _⟩) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (P *ᵥ t) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (P *ᵥ t) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, hlam₀, hεs, hεJs, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current b τ htr hb hL ha hΦ hγ hε₁
      hC₀ proj hproj R p
  refine ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, hlam₀, hεs, hεJs, fun N K _ k Ω hgeom hkK hν hsep o ho ho' F
    hF W ε hε hεε hW εJ hεJ hεJε hJ Q' hQ' D hD Rℓ hRℓ P hP lam hlam hlamle c₀ t A₀ A₁ hA₀ hA₁ ht
    hdt β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hPt := mulVec_eq_mulVec_inv_mulVec_of_eq_mul Rℓ
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) Q' a) (torusDiffMatrix (fun l ↦ 𝒜 (W l))) D P hD
    rfl hP t
  rw [hPt]
  subst hQ' hRℓ
  exact H N K k Ω hgeom hkK hν hsep o ho ho' F hF W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle c₀
    (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q, mem_univ _⟩) A₀ A₁ hA₀ hA₁ ht hdt β hβ0
    hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current`. -/
example [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (t : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A₀ A₁ : ℝ),
      0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q, mem_univ _⟩) y‖ ≤
        A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q, mem_univ _⟩) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (P *ᵥ t) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (P *ᵥ t) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current b τ htr hb hL ha
      hΦ hγ hε₁ hC proj hproj R p
  exact ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, fun N K _ k Ω hgeom hkK hν hsep ↦
    H N K k Ω hgeom hkK hν hsep univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
      contourFamily isContourChoice_contourFamily⟩

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mulVec_eq_mulVec_inv_mulVec_of_eq_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_eq_mulVec_inv_mulVec_of_eq_mul

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_inv_torusHessian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_inv_torusHessian_add_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current
