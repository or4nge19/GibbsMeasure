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
# The Landau-projected divergences of `G` in weighted sup norms

T. Bałaban, CMP 99 (1985), 389. The fields of the print's `G` (below (3.122), p. 420) at a source
(`MultiscaleGaugeComplementCodiff`) are built from the Landau projection `R` of the carrier's
averages, the rough divergence and the gauge defect `𝒲`. This file bounds those operators in the
scale-weighted sup norms on the torus, with the constants chosen before the volume, the depth, the
geometry, the separation and the background. Each class theorem is followed by its instance at the
carrier's objects (an `example`).

* `exists_norm_landau_codiff_inv_torusHessian_add_le_zpow`: `R Dᴴ G₀ : X_q → Y_{q+1}`, `|q| ≤ 3`
  (`q = -1`: the field `R Dᴴ G₀ r` in `Y₀`);
* `exists_norm_one_sub_landau_conjTranspose_le_pow_of_plaquette`: `P D* : X_{m+1} → Y_m`,
  `P = 1 - R`, the third entry of (3.49) in weighted norms;
* `exists_norm_landau_conjTranspose_le_pow_of_plaquette`: `G′ R D* : X_{m+1} → Y_{m+2}`;
* `mul_submatrix_mulVec_conjTranspose_eq_extend`,
  `exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette`:
  `r = 𝒲 (R Dᴴ w) = Δ D (G′ R Dᴴ w)`, `X_{m+1} → X_{m-1}` (`m = 0`: the field `r` in `X₋₁`).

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

/-- **`𝒲 R Dᴴ` is `Δ D` after `G′ R Dᴴ`**: for a projection `R` (`R R = R`) on the fields of a
subtype holding every index, `(H (D' G R)) ((R D'ᴴ) w) = (H D) (G R D'ᴴ w)`, `D'` the matrix `D`
read on the columns of the subtype and `G R D'ᴴ w` extended by `0` from the subtype (`R R = R`,
`submatrix_id_val_mulVec`, `Function.Injective.extend_apply`). -/
theorem mul_submatrix_mulVec_conjTranspose_eq_extend {l m σ : Type*} [Fintype m] [Fintype σ]
    {P : σ → Prop} [Fintype (Subtype P)] (hP : ∀ x, P x) (H : Matrix l m ℂ) (D : Matrix m σ ℂ)
    (G R : Matrix (Subtype P) (Subtype P) ℂ) (hR : R * R = R) (w : m → ℂ) :
    (H * (D.submatrix id (Subtype.val : Subtype P → σ) * G * R)) *ᵥ
        ((R * (D.submatrix id (Subtype.val : Subtype P → σ))ᴴ) *ᵥ w) =
      (H * D) *ᵥ Function.extend Subtype.val
        (G *ᵥ (R *ᵥ ((D.submatrix id (Subtype.val : Subtype P → σ))ᴴ *ᵥ w))) 0 := by
  have hRR : ∀ v : Subtype P → ℂ, R *ᵥ (R *ᵥ v) = R *ᵥ v := fun v ↦ by rw [mulVec_mulVec, hR]
  have hext : ∀ u : Subtype P → ℂ, Function.extend Subtype.val u 0 = fun b ↦ u ⟨b, hP b⟩ :=
    fun u ↦ funext fun b ↦ Subtype.val_injective.extend_apply u 0 ⟨b, hP b⟩
  simp only [← mulVec_mulVec]
  rw [hRR, submatrix_id_val_mulVec hP, hext]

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
/-- **The field `R Dᴴ G₀ r` in the scale-weighted sup norms for a uniformly averaging frame and
rows in the class, `X_q → Y_{q+1}`, `|q| ≤ 3`, at every small enough rate, with the constant chosen
before the plaquette constant** (`R` the Landau projection of the kernel of `Φ`, `D` the covariant
differences at `Ad W`, `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on all links, the inverse of the print's `G₀`,
T. Bałaban, CMP 99 (1985), 389, p. 421): for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`,
`|q| ≤ 3`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are
`C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry,
the separation, the background and the rows, such that for every order, contour choice and `Qb` in
`IsLevelBondRows` at the kernel of `Φ`, `R`, `|q_r| ≤ q₀` and `K_Q`, every `1`-form with
`‖r(x, ν)‖ ≤ B ℓ(x)^q e^{-(μ/256) D(x, c₀)}` has
`‖(R Dᴴ T⁻¹ r)(y)‖ ≤ C B ℓ(y)^{q+1} e^{-(μ/256) D(y, c₀)}`. Proof: the covariant differences of
`T⁻¹ r` by `exists_norm_inv_hessianCurlDefect_mulVec_le_zpow`, then
`norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff` with `1 - R` bounded by
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`. -/
theorem exists_norm_landau_codiff_inv_torusHessian_add_le_zpow [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (q : ℤ) (hq : q.natAbs ≤ 3) (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ qr : ℝ, |qr| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R qr KQ Qb →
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
    ∀ (c₀ : ι → ZMod (towerSize L N K)) (r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (B : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
        B * layerScale L k Ω l.1 ^ q *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ y : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r))) ⟨w, mem_univ _⟩) y‖ ≤
        C * B * layerScale L k Ω y ^ (q + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨CP, lamP, ϱP, εP, νP, hCP, hlamP, hεP, HP⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCad hρ hL ha (q + 1)
  obtain ⟨μ₃, hμ₃, H₃⟩ := exists_norm_inv_hessianCurlDefect_mulVec_le_zpow b τ htr hb hL ha hΦ
    hγ hε₁ hC₀ R hR hKQ
  refine ⟨min μ₃ (256 * lamP), lt_min hμ₃ (by positivity), fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C₃, εs₃, ϱs₃, q₃, νs₃, hC₃, hεs₃, hq₃, H₃'⟩ := H₃ μ hμ (hμμ.trans (min_le_left _ _))
  have hlam : 0 ≤ μ / 8 / 32 := by positivity
  have hlamP' : μ / 8 / 32 ≤ lamP := by
    have h := hμμ.trans (min_le_right _ _)
    linarith only [h]
  refine ⟨(1 + CP) * (Fintype.card ι * ((L : ℝ) ^ (q + 1).natAbs *
      Real.exp ((q + 1).natAbs + μ / 8 / 32)) * (C₃ * (L : ℝ) ^ q.natAbs *
        (Real.exp (μ / 8 / 32 * Fintype.card ι) * Real.exp (μ / 8 / 32 * Fintype.card ι)))),
    min εs₃ εP, max (max ϱs₃ ϱP) (2 + Real.log L), q₃, max (max νs₃ νP) M₀, by positivity,
    lt_min hεs₃ hεP, hq₃, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW qr hqr Qb
        hQb
      Wb hWb Q' hQ' D hD Rℓ hRℓ T hT c₀ r B hr y ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have hϱ2 : 2 + Real.log L ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2, hlog]
  have hθ : Real.log L / (ϱ - 1) ≤ 1 :=
    (div_le_one₀ (by linarith only [hϱ1])).2 (by linarith only [hϱ2])
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱP : ϱP ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hsepP : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱP * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x' hx y' hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱP
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x' hx y' hy)
  have hℓ : ∀ z : ι → ZMod (towerSize L N K), 0 < layerScale L k Ω z :=
    fun z ↦ layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
  have hB : 0 ≤ B := by
    obtain ⟨μ'⟩ := (inferInstance : Nonempty ι)
    have h := (norm_nonneg _).trans (hr (0, μ'))
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (Real.exp_pos _))
      (zpow_pos (hℓ 0) q)
  have hcz : ∀ z : ι → ZMod (towerSize L N K),
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) ≤
      Real.exp (μ / 8 / 32 * Fintype.card ι) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z) c₀)) := fun z ↦ by
    have h := (exp_layerDist_layerCorner_le_mul hgeom (-(μ / 8 / 32)) c₀ z).2
    simpa only [neg_mul, abs_neg, abs_of_nonneg hlam] using h
  have hzc : ∀ z : ι → ZMod (towerSize L N K),
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
        (layerCorner L k Ω z) c₀)) ≤
      Real.exp (μ / 8 / 32 * Fintype.card ι) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := fun z ↦ by
    have h := (exp_layerDist_layerCorner_le_mul hgeom (-(μ / 8 / 32)) c₀ z).1
    simpa only [neg_mul, abs_neg, abs_of_nonneg hlam] using h
  have hf : ∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
      ‖euclideanField r (z, ν₂)‖ ≤ B * Real.exp (μ / 8 / 32 * Fintype.card ι) *
        layerScale L k Ω z ^ q *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c₀)) :=
    fun z ν₂ ↦ (hr (z, ν₂)).trans ((mul_le_mul_of_nonneg_left (hcz z)
      (mul_nonneg hB (zpow_pos (hℓ z) q).le)).trans_eq (by ring))
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  have hTr : ∀ b' : ((ι → ZMod (towerSize L N K)) × ι) × κ,
      ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
        Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
          fun s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ r s.1)
        ⟨b', Or.inl (mem_univ _)⟩ = (T⁻¹ *ᵥ r) b' := fun b' ↦ by
    rw [hTc]
    exact inv_submatrix_val_mulVec_apply T r b'
  have hw : ∀ (x' : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ r) ((s.1, μ'), s.2)) (x', μ')‖ ≤
        C₃ * (L : ℝ) ^ q.natAbs * (B * Real.exp (μ / 8 / 32 * Fintype.card ι)) *
          Real.exp (μ / 8 / 32 * Fintype.card ι) * layerScale L k Ω x' ^ (q + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x' c₀)) :=
    fun x' μ' ↦ by
      have h := (H₃' N K k Ω hgeom hkK ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) ϱ
        hϱ₃ hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW qr hqr Qb hQb q hq c₀
            (fun s ↦ r s.1)
        (B * Real.exp (μ / 8 / 32 * Fintype.card ι)) (μ / 8 / 32) le_rfl hf x' μ').2 μ'
      simp only [hTr] at h
      have hx := hℓ x'
      have h0 : 0 ≤ C₃ * (L : ℝ) ^ q.natAbs * (B * Real.exp (μ / 8 / 32 * Fintype.card ι)) *
          layerScale L k Ω x' ^ (q + 1) := by positivity
      exact h.trans ((mul_le_mul_of_nonneg_left (hzc x') h0).trans_eq (by ring))
  have hA : 0 ≤ C₃ * (L : ℝ) ^ q.natAbs * (B * Real.exp (μ / 8 / 32 * Fintype.card ι)) *
      Real.exp (μ / 8 / 32 * Fintype.card ι) := by positivity
  have hP : ∀ (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
      (∀ y', ‖euclideanField t y'‖ ≤ A' * layerScale L k Ω y' ^ (q + 1) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y' c₀))) →
      ∀ y', ‖euclideanField (fun q' : (ι → ZMod (towerSize L N K)) × κ ↦
        ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω
            (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ
              fun v ↦ t v.1) ⟨q', mem_univ _⟩) y'‖ ≤
        CP * A' * layerScale L k Ω y' ^ (q + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y' c₀)) :=
    fun t A' ht y' ↦ (HP N K k Ω hgeom hkK (((le_max_right _ _).trans hN).trans
      (le_mul_of_one_le_left (Nat.zero_le N) (by omega)))
      ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) hsepP o ho ho' F hF W ε hε0
          (hε.trans (min_le_right _ _)) hW (μ / 8 / 32) hlam
      hlamP' c₀ t A' ht y').1
  have hPG := norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff hgeom hϱ1 hsep
    (fun l ↦ 𝒜 (W l)) (T⁻¹ *ᵥ r) (q + 1) hlam hA c₀ hw
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    hP y
  have hθe : Real.exp (((q + 1).natAbs : ℝ) * (Real.log L / (ϱ - 1)) + μ / 8 / 32) ≤
      Real.exp (((q + 1).natAbs : ℝ) + μ / 8 / 32) :=
    Real.exp_le_exp.2 (add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ) le_rfl)
  have hy := hℓ y
  have hK0 : 0 ≤ (1 + CP) * (Fintype.card ι * (L : ℝ) ^ (q + 1).natAbs) *
      (C₃ * (L : ℝ) ^ q.natAbs) *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) * Real.exp (μ / 8 / 32 * Fintype.card ι)) * B *
      layerScale L k Ω y ^ (q + 1) *
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by positivity
  have hfin := mul_le_mul_of_nonneg_left hθe hK0
  refine le_trans (le_of_eq ?_) (hPG.trans ((le_of_eq (by ring)).trans
    (hfin.trans (le_of_eq (by ring)))))
  rfl

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_landau_codiff_inv_torusHessian_add_le_zpow`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (q : ℤ)
    (hq : q.natAbs ≤ 3) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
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
    ∀ (c₀ : ι → ZMod (towerSize L N K)) (r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (B : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
        B * layerScale L k Ω l.1 ^ q *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ y : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r))) ⟨w, mem_univ _⟩) y‖ ≤
        C * B * layerScale L k Ω y ^ (q + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_landau_codiff_inv_torusHessian_add_le_zpow b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC q hq (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, q₀, νs, hC₀', hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', lt_min hεs hα₁, fun N K _ k Ω hgeom hkK hN ϱ hϱ
      hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

open scoped Matrix.Norms.L2Operator in
/-- Said first: the averages are the carrier's, at the contour family of all axial orderings
(`Qb` the tower block-sum average, a READING of `Q_j(U)` of (3.15), T. Bałaban, CMP 99 (1985),
389; `Q′` the cell kernel of `gaugeAverageKernel`, not the single contour of (3.18)–(3.19));
all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 2`. The print's (3.49) is a bound of the KERNEL of `P D*` at the points
`(x, x')`; here the weighted operator bound, which is what the terms of `G` consume.

**The projected rough divergence `P D*` at the carrier's objects, `X_{m+1} → Y_m`, with constants
chosen before the plaquette constant** (`P = 1 - R`, `R` the Landau projection (3.25) of the
averages at `Ad W`; the third entry of (3.49), p. 399, in the weighted norms; `m = 0`: `X₁ → Y₀`):
for `L ≥ 2`, `a > 0` and `m ∈ ℕ` there are `C ≥ 0`, `λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound
before the volume, the depth, the geometry, the separation and the background, such that at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, for every rate `0 ≤ λ ≤ λ₀`, corner `c₀`
and `1`-form with `‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ D(x, c₀)}`:
`|(P D* J)(y)| ≤ C A ℓ(y)^m e^{-λ D(y, c₀)}` at every colour component. Proof:
`IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow` at the contour frame of
the adjoint representation (`exists_isUniformAveragingFrame_contourFrame`), the ordering
`univ.toList`, the contour family, and the separation at `ϱ_*` from the separation at `ϱ ≥ ϱ_*`. -/
theorem exists_norm_one_sub_landau_conjTranspose_le_pow_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (m : ℕ) :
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ w, ‖euclideanField J w‖ ≤ A' * layerScale L k Ω w.1 ^ (m + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω w.1 c₀))) →
      ∀ y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset _)},
        ‖((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ
          (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ J)) y‖ ≤
        C * A' * layerScale L k Ω y.1.1 ^ m *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1.1 c₀)) := by
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_one_sub_landau_conjTranspose_le_pow hγ hε₀ hC hCad hρ hL ha m
  refine ⟨C, lam₀, ε₂, ϱ₀, ν₀, hC0, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW
    lam hlam hlamle c₀ J A' hA' hJ y ↦ ?_⟩
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hN
    (fun j hj hjk x hx y' hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y' hy))
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε hW lam hlam hlamle c₀ J A' hA' hJ y

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_one_sub_landau_conjTranspose_le_pow_of_plaquette` (the carrier's
averages `Qb`, `Q′`, not the print's; all links of the torus; the plaquettes only; `L ≥ 2`).

**The field `G′ R D*` at the carrier's objects, `X_{m+1} → Y_{m+2}`, with the constants chosen
before the plaquette constant** (T. Bałaban, CMP 99 (1985), 389: `G′ R D* = G′ D* - G′ P D*`,
`P = I - R`, p. 399; the first and third entries of (3.42) and the third entry of (3.49); at
`m = 0` this is `X₁ → Y₂`, the field `G′ R Dᴴ w` of a value `w ∈ X₁`): for `L ≥ 2`, `a > 0` and
`m ∈ ℕ` there are `C ≥ 0`, `λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the
depth, the geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, for every rate `0 ≤ λ ≤ λ₀`, corner `c₀` and `1`-form
with `‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ D(x, c₀)}`:
`‖(G′ R D* J)(z)‖ ≤ C A ℓ(z)^{m+2} e^{-λ D(z, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow` at the contour frame of the
adjoint representation, as there. -/
theorem exists_norm_landau_conjTranspose_le_pow_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (m : ℕ) :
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ w, ‖euclideanField J w‖ ≤ A' * layerScale L k Ω w.1 ^ (m + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω w.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (Function.extend Subtype.val
          ((multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
              (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ J)))
          0) z‖ ≤
        C * A' * layerScale L k Ω z ^ (m + 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_landau_conjTranspose_le_pow hγ hε₀ hC hCad hρ hL ha m
  refine ⟨C, lam₀, ε₂, ϱ₀, ν₀, hC0, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW
    lam hlam hlamle c₀ J A' hA' hJ z ↦ ?_⟩
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hN
    (fun j hj hjk x hx y' hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y' hy))
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε hW lam hlam hlamle c₀ J A' hA' hJ z

open scoped Matrix.Norms.L2Operator in
/-- **The field `r = 𝒲 (R Dᴴ w)` for a uniformly averaging frame, `X_{m+1} → X_{m-1}`, with the
constants chosen before the plaquette constant**
(`𝒲 = Δ D G′ R`, `Δ` the Hessian matrix at `W`, `D` the
covariant differences at `Ad W`, `G′` the multiscale Green function of the averages, `R` the
Landau projection; T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.120), pp. 418–419; at `m = 0` this is
the field `r` of `inv_gaugeComplementHessian_add_mulVec_eq` in `X₋₁` for a value `w ∈ X₁`): for
`Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0` and `m ∈ ℕ` there are
`C ≥ 0`, `λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before
the volume, the depth, the geometry, the separation and the background, such that at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, for every
rate `0 ≤ λ ≤ λ₀` and `1`-form with `‖w(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ D(x, c₀)}`:
`‖(𝒲 (R Dᴴ w))(x, μ)‖ ≤ C ε_J A ℓ(x)^{m-1} e^{-λ D(x, c₀)}`. Proof: `𝒲 R Dᴴ w = Δ D (G′ R Dᴴ w)`
(`R R = R`, `mul_submatrix_mulVec_conjTranspose_eq_extend`); `G′ R Dᴴ : X_{m+1} → Y_{m+2}`
(`IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow`) and
`Δ D : Y_{m+2} → X_{m-1}` from its
entry shape under the current
(`layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le`,
`norm_euclideanField_mulVec_le_of_entry_adjacent`), with `log L / (ϱ - 1) ≤ 1` from
`ϱ ≥ 2 + log L`. -/
theorem exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (m : ℕ) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField w l‖ ≤
        A' * layerScale L k Ω l.1 ^ (m + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w)) (x, μ)‖ ≤
        C * εJ * A' * layerScale L k Ω x ^ ((m : ℤ) - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  obtain ⟨C₂, lam₂, ϱs₂, εs₂, νs₂, hC₂, hlam₂, hεs₂, H₂⟩ :=
    hΦ.exists_norm_landau_conjTranspose_le_pow hγ hε₁ hC₀
      (by positivity : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) hL ha m
  refine ⟨2 * (Fintype.card κ : ℝ) ^ 2 * (2 * ‖τᵣ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2) *
      (L : ℝ) ^ (((m + 2 : ℕ) : ℤ) - 2).natAbs *
      Real.exp ((((m + 2 : ℕ) : ℤ) - 2).natAbs + lam₂) * C₂, lam₂, εs₂,
    max ϱs₂ (2 + Real.log L), max νs₂ M₀, by positivity, hlam₂, hεs₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ hJ Q' hQ' D hD Rℓ hRℓ P
      hP lam hlam hlamle c₀ w A' hA' hw x μ ↦ ?_⟩
  subst hQ' hD hRℓ hP
  have hϱ2 : 2 + Real.log L ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2, hlog]
  have hθ : Real.log L / (ϱ - 1) ≤ 1 :=
    (div_le_one₀ (by linarith only [hϱ1])).2 (by linarith only [hϱ2])
  have hG := H₂ N K k Ω hgeom hkK
    (((le_max_right _ _).trans hN).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega)))
    ((le_max_left _ _).trans hN)
    (fun j hj hjk x' hx y' hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hϱ) (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x' hx y' hy))
    o ho ho' F hF W ε hε0 hε hW lam hlam hlamle c₀ w A' hA' hw
  have hs : ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c x ↦ Φ N K F W (layer k Ω c) x)) a)⁻¹ *ᵥ
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *ᵥ
            (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ w)))
        0) z‖ ≤
      C₂ * A' * layerScale L k Ω z ^ (((m + 2 : ℕ) : ℤ)) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) :=
    fun z ↦ (hG z).trans_eq (by rw [zpow_natCast])
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hgeom hϱ1.le hsep hεJ W hJ j y
  have hE₀ : 0 ≤ 2 * ‖τᵣ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have h := norm_euclideanField_mulVec_le_of_entry_adjacent hgeom hϱ1 hsep _ hE₀ hK
    ((m + 2 : ℕ) : ℤ) hlam c₀ _ (mul_nonneg hC₂ hA') hs x μ
  have hexp : (((m + 2 : ℕ) : ℤ) - 3) = (m : ℤ) - 1 := by push_cast; ring
  rw [hexp] at h
  have heq := mul_submatrix_mulVec_conjTranspose_eq_extend
    (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ mem_univ x.1) (torusHessianMatrix b τᵣ W)
    (torusDiffMatrix (fun l ↦ 𝒜 (W l)))
    ((multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c x ↦ Φ N K F W (layer k Ω c) x)) a)⁻¹)
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c x ↦ Φ N K F W (layer k Ω c) x)) a)
    (isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
      (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x))
        a).isIdempotentElem.eq w
  have hθe : Real.exp ((((m + 2 : ℕ) : ℤ) - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) ≤
      Real.exp ((((m + 2 : ℕ) : ℤ) - 2).natAbs + lam₂) :=
    Real.exp_le_exp.2 (add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ) hlamle)
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hK0 : 0 ≤ 2 * (Fintype.card κ : ℝ) ^ 2 *
      (2 * ‖τᵣ‖ * (∑ c, ‖(b c : A)‖) ^ 2 * (L : ℝ) ^ 2) *
      (L : ℝ) ^ (((m + 2 : ℕ) : ℤ) - 2).natAbs * C₂ * εJ * A' *
      layerScale L k Ω x ^ ((m : ℤ) - 1) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by positivity
  refine (congrArg (fun v ↦ ‖euclideanField v (x, μ)‖) heq).trans_le (h.trans ?_)
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hθe hK0).trans (le_of_eq (by ring)))

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette`. -/
example [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (m : ℕ) :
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField w l‖ ≤
        A' * layerScale L k Ω l.1 ^ (m + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w)) (x, μ)‖ ≤
        C * εJ * A' * layerScale L k Ω x ^ ((m : ℤ) - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, εs, ϱs, νs, hC0, hlam₀, hεs, H⟩ :=
    exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette b τ htr hb hL ha hΦ hγ hε₁ hC
      proj hproj m
  exact ⟨C, lam₀, εs, ϱs, νs, hC0, hlam₀, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep ↦
    H N K k Ω hgeom hkK hN ϱ hϱ hsep univ.toList (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily⟩

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_landau_codiff_inv_torusHessian_add_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_landau_codiff_inv_torusHessian_add_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_one_sub_landau_conjTranspose_le_pow_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_one_sub_landau_conjTranspose_le_pow_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_landau_conjTranspose_le_pow_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_landau_conjTranspose_le_pow_of_plaquette

/-- info:
'LatticeGauge.Multiscale.mul_submatrix_mulVec_conjTranspose_eq_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_submatrix_mulVec_conjTranspose_eq_extend

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette
