/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerValue

/-!
# The Green operator `T_c⁻¹`, `G₀ ∇_U* J` and `𝒲ᴴ` in weighted sup norms

T. Bałaban, CMP 99 (1985), 389. The print's `G₀` (p. 421) read on the bonds and on the links, and
the adjoint gauge defect `𝒲ᴴ`, in the scale-weighted sup norms, for a uniformly averaging frame and
rows in the class. Each class theorem is followed by its instance at the carrier's objects (an
`example`).

* `exists_norm_inv_hessianCurlDefect_mulVec_le_zpow`: the Green operator `T_c⁻¹` (the print's
  `G₀` on the bonds), `X_p → X_{p+2}` for the values and `X_p → X_{p+1}` for the covariant
  differences, print-uniform; `le_of_le_of_inv_rate_eq` reads its constant at the rate `μ / 8`;
* `exists_norm_inv_torusHessian_add_codiff_le`: the value of `G₀ ∇_U* J` at a source on one cell,
  at the scale `ℓ¹` (the term `w` in `X₁`);
* `exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette`: the adjoint gauge defect
  `𝒲ᴴ : X_q → Y_{q-1}` at the print's objects, print-uniform.

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementValue` (AGAINST THE PRINT there).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The constant of `T⁻¹ : X_p → X_{p+2}` at the rate `μ / 8`**: a bound
`n ≤ X L_q κ(r/64) B ℓ e^{-(r/32) D}` with `r = μ / 8` gives
`n ≤ X κ(μ/512) L_q B ℓ e^{-(μ/256) D}` (the shape of the bound of the Green operator of the
`1`-forms of the class of rows in the scale-weighted norms, `r` the rate of the class). -/
theorem le_of_le_of_inv_rate_eq (κf : ℝ → ℝ) {n X Lq r μ B l D : ℝ} (hr : r = μ / 8)
    (h : n ≤ X * Lq * κf (r / 64) * B * l * Real.exp (-(r / 32 * D))) :
    n ≤ X * κf (μ / 8 / 64) * Lq * B * l * Real.exp (-(μ / 8 / 32 * D)) := by
  subst hr
  exact h.trans_eq (by ring)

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
/-- **The Green operator `T_c⁻¹` of the `1`-forms in the scale-weighted norms for a uniformly
averaging frame and rows in the class, at every small enough rate, with the constant chosen before
the plaquette constant** (`T_c = G⁻¹(Qb) + Δ'`, `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`): `T_c⁻¹`
is the print's `G₀`, T. Bałaban, CMP 99 (1985), 389, p. 421, read on the bonds; `X_p → X_{p+2}`
for the values and `X_p → X_{p+1}` for the covariant differences, `|p| ≤ 3`): for `Φ` uniformly
averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the rows, such that for every order,
contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`,
every source `f` on the bonds with `‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, `r₁ ≥ μ / 256`, has
`‖(T_c⁻¹ f)(x, ν)‖ ≤ C L^{|p|} B ℓ(x)^{p+2} e^{-(μ/256) D(r(x), c)}` and covariant differences at
most `C L^{|p|} B ℓ(x)^{p+1} e^{-(μ/256) D(r(x), c)}`. Proof: the `T_c⁻¹` conjunct of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` at
`E = Δ'`, Hermitian with the sup form of
`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`, the rows at the parameter of
`exists_pos_rowsBudget_smallness`, read at the rate `μ / 8` by `le_of_le_of_inv_rate_eq`. -/
theorem exists_norm_inv_hessianCurlDefect_mulVec_le_zpow [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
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
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ Φ N K F W (layer k Ω c) z)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ Φ N K F W (layer k Ω c) z)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)
          ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₁ hC₀ hCad hρ hL ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, hcH0⟩ : ∃ cH : ℝ, cH = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcH : 0 ≤ cH := by
    rw [hcH0]
    positivity
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    R ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  have hεc : 0 < min (min εK εK') (min ε₃ ε₅) := lt_min (lt_min hεK hεK') (lt_min hε₃ hε₅)
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min εK εK') (min ε₃ ε₅))
    (e₀ := cH * min (min εK εK') (min ε₃ ε₅))
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * (((R : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * ((R : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hRi := HR _ hεc.le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hRi)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * (((R : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity))),
    fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((R : ℝ)) * L + 2 * Fintype.card ι))
  obtain ⟨X₀, hX₀d⟩ : ∃ X₀ : ℝ, X₀ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * (((R : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * (((R : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X₀ := by
    rw [hX₀d]
    positivity
  have h64 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64)
  refine ⟨X₀ * layerSumConst (Fintype.card ι) L (μ / 8 / 64),
    min (min (min εK εK') (min ε₃ ε₅)) ε₄,
    max (max (max ϱK ϱK') ϱν)
      (max (max (2 * (((R : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (max (1 + 2 * 8 * Real.log L / (μ / 4))
                  (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
                    (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64)))))))))),
    q₂, max (max ν₀ M₀) (12 * L + 16 * Fintype.card ι + 16), ?_, lt_min hεc hε₄, hq₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs' hW q hq Qb hQb p hp c f B r₁ hr₁
      hf x ν₁ ↦ ?_⟩
  · exact mul_nonneg hX₀ h64
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ, ⟨hϱG, hϱGc⟩, hϱ3, hϱ64⟩ := hϱ
  obtain ⟨⟨hN₀, hM₀⟩, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min εK εK') (min ε₃ ε₅) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεε₃ : ε ≤ ε₃ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hM₀L : M₀ ≤ L * N := hM₀.trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hr := hQb.mono (q' := q₂) (hq.trans (le_abs_self q₂))
  have h4L : 4 * (L : ℝ) ≤ ϱ := (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * Fintype.card ι by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
    linarith only [this]) (Nat.cast_nonneg L)).trans hϱA₂
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hSup : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        cH * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v y.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := (R : ℝ)) hε0 (by omega) hgeom.nested hsep h4L hR2 hW v x).trans_eq
      (by rw [hcH0]; ring)
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hθG' : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱG).trans_eq
      (by ring)
  have hcG' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos (div_pos hμ (by norm_num)) (by norm_num)) (by norm_num)) hϱGc
  have h3θ' : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos (div_pos hμ (by norm_num))
      (by norm_num)) hϱ1 hϱ3).trans_eq (by ring)
  have h64' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε := mul_nonneg hcH hε0
  have he1 : cH * ε ≤ cH * min (min εK εK') (min ε₃ ε₅) := mul_le_mul_of_nonneg_left hε' hcH
  have key := H N K k Ω o hgeom hkK hM₀L hV.2.2.1 hN₀ ho ho' ϱ hϱK hV.2.2.2 hϱK'
    (by linarith only [hϱA]) hϱA₂ hϱA₃ hsep F hF W ε hε0 hεK1 hεK2 hW R hϱR ν hν hrc ν hν
        (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Qb q₂ KQ hq₂.le hKQ hr.read hr.near hr.entry
    (hessianCurlDefect b τ htr hb W) (cH * ε) he0 (isHermitian_hessianCurlDefect b τ htr hb W) hSup
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hεε₄ le_rfl hB₄.le) hcond8 _ _ rfl rfl
        hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    (by rw [hrH]; exact hθG') (by rw [hrH]; exact hcG') (by rw [hrH]; exact h3θ')
    (by rw [hrH]; exact h64')
  subst hX₀d
  have hv := key.2 p hp c f B r₁
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hr₁) hf x ν₁
  exact ⟨le_of_le_of_inv_rate_eq (layerSumConst (Fintype.card ι) L) hrH hv.1.1,
    fun μ' ↦ le_of_le_of_inv_rate_eq (layerSumConst (Fintype.card ι) L) hrH (hv.1.2 μ')⟩

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_inv_hessianCurlDefect_mulVec_le_zpow`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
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
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)
          ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_inv_hessianCurlDefect_mulVec_le_zpow b τ htr hb (by omega) ha
    hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, q₀, νs, hC₀', hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The value of `G₀ ∇_U* J` at a source on one cell, at the scale `ℓ¹`, for a uniformly
averaging frame and rows in the class** (`T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on all links of the torus,
the inverse of `G₀`, T. Bałaban, CMP 99 (1985), 389, p. 421): there are `C`, a rate `δ₀ > 0`,
`ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry, the
separation, the background and the rows, such that on every geometry, background and rows as in
`exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le`, for every
corner `c`, every `J` supported in the cell of `c` with `‖J‖ ≤ H`, every direction `ν'` and site
`x`: `‖(T⁻¹ ∇_U* J)(x, ν')‖ ≤ C H ℓ(x) e^{-δ₀ D(r(x), c)}`. This is the value of the term
`w = T⁻¹ f` of `exists_norm_smul_inv_gaugeComplementHessian_add_mulVec_sub_le_of_plaquette` at the
derivative source `f = ∇_U* J` in `X₁`. Proof: the transported Hölder bound of that theorem at
`β = 0`, the cutoff `1_{x}` (`Z = Z_β = 1`) and the path of one step from `x`, whose end is not `x`
on a torus of side `≥ 2` (`ν_* ≥ 2`): the transported term vanishes, `ℓ(x)^{1-0} = ℓ(x)` and
`|w|^0 = 1`, so `C = 2 C(0)`. -/
theorem exists_norm_inv_torusHessian_add_codiff_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R : ℕ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ C δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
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
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun s ↦ (T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)) ((s.1, ν'), s.2)) x‖ ≤
        C * H * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨Cβ, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_torusHessian_add_codiff_sub_le b τ htr hb hL ha hΦ hγ hε₁
      hC₀ 0 R hKQ
  refine ⟨2 * Cβ 0, δ₀, εs, ϱs, q₀, max νs 2, hδ₀, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep
    o ho ho' F hF W hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT c hc J hJ Hs hJH ν' x ↦ ?_⟩
  obtain ⟨μ⟩ := (inferInstance : Nonempty ι)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hne : pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x [(μ, true)] ≠ x := by
    have : Fact (1 < towerSize L N K) := ⟨by
      rw [towerSize_eq]
      have h1 : 1 ≤ L ^ K := Nat.one_le_pow K L (by omega)
      calc 1 < 1 * N := by omega
        _ ≤ L ^ K * N := Nat.mul_le_mul h1 le_rfl⟩
    intro h
    have h' := congrFun h μ
    simp [stepTarget] at h'
  have hζZ : ∀ z : ι → ZMod (towerSize L N K),
      ‖(fun z ↦ if z = x then (1 : ℂ) else 0) z‖ ≤ 1 := fun z ↦ by
    by_cases h : z = x <;> simp [h]
  have hζy : ∀ z : ι → ZMod (towerSize L N K), (fun z ↦ if z = x then (1 : ℂ) else 0) z ≠ 0 →
      torusDist x z ≤ ((0 : ℕ) : ℝ) * layerScale L k Ω x := fun z hz ↦ by
    by_cases h : z = x
    · rw [h, torusDist_self]
      simp
    · simp [h] at hz
  have hζβ : ∀ z z' : ι → ZMod (towerSize L N K), torusDist z z' ≤ layerScale L k Ω x →
      layerScale L k Ω x ^ (0 : ℝ) * ‖(fun z ↦ if z = x then (1 : ℂ) else 0) z' -
        (fun z ↦ if z = x then (1 : ℂ) else 0) z‖ ≤ 1 * torusDist z z' ^ (0 : ℝ) :=
    fun z z' _ ↦ by
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
      by_cases h : z = x <;> by_cases h' : z' = x <;> simp [h, h']
  have key := (H N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ hϱ hsep o ho ho' F hF W hW q hq
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT).2 c hc J hJ Hs hJH 0 le_rfl zero_lt_one x
    (fun z ↦ if z = x then (1 : ℂ) else 0) 1 1 zero_le_one hζZ hζy hζβ ν' x [(μ, true)]
  simp only [hne, ite_false, ite_true, zero_smul, map_zero, one_smul, zero_sub,
    norm_neg, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at key
  exact key.trans_eq (by ring)

/-- The (0.4) instance of `exists_norm_inv_torusHessian_add_codiff_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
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
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun s ↦ (T⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ)ᴴ *ᵥ J)) ((s.1, ν'), s.2)) x‖ ≤
        C * H * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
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
  obtain ⟨C, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, H⟩ :=
    exists_norm_inv_torusHessian_add_codiff_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀
    (abs_of_pos hq₀).le Qb hrows

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417); the hypotheses on the background
are the plaquettes and the current, as in the class of the frame; `L ≥ 3`; VALUE norms only.

**The adjoint gauge defect `𝒲ᴴ = R G′ (H D)ᴴ` in weighted sup norms, `X_q → Y_{q-1}`, at the
print's objects, with the constants chosen before the plaquette constant** (`H` the Hessian
matrix at `W`, `D` the covariant differences at `𝒜 ∘ W`, `G′` the multiscale Green function of
the contour averages, `R` the Landau projection; T. Bałaban, CMP 99 (1985), 389, pp. 418–419): for
`L ≥ 3`, `a > 0` and every integer `q` there are `C ≥ 0`, `λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`,
bound before the volume, the depth, the geometry, the separation and the background, such that in
the regime there every `1`-form with `‖s(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` on every link has
`‖(𝒲ᴴ s)(z)‖ ≤ C ε_J A ℓ(z)^{q-1} e^{-λ D(z, c₀)}`, `0 ≤ λ ≤ λ₀`. Proof:
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le` at the contour frame of the
adjoint representation (`exists_isUniformAveragingFrame_contourFrame`), the ordering `univ.toList`,
the contour family, `τ_r(a⋆) = τ_r(a)` (`map_star_of_forall_mul_star_nonneg`) and the separation
at `ϱ_*` from the separation at `ϱ ≥ ϱ_*`. -/
theorem exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A' : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField s l‖ ≤
        A' * layerScale L k Ω l.1 ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
            fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ s)) y.1)
            ⟨w, mem_univ _⟩) z‖ ≤
        C * εJ * A' * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le
      b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb
      proj hproj hγ hε₀ hC hL2 ha p
  refine ⟨C, lam₀, ε₂, ϱ₀, ν₀, hC0, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW
    εJ hεJ hJ lam hlam hlamle c₀ s A' hs z ↦ ?_⟩
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hN
    (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy))
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε hW εJ hεJ hJ lam hlam hlamle c₀ s A' hs z

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.le_of_le_of_inv_rate_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_le_of_inv_rate_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_inv_hessianCurlDefect_mulVec_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_inv_hessianCurlDefect_mulVec_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_inv_torusHessian_add_codiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_inv_torusHessian_add_codiff_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette
