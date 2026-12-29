/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LandauLayerTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistMeasure
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityPositivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseResponse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerSumRuleWeighted
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineGlobalGaugeLinear
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerComplement
public import GibbsMeasure.Model.LatticeGauge.Abelian.VectorLaplacian
public import GibbsMeasure.Model.LatticeGauge.TorusBoxPoincare

/-!
# Step 5 of Proposition 6.2 on the native fine field

QED3_supplement.tex, proof of Proposition 6.2: Step 1 (iv) (l.5182), `A_0 = H_θ + 𝐚 + Ã - dλ`;
Step 5 (l.5231–5250), the Wilson energy on the good set, asserted for the pairs with
`q |𝐚|_∞ ≤ L^{-k_⋆}` (l.5240); Step 8 (l.5329–5333), which gives that bound.

* `AffineSignedPerm.chamberEnergy_mul_gaugeLinkField`,
  `AffineSignedPerm.sum_sq_chamberDirac_mul_gaugeLinkField_mulVec`: gauge covariance of the
  chamber energy and of the norm of the chamber Dirac matrix applied to a spinor;
* `AbelianGauge.chamberSeamField_eq_dirConst_sub_gradient`: the seam field of a character is
  a constant field in each direction minus a gradient;
* `AbelianGauge.exists_towerSeamLinkField_eq_mul_gaugeLinkField`: the native fine link field
  at the terminal field `A + c` is a gauge transform of the connection
  `e^{i φ} e^{i q (Ã + H_k A)}` of the Wilson estimate;
* `AbelianGauge.mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood`: Step 5 on
  the native fine field `ψ` and the coarse response `Φ`,
  `m ‖ψ‖² + (ρ/2)(ψ, ∇*∇ψ) ≤ 6 ρ c_b⁻¹ L^{-2k} ‖Φ‖² + β ‖ψ‖²`;
* `LatticeGauge.Abelian.sum_sq_le_div_eight_mul_sum_curl_sq_of_divergence_eq_zero`: (K24) on the
  torus with the constant `N²/8`, and `abs_le_rpow_mul_of_divergence_eq_zero`,
  `|A|_∞ ≤ N^{5/2} |dA|_∞` for a coclosed field of mean zero on `(ℤ/N)³` (l.5329–5331);
* `LatticeGauge.Abelian.abs_mul_lineLandauMinimizer_le_inv_pow_of_terminalSmallness`:
  `q |H_k A|_∞ ≤ L^{-k}` on the set `𝖭` of Step 7 from (K24), the kernel bound of `C_0` and the
  first clause of the terminal smallness (l.5329–5333), every premise a clause of the print;
* `AbelianGauge.mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness`: Step 5 on the
  native fine field with that premise discharged;
* `AbelianGauge.exists_mem_le_varpi_mul_of_twistAverage`, `exists_mem_twistCorner_le_varpi_mul`:
  Step 7 (l.5269–5310), the mean over `𝖭` gives a terminal pair with
  `𝖯^{0,A+c_θ}(𝒢^c) ≤ ϖ μ̄(𝒢^c)`, from the identity of the terminal-coordinate lemma and the
  bounds on `Y_*`, `ν̄(1)` and `𝗆_*` that the print quotes (a reduction to those inputs);
* `AbelianGauge.setIntegral_towerGood_indicator_mul_fineWeight_eq`,
  `AbelianGauge.twistAverage_setIntegral_towerGood_indicator_mul_fineWeight_eq`: the identity of
  Step 7 (l.5270–5276) on the native measures, Lemma qcm:terminal-coordinate-observable at
  `Φ(A, ζ) = 1_𝓑(ζ)`, at one twist and averaged over the twist;
* `AbelianGauge.setIntegral_norm_det_mul_re_sub_le_of_sumRule`: Step 2 (l.5186–5194) on the
  native objects, from the pointwise sum rule (SR): for every Borel set `𝓑` of the box,
  `∫ det B (Re z - b⁻¹ ‖Φ‖²) ≤ L^k ∫_𝓑 det B (μ ‖ψ‖² + W) + ¼ ∫_{𝓑ᶜ} det B`;
* `AbelianGauge.measureReal_le_add_three_mul_setIntegral_div_of_le`: the last display of Step 9
  (l.5343–5358), `𝖯^{A'}(𝓑) ≤ e + 3 𝖯^{0,A'}(𝓑)`, from Chebyshev's inequality, as a reduction to
  the inputs the print quotes there (`𝖤 det 𝒟 ≤ 1.21 det D(c_θ)`, `det 𝒟 ≥ (9/16) det D(c_θ)` on
  the event of (K23), `‖K_E‖ ≤ ϰ_D/2` and `8 ϰ_D⁻² ℓ³ δ_2 ≤ e`).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

open CubicalCell

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The chamber energy is the chamber energy over the set of all photon sites. -/
theorem chamberEnergy_eq_chamberEnergyOn_univ (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (w : Fin (n + 2) → ℝ) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergy p u w f = chamberEnergyOn p u w univ f := by
  rw [chamberEnergy_eq_sum_clusterEnergy_add, chamberEnergyOn]
  congr 2
  refine (sum_subset (subset_univ _) fun a _ h ↦ absurd ?_ h).symm
  exact mem_filter.2 ⟨mem_univ a, mem_univ _, mem_univ _⟩

/-- **The chamber energy is gauge covariant**: `(g⁻¹ f, 𝓛_{u · dg} g⁻¹ f) = (f, 𝓛_u f)`. -/
theorem chamberEnergy_mul_gaugeLinkField (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (w : Fin (n + 2) → ℝ) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergy p (u * gaugeLinkField p g) w (fun a ↦ ((g a.1.1)⁻¹ : Circle) * f a) =
      chamberEnergy p u w f := by
  rw [chamberEnergy_eq_chamberEnergyOn_univ, chamberEnergy_eq_chamberEnergyOn_univ,
    chamberEnergyOn_mul_gaugeLinkField]

/-- **The chamber Dirac matrix is gauge covariant on spinors**:
`(𝒟_{u · dg} g⁻¹ f)(a) = g(π a)⁻¹ (𝒟_u f)(a)`. -/
theorem chamberDirac_mul_gaugeLinkField_mulVec (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    (chamberDirac p γ w ρ M (u * gaugeLinkField p g) *ᵥ
        fun b ↦ ((g b.1.1)⁻¹ : Circle) * f b) a =
      ((g a.1.1)⁻¹ : Circle) * (chamberDirac p γ w ρ M u *ᵥ f) a := by
  have h := finsum_chamberDirac_mul_gauge p γ w ρ M u g
    (fun b ↦ ((g b.1.1)⁻¹ : Circle) * f b) a
  have hc (b : (X × SignedPerm (Fin (n + 1))) × s) :
      (g b.1.1 : ℂ) * ((((g b.1.1)⁻¹ : Circle) : ℂ) * f b) = f b := by
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  simp only [finsum_eq_sum_of_fintype, hc] at h
  simp only [mulVec, dotProduct]
  rw [h, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

/-- **The norm of the chamber Dirac matrix on a spinor is gauge invariant**:
`‖𝒟_{u · dg} g⁻¹ f‖ = ‖𝒟_u f‖`. -/
theorem sum_sq_chamberDirac_mul_gaugeLinkField_mulVec (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖(chamberDirac p γ w ρ M (u * gaugeLinkField p g) *ᵥ
        fun b ↦ ((g b.1.1)⁻¹ : Circle) * f b) a‖ ^ 2 =
      ∑ a, ‖(chamberDirac p γ w ρ M u *ᵥ f) a‖ ^ 2 :=
  sum_congr rfl fun a _ ↦ by
    rw [chamberDirac_mul_gaugeLinkField_mulVec, norm_mul, Circle.norm_coe, one_mul]

/-- **A Wilson-type bound is gauge invariant**: a bound
`m ‖f‖² + (ρ/2)(f, 𝓛_U f) ≤ a ‖𝒟_U f‖² + β ‖f‖²` at the link field `U` gives the same bound at
`U · dg` for the spinor `g⁻¹ f`. -/
theorem mass_add_chamberEnergy_le_mul_gaugeLinkField (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (U : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) {m a β : ℝ}
    (h : m * ∑ y, ‖f y‖ ^ 2 + ρ / 2 * chamberEnergy p U w f ≤
      a * ∑ y, ‖(chamberDirac p γ w ρ M U *ᵥ f) y‖ ^ 2 + β * ∑ y, ‖f y‖ ^ 2) :
    m * ∑ y, ‖f y‖ ^ 2 +
        ρ / 2 * chamberEnergy p (U * gaugeLinkField p g) w
          (fun y ↦ ((g y.1.1)⁻¹ : Circle) * f y) ≤
      a * ∑ y, ‖(chamberDirac p γ w ρ M (U * gaugeLinkField p g) *ᵥ
          fun y ↦ ((g y.1.1)⁻¹ : Circle) * f y) y‖ ^ 2 +
        β * ∑ y, ‖f y‖ ^ 2 := by
  rw [chamberEnergy_mul_gaugeLinkField, sum_sq_chamberDirac_mul_gaugeLinkField_mulVec]
  exact h

end AffineSignedPerm

namespace LatticeGauge.Abelian

/-! ### (K24) on the terminal torus and the bound `q |H_k A|_∞ ≤ L^{-k}` at print strength -/

/-- **The flat Weitzenböck identity as quadratic forms**
(`transpose_curl_mul_add_gradient_mul_transpose`): on the torus `(ℤ/N)^ι`,
`‖curl A‖² + ‖δ A‖² = ∑_μ ‖∇ A_μ‖²`, `A_μ(x) = A(x, μ)`. -/
theorem sum_curl_sq_add_sum_divergence_sq {ι : Type*} [Fintype ι] [LinearOrder ι] {N : ℕ}
    [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∑ P, curl (Pi.single · 1) A P ^ 2 + ∑ x, divergence (Pi.single · 1) A x ^ 2 =
      ∑ μ, ∑ l, gradient (Pi.single · 1) (fun x ↦ A ⟨x, μ⟩) l ^ 2 := by
  have e1 : A ⬝ᵥ (((LinearMap.toMatrix' (curl (X := ι → ZMod N) (ι := ι) (Pi.single · 1)))ᵀ *
      LinearMap.toMatrix' (curl (X := ι → ZMod N) (ι := ι) (Pi.single · 1))) *ᵥ A) =
      ∑ P, curl (Pi.single · 1) A P ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      LinearMap.toMatrix'_mulVec, dotProduct]
    simp only [sq]
  have e2 : A ⬝ᵥ ((LinearMap.toMatrix' (gradient (X := ι → ZMod N) (ι := ι) (Pi.single · 1)) *
      (LinearMap.toMatrix' (gradient (X := ι → ZMod N) (ι := ι) (Pi.single · 1)))ᵀ) *ᵥ A) =
      ∑ x, divergence (Pi.single · 1) A x ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_toMatrix'_gradient_mulVec, dotProduct]
    simp only [sq]
  have e3 (μ : ι) : (fun x ↦ A ⟨x, μ⟩) ⬝ᵥ
      (((LinearMap.toMatrix' (gradient (X := ι → ZMod N) (ι := ι) (Pi.single · 1)))ᵀ *
        LinearMap.toMatrix' (gradient (X := ι → ZMod N) (ι := ι) (Pi.single · 1))) *ᵥ
          fun x ↦ A ⟨x, μ⟩) =
      ∑ l, gradient (Pi.single · 1) (fun x ↦ A ⟨x, μ⟩) l ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      LinearMap.toMatrix'_mulVec, dotProduct]
    simp only [sq]
  rw [← e1, ← e2, ← dotProduct_add, ← Matrix.add_mulVec,
    transpose_curl_mul_add_gradient_mul_transpose, dotProduct_linkDiag_mulVec]
  exact sum_congr rfl fun μ _ ↦ e3 μ

/-- **The Poincaré inequality on the whole torus** (`sum_norm_sub_mean_sq_le_torusBox` at the
box of side `N`): a real function of mean zero on `(ℤ/N)^ι` has
`∑_x f(x)² ≤ N²/8 ∑_l (∇f)(l)²`. -/
theorem sum_sq_le_div_eight_mul_sum_gradient_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {N : ℕ} [NeZero N] (f : (ι → ZMod N) → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x ^ 2 ≤ (N : ℝ) ^ 2 / 8 * ∑ l, gradient (Pi.single · 1) f l ^ 2 := by
  have hbox : torusBox (0 : ι → ZMod N) N = univ := by
    refine filter_true_of_mem fun x _ ν ↦ ?_
    rw [ZMod.torusLift_apply]
    exact_mod_cast ZMod.val_lt _
  have h := sum_norm_sub_mean_sq_le_torusBox (E := ℝ) le_rfl (0 : ι → ZMod N) f
  calc ∑ x, f x ^ 2 = ∑ x ∈ torusBox (0 : ι → ZMod N) N,
        ‖f x - ((N : ℝ) ^ Fintype.card ι)⁻¹ • ∑ y ∈ torusBox (0 : ι → ZMod N) N, f y‖ ^ 2 := by
        rw [hbox, hf, smul_zero]
        simp only [sub_zero, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := h
    _ ≤ (N : ℝ) ^ 2 / 8 * ∑ l : LatticeLink (ι → ZMod N) ι,
          ‖f (l.site + Pi.single l.dir 1) - f l.site‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by
        congr 1
        refine sum_congr rfl fun l _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, gradient_apply]
        rfl

/-- **(K24) on the torus, with the constant of the box Poincaré inequality**
(QED3_supplement.tex l.4861–4864): every coclosed one-cochain `A` of mean zero in each direction
on `(ℤ/N)^ι` satisfies `‖A‖² ≤ N²/8 ‖dA‖²`. The print has `‖dA‖² ≥ 16 N⁻² ‖A‖²`, the constant
`N²/16`; here `N²/8`, from the box Poincaré inequality on each component and the flat
Weitzenböck identity. Its one use, `abs_le_rpow_mul_of_divergence_eq_zero`, gives the print's
bound `|A|_∞ ≤ N^{5/2} |dA|_∞` (l.5329–5331) with either constant. -/
theorem sum_sq_le_div_eight_mul_sum_curl_sq_of_divergence_eq_zero {ι : Type*} [Fintype ι]
    [LinearOrder ι] {N : ℕ} [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (hdiv : divergence (Pi.single · 1) A = 0) (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) :
    ∑ l, A l ^ 2 ≤ (N : ℝ) ^ 2 / 8 * ∑ P, curl (Pi.single · 1) A P ^ 2 := by
  have hW := sum_curl_sq_add_sum_divergence_sq A
  have h0 : ∑ x, divergence (Pi.single · 1) A x ^ 2 = 0 := by simp [hdiv]
  rw [h0, add_zero] at hW
  rw [hW, sum_latticeLink_eq, mul_sum]
  exact sum_le_sum fun μ _ ↦
    sum_sq_le_div_eight_mul_sum_gradient_sq (fun x ↦ A ⟨x, μ⟩) (hmean μ)

/-- **`|A|_∞ ≤ ℓ^{5/2} |dA|_∞` on the terminal torus** (QED3_supplement.tex l.5329–5331, the
use of (K24) in Step 8 of the proof of Proposition 6.2): a coclosed one-cochain of mean zero in
each direction on `(ℤ/N)³` with `|dA| ≤ t` on every plaquette has `|A| ≤ N^{5/2} t` on every
link (`‖A‖² ≤ N²/8 · 3 N³ t²`, three plaquettes at each site). -/
theorem abs_le_rpow_mul_of_divergence_eq_zero {N : ℕ} [NeZero N]
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (hdiv : divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {t : ℝ} (ht : ∀ P, |curl (Pi.single · 1) A P| ≤ t)
    (l : LatticeLink (Fin 3 → ZMod N) (Fin 3)) : |A l| ≤ (N : ℝ) ^ (5 / 2 : ℝ) * t := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (ht ⟨0, 0, 1, by decide⟩)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hP : ∑ _P : LatticePlaquette (Fin 3 → ZMod N) (Fin 3), t ^ 2 =
      3 * (N : ℝ) ^ 3 * t ^ 2 := by
    rw [sum_latticePlaquette_eq]
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Nat.cast_pow]
    have h3 : Fintype.card {q : Fin 3 × Fin 3 // q.1 < q.2} = 3 := by decide
    rw [h3]
    push_cast
    ring
  have hcurl : ∑ P, curl (Pi.single · 1) A P ^ 2 ≤
      ∑ _P : LatticePlaquette (Fin 3 → ZMod N) (Fin 3), t ^ 2 :=
    sum_le_sum fun P _ ↦ sq_le_sq.2 ((ht P).trans (le_abs_self t))
  have hl : A l ^ 2 ≤ ∑ l', A l' ^ 2 := single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ l)
  have hN52 : ((N : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast hN, show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have h2 : |A l| ^ 2 ≤ ((N : ℝ) ^ (5 / 2 : ℝ) * t) ^ 2 := by
    rw [sq_abs, mul_pow, hN52]
    calc A l ^ 2 ≤ (N : ℝ) ^ 2 / 8 * (3 * (N : ℝ) ^ 3 * t ^ 2) :=
          hl.trans ((sum_sq_le_div_eight_mul_sum_curl_sq_of_divergence_eq_zero A hdiv
            hmean).trans (mul_le_mul_of_nonneg_left (hcurl.trans_eq hP) (by positivity)))
      _ = 3 / 8 * ((N : ℝ) ^ 5 * t ^ 2) := by ring
      _ ≤ (N : ℝ) ^ 5 * t ^ 2 := by
          linarith [mul_nonneg (pow_nonneg hN 5) (sq_nonneg t)]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h2

/-- **`e_⋆ |H_{k_⋆} A|_∞ ≤ e_⋆ C_0 ℓ_⋆^{5/2} r_1 ≤ r_1`** (QED3_supplement.tex l.5329–5331, Step 8
of the proof of Proposition 6.2), from (K24), the first clause of the terminal smallness
(l.8277–8278, `8 C_0² ℓ_⋆⁶ (b_-⁻¹ + μ_⋆⁻¹) ≤ e_⋆^{-ε/2}`) and the kernel bound
`|H_{k_⋆} A|_∞ ≤ C_0 |A|_∞` of the terminal constant (l.5329, for every real `A`). In the
carrier's units the terminal field is `(L^k)^{1/2}` times the print's (the terminal field
`(L^{k⋆})^{1/2} A'` of `TowerCoarseMeanTuned`), the fine photon field is
`lineLandauMinimizer = L^{-k} H_k`, and `e_⋆ = q L^{k/2} = |q| c_k`, `c_k = towerCurlScale`:
for a coclosed `A` of mean zero on `(ℤ/ℓ)³` (`A ∈ V_t`, l.5140–5141) with `|curl A| ≤ c_k r_1`
(the set `𝖭` of Step 7, `|dA|_∞ ≤ r_1`, l.5292), `0 < b_- ≤ 1` (`b_⋆ ∈ [b_-, 1]`, l.5310),
`μ_⋆ ≥ 0`, `ε ≤ 4` (`ε ≤ 1/200`, l.8704) and `e_⋆ ≤ 1` (l.4705):
`|q| L^k |H_k A| ≤ e_⋆ C_0 ℓ^{5/2} r_1` on every fine link, and `e_⋆ C_0 ℓ^{5/2} r_1 ≤ r_1`. -/
theorem abs_mul_lineLandauMinimizer_le_of_terminalSmallness (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {C₀ : ℝ}
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (hdiv : divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {q r₁ bm μs ε : ℝ}
    (hcurl : ∀ P, |curl (Pi.single · 1) A P| ≤ towerCurlScale L (Fin 3) k * r₁)
    (hbm : 0 < bm) (hbm1 : bm ≤ 1) (hμs : 0 ≤ μs) (hε : ε ≤ 4)
    (he1 : |q| * towerCurlScale L (Fin 3) k ≤ 1)
    (hsmall : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤
      (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2)) :
    (∀ l, |q| * ((L : ℝ) ^ k * |lineLandauMinimizer L N k A l|) ≤
        |q| * towerCurlScale L (Fin 3) k * C₀ * (N : ℝ) ^ (5 / 2 : ℝ) * r₁) ∧
      |q| * towerCurlScale L (Fin 3) k * C₀ * (N : ℝ) ^ (5 / 2 : ℝ) * r₁ ≤ r₁ := by
  have hc0 : 0 < towerCurlScale L (Fin 3) k := towerCurlScale_pos k
  have hr₁ : 0 ≤ r₁ := le_of_mul_le_mul_left (by
    rw [mul_zero]; exact (abs_nonneg _).trans (hcurl ⟨0, 0, 1, by decide⟩)) hc0
  have hA := abs_le_rpow_mul_of_divergence_eq_zero A hdiv hmean hcurl
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
  have hN52 : ((N : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast hN, show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  set e := |q| * towerCurlScale L (Fin 3) k with he
  have he0 : 0 ≤ e := mul_nonneg (abs_nonneg q) hc0.le
  have hg : 1 ≤ bm⁻¹ + μs⁻¹ :=
    ((one_le_inv₀ hbm).2 hbm1).trans (le_add_of_nonneg_right (inv_nonneg.2 hμs))
  have hee : e ^ 2 * e ^ (-ε / 2) ≤ 1 := by
    rcases he0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
      exact Real.rpow_le_one he0 he1 (by push_cast; linarith)
  have h8 : 8 * (C₀ ^ 2 * (N : ℝ) ^ 6) ≤ e ^ (-ε / 2) := by
    calc 8 * (C₀ ^ 2 * (N : ℝ) ^ 6) = 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * 1 := by ring
      _ ≤ 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ _ := hsmall
  have hX : e * C₀ * (N : ℝ) ^ (5 / 2 : ℝ) ≤ 1 := by
    have hsq : (e * C₀ * (N : ℝ) ^ (5 / 2 : ℝ)) ^ 2 ≤ 1 := by
      rw [mul_pow, mul_pow, hN52]
      have h56 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hN1 (by norm_num)
      calc e ^ 2 * C₀ ^ 2 * (N : ℝ) ^ 5 ≤ e ^ 2 * (C₀ ^ 2 * (N : ℝ) ^ 6) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h56 (sq_nonneg _))
              (sq_nonneg _)
        _ ≤ e ^ 2 * (e ^ (-ε / 2) / 8) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = e ^ 2 * e ^ (-ε / 2) / 8 := by ring
        _ ≤ 1 := by linarith
    exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).1 hsq)
  refine ⟨fun l ↦ ?_, ?_⟩
  · calc |q| * ((L : ℝ) ^ k * |lineLandauMinimizer L N k A l|)
        ≤ |q| * (C₀ * ((N : ℝ) ^ (5 / 2 : ℝ) * (towerCurlScale L (Fin 3) k * r₁))) :=
          mul_le_mul_of_nonneg_left (hC₀ A _ hA l) (abs_nonneg q)
      _ = e * C₀ * (N : ℝ) ^ (5 / 2 : ℝ) * r₁ := by rw [he]; ring
  · calc e * C₀ * (N : ℝ) ^ (5 / 2 : ℝ) * r₁ ≤ 1 * r₁ := mul_le_mul_of_nonneg_right hX hr₁
      _ = r₁ := one_mul _

/-- **`q |𝐚|_∞ ≤ L^{-k_⋆}` on the set `𝖭`, at print strength** (QED3_supplement.tex l.5329–5333,
Step 8 of the proof of Proposition 6.2: "Consequently `q|𝐚|_∞ ≤ L^{-k_⋆}`"; the premise of
Step 5, l.5240): under the hypotheses of `abs_mul_lineLandauMinimizer_le_of_terminalSmallness`
and `r_1 ≤ 1` (l.5293), the fine photon field of the terminal field satisfies
`|q H_k A| ≤ L^{-k}` on every fine link. Every premise is a clause of the print. -/
theorem abs_mul_lineLandauMinimizer_le_inv_pow_of_terminalSmallness (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] {C₀ : ℝ}
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (hdiv : divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {q r₁ bm μs ε : ℝ}
    (hcurl : ∀ P, |curl (Pi.single · 1) A P| ≤ towerCurlScale L (Fin 3) k * r₁)
    (hbm : 0 < bm) (hbm1 : bm ≤ 1) (hμs : 0 ≤ μs) (hε : ε ≤ 4)
    (he1 : |q| * towerCurlScale L (Fin 3) k ≤ 1)
    (hsmall : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤
      (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2)) (hr₁ : r₁ ≤ 1) :
    ∀ l, |q * lineLandauMinimizer L N k A l| ≤ ((L : ℝ) ^ k)⁻¹ := by
  obtain ⟨h1, h2⟩ := abs_mul_lineLandauMinimizer_le_of_terminalSmallness L k N hC₀ A hdiv
    hmean hcurl hbm hbm1 hμs hε he1 hsmall
  intro l
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  calc |q * lineLandauMinimizer L N k A l|
      = ((L : ℝ) ^ k)⁻¹ * (|q| * ((L : ℝ) ^ k * |lineLandauMinimizer L N k A l|)) := by
        rw [abs_mul, mul_left_comm, inv_mul_cancel_left₀ hLk.ne']
    _ ≤ ((L : ℝ) ^ k)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left ((h1 l).trans (h2.trans hr₁)) (inv_nonneg.2 hLk.le)
    _ = ((L : ℝ) ^ k)⁻¹ := mul_one _

end LatticeGauge.Abelian

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

/-- **The seam field of a character is a constant field minus a gradient** (QED3.tex 31a47c5
l.6428–6431): on `(ℤ/T)³`, `A_χ(α_χ) = α_χ/T - ∇ω` with `ω(x) = ∑_μ α_χ{μ} x_μ.val / T`. -/
theorem chamberSeamField_eq_dirConst_sub_gradient (T : ℕ) [NeZero T]
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    chamberSeamField T αχ =
      (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
        ((αχ (Set.powersetCard.ofCard (Finset.card_singleton l.dir)) / T : ℝ) : ℂ)) -
        fun l ↦ (gradient (Pi.single · 1) (fun y : Fin 3 → ZMod T ↦
          ∑ μ, αχ (Set.powersetCard.ofCard (Finset.card_singleton μ)) * ((y μ).val : ℝ) / T)
            l : ℂ) := by
  funext l
  obtain ⟨x, ν⟩ := l
  have hg := gradient_dirPotential (T := T)
    (fun μ ↦ αχ (Set.powersetCard.ofCard (Finset.card_singleton μ))) x ν
  beta_reduce at hg
  simp only [chamberSeamField, Pi.sub_apply]
  rw [seam_equivCubicalCell_mk, hg, ← Complex.ofReal_sub]
  congr 1
  split_ifs <;> ring

variable {L : ℕ} [NeZero L]

/-- **The native fine link field is a gauge transform of the Wilson connection**
(QED3_supplement.tex l.5182, Step 1 (iv) of the proof of Proposition 6.2,
`A_0 = H_θ + 𝐚 + Ã - dλ`): for odd `L`, the fine link field of the tower at the terminal field
`A + c` and the character `α_χ` is `e^{i φ} e^{i q (Ã + H_k A)} · dg` for a site gauge `g`,
with the constant direction field `φ_ν = q (L^{-k} c_ν + α_χ{ν}/T)`, `T = L^k N`, and the
physical Landau layers `Ã` at the basis coordinates of the actual fluctuations. -/
theorem exists_towerSeamLinkField_eq_mul_gaugeLinkField (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (c : Fin 3 → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    ∃ g : (Fin 3 → ZMod (towerSize L N k)) → Circle, ∀ e,
      towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ e =
        ((constantLink (fun ν ↦ q * (((L : ℝ) ^ k)⁻¹ * c ν +
            αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) / towerSize L N k)) e *
          Circle.exp (q * (∑ j, towerLandauLayer L b k N j
              (towerBasisCoord (Fin 3) L b k N fun x ↦ ζ x.1 x.2) (linkEquiv.symm e) +
            lineLandauMinimizer L N k A ⟨(linkEquiv.symm e).1, (linkEquiv.symm e).2⟩)) *
          gaugeLinkField (ZMod.torusCast (towerSize L N k)) g e : Circle) : ℂ) := by
  obtain ⟨χ, hχ⟩ := exists_towerField_add_dirConst_eq_add_sum_towerLandauLayer hL b k N A c ζ
  let ω : (Fin 3 → ZMod (towerSize L N k)) → ℝ := fun y ↦
    ∑ μ, αχ (Set.powersetCard.ofCard (Finset.card_singleton μ)) * ((y μ).val : ℝ) /
      (towerSize L N k)
  let B : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ := fun l ↦
    ((((L : ℝ) ^ k)⁻¹ * c l.dir +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton l.dir)) / towerSize L N k +
      (lineLandauMinimizer L N k A l + ∑ j, towerLandauLayer L b k N j
        (towerBasisCoord (Fin 3) L b k N fun x ↦ ζ x.1 x.2) (l.site, l.dir)) : ℝ) : ℂ)
  have hlink := linkPhaseC_sub_gradient (ZMod.torusCast (towerSize L N k)) q B (ω - χ)
  simp only [ZMod.torusCast_single] at hlink
  have hsum : (fun l ↦ (towerField (Fin 3) L k N (A + fun l ↦ c l.dir) ζ l : ℂ)) +
      chamberSeamField (towerSize L N k) αχ =
      B - fun l ↦ (gradient (Pi.single · 1) (ω - χ) l : ℂ) := by
    rw [chamberSeamField_eq_dirConst_sub_gradient]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, hχ l, map_sub, B, ω]
    push_cast
    ring
  have key : towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ =
      linkPhaseC q B * fun e ↦ (gaugeLinkField (ZMod.torusCast (towerSize L N k))
        (fun x ↦ Circle.exp (-(q * (ω - χ) x))) e : ℂ) := by
    rw [towerSeamLinkField, hsum]
    exact hlink
  refine ⟨fun x ↦ Circle.exp (-(q * (ω - χ) x)), fun e ↦ ?_⟩
  rw [key]
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective e
  simp only [Pi.mul_apply, linkPhaseC_linkEquiv, Circle.coe_mul, constantLink_linkEquiv,
    Equiv.symm_apply_apply]
  congr 1
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
  congr 1
  simp only [B]
  push_cast
  ring

/-- **The native fine operator is the chamber Dirac matrix of the native link field**: for
balanced weights, `∑ᵢ Δᵢ + m = 𝒟_u + m` at any circle-valued representative `u` of the fine
link field of the tower. -/
theorem sum_bondDifferenceC_towerSeamLinkField_add_smul_eq {s : Type*} [Finite s]
    [DecidableEq s] (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) (γ : Fin 3 → Matrix s s ℂ) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ m : ℝ)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : towerSeamLinkField L k N q αχ A ζ = fun e ↦ (u e : ℂ)) :
    ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
        (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1 =
      chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ (ρ / 2 * ∑ i, w i + m) u := by
  let _ := Fintype.ofFinite s
  rw [hu, ← chamberDiracC_eq_sum_bondDifferenceC _ γ w ρ hw, chamberDiracC_coe,
    chamberDirac_add_smul_one]

/-- **Step 5 of Proposition 6.2 at the native link field, for every spinor**
(QED3_supplement.tex l.5231–5250 with Step 1 (iv), l.5182): for odd `L ≥ 4`, at the native fine
link field `u` of the terminal field `A + c` and the character `α_χ`, on the good set, under the
printed smallness clause of Step 10 (l.5373) and the premise `|q H_k A| ≤ L^{-k}` of l.5240,
every spinor `f` on the fine chambers satisfies
`m ‖f‖² + (ρ/2)(f, 𝓛_u f) ≤ 6 ρ c_b⁻¹ ‖(D_u + m) f‖² + β ‖f‖²`. The connection of the Wilson
estimate is moved to `u` by the site gauge of
`exists_towerSeamLinkField_eq_mul_gaugeLinkField`. -/
theorem mass_add_wilsonEnergy_le_towerSeamLinkField_of_towerLandauGood {κ s : Type*}
    [Fintype κ] [Fintype s] [DecidableEq s] (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L)
    (h4 : 4 ≤ L) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t) (qb : Fin k → ℝ) {v p : ℝ} (hv : 1 ≤ v)
    (hp : 0 ≤ p) (hq : ∀ i, qb i ≤ v ^ p) (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (c : Fin 3 → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hz : towerBasisCoord (Fin 3) L b k N (fun x ↦ ζ x.1 x.2) ∈ towerBox (Fin 3) L k N qb)
    (ha : ∀ l, |q * lineLandauMinimizer L N k A l| ≤ ((L : ℝ) ^ k)⁻¹)
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (m : ℝ)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ = fun e ↦ (u e : ℂ))
    (f₀ : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s → ℂ) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w ρ
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let β := m + 6 * ρ / cb * m ^ 2 + 4 * ρ * C₅ * ((L : ℝ) ^ k)⁻¹ ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2
    towerBasisCoord (Fin 3) L b k N (fun x ↦ ζ x.1 x.2) ∈
        towerLandauGood L b k N J ℓ (by omega) R →
      64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v ^ (10 * p) ≤ 1 →
      m * ∑ y, ‖f₀ y‖ ^ 2 + ρ / 2 * chamberEnergy proj u w f₀ ≤
        6 * ρ / cb * ∑ y, ‖(chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + m) u *ᵥ f₀) y‖ ^ 2 +
          β * ∑ y, ‖f₀ y‖ ^ 2 := by
  intro w cb C₅ R proj J ℓ C β hgood hsmall
  refine (exists_towerSeamLinkField_eq_mul_gaugeLinkField hL b k N q αχ A c ζ).elim
    fun g hg ↦ ?_
  let z := towerBasisCoord (Fin 3) L b k N fun x ↦ ζ x.1 x.2
  let φ : Fin 3 → ℝ := fun ν ↦ q * (((L : ℝ) ^ k)⁻¹ * c ν +
    αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) / towerSize L N k)
  let a : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 → ℝ :=
    fun l ↦ lineLandauMinimizer L N k A ⟨l.1, l.2⟩
  let U : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle := fun e ↦
    constantLink φ e * Circle.exp (q * ((fun l ↦ ∑ j, towerLandauLayer L b k N j z l)
      (linkEquiv.symm e) + a (linkEquiv.symm e)))
  have huu : u = U * gaugeLinkField proj g := by
    funext e
    apply Circle.ext
    rw [← congrFun hu e, hg e, Pi.mul_apply]
  let f : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s → ℂ :=
    fun y ↦ (g y.1.1 : ℂ) * f₀ y
  have hψ : (fun y ↦ (((g y.1.1)⁻¹ : Circle) : ℂ) * f y) = f₀ := by
    funext y
    simp only [f]
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  have hZ : ∑ y, ‖f y‖ ^ 2 = ∑ y, ‖f₀ y‖ ^ 2 :=
    sum_congr rfl fun y _ ↦ by simp only [f]; rw [norm_mul, Circle.norm_coe, one_mul]
  have hLW : m * (∑ y, ‖f y‖ ^ 2) + ρ / 2 * chamberEnergy proj U w f ≤
      6 * ρ / cb * (∑ y, ‖(chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + m) U *ᵥ f) y‖ ^ 2) +
        β * ∑ y, ‖f y‖ ^ 2 :=
    mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness L M hL h4 b k N hN qb hz hv hp hq
      hcut q φ a (fun l ↦ ha ⟨l.1, l.2⟩) hγ hγγ hρ hρ' m f hgood hsmall
  have hG := mass_add_chamberEnergy_le_mul_gaugeLinkField proj γ w ρ (ρ / 2 * ∑ i, w i + m)
    U g f hLW
  rw [hψ, ← huu, hZ] at hG
  exact hG

/-- **Step 5 of Proposition 6.2 on the native fine field** (QED3_supplement.tex l.5231–5250,
with Step 1 (iv), l.5182, and the normalization `‖𝒟_0 ψ‖ = L^{-k} ‖Φ‖` of l.4625–4633 and
l.4680): for odd `L ≥ 4`, at the terminal field `A + c`, every character, every real lattice
mass `m` where `B` is invertible and every coarse vector, on the good set and under the printed
smallness clause of Step 10 (l.5373), the source fine field `ψ` and the coarse response `Φ`
satisfy `m ‖ψ‖² + (ρ/2)(ψ, ∇*∇ψ) ≤ 6 ρ c_b⁻¹ L^{-2k} ‖Φ‖² + β ‖ψ‖²`, the fine norms with the
source weight `1/48`. The premise `|q H_k A| ≤ L^{-k}` on every fine link is the print's
(l.5240: the bounds are asserted for the pairs with `q |𝐚|_∞ ≤ L^{-k_⋆}`). The energy is taken
at the native link field `u`, any circle-valued representative of `towerSeamLinkField`. -/
theorem mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood {κ s : Type*}
    [Fintype κ] [Fintype s] [DecidableEq s] (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L)
    (h4 : 4 ≤ L) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t) (qb : Fin k → ℝ) {v p : ℝ} (hv : 1 ≤ v)
    (hp : 0 ≤ p) (hq : ∀ i, qb i ≤ v ^ p) (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (c : Fin 3 → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hz : towerBasisCoord (Fin 3) L b k N (fun x ↦ ζ x.1 x.2) ∈ towerBox (Fin 3) L k N qb)
    (ha : ∀ l, |q * lineLandauMinimizer L N k A l| ≤ ((L : ℝ) ^ k)⁻¹)
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (m : ℝ)
    (hF : IsUnit (towerBlockedOperator L γ ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m
      (A + fun l ↦ c l.dir) ζ).det)
    (vc : (Fin 3 → ZMod N) × s → ℂ)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ = fun e ↦ (u e : ℂ)) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w ρ
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let β := m + 6 * ρ / cb * m ^ 2 + 4 * ρ * C₅ * ((L : ℝ) ^ k)⁻¹ ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2
    let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC proj γ w ρ (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
        ((L : ℝ) ^ k * m) (towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ)
        (towerSitePhase L k N q αχ (A + fun l ↦ c l.dir) ζ) *ᵥ vc)
    let Φ := towerCoarseOperator L γ w ρ k N q αχ m (A + fun l ↦ c l.dir) ζ *ᵥ vc
    towerBasisCoord (Fin 3) L b k N (fun x ↦ ζ x.1 x.2) ∈
        towerLandauGood L b k N J ℓ (by omega) R →
      64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v ^ (10 * p) ≤ 1 →
      m * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) + ρ / 2 * (1 / 48 * chamberEnergy proj u w ψ) ≤
        6 * ρ / cb * ((((L : ℝ) ^ k)⁻¹) ^ 2 * ∑ i, ‖Φ i‖ ^ 2) +
          β * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) := by
  intro w cb C₅ R proj J ℓ C β ψ Φ hgood hsmall
  have hG : m * ∑ y, ‖ψ y‖ ^ 2 + ρ / 2 * chamberEnergy proj u w ψ ≤
      6 * ρ / cb * ∑ y, ‖(chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + m) u *ᵥ ψ) y‖ ^ 2 +
        β * ∑ y, ‖ψ y‖ ^ 2 :=
    mass_add_wilsonEnergy_le_towerSeamLinkField_of_towerLandauGood L M hL h4 b k N hN qb hv hp
      hq hcut q αχ A c ζ hz ha hγ hγγ hρ hρ' m u hu ψ hgood hsmall
  have hD : ∑ i, bondDifferenceC (n := 2) proj γ w ρ
      (towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ) i + (m : ℂ) • 1 =
      chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + m) u :=
    sum_bondDifferenceC_towerSeamLinkField_add_smul_eq L k N q αχ _ ζ γ
      sum_smul_bondDirection_standard ρ m u hu
  have H : 1 / 48 * ∑ i, ‖((∑ i, bondDifferenceC (n := 2) proj γ w ρ
      (towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ) i + (m : ℂ) • 1) *ᵥ ψ) i‖ ^ 2 =
      (((L : ℝ) ^ k)⁻¹) ^ 2 * ∑ i, ‖Φ i‖ ^ 2 :=
    sum_sq_fineOperator_towerMeanField_eq L γ _ ρ k N q αχ m _ ζ hF vc
  rw [hD] at H
  rw [← H]
  calc m * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) + ρ / 2 * (1 / 48 * chamberEnergy proj u w ψ)
      = 1 / 48 * (m * ∑ y, ‖ψ y‖ ^ 2 + ρ / 2 * chamberEnergy proj u w ψ) := by ring
    _ ≤ 1 / 48 * (6 * ρ / cb *
          (∑ y, ‖(chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + m) u *ᵥ ψ) y‖ ^ 2) +
          β * ∑ y, ‖ψ y‖ ^ 2) := mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = _ := by ring

/-- **Step 5 of Proposition 6.2 on the native fine field, with no premise beyond the print's**
(QED3_supplement.tex l.5231–5250 with Step 8, l.5329–5333): the statement of
`mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood` with its premise
`|q H_k A| ≤ L^{-k}` (l.5240) discharged by
`abs_mul_lineLandauMinimizer_le_inv_pow_of_terminalSmallness`: the terminal field is `A + c`
with `A` coclosed of mean zero (`A ∈ V_t`, l.5140–5141) and `|curl A| ≤ c_k r_1` (the set `𝖭`
of Step 7, l.5292, in the carrier's units), `r_1 ≤ 1` (l.5293), the terminal constant `C_0`
through its kernel bound (l.5329), the first clause of the terminal smallness (l.8277–8278)
at `e_⋆ = |q| c_k ≤ 1` (l.4705), `0 < b_- ≤ 1` (l.5310), `μ_⋆ ≥ 0` and `ε ≤ 4` (l.8704). -/
theorem mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness {κ s : Type*}
    [Fintype κ] [Fintype s] [DecidableEq s] (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L)
    (h4 : 4 ≤ L) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t) (qb : Fin k → ℝ) {v p : ℝ} (hv : 1 ≤ v)
    (hp : 0 ≤ p) (hq : ∀ i, qb i ≤ v ^ p) (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (c : Fin 3 → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hz : towerBasisCoord (Fin 3) L b k N (fun x ↦ ζ x.1 x.2) ∈ towerBox (Fin 3) L k N qb)
    {C₀ : ℝ} (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ),
      (∀ c, |B c| ≤ β) → ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0)
    (hmean : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) {r₁ bm μs ε : ℝ}
    (hcurl : ∀ P, |LatticeGauge.Abelian.curl (Pi.single · 1) A P| ≤
      towerCurlScale L (Fin 3) k * r₁)
    (hbm : 0 < bm) (hbm1 : bm ≤ 1) (hμs : 0 ≤ μs) (hε : ε ≤ 4)
    (he1 : |q| * towerCurlScale L (Fin 3) k ≤ 1)
    (hsmall : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤
      (|q| * towerCurlScale L (Fin 3) k) ^ (-ε / 2)) (hr₁ : r₁ ≤ 1)
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (m : ℝ)
    (hF : IsUnit (towerBlockedOperator L γ ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m
      (A + fun l ↦ c l.dir) ζ).det)
    (vc : (Fin 3 → ZMod N) × s → ℂ)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ = fun e ↦ (u e : ℂ)) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w ρ
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let β := m + 6 * ρ / cb * m ^ 2 + 4 * ρ * C₅ * ((L : ℝ) ^ k)⁻¹ ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2
    let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC proj γ w ρ (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
        ((L : ℝ) ^ k * m) (towerSeamLinkField L k N q αχ (A + fun l ↦ c l.dir) ζ)
        (towerSitePhase L k N q αχ (A + fun l ↦ c l.dir) ζ) *ᵥ vc)
    let Φ := towerCoarseOperator L γ w ρ k N q αχ m (A + fun l ↦ c l.dir) ζ *ᵥ vc
    towerBasisCoord (Fin 3) L b k N (fun x ↦ ζ x.1 x.2) ∈
        towerLandauGood L b k N J ℓ (by omega) R →
      64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v ^ (10 * p) ≤ 1 →
      m * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) + ρ / 2 * (1 / 48 * chamberEnergy proj u w ψ) ≤
        6 * ρ / cb * ((((L : ℝ) ^ k)⁻¹) ^ 2 * ∑ i, ‖Φ i‖ ^ 2) +
          β * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) :=
  mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood L M hL h4 b k N hN qb hv hp hq
    hcut q αχ A c ζ hz (abs_mul_lineLandauMinimizer_le_inv_pow_of_terminalSmallness L k N hC₀ A
      hdiv hmean hcurl hbm hbm1 hμs hε he1 hsmall hr₁) hγ hγγ hρ hρ' m hF vc u hu

/-! ### Step 7: from the twist average to one terminal pair, with the factor `ϖ` -/

section TwistTransfer

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

/-- **Step 7 of Proposition 6.2: a terminal pair of `𝖭` with `𝖯^{0,A+c_θ}(𝒢^c) ≤ ϖ μ̄(𝒢^c)`**
(QED3_supplement.tex l.5269–5310, "Taking the mean over `𝖭`, one finds a pair"). The pairs
`(θ, A)` carry a probability `ρ` (the twist average `dθ/(2π)³` times `𝗆_*`); `ν` is the
twist-averaged measure `ν̄` of the fields, `𝔊` the small-field set and `G` the event `𝒢^c`;
`χ = χ_*`, `Y = Y_*(A + c_θ)` and `P = 𝖯^{0,A+c_θ}(𝒢^c)`. The premises are the print's:
the identity of Lemma qcm:terminal-coordinate-observable at `Φ = 1_{𝒢^c}` and at `Φ = 1`
(l.5272–5274), `Y = Rtw_θ (1 + vrem)` with `|vrem| ≤ ε_1` and `|log Rtw_θ| ≤ c_tw`
(l.5287–5290), `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` (l.5291), `χ_* = 1` on `𝖭` (l.5293) and a lower bound
`m_𝖭 ≤ ρ(𝖭)` (l.5294–5300). Then some pair of `𝖭` has
`P ≤ (1 + ε_1) e^{2 c_tw} / ((1 - ε_1)(1 - ε_3)) · m_𝖭⁻¹ · μ̄(G)`, `μ̄ = ν/ν(1)`; the print's
`ϖ` is this factor at `m_𝖭 = (r_1/(2π))³ erf(r_1/√2)^{3ℓ_⋆³}`
(`exists_mem_twistCorner_le_varpi_mul`). -/
theorem exists_mem_le_varpi_mul_of_twistAverage {Ω Ψ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ψ] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (ν : Measure Ψ)
    [IsFiniteMeasure ν] (𝔊 G : Set Ψ) {𝒩 : Set Ω} (h𝒩 : MeasurableSet 𝒩)
    (χ Y P Rtw vrem : Ω → ℝ) {ε₁ ε₃ ctw m𝒩 : ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχ𝒩 : ∀ x ∈ 𝒩, χ x = 1) (hP0 : ∀ x, 0 ≤ P x) (hY : ∀ x, Y x = Rtw x * (1 + vrem x))
    (hvrem : ∀ x, |vrem x| ≤ ε₁) (hR0 : ∀ x, 0 < Rtw x) (hR : ∀ x, |Real.log (Rtw x)| ≤ ctw)
    (hε₁ : ε₁ < 1) (hε₃ : ε₃ < 1) (hYP : Integrable (fun x ↦ χ x * Y x * P x) ρ)
    (hYi : Integrable (fun x ↦ χ x * Y x) ρ) (hPi : IntegrableOn P 𝒩 ρ)
    (hident : ν.real (G ∩ 𝔊) = ∫ x, χ x * Y x * P x ∂ρ)
    (hmass : ν.real 𝔊 = ∫ x, χ x * Y x ∂ρ) (hν : ν.real Set.univ ≤ ν.real 𝔊 / (1 - ε₃))
    (hm𝒩 : 0 < m𝒩) (h𝒩m : m𝒩 ≤ ρ.real 𝒩) :
    ∃ x ∈ 𝒩, P x ≤ (1 + ε₁) * Real.exp (2 * ctw) / ((1 - ε₁) * (1 - ε₃)) / m𝒩 *
      (ν.real G / ν.real Set.univ) := by
  have hρ𝒩 : ρ 𝒩 ≠ 0 := fun h ↦ by
    have : ρ.real 𝒩 = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
    linarith
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero hρ𝒩
  have hε₀ : 0 ≤ ε₁ := (abs_nonneg _).trans (hvrem x₀)
  have hRlo (x : Ω) : Real.exp (-ctw) ≤ Rtw x := by
    rw [← Real.exp_log (hR0 x)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hR x)).1])
  have hRhi (x : Ω) : Rtw x ≤ Real.exp ctw := by
    rw [← Real.exp_log (hR0 x)]
    exact Real.exp_le_exp.2 (abs_le.1 (hR x)).2
  have hYlo (x : Ω) : (1 - ε₁) * Real.exp (-ctw) ≤ Y x := by
    have hv := abs_le.1 (hvrem x)
    rw [hY, mul_comm (1 - ε₁)]
    calc Real.exp (-ctw) * (1 - ε₁) ≤ Rtw x * (1 - ε₁) :=
          mul_le_mul_of_nonneg_right (hRlo x) (by linarith)
      _ ≤ Rtw x * (1 + vrem x) := mul_le_mul_of_nonneg_left (by linarith) (hR0 x).le
  have hYhi (x : Ω) : Y x ≤ (1 + ε₁) * Real.exp ctw := by
    have hv := abs_le.1 (hvrem x)
    rw [hY, mul_comm (1 + ε₁)]
    calc Rtw x * (1 + vrem x) ≤ Rtw x * (1 + ε₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (hR0 x).le
      _ ≤ Real.exp ctw * (1 + ε₁) := mul_le_mul_of_nonneg_right (hRhi x) (by linarith)
  have hY0 (x : Ω) : 0 ≤ Y x :=
    (mul_nonneg (by linarith) (Real.exp_pos _).le).trans (hYlo x)
  have hc₁ : 0 < (1 - ε₁) * Real.exp (-ctw) := mul_pos (by linarith) (Real.exp_pos _)
  -- the small-field mass `ν̄(𝔊)` from above and from below
  have hg_hi : ν.real 𝔊 ≤ (1 + ε₁) * Real.exp ctw := by
    rw [hmass]
    calc ∫ x, χ x * Y x ∂ρ ≤ ∫ _x, (1 + ε₁) * Real.exp ctw ∂ρ :=
          integral_mono hYi (integrable_const _) fun x ↦
            (mul_le_of_le_one_left (hY0 x) (hχ1 x)).trans (hYhi x)
      _ = (1 + ε₁) * Real.exp ctw := by simp
  have hg_lo : (1 - ε₁) * Real.exp (-ctw) * m𝒩 ≤ ν.real 𝔊 := by
    rw [hmass]
    calc (1 - ε₁) * Real.exp (-ctw) * m𝒩 ≤ (1 - ε₁) * Real.exp (-ctw) * ρ.real 𝒩 :=
          mul_le_mul_of_nonneg_left h𝒩m hc₁.le
      _ = ∫ _x in 𝒩, (1 - ε₁) * Real.exp (-ctw) ∂ρ := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in 𝒩, χ x * Y x ∂ρ :=
          setIntegral_mono_on (integrable_const _).integrableOn hYi.integrableOn h𝒩
            fun x hx ↦ by rw [hχ𝒩 x hx, one_mul]; exact hYlo x
      _ ≤ ∫ x, χ x * Y x ∂ρ :=
          setIntegral_le_integral hYi (ae_of_all _ fun x ↦ mul_nonneg (hχ0 x) (hY0 x))
  -- the event: `(1 - ε₁) e^{-c_tw} ∫_𝒩 P ≤ ν̄(G ∩ 𝔊) ≤ ν̄(G)`
  have hP_lo : (1 - ε₁) * Real.exp (-ctw) * ∫ x in 𝒩, P x ∂ρ ≤ ν.real G := by
    refine le_trans ?_ (measureReal_mono (Set.inter_subset_left (t := 𝔊)))
    rw [hident, ← integral_const_mul]
    calc ∫ x in 𝒩, (1 - ε₁) * Real.exp (-ctw) * P x ∂ρ ≤ ∫ x in 𝒩, χ x * Y x * P x ∂ρ :=
          setIntegral_mono_on (Integrable.const_mul hPi _) hYP.integrableOn h𝒩 fun x hx ↦ by
            rw [hχ𝒩 x hx, one_mul]; exact mul_le_mul_of_nonneg_right (hYlo x) (hP0 x)
      _ ≤ ∫ x, χ x * Y x * P x ∂ρ := setIntegral_le_integral hYP (ae_of_all _ fun x ↦
          mul_nonneg (mul_nonneg (hχ0 x) (hY0 x)) (hP0 x))
  have hgpos : 0 < ν.real 𝔊 := (mul_pos hc₁ hm𝒩).trans_le hg_lo
  have htpos : 0 < ν.real Set.univ := hgpos.trans_le (measureReal_mono (Set.subset_univ _))
  have ht : (1 - ε₃) * ν.real Set.univ ≤ (1 + ε₁) * Real.exp ctw := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ε₃)).1 hν
    linarith [hg_hi]
  have hI0 : 0 ≤ ∫ x in 𝒩, P x ∂ρ := setIntegral_nonneg h𝒩 fun x _ ↦ hP0 x
  have hE : Real.exp ctw = Real.exp (2 * ctw) * Real.exp (-ctw) := by
    rw [← Real.exp_add]
    ring_nf
  set K := (1 + ε₁) * Real.exp (2 * ctw) / ((1 - ε₁) * (1 - ε₃)) with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
    (mul_nonneg (by linarith) (by linarith))
  have hμ0 : 0 ≤ K * (ν.real G / ν.real Set.univ) :=
    mul_nonneg hK0 (div_nonneg measureReal_nonneg measureReal_nonneg)
  have hden : 0 < (1 - ε₁) * (1 - ε₃) * ν.real Set.univ :=
    mul_pos (mul_pos (by linarith) (by linarith)) htpos
  have key : ∫ x in 𝒩, P x ∂ρ ≤ K * (ν.real G / ν.real Set.univ) := by
    have h : (∫ x in 𝒩, P x ∂ρ) * ((1 - ε₁) * (1 - ε₃) * ν.real Set.univ) ≤
        (1 + ε₁) * Real.exp (2 * ctw) * ν.real G := by
      calc (∫ x in 𝒩, P x ∂ρ) * ((1 - ε₁) * (1 - ε₃) * ν.real Set.univ)
          = (1 - ε₁) * (∫ x in 𝒩, P x ∂ρ) * ((1 - ε₃) * ν.real Set.univ) := by ring
        _ ≤ (1 - ε₁) * (∫ x in 𝒩, P x ∂ρ) * ((1 + ε₁) * Real.exp ctw) :=
            mul_le_mul_of_nonneg_left ht (mul_nonneg (by linarith) hI0)
        _ = (1 + ε₁) * Real.exp (2 * ctw) *
              ((1 - ε₁) * Real.exp (-ctw) * ∫ x in 𝒩, P x ∂ρ) := by rw [hE]; ring
        _ ≤ (1 + ε₁) * Real.exp (2 * ctw) * ν.real G :=
            mul_le_mul_of_nonneg_left hP_lo (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc ∫ x in 𝒩, P x ∂ρ ≤ (1 + ε₁) * Real.exp (2 * ctw) * ν.real G /
          ((1 - ε₁) * (1 - ε₃) * ν.real Set.univ) := (le_div_iff₀ hden).2 h
      _ = K * (ν.real G / ν.real Set.univ) := by rw [hK, div_mul_div_comm]
  obtain ⟨x, hx, hxle⟩ := exists_le_setAverage hρ𝒩 (measure_ne_top ρ _) hPi
  refine ⟨x, hx, hxle.trans ?_⟩
  rw [setAverage_eq, smul_eq_mul]
  calc (ρ.real 𝒩)⁻¹ * ∫ x in 𝒩, P x ∂ρ ≤ (ρ.real 𝒩)⁻¹ * (K * (ν.real G / ν.real Set.univ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 measureReal_nonneg)
    _ ≤ m𝒩⁻¹ * (K * (ν.real G / ν.real Set.univ)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hm𝒩 h𝒩m) hμ0
    _ = K / m𝒩 * (ν.real G / ν.real Set.univ) := by ring

/-- **The twist corner of `𝖭` has the normalized twist measure `(r_1/(2π))³`**
(QED3_supplement.tex l.5292, `θ ∈ [π - r_1, π]³` under `dθ/(2π)³` on `[-π, π]³`), for
`0 ≤ r_1 ≤ 2π`. -/
theorem measureReal_cond_twistBox_twistCorner {r₁ : ℝ} (hr₀ : 0 ≤ r₁)
    (hr : r₁ ≤ 2 * Real.pi) :
    (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).real
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) =
      (r₁ / (2 * Real.pi)) ^ 3 := by
  have hsub : (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) ⊆
      Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi :=
    Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc (by linarith) le_rfl
  have hT : volume.real (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) =
      r₁ ^ 3 := by
    rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
    simp only [Real.volume_Icc, sub_sub_cancel, ENNReal.toReal_ofReal hr₀, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hS : volume.real (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) =
      (2 * Real.pi) ^ 3 := measureReal_twistBox (n := 2)
  rw [measureReal_def, cond_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    Set.inter_eq_right.2 hsub, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, hS, hT]
  ring

/-- **Step 7 of Proposition 6.2 at the product law of the pairs, with the print's `ϖ`**
(QED3_supplement.tex l.5269–5310): `exists_mem_le_varpi_mul_of_twistAverage` for the law
`dθ/(2π)³ ⊗ 𝗆_*` of the pairs and `𝖭 = [π - r_1, π]³ × S`, `S` the set `|dA|_∞ ≤ r_1` of the
terminal fields, with a lower bound `m_S ≤ 𝗆_*(S)` (the print's `erf(r_1/√2)^{3ℓ_⋆³}` from
(K22), l.5294–5300): some pair `(θ, A) ∈ 𝖭` has
`P(θ, A) ≤ ϖ μ̄(G)`, `ϖ = (1 + ε_1) e^{2 c_tw} / ((1 - ε_1)(1 - ε_3)) · (2π/r_1)³ · m_S⁻¹`. -/
theorem exists_mem_twistCorner_le_varpi_mul {𝒜 Ψ : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace Ψ] (m : Measure 𝒜) [IsProbabilityMeasure m] (ν : Measure Ψ)
    [IsFiniteMeasure ν] (𝔊 G : Set Ψ) {S : Set 𝒜} (hS : MeasurableSet S)
    (χ Y P Rtw vrem : (Fin 3 → ℝ) × 𝒜 → ℝ) {ε₁ ε₃ ctw r₁ mS : ℝ}
    (hr₀ : 0 < r₁) (hr : r₁ ≤ 2 * Real.pi) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχ𝒩 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) ×ˢ S, χ x = 1)
    (hP0 : ∀ x, 0 ≤ P x) (hY : ∀ x, Y x = Rtw x * (1 + vrem x))
    (hvrem : ∀ x, |vrem x| ≤ ε₁) (hR0 : ∀ x, 0 < Rtw x) (hR : ∀ x, |Real.log (Rtw x)| ≤ ctw)
    (hε₁ : ε₁ < 1) (hε₃ : ε₃ < 1)
    (hYP : Integrable (fun x ↦ χ x * Y x * P x)
      ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod m))
    (hYi : Integrable (fun x ↦ χ x * Y x)
      ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod m))
    (hPi : IntegrableOn P ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) ×ˢ S)
      ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod m))
    (hident : ν.real (G ∩ 𝔊) = ∫ x, χ x * Y x * P x
      ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod m))
    (hmass : ν.real 𝔊 = ∫ x, χ x * Y x
      ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod m))
    (hν : ν.real Set.univ ≤ ν.real 𝔊 / (1 - ε₃)) (hmS : 0 < mS) (hSm : mS ≤ m.real S) :
    ∃ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) ×ˢ S,
      P x ≤ (1 + ε₁) * Real.exp (2 * ctw) / ((1 - ε₁) * (1 - ε₃)) *
        (2 * Real.pi / r₁) ^ 3 * mS⁻¹ * (ν.real G / ν.real Set.univ) := by
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcorner := measureReal_cond_twistBox_twistCorner hr₀.le hr
  have h𝒩 : ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod m).real
      ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) ×ˢ S) =
      (r₁ / (2 * Real.pi)) ^ 3 * m.real S := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hcorner]
  have hm𝒩 : 0 < (r₁ / (2 * Real.pi)) ^ 3 * mS := by positivity
  obtain ⟨x, hx, hle⟩ := exists_mem_le_varpi_mul_of_twistAverage _ ν 𝔊 G
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod hS) χ Y P Rtw vrem hχ0 hχ1 hχ𝒩
    hP0 hY hvrem hR0 hR hε₁ hε₃ hYP hYi hPi hident hmass hν hm𝒩
    (by rw [h𝒩]; exact mul_le_mul_of_nonneg_left hSm (by positivity))
  refine ⟨x, hx, hle.trans_eq ?_⟩
  rw [show (2 * Real.pi / r₁) ^ 3 = ((r₁ / (2 * Real.pi)) ^ 3)⁻¹ by rw [← inv_pow, inv_div]]
  ring

/-- **The identity of Step 7 of Proposition 6.2 at one twist** (QED3_supplement.tex l.5270–5272:
"Apply Lemma qcm:terminal-coordinate-observable with `Φ(A, ζ) = 1_𝓑(ζ)`"): for a Borel set `𝓑`
of the basis coordinates of the fluctuations,
`ν^θ({ζ ∈ 𝓑} ∩ 𝔊) = ∫_{χ_* = 1} ∫_{∏ Box_j} 1_𝓑(ζ) w_N(A_0^↓(A + c_θ, ζ) + a) dμ_I(ζ) dm_*(A)`,
on the native objects: the standard Gaussian `γ_N` of the exact curvatures, the transverse
potential, the fine weight `w_N`, the tower field and the terminal law `𝗆_*`. -/
theorem setIntegral_towerGood_indicator_mul_fineWeight_eq (hL : Odd L) (k N : ℕ) [NeZero N]
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ : ℝ) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) (t : ℝ) {𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ)}
    (h𝓑 : MeasurableSet 𝓑) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) (θ : Fin 3 → ℝ) :
    ∫ F in towerGood (Fin 3) L b k N qb t,
        ((𝓑.indicator (fun _ ↦ (1 : ℝ)) (towerBasisCoord (Fin 3) L b k N
            fun x ↦ towerCoordOf (Fin 3) L k N F (.inr x)) : ℝ) : ℂ) *
          fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              ((L : ℝ) ^ k)⁻¹ * θ l.dir : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ A in terminalSmall (Fin 3) N t,
        ∫ z in towerBox (Fin 3) L k N qb,
          ((𝓑.indicator (fun _ ↦ (1 : ℝ)) z : ℝ) : ℂ) *
            fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
              ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (A + fun l ↦ θ l.dir) z l : ℂ)) + a)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
        ∂(towerTerminalLaw (Fin 3) L k N) :=
  setIntegral_towerGood_fineWeight_eq γ w ρ b hL k N qb t
    (fun _ z ↦ ((𝓑.indicator (fun _ ↦ (1 : ℝ)) z : ℝ) : ℂ))
    ((Complex.measurable_ofReal.comp (measurable_const.indicator h𝓑)).comp measurable_snd)
    (CΦ := 1) (fun _ z ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hz : z ∈ 𝓑 <;> simp [hz]) εv q M m a θ

/-- **The identity of Step 7 of Proposition 6.2, averaged over the twist** (QED3_supplement.tex
l.5270–5276): `ν̄({ζ ∈ 𝓑} ∩ 𝔊) = ∫ dθ/(2π)³ ∫ d𝗆_*(A) χ_*(A) Y(A + c_θ) 𝖯^{0,A+c_θ}(𝓑)` on the
native objects, with `Y = towerFineDensity` the integral of `w_N` against the fluctuation boxes
and `𝖯^{0,A+c_θ}(𝓑) = Y(A + c_θ)⁻¹ ∫_{∏ Box_j} 1_𝓑 w_N`. The premise `Y(A + c_θ) ≠ 0` on the
small-field set is the print's "dividing by this positive number" (l.5273, `Y_* > 0` by
[QEDConstruction, Proposition 10.4, Theorem 22.2 and Proposition 22.6], quoted at l.5287). -/
theorem twistAverage_setIntegral_towerGood_indicator_mul_fineWeight_eq (hL : Odd L)
    (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (t : ℝ)
    {𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ)} (h𝓑 : MeasurableSet 𝓑) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ)
    (hY : ∀ θ ∈ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
      ∀ A ∈ terminalSmall (Fin 3) N t,
        towerFineDensity L γ w ρ b k N qb εv q M m a (A + fun l ↦ θ l.dir) ≠ 0) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
      ∫ F in towerGood (Fin 3) L b k N qb t,
        ((𝓑.indicator (fun _ ↦ (1 : ℝ)) (towerBasisCoord (Fin 3) L b k N
            fun x ↦ towerCoordOf (Fin 3) L k N F (.inr x)) : ℝ) : ℂ) *
          fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              ((L : ℝ) ^ k)⁻¹ * θ l.dir : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
      ∫ A in terminalSmall (Fin 3) N t,
        towerFineDensity L γ w ρ b k N qb εv q M m a (A + fun l ↦ θ l.dir) *
          ((∫ z in towerBox (Fin 3) L k N qb,
            ((𝓑.indicator (fun _ ↦ (1 : ℝ)) z : ℝ) : ℂ) *
              fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
                ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (A + fun l ↦ θ l.dir) z l : ℂ)) +
                  a)
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
            towerFineDensity L γ w ρ b k N qb εv q M m a (A + fun l ↦ θ l.dir))
        ∂(towerTerminalLaw (Fin 3) L k N) := by
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun θ hθ ↦ ?_
  dsimp only
  rw [setIntegral_towerGood_indicator_mul_fineWeight_eq hL k N γ w ρ b qb t h𝓑 εv q M m a θ]
  congr 1
  refine setIntegral_congr_fun (isClosed_terminalSmall (ι := Fin 3) N t).measurableSet
    fun A hA ↦ ?_
  have h := hY θ hθ A hA
  field_simp

/-- **A positive integrand on a set of positive measure has a positive integral** (in the order
of `ℂ`); `setIntegral_ne_zero_of_pos` is its corollary. -/
theorem setIntegral_pos_of_pos {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X}
    {d : X → ℂ} (hd : IntegrableOn d S ν) (hpos : ∀ z, 0 < d z) (hS : ν S ≠ 0) :
    0 < ∫ z in S, d z ∂ν := by
  have hrepos : ∀ z, 0 < (d z).re := fun z ↦ (Complex.pos_iff.1 (hpos z)).1
  have hre : d = fun z ↦ (((d z).re : ℝ) : ℂ) := funext fun z ↦
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.pos_iff.1 (hpos z)).2.symm.trans (Complex.ofReal_im _).symm)
  have hsupp : Function.support (fun z ↦ (d z).re) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (hrepos z).ne'
  have hI : 0 < ∫ z in S, (d z).re ∂ν :=
    (integral_pos_iff_support_of_nonneg (fun z ↦ (hrepos z).le) (Integrable.re hd)).2 (by
      rw [hsupp, Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.2 hS)
  rw [hre, integral_complex_ofReal]
  exact Complex.zero_lt_real.2 hI

/-- **`Y > 0` at real fields** (QED3_supplement.tex l.5273, "dividing by this positive number"):
for the doubled spins `diag(σ_μ, -σ_μ)` of Hermitian `σ`, nonnegative weights, `ρ ≥ 0`,
`M - ρ/2 Σw > 0`, a mass `m` of either sign with `M + m - ρ/2 Σw > 0` (the tuned mass has a
bound and no sign, QED3.tex 31a47c5 l.13765–13768), positive radii and a real fine external
field `r`, the iterated box
density `Y(A) = ∫_{∏ Box_j} w_N(A_0^↓(A, ζ) + r) dμ_I(ζ)` is a positive real at every terminal
field `A` (`fineWeight_ofReal_pos`, `measure_towerBox_ne_zero`). This discharges the premise
`Y(A + c_θ) ≠ 0` of `twistAverage_setIntegral_towerGood_indicator_mul_fineWeight_eq` at these
data. -/
theorem towerFineDensity_pos_of_real (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s]
    [Fintype s] {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M m : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    (hm : 0 < M + m - ρ / 2 * ∑ i, w i) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {qb : Fin k → ℝ} (hqb : ∀ i, 0 < qb i) (εv q : ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    0 < towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
      (fun l ↦ (r l : ℂ)) A := by
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k))
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m (fun l ↦ (r l : ℂ))
  have hcont : Continuous fun z ↦ fineWeight (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) + fun l ↦ (r l : ℂ)) :=
    (continuous_fineWeight _ _ _ _ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        (continuous_towerFieldOfBasis b k N A))).add continuous_const)
  refine setIntegral_pos_of_pos
    (Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun z ↦ hC _)).integrableOn
    (fun z ↦ ?_) (measure_towerBox_ne_zero (ι := Fin 3) (L := L) (κ := κ) k N hqb)
  have h := fineWeight_ofReal_pos (towerSize L N k) hσ hw hρ hM hm εv q
    (fun l ↦ towerFieldOfBasis (Fin 3) L b k N A z l + r l)
  convert h using 2
  funext l
  simp only [Pi.add_apply, Complex.ofReal_add]

end TwistTransfer

/-! ### Step 2: the complement of an event costs at most `1/4` -/

section StepTwo

open MeasureTheory ProbabilityTheory

/-- **Step 2 of Proposition 6.2 on the native objects** (QED3_supplement.tex l.5186–5194: "As
`Re z ≤ ‖Φ‖` and `x - x²/b_⋆ ≤ b_⋆/4 ≤ 1/4` for real `x`, the identity (SR) gives, for every Borel
set `𝓑`, `c(A') ≤ L^{k_⋆} 𝖤^{A'}[μ ‖ψ‖² + W; 𝓑] + ¼ 𝖯^{A'}(𝓑ᶜ)`"), in the unnormalised form:
the measure `𝖯^{A'}` is proportional to `det B mup` on the box (l.5144), so that with
`Z = ∫_box det B`, `Z c(A') = ∫_box det B (Re z - b⁻¹ ‖Φ‖²)`. For a Hermitian family `σ`,
balanced nonnegative weights, `ρ ≥ 0`, `L > 1`, depth `k ≥ 1`, every real mass `m`, terminal
field `A` and radii at which `det B` is a unit almost everywhere on the box (Step 1 (i), the
relations "off the null set `{det B = 0}`"), the `U(1)` fields `u z` of the fine link field, a
unit coarse vector `v` (`Ψ_u`, `‖Ψ_u‖ = 1`), `z = (v, 𝒟 v)`, `Φ = 𝒟 v`, the fields `ψ` and
`W = (ρ/2)(ψ, ∇^*∇ψ)` of the pointwise sum rule (`towerCoarseOperator_sumRule_of_circle`), and
every Borel set `𝓑` of the basis coordinates:
`∫_box |det B| (Re z - b_k⁻¹ ‖Φ‖²) ≤ L^k ∫_{box ∩ 𝓑} |det B| (m ‖ψ‖² + W) + ¼ ∫_{box \ 𝓑} |det B|`.
Here `|det B| = det B` (`det_towerBlockedOperator_nonneg`). -/
theorem setIntegral_norm_det_mul_re_sub_le_of_sumRule {s : Type*} [DecidableEq s] [Fintype s]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : 1 < L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (qb : Fin k → ℝ)
    (hae : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)),
      IsUnit (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det)
    (u : (TowerBasisIndex (Fin 3) L κb N k → ℝ) →
      CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : ∀ z, towerSeamLinkField L k N q αχ A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) = fun c ↦ (u z c : ℂ))
    (v : (Fin 3 → ZMod N) × (s ⊕ s) → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    {𝓑 : Set (TowerBasisIndex (Fin 3) L κb N k → ℝ)} (h𝓑 : MeasurableSet 𝓑) :
    let γ : Fin 3 → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)
    let ζ : (TowerBasisIndex (Fin 3) L κb N k → ℝ) → TowerFluct (Fin 3) L N k :=
      fun z i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
    let B := fun z ↦ towerBlockedOperator L γ w ρ k N q αχ m A (ζ z)
    let 𝒟 := fun z ↦ towerCoarseOperator L γ w ρ k N q αχ m A (ζ z)
    let ψ := fun z ↦ ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (towerSeamLinkField L k N q αχ A (ζ z)) (towerSitePhase L k N q αχ A (ζ z)) *ᵥ v)
    ∫ z in towerBox (Fin 3) L (κ := κb) k N qb, ‖(B z).det‖ *
        ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re -
          (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      (L : ℝ) ^ k * ∫ z in towerBox (Fin 3) L (κ := κb) k N qb ∩ 𝓑, ‖(B z).det‖ *
          (m * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) +
            ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) +
        1 / 4 * ∫ z in towerBox (Fin 3) L (κ := κb) k N qb \ 𝓑, ‖(B z).det‖
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  intro γ ζ B 𝒟 ψ
  have hγ : ∀ ν, (γ ν).IsHermitian := fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hL)))
      (sub_le_blockPenaltyCoeff (by exact_mod_cast hL) hk)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one (by exact_mod_cast hL) hk
  obtain ⟨h1, -, h3⟩ :=
    integrableOn_norm_det_mul_towerSumRule_terms L hσ w hw hwb hρ hL bE hk N q αχ m A qb hae u hu v
  have hbox : MeasurableSet (towerBox (Fin 3) L (κ := κb) k N qb) :=
    (isClosed_towerBox (ι := Fin 3) (L := L) (κ := κb) k N qb).measurableSet
  have hT : IntegrableOn (fun z ↦ ‖(B z).det‖ * (m * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) +
      ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z))))
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ((h1.const_mul m).add h3).congr (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring)
  have hD : IntegrableOn (fun z ↦ ‖(B z).det‖) (towerBox (Fin 3) L (κ := κb) k N qb)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (continuous_det_towerBlockedOperator_towerFluctOfBasis L γ w ρ bE q αχ m k N A).norm
      |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  -- the pointwise identity (SR) and the bound off the event
  have hpt : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
      (towerBox (Fin 3) L (κ := κb) k N qb)),
      ‖(B z).det‖ * ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re -
          (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2) =
        (L : ℝ) ^ k * (‖(B z).det‖ * (m * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) +
          ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z)))) ∧
      ‖(B z).det‖ * ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re -
          (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2) ≤
        ‖(B z).det‖ * (1 / 4) := by
    filter_upwards [hae] with z hz
    have SR := towerCoarseOperator_sumRule_of_circle L γ hγ w hwb ρ k N q αχ m A (ζ z) hz (u z)
      (hu z) v
    dsimp only at SR
    set x := (star v ⬝ᵥ (𝒟 z *ᵥ v)).re with hx
    set X := ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2 with hX
    -- `Re z ≤ ‖Φ‖`: the Schwarz inequality with `‖v‖ = 1`
    have hcs : x ^ 2 ≤ X := by
      have hn : ‖star v ⬝ᵥ (𝒟 z *ᵥ v)‖ ≤ ∑ i, ‖v i‖ * ‖(𝒟 z *ᵥ v) i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
        rw [Pi.star_apply, norm_mul, norm_star]
      have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖v i‖)
        fun i ↦ ‖(𝒟 z *ᵥ v) i‖
      rw [hv, one_mul] at hs
      have hx1 : |x| ≤ ∑ i, ‖v i‖ * ‖(𝒟 z *ᵥ v) i‖ := (Complex.abs_re_le_norm _).trans hn
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (∑ i, ‖v i‖ * ‖(𝒟 z *ᵥ v) i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx1 2
        _ ≤ X := hs
    refine ⟨?_, ?_⟩
    · rw [SR]
      ring
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      change x - (blockPenaltyCoeff (L : ℝ) k)⁻¹ * X ≤ 1 / 4
      have hbi : 0 ≤ (blockPenaltyCoeff (L : ℝ) k)⁻¹ := inv_nonneg.2 hb.le
      have e1 : (blockPenaltyCoeff (L : ℝ) k)⁻¹ * x ^ 2 ≤ (blockPenaltyCoeff (L : ℝ) k)⁻¹ * X :=
        mul_le_mul_of_nonneg_left hcs hbi
      have e2 : x - (blockPenaltyCoeff (L : ℝ) k)⁻¹ * x ^ 2 =
          blockPenaltyCoeff (L : ℝ) k / 4 -
            (blockPenaltyCoeff (L : ℝ) k)⁻¹ * (x - blockPenaltyCoeff (L : ℝ) k / 2) ^ 2 := by
        field_simp
        ring
      have e3 := mul_nonneg hbi (sq_nonneg (x - blockPenaltyCoeff (L : ℝ) k / 2))
      linarith
  have hpt' := (ae_restrict_iff' hbox).1 hpt
  have hf : IntegrableOn (fun z ↦ ‖(B z).det‖ * ((star v ⬝ᵥ (𝒟 z *ᵥ v)).re -
      (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2))
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (hT.const_mul ((L : ℝ) ^ k)).congr (by filter_upwards [hpt] with z hz using hz.1.symm)
  rw [← integral_inter_add_sdiff h𝓑 hf]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← integral_const_mul]
    refine setIntegral_congr_ae (hbox.inter h𝓑) ?_
    filter_upwards [hpt'] with z hz hzs
    exact (hz hzs.1).1
  · rw [← integral_const_mul]
    refine integral_mono_ae (hf.mono_set Set.sdiff_subset)
      ((hD.mono_set Set.sdiff_subset).const_mul _) ?_
    refine (ae_restrict_iff' (hbox.diff h𝓑)).2 ?_
    filter_upwards [hpt'] with z hz hzs
    exact (hz hzs.1).2.trans_eq (mul_comm _ _)

end StepTwo

/-! ### Step 9: from `𝖯^{0,A'}` to `𝖯^{A'}` -/

section StepNine

open MeasureTheory ProbabilityTheory

/-- **Step 9 of Proposition 6.2: `𝖯^{A'}(𝓑) ≤ e + 3 𝖯^{0,A'}(𝓑)`** (QED3_supplement.tex
l.5343–5358), a reduction to the inputs the print quotes in that step. `P = 𝖯^{A'}`, `f = det 𝒟`,
so that `𝖯^{0,A'}(𝓑) = 𝖤[f; 𝓑] / 𝖤 f` (Step 1 (i), l.5344); `δ = ‖δ𝒟‖_HS`, `G` the event
`‖𝒟 - D_{k_⋆}(𝒜')‖ ≤ ϰ_D`, `d₀ = det D_{k_⋆}(c_θ)`. The premises: `δ ≤ ϰ_D/2` implies `G`
(from `𝖤 𝒟 = D_{k_⋆}(𝒜') - K_E` and `‖K_E‖ ≤ ϰ_D/2`, l.5353); `f ≥ (9/16) d₀` on `G` ((K23)
twice with `g_⋆ ϰ_D ≤ (16 ℓ_⋆³)⁻¹`, l.5352); `𝖤 f ≤ 1.21 d₀` (l.5347–5350, [QEDConstruction,
Proposition 22.5]); `4 ϰ_D⁻² 𝖤 δ² ≤ e` (`𝖤 ‖δ𝒟‖²_HS ≤ 2 ℓ_⋆³ δ_2`, Step 1 (ii), and
`8 ϰ_D⁻² ℓ_⋆³ δ_2 ≤ e_⋆^{5/4-12ε}`, l.5354–5355). Chebyshev's inequality and
`(16/9) · 1.21 ≤ 3` give the conclusion. -/
theorem measureReal_le_add_three_mul_setIntegral_div_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f δ : Ω → ℝ) {G 𝓑 : Set Ω}
    (hGm : MeasurableSet G) (h𝓑 : MeasurableSet 𝓑) {d₀ κ e : ℝ} (hd₀ : 0 < d₀) (hκ : 0 < κ)
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f P) (hδi : Integrable (fun x ↦ δ x ^ 2) P)
    (hG : ∀ x, δ x ≤ κ / 2 → x ∈ G) (hdet : ∀ x ∈ G, 9 / 16 * d₀ ≤ f x)
    (hmean : ∫ x, f x ∂P ≤ 1.21 * d₀) (hcheb : 4 / κ ^ 2 * ∫ x, δ x ^ 2 ∂P ≤ e) :
    P.real 𝓑 ≤ e + 3 * ((∫ x in 𝓑, f x ∂P) / ∫ x, f x ∂P) := by
  -- Chebyshev: `𝖯(Gᶜ) ≤ 4 ϰ⁻² 𝖤 δ² ≤ e`
  have hκ2 : 0 < κ ^ 2 / 4 := by positivity
  have hGc : P.real Gᶜ ≤ e := by
    have hsub : Gᶜ ⊆ {x | κ ^ 2 / 4 ≤ δ x ^ 2} := fun x hx ↦ by
      have h : κ / 2 < δ x := lt_of_not_ge fun h ↦ hx (hG x h)
      have h0 : 0 ≤ κ / 2 := by positivity
      change κ ^ 2 / 4 ≤ δ x ^ 2
      nlinarith
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (δ x)) hδi
      (κ ^ 2 / 4)
    calc P.real Gᶜ ≤ P.real {x | κ ^ 2 / 4 ≤ δ x ^ 2} := measureReal_mono hsub
      _ ≤ 4 / κ ^ 2 * ∫ x, δ x ^ 2 ∂P := by
          calc P.real {x | κ ^ 2 / 4 ≤ δ x ^ 2}
              = 4 / κ ^ 2 * (κ ^ 2 / 4 * P.real {x | κ ^ 2 / 4 ≤ δ x ^ 2}) := by
                field_simp
            _ ≤ 4 / κ ^ 2 * ∫ x, δ x ^ 2 ∂P :=
                mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ e := hcheb
  -- the event `𝓑 ∩ G`: `(9/16) d₀ 𝖯(𝓑 ∩ G) ≤ 𝖤[f; 𝓑]`
  have hBG : 9 / 16 * d₀ * P.real (𝓑 ∩ G) ≤ ∫ x in 𝓑, f x ∂P := by
    calc 9 / 16 * d₀ * P.real (𝓑 ∩ G) = ∫ _x in 𝓑 ∩ G, 9 / 16 * d₀ ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in 𝓑 ∩ G, f x ∂P :=
          setIntegral_mono_on (integrable_const _).integrableOn hfi.integrableOn
            (h𝓑.inter hGm) fun x hx ↦ hdet x hx.2
      _ ≤ ∫ x in 𝓑, f x ∂P :=
          setIntegral_mono_set hfi.integrableOn (ae_of_all _ fun x ↦ hf0 x)
            (Filter.Eventually.of_forall Set.inter_subset_left)
  have hI0 : 0 ≤ ∫ x in 𝓑, f x ∂P := setIntegral_nonneg h𝓑 fun x _ ↦ hf0 x
  have hIB : ∫ x in 𝓑, f x ∂P ≤ ∫ x, f x ∂P :=
    setIntegral_le_integral hfi (ae_of_all _ fun x ↦ hf0 x)
  have hsplit : P.real 𝓑 ≤ P.real (𝓑 ∩ G) + P.real Gᶜ := by
    refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_union_le _ _)
    by_cases h : x ∈ G
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hc : 0 < 9 / 16 * d₀ := by positivity
  have hBGle : P.real (𝓑 ∩ G) ≤ 3 * ((∫ x in 𝓑, f x ∂P) / ∫ x, f x ∂P) := by
    rcases (integral_nonneg (f := f) fun x ↦ hf0 x).eq_or_lt with h0 | hpos
    · have hz : ∫ x in 𝓑, f x ∂P = 0 := le_antisymm (hIB.trans h0.symm.le) hI0
      rw [hz] at hBG
      have : P.real (𝓑 ∩ G) ≤ 0 := by nlinarith
      rw [hz, zero_div, mul_zero]
      exact this
    · rw [mul_div_assoc', le_div_iff₀ hpos]
      have hr : P.real (𝓑 ∩ G) * ∫ x, f x ∂P ≤ P.real (𝓑 ∩ G) * (1.21 * d₀) :=
        mul_le_mul_of_nonneg_left hmean measureReal_nonneg
      nlinarith
  linarith

end StepNine

end AbelianGauge

/-! ### Witnesses -/

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell Extraction

/-- The gauge form of the native link field at `L = 3`, one step above `(ℤ/1)³`, a
non-constant terminal field, a nonzero twist and character, charge `2` and arbitrary
fluctuations; the oddness premise is discharged. -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3))
    (ζ : TowerFluct (Fin 3) 3 1 1) :
    ∃ g : (Fin 3 → ZMod (towerSize 3 1 1)) → Circle, ∀ e,
      towerSeamLinkField 3 1 1 2 (fun _ ↦ 1)
          ((fun l : LatticeLink (Fin 3 → ZMod 1) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) +
            fun l ↦ (![1, 0, 0] : Fin 3 → ℝ) l.dir) ζ e =
        ((constantLink (fun ν ↦ 2 * (((3 : ℝ) ^ 1)⁻¹ * (![1, 0, 0] : Fin 3 → ℝ) ν +
            (fun _ ↦ (1 : ℝ)) (Set.powersetCard.ofCard (Finset.card_singleton ν)) /
              towerSize 3 1 1)) e *
          Circle.exp (2 * (∑ j, towerLandauLayer 3 b 1 1 j
              (towerBasisCoord (Fin 3) 3 b 1 1 fun x ↦ ζ x.1 x.2) (linkEquiv.symm e) +
            lineLandauMinimizer 3 1 1
              (fun l : LatticeLink (Fin 3 → ZMod 1) (Fin 3) ↦ ((l.dir : ℕ) : ℝ))
              ⟨(linkEquiv.symm e).1, (linkEquiv.symm e).2⟩)) *
          gaugeLinkField (ZMod.torusCast (towerSize 3 1 1)) g e : Circle) : ℂ) :=
  exists_towerSeamLinkField_eq_mul_gaugeLinkField ⟨1, rfl⟩ b 1 1 2 (fun _ ↦ 1)
    (fun l : LatticeLink (Fin 3 → ZMod 1) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) ![1, 0, 0] ζ

/-- **A witness of the Step 5 Wilson bound under the printed smallness**
(`mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness`) at its own data: `L = 5`, one step
above `(ℤ/13)³`, `ρ = 1/2`, a negative mass, the nonzero charge `q = (1 + X)^{-1/2}` with
`X = 64 C₅ C R² L⁴`, non-constant fluctuation coordinates, direction field, perturbation and
spinor; every premise, including the good event and the smallness clause, is discharged. -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 5))
    (f : ((Fin 3 → ZMod (towerSize 5 13 1)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) → ℂ) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w (1 / 2)
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) 5 1 b).toReal
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let q := (√(1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4))⁻¹
    let z : TowerBasisIndex (Fin 3) 5 κ 13 1 → ℝ := fun x ↦
      Real.sin (Sum.elim (fun y ↦ ((y.1 0).val : ℝ)) (fun _ ↦ 0) x.2)
    let a : (Fin 3 → ZMod (towerSize 5 13 1)) × Fin 3 → ℝ :=
      fun l ↦ (((5 : ℕ) : ℝ) ^ 1)⁻¹ * Real.cos ((l.2 : ℕ) : ℝ)
    let proj := ZMod.torusCast (towerSize 5 13 1) (ι := Fin 3)
    let A := fun l ↦ ∑ j, towerLandauLayer 5 b 1 13 j z l
    let u : CubicalCell (Fin 3 → ZMod (towerSize 5 13 1)) (Fin 3) 1 → Circle := fun e ↦
      constantLink ![1, 2, 3] e * Circle.exp (q * (A (linkEquiv.symm e) + a (linkEquiv.symm e)))
    let μ : ℝ := -1
    let D := chamberDirac proj chamberGamma w (1 / 2) (1 / 2 / 2 * ∑ i, w i + μ) u
    let β := μ + 6 * (1 / 2) / cb * (-1) ^ 2 + 4 * (1 / 2) * C₅ * (((5 : ℕ) : ℝ) ^ 1)⁻¹ ^ 2 +
      540 * (1 / 2) * C₅ * R ^ 2 * q ^ 2
    μ * (∑ y, ‖f y‖ ^ 2) + 1 / 2 / 2 * chamberEnergy proj u w f ≤
      6 * (1 / 2) / cb * (∑ y, ‖(D *ᵥ f) y‖ ^ 2) + β * ∑ y, ‖f y‖ ^ 2 := by
  intro w cb C₅ R C q z a proj A u μ D β
  have hc : 0 < cb := freeCoercivityConst_pos (by norm_num) standardWeights_pos
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have hgap : 0 ≤ internalGap w := internalGap_nonneg fun i ↦ (standardWeights_pos _).le
  have hmin : 0 ≤ min (w (Fin.last 3)) (internalGap w) :=
    le_min (standardWeights_pos _).le hgap
  have hC : 0 ≤ C := add_nonneg (one_div_nonneg.2 (mul_nonneg (by norm_num)
    (div_nonneg hmin (by norm_num)))) (inv_nonneg.2 hgap)
  have hX : 0 ≤ 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 := by positivity
  have hq2 : q ^ 2 = (1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4)⁻¹ := by
    simp only [q]
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hq0 : 0 ≤ q := by positivity
  have hq1 : |q| ≤ 1 := by
    rw [abs_of_nonneg hq0]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have hz : z ∈ towerBox (Fin 3) 5 1 13 (fun _ ↦ 1) :=
    Set.mem_univ_pi.2 fun x ↦ Set.mem_Icc.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have ha : ∀ l, |q * a l| ≤ (((5 : ℕ) : ℝ) ^ 1)⁻¹ := fun l ↦ by
    simp only [a]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((5 : ℕ) : ℝ) ^ 1)⁻¹)]
    calc |q| * ((((5 : ℕ) : ℝ) ^ 1)⁻¹ * |Real.cos ((l.2 : ℕ) : ℝ)|)
        ≤ 1 * ((((5 : ℕ) : ℝ) ^ 1)⁻¹ * 1) :=
          mul_le_mul hq1 (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (by positivity) zero_le_one
      _ = (((5 : ℕ) : ℝ) ^ 1)⁻¹ := by ring
  have hgood : z ∈ towerLandauGood 5 b 1 13 ⌈2 * (0 : ℝ) * Real.logb ((5 : ℕ) : ℝ) 1⌉₊
      (5 ^ (2 * ⌈2 * (0 : ℝ) * Real.logb ((5 : ℕ) : ℝ) 1⌉₊)) (by simp) R := by
    intro j
    exact absurd j.2 (by simp)
  have hsm : 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 * q ^ 2 * (1 : ℝ) ^ (10 * (0 : ℝ)) ≤ 1 := by
    rw [Real.one_rpow, mul_one, hq2, ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  exact mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness 5 1 ⟨2, by norm_num⟩
    (by norm_num) b 1 13 ⟨13, ⟨6, by norm_num⟩, le_rfl, by norm_num⟩ (fun _ ↦ 1) hz le_rfl
    le_rfl (fun _ ↦ by simp) (by simp) q ![1, 2, 3] a ha isHermitian_chamberGamma
    chamberGamma_mul_add_chamberGamma_mul (by norm_num) (by norm_num) μ f hgood hsm

/-- **A witness of Step 5 on the native fine field**
(`mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood`): `L = 5`, one step above
`(ℤ/13)³`, `ρ = 1/2`, mass `1`, the nonzero charge `q = (1 + X)^{-1/2}`, the twist `(1, 2, 3)`,
the character `1`, the zero fluctuation and an arbitrary coarse vector; the invertibility of
`B`, the box, the bound on `q H_k A`, the good event and the smallness clause are discharged,
and the native link field is the circle-valued one of `exists_circle_towerSeamLinkField`. -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 5))
    (vc : (Fin 3 → ZMod 13) × (Fin 2 ⊕ Fin 2) → ℂ) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w (1 / 2)
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) 5 1 b).toReal
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let q := (√(1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4))⁻¹
    let A' : LatticeLink (Fin 3 → ZMod 13) (Fin 3) → ℝ :=
      0 + fun l ↦ (![1, 2, 3] : Fin 3 → ℝ) l.dir
    let ζ : TowerFluct (Fin 3) 5 13 1 := 0
    let proj := ZMod.torusCast (towerSize 5 13 1) (ι := Fin 3)
    let ψ := (((((5 : ℕ) : ℝ) ^ 1) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC proj chamberGamma w (1 / 2) (towerBlockMap 5 1 13) ((5 ^ 1 : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff 5 1) (((5 : ℕ) : ℝ) ^ 1 * 1)
        (towerSeamLinkField 5 1 13 q (fun _ ↦ 1) A' ζ)
        (towerSitePhase 5 1 13 q (fun _ ↦ 1) A' ζ) *ᵥ vc)
    let Φ := towerCoarseOperator 5 chamberGamma w (1 / 2) 1 13 q (fun _ ↦ 1) 1 A' ζ *ᵥ vc
    let β := 1 + 6 * (1 / 2) / cb * 1 ^ 2 + 4 * (1 / 2) * C₅ * (((5 : ℕ) : ℝ) ^ 1)⁻¹ ^ 2 +
      540 * (1 / 2) * C₅ * R ^ 2 * q ^ 2
    ∃ u : CubicalCell (Fin 3 → ZMod (towerSize 5 13 1)) (Fin 3) 1 → Circle,
      towerSeamLinkField 5 1 13 q (fun _ ↦ 1) A' ζ = (fun e ↦ (u e : ℂ)) ∧
      1 * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) + 1 / 2 / 2 * (1 / 48 * chamberEnergy proj u w ψ) ≤
        6 * (1 / 2) / cb * ((((5 : ℕ) : ℝ) ^ 1)⁻¹ ^ 2 * ∑ i, ‖Φ i‖ ^ 2) +
          β * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) := by
  intro w cb C₅ R C q A' ζ proj ψ Φ β
  have hc : 0 < cb := freeCoercivityConst_pos (by norm_num) standardWeights_pos
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have hgap : 0 ≤ internalGap w := internalGap_nonneg fun i ↦ (standardWeights_pos _).le
  have hmin : 0 ≤ min (w (Fin.last 3)) (internalGap w) :=
    le_min (standardWeights_pos _).le hgap
  have hC : 0 ≤ C := add_nonneg (one_div_nonneg.2 (mul_nonneg (by norm_num)
    (div_nonneg hmin (by norm_num)))) (inv_nonneg.2 hgap)
  have hX : 0 ≤ 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 := by positivity
  have hq2 : q ^ 2 = (1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4)⁻¹ := by
    simp only [q]
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hsm : 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 * q ^ 2 * (1 : ℝ) ^ (10 * (0 : ℝ)) ≤ 1 := by
    rw [Real.one_rpow, mul_one, hq2, ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have hz : towerBasisCoord (Fin 3) 5 b 1 13 (fun x ↦ ζ x.1 x.2) ∈
      towerBox (Fin 3) 5 1 13 (fun _ ↦ 1) := by
    have h0 : towerBasisCoord (Fin 3) 5 b 1 13 (fun x ↦ ζ x.1 x.2) = 0 :=
      map_zero (towerBasisCoordₗ (Fin 3) 5 b 1 13)
    rw [h0]
    exact Set.mem_univ_pi.2 fun x ↦ Set.mem_Icc.2 ⟨by simp, by simp⟩
  have hgood : towerBasisCoord (Fin 3) 5 b 1 13 (fun x ↦ ζ x.1 x.2) ∈
      towerLandauGood 5 b 1 13 ⌈2 * (0 : ℝ) * Real.logb ((5 : ℕ) : ℝ) 1⌉₊
        (5 ^ (2 * ⌈2 * (0 : ℝ) * Real.logb ((5 : ℕ) : ℝ) 1⌉₊)) (by simp) R := by
    intro j
    exact absurd j.2 (by simp)
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField 5 1 13 q (fun _ ↦ 1) A' ζ
  refine ⟨u, hu, ?_⟩
  exact mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood 5 1 ⟨2, by norm_num⟩
    (by norm_num) b 1 13 ⟨13, ⟨6, by norm_num⟩, le_rfl, by norm_num⟩ (fun _ ↦ 1) le_rfl le_rfl
    (fun _ ↦ by simp) (by simp) q (fun _ ↦ 1) 0 ![1, 2, 3] ζ hz (fun l ↦ by simp)
    isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul (by norm_num) (by norm_num) 1
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard 5
      (by norm_num) (by norm_num) le_rfl 13 q (fun _ ↦ 1) one_pos _ ζ).1 vc u hu hgood hsm

/-- **(K24) at a non-constant field** (`abs_le_rpow_mul_of_divergence_eq_zero`): on `(ℤ/13)³` the
field `A(x, 0) = (x₁/13 - (x₁ + 1)/13)/8` (`x₁` read in `[0, 13)`), zero in the other two
directions, is coclosed, of mean zero in each direction (a translate cancels it) and has
`|curl A| ≤ 1/2`; so `|A| ≤ 13^{5/2}/2` on every link. -/
example : ∀ l : LatticeLink (Fin 3 → ZMod 13) (Fin 3),
    |(fun l : LatticeLink (Fin 3 → ZMod 13) (Fin 3) ↦ if l.dir = 0 then
        (((l.site 1).val : ℝ) / 13 - ((l.site 1 + 1).val : ℝ) / 13) / 8 else 0) l| ≤
      ((13 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (1 / 2) := by
  let A : LatticeLink (Fin 3 → ZMod 13) (Fin 3) → ℝ := fun l ↦ if l.dir = 0 then
    (((l.site 1).val : ℝ) / 13 - ((l.site 1 + 1).val : ℝ) / 13) / 8 else 0
  have hv (y : ZMod 13) : 0 ≤ ((y.val : ℝ) / 13) ∧ ((y.val : ℝ) / 13) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast (ZMod.val_lt y).le⟩
  have hA (l : LatticeLink (Fin 3 → ZMod 13) (Fin 3)) : |A l| ≤ 1 / 8 := by
    simp only [A]
    split_ifs
    · obtain ⟨a0, a1⟩ := hv (l.site 1)
      obtain ⟨b0, b1⟩ := hv (l.site 1 + 1)
      rw [abs_le]
      constructor <;> linarith
    · norm_num
  have hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 := by
    funext x
    simp only [LatticeGauge.Abelian.divergence_apply, Fin.sum_univ_three, A, Pi.zero_apply]
    simp
  have hmean (μ : Fin 3) : ∑ z, A ⟨z, μ⟩ = 0 := by
    by_cases hμ : μ = 0
    · have hs : ∑ z : Fin 3 → ZMod 13, (((z 1 + 1).val : ℝ) / 13) =
          ∑ z : Fin 3 → ZMod 13, (((z 1).val : ℝ) / 13) :=
        Fintype.sum_equiv (Equiv.addRight (Pi.single 1 1)) _ _ fun z ↦ by simp
      simp only [A, hμ, ↓reduceIte]
      rw [← sum_div, sum_sub_distrib, hs, sub_self, zero_div]
    · simp [A, hμ]
  have hcurl (P : LatticePlaquette (Fin 3 → ZMod 13) (Fin 3)) :
      |LatticeGauge.Abelian.curl (Pi.single · 1) A P| ≤ 1 / 2 := by
    simp only [LatticeGauge.Abelian.curl_apply]
    have h1 := abs_le.1 (hA ⟨P.site, P.dir1⟩)
    have h2 := abs_le.1 (hA ⟨P.site + Pi.single P.dir1 1, P.dir2⟩)
    have h3 := abs_le.1 (hA ⟨P.site + Pi.single P.dir2 1, P.dir1⟩)
    have h4 := abs_le.1 (hA ⟨P.site, P.dir2⟩)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  exact abs_le_rpow_mul_of_divergence_eq_zero A hdiv hmean hcurl

/-- **A witness of Step 5 with no premise beyond the print's**
(`mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness`): `L = 5`, one step above
`(ℤ/13)³`, `ρ = 1/2`, mass `1`, the non-constant coclosed terminal field of mean zero
`A(x, 0) = (x₁/13 - (x₁ + 1)/13)/8` plus the twist `(1, 2, 3)`, the character `1`, the zero
fluctuation and an arbitrary coarse vector. `C_0` is a constant of the kernel bound
(`exists_mul_abs_lineLandauMinimizer_le`); `r_1 = 1/2`, `b_- = μ_⋆ = 1`, `ε = 2`; the charge
`q = δ (1 + X)^{-1/2}`, `δ = (1 + 16 C_0² 13⁶)⁻¹/3`, meets the terminal smallness clause and the
smallness clause of Step 10; the invertibility of `B`, the box, the good event, (K24) and the
bound on `q H_k A` are discharged. -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 5))
    (vc : (Fin 3 → ZMod 13) × (Fin 2 ⊕ Fin 2) → ℂ) :
    ∃ C₀ : ℝ, (∀ (B : LatticeLink (Fin 3 → ZMod 13) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, ((5 : ℕ) : ℝ) ^ 1 * |lineLandauMinimizer 5 13 1 B l| ≤ C₀ * β) ∧
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let cb := freeCoercivityConst w (1 / 2)
    let C₅ := 108 / cb + 6
    let R := (lineFluctuationRowSup (Fin 3) 5 1 b).toReal
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let δ := (1 + 16 * C₀ ^ 2 * (13 : ℝ) ^ 6)⁻¹ / 3
    let q := δ * (√(1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4))⁻¹
    let A : LatticeLink (Fin 3 → ZMod 13) (Fin 3) → ℝ := fun l ↦ if l.dir = 0 then
      (((l.site 1).val : ℝ) / 13 - ((l.site 1 + 1).val : ℝ) / 13) / 8 else 0
    let A' : LatticeLink (Fin 3 → ZMod 13) (Fin 3) → ℝ :=
      A + fun l ↦ (![1, 2, 3] : Fin 3 → ℝ) l.dir
    let ζ : TowerFluct (Fin 3) 5 13 1 := 0
    let proj := ZMod.torusCast (towerSize 5 13 1) (ι := Fin 3)
    let ψ := (((((5 : ℕ) : ℝ) ^ 1) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC proj chamberGamma w (1 / 2) (towerBlockMap 5 1 13) ((5 ^ 1 : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff 5 1) (((5 : ℕ) : ℝ) ^ 1 * 1)
        (towerSeamLinkField 5 1 13 q (fun _ ↦ 1) A' ζ)
        (towerSitePhase 5 1 13 q (fun _ ↦ 1) A' ζ) *ᵥ vc)
    let Φ := towerCoarseOperator 5 chamberGamma w (1 / 2) 1 13 q (fun _ ↦ 1) 1 A' ζ *ᵥ vc
    let β := 1 + 6 * (1 / 2) / cb * 1 ^ 2 + 4 * (1 / 2) * C₅ * (((5 : ℕ) : ℝ) ^ 1)⁻¹ ^ 2 +
      540 * (1 / 2) * C₅ * R ^ 2 * q ^ 2
    ∃ u : CubicalCell (Fin 3 → ZMod (towerSize 5 13 1)) (Fin 3) 1 → Circle,
      towerSeamLinkField 5 1 13 q (fun _ ↦ 1) A' ζ = (fun e ↦ (u e : ℂ)) ∧
      1 * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) + 1 / 2 / 2 * (1 / 48 * chamberEnergy proj u w ψ) ≤
        6 * (1 / 2) / cb * ((((5 : ℕ) : ℝ) ^ 1)⁻¹ ^ 2 * ∑ i, ‖Φ i‖ ^ 2) +
          β * (1 / 48 * ∑ y, ‖ψ y‖ ^ 2) := by
  obtain ⟨C₀, -, hH⟩ := exists_mul_abs_lineLandauMinimizer_le (Fin 3)
  have hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod 13) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, ((5 : ℕ) : ℝ) ^ 1 * |lineLandauMinimizer 5 13 1 B l| ≤ C₀ * β :=
    fun B β hB l ↦ hH 5 1 13 B β hB l
  refine ⟨C₀, hC₀, ?_⟩
  intro w cb C₅ R C δ q A A' ζ proj ψ Φ β
  have hc : 0 < cb := freeCoercivityConst_pos (by norm_num) standardWeights_pos
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have hgap : 0 ≤ internalGap w := internalGap_nonneg fun i ↦ (standardWeights_pos _).le
  have hmin : 0 ≤ min (w (Fin.last 3)) (internalGap w) :=
    le_min (standardWeights_pos _).le hgap
  have hC : 0 ≤ C := add_nonneg (one_div_nonneg.2 (mul_nonneg (by norm_num)
    (div_nonneg hmin (by norm_num)))) (inv_nonneg.2 hgap)
  have hX : 0 ≤ 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 := by positivity
  have hK : 0 ≤ 16 * C₀ ^ 2 * (13 : ℝ) ^ 6 := by positivity
  have hδ0 : 0 < δ := div_pos (inv_pos.2 (by linarith)) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have : (1 + 16 * C₀ ^ 2 * (13 : ℝ) ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simp only [δ]
    linarith
  have hs1 : 1 ≤ √(1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4) := Real.one_le_sqrt.2 (by linarith)
  have hq0 : 0 < q := mul_pos hδ0 (inv_pos.2 (zero_lt_one.trans_le hs1))
  have hqδ : q ≤ δ := mul_le_of_le_one_right hδ0.le (inv_le_one_of_one_le₀ hs1)
  have hq2 : q ^ 2 = δ ^ 2 * (1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4)⁻¹ := by
    simp only [q]
    rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
  have hsm : 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 * q ^ 2 * (1 : ℝ) ^ (10 * (0 : ℝ)) ≤ 1 := by
    rw [Real.one_rpow, mul_one, hq2]
    have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    calc 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 *
          (δ ^ 2 * (1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4)⁻¹)
        ≤ 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4 *
          (1 + 64 * C₅ * C * R ^ 2 * ((5 : ℕ) : ℝ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) hδ2) hX
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by linarith)]
          linarith
  have hcpos : 0 < towerCurlScale 5 (Fin 3) 1 := towerCurlScale_pos 1
  have hc2 : towerCurlScale 5 (Fin 3) 1 ^ 2 = 5 := by
    unfold towerCurlScale
    rw [Real.sq_sqrt (by positivity)]
    norm_num [Fintype.card_fin]
  have hc1 : 1 ≤ towerCurlScale 5 (Fin 3) 1 := by nlinarith
  have hc3 : towerCurlScale 5 (Fin 3) 1 ≤ 3 := by nlinarith
  have hele : |q| * towerCurlScale 5 (Fin 3) 1 ≤ (1 + 16 * C₀ ^ 2 * (13 : ℝ) ^ 6)⁻¹ := by
    rw [abs_of_pos hq0]
    calc q * towerCurlScale 5 (Fin 3) 1 ≤ δ * 3 := mul_le_mul hqδ hc3 hcpos.le hδ0.le
      _ = (1 + 16 * C₀ ^ 2 * (13 : ℝ) ^ 6)⁻¹ := div_mul_cancel₀ _ three_ne_zero
  have he1 : |q| * towerCurlScale 5 (Fin 3) 1 ≤ 1 :=
    hele.trans (inv_le_one_of_one_le₀ (by linarith))
  have hsmall : 8 * C₀ ^ 2 * ((13 : ℕ) : ℝ) ^ 6 * ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹) ≤
      (|q| * towerCurlScale 5 (Fin 3) 1) ^ (-(2 : ℝ) / 2) := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hepos : 0 < |q| * towerCurlScale 5 (Fin 3) 1 := mul_pos (abs_pos.2 hq0.ne') hcpos
    calc 8 * C₀ ^ 2 * ((13 : ℕ) : ℝ) ^ 6 * ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹) =
          16 * C₀ ^ 2 * (13 : ℝ) ^ 6 := by push_cast; ring
      _ ≤ 1 + 16 * C₀ ^ 2 * (13 : ℝ) ^ 6 := by linarith
      _ = ((1 + 16 * C₀ ^ 2 * (13 : ℝ) ^ 6)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (|q| * towerCurlScale 5 (Fin 3) 1)⁻¹ := inv_anti₀ hepos hele
  have hv (y : ZMod 13) : 0 ≤ ((y.val : ℝ) / 13) ∧ ((y.val : ℝ) / 13) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast (ZMod.val_lt y).le⟩
  have hA (l : LatticeLink (Fin 3 → ZMod 13) (Fin 3)) : |A l| ≤ 1 / 8 := by
    simp only [A]
    split_ifs
    · obtain ⟨a0, a1⟩ := hv (l.site 1)
      obtain ⟨b0, b1⟩ := hv (l.site 1 + 1)
      rw [abs_le]
      constructor <;> linarith
    · norm_num
  have hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 := by
    funext x
    simp only [LatticeGauge.Abelian.divergence_apply, Fin.sum_univ_three, A, Pi.zero_apply]
    simp
  have hmean (μ : Fin 3) : ∑ z, A ⟨z, μ⟩ = 0 := by
    by_cases hμ : μ = 0
    · have hs : ∑ z : Fin 3 → ZMod 13, (((z 1 + 1).val : ℝ) / 13) =
          ∑ z : Fin 3 → ZMod 13, (((z 1).val : ℝ) / 13) :=
        Fintype.sum_equiv (Equiv.addRight (Pi.single 1 1)) _ _ fun z ↦ by simp
      simp only [A, hμ, ↓reduceIte]
      rw [← sum_div, sum_sub_distrib, hs, sub_self, zero_div]
    · simp [A, hμ]
  have hcurl (P : LatticePlaquette (Fin 3 → ZMod 13) (Fin 3)) :
      |LatticeGauge.Abelian.curl (Pi.single · 1) A P| ≤ towerCurlScale 5 (Fin 3) 1 * (1 / 2) := by
    simp only [LatticeGauge.Abelian.curl_apply]
    have h1 := abs_le.1 (hA ⟨P.site, P.dir1⟩)
    have h2 := abs_le.1 (hA ⟨P.site + Pi.single P.dir1 1, P.dir2⟩)
    have h3 := abs_le.1 (hA ⟨P.site + Pi.single P.dir2 1, P.dir1⟩)
    have h4 := abs_le.1 (hA ⟨P.site, P.dir2⟩)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hz : towerBasisCoord (Fin 3) 5 b 1 13 (fun x ↦ ζ x.1 x.2) ∈
      towerBox (Fin 3) 5 1 13 (fun _ ↦ 1) := by
    have h0 : towerBasisCoord (Fin 3) 5 b 1 13 (fun x ↦ ζ x.1 x.2) = 0 :=
      map_zero (towerBasisCoordₗ (Fin 3) 5 b 1 13)
    rw [h0]
    exact Set.mem_univ_pi.2 fun x ↦ Set.mem_Icc.2 ⟨by simp, by simp⟩
  have hgood : towerBasisCoord (Fin 3) 5 b 1 13 (fun x ↦ ζ x.1 x.2) ∈
      towerLandauGood 5 b 1 13 ⌈2 * (0 : ℝ) * Real.logb ((5 : ℕ) : ℝ) 1⌉₊
        (5 ^ (2 * ⌈2 * (0 : ℝ) * Real.logb ((5 : ℕ) : ℝ) 1⌉₊)) (by simp) R := by
    intro j
    exact absurd j.2 (by simp)
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField 5 1 13 q (fun _ ↦ 1) A' ζ
  refine ⟨u, hu, ?_⟩
  exact mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness 5 1 ⟨2, by norm_num⟩
    (by norm_num) b 1 13 ⟨13, ⟨6, by norm_num⟩, le_rfl, by norm_num⟩ (fun _ ↦ 1) le_rfl le_rfl
    (fun _ ↦ by simp) (by simp) q (fun _ ↦ 1) A ![1, 2, 3] ζ hz hC₀ hdiv hmean hcurl
    (by norm_num) le_rfl zero_le_one (by norm_num) he1 hsmall (by norm_num)
    isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul (by norm_num) (by norm_num) 1
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard 5
      (by norm_num) (by norm_num) le_rfl 13 q (fun _ ↦ 1) one_pos _ ζ).1 vc u hu hgood hsm

/-- **A witness of the Step 7 averaging** (`exists_mem_le_varpi_mul_of_twistAverage`): the pairs
and the fields both carry the standard Gaussian law of `ℝ`, `𝖭 = ℝ`, `χ = Y = Rtw = 1`,
`vrem = 0`, the non-constant event probability `P = 1_{(-∞, 0]}` of the event `G = (-∞, 0]`;
`ε_1 = ε_3 = c_tw = 0`, `m_𝖭 = 1`; every premise is discharged. -/
example : ∃ x ∈ (Set.univ : Set ℝ), (Set.Iic (0 : ℝ)).indicator 1 x ≤
    (1 + 0) * Real.exp (2 * 0) / ((1 - 0) * (1 - 0)) / 1 *
      ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic 0) /
        (ProbabilityTheory.gaussianReal 0 1).real Set.univ) := by
  have hI : MeasureTheory.Integrable ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ))
      (ProbabilityTheory.gaussianReal 0 1) :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iic
  exact exists_mem_le_varpi_mul_of_twistAverage (ProbabilityTheory.gaussianReal 0 1)
    (ProbabilityTheory.gaussianReal 0 1) Set.univ (Set.Iic 0) MeasurableSet.univ (fun _ ↦ 1)
    (fun _ ↦ 1) ((Set.Iic (0 : ℝ)).indicator 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ ↦ by norm_num) (fun _ ↦ by simp) (fun _ ↦ one_pos) (fun _ ↦ by simp) (by norm_num)
    (by norm_num) (by simpa using hI) (MeasureTheory.integrable_const _) hI.integrableOn
    (by rw [Set.inter_univ, ← MeasureTheory.integral_indicator_one measurableSet_Iic]; simp)
    (by simp) (by simp) one_pos (by simp)

/-- **A witness of Step 7 at the product law** (`exists_mem_twistCorner_le_varpi_mul`): the
terminal fields carry the standard Gaussian law of `ℝ`, `S = ℝ`, `r_1 = 1`, the fields carry the
law of the pairs itself, `χ = Y = Rtw = 1`, `vrem = 0` and the non-constant event probability
`P = 1_G`, `G = {A ≤ 0}`; `ε_1 = ε_3 = c_tw = 0`, `m_S = 1`; every premise is discharged. -/
example : ∃ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - 1) Real.pi) ×ˢ
      (Set.univ : Set ℝ),
    {y : (Fin 3 → ℝ) × ℝ | y.2 ≤ 0}.indicator 1 x ≤
      (1 + 0) * Real.exp (2 * 0) / ((1 - 0) * (1 - 0)) * (2 * Real.pi / 1) ^ 3 * 1⁻¹ *
        (((ProbabilityTheory.cond MeasureTheory.volume
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
            (ProbabilityTheory.gaussianReal 0 1)).real {y | y.2 ≤ 0} /
          ((ProbabilityTheory.cond MeasureTheory.volume
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
            (ProbabilityTheory.gaussianReal 0 1)).real Set.univ) := by
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have hG : MeasurableSet {y : (Fin 3 → ℝ) × ℝ | y.2 ≤ 0} :=
    measurableSet_le measurable_snd measurable_const
  have hI : MeasureTheory.Integrable
      ({y : (Fin 3 → ℝ) × ℝ | y.2 ≤ 0}.indicator (1 : (Fin 3 → ℝ) × ℝ → ℝ))
      ((ProbabilityTheory.cond MeasureTheory.volume
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).prod
        (ProbabilityTheory.gaussianReal 0 1)) :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator hG
  exact exists_mem_twistCorner_le_varpi_mul (ProbabilityTheory.gaussianReal 0 1) _ Set.univ
    {y : (Fin 3 → ℝ) × ℝ | y.2 ≤ 0} MeasurableSet.univ (fun _ ↦ 1) (fun _ ↦ 1)
    ({y : (Fin 3 → ℝ) × ℝ | y.2 ≤ 0}.indicator 1) (fun _ ↦ 1) (fun _ ↦ 0) one_pos
    (by linarith [Real.pi_gt_three]) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (fun _ ↦ by norm_num)
    (fun _ ↦ by simp) (fun _ ↦ one_pos) (fun _ ↦ by simp) (by norm_num) (by norm_num)
    (by simpa using hI) (MeasureTheory.integrable_const _) hI.integrableOn
    (by rw [Set.inter_univ, ← MeasureTheory.integral_indicator_one hG]; simp)
    (by simp) (by simp) one_pos (by simp)

open scoped ComplexOrder in
/-- `Y > 0` at the doubled spins of `σ = 1`, unit weights, `M = 3`, the negative mass
`m = -1/2`, unit radii and the real fine field `r(l) = dir l`. -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3)) :
    0 < AbelianGauge.towerFineDensity 3
      (fun μ ↦ fromBlocks ((fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ) 0 0
        (-(fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ)) (fun _ ↦ 1) 1 b 1 2
      (fun _ ↦ 1) 0 1 3 (-1 / 2) (fun l ↦ ((((l.dir : ℕ) : ℝ)) : ℂ)) 0 :=
  AbelianGauge.towerFineDensity_pos_of_real 1 2 (fun _ ↦ isHermitian_one) (fun _ ↦ zero_le_one)
    zero_le_one (M := 3) (m := -1 / 2) (by norm_num) (by norm_num) b (fun _ ↦ one_pos) 0 1
    (fun l ↦ ((l.dir : ℕ) : ℝ)) 0

end AbelianGauge

open MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian AbelianGauge in
/-- A witness of the identity of Step 7 at `L = 3`, one step above `(ℤ/1)³`, a nonzero twist,
the event `𝓑` that every fluctuation coordinate is nonnegative (not a function of `A_*`), any
spin family, weights and radii. -/
example {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3))
    (qb : Fin 1 → ℝ) (a : LatticeLink (Fin 3 → ZMod (towerSize 3 1 1)) (Fin 3) → ℂ) :
    ∫ F in towerGood (Fin 3) 3 b 1 1 qb 2,
        (((Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
            (towerBasisCoord (Fin 3) 3 b 1 1
              fun x ↦ towerCoordOf (Fin 3) 3 1 1 F (.inr x)) : ℝ) : ℂ) *
          fineWeight (ZMod.torusCast (towerSize 3 1 1)) γ w (1 / 2) 0 2 6 (-1)
            ((fun l ↦ ((towerTransversePotential (Fin 3) 3 1 1 F l +
              ((3 : ℝ) ^ 1)⁻¹ * (![1, 0, 2] : Fin 3 → ℝ) l.dir : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize 3 1 1))).map
          (exactCurvatureSpace (Fin 3) (towerSize 3 1 1)).subtypeL) =
      ∫ A in terminalSmall (Fin 3) 1 2,
        ∫ z in towerBox (Fin 3) 3 1 1 qb,
          (((Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) z : ℝ) : ℂ) *
            fineWeight (ZMod.torusCast (towerSize 3 1 1)) γ w (1 / 2) 0 2 6 (-1)
              ((fun l ↦ (towerFieldOfBasis (Fin 3) 3 b 1 1
                (A + fun l ↦ (![1, 0, 2] : Fin 3 → ℝ) l.dir) z l : ℂ)) + a)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
        ∂(towerTerminalLaw (Fin 3) 3 1 1) :=
  setIntegral_towerGood_indicator_mul_fineWeight_eq ⟨1, rfl⟩ 1 1 γ w (1 / 2) b qb 2
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) 0 2 6 (-1) a ![1, 0, 2]

open MeasureTheory in
/-- A witness of the Step 9 reduction on `Bool` with the point mass at `true`, a non-constant
weight `f` and deviation `δ`, `G = 𝓑 = {true}`, `d₀ = 1`, `ϰ = 4`, `e = 1`; every premise is
discharged. -/
example : (Measure.dirac true).real {true} ≤ 1 + 3 * ((∫ x in {true}, (fun b : Bool ↦
    if b then (1 : ℝ) else 2) x ∂(Measure.dirac true)) /
      ∫ x, (fun b : Bool ↦ if b then (1 : ℝ) else 2) x ∂(Measure.dirac true)) :=
  AbelianGauge.measureReal_le_add_three_mul_setIntegral_div_of_le (Measure.dirac true)
    (fun b ↦ if b then 1 else 2) (fun b ↦ if b then 0 else 3) (MeasurableSet.singleton true)
    (MeasurableSet.singleton true) (d₀ := 1) (κ := 4) one_pos (by norm_num)
    (fun b ↦ by cases b <;> norm_num) (Integrable.of_finite) (Integrable.of_finite)
    (fun b hb ↦ by cases b with | false => norm_num at hb | true => rfl)
    (fun b hb ↦ by simp only [Set.mem_singleton_iff] at hb; subst hb; norm_num)
    (by simp; norm_num) (by simp)

/-! ### Axiom guards -/

/-- info: 'AffineSignedPerm.chamberEnergy_eq_chamberEnergyOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_eq_chamberEnergyOn_univ

/-- info: 'AffineSignedPerm.chamberEnergy_mul_gaugeLinkField'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_mul_gaugeLinkField

/-- info: 'AffineSignedPerm.chamberDirac_mul_gaugeLinkField_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberDirac_mul_gaugeLinkField_mulVec

/-- info: 'AffineSignedPerm.mass_add_chamberEnergy_le_mul_gaugeLinkField'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.mass_add_chamberEnergy_le_mul_gaugeLinkField

/-- info: 'AffineSignedPerm.sum_sq_chamberDirac_mul_gaugeLinkField_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_sq_chamberDirac_mul_gaugeLinkField_mulVec

/-- info: 'AbelianGauge.chamberSeamField_eq_dirConst_sub_gradient'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberSeamField_eq_dirConst_sub_gradient

/-- info: 'AbelianGauge.exists_towerSeamLinkField_eq_mul_gaugeLinkField'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_towerSeamLinkField_eq_mul_gaugeLinkField

/-- info: 'AbelianGauge.sum_bondDifferenceC_towerSeamLinkField_add_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_bondDifferenceC_towerSeamLinkField_add_smul_eq

/-- info: 'AbelianGauge.mass_add_wilsonEnergy_le_towerSeamLinkField_of_towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mass_add_wilsonEnergy_le_towerSeamLinkField_of_towerLandauGood

/-- info: 'AbelianGauge.mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mass_add_wilsonEnergy_le_towerCoarseOperator_of_towerLandauGood

/-- info: 'LatticeGauge.Abelian.sum_curl_sq_add_sum_divergence_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_curl_sq_add_sum_divergence_sq

/-- info: 'LatticeGauge.Abelian.sum_sq_le_div_eight_mul_sum_gradient_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_le_div_eight_mul_sum_gradient_sq

/-- info: 'LatticeGauge.Abelian.sum_sq_le_div_eight_mul_sum_curl_sq_of_divergence_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_le_div_eight_mul_sum_curl_sq_of_divergence_eq_zero

/-- info: 'LatticeGauge.Abelian.abs_le_rpow_mul_of_divergence_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.abs_le_rpow_mul_of_divergence_eq_zero

/-- info: 'LatticeGauge.Abelian.abs_mul_lineLandauMinimizer_le_of_terminalSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.abs_mul_lineLandauMinimizer_le_of_terminalSmallness

/-- info: 'LatticeGauge.Abelian.abs_mul_lineLandauMinimizer_le_inv_pow_of_terminalSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.abs_mul_lineLandauMinimizer_le_inv_pow_of_terminalSmallness

/-- info: 'AbelianGauge.mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness

/-- info: 'AbelianGauge.exists_mem_le_varpi_mul_of_twistAverage'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_mem_le_varpi_mul_of_twistAverage

/-- info: 'AbelianGauge.measureReal_cond_twistBox_twistCorner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measureReal_cond_twistBox_twistCorner

/-- info: 'AbelianGauge.setIntegral_towerGood_indicator_mul_fineWeight_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_towerGood_indicator_mul_fineWeight_eq

/-- info: 'AbelianGauge.twistAverage_setIntegral_towerGood_indicator_mul_fineWeight_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twistAverage_setIntegral_towerGood_indicator_mul_fineWeight_eq

/-- info: 'AbelianGauge.setIntegral_norm_det_mul_re_sub_le_of_sumRule'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_norm_det_mul_re_sub_le_of_sumRule

/-- info: 'AbelianGauge.measureReal_le_add_three_mul_setIntegral_div_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measureReal_le_add_three_mul_setIntegral_div_of_le

/-- info: 'AbelianGauge.exists_mem_twistCorner_le_varpi_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_mem_twistCorner_le_varpi_mul

/-- info: 'AbelianGauge.setIntegral_pos_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_pos_of_pos

/-- info: 'AbelianGauge.towerFineDensity_pos_of_real'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerFineDensity_pos_of_real
