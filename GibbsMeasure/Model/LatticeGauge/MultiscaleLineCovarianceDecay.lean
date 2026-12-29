/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovariance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColourFree

/-!
# Exponential decay of the inverse of the normalised line covariance

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, let
`T = multiscaleOneFormOperator univ L k Ω 1 Q' Q a` be the operator of the `1`-forms, `G = T⁻¹`,
`Q` the sum-normalised line sums of the bonds of the levels (`levelLineSumMatrix`), `S` the scale
`ℓ` of the base site of a link and `S_c⁻¹ = W₁^{1/2}`, `W₁ = levelBondWeight d L j 1 = (L^j)^{-d-4}`
(the normalisation of the orthonormal coarse coordinates). This file proves rs17 §25.6,
(25.18)–(25.23) and the first bound of (25.25): **the actual normalised coarse
covariance `Ĉ = S_c⁻¹ Q G Q* S_c⁻¹` has an exponentially decaying inverse** in the layer distance of
the anchors of the coarse bonds, and the actual constrained minimiser `H = G Q* (Q G Q*)⁻¹` is
uniformly local in the block Schur algebra.

* `lineCovariance_eq_lineMass_mul_mul_conjTranspose`: `Ĉ = Y A Yᴴ` (25.18), `A = S⁻¹ G S⁻¹`,
  `Y = S_c⁻¹ Q S` the normalised line mass of `MultiscaleLineMass` at the coupling `1` (one
  object: rs17's `Y`; `MultiscaleLineMass`'s `Y` at coupling `a` is `√a Y`).
* `blockNorm_scale_inv_mul_scale_inv_le`, `blockSchurNorm_scale_inv_mul_scale_inv_le`: the
  reduction of `𝒩_τ(A) ≤ a₀ = 2 e^{2 d t₀} κ_τ / γ`, `τ = t₀/2`, to the first estimate of (25.17),
  with the sharp corner transfer `sub_two_mul_le_infLayerDist` (`D(c, c') - 2 d`).
* `sum_norm_sq_le_re_lineCovariance_of_sum_mul_norm_sq_le`: (14.15) in orthonormal coordinates,
  `Ĉ ≥ C_J⁻¹`, `C_J = 4 K_d + a` (`inv_sq_mul_inv_sqrt_pow_eq_sqrt_levelBondWeight`:
  `S_c⁻¹ m^{-d/2} = W₁^{1/2}`).
* `blockSchurNorm_lineCovariance_le`: `𝒩_τ(Ĉ) ≤ c₀' = y₀² a₀` (25.18), the coarse bonds labelled
  with the pseudometric `D(r(c), r(c'))` of their anchors.
* `Matrix.l2_blockNorm_inv_le_of_blockSchurNorm_le`,
  `Matrix.l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_le`: the block Combes–Thomas estimate for
  the inverse of a coercive matrix (rs17 (25.19)–(25.20), abstract): a conjugation by
  `e^{t D(·, y')}` costs at most `t (2/τ) 𝒩_τ`, so `t_C = min (τ/2) (τ / (8 C_J (1 + c₀')))` keeps
  the lower bound `(3/4) C_J⁻¹`; on the coarse bonds of the levels with the pseudometric of their
  anchors, `blockNorm_inv_le_of_blockSchurNorm_anchor_le`.
* `exists_blockNorm_inv_lineCovariance_le`: **rs17 (25.18)–(25.20)** uniformly in the volume, the
  depth and the domains: `𝒩_τ(A) ≤ a₀`, `Ĉ ≥ C_J⁻¹`, `𝒩_τ(Ĉ) ≤ y₀² a₀` and
  `|Ĉ⁻¹(c, c')| ≤ 2 C_J e^{-t_C D(r(c), r(c'))}`, with the second estimate of (25.17) at the same
  witnesses (for the curl bounds of (25.26)); the constants are colour-free (the one-colour
  instance, transferred by the Kronecker structure of `MultiscaleColourFree`), and so are those of
  (25.21) and (25.22) below.
* `exists_blockSchurNorm_constrainedMinimizer_le`: **rs17 (25.22), (25.25) first bound** uniformly:
  for `2 σ ≤ t_C`, `𝒩_σ(Ĉ⁻¹) ≤ c_I = 4 d C_J κ_σ` (`blockSchurNorm_le_of_blockNorm_anchor_le`: the
  anchors are corners, `layerCorner_anchor_of_isLevelBond`, with at most `2 d` bonds each,
  `card_filter_anchor_eq_le`) and `𝒩_σ(S⁻¹ H S_c) ≤ h₀ = a₀ y₀ c_I`, from the identity (25.23)
  `S⁻¹ H S_c = A Y* Ĉ⁻¹` (`scale_inv_mul_constrainedMinimizer_mul_eq`, abstract form
  `Matrix.diagonal_inv_mul_constrainedMinimizer_mul_diagonal_inv`) and
  `blockSchurNorm_scale_inv_mul_constrainedMinimizer_le` (the case `X = A` of
  `blockSchurNorm_mul_lineMass_conjTranspose_mul_le`, `𝒩_σ(X Y* Z) ≤ 𝒩_σ(X) y 𝒩_σ(Z)` for any `X`
  with rows labelled by corners); `Matrix.l2_blockSchurNorm_expWeight_mono` lowers the rate.
* `blockNorm_scale_mul_inv_mul_scale_le`: the reduction of (25.21) to (25.20): the colour blocks of
  the mean-density kernel `m (Q G Qᴴ)⁻¹ m` are at most
  `2 C_J m_c^{-1-d/2} m_{c'}^{-1-d/2} e^{-t_C D}`; `blockNorm_scale_mul_inv_mul_scale_le_ratio` and
  `exists_blockNorm_scale_mul_inv_lineCovariance_mul_scale_le`: **rs17 (25.21) in the CMP96 ratio
  form**, `2 C_J L^{|1-d/2|} m_c⁻² m_{c'}^{-d} e^{-(t_C/2) D}` under `|1 - d/2| θ ≤ t_C / 2`
  (`Real.inv_mul_sqrt_pow_mul_inv_mul_sqrt_pow_eq`, `Real.div_rpow_le_rpow_abs`).
* `Matrix.l2_blockSchurNorm_comp_le_of_injective` (the converse of
  `Matrix.l2_blockSchurNorm_le_of_injective`), `Matrix.l2_blockSchurNorm_submatrix_le`,
  `Matrix.star_dotProduct_diagonal_mul_mul_diagonal_mulVec`: block Schur norms under relabelling
  and restriction, and real diagonal scalings in a sesquilinear form.

**Source strength.** The constants are the printed ones (`a₀ = 2 e^{2 d t₀} κ_τ / γ`,
`c₀' = y₀² a₀`, `C_J = 4 K_d + a`, `t_C` of (25.19), `2 C_J` in (25.20)); the proofs give
`(y₀/2)² a₀` for `𝒩_τ(Ĉ)` and `(4/3) C_J` for `2 C_J`. The rate `t₀` of (25.13) is any admissible
`t > 0` (the four bounds of (25.13)), `τ = t/2`, `κ_τ = layerSumConst d L τ`, and the counting
condition at `τ` is a separation hypothesis (rs17: "increase separation if necessary"). The entries
`Ĉ⁻¹(c, c')` are the colour blocks (block norms). The anchors `r(c)` are the end blocks of the
level of the bond, as in `MultiscaleLineMass`. `L ≥ 2` is the hypothesis of (14.15). In (25.22)
the rate is any `σ` with `2 σ ≤ t_C` (rs17: `σ = t_C/2`), and the proofs give `y₀ / 2` in `h₀`.
`S_c` in `S⁻¹ H S_c` is `W₁^{-1/2}` on the sum-normalised line sums (orthonormal coordinates).
(25.21) holds at the printed prefactor `2 C_J m_c^{-1-d/2} m_{c'}^{-1-d/2}` and rate `t_C`
(`blockNorm_scale_mul_inv_mul_scale_le`, the mean-density kernel `m (Q G Qᴴ)⁻¹ m`) and in the CMP96
ratio form at the printed `2 C_J L^{|1-d/2|} m_c⁻² m_{c'}^{-d}`, rate `t_C / 2`
(`exists_blockNorm_scale_mul_inv_lineCovariance_mul_scale_le`), both at the anchors `r(c)`; rs17's
change of `r(c)` to the source initial endpoint (prefactor only) is owed with the source-distance
promotion (rs17 §28; Divergences REG-X). (25.24) and the second bound of (25.25) (`S⁻¹ 𝔊 S⁻¹`) are
`scale_inv_mul_constrainedGreen_mul_scale_inv_eq` and `exists_blockSchurNorm_constrainedGreen_le`
(`MultiscaleConstrainedGreenDecay`); the first bound of (25.26) is
`exists_blockSchurNorm_curl_mul_scale_inv_le` (`MultiscaleConstrainedCurlDecay`), and all three
bounds of (25.26) at one witness set are `exists_blockSchurNorm_curl_mul_constrainedGreen_le`.

## References

* rs17 `solution-r7.md`, §25.6, (25.18)–(25.23), (25.25); §14.4, (14.15).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389,
  Proposition 2.7.
-/

@[expose] public section

open Finset Matrix RCLike
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

namespace Matrix


variable {Y m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq Y] [RCLike 𝕜]

/-- **Relabelling the blocks injectively does not change the block Schur norm**, converse of
`Matrix.l2_blockSchurNorm_le_of_injective`: the blocks of `Y'` off the range of `f` are empty. -/
theorem l2_blockSchurNorm_comp_le_of_injective [DecidableEq n] {Y' : Type*} [Fintype Y]
    [Fintype Y'] [DecidableEq Y'] {f : Y → Y'} (hf : Function.Injective f) (w : Y' → Y' → ℝ≥0)
    (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜) :
    (blockSchurNorm w (f ∘ p) (f ∘ q) A : ℝ) ≤
      blockSchurNorm (fun y y' ↦ w (f y) (f y')) p q A := by
  have hb (y y' : Y) : blockNorm (f ∘ p) (f ∘ q) A (f y) (f y') = blockNorm p q A y y' := by
    rw [blockNorm, blockNorm]
    congr 1
    ext a b
    simp only [blockIndicator_apply, Function.comp_apply, hf.eq_iff]
  have hz (z z' : Y') (h : z ∉ Set.range f ∨ z' ∉ Set.range f) :
      blockNorm (f ∘ p) (f ∘ q) A z z' = 0 := by
    rw [blockNorm, show blockIndicator (f ∘ p) (f ∘ q) A z z' = 0 from ?_, norm_zero]
    ext a b
    rw [blockIndicator_apply, ite_eq_right fun hab ↦ ?_, Matrix.zero_apply]
    rcases h with h | h
    · exact absurd ⟨p a, hab.1⟩ h
    · exact absurd ⟨q b, hab.2⟩ h
  refine l2_blockSchurNorm_le_of_sum_mul_le (NNReal.coe_nonneg _) (fun z ↦ ?_) fun z' ↦ ?_
  · by_cases hzr : z ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hzr
      rw [← Fintype.sum_of_injective f hf
        (fun y' ↦ (w (f y) (f y') : ℝ) * blockNorm p q A y y')
        (fun z' ↦ (w (f y) z' : ℝ) * blockNorm (f ∘ p) (f ∘ q) A (f y) z')
        (fun z' hz' ↦ by rw [hz _ _ (Or.inr hz'), mul_zero]) fun y' ↦ by rw [hb]]
      exact sum_mul_blockNorm_le_blockSchurNorm (w := fun y y' ↦ w (f y) (f y'))
        (fun X ↦ norm_nonneg X) p q A y
    · rw [sum_eq_zero fun z' _ ↦ by rw [hz _ _ (Or.inl hzr), mul_zero]]
      exact NNReal.coe_nonneg _
  · by_cases hzr : z' ∈ Set.range f
    · obtain ⟨y', rfl⟩ := hzr
      rw [← Fintype.sum_of_injective f hf
        (fun y ↦ (w (f y) (f y') : ℝ) * blockNorm p q A y y')
        (fun z ↦ (w z (f y') : ℝ) * blockNorm (f ∘ p) (f ∘ q) A z (f y'))
        (fun z hz' ↦ by rw [hz _ _ (Or.inl hz'), mul_zero]) fun y ↦ by rw [hb]]
      exact sum_mul_blockNorm_le_blockSchurNorm' (w := fun y y' ↦ w (f y) (f y'))
        (fun X ↦ norm_nonneg X) p q A y'
    · rw [sum_eq_zero fun z _ ↦ by rw [hz _ _ (Or.inr hzr), mul_zero]]
      exact NNReal.coe_nonneg _

/-- **A submatrix along injections has smaller block Schur norm**, for the restricted block
maps. -/
theorem l2_blockSchurNorm_submatrix_le [DecidableEq n] [Fintype Y] {m' n' : Type*} [Fintype m']
    [Fintype n'] [DecidableEq n'] {e : m' → m} {e' : n' → n} (he : Function.Injective e)
    (he' : Function.Injective e') (w : Y → Y → ℝ≥0) (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜) :
    (blockSchurNorm w (p ∘ e) (q ∘ e') (A.submatrix e e') : ℝ) ≤ blockSchurNorm w p q A := by
  have hb (y y' : Y) : blockNorm (p ∘ e) (q ∘ e') (A.submatrix e e') y y' ≤
      blockNorm p q A y y' := by
    rw [blockNorm, blockNorm, show blockIndicator (p ∘ e) (q ∘ e') (A.submatrix e e') y y' =
      (blockIndicator p q A y y').submatrix e e' from rfl]
    exact l2_opNorm_submatrix_le _ he he'
  refine l2_blockSchurNorm_le_of_sum_mul_le (NNReal.coe_nonneg _) (fun y ↦ ?_) fun y' ↦ ?_
  · exact (sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (hb y y') (NNReal.coe_nonneg _)).trans
      (sum_mul_blockNorm_le_blockSchurNorm (fun X ↦ norm_nonneg X) p q A y)
  · exact (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hb y y') (NNReal.coe_nonneg _)).trans
      (sum_mul_blockNorm_le_blockSchurNorm' (fun X ↦ norm_nonneg X) p q A y')

/-- **The block Combes–Thomas estimate for the inverse** (rs17 (25.19)–(25.20), abstract): if
`c ‖v‖² ≤ Re ⟨v, B v⟩`, the blocks of `p` carry a pseudometric `D`, `ν > 0`, `0 ≤ t ≤ ν/2`,
`𝒩_ν(B) ≤ N` and `t (2/ν) N < c`, then `|B⁻¹|(y, y') ≤ (c - t (2/ν) N)⁻¹ e^{-t D(y, y')}`: the
conjugate of `B` by `e^{t D(·, y')}` differs from `B` by at most `t (2/ν) N` in norm
(`Matrix.l2_opNorm_exp_conj_sub_le_blockSchurNorm` with no oscillation in the blocks), so keeps
the lower bound `c - t (2/ν) N`. -/
theorem l2_blockNorm_inv_le_of_blockSchurNorm_le [Fintype Y] [DecidableEq m] {B : Matrix m m 𝕜}
    {p : m → Y} {D : Y → Y → ℝ} (hD : ∀ y y', 0 ≤ D y y') (hDself : ∀ y, D y y = 0)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hsymm : ∀ y y', D y y' = D y' y) {c t ν N : ℝ}
    (hB : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (B *ᵥ v))) (ht : 0 ≤ t) (htν : t ≤ ν / 2)
    (hν : 0 < ν) (hN : (blockSchurNorm (expWeight ν D) p p B : ℝ) ≤ N)
    (hsmall : t * (2 / ν) * N < c) (y y' : Y) :
    blockNorm p p B⁻¹ y y' ≤ (c - t * (2 / ν) * N)⁻¹ * Real.exp (-(t * D y y')) := by
  have hc' : 0 < c - t * (2 / ν) * N := sub_pos.2 hsmall
  have hN0 : 0 ≤ N := (NNReal.coe_nonneg _).trans hN
  have hc : 0 < c := lt_of_le_of_lt (by positivity) hsmall
  have hBu : IsUnit B := isUnit_of_mul_re_dotProduct_le hc hB
  set Φ : Y → ℝ := fun z ↦ t * D z y' with hΦdef
  have hΦ : ∀ z z', |Φ z - Φ z'| ≤ t * D z z' := fun z z' ↦ by
    rw [hΦdef, ← mul_sub, abs_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) ht
    · linarith [htri z z' y']
    · linarith [htri z' z y', hsymm z z']
  set a : m → ℝ := fun i ↦ Φ (p i)
  have ha : ∀ i, |a i - Φ (p i)| ≤ t * 0 := fun i ↦ by simp [a]
  have hE := l2_opNorm_exp_conj_sub_le_blockSchurNorm hD ht htν hν le_rfl hΦ ha ha B
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, zero_add] at hE
  set E := diagonal (fun i ↦ (Real.exp (a i) : 𝕜)) * B * diagonal (fun i ↦ (Real.exp (-a i) : 𝕜))
  have hconj : ∀ v, (c - t * (2 / ν) * N) * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (E *ᵥ v)) := by
    intro v
    have h1 := hB v
    have h2 := (RCLike.abs_re_le_norm _).trans (norm_star_dotProduct_mulVec_le_l2_opNorm (E - B) v)
    have h3 : ‖E - B‖ * ∑ x, ‖v x‖ ^ 2 ≤ t * (2 / ν) * N * ∑ x, ‖v x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hE.trans (mul_le_mul_of_nonneg_left hN (by positivity)))
        (sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [sub_mulVec, dotProduct_sub, map_sub] at h2
    rw [re_star_dotProduct_self] at h1 ⊢
    have h4 := (abs_le.1 (h2.trans h3)).1
    nlinarith
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity) fun g f hg hf ↦ ?_
  have h := norm_star_dotProduct_inv_mulVec_le_of_exp_conj hBu hc' hconj (D := t * D y y')
    (f := f) (g := g) (fun z hz ↦ by simp only [a, hΦdef, hf z hz, hDself, mul_zero])
    (fun z hz ↦ by simp only [a, hΦdef, hg z hz, le_refl])
  rwa [re_star_dotProduct_self, re_star_dotProduct_self] at h


/-- **rs17 (25.19)–(25.20), abstract**: if `‖v‖² ≤ C_J Re ⟨v, B v⟩`, `C_J > 0`, and the block Schur
norm of `B` at rate `τ > 0` for a pseudometric `D` of the blocks is at most `c₀`, then with
`t_C = min (τ/2) (τ / (8 C_J (1 + c₀)))`, `|B⁻¹|(y, y') ≤ 2 C_J e^{-t_C D(y, y')}`: the conjugation
by `e^{t_C D(·, y')}` costs at most `t_C (2/τ) c₀ ≤ C_J⁻¹/4`
(`Matrix.l2_blockNorm_inv_le_of_blockSchurNorm_le`), and `(3/4)⁻¹ C_J ≤ 2 C_J`. -/
theorem l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_le [Fintype Y] [DecidableEq m]
    {B : Matrix m m 𝕜} {p : m → Y} {D : Y → Y → ℝ} (hD : ∀ y y', 0 ≤ D y y')
    (hDself : ∀ y, D y y = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hsymm : ∀ y y', D y y' = D y' y) {CJ τ c₀ : ℝ} (hCJ : 0 < CJ)
    (hB : ∀ v, ∑ i, ‖v i‖ ^ 2 ≤ CJ * re (star v ⬝ᵥ (B *ᵥ v))) (hτ : 0 < τ)
    (hN : (blockSchurNorm (expWeight τ D) p p B : ℝ) ≤ c₀) (y y' : Y) :
    blockNorm p p B⁻¹ y y' ≤
      2 * CJ * Real.exp (-(min (τ / 2) (τ / (8 * CJ * (1 + c₀))) * D y y')) := by
  have hc₀ : 0 ≤ c₀ := (NNReal.coe_nonneg _).trans hN
  have hCJ' : 0 < CJ⁻¹ := inv_pos.2 hCJ
  set tC := min (τ / 2) (τ / (8 * CJ * (1 + c₀))) with htC
  have htC0 : 0 ≤ tC := le_min (by positivity) (by positivity)
  have hsmall : tC * (2 / τ) * c₀ ≤ CJ⁻¹ / 4 := by
    calc tC * (2 / τ) * c₀ ≤ τ / (8 * CJ * (1 + c₀)) * (2 / τ) * c₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (by positivity)) hc₀
      _ = c₀ / (1 + c₀) * (CJ⁻¹ / 4) := by field_simp; ring
      _ ≤ 1 * (CJ⁻¹ / 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith)) (by positivity)
      _ = CJ⁻¹ / 4 := one_mul _
  have hB' : ∀ v, CJ⁻¹ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (B *ᵥ v)) := fun v ↦ by
    rw [re_star_dotProduct_self, inv_mul_le_iff₀ hCJ]
    exact hB v
  have h := l2_blockNorm_inv_le_of_blockSchurNorm_le hD hDself htri hsymm hB' htC0
    (min_le_left _ _) hτ hN (by linarith) y y'
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h1 : CJ⁻¹ / 2 ≤ CJ⁻¹ - tC * (2 / τ) * c₀ := by linarith
  calc (CJ⁻¹ - tC * (2 / τ) * c₀)⁻¹ ≤ (CJ⁻¹ / 2)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 2 * CJ := by field_simp

omit [Fintype n] [DecidableEq Y] in
/-- **A real diagonal scaling moves into a sesquilinear form**:
`⟨g, (σ X σ) f⟩ = ⟨σ g, X (σ f)⟩` for real `σ`. -/
theorem star_dotProduct_diagonal_mul_mul_diagonal_mulVec [DecidableEq m] (X : Matrix m m 𝕜)
    (σ : m → ℝ) (g f : m → 𝕜) :
    star g ⬝ᵥ ((diagonal (fun i ↦ (σ i : 𝕜)) * X * diagonal (fun i ↦ (σ i : 𝕜))) *ᵥ f) =
      star (fun i ↦ (σ i : 𝕜) * g i) ⬝ᵥ (X *ᵥ fun i ↦ (σ i : 𝕜) * f i) := by
  have hs (u : m → 𝕜) : diagonal (fun i ↦ (σ i : 𝕜)) *ᵥ u = fun i ↦ (σ i : 𝕜) * u i :=
    funext fun i ↦ mulVec_diagonal _ u i
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs, hs]
  simp only [dotProduct, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal]
  exact sum_congr rfl fun i _ ↦ by ring

/-- **The block Schur norm increases with the exponential rate**: for `D ≥ 0` and `ν ≤ ν'`,
`𝒩_ν(A) ≤ 𝒩_{ν'}(A)`. -/
theorem l2_blockSchurNorm_expWeight_mono [DecidableEq n] [Fintype Y] {D : Y → Y → ℝ}
    (hD : ∀ y y', 0 ≤ D y y') {ν ν' : ℝ} (hνν' : ν ≤ ν') (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) :
    (blockSchurNorm (expWeight ν D) p q A : ℝ) ≤ blockSchurNorm (expWeight ν' D) p q A := by
  have hw (y y' : Y) : (expWeight ν D y y' : ℝ) ≤ expWeight ν' D y y' := by
    rw [coe_expWeight, coe_expWeight]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hνν' (hD y y'))
  refine l2_blockSchurNorm_le_of_sum_mul_le (NNReal.coe_nonneg _) (fun y ↦ ?_) fun y' ↦ ?_
  · exact (sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_right (hw y y') (norm_nonneg _)).trans
      (sum_mul_blockNorm_le_blockSchurNorm (fun X ↦ norm_nonneg X) p q A y)
  · exact (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hw y y') (norm_nonneg _)).trans
      (sum_mul_blockNorm_le_blockSchurNorm' (fun X ↦ norm_nonneg X) p q A y')

omit [Fintype n] [DecidableEq Y] in
/-- **The rescaled constrained minimiser** (rs17 (25.23), abstract): for real nonvanishing scalings
`a`, `b`, `a⁻¹ (G Xᴴ (X G Xᴴ)⁻¹) b⁻¹ = (a⁻¹ G a⁻¹) (b X a)ᴴ (b (X G Xᴴ) b)⁻¹`. -/
theorem diagonal_inv_mul_constrainedMinimizer_mul_diagonal_inv {l : Type*} [Fintype l]
    [DecidableEq l] [DecidableEq m] (G : Matrix m m 𝕜) (X : Matrix l m 𝕜) {a : m → ℝ}
    {b : l → ℝ} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * constrainedMinimizer G X *
        diagonal (fun i ↦ ((b i)⁻¹ : 𝕜)) =
      (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * G * diagonal (fun i ↦ ((a i)⁻¹ : 𝕜))) *
        (diagonal (fun i ↦ (b i : 𝕜)) * X * diagonal (fun i ↦ (a i : 𝕜)))ᴴ *
        (diagonal (fun i ↦ (b i : 𝕜)) * (X * G * Xᴴ) * diagonal (fun i ↦ (b i : 𝕜)))⁻¹ := by
  have h1 : diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * diagonal (fun i ↦ (a i : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (by exact_mod_cast ha i))
  have h2 : diagonal (fun i ↦ (b i : 𝕜)) * diagonal (fun i ↦ ((b i)⁻¹ : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (by exact_mod_cast hb i))
  have hBinv : (diagonal (fun i ↦ (b i : 𝕜)))⁻¹ = diagonal (fun i ↦ ((b i)⁻¹ : 𝕜)) :=
    inv_eq_right_inv h2
  have hsa : (diagonal (fun i ↦ (a i : 𝕜)))ᴴ = diagonal (fun i ↦ (a i : 𝕜)) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ RCLike.conj_ofReal _)
  have hsb : (diagonal (fun i ↦ (b i : 𝕜)))ᴴ = diagonal (fun i ↦ (b i : 𝕜)) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ RCLike.conj_ofReal _)
  rw [constrainedMinimizer, conjTranspose_mul, conjTranspose_mul, hsa, hsb, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, hBinv]
  calc diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * (G * Xᴴ * (X * G * Xᴴ)⁻¹) *
        diagonal (fun i ↦ ((b i)⁻¹ : 𝕜))
      = diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * G *
          (diagonal (fun i ↦ ((a i)⁻¹ : 𝕜)) * diagonal (fun i ↦ (a i : 𝕜))) * Xᴴ *
          (diagonal (fun i ↦ (b i : 𝕜)) * diagonal (fun i ↦ ((b i)⁻¹ : 𝕜))) *
          (X * G * Xᴴ)⁻¹ * diagonal (fun i ↦ ((b i)⁻¹ : 𝕜)) := by
        rw [h1, h2, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end Matrix

namespace Real

/-- **The mean-density powers in ratio form** (rs17 (25.21)): for `a, b > 0`,
`a^{-1-d/2} b^{-1-d/2} = a⁻² b^{-d} (a / b)^{1 - d/2}`. -/
theorem inv_mul_sqrt_pow_mul_inv_mul_sqrt_pow_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    (a * √(a ^ d))⁻¹ * (b * √(b ^ d))⁻¹ =
      (a ^ 2)⁻¹ * (b ^ d)⁻¹ * (a / b) ^ (1 - (d : ℝ) / 2) := by
  have hs (x : ℝ) (hx : 0 < x) : √(x ^ d) = x ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    ring_nf
  have hp (x : ℝ) (hx : 0 < x) : x ^ d = x ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hx, add_halves, Real.rpow_natCast]
  have ha' := Real.rpow_pos_of_pos ha ((d : ℝ) / 2)
  have hb' := Real.rpow_pos_of_pos hb ((d : ℝ) / 2)
  rw [hs a ha, hs b hb, Real.div_rpow ha.le hb.le, Real.rpow_sub ha, Real.rpow_sub hb,
    Real.rpow_one, Real.rpow_one, hp b hb]
  field_simp

/-- **A ratio of comparable numbers to a real power**: if `a ≤ c b` and `b ≤ c a`, `a, b > 0`,
then `(a / b)^e ≤ c^{|e|}` for every real `e`. -/
theorem div_rpow_le_rpow_abs {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ c * b)
    (hba : b ≤ c * a) (e : ℝ) : (a / b) ^ e ≤ c ^ |e| := by
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    exact Real.rpow_le_rpow (div_pos ha hb).le ((div_le_iff₀ hb).2 hab) he
  · rw [abs_of_neg he, ← inv_div, Real.inv_rpow (div_pos hb ha).le,
      ← Real.rpow_neg (div_pos hb ha).le]
    exact Real.rpow_le_rpow (div_pos hb ha).le ((div_le_iff₀ ha).2 hba) (by linarith)

end Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Fixed

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}


omit [DecidableEq κ] [Fintype κ] in
/-- **From a site of the cell of `c`, the cell of `c'` is at layer distance at least
`D(c, c') - 2 d`**: every site is within `d` of the corner of its cell
(`layerDist_layerCorner_le`). -/
theorem sub_two_mul_le_infLayerDist (hgeom : IsMultiscaleGeometry L k Ω) {c c' x : ι → ZMod n}
    (hx : layerCorner L k Ω x = c) (hF : (univ.filter fun z ↦ layerCorner L k Ω z = c').Nonempty) :
    layerDist 𝕋 (L : ℝ) k Ω c c' - 2 * Fintype.card ι ≤
      infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c') hF x := by
  obtain ⟨hL, -, hΩ, hblock⟩ := hgeom
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine le_inf' hF _ fun z hz ↦ ?_
  rw [mem_filter] at hz
  have h1 := layerDist_layerCorner_le hL hΩ hblock x
  have h2 := layerDist_layerCorner_le hL hΩ hblock z
  rw [hx] at h1
  rw [hz.2] at h2
  have h3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 c x c'
  have h4 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x z c'
  have h5 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 x z
  have h6 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 z c'
  linarith

/-- **Reduction of the block bound of `A = S⁻¹ G S⁻¹` (rs17 §25.6) to the first estimate of
(25.17)**: if `G` satisfies the first estimate of (25.17) at rate `t` with constant `C`, the blocks
of `A` between the cells of the corners `y`, `z` (the bonds grouped by the cells of their base
sites) are at most `C e^{2 d t} e^{-t D(y, z)}`. -/
theorem blockNorm_scale_inv_mul_scale_inv_le (hgeom : IsMultiscaleGeometry L k Ω) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {y z : ι → ZMod n} (hz : layerCorner L k Ω z = z) :
    blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
      C * Real.exp (2 * Fintype.card ι * t) *
        Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity) fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have key := star_dotProduct_diagonal_mul_mul_diagonal_mulVec G
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ (layerScale L k Ω i.1.1.1)⁻¹) g f
  simp only [RCLike.ofReal_eq_complex_ofReal] at key
  set s : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ) with hsdef
  have hn (u : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
      ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖s i * u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ by
      rw [hsdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hℓ _).le),
        mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hℓ _).ne', one_pow, one_mul]
  have hf' : ∀ i, s i * f i ≠ 0 → i.1.1.1 ∈ F := fun i hi ↦
    mem_filter.2 ⟨mem_univ _, hf i (right_ne_zero_of_mul hi)⟩
  have hg' : ∀ i, s i * g i ≠ 0 →
      t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι) ≤
        t * infLayerDist L k Ω F hF i.1.1.1 := fun i hi ↦
    mul_le_mul_of_nonneg_left (sub_two_mul_le_infLayerDist hgeom (hg i (right_ne_zero_of_mul hi))
      hF) ht
  rw [key]
  refine (hG F hF _ _ _ hf' hg').trans (le_of_eq ?_)
  rw [hn, hn, show -(t * (layerDist 𝕋 (L : ℝ) k Ω y z - 2 * Fintype.card ι)) =
    2 * Fintype.card ι * t + -(t * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

/-- **Reduction of rs17 §25.6, `𝒩_τ(A) ≤ a₀`, to the first estimate of (25.17)**: if `G`
satisfies the first estimate of (25.17) at rate `t > 0` with constant `C`, then at the rate
`τ = t/2`, under the counting condition at `τ`, the block Schur norm of `A = S⁻¹ G S⁻¹` (the bonds
grouped by the cells of their base sites, the layer distance of the corners) is at most
`C e^{2 d t} κ_τ`, `κ_τ = layerSumConst d L τ`; with `C = 2/γ` this is
`a₀ = 2 e^{2 d t} κ_τ / γ`. -/
theorem blockSchurNorm_scale_inv_mul_scale_inv_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1))
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ}
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) :
    (blockSchurNorm (expWeight (t / 2) (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2) :=
  blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep (half_pos ht) (by linarith) hcond
    (by positivity)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    fun _ _ _ hz ↦ blockNorm_scale_inv_mul_scale_inv_le hgeom hC ht.le hG hz



omit [DecidableEq κ] in
/-- `(m²)⁻¹ (√(m^d))⁻¹ = √(W₁)`, `W₁ = levelBondWeight d L j 1 = (L^j)^{-d-4}`: the factor
`S_c⁻¹` of the orthonormal coarse coordinates. -/
theorem inv_sq_mul_inv_sqrt_pow_eq_sqrt_levelBondWeight (hL : 0 < L) (d j : ℕ) :
    (((L : ℝ) ^ j) ^ 2)⁻¹ * (√(((L : ℝ) ^ j) ^ d))⁻¹ = √(levelBondWeight d L j 1) := by
  have hm : 0 < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) _
  rw [levelBondWeight, one_div, Real.sqrt_inv,
    show ((L : ℝ) ^ j) ^ (d + 4) = (((L : ℝ) ^ j) ^ 2) ^ 2 * ((L : ℝ) ^ j) ^ d by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv]

/-- **rs17 (14.15) in orthonormal coarse coordinates** (`Ĉ ≥ C_J⁻¹`, (25.18)): if
`‖b‖²_F ≤ C ⟨z, M z⟩` for every coarse field `b`, `‖b‖²_F = ∑ m^d ‖b‖²`, `z = m^{-2} b` (the form of
`sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec` for `M = Q G Qᴴ`), then
`‖v‖² ≤ C ⟨v, W₁^{1/2} M W₁^{1/2} v⟩` for every `v` in the orthonormal coordinates
`v = m^{d/2} b`. -/
theorem sum_norm_sq_le_re_lineCovariance_of_sum_mul_norm_sq_le (hL : 0 < L) {C : ℝ}
    (M : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (h : ∀ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼,
      ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 ≤
        C * re (star (fun r : LevelBond univ L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2) ⬝ᵥ
          (M *ᵥ fun r : LevelBond univ L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2)))
    (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    ∑ r, ‖v r‖ ^ 2 ≤ C * re (star v ⬝ᵥ ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * M *
      diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) *ᵥ v)) := by
  have hm (j : ℕ) : 0 < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) _
  set b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼 := euclideanField
    (fun r ↦ (((√(((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * v r) with hb
  have hz : (fun r : LevelBond univ L k Ω × κ ↦
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2) =
      fun r ↦ ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ) * v r := by
    funext r
    simp only [hb, euclideanField]
    rw [← mul_assoc, ← Complex.ofReal_mul,
      inv_sq_mul_inv_sqrt_pow_eq_sqrt_levelBondWeight hL]
  have hnorm : ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 =
      ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    have h0 : 0 < ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι := pow_pos (hm _) _
    simp only [hb, euclideanField]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt h0.le, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  have h' := h b
  rw [hnorm, hz] at h'
  have e := star_dotProduct_diagonal_mul_mul_diagonal_mulVec M
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1)) v v
  simp only [RCLike.ofReal_eq_complex_ofReal] at e
  rw [e]
  exact h'


/-- **rs17 (25.18), `Ĉ = Y A Y*`**: the normalised line covariance `Ĉ = S_c⁻¹ (Q G Q*) S_c⁻¹` (in
orthonormal coarse coordinates: `S_c⁻¹ = W₁^{1/2}`, `W₁ = levelBondWeight d L j 1`, on the
sum-normalised line sums `Q`) is `Y A Yᴴ`, `A = S⁻¹ G S⁻¹`, `Y = W₁^{1/2} Q S` the normalised line
mass of `blockSchurNorm_lineMass_le` at the coupling `1` read on the `1`-form coordinates of the
torus, for every `G`. -/
theorem lineCovariance_eq_lineMass_mul_mul_conjTranspose (hL : 0 < L) (o : List ι)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ) :
    diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val * G *
        ((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) =
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL x
  set w : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ :=
    fun r ↦ ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ) with hw
  set s : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ) with hs
  set Q := levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
  have hY : (diagonal w * Q *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
        id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      diagonal w * Q.submatrix id Subtype.val * diagonal (fun i ↦ (s i)⁻¹) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul, hs, Complex.ofReal_inv, inv_inv]
  have hstar : star w = w := funext fun r ↦ by simp [hw]
  rw [hY, mul_diagonal_inv_mul_conjTranspose_eq _ G (d := s)
    (fun i ↦ by simp [hs, (hℓ _).ne']) (fun i ↦ by simp [hs]), conjTranspose_mul,
    diagonal_conjTranspose, hstar]
  simp only [Matrix.mul_assoc]

/-- **rs17 (25.18), `𝒩_τ(Ĉ) ≤ y₀² a₀`** (here with `(y₀/2)²`): under the separation
`4 d L ≤ ϱ`, if the block Schur norm of `A = S⁻¹ G S⁻¹` at rate `τ ≥ 0` (the bonds grouped by the
cells of their base sites, the layer distance of the corners) is at most `N`, then the block
Schur norm of `Ĉ = S_c⁻¹ Q G Q* S_c⁻¹` at rate `τ`, the coarse bonds labelled by themselves with
the pseudometric `D(r(c), r(c'))` of their anchors (the labels of `blockSchurNorm_lineMass_le`),
is at most `(max(2 L^d, 4 d) e^{τ R_Q})² N`, `R_Q = 4 d L + 4`. -/
theorem blockSchurNorm_lineCovariance_le (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {τ N : ℝ} (hτ : 0 ≤ τ) (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (hA : (blockSchurNorm (expWeight τ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ N) :
    (blockSchurNorm (expWeight τ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val * G *
        ((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) : ℝ) ≤
      (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (τ * (4 * Fintype.card ι * L + 4))) ^ 2 * N := by
  have hL : 0 < L := hgeom.one_le
  rw [lineCovariance_eq_lineMass_mul_mul_conjTranspose hL o G]
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
    layerDist 𝕋 (L : ℝ) k Ω
      (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
      (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v) with hD
  have hw : ∀ i j k, expWeight τ D i k ≤ expWeight τ D i j * expWeight τ D j k :=
    expWeight_le_mul hτ fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  have hsymm : ∀ y y', expWeight τ D y y' = expWeight τ D y' y := fun y y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, hD]
      simp only
      rw [layerDist_comm (Nat.cast_nonneg L)])
  have h2 := l2_blockSchurNorm_mul_mul_conjTranspose_le hw hsymm
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)))
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective (expWeight τ D)
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
    (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))).trans
    (blockSchurNorm_lineMass_le o hgeom hϱ hsep
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) zero_le_one hτ (S := univ) (κ := κ))
  rw [Real.sqrt_one, one_mul] at hY
  have hA' := (l2_blockSchurNorm_comp_le_of_injective Sum.inl_injective (expWeight τ D)
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
    (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)))).trans hA
  refine (NNReal.coe_le_coe.2 h2).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_pow]
  exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hY 2) hA' (NNReal.coe_nonneg _)
    (by positivity)


/-- **rs17 (25.19)–(25.20) at one geometry**: for a matrix `B` on the coarse bonds of the levels
with `‖v‖² ≤ C_J Re ⟨v, B v⟩`, `C_J > 0`, whose block Schur norm at rate `τ > 0` (the coarse bonds
labelled by themselves with the pseudometric `D(r(c), r(c'))` of sites `r(c)`, the corners with
`D`, as in `blockSchurNorm_lineMass_le` for `r` the anchors) is at most `c₀`, the colour blocks of
`B⁻¹` satisfy `|B⁻¹(c, c')| ≤ 2 C_J e^{-t_C D(r(c), r(c'))}`,
`t_C = min (τ/2) (τ / (8 C_J (1 + c₀)))`. -/
theorem blockNorm_inv_le_of_blockSchurNorm_anchor_le {CJ τ c₀ : ℝ} (hCJ : 0 < CJ) (hτ : 0 < τ)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    {B : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ}
    (hB : ∀ v, ∑ r, ‖v r‖ ^ 2 ≤ CJ * re (star v ⬝ᵥ (B *ᵥ v)))
    (hN : (blockSchurNorm (expWeight τ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id r u) (Sum.elim id r v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) B : ℝ) ≤ c₀)
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    blockNorm Prod.fst Prod.fst B⁻¹ c c' ≤
      2 * CJ * Real.exp (-(min (τ / 2) (τ / (8 * CJ * (1 + c₀))) *
        layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hN' := (l2_blockSchurNorm_le_of_injective Sum.inr_injective (expWeight τ
    fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
      layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id r u) (Sum.elim id r v)) Prod.fst Prod.fst B).trans hN
  exact l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_le
    (D := fun c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))
    (fun _ _ ↦ layerDist_nonneg hL0 _ _) (fun _ ↦ layerDist_self hL0 _)
    (fun _ _ _ ↦ layerDist_triangle torus_connected hL0 _ _ _)
    (fun _ _ ↦ layerDist_comm hL0 _ _) hCJ hB hτ hN' c c'

end Fixed

section Count

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

omit [Fintype κ] [DecidableEq κ] in
/-- **The anchor of a bond of the levels is a corner** of its layer. -/
theorem layerCorner_anchor_of_isLevelBond (hgeom : IsMultiscaleGeometry L k Ω) {j : ℕ}
    (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) :
    layerCorner L k Ω (if layer k Ω y = j then y
        else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      if layer k Ω y = j then y else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  rw [layerCorner, (layer_anchor_of_isLevelBond hgeom hjk hb).1]
  split_ifs
  · exact hb.1
  · rw [blockCorner_add_pow_smul_single hgeom.one_le hLn, hb.1]

omit [Fintype κ] [DecidableEq κ] in
/-- **At most `2 d` bonds of the levels share an anchor**: the anchor determines the level, and
the direction and the side of the anchor determine the bond. -/
theorem card_filter_anchor_eq_le (hgeom : IsMultiscaleGeometry L k Ω) (z : ι → ZMod n) :
    (univ.filter fun c : LevelBond S L k Ω ↦ (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) = z).card ≤
      2 * Fintype.card ι := by
  have hj (c : LevelBond S L k Ω) : layer k Ω (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) = c.1.1.1 :=
    (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2).1
  have hinj : Set.InjOn (fun c : LevelBond S L k Ω ↦
      (c.1.2, decide (layer k Ω c.1.1.2 = c.1.1.1)))
      (univ.filter fun c : LevelBond S L k Ω ↦ (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) = z) := by
    intro c hc c' hc' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    simp only [Prod.mk.injEq] at he
    have hjj : (c.1.1.1 : ℕ) = c'.1.1.1 := by rw [← hj c, ← hj c', hc, hc']
    have hjj' : c.1.1.1 = c'.1.1.1 := Fin.ext hjj
    have hμ := he.1
    refine Subtype.ext (Prod.ext (Prod.ext hjj' ?_) hμ)
    by_cases h : layer k Ω c.1.1.2 = c.1.1.1
    · have h' : layer k Ω c'.1.1.2 = c'.1.1.1 := by
        have := he.2
        simp only [h, decide_true] at this
        exact of_decide_eq_true this.symm
      rw [ite_eq_left h] at hc
      rw [ite_eq_left h'] at hc'
      rw [hc, hc']
    · have h' : ¬ layer k Ω c'.1.1.2 = c'.1.1.1 := by
        have := he.2
        simp only [h, decide_false] at this
        exact of_decide_eq_false this.symm
      rw [ite_eq_right h] at hc
      rw [ite_eq_right h'] at hc'
      have := hc.trans hc'.symm
      rw [hjj, hμ] at this
      exact add_right_cancel this
  calc _ ≤ (univ : Finset (ι × Bool)).card := card_le_card_of_injOn _ (fun _ _ ↦ mem_univ _) hinj
    _ = 2 * Fintype.card ι := by
      rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

end Count

section Decay

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [Fintype κ] [DecidableEq κ] in
/-- **The counting over the coarse bonds** (rs17 (25.22); §27.3, "count row labels at rate
`r_H/2`"): for labels `r` of the coarse bonds in the corners with at most `2 d` bonds per corner
and the counting condition at `σ > 0`, `∑_u e^{-σ D(x, r(u))} ≤ 2 d κ_σ`. -/
theorem sum_exp_neg_layerDist_anchor_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (hr : ∀ c, layerCorner L k Ω (r c) = r c)
    (hfib : ∀ z, (univ.filter fun c ↦ r c = z).card ≤ 2 * Fintype.card ι) (x : ι → ZMod n) :
    ∑ u, Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r u))) ≤
      2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ := by
  calc ∑ u, Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r u)))
      = ∑ z ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y),
          ∑ u ∈ univ.filter (fun c ↦ r c = z), Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x z)) := by
        rw [← sum_fiberwise_of_maps_to (g := r)
          (t := univ.filter (fun y ↦ layerCorner L k Ω y = y))
          (fun c _ ↦ mem_filter.2 ⟨mem_univ _, hr c⟩)]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c hc ↦ ?_
        rw [(mem_filter.1 hc).2]
    _ ≤ ∑ z ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y),
          2 * Fintype.card ι * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x z)) :=
        sum_le_sum fun z _ ↦ by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib z) (Real.exp_pos _).le
    _ = 2 * Fintype.card ι * ∑ z ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y),
          Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x z)) := (mul_sum _ _ _).symm
    _ ≤ 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hσ le_rfl
          hcond x) (by positivity)

/-- **The counting step of rs17 (25.22)**: if the colour blocks of `B` decay as
`|B|(c, c') ≤ K e^{-ρ D(r(c), r(c'))}` for a label map `r` of the coarse bonds into the corners
with at most `2 d` bonds per corner, then for `2 σ ≤ ρ` and the counting condition at `σ`, the block
Schur norm of `B` at rate `σ` (labels `r`, the corners with `D`) is at most `2 d K κ_σ`,
`κ_σ = layerSumConst d L σ`. -/
theorem blockSchurNorm_le_of_blockNorm_anchor_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ ρ K : ℝ} (hσ : 0 < σ) (hρ : 2 * σ ≤ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (hK : 0 ≤ K)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (hr : ∀ c, layerCorner L k Ω (r c) = r c)
    (hfib : ∀ z, (univ.filter fun c ↦ r c = z).card ≤ 2 * Fintype.card ι)
    {B : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ}
    (hB : ∀ c c', blockNorm Prod.fst Prod.fst B c c' ≤
      K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')))) :
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id r u) (Sum.elim id r v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) B : ℝ) ≤
      2 * Fintype.card ι * K * layerSumConst (Fintype.card ι) L σ := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hκ := layerSumConst_nonneg (Fintype.card ι) L σ
  refine (l2_blockSchurNorm_comp_le_of_injective Sum.inr_injective (expWeight σ
    fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
      layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id r u) (Sum.elim id r v)) Prod.fst Prod.fst B).trans ?_
  have hsum (x : ι → ZMod n) : ∑ c', Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c'))) ≤
      2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ :=
    sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep hσ hcond r hr hfib x
  have hterm (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
      (expWeight σ (fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
          layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id r u) (Sum.elim id r v)) (Sum.inr c)
          (Sum.inr c') : ℝ) * blockNorm Prod.fst Prod.fst B c c' ≤
        K * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) := by
    rw [coe_expWeight]
    simp only [Sum.elim_inr]
    have hD := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) hL0 (r c) (r c')
    calc Real.exp (σ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')) * blockNorm Prod.fst Prod.fst B c c'
        ≤ Real.exp (σ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')) *
            (K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')))) :=
          mul_le_mul_of_nonneg_left (hB c c') (Real.exp_pos _).le
      _ = K * Real.exp (-((ρ - σ) * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) := by
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
      _ ≤ K * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_right (by linarith) hD))) hK
  refine l2_blockSchurNorm_le_of_sum_mul_le (by positivity) (fun c ↦ ?_) fun c' ↦ ?_
  · refine (sum_le_sum fun c' _ ↦ hterm c c').trans ?_
    rw [← mul_sum]
    calc K * ∑ c', Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')))
        ≤ K * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ) :=
          mul_le_mul_of_nonneg_left (hsum (r c)) hK
      _ = _ := by ring
  · refine (sum_le_sum fun c _ ↦ hterm c c').trans ?_
    rw [← mul_sum]
    calc K * ∑ c, Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')))
        = K * ∑ c, Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω (r c') (r c))) := by
          simp only [layerDist_comm hL0 (r _) (r c')]
      _ ≤ K * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ) :=
          mul_le_mul_of_nonneg_left (hsum (r c')) hK
      _ = _ := by ring

/-- **rs17 (25.23), `S⁻¹ H S_c = A Y* Ĉ⁻¹`**: for every `G` on the `1`-form coordinates of the
torus, the constrained minimiser `H = G Q* (Q G Q*)⁻¹` of the sum-normalised line sums, scaled to
`S⁻¹ H W₁^{-1/2}` (rs17's `S⁻¹ H S_c` in orthonormal coarse coordinates), is `A Yᴴ Ĉ⁻¹` with
`A = S⁻¹ G S⁻¹`, `Y` the normalised line mass at coupling `1` and
`Ĉ = W₁^{1/2} (Q G Q*) W₁^{1/2}`. -/
theorem scale_inv_mul_constrainedMinimizer_mul_eq (hL : 0 < L) (o : List ι)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ) :
    (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        constrainedMinimizer G ((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) =
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) *
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val * G *
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL x
  have hW (j : ℕ) : 0 < √(levelBondWeight (Fintype.card ι) L j 1) :=
    Real.sqrt_pos.2 (by unfold levelBondWeight; exact div_pos one_pos (pow_pos (pow_pos
      (by exact_mod_cast hL) _) _))
  have hY : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul]
  have h := diagonal_inv_mul_constrainedMinimizer_mul_diagonal_inv (𝕜 := ℂ) G
    ((levelLineSumMatrix univ o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)
    (a := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerScale L k Ω i.1.1.1)
    (b := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))
    (fun i ↦ (hℓ _).ne') (fun r ↦ (hW _).ne')
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_inv] at h
  rw [hY, h]

/-- **`X Y* Z` in the block Schur algebra** (the products of rs17 (25.23) and (25.26)): under the
separation `4 d L ≤ ϱ`, if `𝒩_σ(X) ≤ N_X` (the rows of `X` labelled by the corners `q`, the bonds
grouped by the cells of their base sites) and `𝒩_σ(Z) ≤ N_Z` (the coarse bonds labelled by
themselves with the pseudometric of their anchors), `σ ≥ 0`, then
`𝒩_σ(X Y* Z) ≤ N_X max(2 L^d, 4 d) e^{σ R_Q} N_Z`, `Y` the normalised line mass at coupling `1`
(`blockSchurNorm_lineMass_le`). -/
theorem blockSchurNorm_mul_lineMass_conjTranspose_mul_le {m : Type*} [Fintype m]
    (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ NX NZ : ℝ} (hσ : 0 ≤ σ) (q : m → ι → ZMod n)
    (X : Matrix m (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    (Z : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hX : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω)) q
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) X : ℝ) ≤ NX)
    (hZ : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Z : ℝ) ≤ NZ) :
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun x : m ↦ (Sum.inl (q x) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (X * ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
        Z) : ℝ) ≤
      NX * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NZ := by
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
    layerDist 𝕋 (L : ℝ) k Ω
      (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
      (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v) with hD
  have hw : ∀ i j k, expWeight σ D i k ≤ expWeight σ D i j * expWeight σ D j k :=
    expWeight_le_mul hσ fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  have hsymm : (fun y y' ↦ expWeight σ D y' y) = expWeight σ D := funext fun y ↦ funext fun y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, hD]
      simp only
      rw [layerDist_comm (Nat.cast_nonneg L)])
  set qX := fun x : m ↦ (Sum.inl (q x) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)
  set qc := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)
  set pr := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)
  set Yf := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
    levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYf
  set Ym := Yf.submatrix id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) with hYm
  have h1 := l2_blockSchurNorm_mul_le hw qX pr pr (X * Ymᴴ) Z
  have h2 := l2_blockSchurNorm_mul_le hw qX qc pr X Ymᴴ
  have h3 := l2_blockSchurNorm_conjTranspose (w := expWeight σ D) pr qc Ym
  rw [hsymm] at h3
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective (expWeight σ D) pr
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Yf).trans
    (blockSchurNorm_lineMass_le o hgeom hϱ hsep
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) zero_le_one hσ (S := univ) (κ := κ))
  rw [Real.sqrt_one, one_mul] at hY
  have hX' := (l2_blockSchurNorm_comp_le_of_injective Sum.inl_injective (expWeight σ D) q
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) X).trans hX
  have hNX : 0 ≤ NX := (NNReal.coe_nonneg _).trans hX'
  refine (NNReal.coe_le_coe.2 (h1.trans (mul_le_mul_of_nonneg_right h2 zero_le))).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_mul, h3]
  exact mul_le_mul (mul_le_mul hX' hY (NNReal.coe_nonneg _) hNX) hZ (NNReal.coe_nonneg _)
    (by positivity)

/-- **rs17 (25.25), first bound, at one geometry**: under the separation `4 d L ≤ ϱ`, if
`𝒩_σ(A) ≤ N_A` (the bonds grouped by the cells of their base sites) and `𝒩_σ(Ĉ⁻¹) ≤ N_C` (the
coarse bonds labelled by themselves with the pseudometric of their anchors), `σ ≥ 0`, then
`𝒩_σ(S⁻¹ H S_c) ≤ N_A max(2 L^d, 4 d) e^{σ R_Q} N_C`; with `N_A = a₀`, `N_C = c_I` this is
`h₀ = a₀ y₀ c_I` (here with `y₀ / 2`). -/
theorem blockSchurNorm_scale_inv_mul_constrainedMinimizer_le (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ NA NC : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (hA : (blockSchurNorm (expWeight σ (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * G *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤ NA)
    (hC : (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val * G *
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤ NC) :
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        constrainedMinimizer G ((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      NA * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (σ * (4 * Fintype.card ι * L + 4))) * NC := by
  rw [scale_inv_mul_constrainedMinimizer_mul_eq hgeom.one_le o G]
  exact blockSchurNorm_mul_lineMass_conjTranspose_mul_le o hgeom hϱ hsep hσ
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1) _ _ hA hC

/-- **Reduction of rs17 (25.21) to (25.20)**: if the colour blocks of `Ĉ⁻¹`,
`Ĉ = W₁^{1/2} M W₁^{1/2}`, decay as `K e^{-ρ D(r(c), r(c'))}`, then the colour blocks of
`m M⁻¹ m`, `m_c = L^{j(c)}`, are at most `K m_c^{-1-d/2} m_{c'}^{-1-d/2} e^{-ρ D(r(c), r(c'))}`. For
the line covariance `M = Q G Qᴴ` of the sum-normalised line sums (orthonormal line sums
`m^{-d/2-1} Q`, rs17 §25.3), `m M⁻¹ m = m^{-d/2} (Q_on G Q_on*)⁻¹ m^{-d/2}` is rs17's physical
mean-density kernel of `(Q G Q*)⁻¹`. -/
theorem blockNorm_scale_mul_inv_mul_scale_le (hL : 0 < L)
    (M : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n) {K ρ : ℝ}
    (hC : ∀ c c', blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * M *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c c' ≤
      K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))))
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M⁻¹ *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
      K * ((L : ℝ) ^ (c.1.1.1 : ℕ) * √(((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι))⁻¹ *
        ((L : ℝ) ^ (c'.1.1.1 : ℕ) * √(((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι))⁻¹ *
        Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) := by
  have hm (j : ℕ) : 0 < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) _
  set w : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ :=
    fun r ↦ √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) with hw
  set s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ :=
    fun r ↦ ((L : ℝ) ^ (r.1.1.1.1 : ℕ) * √(((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι))⁻¹ with hs
  have hw0 (r) : w r ≠ 0 := by
    rw [hw]
    refine (Real.sqrt_pos.2 ?_).ne'
    unfold levelBondWeight
    exact div_pos one_pos (pow_pos (hm _) _)
  -- `m w = m^{-1-d/2}`
  have hmw (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) :
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) * w r = s r := by
    simp only [hw, hs]
    rw [← inv_sq_mul_inv_sqrt_pow_eq_sqrt_levelBondWeight hL]
    have h1 := (hm (r.1.1.1.1 : ℕ)).ne'
    have h2 : √(((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι) ≠ 0 :=
      (Real.sqrt_pos.2 (pow_pos (hm _) _)).ne'
    field_simp
  have hinv : (diagonal (fun r ↦ ((w r : ℝ) : ℂ)) * M * diagonal (fun r ↦ ((w r : ℝ) : ℂ)))⁻¹ =
      diagonal (fun r ↦ (((w r)⁻¹ : ℝ) : ℂ)) * M⁻¹ * diagonal (fun r ↦ (((w r)⁻¹ : ℝ) : ℂ)) := by
    have hd : (diagonal (fun r ↦ ((w r : ℝ) : ℂ)))⁻¹ = diagonal (fun r ↦ (((w r)⁻¹ : ℝ) : ℂ)) :=
      inv_eq_right_inv (by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        exact congrArg diagonal (funext fun r ↦ by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hw0 r), Complex.ofReal_one]))
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hd, Matrix.mul_assoc]
  have heq : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M⁻¹ *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) =
      diagonal (fun r ↦ ((s r : ℝ) : ℂ)) *
        (diagonal (fun r ↦ ((w r : ℝ) : ℂ)) * M * diagonal (fun r ↦ ((w r : ℝ) : ℂ)))⁻¹ *
        diagonal (fun r ↦ ((s r : ℝ) : ℂ)) := by
    rw [hinv]
    have e1 : diagonal (fun r ↦ ((s r : ℝ) : ℂ)) * diagonal (fun r ↦ (((w r)⁻¹ : ℝ) : ℂ)) =
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun r ↦ by
        rw [← Complex.ofReal_mul, ← hmw r, mul_assoc, mul_inv_cancel₀ (hw0 r), mul_one])
    have hcomm : diagonal (fun r ↦ ((s r : ℝ) : ℂ)) * diagonal (fun r ↦ (((w r)⁻¹ : ℝ) : ℂ)) =
        diagonal (fun r ↦ (((w r)⁻¹ : ℝ) : ℂ)) * diagonal (fun r ↦ ((s r : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun r ↦ mul_comm _ _)
    rw [← e1]
    nth_rw 2 [hcomm]
    simp only [Matrix.mul_assoc]
  have hs0 (r) : 0 ≤ s r := by rw [hs]; positivity
  rw [heq]
  have hsc : ∀ a : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ, ∀ c₀, a.1 = c₀ →
      ‖((s a : ℝ) : ℂ)‖ ≤
        ((L : ℝ) ^ (c₀.1.1.1 : ℕ) * √(((L : ℝ) ^ (c₀.1.1.1 : ℕ)) ^ Fintype.card ι))⁻¹ :=
    fun a c₀ ha ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hs0 a), hs, ← ha]
  have h1 := l2_blockNorm_mul_diagonal_le (p := Prod.fst) (q := Prod.fst) (y := c) (y' := c')
    (diagonal (fun r ↦ ((s r : ℝ) : ℂ)) *
      (diagonal (fun r ↦ ((w r : ℝ) : ℂ)) * M * diagonal (fun r ↦ ((w r : ℝ) : ℂ)))⁻¹)
    (by positivity) fun b hb ↦ hsc b c' hb
  have h2 := l2_blockNorm_diagonal_mul_le (p := Prod.fst) (q := Prod.fst) (y := c) (y' := c')
    (diagonal (fun r ↦ ((w r : ℝ) : ℂ)) * M * diagonal (fun r ↦ ((w r : ℝ) : ℂ)))⁻¹
    (by positivity) fun a ha ↦ hsc a c ha
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hC c c')
    (by positivity))) (by positivity)).trans (le_of_eq ?_))
  ring

/-- **rs17 (25.21) in the CMP96 ratio form, at one geometry**: under the separation `ϱ > 1`,
`θ = log L / (ϱ - 1)`, for labels `r(c)` of the coarse bonds with scale `ℓ(r(c)) = m_c = L^{j(c)}`
(the anchors, `layer_anchor_of_isLevelBond`), if the colour blocks of `Ĉ⁻¹`,
`Ĉ = W₁^{1/2} M W₁^{1/2}`, decay as `K e^{-ρ D(r(c), r(c'))}` and `|1 - d/2| θ ≤ ρ / 2`, then the
colour blocks of the mean-density kernel `m M⁻¹ m` are at most
`K L^{|1 - d/2|} m_c⁻² m_{c'}^{-d} e^{-(ρ/2) D(r(c), r(c'))}`: the ratio `(m_c / m_{c'})^{1 - d/2}`
of `blockNorm_scale_mul_inv_mul_scale_le` is transferred by the scales at layer distance `D`
(`layerScale_le_mul_exp_layerDist`, rs17 §3). -/
theorem blockNorm_scale_mul_inv_mul_scale_le_ratio (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (M : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (hr : ∀ c, layerScale L k Ω (r c) = (L : ℝ) ^ (c.1.1.1 : ℕ)) {K ρ : ℝ}
    (hθ : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ ρ / 2)
    (hC : ∀ c c', blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * M *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c c' ≤
      K * Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))))
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M⁻¹ *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
      K * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
        (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(ρ / 2 * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC c c))
    (Real.exp_pos _)
  have ha := pow_pos hL0 (c.1.1.1 : ℕ)
  have hb := pow_pos hL0 (c'.1.1.1 : ℕ)
  have hab : (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ L * Real.exp (Real.log L / (ϱ - 1) *
      layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')) * (L : ℝ) ^ (c'.1.1.1 : ℕ) := by
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep (r c') (r c)
    rw [hr, hr, layerDist_comm (Nat.cast_nonneg L)] at h
    exact h.trans_eq (by ring)
  have hba : (L : ℝ) ^ (c'.1.1.1 : ℕ) ≤ L * Real.exp (Real.log L / (ϱ - 1) *
      layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep (r c) (r c')
    rw [hr, hr] at h
    exact h.trans_eq (by ring)
  have hratio := Real.div_rpow_le_rpow_abs ha hb hab hba (1 - (Fintype.card ι : ℝ) / 2)
  rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul] at hratio
  refine (blockNorm_scale_mul_inv_mul_scale_le hgeom.one_le M r hC c c').trans ?_
  rw [mul_assoc K, Real.inv_mul_sqrt_pow_mul_inv_mul_sqrt_pow_eq ha hb]
  set D := layerDist 𝕋 (L : ℝ) k Ω (r c) (r c') with hD
  set θ := Real.log L / (ϱ - 1) with hθdef
  set e := 1 - (Fintype.card ι : ℝ) / 2 with he
  have hD0 : 0 ≤ D := layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hexp : Real.exp (θ * D * |e|) * Real.exp (-(ρ * D)) ≤ Real.exp (-(ρ / 2 * D)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : |e| * θ * D ≤ ρ / 2 * D := mul_le_mul_of_nonneg_right hθ hD0
    linarith only [this]
  have hLe := Real.rpow_nonneg hL0.le |e|
  calc K * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) ^ (c.1.1.1 : ℕ) / (L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ e) * Real.exp (-(ρ * D))
      ≤ K * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) ^ |e| * Real.exp (θ * D * |e|))) * Real.exp (-(ρ * D)) := by
        gcongr
    _ = K * (L : ℝ) ^ |e| * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
        (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        (Real.exp (θ * D * |e|) * Real.exp (-(ρ * D))) := by ring
    _ ≤ _ := by gcongr
end Decay

section Uniform

universe u

variable [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **rs17 (25.18)–(25.20): the inverse of the normalised line covariance decays exponentially**,
uniformly in the volume, the depth and the domains. For `L ≥ 2` and `a > 0` there are `γ > 0`
((19.4), `γ = (2 (K + 1))⁻¹`) and the constants `c_g, c_K, λ, λ_K, ϱ₀` of (25.1) such that, under
the hypotheses of `exists_norm_inv_multiscaleOneFormOperator_endpoint_le` ((25.17); the rate `t`
below the four bounds of (25.13), here `t > 0`) and the counting condition at the rate `τ = t/2`,
with `G = T⁻¹`, `T = multiscaleOneFormOperator univ L k Ω 1 Q' Q a`, `A = S⁻¹ G S⁻¹`,
`Ĉ = S_c⁻¹ (Q G Q*) S_c⁻¹` (orthonormal coarse coordinates), `a₀ = 2 e^{2 d t} κ_τ / γ`,
`y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`, `c₀' = y₀² a₀`, `C_J = 4 K_d + a` and
`t_C = min (τ/2) (τ / (8 C_J (1 + c₀')))`: `𝒩_τ(A) ≤ a₀`, `‖v‖² ≤ C_J ⟨v, Ĉ v⟩` and
`𝒩_τ(Ĉ) ≤ c₀'` (25.18), and `|Ĉ⁻¹(c, c')| ≤ 2 C_J e^{-t_C D(r(c), r(c'))}` ((25.19)–(25.20)),
`r(c)` the anchor of the coarse bond `c` (its end block of the level of `c`) and `Ĉ⁻¹(c, c')` the
colour block; and, at the same witnesses, the second estimate of (25.17),
`|⟨J, ∇ G f⟩| ≤ (2 b_t / √γ) e^{-D₀} ‖J‖ ‖S f‖` (`∇` the componentwise first differences, `b_t` of
(25.15), `exists_norm_inv_multiscaleOneFormOperator_endpoint_le`), which the curl bounds of (25.26)
compose with the bounds above.
**Constants are colour-free** (rs17): they are those of the one-colour instance (`κ = Unit`) at
the cell sums, for every nonempty colour type `κ` and every averaging `Q'` with the kernel of the
cell sums: `T` reads `Q'` only through that kernel (`multiscaleOneFormOperator_eq_of_ker`), and
`A`, `Ĉ`, `Ĉ⁻¹` and `∇ G` are `X ⊗ₖ 1_κ` with the one-colour `X`
(`exists_lineCovariance_one_kronecker`, `gradMatrix_one_submatrix_eq_kronecker_one`), so the block
norms, the coercivity and the pairing transfer from one colour
(`Matrix.blockSchurNorm_eq_of_submatrix_eq_kronecker_one`,
`Matrix.sum_norm_sq_le_re_star_dotProduct_mulVec_of_kronecker`,
`Matrix.norm_star_dotProduct_mulVec_le_of_kronecker`). -/
theorem exists_blockNorm_inv_lineCovariance_le [Nonempty ι] {L : ℕ} (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
    (blockSchurNorm (expWeight (t / 2) (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2) ∧
    (∀ v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ r, ‖v r‖ ^ 2 ≤ (4 * oneFormLiftConst (Fintype.card ι) + a) * re (star v ⬝ᵥ
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
                Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) *ᵥ v))) ∧
    (blockSchurNorm (expWeight (t / 2) fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val)ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) : ℝ) ≤
      (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
        (2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2)) ∧
    (∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
                Subtype.val)ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c c' ≤
        2 * (4 * oneFormLiftConst (Fintype.card ι) + a) * Real.exp (-(min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
            (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
              (2 / γ * Real.exp (2 * Fintype.card ι * t) *
                layerSumConst (Fintype.card ι) L (t / 2))))) *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n))))) ∧
    ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f : BondOn univ κ → ℂ)
      (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ
        ((multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *ᵥ f))‖ ≤
        2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  -- one instance of `DecidableEq ι`, that of the order (as in `MultiscaleColourFree`)
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₁, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_endpoint_le ι (one_le_two.trans hL) ha
  obtain ⟨ϱ₂, H2⟩ :=
    exists_sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec ι Unit hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 hτ ↦ ?_⟩
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by nlinarith
  -- the one-colour instance: the cell sums at the coupling `a`
  have hγU : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQU : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hKU := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom ha.le hγU hQU univ)
  have hE := H ν ϱ hν hνl hνK ((le_max_left _ _).trans hϱ) hθ hcount hϱL n k Ω o hgeom ho ho'
    hsep Unit _ _ hγU hQU hKU (fun _ ↦ Iff.rfl) t ht.le ht1 htν ht2 ht3
  have hA := blockSchurNorm_scale_inv_mul_scale_inv_le hgeom hϱ1 hsep
    (by positivity : (0 : ℝ) ≤ 2 / γ) ht hτ fun F hF D₀ f g hf hg ↦ (hE F hF D₀).1 f g hf hg
  have hcoer := sum_norm_sq_le_re_lineCovariance_of_sum_mul_norm_sq_le hgeom.one_le _
    (H2 n k Ω o hgeom ho ho' h3 ϱ ((le_max_right _ _).trans hϱ) hsep _ _ hγU hQU hKU
      (fun _ ↦ Iff.rfl))
  have hC := blockSchurNorm_lineCovariance_le o hgeom hϱL hsep (half_pos ht).le _ hA
  set M := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) with hMdef
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hy : M * Real.exp (t / 2 * (4 * Fintype.card ι * L + 4)) ≤
      2 * M * Real.exp (ν * (4 * Fintype.card ι * L + 4)) := by
    have he : Real.exp (t / 2 * (4 * Fintype.card ι * L + 4)) ≤
        Real.exp (ν * (4 * Fintype.card ι * L + 4)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    nlinarith [Real.exp_pos (ν * (4 * Fintype.card ι * L + 4)),
      Real.exp_pos (t / 2 * (4 * Fintype.card ι * L + 4))]
  have ha₀ : 0 ≤ 2 / γ * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hC' := hC.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2) ha₀)
  have hCJ : 0 < 4 * oneFormLiftConst (Fintype.card ι) + a := by
    have := oneFormLiftConst_nonneg (Fintype.card ι)
    linarith
  have hdec := blockNorm_inv_le_of_blockSchurNorm_anchor_le hCJ (half_pos ht) _ hcoer hC'
  -- `T` of `Q'` is `T` of the cell sums, which is `T₀ ⊗ₖ 1_κ`
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγU hQa univ
  rw [multiscaleOneFormOperator_eq_of_ker hgeom hQ.supp hQa.supp univ (fun x _ ↦ mem_univ _)
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ) hKQ hBa
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hker]
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := Unit) univ o o a)
  have hs := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit) (p := fun y : (ι → ZMod n) × ι ↦
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (d := fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))
    (d' := fun i ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))
    (w := fun y ↦ (((layerScale L k Ω y.1.1)⁻¹ : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨X, hX, hX'⟩ := exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hs hG) hs
  have hm := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ))
    (eβ' := Equiv.refl (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit))
    (d := fun r ↦ ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))
    (d' := fun r ↦ ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))
    (w := fun r ↦ ((√(levelBondWeight (Fintype.card ι) L r.1.1.1 1) : ℝ) : ℂ)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
  have hĈ := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hm
    (exists_lineCovariance_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := Unit) univ
      o o a)) hm
  obtain ⟨Y, hY, hY'⟩ := hĈ
  obtain ⟨Z, hZ, hZ'⟩ := exists_kronecker_one_submatrix_inv ⟨Y, hY, hY'⟩
  obtain ⟨V, hV, hV'⟩ := exists_kronecker_one_submatrix_mul (exists_kronecker_one_of_eq
    (gradMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (gradMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit))) hG
  refine ⟨?_, sum_norm_sq_le_re_star_dotProduct_mulVec_of_kronecker hY hY' hcoer, ?_,
    fun c c' ↦ ?_, fun F hF D₀ f J hf hJ ↦ ?_⟩
  · rw [blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX
      (P := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (p := fun y ↦ layerCorner L k Ω y.1.1) (q := fun y ↦ layerCorner L k Ω y.1.1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    rwa [blockSchurNorm_eq_of_submatrix_eq_kronecker_one hX'
      (P := fun i : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ layerCorner L k Ω i.1.1.1)
      (Q := fun i : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ layerCorner L k Ω i.1.1.1)
      (p := fun y ↦ layerCorner L k Ω y.1.1) (q := fun y ↦ layerCorner L k Ω y.1.1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)] at hA
  · rw [blockSchurNorm_eq_of_submatrix_eq_kronecker_one hY
      (P := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (Q := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) (p := Sum.inr) (q := Sum.inr)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    rwa [blockSchurNorm_eq_of_submatrix_eq_kronecker_one hY'
      (P := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (Q := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) (p := Sum.inr) (q := Sum.inr)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)] at hC'
  · rw [blockNorm_eq_of_submatrix_eq_kronecker_one hZ (P := Prod.fst) (Q := Prod.fst) (p := id)
      (q := id) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    have hb := hdec c c'
    rwa [blockNorm_eq_of_submatrix_eq_kronecker_one hZ' (P := Prod.fst) (Q := Prod.fst) (p := id)
      (q := id) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)] at hb
  · rw [mulVec_mulVec, show ∑ r, ‖J r‖ ^ 2 = ∑ r, 1 * ‖J r‖ ^ 2 by simp only [one_mul]]
    refine norm_star_dotProduct_mulVec_le_of_kronecker hV hV'
      (Pα := fun r ↦ D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1)
      (Pα' := fun r ↦ D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1)
      (Pβ := fun i ↦ i.1.1.1 ∈ F) (Pβ' := fun i ↦ i.1.1.1 ∈ F) (fun _ _ _ h ↦ h)
      (fun _ _ _ h ↦ h) (V := fun _ ↦ 1) (V' := fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
      (W := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2)
      (W' := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2) (fun _ _ _ ↦ rfl) (fun _ ↦ sq_nonneg _)
      (by exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (add_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos 1).le) ht.le)
          (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
      (fun J₀ f₀ hJ₀ hf₀ ↦ ?_) J f hJ hf
    rw [← mulVec_mulVec]
    simpa only [one_mul] using (hE F hF D₀).2.1 f₀ J₀ hf₀ hJ₀

variable (ι) in
/-- **rs17 (25.22) and (25.25), first bound: the coarse inverse and the constrained minimiser in
the block Schur algebra**, uniformly in the volume, the depth and the domains. Under the
hypotheses of `exists_blockNorm_inv_lineCovariance_le`, for every rate `σ > 0` with `2 σ ≤ t_C`
(rs17: `σ = t_C / 2`) and the counting condition at `σ`, with `c_I = 4 d C_J κ_σ` and
`h₀ = a₀ y₀ c_I`: `𝒩_σ(Ĉ⁻¹) ≤ c_I` (the coarse bonds labelled by themselves with the pseudometric
of their anchors; the factor `2 d` counts the bonds with one anchor) and `𝒩_σ(S⁻¹ H S_c) ≤ h₀`
for the constrained minimiser `H = G Q* (Q G Q*)⁻¹` (`Matrix.constrainedMinimizer`) in orthonormal
coarse coordinates, `S⁻¹ H S_c = A Y* Ĉ⁻¹` (25.23). The constants are colour-free (those of
(25.18)–(25.20)). -/
theorem exists_blockSchurNorm_constrainedMinimizer_le [Nonempty ι] {L : ℕ} (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
    ∀ σ : ℝ, 0 < σ →
      2 * σ ≤ min (t / 2 / 2) (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
        (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
          (2 / γ * Real.exp (2 * Fintype.card ι * t) *
            layerSumConst (Fintype.card ι) L (t / 2))))) →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val *
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val)ᴴ) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ : ℝ) ≤
      4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
        layerSumConst (Fintype.card ι) L σ ∧
    (blockSchurNorm (expWeight σ fun u v : (ι → ZMod n) ⊕ LevelBond univ L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
        constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1))⁻¹ : ℝ) : ℂ))) : ℝ) ≤
      (2 / γ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (t / 2)) *
        (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) *
        (4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          layerSumConst (Fintype.card ι) L σ) := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_blockNorm_inv_lineCovariance_le ι hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 hτ σ hσ hσt hσc ↦ ?_⟩
  obtain ⟨hA, -, -, hdec, -⟩ := H ν ϱ hν hνl hνK hϱ hθ hcount hϱL n k Ω o hgeom ho ho' h3 hsep κ Q'
    γ' hγ' hQ hKQ hker t ht ht1 htν ht2 ht3 hτ
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by nlinarith
  have hCJ : 0 < (4 * oneFormLiftConst (Fintype.card ι) + a) := by
    have := oneFormLiftConst_nonneg (Fintype.card ι)
    linarith
  have hCinv := blockSchurNorm_le_of_blockNorm_anchor_le hgeom hϱ1 hsep hσ hσt hσc
    (by positivity : (0 : ℝ) ≤ 2 * (4 * oneFormLiftConst (Fintype.card ι) + a))
    (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
    (fun z ↦ card_filter_anchor_eq_le hgeom z) hdec
  have hCinv' := hCinv.trans_eq (by ring :
    2 * (Fintype.card ι : ℝ) * (2 * (4 * oneFormLiftConst (Fintype.card ι) + a)) *
        layerSumConst (Fintype.card ι) L σ =
      4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
        layerSumConst (Fintype.card ι) L σ)
  have hσ2 : σ ≤ t / 2 := by
    have := hσt.trans (min_le_left _ _)
    linarith
  have hA' := (l2_blockSchurNorm_expWeight_mono
    (fun _ _ ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _) hσ2 _ _ _).trans hA
  have hH := blockSchurNorm_scale_inv_mul_constrainedMinimizer_le o hgeom hϱL hsep hσ.le _ hA'
    hCinv'
  refine ⟨hCinv', hH.trans ?_⟩
  have hM : (0 : ℝ) ≤ ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have he : Real.exp (σ * (4 * Fintype.card ι * L + 4)) ≤
      Real.exp (ν * (4 * Fintype.card ι * L + 4)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have ha₀ : 0 ≤ 2 / γ * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hcI : 0 ≤ 4 * Fintype.card ι * (4 * oneFormLiftConst (Fintype.card ι) + a) *
      layerSumConst (Fintype.card ι) L σ :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha₀) hcI
  nlinarith [Real.exp_pos (σ * (4 * Fintype.card ι * L + 4))]

variable (ι) in
/-- **rs17 (25.21) in the CMP96 ratio form**, uniformly in the volume, the depth and the domains:
under the hypotheses of `exists_blockNorm_inv_lineCovariance_le` and the separation
`|1 - d/2| θ ≤ t_C / 2`, `θ = log L / (ϱ - 1)`, `t_C` of (25.19), the colour blocks of the
mean-density kernel `m (Q G Q*)⁻¹ m` of the line covariance (`m_c = L^{j(c)}`) are at most
`2 C_J L^{|1 - d/2|} m_c⁻² m_{c'}^{-d} e^{-(t_C/2) D(r(c), r(c'))}`, `r(c)` the anchor of `c`. The
constants are colour-free (those of (25.18)–(25.20)). -/
theorem exists_blockNorm_scale_mul_inv_lineCovariance_mul_scale_le [Nonempty ι]
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (t / 2 / 2) (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2 →
    ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
                Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
          (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(min (t / 2 / 2) (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
            (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
              (2 / γ * Real.exp (2 * Fintype.card ι * t) *
                layerSumConst (Fintype.card ι) L (t / 2))))) / 2 *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
              (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
                else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))) := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_blockNorm_inv_lineCovariance_le ι hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 hτ hθC c c' ↦ ?_⟩
  obtain ⟨-, -, -, hdec, -⟩ := H ν ϱ hν hνl hνK hϱ hθ hcount hϱL n k Ω o hgeom ho ho' h3 hsep κ Q'
    γ' hγ' hQ hKQ hker t ht ht1 htν ht2 ht3 hτ
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by nlinarith only [hϱL, hd, hL1]
  exact blockNorm_scale_mul_inv_mul_scale_le_ratio hgeom hϱ1 hsep _
    (fun c : LevelBond univ L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (fun c₀ ↦ by
      simp only [layerScale]
      rw [(layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c₀.1.1.1.2) c₀.2).1])
    hθC hdec c c'

end Uniform

end LatticeGauge.Multiscale
