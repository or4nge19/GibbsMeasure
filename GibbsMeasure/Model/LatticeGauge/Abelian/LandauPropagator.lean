/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauCoercive

/-!
# The block-averaged Landau propagator is uniformly bounded below

T. Bałaban, CMP 95 (1984), 17, (1.99)–(1.101), at `U = 1`: on the torus `(ℤ/ℓN)^ι` (`d = #ι`)
blocked to `(ℤ/N)^ι` with the straight-line average `Q` and the block mean `Q′` of side `ℓ`, the
Landau form `𝒜 = ∂*∂ + ∂ R ∂* + a' Q*Q`, `a' = a ℓ^{d-4}`, has

  `γ ‖b‖² ≤ ℓ^{d-4} ⟨b, Q 𝒜⁻¹ Q* b⟩` (`landauPropagatorConst_mul_le`),

with `γ = landauPropagatorConst ι a = (d π² / ((2/π)^{2d} (2/π)²) + a)⁻¹` independent of `ℓ` and
`N`; for odd `L` the same holds for the `k`-step form on `(ℤ/L^k N)^ι`, uniformly in `k`
(`landauPropagatorConst_mul_le_iter`). In the units of the coarse lattice
(`Q^η = η Q`, `G^η = η² 𝒜⁻¹`, `(Q^η)* = η^{1-d} Qᵀ`, `η = ℓ⁻¹`) the right side is
`⟨b, Q^η G^η (Q^η)* b⟩`, so this is the lower bound `Q G Q* ≥ γ` of (1.100)–(1.101), uniform in
`k`; with `Matrix.IsAveragedComplex.landau_bounds` also `Q G Q* ≤ a⁻¹`.

**Proof.** By (1.100) (`landau_bounds`) `Q 𝒜⁻¹ Q* ≥ Q (Δ_v + a' Q*Q)⁻¹ Q*`. The latter is block
periodic, so it decomposes over the coarse momenta `p` (the Bloch API). On the fibre of `p` the
variational principle (`Matrix.two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec`) with the
test vector `f_{p,m₀} ⊗ (t b_μ / (U V_μ))` at the minimal alias `m₀` (`fibre_landau_propagator`)
uses only the symbol bounds at `m₀`: `ℓ² |σ(m₀)|² ≤ d π²`, `|U(m₀)| ≥ (2/π)^d`,
`|V_μ(m₀)| ≥ (2/π) ℓ` (`GibbsMeasure.Model.LatticeGauge.Abelian.LandauSymbol`). This is the
momentum representation (1.101), `a⁻¹ (φ - 1) / φ` with
`φ - 1 = a ∑_{l'} |u|² |v_μ|² Δ₀ / Δ`, bounded below by its `l' = 0` term.
-/

@[expose] public section

open Finset Matrix Complex ZMod Function

namespace LatticeGauge.Abelian

/-- **The lower bound of the Landau propagator** in dimension `d = #ι` with averaging coupling
`a`: `(d π² / ((2/π)^{2d} (2/π)²) + a)⁻¹`. -/
noncomputable def landauPropagatorConst (ι : Type*) [Fintype ι] (a : ℝ) : ℝ :=
  (Fintype.card ι * Real.pi ^ 2 / (((2 / Real.pi) ^ Fintype.card ι) ^ 2 * (2 / Real.pi) ^ 2) +
    a)⁻¹

theorem landauPropagatorConst_pos (ι : Type*) [Fintype ι] {a : ℝ} (ha : 0 < a) :
    0 < landauPropagatorConst ι a := by
  unfold landauPropagatorConst
  have := Real.pi_pos
  positivity

/-! ### Quadratic forms of Gram matrices -/

section Gram

variable {m n : Type*} [Fintype m] [Fintype n]

theorem re_star_dotProduct_conjTranspose_mul_mulVec (A : Matrix m n ℂ) (v : n → ℂ) :
    RCLike.re (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)) = ∑ i, ‖(A *ᵥ v) i‖ ^ 2 := by
  rw [← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, re_star_dotProduct_self]

variable {k m' : Type*} [Fintype k] [Fintype m']

/-- `Re ⟨v, (D*D + G G* + a Q*Q) v⟩ = ‖D v‖² + ‖G* v‖² + a ‖Q v‖²`. -/
theorem re_star_dotProduct_laplacian_mulVec (D : Matrix m n ℂ) (G : Matrix n k ℂ)
    (Q : Matrix m' n ℂ) (a : ℝ) (v : n → ℂ) :
    RCLike.re (star v ⬝ᵥ ((Dᴴ * D + G * Gᴴ + (a : ℂ) • (Qᴴ * Q)) *ᵥ v)) =
      ∑ i, ‖(D *ᵥ v) i‖ ^ 2 + ∑ i, ‖(Gᴴ *ᵥ v) i‖ ^ 2 + a * ∑ i, ‖(Q *ᵥ v) i‖ ^ 2 := by
  have hG : G * Gᴴ = (Gᴴ)ᴴ * Gᴴ := by rw [conjTranspose_conjTranspose]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, map_add, map_add, smul_mulVec,
    dotProduct_smul, hG, re_star_dotProduct_conjTranspose_mul_mulVec,
    re_star_dotProduct_conjTranspose_mul_mulVec, smul_eq_mul, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, re_star_dotProduct_conjTranspose_mul_mulVec]

omit [Fintype n] in
theorem isHermitian_laplacian (D : Matrix m n ℂ) (G : Matrix n k ℂ) (Q : Matrix m' n ℂ)
    (a : ℝ) : (Dᴴ * D + G * Gᴴ + (a : ℂ) • (Qᴴ * Q)).IsHermitian := by
  refine ((isHermitian_conjTranspose_mul_self D).add (isHermitian_mul_conjTranspose_self G)).add ?_
  rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_self Q).eq,
    Complex.star_def, Complex.conj_ofReal]

end Gram

/-! ### The fibre bound -/

section Fibre

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The curl and divergence forms on a fibre**: `‖d̂ c‖² + ‖∂̂* c‖² = ℓ^{-d} ∑_m |σ_m|² ‖A_m‖²`,
`A_m` the fibre-wave coefficients of `c`. -/
theorem sum_norm_sq_curl_add_div (p : ι → ZMod N)
    {Dh : Matrix ((ι → ZMod ℓ) × {q : ι × ι // q.1 < q.2}) ((ι → ZMod ℓ) × ι) ℂ}
    {Gh : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × Unit) ℂ}
    (hD : ∀ m (a : ι → ℂ), Dh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 *
        (gradSymbol (classMomentum ℓ N p m) ri.2.1.1 * a ri.2.1.2 -
          gradSymbol (classMomentum ℓ N p m) ri.2.1.2 * a ri.2.1.1))
    (hG : ∀ m (a : Unit → ℂ), Gh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 * (gradSymbol (classMomentum ℓ N p m) ri.2 * a ()))
    (c : (ι → ZMod ℓ) × ι → ℂ) :
    ∑ i, ‖(Dh *ᵥ c) i‖ ^ 2 + ∑ i, ‖(Ghᴴ *ᵥ c) i‖ ^ 2 =
      ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ∑ m, (∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2) *
        ∑ μ, ‖fibreCoeff ℓ N p c m μ‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_fibreCoeff p (Dh *ᵥ c), sum_norm_sq_eq_sum_fibreCoeff p (Ghᴴ *ᵥ c),
    ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [fibreCoeff_mulVec p Dh (fun m a q ↦ gradSymbol (classMomentum ℓ N p m) q.1.1 * a q.1.2 -
      gradSymbol (classMomentum ℓ N p m) q.1.2 * a q.1.1) hD c m]
  beta_reduce
  rw [sum_lt_norm_sq_mul_sub_mul (gradSymbol (classMomentum ℓ N p m)) (fibreCoeff ℓ N p c m)]
  simp only [Fintype.sum_unique, fibreCoeff_conjTranspose_mulVec p Gh
    (fun m a μ ↦ gradSymbol (classMomentum ℓ N p m) μ * a ()) hG c m, Pi.single_eq_same,
    mul_one]
  ring

/-- **The fibre bound of the propagator** (CMP 95 (1.101) on the fibre of the coarse momentum
`p`): for fibre matrices acting on the fibre waves by the curl, gradient and line symbols,
`γ ‖β‖² ≤ ℓ^{d-4} Re ⟨β, Q̂ M̂⁻¹ Q̂* β⟩`, `M̂ = d̂*d̂ + ∂̂∂̂* + a ℓ^{d-4} Q̂*Q̂`,
`γ = landauPropagatorConst ι a`. -/
theorem fibre_landau_propagator (p : ι → ZMod N)
    {Dh : Matrix ((ι → ZMod ℓ) × {q : ι × ι // q.1 < q.2}) ((ι → ZMod ℓ) × ι) ℂ}
    {Gh : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × Unit) ℂ}
    {Qh : Matrix ι ((ι → ZMod ℓ) × ι) ℂ}
    (hD : ∀ m (a : ι → ℂ), Dh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 *
        (gradSymbol (classMomentum ℓ N p m) ri.2.1.1 * a ri.2.1.2 -
          gradSymbol (classMomentum ℓ N p m) ri.2.1.2 * a ri.2.1.1))
    (hG : ∀ m (a : Unit → ℂ), Gh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 * (gradSymbol (classMomentum ℓ N p m) ri.2 * a ()))
    (hQ : ∀ m (a : ι → ℂ), Qh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun μ ↦ boxSymbol ℓ (classMomentum ℓ N p m) * segmentSymbol ℓ (classMomentum ℓ N p m) μ *
        a μ)
    {a : ℝ} (ha : 0 < a)
    (hMu : IsUnit (Dhᴴ * Dh + Gh * Ghᴴ +
      ((a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 : ℝ) : ℂ) • (Qhᴴ * Qh)))
    (β : ι → ℂ) :
    landauPropagatorConst ι a * ∑ μ, ‖β μ‖ ^ 2 ≤
      (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 * RCLike.re (star β ⬝ᵥ
        ((Qh * (Dhᴴ * Dh + Gh * Ghᴴ +
          ((a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 : ℝ) : ℂ) • (Qhᴴ * Qh))⁻¹ * Qhᴴ) *ᵥ β)) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := hℓ.ne'
  have hpi := Real.pi_pos
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, (ℓ : ℝ) ^ Fintype.card ι = L := ⟨_, rfl⟩
  have hL : 0 < L := hLdef ▸ by positivity
  have hL0 : L ≠ 0 := hL.ne'
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 = a' := ⟨_, rfl⟩
  have ha'0 : 0 ≤ a' := ha' ▸ by positivity
  rw [ha'] at hMu ⊢
  rw [hLdef] at ha'
  set Mh := Dhᴴ * Dh + Gh * Ghᴴ + (a' : ℂ) • (Qhᴴ * Qh) with hMh
  -- the minimal alias and its symbols
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, classMomentum ℓ N p m₀ = minimalLift ℓ N p := by
    obtain ⟨m₀, h⟩ := exists_classMomentum_eq (ℓ := ℓ) (N := N) (minimalLift ℓ N p)
    have hp : (fun μ ↦ coarseMomentum ℓ N (minimalLift ℓ N p μ)) = p :=
      funext fun μ ↦ castHom_minimalLift p μ
    exact ⟨m₀, by rwa [hp] at h⟩
  have hC0 := sq_mul_sum_norm_gradSymbol_le hm₀
  have hu0 := two_div_pi_pow_le_norm_boxSymbol hm₀
  have hv0 := fun μ ↦ two_div_pi_le_norm_segmentSymbol_div hm₀ μ
  obtain ⟨σ₀, hσ₀⟩ : ∃ s : ℝ, ∑ μ, ‖gradSymbol (classMomentum ℓ N p m₀) μ‖ ^ 2 = s :=
    ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℂ, boxSymbol ℓ (classMomentum ℓ N p m₀) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ι → ℂ, (fun μ ↦ segmentSymbol ℓ (classMomentum ℓ N p m₀) μ) = V :=
    ⟨_, rfl⟩
  have hVμ (μ : ι) : segmentSymbol ℓ (classMomentum ℓ N p m₀) μ = V μ := congrFun hV μ
  rw [hσ₀] at hC0
  rw [hU] at hu0
  simp only [hVμ] at hv0
  obtain ⟨cu, hcu⟩ : ∃ cu : ℝ, (2 / Real.pi) ^ Fintype.card ι = cu := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, 2 / Real.pi = cv := ⟨_, rfl⟩
  have hcu0 : 0 < cu := hcu ▸ by positivity
  have hcv0 : 0 < cv := hcv ▸ by positivity
  rw [hcu] at hu0
  simp only [hcv] at hv0
  have hU0 : U ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu0; linarith
  have hVn (μ : ι) : cv * ℓ ≤ ‖V μ‖ := by
    have := hv0 μ
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hℓ] at this
    exact this
  have hV0 (μ : ι) : V μ ≠ 0 := fun h ↦ by
    have h1 := hVn μ
    rw [h, norm_zero] at h1
    have h2 : 0 < cv * ℓ := mul_pos hcv0 hℓ
    linarith
  obtain ⟨D, hD0⟩ : ∃ D : ℝ, (Fintype.card ι : ℝ) * Real.pi ^ 2 = D := ⟨_, rfl⟩
  rw [hD0] at hC0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, D / (cu ^ 2 * cv ^ 2) + a = K := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ add_pos_of_nonneg_of_pos (by rw [← hD0]; positivity) ha
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (ℓ : ℝ) ^ 4 / (L * K) = t := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ div_pos (by positivity) (mul_pos hL hK0)
  have htLK : t * (L * K) = (ℓ : ℝ) ^ 4 := by
    rw [← ht]
    field_simp
  -- the test vector
  obtain ⟨b, hb⟩ : ∃ b : (ι → ZMod ℓ) → ι → ℂ,
      b = fun n μ ↦ if n = m₀ then (t : ℂ) * β μ / (U * V μ) else 0 := ⟨_, rfl⟩
  have hbm₀ : b m₀ = fun μ ↦ (t : ℂ) * β μ / (U * V μ) := by simp [hb]
  have hb0 (n : ι → ZMod ℓ) (hn : n ≠ m₀) : b n = 0 := by
    funext μ
    simp [hb, hn]
  obtain ⟨χ, hχ⟩ : ∃ χ : (ι → ZMod ℓ) × ι → ℂ,
      χ = ∑ n, fun ri ↦ fibreWave ℓ N p n ri.1 * b n ri.2 := ⟨_, rfl⟩
  have hcoeff (m : ι → ZMod ℓ) : fibreCoeff ℓ N p χ m = (ℓ : ℂ) ^ Fintype.card ι • b m := by
    rw [hχ]
    exact fibreCoeff_sum_fibreWave p b m
  -- `Q̂ χ = t β`
  have hQχ : Qh *ᵥ χ = (t : ℂ) • β := by
    rw [hχ, mulVec_sum, Finset.sum_eq_single m₀ (fun n _ hn ↦ by
        rw [hQ, hb0 n hn]
        funext μ
        simp) (fun h ↦ absurd (mem_univ _) h), hQ, hbm₀]
    funext μ
    simp only [hU, hVμ, Pi.smul_apply, smul_eq_mul]
    field_simp [hU0, hV0 μ]
  -- the curl and divergence of `χ`
  have hcd : ∑ i, ‖(Dh *ᵥ χ) i‖ ^ 2 + ∑ i, ‖(Ghᴴ *ᵥ χ) i‖ ^ 2 =
      L * σ₀ * ∑ μ, ‖(t : ℂ) * β μ / (U * V μ)‖ ^ 2 := by
    rw [sum_norm_sq_curl_add_div p hD hG χ, Finset.sum_eq_single m₀ (fun n _ hn ↦ by
        rw [hcoeff, hb0 n hn, smul_zero]
        simp) (fun h ↦ absurd (mem_univ _) h), hcoeff, hσ₀, hLdef]
    have e (μ : ι) : ‖((ℓ : ℂ) ^ Fintype.card ι • b m₀) μ‖ ^ 2 =
        L ^ 2 * ‖(t : ℂ) * β μ / (U * V μ)‖ ^ 2 := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast, hLdef, mul_pow,
        hbm₀]
    simp only [e, ← mul_sum]
    field_simp
  have hbound : ∑ μ, ‖(t : ℂ) * β μ / (U * V μ)‖ ^ 2 ≤
      t ^ 2 / (cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2) * ∑ μ, ‖β μ‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    have e : ‖(t : ℂ) * β μ / (U * V μ)‖ ^ 2 = t ^ 2 * ‖β μ‖ ^ 2 / (‖U‖ ^ 2 * ‖V μ‖ ^ 2) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      ring
    have h1 := pow_le_pow_left₀ hcu0.le hu0 2
    have h2 := pow_le_pow_left₀ (mul_pos hcv0 hℓ).le (hVn μ) 2
    have hden : cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2 ≤ ‖U‖ ^ 2 * ‖V μ‖ ^ 2 := by
      calc cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2 = cu ^ 2 * (cv * ℓ) ^ 2 := by ring
        _ ≤ ‖U‖ ^ 2 * ‖V μ‖ ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  -- the variational principle
  have hH : Mh.IsHermitian := isHermitian_laplacian Dh Gh Qh a'
  have hpos : ∀ v, 0 ≤ RCLike.re (star v ⬝ᵥ (Mh *ᵥ v)) := fun v ↦ by
    rw [hMh, re_star_dotProduct_laplacian_mulVec]
    exact add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ by positivity)
      (sum_nonneg fun _ _ ↦ by positivity)) (mul_nonneg ha'0 (sum_nonneg fun _ _ ↦ by positivity))
  have hvar := two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec hH hpos hMu χ (Qhᴴ *ᵥ β)
  have hR : star (Qhᴴ *ᵥ β) ⬝ᵥ (Mh⁻¹ *ᵥ (Qhᴴ *ᵥ β)) =
      star β ⬝ᵥ ((Qh * Mh⁻¹ * Qhᴴ) *ᵥ β) := by
    have h := star_dotProduct_conjTranspose_mulVec Qhᴴ β (Mh⁻¹ *ᵥ (Qhᴴ *ᵥ β))
    rw [conjTranspose_conjTranspose] at h
    rw [← h, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hlin : RCLike.re (star χ ⬝ᵥ (Qhᴴ *ᵥ β)) = t * ∑ μ, ‖β μ‖ ^ 2 := by
    rw [star_dotProduct_conjTranspose_mulVec, hQχ, star_smul, smul_dotProduct, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, re_star_dotProduct_self]
  have hS : 0 ≤ ∑ μ, ‖β μ‖ ^ 2 := sum_nonneg fun μ _ ↦ by positivity
  have hσ0 : 0 ≤ σ₀ := hσ₀ ▸ sum_nonneg fun μ _ ↦ by positivity
  have hquad : RCLike.re (star χ ⬝ᵥ (Mh *ᵥ χ)) ≤ t * ∑ μ, ‖β μ‖ ^ 2 := by
    rw [hMh, re_star_dotProduct_laplacian_mulVec, hcd, hQχ]
    have hQn : ∑ i, ‖((t : ℂ) • β) i‖ ^ 2 = t ^ 2 * ∑ μ, ‖β μ‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun μ _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht0, mul_pow]
    rw [hQn]
    have hσle : σ₀ ≤ D / (ℓ : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1 : L * σ₀ * ∑ μ, ‖(t : ℂ) * β μ / (U * V μ)‖ ^ 2 ≤
        L * σ₀ * (t ^ 2 / (cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2) * ∑ μ, ‖β μ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hL.le hσ0)
    have h2 : L * σ₀ * (t ^ 2 / (cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2) * ∑ μ, ‖β μ‖ ^ 2) ≤
        L * (D / (ℓ : ℝ) ^ 2) * (t ^ 2 / (cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2) * ∑ μ, ‖β μ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσle hL.le) (by positivity)
    have h3 : L * (D / (ℓ : ℝ) ^ 2) * (t ^ 2 / (cu ^ 2 * cv ^ 2 * (ℓ : ℝ) ^ 2) *
          ∑ μ, ‖β μ‖ ^ 2) + a' * (t ^ 2 * ∑ μ, ‖β μ‖ ^ 2) =
        t * (∑ μ, ‖β μ‖ ^ 2) * (t * (L * (D / (cu ^ 2 * cv ^ 2) + a)) / (ℓ : ℝ) ^ 4) := by
      rw [← ha']
      field_simp
    rw [hK, htLK, div_self (pow_ne_zero 4 hℓ0), mul_one] at h3
    linarith
  rw [hR] at hvar
  have hmain : t * ∑ μ, ‖β μ‖ ^ 2 ≤ RCLike.re (star β ⬝ᵥ ((Qh * Mh⁻¹ * Qhᴴ) *ᵥ β)) := by
    linarith
  have e : landauPropagatorConst ι a = L / (ℓ : ℝ) ^ 4 * t := by
    rw [landauPropagatorConst, hcu, hcv, hD0, hK, ← ht]
    field_simp
  rw [e, hLdef, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

end Fibre

/-! ### The propagator on the torus -/

section Torus

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- A real quadratic form read on a chart: `⟨x̃, T̃ x̃⟩ = ⟨x, T x⟩`. -/
theorem star_dotProduct_chartMatrix_mulVec {α γ : Type*} [Fintype α] [Fintype γ] (e : α ≃ γ)
    (T : Matrix α α ℝ) (x : α → ℝ) :
    star (fun j ↦ (x (e.symm j) : ℂ)) ⬝ᵥ (chartMatrix e e T *ᵥ fun j ↦ (x (e.symm j) : ℂ)) =
      ((x ⬝ᵥ (T *ᵥ x) : ℝ) : ℂ) := by
  have h : chartMatrix e e T *ᵥ (fun j ↦ (x (e.symm j) : ℂ)) =
      fun j ↦ ((T *ᵥ x) (e.symm j) : ℂ) := by
    funext j
    simp only [mulVec, dotProduct, chartMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
  rw [h]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

/-- **The block-averaged Landau propagator is uniformly bounded below** (T. Bałaban, CMP 95
(1984), 17, (1.99)–(1.101), at `U = 1`, in the units of the fine lattice): on `(ℤ/ℓN)^ι` with the
straight-line average `Q` and the block mean of side `ℓ`, for every coarse field `b`,
`γ ‖b‖² ≤ ℓ^{d-4} ⟨b, Q 𝒜⁻¹ Q* b⟩`, `𝒜 = ∂*∂ + ∂ R ∂* + a ℓ^{d-4} Q*Q`,
`γ = landauPropagatorConst ι a` independent of `ℓ` and `N`. -/
theorem landauPropagatorConst_mul_le {a : ℝ} (ha : 0 < a) (b : LatticeLink (ι → ZMod N) ι → ℝ) :
    landauPropagatorConst ι a * (b ⬝ᵥ b) ≤
      (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 *
        (b ⬝ᵥ ((LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N) *
          (landauFormOf (curlMatrix ι (ℓ * N))
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
            (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))
            (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))⁻¹ *
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))ᵀ) *ᵥ b)) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have ha' : 0 < a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 :=
    div_pos (mul_pos ha (pow_pos hℓ _)) (pow_pos hℓ 4)
  have hlb := isAveragedComplex_torusLineAverage (ι := ι) (L := ℓ) (N := N) |>.landau_bounds ha'
  obtain ⟨-, hM, h3⟩ := hlb
  have hcmp := h3.dotProduct_mulVec_nonneg b
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hcmp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcmp (by positivity))
  -- the charts
  have hCu := isTorusInvariant_chartCurl (ℓ := ℓ) (N := N) (ι := ι)
  have hG := isTorusInvariant_chartGradient (ℓ := ℓ) (N := N) (ι := ι)
  have hQ := isTorusInvariant_chartLineAverage (ℓ := ℓ) (N := N) (ι := ι)
  have hMchart : chartMatrix (blockLinkChart ℓ N ι) (blockLinkChart ℓ N ι)
      (laplacianFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
        (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4)) =
      (chartMatrix (blockPlaquetteChart ℓ N ι) (blockLinkChart ℓ N ι) (curlMatrix ι (ℓ * N)))ᴴ *
          chartMatrix (blockPlaquetteChart ℓ N ι) (blockLinkChart ℓ N ι) (curlMatrix ι (ℓ * N)) +
        chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))) *
          (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))))ᴴ +
        ((a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 : ℝ) : ℂ) •
          ((chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)))ᴴ *
            chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
              (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))) := by
    rw [laplacianFormOf, chartMatrix_add, chartMatrix_add, chartMatrix_smul,
      chartMatrix_mul _ (blockPlaquetteChart ℓ N ι), chartMatrix_mul _ (blockSiteChart ℓ N ι),
      chartMatrix_mul _ LatticeLink.equivProd, chartMatrix_transpose, chartMatrix_transpose,
      chartMatrix_transpose]
  have hMinv : (chartMatrix (blockLinkChart ℓ N ι) (blockLinkChart ℓ N ι)
      (laplacianFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
        (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))).IsTorusInvariant := by
    rw [hMchart]
    exact ((hCu.conjTranspose.mul hCu).add (hG.mul hG.conjTranspose)).add
      ((hQ.conjTranspose.mul hQ).smul _)
  have hMdet : IsUnit (chartMatrix (blockLinkChart ℓ N ι) (blockLinkChart ℓ N ι)
      (laplacianFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
        (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))).det := by
    rw [det_chartMatrix]
    exact (Complex.ofReal_ne_zero.2 hM.det_pos.ne').isUnit
  have hSchart : chartMatrix LatticeLink.equivProd LatticeLink.equivProd
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N) *
        (laplacianFormOf (curlMatrix ι (ℓ * N))
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
          (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))⁻¹ *
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))ᵀ) =
      chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)) *
        (chartMatrix (blockLinkChart ℓ N ι) (blockLinkChart ℓ N ι)
          (laplacianFormOf (curlMatrix ι (ℓ * N))
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
            (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4)))⁻¹ *
        (chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)))ᴴ := by
    rw [chartMatrix_mul _ (blockLinkChart ℓ N ι), chartMatrix_mul _ (blockLinkChart ℓ N ι),
      chartMatrix_inv _ _ hM.det_pos.ne'.isUnit, chartMatrix_transpose]
  have hS : (chartMatrix LatticeLink.equivProd LatticeLink.equivProd
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N) *
        (laplacianFormOf (curlMatrix ι (ℓ * N))
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
          (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))⁻¹ *
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))ᵀ)).IsTorusInvariant := by
    rw [hSchart]
    exact (hQ.mul hMinv.inv).mul hQ.conjTranspose
  -- the Bloch decomposition
  have hP := hS.pow_mul_star_dotProduct_mulVec (fun j ↦ (b (LatticeLink.equivProd.symm j) : ℂ))
    (fun j ↦ (b (LatticeLink.equivProd.symm j) : ℂ))
  rw [star_dotProduct_chartMatrix_mulVec] at hP
  have hId := pow_mul_dotProduct_mulVec_self_eq_sum LatticeLink.equivProd LatticeLink.equivProd
    (1 : Matrix _ _ ℝ) (by rw [chartMatrix_one]; exact isTorusInvariant_one) b
  rw [one_mulVec, chartMatrix_one] at hId
  simp only [blochSymbol_one, one_mulVec] at hId
  have hfib (p : ι → ZMod N) :
      landauPropagatorConst ι a *
          ∑ i, ‖blochCoeff (fun j ↦ (b (LatticeLink.equivProd.symm j) : ℂ)) p i‖ ^ 2 ≤
        (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 * RCLike.re
          (star (blochCoeff (fun j ↦ (b (LatticeLink.equivProd.symm j) : ℂ)) p) ⬝ᵥ
          ((chartMatrix LatticeLink.equivProd LatticeLink.equivProd
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N) *
              (laplacianFormOf (curlMatrix ι (ℓ * N))
                (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
                  (Pi.single · 1)))
                (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
                (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))⁻¹ *
              (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))ᵀ)).blochSymbol p *ᵥ
            blochCoeff (fun j ↦ (b (LatticeLink.equivProd.symm j) : ℂ)) p)) := by
    have hMu := (isUnit_iff_isUnit_det _).2 (hMinv.isUnit_det_blochSymbol hMdet p)
    rw [hSchart, (hQ.mul hMinv.inv).blochSymbol_mul, hQ.blochSymbol_mul,
      hMinv.blochSymbol_inv hMdet, hQ.blochSymbol_conjTranspose, hMchart, blochSymbol_add,
      blochSymbol_add, blochSymbol_smul, hCu.conjTranspose.blochSymbol_mul,
      hCu.blochSymbol_conjTranspose, hG.blochSymbol_mul, hG.blochSymbol_conjTranspose,
      hQ.conjTranspose.blochSymbol_mul, hQ.blochSymbol_conjTranspose]
    rw [hMchart, blochSymbol_add, blochSymbol_add, blochSymbol_smul,
      hCu.conjTranspose.blochSymbol_mul, hCu.blochSymbol_conjTranspose, hG.blochSymbol_mul,
      hG.blochSymbol_conjTranspose, hQ.conjTranspose.blochSymbol_mul,
      hQ.blochSymbol_conjTranspose] at hMu
    exact fibre_landau_propagator p (blochSymbol_chartCurl_fibreWave p)
      (blochSymbol_chartGradient_fibreWave p) (blochSymbol_chartLineAverage_fibreWave p) ha hMu
      (blochCoeff (fun j ↦ (b (LatticeLink.equivProd.symm j) : ℂ)) p)
  have hsum := sum_le_sum fun p (_ : p ∈ (univ : Finset (ι → ZMod N))) ↦ hfib p
  rw [← mul_sum, ← mul_sum, ← map_sum, ← hP, ← hId] at hsum
  have hNd : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) _
  refine le_of_mul_le_mul_left ?_ hNd
  have e : RCLike.re (((N : ℂ) ^ Fintype.card ι) * ((b ⬝ᵥ ((LinearMap.toMatrix'
      (torusLineAverage (ι := ι) ℓ N) * (laplacianFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
        (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))⁻¹ *
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))ᵀ) *ᵥ b) : ℝ) : ℂ)) =
      (N : ℝ) ^ Fintype.card ι * (b ⬝ᵥ ((LinearMap.toMatrix'
      (torusLineAverage (ι := ι) ℓ N) * (laplacianFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
        (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4))⁻¹ *
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))ᵀ) *ᵥ b)) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  rw [e] at hsum
  linarith

/-- **The `k`-step block-averaged Landau propagator is uniformly bounded below** (T. Bałaban,
CMP 95 (1984), 17, (1.99)–(1.101), at `U = 1`, `k` steps of odd side `L`): on `(ℤ/L^k N)^ι` with
the `k`-step straight-line average `Q_k` and block mean,
`γ ‖b‖² ≤ L^{k(d-4)} ⟨b, Q_k 𝒜⁻¹ Q_k* b⟩`, `𝒜 = ∂*∂ + ∂ R ∂* + a L^{k(d-4)} Q_k*Q_k`,
`γ = landauPropagatorConst ι a` independent of `k` and `N`. -/
theorem landauPropagatorConst_mul_le_iter {L : ℕ} [NeZero L] (hL : Odd L) (k : ℕ) {a : ℝ}
    (ha : 0 < a) (b : LatticeLink (ι → ZMod N) ι → ℝ) :
    landauPropagatorConst ι a * (b ⬝ᵥ b) ≤
      ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4 *
        (b ⬝ᵥ ((LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k) *
          (landauFormOf (curlMatrix ι (torusSize L N k))
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (ι := ι)
              (Pi.single · 1)))
            (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
            (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
            (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4))⁻¹ *
          (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))ᵀ) *ᵥ b)) := by
  have hQ : LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k) =
      LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
        (linkTransport (ι := ι) (torusSize_eq (L := L) (N := N) k)).toLinearMap) :=
    congrArg _ (LinearMap.ext fun A ↦ iterLineAverage_eq_torusLineAverage hL k A)
  have hQ' : LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k) =
      LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
        (siteTransport (ι := ι) (torusSize_eq (L := L) (N := N) k)).toLinearMap) :=
    congrArg _ (LinearMap.ext fun χ ↦ iterSiteAverage_eq_torusSiteAverage hL k χ)
  rw [hQ, hQ']
  have key : ∀ (M : ℕ) [NeZero M] (h : M = L ^ k * N),
      landauPropagatorConst ι a * (b ⬝ᵥ b) ≤
        ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4 *
          (b ⬝ᵥ ((LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
              (linkTransport (ι := ι) h).toLinearMap) *
            (landauFormOf (curlMatrix ι M)
              (LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)))
              (LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
                (linkTransport (ι := ι) h).toLinearMap))
              (LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
                (siteTransport (ι := ι) h).toLinearMap))
              (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4))⁻¹ *
            (LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
              (linkTransport (ι := ι) h).toLinearMap))ᵀ) *ᵥ b)) := by
    intro M _ h
    subst h
    have e1 : ((torusLineAverage (ι := ι) (L ^ k) N).comp
        (linkTransport (ι := ι) (rfl : L ^ k * N = L ^ k * N)).toLinearMap) =
        torusLineAverage (ι := ι) (L ^ k) N :=
      LinearMap.ext fun A ↦ by simp [linkTransport_self]
    have e2 : ((torusSiteAverage (ι := ι) (L ^ k) N).comp
        (siteTransport (ι := ι) (rfl : L ^ k * N = L ^ k * N)).toLinearMap) =
        torusSiteAverage (ι := ι) (L ^ k) N :=
      LinearMap.ext fun χ ↦ by simp [siteTransport_self]
    rw [e1, e2]
    exact landauPropagatorConst_mul_le ha b
  exact key _ (torusSize_eq k)

end Torus

end LatticeGauge.Abelian
