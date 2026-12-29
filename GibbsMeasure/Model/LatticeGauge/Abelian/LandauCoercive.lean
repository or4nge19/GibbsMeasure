/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauBloch
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauFibre
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCompose

/-!
# The Landau form of block means is uniformly coercive

T. Bałaban, CMP 95 (1984), 17, Proposition 1.1, (1.90), at `U = 1`: on the torus `(ℤ/ℓN)^ι`
(`d = #ι`) blocked to `(ℤ/N)^ι` with the straight-line average `Q` (`torusLineAverage`) and the
block mean `Q′` (`torusSiteAverage`), the Landau form `𝒜 = ∂*∂ + ∂ R ∂* + a' Q*Q`
(`Matrix.landauFormOf`, `R = landauProjectionOf ∂ Q′`) dominates the vector Laplacian:

  `γ (ℓ⁻² ‖x‖² + ⟨x, Δ_v x⟩) ≤ ⟨x, 𝒜 x⟩`, `Δ_v = ∂*∂ + ∂∂*` (`laplacianFormOf … 0`),

with `a' = a ℓ^{d-4}` and `γ = landauCoercivityConst ι a > 0` depending only on `d` and `a`
(`landauCoercivityConst_pos`, `landauCoercivityConst_mul_le_landauFormOf`). This is (1.90) in the
units of the fine lattice: with the lattice spacing `η = ℓ⁻¹` of the coarse units, the form
`⟨A, B A⟩_η = η^d ∑ A B A` and the `η`-lattice operators `∂^η = η⁻¹ ∂`, `Q^η = η Q`, the
inequality for `x = A` is `η^{2-d}` times `γ ⟨A, (1 + Δ_v^η) A⟩_η ≤ ⟨A, 𝒜_a^η A⟩_η`, uniformly in
`ℓ` and `N`. For every `L ≥ 1` the `k`-step averages are the one-step averages of side
`ℓ = L^k` (`LatticeGauge.Abelian.iterLineAverage_eq_torusLineAverage_pow`), so the same holds for
Bałaban's
`k`-step Landau form on `(ℤ/L^k N)^ι`, uniformly in `k` and `N`
(`landauCoercivityConst_mul_le_landauFormOf_iter`).

**Proof** (Bałaban's symbol analysis, (1.83)–(1.88)). The operators are block periodic, so the
quadratic forms decompose over the coarse momenta `p` (`pow_mul_dotProduct_mulVec_self_eq_sum`,
Plancherel for the Bloch decomposition of
`GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch`). On the fibre of `p`, in the
fibre-wave coefficients `A_m` (`ZMod.fibreCoeff`), the Bloch symbols act by the symbols of
`GibbsMeasure.Model.LatticeGauge.Abelian.LandauSymbol` (`LandauBloch`), the curl form is
`|σ|² |A|² - |⟨σ, A⟩|²` (Lagrange's identity, `sum_lt_norm_sq_mul_sub_mul`), the Landau
projection removes the direction of the Landau vector `ξ`, `|σ_m|² ξ_m ∝ Ū_m`, and the fibre
inequality `landauFibre_lower_bound_coord` applies with the uniform bounds of the symbols
(`fibre_landau_coercive`).
-/

@[expose] public section

open Finset Matrix Complex ZMod Function

namespace LatticeGauge.Abelian

/-- **The coercivity constant of the Landau form** in dimension `d = #ι` with averaging coupling
`a`: the fibre constant with `C₀ = d π²`, `c_u = (2/π)^d`, `c_v = 2/π`, `K₁ = K^d / 16`,
`K₂ = d K^d / 4`, `K = aliasSum`. -/
noncomputable def landauCoercivityConst (ι : Type*) [Fintype ι] (a : ℝ) : ℝ :=
  landauFibreConst (Fintype.card ι * Real.pi ^ 2) ((2 / Real.pi) ^ Fintype.card ι)
    (2 / Real.pi) (aliasSum ^ Fintype.card ι / 16)
    (Fintype.card ι * aliasSum ^ Fintype.card ι / 4) a

theorem landauFibreConst_pos (C₀ cu cv K₁ K₂ a : ℝ) : 0 < landauFibreConst C₀ cu cv K₁ K₂ a :=
  inv_pos.2 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 2)
    ((le_max_left _ _).trans (le_max_left _ _)))

theorem landauCoercivityConst_pos (ι : Type*) [Fintype ι] (a : ℝ) :
    0 < landauCoercivityConst ι a :=
  landauFibreConst_pos _ _ _ _ _ _

/-! ### Plancherel for real forms on charts -/

section Plancherel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] {α β m m' : Type*}
  [Fintype α] [Fintype β] [Fintype m] [Fintype m']

/-- **The Bloch decomposition of a real quadratic form**: if the chart of `T` is torus invariant,
`N^d ‖T x‖² = ∑_p ‖T̂_p x̂_p‖²`, `x̂_p` the Bloch coefficients of `x` on the chart. -/
theorem pow_mul_dotProduct_mulVec_self_eq_sum (eα : α ≃ (ι → ZMod N) × m)
    (eβ : β ≃ (ι → ZMod N) × m') (T : Matrix α β ℝ) (hT : (chartMatrix eα eβ T).IsTorusInvariant)
    (x : β → ℝ) :
    (N : ℝ) ^ Fintype.card ι * ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) =
      ∑ p, ∑ i, ‖((chartMatrix eα eβ T).blochSymbol p *ᵥ
        blochCoeff (fun j ↦ (x (eβ.symm j) : ℂ)) p) i‖ ^ 2 := by
  set v : (ι → ZMod N) × m' → ℂ := fun j ↦ (x (eβ.symm j) : ℂ)
  have hTv : chartMatrix eα eβ T *ᵥ v = fun i ↦ ((T *ᵥ x) (eα.symm i) : ℂ) := by
    funext i
    simp only [mulVec, dotProduct, chartMatrix_apply, v, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv eβ.symm _ _ fun j ↦ rfl
  have hw : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = ∑ i, ‖(chartMatrix eα eβ T *ᵥ v) i‖ ^ 2 := by
    rw [hTv, dotProduct]
    refine Fintype.sum_equiv eα _ _ fun a ↦ ?_
    simp only [Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hP := sum_star_blochCoeff_dotProduct (chartMatrix eα eβ T *ᵥ v)
    (chartMatrix eα eβ T *ᵥ v)
  simp only [hT.blochCoeff_mulVec] at hP
  have hre := congrArg RCLike.re hP
  rw [map_sum, show ((N : ℂ) ^ Fintype.card ι) = (((N : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by simp,
    RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    re_star_dotProduct_self] at hre
  simp only [re_star_dotProduct_self] at hre
  rw [hw, ← hre]

end Plancherel

/-! ### Fibre coefficients -/

section Fibre

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

/-- **Parseval in the fibre coefficients**: `‖v‖² = ℓ^{-d} ∑_m ‖A_m(v)‖²`. -/
theorem sum_norm_sq_eq_sum_fibreCoeff {κ : Type*} [Fintype κ] (p : ι → ZMod N)
    (v : (ι → ZMod ℓ) × κ → ℂ) :
    ∑ i, ‖v i‖ ^ 2 =
      ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ∑ m, ∑ k, ‖fibreCoeff ℓ N p v m k‖ ^ 2 := by
  have h := congrArg RCLike.re (star_dotProduct_eq_sum_fibreCoeff (ℓ := ℓ) (N := N) p v v)
  rw [re_star_dotProduct_self] at h
  rw [h, show ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ =
      ((((ℓ : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) by simp, RCLike.re_to_complex,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← RCLike.re_to_complex, re_star_dotProduct_self]

theorem fibreCoeff_add {κ : Type*} (p : ι → ZMod N) (v w : (ι → ZMod ℓ) × κ → ℂ)
    (m : ι → ZMod ℓ) :
    fibreCoeff ℓ N p (v + w) m = fibreCoeff ℓ N p v m + fibreCoeff ℓ N p w m := by
  funext i
  simp only [fibreCoeff, Pi.add_apply, mul_add, sum_add_distrib]

/-- **The removed Landau direction in the fibre coefficients**: with `⟨x, w⟩ = ℓ^{-d} z` and
`‖x‖² = ℓ^{-d} t`, `|⟨x, w⟩|² / ‖x‖² = ℓ^{-d} |z|² / t`. -/
theorem norm_sq_div_eq (L : ℝ) (hL : 0 < L) (z : ℂ) (t : ℝ) :
    ‖((L⁻¹ : ℝ) : ℂ) * z‖ ^ 2 / (L⁻¹ * t) = L⁻¹ * (‖z‖ ^ 2 / t) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)]
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht]
  · field_simp

end Fibre

/-! ### The fibre inequality of the block-mean Landau complex -/

section Coercive

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

/-- **The fibre inequality of the block-mean Landau complex** (CMP 95 (1.83)–(1.90) on the fibre
of the coarse momentum `p`): for fibre matrices acting on the fibre waves `f_{p,m}` by the
gradient, curl, line and block symbols at the class momenta, and a Landau vector matrix `X̂`
with `(∂̂*∂̂ + Q̂′*Q̂′) X̂ = Q̂′*`,
`γ (ℓ⁻² ‖c‖² + ‖d̂ c‖² + ‖∂̂* c‖²) ≤ ‖d̂ c‖² + ‖R̂ ∂̂* c‖² + a ℓ^{d-4} ‖Q̂ c‖²`,
`R̂ = 1 - X̂ (X̂* X̂)⁻¹ X̂*`, `γ = landauCoercivityConst ι a`. -/
theorem fibre_landau_coercive (p : ι → ZMod N)
    {Dh : Matrix ((ι → ZMod ℓ) × {q : ι × ι // q.1 < q.2}) ((ι → ZMod ℓ) × ι) ℂ}
    {Gh : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × Unit) ℂ}
    {Qh : Matrix ι ((ι → ZMod ℓ) × ι) ℂ} {Qh' : Matrix Unit ((ι → ZMod ℓ) × Unit) ℂ}
    {Xh : Matrix ((ι → ZMod ℓ) × Unit) Unit ℂ}
    (hD : ∀ m (a : ι → ℂ), Dh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 *
        (gradSymbol (classMomentum ℓ N p m) ri.2.1.1 * a ri.2.1.2 -
          gradSymbol (classMomentum ℓ N p m) ri.2.1.2 * a ri.2.1.1))
    (hG : ∀ m (a : Unit → ℂ), Gh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 * (gradSymbol (classMomentum ℓ N p m) ri.2 * a ()))
    (hQ : ∀ m (a : ι → ℂ), Qh *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun μ ↦ boxSymbol ℓ (classMomentum ℓ N p m) * segmentSymbol ℓ (classMomentum ℓ N p m) μ *
        a μ)
    (hQ' : ∀ m (a : Unit → ℂ), Qh' *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun _ ↦ boxSymbol ℓ (classMomentum ℓ N p m) * a ())
    (hX : (Ghᴴ * Gh + Qh'ᴴ * Qh') * Xh = Qh'ᴴ) {a : ℝ} (ha : 0 < a)
    (c : (ι → ZMod ℓ) × ι → ℂ) :
    landauCoercivityConst ι a * (((ℓ : ℝ) ^ 2)⁻¹ * ∑ i, ‖c i‖ ^ 2 + ∑ i, ‖(Dh *ᵥ c) i‖ ^ 2 +
        ∑ i, ‖(Ghᴴ *ᵥ c) i‖ ^ 2) ≤
      ∑ i, ‖(Dh *ᵥ c) i‖ ^ 2 + ∑ i, ‖((1 - Xh * (Xhᴴ * Xh)⁻¹ * Xhᴴ) *ᵥ (Ghᴴ *ᵥ c)) i‖ ^ 2 +
        a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 * ∑ μ, ‖(Qh *ᵥ c) μ‖ ^ 2 := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := hℓ.ne'
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, (ℓ : ℝ) ^ Fintype.card ι = L := ⟨_, rfl⟩
  have hL : 0 < L := hLdef ▸ by positivity
  have hL0 : L ≠ 0 := hL.ne'
  have hLC : ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ = ((L⁻¹ : ℝ) : ℂ) := by
    rw [← hLdef]
    simp
  -- the class momentum of the minimal lift and the symbol bounds
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, classMomentum ℓ N p m₀ = minimalLift ℓ N p := by
    obtain ⟨m₀, h⟩ := exists_classMomentum_eq (ℓ := ℓ) (N := N) (minimalLift ℓ N p)
    have hp : (fun μ ↦ coarseMomentum ℓ N (minimalLift ℓ N p μ)) = p :=
      funext fun μ ↦ castHom_minimalLift p μ
    exact ⟨m₀, by rwa [hp] at h⟩
  have hgap0 := fun (m : ι → ZMod ℓ) (hm : m ≠ m₀) ↦ four_le_sq_mul_sum_norm_gradSymbol hm₀ hm
  have hC0 := sq_mul_sum_norm_gradSymbol_le hm₀
  have hu0 := two_div_pi_pow_le_norm_boxSymbol hm₀
  have hv0 := fun μ ↦ two_div_pi_le_norm_segmentSymbol_div hm₀ μ
  have hv1 := fun μ ↦ norm_segmentSymbol_div_le ℓ (classMomentum ℓ N p m₀) μ
  have hK1 := sum_erase_sq_norm_boxSymbol_div_le hm₀
  have hK2 := sum_erase_sq_norm_boxSymbol_mul_div_le hm₀
  have hzero0 : (∀ μ, gradSymbol (classMomentum ℓ N p m₀) μ = 0) →
      ∀ m, m ≠ m₀ → boxSymbol ℓ (classMomentum ℓ N p m) = 0 := fun h0 m hm ↦
    boxSymbol_eq_zero_of_gradSymbol_eq_zero hm₀ h0 hm
  have hVσ := fun (m : ι → ZMod ℓ) μ ↦ segmentSymbol_mul_gradSymbol_classMomentum p m μ
  -- abstraction of the symbols
  obtain ⟨σ, hσ⟩ : ∃ σ : (ι → ZMod ℓ) → ι → ℂ,
      ∀ m μ, gradSymbol (classMomentum ℓ N p m) μ = σ m μ := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : (ι → ZMod ℓ) → ℂ,
      ∀ m, boxSymbol ℓ (classMomentum ℓ N p m) = U m := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (ι → ZMod ℓ) → ι → ℂ,
      ∀ m μ, segmentSymbol ℓ (classMomentum ℓ N p m) μ = V m μ := ⟨_, fun _ _ ↦ rfl⟩
  simp only [hσ, hU, hV] at hD hG hQ hQ' hgap0 hC0 hu0 hv0 hv1 hK1 hK2 hzero0 hVσ
  obtain ⟨A, hA⟩ : ∃ A : (ι → ZMod ℓ) → ι → ℂ, ∀ m, fibreCoeff ℓ N p c m = A m :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (ι → ZMod ℓ) → ℂ,
      ∀ m, fibreCoeff ℓ N p (fun r ↦ Xh r ()) m () = ξ m := ⟨_, fun _ ↦ rfl⟩
  -- `‖c‖²`
  have h1 : ∑ i, ‖c i‖ ^ 2 = L⁻¹ * ∑ m, ∑ μ, ‖A m μ‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_fibreCoeff p c, hLdef]
    simp only [hA]
  -- the curl
  have h2 : ∑ i, ‖(Dh *ᵥ c) i‖ ^ 2 =
      L⁻¹ * ∑ m, ((∑ μ, ‖σ m μ‖ ^ 2) * (∑ μ, ‖A m μ‖ ^ 2) -
        ‖∑ μ, star (σ m μ) * A m μ‖ ^ 2) := by
    rw [sum_norm_sq_eq_sum_fibreCoeff p (Dh *ᵥ c), hLdef]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [fibreCoeff_mulVec p Dh (fun m a q ↦ σ m q.1.1 * a q.1.2 - σ m q.1.2 * a q.1.1) hD c m,
      hA]
    exact sum_lt_norm_sq_mul_sub_mul (σ m) (A m)
  -- the divergence
  have hGc (y : (ι → ZMod ℓ) × ι → ℂ) (m : ι → ZMod ℓ) :
      fibreCoeff ℓ N p (Ghᴴ *ᵥ y) m () = ∑ μ, star (σ m μ) * fibreCoeff ℓ N p y m μ := by
    rw [fibreCoeff_conjTranspose_mulVec p Gh (fun m a μ ↦ σ m μ * a ()) hG y m ()]
    simp
  have h3 : ∑ i, ‖(Ghᴴ *ᵥ c) i‖ ^ 2 = L⁻¹ * ∑ m, ‖∑ μ, star (σ m μ) * A m μ‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_fibreCoeff p (Ghᴴ *ᵥ c), hLdef]
    simp only [Fintype.sum_unique, hGc, hA]
  -- the averaging
  have h5 : ∑ μ, ‖(Qh *ᵥ c) μ‖ ^ 2 = L⁻¹ ^ 2 * ∑ μ, ‖∑ m, U m * V m μ * A m μ‖ ^ 2 := by
    rw [mulVec_eq_sum_fibreCoeff p Qh (fun m a μ ↦ U m * V m μ * a μ) hQ c, hLC, mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL), mul_pow, hA]
  -- the Landau vector
  have hBx : (Ghᴴ * Gh + Qh'ᴴ * Qh') *ᵥ (fun r ↦ Xh r ()) = Qh'ᴴ *ᵥ fun _ ↦ 1 := by
    funext r
    have h := congrFun (congrFun hX r) ()
    rw [Matrix.mul_apply] at h
    simp only [mulVec, dotProduct, Fintype.sum_unique, PUnit.default_eq_unit, mul_one]
    exact h
  have hGx (m : ι → ZMod ℓ) :
      fibreCoeff ℓ N p (Gh *ᵥ fun r ↦ Xh r ()) m = fun μ ↦ σ m μ * ξ m := by
    rw [fibreCoeff_mulVec p Gh (fun m a μ ↦ σ m μ * a ()) hG _ m]
    funext μ
    simp only [hξ]
  have hQx : Qh' *ᵥ (fun r ↦ Xh r ()) = fun _ ↦ ((L⁻¹ : ℝ) : ℂ) * ∑ n, U n * ξ n := by
    rw [mulVec_eq_sum_fibreCoeff p Qh' (fun m a _ ↦ U m * a ()) hQ' _, hLC]
    funext u
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hξ]
  have hQadj (s : Unit → ℂ) (m : ι → ZMod ℓ) :
      fibreCoeff ℓ N p (Qh'ᴴ *ᵥ s) m () = star (U m) * s () := by
    rw [fibreCoeff_conjTranspose_mulVec_of_eq p Qh' (fun m a _ ↦ U m * a ()) hQ' s m ()]
    simp
  have hξeq (m : ι → ZMod ℓ) : ((∑ μ, ‖σ m μ‖ ^ 2 : ℝ) : ℂ) * ξ m =
      star (U m) * (1 - ((L⁻¹ : ℝ) : ℂ) * ∑ n, U n * ξ n) := by
    have h := congrArg (fun y ↦ fibreCoeff ℓ N p y m ()) hBx
    simp only [add_mulVec, ← mulVec_mulVec, fibreCoeff_add, Pi.add_apply, hGc, hGx, hQadj,
      hQx] at h
    have hs : ∑ μ, star (σ m μ) * (σ m μ * ξ m) = ((∑ μ, ‖σ m μ‖ ^ 2 : ℝ) : ℂ) * ξ m := by
      rw [Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun μ _ ↦ ?_
      rw [← mul_assoc, RCLike.star_def, mul_comm ((starRingEnd ℂ) (σ m μ)), Complex.mul_conj',
        Complex.ofReal_pow]
    rw [hs] at h
    linear_combination h
  -- the Landau projection
  have hxw : star (fun r ↦ Xh r ()) ⬝ᵥ (Ghᴴ *ᵥ c) =
      ((L⁻¹ : ℝ) : ℂ) * ∑ m, star (ξ m) * ∑ μ, star (σ m μ) * A m μ := by
    rw [star_dotProduct_eq_sum_fibreCoeff p _ _, hLC]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, hGc, hA,
      hξ]
  have hxx : ∑ i, ‖Xh i ()‖ ^ 2 = L⁻¹ * ∑ m, ‖ξ m‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_fibreCoeff p (fun r ↦ Xh r ()), hLdef]
    simp only [Fintype.sum_unique, hξ]
  have h4 : ∑ i, ‖((1 - Xh * (Xhᴴ * Xh)⁻¹ * Xhᴴ) *ᵥ (Ghᴴ *ᵥ c)) i‖ ^ 2 =
      L⁻¹ * ∑ m, ‖∑ μ, star (σ m μ) * A m μ‖ ^ 2 -
        L⁻¹ * (‖∑ m, star (ξ m) * ∑ μ, star (σ m μ) * A m μ‖ ^ 2 / ∑ m, ‖ξ m‖ ^ 2) := by
    rw [one_sub_gram_mulVec, sum_norm_sq_sub_smul, h3, hxw, hxx, norm_sq_div_eq L hL]
  -- the fibre inequality
  have hnσ (m : ι → ZMod ℓ) :
      ∑ μ, ‖(ℓ : ℂ) * σ m μ‖ ^ 2 = (ℓ : ℝ) ^ 2 * ∑ μ, ‖σ m μ‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [norm_mul, Complex.norm_natCast, mul_pow]
  have hfib := landauFibre_lower_bound_coord (ι := ι) (J := ι → ZMod ℓ)
    (fun m μ ↦ (ℓ : ℂ) * σ m μ) (fun μ ↦ gradSymbol p μ) U (fun m μ ↦ V m μ / ℓ) ξ m₀
    (C₀ := Fintype.card ι * Real.pi ^ 2) (cu := (2 / Real.pi) ^ Fintype.card ι)
    (cv := 2 / Real.pi) (K₁ := aliasSum ^ Fintype.card ι / 16)
    (K₂ := Fintype.card ι * aliasSum ^ Fintype.card ι / 4)
    (fun m μ ↦ by
      rw [← hVσ m μ]
      field_simp)
    (fun m hm ↦ by
      rw [hnσ]
      exact hgap0 m hm)
    (by rw [hnσ]; exact hC0) (by positivity) hu0 (by positivity) (fun μ ↦ ⟨hv0 μ, hv1 μ⟩)
    (by simpa only [hnσ] using hK1) (by simpa only [hnσ] using hK2)
    ⟨(1 - ((L⁻¹ : ℝ) : ℂ) * ∑ n, U n * ξ n) * (ℓ : ℂ) ^ 2, fun m hm ↦ by
      have hs0 : ∑ μ, ‖σ m μ‖ ^ 2 ≠ 0 := by
        intro h0
        apply hm
        funext μ
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).1 h0 μ
          (mem_univ _)
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
          norm_eq_zero] at h'
        simp [h']
      have hden : (ℓ : ℂ) ^ 2 * ((∑ μ, ‖σ m μ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hℓC) (Complex.ofReal_ne_zero.2 hs0)
      rw [hnσ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, eq_div_iff hden]
      linear_combination ((ℓ : ℂ) ^ 2) * hξeq m⟩
    (fun h0 ↦ hzero0 fun μ ↦ by
      have h' := congrFun h0 μ
      simpa [hℓC] using h') ha A
  -- per-fibre quantities
  have hstar (m : ι → ZMod ℓ) :
      ∑ μ, star ((ℓ : ℂ) * σ m μ) * A m μ = (ℓ : ℂ) * ∑ μ, star (σ m μ) * A m μ := by
    rw [mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [star_mul', star_natCast]
    ring
  obtain ⟨s, hs⟩ : ∃ s : (ι → ZMod ℓ) → ℝ, ∀ m, ∑ μ, ‖σ m μ‖ ^ 2 = s m := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : (ι → ZMod ℓ) → ℝ, ∀ m, ∑ μ, ‖A m μ‖ ^ 2 = α m := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (ι → ZMod ℓ) → ℂ, ∀ m, ∑ μ, star (σ m μ) * A m μ = W m :=
    ⟨_, fun _ ↦ rfl⟩
  have hZ' : ‖∑ m, star (ξ m) * ((ℓ : ℂ) * W m)‖ ^ 2 / ∑ m, ‖ξ m‖ ^ 2 =
      (ℓ : ℝ) ^ 2 * (‖∑ m, star (ξ m) * W m‖ ^ 2 / ∑ m, ‖ξ m‖ ^ 2) := by
    rw [show ∑ m, star (ξ m) * ((ℓ : ℂ) * W m) = (ℓ : ℂ) * ∑ m, star (ξ m) * W m by
      rw [mul_sum]
      exact sum_congr rfl fun m _ ↦ by ring, norm_mul, Complex.norm_natCast, mul_pow,
      mul_div_assoc]
  have hY' : ∑ μ, ‖∑ m, U m * (V m μ / ℓ) * A m μ‖ ^ 2 =
      (∑ μ, ‖∑ m, U m * V m μ * A m μ‖ ^ 2) / (ℓ : ℝ) ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [show ∑ m, U m * (V m μ / ℓ) * A m μ = (∑ m, U m * V m μ * A m μ) / ℓ by
      rw [sum_div]
      exact sum_congr rfl fun m _ ↦ by ring, norm_div, Complex.norm_natCast, div_pow]
  simp only [hnσ, hstar, hW, hZ', hY'] at hfib
  simp only [norm_mul, Complex.norm_natCast, mul_pow, hs, hα] at hfib
  simp only [hW, hs, hα] at h2 h3 h4
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, ‖∑ m, star (ξ m) * W m‖ ^ 2 / ∑ m, ‖ξ m‖ ^ 2 = Z := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∑ μ, ‖∑ m, U m * V m μ * A m μ‖ ^ 2 = Y := ⟨_, rfl⟩
  rw [hZ, hY] at hfib
  rw [hZ] at h4
  rw [hY] at h5
  simp only [hα] at h1
  have e1 : ∑ m, (1 + (ℓ : ℝ) ^ 2 * s m) * α m = ∑ m, α m + (ℓ : ℝ) ^ 2 * ∑ m, s m * α m := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  have e2 : ∑ m, ((ℓ : ℝ) ^ 2 * s m * α m - (ℓ : ℝ) ^ 2 * ‖W m‖ ^ 2) =
      (ℓ : ℝ) ^ 2 * ∑ m, s m * α m - (ℓ : ℝ) ^ 2 * ∑ m, ‖W m‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  have e3 : ∑ m, (ℓ : ℝ) ^ 2 * ‖W m‖ ^ 2 = (ℓ : ℝ) ^ 2 * ∑ m, ‖W m‖ ^ 2 := (mul_sum _ _ _).symm
  have e4 : ∑ m, (s m * α m - ‖W m‖ ^ 2) = ∑ m, s m * α m - ∑ m, ‖W m‖ ^ 2 :=
    sum_sub_distrib _ _
  rw [e1, e2, e3] at hfib
  rw [e4] at h2
  rw [h1, h2, h3, h4, h5, hLdef]
  unfold landauCoercivityConst
  have hk : 0 < L⁻¹ * ((ℓ : ℝ) ^ 2)⁻¹ := by positivity
  have h := mul_le_mul_of_nonneg_left hfib hk.le
  convert h using 1
  · field_simp
    ring
  · field_simp

end Coercive

/-! ### The Landau form of block means is uniformly coercive -/

section Main

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem dotProduct_transpose_mul_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **The Bloch symbol of `B = ∂*∂ + Q′*Q′`** is `∂̂*∂̂ + Q̂′*Q̂′`. -/
theorem blochSymbol_chartLandauB (p : ι → ZMod N) :
    (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauB ℓ N ι)).blochSymbol p =
      ((chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
            (Pi.single · 1)))).blochSymbol p)ᴴ *
        (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
            (Pi.single · 1)))).blochSymbol p +
      ((chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))).blochSymbol p)ᴴ *
        (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))).blochSymbol p := by
  rw [chartMatrix_landauB, blochSymbol_add,
    isTorusInvariant_chartGradient.conjTranspose.blochSymbol_mul,
    isTorusInvariant_chartGradient.blochSymbol_conjTranspose,
    isTorusInvariant_chartSiteAverage.conjTranspose.blochSymbol_mul,
    isTorusInvariant_chartSiteAverage.blochSymbol_conjTranspose]

/-- **The block-mean Landau form is uniformly coercive** (T. Bałaban, CMP 95 (1984), 17,
Proposition 1.1, (1.90), at `U = 1`, in the units of the fine lattice): on the torus `(ℤ/ℓN)^ι`
with the straight-line average and the block mean of side `ℓ`, for every field `x` on the links,
`γ (ℓ⁻² ‖x‖² + ⟨x, Δ_v x⟩) ≤ ⟨x, 𝒜 x⟩`, `Δ_v = ∂*∂ + ∂∂*`, `𝒜 = ∂*∂ + ∂ R ∂* + a ℓ^{d-4} Q*Q`,
`γ = landauCoercivityConst ι a > 0` independent of `ℓ` and `N`. -/
theorem landauCoercivityConst_mul_le_landauFormOf {a : ℝ} (ha : 0 < a)
    (x : LatticeLink (ι → ZMod (ℓ * N)) ι → ℝ) :
    landauCoercivityConst ι a * (((ℓ : ℝ) ^ 2)⁻¹ * (x ⬝ᵥ x) +
      x ⬝ᵥ (laplacianFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)) 0 *ᵥ x)) ≤
      x ⬝ᵥ (landauFormOf (curlMatrix ι (ℓ * N))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))
        (a * (ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4) *ᵥ x) := by
  -- the real forms
  have hlap : x ⬝ᵥ (laplacianFormOf (curlMatrix ι (ℓ * N))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)) 0 *ᵥ x) =
      (curlMatrix ι (ℓ * N) *ᵥ x) ⬝ᵥ (curlMatrix ι (ℓ * N) *ᵥ x) +
      ((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ *ᵥ x) ⬝ᵥ
        ((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ *ᵥ x)
      := by
    rw [laplacianFormOf, zero_smul, add_zero, add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_mulVec]
    congr 1
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hlap, landauFormOf]
  conv_rhs =>
    rw [← star_trivial x]
    simp only [← conjTranspose_eq_transpose_of_trivial]
    rw [dotProduct_gaugeFixed_mulVec]
    simp only [star_trivial]
  -- the Bloch decomposition
  set v : (ι → ZMod N) × ((ι → ZMod ℓ) × ι) → ℂ :=
    fun j ↦ (x ((blockLinkChart ℓ N ι).symm j) : ℂ) with hv
  have hId := pow_mul_dotProduct_mulVec_self_eq_sum (blockLinkChart ℓ N ι)
    (blockLinkChart ℓ N ι) (1 : Matrix _ _ ℝ)
    (by rw [chartMatrix_one]; exact isTorusInvariant_one) x
  rw [one_mulVec, chartMatrix_one] at hId
  simp only [blochSymbol_one, one_mulVec] at hId
  have hDp := pow_mul_dotProduct_mulVec_self_eq_sum (blockPlaquetteChart ℓ N ι)
    (blockLinkChart ℓ N ι) _ isTorusInvariant_chartCurl x
  have hGp := pow_mul_dotProduct_mulVec_self_eq_sum (blockSiteChart ℓ N ι) (blockLinkChart ℓ N ι)
    (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ
    (by rw [chartMatrix_transpose]; exact isTorusInvariant_chartGradient.conjTranspose) x
  rw [chartMatrix_transpose] at hGp
  simp only [isTorusInvariant_chartGradient.blochSymbol_conjTranspose] at hGp
  have hFchart : chartMatrix (blockSiteChart ℓ N ι) (blockLinkChart ℓ N ι)
      (landauGaugeOf (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
        (Pi.single · 1))) (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))) =
      chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauProjectionOf
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))) *
      (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))))ᴴ := by
    rw [landauGaugeOf, chartMatrix_mul _ (blockSiteChart ℓ N ι), chartMatrix_transpose]
  have hFp := pow_mul_dotProduct_mulVec_self_eq_sum (blockSiteChart ℓ N ι) (blockLinkChart ℓ N ι)
    _ (by
      rw [hFchart]
      exact isTorusInvariant_chartLandauProjectionOf.mul
        isTorusInvariant_chartGradient.conjTranspose) x
  rw [hFchart] at hFp
  simp only [isTorusInvariant_chartLandauProjectionOf.blochSymbol_mul,
    isTorusInvariant_chartGradient.blochSymbol_conjTranspose,
    blochSymbol_chartLandauProjectionOf, ← mulVec_mulVec] at hFp
  have hQp := pow_mul_dotProduct_mulVec_self_eq_sum LatticeLink.equivProd (blockLinkChart ℓ N ι)
    _ isTorusInvariant_chartLineAverage x
  -- the fibre inequalities, summed over the coarse momenta
  have hsum := sum_le_sum fun p (_ : p ∈ (univ : Finset (ι → ZMod N))) ↦
    fibre_landau_coercive p (blochSymbol_chartCurl_fibreWave p)
      (blochSymbol_chartGradient_fibreWave p) (blochSymbol_chartLineAverage_fibreWave p)
      (blochSymbol_chartSiteAverage_fibreWave p)
      (by rw [← blochSymbol_chartLandauB]; exact blochSymbol_landauB_mul_landauVectors p) ha
      (blochCoeff v p)
  simp only [← mul_sum, sum_add_distrib] at hsum
  rw [← hId, ← hDp, ← hGp, ← hFp, ← hQp] at hsum
  have hNd : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) _
  refine le_of_mul_le_mul_left ?_ hNd
  calc (N : ℝ) ^ Fintype.card ι * (landauCoercivityConst ι a * (((ℓ : ℝ) ^ 2)⁻¹ * (x ⬝ᵥ x) +
        ((curlMatrix ι (ℓ * N) *ᵥ x) ⬝ᵥ (curlMatrix ι (ℓ * N) *ᵥ x) +
        ((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ *ᵥ
          x) ⬝ᵥ ((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
            (Pi.single · 1)))ᵀ *ᵥ x))))
      = landauCoercivityConst ι a * (((ℓ : ℝ) ^ 2)⁻¹ *
          ((N : ℝ) ^ Fintype.card ι * (x ⬝ᵥ x)) +
        (N : ℝ) ^ Fintype.card ι *
          ((curlMatrix ι (ℓ * N) *ᵥ x) ⬝ᵥ (curlMatrix ι (ℓ * N) *ᵥ x)) +
        (N : ℝ) ^ Fintype.card ι *
          (((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
            (Pi.single · 1)))ᵀ *ᵥ x) ⬝ᵥ ((LinearMap.toMatrix' (gradient
              (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ *ᵥ x))) := by ring
    _ ≤ _ := hsum
    _ = _ := by ring

/-- **The `k`-step block-mean Landau form is uniformly coercive** (T. Bałaban, CMP 95 (1984), 17,
Proposition 1.1, (1.90), at `U = 1`, `k` steps of side `L`, in the units of the finest
lattice): on `(ℤ/L^k N)^ι` (`towerSize L N k`) with the `k`-step straight-line average and block
mean, `γ (L^{-2k} ‖x‖² + ⟨x, Δ_v x⟩) ≤ ⟨x, 𝒜 x⟩`, `𝒜 = ∂*∂ + ∂ R ∂* + a L^{k(d-4)} Q_k*Q_k`,
with `γ = landauCoercivityConst ι a` independent of `k` and `N`. -/
theorem landauCoercivityConst_mul_le_landauFormOf_iter {L : ℕ} [NeZero L] (k : ℕ)
    {a : ℝ} (ha : 0 < a) (x : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    landauCoercivityConst ι a * (((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹ * (x ⬝ᵥ x) +
      x ⬝ᵥ (laplacianFormOf (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k)) 0 *ᵥ x)) ≤
      x ⬝ᵥ (landauFormOf (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
        (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) *ᵥ x) := by
  have hQ : LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k) =
      LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
        (linkTransport (ι := ι) (towerSize_eq (L := L) (N := N) k)).toLinearMap) :=
    congrArg _ (LinearMap.ext fun A ↦ iterLineAverage_eq_torusLineAverage_pow k A)
  have hQ' : LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k) =
      LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
        (siteTransport (ι := ι) (towerSize_eq (L := L) (N := N) k)).toLinearMap) :=
    congrArg _ (LinearMap.ext fun χ ↦ iterSiteAverage_eq_torusSiteAverage_pow k χ)
  rw [hQ, hQ']
  have key : ∀ (M : ℕ) [NeZero M] (h : M = L ^ k * N) (x : LatticeLink (ι → ZMod M) ι → ℝ),
      landauCoercivityConst ι a * (((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹ * (x ⬝ᵥ x) +
        x ⬝ᵥ (laplacianFormOf (curlMatrix ι M)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)))
          (LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
            (linkTransport (ι := ι) h).toLinearMap)) 0 *ᵥ x)) ≤
        x ⬝ᵥ (landauFormOf (curlMatrix ι M)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)))
          (LinearMap.toMatrix' ((torusLineAverage (ι := ι) (L ^ k) N).comp
            (linkTransport (ι := ι) h).toLinearMap))
          (LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
            (siteTransport (ι := ι) h).toLinearMap))
          (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) *ᵥ x) := by
    intro M _ h x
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
    exact landauCoercivityConst_mul_le_landauFormOf ha x
  exact key _ (towerSize_eq k) x

end Main

end LatticeGauge.Abelian
