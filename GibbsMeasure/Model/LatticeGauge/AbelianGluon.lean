/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbelianFeynman

/-!
# The gluon heat Hessian kernel and the reference coefficient of a sector

In the symmetric gauge `affineField f` of a constant curvature `f`, the affine family of the
Feynman-gauge family of a sector is the Feynman operator of the sector at the curvature `s f`
(`affineFamily_feynmanFamily`, `affineFamily_herm_feynmanFamily`), so by
`pointedTrace_smul_affine` the traces per cell of the twisted powers of the Hermitian Feynman
operator are the pointed traces of the powers of the operator of the Hermitian family at the
abelian backgrounds `s · affineField f`.

* `LinkFamily.exists_bounds`: every local family has bounded displacements, chain sites and chain
  masses.
* `affineFamily_pairFamily`, `affineFamily_gaugeFamily`, `affineFamily_planeFamily`: the magnetic
  restriction of the sesquilinear, gauge-fixing and plane families; `planeChain_phase`: the real
  phase of a pair of plaquette amplitudes.
* `exists_feynman_hessHeat`: **the real part of the heat coefficient of order two of the Hermitian
  Feynman operator of a sector is the coefficient along the constant curvature field `f` of the
  heat Hessian kernel `K^gl_σ = Re hessHeat (feynmanFamily q c).herm σ`, and the gluon logarithmic
  determinant coefficient is `-∫_0^∞ σ⁻¹ e^{-mσ} cf(K^gl_σ, f) dσ`.**
* `cfCoeffD_smul`: the coefficient along the constant curvature field is quadratic.
* `sectorReference_eq_hessHeat`: **the reference coefficient of a sector is
  `½ ∫_0^∞ σ⁻¹ e^{-η²σ} cf(K^gl_σ, f) dσ - q² ∫_0^∞ σ⁻¹ e^{-η²σ} cf(K^gh_σ, f) dσ`**, `K^gh_σ` the
  Faddeev–Popov heat Hessian kernel (`exists_ghost_hessHeat`).

With `re_heatCoeff_two_eq_quarter_incrementCoeffD`, each `cf(K_σ, f)` is `¼ β(σ) ∑ f²` for
kernels with the isotropic second moments `β(σ) (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`; the vanishing
zeroth moments come from the covariance of the families.
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bounds of a local family -/

omit [DecidableEq ι] in
/-- **Every local family is bounded**: its displacements and the sites of its chains have
bounded `ℓ¹` norm, and its chains bounded `ℓ¹` mass. -/
theorem LinkFamily.exists_bounds {K n : Type*} [Finite K] (F : LinkFamily K ι n) :
    ∃ R Γ : ℝ, 0 ≤ R ∧ 0 ≤ Γ ∧ (∀ m, oneNorm (F.v m) ≤ R) ∧
      (∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) ∧ ∀ m, chainL1 (F.γ m) ≤ Γ := by
  classical
  have := Fintype.ofFinite K
  have h1 : 0 ≤ ∑ m, oneNorm (F.v m) := Finset.sum_nonneg fun _ _ ↦ oneNorm_nonneg _
  have h2 : 0 ≤ ∑ m, ∑ l ∈ (F.γ m).support, oneNorm l.site :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ oneNorm_nonneg _
  refine ⟨∑ m, oneNorm (F.v m) + ∑ m, ∑ l ∈ (F.γ m).support, oneNorm l.site,
    ∑ m, chainL1 (F.γ m), by positivity, Finset.sum_nonneg fun m _ ↦ chainL1_nonneg _,
    fun m ↦ ?_, fun m l hl ↦ ?_, fun m ↦ ?_⟩
  · have := Finset.single_le_sum (f := fun m ↦ oneNorm (F.v m)) (fun _ _ ↦ oneNorm_nonneg _)
      (Finset.mem_univ m)
    linarith
  · have h3 := Finset.single_le_sum (f := fun l ↦ oneNorm l.site) (fun _ _ ↦ oneNorm_nonneg _) hl
    have h4 := Finset.single_le_sum (f := fun m ↦ ∑ l ∈ (F.γ m).support, oneNorm l.site)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ oneNorm_nonneg _) (Finset.mem_univ m)
    linarith
  · exact Finset.single_le_sum (f := fun m ↦ chainL1 (F.γ m)) (fun _ _ ↦ chainL1_nonneg _)
      (Finset.mem_univ m)

/-! ### The symmetric gauge is linear in the site -/

omit [DecidableEq ι] in
theorem affineField_site_add (f : ι → ι → ℝ) (x y : ι → ℤ) (d : ι) :
    affineField f ⟨x + y, d⟩ = affineField f ⟨x, d⟩ + affineField f ⟨y, d⟩ := by
  simp only [affineField, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem affineField_site_neg (f : ι → ι → ℝ) (x : ι → ℤ) (d : ι) :
    affineField f ⟨-x, d⟩ = -affineField f ⟨x, d⟩ := by
  simp only [affineField, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

omit [DecidableEq ι] in
theorem affineField_site_sub (f : ι → ι → ℝ) (x y : ι → ℤ) (d : ι) :
    affineField f ⟨x - y, d⟩ = affineField f ⟨x, d⟩ - affineField f ⟨y, d⟩ := by
  rw [sub_eq_add_neg, affineField_site_add, affineField_site_neg, sub_eq_add_neg]

theorem affineField_unitVec (f : ι → ι → ℝ) (κ d : ι) :
    affineField f ⟨unitVec κ, d⟩ = f κ d / 2 := by
  simp only [affineField, unitVec, Pi.single_apply]
  rw [Finset.sum_eq_single κ (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp only [↓reduceIte, Int.cast_one, mul_one]
  ring

/-! ### Affine families of sesquilinear families -/

omit [DecidableEq ι] [Fintype ι] in
/-- **The affine family of a sesquilinear family** is the sum over the pairs of amplitudes of
the monomials `δ_{v_a - v_b} (∑_j z_j e^{is⟨(γ_a + ζ_j - γ_b)(· - v_b), a⟩}) C_{ab} A_bᴴ A_a`. -/
theorem affineFamily_pairFamily {n α β : Type*} [Fintype α] [Fintype β]
    (v : α → ι → ℤ) (γ : α → LatticeLink (ι → ℤ) ι →₀ ℝ) (A : α → Matrix Unit n ℂ)
    (z : β → ℂ) (ζ : β → LatticeLink (ι → ℤ) ι →₀ ℝ) (C : α → α → ℂ)
    (a : LatticeLink (ι → ℤ) ι → ℝ) (s : ℝ) :
    LinkFamily.affineFamily (pairFamily v γ A z ζ C) a s =
      ∑ i, ∑ k, Finsupp.single (v i - v k)
        (((∑ j, z j * exp (I * (s * chainPair ((γ i + ζ j - γ k).mapDomain (linkShift (v k)))
          a))) * C i k) • ((A k)ᴴ * A i)) := by
  rw [LinkFamily.affineFamily, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pairFamily]
  rw [← Finsupp.single_finsetSum]
  congr 1
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

/-! ### The gauge-fixing family -/

/-- **The magnetic restriction of the gauge-fixing family**: its affine family in the symmetric
gauge of `f` is the gauge-fixing operator `gaugeRKernel (chargePhase q (s f))`. -/
theorem affineFamily_gaugeFamily (q : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (s : ℝ) :
    LinkFamily.affineFamily (gaugeFamily q) (affineField f) s =
      gaugeRKernel (chargePhase q (s • f)) := by
  have hd (a : ι) : f a a = 0 := by linarith [hf a a]
  rw [gaugeFamily, affineFamily_pairFamily, gaugeRKernel, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp only [Fintype.univ_unit, Finset.sum_singleton, one_mul, mul_one, add_zero,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, chainPair_sub_left, chainPair_smul_left,
    chainPair_gaugeChain_mapDomain, phase]
  congr 2
  obtain ⟨μ, i⟩ := a
  obtain ⟨ν, j⟩ := b
  cases i <;> cases j
  rotate_left 3
  · simp [gaugeShift, affineField_site_sub, affineField_unitVec, affineField_zero_dir,
      chargePhase_unitVec, hd, hf ν μ]
    ring
  all_goals simp [gaugeShift, affineField_site_neg, affineField_unitVec, affineField_zero_dir, hd]

/-! ### The plane families -/

variable [LinearOrder ι]

omit [LinearOrder ι] in
theorem chainPair_loopChain_affineField {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (μ ν : ι) (x : ι → ℤ) :
    chainPair ((loopChain μ ν).mapDomain (linkShift x)) (affineField f) = f μ ν := by
  rw [chainPair_loopChain, affineField_site_add, affineField_site_add, affineField_unitVec,
    affineField_unitVec, hf μ ν]
  ring

omit [LinearOrder ι] in
/-- **The real phase of a pair of amplitudes of a plaquette** in the symmetric gauge of `f`:
`s q (P_a - P_b)(v_b) = θ_s(-v_b, v_a) + q s F (δ_a - δ_b)`, `P_a` the transport of the amplitude
`a`, `θ_s = chargePhase q (s f)`, `F = f_{μν}` and `δ = (0, 0, 1, 1)`. -/
theorem planeChain_phase {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (q s : ℝ) (μ ν : ι)
    (a b : Fin 4) :
    s * (q * chainPair ((planeChain μ ν a).mapDomain (linkShift (plaquetteShift μ ν b)))
        (affineField f) -
      q * chainPair ((planeChain μ ν b).mapDomain (linkShift (plaquetteShift μ ν b)))
        (affineField f)) =
      chargePhase q (s • f) (-plaquetteShift μ ν b) (plaquetteShift μ ν a) +
        q * (s * f μ ν) * ((![0, 0, 1, 1] : Fin 4 → ℝ) a - (![0, 0, 1, 1] : Fin 4 → ℝ) b) := by
  have hμ : f μ μ = 0 := by linarith [hf μ μ]
  have hν : f ν ν = 0 := by linarith [hf ν ν]
  have hP (x : ι → ℤ) (a : Fin 4) := congrFun (chainPair_planeChain μ ν x (affineField f)) a
  rw [hP, hP]
  fin_cases a <;> fin_cases b <;>
    simp [plaquetteShift, affineField_site_add, affineField_site_neg, affineField_unitVec,
      affineField_zero_dir, chargePhase_unitVec, hμ, hν, hf μ ν] <;> ring

theorem half_exp_add_half_exp (X Y Z : ℝ) :
    1 / 2 * exp (I * ((X + Z + Y : ℝ) : ℂ)) + 1 / 2 * exp (I * ((X + Z - Y : ℝ) : ℂ)) =
      (Real.cos Y : ℂ) * exp ((Z : ℂ) * I) * exp ((X : ℂ) * I) := by
  have e1 : exp (I * ((X + Z + Y : ℝ) : ℂ)) = exp ((Y : ℂ) * I) * exp ((Z : ℂ) * I) *
      exp ((X : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : exp (I * ((X + Z - Y : ℝ) : ℂ)) = exp (-(Y : ℂ) * I) * exp ((Z : ℂ) * I) *
      exp ((X : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, Complex.ofReal_cos, Complex.cos]
  ring

/-- The scalar identity of a pair of amplitudes of a plaquette. -/
theorem plane_pair_scalar {s q c F Pa Pb θ da db : ℝ} (C σa σb : ℂ)
    (hR : s * (q * Pa - q * Pb) = θ + q * (s * F) * (da - db)) :
    (1 / 2 * exp (I * (s * ((q * Pa + (c + q / 2) * F - q * Pb : ℝ) : ℂ))) +
        1 / 2 * exp (I * (s * ((q * Pa + -(c - q / 2) * F - q * Pb : ℝ) : ℂ)))) * C *
        (σb * σa) =
      (Real.cos (c * (s * F)) : ℂ) * exp (((q * (s * F) / 2 : ℝ) : ℂ) * I) * C *
        exp ((θ : ℂ) * I) * (σb * exp (-(I * ((q * (s * F) * db : ℝ) : ℂ))) *
          (σa * exp (I * ((q * (s * F) * da : ℝ) : ℂ)))) := by
  set X := θ + q * (s * F) * (da - db)
  have e1 : (s : ℂ) * ((q * Pa + (c + q / 2) * F - q * Pb : ℝ) : ℂ) =
      ((X + q * (s * F) / 2 + c * (s * F) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    linear_combination hR
  have e2 : (s : ℂ) * ((q * Pa + -(c - q / 2) * F - q * Pb : ℝ) : ℂ) =
      ((X + q * (s * F) / 2 - c * (s * F) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    linear_combination hR
  have hE : exp ((X : ℂ) * I) = exp ((θ : ℂ) * I) * exp (-(I * ((q * (s * F) * db : ℝ) : ℂ))) *
      exp (I * ((q * (s * F) * da : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [X]
    push_cast
    ring
  rw [e1, e2, half_exp_add_half_exp, hE]
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem planeRow_eq (μ ν : ι) (a : Fin 4) :
    planeRow μ ν a = rowVec (plaquetteDir μ ν a) ((![1, 1, -1, -1] : Fin 4 → ℂ) a) := by
  fin_cases a <;> rfl

theorem plaquetteCoef_eq (q F : ℝ) (a : Fin 4) :
    plaquetteCoef q F a = (![1, 1, -1, -1] : Fin 4 → ℂ) a *
      exp (I * ((q * F * (![0, 0, 1, 1] : Fin 4 → ℝ) a : ℝ) : ℂ)) := by
  fin_cases a <;> simp [plaquetteCoef]

theorem conj_exp_I_mul (r : ℝ) : conj (exp (I * (r : ℂ))) = exp (-(I * (r : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem conj_signVec (a : Fin 4) :
    conj ((![1, 1, -1, -1] : Fin 4 → ℂ) a) = (![1, 1, -1, -1] : Fin 4 → ℂ) a := by
  fin_cases a <;> simp

omit [Fintype ι] in
theorem planeFamily_of_not_lt (q c : ℝ) {μ ν : ι} (h : ¬μ < ν) (s : ℝ)
    (a : LatticeLink (ι → ℤ) ι → ℝ) :
    LinkFamily.affineFamily (planeFamily q c μ ν) a s = 0 := by
  simp [planeFamily, LinkFamily.affineFamily, pairFamily, h]

/-- **The magnetic restriction of a plane family**: for `μ < ν` its affine family in the symmetric
gauge of `f` is the plane operator of the curvature `s f`. -/
theorem affineFamily_planeFamily (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {μ ν : ι} (h : μ < ν) (s : ℝ) :
    LinkFamily.affineFamily (planeFamily q c μ ν) (affineField f) s =
      planeRKernel (chargePhase q (s • f)) (planePhase q c ((s • f) μ ν)) (plaquetteShift μ ν)
        (plaquetteRow q (s • f) μ ν) := by
  rw [planeFamily, affineFamily_pairFamily, planeRKernel]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [planeRow_eq, planeRow_eq, plaquetteRow_eq, plaquetteRow_eq, rowVec_conjTranspose_mul_rowVec,
    rowVec_conjTranspose_mul_rowVec, smul_smul, smul_smul, smul_smul]
  congr 1
  have hR := planeChain_phase hf q s μ ν a b
  have hL := chainPair_loopChain_affineField hf μ ν (plaquetteShift μ ν b)
  simp only [Pi.smul_apply, smul_eq_mul, Fintype.sum_bool, h, ↓reduceIte, Bool.false_eq_true,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, chainPair_sub_left,
    chainPair_add_left, chainPair_smul_left, hL]
  rw [plaquetteCoef_eq, plaquetteCoef_eq, map_mul, conj_signVec, conj_exp_I_mul, planePhase,
    phase]
  exact plane_pair_scalar _ _ _ hR

/-! ### The Feynman-gauge family -/

/-- **The magnetic restriction of the Feynman-gauge family**: its affine family in the symmetric
gauge of `f` is the Feynman operator `feynmanRKernel q c (s f)` of the sector. -/
theorem affineFamily_feynmanFamily (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (s : ℝ) :
    LinkFamily.affineFamily (feynmanFamily q c) (affineField f) s =
      feynmanRKernel q c (s • f) := by
  rw [feynmanFamily, LinkFamily.affineFamily_add, LinkFamily.affineFamily_indexed,
    Fintype.sum_prod_type, affineFamily_gaugeFamily q hf, feynmanRKernel]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with h
  · exact affineFamily_planeFamily q c hf h s
  · exact planeFamily_of_not_lt q c h s _

/-- **The magnetic restriction of the Hermitian Feynman-gauge family** is the Hermitian part of
the Feynman operator of the sector. -/
theorem affineFamily_herm_feynmanFamily (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (s : ℝ) :
    LinkFamily.affineFamily (feynmanFamily q c).herm (affineField f) s =
      hermK (feynmanRKernel q c (s • f)) := by
  rw [LinkFamily.affineFamily_herm (isCovariant_feynmanFamily q c) (fun a b ↦ f a b / 2)
    (intPhase_self _ fun a b ↦ by rw [hf a b, neg_div]) (affineField_linkShift f) s,
    affineFamily_feynmanFamily q c hf s]

/-- **The gluon heat Hessian kernel**: there is a kernel jet `J` of the Hermitian Feynman
operator of the sector, with symbols `gluonH1`, `gluonH2`, such that the real part of its heat
coefficient of order two is the coefficient along the constant curvature field `f` of the heat
Hessian kernel `K_σ = Re hessHeat (feynmanFamily q c).herm σ` of the Hermitian Feynman-gauge
family at abelian backgrounds; the gluon logarithmic determinant coefficient is
`-∫_0^∞ σ⁻¹ e^{-mσ} cf(K_σ, f) dσ`. -/
theorem exists_feynman_hessHeat (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    ∃ J : KJet ι ι, (∀ κ, symb J.k₁ κ = gluonH1 q f κ) ∧
      (∀ κ, symb J.k₂ κ = gluonH2 q c f κ) ∧
      (∀ σ : ℝ, (heatCoeff (fun a b ↦ q / 2 * f a b) J σ 2).re =
        cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) f) ∧
      ∀ m : ℝ, 0 < m → MagneticSymbol.logDetCoeff (fun a b ↦ q / 2 * f a b) (gluonH1 q f)
        (gluonH2 q c f) m = -∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
          cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) f := by
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  obtain ⟨J, r, M, B, D, hJ, hsupp, -, hB, h0, hD, hD0, hD2⟩ :=
    (isExpFamily_feynman q c f).exists_jet
  have hsymb (s : ℝ) (κ : ι → ℝ) : symb (hermK (feynmanRKernel q c (s • f))) κ =
      gluonSymbol q c (s • f) κ := symb_hermK_feynmanRKernel q c (smul_antisymm hf s) κ
  have hDeq (s : ℝ) (κ : ι → ℝ) (ρ σ : ι) : D s κ ρ σ = gluonSymbolDeriv q c f s κ ρ σ := by
    have h1 := hasDerivAt_matrix_apply (hD s κ) ρ σ
    have e : (fun t ↦ symb (hermK (feynmanRKernel q c (t • f))) κ ρ σ) =
        fun t ↦ gluonSymbol q c (t • f) κ ρ σ := funext fun t ↦ by rw [hsymb]
    rw [e] at h1
    exact h1.unique (hasDerivAt_gluonSymbol_apply q c f κ ρ σ s)
  have hJ1 (κ : ι → ℝ) : symb J.k₁ κ = gluonH1 q f κ := by
    ext ρ σ
    rw [← hD0 κ, hDeq 0 κ ρ σ, gluonSymbolDeriv_zero]
  have hJ2 (κ : ι → ℝ) : symb J.k₂ κ = gluonH2 q c f κ := by
    ext ρ σ
    have h1 := hasDerivAt_matrix_apply (hD2 κ) ρ σ
    have e : (fun t ↦ D t κ ρ σ) = fun t ↦ gluonSymbolDeriv q c f t κ ρ σ :=
      funext fun t ↦ hDeq t κ ρ σ
    rw [e] at h1
    have := h1.unique (hasDerivAt_gluonSymbolDeriv_apply q c f κ ρ σ)
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    linear_combination this / 2
  have heq (s : ℝ) := affineFamily_herm_feynmanFamily q c hf s
  have hTheta : (fun a b ↦ q / 2 * f a b) = fun a b ↦ q * (f a b / 2) := by
    funext a b
    ring
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := (feynmanFamily (ι := ι) q c).herm.exists_bounds
  have hcf (σ : ℝ) : (heatCoeff (fun a b ↦ q / 2 * f a b) J σ 2).re =
      cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) f := by
    rw [hTheta]
    exact re_heatCoeff_two_eq_cfCoeffD (isCovariant_feynmanFamily q c).herm f J hJ
      (fun s _ ↦ by rw [heq s]; exact hsupp s) (fun s hs ↦ by rw [heq s]; exact hB s hs) hR hv
      hγ hΓ0 hΓ σ
  refine ⟨J, hJ1, hJ2, hcf, fun m hm ↦ ?_⟩
  have h₀ (κ : ι → ℝ) : symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [h0, hsymb 0, zero_smul, gluonSymbol_zero]
  have := logDetCoeff_eq_properTime_heatCoeff _ hΘ J h₀ hJ hm
  rw [show symb J.k₁ = gluonH1 q f from funext hJ1,
    show symb J.k₂ = gluonH2 q c f from funext hJ2] at this
  rw [this]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  simp only [hcf]

/-! ### The reference coefficient of a sector -/

omit [LinearOrder ι] [DecidableEq ι] in
theorem affineField_smul (q : ℝ) (f : ι → ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    affineField (q • f) b = q * affineField f b := by
  simp only [affineField, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  ring

omit [LinearOrder ι] [DecidableEq ι] in
/-- The coefficient along the constant curvature field is quadratic in the curvature. -/
theorem cfCoeffD_smul (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ) (q : ℝ)
    (f : ι → ι → ℝ) : cfCoeffD K (q • f) = q ^ 2 * cfCoeffD K f := by
  simp only [cfCoeffD, affineField_smul]
  rw [show (fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      K p.1 p.2 * (q * affineField f p.1) * (q * affineField f p.2)) =
      fun p ↦ q ^ 2 * (K p.1 p.2 * affineField f p.1 * affineField f p.2) from
    funext fun p ↦ by ring, tsum_mul_left]
  ring

/-- **The reference coefficient of a sector is the proper-time transform of the coefficients along
the constant curvature field of the heat Hessian kernels** of the Hermitian Feynman-gauge family
of charge `q` and mean charge `c` and of the Faddeev–Popov family:
`sectorReference q c f η = ½ ∫_0^∞ σ⁻¹ e^{-η²σ} cf(K^gl_σ, f) dσ -
q² ∫_0^∞ σ⁻¹ e^{-η²σ} cf(K^gh_σ, f) dσ`. -/
theorem sectorReference_eq_hessHeat (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {η : ℝ} (hη : 0 < η) :
    sectorReference q c f η =
      1 / 2 * (∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          cfCoeffD (fun b b' ↦ (hessHeat (feynmanFamily q c).herm σ b b').re) f) -
        q ^ 2 * ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
          cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) f := by
  obtain ⟨-, -, -, -, hgl⟩ := exists_feynman_hessHeat q c hf
  obtain ⟨-, -, -, -, hgh⟩ := exists_ghost_hessHeat (ι := ι) q hf
  rw [sectorReference, hgl _ (by positivity), hgh _ (by positivity)]
  have e : ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
      cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) (q • f) =
      q ^ 2 * ∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(η ^ 2 * σ)) *
        cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) f := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext σ
    rw [cfCoeffD_smul]
    ring
  rw [e]
  ring

end LatticeGauge
