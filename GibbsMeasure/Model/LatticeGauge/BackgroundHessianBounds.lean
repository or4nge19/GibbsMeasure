/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianOperator
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianCurvature
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.CoercivePerturbation

/-!
# Sharp trace bounds for the raw Wilson Hessian

Research reconstruction rs58 (1.4)–(1.9): rotate the actual Hessian generators before
comparing with the positive square curl. The trace error then has coefficient one
times the squared boundary trace mass. Counting boundary slots retains periodic
coincidences and all plaquettes crossing a Dirichlet boundary.

The increments of a plaquette read its four links (`curlIncrements_congr_of_plaquetteLinks`), so
fields that no plaquette of `P` reads together have no mixed Hessian term
(`backgroundHessian_add_of_plaquetteLinks`).
-/

@[expose] public section

open Complex
open scoped ComplexOrder InnerProductSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι]
  (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- The raw Hessian as the trace of the second derivative of its rotated generators.
This is the exact identity used in rs58 (1.4). -/
theorem backgroundHessian_eq_sum_curlIncrements (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundHessian e W τ P Y = ∑ p ∈ P,
      τ (List.expProdDeriv₂ (curlIncrements e W Y p) *
        ((plaquetteHolonomy e W p : unitary A) : A)) := by
  rw [backgroundHessian_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [backgroundGenerators_squareWord_eq, expProdDeriv₂_map_I_smul, neg_mul, map_neg,
    neg_neg, trace_expProdDeriv₂_unitaryConj_rotate τ htr]
  rfl

/-- **The increments of a plaquette read its four links**: two fields that agree on the links
`(x, μ)`, `(x, ν)`, `(x + e_μ, ν)`, `(x + e_ν, μ)` of the plaquette `p = (x, μ, ν)` have the same
increments (`curlIncrements`). -/
theorem curlIncrements_congr_of_plaquetteLinks {Y Z : LatticeLink X ι → selfAdjoint A}
    (p : LatticePlaquette X ι)
    (h : ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], Y l = Z l) :
    curlIncrements e W Y p = curlIncrements e W Z p := by
  simp only [curlIncrements, h ⟨p.site, p.dir1⟩ (by simp), h ⟨p.site, p.dir2⟩ (by simp),
    h ⟨p.site + e p.dir1, p.dir2⟩ (by simp), h ⟨p.site + e p.dir2, p.dir1⟩ (by simp)]

/-- **Fields with disjoint plaquette links have no mixed Hessian term**: if on every plaquette of
`P` one of `Y`, `Z` vanishes on its four links, the Hessian of the plaquette action at the
background `W` is additive, `H(Y + Z) = H(Y) + H(Z)` (`backgroundHessian_eq_sum_curlIncrements`,
`curlIncrements_congr_of_plaquetteLinks`). On a torus, `backgroundHessian_add_of_disjoint_reads`
is the case of fields that vanish on the links based within `torusDist ≤ 1` of the plaquette. -/
theorem backgroundHessian_add_of_plaquetteLinks (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y Z : LatticeLink X ι → selfAdjoint A)
    (h : ∀ p ∈ P,
      (∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], Y l = 0) ∨
      (∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], Z l = 0)) :
    backgroundHessian e W τ P (Y + Z) =
      backgroundHessian e W τ P Y + backgroundHessian e W τ P Z := by
  simp only [backgroundHessian_eq_sum_curlIncrements e W τ htr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases h p hp with hY | hZ
  · have h₀ := curlIncrements_congr_of_plaquetteLinks e W (Z := 0) p fun l hl ↦ hY l hl
    have h₁ := curlIncrements_congr_of_plaquetteLinks e W (Y := Y + Z) (Z := Z) p
      fun l hl ↦ by simp [hY l hl]
    rw [h₁, h₀]
    simp [curlIncrements, List.expProdDeriv₂]
  · have h₀ := curlIncrements_congr_of_plaquetteLinks e W (Z := 0) p fun l hl ↦ hZ l hl
    have h₁ := curlIncrements_congr_of_plaquetteLinks e W (Y := Y + Z) (Z := Y) p
      fun l hl ↦ by simp [hZ l hl]
    rw [h₁, h₀]
    simp [curlIncrements, List.expProdDeriv₂]

variable [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
/-- Rotating the plaquette generators preserves their boundary trace mass. -/
theorem sum_sqrt_trace_curlIncrements (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) :
    ((curlIncrements e W Y p).map fun z ↦ Real.sqrt (τ (star z * z)).re).sum =
      ((pathLinks e p.site (squareWord p)).map fun l ↦
        Real.sqrt (τ ((Y l : A) ^ 2)).re).sum := by
  have h₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  simp only [curlIncrements, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, star_neg, neg_mul_neg, unitaryConj_apply,
    τ.map_star_unitary_conj_mul htr (W _).2, selfAdjoint.star_val_eq, pow_two,
    squareWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget, ↓reduceIte,
    Bool.false_eq_true, h₁, h₂]
  ring

/-- Sharp trace error, rs58 (1.6), before the four-slot Cauchy–Schwarz bound.
The positive comparison is the square curl of the rotated generators. -/
theorem abs_backgroundHessian_sub_sum_covariantSquareCurl_le (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    |backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)) P Y -
      ∑ p ∈ P, (τ (covariantSquareCurl e W (fun l ↦ (Y l : A))
        p.site p.dir1 p.dir2 ^ 2)).re| ≤
      ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((curlIncrements e W Y p).map fun z ↦ Real.sqrt (τ (star z * z)).re).sum ^ 2 := by
  let τℝ : A →L[ℝ] ℝ := Complex.reCLM.comp
    ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
  have htrℝ : ∀ a b, τℝ (a * b) = τℝ (b * a) := fun a b ↦ congrArg Complex.re (htr a b)
  rw [backgroundHessian_eq_sum_curlIncrements e W τℝ htrℝ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have ht := List.trace_expProdDeriv₂_sub_sum_mul_sum τℝ htrℝ (curlIncrements e W Y p)
  rw [map_sub, sub_eq_zero, sum_curlIncrements] at ht
  change |τℝ _ - τℝ _| ≤ _
  rw [pow_two, ← ht, ← map_sub]
  rw [show List.expProdDeriv₂ (curlIncrements e W Y p) *
      ((plaquetteHolonomy e W p : unitary A) : A) -
      List.expProdDeriv₂ (curlIncrements e W Y p) =
      List.expProdDeriv₂ (curlIncrements e W Y p) *
        (((plaquetteHolonomy e W p : unitary A) : A) - 1) by rw [mul_sub, mul_one]]
  exact (Complex.abs_re_le_norm _).trans (List.norm_trace_expProdDeriv₂_mul_le τ htr _ _)

/-- The positive square curl is nonnegative and bounded by the four boundary slots. -/
theorem trace_covariantSquareCurl_sq_le (τ : A →ₚ[ℂ] ℂ)
    (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) :
    0 ≤ (τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re ∧
    (τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re ≤
      ((curlIncrements e W Y p).map fun z ↦ Real.sqrt (τ (star z * z)).re).sum ^ 2 := by
  have hs : IsSelfAdjoint (curlIncrements e W Y p).sum :=
    isSelfAdjoint_list_sum (isSelfAdjoint_of_mem_curlIncrements e W Y p)
  have ht := τ.sqrt_re_map_star_sum_mul_sum_le (curlIncrements e W Y p)
  have hn := τ.re_map_star_mul_self_nonneg (curlIncrements e W Y p).sum
  rw [hs.star_eq, sum_curlIncrements, ← pow_two] at ht hn
  exact ⟨hn, (Real.sq_sqrt hn).symm.trans_le
    (sq_le_sq₀ (Real.sqrt_nonneg _) (List.sum_nonneg fun _ hz ↦ by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hz
      exact Real.sqrt_nonneg _) |>.2 ht)⟩

/-- The trace mass of all rotated plaquette generators, with the exact incidence count.
This is the summation step of rs58 (1.7), on any finite lattice. -/
theorem sum_sq_trace_curlIncrements_le [Fintype X] [Fintype ι] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (Y : LatticeLink X ι → selfAdjoint A) :
    ∑ p : LatticePlaquette X ι,
      ((curlIncrements e W Y p).map fun z ↦ Real.sqrt (τ (star z * z)).re).sum ^ 2 ≤
      8 * (Fintype.card ι - 1 : ℕ) * ∑ l, (τ ((Y l : A) ^ 2)).re := by
  classical
  simp_rw [sum_sqrt_trace_curlIncrements e W τ htr]
  have h := sum_sq_sum_map_pathLinks_le e Finset.univ
    (fun l ↦ Real.sqrt (τ ((Y l : A) ^ 2)).re)
    (m := 2 * (Fintype.card ι - 1)) fun l ↦ (sum_count_pathLinks_squareWord e l).le
  have hs (l : LatticeLink X ι) :
      Real.sqrt (τ ((Y l : A) ^ 2)).re ^ 2 = (τ ((Y l : A) ^ 2)).re := by
    refine Real.sq_sqrt ?_
    simpa only [selfAdjoint.star_val_eq, pow_two] using
      τ.re_map_star_mul_self_nonneg (Y l : A)
  simp only [hs, Nat.cast_mul, Nat.cast_ofNat] at h
  convert h using 1
  ring

omit [PartialOrder A] [StarOrderedRing A] in
/-- A zero-extended Dirichlet field has no plaquette variation away from the stars of its
domain. Crossing bonds are included through `LatticeLink.Meets`. -/
theorem curlIncrements_eq_zero_of_not_meets (S : Set X)
    {Y : LatticeLink X ι → selfAdjoint A} (hY : ∀ l, ¬ l.Meets e S → Y l = 0)
    {p : LatticePlaquette X ι} (hp : ¬ p.Meets e S) :
    curlIncrements e W Y p = [0, 0, 0, 0] := by
  simp only [LatticePlaquette.Meets, not_or] at hp
  have hcomm : p.site + e p.dir2 + e p.dir1 = p.site + e p.dir1 + e p.dir2 := by abel
  have h₁ := hY ⟨p.site, p.dir1⟩ (by simp [LatticeLink.Meets, hp.1, hp.2.1])
  have h₂ := hY ⟨p.site + e p.dir1, p.dir2⟩
    (by simp [LatticeLink.Meets, hp.2.1, hp.2.2.2])
  have h₃ := hY ⟨p.site + e p.dir2, p.dir1⟩
    (by simp [LatticeLink.Meets, hp.2.2.1, hp.2.2.2, hcomm])
  have h₄ := hY ⟨p.site, p.dir2⟩ (by simp [LatticeLink.Meets, hp.1, hp.2.2.1])
  simp [curlIncrements, h₁, h₂, h₃, h₄]

/-- The raw Wilson form on an arbitrary Dirichlet support, rs58 (1.7).
Only plaquettes meeting the support require curvature control. -/
theorem backgroundHessian_bounds_of_support [Fintype X] [Fintype ι]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (S : Set X)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e S →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink X ι → selfAdjoint A) (hY : ∀ l, ¬ l.Meets e S → Y l = 0) :
    -(8 * (Fintype.card ι - 1 : ℕ) * ε * ∑ l, (τ ((Y l : A) ^ 2)).re) ≤
      backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ))
        Finset.univ Y ∧
    backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ))
        Finset.univ Y ≤
      8 * (Fintype.card ι - 1 : ℕ) * (1 + ε) * ∑ l, (τ ((Y l : A) ^ 2)).re := by
  classical
  have hm := sum_sq_trace_curlIncrements_le e W τ htr Y
  have he := abs_backgroundHessian_sub_sum_covariantSquareCurl_le e W τ htr Finset.univ Y
  have hw : ∑ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((curlIncrements e W Y p).map fun z ↦ Real.sqrt (τ (star z * z)).re).sum ^ 2 ≤
      ε * ∑ p : LatticePlaquette X ι,
        ((curlIncrements e W Y p).map fun z ↦ Real.sqrt (τ (star z * z)).re).sum ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp : p.Meets e S
    · exact mul_le_mul_of_nonneg_right (hW p hp) (sq_nonneg _)
    · simp [curlIncrements_eq_zero_of_not_meets e W S hY hp]
  have he' := (abs_le.1 (he.trans (hw.trans (mul_le_mul_of_nonneg_left hm hε))))
  have hc₀ : 0 ≤ ∑ p : LatticePlaquette X ι,
      (τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re :=
    Finset.sum_nonneg fun p _ ↦ (trace_covariantSquareCurl_sq_le e W τ Y p).1
  have hc₁ : ∑ p : LatticePlaquette X ι,
      (τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re ≤
      8 * (Fintype.card ι - 1 : ℕ) * ∑ l, (τ ((Y l : A) ^ 2)).re :=
    (Finset.sum_le_sum fun p _ ↦ (trace_covariantSquareCurl_sq_le e W τ Y p).2).trans hm
  constructor <;> nlinarith only [he'.1, he'.2, hc₀, hc₁]

/-- The level-zero massive raw Wilson form, rs58 (1.8)–(1.9), with the printed constants.
The statement applies to every finite lattice and arbitrary Dirichlet support. -/
theorem backgroundHessian_add_mass_bounds [Fintype X] [Fintype ι] [Nonempty ι]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (S : Set X)
    {a ε : ℝ} (_ha : 0 < a) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ min 1 (a / (16 * Fintype.card ι)))
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e S →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink X ι → selfAdjoint A) (hY : ∀ l, ¬ l.Meets e S → Y l = 0) :
    (a / 2) * ∑ l, (τ ((Y l : A) ^ 2)).re ≤
      backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ))
        Finset.univ Y + a * ∑ l, (τ ((Y l : A) ^ 2)).re ∧
    backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ))
        Finset.univ Y + a * ∑ l, (τ ((Y l : A) ^ 2)).re ≤
      (a + 16 * Fintype.card ι) * ∑ l, (τ ((Y l : A) ^ 2)).re := by
  have h := backgroundHessian_bounds_of_support e W τ htr S hε hW Y hY
  have hN : 0 ≤ ∑ l, (τ ((Y l : A) ^ 2)).re := Finset.sum_nonneg fun l _ ↦ by
    simpa only [pow_two, selfAdjoint.star_val_eq] using
      τ.re_map_star_mul_self_nonneg (Y l : A)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι :=
    Nat.cast_le.2 (Nat.sub_le _ _)
  have hsmall := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Fintype.card ι)).1
    (le_min_iff.1 hε₁).2
  have hl : 8 * (Fintype.card ι - 1 : ℕ) * ε ≤ a / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hc hε, hsmall]
  have hu : 8 * (Fintype.card ι - 1 : ℕ) * (1 + ε) ≤ 16 * Fintype.card ι := by
    nlinarith only [hc, le_min_iff.1 hε₁ |>.1,
      mul_le_mul_of_nonneg_left (le_min_iff.1 hε₁).1
        (Nat.cast_nonneg (Fintype.card ι - 1) : (0 : ℝ) ≤ (Fintype.card ι - 1 : ℕ))]
  constructor <;> nlinarith only [h.1, h.2, mul_le_mul_of_nonneg_right hl hN,
    mul_le_mul_of_nonneg_right hu hN]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open Classical in
omit W [PartialOrder A] [StarOrderedRing A] [CompleteSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Trace-orthonormal colours give actual Dirichlet coordinates, including on the empty
support. This constructs the coordinate map and proves its norm and support identities. -/
theorem exists_dirichlet_trace_coordinates [Fintype X] [Fintype ι]
    {κ : Type*} [Fintype κ] (τ : A →L[ℝ] ℝ) (b : κ → selfAdjoint A)
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) (S : Set X) :
    let s := Finset.univ.filter fun l : LatticeLink X ι ↦ l.Meets e S
    ∃ φ : EuclideanSpace ℝ (s × κ) →L[ℝ] (LatticeLink X ι → selfAdjoint A),
      (∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) ∧
      (∀ u, ∑ l, τ ((φ u l : A) ^ 2) = ‖u‖ ^ 2) ∧
      (∀ u l, ¬ l.Meets e S → φ u l = 0) := by
  classical
  intro s
  let Φ : EuclideanSpace ℝ (s × κ) →ₗ[ℝ] (LatticeLink X ι → selfAdjoint A) :=
    LinearMap.pi fun l ↦ if h : l ∈ s then
      ∑ i, (EuclideanSpace.proj (⟨l, h⟩, i)).toLinearMap.smulRight (b i) else 0
  let φ := Φ.toContinuousLinearMap
  have hφ (u : EuclideanSpace ℝ (s × κ)) (l : LatticeLink X ι) :
      φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0 := by
    simp only [φ, LinearMap.coe_toContinuousLinearMap', Φ, LinearMap.pi_apply]
    split_ifs <;> simp
  have hrow (v : κ → ℝ) : τ ((∑ i, v i • (b i : A)) ^ 2) = ∑ i, v i ^ 2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm,
      map_smul, smul_eq_mul, hb]
    simp
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro u
    simp_rw [hφ]
    have he (l : LatticeLink X ι) :
        τ ((↑(if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) : A) ^ 2) =
          if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) ^ 2 else 0 := by
      split_ifs <;> simp [selfAdjoint.val_smul, hrow]
    simp_rw [he]
    rw [Finset.sum_congr_set (s : Set (LatticeLink X ι))
      (fun l ↦ if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) ^ 2 else 0)
      (fun l : s ↦ ∑ i, u (l, i) ^ 2) (fun _ hl ↦ dite_eq_left hl)
      (fun _ hl ↦ dite_eq_right hl)]
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  · intro u l hl
    rw [hφ, dite_eq_right (by simpa only [s, Finset.mem_filter, Finset.mem_univ,
      true_and] using hl)]

/-- The actual massive Hessian operator is invertible on every closed Dirichlet fluctuation
space, with the rs58 (1.9) bounds. The coordinate hypothesis identifies its Hilbert norm with
the trace norm; it is an equality, and does not assert coercivity. -/
theorem backgroundHessianOp_add_mass_spec [Fintype X] [Fintype ι] [Nonempty ι]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (S : Set X)
    (φ : E →L[ℝ] (LatticeLink X ι → selfAdjoint A))
    (hφ : ∀ u, ∑ l, (τ ((φ u l : A) ^ 2)).re = ‖u‖ ^ 2)
    (hS : ∀ u l, ¬ l.Meets e S → φ u l = 0)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ min 1 (a / (16 * Fintype.card ι)))
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e S →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) :
    let τℝ := Complex.reCLM.comp
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
    let K := backgroundHessianOp e W τℝ Finset.univ φ + a • 1
    IsUnit K ∧ (∀ u, a / 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ ∧
      ⟪K u, u⟫_ℝ ≤ (a + 16 * Fintype.card ι) * ‖u‖ ^ 2) ∧
      ‖K‖ ≤ a + 16 * Fintype.card ι ∧ ‖Ring.inverse K‖ ≤ 2 / a ∧
      ‖1 - (a + 16 * Fintype.card ι)⁻¹ • K‖ ≤
        1 - a / (2 * (a + 16 * Fintype.card ι)) := by
  dsimp only
  let τℝ := Complex.reCLM.comp
    ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
  let K := backgroundHessianOp e W τℝ Finset.univ φ + a • 1
  have hb (u : E) : a / 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ ∧
      ⟪K u, u⟫_ℝ ≤ (a + 16 * Fintype.card ι) * ‖u‖ ^ 2 := by
    have h := backgroundHessian_add_mass_bounds e W τ htr S ha hε hε₁ hW (φ u) (hS u)
    simpa only [K, _root_.add_apply, _root_.smul_apply,
      _root_.one_apply_eq_self, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, inner_backgroundHessianOp_self, hφ,
      starRingEnd_apply, star_trivial] using h
  have hKu : IsUnit K := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map K
    (c := ⟨a / 2, (half_pos ha).le⟩) (half_pos ha) fun u ↦ by
      exact (show ‖u‖ ^ 2 * (a / 2) ≤ ⟪K u, u⟫_ℝ by
        simpa only [mul_comm] using (hb u).1).trans (le_abs_self _)
  have hsym : (K : E →ₗ[ℝ] E).IsSymmetric := by
    intro u v
    change ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ
    simp only [K, _root_.add_apply, _root_.smul_apply,
      _root_.one_apply_eq_self, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hs := isSymmetric_backgroundHessianOp e W τℝ Finset.univ φ u v
    change ⟪backgroundHessianOp e W τℝ Finset.univ φ u, v⟫_ℝ =
      ⟪u, backgroundHessianOp e W τℝ Finset.univ φ v⟫_ℝ at hs
    exact congrArg (fun r : ℝ ↦ r + a * ⟪u, v⟫_ℝ) hs
  refine ⟨hKu, hb, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_abs_inner_self_le hsym (by positivity)
    intro u
    rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ a / 2 * ‖u‖ ^ 2).trans (hb u).1)]
    exact (hb u).2
  · apply (Ring.inverse K).opNorm_le_bound (by positivity : (0 : ℝ) ≤ 2 / a)
    intro u
    have h := ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive
      (fun v ↦ by simpa only [real_inner_comm] using (hb v).1) (Ring.inverse K u)
    have hc : K (Ring.inverse K u) = u :=
      congrArg (fun T : E →L[ℝ] E ↦ T u) (Ring.mul_inverse_cancel K hKu)
    rw [hc] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [h]
  · let t : ℝ := a + 16 * Fintype.card ι
    have ht : 0 < t := by dsimp [t]; positivity
    have hq : 0 ≤ 1 - a / (2 * t) := by
      rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < 2 * t)]
      dsimp [t]
      linarith [Nat.cast_nonneg (Fintype.card ι) (α := ℝ)]
    have hsB : ((1 - t⁻¹ • K : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
      intro u v
      change ⟪(1 - t⁻¹ • K) u, v⟫_ℝ = ⟪u, (1 - t⁻¹ • K) v⟫_ℝ
      simp only [_root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      have hs := hsym u v
      change ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ at hs
      exact congrArg (fun r : ℝ ↦ ⟪u, v⟫_ℝ - t⁻¹ * r) hs
    apply ContinuousLinearMap.opNorm_le_of_abs_inner_self_le hsB hq
    intro u
    have hu := mul_le_mul_of_nonneg_left (hb u).2 (inv_nonneg.2 ht.le)
    have hl := mul_le_mul_of_nonneg_left (hb u).1 (inv_nonneg.2 ht.le)
    change t⁻¹ * ⟪K u, u⟫_ℝ ≤ t⁻¹ * (t * ‖u‖ ^ 2) at hu
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hu
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self,
      inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    rw [abs_of_nonneg (sub_nonneg.2 hu)]
    calc
      ‖u‖ ^ 2 - t⁻¹ * ⟪K u, u⟫_ℝ ≤ ‖u‖ ^ 2 - t⁻¹ * (a / 2 * ‖u‖ ^ 2) :=
        sub_le_sub_left hl _
      _ = (1 - a / (2 * t)) * ‖u‖ ^ 2 := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

open Classical in
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Research reconstruction rs58 (1.9) on the constructed Dirichlet colour coordinates.
All supports and finite periodic volumes are allowed; only plaquettes meeting the support
are controlled. Trace-orthonormal colours include the normalized Hermitian basis of
`normalized_reTrace_hermitianBasis_mul`. This supplies positivity and Hilbert inversion,
not yet the exponential or absolute endpoints of rs58 (1.11)–(1.15). -/
theorem exists_dirichlet_backgroundHessianOp_add_mass_spec [Fintype X] [Fintype ι]
    [Nonempty ι] {κ : Type*} [Fintype κ]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (b : κ → selfAdjoint A)
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0) (S : Set X)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ min 1 (a / (16 * Fintype.card ι)))
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e S →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) :
    let s := Finset.univ.filter fun l : LatticeLink X ι ↦ l.Meets e S
    let τℝ := Complex.reCLM.comp
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
    ∃ φ : EuclideanSpace ℝ (s × κ) →L[ℝ] (LatticeLink X ι → selfAdjoint A),
      (∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) ∧
      let K := backgroundHessianOp e W τℝ Finset.univ φ + a • 1
      IsUnit K ∧ (∀ u, a / 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ ∧
        ⟪K u, u⟫_ℝ ≤ (a + 16 * Fintype.card ι) * ‖u‖ ^ 2) ∧
        ‖K‖ ≤ a + 16 * Fintype.card ι ∧ ‖Ring.inverse K‖ ≤ 2 / a ∧
      ‖1 - (a + 16 * Fintype.card ι)⁻¹ • K‖ ≤
        1 - a / (2 * (a + 16 * Fintype.card ι)) := by
  intro s τℝ
  obtain ⟨φ, hφ, hn, hs⟩ := exists_dirichlet_trace_coordinates e τℝ b hb S
  exact ⟨φ, hφ, backgroundHessianOp_add_mass_spec e W τ htr S φ hn hs ha hε hε₁ hW⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.curlIncrements_congr_of_plaquetteLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.curlIncrements_congr_of_plaquetteLinks

/-- info:
'LatticeGauge.backgroundHessian_add_of_plaquetteLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.backgroundHessian_add_of_plaquetteLinks
