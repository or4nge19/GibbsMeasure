/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Linear
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialDecay

/-!
# The linearised background field decays, uniformly in the volume

The derivative at the flat field of a chart `ψ` of the constrained critical points of the
holomorphic Wilson action (`IsBackgroundFieldChart`, `BackgroundField/Linear.lean`) is the
abelian background field in every real coordinate, so it inherits the volume-uniform decay of
the abelian minimiser in axial gauge (Wave 2A, `Abelian/AxialDecay.lean`): the inverse of the
bordered Hessian at the flat field is bounded in sup norms, uniformly in the torus size
(T. Bałaban, CMP 102 (1985), (189)–(190); CMP 95, Propositions 1.1–1.2).

**The abelian background field with values in `A`.** With `H` the minimiser operator in axial
gauge of the Maxwell form (`abelianMinimizer`, `Abelian.axialMinimizer`), `D` the curl and `T`
the block average on the coordinates off the axial trees (`axialCurlMatrix`,
`Abelian.axialBlockAverage`) and `M = Dᵀ D + Tᵀ T` (`Abelian.axialForm`): `T H = 1`
(`axialBlockAverage_mul_minimizer`) and the Euler–Lagrange equation
`(D H)ᵀ D = Λ T`, `Λ = (T M⁻¹ Tᵀ)⁻¹ - 1` (`transpose_axialCurlMatrix_mul_minimizer_mul`,
`abelianMultiplier`). For coarse data `B` with values in `A` the field
`h_B(l) = ∑_c H(l, c) B(c)` off the trees (`abelianBackground`) has real coordinates the abelian
minimisers of the coordinates of `B` (`map_abelianBackground`), block average `B`
(`linearAverageC_abelianBackground`), curl `(D H) B` (`curlC_abelianBackground`), and Hessian
`f″(0) (h_B, k) = m_B (Q k)`, `m_B(w) = ∑_c τ (B(c) ∑_{c'} Λ(c, c') w(c'))`
(`abelianMultiplierDual`, `hessian_abelianBackground`, from `sum_smul_curlC_eq`). By the
uniqueness of the solution of the linearised problem, `ψ′(0) B = (h_B, m_B)`
(`IsBackgroundFieldChart.fderiv_eq_abelianBackground`).

**(T2)** (`exists_norm_fderiv_backgroundField_le`). There are `C ≥ 0`, `δ > 0` depending on
`d`, `L`, `A`, `τ` only such that for every `N` and every chart, `(h, m) = ψ′(0) B` satisfies
`‖h(l)‖ ≤ C ∑_c e^{-δ d(l, c)} ‖B(c)‖` (`exists_norm_abelianBackground_le`, from
`Abelian.exists_abs_axialMinimizer_apply_le`) and
`‖m(δ_{c'} a)‖ ≤ ‖τ‖ ‖a‖ (‖B(c')‖ + C ∑_c e^{-δ d(c, c')} ‖B(c)‖)`
(`exists_norm_abelianMultiplierDual_single_le`, from
`Abelian.exists_abs_inv_axialPropagator_apply_le`); in sup norms `‖h‖ ≤ C ‖B‖`,
`‖m(δ_{c'} a)‖ ≤ C ‖B‖ ‖a‖` (`exists_norm_fderiv_backgroundField_le_mul`). Distances are the
torus distances between the sites of fine links and the centres of the blocks of coarse links.

**What remains volume-dependent.** The neighbourhood of the flat field on which the chart exists
and the nonlinear remainder `Z(b) - ψ′(0) b = O(b²)` come from the implicit function theorem on
the finite lattice; their volume-uniform form needs the contraction argument of CMP 102 with the
present linear bounds as input.
-/

@[expose] public section

open Filter Topology ComplexConjugate Matrix

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-! ### The abelian minimiser: its Euler–Lagrange equation -/

section Abelian

variable (L N o) in
/-- The minimiser operator in axial gauge of the Maxwell form (`Abelian.axialMinimizer`). -/
noncomputable abbrev abelianMinimizer :
    Matrix (Abelian.AxialLink L N o) (LatticeLink (ι → ZMod N) ι) ℝ :=
  Abelian.axialMinimizer L N o (Abelian.curlMatrix ι (L * N))

variable (L N o) in
/-- The curl on the coordinates off the axial trees. -/
noncomputable abbrev axialCurlMatrix :
    Matrix (LatticePlaquette (ι → ZMod (L * N)) ι) (Abelian.AxialLink L N o) ℝ :=
  Abelian.curlMatrix ι (L * N) * Abelian.axialExtendMatrix L N o

variable (L N o) in
/-- The multiplier operator `(T M⁻¹ Tᵀ)⁻¹ - 1` of the minimiser in axial gauge. -/
noncomputable abbrev abelianMultiplier :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ :=
  (Abelian.axialBlockAverage L N o * (Abelian.axialForm L N o)⁻¹ *
    (Abelian.axialBlockAverage L N o)ᵀ)⁻¹ - 1

theorem posDef_axialForm (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    (Abelian.axialForm L N o).PosDef :=
  posDef_transpose_mul_add_transpose_mul (Abelian.axial_nondegenerate ho ho'
    (Abelian.curl_eq_zero_of_curlMatrix_mulVec_eq_zero))

/-- **The Euler–Lagrange equation of the abelian minimiser**:
`(D H)ᵀ D = ((T M⁻¹ Tᵀ)⁻¹ - 1) T`, `D` the curl and `T` the block average in axial gauge. -/
theorem transpose_axialCurlMatrix_mul_minimizer_mul (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    (axialCurlMatrix L N o * abelianMinimizer L N o)ᵀ * axialCurlMatrix L N o =
      abelianMultiplier L N o * Abelian.axialBlockAverage L N o := by
  set T := Abelian.axialBlockAverage L N o
  set M := Abelian.axialForm L N o
  set D := axialCurlMatrix L N o
  have hM := posDef_axialForm (L := L) (N := N) ho ho'
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hS : IsUnit (T * M⁻¹ * Tᵀ).det :=
    hM.isUnit_det_mul_inv_mul_transpose Abelian.injective_vecMul_axialBlockAverage
  have hH : abelianMinimizer L N o = constrainedMinimizer M⁻¹ T := rfl
  have hHt := transpose_constrainedMinimizer (Q := T) hM.isSymm_inv
  have hTH : T * abelianMinimizer L N o = 1 := by rw [hH]; exact mul_constrainedMinimizer hS
  have hDD : Dᵀ * D = M - Tᵀ * T := by
    simp only [M, D, T, Abelian.axialForm, add_sub_cancel_right]
  calc (D * abelianMinimizer L N o)ᵀ * D
      = (abelianMinimizer L N o)ᵀ * (Dᵀ * D) := by
        rw [transpose_mul, Matrix.mul_assoc]
    _ = (abelianMinimizer L N o)ᵀ * M - (T * abelianMinimizer L N o)ᵀ * T := by
        rw [hDD, Matrix.mul_sub, transpose_mul, Matrix.mul_assoc]
    _ = (T * M⁻¹ * Tᵀ)⁻¹ * T - T := by
        rw [hTH, transpose_one, Matrix.one_mul, hH, hHt, Matrix.mul_assoc,
          nonsing_inv_mul _ hMu, Matrix.mul_one]
    _ = abelianMultiplier L N o * T := by
        rw [Matrix.sub_mul, Matrix.one_mul]

/-- The minimiser is a right inverse of the block average in axial gauge. -/
theorem axialBlockAverage_mul_minimizer (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    Abelian.axialBlockAverage L N o * abelianMinimizer L N o = 1 := by
  have hM := posDef_axialForm (L := L) (N := N) ho ho'
  exact mul_constrainedMinimizer
    (hM.isUnit_det_mul_inv_mul_transpose Abelian.injective_vecMul_axialBlockAverage)

end Abelian

/-! ### The abelian background field with values in a C⋆-algebra -/

section Field

variable {A : Type*} [CStarAlgebra A]

theorem mem_axialLinks_iff_mem_treeLinks {l : LatticeLink (ι → ZMod (L * N)) ι} :
    l ∈ axialLinks L N o ↔ l ∈ Abelian.treeLinks L N o :=
  Abelian.mem_treeLinks.symm

variable (L N o) in
/-- **The abelian background field** of coarse data `B` with values in `A`: the minimiser
operator in axial gauge applied in every real coordinate, `l ↦ ∑_c H(l, c) B(c)` off the axial
trees and `0` on them. -/
noncomputable def abelianBackground (B : LatticeLink (ι → ZMod N) ι → A) :
    LatticeLink (ι → ZMod (L * N)) ι → A :=
  fun l ↦ if h : l ∈ Abelian.treeLinks L N o then 0 else
    ∑ c, abelianMinimizer L N o ⟨l, h⟩ c • B c

theorem abelianBackground_mem_axialFields (B : LatticeLink (ι → ZMod N) ι → A) :
    abelianBackground L N o B ∈ axialFields A L N o := fun l hl ↦ by
  simp [abelianBackground, mem_axialLinks_iff_mem_treeLinks.1 hl]

/-- **The real coordinates of the abelian background field** are the abelian minimisers of the
coordinates of the data. -/
theorem map_abelianBackground (φ : A →L[ℝ] ℝ) (B : LatticeLink (ι → ZMod N) ι → A) :
    (fun l ↦ φ (abelianBackground L N o B l)) =
      Abelian.axialExtend L N o (abelianMinimizer L N o *ᵥ fun c ↦ φ (B c)) := by
  funext l
  by_cases h : l ∈ Abelian.treeLinks L N o
  · simp [abelianBackground, Abelian.axialExtend, h]
  · simp only [abelianBackground, h, ↓reduceDIte, map_sum, map_smul, smul_eq_mul,
      Abelian.axialExtend, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct]

/-- The abelian background field has block average `B`. -/
theorem linearAverageC_abelianBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : LatticeLink (ι → ZMod N) ι → A) : linearAverageC L N (abelianBackground L N o B) = B := by
  funext c
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, map_linearAverageC, map_abelianBackground, ← Abelian.axialBlockAverage_mulVec,
    mulVec_mulVec, axialBlockAverage_mul_minimizer ho ho', one_mulVec, sub_self]

/-- The real coordinates of the curl of an axial field `k`: `curl (φ ∘ k) = D (φ ∘ k)`, `D` the
curl in axial coordinates. -/
theorem map_curlC_axial (φ : A →L[ℝ] ℝ) {k : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hk : k ∈ axialFields A L N o) (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    φ (curlC (Pi.single · 1) k p) =
      (axialCurlMatrix L N o *ᵥ fun l : Abelian.AxialLink L N o ↦ φ (k l)) p := by
  rw [map_curlC, Abelian.mul_axialExtendMatrix_mulVec, Abelian.curlMatrix_mulVec,
    Abelian.axialExtend_restrict (A := fun l ↦ φ (k l)) fun x l hl ↦ by
      rw [hk l ⟨x, hl⟩, map_zero]]

/-- The curl of the abelian background field: `curl h_B = (D H) B`. -/
theorem curlC_abelianBackground (B : LatticeLink (ι → ZMod N) ι → A)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    curlC (Pi.single · 1) (abelianBackground L N o B) p =
      ∑ c, (axialCurlMatrix L N o * abelianMinimizer L N o) p c • B c := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, map_curlC, map_abelianBackground, ← Abelian.curlMatrix_mulVec,
    ← Abelian.mul_axialExtendMatrix_mulVec, mulVec_mulVec, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct, sub_self]

/-- **The Euler–Lagrange equation with values in `A`**: for an axial field `k`,
`∑_p (D H)(p, c) curl k (p) = ∑_{c'} Λ(c, c') (Q k)(c')`, `Λ = (T M⁻¹ Tᵀ)⁻¹ - 1`. -/
theorem sum_smul_curlC_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {k : LatticeLink (ι → ZMod (L * N)) ι → A} (hk : k ∈ axialFields A L N o)
    (c : LatticeLink (ι → ZMod N) ι) :
    ∑ p, (axialCurlMatrix L N o * abelianMinimizer L N o) p c • curlC (Pi.single · 1) k p =
      ∑ c', abelianMultiplier L N o c c' • linearAverageC L N k c' := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  set y : Abelian.AxialLink L N o → ℝ := fun l ↦ φ (k l)
  have hEL := congrFun (congrArg (fun X ↦ X *ᵥ y) (transpose_axialCurlMatrix_mul_minimizer_mul
    (L := L) (N := N) ho ho')) c
  have hQ : Abelian.axialBlockAverage L N o *ᵥ y = fun c' ↦ φ (linearAverageC L N k c') := by
    funext c'
    rw [Abelian.axialBlockAverage_mulVec, map_linearAverageC,
      Abelian.axialExtend_restrict (A := fun l ↦ φ (k l)) fun x l hl ↦ by
        rw [hk l ⟨x, hl⟩, map_zero]]
  rw [← mulVec_mulVec y (axialCurlMatrix L N o * abelianMinimizer L N o)ᵀ
    (axialCurlMatrix L N o), ← mulVec_mulVec y (abelianMultiplier L N o)
    (Abelian.axialBlockAverage L N o), hQ] at hEL
  rw [map_sub, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, map_curlC_axial φ hk]
  rw [sub_eq_zero]
  exact hEL

end Field

/-! ### The linearised background field is the abelian background field -/

section Linearised

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] {τ : A →L[ℂ] ℂ}

variable (L N o τ) in
/-- **The multiplier of the abelian background field**:
`w ↦ ∑_c τ (B(c) ∑_{c'} Λ(c, c') w(c'))`, `Λ = (T M⁻¹ Tᵀ)⁻¹ - 1`. -/
noncomputable def abelianMultiplierDual (B : LatticeLink (ι → ZMod N) ι → A) :
    StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ c, τ (B c * ∑ c', abelianMultiplier L N o c c' • w c')
      map_add' := fun w w' ↦ by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, mul_add, map_add]
      map_smul' := fun z w ↦ by
        have h (r : ℝ) (x : A) : r • z • x = z • r • x := smul_comm r z x
        simp only [Pi.smul_apply, RingHom.id_apply, h, ← Finset.smul_sum, mul_smul_comm,
          map_smul, smul_eq_mul, ← Finset.mul_sum] }

theorem abelianMultiplierDual_apply (B w : LatticeLink (ι → ZMod N) ι → A) :
    abelianMultiplierDual L N o τ B w =
      ∑ c, τ (B c * ∑ c', abelianMultiplier L N o c c' • w c') :=
  rfl

/-- **The Hessian of the abelian background field**: `f″(0) (h_B, k) = m_B (Q k)`. -/
theorem hessian_abelianBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (B : LatticeLink (ι → ZMod N) ι → A)
    (k : axialFields A L N o) :
    fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0
        ⟨abelianBackground L N o B, abelianBackground_mem_axialFields B⟩ k =
      abelianMultiplierDual L N o τ B
        (linearAverageC L N (k : LatticeLink (ι → ZMod (L * N)) ι → A)) := by
  rw [IsBackgroundFieldChart.hessian_eq_sum hτ, abelianMultiplierDual_apply]
  simp only [curlC_abelianBackground, Finset.sum_mul, smul_mul_assoc, ← mul_smul_comm, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← map_sum, ← Finset.mul_sum, sum_smul_curlC_eq ho ho' k.2 c]

open scoped ComplexOrder in
/-- **The linearised background field is the abelian background field** in every real
coordinate: `ψ′(0) B = (h_B, m_B)`, `h_B = H B` the abelian minimiser operator in axial gauge
applied to `B` and `m_B` its multiplier. -/
theorem IsBackgroundFieldChart.fderiv_eq_abelianBackground
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (B : LatticeLink (ι → ZMod N) ι → A) :
    fderiv ℂ ψ 0 B = (⟨abelianBackground L N o B, abelianBackground_mem_axialFields B⟩,
      abelianMultiplierDual L N o τ B) :=
  hψ.fderiv_eq_of_linear ho ho' hτ hpos hfaith (linearAverageC_abelianBackground ho ho' B)
    (hessian_abelianBackground ho ho' hτ B)

end Linearised

/-! ### (T2): decay and sup-norm bounds, uniformly in the volume -/

section Bounds

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

omit [NeZero L] [FiniteDimensional ℂ A] in
/-- **The abelian background field decays exponentially**, uniformly in the torus size:
`‖h_B(l)‖ ≤ C ∑_c e^{-δ d(l, c)} ‖B(c)‖`, from the decay of the minimiser kernel
(`Abelian.exists_abs_axialMinimizer_apply_le`). -/
theorem exists_norm_abelianBackground_le (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (B : LatticeLink (ι → ZMod N) ι → A)
      (l : LatticeLink (ι → ZMod (L * N)) ι),
      ‖abelianBackground L N o B l‖ ≤
        C * ∑ c, Real.exp (-(δ * torusDist l.site (torusBlockCenter L N c.site))) * ‖B c‖ := by
  obtain ⟨C, δ, hC, hδ, hH⟩ := Abelian.exists_abs_axialMinimizer_apply_le o ho ho' L
  refine ⟨C, δ, hC, hδ, fun N _ B l ↦ ?_⟩
  have hsum : 0 ≤ C * ∑ c, Real.exp (-(δ * torusDist l.site (torusBlockCenter L N c.site))) *
      ‖B c‖ := mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ by positivity)
  by_cases hl : l ∈ Abelian.treeLinks L N o
  · simpa [abelianBackground, hl] using hsum
  · simp only [abelianBackground, hl, ↓reduceDIte]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hH N ⟨l, hl⟩ c) (norm_nonneg _)

omit [NeZero L] in
/-- **The multiplier of the abelian background field decays exponentially**, uniformly in the
torus size: on a coarse link `c'`, `‖m_B(δ_{c'} a)‖ ≤ ‖τ‖ ‖a‖ (‖B(c')‖ + C ∑_c e^{-ε d(c, c')}
‖B(c)‖)`, from the decay of the inverse block-averaged propagator
(`Abelian.exists_abs_inv_axialPropagator_apply_le`). -/
theorem exists_norm_abelianMultiplierDual_single_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N] (B : LatticeLink (ι → ZMod N) ι → A)
      (c' : LatticeLink (ι → ZMod N) ι) (a : A),
      ‖abelianMultiplierDual L N o τ B (Pi.single c' a)‖ ≤ ‖τ‖ * ‖a‖ * (‖B c'‖ +
        C * ∑ c, Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
          (torusBlockCenter L N c'.site))) * ‖B c‖) := by
  obtain ⟨C, ε, hC, hε, hS⟩ := Abelian.exists_abs_inv_axialPropagator_apply_le o ho ho' L
  refine ⟨C, ε, hC, hε, fun N _ B c' a ↦ ?_⟩
  have hsingle (c : LatticeLink (ι → ZMod N) ι) :
      ∑ c'', abelianMultiplier L N o c c'' • (Pi.single c' a : LatticeLink (ι → ZMod N) ι → A) c''
        = abelianMultiplier L N o c c' • a := by
    rw [Finset.sum_eq_single c' (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ c') h), Pi.single_eq_same]
  rw [abelianMultiplierDual_apply]
  simp only [hsingle]
  have hterm (c : LatticeLink (ι → ZMod N) ι) :
      ‖τ (B c * (abelianMultiplier L N o c c' • a))‖ ≤
        ‖τ‖ * ‖a‖ * ((if c = c' then ‖B c‖ else 0) +
          C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
            (torusBlockCenter L N c'.site))) * ‖B c‖) := by
    have h1 : |abelianMultiplier L N o c c'| ≤ (if c = c' then 1 else 0) +
        C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
          (torusBlockCenter L N c'.site))) := by
      simp only [abelianMultiplier, Matrix.sub_apply, Matrix.one_apply]
      refine ((abs_sub _ _).trans (add_le_add (hS N c c') ?_)).trans_eq (add_comm _ _)
      split_ifs <;> simp
    calc ‖τ (B c * (abelianMultiplier L N o c c' • a))‖
        ≤ ‖τ‖ * (‖B c‖ * (|abelianMultiplier L N o c c'| * ‖a‖)) := by
          refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖τ‖ * (‖B c‖ * (((if c = c' then 1 else 0) +
            C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
              (torusBlockCenter L N c'.site)))) * ‖a‖)) := by gcongr
      _ = ‖τ‖ * ‖a‖ * ((if c = c' then ‖B c‖ else 0) +
            C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
              (torusBlockCenter L N c'.site))) * ‖B c‖) := by
          split_ifs <;> ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hterm c).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c',
    ite_eq_left (Finset.mem_univ c')]
  gcongr
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun c _ ↦ ?_)
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem torusDist_nonneg' {M : ℕ} [Fintype ι] (x y : ι → ZMod M) : 0 ≤ torusDist x y :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

omit [Fintype ι] [LinearOrder ι] in
theorem exp_neg_mul_le_of_le {δ δ' d : ℝ} (hδ : δ' ≤ δ) (hd : 0 ≤ d) :
    Real.exp (-(δ * d)) ≤ Real.exp (-(δ' * d)) :=
  Real.exp_le_exp.2 (by nlinarith)

open scoped ComplexOrder in
omit [NeZero L] in
/-- **(T2) The linearised background field and its multiplier decay exponentially, uniformly in
the volume** (the inverse bordered Hessian at the flat field in sup norms, CMP 102 (189)–(190)).
There are `C ≥ 0` and `δ > 0` depending on `d`, `L`, `A` and `τ` only such that for every torus
`(ℤ/LN)^ι` and every chart `ψ` of the constrained critical points, `(h, m) = ψ′(0) B` satisfies
`‖h(l)‖ ≤ C ∑_c e^{-δ d(l, c)} ‖B(c)‖` and, on every coarse link `c'`,
`‖m(δ_{c'} a)‖ ≤ ‖τ‖ ‖a‖ (‖B(c')‖ + C ∑_c e^{-δ d(c, c')} ‖B(c)‖)`. The linearisation is the
abelian background field (`IsBackgroundFieldChart.fderiv_eq_abelianBackground`), whose kernels are
those of Wave 2A (`Abelian.exists_abs_axialMinimizer_apply_le`,
`Abelian.exists_abs_inv_axialPropagator_apply_le`). -/
theorem exists_norm_fderiv_backgroundField_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N]
      (ψ : (LatticeLink (ι → ZMod N) ι → A) →
        axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)),
      IsBackgroundFieldChart A L N o τ ψ → ∀ B : LatticeLink (ι → ZMod N) ι → A,
        (∀ l, ‖(((fderiv ℂ ψ 0 B).1 : axialFields A L N o) :
            LatticeLink (ι → ZMod (L * N)) ι → A) l‖ ≤
          C * ∑ c, Real.exp (-(δ * torusDist l.site (torusBlockCenter L N c.site))) * ‖B c‖) ∧
        ∀ (c' : LatticeLink (ι → ZMod N) ι) (a : A),
          ‖(fderiv ℂ ψ 0 B).2 (Pi.single c' a)‖ ≤ ‖τ‖ * ‖a‖ * (‖B c'‖ +
            C * ∑ c, Real.exp (-(δ * torusDist (torusBlockCenter L N c.site)
              (torusBlockCenter L N c'.site))) * ‖B c‖) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := exists_norm_abelianBackground_le (A := A) L ho ho'
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := exists_norm_abelianMultiplierDual_single_le L ho ho' τ
  refine ⟨max C₁ C₂, min δ₁ δ₂, le_max_of_le_left hC₁, lt_min hδ₁ hδ₂,
    fun N _ ψ hψ B ↦ ?_⟩
  rw [hψ.fderiv_eq_abelianBackground ho ho' hτ hpos hfaith B]
  refine ⟨fun l ↦ (h₁ N B l).trans ?_, fun c' a ↦ (h₂ N B c' a).trans ?_⟩
  · refine mul_le_mul (le_max_left _ _) (Finset.sum_le_sum fun c _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (le_max_of_le_left hC₁)
    exact mul_le_mul_of_nonneg_right
      (exp_neg_mul_le_of_le (min_le_left _ _) (torusDist_nonneg' (ι := ι) _ _)) (norm_nonneg _)
  · gcongr with c
    all_goals first
      | exact le_max_right _ _
      | exact torusDist_nonneg' (ι := ι) _ _
      | exact min_le_right _ _

open scoped ComplexOrder in
omit [NeZero L] in
/-- **(T2), sup norms**: for data `‖B(c)‖ ≤ b`, the linearised background field is at most `C b`
and its multiplier at most `C b ‖a‖` on every coarse link, `C` independent of the volume. -/
theorem exists_norm_fderiv_backgroundField_le_mul (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N]
      (ψ : (LatticeLink (ι → ZMod N) ι → A) →
        axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)),
      IsBackgroundFieldChart A L N o τ ψ → ∀ (B : LatticeLink (ι → ZMod N) ι → A) (b : ℝ),
        (∀ c, ‖B c‖ ≤ b) →
        (∀ l, ‖(((fderiv ℂ ψ 0 B).1 : axialFields A L N o) :
            LatticeLink (ι → ZMod (L * N)) ι → A) l‖ ≤ C * b) ∧
        ∀ (c' : LatticeLink (ι → ZMod N) ι) (a : A),
          ‖(fderiv ℂ ψ 0 B).2 (Pi.single c' a)‖ ≤ C * b * ‖a‖ := by
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_fderiv_backgroundField_le L ho ho' τ hτ hpos hfaith
  set κ : ℝ := Fintype.card ι * (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι with hκ
  have hκ0 : 0 ≤ κ := by
    have : (0 : ℝ) < 1 - Real.exp (-δ) := by
      have := Real.exp_lt_one_iff.2 (show -δ < 0 by linarith)
      linarith
    positivity
  refine ⟨max (C * κ) (‖τ‖ * (1 + C * κ)), le_max_of_le_left (by positivity),
    fun N _ ψ hψ B b hB ↦ ?_⟩
  have hsum (hb : 0 ≤ b) (x : ι → ZMod (L * N)) : ∑ c : LatticeLink (ι → ZMod N) ι,
      Real.exp (-(δ * torusDist x (torusBlockCenter L N c.site))) * ‖B c‖ ≤ κ * b := by
    calc ∑ c : LatticeLink (ι → ZMod N) ι,
          Real.exp (-(δ * torusDist x (torusBlockCenter L N c.site))) * ‖B c‖
        ≤ ∑ c : LatticeLink (ι → ZMod N) ι,
          Real.exp (-(δ * torusDist x (torusBlockCenter L N c.site))) * b := by
          gcongr with c
          exact hB c
      _ = (∑ c : LatticeLink (ι → ZMod N) ι,
          Real.exp (-(δ * torusDist x (torusBlockCenter L N c.site)))) * b := by
          rw [Finset.sum_mul]
      _ ≤ κ * b := by
          gcongr
          exact Abelian.sum_exp_neg_mul_torusDist_center_le (L := L) (N := N) x hδ
  obtain ⟨h₁, h₂⟩ := h N ψ hψ B
  refine ⟨fun l ↦ (h₁ l).trans ?_, fun c' a ↦ (h₂ c' a).trans ?_⟩
  · have hb : 0 ≤ b := (norm_nonneg _).trans (hB ⟨0, l.dir⟩)
    calc C * ∑ c, Real.exp (-(δ * torusDist l.site (torusBlockCenter L N c.site))) * ‖B c‖
        ≤ C * (κ * b) := by gcongr; exact hsum hb l.site
      _ = C * κ * b := by ring
      _ ≤ max (C * κ) (‖τ‖ * (1 + C * κ)) * b := by gcongr; exact le_max_left _ _
  · have hb : 0 ≤ b := (norm_nonneg _).trans (hB c')
    have hs : ∑ c : LatticeLink (ι → ZMod N) ι, Real.exp (-(δ * torusDist
        (torusBlockCenter L N c.site) (torusBlockCenter L N c'.site))) * ‖B c‖ ≤ κ * b := by
      simp only [torusDist_comm (torusBlockCenter L N _) (torusBlockCenter L N c'.site)]
      exact hsum hb _
    calc ‖τ‖ * ‖a‖ * (‖B c'‖ + C * ∑ c, Real.exp (-(δ * torusDist
          (torusBlockCenter L N c.site) (torusBlockCenter L N c'.site))) * ‖B c‖)
        ≤ ‖τ‖ * ‖a‖ * (b + C * (κ * b)) := by gcongr; exact hB c'
      _ = ‖τ‖ * (1 + C * κ) * b * ‖a‖ := by ring
      _ ≤ max (C * κ) (‖τ‖ * (1 + C * κ)) * b * ‖a‖ := by gcongr; exact le_max_right _ _

end Bounds

end LatticeGauge
