/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundInverses
public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionOperators
public import GibbsMeasure.Model.LatticeGauge.LargeField.ReducedRows

/-!
# The constrained background system of a region sequence

`YM3/YM3_main.tex` @5d883a6 (YM3), `sec:background-inverses` (L25769–25826) with the geometry,
spaces and pairings of `sec:regular-system-inverse` (L20611–20627), `sec:small-constrained-system`
(L19232–19312) and `sec:trivial-constrained-system` (L17921–17948): the ambient region and `Y` are
`Ω₀`, the bare spacing is `ξ = L^{-K}` (YM3's `ξ = L^{-t}`, carrier level `i` is YM3's level
`K - i`, `ξ_c = L^{-i}`), and the four field spaces are the `𝔤ᶜ`-valued functions on

* the bare sites of `Ω₀` (`↥(Ω 0)`),
* the positive inner bare bonds of `Ω₀` (`innerBonds`, both end points in `Ω₀`),
* the tops `Λ_* = ⋃_n Λ_n` (`TopIndex`, the existing `levelSites` of the domain sequence),
* the rows `Γ` (the reduced rows `reducedRows`, "all the straightened rows of the determining
  set", L25775–25776),

with the weights `ξ^d, ξ^d, ξ_y^d, ξ_c^d` (YM3's `ξ³`, `ξ_y³`, `ξ_c³` at `d = 3`).

Colour operations: `tracelessConj T` (`Ad(T) X = T X T⁻¹` on `𝔰𝔩(n, ℂ)`, the native inverse) and
`commutatorPairing J` (`(X, Y) ↦ ½ tr (i[X, Y] J)`). Region operators on the subtype spaces:
`regionGradientOp` (`D`, L19256–19266; `coe_regionGradientOp_apply`: it is the matrix-level
`regionGradient` of the zero extension), `regionLaplacianOp` (`Δ°`, I-63-28), `innerExtend` (the
zero extension of a bond field).
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge.LargeField

section Colour

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The adjoint action** `Ad(T) X = T X T⁻¹` on `𝔰𝔩(n, ℂ)` (YM3 L19256: `𝖴_ν = Ad 𝐔`), with the
native inverse `Ring.inverse` (the true inverse at an invertible `T`; the traceless matrices are
preserved in every case, `Matrix.trace_units_conj`). -/
noncomputable def tracelessConj (T : Matrix n n ℂ) : Module.End ℂ (tracelessSubmodule n) :=
  (LinearMap.mulLeft ℂ T ∘ₗ LinearMap.mulRight ℂ (Ring.inverse T)).restrict fun X hX ↦ by
    simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hX ⊢
    by_cases hT : IsUnit T
    · obtain ⟨u, rfl⟩ := hT
      rw [Ring.inverse_unit, ← Matrix.mul_assoc, Matrix.trace_units_conj, hX]
    · rw [Ring.inverse_non_unit _ hT, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]

theorem coe_tracelessConj_apply (T : Matrix n n ℂ) (X : tracelessSubmodule n) :
    (tracelessConj n T X : Matrix n n ℂ) = T * ((X : Matrix n n ℂ) * Ring.inverse T) :=
  rfl

/-- **The commutator pairing** `(X, Y) ↦ ½ tr (i [X, Y] J)` on `𝔰𝔩(n, ℂ)` (the terms of the current
form `𝔮_𝐉`, eq:bg-current-form, paired with `𝐉` by `½ tr`, L17926). -/
noncomputable def commutatorPairing (J : Matrix n n ℂ) :
    LinearMap.BilinForm ℂ (tracelessSubmodule n) :=
  ((Complex.I / 2) •
    ((LinearMap.mul ℂ (Matrix n n ℂ) - (LinearMap.mul ℂ (Matrix n n ℂ)).flip).compr₂
    (Matrix.traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulRight ℂ J))).compl₁₂
    (tracelessSubmodule n).subtype (tracelessSubmodule n).subtype

theorem commutatorPairing_apply (J : Matrix n n ℂ) (X Y : tracelessSubmodule n) :
    commutatorPairing J X Y =
      Complex.I / 2 * (((X : Matrix n n ℂ) * Y - (Y : Matrix n n ℂ) * X) * J).trace := by
  simp [commutatorPairing]

end Colour

section Region

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

/-- **The positive inner bonds of a set of sites** `Y` (YM3 L17921–17923, L20618: "the positive
inner bare bonds"): the links both of whose end points lie in `Y` (`IsInnerLink`). -/
def innerBonds (Y : Finset X) : Finset (LatticeLink X ι) :=
  univ.filter fun b ↦ b.site ∈ Y ∧ b.site + e b.dir ∈ Y

omit [DecidableEq ι] in
theorem mem_innerBonds {Y : Finset X} {b : LatticeLink X ι} :
    b ∈ innerBonds e Y ↔ IsInnerLink e (↑Y : Set X) b := by
  simp [innerBonds, IsInnerLink]

/-- The initial point `b₋` of an inner bond, a site of `Y`. -/
def innerBondStart {Y : Finset X} (b : ↥(innerBonds e Y)) : ↥Y :=
  ⟨b.1.site, (mem_filter.1 b.2).2.1⟩

/-- The final point `b₊` of an inner bond, a site of `Y`. -/
def innerBondEnd {Y : Finset X} (b : ↥(innerBonds e Y)) : ↥Y :=
  ⟨b.1.site + e b.1.dir, (mem_filter.1 b.2).2.2⟩

variable (n) in
/-- **The zero extension of a bond field** from the inner bonds of `Y` to all links (YM3 L17944:
"bond fields are extended by zero"). -/
noncomputable def innerExtend (Y : Finset X) :
    (↥(innerBonds e Y) → tracelessSubmodule n) →ₗ[ℂ] LatticeLink X ι → tracelessSubmodule n :=
  LinearMap.pi fun l ↦ if h : l ∈ innerBonds e Y then
    LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) ⟨l, h⟩ else 0

/-- **The covariant gradient on the inner bonds** `D` (YM3 L19256–19266, L17944–17945):
`(D f)(b) = ξ⁻¹ (Ad 𝐔(b) f(b₊) - f(b₋))`; the transport `Ad 𝐔(b)` is `tracelessConj`. -/
noncomputable def regionGradientOp (Y : Finset X) (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    (↥Y → tracelessSubmodule n) →ₗ[ℂ] ↥(innerBonds e Y) → tracelessSubmodule n :=
  LinearMap.pi fun b ↦ ((ξ⁻¹ : ℝ) : ℂ) •
    (tracelessConj n (U b.1 : Matrix n n ℂ) ∘ₗ
        LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondEnd e b) -
      LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondStart e b))

omit [DecidableEq ι] in
/-- **`regionGradientOp` is the region gradient** `regionGradient` (the matrix-level `D` with the
omission convention, `RegionOperators`) of the zero extension, at every inner bond. -/
theorem coe_regionGradientOp_apply (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : ↥Y → tracelessSubmodule n)
    (b : ↥(innerBonds e Y)) :
    (regionGradientOp e Y ξ U f b : Matrix n n ℂ) =
      regionGradient e (↑Y : Set X) ξ U
        (fun x ↦ if h : x ∈ Y then (f ⟨x, h⟩ : Matrix n n ℂ) else 0) b.1 := by
  have h1 : b.1.site ∈ Y := (mem_filter.1 b.2).2.1
  have h2 : b.1.site + e b.1.dir ∈ Y := (mem_filter.1 b.2).2.2
  have hb : IsInnerLink e (↑Y : Set X) b.1 := ⟨Finset.mem_coe.2 h1, Finset.mem_coe.2 h2⟩
  rw [regionGradient, ite_eq_left hb]
  ext i j
  simp [regionGradientOp, h1, h2, coe_tracelessConj_apply, innerBondEnd, innerBondStart,
    Matrix.mul_assoc, Matrix.smul_apply, Complex.real_smul]

/-- **The Dirichlet Laplacian on the sites of `Y`** `Δ°` (YM3 (I-63-28), L19269–19275):
`ξ⁻² (2 d f(x) - ∑_ν [Ad 𝐔(⟨x, ν⟩) f(x + e_ν) + Ad 𝐔(⟨x - e_ν, ν⟩)⁻¹ f(x - e_ν)])`, a term at a
site outside `Y` omitted, with the full diagonal `2 d` (`6` at `d = 3`). -/
noncomputable def regionLaplacianOp (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) : Module.End ℂ (↥Y → tracelessSubmodule n) :=
  LinearMap.pi fun x ↦ (((ξ ^ 2)⁻¹ : ℝ) : ℂ) •
    ((2 * Fintype.card ι : ℂ) • LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) x - ∑ ν, (
      (if h : x.1 + e ν ∈ Y then
        tracelessConj n (U ⟨x.1, ν⟩ : Matrix n n ℂ) ∘ₗ
          LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) ⟨x.1 + e ν, h⟩ else 0) +
      if h : x.1 - e ν ∈ Y then
        tracelessConj n (↑(U ⟨x.1 - e ν, ν⟩)⁻¹ : Matrix n n ℂ) ∘ₗ
          LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) ⟨x.1 - e ν, h⟩
      else 0))

omit [Fintype X] [DecidableEq ι] in
/-- **`regionLaplacianOp` is the region Laplacian** `regionLaplacian` (the matrix-level `Δ°` of
`RegionOperators`) of the zero extension, at every site of `Y`. -/
theorem coe_regionLaplacianOp_apply (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : ↥Y → tracelessSubmodule n) (x : ↥Y) :
    (regionLaplacianOp e Y ξ U f x : Matrix n n ℂ) =
      regionLaplacian e (↑Y : Set X) ξ U
        (fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) x.1 := by
  classical
  rw [regionLaplacian, ite_eq_left (Finset.mem_coe.2 x.2)]
  have hterm (ν : ι) :
      ((((if h : x.1 + e ν ∈ Y then tracelessConj n (U ⟨x.1, ν⟩ : Matrix n n ℂ) ∘ₗ
          LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (⟨x.1 + e ν, h⟩ : ↥Y) else 0) +
        if h : x.1 - e ν ∈ Y then tracelessConj n (↑(U ⟨x.1 - e ν, ν⟩)⁻¹ : Matrix n n ℂ) ∘ₗ
          LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (⟨x.1 - e ν, h⟩ : ↥Y) else 0) f :
          tracelessSubmodule n) : Matrix n n ℂ) =
        (if x.1 + e ν ∈ (↑Y : Set X) then (U ⟨x.1, ν⟩ : Matrix n n ℂ) *
          (fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) (x.1 + e ν) *
            (↑(U ⟨x.1, ν⟩)⁻¹ : Matrix n n ℂ) else 0) +
        if x.1 - e ν ∈ (↑Y : Set X) then (↑(U ⟨x.1 - e ν, ν⟩)⁻¹ : Matrix n n ℂ) *
          (fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) (x.1 - e ν) *
            (U ⟨x.1 - e ν, ν⟩ : Matrix n n ℂ) else 0 := by
    rw [LinearMap.add_apply, Submodule.coe_add]
    congr 1
    · by_cases h : x.1 + e ν ∈ Y
      · simp [h, coe_tracelessConj_apply, Matrix.mul_assoc]
      · simp [h]
    · by_cases h : x.1 - e ν ∈ Y
      · simp [h, coe_tracelessConj_apply, Matrix.mul_assoc]
      · simp [h]
  simp only [regionLaplacianOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_sum, hterm]
  rw [← Nat.cast_smul_eq_nsmul (R := ℂ)]
  ext i j
  simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Complex.real_smul]

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
/-- The region divergence of a traceless bond field is traceless. -/
theorem regionDivergence_mem_tracelessSubmodule (Y : Set X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) {A : LatticeLink X ι → Matrix n n ℂ}
    (hA : ∀ l, A l ∈ tracelessSubmodule n) (x : X) :
    regionDivergence e Y ξ U A x ∈ tracelessSubmodule n := by
  have hconj (V : (Matrix n n ℂ)ˣ) {M : Matrix n n ℂ} (hM : M ∈ tracelessSubmodule n) :
      (↑V⁻¹ : Matrix n n ℂ) * M * V ∈ tracelessSubmodule n := by
    simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hM ⊢
    rw [Matrix.trace_units_conj', hM]
  unfold regionDivergence
  split_ifs
  · refine Submodule.smul_of_tower_mem _ _
      (Submodule.sum_mem _ fun μ _ ↦ Submodule.sub_mem _ ?_ ?_)
    · split_ifs
      · exact hconj _ (hA _)
      · exact Submodule.zero_mem _
    · split_ifs
      · exact hA _
      · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- **The transpose of the region gradient is the region divergence** (YM3 L19260–19268): for a
common nonzero weight `w` on the sites and the bonds, `Dᵀ g` is `regionDivergence` of the zero
extension of `g`. -/
theorem coe_pairingTranspose_regionGradientOp_apply (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) {w : ℝ} (hw : w ≠ 0)
    (g : ↥(innerBonds e Y) → tracelessSubmodule n) (x : ↥Y) :
    (pairingTranspose (fun _ ↦ w) (fun _ ↦ w) (regionGradientOp e Y ξ U) g x : Matrix n n ℂ) =
      regionDivergence e (↑Y : Set X) ξ U (fun l ↦ (innerExtend n e Y g l : Matrix n n ℂ)) x.1 := by
  classical
  have hext (l : LatticeLink X ι) : (innerExtend n e Y g l : Matrix n n ℂ) =
      if h : l ∈ innerBonds e Y then (g ⟨l, h⟩ : Matrix n n ℂ) else 0 := by
    simp only [innerExtend, LinearMap.pi_apply]
    split_ifs with h <;> simp
  let G : ↥Y → tracelessSubmodule n := fun z ↦ ⟨regionDivergence e (↑Y : Set X) ξ U
    (fun l ↦ (innerExtend n e Y g l : Matrix n n ℂ)) z.1,
    regionDivergence_mem_tracelessSubmodule e _ ξ U (fun l ↦ (innerExtend n e Y g l).2) z.1⟩
  suffices h : pairingTranspose (fun _ ↦ w) (fun _ ↦ w) (regionGradientOp e Y ξ U) g = G by
    rw [h]
  refine sub_eq_zero.1 ((nondegenerate_weightedPairing (n := n) (w := fun _ : ↥Y ↦ w)
    fun _ ↦ hw).2 _ fun f ↦ ?_)
  rw [map_sub, weightedPairing_pairingTranspose (fun _ ↦ hw), sub_eq_zero, weightedPairing_apply,
    weightedPairing_apply, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  congr 2
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : X → Matrix n n ℂ,
      F₀ = fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : LatticeLink X ι → ℂ, Φ = fun l ↦ (regionGradient e (↑Y : Set X) ξ U F₀ l *
      (innerExtend n e Y g l : Matrix n n ℂ)).trace := ⟨_, rfl⟩
  have hF (b : ↥(innerBonds e Y)) :
      ((regionGradientOp e Y ξ U f b : Matrix n n ℂ) * g b).trace = Φ b.1 := by
    rw [hΦ, hF₀]
    dsimp only
    rw [coe_regionGradientOp_apply, hext, dite_eq_left b.2]
  have hD (z : X) : ((if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) *
      regionDivergence e (↑Y : Set X) ξ U
        (fun l ↦ (innerExtend n e Y g l : Matrix n n ℂ)) z).trace =
      if h : z ∈ Y then ((f ⟨z, h⟩ : Matrix n n ℂ) * regionDivergence e (↑Y : Set X) ξ U
        (fun l ↦ (innerExtend n e Y g l : Matrix n n ℂ)) z).trace else 0 := by
    by_cases h : z ∈ Y
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h, Matrix.zero_mul, Matrix.trace_zero]
  calc ∑ b : ↥(innerBonds e Y), ((regionGradientOp e Y ξ U f b : Matrix n n ℂ) * g b).trace
      = ∑ b : ↥(innerBonds e Y), Φ b.1 := Finset.sum_congr rfl fun b _ ↦ hF b
    _ = ∑ b ∈ innerBonds e Y, Φ b := Finset.sum_coe_sort (innerBonds e Y) Φ
    _ = ∑ b, Φ b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
        rw [hΦ]
        dsimp only
        rw [hext, dite_eq_right hb, Matrix.mul_zero, Matrix.trace_zero]
    _ = ∑ z, ((if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) *
          regionDivergence e (↑Y : Set X) ξ U
            (fun l ↦ (innerExtend n e Y g l : Matrix n n ℂ)) z).trace := by
        rw [hΦ, hF₀]
        exact sum_trace_regionGradient_mul e _ ξ U _ _
    _ = ∑ z ∈ Y, ((if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) *
          regionDivergence e (↑Y : Set X) ξ U
            (fun l ↦ (innerExtend n e Y g l : Matrix n n ℂ)) z).trace := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
        rw [hD, dite_eq_right hz]
    _ = ∑ z : ↥Y, ((f z : Matrix n n ℂ) * G z).trace := by
        rw [← Finset.sum_coe_sort Y]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hD, dite_eq_left z.2]

/-- **The bond part of the current form** (eq:bg-current-form, L25792–25794):
`(A, v) ↦ (i[v₋, A] - i[A, v₊], 𝐉)_w = ∑_b w ½ tr ((i[v(b₋), A(b)] - i[A(b), v₊(b)]) 𝐉(b))`,
`v₊(b) = Ad 𝐔(b) v(b₊)` (I-63-63), the sum over the inner bonds of `Y` with the bond weight `w`. -/
noncomputable def currentBondPairing (Y : Finset X) (w : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (J : LatticeLink X ι → Matrix n n ℂ) :
    (↥(innerBonds e Y) → tracelessSubmodule n) →ₗ[ℂ] (↥Y → tracelessSubmodule n) →ₗ[ℂ] ℂ :=
  ∑ b, (w : ℂ) • ((commutatorPairing (J b.1)).flip.compl₁₂
      (LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) b)
      (LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondStart e b)) -
    (commutatorPairing (J b.1)).compl₁₂ (LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) b)
      (tracelessConj n (U b.1 : Matrix n n ℂ) ∘ₗ
        LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondEnd e b)))

/-- **The site part of the current form** (eq:bg-current-form, L25794): the bilinear form
`(v, v') ↦ (-i[v₋, D v'], 𝐉)_w` whose diagonal is the term `-i[v₋, Dv]` of `𝔮_𝐉(A, v)`. -/
noncomputable def currentSitePairing (Y : Finset X) (w ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (J : LatticeLink X ι → Matrix n n ℂ) :
    LinearMap.BilinForm ℂ (↥Y → tracelessSubmodule n) :=
  ∑ b, (w : ℂ) • -(commutatorPairing (J b.1)).compl₁₂
    (LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondStart e b))
    (LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) b ∘ₗ regionGradientOp e Y ξ U)

end Region

section Tower

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The averaging coefficients** `a_0 = a_1 = 1`, `a_{n+1} = a_n / (L⁻² + a_n)` for `n ≥ 1`
(YM3 L13778–13780; `1 - L⁻² ≤ a_n ≤ 1`). -/
noncomputable def averagingWeight (L : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => averagingWeight L (n + 1) / (((L : ℝ) ^ 2)⁻¹ + averagingWeight L (n + 1))

variable (L N K : ℕ) [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] in
/-- The bare torus is the torus of level `i + (K - i)` of the tower, `i ≤ K`. -/
theorem towerSize_eq_add_sub {i : ℕ} (h : i ≤ K) :
    towerSize L N K = towerSize L N (i + (K - i)) := by
  rw [Nat.add_sub_cancel' h]

variable (ι) in
/-- **The tops** `Λ_* = ⋃_n Λ_n` (YM3 L13714–13717): the level-`i` sites of `levelSites` (YM3's
`Λ_{K-i}`, the sites of the layer `𝓛_{K-i}` at spacing `ξ_{K-i}`), for every level `i`. -/
abbrev TopIndex (Ω : ℕ → Finset (BareSite ι L N K)) : Type _ :=
  Σ i : Fin (K + 1), ↥(levelSites L N K Ω i)

/-- **The ordered scalar mean** `Q'` (YM3 L19290–19292, eq:flat-complex-scalar-transport): at a top
`y` of level `i` (YM3's level `k = K - i`),
`(Q' λ)(y) = L^{-d k} ∑_{x ∈ B^k(y)} Ad(T_𝐔(y, x)) λ(x)`, the sum over the sites of `Ω₀` in the
block of `y` (`towerIndex`), `T_𝐔` the ordered transport `scalarTransport` (YM3's `L^{-3k}` at
`d = 3`). -/
noncomputable def orderedScalarMean (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) :
    (↥(Ω 0) → tracelessSubmodule n) →ₗ[ℂ] TopIndex ι L N K Ω → tracelessSubmodule n :=
  LinearMap.pi fun y ↦ ((((L : ℝ) ^ (Fintype.card ι * (K - y.1)))⁻¹ : ℝ) : ℂ) •
    ∑ x ∈ univ.filter (fun x : ↥(Ω 0) ↦ towerIndex L N K y.1 x.1 = y.2.1),
      tracelessConj n (scalarTransport L N y.1 (K - y.1)
          (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
            (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2))) U)
          (cast (congrArg (fun s : ℕ ↦ ι → ZMod s)
            (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2))) x.1)) ∘ₗ
        LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) x

/-- **The physical constraint** (YM3 L19278–19281): at a row `c` of level `i`, with `ξ_c = L^{-i}`,
`ξ_c⁻¹ 𝒬(𝐔; ξ A)(c)`, `𝒬` the straightened iterate (`straightenedIterate`) from the bare level
`K` to `i` of the zero extension of `ξ A` (YM3's `ξ_c⁻¹ 𝒬_n(𝐔; ξ_c A)(c)` in level-`n` units, whose
first iterate is `ξ A`). -/
noncomputable def physicalConstraint (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n := fun c ↦
  (((levelSpacing L c.1)⁻¹ : ℝ) : ℂ) • straightenedIterate L N c.1 (K - c.1)
    (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2))) U)
    (cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s))
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)))
      (((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A)) c.2.1

open Classical in
/-- **The action of the region in an ambient region** (eq:small-system-quadratic-operators, first
line): `A ↦ ξ⁻¹ ∑_{p ⊂ 𝖠} a_p(e^{iξA} 𝐔)`, `A` on the inner bonds of `Ω₀` extended by zero,
the sum over the plaquettes with all corners in the ambient region `𝖠 = amb`; the carrier's
holomorphic Wilson action `weightedWilsonActionC` with the trace `½ tr` (YM3's
`a_p(U) = 1 - ½ tr U_p`, (I-0-4), at `SL(2, ℂ)`). The local systems of the pieces use the
ambient Hessian on `Ω₀` (L30879–30882). -/
noncomputable def regionActionIn (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) : ℂ :=
  weightedWilsonActionC (Pi.single · 1)
    ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap)
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ ↑amb then (((levelSpacing L K)⁻¹ : ℝ) : ℂ) else 0)
    U (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0) A l :
      Matrix n n ℂ))

/-- **The action of the region** `A ↦ ξ⁻¹ ∑_{p ⊂ Ω₀} a_p(e^{iξA} 𝐔)`: the ambient region
`𝖠 = Ω₀` (L25888). -/
noncomputable def regionAction (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) : ℂ :=
  regionActionIn L N K Ω (Ω 0) U A

/-- **The constrained background system of a region sequence** at a pair `P = (𝐔, 𝐉)` (YM3
L25769–25826 with L19232–19312, L20611–20627, L17921–17948): the weights `ξ^d` (`ξ = L^{-K}`),
`ξ_y^d`, `ξ_c^d`; `Δ°` and `D` at `𝐔`; the ordered scalar mean `Q'`; `𝖺'(y) = a_k ξ_k⁻²`; the
physical average `Q` and the second derivative of the physical constraint (native `fderiv` at
`0`: YM3's linear and quadratic Taylor terms, `C^{(2)}(A) = ½ (d²𝒬)(A, A)`); the row scale
`𝗆(c) = ξ_c`; the second derivative of the region action (the Hessian form); the current form
`𝔮_𝐉` at the current `𝐉`. Its operations (`BackgroundSystem.physicalInverseOne` `𝖦₁`,
`BackgroundSystem.physicalLiftOne` `𝖧₁`, …) are the source operators; their domain is
`BackgroundSystem.InversesDefined`. The Hessian is the ambient Hessian of the region `𝖠`
(`regionActionIn`). -/
noncomputable def backgroundSystemIn (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K)) :
    BackgroundSystem n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)
      (RowIndex (reducedRows L N K Ω)) where
  siteWeight _ := levelSpacing L K ^ Fintype.card ι
  bondWeight _ := levelSpacing L K ^ Fintype.card ι
  topWeight y := levelSpacing L y.1 ^ Fintype.card ι
  rowWeight c := levelSpacing L c.1 ^ Fintype.card ι
  laplacian := regionLaplacianOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1
  gradient := regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1
  scalarMean := orderedScalarMean L N K Ω P.1
  topCoefficient y := averagingWeight L (K - y.1) * ((levelSpacing L y.1)⁻¹) ^ 2
  physicalMean := (fderiv ℂ (physicalConstraint L N K Ω P.1) 0).toLinearMap
  rowScale c := levelSpacing L c.1
  actionForm := ContinuousLinearMap.coeLM ℂ ∘ₗ
    (fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω amb P.1)) 0).toLinearMap
  meanSecond := ContinuousLinearMap.coeLM ℂ ∘ₗ
    (fderiv ℂ (fderiv ℂ (physicalConstraint L N K Ω P.1)) 0).toLinearMap
  currentBondForm := currentBondPairing (Pi.single · 1) (Ω 0)
    (levelSpacing L K ^ Fintype.card ι) P.1 P.2
  currentSiteForm := currentSitePairing (Pi.single · 1) (Ω 0)
    (levelSpacing L K ^ Fintype.card ι) (levelSpacing L K) P.1 P.2
  current b := toTraceless n (P.2 b.1)

/-- **The constrained background system of a region sequence** at the ambient region `𝖠 = Y = Ω₀`
(L25888: "with ambient region `𝖠 = Y = Ω₀`"). -/
noncomputable def backgroundSystem (Ω : ℕ → Finset (BareSite ι L N K))
    (P : Pair ι n (BareSite ι L N K)) :
    BackgroundSystem n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)
      (RowIndex (reducedRows L N K Ω)) :=
  backgroundSystemIn L N K Ω (Ω 0) P

/-- **Witness of the domain of the background inverses**: for the empty region every field space
is empty and every inverse exists. -/
theorem backgroundSystem_inversesDefined_of_eq_empty
    (Ω : ℕ → Finset (BareSite ι L N K)) (h : Ω 0 = ∅) (P : Pair ι n (BareSite ι L N K)) :
    (backgroundSystem L N K Ω P).InversesDefined := by
  have : IsEmpty ↥(Ω 0) := ⟨fun x ↦ by simpa [h] using x.2⟩
  have : IsEmpty ↥(innerBonds (ι := ι) (Pi.single · 1) (Ω 0)) :=
    ⟨fun b ↦ by simpa [h] using (mem_filter.1 b.2).2.1⟩
  have : IsEmpty (TopIndex ι L N K Ω) := ⟨fun y ↦ by simpa [levelSites, h] using y.2.2⟩
  have : IsEmpty (RowIndex (reducedRows L N K Ω)) :=
    ⟨fun c ↦ by simpa [h] using (mem_reducedRows.1 c.2.2).2.1⟩
  exact BackgroundSystem.inversesDefined_of_isEmpty _

end Tower

end LatticeGauge.LargeField
