/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceSupport

/-!
# Walk expansions restricted along an injection

The finite-row comparison of two walk expansions ([CV1, Proposition 5.2], the polymer families)
through a common finite index set `U` with an injection `f`.

* `Parametrix.walkProd_units_conj`: in any monoid, the walk products of the conjugates
  `D P D⁻¹`, `D T D⁻¹` are the conjugates of the walk products.
* `Parametrix.submatrix_walkProd_of_row_support`: if the rows of the factors along a walk at
  `f(U)` lie in `f(U)`, the restriction of the walk product is the walk product of the
  restrictions.
* `Parametrix.submatrix_polymerPart`: if the terms supported on `Z` are supported on
  `f(U) × f(U)` and their restrictions are the conjugates `D K D⁻¹`, the restriction of the polymer
  part is `D (∑' K) D⁻¹`; `Parametrix.submatrix_polymerPart_eq_of_equiv`: two polymer parts
  restricted along `f`, `f'` are the conjugates `D K D⁻¹`, `D' K D'⁻¹` of one series when a
  bijection of the terms supported on `Z`, `Z'` matches their restrictions.
* `Parametrix.walkEquivOfStepEquiv`: a bijection `Φ` of the steps `i` with `X i ⊆ Z` and
  `X' i' ⊆ Z'`, with `X' (Φ i) = ψ(X i)` for `ψ` injective on `Z` and `ψ(Z) = Z'`, matches the walks
  of support `Z` and `Z'` (`ω ↦ Φ ∘ ω`).
* `Matrix.submatrix_polymerKernel_eq_of_stepEquiv`: two polymer kernels
  `S(Z) = ∑_{supp ω = Z} P_{ω₀} T_{ω₁} ⋯` along `f`, `f'` agree when the pieces and the defects of
  matched steps have the same restrictions and their columns (and the rows of the pieces) lie in
  `f(U)`, `f'(U)`.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.2,
  eq:rgcov-local-polymer-kernel (line 1678).
-/

@[expose] public section

open Function Matrix

namespace Parametrix

variable {𝒜 ι : Type*}

/-- **Walk products of conjugates** are the conjugates of the walk products. -/
theorem walkProd_units_conj [Monoid 𝒜] (D : 𝒜ˣ) (P T : ι → 𝒜) {n : ℕ} (ω : Fin (n + 1) → ι) :
    walkProd (fun k ↦ (D : 𝒜) * P k * ↑D⁻¹) (fun k ↦ (D : 𝒜) * T k * ↑D⁻¹) ω =
      D * walkProd P T ω * ↑D⁻¹ := by
  let φ : 𝒜 →* 𝒜 :=
    { toFun := fun x ↦ D * x * ↑D⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by simp only [mul_assoc, Units.inv_mul_cancel_left] }
  change φ (P (ω 0)) * (List.ofFn fun k : Fin n ↦ φ (T (ω k.succ))).prod =
    φ (P (ω 0) * (List.ofFn fun k : Fin n ↦ T (ω k.succ)).prod)
  rw [map_mul, map_list_prod, List.map_ofFn]
  rfl

variable {m U R : Type*} [Fintype m] [DecidableEq m] [Fintype U] [DecidableEq U] [Semiring R]

/-- **A walk product restricted along an injection**: if the rows of the factors along the walk
at `f(U)` lie in `f(U)`, `(P_{ω₀} T_{ω₁} ⋯ T_{ωₙ})|_f = P_{ω₀}|_f T_{ω₁}|_f ⋯ T_{ωₙ}|_f`. -/
theorem submatrix_walkProd_of_row_support {P T : ι → Matrix m m R} {f : U → m}
    (hf : Injective f) {n : ℕ} {ω : Fin (n + 1) → ι}
    (hP : ∀ t j, P (ω 0) (f t) j ≠ 0 → j ∈ Set.range f)
    (hT : ∀ k : Fin n, ∀ t j, T (ω k.succ) (f t) j ≠ 0 → j ∈ Set.range f) :
    (walkProd P T ω).submatrix f f =
      walkProd (fun k ↦ (P k).submatrix f f) (fun k ↦ (T k).submatrix f f) ω := by
  unfold walkProd
  rw [submatrix_mul_of_row_support _ _ f hf hP, submatrix_list_prod_of_row_support hf _
    fun A hA ↦ ?_, List.map_ofFn]
  · rfl
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hA
    exact hT k

end Parametrix

namespace Parametrix

variable {α κ m U R : Type*} [Fintype U] [DecidableEq U] [DecidableEq κ] [Ring R]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- **A polymer part restricted along an injection** ([CV1, eq:rgcov-local-polymer-kernel]): if
the terms supported on `Z` are supported on `f(U) × f(U)` with restrictions `D K_ω D⁻¹`, the
restriction of the polymer part is `D (∑'_{supp ω = Z} K_ω) D⁻¹`. -/
theorem submatrix_polymerPart {supp : α → Finset κ} {G : α → Matrix m m R} {Z : Finset κ}
    {f : U → m} (hG : ∀ a, supp a = Z → ∀ i j, G a i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f)
    (D : (Matrix U U R)ˣ) (K : {a // supp a = Z} → Matrix U U R)
    (hK : ∀ a : {a // supp a = Z}, (G a).submatrix f f =
      (D : Matrix U U R) * K a * (↑D⁻¹ : Matrix U U R)) :
    (polymerPart supp G Z).submatrix f f =
      (D : Matrix U U R) * (∑' a, K a) * (↑D⁻¹ : Matrix U U R) := by
  unfold polymerPart
  rw [submatrix_tsum_of_support fun a i j h ↦ ?_]
  · have hind : ∀ a, (if supp a = Z then G a else 0).submatrix f f =
        Set.indicator {a | supp a = Z} (fun a ↦ (G a).submatrix f f) a := fun a ↦ by
      by_cases ha : supp a = Z
      · simp [ha]
      · simp [ha]
    rw [← tsum_units_conj, tsum_congr hind, ← tsum_subtype]
    exact tsum_congr fun a ↦ hK a
  · by_cases ha : supp a = Z
    · simp only [ha, ite_true] at h
      exact hG a ha i j h
    · simp [ha] at h

/-- **Two polymer parts along a common lift** ([CV1, eq:rgcov-local-polymer-kernel]): if a
bijection of the terms supported on `Z` and on `Z'` matches their restrictions along `f`, `f'` up
to the conjugations by `D`, `D'`, the restrictions of the two polymer parts are the conjugates of
one series. -/
theorem submatrix_polymerPart_eq_of_equiv {α' κ' m' : Type*} [DecidableEq κ']
    {supp : α → Finset κ} {G : α → Matrix m m R} {Z : Finset κ} {f : U → m}
    {supp' : α' → Finset κ'} {G' : α' → Matrix m' m' R} {Z' : Finset κ'} {f' : U → m'}
    (hG : ∀ a, supp a = Z → ∀ i j, G a i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f)
    (hG' : ∀ a, supp' a = Z' → ∀ i j, G' a i j ≠ 0 → i ∈ Set.range f' ∧ j ∈ Set.range f')
    (Ψ : {a // supp a = Z} ≃ {a // supp' a = Z'}) (D D' : (Matrix U U R)ˣ)
    (K : {a // supp a = Z} → Matrix U U R)
    (hK : ∀ a : {a // supp a = Z}, (G a).submatrix f f =
      (D : Matrix U U R) * K a * (↑D⁻¹ : Matrix U U R))
    (hK' : ∀ a : {a // supp a = Z}, (G' (Ψ a)).submatrix f' f' =
      (D' : Matrix U U R) * K a * (↑D'⁻¹ : Matrix U U R)) :
    (polymerPart supp G Z).submatrix f f =
        (D : Matrix U U R) * (∑' a, K a) * (↑D⁻¹ : Matrix U U R) ∧
      (polymerPart supp' G' Z').submatrix f' f' =
        (D' : Matrix U U R) * (∑' a, K a) * (↑D'⁻¹ : Matrix U U R) := by
  refine ⟨submatrix_polymerPart hG D K hK, ?_⟩
  rw [submatrix_polymerPart hG' D' (fun a' ↦ K (Ψ.symm a')) fun a' ↦ by
    simpa using hK' (Ψ.symm a'), Equiv.tsum_eq Ψ.symm K]

end Parametrix

namespace Parametrix

section Walks

variable {ι ι' κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] {X : ι → Finset κ}
  {X' : ι' → Finset κ'} {Z : Finset κ} {Z' : Finset κ'}

/-- The support `X'_{ω'₀} ∪ walkSupport X' ω'` of a walk whose steps have the images `ψ(X ω_j)`
is the image of the support of `ω`. -/
theorem union_walkSupport_eq_image {n : ℕ} {ω : Fin (n + 1) → ι} {ω' : Fin (n + 1) → ι'}
    (ψ : κ → κ') (h : ∀ j, X' (ω' j) = (X (ω j)).image ψ) :
    X' (ω' 0) ∪ walkSupport X' ω' = (X (ω 0) ∪ walkSupport X ω).image ψ := by
  simp only [walkSupport, Finset.image_union, Finset.biUnion_image, h]

/-- The steps of a walk of support `Z` have `X ω_j ⊆ Z`. -/
theorem subset_of_union_walkSupport_eq {n : ℕ} {ω : Fin (n + 1) → ι}
    (h : X (ω 0) ∪ walkSupport X ω = Z) (j : Fin (n + 1)) : X (ω j) ⊆ Z :=
  (subset_union_walkSupport X ω j).trans h.le

variable (Φ : {i // X i ⊆ Z} ≃ {i' // X' i' ⊆ Z'}) {ψ : κ → κ'}

theorem union_walkSupport_stepEquiv_eq (hZ : Z.image ψ = Z')
    (hX : ∀ i, X' (Φ i) = (X i).image ψ) {n : ℕ} {ω : Fin (n + 1) → ι}
    (h : X (ω 0) ∪ walkSupport X ω = Z) :
    X' (Φ ⟨ω 0, subset_of_union_walkSupport_eq h 0⟩) ∪
      walkSupport X' (fun j ↦ (Φ ⟨ω j, subset_of_union_walkSupport_eq h j⟩).1) = Z' := by
  exact (union_walkSupport_eq_image (X := X) (X' := X') (ω := ω)
    (ω' := fun j ↦ (Φ ⟨ω j, subset_of_union_walkSupport_eq h j⟩).1) ψ fun j ↦ hX _).trans
      (by rw [h, hZ])

theorem union_walkSupport_stepEquiv_symm_eq (hψ : Set.InjOn ψ Z) (hZ : Z.image ψ = Z')
    (hX : ∀ i, X' (Φ i) = (X i).image ψ) {n : ℕ} {ω : Fin (n + 1) → ι'}
    (h : X' (ω 0) ∪ walkSupport X' ω = Z') :
    X (Φ.symm ⟨ω 0, subset_of_union_walkSupport_eq h 0⟩) ∪
      walkSupport X (fun j ↦ (Φ.symm ⟨ω j, subset_of_union_walkSupport_eq h j⟩).1) = Z := by
  set ω₁ : Fin (n + 1) → ι := fun j ↦ (Φ.symm ⟨ω j, subset_of_union_walkSupport_eq h j⟩).1
  have hsub : X (ω₁ 0) ∪ walkSupport X ω₁ ⊆ Z := Finset.union_subset (Φ.symm _).2
    (Finset.biUnion_subset.2 fun j _ ↦ (Φ.symm _).2)
  have himg := union_walkSupport_eq_image (X := X) (X' := X') (ω := ω₁) (ω' := ω) ψ
    fun j ↦ by rw [← hX, Equiv.apply_symm_apply]
  have h' := hZ.trans (h.symm.trans himg)
  have h'' : ψ '' ((X (ω₁ 0) ∪ walkSupport X ω₁ : Finset κ) : Set κ) = ψ '' (Z : Set κ) := by
    have := congrArg (fun A : Finset κ' ↦ (A : Set κ')) h'.symm
    simpa only [Finset.coe_image] using this
  exact Finset.coe_injective ((hψ.image_eq_image_iff (Finset.coe_subset.2 hsub) subset_rfl).1 h'')

/-- **The walks of a polymer along a bijection of its steps** ([CV1, Proposition 5.2], the
walks of `pr₁ X̃` and `pr₂ X̃`): if `Φ` matches the steps `i` with `X i ⊆ Z` and the steps `i'`
with `X' i' ⊆ Z'`, with `X' (Φ i) = ψ(X i)` for a map `ψ` injective on `Z` and `ψ(Z) = Z'`, then
`ω ↦ Φ ∘ ω` matches the walks of support `Z` and of support `Z'`. -/
def walkEquivOfStepEquiv (hψ : Set.InjOn ψ Z) (hZ : Z.image ψ = Z')
    (hX : ∀ i, X' (Φ i) = (X i).image ψ) :
    {ω : (j : ℕ) × (Fin (j + 1) → ι) // X (ω.2 0) ∪ walkSupport X ω.2 = Z} ≃
      {ω : (j : ℕ) × (Fin (j + 1) → ι') // X' (ω.2 0) ∪ walkSupport X' ω.2 = Z'} where
  toFun ω := ⟨⟨ω.1.1, fun j ↦ (Φ ⟨ω.1.2 j, subset_of_union_walkSupport_eq ω.2 j⟩).1⟩,
    union_walkSupport_stepEquiv_eq Φ hZ hX ω.2⟩
  invFun ω := ⟨⟨ω.1.1, fun j ↦ (Φ.symm ⟨ω.1.2 j, subset_of_union_walkSupport_eq ω.2 j⟩).1⟩,
    union_walkSupport_stepEquiv_symm_eq Φ hψ hZ hX ω.2⟩
  left_inv ω := by
    obtain ⟨⟨j, ω⟩, h⟩ := ω
    simp
  right_inv ω := by
    obtain ⟨⟨j, ω⟩, h⟩ := ω
    simp

theorem walkEquivOfStepEquiv_apply (hψ : Set.InjOn ψ Z) (hZ : Z.image ψ = Z')
    (hX : ∀ i, X' (Φ i) = (X i).image ψ)
    (ω : {ω : (j : ℕ) × (Fin (j + 1) → ι) // X (ω.2 0) ∪ walkSupport X ω.2 = Z}) :
    (walkEquivOfStepEquiv Φ hψ hZ hX ω).1 =
      ⟨ω.1.1, fun j ↦ (Φ ⟨ω.1.2 j, subset_of_union_walkSupport_eq ω.2 j⟩).1⟩ :=
  rfl

end Walks

end Parametrix

namespace Matrix

open Parametrix

section Kernel

variable {ι ι' κ κ' m m' U R : Type*} [DecidableEq κ] [DecidableEq κ'] [Fintype m]
  [DecidableEq m] [Fintype m'] [DecidableEq m'] [NormedRing R] {X : ι → Finset κ}
  {X' : ι' → Finset κ'} {Z : Finset κ} {Z' : Finset κ'}

/-- **The rows and columns of a walk term**: its rows are rows of the first factor, its columns
columns of the first factor or of a later one. -/
theorem mem_range_of_walkProd_apply_ne_zero {P T : ι → Matrix m m R} {f : U → m} {n : ℕ}
    {ω : Fin (n + 1) → ι} (hP : ∀ a b, P (ω 0) a b ≠ 0 → a ∈ Set.range f ∧ b ∈ Set.range f)
    (hT : ∀ k : Fin n, ∀ a b, T (ω k.succ) a b ≠ 0 → b ∈ Set.range f) {a b : m}
    (h : walkProd P T ω a b ≠ 0) : a ∈ Set.range f ∧ b ∈ Set.range f := by
  rw [walkProd] at h
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply] at h
    obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hP a d (left_ne_zero_of_mul hd)).1
  · rcases exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero h with
      ⟨d, hd⟩ | ⟨M, hM, d, hd⟩
    · exact (hP d b hd).2
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hM
      exact hT k d b hd

/-- **Two polymer kernels along a common lift** ([CV1, eq:rgcov-local-polymer-kernel], the walk
expansions): let `Φ` match the steps `i` with `X i ⊆ Z` and `i'` with `X' i' ⊆ Z'`
(`Parametrix.walkEquivOfStepEquiv`). If at these steps the pieces `P_i` have their rows and
columns in `f(U)` and the defects `T_i` their columns, likewise on the second side along `f'`,
and the restrictions of `P_i`, `T_i` along `f` are those of `P'_{Φ i}`, `T'_{Φ i}` along `f'`, then
the polymer kernels of `Z` and `Z'` have the same restrictions. -/
theorem submatrix_polymerKernel_eq_of_stepEquiv (Φ : {i // X i ⊆ Z} ≃ {i' // X' i' ⊆ Z'})
    {ψ : κ → κ'} (hψ : Set.InjOn ψ Z) (hZ : Z.image ψ = Z')
    (hX : ∀ i, X' (Φ i) = (X i).image ψ) [Finite U] {P T : ι → Matrix m m R}
    {P' T' : ι' → Matrix m' m' R} {f : U → m} {f' : U → m'} (hf : Injective f)
    (hf' : Injective f')
    (hP : ∀ i : {i // X i ⊆ Z}, ∀ a b, P i a b ≠ 0 → a ∈ Set.range f ∧ b ∈ Set.range f)
    (hT : ∀ i : {i // X i ⊆ Z}, ∀ a b, T i a b ≠ 0 → b ∈ Set.range f)
    (hP' : ∀ i : {i' // X' i' ⊆ Z'}, ∀ a b, P' i a b ≠ 0 → a ∈ Set.range f' ∧ b ∈ Set.range f')
    (hT' : ∀ i : {i' // X' i' ⊆ Z'}, ∀ a b, T' i a b ≠ 0 → b ∈ Set.range f')
    (hPP : ∀ i : {i // X i ⊆ Z}, (P i).submatrix f f = (P' (Φ i)).submatrix f' f')
    (hTT : ∀ i : {i // X i ⊆ Z}, (T i).submatrix f f = (T' (Φ i)).submatrix f' f') :
    (polymerKernel (fun ω ↦ X (ω.2 0) ∪ walkSupport X ω.2) 1 P T Z).submatrix f f =
      (polymerKernel (fun ω ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1 P' T' Z').submatrix f' f' := by
  classical
  have := Fintype.ofFinite U
  have hG : ∀ ω : (j : ℕ) × (Fin (j + 1) → ι), X (ω.2 0) ∪ walkSupport X ω.2 = Z →
      ∀ a b, ((1 : Matrix m m R) * walkProd P T ω.2) a b ≠ 0 →
        a ∈ Set.range f ∧ b ∈ Set.range f := fun ω hω a b h ↦ by
    rw [Matrix.one_mul] at h
    exact mem_range_of_walkProd_apply_ne_zero (hP ⟨_, subset_of_union_walkSupport_eq hω 0⟩)
      (fun k ↦ hT ⟨_, subset_of_union_walkSupport_eq hω k.succ⟩) h
  have hG' : ∀ ω : (j : ℕ) × (Fin (j + 1) → ι'), X' (ω.2 0) ∪ walkSupport X' ω.2 = Z' →
      ∀ a b, ((1 : Matrix m' m' R) * walkProd P' T' ω.2) a b ≠ 0 →
        a ∈ Set.range f' ∧ b ∈ Set.range f' := fun ω hω a b h ↦ by
    rw [Matrix.one_mul] at h
    exact mem_range_of_walkProd_apply_ne_zero (hP' ⟨_, subset_of_union_walkSupport_eq hω 0⟩)
      (fun k ↦ hT' ⟨_, subset_of_union_walkSupport_eq hω k.succ⟩) h
  obtain ⟨h₁, h₂⟩ := submatrix_polymerPart_eq_of_equiv hG hG'
    (walkEquivOfStepEquiv Φ hψ hZ hX) 1 1 (fun ω ↦ (walkProd P T ω.1.2).submatrix f f)
    (fun ω ↦ by simp) fun ω ↦ by
      simp only [Matrix.one_mul, Units.val_one, inv_one, Matrix.mul_one,
        walkEquivOfStepEquiv_apply]
      rw [submatrix_walkProd_of_row_support hf' (fun t j h ↦ (hP' _ _ _ h).2)
        (fun k t j h ↦ hT' _ _ _ h), submatrix_walkProd_of_row_support hf
        (fun t j h ↦ (hP ⟨_, subset_of_union_walkSupport_eq ω.2 0⟩ _ _ h).2)
        (fun k t j h ↦ hT ⟨_, subset_of_union_walkSupport_eq ω.2 k.succ⟩ _ _ h)]
      simp only [walkProd, ← hPP, ← hTT]
  unfold polymerKernel
  rw [h₁, h₂]

end Kernel

end Matrix
