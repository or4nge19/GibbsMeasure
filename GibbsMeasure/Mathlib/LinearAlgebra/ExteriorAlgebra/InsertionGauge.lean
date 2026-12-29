/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionKernel

/-!
# Parity and gauge scaling of inserted kernels

For the inserted matrix `Ins[T]` and the inserted kernel `G[k]` (`ExteriorAlgebra.ins`,
`ExteriorAlgebra.insKernel`):

* `ExteriorAlgebra.ins_mem_even`: `Ins[T]` is even when `T` connects only subsets of equal parity;
  `ExteriorAlgebra.insKernel_mem_even`: so is `G[k]` for a parity-preserving kernel.
* `ExteriorAlgebra.insKernel_eq_smul_ins_mul_ins`: `G[k] = c • Ins[T] Ins[diag(∏ -ωφ)]`, the
  crossing exponential written as an inserted Fock weight (`ins_fockWeight_eq_exp_crossingSum`).
* `ExteriorAlgebra.blockScale`, `ExteriorAlgebra.map_blockScale_ins`: scaling the upper generators
  by `u` and the lower ones by `l` sends `Ins[T]` to `Ins[diag(∏ u) T diag(∏ l)]`.
* `ExteriorAlgebra.insKernel_add_add_sub_eq_map_blockScale`: the real gauge rule of `G[k]`
  ([LP1, eq:diag-kernel-conditions] with the phases of QED3.tex 31a47c5:2985–2995): for a gauge
  covariant kernel with unimodular multiplicative phases, shifting the two potentials by `d g'`,
  `d g` and the temporal parameter by `g' - g` scales the upper generators by `φ(g')` and the lower
  ones by `φ(-g)`. With trivial phases this is `insKernel_add_add_sub`.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace ExteriorAlgebra

section Even

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι]

/-- A basis monomial of even degree is even. -/
theorem basis_mem_even_of_even_card (b : Module.Basis ι R M) {u : Finset ι}
    (hu : Even u.card) :
    b.ExteriorAlgebra u ∈ CliffordAlgebra.even (0 : QuadraticForm R M) := by
  have h := map_basis_mem_exteriorPower b LinearMap.id u
  rw [map_id, AlgHom.id_apply] at h
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  exact Submodule.mem_iSup_of_mem
    (⟨u.card, (ZMod.natCast_eq_zero_iff_even).2 hu⟩ : {n : ℕ // (n : ZMod 2) = 0}) h

variable {I : Type*} [LinearOrder I] [Fintype I] [StarRing R]
  {b : Module.Basis (I ⊕ₗ I) R M} {f : M →ₛₗ[starRingEnd R] M}

/-- **`Ins[T]` is even for a parity-preserving matrix**: if `T s t ≠ 0` only when `#s + #t` is
even. -/
theorem ins_mem_even (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    {T : Matrix (Finset I) (Finset I) R} (hT : ∀ s t, T s t ≠ 0 → Even (s.card + t.card)) :
    ins b f T ∈ CliffordAlgebra.even (0 : QuadraticForm R M) := by
  refine Subalgebra.sum_mem _ fun s _ ↦ Subalgebra.sum_mem _ fun t _ ↦ ?_
  by_cases h : T s t = 0
  · rw [h, zero_smul]
    exact Subalgebra.zero_mem _
  refine Subalgebra.smul_mem _ ?_ _
  rw [reflection_upperMonomial hf, smul_mul_assoc, lowerMonomial_mul_upperMonomial]
  refine Subalgebra.smul_mem _ (basis_mem_even_of_even_card b ?_) _
  have hdisj : Disjoint (t.map (lowerEmb I).toEmbedding) (s.map (upperEmb I).toEmbedding) := by
    refine Finset.disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact not_mem_map_upperEmb_inl s i hx'
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, add_comm]
  exact hT s t h

end Even

section Kernel

variable {𝕜 M I : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M] [LinearOrder I] [Fintype I]
  [Module ℚ (ExteriorAlgebra 𝕜 M)] {b : Module.Basis (I ⊕ₗ I) 𝕜 M}
  {f : M →ₛₗ[starRingEnd 𝕜] M} {S P : Type*} [Fintype S] [AddCommGroup P]

/-- **The inserted kernel as a product of two inserted matrices**: the crossing exponential
`e^{-∑ᵢ ωᵢ φᵢ Θζᵢ ζᵢ}` is the insertion of the Fock weight of `-ωφ`. -/
theorem insKernel_eq_smul_ins_mul_ins
    (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i))) (ω : I → ℝ) (φ : P → I → 𝕜)
    (d : P →+ (S → ℝ)) (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜)
    (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d k A' A a =
      (((∏ s, gaussianPDFReal 0 1 (A' s - A s - d a s))⁻¹ : ℝ) : 𝕜) •
        (ins b f (fockWeight (fun i ↦ (√(ω i) : 𝕜)) * k A' (A + d a) * fockWeight (φ a) *
          fockWeight (fun i ↦ (√(ω i) : 𝕜))) *
          ins b f (fockWeight (-fun i ↦ (ω i : 𝕜) * φ a i))) := by
  rw [insKernel, ← crossingSum_neg, ins_fockWeight_eq_exp_crossingSum hf]

/-- **`G[k]` is even for a parity-preserving kernel.** -/
theorem insKernel_mem_even (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (ω : I → ℝ) (φ : P → I → 𝕜) (d : P →+ (S → ℝ))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜}
    (hk : ∀ A' A s t, k A' A s t ≠ 0 → Even (s.card + t.card)) (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d k A' A a ∈ CliffordAlgebra.even (0 : QuadraticForm 𝕜 M) := by
  rw [insKernel_eq_smul_ins_mul_ins hf]
  refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (ins_mem_even hf fun s t h ↦ ?_)
    (ins_mem_even hf fun s t h ↦ ?_)) _
  · refine hk A' (A + d a) s t fun h0 ↦ h ?_
    simp [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, h0]
  · by_cases hst : s = t
    · rw [hst]
      exact ⟨t.card, rfl⟩
    · exact absurd (Matrix.diagonal_apply_ne _ hst) h

end Kernel

section Scale

variable {R M I : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [Fintype I] (b : Module.Basis (I ⊕ₗ I) R M) {f : M →ₛₗ[starRingEnd R] M}

/-- **The block scaling** of the generators: the upper generators `b (inr i)` by `u i` and the
lower generators `b (inl i)` by `l i`. -/
noncomputable def blockScale (u l : I → R) : M →ₗ[R] M :=
  b.constr R fun j ↦ Sum.elim (fun i ↦ l i • b (toLex (Sum.inl i)))
    (fun i ↦ u i • b (toLex (Sum.inr i))) (ofLex j)

variable {b}

omit [StarRing R] [Fintype I] [LinearOrder I] in
theorem blockScale_inl (u l : I → R) (i : I) :
    blockScale b u l (b (toLex (Sum.inl i))) = l i • b (toLex (Sum.inl i)) := by
  simp [blockScale]

omit [StarRing R] [Fintype I] [LinearOrder I] in
theorem blockScale_inr (u l : I → R) (i : I) :
    blockScale b u l (b (toLex (Sum.inr i))) = u i • b (toLex (Sum.inr i)) := by
  simp [blockScale]

omit [StarRing R] [Fintype I] [LinearOrder I] in
/-- The block scaling by `1` is the identity. -/
theorem blockScale_one : blockScale b (fun _ ↦ (1 : R)) (fun _ ↦ 1) = LinearMap.id := by
  refine b.ext fun m ↦ ?_
  obtain ⟨m, rfl⟩ := toLex.surjective m
  rcases m with i | i
  · rw [blockScale_inl, one_smul, LinearMap.id_apply]
  · rw [blockScale_inr, one_smul, LinearMap.id_apply]

omit [StarRing R] [Fintype I] in
theorem map_blockScale_lowerMonomial (u l : I → R) (t : Finset I) :
    map (blockScale b u l) (lowerMonomial b t) = (∏ i ∈ t, l i) • lowerMonomial b t := by
  rw [lowerMonomial, ← prod_sort_ι_basis b (lowerEmb I), map_list_prod, List.map_map]
  have h : ∀ i, (map (blockScale b u l) ∘ fun i ↦ ι R (b ((lowerEmb I) i))) i =
      l i • ι R (b ((lowerEmb I) i)) := fun i ↦ by
    simp [lowerEmb_apply, blockScale_inl]
  rw [List.map_congr_left fun i _ ↦ h i, list_prod_map_smul]
  congr 1
  conv_rhs => rw [← t.sort_toFinset (· ≤ ·)]
  rw [List.prod_toFinset _ (t.sort_nodup _)]

omit [StarRing R] [Fintype I] in
theorem map_blockScale_upperMonomial (u l : I → R) (s : Finset I) :
    map (blockScale b u l) (upperMonomial b s) = (∏ i ∈ s, u i) • upperMonomial b s := by
  rw [upperMonomial, ← prod_sort_ι_basis b (upperEmb I), map_list_prod, List.map_map]
  have h : ∀ i, (map (blockScale b u l) ∘ fun i ↦ ι R (b ((upperEmb I) i))) i =
      u i • ι R (b ((upperEmb I) i)) := fun i ↦ by
    simp [upperEmb_apply, blockScale_inr]
  rw [List.map_congr_left fun i _ ↦ h i, list_prod_map_smul]
  congr 1
  conv_rhs => rw [← s.sort_toFinset (· ≤ ·)]
  rw [List.prod_toFinset _ (s.sort_nodup _)]

/-- **The gauge rule on both blocks**: scaling the upper generators by `u` and the lower ones by
`l` sends `Ins[T]` to `Ins[diag(∏ u) T diag(∏ l)]`. -/
theorem map_blockScale_ins (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (u l : I → R) (T : Matrix (Finset I) (Finset I) R) :
    map (blockScale b u l) (ins b f T) = ins b f (fockWeight u * T * fockWeight l) := by
  simp only [ins, map_sum, map_smul, map_mul, reflection_upperMonomial hf,
    map_blockScale_lowerMonomial, map_blockScale_upperMonomial, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal]
  congr 1
  ring

end Scale

section Gauge

variable {𝕜 M I : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M] [LinearOrder I] [Fintype I]
  [Module ℚ (ExteriorAlgebra 𝕜 M)] {b : Module.Basis (I ⊕ₗ I) 𝕜 M}
  {f : M →ₛₗ[starRingEnd 𝕜] M} {S P : Type*} [Fintype S] [AddCommGroup P]

/-- **The real gauge rule of `G[k]`**: for a gauge covariant kernel and unimodular multiplicative
phases, `G[k](A' + d g', A + d g, a + g' - g)` is `G[k](A', A, a)` with the upper generators scaled
by `φ(g')` and the lower ones by `φ(-g)`. -/
theorem insKernel_add_add_sub_eq_map_blockScale
    (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i))) (ω : I → ℝ) {φ : P → I → 𝕜}
    (hφ1 : ∀ a i, star (φ a i) * φ a i = 1) (hφadd : ∀ a a', φ (a + a') = φ a * φ a')
    (d : P →+ (S → ℝ)) {k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜}
    (hk : ∀ A' A a, k (A' + d a) (A + d a) * fockWeight (φ a) = fockWeight (φ a) * k A' A)
    (g g' : P) (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d k (A' + d g') (A + d g) (a + g' - g) =
      map (blockScale b (φ g') (φ (-g))) (insKernel b f ω φ d k A' A a) := by
  have hgauss : ∀ s, (A' + d g') s - (A + d g) s - d (a + g' - g) s = A' s - A s - d a s := by
    intro s
    simp only [Pi.add_apply, map_sub, map_add, Pi.sub_apply]
    ring
  have hφa : φ (a + g' - g) = φ g' * φ a * φ (-g) := by
    rw [sub_eq_add_neg, hφadd, hφadd]
    ring
  have hinv : fockWeight (star (φ g')) * fockWeight (φ g') = 1 := by
    rw [fockWeight_mul]
    have h1 : star (φ g') * φ g' = fun _ ↦ (1 : 𝕜) := funext fun i ↦ hφ1 g' i
    rw [h1, fockWeight_one]
  have hker : k (A' + d g') (A + d g + d (a + g' - g)) =
      fockWeight (φ g') * k A' (A + d a) * fockWeight (star (φ g')) := by
    have h := hk A' (A + d a) g'
    have e : A + d g + d (a + g' - g) = A + d a + d g' := by
      simp only [map_sub, map_add]
      abel
    rw [e, ← h, Matrix.mul_assoc, fockWeight_mul (φ g') (star (φ g'))]
    have h2 : φ g' * star (φ g') = fun _ ↦ (1 : 𝕜) :=
      funext fun i ↦ by rw [Pi.mul_apply, mul_comm]; exact hφ1 g' i
    rw [h2, fockWeight_one, Matrix.mul_one]
  rw [insKernel_eq_smul_ins_mul_ins hf, insKernel_eq_smul_ins_mul_ins hf, map_smul, map_mul,
    map_blockScale_ins hf, map_blockScale_ins hf]
  simp only [hgauss, hker, hφa]
  set w : I → 𝕜 := fun i ↦ (√(ω i) : 𝕜)
  have hc : fockWeight w * fockWeight (φ g') = fockWeight (φ g') * fockWeight w := by
    rw [fockWeight_mul, fockWeight_mul, mul_comm]
  have hd : fockWeight (star (φ g')) * fockWeight (φ g' * φ a * φ (-g)) * fockWeight w =
      fockWeight (φ a) * fockWeight w * fockWeight (φ (-g)) := by
    simp only [fockWeight_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply]
    linear_combination (φ a i * φ (-g) i * w i) * hφ1 g' i
  have e₁ : fockWeight w * (fockWeight (φ g') * k A' (A + d a) * fockWeight (star (φ g'))) *
      fockWeight (φ g' * φ a * φ (-g)) * fockWeight w =
      fockWeight (φ g') * (fockWeight w * k A' (A + d a) * fockWeight (φ a) * fockWeight w) *
        fockWeight (φ (-g)) := by
    calc _ = fockWeight w * fockWeight (φ g') * k A' (A + d a) *
          (fockWeight (star (φ g')) * fockWeight (φ g' * φ a * φ (-g)) * fockWeight w) := by
          simp only [Matrix.mul_assoc]
      _ = fockWeight (φ g') * fockWeight w * k A' (A + d a) *
          (fockWeight (φ a) * fockWeight w * fockWeight (φ (-g))) := by rw [hc, hd]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e₂ : fockWeight (-fun i ↦ (ω i : 𝕜) * (φ g' * φ a * φ (-g)) i) =
      fockWeight (φ g') * fockWeight (-fun i ↦ (ω i : 𝕜) * φ a i) * fockWeight (φ (-g)) := by
    simp only [fockWeight_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  rw [e₁, e₂]

end Gauge

end ExteriorAlgebra
