/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
import Mathlib.Tactic.Abel

/-!
# The adjoint coboundary and the Hodge Laplacian of a cubical lattice

On total cochains the adjoint coboundary is `totalCodiff e V x = ∑ j, contract j (Δ_[-e j] V x)`:
the contraction `contract j` is the transpose of `wedge j` and the backward difference
`Δ_[-e j]` that of `Δ_[e j]`, so for a finite `X` it is the transpose of `totalCoboundary e` for
the pairing `∑ₓ ∑_I U x I * V x I`, in which the cells are orthonormal
(`sum_totalCoboundary_mul`). Because the differences commute and `contract i`, `wedge j`
anticommute to `δᵢⱼ`, the Hodge Laplacian of the flat cubical complex is the lattice Laplacian
acting on each component (`totalCodiff_totalCoboundary_add_totalCoboundary_totalCodiff`):
`d* d + d d* = ∑ⱼ Δ_[-e j] Δ_[e j]`, `(d* d + d d*) U x = ∑ⱼ (2 U x - U (x + e j) - U (x - e j))`.

The codifferential squares to zero on every lattice (`codiff_codiff`).
On `k`-cochains `codiff e k : C^{k+1} → C^k` is the transpose of `coboundary e k`
(`sum_coboundary_mul`), and `hodgeLaplacian e k` is `d* d` in degree `0` and `d* d + d d*` above
(`hodgeLaplacian_zero`, `hodgeLaplacian_succ`); it is the componentwise lattice Laplacian
(`hodgeLaplacian_apply_nsmul`), symmetric (`sum_hodgeLaplacian_mul_comm`), and its bilinear form is
`⟨d u, d v⟩ + ⟨d* u, d* v⟩` (`sum_hodgeLaplacian_mul_succ`, `sum_hodgeLaplacian_mul_zero`), so it
is nonnegative (`sum_hodgeLaplacian_mul_self_nonneg`). Along a map `φ` sending the steps to steps,
`d*` commutes with the composition on cells (`codiff_comp`, as `coboundary_comp` for `d`): the
descent of a periodic cochain to a torus commutes with `d*`.
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {X ι S R : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CommRing S]
  [AddCommGroup R] [Module S R]

/-! ### Total cochains -/

/-- The adjoint coboundary of total cochains, `d* V = ∑ⱼ e_j* ⌟ Δ_[-e j] V`. In the basis,
`d* V x I = ∑_{j ∉ I} (-1 : ℤ) ^ #{i ∈ I | i < j} (V (x - e j) (insert j I) - V x (insert j I))`
(`totalCodiff_apply_zsmul`): the signed sum over the cubes having `x + [0,1]^I` as a face. -/
def totalCodiff (e : ι → X) : (X → Finset ι → R) →+ X → Finset ι → R where
  map_zero' := by ext x; simp [fwdDiff]
  toFun V x := ∑ j, contract j (fwdDiff (-e j) V x)
  map_add' U V := by ext x; simp [fwdDiff, sub_add_sub_comm, sum_add_distrib]

theorem totalCodiff_apply' (e : ι → X) (V : X → Finset ι → R) (x : X) :
    totalCodiff e V x = ∑ j, contract j (fwdDiff (-e j) V x) :=
  rfl

theorem totalCodiff_apply_zsmul (e : ι → X) (V : X → Finset ι → R) (x : X) (I : Finset ι) :
    totalCodiff e V x I = ∑ j ∈ univ.filter (· ∉ I),
      (-1 : ℤ) ^ #{i ∈ I | i < j} • (V (x - e j) (insert j I) - V x (insert j I)) := by
  rw [totalCodiff_apply', Finset.sum_apply, ← sum_filter_add_sum_filter_not univ (· ∈ I)]
  simp only [contract_apply_zsmul, fwdDiff, Pi.sub_apply, ← sub_eq_add_neg]
  rw [sum_eq_zero fun j hj ↦ ite_eq_left (mem_filter.1 hj).2, zero_add]
  exact sum_congr rfl fun j hj ↦ ite_eq_right (mem_filter.1 hj).2

section

variable {R : Type*} [CommRing R]

/-- The additive formula specialized to scalar coefficients. -/
theorem totalCodiff_apply (e : ι → X) (V : X → Finset ι → R) (x : X) (I : Finset ι) :
    totalCodiff e V x I = ∑ j ∈ univ.filter (· ∉ I),
      (-1 : R) ^ #{i ∈ I | i < j} * (V (x - e j) (insert j I) - V x (insert j I)) := by
  simp only [totalCodiff_apply_zsmul, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

end

/-- The total adjoint coboundary of a cochain of degree `k + 1` has degree `k`. -/
theorem totalCodiff_apply_of_card_ne {e : ι → X} {k : ℕ} {V : X → Finset ι → R}
    (hV : ∀ x J, #J ≠ k + 1 → V x J = 0) (x : X) {I : Finset ι} (hI : #I ≠ k) :
    totalCodiff e V x I = 0 := by
  rw [totalCodiff_apply_zsmul]
  refine sum_eq_zero fun j hj ↦ ?_
  have hne : #(insert j I) ≠ k + 1 := by
    rw [card_insert_of_notMem (mem_filter.1 hj).2]; omega
  rw [hV _ _ hne, hV _ _ hne, sub_self, smul_zero]

/-- The total codifferential squares to zero, without finiteness of the lattice. -/
@[simp]
theorem totalCodiff_totalCodiff (e : ι → X) (U : X → Finset ι → R) :
    totalCodiff e (totalCodiff e U) = 0 := by
  ext x : 1
  have h : ∀ i, fwdDiff (-e i) (totalCodiff e U) x =
      ∑ j, contract j (fwdDiff (-e i) (fwdDiff (-e j) U) x) := fun i ↦ by
    simp only [fwdDiff, totalCodiff_apply', ← sum_sub_distrib, ← map_sub]
  simp only [totalCodiff_apply', h, map_sum, Pi.zero_apply]
  refine sum_contract_contract_of_symm fun i j ↦ ?_
  simp only [fwdDiff]
  rw [add_right_comm x (-e j) (-e i)]
  abel

/-- Summation by parts for arbitrary module-valued cochains and a bilinear pairing. -/
theorem sum_totalCoboundary_bilinear {N P : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] [Fintype X] (B : R →ₗ[S] N →ₗ[S] P)
    (e : ι → X) (U : X → Finset ι → R) (V : X → Finset ι → N) :
    ∑ x, ∑ J, B (totalCoboundary e U x J) (V x J) =
      ∑ x, ∑ I, B (U x I) (totalCodiff e V x I) := by
  have h₁ : ∀ x, ∑ J, B (totalCoboundary e U x J) (V x J) =
      ∑ j, (∑ I, B (U (x + e j) I) (contract j (V x) I) -
        ∑ I, B (U x I) (contract j (V x) I)) := fun x ↦ by
    simp only [totalCoboundary_apply', Finset.sum_apply, map_sum, LinearMap.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_wedge_bilinear, ← sum_sub_distrib]
    simp [fwdDiff]
  have h₂ : ∀ x, ∑ I, B (U x I) (totalCodiff e V x I) =
      ∑ j, (∑ I, B (U x I) (contract j (V (x - e j)) I) -
        ∑ I, B (U x I) (contract j (V x) I)) := fun x ↦ by
    simp only [totalCodiff_apply', Finset.sum_apply, map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ ↦ ?_
    simp [fwdDiff, sub_eq_add_neg]
  simp only [h₁, h₂, sum_sub_distrib]
  congr 1
  rw [sum_comm, sum_comm (f := fun x j ↦
    ∑ I, B (U x I) (contract j (V (x - e j)) I))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← (Equiv.subRight (e j)).sum_comp]
  simp

section

variable {R : Type*} [CommRing R]

/-- **`d*` is the transpose of `d`** for the pairing in which the cells are orthonormal. -/
theorem sum_totalCoboundary_mul [Fintype X] (e : ι → X) (U V : X → Finset ι → R) :
    ∑ x, ∑ J, totalCoboundary e U x J * V x J = ∑ x, ∑ I, U x I * totalCodiff e
      V x I :=
  sum_totalCoboundary_bilinear (LinearMap.lsmul R R) e U V

end

/-- `∑ᵢⱼ (e_i* ⌟ e_j ∧ a i j + e_j ∧ e_i* ⌟ a i j) = ∑ᵢ a i i`. -/
theorem sum_contract_wedge_add_wedge_contract (a : ι → ι → Finset ι → R) :
    ∑ i, ∑ j, (contract i (wedge j (a i j)) + wedge j (contract
      i (a i j))) = ∑ i, a i i := by
  simp_rw [contract_wedge_add_wedge_contract]
  exact sum_congr rfl fun i _ ↦ by simp

/-- **The Hodge Laplacian of the flat cubical complex is the lattice Laplacian on each
component**: `d* d + d d* = ∑ⱼ Δ_[-e j] Δ_[e j]`, since the differences commute and
`contract i`, `wedge j` anticommute to `δᵢⱼ`. -/
theorem totalCodiff_totalCoboundary_add_totalCoboundary_totalCodiff (e : ι → X)
    (U : X → Finset ι → R) :
    totalCodiff e (totalCoboundary e U) + totalCoboundary e
      (totalCodiff e U) =
      ∑ j, fwdDiff (-e j) (fwdDiff (e j) U) := by
  ext x : 1
  have h₁ : ∀ i, fwdDiff (-e i) (totalCoboundary e U) x =
      ∑ j, wedge j (fwdDiff (-e i) (fwdDiff (e j) U) x) := fun i ↦ by
    simp only [fwdDiff, totalCoboundary_apply', ← sum_sub_distrib, ← map_sub]
  have h₂ : ∀ j, fwdDiff (e j) (totalCodiff e U) x =
      ∑ i, contract i (fwdDiff (-e i) (fwdDiff (e j) U) x) := fun j ↦ by
    simp only [fwdDiff, totalCodiff_apply', ← sum_sub_distrib, ← map_sub]
    refine sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [add_right_comm x (e j) (-e i)]
    abel
  simp only [Pi.add_apply, totalCodiff_apply', totalCoboundary_apply', h₁, h₂, map_sum,
    Finset.sum_apply]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i ↦ wedge j (contract i _)),
    ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  exact sum_contract_wedge_add_wedge_contract _

omit [LinearOrder ι] [Fintype ι] in
theorem fwdDiff_neg_fwdDiff_apply (h : X) (U : X → Finset ι → R) (x : X) :
    fwdDiff (-h) (fwdDiff h U) x = 2 • U x - U (x + h) - U (x - h) := by
  simp only [fwdDiff, ← sub_eq_add_neg, sub_add_cancel]
  abel

/-! ### `k`-cochains -/

variable {e : ι → X} {k : ℕ}

/-- The adjoint coboundary `d* : C^{k+1} → C^k`:
`d* v (x + [0,1]^I) = ∑_{j ∉ I} (-1 : ℤ) ^ #{i ∈ I | i < j} (v (x - e j, I ∪ j) - v (x, I ∪ j))`. -/
def codiff (e : ι → X) (k : ℕ) :
    (CubicalCell X ι (k + 1) → R) →+ CubicalCell X ι k → R :=
  (restrict k).comp ((totalCodiff e).comp (extend (k + 1)))

theorem extend_codiff (v : CubicalCell X ι (k + 1) → R) :
    extend k (codiff e k v) = totalCodiff e (extend (k + 1)
      v) :=
  extend_restrict fun x _ hI ↦
    totalCodiff_apply_of_card_ne (fun x _ hJ ↦ extend_apply_of_card_ne v x hJ) x hI

/-- The codifferential squares to zero for arbitrary module coefficients on any lattice. -/
theorem codiff_codiff (w : CubicalCell X ι (k + 2) → R) :
    codiff e k (codiff e (k + 1) w) = 0 := by
  apply extend_injective (k := k)
  rw [extend_codiff, extend_codiff, totalCodiff_totalCodiff, map_zero]

/-- The total adjoint coboundary vanishes on cochains of degree `0`. -/
theorem totalCodiff_extend_zero (u : CubicalCell X ι 0 → R) : totalCodiff e (extend
  0 u) = 0 := by
  ext x I
  rw [totalCodiff_apply_zsmul, Pi.zero_apply, Pi.zero_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have hne : #(insert j I) ≠ 0 := (card_pos.2 ⟨j, mem_insert_self j I⟩).ne'
  rw [extend_apply_of_card_ne _ _ hne, extend_apply_of_card_ne _ _ hne, sub_self, smul_zero]

omit [AddCommGroup X] [LinearOrder ι] in
/-- Extension by zero preserves every bilinear pairing of cochains. -/
theorem sum_bilinear_eq_sum_extend_bilinear {N P : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] [Fintype X] (B : R →ₗ[S] N →ₗ[S] P)
    (u : CubicalCell X ι k → R) (v : CubicalCell X ι k → N) :
    ∑ c, B (u c) (v c) =
      ∑ x, ∑ I, B (extend k u x I) (extend k v x I) := by
  rw [← Equiv.sum_comp (equivProd (X := X) (ι := ι) (k := k)).symm
    (fun c ↦ B (u c) (v c)), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_filter_add_sum_filter_not univ (fun I : Finset ι ↦ #I = k)]
  rw [sum_eq_zero (s := univ.filter fun I : Finset ι ↦ ¬#I = k) fun I hI ↦ by
    rw [extend_apply_of_card_ne _ _ (mem_filter.1 hI).2, map_zero,
      LinearMap.zero_apply], add_zero]
  rw [sum_subtype (p := (· ∈ Set.powersetCard ι k))
    (F := inferInstanceAs (Fintype (Set.powersetCard ι k)))
    (univ.filter fun I : Finset ι ↦ #I = k) (fun I ↦ by simp [Set.powersetCard.mem_iff])]
  simp

section

variable {R : Type*} [CommRing R]

omit [AddCommGroup X] [LinearOrder ι] in
/-- The pairing of `k`-cochains, `∑_c u c * v c`, is that of their extensions. -/
theorem sum_mul_eq_sum_extend_mul [Fintype X] (u v : CubicalCell X ι k → R) :
    ∑ c, u c * v c = ∑ x, ∑ I, extend k u x I * extend k v x I :=
  sum_bilinear_eq_sum_extend_bilinear (LinearMap.lsmul R R) u v

end

/-- The codifferential is transpose to the coboundary for every bilinear pairing. -/
theorem sum_coboundary_bilinear {N P : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] [Fintype X] (B : R →ₗ[S] N →ₗ[S] P)
    (u : CubicalCell X ι k → R) (v : CubicalCell X ι (k + 1) → N) :
    ∑ c, B (coboundary e k u c) (v c) =
      ∑ c, B (u c) (codiff e k v c) := by
  rw [sum_bilinear_eq_sum_extend_bilinear, sum_bilinear_eq_sum_extend_bilinear,
    extend_coboundary, extend_codiff, sum_totalCoboundary_bilinear]

/-- On a one-cochain the codifferential is the sum of backward differences. -/
theorem codiff_zero_apply (v : CubicalCell X ι 1 → R) (x : X) :
    codiff e 0 v (vertexEquiv x) =
      ∑ j, (v (linkEquiv (x - e j, j)) - v (linkEquiv (x, j))) := by
  have h : codiff e 0 v (vertexEquiv x) =
      totalCodiff e (extend 1 v) x ∅ := rfl
  rw [h, totalCodiff_apply_zsmul]
  simp only [notMem_empty, not_false_eq_true, filter_empty, card_empty, pow_zero,
    one_smul, insert_empty_eq, filter_true_of_mem fun _ _ ↦ trivial]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [extend_apply_of_card_eq _ _ (card_singleton j),
    extend_apply_of_card_eq _ _ (card_singleton j)]
  rfl

section

variable {R : Type*} [CommRing R]

/-- **`d*` is the transpose of `d`** on `k`-cochains of a finite lattice. -/
theorem sum_coboundary_mul [Fintype X] (u : CubicalCell X ι k → R)
    (v : CubicalCell X ι (k + 1) → R) :
    ∑ c, coboundary e k u c * v c = ∑ c, u c * codiff e k v c :=
  sum_coboundary_bilinear (LinearMap.lsmul R R) u v

end

/-- The Hodge Laplacian on `k`-cochains: the degree-`k` part of `d* d + d d*`. -/
def hodgeLaplacian (e : ι → X) (k : ℕ) :
    (CubicalCell X ι k → R) →+ CubicalCell X ι k → R :=
  (restrict k).comp (AddMonoidHom.comp
    ((totalCodiff e).comp (totalCoboundary e) + (totalCoboundary e).comp (totalCodiff e))
    (extend k))

theorem hodgeLaplacian_zero :
    hodgeLaplacian (R := R) e 0 = (codiff e 0).comp (coboundary e 0) := by
  ext u c
  simp only [hodgeLaplacian, codiff, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
    extend_coboundary, totalCodiff_extend_zero, map_zero, add_zero]

theorem hodgeLaplacian_succ :
    hodgeLaplacian (R := R) e (k + 1) =
      (codiff e (k + 1)).comp (coboundary e (k + 1)) +
      (coboundary e k).comp (codiff e k) := by
  ext u c
  have h₁ : codiff e (k + 1) (coboundary e (k + 1) u) =
      restrict (k + 1) (totalCodiff e (totalCoboundary e (extend
        (k + 1) u))) := by
    rw [codiff, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, extend_coboundary]
  have h₂ : coboundary e k (codiff e k u) =
      restrict (k + 1) (totalCoboundary e (totalCodiff e (extend
        (k + 1) u))) := by
    ext c
    rw [coboundary_apply_zsmul]
    simp only [restrict_apply, totalCoboundary_apply_zsmul, extend_codiff]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Pi.add_apply, h₁, h₂, hodgeLaplacian,
    map_add]

/-- **The Hodge Laplacian is the lattice Laplacian on each component**:
`Δ u (x + [0,1]^I) = ∑ⱼ (2 u (x, I) - u (x + e j, I) - u (x - e j, I))`. -/
theorem hodgeLaplacian_apply_nsmul (u : CubicalCell X ι k → R) (c : CubicalCell X ι k) :
    hodgeLaplacian e k u c =
      ∑ j, ((2 : ℕ) • u c - u ⟨c.site + e j, c.dirs⟩ - u ⟨c.site - e j, c.dirs⟩) := by
  have h : hodgeLaplacian e k u c = (totalCodiff e (totalCoboundary e
    (extend k u)) +
      totalCoboundary e (totalCodiff e (extend k u))) c.site c.dirs :=
        rfl
  rw [h, totalCodiff_totalCoboundary_add_totalCoboundary_totalCodiff, Finset.sum_apply,
    Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [fwdDiff_neg_fwdDiff_apply]
  simp [two_smul]

section

variable {R : Type*} [CommRing R]

/-- The additive formula specialized to scalar coefficients. -/
theorem hodgeLaplacian_apply (u : CubicalCell X ι k → R) (c : CubicalCell X ι k) :
    hodgeLaplacian e k u c =
      ∑ j, (2 * u c - u ⟨c.site + e j, c.dirs⟩ - u ⟨c.site - e j, c.dirs⟩) := by
  simpa only [two_smul, two_mul] using hodgeLaplacian_apply_nsmul u c

end

section

variable {R : Type*} [CommRing R]

/-- `∑ (d* w) v = ∑ w (d v)`, the transpose identity read from the other side. -/
theorem sum_codiff_mul [Fintype X] (w : CubicalCell X ι (k + 1) → R)
    (v : CubicalCell X ι k → R) :
    ∑ c, codiff e k w c * v c = ∑ c, w c * coboundary e k v c := by
  rw [sum_congr rfl fun c _ ↦ mul_comm (codiff e k w c) (v c), ← sum_coboundary_mul]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

end

section

variable {R : Type*} [CommRing R]

theorem totalCodiff_map {T : Type*} [CommRing T] (f : R →+* T) (e : ι → X)
    (V : X → Finset ι → R) :
    totalCodiff e (fun x I ↦ f (V x I)) = fun x I ↦ f (totalCodiff e V x I) := by
  ext x I
  simp [totalCodiff_apply_zsmul, map_sum]

end

section

variable {R : Type*} [CommRing R]

/-- `d*` commutes with a ring homomorphism of the coefficients: an integer cochain and its real
image have the same adjoint coboundary. -/
theorem codiff_map {T : Type*} [CommRing T] (f : R →+* T) (v : CubicalCell X ι (k + 1) → R) :
    codiff e k (fun c ↦ f (v c)) = fun c ↦ f (codiff e k v c) := by
  have h : extend (k + 1) (fun c ↦ f (v c)) = fun x I ↦ f (extend (k + 1) v x
    I) := by
    ext x I
    by_cases h : #I = k + 1 <;> simp [extend_apply, h]
  ext c
  rw [codiff, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h, totalCodiff_map]
  rfl

end

/-- The codifferential is natural in the coefficient module. -/
theorem totalCodiff_map_linearMap {N : Type*} [AddCommGroup N] [Module S N]
    (f : R →ₗ[S] N) (e : ι → X) (V : X → Finset ι → R) :
    totalCodiff e (fun x I ↦ f (V x I)) =
      fun x I ↦ f (totalCodiff e V x I) := by
  ext x I
  simp [totalCodiff_apply_zsmul]

/-- Applying a linear map to coefficients commutes with the codifferential. -/
theorem codiff_map_linearMap {N : Type*} [AddCommGroup N] [Module S N]
    (f : R →ₗ[S] N) (v : CubicalCell X ι (k + 1) → R) :
    codiff e k (fun c ↦ f (v c)) = fun c ↦ f (codiff e k v c) := by
  have h : extend (k + 1) (fun c ↦ f (v c)) =
      fun x I ↦ f (extend (k + 1) v x I) := by
    ext x I
    by_cases h : #I = k + 1 <;> simp [extend_apply, h]
  ext c
  rw [codiff, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h, totalCodiff_map_linearMap]
  rfl

section

variable {R : Type*} [CommRing R]

/-- The bilinear form of the Hodge Laplacian on `k + 1`-cochains is
`⟨d u, d v⟩ + ⟨d* u, d* v⟩`. -/
theorem sum_hodgeLaplacian_mul_succ [Fintype X] (u v : CubicalCell X ι (k + 1) → R) :
    ∑ c, hodgeLaplacian e (k + 1) u c * v c =
      ∑ c, coboundary e (k + 1) u c * coboundary e (k + 1) v c +
        ∑ c, codiff e k u c * codiff e k v c := by
  rw [hodgeLaplacian_succ]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Pi.add_apply, add_mul,
    sum_add_distrib]
  rw [sum_codiff_mul, sum_coboundary_mul (u := codiff e k u)]

end

section

variable {R : Type*} [CommRing R]

/-- The bilinear form of the Hodge Laplacian on `0`-cochains is `⟨d u, d v⟩`. -/
theorem sum_hodgeLaplacian_mul_zero [Fintype X] (u v : CubicalCell X ι 0 → R) :
    ∑ c, hodgeLaplacian e 0 u c * v c = ∑ c, coboundary e 0 u c * coboundary
      e 0 v c := by
  rw [hodgeLaplacian_zero, AddMonoidHom.comp_apply, sum_codiff_mul]

end

section

variable {R : Type*} [CommRing R]

/-- **The Hodge Laplacian is symmetric.** -/
theorem sum_hodgeLaplacian_mul_comm [Fintype X] (u v : CubicalCell X ι k → R) :
    ∑ c, hodgeLaplacian e k u c * v c = ∑ c, u c * hodgeLaplacian e k v c := by
  have h : ∑ c, hodgeLaplacian e k u c * v c = ∑ c, hodgeLaplacian e k v c * u
    c := by
    cases k with
    | zero =>
      rw [sum_hodgeLaplacian_mul_zero, sum_hodgeLaplacian_mul_zero]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    | succ k =>
      rw [sum_hodgeLaplacian_mul_succ, sum_hodgeLaplacian_mul_succ]
      congr 1 <;> exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

end

section

variable {R : Type*} [CommRing R]

/-- **The Hodge Laplacian is nonnegative.** -/
theorem sum_hodgeLaplacian_mul_self_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype X] (u : CubicalCell X ι k → R) :
    0 ≤ ∑ c, hodgeLaplacian e k u c * u c := by
  cases k with
  | zero => rw [sum_hodgeLaplacian_mul_zero]; exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  | succ k =>
    rw [sum_hodgeLaplacian_mul_succ]
    exact add_nonneg (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

end

/-- Along a map sending steps to steps (`φ (x - e i) = φ x - e' i`), the adjoint coboundary
commutes with the composition on cells: `d* (u ∘ φ) = (d* u) ∘ φ`, as `coboundary_comp` for `d`. -/
theorem codiff_comp {Y : Type*} [AddCommGroup Y] {e' : ι → Y} {φ : X → Y}
    (hφ : ∀ x i, φ (x - e i) = φ x - e' i) (u : CubicalCell Y ι (k + 1) → R) :
    codiff e k (fun c ↦ u ⟨φ c.site, c.dirs⟩) = fun c ↦ codiff e' k u ⟨φ
      c.site, c.dirs⟩ := by
  funext c
  change totalCodiff e (extend (k + 1) fun c ↦ u ⟨φ c.site, c.dirs⟩) c.site
    c.dirs =
    totalCodiff e' (extend (k + 1) u) (φ c.site) c.dirs
  rw [totalCodiff_apply_zsmul, totalCodiff_apply_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [extend_apply, hφ]

/-! ### Scalar linearity -/

@[simp]
theorem totalCodiff_smul (e : ι → X) (c : S) (U : X → Finset ι → R) :
    totalCodiff e (c • U) = c • totalCodiff e U := by
  ext x : 1
  simp only [totalCodiff_apply', fwdDiff, Pi.smul_apply, ← smul_sub,
    contract_smul, Finset.smul_sum]

/-- The total codifferential as a scalar linear map. -/
def totalCodiffₗ (S : Type*) [CommRing S] [Module S R] (e : ι → X) :
    (X → Finset ι → R) →ₗ[S] X → Finset ι → R where
  toFun := totalCodiff e
  map_add' := map_add (totalCodiff e)
  map_smul' := totalCodiff_smul e

@[simp]
theorem totalCodiffₗ_apply (e : ι → X) (U : X → Finset ι → R) :
    totalCodiffₗ S e U = totalCodiff e U := rfl

@[simp]
theorem codiff_smul (c : S) (v : CubicalCell X ι (k + 1) → R) :
    codiff e k (c • v) = c • codiff e k v := by
  simp only [codiff, AddMonoidHom.comp_apply, extend_smul, totalCodiff_smul,
    restrict_smul]

/-- The cubical codifferential as a scalar linear map. -/
def codiffₗ (S : Type*) [CommRing S] [Module S R] (e : ι → X) (k : ℕ) :
    (CubicalCell X ι (k + 1) → R) →ₗ[S] CubicalCell X ι k → R where
  toFun := codiff e k
  map_add' := map_add (codiff e k)
  map_smul' := codiff_smul

@[simp]
theorem codiffₗ_apply (v : CubicalCell X ι (k + 1) → R) :
    codiffₗ S e k v = codiff e k v := rfl

@[simp]
theorem hodgeLaplacian_smul (c : S) (u : CubicalCell X ι k → R) :
    hodgeLaplacian e k (c • u) = c • hodgeLaplacian e k u := by
  simp only [hodgeLaplacian, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
    extend_smul, totalCodiff_smul, totalCoboundary_smul, ← smul_add, restrict_smul]

/-- The cubical Hodge Laplacian as a scalar linear map. -/
def hodgeLaplacianₗ (S : Type*) [CommRing S] [Module S R] (e : ι → X) (k : ℕ) :
    (CubicalCell X ι k → R) →ₗ[S] CubicalCell X ι k → R where
  toFun := hodgeLaplacian e k
  map_add' := map_add (hodgeLaplacian e k)
  map_smul' := hodgeLaplacian_smul

@[simp]
theorem hodgeLaplacianₗ_apply (u : CubicalCell X ι k → R) :
    hodgeLaplacianₗ S e k u = hodgeLaplacian e k u := rfl

/-- The scalar linear Laplacian formula in degree zero. -/
theorem hodgeLaplacianₗ_zero :
    hodgeLaplacianₗ S (R := R) e 0 = codiffₗ S e 0 ∘ₗ coboundaryₗ S e 0 := by
  ext u c
  exact congrFun (DFunLike.congr_fun hodgeLaplacian_zero u) c

/-- The scalar linear Laplacian formula in positive degree. -/
theorem hodgeLaplacianₗ_succ :
    hodgeLaplacianₗ S (R := R) e (k + 1) =
      codiffₗ S e (k + 1) ∘ₗ coboundaryₗ S e (k + 1) +
      coboundaryₗ S e k ∘ₗ codiffₗ S e k := by
  ext u c
  exact congrFun (DFunLike.congr_fun hodgeLaplacian_succ u) c

end CubicalCochain
