/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ThickBlock
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEven

/-!
# The Grassmann subalgebra of the generators with labels in a set

For a set `A` of labels of the pairs of generators `ψ_q, ψ̄_q` (`κ ×ₗ Fin 2`), `supportSpan R A`
is the span of the generators with label in `A` and `supportAlg R A` the subalgebra they generate:
the algebra `𝒜(Q)` of the fermion fields localized in a region `Q`.

* `map_mem_supportAlg`, `mapSemilinear_mem_supportAlg`: a substitution carrying `supportSpan A`
  into `supportSpan B` carries `supportAlg A` into `supportAlg B`; `reverse_mem_supportAlg`:
  the reversal keeps `supportAlg A`;
* `map_eq_self_of_mem_supportAlg`: a substitution fixing `supportSpan A` fixes `supportAlg A`;
* the supports of the generators under relabelings (`relabel_mem_supportSpan`), substitutions by
  matrices local for the labels (`pairMap_mem_supportSpan`), the block embeddings
  (`blockEmb_mem_supportSpan`) and the block restrictions (`blockRestrict`,
  `blockRestrict_mem_supportSpan`, `blockEmb_blockRestrict`).
-/

@[expose] public section

open Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ κ' : Type*}

/-! ### The span of the generators with labels in a set -/

section Span

variable (R) in
/-- **The span of the generators `ψ_q, ψ̄_q` with label `q ∈ A`**: the vectors vanishing on the
other labels. -/
def supportSpan (A : Set κ) : Submodule R (κ ×ₗ Fin 2 → R) :=
  Submodule.pi {q | (ofLex q).1 ∉ A} fun _ ↦ ⊥

theorem mem_supportSpan {A : Set κ} {v : κ ×ₗ Fin 2 → R} :
    v ∈ supportSpan R A ↔ ∀ q, (ofLex q).1 ∉ A → v q = 0 := by
  simp [supportSpan, Submodule.mem_pi]

theorem supportSpan_mono {A B : Set κ} (h : A ⊆ B) : supportSpan R A ≤ supportSpan R B :=
  fun _ hv ↦ mem_supportSpan.2 fun q hq ↦ mem_supportSpan.1 hv q fun hA ↦ hq (h hA)

theorem single_mem_supportSpan [DecidableEq κ] {A : Set κ} {q : κ ×ₗ Fin 2} (hq : (ofLex q).1 ∈ A)
    (r : R) : Pi.single q r ∈ supportSpan R A :=
  mem_supportSpan.2 fun q' hq' ↦ by
    have h : q' ≠ q := by
      rintro rfl
      exact hq' hq
    simp [h]

theorem single_eq_smul_single [DecidableEq κ] (q : κ ×ₗ Fin 2) (r : R) :
    (Pi.single q r : κ ×ₗ Fin 2 → R) = r • Pi.single q 1 := by
  ext q'
  by_cases h : q' = q
  · subst h
    simp
  · simp [h]

/-- **A linear map carrying the generators of `A` into the span of `B` carries the span of `A`
into it.** -/
theorem apply_mem_supportSpan [Finite κ] [DecidableEq κ] {M : Type*} [AddCommGroup M]
    [Module R M] {A : Set κ} {p : Submodule R M} (f : (κ ×ₗ Fin 2 → R) →ₗ[R] M)
    (hf : ∀ q : κ ×ₗ Fin 2, (ofLex q).1 ∈ A → f (Pi.single q 1) ∈ p)
    {v : κ ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R A) : f v ∈ p := by
  have : Fintype κ := Fintype.ofFinite κ
  have : Fintype (κ ×ₗ Fin 2) := inferInstanceAs (Fintype (κ × Fin 2))
  rw [← Finset.univ_sum_single v, map_sum]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  by_cases hq : (ofLex q).1 ∈ A
  · rw [single_eq_smul_single, map_smul]
    exact Submodule.smul_mem _ _ (hf q hq)
  · rw [mem_supportSpan.1 hv q hq, Pi.single_zero, map_zero]
    exact zero_mem _

/-- **A linear map fixing the generators of `A` fixes their span.** -/
theorem apply_eq_self_of_mem_supportSpan [Finite κ] [DecidableEq κ] {A : Set κ}
    (f : (κ ×ₗ Fin 2 → R) →ₗ[R] (κ ×ₗ Fin 2 → R))
    (hf : ∀ q : κ ×ₗ Fin 2, (ofLex q).1 ∈ A → f (Pi.single q 1) = Pi.single q 1)
    {v : κ ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R A) : f v = v := by
  have : Fintype κ := Fintype.ofFinite κ
  have : Fintype (κ ×ₗ Fin 2) := inferInstanceAs (Fintype (κ × Fin 2))
  conv_lhs => rw [← Finset.univ_sum_single v]
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : (ofLex q).1 ∈ A
  · rw [single_eq_smul_single, map_smul, hf q hq]
  · rw [mem_supportSpan.1 hv q hq, Pi.single_zero, map_zero]

/-- **Relabeling carries the span of `A` into the span of `B`** if it carries the labels of `A`
into `B`. -/
theorem relabel_mem_supportSpan [Finite κ] [LinearOrder κ] [LinearOrder κ'] (e : κ ≃ κ')
    {A : Set κ} {B : Set κ'} (hAB : ∀ c ∈ A, e c ∈ B) {v : κ ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R A) : relabel e v ∈ supportSpan R B :=
  apply_mem_supportSpan (relabel e).toLinearMap (fun q hq ↦ by
    rw [LinearEquiv.coe_coe, relabel_single]
    exact single_mem_supportSpan (by simpa using hAB _ hq) 1) hv

theorem relabel_symm_apply (e : κ ≃ κ') (v : κ' ×ₗ Fin 2 → R) :
    (relabel e).symm v = relabel e.symm v := by
  rw [LinearEquiv.symm_apply_eq]
  ext q
  obtain ⟨⟨c, ε⟩, rfl⟩ := toLex.surjective q
  simp [relabel, LinearMap.funLeft_apply]

/-- **The inverse relabeling carries the span of `A` into the span of `B`** if `e⁻¹` carries the
labels of `A` into `B`. -/
theorem relabel_symm_mem_supportSpan [Finite κ'] [LinearOrder κ] [LinearOrder κ'] (e : κ ≃ κ')
    {A : Set κ'} {B : Set κ} (hAB : ∀ c ∈ A, e.symm c ∈ B) {v : κ' ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R A) : (relabel e).symm v ∈ supportSpan R B := by
  rw [relabel_symm_apply]
  exact relabel_mem_supportSpan e.symm hAB hv

/-- **A substitution by matrices local for the labels**: if `P k j ≠ 0` or `Q k j ≠ 0` with
`j ∈ A` forces `k ∈ B`, then `pairMap P Q` carries the span of `A` into the span of `B`. -/
theorem pairMap_mem_supportSpan [Fintype κ] [LinearOrder κ] [Finite κ'] [LinearOrder κ']
    (P Q : Matrix κ' κ R) {A : Set κ} {B : Set κ'}
    (hPQ : ∀ j ∈ A, ∀ k, (P k j ≠ 0 ∨ Q k j ≠ 0) → k ∈ B) {v : κ ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R A) : pairMap P Q v ∈ supportSpan R B := by
  have := Fintype.ofFinite κ'
  refine apply_mem_supportSpan (pairMap P Q) (fun q hq ↦ ?_) hv
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  rw [ofLex_toLex] at hq
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [pairMap_single_zero]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : P k j = 0
    · rw [hk, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (single_mem_supportSpan (hPQ j hq k (Or.inl hk)) 1)
  · rw [pairMap_single_one]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : Q k j = 0
    · rw [hk, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (single_mem_supportSpan (hPQ j hq k (Or.inr hk)) 1)

variable {N : ℕ}

/-- **The block embedding `j`** carries the span of `A` into the span of `B` if `(j, c) ∈ B` for
`c ∈ A`. -/
theorem blockEmb_mem_supportSpan [Finite κ] (j : Fin (N + 1)) {A : Set κ}
    {B : Set (Fin (N + 1) ×ₗ κ)} (hAB : ∀ c ∈ A, toLex (j, c) ∈ B) {v : κ ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R A) : blockEmb j v ∈ supportSpan R B := by
  classical
  exact apply_mem_supportSpan (blockEmb j) (fun q hq ↦ by
    rw [blockEmb_single]
    exact single_mem_supportSpan (by simpa using hAB _ hq) 1) hv

/-- **The restriction to the block `j`**: the coefficients of the generators `(j, a, ε)`. -/
def blockRestrict (j : Fin (N + 1)) :
    ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R) →ₗ[R] (κ ×ₗ Fin 2 → R) :=
  LinearMap.funLeft R R fun q ↦ toLex (toLex (j, (ofLex q).1), (ofLex q).2)

theorem blockRestrict_apply (j : Fin (N + 1)) (v : (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)
    (q : κ ×ₗ Fin 2) : blockRestrict j v q = v (toLex (toLex (j, (ofLex q).1), (ofLex q).2)) :=
  rfl

theorem blockRestrict_blockEmb (j : Fin (N + 1)) (v : κ ×ₗ Fin 2 → R) :
    blockRestrict j (blockEmb j v) = v := by
  ext q
  simp [blockRestrict_apply, blockEmb]

/-- A vector supported on the block `j` is the embedding of its restriction. -/
theorem blockEmb_blockRestrict {j : Fin (N + 1)} {v : (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R}
    (hv : v ∈ supportSpan R {c | (ofLex c).1 = j}) : blockEmb j (blockRestrict j v) = v := by
  ext p
  obtain ⟨⟨c, ε⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective c
  by_cases h : i = j
  · subst h
    simp [blockEmb, blockRestrict_apply]
  · rw [mem_supportSpan.1 hv _ (by simpa using h)]
    simp [blockEmb, h]

theorem blockRestrict_mem_supportSpan (j : Fin (N + 1)) {B : Set (Fin (N + 1) ×ₗ κ)}
    {v : (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R B) :
    blockRestrict j v ∈ supportSpan R {c | toLex (j, c) ∈ B} :=
  mem_supportSpan.2 fun q hq ↦ mem_supportSpan.1 hv _ (by simpa using hq)

/-- The conjugation `ψ ↔ ψ̄` keeps the span of `A`. -/
theorem pairConj_mem_supportSpan [StarRing R] {A : Set κ}
    {v : κ ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R A) : pairConj v ∈ supportSpan R A :=
  mem_supportSpan.2 fun q hq ↦ by
    change star (v (toLex ((ofLex q).1, Fin.rev (ofLex q).2))) = 0
    rw [mem_supportSpan.1 hv _ (by simpa using hq), star_zero]

end Span

/-! ### The subalgebra of the generators with labels in a set -/

section Alg

variable (R) in
/-- **The Grassmann subalgebra of the labels `A`** (`𝒜(Q)` for the fields of a region `Q`):
generated by the vectors supported on `A`. -/
def supportAlg (A : Set κ) : Subalgebra R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :=
  Algebra.adjoin R (ι R '' (supportSpan R A : Set (κ ×ₗ Fin 2 → R)))

theorem ι_mem_supportAlg {A : Set κ} {v : κ ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R A) :
    ι R v ∈ supportAlg R A :=
  Algebra.subset_adjoin ⟨v, hv, rfl⟩

theorem supportAlg_mono {A B : Set κ} (h : A ⊆ B) : supportAlg R A ≤ supportAlg R B :=
  Algebra.adjoin_mono (Set.image_mono (supportSpan_mono h))

/-- **A substitution carrying the span of `A` into the span of `B` carries the subalgebra of `A`
into the subalgebra of `B`.** -/
theorem map_mem_supportAlg {A : Set κ} {B : Set κ'}
    (f : (κ ×ₗ Fin 2 → R) →ₗ[R] (κ' ×ₗ Fin 2 → R))
    (hf : ∀ v ∈ supportSpan R A, f v ∈ supportSpan R B) {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ supportAlg R A) : map f x ∈ supportAlg R B := by
  have h : (supportAlg R A).map (map f) ≤ supportAlg R B := by
    rw [supportAlg, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [map_apply_ι]
    exact ι_mem_supportAlg (hf v hv)
  exact h (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)

/-- **A semilinear substitution carrying the span of `A` into the span of `B` carries the
subalgebra of `A` into the subalgebra of `B`.** -/
theorem mapSemilinear_mem_supportAlg {σ : R →+* R} {A : Set κ} {B : Set κ'}
    (f : (κ ×ₗ Fin 2 → R) →ₛₗ[σ] (κ' ×ₗ Fin 2 → R))
    (hf : ∀ v ∈ supportSpan R A, f v ∈ supportSpan R B) {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ supportAlg R A) : mapSemilinear f x ∈ supportAlg R B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [mapSemilinear_ι]
    exact ι_mem_supportAlg (hf v hv)
  | algebraMap r =>
    rw [mapSemilinear_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- **The reversal keeps the subalgebra of `A`.** -/
theorem reverse_mem_supportAlg {A : Set κ} {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ supportAlg R A) : CliffordAlgebra.reverse x ∈ supportAlg R A := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [CliffordAlgebra.reverse_ι]
    exact ι_mem_supportAlg hv
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [CliffordAlgebra.reverse.map_mul]
    exact mul_mem hy hx

/-- **A substitution fixing the span of `A` fixes the subalgebra of `A`.** -/
theorem map_eq_self_of_mem_supportAlg {A : Set κ} (f : (κ ×ₗ Fin 2 → R) →ₗ[R] (κ ×ₗ Fin 2 → R))
    (hf : ∀ v ∈ supportSpan R A, f v = v) {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ supportAlg R A) : map f x = x :=
  AlgHom.adjoin_le_equalizer (map f) (AlgHom.id R _) (by
    rintro _ ⟨v, hv, rfl⟩
    change map f (ι R v) = ι R v
    rw [map_apply_ι, hf v hv]) hx

/-- **The reflection of a thick block** carries the subalgebra of `A` into that of `B` if the
reversal of the blocks carries `A` into `B`. -/
theorem thickReflect_mem_supportAlg [StarRing R] [Finite κ]
    [LinearOrder κ] {H : ℕ} {A B : Set (Fin (H + 1) ×ₗ κ)} (hAB : ∀ c ∈ A, blockRev κ H c ∈ B)
    {x : ExteriorAlgebra R ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → R)} (hx : x ∈ supportAlg R A) :
    thickReflect x ∈ supportAlg R B := by
  have : Finite (Fin (H + 1) ×ₗ κ) := inferInstanceAs (Finite (Fin (H + 1) × κ))
  exact map_mem_supportAlg _ (fun v hv ↦ relabel_mem_supportSpan _ hAB hv)
    (reverse_mem_supportAlg (mapSemilinear_mem_supportAlg pairConj
      (fun v hv ↦ pairConj_mem_supportSpan hv) hx))

end Alg

/-! ### Products of even elements -/

section Even

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A product of even elements in the commutative ring of even elements lies in a subalgebra
containing its factors. -/
theorem coe_prod_mem {ι : Type*} {A : Subalgebra R (ExteriorAlgebra R M)} (t : Finset ι)
    (G : ι → CliffordAlgebra.even (0 : QuadraticForm R M))
    (hG : ∀ i ∈ t, (G i : ExteriorAlgebra R M) ∈ A) :
    ((∏ i ∈ t, G i : CliffordAlgebra.even (0 : QuadraticForm R M)) : ExteriorAlgebra R M) ∈ A := by
  classical
  induction t using Finset.induction_on with
  | empty => exact A.one_mem
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact A.mul_mem (hG a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))

/-- **A product of even elements is the ordered product of the factors** in the exterior
algebra. -/
theorem coe_prod_univ_eq_prod_ofFn :
    ∀ {q : ℕ} (G : Fin q → CliffordAlgebra.even (0 : QuadraticForm R M)),
      ((∏ i, G i : CliffordAlgebra.even (0 : QuadraticForm R M)) : ExteriorAlgebra R M) =
        (List.ofFn fun i ↦ (G i : ExteriorAlgebra R M)).prod
  | 0, G => by simp
  | q + 1, G => by
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, ← coe_prod_univ_eq_prod_ofFn]
    rfl

end Even

end ExteriorAlgebra
