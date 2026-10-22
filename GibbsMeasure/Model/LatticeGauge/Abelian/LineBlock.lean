/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau

/-!
# One block step of the straight-line Landau minimiser

The torus `(ℤ/L^k (L N))^ι` is blocked `k` times down to the unit torus `(ℤ/L N)^ι` and once more
to `(ℤ/N)^ι`. With the Landau minimisers `H_k` (from the unit torus) and `H_{k+1}` (from
`(ℤ/N)^ι`) of `LatticeGauge.Abelian.LineLandau`, a unit field `A` with one-step average `A'` is
minimised in the averaged axial gauge, and the background `H_k A^min` is `H_{k+1} A'` up to a
gradient.

* Relabelling: `L^{k+1} N = L^k (L N)` (`torusSize_succ`), `linkTransport`, and
  `Q_{k+1} = Q Q_k` (`iterLineAverage_succ_eq`).
* The one-step straight-line average is an averaged complex
  (`isAveragedComplex_torusLineAverage`).
* The averaged axial gauge `τ` (`torusAxialAverage`): the mean over the orderings of the directions
  of the sums along the axial paths from the block centre; the gauge potential
  `axialGaugePotential` with `Q μ = 0` and `τ (A - ∇ μ) = 0`, and `τ (∇ χ) = 0`, `Q χ = 0` force
  `χ = 0` (`eq_zero_of_torusAxialAverage_gradient_eq_zero`).
* The block minimiser `blockMinimizer`: it lies on the slice `{Q A = A', τ A = 0}`
  (`torusLineAverage_blockMinimizer`), its value is `‖curl H_k A^min‖² = ‖curl H_{k+1} A'‖²`
  (`sum_sq_curl_lineLandauMinimizer_blockMinimizer`), it minimises
  (`isLeast_blockMinimizer`) and is the unique minimiser (`eq_blockMinimizer_of_isMin`).
* The split identity `H_k A^min = H_{k+1} A' + ∇ ω` (relabelled), `Q Q_k ω = 0`, with `ω`
  unique (`exists_lineLandauMinimizer_blockMinimizer_eq_add`,
  `eq_of_gradient_eq_of_iterSiteAverage_eq_zero`).

All fields are in lattice units; the rescaling `A'_L(b) = L^{-1/2} A'(b / L)` of continuum
variables does not enter.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Relabelling the torus side -/

section Transport

/-- **Relabelling the side of the torus**: a field on `(ℤ/M)^ι` as a field on `(ℤ/M')^ι`, for
`M = M'`. -/
def linkTransport {M M' : ℕ} (h : M = M') :
    (LatticeLink (ι → ZMod M) ι → ℝ) ≃ₗ[ℝ] (LatticeLink (ι → ZMod M') ι → ℝ) := by
  subst h
  exact LinearEquiv.refl ℝ _

omit [Fintype ι] [LinearOrder ι] in
theorem linkTransport_symm {M M' : ℕ} (h : M = M') :
    (linkTransport (ι := ι) h).symm = linkTransport h.symm := by
  subst h
  rfl

omit [LinearOrder ι] in
/-- Relabelling does not change the curvature energy. -/
theorem sum_sq_curl_linkTransport [LinearOrder ι] {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    ∑ p, curl (Pi.single · 1) (linkTransport h A) p ^ 2 = ∑ p, curl (Pi.single · 1) A p ^ 2 := by
  subst h
  rfl

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem torusLineAverage_linkTransport {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (A : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    torusLineAverage L M' (linkTransport (congrArg (L * ·) h) A) =
      linkTransport h (torusLineAverage L M A) := by
  subst h
  rfl

variable {N : ℕ} [NeZero N]

omit [NeZero L] [NeZero N] in
/-- `L^{k+1} N = L^k (L N)`, as `torusSize`. -/
theorem torusSize_succ (k : ℕ) : torusSize L N (k + 1) = torusSize L (L * N) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (L * ·) ih

/-- **`Q_{k+1} = Q Q_k`**: the `k + 1`-step straight-line average is the one-step average of the
`k`-step average from the torus of side `L N`. -/
theorem iterLineAverage_succ_eq (k : ℕ)
    (A : LatticeLink (ι → ZMod (torusSize L N (k + 1))) ι → ℝ) :
    iterLineAverage L N (k + 1) A =
      torusLineAverage L N (iterLineAverage L (L * N) k (linkTransport (torusSize_succ k) A)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := torusLineAverage_linkTransport (L := L) (torusSize_succ (L := L) (N := N) k)
      (A : LatticeLink (ι → ZMod (L * torusSize L N (k + 1))) ι → ℝ)
    change iterLineAverage L N (k + 1) (torusLineAverage L (torusSize L N (k + 1)) A) = _
    rw [ih, ← e]
    rfl

end Transport

/-! ### The one-step complex -/

section OneStepComplex

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem curlMatrix_mul_toMatrix'_gradient {M : ℕ} [NeZero M] :
    curlMatrix ι M * LinearMap.toMatrix' (gradient (X := ι → ZMod M) (Pi.single · 1)) = 0 := by
  rw [curlMatrix, ← LinearMap.toMatrix'_comp]
  exact (congrArg LinearMap.toMatrix' (LinearMap.ext fun χ ↦ curl_gradient χ)).trans (map_zero _)

/-- The scalar block average is onto: `χ ↦ χ ∘ ⌊· / L⌋` is a right inverse. -/
theorem torusSiteAverage_surjective : Surjective (torusSiteAverage (ι := ι) L N) :=
  fun χ ↦ ⟨χ ∘ torusBlockIndex L N, torusSiteAverage_comp_torusBlockIndex χ⟩

/-- **One straight-line average step is an averaged complex.** -/
theorem isAveragedComplex_torusLineAverage :
    IsAveragedComplex (curlMatrix ι (L * N))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (L * N)) (Pi.single · 1)))
      (LinearMap.toMatrix' (torusLineAverage L N)) (LinearMap.toMatrix' (torusSiteAverage L N))
    where
  mul_eq_zero := curlMatrix_mul_toMatrix'_gradient
  mulVec_mulVec_eq_zero χ hχ := by
    rw [LinearMap.toMatrix'_mulVec] at hχ
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, torusLineAverage_gradient, hχ,
      map_zero]
  exists_eq A hA hQ := by
    rw [curlMatrix_mulVec] at hA
    rw [LinearMap.toMatrix'_mulVec] at hQ
    obtain ⟨φ, hφ, rfl⟩ := exists_eq_gradient_of_curl_eq_zero_of_torusLineAverage_eq_zero hA hQ
    exact ⟨φ, by rw [LinearMap.toMatrix'_mulVec, hφ], LinearMap.toMatrix'_mulVec _ _⟩
  eq_zero χ hG hQ := by
    rw [LinearMap.toMatrix'_mulVec] at hG hQ
    have hc : χ = fun _ ↦ χ 0 := funext (eq_of_gradient_eq_zero hG)
    rw [hc, torusSiteAverage_const] at hQ
    rw [hc, congrFun hQ 0]
    rfl
  injective_vecMul :=
    injective_vecMul_toMatrix' fun B ↦ ⟨faceField L N B, torusLineAverage_faceField B⟩

end OneStepComplex

/-! ### The averaged axial gauge -/

section AxialAverage

variable {L N : ℕ}

omit [Fintype ι] [LinearOrder ι] in
theorem nodup_map_toList [Fintype ι] (π : Equiv.Perm ι) :
    ((univ : Finset ι).toList.map π).Nodup :=
  (nodup_toList _).map π.injective

omit [Fintype ι] [LinearOrder ι] in
theorem mem_map_toList [Fintype ι] (π : Equiv.Perm ι) (μ : ι) :
    μ ∈ (univ : Finset ι).toList.map π :=
  List.mem_map.2 ⟨π.symm μ, mem_toList.2 (mem_univ _), π.apply_symm_apply μ⟩

variable (L N) in
/-- **The averaged axial gauge functional** `τ`: at the block `z` and the offset
`n ∈ blockOffsets L`, the mean over the orderings `π` of the directions of the sums of `A` along
the axial paths `Γ^π` from the centre of `z` to its site `z + n`. -/
noncomputable def torusAxialAverage :
    (LatticeLink (ι → ZMod (L * N)) ι → ℝ) →ₗ[ℝ]
      (ι → ZMod N) × (blockOffsets L : Finset (ι → ℤ)) → ℝ where
  toFun A p := ∑ π : Equiv.Perm ι, ((Fintype.card (Equiv.Perm ι) : ℝ))⁻¹ *
    pathSum (Pi.single · 1) A (torusBlockCenter L N p.1)
      (axialWord ((univ : Finset ι).toList.map π) p.2)
  map_add' A B := by
    ext p
    simp only [pathSum_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c A := by
    ext p
    simp only [pathSum_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun π _ ↦ by ring

theorem sum_inv_card_perm_mul (c : ℝ) :
    ∑ _π : Equiv.Perm ι, ((Fintype.card (Equiv.Perm ι) : ℝ))⁻¹ * c = c := by
  have h : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- `τ (∇ χ) (z, n) = χ (z + n) - χ (z)`. -/
theorem torusAxialAverage_gradient (χ : (ι → ZMod (L * N)) → ℝ)
    (p : (ι → ZMod N) × (blockOffsets L : Finset (ι → ℤ))) :
    torusAxialAverage L N (gradient (Pi.single · 1) χ) p =
      χ (torusBlockCenter L N p.1 + fun ν ↦ ((p.2 : ι → ℤ) ν : ZMod (L * N))) -
        χ (torusBlockCenter L N p.1) := by
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk, pathSum_gradient,
    pathEnd_axialWord_of_nodup (nodup_map_toList _) (mem_map_toList _), sum_zsmul_single_one]
  exact sum_inv_card_perm_mul _

/-- `τ` vanishes at the centre offset. -/
theorem torusAxialAverage_zero_offset (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (z : ι → ZMod N) (h0 : (0 : ι → ℤ) ∈ blockOffsets L) :
    torusAxialAverage L N A (z, ⟨0, h0⟩) = 0 := by
  simp [torusAxialAverage]

variable [NeZero L] [NeZero N]

omit [NeZero N] in
theorem zero_mem_blockOffsets : (0 : ι → ℤ) ∈ blockOffsets L :=
  mem_blockOffsets.2 fun _ ↦ by
    have := NeZero.pos L
    simp only [Pi.zero_apply]
    omega

variable (L N) in
/-- **The gauge into the averaged axial gauge**: on the block `z`, `μ (z + n) = τ A (z, n)` minus
its block mean; `Q μ = 0` (`torusSiteAverage_axialGaugePotential`) and `τ (A - ∇ μ) = 0`
(`torusAxialAverage_sub_gradient_axialGaugePotential`). -/
noncomputable def axialGaugePotential :
    (LatticeLink (ι → ZMod (L * N)) ι → ℝ) →ₗ[ℝ] (ι → ZMod (L * N)) → ℝ where
  toFun A x := torusAxialAverage L N A (torusBlockIndex L N x,
      ⟨torusBlockOffset L N x, mem_blockOffsets.2 (torusBlockOffset_mem_box x)⟩) -
    ∑ n : (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      torusAxialAverage L N A (torusBlockIndex L N x, n)
  map_add' A B := by
    ext x
    simp only [map_add, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c A := by
    ext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun n _ ↦ by ring

theorem axialGaugePotential_apply_center_add (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (z : ι → ZMod N) (n : (blockOffsets L : Finset (ι → ℤ))) :
    axialGaugePotential L N A
        (torusBlockCenter L N z + fun ν ↦ ((n : ι → ℤ) ν : ZMod (L * N))) =
      torusAxialAverage L N A (z, n) -
        ∑ n' : (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          torusAxialAverage L N A (z, n') := by
  set x := torusBlockCenter L N z + fun ν ↦ ((n : ι → ℤ) ν : ZMod (L * N))
  obtain ⟨h1, h2⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add z
    (mem_blockOffsets.1 n.2)
  have hn : (⟨torusBlockOffset L N x, mem_blockOffsets.2 (torusBlockOffset_mem_box x)⟩ :
      (blockOffsets L : Finset (ι → ℤ))) = n := Subtype.ext h2
  change torusAxialAverage L N A (torusBlockIndex L N x, _) - _ = _
  rw [hn, h1]

omit [NeZero N] in
theorem sum_blockOffsets_coe_inv_pow (c : ℝ) :
    ∑ _n : (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ * c = c := by
  rw [Finset.sum_coe_sort (blockOffsets L) fun _ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * c]
  exact sum_blockOffsets_inv_pow c

/-- `Q μ = 0` for the gauge potential. -/
theorem torusSiteAverage_axialGaugePotential (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusSiteAverage L N (axialGaugePotential L N A) = 0 := by
  funext z
  rw [torusSiteAverage_apply, ← Finset.sum_coe_sort (blockOffsets L)]
  simp only [sum_zsmul_single_one, axialGaugePotential_apply_center_add, mul_sub,
    sum_sub_distrib, Pi.zero_apply]
  rw [sum_blockOffsets_coe_inv_pow, sub_self]

/-- **The gauge fixes `τ`**: `τ (A - ∇ μ) = 0` for the gauge potential `μ`. -/
theorem torusAxialAverage_sub_gradient_axialGaugePotential
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusAxialAverage L N (A - gradient (Pi.single · 1) (axialGaugePotential L N A)) = 0 := by
  ext ⟨z, n⟩
  have h0 := axialGaugePotential_apply_center_add A z ⟨0, zero_mem_blockOffsets⟩
  have hc : (torusBlockCenter L N z + fun ν ↦
      (((⟨0, zero_mem_blockOffsets⟩ : (blockOffsets L : Finset (ι → ℤ))) : ι → ℤ) ν :
        ZMod (L * N))) = torusBlockCenter L N z := by
    ext ν
    simp
  rw [hc, torusAxialAverage_zero_offset] at h0
  rw [map_sub, Pi.sub_apply, torusAxialAverage_gradient, axialGaugePotential_apply_center_add, h0,
    Pi.zero_apply]
  ring

/-- **`τ` sees every nonzero potential of `ker Q`**: `τ (∇ χ) = 0` and `Q χ = 0` give `χ = 0`. -/
theorem eq_zero_of_torusAxialAverage_gradient_eq_zero {χ : (ι → ZMod (L * N)) → ℝ}
    (hτ : torusAxialAverage L N (gradient (Pi.single · 1) χ) = 0)
    (hQ : torusSiteAverage L N χ = 0) : χ = 0 := by
  have hconst (z : ι → ZMod N) (n : (blockOffsets L : Finset (ι → ℤ))) :
      χ (torusBlockCenter L N z + fun ν ↦ ((n : ι → ℤ) ν : ZMod (L * N))) =
        χ (torusBlockCenter L N z) := by
    have := congrFun hτ (z, n)
    rw [torusAxialAverage_gradient, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hcen (z : ι → ZMod N) : χ (torusBlockCenter L N z) = 0 := by
    have := congrFun hQ z
    rw [torusSiteAverage_apply, ← Finset.sum_coe_sort (blockOffsets L)] at this
    simp only [sum_zsmul_single_one, hconst, Pi.zero_apply] at this
    rwa [sum_blockOffsets_coe_inv_pow] at this
  funext x
  rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset x]
  exact (hconst _ ⟨_, mem_blockOffsets.2 (torusBlockOffset_mem_box x)⟩).trans (hcen _)

end AxialAverage

/-! ### The block step -/

section BlockStep

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem toMatrix'_iterLineAverage_mul_toMatrix'_gradient {M : ℕ} [NeZero M] (k : ℕ) :
    LinearMap.toMatrix' (iterLineAverage L M k) *
        LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L M k)) (Pi.single · 1)) =
      LinearMap.toMatrix' (gradient (X := ι → ZMod M) (Pi.single · 1)) *
        LinearMap.toMatrix' (iterSiteAverage L M k) := by
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
  exact congrArg _ (LinearMap.ext (iterLineAverage_gradient k))

variable (L N) in
/-- **The block minimiser** `A^min (A')`: the `k`-step straight-line average of the relabelled
`H_{k+1} A'`, gauge-fixed to `τ = 0` by `axialGaugePotential`. It is the unique minimiser of
`‖curl H_k A‖²` on `{Q A = A', τ A = 0}` (`isLeast_blockMinimizer`,
`eq_blockMinimizer_of_isMin`). -/
noncomputable def blockMinimizer (k : ℕ) :
    (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (L * N)) ι → ℝ :=
  (LinearMap.id - gradient (Pi.single · 1) ∘ₗ axialGaugePotential L N) ∘ₗ
    iterLineAverage L (L * N) k ∘ₗ (linkTransport (torusSize_succ k)).toLinearMap ∘ₗ
      lineLandauMinimizer L N (k + 1)

/-- The relabelled `H_{k+1} A'` has `Q Q_k`-average `A'`. -/
theorem torusLineAverage_iterLineAverage_linkTransport (k : ℕ)
    (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    torusLineAverage L N (iterLineAverage L (L * N) k
      (linkTransport (torusSize_succ k) (lineLandauMinimizer L N (k + 1) A'))) = A' := by
  rw [← iterLineAverage_succ_eq, iterLineAverage_lineLandauMinimizer]

/-- The relabelled `H_{k+1} A'` minimises `‖curl x‖²` on `{Q Q_k x = A'}`. -/
theorem sum_sq_curl_linkTransport_le (k : ℕ) (A' : LatticeLink (ι → ZMod N) ι → ℝ)
    {x : LatticeLink (ι → ZMod (torusSize L (L * N) k)) ι → ℝ}
    (hx : torusLineAverage L N (iterLineAverage L (L * N) k x) = A') :
    ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2 ≤
      ∑ p, curl (Pi.single · 1) x p ^ 2 := by
  have hx' : iterLineAverage L N (k + 1) ((linkTransport (torusSize_succ k)).symm x) = A' := by
    rw [iterLineAverage_succ_eq, LinearEquiv.apply_symm_apply, hx]
  have := (isLeast_lineLandauMinimizer (k + 1) A').2 ⟨_, hx', rfl⟩
  dsimp only at this
  rwa [linkTransport_symm, sum_sq_curl_linkTransport] at this

/-- **`A^min (A')` lies on the gauge slice**: `Q A^min = A'` and `τ A^min = 0`. -/
theorem torusLineAverage_blockMinimizer (k : ℕ) (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    torusLineAverage L N (blockMinimizer L N k A') = A' ∧
      torusAxialAverage L N (blockMinimizer L N k A') = 0 := by
  simp only [blockMinimizer, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  refine ⟨?_, torusAxialAverage_sub_gradient_axialGaugePotential _⟩
  rw [map_sub, torusLineAverage_gradient, torusSiteAverage_axialGaugePotential, map_zero,
    sub_zero, torusLineAverage_iterLineAverage_linkTransport]

/-- **The block minimum**: `‖curl H_k A^min‖² = ‖curl H_{k+1} A'‖²`. -/
theorem sum_sq_curl_lineLandauMinimizer_blockMinimizer (k : ℕ)
    (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k (blockMinimizer L N k A')) p ^ 2 =
      ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2 := by
  refine le_antisymm ?_ (sum_sq_curl_linkTransport_le k A' ?_)
  · have hgrad := curl_lineLandauMinimizer_eq_zero (L := L) (N := L * N) k
      (curl_gradient (axialGaugePotential L N (iterLineAverage L (L * N) k
        (linkTransport (torusSize_succ k) (lineLandauMinimizer L N (k + 1) A')))))
    have hle := (isLeast_lineLandauMinimizer (L := L) (N := L * N) k
      (iterLineAverage L (L * N) k
        (linkTransport (torusSize_succ k) (lineLandauMinimizer L N (k + 1) A')))).2
      ⟨_, rfl, rfl⟩
    dsimp only at hle
    rw [← sum_sq_curl_linkTransport (torusSize_succ k)]
    simp only [blockMinimizer, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_sub, hgrad, sub_zero]
    exact hle
  · rw [iterLineAverage_lineLandauMinimizer]
    exact (torusLineAverage_blockMinimizer k A').1

/-- **`A^min` minimises on the gauge slice**: the least value of `‖curl H_k A‖²` on
`{Q A = A', τ A = 0}` is `‖curl H_{k+1} A'‖²`, attained at `A^min (A')`. -/
theorem isLeast_blockMinimizer (k : ℕ) (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun A ↦ ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k A) p ^ 2) ''
        {A | torusLineAverage L N A = A' ∧ torusAxialAverage L N A = 0})
      (∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2) := by
  refine ⟨⟨_, torusLineAverage_blockMinimizer k A',
    sum_sq_curl_lineLandauMinimizer_blockMinimizer k A'⟩, ?_⟩
  rintro _ ⟨A, ⟨hA, -⟩, rfl⟩
  refine sum_sq_curl_linkTransport_le k A' ?_
  rw [iterLineAverage_lineLandauMinimizer, hA]

/-- **The block split**: a minimiser `A` of `‖curl H_k A‖²` on `{Q A = A'}` with value
`‖curl H_{k+1} A'‖²` has `H_k A = H_{k+1} A' + ∇ ω` (relabelled), with `Q Q_k ω = 0`. -/
theorem exists_lineLandauMinimizer_eq_add (k : ℕ) (A' : LatticeLink (ι → ZMod N) ι → ℝ)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hA : torusLineAverage L N A = A')
    (hmin : ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k A) p ^ 2 ≤
      ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2) :
    ∃ ω, torusSiteAverage L N (iterSiteAverage L (L * N) k ω) = 0 ∧
      lineLandauMinimizer L (L * N) k A =
        linkTransport (torusSize_succ k) (lineLandauMinimizer L N (k + 1) A') +
          gradient (Pi.single · 1) ω := by
  have h := isAveragedComplex_iterLineAverage (L := L) (N := L * N) (ι := ι) k
  have hu := isAveragedComplex_torusLineAverage (ι := ι) (L := L) (N := N)
  set y := linkTransport (torusSize_succ k) (lineLandauMinimizer L N (k + 1) A')
  have key := h.exists_landauMinimizer_eq_add hu
    (toMatrix'_iterLineAverage_mul_toMatrix'_gradient k)
    (fun x hx ↦ by
      rw [curlMatrix_mulVec] at hx
      rw [LinearMap.toMatrix'_mulVec, curlMatrix_mulVec, curl_iterLineAverage, hx, map_zero])
    (fun b ↦ (iterSiteAverage_surjective k b).imp fun x hx ↦ by
      rw [LinearMap.toMatrix'_mulVec, hx])
    (b := A') (y := y) (A := A) ?_ ?_ ?_ ?_
  · simpa only [LinearMap.toMatrix'_mulVec, ← lineLandauMinimizer_apply] using key
  · simp only [LinearMap.toMatrix'_mulVec]
    exact torusLineAverage_iterLineAverage_linkTransport k A'
  · intro x hx
    simp only [LinearMap.toMatrix'_mulVec] at hx
    simp only [dotProduct_curlMatrix_mulVec, ← sq, y, sum_sq_curl_linkTransport]
    exact sum_sq_curl_linkTransport_le k A' hx
  · simpa only [LinearMap.toMatrix'_mulVec] using hA
  · simp only [dotProduct_curlMatrix_mulVec, ← sq, ← lineLandauMinimizer_apply, y,
      sum_sq_curl_linkTransport]
    exact hmin

/-- **The block minimiser is unique**: a minimiser of `‖curl H_k A‖²` on `{Q A = A', τ A = 0}` is
`A^min (A')`. -/
theorem eq_blockMinimizer_of_isMin (k : ℕ) (A' : LatticeLink (ι → ZMod N) ι → ℝ)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hA : torusLineAverage L N A = A')
    (hτ : torusAxialAverage L N A = 0)
    (hmin : ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k A) p ^ 2 ≤
      ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2) :
    A = blockMinimizer L N k A' := by
  set B := blockMinimizer L N k A'
  obtain ⟨hB, hτB⟩ := torusLineAverage_blockMinimizer (L := L) k A'
  obtain ⟨ω, hω, e⟩ := exists_lineLandauMinimizer_eq_add k A' hA hmin
  obtain ⟨ω', hω', e'⟩ := exists_lineLandauMinimizer_eq_add k A' hB
    (sum_sq_curl_lineLandauMinimizer_blockMinimizer k A').le
  have hAB : A - B = gradient (Pi.single · 1) (iterSiteAverage L (L * N) k (ω - ω')) := by
    rw [← iterLineAverage_lineLandauMinimizer (L := L) (N := L * N) k A,
      ← iterLineAverage_lineLandauMinimizer (L := L) (N := L * N) k B, ← map_sub, e, e',
      add_sub_add_left_eq_sub, ← map_sub, iterLineAverage_gradient]
  have hl := eq_zero_of_torusAxialAverage_gradient_eq_zero (L := L) (N := N)
    (by rw [← hAB, map_sub, hτ, hτB, sub_zero])
    (by rw [map_sub, map_sub, hω, hω', sub_zero])
  rw [hl, map_zero] at hAB
  exact sub_eq_zero.1 hAB

/-- **The split identity** `H_k A^min (A') = H_{k+1} A' + ∇ ω` (relabelled), `Q Q_k ω = 0`. -/
theorem exists_lineLandauMinimizer_blockMinimizer_eq_add (k : ℕ)
    (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∃ ω, torusSiteAverage L N (iterSiteAverage L (L * N) k ω) = 0 ∧
      lineLandauMinimizer L (L * N) k (blockMinimizer L N k A') =
        linkTransport (torusSize_succ k) (lineLandauMinimizer L N (k + 1) A') +
          gradient (Pi.single · 1) ω :=
  exists_lineLandauMinimizer_eq_add k A' (torusLineAverage_blockMinimizer k A').1
    (sum_sq_curl_lineLandauMinimizer_blockMinimizer k A').le

/-- The potential `ω` of the split is unique. -/
theorem eq_of_gradient_eq_of_iterSiteAverage_eq_zero (k : ℕ)
    {ω ω' : (ι → ZMod (torusSize L (L * N) k)) → ℝ}
    (hω : torusSiteAverage L N (iterSiteAverage L (L * N) k ω) = 0)
    (hω' : torusSiteAverage L N (iterSiteAverage L (L * N) k ω') = 0)
    (h : gradient (Pi.single · 1) ω = gradient (Pi.single · 1) ω') : ω = ω' := by
  have hg : gradient (Pi.single · 1) (ω - ω') = 0 := by rw [map_sub, h, sub_self]
  have hc : ω - ω' = fun _ ↦ (ω - ω') 0 := funext (eq_of_gradient_eq_zero hg)
  have h0 : torusSiteAverage L N (iterSiteAverage L (L * N) k (ω - ω')) = 0 := by
    rw [map_sub, map_sub, hω, hω', sub_zero]
  rw [hc, iterSiteAverage_const, torusSiteAverage_const] at h0
  have h00 := congrFun h0 0
  simp only [Pi.zero_apply] at h00
  rw [h00] at hc
  exact sub_eq_zero.1 hc

end BlockStep

end LatticeGauge.Abelian
