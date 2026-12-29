/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberCubic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GeneratorSupport
public import GibbsMeasure.Specification.ReflectionPositivity.SlabTransfer

/-!
# The chessboard estimate of the chamber functional on a rectangular torus

On the rectangular torus `∏ᵢ ℤ/mᵢ` with the antiperiodic background, cut every coordinate
direction `μ` into `2N_μ + 2` thick slabs of `L_μ + 1` steps. The **open cell** `κ` is the set of
sites strictly inside the thick slab `κ μ` in every direction (`thickCell`, [LP] `eq:slab-cells`;
`thickInterior`), and its **fermion fields** are the Grassmann subalgebra of the chamber generators
at its sites (`cellAlg`, [LP] `𝒜(Q_κ)`).

In the direction `μ`, a chamber generator at a site interior to the thick slab `J` is the image
of a generator of an inner half-slab of `J` under the thick slab embedding of the time-slice torus
carried to `∏ᵢ ℤ/mᵢ` (`thickCubicEmb`, with the coordinates `thickCubicProj`;
`thickCubicEmb_thickCubicProj`, `thickHalfTime_mem_thickInterior_iff`). The **move** of the thick
slab `i` to the thick slab `J` (`thickMove`) takes these coordinates in `i`, reflects them for even
`J` (`ExteriorAlgebra.thickReflect`) and embeds them in `J`; it carries the fields of a cell to
those of the moved cell (`thickMove_mem_cellAlg`) and is multiplicative on even elements
(`thickEvenMove`).

The fold inequality in each direction (`norm_chamberFunctional_cubic_thick_pow_le_prod_fold`)
compares the product of the cell fields with the arrays retaining one layer of cells, moved to all
layers (`norm_chamberFunctional_pow_le_prod_layerMove`): the layer products are regrouped in the
commutative ring of even elements, and the layer contents are carried to the thick slab
coordinates of the direction. Iterated through the directions
(`GibbsMeasure.norm_pow_prod_le_prod_cellMove`) it is the **chessboard estimate** on the
rectangular torus ([LP] `eq:slab-chessboard-rectangular`, power form,
`norm_cellArrayFunctional_pow_le_prod_cellMove`, for the functional `cellArrayFunctional` of a
cell array):

`|Z_𝕋[∏_κ G_κ]|^{N} ≤ ∏_κ |Z_𝕋[Fold G_κ]|`, `N = ∏_μ (2N_μ + 2)`,

for even `G_κ ∈ 𝒜(Q_κ)`, where `Fold G_κ` is the array of the moves of the content of the cell `κ`
to all cells through the directions (`GibbsMeasure.cellMove`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-cells`, `eq:slab-chessboard-norm`, Proposition `thm:slab-chessboard`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped Kronecker

namespace AbelianGauge

/-! ### The interior of a thick slab -/

section Interior

variable {T : Type*} {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)

theorem thickSlab_inj {J J' : Fin (K + 2)} {p p' : Fin (L + 1)} :
    thickSlab hk J p = thickSlab hk J' p' ↔ J = J' ∧ p = p' := by
  constructor
  · intro h
    have := finProdFinEquiv.injective (Fin.cast_injective hk.symm h)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The interior times of the thick slab `J`**: the sites strictly between its two bounding
site planes, the bottoms `e i` of its steps other than the lowest one. -/
def thickInterior (J : Fin (K + 2)) : Set T :=
  {t | ∃ p : Fin (L + 1), p ≠ Fin.last L ∧ e (thickSlab hk J p) = t}

variable [AddCommGroup T] (τ : T)

/-- **The time of the half-slab `b` of the thick slab `J`**: the site of its chambers, the top
`e i + τ` of its step for an upper half-slab and the bottom `e i` for a lower one. -/
def thickHalfTime (J : Fin (K + 2)) (b : Fin (2 * L + 1 + 1)) : T :=
  e (thickSlab hk J ((thickHalf L).symm b).1) + if ((thickHalf L).symm b).2 = 0 then τ else 0

theorem thickHalfTime_thickHalf (J : Fin (K + 2)) (p : Fin (L + 1)) (h : Fin 2) :
    thickHalfTime hk e τ J (thickHalf L (p, h)) = e (thickSlab hk J p) + if h = 0 then τ else 0 :=
  by simp [thickHalfTime]

theorem thickHalf_eq_zero_iff (p : Fin (L + 1)) (h : Fin 2) :
    thickHalf L (p, h) = 0 ↔ p = 0 ∧ h = 0 := by
  rw [Fin.ext_iff, val_thickHalf, Fin.val_zero, Fin.ext_iff, Fin.ext_iff, Fin.val_zero,
    Fin.val_zero]
  omega

/-- **A half-slab time is interior to a thick slab iff the half-slab is an inner half-slab of
it**: neither the upper half-slab of its top step nor the lower half-slab of its bottom step. -/
theorem thickHalfTime_mem_thickInterior_iff (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {J J' : Fin (K + 2)} {b : Fin (2 * L + 1 + 1)} :
    thickHalfTime hk e τ J b ∈ thickInterior hk e J' ↔
      J' = J ∧ b ≠ 0 ∧ b ≠ Fin.last (2 * L + 1) := by
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  rw [thickHalfTime_thickHalf, Ne, thickHalf_eq_zero_iff, Ne, thickHalf_eq_last_iff]
  have hc : h = 0 ∨ h = 1 := by fin_cases h <;> simp
  rcases hc with rfl | rfl
  · rw [ite_eq_left rfl]
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p₀, rfl⟩
    · obtain ⟨J₀, rfl⟩ := (finRotate (K + 2)).surjective J
      rw [← finRotate_thickSlab_last, he]
      refine iff_of_false ?_ fun h' ↦ h'.2.1 ⟨rfl, rfl⟩
      rintro ⟨p', hp', hJ⟩
      exact hp' ((thickSlab_inj hk).1 (e.injective hJ)).2
    · rw [← finRotate_thickSlab, he]
      constructor
      · rintro ⟨p', hp', hJ⟩
        obtain ⟨rfl, -⟩ := (thickSlab_inj hk).1 (e.injective hJ)
        refine ⟨rfl, fun h' ↦ Fin.succ_ne_zero _ h'.1, fun h' ↦ ?_⟩
        exact absurd h'.2 (by decide)
      · rintro ⟨rfl, -, -⟩
        exact ⟨p₀.castSucc, (Fin.castSucc_lt_last p₀).ne, rfl⟩
  · rw [ite_eq_right (by decide), add_zero]
    constructor
    · rintro ⟨p', hp', hJ⟩
      obtain ⟨rfl, rfl⟩ := (thickSlab_inj hk).1 (e.injective hJ)
      exact ⟨rfl, fun h' ↦ absurd h'.2 (by decide), fun h' ↦ hp' h'.1⟩
    · rintro ⟨rfl, -, hl⟩
      exact ⟨p, fun hp ↦ hl ⟨hp, rfl⟩, rfl⟩

end Interior

/-! ### The generators of a thick slab of a coordinate direction -/

section Frame

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] (μ : Fin (n + 1)) {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1))
  (e : Fin (k + 2) ≃ ZMod (m μ))

/-- **The site of the label `q` of the thick slab `J`** of the coordinate direction `μ`: the site
on `∏ᵢ ℤ/mᵢ` of the chamber it labels. -/
noncomputable def thickFrameSite (J : Fin (2 * N + 2))
    (q : Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) : ∀ i, ZMod (m i) :=
  (sliceIsometry m μ).toFun (slabBlockEquiv (1 : ZMod (m μ)) s e
    (thickEquiv (SlabIndex s n (SliceSpace m μ)) (two_mul_add_eq_of_eq hk) (toLex (J, q)))).1.1

omit [DecidableEq s] in
theorem thickFrameSite_toLex (J : Fin (2 * N + 2)) (b : Fin (2 * L + 1 + 1))
    (a : SlabIndex s n (SliceSpace m μ)) :
    thickFrameSite μ hk e J (toLex (b, a)) =
      Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (thickHalfTime hk e 1 J b) (slabLabel a).1.1 := by
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  rw [thickFrameSite, thickEquiv_apply, thickCut_thickHalf hk, sliceIsometry_toFun,
    thickHalfTime_thickHalf]
  have hc : h = 0 ∨ h = 1 := by fin_cases h <;> simp
  rcases hc with rfl | rfl <;>
    simp [slabBlockEquiv, pairEquiv, slabEquiv_apply, slabChamber, upperChamber, lowerChamber]

omit [DecidableEq s] in
theorem thickFrameSite_apply_self (J : Fin (2 * N + 2)) (b : Fin (2 * L + 1 + 1))
    (a : SlabIndex s n (SliceSpace m μ)) :
    thickFrameSite μ hk e J (toLex (b, a)) μ = thickHalfTime hk e 1 J b := by
  rw [thickFrameSite_toLex, Fin.insertNth_apply_same]

omit [DecidableEq s] in
/-- The other coordinates of the site of a label do not depend on the thick slab and the
half-slab. -/
theorem thickFrameSite_apply_of_ne (J J' : Fin (2 * N + 2)) (b b' : Fin (2 * L + 1 + 1))
    (a : SlabIndex s n (SliceSpace m μ)) {ν : Fin (n + 1)} (hν : ν ≠ μ) :
    thickFrameSite μ hk e J (toLex (b, a)) ν = thickFrameSite μ hk e J' (toLex (b', a)) ν := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν
  rw [thickFrameSite_toLex, thickFrameSite_toLex, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_succAbove]

variable (ev : s → ℝ) (S S' : Matrix s s ℂ)

/-- **The generators of the thick slab `J` of the direction `μ` among the generators of the
torus**: the thick slab embedding of the time-slice torus followed by the substitution of the
lattice isometry `sliceIsometry m μ` with the spin matrices `S, S'`. -/
noncomputable def thickCubicEmb (J : Fin (2 * N + 2)) :
    ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  isometrySubst (sliceIsometry m μ) S S' ∘ₗ
    thickSlabEmb (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) J

/-- **The coordinates of the generators of the torus in the thick slabs** of the direction `μ`:
the inverse substitutions of the thick slab embedding, with values in the generators of all thick
slabs. -/
noncomputable def thickCubicFrame :
    ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((Fin (2 * N + 2) ×ₗ (Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ))) ×ₗ Fin 2 →
        ℂ) :=
  (relabel (thickEquiv (SlabIndex s n (SliceSpace m μ))
      (two_mul_add_eq_of_eq hk))).symm.toLinearMap ∘ₗ
    (relabel (slabBlockEquiv (1 : ZMod (m μ)) s e)).symm.toLinearMap ∘ₗ
    pairMap (slabTwist ev) (slabTwist ev) ∘ₗ
    pairMap ((1 : Matrix ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1)))
        ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S)ᵀ
      ((1 : Matrix ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1)))
        ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') ∘ₗ
    (relabel ((chamberEquiv (sliceIsometry m μ).toEquiv (sliceIsometry m μ).signedPerm).prodCongr
      (Equiv.refl s))).symm.toLinearMap

/-- **The coordinates of the generators of the torus in the thick slab `J`** of the direction
`μ`: the restriction of `thickCubicFrame` to the block `J`, a left inverse of `thickCubicEmb` on
the generators at the sites interior to the thick slab (`thickCubicEmb_thickCubicProj`). -/
noncomputable def thickCubicProj (J : Fin (2 * N + 2)) :
    ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ) :=
  blockRestrict J ∘ₗ thickCubicFrame μ hk e ev S S'

omit [∀ i, NeZero (m i)] [Fintype s] [DecidableEq s] in
theorem one_kronecker_apply_ne_zero {ι : Type*} [DecidableEq ι] {S : Matrix s s ℂ}
    {j k : ι × s} (h : ((1 : Matrix ι ι ℂ) ⊗ₖ S) j k ≠ 0) : j.1 = k.1 := by
  by_contra h'
  exact h (by rw [kronecker_apply, one_apply_ne h', zero_mul])

section Order

variable [LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]

/-- **The thick slab generators carry the sites of their labels**: `thickCubicEmb` carries the
span of the labels with site in `U` into the span of the chamber generators at the sites of
`U`. -/
theorem thickCubicEmb_mem_supportSpan (J : Fin (2 * N + 2)) {U : Set (∀ i, ZMod (m i))}
    {v : (Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ {q | thickFrameSite μ hk e J q ∈ U}) :
    thickCubicEmb μ hk e ev S S' J v ∈ supportSpan ℂ {c | c.1.1 ∈ U} := by
  simp only [thickCubicEmb, thickSlabEmb, isometrySubst, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  refine relabel_mem_supportSpan _ (A := {c | (sliceIsometry m μ).toFun c.1.1 ∈ U})
    (fun c hc ↦ hc) ?_
  refine pairMap_mem_supportSpan _ _ (A := {c | (sliceIsometry m μ).toFun c.1.1 ∈ U})
    (fun j hj k hjk ↦ ?_) ?_
  · rcases hjk with hjk | hjk
    · rw [transpose_apply] at hjk
      rwa [Set.mem_ofPred_eq, ← one_kronecker_apply_ne_zero hjk]
    · rwa [Set.mem_ofPred_eq, one_kronecker_apply_ne_zero hjk]
  refine pairMap_mem_supportSpan _ _ (A := {c | (sliceIsometry m μ).toFun c.1.1 ∈ U})
    (fun j hj k hjk ↦ ?_) ?_
  · have hkj : k = j := by
      by_contra h'
      rcases hjk with hjk | hjk <;> exact hjk (by rw [slabTwist, diagonal_apply_ne _ h'])
    rwa [hkj]
  refine relabel_mem_supportSpan _ (A := (slabBlockEquiv 1 s e) ⁻¹'
    {c | (sliceIsometry m μ).toFun c.1.1 ∈ U}) (fun _ hc ↦ hc) ?_
  refine relabel_mem_supportSpan _ (A := (thickEquiv (SlabIndex s n (SliceSpace m μ))
    (two_mul_add_eq_of_eq hk)) ⁻¹' ((slabBlockEquiv 1 s e) ⁻¹' {c | (sliceIsometry m μ).toFun c.1.1 ∈ U}))
    (fun _ hc ↦ hc) ?_
  exact blockEmb_mem_supportSpan J (by exact fun _ hc ↦ hc) hv

/-- **The coordinates in the thick slabs carry the sites of the chambers**: `thickCubicFrame`
carries the span of the chamber generators at the sites of `U` into the span of the labels with
site in `U`. -/
theorem thickCubicFrame_mem_supportSpan {U : Set (∀ i, ZMod (m i))}
    {v : (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ {c | c.1.1 ∈ U}) :
    thickCubicFrame μ hk e ev S S' v ∈ supportSpan ℂ {f | (sliceIsometry m μ).toFun
      (slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv _ (two_mul_add_eq_of_eq hk) f)).1.1 ∈
        U} := by
  simp only [thickCubicFrame, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine relabel_symm_mem_supportSpan _
    (A := {g | (sliceIsometry m μ).toFun (slabBlockEquiv (1 : ZMod (m μ)) s e g).1.1 ∈ U})
    (fun c hc ↦ by simpa using hc) ?_
  refine relabel_symm_mem_supportSpan _ (A := {c | (sliceIsometry m μ).toFun c.1.1 ∈ U})
    (fun c hc ↦ by simpa using hc) ?_
  refine pairMap_mem_supportSpan _ _ (A := {c | (sliceIsometry m μ).toFun c.1.1 ∈ U})
    (fun j hj k hjk ↦ ?_) ?_
  · have hkj : k = j := by
      by_contra h'
      rcases hjk with hjk | hjk <;> exact hjk (by rw [slabTwist, diagonal_apply_ne _ h'])
    rwa [hkj]
  refine pairMap_mem_supportSpan _ _ (A := {c | (sliceIsometry m μ).toFun c.1.1 ∈ U})
    (fun j hj k hjk ↦ ?_) ?_
  · rcases hjk with hjk | hjk
    · rw [transpose_apply] at hjk
      rwa [Set.mem_ofPred_eq, ← one_kronecker_apply_ne_zero hjk]
    · rwa [Set.mem_ofPred_eq, one_kronecker_apply_ne_zero hjk]
  refine relabel_symm_mem_supportSpan _ (A := {c | c.1.1 ∈ U}) (fun c hc ↦ ?_) hv
  change (sliceIsometry m μ).toEquiv ((sliceIsometry m μ).toEquiv.symm c.1.1) ∈ U
  rwa [Equiv.apply_symm_apply]

/-- **The coordinates in a thick slab carry the sites of the chambers**: `thickCubicProj` carries
the span of the chamber generators at the sites of `U` into the span of the labels with site in
`U`. -/
theorem thickCubicProj_mem_supportSpan (J : Fin (2 * N + 2)) {U : Set (∀ i, ZMod (m i))}
    {v : (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ {c | c.1.1 ∈ U}) :
    thickCubicProj μ hk e ev S S' J v ∈ supportSpan ℂ {q | thickFrameSite μ hk e J q ∈ U} :=
  blockRestrict_mem_supportSpan J (thickCubicFrame_mem_supportSpan μ hk e ev S S' hv)

omit [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The thick slab embedding inverts its coordinates**: `Φ (Φ⁻¹ v) = v` for the substitution
`Φ` of all thick slabs. -/
theorem thickCubicFull_thickCubicFrame (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hSS' : S * S' = 1)
    (v : (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :
    isometrySubst (sliceIsometry m μ) S S' (pairMap (slabTwist ev) (slabTwist ev)
      (relabel (slabBlockEquiv (1 : ZMod (m μ)) s e) (relabel (thickEquiv
        (SlabIndex s n (SliceSpace m μ)) (two_mul_add_eq_of_eq hk))
          (thickCubicFrame μ hk e ev S S' v)))) = v := by
  set one := (1 : Matrix ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1)))
    ((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) ℂ)
  have h2 : (one ⊗ₖ S) * (one ⊗ₖ S') = 1 := by
    rw [← mul_kronecker_mul, one_mul, hSS', one_kronecker_one]
  have h1 : (one ⊗ₖ S')ᵀ * (one ⊗ₖ S)ᵀ = 1 := by
    rw [← transpose_mul, h2, transpose_one]
  simp only [thickCubicFrame, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [← LinearMap.comp_apply (pairMap (slabTwist ev) (slabTwist ev)),
    pairMap_slabTwist_comp_self hev, LinearMap.id_apply, isometrySubst, LinearMap.comp_apply,
    ← LinearMap.comp_apply (pairMap _ _), pairMap_comp_pairMap, h1, h2, pairMap_one_one,
    LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- **`thickCubicProj` is a left inverse of `thickCubicEmb` on the sites interior to the thick
slab**: a vector supported on the chambers at the sites interior to the thick slab `J` in the
direction `μ` is the image of its coordinates in `J`. -/
theorem thickCubicEmb_thickCubicProj (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (hSS' : S * S' = 1) (J : Fin (2 * N + 2))
    {v : (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ {c | c.1.1 μ ∈ thickInterior hk e J}) :
    thickCubicEmb μ hk e ev S S' J (thickCubicProj μ hk e ev S S' J v) = v := by
  have hw : thickCubicFrame μ hk e ev S S' v ∈ supportSpan ℂ {f | (ofLex f).1 = J} := by
    refine supportSpan_mono (fun f hf ↦ ?_)
      (thickCubicFrame_mem_supportSpan μ hk e ev S S' (U := {x | x μ ∈ thickInterior hk e J}) hv)
    obtain ⟨⟨J', q⟩, rfl⟩ := toLex.surjective f
    obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective q
    have hf' : thickFrameSite μ hk e J' (toLex (b, a)) μ ∈ thickInterior hk e J := hf
    rw [thickFrameSite_apply_self, thickHalfTime_mem_thickInterior_iff hk e 1 he] at hf'
    exact hf'.1.symm
  have : thickCubicEmb μ hk e ev S S' J (thickCubicProj μ hk e ev S S' J v) =
      isometrySubst (sliceIsometry m μ) S S' (pairMap (slabTwist ev) (slabTwist ev)
        (relabel (slabBlockEquiv (1 : ZMod (m μ)) s e) (relabel (thickEquiv
          (SlabIndex s n (SliceSpace m μ)) (two_mul_add_eq_of_eq hk))
            (blockEmb J (blockRestrict J (thickCubicFrame μ hk e ev S S' v)))))) := rfl
  rw [this, blockEmb_blockRestrict hw, thickCubicFull_thickCubicFrame μ hk e ev S S' hev hSS']

end Order

/-- **The move of the thick slab `I` to the thick slab `J`** of the direction `μ`: the
coordinates in the thick slab `I`, reflected for an even target `J`, embedded in the thick slab
`J`. -/
noncomputable def thickMove (I J : Fin (2 * N + 2))
    (x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (thickCubicEmb μ hk e ev S S' J) (if (J : ℕ) % 2 = 0 then
    thickReflect (map (thickCubicProj μ hk e ev S S' I) x)
    else map (thickCubicProj μ hk e ev S S' I) x)

/-- **The reflection of a thick block is multiplicative on even elements.** -/
theorem thickReflect_mul_of_mem_even {κ : Type*} [LinearOrder κ] {H : ℕ}
    {x y : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ))) :
    thickReflect (x * y) = thickReflect x * thickReflect y := by
  have hc := Subalgebra.mem_center_iff.1 (even_le_center (thickReflect_mem_even hy))
    (thickReflect x)
  rw [thickReflect, map_mul, CliffordAlgebra.reverse.map_mul, map_mul]
  exact hc.symm

theorem thickReflect_one {κ : Type*} {H : ℕ} :
    thickReflect (1 : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) = 1 := by
  rw [thickReflect, map_one, CliffordAlgebra.reverse.map_one, map_one]

theorem thickMove_mem_even (I J : Fin (2 * N + 2))
    {x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    thickMove μ hk e ev S S' I J x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 →
        ℂ)) := by
  have h := map_mem_even (thickCubicProj μ hk e ev S S' I) hx
  refine map_mem_even _ ?_
  split_ifs
  · exact thickReflect_mem_even h
  · exact h

theorem thickMove_one (I J : Fin (2 * N + 2)) : thickMove μ hk e ev S S' I J 1 = 1 := by
  rw [thickMove, map_one, thickReflect_one, ite_self, map_one]

theorem thickMove_mul (I J : Fin (2 * N + 2))
    {x y : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    thickMove μ hk e ev S S' I J (x * y) =
      thickMove μ hk e ev S S' I J x * thickMove μ hk e ev S S' I J y := by
  rw [thickMove, thickMove, thickMove, map_mul]
  split_ifs
  · rw [thickReflect_mul_of_mem_even (map_mem_even _ hy), map_mul]
  · rw [map_mul]

/-- **The move of a thick slab on the even fields**: a homomorphism of the commutative ring of the
even elements (`ExteriorAlgebra.even_le_center`). -/
noncomputable def thickEvenMove (I J : Fin (2 * N + 2)) :
    CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) →*
      CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 →
          ℂ)) where
  toFun x := ⟨thickMove μ hk e ev S S' I J x, thickMove_mem_even μ hk e ev S S' I J x.2⟩
  map_one' := Subtype.ext (thickMove_one μ hk e ev S S' I J)
  map_mul' _ y := Subtype.ext (thickMove_mul μ hk e ev S S' I J y.2)

theorem coe_thickEvenMove (I J : Fin (2 * N + 2))
    (x : CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    (thickEvenMove μ hk e ev S S' I J x : ExteriorAlgebra ℂ _) =
      thickMove μ hk e ev S S' I J x :=
  rfl

end Frame

/-! ### The cells of the thick slabs of all directions -/

section Cells

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

/-- **The open cell `κ`** of the thick slabs of all coordinate directions: the sites strictly
inside the thick slab `κ μ` in every direction `μ` ([LP] `eq:slab-cells`). -/
def thickCell (κ : ∀ μ, Fin (2 * N μ + 2)) : Set (∀ i, ZMod (m i)) :=
  {x | ∀ μ, x μ ∈ thickInterior (hk μ) (e μ) (κ μ)}

variable (s) in
/-- **The fermion fields of the cell `κ`** ([LP] `𝒜(Q_κ)`): the Grassmann subalgebra of the
generators of the chambers at the sites of the cell. -/
def cellAlg (κ : ∀ μ, Fin (2 * N μ + 2)) :
    Subalgebra ℂ (ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ
      Fin 2 → ℂ)) :=
  supportAlg ℂ {c : ((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s | c.1.1 ∈ thickCell hk e κ}

omit [DecidableEq s] in
/-- **The sites of a cell under the move of a thick slab**: a label of the thick slab `I = κ μ`
at a site of the cell `κ` labels, in the thick slab `J`, and with the half-slabs reversed, a site
of the cell `κ` with the thick slab `κ μ` replaced by `J`. -/
theorem thickFrameSite_mem_thickCell (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (μ : Fin (n + 1)) {κ : ∀ ν, Fin (2 * N ν + 2)} {I : Fin (2 * N μ + 2)} (hI : κ μ = I)
    (J : Fin (2 * N μ + 2)) {b : Fin (2 * L μ + 1 + 1)} {a : SlabIndex s n (SliceSpace m μ)}
    (h : thickFrameSite μ (hk μ) (e μ) I (toLex (b, a)) ∈ thickCell hk e κ) :
    thickFrameSite μ (hk μ) (e μ) J (toLex (b, a)) ∈ thickCell hk e (Function.update κ μ J) ∧
      thickFrameSite μ (hk μ) (e μ) J (toLex (b.rev, a)) ∈
        thickCell hk e (Function.update κ μ J) := by
  have hμ : thickFrameSite μ (hk μ) (e μ) I (toLex (b, a)) μ ∈
      thickInterior (hk μ) (e μ) (κ μ) := h μ
  rw [thickFrameSite_apply_self, hI,
    thickHalfTime_mem_thickInterior_iff (hk μ) (e μ) 1 (he μ)] at hμ
  obtain ⟨-, hb0, hbl⟩ := hμ
  refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
  · rcases eq_or_ne μ ν with rfl | hν
    · rw [Function.update_self, thickFrameSite_apply_self,
        thickHalfTime_mem_thickInterior_iff (hk μ) (e μ) 1 (he μ)]
      exact ⟨rfl, hb0, hbl⟩
    · rw [Function.update_of_ne hν.symm,
        thickFrameSite_apply_of_ne μ (hk μ) (e μ) J I b b a hν.symm]
      exact h ν
  · rcases eq_or_ne μ ν with rfl | hν
    · rw [Function.update_self, thickFrameSite_apply_self,
        thickHalfTime_mem_thickInterior_iff (hk μ) (e μ) 1 (he μ)]
      refine ⟨rfl, fun h0 ↦ hbl ?_, fun hl ↦ hb0 ?_⟩
      · rw [← Fin.rev_rev b, h0, Fin.rev_zero]
      · rw [← Fin.rev_rev b, hl, Fin.rev_last]
    · rw [Function.update_of_ne hν.symm,
        thickFrameSite_apply_of_ne μ (hk μ) (e μ) J I b.rev b a hν.symm]
      exact h ν

/-- **The move of a thick slab carries the fields of a cell to the fields of the moved cell**:
`thickMove μ I J` carries `𝒜(Q_κ)`, `κ μ = I`, into `𝒜(Q_κ')`, `κ'` the cell `κ` with the thick
slab `J` in the direction `μ`. -/
theorem thickMove_mem_cellAlg (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (μ : Fin (n + 1)) [LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] (ev : s → ℝ)
    (S S' : Matrix s s ℂ) {κ : ∀ ν, Fin (2 * N ν + 2)} {I : Fin (2 * N μ + 2)} (hI : κ μ = I)
    (J : Fin (2 * N μ + 2))
    {x : ExteriorAlgebra ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ cellAlg s hk e κ) :
    thickMove μ (hk μ) (e μ) ev S S' I J x ∈ cellAlg s hk e (Function.update κ μ J) := by
  have h1 := map_mem_supportAlg (thickCubicProj μ (hk μ) (e μ) ev S S' I)
    (fun v hv ↦ thickCubicProj_mem_supportSpan μ (hk μ) (e μ) ev S S' I hv) hx
  refine map_mem_supportAlg _
    (fun v hv ↦ thickCubicEmb_mem_supportSpan μ (hk μ) (e μ) ev S S' J hv) ?_
  split_ifs
  · refine thickReflect_mem_supportAlg (fun c hc ↦ ?_) h1
    obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective c
    rw [blockRev_apply]
    exact (thickFrameSite_mem_thickCell hk e he μ hI J hc).2
  · refine supportAlg_mono (fun c hc ↦ ?_) h1
    obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective c
    exact (thickFrameSite_mem_thickCell hk e he μ hI J hc).1

end Cells

/-! ### The chessboard estimate -/

section Chessboard

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1))
  (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)) (ev : s → ℝ) (S S' : Fin (n + 1) → Matrix s s ℂ)

/-- **The moves of the thick slabs of all coordinate directions** on the even fields:
`thickCellMoves μ I J` moves the thick slab `I` of the direction `μ` to the thick slab `J`. -/
noncomputable def thickCellMoves (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2)) :
    CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) →
      CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :=
  thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I J

/-- The products of the thick slab generators of a direction: `∏_J Ψ_J (z_J)` is the substitution
of the lattice isometry in `∏_J (thick slab embedding)(z_J)`. -/
theorem prod_ofFn_map_thickCubicEmb (μ : Fin (n + 1)) {k' N' L' : ℕ}
    (hk' : k' + 2 = (2 * N' + 2) * (L' + 1)) (e' : Fin (k' + 2) ≃ ZMod (m μ))
    (S₀ S₀' : Matrix s s ℂ)
    (z : Fin (2 * N' + 2) → ExteriorAlgebra ℂ
      ((Fin (2 * L' + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)) :
    (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ hk' e' ev S₀ S₀' J) (z J)).prod =
      ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) S₀ S₀') (List.ofFn fun J ↦
        ExteriorAlgebra.map (thickSlabEmb (1 : ZMod (m μ)) e' ev (two_mul_add_eq_of_eq hk') J)
          (z J)).prod := by
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext J
  rw [Function.comp_apply, thickCubicEmb, ← map_comp_map, AlgHom.comp_apply]

/-- **The comparison in one direction** ([LP] `eq:slab-fold-holder` on the cell arrays): for even
cell fields `G_κ ∈ 𝒜(Q_κ)`, `|Z_𝕋[∏_κ G_κ]|^{2N_μ + 2}` is at most the product over the layers
`I` of the direction `μ` of `|Z_𝕋[∏_κ (R_μ^I G)_κ]|`, `R_μ^I` the move of the layer `I` to all
layers (`GibbsMeasure.layerMove`). -/
theorem norm_chamberFunctional_pow_le_prod_layerMove
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] (μ : Fin (n + 1))
    {r : ℝ} (hr : 0 < r) (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    (G : (∀ ν, Fin (2 * N ν + 2)) → CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hG : ∀ κ, (G κ : ExteriorAlgebra ℂ _) ∈ cellAlg s hk e κ) :
    ‖chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun _ ↦ ((∏ κ, G κ : CliffordAlgebra.even _) : ExteriorAlgebra ℂ _))‖ ^ (2 * N μ + 2) ≤
      ∏ I, ‖chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun _ ↦
        ((∏ κ, GibbsMeasure.layerMove (thickCellMoves hk e ev S S') μ I G κ :
          CliffordAlgebra.even _) : ExteriorAlgebra ℂ _))‖ := by
  classical
  let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : MeasurableSpace (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2)) := ⊤
  have _ : MeasurableSingletonClass (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  -- the layers perpendicular to `μ` and their coordinates in the thick slabs
  set Y : Fin (2 * N μ + 2) → CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :=
    fun J ↦ ∏ κ ∈ Finset.univ.filter (fun κ ↦ κ μ = J), G κ with hY
  set X := fun J ↦ ExteriorAlgebra.map (thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) J)
    (Y J : ExteriorAlgebra ℂ _) with hX
  have hYmem (J : Fin (2 * N μ + 2)) : (Y J : ExteriorAlgebra ℂ _) ∈
      supportAlg ℂ {c : ((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s |
        c.1.1 μ ∈ thickInterior (hk μ) (e μ) J} :=
    coe_prod_mem _ _ fun κ hκ ↦ supportAlg_mono (fun c hc ↦ (Finset.mem_filter.1 hκ).2 ▸ hc μ)
      (hG κ)
  have hYX (J : Fin (2 * N μ + 2)) : (Y J : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J) (X J) := by
    have h := map_eq_self_of_mem_supportAlg
      (thickCubicEmb μ (hk μ) (e μ) ev (S μ) (S' μ) J ∘ₗ
        thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) J)
      (fun v hv ↦ thickCubicEmb_thickCubicProj μ (hk μ) (e μ) ev (S μ) (S' μ) (he μ) hev
        (hSS' μ) J hv) (hYmem J)
    rw [← map_comp_map, AlgHom.comp_apply] at h
    exact h.symm
  have hXev (J : Fin (2 * N μ + 2)) : X J ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      ((Fin (2 * L μ + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)) :=
    map_mem_even _ (Y J).2
  have hXs (J : Fin (2 * N μ + 2)) : ExteriorAlgebra.map (pairMap (lastSign ℂ
      (SlabIndex s n (SliceSpace m μ))
      (2 * L μ)) (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L μ))) (X J) = X J := by
    refine map_eq_self_of_mem_supportAlg _ (A := {q | (ofLex q).1 ≠ Fin.last (2 * L μ + 1)})
      (fun v hv ↦ apply_eq_self_of_mem_supportSpan _ (fun q hq ↦ ?_) hv) ?_
    · obtain ⟨⟨c, ε⟩, rfl⟩ := toLex.surjective q
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective c
      have hs : (Pi.single (toLex (toLex (b, a), ε)) 1 :
          (Fin (2 * L μ + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ) =
          blockEmb b (Pi.single (toLex (a, ε)) 1) := by
        rw [blockEmb_single]
        rfl
      rw [hs, pairMap_lastSign_blockEmb, blockSgn, ite_eq_right (by simpa using hq), one_smul]
    · refine supportAlg_mono (fun q hq ↦ ?_) (map_mem_supportAlg _ (fun v hv ↦
        thickCubicProj_mem_supportSpan μ (hk μ) (e μ) ev (S μ) (S' μ) J
          (U := {x | x μ ∈ thickInterior (hk μ) (e μ) J}) hv) (hYmem J))
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective q
      have hq' : thickFrameSite μ (hk μ) (e μ) J (toLex (b, a)) μ ∈
          thickInterior (hk μ) (e μ) J := hq
      rw [thickFrameSite_apply_self,
        thickHalfTime_mem_thickInterior_iff (hk μ) (e μ) 1 (he μ)] at hq'
      simpa using hq'.2.2
  -- the products of the cell fields as products over the layers
  have hL : ((∏ κ, G κ : CliffordAlgebra.even _) : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) (S μ) (S' μ)) (List.ofFn fun J ↦
        ExteriorAlgebra.map (thickSlabEmb (1 : ZMod (m μ)) (e μ) ev (two_mul_add_eq_of_eq (hk μ)) J)
          (X J)).prod := by
    rw [← Finset.prod_fiberwise Finset.univ (fun κ ↦ κ μ) G, coe_prod_univ_eq_prod_ofFn,
      ← prod_ofFn_map_thickCubicEmb ev μ (hk μ) (e μ) (S μ) (S' μ)]
    congr 2
    funext J
    exact hYX J
  have hlayer (I : Fin (2 * N μ + 2)) :
      ∏ κ, GibbsMeasure.layerMove (thickCellMoves hk e ev S S') μ I G κ =
        ∏ J, thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I J (Y I) := by
    rw [← Finset.prod_fiberwise Finset.univ (fun κ ↦ κ μ)]
    refine Finset.prod_congr rfl fun J _ ↦ ?_
    rw [hY, map_prod]
    refine Finset.prod_nbij' (fun κ ↦ Function.update κ μ I) (fun κ ↦ Function.update κ μ J)
      (fun κ _ ↦ by simp) (fun κ _ ↦ by simp) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_)
    · rw [Function.update_idem, ← (Finset.mem_filter.1 hκ).2, Function.update_eq_self]
    · rw [Function.update_idem, ← (Finset.mem_filter.1 hκ).2, Function.update_eq_self]
    · rw [GibbsMeasure.layerMove, thickCellMoves, (Finset.mem_filter.1 hκ).2]
  have hR (I : Fin (2 * N μ + 2)) :
      ((∏ κ, GibbsMeasure.layerMove (thickCellMoves hk e ev S S') μ I G κ :
        CliffordAlgebra.even _) : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) (S μ) (S' μ)) (List.ofFn fun J ↦
        ExteriorAlgebra.map (thickSlabEmb (1 : ZMod (m μ)) (e μ) ev (two_mul_add_eq_of_eq (hk μ)) J)
          (if (J : ℕ) % 2 = 0 then thickReflect (X I) else X I)).prod := by
    rw [hlayer, coe_prod_univ_eq_prod_ofFn,
      ← prod_ofFn_map_thickCubicEmb ev μ (hk μ) (e μ) (S μ) (S' μ)]
    rfl
  have h := norm_chamberFunctional_cubic_thick_pow_le_prod_fold μ hr (hk μ) (e μ) (he μ) (he' μ)
    hγ hγγ hγ0 hev hw0 hρ M X hXev hXs (hSS' μ) (hS μ)
  rw [hL]
  simp only [hR]
  convert h using 2

variable (s) in
/-- **The chamber functional of a cell array** on `∏ᵢ ℤ/mᵢ` with the antiperiodic background:
`Z_𝕋[∏_κ G_κ]` for even cell fields `G_κ`. -/
noncomputable def cellArrayFunctional
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M r : ℝ)
    (G : (∀ ν, Fin (2 * N ν + 2)) → CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    ℂ :=
  chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
    (fun _ ↦ ((∏ κ, G κ : CliffordAlgebra.even _) : ExteriorAlgebra ℂ _))

/-- **The chessboard estimate on a rectangular torus** ([LP] Proposition `thm:slab-chessboard`,
`eq:slab-chessboard-rectangular` in the power form): on `∏ᵢ ℤ/mᵢ` with the antiperiodic
background, cut in every coordinate direction `μ` into `2N_μ + 2` thick slabs of `L_μ + 1` steps,
for even fields `G_κ ∈ 𝒜(Q_κ)` of the open cells,

`|Z_𝕋[∏_κ G_κ]|^{N} ≤ ∏_κ |Z_𝕋[Fold G_κ]|`, `N = ∏_μ (2N_μ + 2)` the number of cells,

where `Fold G_κ` is the array of the moves of `G_κ` from the cell `κ` to all cells through the
directions (`GibbsMeasure.cellMove` of `thickCellMoves`; in each direction the copy in an even
thick slab is reflected). -/
theorem norm_cellArrayFunctional_pow_le_prod_cellMove
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)]
    {r : ℝ} (hr : 0 < r) (he : ∀ μ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i)
    (he' : ∀ μ, e μ (Fin.last (k μ + 1)) = -1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (hSS' : ∀ μ, S μ * S' μ = 1)
    (hS : ∀ μ v, S μ * spinMatrix γ v * S' μ = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    (G : (∀ ν, Fin (2 * N ν + 2)) → CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hG : ∀ κ, (G κ : ExteriorAlgebra ℂ _) ∈ cellAlg s hk e κ) :
    ‖cellArrayFunctional s γ w ρ M r G‖ ^ ∏ μ, (2 * N μ + 2) ≤
      ∏ κ, ‖cellArrayFunctional s γ w ρ M r
        (GibbsMeasure.cellMove (thickCellMoves hk e ev S S') κ (G κ))‖ := by
  have hP : ∀ (μ : Fin (n + 1)) (I : Fin (2 * N μ + 2))
      (G : (∀ ν, Fin (2 * N ν + 2)) → CliffordAlgebra.even (0 : QuadraticForm ℂ
        ((((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))),
      (∀ κ, (G κ : ExteriorAlgebra ℂ _) ∈ cellAlg s hk e κ) →
        ∀ κ, ((GibbsMeasure.layerMove (thickCellMoves hk e ev S S') μ I G κ :
          CliffordAlgebra.even _) : ExteriorAlgebra ℂ _) ∈ cellAlg s hk e κ := by
    intro μ I G hG κ
    let _ : LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    have h := thickMove_mem_cellAlg hk e he μ ev (S μ) (S' μ) (κ := Function.update κ μ I)
      (Function.update_self μ I κ) (κ μ) (hG _)
    rwa [Function.update_idem, Function.update_eq_self] at h
  exact GibbsMeasure.norm_pow_prod_le_prod_cellMove (thickCellMoves hk e ev S S')
    (fun G ↦ ∀ κ, (G κ : ExteriorAlgebra ℂ _) ∈ cellAlg s hk e κ)
    (fun _ ↦ cellArrayFunctional s γ w ρ M r) hP
    (fun μ G hG ↦ norm_chamberFunctional_pow_le_prod_layerMove hk e ev S S' μ hr he he' hγ hγγ
      hγ0 hev hw0 hρ M hSS' hS G hG) G hG

end Chessboard

end AbelianGauge
