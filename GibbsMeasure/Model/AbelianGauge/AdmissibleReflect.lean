/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleCellArray
public import GibbsMeasure.Model.AbelianGauge.PlacementGeometry

/-!
# The reflections of the admissible products of the cover

An affine signed permutation `g` of the covering lattice `ℤⁿ⁺¹` (a reflection of the source's
reflection group, QED3.tex 31a47c5 L2023–2030) acts on the observables of the cover as the
Grassmann reflection does on the torus ([QED3] `eq:reg-grassmann-reflection`, L1136):
`(Θ_g F)(Â) = reverse Θ₀(F(g* Â))` (`obsReflect`), where `g* Â` is the oriented pullback of the
potential (`AffineSignedPerm.fieldPull`) and `Θ₀` (`coverReflection`) is the antilinear map of
the generators `ψ_α(x) ↦ -∑_β ψ̄_β(g x) J_{βα}`, `ψ̄_α(x) ↦ -∑_β J_{αβ} ψ_β(g x)` (the cover form
of `grassmannReflection`, chamber sites `(v, σ) ↦ (g v, R σ)`, `R` the linear part of `g`).

* `ExteriorAlgebra.map_basis_eq_prod_smul`: a diagonal map of the generators scales a basis
  monomial by the product of its weights; on the cover, `coverScale w` multiplies the coefficient
  `a_Ψ` by `∏_{q ∈ Ψ} w q` (`coverCoeff_map_coverScale`). The support and the gauge conditions
  of a box observable are both read through such weights (`chargeWeight`,
  `prod_chargeWeight`).
* The geometry of `g`: `cellSet (g c) ⊆ g • cellSet c` (`cellSet_cellEquiv_subset_smul`), so `g`
  carries the cells, the plaquettes and the sites of a box `B` onto those of `g • B`
  (`image_cellEquiv_cellsIn_cube`, `smul_mem_boxSites`).
* `coverReflect g J`: the reflection of the cover algebra, `reverse ∘ mapSemilinear Θ₀`; it is
  multiplicative on even elements (`coverReflect_list_prod`), commutes with the diagonal maps of
  matching weights (`map_coverScale_coverReflect`) and is the torus reflection after the
  quotient (`coverQuot_coverReflect`).
* **The local observables are covariant**: `Θ_g 𝒢(B) ⊆ 𝒢(g B)`, `Θ_g 𝒢^{ev}(B) ⊆ 𝒢^{ev}(g B)`
  (`obsReflect_mem_boxObs`, `obsReflect_mem_boxObsEven`).
* **The admissible products are covariant**: `Θ_g 𝒜(U) ⊆ 𝒜(g U)` (`obsReflect_mem_admissible`,
  `𝒜(U) = 𝒜_⊥(U)` of the source).
* **The evaluation on a quotient intertwines the reflections** (`quotRead_obsReflect`,
  `coe_reflectAut_eq_quotRead_obsReflect`): if `p ∘ g = θ ∘ p` and `R` is the linear part of `θ`,
  `ι_p(Θ_g F) = θ.reflectAut (ι_p F)`, the copy of `G = ι_p F` in the reflected cell.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), §`subsec:slab-local`
  (L1470–1497, L1552–1565), `eq:reg-grassmann-reflection` (L1136), `eq:slab-cells` and the
  copies `G^{[κ']}` (L2018–2030).
-/

@[expose] public section

noncomputable section

open Module MeasureTheory CubicalCochain CubicalCell Set AffineSignedPerm ExteriorAlgebra

open scoped Pointwise

namespace Finsupp

/-- **A value of a finitely supported function is at most the sum of the norms of its values.** -/
theorem norm_apply_le_sum_norm {α E : Type*} [SeminormedAddCommGroup E] (f : α →₀ E) (a : α) :
    ‖f a‖ ≤ ∑ a' ∈ f.support, ‖f a'‖ := by
  classical
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a' ↦ ‖f a'‖) (fun _ _ ↦ norm_nonneg _) h
  · rw [notMem_support_iff.1 h, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

end Finsupp

namespace ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- **A diagonal map of the generators scales a basis monomial by the product of its weights**:
if `f (b i) = c i • b i`, then `map f e_S = (∏_{i ∈ S} c i) • e_S`. -/
theorem map_basis_eq_prod_smul (b : Basis I R M) {f : M →ₗ[R] M} {c : I → R}
    (hf : ∀ i, f (b i) = c i • b i) (S : Finset I) :
    map f (b.ExteriorAlgebra S) = (∏ i ∈ S, c i) • b.ExteriorAlgebra S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [basis_empty]
  | insert k S hk ih =>
    have hdisj : Disjoint ({k} : Finset I) S := Finset.disjoint_singleton_left.2 hk
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤˣ, b.ExteriorAlgebra {k} * b.ExteriorAlgebra S =
        s₁ • b.ExteriorAlgebra (({k} : Finset I).disjUnion S hdisj) :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) hdisj⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hs₁
    have hs₁' : b.ExteriorAlgebra (insert k S) =
        (s₁ : ℤ) • (b.ExteriorAlgebra {k} * b.ExteriorAlgebra S) := by
      rw [hs₁, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul]
    rw [hs₁', map_zsmul, map_mul, ih, ← ι_eq_basis_singleton b k, map_apply_ι, hf k,
      LinearMap.map_smul, Finset.prod_insert hk, smul_mul_smul_comm, smul_comm]

/-- **A reflection of the generators is multiplicative on even products**: for even `x_j`,
`reverse (f (∏_j x_j)) = ∏_j reverse (f x_j)`, the even elements being central. -/
theorem reverse_mapSemilinear_list_prod {S N : Type*} [CommRing S] [AddCommGroup N]
    [Module S N] {σ : R →+* S} (f : M →ₛₗ[σ] N) (l : List (ExteriorAlgebra R M))
    (hl : ∀ x ∈ l, x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    CliffordAlgebra.reverse (mapSemilinear f l.prod) =
      (l.map fun x ↦ CliffordAlgebra.reverse (mapSemilinear f x)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := mapSemilinear_mem_even f (hl a List.mem_cons_self)
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at ha
    have ha' := (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 ha
    rw [← CliffordAlgebra.even_toSubmodule, Subalgebra.mem_toSubmodule] at ha'
    rw [List.prod_cons, map_mul, CliffordAlgebra.reverse.map_mul, List.map_cons, List.prod_cons,
      ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)]
    exact (Subalgebra.mem_center_iff.1 (even_le_center ha')) _

end ExteriorAlgebra

namespace CubicalCochain

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
/-- **An affine signed permutation moves the points of a cell into its image cell**:
`x ∈ c ⇒ g x ∈ g c` (`cellEquiv`). -/
theorem smul_mem_cellSet_cellEquiv (g : AffineSignedPerm ι) {k : ℕ}
    (c : CubicalCell (ι → ℤ) ι k) {x : ι → ℝ} (hx : x ∈ cellSet c) :
    g • x ∈ cellSet (AffineSignedPerm.cellEquiv g k c) := by
  classical
  rw [AffineSignedPerm.cellEquiv_apply]
  intro j
  obtain ⟨i, rfl⟩ := (dirs g).surjective j
  have hmem : dirs g i ∈ ((Set.powersetCard.map k (dirs g).toEmbedding c.dirs :
      Set.powersetCard ι k) : Finset ι) ↔ i ∈ (c.dirs : Finset ι) := by
    simp [Set.powersetCard.val_map]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hcorner : cornerShift g c.dirs (dirs g i) =
      if i ∈ (c.dirs : Finset ι).filter (fun x ↦ signs g x = -1) then 1 else 0 := by
    rw [cornerShift, Finset.sum_apply]
    simp only [Pi.single_apply, (dirs g).injective.eq_iff]
    rw [Finset.sum_ite_eq]
  have hsite : ((g • c.site) (dirs g i) : ℝ) =
      translationPart g (dirs g i) + ((signs g i : ℤ) : ℝ) * c.site i := by
    simp [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Units.smul_def,
      AffineSignedPerm.dirs, AffineSignedPerm.signs, SignedPerm.dirs, SignedPerm.signs]
  have hx' : (g • x) (dirs g i) =
      translationPart g (dirs g i) + ((signs g i : ℤ) : ℝ) * x i := by
    simp [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Units.smul_def,
      AffineSignedPerm.dirs, AffineSignedPerm.signs, SignedPerm.dirs, SignedPerm.signs]
  have hc := hx i
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hi := hmem.1 hj
    obtain ⟨h1, h2⟩ := hc.1 hi
    simp only [Pi.sub_apply, Int.cast_sub, hcorner, Finset.mem_filter, hi, true_and, hx', hsite]
    rcases Int.units_eq_one_or (signs g i) with hs | hs <;> simp [hs, hne] <;>
      constructor <;> linarith
  · have hi : i ∉ (c.dirs : Finset ι) := fun h ↦ hj (hmem.2 h)
    simp [hcorner, hi, hx', hsite, hc.2 hi]

omit [Fintype ι] in
/-- **The cell of an affine signed permutation is the image cell**: `g c ⊆ g • c`. -/
theorem cellSet_cellEquiv_subset_smul (g : AffineSignedPerm ι) {k : ℕ}
    (c : CubicalCell (ι → ℤ) ι k) : cellSet (AffineSignedPerm.cellEquiv g k c) ⊆ g • cellSet c := by
  intro y hy
  have h := smul_mem_cellSet_cellEquiv g⁻¹ _ hy
  rw [← AffineSignedPerm.cellEquiv_mul, inv_mul_cancel, AffineSignedPerm.cellEquiv_one] at h
  exact ⟨g⁻¹ • y, h, smul_inv_smul g y⟩

/-- **The cells of the image of a box are the images of its cells**:
`(g B)^{(k)} = g (B^{(k)})` for `B = y + [-ρ, ρ]ⁿ⁺¹`. -/
theorem image_cellEquiv_cellsIn_cube (g : AffineSignedPerm ι) (y : ι → ℝ) (ρ : ℝ) (k : ℕ) :
    AffineSignedPerm.cellEquiv g k '' cellsIn (cube y ρ) k = cellsIn (cube (g • y) ρ) k := by
  have hfwd (g' : AffineSignedPerm ι) (y' : ι → ℝ) (c : CubicalCell (ι → ℤ) ι k)
      (hc : c ∈ cellsIn (cube y' ρ) k) :
      AffineSignedPerm.cellEquiv g' k c ∈ cellsIn (cube (g' • y') ρ) k :=
    (cellSet_cellEquiv_subset_smul g' c).trans
      ((Set.smul_set_mono hc).trans (smul_cube_subset g' y' ρ))
  refine Set.Subset.antisymm ?_ fun c hc ↦ ⟨AffineSignedPerm.cellEquiv g⁻¹ k c, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hfwd g y c hc
  · simpa only [inv_smul_smul] using hfwd g⁻¹ _ c hc
  · rw [← AffineSignedPerm.cellEquiv_mul, mul_inv_cancel, AffineSignedPerm.cellEquiv_one]

end CubicalCochain

namespace AbelianGauge

variable {n : ℕ} {s : Type*}

/-! ### Diagonal maps of the generators -/

/-- **The diagonal map of the generators of the cover** with weights `w`: `ψ_q ↦ w q ψ_q`. -/
def coverScale (w : CoverGen n s → ℂ) : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun q ↦ Finsupp.single q (w q)

theorem coverScale_single (w : CoverGen n s → ℂ) (q : CoverGen n s) (a : ℂ) :
    coverScale w (Finsupp.single q a) = Finsupp.single q (a * w q) := by
  rw [coverScale, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **A diagonal map scales the coefficients**: `a_Ψ(w x) = (∏_{q ∈ Ψ} w q) a_Ψ(x)`. -/
theorem coverCoeff_map_coverScale (w : CoverGen n s → ℂ) (Ψ : Finset (CoverGen n s))
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverCoeff Ψ (map (coverScale w) x) = (∏ q ∈ Ψ, w q) * coverCoeff Ψ x := by
  have hb := map_basis_eq_prod_smul (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _)
    (f := coverScale w) (c := w) fun q ↦ by
      simp only [Finsupp.coe_basisSingleOne]
      rw [coverScale_single, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h : (coverCoeff Ψ).comp (map (coverScale w)).toLinearMap =
      (∏ q ∈ Ψ, w q) • coverCoeff Ψ := by
    refine (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra.ext fun T ↦ ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hb, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hc : coverCoeff Ψ ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra
        T) = if T = Ψ then 1 else 0 := by
      simp [coverCoeff, Finsupp.single_apply]
    rw [hc]
    split_ifs with hT
    · rw [hT]
    · simp
  exact LinearMap.congr_fun h x

/-- **The indicator weights keep the elements supported on their generators.** -/
theorem coverCoeff_map_coverScale_ite (P : CoverGen n s → Prop) [DecidablePred P]
    (Ψ : Finset (CoverGen n s)) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverCoeff Ψ (map (coverScale fun q ↦ if P q then 1 else 0) x) =
      if ∀ q ∈ Ψ, P q then coverCoeff Ψ x else 0 := by
  rw [coverCoeff_map_coverScale, Finset.prod_boole]
  split_ifs <;> simp

end Coeff

/-- **The charge weights of a real gauge** `λ`: `e^{iqλ(π x)}` on `ψ_x`, `e^{-iqλ(π x)}` on `ψ̄_x`
(`e^{iqt}` the character `(t : AddCircle r).toCircle`). -/
def chargeWeight (r : ℝ) (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    (q : CoverGen n s) : ℂ :=
  (AddCircle.toCircle ((![1, -1] (ofLex q).2 * l (vertexEquiv (ofLex q).1.1.1) : ℝ) :
    AddCircle r) : ℂ)

/-- **The product of the charge weights of a monomial is its charge character**:
`∏_{q ∈ Ψ} w_λ(q) = e^{iq⟨λ, 𝔮(Ψ)⟩}`. -/
theorem prod_chargeWeight (r : ℝ) (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    (Ψ : Finset (CoverGen n s)) :
    ∏ q ∈ Ψ, chargeWeight r l q =
      (AddCircle.toCircle (chargePairing l Ψ : AddCircle r) : ℂ) := by
  classical
  induction Ψ using Finset.induction_on with
  | empty => simp [chargePairing]
  | insert q Ψ hq ih =>
    rw [Finset.prod_insert hq, ih, chargePairing, chargePairing, Finset.sum_insert hq,
      AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul, chargeWeight]

/-! ### The reflection of the generators -/

/-- **The reflected generator** of `q = (x, α, i)`, `x = (v, σ)`: spin `β` at the chamber site
`(g v, R σ)` (`R` the linear part of `g`), with `ψ` and `ψ̄` exchanged. -/
def coverReflGen (g : AffineSignedPerm (Fin (n + 1))) (q : CoverGen n s) (β : s) :
    CoverGen n s :=
  toLex (((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), β), (ofLex q).2.rev)

variable [Fintype s]

/-- **The image of a generator** under the reflection of the cover (the cover form of
`reflImage`): `ψ_α(x) ↦ -∑_β J_{βα} ψ̄_β(g x)`, `ψ̄_α(x) ↦ -∑_β J_{αβ} ψ_β(g x)`. -/
def coverReflImage (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) (q : CoverGen n s) :
    CoverGen n s →₀ ℂ :=
  -∑ β, (if (ofLex q).2 = 0 then J β (ofLex q).1.2 else J (ofLex q).1.2 β) •
    Finsupp.single (coverReflGen g q β) 1

/-- **The reflection of the generators of the cover** ([QED3] `eq:reg-grassmann-reflection` on
the cover; the cover form of `grassmannReflection`): antilinear, `ψ_q ↦ coverReflImage g J q`. -/
def coverReflection (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    (CoverGen n s →₀ ℂ) →ₛₗ[starRingEnd ℂ] (CoverGen n s →₀ ℂ) where
  toFun v := v.sum fun q a ↦ star a • coverReflImage g J q
  map_add' v w := Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
    rw [star_add, add_smul]
  map_smul' c v := by
    change (c • v).sum (fun q a ↦ star a • coverReflImage g J q) =
      starRingEnd ℂ c • v.sum (fun q a ↦ star a • coverReflImage g J q)
    rw [Finsupp.sum_smul_index' (h := fun q a ↦ star a • coverReflImage g J q)
      fun _ ↦ by simp, Finsupp.smul_sum]
    simp only [smul_eq_mul, star_mul', mul_smul, starRingEnd_apply]

theorem coverReflection_single (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (q : CoverGen n s) (a : ℂ) :
    coverReflection g J (Finsupp.single q a) = star a • coverReflImage g J q := by
  change (Finsupp.single q a).sum (fun q a ↦ star a • coverReflImage g J q) = _
  rw [Finsupp.sum_single_index (by simp)]

/-- **The reflection of the Grassmann algebra of the cover**: `reverse ∘ Θ₀`. -/
def coverReflect (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) →ₛₗ[starRingEnd ℂ]
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) where
  toFun x := CliffordAlgebra.reverse (mapSemilinear (coverReflection g J) x)
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [mapSemilinear_smul, map_smul]

theorem coverReflect_apply (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverReflect g J x = CliffordAlgebra.reverse (mapSemilinear (coverReflection g J) x) :=
  rfl

theorem coverReflect_mem_even (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ))) :
    coverReflect g J x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)) := by
  have h := mapSemilinear_mem_even (coverReflection g J) hx
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
  exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h

/-- **The reflection is multiplicative on even products.** -/
theorem coverReflect_list_prod (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (l : List (ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)))
    (hl : ∀ x ∈ l, x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ))) :
    coverReflect g J l.prod = (l.map (coverReflect g J)).prod :=
  reverse_mapSemilinear_list_prod _ l hl

/-- **The reflection commutes with the diagonal maps of matching weights**: if
`w (g q, β) = conj (w' q)`, then `w ∘ Θ = Θ ∘ w'`. -/
theorem map_coverScale_coverReflect (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    {w w' : CoverGen n s → ℂ} (hw : ∀ q β, w (coverReflGen g q β) = star (w' q))
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    map (coverScale w) (coverReflect g J x) = coverReflect g J (map (coverScale w') x) := by
  have hgen : (coverScale w).comp (coverReflection g J) =
      (coverReflection g J).comp (coverScale w') := by
    refine Finsupp.lhom_ext fun q a ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coverReflection_single, coverScale_single,
      coverReflection_single, map_smul, star_mul', mul_smul]
    congr 1
    rw [coverReflImage, map_neg, map_sum, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, coverScale_single, one_mul, hw, smul_comm, Finsupp.smul_single_one]
  have h : (map (coverScale w)).toRingHom.comp (mapSemilinear (coverReflection g J)) =
      (mapSemilinear (coverReflection g J)).comp (map (coverScale w')).toRingHom := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, mapSemilinear_ι, map_apply_ι]
      exact congrArg (ι ℂ) (LinearMap.congr_fun hgen m)
  rw [coverReflect_apply, coverReflect_apply, map_reverse]
  exact congrArg CliffordAlgebra.reverse (RingHom.congr_fun h x)

/-! ### The reflection of the observables -/

/-- **The reflection of an observable of the cover** by `g` ([QED3] `eq:reg-grassmann-reflection`
on the cover; the copies `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030):
`(Θ_g F)(Â) = Θ(F(g* Â))`, `g* Â` the oriented pullback (`fieldPull`); it reads `Â` on `g B` when
`F` reads it on `B`. Antilinear. -/
def obsReflect (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) →ₛₗ[starRingEnd ℂ]
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) where
  toFun F Â := coverReflect g J (F (fieldPull g 1 Â))
  map_add' _ _ := funext fun _ ↦ map_add (coverReflect g J) _ _
  map_smul' a _ := funext fun _ ↦ map_smulₛₗ (coverReflect g J) a _

theorem obsReflect_apply (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    obsReflect g J F Â = coverReflect g J (F (fieldPull g 1 Â)) :=
  rfl

omit [Fintype s] in
theorem measurable_fieldPull {k : ℕ} (g : AffineSignedPerm (Fin (n + 1))) :
    Measurable (fieldPull (R := ℝ) g k :
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → ℝ) → _) :=
  measurable_pi_iff.2 fun c ↦ by
    simp only [fieldPull_apply]
    exact (measurable_pi_apply _).const_mul _

omit [Fintype s] in
/-- **The sites of the image of a box are the images of its sites.** -/
theorem smul_mem_boxSites (g : AffineSignedPerm (Fin (n + 1))) {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {x : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s} (hx : x ∈ boxSites (cube y ρ)) :
    ((g • x.1.1, g.right * x.1.2), x.2) ∈ boxSites (s := s) (cube (g • y) ρ) := by
  change cube (intVec (g • x.1.1)) (1 / 2) ⊆ cube (g • y) ρ
  have h : intVec (g • x.1.1) = g • intVec x.1.1 := (smul_intCast g x.1.1).symm
  rw [h, ← smul_cube_eq]
  exact (Set.smul_set_mono hx).trans (smul_cube_subset g y ρ)

omit [Fintype s] in
/-- **The charge weights of the reflected generators are the conjugate pulled-back weights**:
`w_λ(g q, β) = conj w_{g* λ}(q)`, the reflection exchanging `ψ` and `ψ̄`. -/
theorem chargeWeight_coverReflGen (r : ℝ) (g : AffineSignedPerm (Fin (n + 1)))
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) (q : CoverGen n s) (β : s) :
    chargeWeight r l (coverReflGen g q β) = star (chargeWeight r (fieldPull g 0 l) q) := by
  have hs (i : Fin 2) : (![1, -1] i.rev : ℝ) = -![1, -1] i := by
    fin_cases i <;> simp
  rw [chargeWeight, chargeWeight, fieldPull_vertexEquiv, coverReflGen, ofLex_toLex]
  simp only [hs, neg_mul, AddCircle.coe_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The coefficients of a reflected element of finitely many generators**:
`a_Φ(Θ x) = ∑_{Ψ ⊆ S} conj a_Ψ(x) · a_Φ(Θ Ψ)`. -/
theorem coverCoeff_coverReflect_eq_sum (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    {S : Finset (CoverGen n s)} {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hx : ∀ Ψ, ¬ Ψ ⊆ S → coverCoeff Ψ x = 0) (Φ : Finset (CoverGen n s)) :
    coverCoeff Φ (coverReflect g J x) = ∑ Ψ ∈ S.powerset, star (coverCoeff Ψ x) *
      coverCoeff Φ (coverReflect g J
        ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)) := by
  conv_lhs => rw [eq_sum_coverCoeff_smul hx]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun Ψ _ ↦ ?_
  rw [map_smulₛₗ, map_smul, smul_eq_mul, starRingEnd_apply]

/-- **The reflection of an element of finitely many generators has bounded coefficients**:
`|a_Φ(Θ x)| ≤ K sup_Ψ |a_Ψ(x)|`, with `K` depending only on the generators `S`. -/
theorem exists_norm_coverCoeff_coverReflect_le (g : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (S : Finset (CoverGen n s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) (M : ℝ),
      (∀ Ψ, ¬ Ψ ⊆ S → coverCoeff Ψ x = 0) → (∀ Ψ, ‖coverCoeff Ψ x‖ ≤ M) →
        ∀ Φ, ‖coverCoeff Φ (coverReflect g J x)‖ ≤ K * M := by
  set b : Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ) := Finsupp.basisSingleOne with hb
  refine ⟨∑ Ψ ∈ S.powerset, ∑ Φ' ∈ (b.ExteriorAlgebra.repr
      (coverReflect g J (b.ExteriorAlgebra Ψ))).support,
      ‖b.ExteriorAlgebra.repr (coverReflect g J (b.ExteriorAlgebra Ψ)) Φ'‖,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun x M hx hM Φ ↦ ?_⟩
  rw [coverCoeff_coverReflect_eq_sum g J hx Φ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Ψ _ ↦ ?_)
  have ht : ‖coverCoeff Φ (coverReflect g J (b.ExteriorAlgebra Ψ))‖ ≤
      ∑ Φ' ∈ (b.ExteriorAlgebra.repr (coverReflect g J (b.ExteriorAlgebra Ψ))).support,
        ‖b.ExteriorAlgebra.repr (coverReflect g J (b.ExteriorAlgebra Ψ)) Φ'‖ :=
    Finsupp.norm_apply_le_sum_norm
      (b.ExteriorAlgebra.repr (coverReflect g J (b.ExteriorAlgebra Ψ))) Φ
  rw [norm_mul, norm_star, mul_comm _ M]
  exact mul_le_mul (hM Ψ) ht (norm_nonneg _) ((norm_nonneg _).trans (hM ∅))

/-- **The reflection moves the support**: if the coefficients of `x` vanish on the monomials with
a site off `𝒳(B)`, and `g` carries `𝒳(B)` into `𝒳(B')`, those of `Θ x` vanish on the monomials
with a site off `𝒳(B')`. -/
theorem coverCoeff_coverReflect_eq_zero (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    {B B' : Set (Fin (n + 1) → ℝ)}
    (hB : ∀ x ∈ boxSites (s := s) B, ((g • x.1.1, g.right * x.1.2), x.2) ∈ boxSites (s := s) B')
    {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hx : ∀ Ψ, (∃ q ∈ Ψ, (ofLex q).1 ∉ boxSites B) → coverCoeff Ψ x = 0)
    {Φ : Finset (CoverGen n s)} (hΦ : ∃ q ∈ Φ, (ofLex q).1 ∉ boxSites B') :
    coverCoeff Φ (coverReflect g J x) = 0 := by
  classical
  obtain ⟨q₀, hq₀, hq₀'⟩ := hΦ
  have hfix : map (coverScale fun q ↦ if ((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2),
      (ofLex q).1.2) ∈ boxSites (s := s) B' then 1 else 0) x = x := by
    refine ext_coverCoeff fun Ψ ↦ ?_
    rw [coverCoeff_map_coverScale_ite]
    split_ifs with hΨ
    · rfl
    · simp only [not_forall] at hΨ
      obtain ⟨q, hq, hq'⟩ := hΨ
      exact (hx Ψ ⟨q, hq, fun hm ↦ hq' (hB _ hm)⟩).symm
  have hw (q : CoverGen n s) (β : s) :
      (if (ofLex (coverReflGen g q β)).1 ∈ boxSites (s := s) B' then (1 : ℂ) else 0) =
      star (if ((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), (ofLex q).1.2) ∈
        boxSites (s := s) B' then (1 : ℂ) else 0) := by
    by_cases hq : ((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), (ofLex q).1.2) ∈
        boxSites (s := s) B'
    · have hq' : (ofLex (coverReflGen g q β)).1 ∈ boxSites (s := s) B' := hq
      simp only [hq, hq', ↓reduceIte, star_one]
    · have hq' : (ofLex (coverReflGen g q β)).1 ∉ boxSites (s := s) B' := hq
      simp only [hq, hq', ↓reduceIte, star_zero]
  rw [← hfix, ← map_coverScale_coverReflect g J
    (w := fun q ↦ if (ofLex q).1 ∈ boxSites (s := s) B' then 1 else 0) hw,
    coverCoeff_map_coverScale_ite,
    ite_eq_right fun h ↦ hq₀' (h q₀ hq₀)]

/-- **The reflection carries the gauge relation of the pulled-back gauge to that of the gauge**:
if `a_Ψ(x) e^{iq⟨g* λ, 𝔮(Ψ)⟩} = a_Ψ(x')` for all `Ψ`, then
`a_Φ(Θ x) e^{iq⟨λ, 𝔮(Φ)⟩} = a_Φ(Θ x')` for all `Φ`. -/
theorem coverCoeff_coverReflect_mul_toCircle (g : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) {r : ℝ} (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    {x x' : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (h : ∀ Ψ, coverCoeff Ψ x *
      (AddCircle.toCircle (chargePairing (fieldPull g 0 l) Ψ : AddCircle r) : ℂ) =
        coverCoeff Ψ x') (Φ : Finset (CoverGen n s)) :
    coverCoeff Φ (coverReflect g J x) *
      (AddCircle.toCircle (chargePairing l Φ : AddCircle r) : ℂ) =
        coverCoeff Φ (coverReflect g J x') := by
  have hfix : map (coverScale (chargeWeight r (fieldPull g 0 l))) x = x' := by
    refine ext_coverCoeff fun Ψ ↦ ?_
    rw [coverCoeff_map_coverScale, prod_chargeWeight, mul_comm]
    exact h Ψ
  rw [← hfix, ← map_coverScale_coverReflect g J (chargeWeight_coverReflGen r g l),
    coverCoeff_map_coverScale, prod_chargeWeight, mul_comm]

/-- **The local observables are covariant under the reflections** ([QED3, §subsec:slab-local],
QED3.tex 31a47c5 L1470–1497; the copies of L2025–2030): `Θ_g 𝒢(B) ⊆ 𝒢(g B)` for every affine
signed permutation `g` and spin matrix `J`; locality, support, measurability, gauge invariance
([QED3, eq:slab-box-gauge]) and growth ([QED3, eq:slab-box-growth], with the same `ε`). -/
theorem obsReflect_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    obsReflect g J G ∈ boxObs s r (g • y) ρ := by
  obtain ⟨S, -, h0⟩ := exists_finset_coverCoeff_eq_zero hG
  obtain ⟨K, hK, hKb⟩ := exists_norm_coverCoeff_coverReflect_le g J S
  obtain ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩ := hG
  have hsum (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
      ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1
        (fieldPull g 1 Â) σ ^ 2 = ∑ᶠ σ ∈ cellsIn (cube (g • y) ρ) (1 + 1),
          coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 := by
    rw [coboundary_fieldPull, ← image_cellEquiv_cellsIn_cube g y ρ (1 + 1),
      finsum_mem_image (AffineSignedPerm.cellEquiv g (1 + 1)).injective.injOn]
    refine finsum_mem_congr rfl fun σ _ ↦ ?_
    rw [fieldPull_apply, mul_pow, sq (orientation (R := ℝ) _ _ _), orientation_mul_orientation,
      one_mul]
  refine ⟨fun Â Â' h ↦ ?_, fun Â Φ h ↦ ?_, fun Φ ↦ ?_, fun l Â Φ ↦ ?_, K * C, ε,
    mul_nonneg hK hC, hε, fun Â Φ ↦ ?_⟩
  · rw [obsReflect_apply, obsReflect_apply]
    refine congrArg (coverReflect g J) (hl _ _ fun b hb ↦ ?_)
    rw [fieldPull_apply, fieldPull_apply, h _ (by
      rw [← image_cellEquiv_cellsIn_cube]
      exact ⟨b, hb, rfl⟩)]
  · exact coverCoeff_coverReflect_eq_zero g J (fun x hx ↦ smul_mem_boxSites g hx) (hs _) h
  · have h (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
        coverCoeff Φ (obsReflect g J G Â) = ∑ Ψ ∈ S.powerset,
          star (coverCoeff Ψ (G (fieldPull g 1 Â))) * coverCoeff Φ (coverReflect g J
            ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)) :=
      coverCoeff_coverReflect_eq_sum g J (h0 _) Φ
    simp only [h]
    exact Finset.measurable_sum _ fun Ψ _ ↦
      (continuous_star.measurable.comp ((hm Ψ).comp (measurable_fieldPull g))).mul_const _
  · have hpull : fieldPull g 1 (Â - coboundary (fun i ↦ Pi.single i 1) 0 l) =
        fieldPull g 1 Â - coboundary (fun i ↦ Pi.single i 1) 0 (fieldPull g 0 l) := by
      rw [coboundary_fieldPull]
      exact map_sub (pullback _ _ _ _ 1) _ _
    rw [obsReflect_apply, obsReflect_apply]
    refine coverCoeff_coverReflect_mul_toCircle g J l (fun Ψ ↦ ?_) Φ
    rw [hpull]
    exact hg _ _ Ψ
  · rw [obsReflect_apply, ← hsum Â, mul_assoc]
    exact hKb _ _ (h0 _) (hb _) Φ

/-- **The even local observables are covariant under the reflections**:
`Θ_g 𝒢^{ev}(B) ⊆ 𝒢^{ev}(g B)`. -/
theorem obsReflect_mem_boxObsEven {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y ρ)
    (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    obsReflect g J G ∈ boxObsEven s r (g • y) ρ :=
  ⟨obsReflect_mem_boxObs hG.1 g J, Submodule.mem_pi.2 fun _ _ ↦
    coverReflect_mem_even g J ((Submodule.mem_pi.1 hG.2) _ (Set.mem_univ _))⟩

variable (s) in
/-- **The admissible products are covariant under the reflections** ([QED3,
eq:slab-admissible-product], QED3.tex 31a47c5 L1552–1565, at `𝒜(U) = 𝒜_⊥(U)` of the source;
the copies of L2025–2030): `Θ_g 𝒜(U) ⊆ 𝒜(g U)`. A product `Φ(dÂ) ∏_j G_j(Â)` goes to the
product of the reflected boxes `g B_j`, the reflections `Θ_g G_j ∈ 𝒢^{ev}(g B_j)` and
`conj Φ(g* ·)`, a function of the curvature at the reflected plaquettes. -/
theorem admissible_le_comap_obsReflect (r : ℝ) (U : Set (Fin (n + 1) → ℝ))
    (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    admissible s r ⊥ U ≤ (admissible s r ⊥ (g • U)).comap (obsReflect g J) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, hb, rfl⟩
  refine Submodule.subset_span ⟨k, fun j ↦ g • y j, ρ, fun j ↦ obsReflect g J (G j),
    fun F ↦ star (Φ (fieldPull g (1 + 1) F)), P.image (AffineSignedPerm.cellEquiv g (1 + 1)),
    fun j ↦ ?_, ?_,
    fun j ↦ obsReflect_mem_boxObsEven (hG j) g J, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← smul_cube_eq]
    exact Set.smul_set_mono (hBU j)
  · rw [embedsDisjointly_bot_iff] at hE ⊢
    intro j j' hjj'
    rw [← smul_cube_eq, ← smul_cube_eq]
    exact Set.disjoint_smul_set.2 (hE hjj')
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hσ
    exact (cellSet_cellEquiv_subset_smul g σ₀).trans (Set.smul_set_mono (hP σ₀ hσ₀))
  · intro F F' h
    refine congrArg star (hΦ _ _ fun σ hσ ↦ ?_)
    rw [fieldPull_apply, fieldPull_apply, h _ (Finset.mem_image_of_mem _ hσ)]
  · exact continuous_star.measurable.comp (hm.comp (measurable_fieldPull g))
  · obtain ⟨K, hK⟩ := hb
    exact ⟨K, fun F ↦ by rw [norm_star]; exact hK _⟩
  · funext Â
    rw [obsReflect_apply, map_smulₛₗ, coverReflect_list_prod g J _ fun x hx ↦ ?_,
      List.map_ofFn, starRingEnd_apply, coboundary_fieldPull]
    · rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact (Submodule.mem_pi.1 (hG j).2) _ (Set.mem_univ _)

/-- **The admissible products are covariant under the reflections** ([QED3, §subsec:slab-local];
the copies `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030): `F ∈ 𝒜(U) ⇒ Θ_g F ∈ 𝒜(g U)`. -/
theorem obsReflect_mem_admissible {r : ℝ} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r ⊥ U)
    (g : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    obsReflect g J F ∈ admissible s r ⊥ (g • U) :=
  admissible_le_comap_obsReflect s r U g J hF

omit [Fintype s] in
variable (s) in
/-- **The admissible products grow with the set**: `U ⊆ U' ⇒ 𝒜_Γ(U) ⊆ 𝒜_Γ(U')`. -/
theorem admissible_mono (r : ℝ) (Γ : AddSubgroup (Fin (n + 1) → ℤ))
    {U U' : Set (Fin (n + 1) → ℝ)} (h : U ⊆ U') : admissible s r Γ U ≤ admissible s r Γ U' :=
  Submodule.span_mono fun _ ⟨k, y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, hb, hF⟩ ↦
    ⟨k, y, ρ, G, Φ, P, fun j ↦ (hBU j).trans h, hE, hG, fun σ hσ ↦ (hP σ hσ).trans h, hΦ, hm,
      hb, hF⟩

/-- **The reflection of an admissible product of a cell is admissible in the image cell**: if `g`
maps `U` into `U'` (a wall element maps an open cell into an open cell,
`IsWallElement.mapsTo_realCell`), `F ∈ 𝒜(U) ⇒ Θ_g F ∈ 𝒜(U')`. -/
theorem obsReflect_mem_admissible_of_mapsTo {r : ℝ} {U U' : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r ⊥ U)
    {g : AffineSignedPerm (Fin (n + 1))} (hg : MapsTo (g • ·) U U') (J : Matrix s s ℂ) :
    obsReflect g J F ∈ admissible s r ⊥ U' :=
  admissible_mono s r ⊥ hg.image_subset (obsReflect_mem_admissible hF g J)

end Coeff

/-! ### The evaluation on a quotient -/

section Quot

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
  (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {g : AffineSignedPerm (Fin (n + 1))}

omit [Fintype s] in
theorem dirs_eq_of_right_eq (hR : g.right = θ.signedPerm) : dirs g = θ.dirs := by
  change SignedPerm.dirs g.right = θ.dirs
  rw [hR]
  rfl

omit [Fintype s] in
theorem signs_eq_of_right_eq (hR : g.right = θ.signedPerm) : signs g = θ.sign := by
  funext i
  change SignedPerm.signs g.right i = θ.sign i
  rw [hR]
  exact θ.sign_dirs i

omit [Fintype s] in
/-- **The quotient intertwines the cell actions**: if `p ∘ g = θ ∘ p` and the linear part of `g`
is that of `θ`, then `p (g c) = θ (p c)` on cells. -/
theorem cellMap_cellEquiv (hp : ∀ v, p (g • v) = θ.toFun (p v)) (hR : g.right = θ.signedPerm)
    {k : ℕ} (c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :
    (⟨p (AffineSignedPerm.cellEquiv g k c).site, (AffineSignedPerm.cellEquiv g k c).dirs⟩ :
      CubicalCell X (Fin (n + 1)) k) =
      θ.cellMap ⟨p c.site, c.dirs⟩ := by
  rw [AffineSignedPerm.cellEquiv_apply]
  refine CubicalCell.ext ?_ ?_
  · rw [LatticeReflection.cellMap_site, map_sub, hp, cornerShift, map_sum,
      dirs_eq_of_right_eq p θ hR, signs_eq_of_right_eq p θ hR]
  · simp only [dirs_eq_of_right_eq p θ hR]
    rfl

variable [Fintype X]

omit [Fintype s] [Fintype X] in
/-- **The pullback of a lift is a lift of the reflected configuration**: if `Â` lifts `c`, then
`g* Â` lifts `θ c` (`p ∘ g = θ ∘ p`). -/
theorem isLiftOn_fieldPull (hp : ∀ v, p (g • v) = θ.toFun (p v)) (hR : g.right = θ.signedPerm)
    {r : ℝ} {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ} (hÂ : IsLiftOn p c univ univ Â) :
    IsLiftOn p (reflect θ r 1 c) univ univ (fieldPull g 1 Â) := by
  refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
  · rw [phase_reflect, ← cellMap_cellEquiv p θ hp hR, ← hÂ.1 _ (mem_univ _), fieldPull_apply,
      dirs_eq_of_right_eq p θ hR, signs_eq_of_right_eq p θ hR, ← θ.intCast_orientation,
      ← zsmul_eq_mul]
    exact AddCircle.coe_zsmul (p := r)
  · rw [coboundary_fieldPull, fieldPull_apply, hÂ.2 _ (mem_univ _), fieldStrength_reflect,
      θ.pullback_eq, ← cellMap_cellEquiv p θ hp hR, dirs_eq_of_right_eq p θ hR,
      signs_eq_of_right_eq p θ hR]

variable [DecidableEq X] [DecidableEq s]

/-- **The quotient intertwines the reflections of the Grassmann algebras**: `ι_p Θ_g = Θ_θ ι_p`
for `p ∘ g = θ ∘ p` with the linear part of `θ`. -/
theorem coverQuot_coverReflect (hp : ∀ v, p (g • v) = θ.toFun (p v))
    (hR : g.right = θ.signedPerm) (J : Matrix s s ℂ) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverQuot p (coverReflect g J x) = CliffordAlgebra.reverse
      (mapSemilinear (grassmannReflection (chamberReflect θ) J) (coverQuot p x)) := by
  set Q : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
    (Finsupp.linearEquivFunOnFinite ℂ ℂ _).toLinearMap ∘ₗ Finsupp.lmapDomain ℂ ℂ
      fun q : CoverGen n s ↦ toLex (((p (ofLex q).1.1.1, (ofLex q).1.1.2), (ofLex q).1.2),
        (ofLex q).2) with hQ
  have hQs (q : CoverGen n s) (a : ℂ) : Q (Finsupp.single q a) =
      Pi.single (toLex (((p (ofLex q).1.1.1, (ofLex q).1.1.2), (ofLex q).1.2), (ofLex q).2)) a := by
    rw [hQ, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      LinearEquiv.coe_coe, Finsupp.linearEquivFunOnFinite_single]
  have hgen : Q.comp (coverReflection g J) =
      (grassmannReflection (chamberReflect θ) J).comp Q := by
    refine Finsupp.lhom_ext fun q a ↦ ?_
    obtain ⟨⟨⟨⟨v, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective q
    have hsingle : (Pi.single (toLex (((p v, σ), α), i)) a :
        ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) =
          a • Pi.single (toLex (((p v, σ), α), i)) 1 := by
      funext j
      simp [Pi.single_apply]
    have hrefl : Q (coverReflImage g J (toLex (((v, σ), α), i))) =
        reflImage (chamberReflect θ) J (toLex (((p v, σ), α), i)) := by
      fin_cases i
      · simp only [coverReflImage, map_neg, map_sum, map_smul, hQs, coverReflGen, ofLex_toLex,
          reflImage, chamberReflect, ← hp, ← hR, fieldPsiBar]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun β _ ↦ by
          funext j
          simp [Pi.single_apply])
      · simp only [coverReflImage, map_neg, map_sum, map_smul, hQs, coverReflGen, ofLex_toLex,
          reflImage, chamberReflect, ← hp, ← hR, fieldPsi]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun β _ ↦ by
          funext j
          simp [Pi.single_apply])
    have hQs' : Q (Finsupp.single (toLex (((v, σ), α), i)) a) =
        Pi.single (toLex (((p v, σ), α), i)) a := hQs _ _
    change Q (coverReflection g J (Finsupp.single (toLex (((v, σ), α), i)) a)) =
      grassmannReflection (chamberReflect θ) J (Q (Finsupp.single (toLex (((v, σ), α), i)) a))
    rw [coverReflection_single, map_smul, hrefl, hQs', hsingle, map_smulₛₗ,
      grassmannReflection_single, starRingEnd_apply]
  have h : (coverQuot p).toRingHom.comp (mapSemilinear (coverReflection g J)) =
      (mapSemilinear (grassmannReflection (chamberReflect θ) J)).comp (coverQuot p).toRingHom := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, mapSemilinear_ι]
      rw [coverQuot, map_apply_ι, map_apply_ι, mapSemilinear_ι]
      exact congrArg (ι ℂ) (DFunLike.congr_fun hgen m)
  have e (y : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
      coverQuot p (CliffordAlgebra.reverse y) = CliffordAlgebra.reverse (coverQuot p y) :=
    map_reverse _ y
  rw [coverReflect_apply, e]
  exact congrArg CliffordAlgebra.reverse (RingHom.congr_fun h x)

/-- **The evaluation on a quotient intertwines the reflections** ([QED3, §subsec:slab-local],
`eq:reg-grassmann-reflection`; the copies `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030): for
`F ∈ 𝒜(U)`, `p : ℤⁿ⁺¹ → X` and a lattice reflection `θ` of `X` with `p ∘ g = θ ∘ p` and the
linear part of `g`, the evaluation of `Θ_g F` at `c` is the Grassmann reflection of the
evaluation of `F` at the reflected configuration `θ c`. -/
theorem quotRead_obsReflect [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (hp : ∀ v, p (g • v) = θ.toFun (p v)) (hR : g.right = θ.signedPerm) {r : ℝ} (hr : r ≠ 0)
    {U : Set (Fin (n + 1) → ℝ)} {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r ⊥ U) (J : Matrix s s ℂ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (obsReflect g J F) c = CliffordAlgebra.reverse
      (mapSemilinear (grassmannReflection (chamberReflect θ) J)
        (quotRead p r F (reflect θ r 1 c))) := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c
  rw [quotRead_eq_of_isLiftOn hr (obsReflect_mem_admissible hF g J) p hÂ,
    quotRead_eq_of_isLiftOn hr hF p (isLiftOn_fieldPull p θ hp hR hÂ), obsReflect_apply,
    coverQuot_coverReflect p θ hp hR]

/-- **The reflected copy of an evaluated admissible product is the evaluation of the reflected
product** (the copy `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030 is `ι_p` of an element of
`𝒜(g Q_κ)`): if `G = ι_p F` with `F ∈ 𝒜(U)`, then `θ.reflectAut G = ι_p (Θ_g F)`,
`J = γ_{m̂}`, for `p ∘ g = θ ∘ p` with the linear part of `g`. -/
theorem coe_reflectAut_eq_quotRead_obsReflect
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (hp : ∀ v, p (g • v) = θ.toFun (p v)) (hR : g.right = θ.signedPerm) {r : ℝ} (hr : r ≠ 0)
    {U : Set (Fin (n + 1) → ℝ)} {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r ⊥ U)
    {m : Fin (n + 1) → ℤ} {γ : Fin (n + 1) → Matrix s s ℂ} (hm : m ⬝ᵥ m ∣ 2)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {G : ConfigEven s p r}
    (hG : ∀ c, (G c : ExteriorAlgebra ℂ _) = quotRead p r F c)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (θ.reflectAut hm hγ hγγ G c : ExteriorAlgebra ℂ _) =
      quotRead p r (obsReflect g (spinMatrix γ (unitNormal m)) F) c := by
  rw [quotRead_obsReflect p θ hp hR hr hF, ← hG]
  rfl

end Quot

/-! ### The cover reflection of a diagonal mirror -/

section Diagonal

variable {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)}

omit [Fintype s] in
open Classical in
/-- **The cover reflection of a diagonal mirror** (the witness of the hypotheses of
`quotRead_obsReflect` at the diagonal mirrors `x_τ - x_σ = k` of [QED3] `eq:reg-mirrors`, the
mirrors of the frame `(x₁ - x₂, x₁ + x₂, x₃)` of QED3.tex 31a47c5 L2015–2030):
`g v = v ∘ (τ σ) + k (e_τ - e_σ)` covers the reflection `θ` of `ℤⁿ⁺¹ ⧸ Γ`, `p ∘ g = θ ∘ p`; its
linear part is that of `θ` by definition (`rfl`). -/
theorem mk'_smul_ofIsometry_swap_eq_diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (v : Fin (n + 1) → ℤ) :
    QuotientAddGroup.mk' Γ (ofIsometry (Equiv.swap τ σ) 1
        (k • (Pi.single τ 1 - Pi.single σ 1)) • v) =
      (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun
        (QuotientAddGroup.mk' Γ v) := by
  change _ = LatticeGauge.diagRefl τ σ k _ (QuotientAddGroup.mk' Γ v)
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, LatticeGauge.diagRefl_mk,
    ofIsometry_smul, isometry_apply]
  refine congrArg _ (funext fun i ↦ ?_)
  simp [signedPerm_apply, Equiv.symm_swap]

omit [Fintype s] in
open Classical in
/-- **The cover reflection of a diagonal mirror exists** (`mk'_smul_ofIsometry_swap_eq_diagonalOf`
with its linear part). -/
theorem exists_affineSignedPerm_diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) :
    ∃ g : AffineSignedPerm (Fin (n + 1)),
      (∀ v, QuotientAddGroup.mk' Γ (g • v) =
        (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun
          (QuotientAddGroup.mk' Γ v)) ∧
      g.right = (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.signedPerm :=
  ⟨_, mk'_smul_ofIsometry_swap_eq_diagonalOf hτσ m hmem hdvd k, rfl⟩

end Diagonal

end AbelianGauge
