/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleProduct
public import GibbsMeasure.Model.AbelianGauge.LocalInsertion
public import GibbsMeasure.Model.AbelianGauge.Symmetry

/-!
# Translation covariance of the admissible products

The lattice translations `v ∈ ℤⁿ⁺¹` of the covering lattice act on the observables of the cover
([QED3, §subsec:slab-local]): `(τ_v F)(Â) = T_v F(Â ∘ τ_v)` (`obsTranslate`), where
`(Â ∘ τ_v)(b) = Â(b + v)` and `T_v` (`coverShift`) moves the generators
`ψ_{(x, σ, α)} ↦ ψ_{(x + v, σ, α)}` (`coverGenShift`). A translate of `F` reads the potential
on `B + v` when `F` reads it on `B`.

* `ExteriorAlgebra.exists_map_basis_eq_zsmul`, `ExteriorAlgebra.repr_map_of_basis`: a map sending
  basis vectors to basis vectors along an injection sends an ordered monomial to `±` the ordered
  monomial of the image, and moves the coefficients with that sign (no finiteness of the
  generators); so `coverCoeff (T_v x)` is `±` the coefficient of `x` at the translated monomial
  (`exists_coverCoeff_coverShift`).
* Geometry of the translates: `cube_add`, `cellSet_translate`, `cellsIn_image_add`,
  `Embeds.image_add`, `EmbedsDisjointly.image_add`, `mem_boxSites_coverGenShift`.
* **The local observables are covariant**: `τ_v 𝒢(B) ⊆ 𝒢(B + v)` and
  `τ_v 𝒢^{ev}(B) ⊆ 𝒢^{ev}(B + v)` (`obsTranslate_mem_boxObs`, `obsTranslate_mem_boxObsEven`;
  locality, support, measurability, gauge invariance [QED3, eq:slab-box-gauge] and growth
  [QED3, eq:slab-box-growth] with the same constants).
* **The admissible products are covariant**: `τ_v 𝒜_Γ(U) ⊆ 𝒜_Γ(U + v)`
  (`obsTranslate_mem_admissible`), onto: `τ_v 𝒜_Γ(U) = 𝒜_Γ(U + v)`
  (`map_obsTranslate_admissible`; `τ_w τ_v = τ_{v + w}`, `τ_0 = 1`).
* **The evaluation on a quotient commutes with the translations**
  (`quotRead_obsTranslate`): on `p : ℤⁿ⁺¹ → X`, the evaluation of `τ_v F` at `c` is the
  translate by `p v` of the evaluation of `F` at the translated configuration,
  `ι_p(τ_v F)(c) = T_{p v} ι_p F(τ_{p v}^* c)` (`siteRelabel (siteShift (p v))`,
  `pullbackConfig (LatticeIsometry.translate _ (p v))`: the carrier's translation of the
  insertions, `MirrorChessboard.shiftFun`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), §`subsec:slab-local`,
  `eq:slab-box-growth`, `eq:slab-box-gauge`, `eq:slab-admissible-product`.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory CubicalCochain CubicalCell Set

open scoped Pointwise

namespace ExteriorAlgebra

variable {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [LinearOrder I] [LinearOrder J]

/-- **A map sending the basis vectors to basis vectors along an injection maps an ordered
monomial to a signed ordered monomial**: if `f (b i) = b' (g i)`, then
`map f e_S = ± e'_{g S}`. -/
theorem exists_map_basis_eq_zsmul (b : Basis I R M) (b' : Basis J R N) {g : I ↪ J}
    {f : M →ₗ[R] N} (hf : ∀ i, f (b i) = b' (g i)) (S : Finset I) :
    ∃ u : ℤˣ, map f (b.ExteriorAlgebra S) = (u : ℤ) • b'.ExteriorAlgebra (S.map g) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp [basis_empty]⟩
  | insert k S hk ih =>
    obtain ⟨u, hu⟩ := ih
    have hdisj : Disjoint ({k} : Finset I) S := Finset.disjoint_singleton_left.2 hk
    have hdisj' : Disjoint ({g k} : Finset J) (S.map g) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_map]
      rintro ⟨k', hk', h⟩
      exact hk (g.injective h ▸ hk')
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤˣ, b.ExteriorAlgebra {k} * b.ExteriorAlgebra S =
        s₁ • b.ExteriorAlgebra (({k} : Finset I).disjUnion S hdisj) :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) hdisj⟩
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℤˣ, b'.ExteriorAlgebra {g k} * b'.ExteriorAlgebra (S.map g) =
        s₂ • b'.ExteriorAlgebra (({g k} : Finset J).disjUnion (S.map g) hdisj') :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({g k} : Finset J).card = _))
        (Set.powersetCard.ofCard (rfl : (S.map g).card = _)) hdisj'⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hs₁ hs₂
    have hins : (insert k S).map g = insert (g k) (S.map g) := by simp [Finset.map_insert]
    have hs₁' : b.ExteriorAlgebra (insert k S) =
        (s₁ : ℤ) • (b.ExteriorAlgebra {k} * b.ExteriorAlgebra S) := by
      rw [hs₁, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul]
    refine ⟨s₁ * u * s₂, ?_⟩
    rw [hs₁', map_zsmul, map_mul, hu, ← ι_eq_basis_singleton b k, map_apply_ι, hf k,
      ι_eq_basis_singleton b' (g k), mul_smul_comm, hs₂, Units.smul_def, hins, Units.val_mul,
      Units.val_mul, mul_smul, mul_smul]

/-- **Coefficients along a map of the basis vectors to basis vectors**: if
`map f e_S = u e'_{g S}`, the coefficient of `map f x` at `g S` is `u` times the coefficient of
`x` at `S`. -/
theorem repr_map_of_basis (b : Basis I R M) (b' : Basis J R N) {g : I ↪ J} {f : M →ₗ[R] N}
    (hf : ∀ i, f (b i) = b' (g i)) {S : Finset I} {u : ℤˣ}
    (hu : map f (b.ExteriorAlgebra S) = (u : ℤ) • b'.ExteriorAlgebra (S.map g))
    (x : ExteriorAlgebra R M) :
    b'.ExteriorAlgebra.repr (map f x) (S.map g) = (u : ℤ) • b.ExteriorAlgebra.repr x S := by
  have h : (Finsupp.lapply (S.map g)).comp
      (b'.ExteriorAlgebra.repr.toLinearMap.comp (map f).toLinearMap) =
      ((u : ℤ) : R) • (Finsupp.lapply S).comp b.ExteriorAlgebra.repr.toLinearMap := by
    refine b.ExteriorAlgebra.ext fun T ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, LinearMap.smul_apply, Module.Basis.repr_self, Finsupp.lapply_apply]
    by_cases hT : T = S
    · subst hT
      rw [hu, map_zsmul, Module.Basis.repr_self]
      simp [zsmul_eq_mul]
    · obtain ⟨w, hw⟩ := exists_map_basis_eq_zsmul b b' hf T
      have hne : T.map g ≠ S.map g := fun h ↦ hT (Finset.map_inj.1 h)
      rw [hw, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hT)]
      simp
  simpa [zsmul_eq_mul] using LinearMap.congr_fun h x

end ExteriorAlgebra

namespace CubicalCochain

variable {ι : Type*}

/-- **A translated cube is the cube about the translated centre.** -/
theorem cube_add (z w : ι → ℝ) (ρ : ℝ) : cube (z + w) ρ = (· + w) '' cube z ρ := by
  ext x
  rw [Set.image_add_right]
  change (∀ i, |x i - (z i + w i)| ≤ ρ) ↔ ∀ i, |(x i + -w i) - z i| ≤ ρ
  refine forall_congr' fun i ↦ ?_
  rw [show x i - (z i + w i) = x i + -w i - z i by ring]

theorem intVec_add (v w : ι → ℤ) : intVec (v + w) = intVec v + intVec w :=
  funext fun i ↦ by simp [intVec]

theorem intVec_neg (v : ι → ℤ) : intVec (-v) = -intVec v :=
  funext fun i ↦ by simp [intVec]

/-- **The closed cube of a translated cell is the translated closed cube.** -/
theorem cellSet_translate {k : ℕ} (c : CubicalCell (ι → ℤ) ι k)
    (v : ι → ℤ) : cellSet (⟨c.site + v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k) =
      (· + intVec v) '' cellSet c := by
  ext x
  rw [Set.image_add_right]
  change (∀ i, (i ∈ (c.dirs : Finset ι) → (((c.site + v) i : ℤ) : ℝ) ≤ x i ∧
      x i ≤ ((c.site + v) i : ℤ) + 1) ∧ (i ∉ (c.dirs : Finset ι) → x i = ((c.site + v) i : ℤ))) ↔
    ∀ i, (i ∈ (c.dirs : Finset ι) → ((c.site i : ℤ) : ℝ) ≤ x i + -intVec v i ∧
      x i + -intVec v i ≤ (c.site i : ℤ) + 1) ∧
      (i ∉ (c.dirs : Finset ι) → x i + -intVec v i = (c.site i : ℤ))
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Int.cast_add, intVec]
  refine and_congr (imp_congr_right fun _ ↦ ?_) (imp_congr_right fun _ ↦ ?_)
  · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · constructor <;> intro h <;> linarith

/-- **The cells of a translated set are the translated cells.** -/
theorem cellsIn_image_add [Fintype ι] [DecidableEq ι] (S : Set (ι → ℝ)) (v : ι → ℤ) (k : ℕ) :
    cellsIn ((· + intVec v) '' S) k =
      (fun c : CubicalCell (ι → ℤ) ι k ↦ (⟨c.site + v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k)) ''
        cellsIn S k := by
  ext c
  constructor
  · intro hc
    refine ⟨⟨c.site - v, c.dirs⟩, ?_, CubicalCell.ext (sub_add_cancel _ _) rfl⟩
    have h := cellSet_translate (⟨c.site - v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k) v
    have hc' : cellSet (⟨c.site - v + v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k) ⊆
        (· + intVec v) '' S := by
      rw [sub_add_cancel]
      exact hc
    rw [h] at hc'
    exact (Set.image_subset_image_iff (add_left_injective (intVec v))).1 hc'
  · rintro ⟨c, hc, rfl⟩
    change cellSet _ ⊆ _
    rw [cellSet_translate]
    exact Set.image_mono hc

theorem image_add_add (S T : Set (ι → ℝ)) (w : ι → ℝ) :
    (· + w) '' S + T = (· + w) '' (S + T) := by
  ext x
  simp only [Set.mem_add, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, rfl⟩
    exact ⟨a + t, ⟨a, ha, t, ht, rfl⟩, add_right_comm a t w⟩
  · rintro ⟨_, ⟨a, ha, t, ht, rfl⟩, rfl⟩
    exact ⟨a + w, ⟨a, ha, rfl⟩, t, ht, add_right_comm a w t⟩

/-- **A translate of an embedded set embeds.** -/
theorem Embeds.image_add {Γ : AddSubgroup (ι → ℤ)} {S : Set (ι → ℝ)}
    (h : Embeds Γ S) (w : ι → ℝ) : Embeds Γ ((· + w) '' S) := by
  intro γ hγ h0
  rw [image_add_add, Set.image_comm (g' := (· + w)) (f' := (· + intVec γ))
    fun a ↦ add_right_comm a w (intVec γ)]
  exact (Set.disjoint_image_iff (add_left_injective w)).2 (h γ hγ h0)

/-- **Translates of a family embedding disjointly embed disjointly.** -/
theorem EmbedsDisjointly.image_add {Γ : AddSubgroup (ι → ℤ)} {κ : Type*}
    {B : κ → Set (ι → ℝ)} (h : EmbedsDisjointly Γ B) (w : ι → ℝ) :
    EmbedsDisjointly Γ fun j ↦ (· + w) '' B j := by
  refine ⟨fun j ↦ (h.1 j).image_add w, fun j j' γ hγ hne ↦ ?_⟩
  rw [Set.image_comm (g' := (· + w)) (f' := (· + intVec γ))
    fun a ↦ add_right_comm a w (intVec γ)]
  exact (Set.disjoint_image_iff (add_left_injective w)).2 (h.2 j j' γ hγ hne)

end CubicalCochain

namespace AbelianGauge

variable {n : ℕ} {s : Type*}

/-! ### The translations of the generators -/

/-- **The translation of the generators of the cover** by `v`:
`ψ_{(x, σ, α)} ↦ ψ_{(x + v, σ, α)}`, `ψ̄_{(x, σ, α)} ↦ ψ̄_{(x + v, σ, α)}`. -/
def coverGenShift (v : Fin (n + 1) → ℤ) : CoverGen n s ≃ CoverGen n s :=
  ofLex.trans ((((AffineSignedPerm.siteShift v).prodCongr (Equiv.refl s)).prodCongr
    (Equiv.refl (Fin 2))).trans toLex)

@[simp]
theorem ofLex_coverGenShift (v : Fin (n + 1) → ℤ) (g : CoverGen n s) :
    ofLex (coverGenShift v g) =
      ((((ofLex g).1.1.1 + v, (ofLex g).1.1.2), (ofLex g).1.2), (ofLex g).2) :=
  rfl

/-- **The translation of the Grassmann algebra of the cover** by `v` (`T_v`). -/
def coverShift (v : Fin (n + 1) → ℤ) :
    ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) :=
  ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ (coverGenShift v))

theorem map_map_coverGenShift_symm (v : Fin (n + 1) → ℤ) (Ψ : Finset (CoverGen n s)) :
    (Ψ.map (coverGenShift v).symm.toEmbedding).map (coverGenShift v).toEmbedding = Ψ := by
  ext g
  simp

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The coefficients of a translate** are, up to a sign, the coefficients at the translated
monomials: `a_Ψ(T_v x) = ± a_{Ψ - v}(x)`. -/
theorem exists_coverCoeff_coverShift (v : Fin (n + 1) → ℤ) (Ψ : Finset (CoverGen n s)) :
    ∃ u : ℤˣ, ∀ x, coverCoeff Ψ (coverShift v x) =
      (u : ℤ) • coverCoeff (Ψ.map (coverGenShift v).symm.toEmbedding) x := by
  obtain ⟨u, hu⟩ := ExteriorAlgebra.exists_map_basis_eq_zsmul
    (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _)
    (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _) (g := (coverGenShift v).toEmbedding)
    (f := Finsupp.lmapDomain ℂ ℂ (coverGenShift v)) (fun i ↦ by simp)
    (Ψ.map (coverGenShift v).symm.toEmbedding)
  refine ⟨u, fun x ↦ ?_⟩
  have h := ExteriorAlgebra.repr_map_of_basis _ _ (fun i ↦ by simp) hu x
  rw [map_map_coverGenShift_symm] at h
  exact h

theorem norm_units_zsmul (u : ℤˣ) (z : ℂ) : ‖(u : ℤ) • z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end Coeff

/-- **The charge pairing of a translated monomial** is the pairing of the translated gauge. -/
theorem chargePairing_map_coverGenShift (v : Fin (n + 1) → ℤ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) (Ψ : Finset (CoverGen n s)) :
    chargePairing l (Ψ.map (coverGenShift v).toEmbedding) =
      chargePairing (fun c ↦ l ⟨c.site + v, c.dirs⟩) Ψ := by
  rw [chargePairing, Finset.sum_map]
  rfl

/-- **The sites of a translated box are the translated sites.** -/
theorem mem_boxSites_coverGenShift (v : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℝ) (ρ : ℝ)
    (g : CoverGen n s) :
    (ofLex (coverGenShift v g)).1 ∈ boxSites (cube (y + intVec v) ρ) ↔
      (ofLex g).1 ∈ boxSites (cube y ρ) := by
  change cube (intVec ((ofLex g).1.1.1 + v)) (1 / 2) ⊆ cube (y + intVec v) ρ ↔
    cube (intVec (ofLex g).1.1.1) (1 / 2) ⊆ cube y ρ
  rw [intVec_add, cube_add, cube_add]
  exact Set.image_subset_image_iff (add_left_injective _)

/-! ### The translations of the observables -/

/-- **The translate of an observable of the cover** by `v` ([QED3, §subsec:slab-local]):
`(τ_v F)(Â) = T_v F(Â ∘ τ_v)`, `(Â ∘ τ_v)(b) = Â(b + v)`; it reads `Â` on `B + v` when `F`
reads it on `B`. -/
def obsTranslate (v : Fin (n + 1) → ℤ) :
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) →ₗ[ℂ]
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) where
  toFun F Â := coverShift v (F fun b ↦ Â ⟨b.site + v, b.dirs⟩)
  map_add' _ _ := funext fun _ ↦ map_add (coverShift v) _ _
  map_smul' a _ := funext fun _ ↦ map_smul (coverShift v) a _

theorem obsTranslate_apply (v : Fin (n + 1) → ℤ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    obsTranslate v F Â = coverShift v (F fun b ↦ Â ⟨b.site + v, b.dirs⟩) :=
  rfl

theorem measurable_translate_cochain {k : ℕ} (v : Fin (n + 1) → ℤ) :
    Measurable fun (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → ℝ)
      (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ↦ Â ⟨b.site + v, b.dirs⟩ :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The local observables are covariant** ([QED3, §subsec:slab-local]):
`τ_v 𝒢(B) ⊆ 𝒢(B + v)`, with the constants of the growth bound
([QED3, eq:slab-box-growth]) unchanged. -/
theorem obsTranslate_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ) (v : Fin (n + 1) → ℤ) :
    obsTranslate v G ∈ boxObs s r (y + intVec v) ρ := by
  obtain ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩ := hG
  refine ⟨fun Â Â' h ↦ ?_, fun Â Ψ h ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_, C, ε, hC, hε,
    fun Â Ψ ↦ ?_⟩
  · refine congrArg (coverShift v) (hl _ _ fun b hb ↦ h _ ?_)
    rw [cube_add, cellsIn_image_add]
    exact ⟨b, hb, rfl⟩
  · obtain ⟨u, hu⟩ := exists_coverCoeff_coverShift v Ψ
    obtain ⟨g, hgΨ, hgs⟩ := h
    have h1 := mem_boxSites_coverGenShift (s := s) v y ρ ((coverGenShift v).symm g)
    rw [Equiv.apply_symm_apply] at h1
    rw [obsTranslate_apply, hu, hs _ _ ⟨(coverGenShift v).symm g, Finset.mem_map_of_mem _ hgΨ,
      fun hm ↦ hgs (h1.2 hm)⟩, smul_zero]
  · obtain ⟨u, hu⟩ := exists_coverCoeff_coverShift v Ψ
    simp only [obsTranslate_apply, hu, zsmul_eq_mul]
    exact ((hm _).comp (measurable_translate_cochain v)).const_mul _
  · obtain ⟨u, hu⟩ := exists_coverCoeff_coverShift v Ψ
    have hd : (fun b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 ↦
        (Â - coboundary (fun i ↦ Pi.single i 1) 0 l) ⟨b.site + v, b.dirs⟩) =
        (fun b ↦ Â ⟨b.site + v, b.dirs⟩) -
          coboundary (fun i ↦ Pi.single i 1) 0 fun c ↦ l ⟨c.site + v, c.dirs⟩ := by
      rw [coboundary_translate]
      rfl
    have hq : chargePairing l Ψ = chargePairing (fun c ↦ l ⟨c.site + v, c.dirs⟩)
        (Ψ.map (coverGenShift v).symm.toEmbedding) := by
      conv_lhs => rw [← map_map_coverGenShift_symm v Ψ]
      exact chargePairing_map_coverGenShift v l _
    rw [obsTranslate_apply, obsTranslate_apply, hu, hu, hd, hq, smul_mul_assoc, hg]
  · obtain ⟨u, hu⟩ := exists_coverCoeff_coverShift v Ψ
    have hsum : ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1
        (fun b ↦ Â ⟨b.site + v, b.dirs⟩) σ ^ 2 =
        ∑ᶠ σ ∈ cellsIn (cube (y + intVec v) ρ) (1 + 1),
          coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 := by
      have hinj : Set.InjOn (fun c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) ↦
          (⟨c.site + v, c.dirs⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)))
          (cellsIn (cube y ρ) (1 + 1)) := fun a _ b _ h ↦ by
        simp only [CubicalCell.mk.injEq] at h
        exact CubicalCell.ext (add_right_cancel h.1) h.2
      rw [coboundary_translate, cube_add, cellsIn_image_add, finsum_mem_image hinj]
    rw [obsTranslate_apply, hu, norm_units_zsmul, ← hsum]
    exact hb _ _

/-- **The even local observables are covariant**: `τ_v 𝒢^{ev}(B) ⊆ 𝒢^{ev}(B + v)`. -/
theorem obsTranslate_mem_boxObsEven {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y ρ)
    (v : Fin (n + 1) → ℤ) : obsTranslate v G ∈ boxObsEven s r (y + intVec v) ρ :=
  ⟨obsTranslate_mem_boxObs hG.1 v, Submodule.mem_pi.2 fun _ _ ↦
    ExteriorAlgebra.map_mem_even _ ((Submodule.mem_pi.1 hG.2) _ (Set.mem_univ _))⟩

end Coeff

variable (s) in
/-- **The admissible products are covariant** ([QED3, eq:slab-admissible-product]):
`τ_v 𝒜_Γ(U) ⊆ 𝒜_Γ(U + v)`. A product `Φ(dÂ) ∏_j G_j(Â)` goes to the product of the translated
boxes `B_j + v`, the translates `τ_v G_j ∈ 𝒢^{ev}(B_j + v)` and `Φ(· ∘ τ_v)`, a function of the
curvature at the translated plaquettes. -/
theorem admissible_le_comap_obsTranslate
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] (r : ℝ)
    (Γ : AddSubgroup (Fin (n + 1) → ℤ)) (U : Set (Fin (n + 1) → ℝ)) (v : Fin (n + 1) → ℤ) :
    admissible s r Γ U ≤
      (admissible s r Γ ((· + intVec v) '' U)).comap (obsTranslate v) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, hb, rfl⟩
  refine Submodule.subset_span ⟨k, fun j ↦ y j + intVec v, ρ, fun j ↦ obsTranslate v (G j),
    fun F ↦ Φ fun σ ↦ F ⟨σ.site + v, σ.dirs⟩,
    P.image fun σ ↦ (⟨σ.site + v, σ.dirs⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)),
    fun j ↦ ?_, ?_, fun j ↦ obsTranslate_mem_boxObsEven (hG j) v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cube_add]
    exact Set.image_mono (hBU j)
  · have h : (fun j ↦ cube (y j + intVec v) (ρ j)) = fun j ↦ (· + intVec v) '' cube (y j) (ρ j) :=
      funext fun j ↦ cube_add _ _ _
    rw [h]
    exact hE.image_add _
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hσ
    rw [cellSet_translate]
    exact Set.image_mono (hP σ₀ hσ₀)
  · exact fun F F' h ↦ hΦ _ _ fun σ hσ ↦ h _ (Finset.mem_image_of_mem _ hσ)
  · exact hm.comp (measurable_translate_cochain v)
  · obtain ⟨K, hK⟩ := hb
    exact ⟨K, fun F ↦ hK _⟩
  · funext Â
    rw [obsTranslate_apply, map_smul, map_list_prod, List.map_ofFn, coboundary_translate]
    rfl

/-- **The admissible products are covariant** ([QED3, §subsec:slab-local]): the translate of
`F ∈ 𝒜_Γ(U)` lies in `𝒜_Γ(U + v)`. -/
theorem obsTranslate_mem_admissible
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (v : Fin (n + 1) → ℤ) : obsTranslate v F ∈ admissible s r Γ ((· + intVec v) '' U) :=
  admissible_le_comap_obsTranslate s r Γ U v hF

/-! ### The translations compose -/

theorem coverShift_coverShift (v w : Fin (n + 1) → ℤ) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverShift w (coverShift v x) = coverShift (v + w) x := by
  rw [← AlgHom.comp_apply, coverShift, coverShift, coverShift, ExteriorAlgebra.map_comp_map,
    ← Finsupp.lmapDomain_comp]
  congr 3
  funext g
  refine ofLex.injective ?_
  simp only [Function.comp_apply, ofLex_coverGenShift, add_assoc]

theorem coverShift_zero (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) : coverShift 0 x = x := by
  have h : (coverGenShift (s := s) (0 : Fin (n + 1) → ℤ) : CoverGen n s → CoverGen n s) = id :=
    funext fun g ↦ by simp [coverGenShift, AffineSignedPerm.siteShift]
  rw [coverShift, h, Finsupp.lmapDomain_id, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- **The translations of the observables compose**: `τ_w τ_v = τ_{v + w}`. -/
theorem obsTranslate_obsTranslate (v w : Fin (n + 1) → ℤ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsTranslate w (obsTranslate v F) = obsTranslate (v + w) F := by
  funext Â
  rw [obsTranslate_apply, obsTranslate_apply, obsTranslate_apply, coverShift_coverShift]
  simp only [add_assoc]

theorem obsTranslate_zero
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) : obsTranslate 0 F = F := by
  funext Â
  rw [obsTranslate_apply, coverShift_zero]
  simp

/-- **The translations map the admissible products onto the admissible products of the
translate** ([QED3, §subsec:slab-local]): `τ_v 𝒜_Γ(U) = 𝒜_Γ(U + v)`. -/
theorem map_obsTranslate_admissible
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] (r : ℝ)
    (Γ : AddSubgroup (Fin (n + 1) → ℤ)) (U : Set (Fin (n + 1) → ℝ)) (v : Fin (n + 1) → ℤ) :
    (admissible s r Γ U).map (obsTranslate v) = admissible s r Γ ((· + intVec v) '' U) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2
    (admissible_le_comap_obsTranslate s r Γ U v)) fun F hF ↦ ⟨obsTranslate (-v) F, ?_, ?_⟩
  · have h := obsTranslate_mem_admissible hF (-v)
    rwa [Set.image_image, show (fun x ↦ x + intVec v + intVec (-v)) = id from
      funext fun x ↦ by rw [intVec_neg, add_neg_cancel_right]; rfl, Set.image_id] at h
  · rw [obsTranslate_obsTranslate, neg_add_cancel, obsTranslate_zero]

/-! ### The evaluation on a quotient -/

variable {X : Type*} [AddCommGroup X] [Fintype X] [Fintype s]

/-- **The quotient homomorphism intertwines the translations**: `ι_p T_v = T_{p v} ι_p`. -/
theorem coverQuot_coverShift (p : (Fin (n + 1) → ℤ) →+ X) (v : Fin (n + 1) → ℤ)
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverQuot p (coverShift v x) =
      ExteriorAlgebra.map (AffineSignedPerm.siteRelabel (AffineSignedPerm.siteShift (p v)))
        (coverQuot p x) := by
  classical
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, coverQuot, coverShift,
    ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
  congr 2
  refine Finsupp.lhom_ext fun g a ↦ funext fun q ↦ ?_
  obtain ⟨⟨⟨⟨x, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective g
  obtain ⟨⟨⟨⟨y₁, y₂⟩, y₃⟩, c⟩, rfl⟩ := toLex.surjective q
  simp only [LinearMap.coe_comp, Function.comp_apply, AffineSignedPerm.siteRelabel_apply]
  simp only [LinearEquiv.coe_coe, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply]
  refine if_congr ?_ rfl rfl
  simp [coverGenShift, AffineSignedPerm.siteShift, eq_add_neg_iff_add_eq, map_add]

/-- **The evaluation on a quotient commutes with the translations** ([QED3,
§subsec:slab-local]): for `F ∈ 𝒜_Γ(U)` and `p : ℤⁿ⁺¹ → X`, the evaluation of `τ_v F` at `c` is
the translate `T_{p v}` of the evaluation of `F` at the translated configuration
`τ_{p v}^* c`: `ι_p(τ_v F)(c) = T_{p v} ι_p F(τ_{p v}^* c)`. -/
theorem quotRead_obsTranslate [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    {r : ℝ} (hr : r ≠ 0) {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (p : (Fin (n + 1) → ℤ) →+ X) (v : Fin (n + 1) → ℤ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (obsTranslate v F) c =
      ExteriorAlgebra.map (AffineSignedPerm.siteRelabel (AffineSignedPerm.siteShift (p v)))
        (quotRead p r F (pullbackConfig
          (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v)) r 1 c)) := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c
  have hÂ' : IsLiftOn p (pullbackConfig
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v)) r 1 c) univ univ
      (fun b ↦ Â ⟨b.site + v, b.dirs⟩) := by
    refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
    · rw [phase_pullbackConfig, orientation_translate, one_smul, cellMap_translate]
      exact (hÂ.1 _ (mem_univ _)).trans (congrArg _ (CubicalCell.ext (map_add p _ _) rfl))
    · rw [fieldStrength_pullbackConfig, pullback_translate, coboundary_translate]
      exact (hÂ.2 _ (mem_univ _)).trans (congrArg _ (CubicalCell.ext (map_add p _ _) rfl))
  rw [quotRead_eq_of_isLiftOn hr (obsTranslate_mem_admissible hF v) p hÂ,
    quotRead_eq_of_isLiftOn hr hF p hÂ', obsTranslate_apply, coverQuot_coverShift]

end AbelianGauge
