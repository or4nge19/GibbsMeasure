/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.MirrorChessboard

/-!
# Local even insertions

An even Grassmann insertion `Y` of the photon configurations is **local** in a set `R₁` of links,
a set `R₂` of plaquettes and a set `U` of chamber sites (`IsLocalIns R₁ R₂ U Y`, [LP1] the classes
`𝒜(Q)` of `subsec:slab-local`) if it is a function of the link phases on `R₁` and the field
strengths on `R₂` (the cell data `cellData`), with measurable bounded coefficients, with values in
the even Grassmann algebra of the generators of `U`. Local insertions are closed under products
(`IsLocalIns.mul`, `isLocalIns_prod`), and the translation and the reflection of
`AffineSignedPerm.shiftAut`, `CubicalCochain.LatticeReflection.reflectAut` move the three sets
(`IsLocalIns.shiftAut`, `IsLocalIns.reflectAut`). A local insertion whose cells are in the closed
upper half of a mirror is a function of the closed-upper data (`IsLocalIns.exists_upperData`), the
form of the insertions of the reflection positivity of `Model/AbelianGauge/MirrorGram`.

## Main definitions

* `AbelianGauge.cellData`: the link phases and the field strengths of a configuration.
* `AffineSignedPerm.IsLocalIns`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.1 `subsec:slab-local`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

variable (X n r) in
/-- The cell data: link phases and plaquette field strengths. -/
abbrev CellData := (CubicalCell X (Fin (n + 1)) 1 → AddCircle r) ×
  (CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)

/-- **The cell data of a configuration**: its link phases and its field strength. -/
def cellData (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : CellData n X r :=
  (phase _ r 1 c, fieldStrength _ r 1 c)

theorem measurable_cellData [Finite X] :
    Measurable (cellData (p := p) (r := r)) := by
  have := Fintype.ofFinite X
  exact measurable_phase.prodMk measurable_fieldStrength

/-- Two cell data agree on the links `R₁` and the plaquettes `R₂`. -/
def AgreeOn (R₁ : Set (CubicalCell X (Fin (n + 1)) 1))
    (R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))) (q q' : CellData n X r) : Prop :=
  (∀ b ∈ R₁, q.1 b = q'.1 b) ∧ ∀ σ ∈ R₂, q.2 σ = q'.2 σ

omit [AddCommGroup X] in
theorem AgreeOn.mono {R₁ R₁' : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ R₂' : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} (h₁ : R₁' ⊆ R₁) (h₂ : R₂' ⊆ R₂)
    {q q' : CellData n X r} (h : AgreeOn R₁ R₂ q q') : AgreeOn R₁' R₂' q q' :=
  ⟨fun b hb ↦ h.1 b (h₁ hb), fun σ hσ ↦ h.2 σ (h₂ hσ)⟩

/-! ### Cell data under translations and reflections -/

/-- The cell data translated by `a`. -/
def shiftData (a : X) (q : CellData n X r) : CellData n X r :=
  (fun b ↦ q.1 ⟨b.site + a, b.dirs⟩, fun σ ↦ q.2 ⟨σ.site + a, σ.dirs⟩)

theorem measurable_shiftData (a : X) : Measurable (shiftData (n := n) (r := r) a) :=
  (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)

theorem orientation_translate (R : Type*) [CommRing R] (a : X) (I : Finset (Fin (n + 1))) :
    orientation (R := R) (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).dirs
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).sign I = 1 := by
  have hd : (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).dirs = Equiv.refl _ := rfl
  simp only [orientation, hd, Equiv.refl_apply, LatticeIsometry.translate_sign, Units.val_one,
    Int.cast_one, Finset.prod_const_one, one_mul]
  exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦
    ite_eq_right fun h ↦ absurd h.1 (not_lt.2 h.2.le)

/-- **The cell data of the translated configuration** are the translated cell data. -/
theorem cellData_pullbackConfig_translate [Finite X] (a : X)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    cellData (pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r 1 c) =
      shiftData a (cellData c) := by
  have := Fintype.ofFinite X
  refine Prod.ext (funext fun b ↦ ?_) (funext fun σ ↦ ?_)
  · simp only [cellData, shiftData, phase_pullbackConfig, orientation_translate, one_smul,
      cellMap_translate]
  · simp only [cellData, shiftData, fieldStrength_pullbackConfig]
    exact pullback_translate a _ σ

/-- The cell data reflected by `θ`, with the orientation signs. -/
def reflData (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (q : CellData n X r) :
    CellData n X r :=
  (fun b ↦ orientation (R := ℤ) θ.dirs θ.sign (b.dirs : Finset (Fin (n + 1))) • q.1 (θ.cellMap b),
    fun σ ↦ orientation (R := ℝ) θ.dirs θ.sign (σ.dirs : Finset (Fin (n + 1))) *
      q.2 (θ.cellMap σ))

theorem measurable_reflData (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) :
    Measurable (reflData (r := r) θ) := by
  refine (Measurable.of_eval fun b ↦ ?_).prodMk (Measurable.of_eval fun σ ↦ ?_)
  · exact (continuous_zsmul _).measurable.comp ((measurable_pi_apply _).comp measurable_fst)
  · exact measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)

/-- **The cell data of the reflected configuration** are the reflected cell data. -/
theorem cellData_reflect [Finite X] (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    cellData (reflect θ r 1 c) = reflData θ (cellData c) := by
  have := Fintype.ofFinite X
  refine Prod.ext (funext fun b ↦ ?_) (funext fun σ ↦ ?_)
  · simp only [cellData, reflData, phase_reflect]
  · simp only [cellData, reflData, fieldStrength_reflect, θ.pullback_eq]

end AbelianGauge

namespace AffineSignedPerm

open AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- **A local even insertion**: a function of the cell data on the links `R₁` and plaquettes
`R₂`, with measurable bounded coefficients and with values in the even Grassmann algebra of the
chamber sites `U`. -/
def IsLocalIns (R₁ : Set (CubicalCell X (Fin (n + 1)) 1))
    (R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))) (U : Set (X × SignedPerm (Fin (n + 1))))
    (Y : ConfigEven s p r) : Prop :=
  ∃ Φ : CellData n X r → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ),
    (∀ c, (Y c : ExteriorAlgebra ℂ _) = Φ (cellData c)) ∧
    (∀ q q', AgreeOn R₁ R₂ q q' → Φ q = Φ q') ∧
    (∀ q, Φ q ∈ supportAlg ℂ (siteComps (s := s) U)) ∧
    (∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) ∧
    (∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S) ∧
    ∃ K, ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S‖ ≤ K

/-! ### Products -/

omit [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem siteComps_mono {U U' : Set (X × SignedPerm (Fin (n + 1)))} (h : U ⊆ U') :
    siteComps (s := s) U ⊆ siteComps U' :=
  fun _ ha ↦ h ha

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- The coefficients of a product are bounded by those of the factors. -/
theorem norm_repr_mul_le
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    {K K' : ℝ} (hx : ∀ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr x S‖ ≤ K)
    (hy : ∀ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr y S‖ ≤ K')
    (T : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (x * y) T‖ ≤
      K * K' * ∑ S, ∑ S', ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
        ((Pi.basisFun ℂ _).ExteriorAlgebra S * (Pi.basisFun ℂ _).ExteriorAlgebra S') T‖ := by
  set b := (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)).ExteriorAlgebra
  have hK : 0 ≤ K := (norm_nonneg _).trans (hx ∅)
  have hK' : 0 ≤ K' := (norm_nonneg _).trans (hy ∅)
  have h : b.repr (x * y) T = ∑ S, ∑ S', b.repr x S * b.repr y S' * b.repr (b S * b S') T := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    exact Finset.sum_comm
  rw [h, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S' _ ↦ ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hx S) (hy S') (norm_nonneg _) hK)
    (norm_nonneg _)

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- The uniform bound of the coefficients of a product. -/
theorem norm_repr_mul_le'
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    {K K' : ℝ} (hx : ∀ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr x S‖ ≤ K)
    (hy : ∀ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr y S‖ ≤ K')
    (T : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (x * y) T‖ ≤
      K * K' * ∑ T' : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2), ∑ S, ∑ S',
        ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
          ((Pi.basisFun ℂ _).ExteriorAlgebra S * (Pi.basisFun ℂ _).ExteriorAlgebra S') T'‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hx ∅)
  have hK' : 0 ≤ K' := (norm_nonneg _).trans (hy ∅)
  refine (norm_repr_mul_le hx hy T).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hK'))
  exact Finset.single_le_sum (f := fun T' ↦ ∑ S, ∑ S', ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
    ((Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)).ExteriorAlgebra S *
      (Pi.basisFun ℂ _).ExteriorAlgebra S') T'‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ T)

omit [DecidableEq X] [DecidableEq s] in
theorem IsLocalIns.mono {R₁ R₁' : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ R₂' : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U U' : Set (X × SignedPerm (Fin (n + 1)))}
    (h₁ : R₁ ⊆ R₁') (h₂ : R₂ ⊆ R₂') (hU : U ⊆ U') {Y : ConfigEven s p r}
    (hY : IsLocalIns R₁ R₂ U Y) : IsLocalIns R₁' R₂' U' Y := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  exact ⟨Φ, hΦ, fun q q' h ↦ hloc q q' (h.mono h₁ h₂),
    fun q ↦ supportAlg_mono (siteComps_mono hU) (hs q), he, hm, K, hb⟩

omit [DecidableEq X] [DecidableEq s] in
theorem isLocalIns_one : IsLocalIns (s := s) (p := p) (r := r) ∅ ∅ ∅ 1 := by
  refine ⟨fun _ ↦ 1, fun c ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ Subalgebra.one_mem _,
    fun _ ↦ Subalgebra.one_mem _, fun _ ↦ measurable_const, ?_⟩
  exact ⟨∑ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr 1 S‖, fun _ S ↦
    Finset.single_le_sum (f := fun S ↦ ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) S‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ S)⟩

omit [DecidableEq X] [DecidableEq s] in
theorem IsLocalIns.mul {R₁ R₁' : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ R₂' : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U U' : Set (X × SignedPerm (Fin (n + 1)))}
    {Y Y' : ConfigEven s p r} (hY : IsLocalIns R₁ R₂ U Y) (hY' : IsLocalIns R₁' R₂' U' Y') :
    IsLocalIns (R₁ ∪ R₁') (R₂ ∪ R₂') (U ∪ U') (Y * Y') := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  obtain ⟨Φ', hΦ', hloc', hs', he', hm', K', hb'⟩ := hY'
  refine ⟨fun q ↦ Φ q * Φ' q, fun c ↦ ?_, fun q q' h ↦ ?_, fun q ↦ ?_, fun q ↦ mul_mem (he q)
    (he' q), measurable_repr_mul hm hm', _, fun q T ↦ norm_repr_mul_le' (hb q) (hb' q) T⟩
  · change (Y c).1 * (Y' c).1 = Φ (cellData c) * Φ' (cellData c)
    rw [← hΦ, ← hΦ']
  · simp only
    rw [hloc q q' (h.mono Set.subset_union_left Set.subset_union_left),
      hloc' q q' (h.mono Set.subset_union_right Set.subset_union_right)]
  · exact mul_mem (supportAlg_mono (siteComps_mono Set.subset_union_left) (hs q))
      (supportAlg_mono (siteComps_mono Set.subset_union_right) (hs' q))

omit [DecidableEq X] [DecidableEq s] in
/-- **Products of local insertions are local**, in the unions of the sets. -/
theorem isLocalIns_prod {ι : Type*} (t : Finset ι) {R₁ : ι → Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : ι → Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : ι → Set (X × SignedPerm (Fin (n + 1)))} {Y : ι → ConfigEven s p r}
    (hY : ∀ i ∈ t, IsLocalIns (R₁ i) (R₂ i) (U i) (Y i)) :
    IsLocalIns (⋃ i ∈ t, R₁ i) (⋃ i ∈ t, R₂ i) (⋃ i ∈ t, U i) (∏ i ∈ t, Y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isLocalIns_one
  | insert j t hj ih =>
    rw [Finset.prod_insert hj]
    have h := (hY j (Finset.mem_insert_self j t)).mul
      (ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
    refine h.mono ?_ ?_ ?_ <;> simp

/-! ### Linear combinations -/

omit [DecidableEq X] [DecidableEq s] in
/-- **`0` is local** in any sets. -/
theorem isLocalIns_zero {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))} :
    IsLocalIns (s := s) (p := p) (r := r) R₁ R₂ U 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ Subalgebra.zero_mem _,
    fun _ ↦ Subalgebra.zero_mem _, fun S ↦ ?_, 0, fun _ S ↦ ?_⟩
  · simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact measurable_const
  · simp

omit [DecidableEq X] [DecidableEq s] in
/-- **Sums of local insertions are local**, in the same sets. -/
theorem IsLocalIns.add {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {Y Y' : ConfigEven s p r} (hY : IsLocalIns R₁ R₂ U Y) (hY' : IsLocalIns R₁ R₂ U Y') :
    IsLocalIns R₁ R₂ U (Y + Y') := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  obtain ⟨Φ', hΦ', hloc', hs', he', hm', K', hb'⟩ := hY'
  refine ⟨fun q ↦ Φ q + Φ' q, fun c ↦ ?_, fun q q' h ↦ ?_, fun q ↦ add_mem (hs q) (hs' q),
    fun q ↦ add_mem (he q) (he' q), fun S ↦ ?_, K + K', fun q S ↦ ?_⟩
  · change (Y c).1 + (Y' c).1 = Φ (cellData c) + Φ' (cellData c)
    rw [← hΦ, ← hΦ']
  · simp only [hloc q q' h, hloc' q q' h]
  · simp only [map_add, Finsupp.coe_add, Pi.add_apply]
    exact (hm S).add (hm' S)
  · rw [map_add, Finsupp.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hb q S) (hb' q S))

omit [DecidableEq X] [DecidableEq s] in
/-- **Scalar multiples of local insertions are local**, in the same sets. -/
theorem IsLocalIns.smul {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {Y : ConfigEven s p r} (a : ℂ) (hY : IsLocalIns R₁ R₂ U Y) :
    IsLocalIns R₁ R₂ U (a • Y) := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  refine ⟨fun q ↦ a • Φ q, fun c ↦ ?_, fun q q' h ↦ by simp only [hloc q q' h],
    fun q ↦ Subalgebra.smul_mem _ (hs q) a, fun q ↦ Subalgebra.smul_mem _ (he q) a, fun S ↦ ?_,
    ‖a‖ * K, fun q S ↦ ?_⟩
  · change a • (Y c).1 = a • Φ (cellData c)
    rw [← hΦ]
  · simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact (hm S).const_mul a
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb q S) (norm_nonneg a)

/-! ### Translations and reflections of local insertions -/

/-- The cells translated by `a`. -/
def shiftCells {k : ℕ} (a : X) (R : Set (CubicalCell X (Fin (n + 1)) k)) :
    Set (CubicalCell X (Fin (n + 1)) k) :=
  {b | (⟨b.site - a, b.dirs⟩ : CubicalCell X (Fin (n + 1)) k) ∈ R}

omit [DecidableEq X] [DecidableEq s] in
/-- **Translation of a local insertion**: `T_a` moves the cells and the sites by `a`. -/
theorem IsLocalIns.shiftAut {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))} {Y : ConfigEven s p r} (hY : IsLocalIns R₁ R₂ U Y)
    (a : X) :
    IsLocalIns (shiftCells a R₁) (shiftCells a R₂) {x | (siteShift a).symm x ∈ U}
      (shiftAut a Y) := by
  classical
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  obtain ⟨hm', K', hb'⟩ :=
    ChamberMirror.measurable_bounded_repr_map (siteRelabel (s := s) (siteShift a))
    (Φ := fun q ↦ Φ (shiftData a q)) (fun S ↦ (hm S).comp (measurable_shiftData a))
    (fun q S ↦ hb _ S)
  refine ⟨fun q ↦ map (siteRelabel (siteShift a)) (Φ (shiftData a q)), fun c ↦ ?_,
    fun q q' h ↦ ?_, fun q ↦ ?_, fun q ↦ map_mem_even _ (he _), hm', K', hb'⟩
  · change map (siteRelabel (siteShift a)) (Y _).1 = _
    rw [hΦ, cellData_pullbackConfig_translate]
  · refine congrArg _ (hloc _ _ ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩)
    · exact h.1 ⟨b.site + a, b.dirs⟩ (by simpa [shiftCells] using hb)
    · exact h.2 ⟨σ.site + a, σ.dirs⟩ (by simpa [shiftCells] using hσ)
  · refine map_mem_supportAlg _ (fun v hv ↦ relabel_mem_supportSpan _ (fun c hc ↦ ?_) hv) (hs _)
    change (siteShift a).symm (siteShift a c.1) ∈ U
    rwa [Equiv.symm_apply_apply]

/-- **Reflection of a local insertion**: `Θ` moves the cells and the sites by the reflection. -/
theorem IsLocalIns.reflectAut (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m : Fin (n + 1) → ℤ} (hn : m ⬝ᵥ m ∣ 2) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {Y : ConfigEven s p r} (hY : IsLocalIns R₁ R₂ U Y) :
    IsLocalIns (θ.cellMap ⁻¹' R₁) (θ.cellMap ⁻¹' R₂)
      {x | chamberReflect θ x ∈ U} (θ.reflectAut hn (r := r) hγ hγγ Y) := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  have hF : ∀ x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ),
      θ.grassmannReflect m γ x = ∑ T, (starRingEnd ℂ) ((Pi.basisFun ℂ _).ExteriorAlgebra.repr x T) •
        θ.grassmannReflect m γ ((Pi.basisFun ℂ _).ExteriorAlgebra T) := by
    intro x
    conv_lhs => rw [← (Pi.basisFun ℂ _).ExteriorAlgebra.sum_repr x]
    simp only [LatticeReflection.grassmannReflect, map_sum, mapSemilinear_smul, map_smul]
  have hΦ' (T) : Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (Φ (reflData θ q)) T := (hm T).comp (measurable_reflData θ)
  refine ⟨fun q ↦ θ.grassmannReflect m γ (Φ (reflData θ q)), fun c ↦ ?_, fun q q' h ↦ ?_,
    fun q ↦ θ.grassmannReflect_mem_supportAlg m γ (hs _), fun q ↦ θ.grassmannReflect_mem_even m γ
      (he _),
    fun T ↦ measurable_repr_of_expansion Complex.continuous_conj.measurable hF hΦ' T, ?_⟩
  · change θ.grassmannReflect m γ (Y _).1 = _
    rw [hΦ, cellData_reflect]
  · refine congrArg _ (hloc _ _ ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩)
    · simp only [reflData]
      rw [h.1 _ (by simpa [θ.cellMap_cellMap] using hb)]
    · simp only [reflData]
      rw [h.2 _ (by simpa [θ.cellMap_cellMap] using hσ)]
  · refine ⟨K * ∑ T, ∑ T', ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (θ.grassmannReflect m γ ((Pi.basisFun ℂ _).ExteriorAlgebra T)) T'‖, fun q T' ↦ ?_⟩
    rw [repr_eq_sum_of_expansion hF, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul (hb _ T) (Finset.single_le_sum (f := fun T'' ↦
      ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
        (θ.grassmannReflect m γ ((Pi.basisFun ℂ _).ExteriorAlgebra T)) T''‖)
          (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ T')) (norm_nonneg _) ((norm_nonneg _).trans (hb q T))

/-! ### Local insertions of the closed upper half -/

namespace ChamberMirror

variable (C : ChamberMirror p)

open Classical in
/-- The closed-upper data extended by `0` to all cells. -/
def extData (q : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
    (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ)) : CellData n X r :=
  (fun b ↦ if h : b ∈ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1 then
      q.1 ⟨b, h⟩ else 0,
    fun σ ↦ if h : σ ∈ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1)
      then q.2 ⟨σ, h⟩ else 0)

omit [Fintype X] [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem measurable_extData : Measurable (C.extData (r := r)) := by
  classical
  refine (Measurable.of_eval fun b ↦ ?_).prodMk (Measurable.of_eval fun σ ↦ ?_)
  · by_cases h : b ∈ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1
    · simp only [dite_eq_left_of_eq_true (eq_true h)]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      exact measurable_const
  · by_cases h : σ ∈ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1)
    · simp only [dite_eq_left_of_eq_true (eq_true h)]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      exact measurable_const

omit [DecidableEq s] in
/-- **A local insertion of the closed upper half is a function of the closed-upper data.** -/
theorem exists_upperData_of_isLocalIns {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    (hR₁ : R₁ ⊆ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1)
    (hR₂ : R₂ ⊆ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1))
    {Y : ConfigEven s p r} (hY : IsLocalIns R₁ R₂ U Y) :
    ∃ Φ' : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
        (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
          ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ),
      (∀ c, (Y c : ExteriorAlgebra ℂ _) = Φ' (AbelianGauge.upperData C.photon c)) ∧
      (∀ q, Φ' q ∈ supportAlg ℂ (siteComps (s := s) U)) ∧
      (∀ q, Φ' q ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) ∧
      (∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S) ∧
      ∃ K, ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S‖ ≤ K := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hY
  refine ⟨fun q ↦ Φ (C.extData q), fun c ↦ ?_, fun q ↦ hs _, fun q ↦ he _,
    fun S ↦ (hm S).comp C.measurable_extData, K, fun q S ↦ hb _ S⟩
  rw [hΦ]
  refine hloc _ _ ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
  · simp only [extData, cellData, dite_eq_left_of_eq_true (eq_true (hR₁ hb))]
    rfl
  · simp only [extData, cellData, dite_eq_left_of_eq_true (eq_true (hR₂ hσ))]
    rfl

end ChamberMirror

end AffineSignedPerm
