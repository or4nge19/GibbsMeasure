/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.LinkLocality
public import GibbsMeasure.Model.AbelianGauge.ChargeSelection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.PlaneShiftDown

/-!
# The elimination of the lowest plane at chamber level

[LP1, §8.3] removes the lowest photon plane `j` read by a gauge invariant polynomial `P`:

1. the upward thin-layer maps of the thick layer `j` remove its fields and add only links based
   in the plane `j` (`exists_chamberFunctional_thickLayer_eq`);
2. the result is a sum `∑ χ_k Ψ` of link characters times fields
   (`exists_mapRingHom_eq_sum_linkChar`; for any character family
   `exists_mapRingHom_eq_sum_char`), each character supported on the links read so far
   (`mem_span_linkChar_supportedIn`);
3. by gauge invariance only the terms whose photon exponent has the divergence of their fermion
   charge contribute (`chamberFunctional_basis_eq_zero`); this is
   [LP1, eq:diag-lowest-plane-charge], and gives the **selected expansion**
   (`exists_chamberFunctional_eq_sum_selected`).

4. the plane shift `κ` of each selected exponent cancels it on the plane `j`
   (`CubicalCochain.add_codiff_coboundary_planeShift_eq_zero`), the spatial links of the plane
   `j + 1` carry distinguished plaquettes (`exists_plaquette_planeLinks`), and the contour shift
   gives the outer identity and its error in the tilted law (`norm_tilted_sub_sum_outer_le`).

The assembled steps are `exists_lowestPlane_step` and `exists_highestPlane_step` ([LP1, §8.3],
the latter with the downward maps and
`CubicalCochain.add_codiff_coboundary_planeShiftDown_eq_zero`):
the elimination of the lowest (highest) plane with the error [LP1, eq:diag-outer-error] bounded by
any bounds `Bₐ` of the outer polynomials in the tilted law, the place where the a priori bound
[LP1, eq:diag-polynomial-apriori] enters.
Planes are counted modulo `N` by a height `H` with `H (p v) = v_μ`; the thin layers of
`LinkLocality` are counted modulo `(2n + 2) N` through `planeEmbedding`. Step 1 is
`Model/AbelianGauge/LinkLocality`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2–§8.3.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm ExteriorAlgebra

namespace ExteriorAlgebra

variable {R S T I : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- **Changes of the coefficient ring compose.** -/
theorem mapRingHom_mapRingHom (σ : R →+* S) (τ : S →+* T) (x : ExteriorAlgebra R (I → R)) :
    mapRingHom τ (mapRingHom σ x) = mapRingHom (τ.comp σ) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, mapRingHom_smul, mapRingHom_smul,
      map_one, map_one, map_one]
    rfl
  | ι v =>
    rw [mapRingHom_ι, mapRingHom_ι, mapRingHom_ι]
    rfl
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end ExteriorAlgebra

namespace AbelianGauge

/-! ### Link characters supported in a set of links -/

section Characters

open scoped Pointwise

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)

/-- **The integer link cochains supported in `Λ`.** -/
def supportedIn (Λ : Set (CubicalCell X (Fin (n + 1)) 1)) :
    AddSubmonoid (CubicalCell X (Fin (n + 1)) 1 → ℤ) where
  carrier := {k | ∀ b ∉ Λ, k b = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun ha hb b hbΛ ↦ by simp [ha b hbΛ, hb b hbΛ]

omit [AddCommGroup X] [Fintype X] in
theorem mem_supportedIn {Λ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {k : CubicalCell X (Fin (n + 1)) 1 → ℤ} : k ∈ supportedIn Λ ↔ ∀ b ∉ Λ, k b = 0 :=
  Iff.rfl

/-- **A polynomial in the links of `Λ` is a combination of characters supported in `Λ`.** -/
theorem mem_span_linkChar_supportedIn {Λ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hf : f ∈ linkPolynomialsOn p r Λ) :
    f ∈ Submodule.span ℂ (linkChar p r '' (supportedIn Λ : Set _)) := by
  classical
  set Mo : Submonoid (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :=
    { carrier := linkChar p r '' (supportedIn Λ : Set _)
      one_mem' := ⟨0, zero_mem _, linkChar_zero p r⟩
      mul_mem' := by
        rintro _ _ ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
        exact ⟨k + k', add_mem hk hk', linkChar_add p r k k'⟩ } with hMo
  set 𝒮 := Algebra.adjoin ℂ (Mo : Set (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ))
  have hsingle (b : CubicalCell X (Fin (n + 1)) 1) (m : ℤ)
      (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      linkChar p r (Pi.single b m) c = ((linkField c b : Circle) : ℂ) ^ m := by
    rw [linkChar, Finset.prod_eq_single b (fun b' _ hb' ↦ by simp [hb']) (by simp)]
    simp
  have hsupp (b : CubicalCell X (Fin (n + 1)) 1) (hb : b ∈ Λ) (m : ℤ) :
      (Pi.single b m : CubicalCell X (Fin (n + 1)) 1 → ℤ) ∈ supportedIn Λ := fun b' hb' ↦ by
    rw [Pi.single_apply, ite_eq_right fun h : b' = b ↦ hb' (h ▸ hb)]
  have hconst (z : ℂ) : (fun _ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦ z) ∈ 𝒮 := by
    have h : (fun _ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦ z) = z • 1 := by
      funext c
      simp
    rw [h]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) z
  have hmem : f ∈ 𝒮 := by
    refine Algebra.adjoin_induction (fun g hg ↦ ?_) (fun q ↦ ?_) (fun g g' _ _ hg hg' ↦ ?_)
      (fun g g' _ _ hg hg' ↦ ?_) hf
    · rcases hg with ⟨z, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hconst z
      · refine Algebra.subset_adjoin ⟨Pi.single b 1, hsupp b hb 1, funext fun c ↦ ?_⟩
        rw [hsingle, zpow_one]
      · refine Algebra.subset_adjoin ⟨Pi.single b (-1), hsupp b hb (-1), funext fun c ↦ ?_⟩
        rw [hsingle, _root_.zpow_neg_one]
        exact (Circle.coe_inv _).symm
    · have h : algebraMap ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) q =
          fun _ ↦ (q : ℂ) := by
        funext c
        simp
      rw [h]
      exact hconst _
    · exact add_mem hg hg'
    · exact mul_mem hg hg'
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hmem
  exact hmem

omit [AddCommGroup X] [Fintype X] in
/-- **The character expansion with tracked support, for any family of characters** `χ` (a
homomorphism from exponents to functions on `C`): if every coefficient of `y` evaluates to a
combination of the characters of `K`, then at every point `y` is a finite sum `∑ᵢ χ_{kᵢ}(c) Ψᵢ`
with `kᵢ ∈ K` and `Ψᵢ` generated by the same fields `Q`. -/
theorem exists_mapRingHom_eq_sum_char {C A : Type*} [AddCommMonoid A] (χ : A → C → ℂ)
    (hχ0 : χ 0 = 1) (hχ : ∀ k k', χ (k + k') = χ k * χ k') {R₀ : Type*} [CommRing R₀] {I : Type*}
    [Finite I] (ev : C → R₀ →+* ℂ) (K : AddSubmonoid A)
    (hK : ∀ f : R₀, (fun c ↦ ev c f) ∈ Submodule.span ℂ (χ '' (K : Set _)))
    {Q : Set I} {y : ExteriorAlgebra R₀ (I → R₀)}
    (hy : y ∈ Algebra.adjoin R₀ ((fun q ↦ ι R₀ (Pi.basisFun R₀ I q)) '' Q)) :
    ∃ (N : ℕ) (k : Fin N → A) (Ψ : Fin N → ExteriorAlgebra ℂ (I → ℂ)), (∀ i, k i ∈ K) ∧
      (∀ i, Ψ i ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ I q)) '' Q)) ∧
      ∀ c, mapRingHom (ev c) y = ∑ i, χ (k i) c • Ψ i := by
  classical
  set 𝔄 := Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ I q)) '' Q)
  obtain ⟨G, hG⟩ : ∃ G : Set (C → ExteriorAlgebra ℂ (I → ℂ)), ∀ g, g ∈ G ↔
        ∃ k ∈ K, ∃ Ψ ∈ 𝔄, g = fun c ↦ χ k c • Ψ :=
    ⟨{g | ∃ k ∈ K, ∃ Ψ ∈ 𝔄, g = fun c ↦ χ k c • Ψ}, fun _ ↦ Iff.rfl⟩
  have hGG : G * G ⊆ G := by
    rintro _ ⟨g, hg, g', hg', rfl⟩
    obtain ⟨k, hk, Ψ, hΨ, rfl⟩ := (hG g).1 hg
    obtain ⟨k', hk', Ψ', hΨ', rfl⟩ := (hG g').1 hg'
    refine (hG _).2 ⟨k + k', add_mem hk hk', Ψ * Ψ', mul_mem hΨ hΨ', funext fun c ↦ ?_⟩
    simp only [Pi.mul_apply, hχ, smul_mul_smul_comm]
  obtain ⟨L, hL⟩ : ∃ L : (C → ℂ) →ₗ[ℂ] (C → ExteriorAlgebra ℂ (I → ℂ)),
      ∀ g c, L g c = g c • (1 : ExteriorAlgebra ℂ (I → ℂ)) :=
    ⟨{ toFun := fun g c ↦ g c • (1 : ExteriorAlgebra ℂ (I → ℂ))
       map_add' := fun g g' ↦ funext fun c ↦ add_smul _ _ _
       map_smul' := fun a g ↦ funext fun c ↦ mul_smul _ _ _ }, fun _ _ ↦ rfl⟩
  have hmul : ∀ f ∈ Submodule.span ℂ G, ∀ f' ∈ Submodule.span ℂ G,
      f * f' ∈ Submodule.span ℂ G := by
    intro f hf f' hf'
    induction hf using Submodule.span_induction with
    | mem g hg =>
      induction hf' using Submodule.span_induction with
      | mem g' hg' => exact Submodule.subset_span (hGG (Set.mul_mem_mul hg hg'))
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  have hspan : (fun c ↦ mapRingHom (ev c) y) ∈ Submodule.span ℂ G := by
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun f ↦ ?_) (fun x x' _ _ hx hx' ↦ ?_)
      (fun x x' _ _ hx hx' ↦ ?_) hy
    · obtain ⟨q, hq, rfl⟩ := hx
      refine Submodule.subset_span ((hG _).2 ⟨0, zero_mem _, ι ℂ (Pi.basisFun ℂ I q),
        Algebra.subset_adjoin ⟨q, hq, rfl⟩, funext fun c ↦ ?_⟩)
      rw [mapRingHom_ι_basisFun, hχ0, Pi.one_apply, one_smul]
    · have h1 : (fun c ↦ mapRingHom (ev c) (algebraMap R₀ (ExteriorAlgebra R₀ (I → R₀)) f)) =
          L fun c ↦ ev c f := by
        funext c
        rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, hL]
      rw [h1]
      have h2 := Submodule.mem_map_of_mem (f := L) (hK f)
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact (hG _).2 ⟨k, hk, 1, one_mem _, funext fun c ↦ hL _ c⟩
    · have h : (fun c ↦ mapRingHom (ev c) (x + x')) =
          (fun c ↦ mapRingHom (ev c) x) + fun c ↦ mapRingHom (ev c) x' :=
        funext fun c ↦ map_add _ _ _
      rw [h]
      exact add_mem hx hx'
    · have h : (fun c ↦ mapRingHom (ev c) (x * x')) =
          (fun c ↦ mapRingHom (ev c) x) * fun c ↦ mapRingHom (ev c) x' :=
        funext fun c ↦ map_mul _ _ _
      rw [h]
      exact hmul _ hx _ hx'
  obtain ⟨N, a, g, hg⟩ := Submodule.mem_span_set'.1 hspan
  choose k hk Ψ hΨ hkΨ using fun i ↦ (hG _).1 (g i).2
  refine ⟨N, k, fun i ↦ a i • Ψ i, hk, fun i ↦ Subalgebra.smul_mem _ (hΨ i) _, fun c ↦ ?_⟩
  have hc := congrFun hg c
  simp only [Finset.sum_apply, Pi.smul_apply] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hkΨ i, smul_comm]

/-- **The character expansion with tracked support** ([LP1, §8.2]): if every coefficient of `y`
evaluates to a combination of link characters from `K`, then at every configuration `y` is a
finite sum `∑ᵢ χ_{kᵢ}(c) Ψᵢ` with `kᵢ ∈ K` and `Ψᵢ` generated by the same fields `Q`. -/
theorem exists_mapRingHom_eq_sum_linkChar {R₀ : Type*} [CommRing R₀] {I : Type*} [Finite I]
    (ev : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → R₀ →+* ℂ)
    (K : AddSubmonoid (CubicalCell X (Fin (n + 1)) 1 → ℤ))
    (hK : ∀ f : R₀, (fun c ↦ ev c f) ∈ Submodule.span ℂ (linkChar p r '' (K : Set _)))
    {Q : Set I} {y : ExteriorAlgebra R₀ (I → R₀)}
    (hy : y ∈ Algebra.adjoin R₀ ((fun q ↦ ι R₀ (Pi.basisFun R₀ I q)) '' Q)) :
    ∃ (N : ℕ) (k : Fin N → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin N → ExteriorAlgebra ℂ (I → ℂ)), (∀ i, k i ∈ K) ∧
      (∀ i, Ψ i ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ I q)) '' Q)) ∧
      ∀ c, mapRingHom (ev c) y = ∑ i, linkChar p r (k i) c • Ψ i :=
  exists_mapRingHom_eq_sum_char (linkChar p r) (linkChar_zero p r) (linkChar_add p r) ev K hK hy

end Characters

/-! ### Planes and layers -/

section Planes

/-- **The layer of a plane**: `j ↦ m j` from the planes modulo `N'` to the layers modulo `m N'`
(`m = 2n + 2` thin layers per plane). -/
def planeEmbedding (m N' : ℕ) : ZMod N' →+ ZMod (m * N') :=
  ZMod.lift N' ⟨zmultiplesHom (ZMod (m * N')) (m : ZMod (m * N')), by
    simp only [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul]
    rw [mul_comm, ← Nat.cast_mul, ZMod.natCast_self]⟩

theorem planeEmbedding_intCast (m N' : ℕ) (z : ℤ) :
    planeEmbedding m N' (z : ZMod N') = ((z * m : ℤ) : ZMod (m * N')) := by
  rw [planeEmbedding, ZMod.lift_coe]
  simp [zmultiplesHom_apply, zsmul_eq_mul]

theorem planeEmbedding_injective {m N' : ℕ} (hm : 0 < m) [NeZero N'] :
    Function.Injective (planeEmbedding m N') := by
  rw [injective_iff_map_eq_zero]
  intro j hj
  rw [← ZMod.intCast_zmod_cast j, planeEmbedding_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    at hj
  rw [← ZMod.intCast_zmod_cast j, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast at hj
  rw [mul_comm (m : ℤ)] at hj
  exact (mul_dvd_mul_iff_right hm').1 hj

variable {n : ℕ} {X : Type*} [AddCommGroup X] {N : ℕ}

/-- **The layer height** `(2n + 2) H` of a plane height `H`, modulo `(2n + 2) N`. -/
def layerHeight (n : ℕ) (H : X →+ ZMod N) : X →+ ZMod ((2 * n + 2) * N) :=
  (planeEmbedding (2 * n + 2) N).comp H

theorem layerHeight_apply (H : X →+ ZMod N) (x : X) :
    layerHeight n H x = planeEmbedding (2 * n + 2) N (H x) :=
  rfl

theorem layerHeight_apply_eq {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N} {μ : Fin (n + 1)}
    (hH : ∀ v, H (p v) = (v μ : ZMod N)) (v : Fin (n + 1) → ℤ) :
    layerHeight n H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod ((2 * n + 2) * N)) := by
  rw [layerHeight_apply, hH, planeEmbedding_intCast]
  push_cast
  ring

theorem planeEmbedding_add_one (j : ZMod N) :
    planeEmbedding (2 * n + 2) N (j + 1) =
      planeEmbedding (2 * n + 2) N j + ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * N)) := by
  rw [map_add, ← Int.cast_one, planeEmbedding_intCast]
  push_cast
  ring

theorem planeEmbedding_sub_one (j : ZMod N) :
    planeEmbedding (2 * n + 2) N (j - 1) =
      planeEmbedding (2 * n + 2) N j - ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * N)) := by
  rw [map_sub, ← Int.cast_one, planeEmbedding_intCast]
  push_cast
  ring

/-- `2n + 2 ≠ 0` modulo `(2n + 2) N` for `N ≥ 2`. -/
theorem natCast_ne_zero_of_two_le (hN : 2 ≤ N) :
    ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * N)) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  nlinarith

end Planes

/-! ### Distinguished plaquettes of the spatial links of a plane -/

section Plaquettes

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X]
  (p : (Fin (n + 1) → ℤ) →+ X) {N' : ℕ} (H : X →+ ZMod N') (μ : Fin (n + 1))

/-- **The spatial links of the plane `j`.** -/
noncomputable def planeLinks (j : ZMod N') : Finset (CubicalCell X (Fin (n + 1)) 1) :=
  Finset.univ.filter fun b ↦ H (linkEquiv.symm b).1 = j ∧ (linkEquiv.symm b).2 ≠ μ

omit [Fintype X] in
/-- **The plane shift lives on the spatial links of the next plane.** -/
theorem planeShift_eq_zero_of_notMem {j : ZMod N'} (δ : CubicalCell X (Fin (n + 1)) 1 → ℤ)
    {b : CubicalCell X (Fin (n + 1)) 1} [Fintype X] (hb : b ∉ planeLinks H μ (j + 1)) :
    planeShift (fun ν ↦ p (Pi.single ν 1)) H μ j δ b = 0 := by
  rw [planeShift, ite_eq_right]
  intro h
  exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

omit [Fintype X] in
/-- **The downward plane shift lives on the spatial links of the preceding plane.** -/
theorem planeShiftDown_eq_zero_of_notMem {j : ZMod N'} (δ : CubicalCell X (Fin (n + 1)) 1 → ℤ)
    {b : CubicalCell X (Fin (n + 1)) 1} [Fintype X] (hb : b ∉ planeLinks H μ (j - 1)) :
    planeShiftDown (fun ν ↦ p (Pi.single ν 1)) H μ j δ b = 0 := by
  rw [planeShiftDown, ite_eq_right]
  intro h
  exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- **The electric plaquettes of the spatial links of a plane** ([LP1, §8.3]): each spatial link
`b = (x, ν)` of the plane `j` spans with the normal `μ` a plaquette on which an integer cochain
supported on these links has the coboundary `± u_b`. -/
theorem exists_plaquette_planeLinks (hn : 0 < n) (hH : ∀ v, H (p v) = (v μ : ZMod N'))
    (h1 : (1 : ZMod N') ≠ 0) (j : ZMod N') :
    ∃ (σS : CubicalCell X (Fin (n + 1)) 1 → CubicalCell X (Fin (n + 1)) 2)
      (sS : CubicalCell X (Fin (n + 1)) 1 → ℤ), (∀ b ∈ planeLinks H μ j, sS b ≠ 0) ∧
      ∀ u : CubicalCell X (Fin (n + 1)) 1 → ℤ, (∀ b ∉ planeLinks H μ j, u b = 0) →
        ∀ b ∈ planeLinks H μ j, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 u (σS b) =
          sS b * u b := by
  classical
  have h01 : (⟨0, by omega⟩ : Fin (n + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 zero_lt_one
  refine ⟨fun b ↦ if h : (linkEquiv.symm b).2 < μ then
      plaquetteEquiv ((linkEquiv.symm b).1, ⟨((linkEquiv.symm b).2, μ), h⟩)
    else if h' : μ < (linkEquiv.symm b).2 then
      plaquetteEquiv ((linkEquiv.symm b).1, ⟨(μ, (linkEquiv.symm b).2), h'⟩)
    else plaquetteEquiv ((linkEquiv.symm b).1, ⟨(_, _), h01⟩),
    fun b ↦ if (linkEquiv.symm b).2 < μ then 1 else -1, fun b _ ↦ by
      dsimp only
      split_ifs <;> decide,
    fun u hu b hb ↦ ?_⟩
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  have hb' := (Finset.mem_filter.1 hb).2
  simp only [Equiv.symm_apply_apply] at hb' ⊢
  have hlink (y : X) (ν' : Fin (n + 1)) (h : H y ≠ j ∨ ν' = μ) : u (linkEquiv (y, ν')) = 0 :=
    hu _ fun hm ↦ by
      have := (Finset.mem_filter.1 hm).2
      simp only [Equiv.symm_apply_apply] at this
      rcases h with h | h
      · exact h this.1
      · exact this.2 h
  have hup : H (x + p (Pi.single μ 1)) ≠ j := by
    rw [map_add, hH, Pi.single_eq_same, hb'.1]
    intro h
    exact h1 (by simpa using h)
  rcases lt_or_gt_of_ne hb'.2 with hlt | hgt
  · rw [dite_eq_left hlt, ite_eq_left hlt, coboundary_one_apply, hlink _ μ (.inr rfl),
      hlink (x + p (Pi.single μ 1)) ν (.inl hup), hlink x μ (.inr rfl)]
    ring
  · rw [dite_eq_right (not_lt.2 hgt.le), dite_eq_left hgt, ite_eq_right (not_lt.2 hgt.le),
      coboundary_one_apply, hlink x μ (.inr rfl), hlink _ μ (.inr rfl),
      hlink (x + p (Pi.single μ 1)) ν (.inl hup)]
    ring

end Plaquettes

/-! ### The selected expansion -/

section Selected

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- A bounded measurable scalar times a fixed Grassmann element has an integrable Berezin
integral against the chamber weight. -/
theorem integrable_berezin_smul (hr : 0 < r)
    {f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ c, ‖f c‖ ≤ C)
    (Ψ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * (f c • Ψ)))
        (maxwellMeasure p r) := by
  obtain ⟨K, hK⟩ := exists_norm_berezin_exp_gaussianForm_chamberDirac_mul_le p γ w ρ M Ψ
  exact integrable_berezin_of_eq_mul p γ w ρ M τ hr hf
    (measurable_berezin_chamberDirac p γ w ρ M τ Ψ) hC (fun c ↦ hK _)
    (fun c ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

/-- **The selected expansion** ([LP1, eq:diag-lowest-plane-charge]): an integrand `y` generated
by the fields `Q`, whose coefficients evaluate to combinations of link characters from `K`, has
the same functional, against every bounded measurable function `Φ` of the field strength, as a
finite sum `∑ᵢ aᵢ χ_{kᵢ} e_{Sᵢ}` of characters `kᵢ ∈ K` times monomials `Sᵢ ⊆ Q` whose charge is
the divergence of `kᵢ` at every photon site. -/
theorem exists_chamberFunctional_eq_sum_selected (hr : 0 < r) {R₀ : Type*} [CommRing R₀]
    (ev : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → R₀ →+* ℂ)
    (K : AddSubmonoid (CubicalCell X (Fin (n + 1)) 1 → ℤ))
    (hK : ∀ f : R₀, (fun c ↦ ev c f) ∈ Submodule.span ℂ (linkChar p r '' (K : Set _)))
    {Q : Set (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)}
    {y : ExteriorAlgebra R₀ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → R₀)}
    (hy : y ∈ Algebra.adjoin R₀ ((fun q ↦ ι R₀ (Pi.basisFun R₀ _ q)) '' Q)) :
    ∃ (N : ℕ) (k : Fin N → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (sel : Finset (Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)))
      (a : Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) → ℂ),
      (∀ i, k i ∈ K) ∧ (∀ x ∈ sel, (x.2 : Set _) ⊆ Q) ∧
      (∀ x ∈ sel, ∀ v, codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 (k x.1) (vertexEquiv v) =
        fieldCharge x.2 v) ∧
      ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
        Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
          Φ (fieldStrength _ r 1 c)) →
        (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
          ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) • mapRingHom (ev c) y) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
            ∑ x : sel, linkChar p r (k x.1.1) c •
              (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2)) := by
  classical
  obtain ⟨N, k, Ψ, hk, hΨ, hy'⟩ := exists_mapRingHom_eq_sum_linkChar p r ev K hK hy
  set B := Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)
  set sel : Finset (Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun x ↦ B.ExteriorAlgebra.repr (Ψ x.1) x.2 ≠ 0 ∧
      ∀ v, codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 (k x.1) (vertexEquiv v) =
        fieldCharge x.2 v with hsel
  refine ⟨N, k, sel, fun x ↦ B.ExteriorAlgebra.repr (Ψ x.1) x.2, hk, fun x hx ↦ ?_,
    fun x hx v ↦ ?_, fun Φ hΦm hΦb ↦ ?_⟩
  · exact (mem_adjoin_iff_forall_repr (b := B)).1 (hΨ _) _ (Finset.mem_filter.1 hx).2.1
  · exact (Finset.mem_filter.1 hx).2.2 v
  obtain ⟨C, hC⟩ := hΦb
  set term : Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) →
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
    fun x c ↦ Φ (fieldStrength _ r 1 c) • (linkChar p r (k x.1) c •
      (B.ExteriorAlgebra.repr (Ψ x.1) x.2 • B.ExteriorAlgebra x.2)) with hterm
  have hterm' (x : Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
      (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      term x c = (Φ (fieldStrength _ r 1 c) * linkChar p r (k x.1) c *
        B.ExteriorAlgebra.repr (Ψ x.1) x.2) • B.ExteriorAlgebra x.2 := by
    simp only [hterm, smul_smul, mul_assoc]
  have hint (x : Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
      Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
        (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * term x c))
          (maxwellMeasure p r) := by
    simp only [hterm']
    refine integrable_berezin_smul p γ w ρ M τ hr
      ((hΦm.mul (measurable_linkChar p r _)).mul_const _)
      (C := C * 1 * ‖B.ExteriorAlgebra.repr (Ψ x.1) x.2‖) (fun c ↦ ?_) _
    rw [norm_mul, Pi.mul_apply, norm_mul, norm_linkChar]
    gcongr
    exact hC c
  have hzero (x : Fin N × Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
      (hx : x ∉ sel) : chamberFunctional p γ w ρ M τ r (term x) = 0 := by
    have hsplit : term x = B.ExteriorAlgebra.repr (Ψ x.1) x.2 • fun c ↦
        Φ (fieldStrength _ r 1 c) • (linkChar p r (k x.1) c • B.ExteriorAlgebra x.2) := by
      funext c
      simp only [hterm, Pi.smul_apply, smul_comm _ (B.ExteriorAlgebra.repr (Ψ x.1) x.2)]
    rw [hsplit, chamberFunctional_smul]
    simp only [hsel, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      not_and_or, not_not, not_forall] at hx
    rcases hx with h0 | ⟨v, hv⟩
    · rw [h0, zero_mul]
    · rw [chamberFunctional_basis_eq_zero p γ w ρ M τ hr Φ (k x.1) x.2 hv, mul_zero]
  have hΨsum (i : Fin N) : Ψ i = ∑ S, B.ExteriorAlgebra.repr (Ψ i) S • B.ExteriorAlgebra S := by
    exact (B.ExteriorAlgebra.sum_repr (Ψ i)).symm
  have hexp : (fun c ↦ Φ (fieldStrength _ r 1 c) • mapRingHom (ev c) y) =
      fun c ↦ ∑ x ∈ Finset.univ ×ˢ Finset.univ, term x c := by
    funext c
    rw [hy' c, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hΨsum i, Finset.smul_sum, Finset.smul_sum]
  have hsum : (fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ x : sel, linkChar p r (k x.1.1) c •
      (B.ExteriorAlgebra.repr (Ψ x.1.1) x.1.2 • B.ExteriorAlgebra x.1.2)) =
      fun c ↦ ∑ x ∈ sel, term x c := by
    funext c
    rw [Finset.smul_sum, ← Finset.sum_coe_sort sel]
  rw [hexp, chamberFunctional_sum p γ w ρ M τ r _ _ fun x _ ↦ hint x, hsum,
    chamberFunctional_sum p γ w ρ M τ r _ _ fun x _ ↦ hint x]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ hzero x hx).symm

end Selected

/-! ### The lowest-plane step -/

section Step

open AddMonoidAlgebra

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

variable (r) in
/-- **The real shift `(2π/r) κ` of an integer link cochain.** -/
noncomputable def intShift (κ : CubicalCell X (Fin (n + 1)) 1 → ℤ) :
    CubicalCell X (Fin (n + 1)) 1 → ℝ :=
  fun b ↦ 2 * Real.pi / r * (κ b : ℝ)

/-- **The expansion of the lowest-plane step** ([LP1, §8.3], before eq:diag-outer-polynomial):
the upward maps of the thick layer `j` and the gauge selection turn `y` into finitely many terms
`χ_{kₐ} Ψₐ` with `kₐ` supported in `Λ`, `Ψₐ` without fields over the plane `j`, and
`d* kₐ = 0` on the plane `j`, with the same functional against every bounded measurable function
`Φ` of the field strength. -/
theorem exists_lowestPlane_expansion (hr : 0 < r)
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 2 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (v μ : ZMod N)) (W : Set (ZMod N)) (j : ZMod N) (hW : j ∈ W)
    (hW' : j + 1 ∈ W) (Λ : Set (CubicalCell X (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell X (Fin (n + 1)) 1, H b.site = j → b ∈ Λ)
    {y : ExteriorAlgebra (linkSubring p r 𝒜 Λ)
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → linkSubring p r 𝒜 Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 | H (ofLex q).1.1.1 ∈ W})) :
    ∃ (m : ℕ) (k : Fin m → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin m → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)),
      (∀ a, k a ∈ supportedIn Λ) ∧
      (∀ a, Ψ a ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)) ''
        {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
          H (ofLex q).1.1.1 ∈ W ∧ H (ofLex q).1.1.1 ≠ j})) ∧
      (∀ a x, H x = j →
        codiff (R := ℤ) (fun ν ↦ p (Pi.single ν 1)) 0 (k a) (vertexEquiv x) = 0) ∧
      ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
        Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
          Φ (fieldStrength _ r 1 c)) →
        (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
          ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
            mapRingHom (coeffEval p r 𝒜 c) (mapRingHom (linkSubring p r 𝒜 Λ).subtype y)) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
            ∑ a, linkChar p r (k a) c • Ψ a) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hι : Function.Injective (planeEmbedding (2 * n + 2) N) :=
    planeEmbedding_injective (by omega)
  have hyL : y ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
        layerHeight n H (ofLex q).1.1.1 ∈ planeEmbedding (2 * n + 2) N '' W}) := by
    refine Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy
    exact ⟨_, hq, rfl⟩
  refine (exists_chamberFunctional_thickLayer_eq p M τ r h𝒜 hγ hw hρ (by nlinarith)
    (layerHeight n H) μ (layerHeight_apply_eq hH) (natCast_ne_zero_of_two_le hN)
    (planeEmbedding (2 * n + 2) N '' W) (planeEmbedding (2 * n + 2) N j) ⟨j, hW, rfl⟩
    (by rw [← planeEmbedding_add_one]; exact ⟨j + 1, hW', rfl⟩) Λ
    (fun b hb ↦ hΛ b (hι hb)) hyL).elim fun y' hy' ↦ ?_
  have hy'' : y' ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
        H (ofLex q).1.1.1 ∈ W ∧ H (ofLex q).1.1.1 ≠ j}) := by
    refine Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy'.1
    obtain ⟨⟨w', hw', hw'q⟩, hne⟩ := hq
    exact ⟨hι hw'q ▸ hw', fun h ↦ hne (congrArg (planeEmbedding (2 * n + 2) N) h)⟩
  have hK : ∀ f : linkSubring p r 𝒜 Λ,
      (fun c ↦ ((coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) f) ∈
        Submodule.span ℂ (linkChar p r '' (supportedIn Λ : Set _)) := fun f ↦
    mem_span_linkChar_supportedIn p r ((mem_linkSubring p r).1 f.2)
  refine (exists_chamberFunctional_eq_sum_selected p γ w ρ M τ hr
    (fun c ↦ (coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) (supportedIn Λ) hK
    hy'').elim fun N₀ h ↦ h.elim fun k h ↦ h.elim fun sel h ↦ h.elim fun a h ↦ ?_
  have hk := h.1
  have hS := h.2.1
  have hdiv := h.2.2.1
  have hZ := h.2.2.2
  refine ⟨sel.card, fun i ↦ k (sel.equivFin.symm i).1.1, fun i ↦ a (sel.equivFin.symm i).1 •
    (Pi.basisFun ℂ _).ExteriorAlgebra (sel.equivFin.symm i).1.2, fun i ↦ hk _,
    fun i ↦ Subalgebra.smul_mem _ (basis_mem_adjoin _ (hS _ (sel.equivFin.symm i).2)) _,
    fun i x hx ↦ ?_, fun Φ hΦm hΦb ↦ ?_⟩
  · rw [hdiv _ (sel.equivFin.symm i).2 x]
    exact fieldCharge_eq_zero fun q hq hqx ↦ (hS _ (sel.equivFin.symm i).2 hq).2 (hqx ▸ hx)
  · have hfun : (fun c ↦ Φ (fieldStrength _ r 1 c) •
        mapRingHom (coeffEval p r 𝒜 c) (mapRingHom (linkSubring p r 𝒜 Λ).subtype y')) =
        fun c ↦ Φ (fieldStrength _ r 1 c) •
          mapRingHom ((coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) y' :=
      funext fun c ↦ congrArg _ (mapRingHom_mapRingHom _ _ _)
    have hsum : (fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ x : sel, linkChar p r (k x.1.1) c •
        (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2)) =
        fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ i, linkChar p r (k (sel.equivFin.symm i).1.1) c •
          (a (sel.equivFin.symm i).1 •
            (Pi.basisFun ℂ _).ExteriorAlgebra (sel.equivFin.symm i).1.2) :=
      funext fun c ↦ congrArg _ (Equiv.sum_comp sel.equivFin.symm (fun x : sel ↦
        linkChar p r (k x.1.1) c • (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2))).symm
    have h1 := hy'.2 fun c ↦ Φ (fieldStrength _ r 1 c)
    have h2 : chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
        mapRingHom ((coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) y') =
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
          ∑ x : sel, linkChar p r (k x.1.1) c •
            (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2)) := hZ Φ hΦm hΦb
    exact h1.trans ((congrArg (chamberFunctional p γ w ρ M τ r) hfun).trans
      (h2.trans (congrArg (chamberFunctional p γ w ρ M τ r) hsum)))

/-- **The lowest-plane step at chamber level** ([LP1, §8.3], the elimination of the lowest plane
`j`): let the integrand `y` have fields over the planes `W ∋ j, j + 1` of the height `H`
(`H (p v) = v_μ` modulo `N ≥ 3`) and coefficients polynomials in the links of `Λ`, where `Λ`
contains the links based in the plane `j` and no link `x → x + e_μ` from the plane `j - 1`.
Then there are finitely many terms `χ_{kₐ} Ψₐ`, `kₐ` supported in `Λ` and `Ψₐ` with no field over
the plane `j`, and integer plane shifts `κₐ` on the spatial links of the plane `j + 1` with
`kₐ + d*dκₐ = 0` on every link based in the plane `j`, such that in every law tilted by `e^{tV}`
(`V` a character expression of the field strength) the outer polynomials `Pₐ` of
[LP1, eq:diag-outer-polynomial] satisfy [LP1, eq:diag-outer-error]:
`|μ^t(y) - ∑ₐ μ^t(Pₐ)| ≤ ∑ₐ (e^{t Cₐ} - 1) Bₐ` whenever `|μ^t(φ_β Pₐ)| ≤ Bₐ` (the a priori bound
[LP1, eq:diag-polynomial-apriori]). -/
theorem exists_lowestPlane_step (hr : 0 < r)
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {N : ℕ} (hN : 3 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (v μ : ZMod N)) (W : Set (ZMod N)) (j : ZMod N) (hW : j ∈ W)
    (hW' : j + 1 ∈ W) (Λ : Set (CubicalCell X (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell X (Fin (n + 1)) 1, H b.site = j → b ∈ Λ)
    (hΛ' : ∀ x, H x = j - 1 → linkEquiv (x, μ) ∉ Λ)
    {y : ExteriorAlgebra (linkSubring p r 𝒜 Λ)
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → linkSubring p r 𝒜 Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 | H (ofLex q).1.1.1 ∈ W})) :
    ∃ (m : ℕ) (k κ : Fin m → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin m → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)),
      (∀ a, k a ∈ supportedIn Λ) ∧
      (∀ a, Ψ a ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)) ''
        {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
          H (ofLex q).1.1.1 ∈ W ∧ H (ofLex q).1.1.1 ≠ j})) ∧
      (∀ a x ν, H x = j → k a (linkEquiv (x, ν)) + codiff (fun ν ↦ p (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (κ a)) (linkEquiv (x, ν)) = 0) ∧
      (∀ a, ∀ b ∉ planeLinks H μ (j + 1), κ a b = 0) ∧
      (∀ a, κ a = planeShift (fun ν ↦ p (Pi.single ν 1)) H μ j (k a)) ∧
      ∀ (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) {t : ℝ}, 0 ≤ t →
        ∀ B : Fin m → ℝ, (∀ a, ∀ β ∈ AddSubmonoid.closure ((shift (fun β ↦ RandomField.pairing β
          (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (κ a)))) cV - cV).coeff.support :
            Set _), ‖chamberFunctional p γ w ρ M τ r (fun c ↦
              (NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV) *
                RandomField.char β : BoundedContinuousFunction (CubicalCell X (Fin (n + 1)) 2 → ℝ)
                  ℂ) (fieldStrength _ r 1 c) •
                outerPolynomial p γ w ρ τ (k a) (Ψ a) (intShift r (κ a)) c) /
            chamberFunctional p γ w ρ M τ r (fun c ↦
              NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
                (fieldStrength _ r 1 c) • 1)‖ ≤ B a) →
        ‖chamberFunctional p γ w ρ M τ r (fun c ↦
            NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
              (fieldStrength _ r 1 c) •
                mapRingHom (coeffEval p r 𝒜 c) (mapRingHom (linkSubring p r 𝒜 Λ).subtype y)) /
            chamberFunctional p γ w ρ M τ r (fun c ↦
              NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
                (fieldStrength _ r 1 c) • 1) -
          ∑ a, chamberFunctional p γ w ρ M τ r (fun c ↦
            NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
              (fieldStrength _ r 1 c) •
                outerPolynomial p γ w ρ τ (k a) (Ψ a) (intShift r (κ a)) c) /
            chamberFunctional p γ w ρ M τ r (fun c ↦
              NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
                (fieldStrength _ r 1 c) • 1)‖ ≤
          ∑ a, (Real.exp (t * l1Norm (shift (fun β ↦ RandomField.pairing β
            (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (κ a)))) cV - cV)) - 1) *
              B a := by
  have h2 : (2 : ZMod N) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_cast, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h1 : (1 : ZMod N) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have hH0 : H (p (Pi.single μ 1)) = 1 := by rw [hH]; simp
  have hHs : ∀ ν, ν ≠ μ → H (p (Pi.single ν 1)) = 0 := fun ν hν ↦ by
    rw [hH, Pi.single_apply, ite_eq_right hν.symm]
    simp
  refine (exists_plaquette_planeLinks p H μ hn hH h1 (j + 1)).elim fun σS h' ↦
    h'.elim fun sS hσS ↦ ?_
  refine (exists_lowestPlane_expansion p γ w ρ M τ hr h𝒜 hγ hw hρ (by omega) H μ hH W j hW hW'
    Λ hΛ hy).elim fun m h ↦ h.elim fun k h ↦ h.elim fun Ψ h ↦ ?_
  refine ⟨m, k, fun i ↦ planeShift (fun ν ↦ p (Pi.single ν 1)) H μ j (k i), Ψ, h.1, h.2.1,
    fun i x ν hx ↦ add_codiff_coboundary_planeShift_eq_zero
      (e := fun ν ↦ p (Pi.single ν 1)) (μ₀ := μ) hH0 hHs h2
      (fun x' hx' ↦ h.1 i _ (hΛ' x' hx')) (fun x' hx' ↦ h.2.2.1 i x' hx') hx ν,
    fun i b hb ↦ planeShift_eq_zero_of_notMem p H μ _ hb, fun _ ↦ rfl, fun cV t ht B hB ↦ ?_⟩
  have hΦm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c) :=
    (NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom
      cV)).continuous.measurable.comp measurable_fieldStrength
  have hΦb : ∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c)‖ ≤ C :=
    ⟨_, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩
  refine (le_of_eq ?_).trans (norm_tilted_sub_sum_outer_le p γ w ρ M τ hr k Ψ
    (S := fun _ ↦ planeLinks H μ (j + 1)) (fun _ ↦ σS) (fun _ ↦ sS) (fun _ ↦ hσS.1) (fun _ ↦ hσS.2)
    (fun i ↦ intShift r (planeShift (fun ν ↦ p (Pi.single ν 1)) H μ j (k i))) (fun i b hb ↦ by
      simp only [intShift, planeShift_eq_zero_of_notMem p H μ _ hb, Int.cast_zero, mul_zero])
    cV ht B hB)
  congr 3
  exact h.2.2.2 _ hΦm hΦb

/-- **The expansion of the highest-plane step** ([LP1, §8.3]): the downward maps of the thick
layer `j` and the gauge selection turn `y` into finitely many terms
`χ_{kₐ} Ψₐ` with `kₐ` supported in `Λ`, `Ψₐ` without fields over the plane `j`, and
`d* kₐ = 0` on the plane `j`, with the same functional against every bounded measurable function
`Φ` of the field strength. -/
theorem exists_highestPlane_expansion (hr : 0 < r)
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 2 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (v μ : ZMod N)) (W : Set (ZMod N)) (j : ZMod N) (hW : j ∈ W)
    (hW' : j - 1 ∈ W) (Λ : Set (CubicalCell X (Fin (n + 1)) 1))
    (hΛ : ∀ x ν, H x = j → ν ≠ μ → linkEquiv (x, ν) ∈ Λ)
    (hΛ' : ∀ x, H x = j - 1 → linkEquiv (x, μ) ∈ Λ)
    {y : ExteriorAlgebra (linkSubring p r 𝒜 Λ)
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → linkSubring p r 𝒜 Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 | H (ofLex q).1.1.1 ∈ W})) :
    ∃ (m : ℕ) (k : Fin m → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin m → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)),
      (∀ a, k a ∈ supportedIn Λ) ∧
      (∀ a, Ψ a ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)) ''
        {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
          H (ofLex q).1.1.1 ∈ W ∧ H (ofLex q).1.1.1 ≠ j})) ∧
      (∀ a x, H x = j →
        codiff (R := ℤ) (fun ν ↦ p (Pi.single ν 1)) 0 (k a) (vertexEquiv x) = 0) ∧
      ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
        Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
          Φ (fieldStrength _ r 1 c)) →
        (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
          ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
            mapRingHom (coeffEval p r 𝒜 c) (mapRingHom (linkSubring p r 𝒜 Λ).subtype y)) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
            ∑ a, linkChar p r (k a) c • Ψ a) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hι : Function.Injective (planeEmbedding (2 * n + 2) N) :=
    planeEmbedding_injective (by omega)
  have hyL : y ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
        layerHeight n H (ofLex q).1.1.1 ∈ planeEmbedding (2 * n + 2) N '' W}) := by
    refine Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy
    exact ⟨_, hq, rfl⟩
  refine (exists_chamberFunctional_thickLayer_down_eq p M τ r h𝒜 hγ hw hρ (by nlinarith)
    (layerHeight n H) μ (layerHeight_apply_eq hH) (natCast_ne_zero_of_two_le hN)
    (planeEmbedding (2 * n + 2) N '' W) (planeEmbedding (2 * n + 2) N j) ⟨j, hW, rfl⟩
    (by rw [← planeEmbedding_sub_one]; exact ⟨j - 1, hW', rfl⟩) Λ
    (fun x ν hx hν ↦ hΛ x ν (hι hx) hν)
    (fun x hx ↦ hΛ' x (hι (by rw [planeEmbedding_sub_one]; exact hx))) hyL).elim fun y' hy' ↦ ?_
  have hy'' : y' ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
        H (ofLex q).1.1.1 ∈ W ∧ H (ofLex q).1.1.1 ≠ j}) := by
    refine Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy'.1
    obtain ⟨⟨w', hw', hw'q⟩, hne⟩ := hq
    exact ⟨hι hw'q ▸ hw', fun h ↦ hne (congrArg (planeEmbedding (2 * n + 2) N) h)⟩
  have hK : ∀ f : linkSubring p r 𝒜 Λ,
      (fun c ↦ ((coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) f) ∈
        Submodule.span ℂ (linkChar p r '' (supportedIn Λ : Set _)) := fun f ↦
    mem_span_linkChar_supportedIn p r ((mem_linkSubring p r).1 f.2)
  refine (exists_chamberFunctional_eq_sum_selected p γ w ρ M τ hr
    (fun c ↦ (coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) (supportedIn Λ) hK
    hy'').elim fun N₀ h ↦ h.elim fun k h ↦ h.elim fun sel h ↦ h.elim fun a h ↦ ?_
  have hk := h.1
  have hS := h.2.1
  have hdiv := h.2.2.1
  have hZ := h.2.2.2
  refine ⟨sel.card, fun i ↦ k (sel.equivFin.symm i).1.1, fun i ↦ a (sel.equivFin.symm i).1 •
    (Pi.basisFun ℂ _).ExteriorAlgebra (sel.equivFin.symm i).1.2, fun i ↦ hk _,
    fun i ↦ Subalgebra.smul_mem _ (basis_mem_adjoin _ (hS _ (sel.equivFin.symm i).2)) _,
    fun i x hx ↦ ?_, fun Φ hΦm hΦb ↦ ?_⟩
  · rw [hdiv _ (sel.equivFin.symm i).2 x]
    exact fieldCharge_eq_zero fun q hq hqx ↦ (hS _ (sel.equivFin.symm i).2 hq).2 (hqx ▸ hx)
  · have hfun : (fun c ↦ Φ (fieldStrength _ r 1 c) •
        mapRingHom (coeffEval p r 𝒜 c) (mapRingHom (linkSubring p r 𝒜 Λ).subtype y')) =
        fun c ↦ Φ (fieldStrength _ r 1 c) •
          mapRingHom ((coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) y' :=
      funext fun c ↦ congrArg _ (mapRingHom_mapRingHom _ _ _)
    have hsum : (fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ x : sel, linkChar p r (k x.1.1) c •
        (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2)) =
        fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ i, linkChar p r (k (sel.equivFin.symm i).1.1) c •
          (a (sel.equivFin.symm i).1 •
            (Pi.basisFun ℂ _).ExteriorAlgebra (sel.equivFin.symm i).1.2) :=
      funext fun c ↦ congrArg _ (Equiv.sum_comp sel.equivFin.symm (fun x : sel ↦
        linkChar p r (k x.1.1) c • (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2))).symm
    have h1 := hy'.2 fun c ↦ Φ (fieldStrength _ r 1 c)
    have h2 : chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
        mapRingHom ((coeffEval p r 𝒜 c).comp (linkSubring p r 𝒜 Λ).subtype) y') =
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
          ∑ x : sel, linkChar p r (k x.1.1) c •
            (a x • (Pi.basisFun ℂ _).ExteriorAlgebra x.1.2)) := hZ Φ hΦm hΦb
    exact h1.trans ((congrArg (chamberFunctional p γ w ρ M τ r) hfun).trans
      (h2.trans (congrArg (chamberFunctional p γ w ρ M τ r) hsum)))

/-- **The highest-plane step at chamber level** ([LP1, §8.3], the elimination of the highest plane
`j` by the downward maps and a shift in the plane `j - 1`): let `y` have fields over the planes
`W ∋ j, j - 1` and coefficients polynomials in the links of `Λ`, where `Λ` contains the spatial
links of the plane `j` and the temporal links entering it, and no temporal link leaving it. Then
finitely many terms `χ_{kₐ} Ψₐ` without fields over the plane `j`, with downward plane shifts `κₐ`
on the spatial links of the plane `j - 1` such that `kₐ + d*dκₐ` vanishes on the plane `j` and on
the temporal links entering it, satisfy [LP1, eq:diag-outer-error] in every tilted law, whenever
`|μ^t(φ_β Pₐ)| ≤ Bₐ` (the a priori bound [LP1, eq:diag-polynomial-apriori]). -/
theorem exists_highestPlane_step (hr : 0 < r)
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {N : ℕ} (hN : 3 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (v μ : ZMod N)) (W : Set (ZMod N)) (j : ZMod N) (hW : j ∈ W)
    (hW' : j - 1 ∈ W) (Λ : Set (CubicalCell X (Fin (n + 1)) 1))
    (hΛ : ∀ x ν, H x = j → ν ≠ μ → linkEquiv (x, ν) ∈ Λ)
    (hΛ' : ∀ x, H x = j - 1 → linkEquiv (x, μ) ∈ Λ)
    (hΛ'' : ∀ x, H x = j → linkEquiv (x, μ) ∉ Λ)
    {y : ExteriorAlgebra (linkSubring p r 𝒜 Λ)
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → linkSubring p r 𝒜 Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring p r 𝒜 Λ) ((fun q ↦ ι (linkSubring p r 𝒜 Λ)
      (Pi.basisFun (linkSubring p r 𝒜 Λ) (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 | H (ofLex q).1.1.1 ∈ W})) :
    ∃ (m : ℕ) (k κ : Fin m → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin m → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)),
      (∀ a, k a ∈ supportedIn Λ) ∧
      (∀ a, Ψ a ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)) ''
        {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
          H (ofLex q).1.1.1 ∈ W ∧ H (ofLex q).1.1.1 ≠ j})) ∧
      (∀ a x ν, (H x = j ∨ H x = j - 1 ∧ ν = μ) → k a (linkEquiv (x, ν)) +
        codiff (fun ν ↦ p (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (κ a)) (linkEquiv (x, ν)) = 0) ∧
      (∀ a, ∀ b ∉ planeLinks H μ (j - 1), κ a b = 0) ∧
      (∀ a, κ a = planeShiftDown (fun ν ↦ p (Pi.single ν 1)) H μ j (k a)) ∧
      ∀ (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) {t : ℝ}, 0 ≤ t →
        ∀ B : Fin m → ℝ, (∀ a, ∀ β ∈ AddSubmonoid.closure ((shift (fun β ↦ RandomField.pairing β
          (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (κ a)))) cV - cV).coeff.support :
            Set _), ‖chamberFunctional p γ w ρ M τ r (fun c ↦
              (NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV) *
                RandomField.char β : BoundedContinuousFunction (CubicalCell X (Fin (n + 1)) 2 → ℝ)
                  ℂ) (fieldStrength _ r 1 c) •
                outerPolynomial p γ w ρ τ (k a) (Ψ a) (intShift r (κ a)) c) /
            chamberFunctional p γ w ρ M τ r (fun c ↦
              NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
                (fieldStrength _ r 1 c) • 1)‖ ≤ B a) →
        ‖chamberFunctional p γ w ρ M τ r (fun c ↦
            NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
              (fieldStrength _ r 1 c) •
                mapRingHom (coeffEval p r 𝒜 c) (mapRingHom (linkSubring p r 𝒜 Λ).subtype y)) /
            chamberFunctional p γ w ρ M τ r (fun c ↦
              NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
                (fieldStrength _ r 1 c) • 1) -
          ∑ a, chamberFunctional p γ w ρ M τ r (fun c ↦
            NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
              (fieldStrength _ r 1 c) •
                outerPolynomial p γ w ρ τ (k a) (Ψ a) (intShift r (κ a)) c) /
            chamberFunctional p γ w ρ M τ r (fun c ↦
              NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
                (fieldStrength _ r 1 c) • 1)‖ ≤
          ∑ a, (Real.exp (t * l1Norm (shift (fun β ↦ RandomField.pairing β
            (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (κ a)))) cV - cV)) - 1) *
              B a := by
  have h2 : (2 : ZMod N) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_cast, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h1 : (1 : ZMod N) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have hH0 : H (p (Pi.single μ 1)) = 1 := by rw [hH]; simp
  have hHs : ∀ ν, ν ≠ μ → H (p (Pi.single ν 1)) = 0 := fun ν hν ↦ by
    rw [hH, Pi.single_apply, ite_eq_right hν.symm]
    simp
  refine (exists_plaquette_planeLinks p H μ hn hH h1 (j - 1)).elim fun σS h' ↦
    h'.elim fun sS hσS ↦ ?_
  refine (exists_highestPlane_expansion p γ w ρ M τ hr h𝒜 hγ hw hρ (by omega) H μ hH W j hW hW'
    Λ hΛ hΛ' hy).elim fun m h ↦ h.elim fun k h ↦ h.elim fun Ψ h ↦ ?_
  refine ⟨m, k, fun i ↦ planeShiftDown (fun ν ↦ p (Pi.single ν 1)) H μ j (k i), Ψ, h.1, h.2.1,
    fun i x ν hx ↦ add_codiff_coboundary_planeShiftDown_eq_zero
      (e := fun ν ↦ p (Pi.single ν 1)) (μ₀ := μ) hH0 hHs h2
      (fun x' hx' ↦ h.1 i _ (hΛ'' x' hx')) (fun x' hx' ↦ h.2.2.1 i x' hx') ν hx,
    fun i b hb ↦ planeShiftDown_eq_zero_of_notMem p H μ _ hb, fun _ ↦ rfl,
    fun cV t ht B hB ↦ ?_⟩
  have hΦm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c) :=
    (NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom
      cV)).continuous.measurable.comp measurable_fieldStrength
  have hΦb : ∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖NormedSpace.exp ((t : ℂ) • lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c)‖ ≤ C :=
    ⟨_, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩
  refine (le_of_eq ?_).trans (norm_tilted_sub_sum_outer_le p γ w ρ M τ hr k Ψ
    (S := fun _ ↦ planeLinks H μ (j - 1)) (fun _ ↦ σS) (fun _ ↦ sS) (fun _ ↦ hσS.1) (fun _ ↦ hσS.2)
    (fun i ↦ intShift r (planeShiftDown (fun ν ↦ p (Pi.single ν 1)) H μ j (k i)))
    (fun i b hb ↦ by
      simp only [intShift, planeShiftDown_eq_zero_of_notMem p H μ _ hb, Int.cast_zero, mul_zero])
    cV ht B hB)
  congr 3
  exact h.2.2.2 _ hΦm hΦb

end Step

end AbelianGauge
