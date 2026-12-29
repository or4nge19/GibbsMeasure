/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.MirrorGram
public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Gauge covariance of the chamber functional with Grassmann insertions

A gauge transformation `g` of the photon sites changes the background by its link field
`dg` (`gaugeLinkField`); the chamber action of `τ · dg` is the gauge substitution of the action of
`τ` (`map_gaugeSubst_gaussianForm_mul_gaugeLinkField`), so

  `Z_{τ · dg}[G] = Z_τ[g⁻¹ G]`

(`chamberFunctional_mul_gaugeLinkField`), `g⁻¹ G` the gauge substitution of the insertions
(`ψ ↦ g⁻¹ ψ`, `ψ̄ ↦ g ψ̄`). A gauge which is a sign `±1`, constant on the chamber sites of the
generators of an even insertion, acts trivially on it (`map_gaugeSubst_eq_self_of_mem_even`): this
is how the seams and the gauges carrying them to the adapted twists of the mirrors drop out of the
reflected products of local insertions ([LP1] §3.3, the boundary characters).

## Main results

* `AffineSignedPerm.map_gaugeSubst_gaussianForm_mul_gaugeLinkField`.
* `AbelianGauge.chamberFunctional_mul_gaugeLinkField`.
* `AffineSignedPerm.map_gaugeSubst_eq_self_of_mem_even`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1 (gauge covariance) and §3.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra

namespace ExteriorAlgebra

/-- **A scalar substitution by a square root of unity fixes the even elements**: `ψ ↦ c ψ` with
`c² = 1` multiplies a product of `2k` generators by `c^{2k} = 1`. -/
theorem map_smul_id_eq_self_of_mem_even {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {c : R} (hc : c * c = 1) {x : ExteriorAlgebra R M}
    (he : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    map (c • LinearMap.id) x = x := by
  replace he : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := by
    rw [← CliffordAlgebra.even_toSubmodule]; exact he
  induction x, he using CliffordAlgebra.even_induction with
  | algebraMap r => exact AlgHom.commutes _ r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, hx, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, map_smul, map_smul,
      smul_mul_smul_comm, hc, one_smul]

end ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **Gauge covariance of the chamber action**: the action of `u · dg` is the gauge substitution of
the action of `u`. -/
theorem map_gaugeSubst_gaussianForm_mul_gaugeLinkField (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) :
    map (gaugeSubst (s := s) fun x ↦ g x.1) (gaussianForm (chamberDirac p γ w ρ M u)) =
      gaussianForm (chamberDirac p γ w ρ M (u * gaugeLinkField p g)) := by
  rw [gaugeSubst, diagSubst, map_pairMap_gaussianForm,
    chamberDirac_eq_diagonal_mul_mul_diagonal p γ w ρ M g
      fun x i ↦ bondPhase_mul_gaugeLinkField p u g x i]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, diagonal_apply, transpose_apply, Circle.coe_inv]
  congr
  funext j
  by_cases h : j = b
  · subst h
    simp
  · simp [h, Ne.symm h]

/-! ### Gauges constant on the support of an insertion -/

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- **A sign gauge constant on the chamber sites of an even insertion acts trivially**: if
`g ≡ ε` on the sites of `A`, `ε² = 1`, the gauge substitution fixes the even elements of the
Grassmann algebra of `A`. -/
theorem map_gaugeSubst_eq_self_of_mem_even {g : X × SignedPerm (Fin (n + 1)) → Circle}
    {A : Set ((X × SignedPerm (Fin (n + 1))) × s)} {ε : Circle} (hε : ε * ε = 1)
    (hg : ∀ a ∈ A, g a.1 = ε)
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ A)
    (he : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    map (gaugeSubst g) x = x := by
  have hεc : ((ε : ℂ))⁻¹ = (ε : ℂ) := by
    rw [← Circle.coe_inv, inv_eq_of_mul_eq_one_right hε]
  have hεε : (ε : ℂ) * (ε : ℂ) = 1 := by rw [← Circle.coe_mul, hε, Circle.coe_one]
  -- on the span of `A` the substitution is the scalar `ε`
  have hspan : ∀ v ∈ supportSpan ℂ A, gaugeSubst g v = (ε : ℂ) • v := by
    intro v hv
    ext q
    obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
    by_cases ha : a ∈ A
    · fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, gaugeSubst, diagSubst, pairMap_apply_toLex_zero,
          diagonal_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
        simp [hg a ha]
      · simp only [Fin.mk_one, Fin.isValue, gaugeSubst, diagSubst, pairMap_apply_toLex_one,
          diagonal_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
        simp [hg a ha, hεc]
    · have h0 (c' : Fin 2) : v (toLex (a, c')) = 0 :=
        mem_supportSpan.1 hv _ (by simpa using ha)
      fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, gaugeSubst, diagSubst, pairMap_apply_toLex_zero,
          diagonal_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
        simp [h0]
      · simp only [Fin.mk_one, Fin.isValue, gaugeSubst, diagSubst, pairMap_apply_toLex_one,
          diagonal_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
        simp [h0]
  have h1 : map (gaugeSubst g) x = map ((ε : ℂ) • LinearMap.id) x :=
    AlgHom.adjoin_le_equalizer (map (gaugeSubst g)) (map ((ε : ℂ) • LinearMap.id)) (by
      rintro _ ⟨v, hv, rfl⟩
      change map (gaugeSubst g) (ι ℂ v) = map ((ε : ℂ) • LinearMap.id) (ι ℂ v)
      rw [map_apply_ι, map_apply_ι, hspan v hv]
      rfl) hx
  rw [h1, ExteriorAlgebra.map_smul_id_eq_self_of_mem_even hεε he]

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **Gauge covariance of the chamber functional** ([LP1] §3.1): changing the background by the
link field of a gauge `g` is the gauge substitution of the insertions by `g⁻¹`,
`Z_{τ · dg}[G] = Z_τ[g⁻¹ G]`. -/
theorem chamberFunctional_mul_gaugeLinkField (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (r : ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M (τ * gaugeLinkField p g) r G =
      chamberFunctional p γ w ρ M τ r
        fun c ↦ map (gaugeSubst fun x ↦ (g x.1)⁻¹) (G c) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  congr 1
  have hτ : τ * gaugeLinkField p g * linkField c = τ * linkField c * gaugeLinkField p g := by
    rw [mul_right_comm]
  have hinv : (fun x : X × SignedPerm (Fin (n + 1)) ↦ (g x.1)⁻¹) =
      (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1)⁻¹ := rfl
  rw [hτ, ← map_gaugeSubst_gaussianForm_mul_gaugeLinkField p γ w ρ M,
    ← IsNilpotent.map_exp (isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)),
    ← berezin_map_gaugeSubst (fun x : X × SignedPerm (Fin (n + 1)) ↦ (g x.1)⁻¹), map_mul, hinv,
    ← AlgHom.comp_apply, map_comp_map]
  have hid : gaugeSubst (s := s) (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1)⁻¹ ∘ₗ
      gaugeSubst (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1) = LinearMap.id :=
    diagSubst_inv_comp _
  rw [hid, ExteriorAlgebra.map_id, AlgHom.id_apply]

end AbelianGauge
