/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.LinkLocality
public import GibbsMeasure.Model.AbelianGauge.ChargeSelection

/-!
# The elimination of the lowest plane at chamber level

[LP1, §8.3] removes the lowest photon plane `j` read by a gauge invariant polynomial `P`:

1. the upward thin-layer maps of the thick layer `j` remove its fields and add only links based
   in the plane `j` (`exists_chamberFunctional_thickLayer_eq`);
2. the result is a sum `∑ χ_k Ψ` of link characters times fields
   (`exists_mapRingHom_eq_sum_linkChar`), each character supported on the links read so far
   (`mem_span_linkChar_supportedIn`);
3. by gauge invariance only the terms whose photon exponent has the divergence of their fermion
   charge contribute (`chamberFunctional_basis_eq_zero`); this is
   [LP1, eq:diag-lowest-plane-charge], and gives the **selected expansion**
   (`exists_chamberFunctional_eq_sum_selected`).

This file owns steps 2 and 3; step 1 is `Model/AbelianGauge/LinkLocality`.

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
      ∀ c, mapRingHom (ev c) y = ∑ i, linkChar p r (k i) c • Ψ i := by
  classical
  set 𝔄 := Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ I q)) '' Q)
  obtain ⟨G, hG⟩ : ∃ G : Set (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (I → ℂ)), ∀ g, g ∈ G ↔
        ∃ k ∈ K, ∃ Ψ ∈ 𝔄, g = fun c ↦ linkChar p r k c • Ψ :=
    ⟨{g | ∃ k ∈ K, ∃ Ψ ∈ 𝔄, g = fun c ↦ linkChar p r k c • Ψ}, fun _ ↦ Iff.rfl⟩
  have hGG : G * G ⊆ G := by
    rintro _ ⟨g, hg, g', hg', rfl⟩
    obtain ⟨k, hk, Ψ, hΨ, rfl⟩ := (hG g).1 hg
    obtain ⟨k', hk', Ψ', hΨ', rfl⟩ := (hG g').1 hg'
    refine (hG _).2 ⟨k + k', add_mem hk hk', Ψ * Ψ', mul_mem hΨ hΨ', funext fun c ↦ ?_⟩
    simp only [Pi.mul_apply, linkChar_add, smul_mul_smul_comm]
  obtain ⟨L, hL⟩ : ∃ L : (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) →ₗ[ℂ]
      (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (I → ℂ)),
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
      rw [mapRingHom_ι_basisFun, linkChar_zero, Pi.one_apply, one_smul]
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

end Characters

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

end AbelianGauge
