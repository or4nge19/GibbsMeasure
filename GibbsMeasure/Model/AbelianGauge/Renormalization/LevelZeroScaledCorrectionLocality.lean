/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionLocality
public import GibbsMeasure.Model.ChamberDirac.LevelZeroGauge

/-!
# The leg, balance and read clauses of the level-zero scaled correction `E_0^*`

QED3.tex 31a47c5 at `k = 0`. An activity family in `K_1^{x,ℂ}` "is balanced: every monomial has
as many barred as unbarred legs", and its kernels "vanish unless all ordinary legs lie over `X`
and all pairs are admissible for `X`" (l.8611–8614). prop:rgnl-scaled-correction asks this of
`E_0^*` (l.12526–12528); the source's argument is prop:rgnl-finite-locality (l.11584–11585:
`F(Y)` "has ordinary legs over `Y` and pair legs admissible for `Y`"), the last sentence of
prop:rgnl-symmetries (l.12276: "Every monomial is balanced") and l.12575–12577 ("Ordinary sites
scale into `Y`, pair paths to scaled paths, and `(x, x^{(3)})` to `(x/L, (x/L)^{(3)})`. This
preserves admissibility"). At `k = 0` there is no incoming activity (l.11559–11561, l.11579): the
first family is the first vertex `𝒱_0` of eq:rg-step-first-vertex (l.10998–11007) on single
cubes, so both clauses hold for every datum, with no hypothesis. The kernels "depend on the two
connections only on bonds meeting `X`" (l.8614–8615; l.11586–11587 for `F(Y)`, l.12577–12578 for
the scaling) at the source's level-zero data, under the window conditions of the level-zero walk
expansion, which hold at the step data; at `k = 0` no domain premise is needed (the first vertex
does not read the connection).

## Main results

* `ExteriorAlgebra.fluctuationShift_mem_adjoin`: the fluctuation shift keeps the subalgebra of
  the fluctuation generators and the old generators of a label set.
* `Extraction.HolderPair.isAdmissible_ofSites_chamberNeighbor`: the pair `(x, x^{(3)})` of the
  first vertex is admissible for every polymer over which `x` lies.
* `firstVertex_mem_supportAlg`, `levelZeroFirstFamily_mem_supportAlg_isActivityLeg`,
  `levelZeroFiniteActivity_mem_adjoin_isActivityLeg`,
  `levelZeroFluctuationLogarithm_mem_supportAlg_isActivityLeg`,
  `isLocal_levelZeroFluctuationLogarithm`: the leg clause of `G₁ = 𝒱_0`, `F(Y)` and `E_0^#`.
* `isLocal_levelZeroScaledCorrection`: the leg clause of `E_0^* ∈ K_1^{x,ℂ}` at the source's
  lattice embedding `p = torusCast`, for every other datum.
* `map_firstVertex_of_apply_eq_mul`, `map_levelZeroFirstFamily_of_apply_eq_mul`,
  `map_levelZeroFiniteActivity_of_apply_eq_mul`,
  `levelZeroFluctuationLogarithm_repr_eq_zero_of_card_ne`: the charge scaling `ψ ↦ 2ψ`,
  `ψ̄ ↦ ψ̄/2` fixes `𝒱_0`, `G_i` and `F(Y)`; `E_0^#` is balanced.
* `repr_levelZeroScaledCorrection_eq_zero_of_card_ne`: the balance clause of
  `E_0^* ∈ K_1^{x,ℂ}`, for every datum.
* `levelZeroCovariance_cubeNeighbours_congr`, `expPhaseC_levelZeroPhase_congr_of_cubeIndex`,
  `levelZeroFluctuationField_apply_congr_of_isActivityLeg`,
  `barLevelZeroFluctuationField_apply_congr_of_isActivityLeg`,
  `pairMap_levelZeroFluctuationField_congr`: at parameters vanishing off `Y`, `Γ_0` and the
  columns of `W_0^#`, `W̄_0^#` at legs admissible for `Y` read the connection only on the bonds
  meeting `Y`.
* `levelZeroFirstActivity_mem_supportAlg_isActivityLeg`, `levelZeroFirstActivity_map_inr`,
  `levelZeroFiniteActivity_congr_of_meets`, `levelZeroFluctuationLogarithm_congr_of_meets`: the
  read clause of `E_{≤3}`, `F(Y)` and `E_0^#`.
* `isReadLocal_levelZeroScaledCorrection`: the read clause of `E_0^* ∈ K_1^{x,ℂ}` at the step data,
  on all pairs; `levelZeroWindow_of_eq_pow`, `levelZeroWindow_five`: its window hypotheses hold at
  `M = L^j`, `j ≥ 2`, odd `L ≥ 5`, `K' ≥ 4` (witness `L = 5`, `M = 25`, `K' = 13`).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.8611–8614,
  l.10998–11007, l.11549–11590, l.12252–12276, l.12505–12586.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm

namespace ExteriorAlgebra

variable {R N κ : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- **The fluctuation shift keeps the subalgebra of the fluctuation generators and the old
generators of the labels `A`** (home: `ChamberScaledCorrection`, after
`fluctuationShift_map_inr_mem_adjoin`): the shift fixes the fluctuation generators and sends the
old generator `v` to `v + f v`. -/
theorem fluctuationShift_mem_adjoin {A : Set κ} (f : (κ ×ₗ Fin 2 → R) →ₗ[R] N)
    {x : ExteriorAlgebra R (N × (κ ×ₗ Fin 2 → R))}
    (hx : x ∈ Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R)))) :
    fluctuationShift f x ∈ Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R))) := by
  have h : (Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R)))).map (fluctuationShift f) ≤
      Algebra.adjoin R
        (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
          (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
            (supportSpan R A : Set (κ ×ₗ Fin 2 → R))) := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨u, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩
    · have hu : (LinearMap.id + LinearMap.inl R N (κ ×ₗ Fin 2 → R) ∘ₗ f ∘ₗ
          LinearMap.snd R N (κ ×ₗ Fin 2 → R) : N × (κ ×ₗ Fin 2 → R) →ₗ[R]
            N × (κ ×ₗ Fin 2 → R)) (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u) =
          LinearMap.inl R N (κ ×ₗ Fin 2 → R) u := by
        simp
      rw [fluctuationShift, map_apply_ι, hu]
      exact Algebra.subset_adjoin (Or.inl ⟨u, rfl⟩)
    · rw [fluctuationShift, map_apply_ι, LinearMap.add_apply, map_add]
      exact add_mem (Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩))
        (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
  exact h (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)

end ExteriorAlgebra

namespace AbelianGauge

open Extraction Localization

/-- **The pair `(x, x^{(3)})` of the first vertex is admissible for every polymer over which `x`
lies** (QED3.tex 31a47c5 l.8613–8614 with the admissibility of NLM1 §2.2; the pairs `χ(x, x^{(3)})`
of eq:rg-step-first-vertex, l.10998–11007): the Hölder pair `HolderPair.ofSites x x^{(3)}` is
`(x, x^{(3)})`, admissible by its second clause, or, when `x^{(3)}` is `x` or too far, the pair of
`x` with its relabelling, whose coordinate-order paths have no links. -/
theorem Extraction.HolderPair.isAdmissible_ofSites_chamberNeighbor {N sc K : ℕ} [NeZero N]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {X : Finset (Fin 3 → ZMod K)} {x : ChamberSite N}
    (hx : cubeIndex sc K x.1 ∈ X) :
    (HolderPair.ofSites (sc := sc) x (chamberNeighbor p x (Fin.last 3))).IsAdmissible p sc K
      X := by
  by_cases h : x ≠ chamberNeighbor p x (Fin.last 3) ∧
      ZMod.torusSupDist x.1 (chamberNeighbor p x (Fin.last 3)).1 ≤ sc
  · unfold HolderPair.IsAdmissible
    rw [HolderPair.ofSites_of_ne h.1 h.2]
    exact Or.inr ⟨rfl, Or.inl hx⟩
  · have hq : (HolderPair.ofSites (sc := sc) x (chamberNeighbor p x (Fin.last 3))).1 =
        (x, (x.1, x.2 * SemidirectProduct.inl fun _ ↦ -1)) := by
      simp only [HolderPair.ofSites]
      exact ite_eq_right h
    unfold HolderPair.IsAdmissible
    rw [hq]
    refine Or.inl ⟨hx, hx, fun w hw l hl ↦ ?_⟩
    have hw' := length_of_mem_contourFamily hw
    simp only [torusOffset, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, sum_const_zero,
      List.length_eq_zero_iff] at hw'
    subst hw'
    simp at hl

/-- **The first vertex lies in the subalgebra of its legs** (eq:rg-step-first-vertex, QED3.tex
31a47c5 l.10998–11007): if the generators `ψ, ψ̄, χ, χ̄` of every site of `S` have labels in `A`,
then `𝒱_0(z, S) ∈ 𝒜(A)` (a sum of multiples of products of two such generators). -/
theorem firstVertex_mem_supportAlg {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*}
    [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [LinearOrder κ] {A : Set κ}
    {ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → κ ×ₗ Fin 2} (ν : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {S : Finset (X × SignedPerm (Fin (n + 1)))}
    (h : ∀ x ∈ S, ∀ α, (ofLex (ψ (x, α))).1 ∈ A ∧ (ofLex (ψb (x, α))).1 ∈ A ∧
      (ofLex (χ (x, α))).1 ∈ A ∧ (ofLex (χb (x, α))).1 ∈ A) :
    firstVertex p γ w ρ ψ ψb χ χb ν z S ∈ supportAlg ℂ A := by
  have hg : ∀ g : κ ×ₗ Fin 2, (ofLex g).1 ∈ A → gen g ∈ supportAlg ℂ A :=
    fun g hg ↦ ι_mem_supportAlg (single_mem_supportSpan hg 1)
  unfold firstVertex
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun x hx ↦ Subalgebra.sum_mem _ fun α _ ↦
    Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
      (Subalgebra.smul_mem _ ?_ _)) _
  · exact mul_mem (hg _ (h x hx α).2.1) (add_mem (hg _ (h x hx β').1) (hg _ (h x hx β').2.2.1))
  · exact mul_mem (add_mem (hg _ (h x hx α).2.1) (hg _ (h x hx α).2.2.2)) (hg _ (h x hx β').1)

/-- **The charge scaling fixes the first vertex** (eq:rg-step-first-vertex, QED3.tex 31a47c5
l.10998–11007): every term of `𝒱_0` is a multiple of a product of a barred and an unbarred
generator, so `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` fixes it. -/
theorem map_firstVertex_of_apply_eq_mul {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*}
    [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [LinearOrder κ]
    {ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → κ ×ₗ Fin 2}
    (hψ : ∀ a, (ofLex (ψ a)).2 = 0) (hψb : ∀ a, (ofLex (ψb a)).2 = 1)
    (hχ : ∀ a, (ofLex (χ a)).2 = 0) (hχb : ∀ a, (ofLex (χb a)).2 = 1)
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q) (ν : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (S : Finset (X × SignedPerm (Fin (n + 1)))) :
    map f (firstVertex p γ w ρ ψ ψb χ χb ν z S) = firstVertex p γ w ρ ψ ψb χ χb ν z S := by
  have hs : ∀ g, map f (gen g) = (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ) • gen g := fun g ↦ by
    rw [gen, map_apply_ι, ← map_smul]
    congr 1
    funext j
    rw [hf, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = g
    · subst hj
      simp
    · simp [hj]
  have hp : ∀ a b : κ ×ₗ Fin 2, (ofLex a).2 = 1 → (ofLex b).2 = 0 →
      gen a * gen b ∈ AlgHom.equalizer (map f) (AlgHom.id ℂ _) := by
    intro a b ha hb
    rw [AlgHom.mem_equalizer, AlgHom.id_apply, map_mul, hs, hs, ha, hb,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl, smul_mul_assoc, mul_smul_comm,
      smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  have hV : firstVertex p γ w ρ ψ ψb χ χb ν z S ∈ AlgHom.equalizer (map f) (AlgHom.id ℂ _) := by
    unfold firstVertex
    refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.sum_mem _ fun α _ ↦
      Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _)
        (Subalgebra.smul_mem _ ?_ _)) _
    · rw [mul_add]
      exact add_mem (hp _ _ (hψb _) (hψ _)) (hp _ _ (hψb _) (hχ _))
    · rw [add_mul]
      exact add_mem (hp _ _ (hψb _) (hψ _)) (hp _ _ (hχb _) (hψ _))
  exact (AlgHom.mem_equalizer _ _ _).1 hV

section LevelZeroLegs

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

omit [NeZero K] [NeZero K'] in
/-- **The level-zero first families have only the activity legs admissible for their polymer**
(QED3.tex 31a47c5 l.11559–11561 with eq:rg-step-first-vertex, l.10998–11007): `G₁(s, X)` is
`𝒱_0` on the chamber sites over `X` (or `0`), whose ordinary legs lie over `X` and whose pairs
`(x, x^{(3)})` are admissible for `X`
(`Extraction.HolderPair.isAdmissible_ofSites_chamberNeighbor`); `G₂ = G₃ = 0`. -/
theorem levelZeroFirstFamily_mem_supportAlg_isActivityLeg [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ ∈
      supportAlg ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} := by
  fin_cases i
  · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs
    · refine firstVertex_mem_supportAlg p γ w ρ _ _ fun x hx α ↦ ?_
      have hx' : cubeIndex sc K x.1 ∈ X := (mem_filter.1 hx).2
      exact ⟨hx', hx', HolderPair.isAdmissible_ofSites_chamberNeighbor p hx',
        HolderPair.isAdmissible_ofSites_chamberNeighbor p hx'⟩
    · exact zero_mem _
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

/-- **The level-zero `F(Y)` has only the activity legs admissible for its polymer**
(prop:rgnl-finite-locality at `k = 0`, QED3.tex 31a47c5 l.11584–11585: "`F(Y)` … has ordinary
legs over `Y` and pair legs admissible for `Y`"), hence for every `X ⊇ Y`: it lies in the
subalgebra generated by the fluctuation generators and the old generators of the activity legs
admissible for `X`, for every photon field, polymer set, mass, connection pair and every
level-zero datum. The first activity is a sum of localizations of `map inr G₁`
(`levelZeroFirstFamily_mem_supportAlg_isActivityLeg`), the mass form has its legs over its cube
(`localInteraction_mem_supportAlg_of_mem`), and the second localization only reaches polymers
inside `Y` and shifts by fluctuation generators (`ExteriorAlgebra.fluctuationShift_mem_adjoin`,
`fluctuationShift_map_inr_mem_adjoin`). -/
theorem levelZeroFiniteActivity_mem_adjoin_isActivityLeg [LinearOrder (ActivityLeg N sc s)]
    (m' : ℂ) (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    {X Y : Finset (Fin 3 → ZMod K)} (hYX : Y ⊆ X) :
    levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y ∈ Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} :
            Set (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) := by
  have hI : ∀ X', X' ⊆ X → localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X' ∈
        supportAlg ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} := fun X' hX' ↦
    localInteraction_mem_supportAlg_of_mem _ _ m' (zero_mem _) (fun _ ha ↦ hX' ha)
      (fun _ ha ↦ hX' ha)
  unfold levelZeroFiniteActivity finiteActivity
  refine localize_mem _ _ _ _ Y (S := (Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} :
            Set (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)))).toSubmodule.toAddSubgroup)
    fun X' _ P _ hXP t _ ↦ ?_
  have hX'X : X' ⊆ X := by
    refine subset_trans ?_ hYX
    rw [← hXP]
    exact subset_union_left
  simp only [secondFamily, AlgHom.toLinearMap_apply]
  refine add_mem (fluctuationShift_mem_adjoin _ ?_)
    (sub_mem (fluctuationShift_map_inr_mem_adjoin _ (hI X' hX'X))
      (map_inr_mem_adjoin (hI X' hX'X)))
  unfold firstActivity
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [LinearMap.id_apply]
  refine localize_mem _ _ _ _ X' (S := (Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} :
            Set (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)))).toSubmodule.toAddSubgroup)
    fun X'' _ P' _ hXP' t' _ ↦ ?_
  have hX''X : X'' ⊆ X := by
    refine subset_trans ?_ hX'X
    rw [← hXP']
    exact subset_union_left
  exact map_inr_mem_adjoin (supportAlg_mono (fun _ hξ ↦ IsActivityLeg.mono hX''X hξ)
    (levelZeroFirstFamily_mem_supportAlg_isActivityLeg γ w ρ p q Zf i X'' t'))

omit [NeZero K] [NeZero K'] in
/-- **The charge scaling fixes the level-zero first families** (QED3.tex 31a47c5 l.11559–11561):
`G₁ = 𝒱_0` on single cubes (`map_firstVertex_of_apply_eq_mul`; `ψ, χ` unbarred, `ψ̄, χ̄`
barred), `G₂ = G₃ = 0`. -/
theorem map_levelZeroFirstFamily_of_apply_eq_mul [LinearOrder (ActivityLeg N sc s)]
    {D : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)}
    (hD : ∀ v q, D v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    map D (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ) =
      levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ := by
  fin_cases i
  · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs
    · exact map_firstVertex_of_apply_eq_mul p γ w ρ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) hD _ _ _
    · exact map_zero _
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

/-- **The charge scaling fixes the level-zero `F(Y)`** (eq:rgnl-finite-activity at `k = 0`,
QED3.tex 31a47c5 l.11563–11579): `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` on the fluctuation and the old generators
commutes with the identity substitution and the shift `ψ^# ↦ ψ^# + W_0^#` (a substitution of the
pairs, `pairMap_comp_of_apply_eq_mul`) and fixes the first families
(`map_levelZeroFirstFamily_of_apply_eq_mul`) and the mass form
(`map_localInteraction_of_apply_eq_mul`), for every datum. -/
theorem map_levelZeroFiniteActivity_of_apply_eq_mul [LinearOrder (ActivityLeg N sc s)]
    {Dκ : ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)}
    {DG : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)}
    (hDκ : ∀ v q, Dκ v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (hDG : ∀ v q, DG v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    map (Dκ.prodMap DG) (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y) =
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y := by
  unfold levelZeroFiniteActivity
  exact map_finiteActivity_eq_self (map (Dκ.prodMap DG)).toLinearMap _ _ _ _ _ _ _ _ _ _ Y
    (fun _ _ ↦ rfl)
    (fun t x ↦ map_prodMap_fluctuationShift (pairMap_comp_of_apply_eq_mul _ _ hDG hDκ).symm x)
    (fun i X t ↦ (map_prodMap_map_inr Dκ DG _).trans (congrArg _
      (map_levelZeroFirstFamily_of_apply_eq_mul γ w ρ p q hDG Zf i X t)))
    (fun X ↦ (map_prodMap_map_inr Dκ DG _).trans (congrArg _
      (map_localInteraction_of_apply_eq_mul _ (fun _ ↦ rfl) (fun _ ↦ rfl) hDG _ m'
        (fun _ ↦ by rw [Pi.zero_apply, map_zero]) X)))

end LevelZeroLegs

section LevelZeroLogLegs

open WeightedEven

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ)

/-- **`E_0^#(X)` has only the activity legs admissible for `X`** (the leg clause of
eq:rgnl-log-activity at `k = 0` read with prop:rgnl-finite-locality, QED3.tex 31a47c5
l.11584–11585 and l.12575–12577), for every level-zero datum: the local terms of the polymers
inside `X` (the lifts of `F(z, Y)`, `Y ⊆ X`) lie in the subalgebra of the fluctuation generators
and those legs (`levelZeroFiniteActivity_mem_adjoin_isActivityLeg`,
`WeightedEven.val_liftContinuous_mem`), and `E^#(X)` reads only them
(`fluctuationActivity_mem_supportAlg_of_subset`). -/
theorem levelZeroFluctuationLogarithm_mem_supportAlg_isActivityLeg
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ ∈
      supportAlg ℂ
        {ξ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s | IsActivityLeg p sc K X ξ} := by
  unfold levelZeroFluctuationLogarithm
  refine fluctuationActivity_mem_supportAlg_of_subset (Real.sqrt 48) _ _ wl _ _ Λ X ζ
    fun t ht Φ ↦ ?_
  exact (Subalgebra.mem_toSubmodule _).1 (val_liftContinuous_mem (S := Subalgebra.toSubmodule _)
    (fun z ↦ (Subalgebra.mem_toSubmodule _).2
      (levelZeroFiniteActivity_mem_adjoin_isActivityLeg γ w ρ p β ℓ m Γ bL τ q α L m' _ 𝒳 ζ ht))
    Φ)

/-- **The leg clause of `E_0^#`** (`K_0^{x,ℂ}`'s requirement, QED3.tex 31a47c5 l.8613–8614, for
the level-zero connected logarithm read on the activity legs): every value of `E_0^#(X; ·)` lies
in the algebra of the legs admissible for `X`, for every level-zero datum. -/
theorem isLocal_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) :
    IsLocal (activityLegs p sc K) fun X ζ ↦
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ := by
  intro X ζ
  have h := mem_adjoin_gen_of_mem_supportAlg
    (levelZeroFluctuationLogarithm_mem_supportAlg_isActivityLeg γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b
      p₀ wl 𝒴 Λ X ζ)
  exact h

/-- **`E_0^#` is balanced** (the last sentence of prop:rgnl-symmetries, QED3.tex 31a47c5 l.12276,
"Every monomial is balanced", at `k = 0`), for every level-zero datum, with no hypothesis: the
charge scaling fixes the local terms `F(z, Y)` (`map_levelZeroFiniteActivity_of_apply_eq_mul`),
hence their lifts (`WeightedEven.val_liftContinuous_mem`), and
`repr_fluctuationActivity_eq_zero_of_card_ne` carries the balance through the level-zero Gaussian
integral (`ν = 1/48` on every mode) and the connected logarithm. -/
theorem levelZeroFluctuationLogarithm_repr_eq_zero_of_card_ne
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (S : Finset (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ) S = 0 := by
  obtain ⟨Dκ, hDκ⟩ := exists_apply_eq_mul fun g : (ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
    Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨DG, hDG⟩ := exists_apply_eq_mul fun g : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
    Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  unfold levelZeroFluctuationLogarithm
  refine repr_fluctuationActivity_eq_zero_of_card_ne (Real.sqrt 48) _ _ wl _ _
    (fun ζ' t Φ S' hS' ↦ ?_) Λ X ζ S hS
  exact (map_eq_self_iff_repr_eq_zero_of_card_ne _ _ (prodMap_reindex_basis_of_apply_eq_mul
    (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2) hDκ hDG) _).1
    ((AlgHom.mem_equalizer _ _ _).1 (val_liftContinuous_mem
      (S := Subalgebra.toSubmodule (AlgHom.equalizer (map (Dκ.prodMap DG)) (AlgHom.id ℂ _)))
      (fun z ↦ (AlgHom.mem_equalizer _ _ _).2
        (map_levelZeroFiniteActivity_of_apply_eq_mul γ w ρ p β ℓ m Γ bL τ q α L hDκ hDG m' _ 𝒳
          ζ' t.1)) Φ)) S' hS'

end LevelZeroLogLegs

section LevelZeroScaledLegs

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The leg clause of `E_0^* ∈ K_1^{x,ℂ}`** (QED3.tex 31a47c5 l.8613–8614 at level `1`, asked
of `E_0^*` by prop:rgnl-scaled-correction l.12526–12528; the source's argument l.12575–12577:
"Ordinary sites scale into `Y`, pair paths to scaled paths, and `(x, x^{(3)})` to
`(x/L, (x/L)^{(3)})`. This preserves admissibility"): at the source's lattice embedding
`p = torusCast` and for EVERY other datum (in particular at the step data: `γ = chamberGamma`,
`Γ = γ₅`, the `L`-blocks, `ℓ = L`, `τ = τ₁`, every mass, boundary character, polymer sets,
box law and weights), every value of `E_0^*(Y; 𝒜, 𝒞)` lies in the algebra of the level-`1` legs
admissible for `Y`, with no hypothesis. `isLocal_levelZeroFluctuationLogarithm` carried by the
reblocking along `S_L` (`isLocal_reblockFamily`; `S_L` maps a leg admissible for `X` to a
multiple of the scaled leg, `eq_of_chamberLegScaling_single_ne_zero`, admissible for `X̄^L`,
`scaleLeg_mem_activityLegs`); the seam translation of the connection does not touch the legs.
This is the hypothesis `hloc` of `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` at
`n = L·L^0`, `K = K'`. -/
theorem isLocal_levelZeroScaledCorrection
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    IsLocal (activityLegs ((Int.castAddHom (ZMod (L * L ^ 0 * (M * K')))).compLeft (Fin 3))
        (L * L ^ 0 * M) K')
      (levelZeroScaledCorrection γ w ρ (ZMod.torusCast _) β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ
        𝒳') := by
  have hE := isLocal_levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast _) β ℓ m Γ bL τ q α m'
    𝒳 b p₀ wl 𝒴 Λ
  unfold levelZeroScaledCorrection
  refine isLocal_reblockFamily (legs := activityLegs (ZMod.torusCast _) (L ^ 0 * M) (L * K'))
    _ _ _ _ (fun X _ g hg j hj ↦ ?_) (fun X ζ ↦ hE X _)
  rw [eq_of_chamberLegScaling_single_ne_zero _ _ _ _ hj]
  exact scaleLeg_mem_activityLegs (n := L ^ 0) (Nu := M * K') (Nc := K') rfl _ _ hg

/-- **The balance clause of `E_0^* ∈ K_1^{x,ℂ}`** (QED3.tex 31a47c5 l.8611–8612 at level `1`,
asked of `E_0^*` by prop:rgnl-scaled-correction l.12526–12528, with prop:rgnl-symmetries l.12276
"Every monomial is balanced"): for EVERY datum (in particular at the step data) and every pair
`ζ`, every coefficient of `E_0^*(Y; ζ)` on a monomial with unequal numbers of unbarred and barred
legs vanishes, with no hypothesis. The balance of `E_0^#`
(`levelZeroFluctuationLogarithm_repr_eq_zero_of_card_ne`) passes through `S_L` and the reblocking
(`chamberLegScaling_comp_of_apply_eq_mul`, `repr_reblockFamily_eq_zero_of_card_ne`). This is the
hypothesis `hbal` of `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` at `n = L·L^0`,
`K = K'`. -/
theorem repr_levelZeroScaledCorrection_eq_zero_of_card_ne
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (S : Finset (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' Y ζ) S =
        0 := by
  obtain ⟨D₂, hD₂⟩ := exists_apply_eq_mul fun g : ActivityLeg (L ^ 0 * (L * (M * K')))
    (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨D₃, hD₃⟩ := exists_apply_eq_mul fun g : ActivityLeg (L * L ^ 0 * (M * K'))
    (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  unfold levelZeroScaledCorrection
  exact repr_reblockFamily_eq_zero_of_card_ne _ _ hD₂ hD₃
    (chamberLegScaling_comp_of_apply_eq_mul _ _ _ _ hD₂ hD₃) _
    (fun X ζ' S' hS' ↦ levelZeroFluctuationLogarithm_repr_eq_zero_of_card_ne γ w ρ p β ℓ m Γ bL
      τ q α m' 𝒳 b p₀ wl 𝒴 Λ X _ S' hS') Y ζ S hS

end LevelZeroScaledLegs

section LevelZeroRead

open EuclideanSpace

/-- **The level-zero covariance at parameters vanishing off `Y` reads the data only over `Y`**
(FBM1 Proposition 4.1 at `k = 0` through the weakened sum; the read part of
prop:rgnl-finite-locality at `k = 0`, QED3.tex 31a47c5 l.11586–11587): a term `s^Z S_0^{sy}(Z)`
of `Γ_0(s)` with `s^Z ≠ 0` has `Z ⊆ Y`, and `S_0^{sy}(Z)` reads the link field and the phases only
on the enlarged cubes `W_k` of the corners with `□_k^{~1} ⊆ Z` (`levelZeroPolymerKernel_congr`;
the left propagator through `levelZeroPolymerKernelLeft_eq_transpose`), all of which lie over `Y`.
Home: next to `levelZeroPolymerKernel_congr` (`ChamberDirac/LevelZeroGauge`). -/
theorem levelZeroCovariance_cubeNeighbours_congr {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
    [NeZero K] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ} [NeZero ℓ]
    (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {sc : ℕ} (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N) (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    {Y : Finset (Fin (n + 1) → ZMod K)} {t : (Fin (n + 1) → ZMod K) → ℂ}
    (ht : ∀ c ∉ Y, t c = 0) {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL φL' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ x μ, cubeIndex sc K x ∈ Y → u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ)))
    (hφ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      cubeIndex sc K v.1 ∈ Y → φL v = φL' v) :
    levelZeroCovariance γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL cubeNeighbours t =
      levelZeroCovariance γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' cubeNeighbours t := by
  unfold levelZeroCovariance weakenedSum
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  by_cases hZ : ∀ c ∈ Z, t c ≠ 0
  · have hW : ∀ k : Fin (n + 1) → ZMod K, cubeNeighbours k ⊆ Z →
        ∀ x : Fin (n + 1) → ZMod N, x ∈ cubeSites sc K (cubeNeighbours k : Set _) →
          cubeIndex sc K x ∈ Y := fun k hk x hx ↦ by
      by_contra h
      exact hZ _ (hk (show cubeIndex sc K x ∈ cubeNeighbours k from hx)) (ht _ h)
    have hag : ∀ k, cubeNeighbours k ⊆ Z →
        (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k : Set _) →
          u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ))) ∧
        ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
          v.1 ∈ cubeSites sc K (cubeNeighbours k : Set _) → φL v = φL' v :=
      fun k hk ↦ ⟨fun x μ hx ↦ hu x μ (hW k hk x hx), fun v hv ↦ hφ v (hW k hk v.1 hv)⟩
    have hag' : ∀ k, cubeNeighbours k ⊆ Z →
        (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k : Set _) →
          u⁻¹ (linkEquiv (x, μ)) = u'⁻¹ (linkEquiv (x, μ))) ∧
        ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
          v.1 ∈ cubeSites sc K (cubeNeighbours k : Set _) → (φL v)⁻¹ = (φL' v)⁻¹ :=
      fun k hk ↦ ⟨fun x μ hx ↦ by rw [Pi.inv_apply, Pi.inv_apply, (hag k hk).1 x μ hx],
        fun v hv ↦ by rw [(hag k hk).2 v hv]⟩
    dsimp only
    rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym,
      levelZeroPolymerKernelLeft_eq_transpose, levelZeroPolymerKernelLeft_eq_transpose,
      levelZeroPolymerKernel_congr γ w ρ M Γ bL hNK hdvd hodd hN3 hsc hβ cubeNeighbours Z hag 0,
      levelZeroPolymerKernel_congr (fun μ ↦ -(γ μ)ᵀ) w ρ M Γᵀ bL hNK hdvd hodd hN3 hsc hβ
        cubeNeighbours Z hag' 0]
  · push Not at hZ
    obtain ⟨c, hc, h0⟩ := hZ
    rw [prod_eq_zero hc h0, zero_smul, zero_smul]

/-- **The level-zero phases over `Y` read the links based over `Y`** (the phases `e^{iqτ₁A}` of
`P_L` at the level-zero torus `(ℤ/L^0 L N')³`): `τ₁A(x, g)` reads the links based in the `L`-block
of `x` (`complexExtend_nestedContourSumₗ_congr_of_block` at depth `1`), which lies in the cube of
`x` when `L ∣ s` (`cubeIndex_eq_of_block_eq`). The `k = 0` form of
`expPhaseC_nestedPhaseMap_congr_of_cubeIndex`, whose torus is written `L^k N'`. -/
theorem expPhaseC_levelZeroPhase_congr_of_cubeIndex {L N' K sc : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hLs : L ∣ sc) (q : ℝ) {Y : Finset (Fin 3 → ZMod K)}
    {A₁ A₂ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ}
    (hA : ∀ x μ, cubeIndex sc K x ∈ Y → A₁ (linkEquiv (x, μ)) = A₂ (linkEquiv (x, μ)))
    (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
    (hv : cubeIndex sc K v.1 ∈ Y) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N'))) L 1 ZMod.torusLift) A₁ v =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N'))) L 1 ZMod.torusLift) A₂
        v := by
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L N'
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hc : ∀ z : Fin 3 → ℤ, torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
      (ZMod.torusCast (L ^ 0 * (L * N')) z)) = ZMod.torusCast N' (blockIndex L z) := fun z ↦ by
    have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := N') 0 z
    rwa [zero_add, pow_one] at h
  have hτ : nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N'))) L 1 ZMod.torusLift A₁ v =
      nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N'))) L 1 ZMod.torusLift A₂ v := by
    rw [nestedPhaseMap_apply, nestedPhaseMap_apply]
    refine complexExtend_nestedContourSumₗ_congr_of_block _ hL 1 _ fun z μ hz ↦ hA _ μ ?_
    have hz' : blockIndex L z = blockIndex L (ZMod.torusLift v.1) := by
      simpa only [pow_one] using hz
    have hb : torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
        (ZMod.torusCast (L ^ 0 * (L * N')) z)) =
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1) := by
      rw [hc, hz', ← hc, ZMod.torusCast_torusLift]
    rw [cubeIndex_eq_of_block_eq hLs hβ hb]
    exact hv
  ext
  simp only [coe_expPhaseC, hτ]

/-- **A column of `W_0^#` at a leg admissible for `Y` reads the connection only on the bonds
meeting `Y`** (prop:rgnl-finite-locality at `k = 0`, QED3.tex 31a47c5 l.11586–11587, at the
source's level-zero data: `p = torusCast`, the `L`-blocks, `ℓ = L`, the phases `τ₁`): at
parameters `s''` vanishing off `Y`, `Γ_0(s'', B)` is the same matrix at two connections agreeing
on the bonds meeting `Y` (`levelZeroCovariance_cubeNeighbours_congr`,
`expPhaseC_levelZeroPhase_congr_of_cubeIndex`), and the Hölder column reads the transport of an
admissible pair (`evalMatrix_holderQuotient_apply_congr_of_isActivityLeg`). The window conditions
on `s` hold at the step data (`levelZeroWindow_of_eq_pow`). -/
theorem levelZeroFluctuationField_apply_congr_of_isActivityLeg {L N' K sc : ℕ} [NeZero L]
    [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ) (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hsc : 4 * L < sc) {Y : Finset (Fin 3 → ZMod K)}
    {t : (Fin 3 → ZMod K) → ℂ} (ht : ∀ c ∉ Y, t c = 0)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    {ξ : ActivityLeg (L ^ 0 * (L * N')) sc s}
    (hξ : IsActivityLeg (ZMod.torusCast _) sc K Y ξ) (v : ChamberSite (L ^ 0 * (L * N')) × s) :
    levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B₁ t v ξ =
      levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B₂ t v ξ := by
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L N'
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hA : ∀ x μ, cubeIndex sc K x ∈ Y →
      B₁ (LatticeLink.equivCubicalCell.symm (linkEquiv (x, μ))) =
        B₂ (LatticeLink.equivCubicalCell.symm (linkEquiv (x, μ))) := fun x μ hx ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]
    exact hB ⟨x, μ⟩ (Or.inl hx)
  have hΓ := levelZeroCovariance_cubeNeighbours_congr γ w ρ (m + ρ / 2 * ∑ i, w i) Γ bL hNK hdvd
    hodd hN3 hsc hβ ht (u := expLinkC q fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
    (u' := expLinkC q fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c))
    (φL := expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift)
      fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
    (φL' := expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift)
      fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c))
    (fun x μ hx ↦ congrArg (fun z ↦ Complex.exp (Complex.I * q * z)) (hA x μ hx))
    (fun v' hv' ↦ expPhaseC_levelZeroPhase_congr_of_cubeIndex hL hdvd q
      (A₁ := fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
      (A₂ := fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c)) hA v' hv')
  unfold levelZeroFluctuationField
  exact evalMatrix_holderQuotient_apply_congr_of_isActivityLeg (fun μ ↦ ZMod.torusCast_single _ μ)
    hNK (by have := NeZero.pos L; omega) hξ (fun _ _ ↦ by rw [hΓ]) _ q hB v

/-- **A column of `W̄_0^#` at a leg admissible for `Y` reads the connection only on the bonds
meeting `Y`**: `W̄_0^# = evalMatrix H_0 δ_{α,-B}` reads `B` only through the transports of
admissible pairs (`evalMatrix_holderQuotient_apply_congr_of_isActivityLeg`). -/
theorem barLevelZeroFluctuationField_apply_congr_of_isActivityLeg {N K sc : ℕ} [NeZero N]
    [NeZero K] {s : Type*} [DecidableEq s] [Fintype s] (q α : ℝ) (L : ℕ) (hNK : sc * K = N)
    (hsc : 2 ≤ sc) {Y : Finset (Fin 3 → ZMod K)} (t : (Fin 3 → ZMod K) → ℂ)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    {ξ : ActivityLeg N sc s} (hξ : IsActivityLeg (ZMod.torusCast N) sc K Y ξ)
    (v : ChamberSite N × s) :
    barLevelZeroFluctuationField (s := s) (sc := sc) q α L B₁ t v ξ =
      barLevelZeroFluctuationField (s := s) (sc := sc) q α L B₂ t v ξ := by
  unfold barLevelZeroFluctuationField
  exact evalMatrix_holderQuotient_apply_congr_of_isActivityLeg (fun μ ↦ ZMod.torusCast_single _ μ)
    hNK hsc hξ (fun _ _ ↦ rfl) _ q (B₁ := -B₁) (B₂ := -B₂)
    (fun l hl ↦ by rw [Pi.neg_apply, Pi.neg_apply, hB l hl]) v

/-- **The level-zero first activity has only the activity legs admissible for its polymer**
(prop:rgnl-finite-locality at `k = 0`, QED3.tex 31a47c5 l.11590–11591, "The same assertions hold
for `E_{≤3}(Y)`"): `E_{≤3}(Y) = Loc G₁ (Y)` (no substitution at `k = 0`) lies in the subalgebra of
the legs admissible for `Y` (`levelZeroFirstFamily_mem_supportAlg_isActivityLeg`, `localize_mem`).
-/
theorem levelZeroFirstActivity_mem_supportAlg_isActivityLeg {N K K' sc : ℕ} [NeZero N]
    [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ) (L : ℕ)
    [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (Y : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
      (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) Y ∈
        supportAlg ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K Y ξ} := by
  unfold firstActivity
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [LinearMap.id_apply]
  refine localize_mem _ _ _ _ Y (S := (supportAlg ℂ
      {ξ : ActivityLeg N sc s | IsActivityLeg p sc K Y ξ}).toSubmodule.toAddSubgroup)
    fun X _ P _ hXP t _ ↦ ?_
  have hXY : X ⊆ Y := by
    rw [← hXP]
    exact subset_union_left
  exact supportAlg_mono (fun _ hξ ↦ IsActivityLeg.mono hXY hξ)
    (levelZeroFirstFamily_mem_supportAlg_isActivityLeg γ w ρ p q Zf i X t)

/-- **The first activity of the level-zero `F` is the old-generator image of `E_{≤3}`**: the
first families of `F` are `map inr G_i` and the substitution is the identity, so
`Loc (map inr G) = map inr (Loc G)` (`Localization.map_localize`). -/
theorem levelZeroFirstActivity_map_inr {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K']
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ) (L : ℕ) [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
      (fun i X t ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
        (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X t)) X =
      map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
        (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
          (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) X) := by
  simp only [firstActivity, map_sum, Localization.map_localize, LinearMap.id_apply]

/-- **On the span of the legs admissible for `Y` the level-zero shift reads the connection only
on the bonds meeting `Y`** (at parameters vanishing off `Y`; `pairMap_congr_of_mem_supportSpan` with
`levelZeroFluctuationField_apply_congr_of_isActivityLeg`,
`barLevelZeroFluctuationField_apply_congr_of_isActivityLeg`). -/
theorem pairMap_levelZeroFluctuationField_congr {L N' K sc : ℕ} [NeZero L] [NeZero N']
    [NeZero K] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hsc : 4 * L < sc) {Y : Finset (Fin 3 → ZMod K)}
    {t : (Fin 3 → ZMod K) → ℂ} (ht : ∀ c ∉ Y, t c = 0)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    {v : ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ {ξ : ActivityLeg (L ^ 0 * (L * N')) sc s |
      IsActivityLeg (ZMod.torusCast _) sc K Y ξ}) :
    pairMap (levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B₁ t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L B₁ t) v =
    pairMap (levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B₂ t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L B₂ t) v :=
  pairMap_congr_of_mem_supportSpan
    (fun j hj i ↦ levelZeroFluctuationField_apply_congr_of_isActivityLeg γ w ρ m Γ bL q α hL
      hNK hdvd hodd hN3 hsc ht hB hj i)
    (fun j hj i ↦ barLevelZeroFluctuationField_apply_congr_of_isActivityLeg q α L hNK
      (by have := NeZero.pos L; omega) t hB hj i) hv

/-- **The level-zero `F(Y)` reads the connections only on the bonds meeting `Y`**
(prop:rgnl-finite-locality at `k = 0`, QED3.tex 31a47c5 l.11586–11587: "Its coefficients depend
on `A, 𝒞` only on bonds meeting `Y`"), at the source's level-zero data, for every photon field,
polymer set and mass, with no domain premise (at `k = 0` the first vertex does not read the
connection): `F(Y)` reads the total connection `𝒜 + 𝒞` only through the shift by
`W_0^#(s'', 𝒜 + 𝒞)` at parameters `s''` vanishing off `Y`, applied to elements whose old legs are
admissible for `Y` (`levelZeroFirstActivity_mem_supportAlg_isActivityLeg`, the mass form), and
these columns agree (`levelZeroFluctuationField_apply_congr_of_isActivityLeg`,
`barLevelZeroFluctuationField_apply_congr_of_isActivityLeg`,
`fluctuationShift_map_inr_congr_of_mem_supportAlg`). -/
theorem levelZeroFiniteActivity_congr_of_meets {L N' K K' sc : ℕ} [NeZero L] [NeZero N']
    [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hsc : 4 * L < sc) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {Y : Finset (Fin 3 → ZMod K)}
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)}
    (h : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        (ζ.1 + ζ.2) l = (ζ'.1 + ζ'.2) l) :
    levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ Y =
      levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ' Y := by
  unfold levelZeroFiniteActivity finiteActivity
  refine localize_congr _ _ _ Y fun X _ P _ hXP t ht ↦ ?_
  have hXP' : X ∪ P = Y := hXP
  have hXY : X ⊆ Y := by
    rw [← hXP']
    exact subset_union_left
  have htY : ∀ c ∉ Y, t c = 0 := fun c hc ↦ ht c fun hc' ↦ hc (by rw [← hXP']; exact hc')
  have hE₃ := supportAlg_mono
    (A := {ξ : ActivityLeg (L ^ 0 * (L * N')) sc s | IsActivityLeg (ZMod.torusCast _) sc K X ξ})
    (B := {ξ : ActivityLeg (L ^ 0 * (L * N')) sc s | IsActivityLeg (ZMod.torusCast _) sc K Y ξ})
    (fun _ hξ ↦ IsActivityLeg.mono hXY hξ)
    (levelZeroFirstActivity_mem_supportAlg_isActivityLeg (sc := sc) γ w ρ (ZMod.torusCast _) q L
      Zf 𝒳 X)
  have hI : localInteraction (fun x : ChamberSite (L ^ 0 * (L * N')) ↦ cubeIndex sc K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X ∈ supportAlg ℂ
        {ξ : ActivityLeg (L ^ 0 * (L * N')) sc s | IsActivityLeg (ZMod.torusCast _) sc K Y ξ} :=
    localInteraction_mem_supportAlg_of_mem _ _ m' (zero_mem _) (fun _ ha ↦ hXY ha)
      (fun _ ha ↦ hXY ha)
  simp only [secondFamily, AlgHom.toLinearMap_apply]
  rw [levelZeroFirstActivity_map_inr, fluctuationShift_map_inr_congr_of_mem_supportAlg
      (fun v hv ↦ pairMap_levelZeroFluctuationField_congr γ w ρ m Γ bL q α hL hNK hdvd hodd hN3
        hsc htY h hv) hE₃,
    fluctuationShift_map_inr_congr_of_mem_supportAlg
      (fun v hv ↦ pairMap_levelZeroFluctuationField_congr γ w ρ m Γ bL q α hL hNK hdvd hodd hN3
        hsc htY h hv) hI]

/-- **`E_0^#(X)` reads the connections only on the bonds meeting `X`** (eq:rgnl-log-activity at
`k = 0` with prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11586–11587), at the source's
level-zero data, with no domain premise: `E^#(X)` reads only the local terms of the polymers
`Y ⊆ X` (`fluctuationLogarithm_congr`), and these agree at every box point
(`levelZeroFiniteActivity_congr_of_meets`). -/
theorem levelZeroFluctuationLogarithm_congr_of_meets {L M K K' sc : ℕ} [NeZero L] [NeZero M]
    [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * (M * K'))) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < sc) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)}
    (h : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) →
        (ζ.1 + ζ.2) l = (ζ'.1 + ζ'.2) l) :
    levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ =
      levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ' := by
  unfold levelZeroFluctuationLogarithm fluctuationActivity
  refine congrArg _ (fluctuationLogarithm_congr _ _ _ _ _ Λ X fun t ht ↦ ?_)
  dsimp only
  refine congrArg _ (funext fun z ↦ ?_)
  exact levelZeroFiniteActivity_congr_of_meets (N' := M * K') γ w ρ m Γ bL q α hL hNK hdvd hodd
    hN3 hsc m' _ 𝒳 fun l hl ↦ h l (Or.imp (fun h' ↦ ht h') (fun h' ↦ ht h') hl)

/-- **The window conditions of the level-zero walk expansion hold at the step data** (witness of
the hypotheses of `isReadLocal_levelZeroScaledCorrection`): for odd `L ≥ 5`, `M = L^j` with
`j ≥ 2` (RNM1's `M = L^m`) and `K' ≥ 4`, the cube side `s = L^0 M` has `L ∣ s`, `s / L` odd,
`3 s + L ≤ L^0 L M K'` and `4 L < s`. -/
theorem levelZeroWindow_of_eq_pow {L M K' j : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (hj : 2 ≤ j)
    (hM : M = L ^ j) (hK' : 4 ≤ K') :
    L ∣ L ^ 0 * M ∧ Odd (L ^ 0 * M / L) ∧ 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) ∧
      4 * L < L ^ 0 * M := by
  subst hM
  simp only [pow_zero, one_mul]
  have hL0 : 0 < L := by omega
  have hLj : L ^ j = L * L ^ (j - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : L ≤ L ^ j := Nat.le_self_pow (by omega) L
  have h2 : L * L ≤ L ^ j := by
    calc L * L = L ^ 2 := by ring
      _ ≤ L ^ j := Nat.pow_le_pow_right hL0 hj
  refine ⟨dvd_pow_self L (by omega), ?_, ?_, ?_⟩
  · rw [hLj, Nat.mul_div_cancel_left _ hL0]
    exact hL.pow
  · calc 3 * L ^ j + L ≤ 5 * (L ^ j * 4) := by omega
      _ ≤ L * (L ^ j * K') := Nat.mul_le_mul hL5 (Nat.mul_le_mul_left _ hK')
  · calc 4 * L < 5 * L := by omega
      _ ≤ L * L := Nat.mul_le_mul_right _ hL5
      _ ≤ L ^ j := h2

/-- **Witness of the window conditions** at `L = 5`, `M = 5²`, `K' = 13`
(`levelZeroWindow_of_eq_pow`). -/
theorem levelZeroWindow_five :
    5 ∣ 5 ^ 0 * 25 ∧ Odd (5 ^ 0 * 25 / 5) ∧ 3 * (5 ^ 0 * 25) + 5 ≤ 5 ^ 0 * (5 * (25 * 13)) ∧
      4 * 5 < 5 ^ 0 * 25 :=
  levelZeroWindow_of_eq_pow (j := 2) (by decide) le_rfl le_rfl (by norm_num) (by norm_num)

/-- **The read clause of `E_0^* ∈ K_1^{x,ℂ}`** (QED3.tex 31a47c5 l.8614–8615 at level `1`: the
kernels "depend on the two connections only on bonds meeting `X`", asked of `E_0^*` by
prop:rgnl-scaled-correction l.12526–12528; the source's argument l.12577–12578: "The bonds meeting
`X` on which the coefficients depend scale to bonds meeting `Y`"), at the step data
(`p = torusCast`, the `L`-blocks, `ℓ = L`, the phases `τ₁` of `P_L`) and every other datum: two
connection pairs agreeing on the bonds meeting `Y` give the same `E_0^*(Y)` — on ALL pairs, with no
domain premise
(the form of the premise `hrd` of `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` follows
by forgetting the domain). The hypotheses are the window conditions of the level-zero walk
expansion, which hold at the step data `M = L^j`, `j ≥ 2`, odd `L ≥ 5`, `K' ≥ 4`
(`levelZeroWindow_of_eq_pow`). `levelZeroFluctuationLogarithm_congr_of_meets` carried by the
reblocking (`isReadLocal_reblockFamily`, `agreeOnMeets_connectionScale`); the seam translation
`𝒜_L ↦ 𝒜_L + A_χ` is the same on both pairs. -/
theorem isReadLocal_levelZeroScaledCorrection {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (hL : Odd L)
    (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < L ^ 0 * M) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    IsReadLocal (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * L ^ 0 * M) K') Y ζ ζ')
      (levelZeroScaledCorrection γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  unfold levelZeroScaledCorrection
  refine isReadLocal_reblockFamily
    (rd := fun X p p' ↦ AgreeOnMeets (cubeIndex (L ^ 0 * M) (L * K')) X p p') _ _ _
    (fun X _ ζ ζ' h ↦ agreeOnMeets_connectionScale rfl h) fun X p p' h ↦ ?_
  exact levelZeroFluctuationLogarithm_congr_of_meets (K := L * K') γ w ρ m Γ bL q α hL (by ring)
    hdvd hodd hN3 hsc m' 𝒳 b p₀ wl 𝒴 Λ X fun l hl ↦ by
      simp only [Pi.add_apply, (h l hl).1, (h l hl).2]

end LevelZeroRead

end AbelianGauge
