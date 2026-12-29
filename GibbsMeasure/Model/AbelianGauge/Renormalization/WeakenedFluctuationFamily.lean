/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFirstPhoton
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationFieldSymmetry

/-!
# Weakened photon fluctuation families of the renormalisation step

The photon fluctuation of the step of QED3.tex 31a47c5 §RGNL enters the step only through the
composite field `Z(s')ζ = H(s) C C^{1/2}(s') ζ` of the box coordinates `ζ`
(eq:rgnl-weakened-photon, l.11269–11272). This file names the properties of such a family that
the step reads, as a predicate on the family, and proves that the native family
`weakenedBasisFluctuation` of the torus has them.

ROUTE OF RECORD (coordinator ruling 35): the step is generalised in the PHOTON fluctuation family
only. This is NARROWER THAN THE PRINT: prop:rgcov-projected-system (l.12941–13054) is printed for
kernel systems of both kinds (l.11203–11268); here the photon kernels enter through the composite
field only, and the fermion families stay the torus's own. The clauses are consequences of the
printed kernel hypotheses: the bound of prop:rgnl-contour-domains (l.11293–11297, from
prop:photon-weakened-bounds l.6103–6118), the restriction eq:rgnl-restricted-photon
(l.11617–11635; at level zero with the diagonal family, l.11275–11276, l.11647–11655), full
strength (l.6065–6066, l.11229–11230) and lattice covariance (l.6195–6200).

## Main results

* `IsWeakenedFluctuationFamily`: the predicate (falsifiable clauses; no clause stores an owed
  theorem). The component clause carries `1 ≤ k`; its level-zero form is the tenth clause
  `levelZero_apply_congr_of_weakeningCells` (premise `k = 0`, link condition at the `M`-cubes).
* `isWeakenedFluctuationFamily_weakenedBasisFluctuation`: the native family satisfies it under its
  charge ceiling `2 C r^{n_P + n_R} e^{ε/4} ≤ 1`, with photon constants `C`, `γ` uniform in the
  level and the volume;
  `exists_chargeCeiling_isWeakenedFluctuationFamily_weakenedBasisFluctuation`: the same with the
  ceiling as `∃ ē`.
* `IsWeakenedFluctuationFamily.mono`: the clauses at a radius `r` and box radius `p₀` give those at
  smaller radii (the chain reads the polydisc at `r = M^{1/54}` and at `r = 1`).
-/

@[expose] public section

noncomputable section

open Finset Matrix Filter Topology LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

/-- **Label RV115-h.** ROUTE PREDICATE, NARROWER THAN THE PRINT (ruling 35). QED3.tex 31a47c5
eq:rgnl-weakened-photon l.11271–11273: a predicate on the composite field Z(s′)ζ, not on the two
photon kernels; its clauses are the consequences prop:rgnl-contour-domains (l.11293–11297),
eq:rgnl-restricted-photon (l.11617–11635 at k ≥ 1; at k = 0 with the diagonal family of
l.11275–11276, l.11647–11655: the tenth clause, ruling 224), full strength (l.6065–6066) and
lattice covariance (l.6195–6200) of the printed kernel hypotheses (l.11203–11268). One instance
is a theorem (the native family, under its charge ceiling); the projected instance is OWED.
Completeness of the clause list is not checked.

**A weakened photon fluctuation family of the step at level `k`**: a family
`Z(z, σ')` of complex link fields on the level-`k` torus `(ℤ/L^k (L (M K')))³`, indexed by the
box coordinates `z` of the photon fluctuation (`(ℤ/M K')³ × κ_b ⊕` the noncentral faces) and by the
weakening parameters `σ' = (s'_M, s'_{LM})` on the `M`-cubes `(ℤ/L K')³` and the `L M`-cubes
`(ℤ/K')³` (QED3.tex 31a47c5 eq:rgnl-weakened-photon l.11271–11273), with the clauses the step reads,
at the polydisc radius `r`, the box radius `p₀`, the charge `e`, the exponent `ε` and the Hölder
exponent `θ`:
* `differentiable`: holomorphic in the parameters (l.6064, l.11216);
* `map_add`, `map_smul`: linear in the box coordinates (l.11271–11273);
* `star_apply`: real at real box coordinates (l.6064–6065, l.11230–11232);
* `isLocallyRegular`: on the box `|z| ≤ p₀` and the polydisc `‖σ'‖ ≤ r` the three local norms are
  at most `½ e^{-ε/2}` (prop:rgnl-contour-domains l.11293–11297);
* `dependsOn`: only the coordinates over the active `L M`-cubes are read (l.11586–11588);
* `apply_congr_of_weakeningCells`: the component restriction of eq:rgnl-restricted-photon
  (l.11617–11635) at levels `k ≥ 1`, the link condition at the `L^k M`-cubes;
* `one`: full strength, `Z(z, 1) = H_k^ph Sq_k z` (l.6065–6066, l.11229–11230);
* `linkMap_blockSymm`: lattice covariance with transformed parameters (l.6195–6200,
  l.12249–12260), at odd `M`, `K'`;
* `levelZero_apply_congr_of_weakeningCells` (the tenth clause, ruling 224): the component
  restriction at level `k = 0` with the diagonal family (l.11275–11276, l.11647–11655), under
  `L ∣ M` and with the link condition at the `M`-cubes, as the native lemma
  `weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells` states it. -/
structure IsWeakenedFluctuationFamily (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (r p₀ e ε θ : ℝ)
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) : Prop where
  differentiable : ∀ z l, Differentiable ℂ fun σ' ↦ Z z σ' l
  map_add : ∀ z z' σ', Z (z + z') σ' = Z z σ' + Z z' σ'
  map_smul : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ'
  star_apply : ∀ z σ', star (Z z σ') = Z z (star σ')
  isLocallyRegular : ∀ z, (∀ c, |z c| ≤ p₀) → ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
    IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      (Z z σ')
  dependsOn : ∀ {σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ}
    {Y : Finset (Fin 3 → ZMod (L * K'))},
    (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
    DependsOn (fun z ↦ Z z σ')
      {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M (L * K') x ∈ Y}
  apply_congr_of_weakeningCells : 1 < L → 1 ≤ k → L ∣ M →
    ∀ (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
      {X : Finset (Fin 3 → ZMod (L * K'))}
      {Y : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))}
      {t t' : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ},
      (∀ q ∈ Y, ∀ q', (∃ u ∈ Polymer.weakeningCells L q, ∃ v ∈ Polymer.weakeningCells L q',
        u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj u v) →
          t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ Polymer.weakeningCells L q, ∃ x ∈ X,
        u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj u x) → q ∈ Y) →
      ∀ {D : Finset (Fin 3 → ZMod (L * K'))},
      (∀ d ∈ D, d ∈ X ∨ ∃ q ∈ Y, d ∈ Polymer.weakeningCells L q) →
      ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      (cubeIndex (L ^ k * M) (L * K') l.site ∈ D ∨
        cubeIndex (L ^ k * M) (L * K') (l.site + Pi.single l.dir 1) ∈ D) →
      Z z (fun i ↦ t (.inl i)) l = Z z (fun i ↦ t' (.inl i)) l
  one : ∀ z, Z z 1 =
    chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z)
  linkMap_blockSymm : ∀ (hL : Odd L), Odd M → Odd K' → ∀ {r : SignedPerm (Fin 3)}
    (hr : r.right = 1) (aH aR : Fin 3 → ℤ), blockSymm M r aH = blockSymm (M * L) r aR →
    ∀ t : κb → ℤˣ, (∀ i, blockSignChange (Fin 3) L r.left (bE i) =
      ((t i : ℤ) : ℝ) • (bE i : EuclideanSpace ℝ (BlockBond (Fin 3) L))) →
    ∀ z z' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
    (∀ Υ, z' ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
        r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) =
      (((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
        r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
          ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℝ) * z Υ) →
    ∀ (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
      (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)),
      Z z' σ' (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (L ^ k * M) r aH) :
            Equiv.Perm (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          r.right (fun i ↦ r.left (r.right i)) l) =
        ((r.left (r.right l.dir) : ℤ) : ℂ) *
          Z z (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l
  levelZero_apply_congr_of_weakeningCells : k = 0 → L ∣ M →
    ∀ (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
      {X : Finset (Fin 3 → ZMod (L * K'))}
      {Y : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))}
      {t t' : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ},
      (∀ q ∈ Y, ∀ q', (∃ u ∈ Polymer.weakeningCells L q, ∃ v ∈ Polymer.weakeningCells L q',
        u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj u v) →
          t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ Polymer.weakeningCells L q, ∃ x ∈ X,
        u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj u x) → q ∈ Y) →
      ∀ {D : Finset (Fin 3 → ZMod (L * K'))},
      (∀ d ∈ D, d ∈ X ∨ ∃ q ∈ Y, d ∈ Polymer.weakeningCells L q) →
      ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      (cubeIndex M (L * K') l.site ∈ D ∨
        cubeIndex M (L * K') (l.site + Pi.single l.dir 1) ∈ D) →
      Z z (fun i ↦ t (.inl i)) l = Z z (fun i ↦ t' (.inl i)) l

namespace IsWeakenedFluctuationFamily

variable {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K'] {κb : Type*} [Fintype κb]
  {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} {r p₀ e ε θ : ℝ}
  {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
    ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
    LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}

/-- **Smaller radii**: the clauses at the polydisc radius `r` and the box radius `p₀` give those
at every `r' ≤ r` and `p₀' ≤ p₀` (only the clause `isLocallyRegular` reads them). The chain reads
the polydisc at `r = M^{1/54}` (the bound of the local terms) and at `r = 1` (the photon domain of
the step). -/
theorem mono (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z) {r' p₀' : ℝ}
    (hr : r' ≤ r) (hp : p₀' ≤ p₀) : IsWeakenedFluctuationFamily L k M K' bE r' p₀' e ε θ Z :=
  { hZ with
    isLocallyRegular := fun z hz σ' hσ' ↦
      hZ.isLocallyRegular z (fun c ↦ (hz c).trans hp) σ' fun i ↦ (hσ' i).trans hr }

/-- **The field vanishes at the centre of the box**: `Z(0, σ') = 0` (from `map_smul`). -/
theorem apply_zero (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) : Z 0 σ' = 0 := by
  have h := hZ.map_smul 0 0 σ'
  rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h

end IsWeakenedFluctuationFamily

/-- **The native weakened photon fluctuation is a weakened fluctuation family** (QED3.tex 31a47c5
eq:rgnl-weakened-photon l.11269–11272 at the torus's own kernels): for odd `L` and `0 ≤ θ < 1`
there are photon constants `C ≥ 0`, `γ > 0` such that at every level `k` and every volume with
`9 ≤ L^k M`, `2 ≤ L K'`, `2 ≤ M`, every radius `r ≥ 1` with `n_P log r ≤ γ M / 2`,
`n_R log r ≤ γ L M / 2` (photon-weakening-scale), and every charge `e > 0`, exponent `ε` and box
radius `0 ≤ p₀ ≤ e^{-ε/4}` under the CHARGE CEILING `2 C r^{n_P + n_R} e^{ε/4} ≤ 1`, the family
`weakenedBasisFluctuation (L^k) L M (L K') M K' k bE` satisfies every clause. Proofs: the native
lemmas `differentiable_weakenedBasisFluctuation_apply`, the definition (linearity),
`star_weakenedBasisFluctuation`, `exists_isLocallyRegular_weakenedBasisFluctuation`,
`dependsOn_weakenedBasisFluctuation`, `weakenedBasisFluctuation_apply_congr_of_weakeningCells`,
`chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation`,
`weakenedBasisFluctuation_linkMap_blockSymm`,
`weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells` (the tenth clause). -/
theorem isWeakenedFluctuationFamily_weakenedBasisFluctuation {L : ℕ} [NeZero L] (hL : Odd L)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (M K' k : ℕ) [NeZero M] [NeZero K'], 9 ≤ L ^ k * M →
      2 ≤ L * K' → 2 ≤ M → ∀ r : ℝ, 1 ≤ r →
      minimizerParamCount (Fin 3) * Real.log r ≤ γ / 2 * M →
      rootParamCount (Fin 3) * Real.log r ≤ γ / 2 * (L * M) →
      ∀ {e ε p₀ : ℝ}, 0 < e → 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
      2 * (C * r ^ (minimizerParamCount (Fin 3) + rootParamCount (Fin 3))) * e ^ (ε / 4) ≤ 1 →
      IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE) := by
  obtain ⟨C, γ, hC, hγ, hreg⟩ := exists_isLocallyRegular_weakenedBasisFluctuation (ι := Fin 3) L hL
    hθ0 hθ1 bE
  refine ⟨C, γ, hC, hγ, fun M K' k _ _ h9 hK2 hM2 r hr hlog₁ hlog₂ e ε p₀ he hp₀ hp hch ↦ ?_⟩
  exact
    { differentiable := fun z l ↦
        differentiable_weakenedBasisFluctuation_apply (n := L ^ k) (L := L) (M := M) (K := L * K')
          (M' := M) (K' := K') k bE z l
      map_add := fun z z' σ' ↦ by
        funext l
        simp only [weakenedBasisFluctuation, mulVec, dotProduct, Pi.add_apply,
          Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      map_smul := fun c z σ' ↦ by
        funext l
        simp only [weakenedBasisFluctuation, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      star_apply := fun z σ' ↦ star_weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ'
      isLocallyRegular := fun z hz σ' hσ' ↦
        hreg (L ^ k) (M * K') M (L * K') M K' k hL.pow (by ring) h9 hK2 rfl hM2 r hr hlog₁
          hlog₂ he hp₀ hp hch z hz σ' hσ'
      dependsOn := fun hY ↦
        dependsOn_weakenedBasisFluctuation (n := L ^ k) (N := M * K') (M := M) (K := L * K')
          (M' := M) (K' := K') (n' := L * K') hL rfl (by ring) (NeZero.pos M) k bE hY
      apply_congr_of_weakeningCells := fun hL1 hk hLM z {_} {_} {_} {_} hc ha hat {_} hD l hl ↦
        weakenedBasisFluctuation_apply_congr_of_weakeningCells hL hL1 hk hLM bE z hc ha hat hD l
          hl
      one := fun z ↦
        (chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L (M * K') k bE
          hL (M := M) (K := L * K') M K' (by ring) (le_trans (by norm_num) h9) hK2 z).symm
      linkMap_blockSymm := fun hL' hM hK' {_} hr aH aR hG t ht z z' hz σ' l ↦
        weakenedBasisFluctuation_linkMap_blockSymm (n := L ^ k) (N := M * K') (M := M)
          (K := L * K') (M' := M) (K' := K') (by ring) rfl hL'.pow hL' hM (hL'.mul hK') hM hK'
          hr aH aR hG k bE t ht z z' hz σ' l
      levelZero_apply_congr_of_weakeningCells := fun hk hLM z {_} {_} {_} {_} hc ha hat {_} hD l
          hl ↦ by
        subst hk
        exact weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells hL hLM bE z hc ha
          hat hD l hl }

/-- **The native instance with its charge ceiling as `∃ ē`** (the frame of
`isWeakenedFluctuationFamily_weakenedBasisFluctuation`; the ceiling depends on the radius `r`, as
the print's ceiling depends on `C_w`, l.11236–11268): for every `ε > 0` there is `ē > 0` such that
at every charge `0 < e ≤ ē` and box radius `0 ≤ p₀ ≤ e^{-ε/4}` the native family satisfies every
clause. -/
theorem exists_chargeCeiling_isWeakenedFluctuationFamily_weakenedBasisFluctuation {L : ℕ}
    [NeZero L] (hL : Odd L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (M K' k : ℕ) [NeZero M] [NeZero K'], 9 ≤ L ^ k * M →
      2 ≤ L * K' → 2 ≤ M → ∀ r : ℝ, 1 ≤ r →
      minimizerParamCount (Fin 3) * Real.log r ≤ γ / 2 * M →
      rootParamCount (Fin 3) * Real.log r ≤ γ / 2 * (L * M) → ∀ ε : ℝ, 0 < ε →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē → ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
        IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE) := by
  obtain ⟨C, γ, -, hγ, h⟩ := isWeakenedFluctuationFamily_weakenedBasisFluctuation hL hθ0 hθ1 bE
  refine ⟨γ, hγ, fun M K' k _ _ h9 hK2 hM2 r hr hlog₁ hlog₂ ε hε ↦ ?_⟩
  obtain ⟨ē, hē, hP⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (2 * (C * r ^ (minimizerParamCount (Fin 3) +
      rootParamCount (Fin 3)))) one_pos (by positivity : (0 : ℝ) < ε / 4))
  exact ⟨ē, hē, fun e he heē p₀ hp₀ hp ↦
    h M K' k h9 hK2 hM2 r hr hlog₁ hlog₂ he hp₀ hp (hP e he heē)⟩

/-- **Witness of the frame of the native instance** at the chain's smallest volume (`L = 3`,
level `k = 1`, `M = 9`, `K' = 13`, as in the step's frame `9 ≤ M`, `13 ≤ K'`), the radius `r = 1`,
the exponent `ε = 1/200`, the Hölder exponent `θ = 0` and the box radius `p₀ = 0`: some charge
`e > 0` makes the native family a weakened fluctuation family, for every orthonormal basis of the
axial kernel. -/
theorem exists_isWeakenedFluctuationFamily_weakenedBasisFluctuation_witness {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) 3)) :
    ∃ e : ℝ, 0 < e ∧ IsWeakenedFluctuationFamily 3 1 9 13 bE 1 0 e (1 / 200) 0
      (weakenedBasisFluctuation (3 ^ 1) 3 9 (3 * 13) 9 13 1 bE) := by
  obtain ⟨γ, hγ, h⟩ := exists_chargeCeiling_isWeakenedFluctuationFamily_weakenedBasisFluctuation
    (L := 3) ⟨1, rfl⟩ le_rfl one_pos bE
  have hlog₁ : minimizerParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * ((9 : ℕ) : ℝ) := by
    rw [Real.log_one, mul_zero]
    positivity
  have hlog₂ : rootParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * (((3 : ℕ) : ℝ) * ((9 : ℕ) : ℝ)) := by
    rw [Real.log_one, mul_zero]
    positivity
  obtain ⟨ē, hē, hP⟩ := h 9 13 1 (by norm_num) (by norm_num) (by norm_num) 1 le_rfl hlog₁ hlog₂
    (1 / 200) (by norm_num)
  exact ⟨ē, hē, hP ē hē le_rfl 0 le_rfl (Real.rpow_nonneg hē.le _)⟩

end AbelianGauge

namespace AbelianGauge

/-- **Review RV118 (ruling 39 (b)).** The witness is at polydisc radius r = 1, θ = 0, L = 3 (off the
print's L ≥ 4^8 and 1 − ε < α).

**Witness of the native instance inside the frame of route step B2, at a box of positive
radius** (review RV115 finding 5: the witness above is at the box radius `p₀ = 0`, where the clause
with the charge ceiling is not exercised, and at `M = 9`, off the frame `4 L < M`): at `L = 3`,
level `k = 1`, `M = 27`, `K' = 13`, the radius `r = 1`, `ε = 1/200`, `θ = 0` and the largest
admissible box radius `p₀ = e^{-ε/4}`, some charge `e > 0` makes the native family a weakened
fluctuation family, for every orthonormal basis of the axial kernel. Not witnessed: that the
family is nonzero, and a non-native instance. -/
theorem exists_isWeakenedFluctuationFamily_weakenedBasisFluctuation_witness_box {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) 3)) :
    ∃ e : ℝ, 0 < e ∧ IsWeakenedFluctuationFamily 3 1 27 13 bE 1 (e ^ (-(1 / 200 : ℝ) / 4)) e
      (1 / 200) 0 (weakenedBasisFluctuation (3 ^ 1) 3 27 (3 * 13) 27 13 1 bE) := by
  obtain ⟨γ, hγ, h⟩ := exists_chargeCeiling_isWeakenedFluctuationFamily_weakenedBasisFluctuation
    (L := 3) ⟨1, rfl⟩ le_rfl one_pos bE
  have hlog₁ : minimizerParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * ((27 : ℕ) : ℝ) := by
    rw [Real.log_one, mul_zero]
    positivity
  have hlog₂ : rootParamCount (Fin 3) * Real.log 1 ≤
      γ / 2 * (((3 : ℕ) : ℝ) * ((27 : ℕ) : ℝ)) := by
    rw [Real.log_one, mul_zero]
    positivity
  obtain ⟨ē, hē, hP⟩ := h 27 13 1 (by norm_num) (by norm_num) (by norm_num) 1 le_rfl hlog₁
    hlog₂ (1 / 200) (by norm_num)
  exact ⟨ē, hē, hP ē hē le_rfl _ (Real.rpow_nonneg hē.le _) le_rfl⟩

end AbelianGauge
