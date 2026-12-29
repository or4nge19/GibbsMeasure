/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityReality

/-!
# The charge line of the first-vertex symmetries at level zero

QED3.tex 31a47c5, prop:rg-step-first-vertex (l.11018–11053), the charge-conjugation line of
eq:rg-step-first-vertex-symmetries (l.11035: `Cg 𝒱_0(-Z, □) = 𝒱_0(Z, □)`), proof l.11092–11106:
"Charge conjugation interchanges the two halves. Its algebraic rule on the first half gives
`Cg[ψ̄(x)ᵀ m (ψ(x) + χ(x, x^{(3)}))] = (ψ̄(x) + χ̄(x, x^{(3)}))ᵀ (𝖢⁻¹ mᵀ 𝖢) ψ(x)` ... As
`𝖢⁻¹ M_3(x)ᵀ 𝖢 = M_3(x^{(3)})`, the first half at `-Z` becomes the second at `Z`; the reverse
relation gives the other half." Checked against the carrier's `firstVertex` (R/DensityStep): the
second half at the site `x` carries the hopping block and the bond phase of the neighbour
`x^{(3)} = chamberNeighbor p x last`; the neighbour map is an involution
(`chamberNeighbor_chamberNeighbor`), the bond phase at the neighbour is the inverse one
(`bondPhaseC_chamberNeighbor`) and the phase of `z⁻¹` is the inverse phase (`bondPhaseC_inv`), so
the identity holds site by site; `𝖢⁻¹ M_3(x)ᵀ 𝖢 = M_3(x^{(3)})` is `transpose_bondHopping` with
`𝖢 (-γ_μᵀ) 𝖢⁻¹ = γ_μ` (`chamberChargeConj_spec`).

* `Extraction.legSpinSubst_activityLegChart_single`: a spin–bar substitution of the activity legs
  on a generator, at any bar permutation (`legSpinSubst_one_single` at `τ = 1`);
  `chamberChargeConj_single_inl_zero` (and `_one`, `_inr_zero`, `_inr_one`).
* `Extraction.map_sum_smul_gen_mul_gen_of_swap`: a substitution exchanging two generator families
  carries a spin bilinear `Σ c_{αβ} e_{aα} e_{bβ}` to `-Σ (K'ᵀ cᵀ K)_{αβ} e_{b'α} e_{a'β}`.
* `AffineSignedPerm.map_firstVertex_of_charge`: the charge line for any generator families and a
  spin matrix `C` with `Cᵀ h_rᵀ C = h_{r R}`, `Cᵀ h_{r R}ᵀ C = h_r` on the hopping blocks.
* `chamberChargeConj_transpose_bondHopping`, `chamberChargeConj_transpose_bondHopping_mul`:
  `𝖢⁻¹ M_3(x)ᵀ 𝖢 = M_3(x^{(3)})` and the reverse relation, at every bond type.
* `map_chamberChargeConj_firstVertex_neg`: **the charge line of
  eq:rg-step-first-vertex-symmetries** at the chamber data and the level-zero generators, every
  complex cell field `Z` and every set of chamber sites; no hypothesis.
* `map_chamberChargeConj_levelZeroFirstFamily_neg`: the level-zero first families when
  `Z'(σ') = -Z(σ')`; `map_chamberChargeConj_localInteraction`: the level-zero local terms.

These are the inputs of the old-generator part of the charge symmetry of `E_0^#` (the premises
`ha`, `hi` of `isChargeConjugate_fluctuationActivity_of_val_eq`). The charge clause of `E_0^*` is
NOT proved here: the comparison of the Wick covariances (`Γ_0(-B)ᵀ = 𝖢⁻¹ Γ_0(B) 𝖢`, l.12461–12470),
the subvolume substitution form of the level-zero `F` and the box reflection remain (Divergences
NLM1-8.1-M′).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge.Extraction

section Single

variable {N sc : ℕ} {s : Type*} [Fintype s] [LinearOrder (ActivityLeg N sc s)]

/-- **A spin–bar substitution of the activity legs on a generator** (home: `ChamberLattice`, after
`legSpinSubst_one_single`, its case `τ = 1`): `legSpinSubst activityLegChart τ M e_{(ξ, ω)} =
∑_γ (M ω)_{spin ξ, γ} e_{(ξ[γ], τ ω)}`. -/
theorem legSpinSubst_activityLegChart_single (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ)
    (ξ : ActivityLeg N sc s) (ω : Fin 2) :
    legSpinSubst activityLegChart τ M (Pi.single (toLex (ξ, ω)) 1) =
      ∑ γ, M ω (legSpin ξ) γ • (Pi.single (toLex (legRespin ξ γ, τ ω)) 1 :
        ActivityLeg N sc s ×ₗ Fin 2 → ℂ) := by
  funext j
  obtain ⟨⟨ξ', ω'⟩, rfl⟩ := toLex.surjective j
  have h1 : legSpinSubst activityLegChart τ M (Pi.single (toLex (ξ, ω)) 1) (toLex (ξ', ω')) =
      legSpinSubst activityLegChart 1 M (Pi.single (toLex (ξ, ω)) 1) (toLex (ξ', τ.symm ω')) := by
    simp only [legSpinSubst_activityLegChart_apply, ofLex_toLex]
    rfl
  rw [h1, legSpinSubst_one_single]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Equiv.symm_apply_eq]

/-- **Charge conjugation on an unbarred ordinary leg**: `Cg ψ_α(x) = Σ_β C_{αβ} ψ̄_β(x)`
(`Cg ψ = 𝖢 ψ̄`). -/
theorem chamberChargeConj_single_inl_zero (C : Matrix s s ℂ) (x : ChamberSite N) (α : s) :
    chamberChargeConj (N := N) (sc := sc) C (Pi.single (toLex (Sum.inl (x, α), 0)) 1) =
      ∑ β, C α β • Pi.single (toLex (Sum.inl (x, β), 1)) 1 := by
  rw [chamberChargeConj, legSpinSubst_activityLegChart_single]
  rfl

/-- **Charge conjugation on a barred ordinary leg**: `Cg ψ̄_α(x) = Σ_β (-C)_{αβ} ψ_β(x)`
(`Cg ψ̄ = -𝖢 ψ`). -/
theorem chamberChargeConj_single_inl_one (C : Matrix s s ℂ) (x : ChamberSite N) (α : s) :
    chamberChargeConj (N := N) (sc := sc) C (Pi.single (toLex (Sum.inl (x, α), 1)) 1) =
      ∑ β, (-C) α β • Pi.single (toLex (Sum.inl (x, β), 0)) 1 := by
  rw [chamberChargeConj, legSpinSubst_activityLegChart_single]
  rfl

/-- **Charge conjugation on an unbarred Hölder leg** (the same rule on the same pair). -/
theorem chamberChargeConj_single_inr_zero (C : Matrix s s ℂ) (r : HolderPair N sc) (α : s) :
    chamberChargeConj (N := N) (sc := sc) C (Pi.single (toLex (Sum.inr (r, α), 0)) 1) =
      ∑ β, C α β • Pi.single (toLex (Sum.inr (r, β), 1)) 1 := by
  rw [chamberChargeConj, legSpinSubst_activityLegChart_single]
  rfl

/-- **Charge conjugation on a barred Hölder leg.** -/
theorem chamberChargeConj_single_inr_one (C : Matrix s s ℂ) (r : HolderPair N sc) (α : s) :
    chamberChargeConj (N := N) (sc := sc) C (Pi.single (toLex (Sum.inr (r, α), 1)) 1) =
      ∑ β, (-C) α β • Pi.single (toLex (Sum.inr (r, β), 0)) 1 := by
  rw [chamberChargeConj, legSpinSubst_activityLegChart_single]
  rfl

end Single

section Bilinear

variable {G s : Type*} [LinearOrder G] [Finite G] [Fintype s]

omit [Finite G] in
/-- **A generator substitution exchanging two families on a spin bilinear** (the algebraic rule
of the charge line, QED3.tex 31a47c5 l.11097–11101: "The sign from exchanging the odd factors
cancels the minus sign in the image of `ψ̄`"): if `S e_{a α} = Σ_γ K_{αγ} e_{a' γ}` and
`S e_{b β} = Σ_δ K'_{βδ} e_{b' δ}`, then `map S` carries `Σ_{αβ} c_{αβ} e_{a α} e_{b β}` to
`Σ_{αβ} (-(K'ᵀ cᵀ K))_{αβ} e_{b' α} e_{a' β}`. -/
theorem map_sum_smul_gen_mul_gen_of_swap (S : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (K K' : Matrix s s ℂ)
    {a b a' b' : s → G} (ha : ∀ α, S (Pi.single (a α) 1) = ∑ γ, K α γ • Pi.single (a' γ) 1)
    (hb : ∀ β, S (Pi.single (b β) 1) = ∑ δ, K' β δ • Pi.single (b' δ) 1) (c : s → s → ℂ) :
    map S (∑ α, ∑ β, c α β • (gen (a α) * gen (b β))) =
      ∑ α, ∑ β, (-(K'ᵀ * (Matrix.of c)ᵀ * K)) α β • (gen (b' α) * gen (a' β)) := by
  have hg : ∀ {f f' : s → G} {K₀ : Matrix s s ℂ},
      (∀ α, S (Pi.single (f α) 1) = ∑ γ, K₀ α γ • Pi.single (f' γ) 1) →
      ∀ α, map S (gen (f α)) = ∑ γ, K₀ α γ • gen (f' γ) := fun hf α ↦ by
    simp only [gen, map_apply_ι, hf, map_sum, map_smul]
  have hanti : ∀ γ δ, gen (a' γ) * gen (b' δ) = -(gen (b' δ) * gen (a' γ)) := fun γ δ ↦
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have hre : ∀ F : s → s → s → s → ExteriorAlgebra ℂ (G → ℂ),
      ∑ α, ∑ β, ∑ γ, ∑ δ, F α β γ δ = ∑ δ, ∑ γ, ∑ α, ∑ β, F α β γ δ := fun F ↦
    calc ∑ α, ∑ β, ∑ γ, ∑ δ, F α β γ δ = ∑ α, ∑ γ, ∑ δ, ∑ β, F α β γ δ :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm)
      _ = ∑ γ, ∑ δ, ∑ α, ∑ β, F α β γ δ := Finset.sum_comm.trans
            (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm)
      _ = ∑ δ, ∑ γ, ∑ α, ∑ β, F α β γ δ := Finset.sum_comm
  simp only [map_sum, map_smul, map_mul, hg ha, hg hb, Finset.sum_mul_sum, smul_mul_smul_comm,
    Finset.smul_sum, smul_smul, hanti, smul_neg, Finset.sum_neg_distrib]
  simp only [Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Matrix.of_apply, neg_smul,
    Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_smul, neg_inj]
  refine (hre _).trans (Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_)
  congr 1
  ring

end Bilinear

end AbelianGauge.Extraction

namespace AffineSignedPerm

open AbelianGauge.Extraction

section VertexCharge

variable {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {G : Type*} [LinearOrder G] [Finite G]
  (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G)

omit [Finite G] in
/-- **The charge line of the first-vertex symmetries for any generator families** (reduction of
eq:rg-step-first-vertex-symmetries, QED3.tex 31a47c5 l.11035, proof l.11092–11106, to the spin
matrix `C`): if a linear map `S` of the generators exchanges the two bars by `C`
(`S ψ_α = Σ C_{αβ} ψ̄_β`, `S ψ̄_α = -Σ C_{αβ} ψ_β`, the same on `χ, χ̄`) and
`Cᵀ h_rᵀ C = h_{r R}`, `Cᵀ h_{r R}ᵀ C = h_r` for the hopping blocks of the last bond
(`R = (wallReflection last).right`, the linear part of the neighbour), then `map S` carries
`𝒱(z⁻¹, S_x)` to `𝒱(z, S_x)` for every complex link field `z`, site measure and set of sites: at
each site the first half at `z⁻¹` becomes the second half at `z` and conversely
(`map_sum_smul_gen_mul_gen_of_swap`; `bondPhaseC_inv`, `bondPhaseC_chamberNeighbor`: the phase at
`z⁻¹` and the phase at the neighbour are the inverse phase). -/
theorem map_firstVertex_of_charge (S : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (C : Matrix s s ℂ)
    (hψ : ∀ x α, S (Pi.single (ψ (x, α)) 1) = ∑ β, C α β • Pi.single (ψb (x, β)) 1)
    (hψb : ∀ x α, S (Pi.single (ψb (x, α)) 1) = ∑ β, (-C) α β • Pi.single (ψ (x, β)) 1)
    (hχ : ∀ x α, S (Pi.single (χ (x, α)) 1) = ∑ β, C α β • Pi.single (χb (x, β)) 1)
    (hχb : ∀ x α, S (Pi.single (χb (x, α)) 1) = ∑ β, (-C) α β • Pi.single (χ (x, β)) 1)
    (hC : ∀ r, Cᵀ * (bondHopping γ w ρ r (Fin.last (n + 1)))ᵀ * C =
      bondHopping γ w ρ (r * (wallReflection (Fin.last (n + 1))).right) (Fin.last (n + 1)))
    (hC' : ∀ r, Cᵀ * (bondHopping γ w ρ (r * (wallReflection (Fin.last (n + 1))).right)
      (Fin.last (n + 1)))ᵀ * C = bondHopping γ w ρ r (Fin.last (n + 1)))
    (ν : ℂ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (Sx : Finset (X × SignedPerm (Fin (n + 1)))) :
    map S (firstVertex p γ w ρ ψ ψb χ χb ν z⁻¹ Sx) = firstVertex p γ w ρ ψ ψb χ χb ν z Sx := by
  have hc : ∀ (r r' : SignedPerm (Fin (n + 1))) (c c' : ℂ), c' = c →
      Cᵀ * (bondHopping γ w ρ r (Fin.last (n + 1)))ᵀ * C =
        bondHopping γ w ρ r' (Fin.last (n + 1)) →
      -(Cᵀ * (Matrix.of fun α β ↦ bondHopping γ w ρ r (Fin.last (n + 1)) α β * c')ᵀ * -C) =
        Matrix.of fun α β ↦ bondHopping γ w ρ r' (Fin.last (n + 1)) α β * c := by
    intro r r' c c' hcc h
    subst hcc
    have e : (Matrix.of fun α β ↦ bondHopping γ w ρ r (Fin.last (n + 1)) α β * c') =
        c' • bondHopping γ w ρ r (Fin.last (n + 1)) := by
      ext α β
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, smul_neg, neg_neg, h]
    ext α β
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hp1 : ∀ x : X × SignedPerm (Fin (n + 1)), bondPhaseC p z⁻¹ x (Fin.last (n + 1)) - 1 =
      bondPhaseC p z (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1)) - 1 :=
    fun x ↦ by rw [bondPhaseC_inv, bondPhaseC_chamberNeighbor]
  have hp2 : ∀ x : X × SignedPerm (Fin (n + 1)),
      bondPhaseC p z⁻¹ (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1)) - 1 =
        bondPhaseC p z x (Fin.last (n + 1)) - 1 :=
    fun x ↦ by rw [bondPhaseC_inv, bondPhaseC_chamberNeighbor, inv_inv]
  unfold firstVertex
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mul_add, add_mul, smul_add, Finset.sum_add_distrib, map_add]
  rw [map_sum_smul_gen_mul_gen_of_swap S (-C) C (hψb x) (hψ x),
    map_sum_smul_gen_mul_gen_of_swap S (-C) C (hψb x) (hχ x),
    map_sum_smul_gen_mul_gen_of_swap S (-C) C (hψb x) (hψ x),
    map_sum_smul_gen_mul_gen_of_swap S (-C) C (hχb x) (hψ x),
    hc x.2 (chamberNeighbor p x (Fin.last (n + 1))).2 _ _ (hp1 x) (hC x.2),
    hc (chamberNeighbor p x (Fin.last (n + 1))).2 x.2 _ _ (hp2 x) (hC' x.2)]
  simp only [Matrix.of_apply]
  abel

end VertexCharge

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroCharge

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K']

omit [NeZero N] [NeZero K] [NeZero K'] in
/-- **`𝖢⁻¹ M_3(x)ᵀ 𝖢 = M_3(x^{(3)})` for the chamber hopping blocks** (QED3.tex 31a47c5
l.11102–11104, at every bond type): RN1's `𝖢 = iγ₂` has `𝖢ᵀ = 𝖢⁻¹ = -𝖢` and
`𝖢 (-γ_μᵀ) 𝖢⁻¹ = γ_μ` (`chamberChargeConj_spec`), and transposing the block of a bond gives the
block of the reversed bond with `-γ_μᵀ` (`transpose_bondHopping`). -/
theorem chamberChargeConj_transpose_bondHopping (w : Fin 4 → ℝ) (ρ : ℝ) (r : SignedPerm (Fin 3))
    (i : Fin 4) :
    (Complex.I • chamberGamma 1)ᵀ * (bondHopping chamberGamma w ρ r i)ᵀ *
        (Complex.I • chamberGamma 1) =
      bondHopping chamberGamma w ρ (r * (wallReflection i).right) i := by
  obtain ⟨-, -, -, hC, -, hCt, hCC, -, hγC, -, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  rw [hγ] at hC hγC
  rw [hC] at hCt hCC hγC
  have hr : r = r * (wallReflection i).right * (wallReflection i).right := by
    rw [mul_assoc, wallReflection_right_mul_self, mul_one]
  conv_lhs => rw [hr]
  rw [transpose_bondHopping, hCt, Matrix.neg_mul, Matrix.neg_mul, ← Matrix.mul_neg,
    mul_bondHopping_mul w ρ hCC]
  exact congrArg (fun g ↦ bondHopping g w ρ _ i) (funext hγC)

omit [NeZero N] [NeZero K] [NeZero K'] in
/-- **The reverse relation**: `𝖢⁻¹ M_3(x^{(3)})ᵀ 𝖢 = M_3(x)` (`transpose_bondHopping`). -/
theorem chamberChargeConj_transpose_bondHopping_mul (w : Fin 4 → ℝ) (ρ : ℝ)
    (r : SignedPerm (Fin 3)) (i : Fin 4) :
    (Complex.I • chamberGamma 1)ᵀ * (bondHopping chamberGamma w ρ (r * (wallReflection i).right)
        i)ᵀ * (Complex.I • chamberGamma 1) = bondHopping chamberGamma w ρ r i := by
  obtain ⟨-, -, -, hC, -, hCt, hCC, -, hγC, -, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  rw [hγ] at hC hγC
  rw [hC] at hCt hCC hγC
  rw [transpose_bondHopping, hCt, Matrix.neg_mul, Matrix.neg_mul, ← Matrix.mul_neg,
    mul_bondHopping_mul w ρ hCC]
  exact congrArg (fun g ↦ bondHopping g w ρ _ i) (funext hγC)

omit [NeZero N] [NeZero K] [NeZero K'] in
/-- **[NL1, eq:rg-step-first-vertex-symmetries, `Cg 𝒱_0(-Z, □) = 𝒱_0(Z, □)`]** (QED3.tex
31a47c5 l.11035, proof l.11092–11106, for the vertex `𝒱_0` of eq:rg-step-first-vertex,
l.10998–11007): at the chamber spin matrices, RN1's `𝖢 = iγ₂` (`Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ`,
the same on the Hölder legs) and the level-zero generators (ordinary legs `ψ, ψ̄`, Hölder legs
`χ, χ̄` of the pairs `(x, x^{(3)})`), charge conjugation carries the vertex at the link field of
`-Z` to the vertex at the link field of `Z`, for every lattice embedding, weights, `ρ`, charge, site
measure, set of chamber sites and complex cell field `Z`. No hypothesis. -/
theorem map_chamberChargeConj_firstVertex_neg [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (w : Fin 4 → ℝ) (ρ q : ℝ) (ν : ℂ)
    (Zc : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) (Sx : Finset (ChamberSite N)) :
    map (chamberChargeConj (Complex.I • chamberGamma 1))
      (firstVertex p chamberGamma w ρ
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) ν
        (expLinkC q (-Zc)) Sx) =
      firstVertex p chamberGamma w ρ
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) ν
        (expLinkC q Zc) Sx := by
  rw [expLinkC_neg]
  exact map_firstVertex_of_charge p chamberGamma w ρ _ _ _ _ _ (Complex.I • chamberGamma 1)
    (fun x α ↦ chamberChargeConj_single_inl_zero _ x α)
    (fun x α ↦ chamberChargeConj_single_inl_one _ x α)
    (fun x α ↦ chamberChargeConj_single_inr_zero _ _ α)
    (fun x α ↦ chamberChargeConj_single_inr_one _ _ α)
    (fun r ↦ chamberChargeConj_transpose_bondHopping w ρ r _)
    (fun r ↦ chamberChargeConj_transpose_bondHopping_mul w ρ r _) ν _ Sx

omit [NeZero K] [NeZero K'] in
/-- **[NL1, charge of the first families] at `k = 0`** (QED3.tex 31a47c5 l.12397–12399: "The
first-step vertex has this symmetry by its explicit two-half formula", with l.11559–11561,
`G₁ = 𝒱_0(Z(s'), □)`, `G₂ = G₃ = 0`): at the chamber data, if the photon fields satisfy
`Z'(σ') = -Z(σ')` at the photon parameters `σ'` of the vertex `σ`, then
`Cg G_i(σ, X; Z') = G_i(σ, X; Z)` for RN1's `𝖢 = iγ₂`, every `i`, every polymer `X`
(`map_chamberChargeConj_firstVertex_neg`). -/
theorem map_chamberChargeConj_levelZeroFirstFamily_neg
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ)
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hZ : Zf' (fun j ↦ σ (.inl j)) = -Zf fun j ↦ σ (.inl j)) :
    map (chamberChargeConj (Complex.I • chamberGamma 1))
      (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf' i X σ) =
      levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf i X σ := by
  have hA : (fun c ↦ Zf' (fun j ↦ σ (.inl j)) (LatticeLink.equivCubicalCell.symm c)) =
      -fun c ↦ Zf (fun j ↦ σ (.inl j)) (LatticeLink.equivCubicalCell.symm c) := by
    rw [hZ]
    rfl
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero, hX, ↓reduceIte]
      rw [hA]
      exact map_chamberChargeConj_firstVertex_neg p w ρ q _ _ _
    · simp [levelZeroFirstFamily, hX]
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

omit [NeZero K] [NeZero K'] in
/-- **Charge conjugation on the level-zero local terms** (QED3.tex 31a47c5 l.12414–12423, the
mass form `m ⟨ψ̄, ψ⟩` is charge symmetric: `𝖢 = iγ₂` is monomial with entries `±1`; the
activity-leg form of `map_legSpinSubst_localInteraction_neg_chamber`): if `Cg F'(X) = F(X)` for
every `X`, then `Cg I'(X) = I(X)` for the local terms `I = F - [|X| = 1] m ⟨ψ̄, ψ⟩_X` on the
ordinary legs, at every mass and site measure. -/
theorem map_chamberChargeConj_localInteraction [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))]
    {Cc : Type*} [DecidableEq Cc] (cube : ChamberSite N → Cc) (ν : ℝ) (m : ℂ)
    {F' F : Finset Cc → ExteriorAlgebra ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hF : ∀ X, map (chamberChargeConj (Complex.I • chamberGamma 1)) (F' X) = F X)
    (X : Finset Cc) :
    map (chamberChargeConj (Complex.I • chamberGamma 1))
        (localInteraction cube
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν m F' X) =
      localInteraction cube
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν m F X := by
  have hd : map (chamberChargeConj (Complex.I • chamberGamma 1))
      (diagBilin cube
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν 1 X) =
      diagBilin cube
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν 1 X := by
    rw [chamberChargeConj_eq_monomialSubst (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))
      smul_chamberGamma_one_apply_eq_zero]
    refine map_monomialSubst_diagBilin_one _ _ (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))
      _ smul_chamberGamma_one_apply_mul_self ?_ ?_ ?_ ?_ ν X <;> intro a <;> rfl
  unfold localInteraction
  rw [map_sub, hF]
  split_ifs
  · rw [map_smul, hd]
  · rw [map_zero]

omit [NeZero K] [NeZero K'] in
/-- **The charge conjugation of the level-zero local terms of `F`** (no incoming activity at
`k = 0`, so `I(X) = -[|X| = 1] m' ⟨ψ̄, ψ⟩_X`): `Cg I(X) = I(X)` at every mass and site measure
(`map_chamberChargeConj_localInteraction` at the zero activity; the instance used by the level-zero
`F`). -/
theorem map_chamberChargeConj_localInteraction_zero
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] {Cc : Type*} [DecidableEq Cc]
    (cube : ChamberSite N → Cc) (ν : ℝ) (m : ℂ) (X : Finset Cc) :
    map (chamberChargeConj (Complex.I • chamberGamma 1))
        (localInteraction cube
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν m 0 X) =
      localInteraction cube
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν m 0 X :=
  map_chamberChargeConj_localInteraction cube ν m (fun _ ↦ map_zero _) X

/-- **The charge identity of the level-zero first families at the reflected box point** (what
the old-generator premise `ha` of the charge symmetry of `E_0^#` uses, with the box
reflection `Φ ↦ -Φ` of QED3.tex 31a47c5 l.12481–12483, and a witness of the hypothesis `hZ` of
`map_chamberChargeConj_levelZeroFirstFamily_neg` at the source's photon fields): for the photon
fields `Z' = Z(·; -Φ)` and `Z = Z(·; Φ)` of the reflected and the original box point,
`Cg G_i(σ, X; Z') = G_i(σ, X; Z)` at every vertex `σ`, polymer and box point
(`weakenedBasisFluctuation_piCongrRight_iccNeg` at `k = 0`). -/
theorem map_chamberChargeConj_levelZeroFirstFamily_box {L M : ℕ} [NeZero L] [NeZero M]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (q : ℝ) {κb : Type*}
    [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p₀ : ℝ}
    (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    ExteriorAlgebra.map (chamberChargeConj (Complex.I • chamberGamma 1))
      (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b
          (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))))
        i X σ) =
      levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b (fun c ↦ (Φ c : ℝ))) i X σ :=
  map_chamberChargeConj_levelZeroFirstFamily_neg w ρ p q _ _ i X σ
    (LatticeGauge.Abelian.weakenedBasisFluctuation_piCongrRight_iccNeg _ b Φ _)

end LevelZeroCharge

end AbelianGauge
