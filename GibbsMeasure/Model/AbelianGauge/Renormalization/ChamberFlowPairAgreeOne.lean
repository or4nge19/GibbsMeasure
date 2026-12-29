/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowProjectedFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatDeterminant

/-!
# The agreement at level one at the projected family, reduced to its two entries

The first non-vacuous case of the induction of QED3.tex 31a47c5, proof of thm:rgfl-common-pair
(l.13779–13789: both trajectories start at the same pair and zero activities, and
thm:rgcov-step-comparison, l.13179–13193 at `k = 0`, identifies the outgoing activities on flat
polymers): the top torus's level-one pair activity on the side `T + 1` and the level-one pair
activity on the side `T` run at the flow's projected sequence of photon families
(`chamberFlowProjectedFamily`) agree on flat polymers (`chamberFlowPairAgree` at level `1`).

REDUCTION, said first. The two entries of the level-zero step are PREMISES, named in the
statement's docstring: (i) the level-zero determinant shifts of the two sides agree on flat
polymers at the scaled connections of the outgoing domains (the comparison of the level-zero
local determinants, l.13233–13243); (ii) the two level-zero scaled corrections `E_0^*` (the top
torus's own at side `T + 1`, the one at the projected family at side `T`) agree on flat polymers
on the outgoing domains (the local calculus at zero, l.13245–13293: the finite activity at the
photon family, the fermion families at the vertices, the field integrals on two different
coordinate and mode sets, the Mayer identification). The memberships of both steps are
discharged here: the top by `exists_chargeCeiling_chamberFlowPairStepZero_eq_castSide_of_rate`
(the level-zero step on the top torus), the side `T` by
`exists_chargeCeiling_chamberFlowPairStepZeroOf_projected_eq_castSide_of_rate` (the level-zero
step at the projected family). NARROWER THAN THE PRINT: the photon family only; the fermion
families are the torus's own.

* `Extraction.agreeOnFlat_add`: agreement on flat polymers is preserved by sums.
* `chamberRealActivitySpace.agreeOnFlat_castSide`: it is preserved by `castSide` (the identity
  along equal torus data); `chamberRealActivitySpace.agreeOnFlat_castSide_of_add`: the two together,
  for members whose families are restricted sums.
* `chamberFlowPairProduced_snd_one`, `chamberFlowPairProducedOf_snd_one` (the first produced
  activity is the level-zero step, `rfl`), `chamberFlowPairAgree_one_iff` (the relation at level
  one is `AgreeOnFlat`, `Iff.rfl`).
* `exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat`: the agreement at
  level one from (i) and (ii), in the existential frame of the two memberships.

Nothing here is a step of the print's proof until (i) and (ii) are theorems. Nothing here is a
claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

namespace Extraction

/-- **Agreement on flat polymers is preserved by sums** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13309–13312: each of the three terms agrees before scaling, and
"their outgoing sums agree"): if `E₁, E₂` and `E₁', E₂'` agree on flat polymers, so do
`E₁ + E₁'` and `E₂ + E₂'`; the common covering element is the sum of the two. -/
theorem agreeOnFlat_add {sc r N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {E₁ E₁' : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)}
    {E₂ E₂' : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat sc r E₁ E₂) (h' : AgreeOnFlat sc r E₁' E₂') :
    AgreeOnFlat sc r (fun X ζ ↦ E₁ X ζ + E₁' X ζ) (fun X ζ ↦ E₂ X ζ + E₂' X ζ) := by
  intro X hX hfl B hB₁ hB₂ hBX ζ₁ ζ₂ hζ
  obtain ⟨x, hx₁, hx₂⟩ := h X hX hfl B hB₁ hB₂ hBX ζ₁ ζ₂ hζ
  obtain ⟨x', hx₁', hx₂'⟩ := h' X hX hfl B hB₁ hB₂ hBX ζ₁ ζ₂ hζ
  exact ⟨x + x', (congrArg₂ (· + ·) hx₁ hx₁').trans (map_add _ x x').symm,
    (congrArg₂ (· + ·) hx₂ hx₂').trans (map_add _ x x').symm⟩

end Extraction

/-- **Agreement on flat polymers is preserved by `castSide`** (the identity of `K_k^x` along equal
torus data, `chamberRealActivitySpace.castSide`; no printed line, the print identifies the output
torus of a step with the torus of the next level, l.13420–13421): two members of real pair
activity spaces with one scale `n` whose families agree on flat polymers keep agreeing after both
are moved along equalities of their data. -/
theorem chamberRealActivitySpace.agreeOnFlat_castSide {M : ℕ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] {ε α κ R₀ : ℝ}
    {n n' N₁ N₁' K₁ K₁' N₂ N₂' K₂ K₂' : ℕ} [NeZero n] [NeZero n'] [NeZero N₁] [NeZero N₁']
    [NeZero K₁] [NeZero K₁'] [NeZero N₂] [NeZero N₂'] [NeZero K₂] [NeZero K₂']
    {e₁ e₁' e₂ e₂' : ℝ}
    {_ : Fact (∀ g : ActivityLeg (n * N₁) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₁ ^ (-1 / 4 : ℝ)) (e₁ ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n' * N₁') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₁' ^ (-1 / 4 : ℝ)) (e₁' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n * N₂) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₂ ^ (-1 / 4 : ℝ)) (e₂ ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n' * N₂') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₂' ^ (-1 / 4 : ℝ)) (e₂' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    (hn : n = n') (hN₁ : N₁ = N₁') (hK₁ : K₁ = K₁') (he₁ : e₁ = e₁') (hN₂ : N₂ = N₂')
    (hK₂ : K₂ = K₂') (he₂ : e₂ = e₂') {r : ℕ}
    (E₁ : chamberRealActivitySpace n N₁ M K₁ e₁ ε α κ R₀)
    (E₂ : chamberRealActivitySpace n N₂ M K₂ e₂ ε α κ R₀)
    (h : AgreeOnFlat (n * M) r E₁.1.1 E₂.1.1) :
    AgreeOnFlat (n' * M) r
      (chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN₁ hK₁ he₁ E₁).1.1
      (chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN₂ hK₂ he₂ E₂).1.1 := by
  subst hn hN₁ hK₁ he₁ hN₂ hK₂ he₂
  exact h

/-- **A sum of two agreeing families, moved by `castSide`, agrees** (`agreeOnFlat_castSide` and
`Extraction.agreeOnFlat_add`): if the families of two members `E_i` of real pair activity spaces
with one scale `n` are the restrictions to their connection domains of sums `f_i + g_i`, and the
restrictions of `f₁, f₂` and of `g₁, g₂` agree on flat polymers, then any `A_i` equal to `E_i`
moved along equalities of their data (`castSide`) agree on flat polymers. -/
theorem chamberRealActivitySpace.agreeOnFlat_castSide_of_add {M : ℕ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] {ε α κ R₀ : ℝ}
    {n n' N₁ N₁' K₁ K₁' N₂ N₂' K₂ K₂' : ℕ} [NeZero n] [NeZero n'] [NeZero N₁] [NeZero N₁']
    [NeZero K₁] [NeZero K₁'] [NeZero N₂] [NeZero N₂'] [NeZero K₂] [NeZero K₂']
    {e₁ e₁' e₂ e₂' : ℝ}
    {_ : Fact (∀ g : ActivityLeg (n * N₁) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₁ ^ (-1 / 4 : ℝ)) (e₁ ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n' * N₁') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₁' ^ (-1 / 4 : ℝ)) (e₁' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n * N₂) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₂ ^ (-1 / 4 : ℝ)) (e₂ ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n' * N₂') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₂' ^ (-1 / 4 : ℝ)) (e₂' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    (hn : n = n') (hN₁ : N₁ = N₁') (hK₁ : K₁ = K₁') (he₁ : e₁ = e₁') (hN₂ : N₂ = N₂')
    (hK₂ : K₂ = K₂') (he₂ : e₂ = e₂') {r : ℕ}
    (E₁ : chamberRealActivitySpace n N₁ M K₁ e₁ ε α κ R₀)
    (E₂ : chamberRealActivitySpace n N₂ M K₂ e₂ ε α κ R₀)
    {A₁ : chamberRealActivitySpace n' N₁' M K₁' e₁' ε α κ R₀}
    {A₂ : chamberRealActivitySpace n' N₂' M K₂' e₂' ε α κ R₀}
    (hA₁ : A₁ = chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN₁ hK₁ he₁ E₁)
    (hA₂ : A₂ = chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN₂ hK₂ he₂ E₂)
    {f₁ g₁ : Finset (Fin 3 → ZMod K₁) → (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N₁) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {f₂ g₂ : Finset (Fin 3 → ZMod K₂) → (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N₂) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE₁ : E₁.1.1 = restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α
      (connectionThreshold e₁ ε 1) (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3)
      (e₁ ^ (-1 + 2 * ε)) (e₁ ^ (-1 + 3 * ε))) (fun Y ζ ↦ f₁ Y ζ + g₁ Y ζ))
    (hE₂ : E₂.1.1 = restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α
      (connectionThreshold e₂ ε 1) (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3)
      (e₂ ^ (-1 + 2 * ε)) (e₂ ^ (-1 + 3 * ε))) (fun Y ζ ↦ f₂ Y ζ + g₂ Y ζ))
    (hf : AgreeOnFlat (n * M) r
      (restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α (connectionThreshold e₁ ε 1)
        (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε))
        (e₁ ^ (-1 + 3 * ε))) f₁)
      (restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α (connectionThreshold e₂ ε 1)
        (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε))
        (e₂ ^ (-1 + 3 * ε))) f₂))
    (hg : AgreeOnFlat (n * M) r
      (restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α (connectionThreshold e₁ ε 1)
        (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε))
        (e₁ ^ (-1 + 3 * ε))) g₁)
      (restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α (connectionThreshold e₂ ε 1)
        (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε))
        (e₂ ^ (-1 + 3 * ε))) g₂)) :
    AgreeOnFlat (n' * M) r A₁.1.1 A₂.1.1 := by
  subst hA₁ hA₂
  refine agreeOnFlat_castSide hn hN₁ hK₁ he₁ hN₂ hK₂ he₂ E₁ E₂ ?_
  rw [hE₁, hE₂]
  exact Extraction.agreeOnFlat_add hf hg

/-- **The second coordinate of the first produced pair is the level-zero step** (QED3.tex 31a47c5
l.13524, l.13536–13540 at `j = 0`: `𝓔_1 = Φ_0^x(m_in, 0)`). -/
theorem chamberFlowPairProduced_snd_one (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (mbar p0 : ℝ) [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (μ : ℝ) :
    (chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 μ 1).2 =
      chamberFlowPairStepZero ρ L m T K vK ε α κ bE mbar p0 μ :=
  rfl

/-- **The same at a sequence of photon fluctuation families**: the second coordinate of the first
produced pair of `chamberFlowPairProducedOf` at `Z` is the level-zero step at `Z 0`. -/
theorem chamberFlowPairProducedOf_snd_one (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ)
    (vK ε α κ : ℝ) {κb : Type*} [Fintype κb] (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (μ : ℝ) :
    (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z μ 1).2 =
      chamberFlowPairStepZeroOf ρ L m T K vK ε α κ mbar p0 (Z 0) μ :=
  rfl

/-- **The relation at level one is agreement on flat polymers** at the cubes of side `L L^m` and
the margin `14 (2L + 1)` (`chamberFlowPairAgree` at `0 + 1`). -/
theorem chamberFlowPairAgree_one_iff (L : ℕ) [NeZero L] (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ 1)
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ 1) :
    chamberFlowPairAgree L m T₁ T₂ K vK ε α κ 1 E₁ E₂ ↔
      AgreeOnFlat (L ^ (0 + 1) * L ^ m) (14 * (2 * L + 1)) E₁.1.1 E₂.1.1 :=
  Iff.rfl

open Classical in
/-- **The agreement at level one at the projected family, REDUCED to its two entries** (QED3.tex
31a47c5, proof of thm:rgfl-common-pair l.13779–13789 at its first step, with
thm:rgcov-step-comparison l.13179–13193 and its proof l.13194–13319 at `k = 0`; the trajectory
on the reference torus run with the projection of the top system, l.13494–13500): for every rate
`κ_d` of the window, every `0 < ε ≤ 1/200`, every large `m` and every `p₀` there is a charge
ceiling `ē > 0` such that for all `T, K, v_K, m̄ > 0` with `e_0 = exp(-v̂_K) ≤ ē`, the volume
condition at level zero on the side `T`, every real `|μ| ≤ e_0^{3/4-8ε}` and non-degenerate level
data on the side `T`: IF (i) the level-zero determinant shifts on the sides `T + 1` and `T`
agree on flat polymers at the scaled connections of the outgoing domains (margin `14 (2L + 1)`)
and (ii) the top torus's own level-zero scaled correction on the side `T + 1` and the level-zero
scaled correction at the projected family `Z_0 = chamberFlowProjectedFamily L hL m T K bE 0` on
the side `T` agree on flat polymers on the outgoing domains, THEN the level-one produced
activities, `chamberFlowPairProduced` on the side `T + 1` and `chamberFlowPairProducedOf` at the
projected sequence on the side `T`, both from the mass `μ`, agree on flat polymers
(`chamberFlowPairAgree` at level `1`). Proof: both steps are the members moved to level one (the
two level-zero frames), `castSide` and sums keep agreement, and the reblocked determinant shifts
agree by `agreeOnFlat_reblockFamily_determinantShift`. PREMISES (i), (ii), said first: the
determinant entry and the logarithm entry of the step comparison at zero; neither is proved
here. The hypothesis `4^8 ≤ L` and the existential frame are those of the two frames. NARROWER
THAN THE PRINT: the photon family only. -/
theorem exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ μ : ℝ, |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hlt : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hlt' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩;
      AgreeOnFlat (L ^ 0 * L ^ m) (14 * (2 * L + 1))
        (fun X (ζ : connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m (T + 1) K 0) ''
            (connectionDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m (T + 1) K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
                ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
                ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
                ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))) ↦
          algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
            chamberFlowSide L m (T + 1) K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
              (chamberFlowSide L m (T + 1) K 0) 0 (depthMass L mbar K)
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ.1))
        (fun X (ζ : connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) ''
            (connectionDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
                ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
                ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
                ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))) ↦
          algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
            chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
              (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ.1)) →
      AgreeOnFlat (L * L ^ 0 * L ^ m) (14 * (2 * L + 1))
        (restrictFamily
          (connectionDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m (T + 1) K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))
          (fun Y ζ ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))))
            (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m (T + 1) K 0)
              (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)) x)) L
            (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
              chamberFlowSide L m (T + 1) K 0)))) L 1 ZMod.torusLift)
            (Real.exp (-depthLogCharge L vK K)) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
            bE
            (depthLogCharge L vK K ^ p0)
            (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
                (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
              activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0)) Y ζ))
        (restrictFamily
          (connectionDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))
          (fun Y ζ ↦ levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
            (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
              (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
            (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
              chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
            (Real.exp (-depthLogCharge L vK K)) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K 0))
            (chamberFlowProjectedFamily L hL m T K bE 0)
            (depthLogCharge L vK K ^ p0)
            (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
              activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
            (connectedPolymers (L * chamberFlowSide L m T K 0))
            (connectedPolymers (L * chamberFlowSide L m T K 0))
            (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)) →
      chamberFlowPairAgree L m (T + 1) T K vK ε α κd 1
        (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ 1).2
        (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
          (chamberFlowProjectedFamily L hL m T K bE) μ 1).2 := by
  intro κd hκd1 hκd2 ε hε hεbar
  have Htop := exists_chargeCeiling_chamberFlowPairStepZero_eq_castSide_of_rate hρ hρ1 L hL hL8
    hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hεbar
  have Href := exists_chargeCeiling_chamberFlowPairStepZeroOf_projected_eq_castSide_of_rate hρ hρ1
    L hL hL8 hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hεbar
  refine (Htop.and Href).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := hm.1 p0
  obtain ⟨ē₂, hē₂, H₂⟩ := hm.2 p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun T K vK mbar hmbar hq hvol μ hμ h hdet hstar ↦ ?_⟩
  have hside : chamberFlowSide L m T K 0 ≤ chamberFlowSide L m (T + 1) K 0 :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
      (chamberFlowSide_dvd_chamberFlowSide L m K 0 (Nat.le_succ T))
  have hvol' : ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m (T + 1) K 0) : ℕ) : ℝ) :=
    hvol.trans (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hside)))
  have h' : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + 1 + (K - (0 + 1)) :=
    ⟨h.1, h.2.1, h.2.2.1, by omega⟩
  obtain ⟨F₁, hF₁, hstep₁⟩ :=
    H₁ (T + 1) K vK mbar hmbar (hq.trans (min_le_left _ _)) hvol' μ hμ h'
  obtain ⟨F₂, hF₂, hstep₂⟩ := H₂ T K vK mbar hmbar (hq.trans (min_le_right _ _)) hvol μ hμ h
  have hd := agreeOnFlat_reblockFamily_determinantShift (by omega) α _ _ hdet
  exact (chamberFlowPairAgree_one_iff L m (T + 1) T K vK ε α κd
    (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ 1).2
    (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
      (chamberFlowProjectedFamily L hL m T K bE) μ 1).2).2
    (chamberRealActivitySpace.agreeOnFlat_castSide_of_add _ _ _ _ _ _ _ F₁ F₂ hstep₁ hstep₂ hF₁
      hF₂ hd hstar)

end AbelianGauge
