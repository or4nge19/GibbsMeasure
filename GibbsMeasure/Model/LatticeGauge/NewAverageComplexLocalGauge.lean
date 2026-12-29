/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexGauge

/-!
# The continued source chart through a local gauge

T. Bałaban, CMP 98 (1985), 17, proof of Proposition 1; CMP 99 (1985) 75 (CMP 99a), (1.17)–(1.18),
(1.23), the remark after (1.26): the continued source chart `towerNewCoordC` on a link `c` of level
`i` at a background `U` and a relative field `Z` is computed by any pair `(Û, Ŷ)` that agrees with
the gauge transform `(U^g, Ad(g) Z)` on the links of the two end blocks of `c`
(`towerBlockPairLinks`), up to the conjugation `Ad(g_i(c₋))⁻¹`, provided the logarithms read by the
chart at `(Û, Ŷ)` lie in a ball of conjugation covariance of `log`:

  `towerNewCoordC F U i Z c = Ad(g_i(c₋)⁻¹) (towerNewCoordC F Û i Ŷ c)`.

This is the reduction of a background with small plaquettes to a background of the curl-aware
ball (`axialCutoffLog`): a gauge is needed only on the read region of `c`
(`towerNewCoordC_apply_congr_of_towerIndex`), and the chart is covariant
(`towerNewCoordC_gaugeTransform_apply`).

* `levelGaugeN_inv`, `frameConjC_inv_frameConjC`: inverses.
* `towerNewCoordC_eq_unitaryConj_of_eqOn` (**the reduction**).
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- The frame conjugation by `u⁻¹` undoes the frame conjugation by `u`. -/
theorem frameConjC_inv_frameConjC {X : Type*} (u : X → unitary A) (h : LatticeLink X ι → A) :
    frameConjC u⁻¹ (frameConjC u h) = h := by
  funext l
  rw [frameConjC_apply, frameConjC_apply, Pi.inv_apply, unitaryConj_inv_unitaryConj]

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- The restricted gauge of the inverse is the inverse of the restricted gauge. -/
theorem levelGaugeN_inv (g : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ} (hi : i ≤ K) :
    levelGaugeN A L N K g⁻¹ i = (levelGaugeN A L N K g i)⁻¹ := by
  induction hi using Nat.decreasingInduction with
  | self => rw [levelGaugeN_self, levelGaugeN_self]
  | of_succ i hiK ih =>
    funext z
    rw [levelGaugeN_succ g⁻¹ hiK, Pi.inv_apply, levelGaugeN_succ g hiK, ih]
    rfl

variable [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The continued source chart through a local gauge**: if `(Û, Ŷ)` agrees with the gauge
transform `(U^g, Ad(g) Z)` on the links of the two end blocks of a link `c` of level `i`
(`towerBlockPairLinks`), and the loops of the block averages, the relative contour variables and
the quotient `Ū^{K-i}_{new}(e^{iŶ}Û)_c Ū^{K-i}(Û)_c⁻¹` read by the chart at `(Û, Ŷ)` on those
links lie in a ball of conjugation covariance of `log`, then
`towerNewCoordC F U i Z c = Ad(g_i(c₋)⁻¹) (towerNewCoordC F Û i Ŷ c)`. -/
theorem towerNewCoordC_eq_unitaryConj_of_eqOn {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hF : IsContourChoice F) (U Û : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Z Ŷ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (g : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hU : ∀ l ∈ towerBlockPairLinks L N c K,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l = Û l)
    (hZ : ∀ l ∈ towerBlockPairLinks L N c K, frameConjC g Z l = Ŷ l)
    (hsmall : ∀ j < K, ∀ c' ∈ towerBlockPairLinks L N c j,
      (∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverageUnits F Û (expField Ŷ * (Unitary.toUnits ∘ Û)) (j + 1))
          (torusBlockCenter L (towerSize L N j) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ) ∧
      ∀ z, (z = c'.site ∨ z = c'.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F Û (expField Ŷ * (Unitary.toUnits ∘ Û)) (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K Û (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ)
    (hq : ‖(towerNewAverageUnits F Û (expField Ŷ * (Unitary.toUnits ∘ Û)) i c : A) *
      (((levelFieldN A L N K Û i c)⁻¹ : unitary A) : A) - 1‖ < ρ) :
    towerNewCoordC F U i Z c =
      unitaryConj (levelGaugeN A L N K g i c.site)⁻¹ (towerNewCoordC F Û i Ŷ c) := by
  set T := towerBlockPairLinks L N c with hT
  have hTc := fun j (_ : j < K) ↦ towerBlockPairLinks_closed F hF c j
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U with hU'
  set Z' := frameConjC g Z with hZ'
  have hW : ∀ l ∈ T K, (expField Z' * (Unitary.toUnits ∘ U')) l =
      (expField Ŷ * (Unitary.toUnits ∘ Û)) l := fun l hl ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, expField, hZ l hl, hU l hl]
  -- the averages of `(U', Z')` and of `(Û, Ŷ)` agree on the links of the two end blocks
  have hav : ∀ j ≤ K, ∀ l ∈ T j,
      towerNewAverageUnits F U' (expField Z' * (Unitary.toUnits ∘ U')) j l =
        towerNewAverageUnits F Û (expField Ŷ * (Unitary.toUnits ∘ Û)) j l :=
    fun j hj ↦ towerNewAverageUnits_apply_congr F hTc hU hW hj
  have hbg : ∀ j ≤ K, ∀ l ∈ T j, levelFieldN A L N K U' j l = levelFieldN A L N K Û j l :=
    fun j hj ↦ levelFieldN_apply_congr (fun j hj c' hc' ↦ (hTc j hj c' hc').1) hU hj
  have hsmall' : ∀ j < K, ∀ c' ∈ T j,
      (∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverageUnits F U' (expField Z' * (Unitary.toUnits ∘ U')) (j + 1))
          (torusBlockCenter L (towerSize L N j) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ) ∧
      ∀ z, (z = c'.site ∨ z = c'.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F U' (expField Z' * (Unitary.toUnits ∘ U')) (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U' (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ := by
    intro j hj c' hc'
    refine ⟨fun t ht ↦ ?_, fun z hz n hn Γ hΓ ↦ ?_⟩
    · refine (congrArg (fun V : Aˣ ↦ ‖(V : A) - 1‖) (pathHolonomy_congr ?_)).trans_lt
        ((hsmall j hj c' hc').1 t ht)
      intro l hl
      exact hav (j + 1) hj l ((hTc j hj c' hc').1 l (Or.inr ⟨t, ht, hl⟩))
    · refine (congrArg (fun V : Aˣ ↦ ‖(V : A) - 1‖) (congrArg₂ (fun a b : Aˣ ↦ a * b⁻¹)
        (pathHolonomy_congr ?_) (pathHolonomy_congr ?_))).trans_lt
        ((hsmall j hj c' hc').2 z hz n hn Γ hΓ)
      · intro l hl
        exact hav (j + 1) hj l ((hTc j hj c' hc').2 z hz n hn Γ hΓ l hl)
      · intro l hl
        exact congrArg Unitary.toUnits
          (hbg (j + 1) hj l ((hTc j hj c' hc').2 z hz n hn Γ hΓ l hl))
  have hq' : ‖(towerNewAverageUnits F U' (expField Z' * (Unitary.toUnits ∘ U')) i c : A) *
      (((levelFieldN A L N K U' i c)⁻¹ : unitary A) : A) - 1‖ < ρ := by
    rw [hav i hi c (mem_towerBlockPairLinks_self c), hbg i hi c (mem_towerBlockPairLinks_self c)]
    exact hq
  have key := towerNewCoordC_gaugeTransform_apply F hρ hTc U' Z' g⁻¹ hsmall' hi
    (mem_towerBlockPairLinks_self c) hq'
  rw [hU', hZ', gaugeTransform_inv_gaugeTransform, frameConjC_inv_frameConjC] at key
  rw [key, levelGaugeN_inv g hi, Pi.inv_apply]
  congr 1
  exact towerNewCoordC_apply_congr F hTc hU hZ hi (mem_towerBlockPairLinks_self c)

end LatticeGauge
