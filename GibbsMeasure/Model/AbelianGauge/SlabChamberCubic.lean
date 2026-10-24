/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberThickFold
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination

/-!
# The fold inequality on a rectangular torus in every coordinate direction

On the rectangular torus `∏ᵢ ℤ/mᵢ` with the antiperiodic background (`cubicBackground m 1`),
each coordinate direction `μ` is a time direction: the lattice isometry
`sliceIsometry m μ : ℤ/m_μ × ∏ⱼ ℤ/m_{μ.succAbove j} ≅ ∏ᵢ ℤ/mᵢ` pulls the background back to the
slab background with the seam at the time `-1`
(`pullbackLinkField_sliceIsometry_cubicBackground`), and the chamber functional is covariant
under it with a spin intertwiner of its linear part (`chamberFunctional_pullbackConfig`). With the
seam at the last slab (`exists_slabTimes_seam`) the fold inequality for insertions in thick slabs
of the time-slice torus (`norm_chamberFunctional_thick_pow_le_prod_fold`) is the fold inequality
on `∏ᵢ ℤ/mᵢ` in the direction `μ` (`norm_chamberFunctional_cubic_thick_pow_le_prod_fold`, [LP]
`eq:slab-fold-holder`): the one-direction comparison of the chessboard estimate
[LP] `thm:slab-chessboard` in every coordinate direction, for insertions given in the thick slab
generators of that direction.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 Proposition `prop:slab-fold-holder`, Proposition `thm:slab-chessboard`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **The decreasing times with the seam at the last slab**: for `q = k + 2` there is an
enumeration `e` of `ℤ/q` decreasing by one along the cycle of slabs, with the antiperiodic seam
`-1` at the last slab. -/
theorem exists_slabTimes_seam {q k : ℕ} (hq : q = k + 2) :
    ∃ e : Fin (k + 2) ≃ ZMod q, (∀ i, e (finRotate (k + 2) i) + 1 = e i) ∧
      e (Fin.last (k + 1)) = -1 := by
  subst hq
  refine ⟨(decreasingEquiv (k + 2)).trans (Equiv.addRight (k : ZMod (k + 2))), fun i ↦ ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.coe_addRight, add_right_comm _ (k : ZMod (k + 2)),
      decreasingEquiv_finRotate]
  · simp only [Equiv.trans_apply, Equiv.coe_addRight, decreasingEquiv,
      RingEquiv.toEquiv_eq_coe, Equiv.neg_apply, RingEquiv.coe_toEquiv]
    have hl : (ZMod.finEquiv (k + 2) (Fin.last (k + 1)) : ZMod (k + 2)) = ((k + 1 : ℕ) :
        ZMod (k + 2)) := by
      change ((Fin.last (k + 1) : Fin (k + 2)) : ZMod (k + 2)) = _
      rw [← Fin.natCast_eq_last]
      rfl
    rw [hl]
    push_cast
    ring

/-- **The fold inequality of the chamber functional on a rectangular torus in the coordinate
direction `μ`** ([LP] `eq:slab-fold-holder` in every coordinate direction; the one-direction
comparison of the proof of Proposition `thm:slab-chessboard`): on `∏ᵢ ℤ/mᵢ` with the antiperiodic
background, for even insertions `X J` of `2N + 2` thick slabs of `L + 1` steps of the direction
`μ` (thick slab generators of the time-slice torus `sliceIsometry m μ`, carried to the chamber
generators of `∏ᵢ ℤ/mᵢ` by the substitution of the lattice isometry with a spin intertwiner
`S, S'` of its linear part), not involving their lowest half-slabs,

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`. -/
theorem norm_chamberFunctional_cubic_thick_pow_le_prod_fold (μ : Fin (n + 1))
    [LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (hr : 0 < r)
    {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (he' : e (Fin.last (k + 1)) = -1)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (X : Fin (2 * N + 2) → ExteriorAlgebra ℂ
      ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J, X J ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L))
      (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L))) (X J) = X J)
    {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    [MeasurableSpace (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2))] :
    ‖chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun _ ↦
      ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) S S')
        (List.ofFn fun J ↦ ExteriorAlgebra.map
          (thickSlabEmb (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) J) (X J)).prod)‖ ^
        (2 * (N + 1)) ≤
      ∏ i, ‖chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun _ ↦
        ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) S S')
          (List.ofFn fun J ↦ ExteriorAlgebra.map
            (thickSlabEmb (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) J)
            (if (J : ℕ) % 2 = 0 then thickReflect (X i) else X i)).prod)‖ := by
  have hZ (G : ExteriorAlgebra ℂ ((((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) ×
      s) ×ₗ Fin 2 → ℂ)) :
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun _ ↦
        ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) S S') G) =
      chamberFunctional (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) γ w ρ M
        (slabBackground (sliceBackground m μ) (e (Fin.last (k + 1)))) r (fun _ ↦ G) := by
    rw [he', ← pullbackLinkField_sliceIsometry_cubicBackground]
    exact (chamberFunctional_pullbackConfig (sliceIsometry m μ) w ρ M (cubicBackground m 1) hr
      hSS' hS (fun _ ↦ G)).symm
  simp only [hZ]
  exact norm_chamberFunctional_thick_pow_le_prod_fold (1 : ZMod (m μ)) (sliceSteps m μ) hr hk e
    he hγ hγγ hγ0 hev hw0 hρ M (sliceBackground m μ) X hX hXs

end AbelianGauge
