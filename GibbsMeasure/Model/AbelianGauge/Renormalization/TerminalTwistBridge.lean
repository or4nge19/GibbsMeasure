/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepChangeOfVariables
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwistStep
public import GibbsMeasure.Model.AbelianGauge.QuasiPeriodic

/-!
# The twist ratio of the step data against the printed `R^tw_θ`

QED3.tex 31a47c5 prop:term-block-twist (l.14732–14734): "At either of these stops put
`c_{θ,ν} = θ_ν/(e_* ℓ_*)` and `R_θ^tw = det D_k(c_θ)/det D_k(0)`", with the antiperiodic coarse
operator `D_k` (the plane waves of l.14568–14570), used in prop:term-remainder (l.14966–14968,
eq:term-terminal-Gaussian l.14988–14990). The carrier's coarse operator is periodic, with the
character carried by the seam connection `A_χ` (l.6428–6431). This file shows that at the
antiperiodic character `α_χ = π/q` in every direction the carrier's ratio
`det D_k(η c_θ + A_χ) / det D_k(A_χ)` IS the antiperiodic coarse ratio
`det twistCoarseOperatorC(θ + π𝟙) / det twistCoarseOperatorC(π𝟙)` of
`twistCoarseRatio_antiperiodic_pos` (the twist `θ` on the coarse torus of side `N`, `T = L^k N`).

It is a FORM of the printed ratio, said first: the print's antiperiodic `D_k(c_θ)` is the carrier's
periodic operator at the seam connection `A_χ` (`α_χ = π/q`) plus the constant connection
`θ/(qT)` per link (lattice units), and at the twisted operator `twistCoarseOperatorC(θ + π𝟙)`.
Route: the potential `ω(x) = (π/q) ∑_μ x_μ / T` (cumulative from the cut `x = 0`) moves the seam
to the constant `π/(qT)` (`gradient_seamPotential`), and the coarse determinant is invariant under a
real gauge (`coarseOperatorC_gauge`).

* `AbelianGauge.chamberSitePhase_sub_gradient_eq`: the level-`k` block phases of a gauged
  connection, at every coarse side.
* `AbelianGauge.det_coarseOperatorC_sub_gradient`: the coarse determinant of a gauged connection.
* `AbelianGauge.gradient_seamPotential`,
  `AbelianGauge.linkField_twist_add_seam_eq_sub_gradient`: the seam plus a constant is a constant
  minus a gradient.
* `AbelianGauge.chamberSitePhase_const_eq_twistBlockPhase`,
  `AbelianGauge.coarseOperatorC_const_eq_twistCoarseOperatorC`: at a constant connection the
  carrier's coarse operator is `twistCoarseOperatorC`.
* `AbelianGauge.det_coarseOperatorC_twist_add_seam`: `det D_k(θ/(qT) + A_χ) = det D_k^tw(θ + π𝟙)`.
* `AbelianGauge.det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC`: the twist ratio of the step
  data is the antiperiodic coarse ratio.

## References

* QED3.tex 31a47c5: l.6428–6431, l.14568–14570, l.14731–14742, l.14961–14990.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction

namespace AbelianGauge

/-- **The level-`k` block phases of a gauged connection, at every coarse side** (QED3.tex 31a47c5
l.7640–7643 with the transport identity along the nested contours, l.10783–10787): on
`(ℤ/L^k N)³`, for a real gauge `ω` of the sites,
`ψ_{B - ∇ω}(x) = ψ_B(x) e^{-iqω(x)} e^{iqω(c(x))}`, `c(x)` the centre of the block of side `L^k`
of `x` (`expPhaseC_nestedPhaseMap_sub_gradient`). -/
theorem chamberSitePhase_sub_gradient_eq (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod (L ^ k * N)) → ℝ) :
    chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) = fun x ↦
      chamberSitePhase L k q B x * Circle.toUnits (Circle.exp (-(q * ω x))) *
        (Circle.toUnits (Circle.exp (-(q * ω (ZMod.torusCast (L ^ k * N)
          (blockCenter (L ^ k) (ZMod.torusLift (torusBlockIndex (L ^ k) N x))))))))⁻¹ := by
  have h := expPhaseC_nestedPhaseMap_sub_gradient (ZMod.torusCast (L ^ k * N)) L k
    (ZMod.torusCast_torusLift _) q B ω
  simp only [ZMod.torusCast_single] at h
  funext x
  have hx := congrFun h (x, 1)
  rw [blockIndex_torusLift_eq_torusLift_torusCoarse] at hx
  exact hx

/-- **The coarse determinant of a gauged connection** (QED3.tex 31a47c5 l.10788–10792, the
transport identity intertwines the Dirac operator and every average): on `(ℤ/L^k N)³` with the
blocks of side `L^k`, at the chamber data and every `ρ`, mesh `η ≠ 0`, penalty `b` and mass `μ`,
`det D_k(B - ∇ω) = det D_k(B)` for every real gauge `ω` (`coarseOperatorC_gauge`). -/
theorem det_coarseOperatorC_sub_gradient (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (ρ η b μ q : ℝ) (hη : η ≠ 0) (B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod (L ^ k * N)) → ℝ) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))).det =
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ (linkPhaseC q B)
        (chamberSitePhase L k q B)).det := by
  have h := coarseOperatorC_gauge (ZMod.torusCast (L ^ k * N)) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ sum_smul_bondDirection_standard
    (linkPhaseC q B) (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
    (chamberSitePhase L k q B) (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x))))
    (fun z ↦ Circle.toUnits (Circle.exp (-(q * ω (ZMod.torusCast (L ^ k * N)
      (blockCenter (L ^ k) (ZMod.torusLift z))))))) hη
    (bondPhaseC_linkPhaseC_sub_gradient q B ω)
  rw [chamberSitePhase_sub_gradient_eq L k N q B ω, h, det_mul, det_mul, det_diagonal,
    det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib]
  simp

/-- **The seam potential** (the gauge that moves the seam, QED3.tex 31a47c5 l.6428–6431): on
`(ℤ/T)³` the potential `ω(x) = (π/q) ∑_μ x_μ.val / T` has the gradient `π/(qT)` on every link
except the links `-1 → 0`, where it is `π/(qT) - π/q`. -/
theorem gradient_seamPotential {T : ℕ} [NeZero T] {q : ℝ} (hq : q ≠ 0) (x : Fin 3 → ZMod T)
    (ν : Fin 3) :
    gradient (Pi.single · 1) (fun y : Fin 3 → ZMod T ↦ Real.pi / q * ∑ μ, ((y μ).val : ℝ) / T)
        ⟨x, ν⟩ = Real.pi / (q * T) - if x ν = -1 then Real.pi / q else 0 := by
  rw [gradient_apply, LatticeLink.target]
  dsimp only
  have hs : ∑ μ, (((x + Pi.single ν 1 : Fin 3 → ZMod T) μ).val : ℝ) / T -
      ∑ μ, ((x μ).val : ℝ) / T =
      (((x ν + 1).val : ℝ) - (x ν).val) / T := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · simp [sub_div]
    · intro μ _ hμ
      simp [hμ]
    · simp
  rw [← mul_sub, hs]
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have hv := ZMod.val_add_one_add_ite (x ν)
  by_cases h : x ν = -1
  · rw [ite_eq_left h] at hv
    rw [ite_eq_left h]
    have hv' : ((x ν + 1).val : ℝ) - (x ν).val = 1 - T := by
      have : ((x ν + 1).val : ℝ) + T = (x ν).val + 1 := by exact_mod_cast hv
      linarith
    rw [hv']
    field_simp
  · rw [ite_eq_right h] at hv
    rw [ite_eq_right h]
    have hv' : ((x ν + 1).val : ℝ) - (x ν).val = 1 := by
      have : ((x ν + 1).val : ℝ) + 0 = (x ν).val + 1 := by exact_mod_cast hv
      linarith
    rw [hv', sub_zero, mul_one_div, div_div]

/-- **The seam plus a constant is a constant minus a gradient** (QED3.tex 31a47c5 l.6428–6431,
l.14732–14734): on `(ℤ/T)³`, at the antiperiodic character `α_χ = π/q` in every direction,
`θ/(qT) + A_χ = (θ + π)/(qT) - ∇ω` with the seam potential `ω` of `gradient_seamPotential`. -/
theorem linkField_twist_add_seam_eq_sub_gradient {T : ℕ} [NeZero T] {q : ℝ} (hq : q ≠ 0)
    (θ : Fin 3 → ℝ) :
    (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l.dir / (q * T) +
        CubicalCochain.seam (n := fun _ ↦ T) (fun _ ↦ Real.pi / q)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) =
      (fun l ↦ (((θ l.dir + Real.pi) / (q * T) : ℝ) : ℂ)) - fun l ↦
        (gradient (Pi.single · 1)
          (fun y : Fin 3 → ZMod T ↦ Real.pi / q * ∑ μ, ((y μ).val : ℝ) / T) l : ℂ) := by
  funext l
  obtain ⟨x, ν⟩ := l
  simp only [Pi.sub_apply]
  rw [gradient_seamPotential hq x ν, seam_equivCubicalCell_mk, ← Complex.ofReal_sub]
  congr 1
  split_ifs <;> ring

/-- **The block phases at a constant connection are the twisted block phases** (QED3.tex 31a47c5
l.14732–14734, `D_k(c_θ)`): on `(ℤ/L^k N)³`, for `q ≠ 0`, the level-`k` block phases of the
constant connection `θ/(q L^k N)` are `twistBlockPhase L k N θ`
(`nestedPhaseMap_ofReal`, `nestedContourSumₗ_const`). -/
theorem chamberSitePhase_const_eq_twistBlockPhase (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    {q : ℝ} (hq : q ≠ 0) (θ : Fin 3 → ℝ) :
    chamberSitePhase L k q (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) =
      twistBlockPhase L k N (fun ν ↦ (θ ν : ℂ)) := by
  funext x
  refine Units.ext ?_
  have hA := nestedPhaseMap_ofReal (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
    (fun b ↦ θ (LatticeLink.equivCubicalCell.symm b).dir / (q * ((L ^ k * N : ℕ) : ℝ))) (x, 1)
  have hl : ∀ (y : Fin 3 → ZMod (L ^ k * N)) (ν : Fin 3),
      (LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν))).dir = ν := fun y ν ↦ by
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  simp only [hl] at hA
  rw [nestedContourSumₗ_const _ L k _ (fun ν ↦ θ ν / (q * ((L ^ k * N : ℕ) : ℝ)))] at hA
  change Complex.exp (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k
    ZMod.torusLift (fun b ↦ ((θ (LatticeLink.equivCubicalCell.symm b).dir /
      (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) (x, 1)) = _
  rw [hA]
  simp only [twistBlockPhase, Units.val_mk0]
  congr 1
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hb : ∀ ν, blockOffset (L ^ k) (ZMod.torusLift (x, 1).1) ν =
      blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν := fun ν ↦ rfl
  simp only [hb]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  field_simp

/-- **At a constant connection the coarse operator is the twisted coarse operator** (QED3.tex
31a47c5 l.14732–14734, the operator `D_k(c_θ)` of `R^tw_θ`): on `(ℤ/L^k N)³` with the blocks of
side `L^k`, for `q ≠ 0` and the constant connection `θ/(q L^k N)`, the carrier's coarse operator
at its link field and its block phases is `twistCoarseOperatorC θ`, for every `ρ`, `η`, `b`,
`μ`. -/
theorem coarseOperatorC_const_eq_twistCoarseOperatorC (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (ρ η b μ : ℝ) {q : ℝ} (hq : q ≠ 0) (θ : Fin 3 → ℝ) :
    coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (torusBlockIndex (L ^ k) N) η b μ
        (linkPhaseC q fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ))
        (chamberSitePhase L k q fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) =
      twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ η
        b μ (fun ν ↦ (θ ν : ℂ)) := by
  have hz : linkPhaseC q (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) ↦
      ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) =
      constantLinkC (X := Fin 3 → ZMod (L ^ k * N))
        fun ν ↦ (θ ν : ℂ) / ((L ^ k * N : ℕ) : ℂ) := by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    funext c
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
    rw [linkPhaseC_linkEquiv, constantLinkC_linkEquiv]
    congr 1
    push_cast
    field_simp
  rw [hz, chamberSitePhase_const_eq_twistBlockPhase L k N hq θ]
  rfl

/-- **The twisted step datum is the twisted coarse operator at the shifted twist** (QED3.tex
31a47c5 l.14732–14734 with the seam l.6428–6431): on `(ℤ/L^k N)³`, at the antiperiodic character
`α_χ = π/q` in every direction and `q ≠ 0`,
`det D_k(θ/(q L^k N) + A_χ) = det twistCoarseOperatorC(θ + π𝟙)`, for every `ρ`, mesh `η ≠ 0`,
penalty `b` and mass `μ` (`linkField_twist_add_seam_eq_sub_gradient`,
`det_coarseOperatorC_sub_gradient`, `coarseOperatorC_const_eq_twistCoarseOperatorC`). -/
theorem det_coarseOperatorC_twist_add_seam (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (ρ η b μ : ℝ) (hη : η ≠ 0) {q : ℝ} (hq : q ≠ 0) (θ : Fin 3 → ℝ) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ
        (linkPhaseC q fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) +
          CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (chamberSitePhase L k q fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) +
          CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))).det =
      (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        η b μ (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det := by
  rw [linkField_twist_add_seam_eq_sub_gradient hq θ,
    det_coarseOperatorC_sub_gradient L k N ρ η b μ q hη,
    coarseOperatorC_const_eq_twistCoarseOperatorC L k N ρ η b μ hq (fun ν ↦ θ ν + Real.pi)]

/-- **The twist ratio of the step data is the antiperiodic coarse ratio** (QED3.tex 31a47c5
prop:term-block-twist l.14732–14734, `R_θ^tw = det D_k(c_θ)/det D_k(0)` with `D_k` antiperiodic,
l.14568–14570; the ratio of prop:term-remainder, l.14966–14968, l.14988–14990). A FORM of the
printed ratio, said first: the print's antiperiodic `D_k(c_θ)` is here the carrier's periodic
coarse operator at the seam connection `A_χ` with `α_χ = π/q` in every direction plus the constant
connection `L^{-k} θ/(qN)` per link (lattice units), and the right side is the carrier's
antiperiodic ratio of `twistCoarseRatio_antiperiodic_pos` (twists `θ + π𝟙` over `π𝟙`). On
`(ℤ/T)³`, `T = L^k N`, with the blocks of side `L^k`, for every `ρ`, mesh `η ≠ 0`, penalty `b`,
mass `μ`, charge `q ≠ 0` and twist `θ`, at `R(l) = L^{-k} θ(dir l)/(qN) + seam (π/q) (l)` (the
twist `R_θ` of the normaliser of `exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity'`
at `α_χ = π/q`): `det D_k(R) / det D_k(A_χ) = det D_k^tw(θ + π𝟙) / det D_k^tw(π𝟙)`. -/
theorem det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (ρ η b μ : ℝ) (hη : η ≠ 0) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hRt : ∀ l, Rt l = ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) +
      CubicalCochain.seam (n := fun _ ↦ T) (fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell l)) :
    (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) η b μ
        (linkPhaseC q fun l ↦ (Rt l : ℂ)) (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))).det /
      (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) η b μ
        (linkPhaseC q (chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberSeamField T fun _ ↦ Real.pi / q))).det =
    (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ η
        b μ (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
      (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        η b μ (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det := by
  subst hT
  have h1 : (fun l ↦ (Rt l : ℂ)) = fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    funext l
    rw [hRt l]
    congr 2
    push_cast
    ring
  have h0 : chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / q) = fun l ↦
      (((0 : ℝ) / (q * ((L ^ k * N : ℕ) : ℝ)) +
        CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    funext l
    simp [chamberSeamField]
  simp only [siteCast_rfl]
  rw [h1, h0, det_coarseOperatorC_twist_add_seam L k N ρ η b μ hη hq θ,
    det_coarseOperatorC_twist_add_seam L k N ρ η b μ hη hq (fun _ ↦ 0)]
  simp only [zero_add]

end AbelianGauge
