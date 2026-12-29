/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PeriodicBoxShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalGaussianChange
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFreeBackground

/-!
# The bridge of the backgrounds: the lattice matter measure and the tower's fine weight

The matter factor `z_{r,n} = matterPartition n` and the twist average of
`TerminalGaussianChange` carry the lattice background `cubicBackground` (the seam of the
antiperiodic fermions, QED3.tex 31a47c5 l.948–949) and the lattice chamber weight. The photon
tower's measure `ν^{θ,a} = w_N(A(F) + H_θ + a) dγ_N` (`TerminalSmallFieldMass`) is formed with
the fine weight `fineWeight` (R/FineWeight), whose numerator and denominator are periodic with
no background: `w_N(B) = e^{-ε^v |X|} det 𝒟[qB](M₀ + m) / det 𝒟[1](M₀)`.

THE CONVENTIONS OF `D₀` DO NOT MATCH. The print's fine weight (eq:term-fine-weight,
l.14085–14090) and its matter normalization (eq:term-matter-normalization, l.15007–15010)
normalize by `D₀^pr = det(D^ch[0] + m̄η)` with ANTIPERIODIC spinors (momenta `(2πj + π1)/n`,
l.14568–14570), on the carrier `det 𝒟[e^{iπ/N}](M₀)`; the tower's measure normalizes by the
periodic `D₀^tow = det 𝒟[1](M₀)`. Both identities `z = e^{εn³} D₀ ν̄(1)` hold, each with the `ν̄`
formed with its own `D₀`: the numerator does not care, because the twist average absorbs the
background — the seam background is gauge equivalent to `e^{iπ/N}`, which shifts the twist by
`π1`, and a twist average of a function `2π`-periodic in each twist coordinate is invariant under
shifts (`MeasureTheory.integral_pi_Icc_add_eq_of_periodic`).

* `constantLink_add_two_pi_single`, `det_chamberDirac_mul_constantLink_add_two_pi`: the twist is
  `2π`-periodic up to the gauge `x ↦ e^{2πi x_j / N}`.
* `chamberDetWeight_cubicBackground_eq`: the lattice weight at `a + H_θ` is the no-background
  determinant at the twist `θ + π1`.
* `exists_norm_det_chamberDirac_le`: the chamber determinant is bounded on the `U(1)` fields.
* `det_chamberDirac_circleExp_mul_constantLink`, `det_chamberDiracC_linkPhaseC_eq_fineWeight`:
  the no-background determinant is the numerator of the fine weight at `A + H_θ`.
* `twistAverage_cubicBackground_eq`: **the twist average absorbs the seam background** (bounded
  measurable observables, the twist shift `θ ↦ θ + π1`).
* `matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight`: A23(c) and the matter normalization
  at the tower's measure in the periodic normalisation of `fineWeight` (`D₀^tow = det 𝒟[1]`).
* `matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic`: the same IN THE
  NORMALISATION OF RECORD (rulings 39, 40): `D₀^ap = det 𝒟[τ_ap]`, the measure of record the twist
  average of `(det 𝒟[1] / det 𝒟[τ_ap]) w_N dγ`, the constant carried explicitly.
* `freeMatterPartition_constantLink_eq`: `z^free` does not depend on the constant background.

## References

* QED3.tex 31a47c5 eq:term-fine-weight l.14085–14126, prop:term-free-pressure l.14566–14583,
  §subsec:term-partition-bounds l.15002–15010, §subsec:external-Gaussian-law l.16784–16867.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The twist is `2π`-periodic up to a gauge**: on the torus `(ℤ/N)^{n+1}`,
`e^{i(θ + 2π e_j)/N} = e^{iθ/N} · dg` with `g(x) = e^{2πi x_j / N}`. -/
theorem constantLink_add_two_pi_single (N : ℕ) [NeZero N] (θ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    (constantLink (fun μ ↦ (θ + Pi.single j (2 * Real.pi) : Fin (n + 1) → ℝ) μ / N) :
        CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) =
      constantLink (fun μ ↦ θ μ / N) *
        gaugeLinkField (ZMod.torusCast N) (fun x ↦ ZMod.toCircle (x j)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  simp only [Pi.mul_apply, constantLink_linkEquiv, gaugeLinkField_linkEquiv,
    ZMod.torusCast_single, Pi.add_apply, AddChar.map_add_eq_mul, inv_mul_cancel_left]
  apply Circle.ext
  by_cases h : ν = j
  · subst h
    have h1 := ZMod.toCircle_intCast (N := N) 1
    simp only [Int.cast_one, mul_one] at h1
    rw [Pi.single_eq_same, Pi.single_eq_same, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, h1,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), AddChar.map_zero_eq_one, mul_one,
      add_zero]

/-- **The free chamber determinant is `2π`-periodic in each twist coordinate**, at every link
field `u` multiplying the twist. -/
theorem det_chamberDirac_mul_constantLink_add_two_pi (N : ℕ) [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (θ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    det (chamberDirac (ZMod.torusCast N) γ w ρ M
        (u * constantLink fun μ ↦ (θ + Pi.single j (2 * Real.pi) : Fin (n + 1) → ℝ) μ / N)) =
      det (chamberDirac (ZMod.torusCast N) γ w ρ M (u * constantLink fun μ ↦ θ μ / N)) := by
  rw [constantLink_add_two_pi_single, ← mul_assoc, det_chamberDirac_mul_gaugeLinkField]

/-- **The lattice weight is the no-background determinant at the shifted twist**: at
`r = 2π/q`, `q ≠ 0`, the lattice chamber weight with the seam background at the connection
`a + H_θ` is the chamber determinant at the link field `e^{iqa} · e^{i(θ + π1)/N}`. -/
theorem chamberDetWeight_cubicBackground_eq (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (a : CubicalCell (∀ i : Fin (n + 1), ZMod ((fun _ : Fin (n + 1) ↦ N) i)) (Fin (n + 1)) 1 → ℝ)
    (θ : Fin (n + 1) → ℝ) :
    chamberDetWeight (fun _ : Fin (n + 1) ↦ N) γ w ρ M
        (cubicBackground (fun _ : Fin (n + 1) ↦ N) 1) (2 * Real.pi / q)
        (fun b ↦ ((a b + twistConnection (fun _ : Fin (n + 1) ↦ N) (2 * Real.pi / q) θ b : ℝ) :
          AddCircle (2 * Real.pi / q))) =
      det (chamberDirac (ZMod.torusCast N) γ w ρ M
        ((fun b ↦ Circle.exp (q * a b)) *
          constantLink fun μ ↦ (θ + fun _ ↦ Real.pi : Fin (n + 1) → ℝ) μ / N)) := by
  have hr : 2 * Real.pi / (2 * Real.pi / q) = q := by
    field_simp
  have h1 : (fun b ↦ AddCircle.toCircle (((a b + twistConnection (fun _ : Fin (n + 1) ↦ N)
      (2 * Real.pi / q) θ b : ℝ) : AddCircle (2 * Real.pi / q)))) =
      (fun b ↦ Circle.exp (q * a b)) * constantLink fun μ ↦ θ μ / N := by
    funext b
    rw [AddCircle.toCircle_apply_mk, Pi.mul_apply, mul_add, Circle.exp_add, hr]
    congr 1
    have h2 := congrFun (circleExp_twistConnection_eq_constantLink (N := N) hq θ) b
    rw [hr] at h2
    exact h2
  have hπ : (constantLink fun μ ↦ (θ + fun _ ↦ Real.pi : Fin (n + 1) → ℝ) μ / N :
      CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) =
      (constantLink fun μ ↦ θ μ / N) * constantLink fun _ ↦ Real.pi / N := by
    rw [constantLink_mul_constantLink]
    congr 1
    funext μ
    simp only [Pi.add_apply]
    ring
  have hcomm : ∀ A B C D : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle,
      A * (B * (C * D)) = C * (A * B) * D := fun _ _ _ _ ↦ by ac_rfl
  unfold chamberDetWeight
  rw [h1, torusCast_eq_cubicProjHom, hπ, ← cubicBackground_mul_gaugeLinkField, hcomm,
    det_chamberDirac_mul_gaugeLinkField]

/-- **The chamber determinant is bounded on the `U(1)` link fields** of a finite torus. -/
theorem exists_norm_det_chamberDirac_le (N : ℕ) [NeZero N] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) :
    ∃ K, ∀ u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle,
      ‖det (chamberDirac (ZMod.torusCast N) γ w ρ M u)‖ ≤ K := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp
      (continuous_chamberDirac (ZMod.torusCast N) γ w ρ M).matrix_det).continuousOn
  exact ⟨_, fun u ↦ hu₀ (Set.mem_univ u)⟩

/-- **The link phases of a real connection plus the twist**: the chamber determinant at the
`U(1)` field `e^{iqA} · e^{iθ/N}` is the complex chamber determinant at the link phases of
`A + H_θ`, `H_{θ,l} = θ_{dir l}/(qN)`, for `q ≠ 0`. -/
theorem det_chamberDirac_circleExp_mul_constantLink (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) (θ : Fin (n + 1) → ℝ) :
    det (chamberDirac (ZMod.torusCast N) γ w ρ M
        ((fun b ↦ Circle.exp (q * A (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / N)) =
      det (chamberDiracC (ZMod.torusCast N) γ w ρ M
        (linkPhaseC q fun l ↦ ((A l + θ l.dir / (q * N) : ℝ) : ℂ))) := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← chamberDiracC_coe]
  congr 2
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  have hl : LatticeLink.equivCubicalCell.symm (linkEquiv (x, ν)) =
      (⟨x, ν⟩ : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1))) := by
    rw [Equiv.symm_apply_eq, LatticeLink.equivCubicalCell_apply]
  simp only [Pi.mul_apply, constantLink_linkEquiv, hl, linkPhaseC_linkEquiv, Circle.coe_mul,
    Circle.coe_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-- **The complex chamber determinant through the fine weight**: for `D₀ = det 𝒟[1](M₀) ≠ 0`,
`det 𝒟[qB](M₀ + m) = e^{ε^v N³} D₀ w_N(B)` on the cubic torus `(ℤ/N)³`. -/
theorem det_chamberDiracC_linkPhaseC_eq_fineWeight (N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv q M₀ m : ℝ)
    (hD₀ : det (chamberDiracC (ZMod.torusCast N) γ w ρ M₀ 1) ≠ 0)
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    det (chamberDiracC (ZMod.torusCast N) γ w ρ (M₀ + m) (linkPhaseC q B)) =
      (Real.exp (εv * (N : ℝ) ^ 3) : ℂ) * det (chamberDiracC (ZMod.torusCast N) γ w ρ M₀ 1) *
        fineWeight (ZMod.torusCast N) γ w ρ εv q M₀ m B := by
  have hcard : ((Fintype.card (Fin 3 → ZMod N) : ℕ) : ℝ) = (N : ℝ) ^ 3 := by
    simp [ZMod.card]
  have he : (Real.exp (εv * (N : ℝ) ^ 3) : ℂ) * (Real.exp (-(εv * (N : ℝ) ^ 3)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [fineWeight, hcard]
  calc det (chamberDiracC (ZMod.torusCast N) γ w ρ (M₀ + m) (linkPhaseC q B))
      = ((Real.exp (εv * (N : ℝ) ^ 3) : ℂ) * (Real.exp (-(εv * (N : ℝ) ^ 3)) : ℂ)) *
          (det (chamberDiracC (ZMod.torusCast N) γ w ρ M₀ 1) /
            det (chamberDiracC (ZMod.torusCast N) γ w ρ M₀ 1)) *
          det (chamberDiracC (ZMod.torusCast N) γ w ρ (M₀ + m) (linkPhaseC q B)) := by
        rw [he, div_self hD₀, one_mul, one_mul]
    _ = _ := by ring

section Tower

variable {L : ℕ} [NeZero L]

/-- **The twist average absorbs the seam background** (QED3.tex 31a47c5 l.16768, "the twist
integral always runs over `[-π, π]³`"): on the tower torus of side `N' = L^k N`, for every
bounded measurable `Φ` of the curvature, the twist average against `γ_{N'}` of `Φ` times the
lattice chamber weight with the seam background at `A(F) + H_θ` equals the twist average of
`Φ` times the chamber determinant WITHOUT background at `e^{iqA(F)} e^{iθ/N'}`. -/
theorem twistAverage_cubicBackground_eq (k N : ℕ) [NeZero N] {q : ℝ}
    (hq : q ≠ 0) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) γ w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
          ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b))) *
            constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hprob : IsProbabilityMeasure ((stdGaussian (exactCurvatureSpace (Fin 3)
      (towerSize L N k))).map (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) :=
    inferInstance
  obtain ⟨K, hK⟩ := exists_norm_det_chamberDirac_le (n := 2) (towerSize L N k) γ w ρ M
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hΦ 0)
  have hθc : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      Continuous fun θ : Fin 3 → ℝ ↦ det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ))) := fun G ↦
    continuous_det_chamberDirac_mul_constantLink (towerSize L N k) γ w ρ M _
  have hGc : ∀ θ : Fin 3 → ℝ, Continuous fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ))) := fun θ ↦ by
    refine ((continuous_chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M).comp ?_).matrix_det
    refine continuous_pi fun b ↦ ?_
    simp only [Pi.mul_apply]
    exact ((map_continuous Circle.exp).comp (continuous_const.mul ((continuous_apply _).comp
      (continuous_towerTransversePotential k N)))).mul continuous_const
  have hI : Continuous fun θ : Fin 3 → ℝ ↦ ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    refine continuous_of_dominated (bound := fun _ ↦ C * K) (fun θ ↦ ?_) (fun θ ↦ ?_)
      (integrable_const _) ?_
    · exact hΦm.aestronglyMeasurable.mul (hGc θ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun G ↦ (norm_mul_le _ _).trans
        (mul_le_mul (hΦ G) (hK _) (norm_nonneg _) hC0)
    · exact Filter.Eventually.of_forall fun G ↦ continuous_const.mul (hθc G)
  have hĜc := hI.const_smul ((2 * Real.pi) ^ 3)⁻¹
  have hĜper : ∀ (j : Fin 3) (θ : Fin 3 → ℝ), ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ (θ + Pi.single j (Real.pi - -Real.pi) : Fin 3 → ℝ) μ /
            (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := fun j θ ↦ by
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    simp only [det_chamberDirac_mul_constantLink_add_two_pi]
  have hpt : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) γ w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
        (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b) + twistConnection
            (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
              AddCircle (2 * Real.pi / q)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := fun θ ↦ by
    simp only [chamberDetWeight_cubicBackground_eq (towerSize L N k) hq γ w ρ M]
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun θ _ ↦ hpt θ]
  exact integral_pi_Icc_add_eq_of_periodic (by linarith [Real.pi_pos]) hĜc hĜper
    (fun _ ↦ Real.pi)

/-- The print's normalisation is the antiperiodic one (`D₀ = det(D^ch[0] + m̄η)`, QED3.tex
31a47c5 l.14085–14090, l.14568–14570); this statement is the intermediate form in the periodic
normalisation of `fineWeight`, and
`matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic` carries the constant
`c_ap = det 𝒟[τ_ap] / det 𝒟[1]` to the normalisation of record.

**Route A23(c) and THE `D₀` OF THE TOWER'S MEASURE** (QED3.tex 31a47c5
eq:external-density-zero-sector l.16846–16860 and eq:term-matter-normalization l.15004–15010,
at the tower's measure `ν^θ = w_N(A(F) + H_θ) dγ_{N'}`, `w_N = fineWeight`): on the tower torus of
side `N' = L^k N`, for the doubled spins of Hermitian `σ` with the Clifford relations, positive
weights, `0 ≤ ρ`, `ρ² ≠ 1`, a free diagonal `M₀` above the Wilson term (`M₀ - ρ/2 Σw > 0`, the
print's `m̄η > 0`), any added mass `m` and any `ε^v`, and every bounded measurable `Φ` of the
curvature: `z_{r,N'} E_{μ̄}[Φ(F)] = e^{ε^v N'³} D₀^tow ∫ dθ/(2π)³ ∫ Φ(F) w_N(A(F) + H_θ) dγ_{N'}`,
`D₀^tow = det 𝒟[1](M₀)` the PERIODIC free determinant of the fine weight's denominator and
`H_{θ,l} = θ_{dir l}/(qN')`. Weaker than the print first: the print's `D₀` is the antiperiodic
`det(D^ch[0] + m̄η)` (l.14085–14090, l.14568–14570); `Φ` is bounded (A23(c) at `γ_n` has every
`Φ` of exponential growth). -/
theorem matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight (hL : Odd L) (k N : ℕ) [NeZero N]
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ (M₀ + m) : ℂ) *
        ∫ x, Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x)))
          ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
            (2 * Real.pi / q)) =
      (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
        det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hΦ 0)
  have hD₀ : det (chamberDiracC (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) ≠ 0 := by
    have h1 : (1 : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → ℂ) =
        fun b ↦ (((1 : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle) b :
          Circle) : ℂ) := by
      funext b
      simp
    rw [h1, chamberDiracC_coe]
    exact (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0
      (fun i ↦ (hw i).le) hM₀ 1).ne'
  have hΦm' : Measurable fun u : CubicalCell
      (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ ↦
      Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) :=
    hΦm.comp ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable
  have hΦ' : ∀ u : CubicalCell
      (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ,
      ‖Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u))‖ ≤
        C * Real.exp (C * √(∑ p, u p ^ 2)) := fun u ↦
    (hΦ _).trans (le_mul_of_one_le_right hC0 (Real.one_le_exp (by positivity)))
  rw [matterPartition_mul_integral_zeroFluxLaw_eq_stdGaussian hL k N hq hσ hσσ
    (fun i ↦ (hw i).ne') hρ (M₀ + m) hΦm' hΦ' f hf]
  simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_ofLp]
  rw [twistAverage_cubicBackground_eq k N hq0 (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
    (M₀ + m) hΦm hΦ]
  have hpt : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
        det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
        (((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
          fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun θ ↦ by
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    dsimp only
    rw [det_chamberDirac_circleExp_mul_constantLink (towerSize L N k) hq0,
      det_chamberDiracC_linkPhaseC_eq_fineWeight (towerSize L N k) _ w ρ εv q M₀ m hD₀]
    ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun θ _ ↦ hpt θ, integral_const_mul]

/-- The print's normalisation is the antiperiodic one (`D₀ = det(D^ch[0] + m̄η)` on antiperiodic
spinors, QED3.tex 31a47c5 l.14085–14090, l.14568–14570); `fineWeight` divides by the periodic
`det 𝒟[1]`, and this statement carries the constant `c_ap = det 𝒟[τ_ap] / det 𝒟[1]` explicitly.

**Route A23(c) and eq:term-matter-normalization IN THE NORMALISATION OF RECORD**
(the print's antiperiodic `D₀`; QED3.tex 31a47c5 l.15004–15010, l.16834–16860,
l.14085–14090): on the tower torus of side `N' = L^k N`, with `D₀^ap = det 𝒟_{M₀}[τ_ap]`,
`τ_ap = e^{iπ/N'}` (the print's `det(D^ch[0] + m̄η)`, gauge equivalent to the seam background)
and `D₀^tow = det 𝒟_{M₀}[1]` (the denominator of `fineWeight`),
`z_{r,N'} E_{μ̄}[Φ(F)] = e^{ε^v N'³} D₀^ap ν̄^ap(Φ)`, where the measure of
record `ν̄^ap` is the twist average of `(D₀^tow / D₀^ap) w_N(A(F) + H_θ) dγ_{N'}(F)`: the constant
`det 𝒟_{M₀}[τ_ap] / det 𝒟_{M₀}[1]` between the two normalisations is carried EXPLICITLY where
`fineWeight` is read. Weaker than the print: `Φ` bounded measurable. -/
theorem matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic (hL : Odd L)
    (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ (M₀ + m) : ℂ) *
        ∫ x, Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x)))
          ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
            (2 * Real.pi / q)) =
      (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
        det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
            (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) /
              det (chamberDirac (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
                (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) *
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hap : det (chamberDirac (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
      (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) ≠ 0 :=
    (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0
      (fun i ↦ (hw i).le) hM₀ _).ne'
  rw [matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight hL k N hq hσ hσσ hw hρ0 hρ M₀ m εv
    hM₀ hΦm hΦ f hf]
  have hin : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
      (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) /
        det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) *
      fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) /
        det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))) *
      (((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
        fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun θ ↦ by
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    dsimp only
    ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun θ _ ↦ hin θ, integral_const_mul]
  have key : ∀ a b c x : ℂ, b ≠ 0 → a * c * x = a * b * (c / b * x) := fun a b c x hb ↦ by
    field_simp
  exact key _ _ _ _ hap

end Tower

/-- **`z^free` does not depend on the constant background** (ruling 39 (c); QED3.tex 31a47c5
l.14552–14558): the free twisted determinant is `2π`-periodic in each twist coordinate, so the
twist average at the constant background `e^{iφ}` equals the one without background (`τ = 1`). In
particular the print's antiperiodic `z^free` (`τ = e^{iπ/N}`) is `freeMatterPartition … 1`. -/
theorem freeMatterPartition_constantLink_eq (N : ℕ) [NeZero N] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (φ : Fin (n + 1) → ℝ) :
    freeMatterPartition N γ w ρ M (constantLink φ) = freeMatterPartition N γ w ρ M 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hshift : ∀ θ : Fin (n + 1) → ℝ,
      (constantLink φ * constantLink fun μ ↦ θ μ / N :
        CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) =
      1 * constantLink fun μ ↦ (θ + fun μ ↦ (N : ℝ) * φ μ : Fin (n + 1) → ℝ) μ / N := fun θ ↦ by
    rw [one_mul, constantLink_mul_constantLink]
    congr 1
    funext μ
    simp only [Pi.add_apply]
    field_simp
    ring
  unfold freeMatterPartition
  simp_rw [hshift]
  refine integral_pi_Icc_add_eq_of_periodic (F := fun θ : Fin (n + 1) → ℝ ↦
      ((2 * Real.pi) ^ (n + 1))⁻¹ *
        (det (chamberDirac (ZMod.torusCast N) γ w ρ M (1 * constantLink fun μ ↦ θ μ / N))).re)
    (by linarith [Real.pi_pos])
    (continuous_const.mul (Complex.continuous_re.comp
      (continuous_det_chamberDirac_mul_constantLink N γ w ρ M 1))) (fun j θ ↦ ?_) _
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, det_chamberDirac_mul_constantLink_add_two_pi]

end AbelianGauge
