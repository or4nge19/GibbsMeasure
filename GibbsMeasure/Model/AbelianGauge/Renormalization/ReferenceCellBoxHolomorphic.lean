/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementEntire
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree

/-!
# The generating function of the reference cells is holomorphic in the marks

QED3.tex 31a47c5 eq:external-generating-cells (l.17030–17033) with
eq:interacting-small-field-representation and prop:interacting-complement (l.19081–19089): on the
polydisc of the marks the compensated generating function of the reference cells is
`Φ = R_sf + L_c`, `R_sf(t) = ν̄^{a(t)}(𝔊) / ν̄(F_N)` and `L_c(t) = ν̄^{a(t)}(F_N \ 𝔊) / ν̄(F_N)` at
the field of the marks `a(t) = ∑_c t_c â_c`. Both quotients are entire in the marks, for every
measurable event, every mass shift `m` and every vacuum energy `ε^v`; so `Φ` is holomorphic on
every set where it equals their sum. This is the premise `DifferentiableOn ℂ Φ` of the
reference-root frames, at every trajectory of the flow (the stop of the tuned flow and the top
tuned pair alike: the trajectory enters only through `m` and `ε^v`).

* `AbelianGauge.differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks`
* `AbelianGauge.exists_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks`: its three
  equations are met together at every datum.

## References

* QED3.tex 31a47c5: l.17030–17033, l.19081–19089.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

/-- **The generating function `Φ = R_sf + L_c` of the marks is holomorphic** (QED3.tex 31a47c5
eq:interacting-small-field-representation l.19081–19087 and prop:interacting-complement
l.19085–19089, on the split of eq:external-generating-cells l.17030–17033). On the tower torus of
side `L^k N ≥ 2`, for Hermitian `σ`, weights `w ≥ 0`, `ρ ≥ 0`, a mass `M₀` above `(ρ/2) ∑ w`, every
mass shift `m`, vacuum energy `ε^v`, charge `q > 0`, measurable event `S` of relabelled curvatures
and real fields `â_c` of the marks: if `R_sf(t)` is the twist-averaged fine weight of `S` at the
field `a(t) = ∑_c t_c â_c` over that of all curvatures, `L_c(t)` the same for the complement of `S`,
and `Φ = R_sf + L_c` on a set `U`, then `Φ` is complex differentiable on `U`. PREMISES, named
first: the two defining equations and `Φ = R_sf + L_c` on `U`, met together at every datum
(`exists_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks`). Proof: both quotients are
entire (`analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks` at `S` and at its
complement, with the isometry of `partitionFreeBound_hypotheses_witness`). -/
theorem differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks
    {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ)
    [NeZero N] (hN : 2 ≤ towerSize L N k) {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (M₀ m εv : ℝ) (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))}
    (hS : MeasurableSet S) {σ' : Type*} [Fintype σ']
    (â : σ' → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
    (Φ Rsf Lc : (σ' → ℂ) → ℂ) (U : Set (σ' → ℂ))
    (hRsf : ∀ t : σ' → ℂ, Rsf t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, t u * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)))
    (hLc : ∀ t : σ' → ℂ, Lc t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, t u * (â u l : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)))
    (hΦ : ∀ t ∈ U, Φ t = Rsf t + Lc t) :
    DifferentiableOn ℂ Φ U := by
  have hV := (partitionFreeBound_hypotheses_witness (L := L) k N hN).1
  have hA := analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks hL k N hq hσ hw hρ0 M₀ m
    εv hM₀ hV.choose.subtypeₗᵢ hV.choose_spec hS â
  have hB := analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks hL k N hq hσ hw hρ0 M₀ m
    εv hM₀ hV.choose.subtypeₗᵢ hV.choose_spec hS.compl â
  refine ((hA.add hB).differentiableOn.mono (Set.subset_univ U)).congr fun t ht ↦ ?_
  rw [hΦ t ht, hRsf t, hLc t]
  rfl

/-- **Witness of the premises of
`differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks`**: at every datum
(every torus, charge, weights, mass, mass shift, vacuum energy, event and field of the marks, so at
non-constant data) the two quotients and their sum meet the three equations, on all of `ℂ^marks`. -/
theorem exists_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks
    {s : Type*} [DecidableEq s] [Fintype s] (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] (q : ℝ)
    (σ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M₀ m εv : ℝ)
    (S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))))
    {σ' : Type*} [Fintype σ'] (â : σ' → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) :
    ∃ Φ Rsf Lc : (σ' → ℂ) → ℂ,
      (∀ t : σ' → ℂ, Rsf t =
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, t u * (â u l : ℂ))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) ∧
      (∀ t : σ' → ℂ, Lc t =
        (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + fun l ↦ ∑ u, t u * (â u l : ℂ))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
              (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
            ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
              (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) ∧
      ∀ t, Φ t = Rsf t + Lc t :=
  ⟨_, _, _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end AbelianGauge

/--
info: 'AbelianGauge.differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks

/--
info: 'AbelianGauge.exists_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks
