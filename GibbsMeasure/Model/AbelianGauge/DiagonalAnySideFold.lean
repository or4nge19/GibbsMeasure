/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideComparison
public import GibbsMeasure.Model.AbelianGauge.UniformCeiling

/-!
# The normalization of the comparison for arbitrary cubic sides

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4429–4445), the last part of its proof (L4604–4631, "Normalization and convexity"), at the
chamber objects: the cubic law `μ_{C(N)}` of any side `N ≥ 4` (any parity; the torus
`cubicProjHom (N, N, N)` with the antiperiodic background) and the tilted comparison law
`μ_{D_m}^t` of `D_m = D(m/2, m, m)`, `m = 2a`, `a = (k + 1) h`. From the unnormalized chessboard
comparison eq:sides-partition-comparison (L4596–4600)

  `Z_{C(N)}[e^{t Õ_reg}] ≤ e^{f̄ V^exc} Z_{D_m}[e^{t O_m^fold}]^{R/𝒩}`,

`Õ_reg = ∑_{κ ∈ 𝒦^reg} O ∘ τ_{v(κ)}` over the `R = (2k + 1)²(4k + 3)` regular cells (L4466–4480),
`𝒩 = 16 (k + 1)³` the cells of `D_m`, `V^exc = N³ - V^reg`, follows
eq:sides-expectation-comparison (L4440–4443): `μ_{C(N)}(O) ≤ μ_{D_m}^t(O) + |Q| Δ'(N, m, h) / t`.

* `AbelianGauge.measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic`: the
  cubic law of every side is invariant under the lattice translations (the translation case of
  lgt's staged `measurePreserving_pullback_map_periodicExtension_chamberLaw_cubic`).
* `AbelianGauge.log_integral_photonFermionWeight_cubic_eq`: `log Z_{C(N)}[1] = N³ f(N, N, N)` at
  every side; `AbelianGauge.log_integral_photonFermionWeight_diagTorus_bounds`:
  `(2a)³ f(2a, 2a, 2a) ≤ log Z_{D(a, 2a, 2a)}[1] ≤ (2a)³ f(a, 4a, 2a)` for `a ≥ 4`
  (eq:slab-partition-chain, `cubicPressure_untwisting_chain`).
* `AbelianGauge.integral_le_integral_tilted_diagTorus_add_anySideDefect`: the REDUCTION of
  eq:sides-expectation-comparison to eq:sides-partition-comparison (the hypothesis `hchess`, the
  owed chessboard of the three one-step folds): Jensen and translation invariance of `μ_{C(N)}`,
  wall-group invariance of `μ_{D_m}`, convexity of the tilted logarithm
  (`integral_le_integral_tilted_add_anySideDefect`), `R/𝒩 = V^reg/m³`, `R |Q| = V^reg`, and the
  pressure bounds `log Z_{C(N)} ≥ N³ f_∞` (every side `N ≥ 4`, `cubicPressureInf_le`) and
  `log Z_{D_m} ≤ m³ f(m/2, 2m, m)`. The translates `v` are arbitrary.
* `AbelianGauge.integral_photonFermionWeight_le_anySide_zero`: the witness of `hchess`; it holds
  for the zero polynomial at every side `N ≥ 2a` (uniform ceiling, pressure monotonicity, chain).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `prop:fold-any-side`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The cubic chamber law of every side is invariant under the lattice translations**:
`τ_v` preserves `μ_{C(N)}` (the covering translation of the torus,
`map_pullback_map_fieldStrength_chamberLaw_cubic`, passes to the periodic extension). -/
theorem measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic {r : ℝ}
    (hr : 0 < r) (w : Fin 4 → ℝ) (ρ M : ℝ) (N : ℕ) [NeZero N] (v : Fin 3 → ℤ) :
    MeasurePreserving (translateField v 2)
      (Measure.map (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2)
        (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N) pauli w
          ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r)))
      (Measure.map (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2)
        (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N) pauli w
          ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r))) := by
  have hT : (translateField v 2 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → _) =
      ⇑(pullback (R := ℝ) (fun x ↦ signedPerm (1 : Equiv.Perm (Fin 3)) 1 x + v) 1 1
        (fun i ↦ Pi.single i 1) 2) := by
    funext F c
    exact ((pullback_refl_one_apply F c).trans
      (congrArg (fun x ↦ F ⟨x, c.dirs⟩) (isometry_refl_one v c.site))).symm
  rw [hT]
  set g : AffineSignedPerm (Fin 3) :=
    AffineSignedPerm.ofIsometry (1 : Equiv.Perm (Fin 3)) 1 v with hg
  have hT' := map_pullback_map_fieldStrength_chamberLaw_cubic (σ := pauli)
    Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul w ρ M (fun _ ↦ N)
    (fun _ ↦ N) g (fun _ ↦ rfl) 1 hr (n := 2)
  have hc : (fun I ↦ (1 : Set.powersetCard (Fin 3) 1 → ℤ)
      (Set.powersetCard.map 1 g.right.right.toEmbedding I)) = 1 := rfl
  rw [hc] at hT'
  have hdirs : (cubicIsometry (fun _ : Fin 3 ↦ N) (fun _ ↦ N) g fun _ ↦ rfl).dirs = 1 := rfl
  have hsign : (cubicIsometry (fun _ : Fin 3 ↦ N) (fun _ ↦ N) g fun _ ↦ rfl).sign = 1 := by
    funext i
    rw [cubicIsometry_sign]
    exact congrFun (AffineSignedPerm.signs_ofIsometry (1 : Equiv.Perm (Fin 3)) 1 v) i
  have hstep : ∀ φ : (Fin 3 → ZMod N) → Fin 3 → ZMod N,
      pullback (R := ℝ) φ (1 : Equiv.Perm (Fin 3)) (1 : Fin 3 → ℤˣ)
        (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) (1 + 1) =
        pullback φ (1 : Equiv.Perm (Fin 3)) (1 : Fin 3 → ℤˣ) (Pi.single · 1) 2 := fun φ ↦ by
    rw [← cubicProjHom_steps]
  rw [hdirs, hsign, hstep] at hT'
  have hTm : MeasurePreserving (⇑(pullback (R := ℝ)
      (cubicIsometry (fun _ : Fin 3 ↦ N) (fun _ ↦ N) g fun _ ↦ rfl).toFun
        (1 : Equiv.Perm (Fin 3)) (1 : Fin 3 → ℤˣ) (Pi.single · 1) 2))
      (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N)
        pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r))
      (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N)
        pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r)) :=
    ⟨(continuous_pullback _ (1 : Equiv.Perm (Fin 3)) (1 : Fin 3 → ℤˣ) 2).measurable, hT'⟩
  refine RandomField.MeasurePreserving.map_periodicExtension
    (fun x i ↦ by rw [map_add, cubicProjHom_single]) (fun x ↦ ?_)
    (continuous_pullback (isometry (1 : Equiv.Perm (Fin 3)) 1 v) 1 1 2).measurable hTm
  have := cubicIsometry_cubicProjHom (fun _ : Fin 3 ↦ N) (fun _ ↦ N) g (fun _ ↦ rfl) x
  rw [hg, AffineSignedPerm.ofIsometry_smul, isometry_apply] at this
  exact this.symm

/-- **The partition function of `C(N)` in the pressure**: `log Z_{C(N)}[1] = N³ f(N, N, N)` for
every side `N` (any parity), `f = cubicPressure`. -/
theorem log_integral_photonFermionWeight_cubic_eq {r : ℝ} (w : Fin 4 → ℝ) (ρ M : ℝ) (N : ℕ)
    [NeZero N] :
    Real.log (∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) r 1,
      photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ N) 1) c) =
      (N : ℝ) ^ 3 * cubicPressure pauli w ρ M r fun _ ↦ N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [cubicPressure, cubicPressureLog_eq, toReal_shiftedPartition_photonFermion_zero,
    Fin.prod_univ_three]
  field_simp

open Classical in
/-- **The comparison torus in the pressure chain**: for `a ≥ 4`, `(2a)³ f(2a, 2a, 2a) ≤
log Z_{D(a, 2a, 2a)}[1] ≤ (2a)³ f(a, 4a, 2a)` ([LP1] eq:slab-partition-chain with
`log Z_{C(2a)} = (2a)³ f(2a, 2a, 2a)`; `cubicPressure_untwisting_chain`). -/
theorem log_integral_photonFermionWeight_diagTorus_bounds {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {a : ℕ} (ha : 4 ≤ a)
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))] :
    Real.log (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c) ≤
      ((2 * a : ℕ) : ℝ) ^ 3 * cubicPressure pauli w ρ M r ![2 * a / 2, 2 * (2 * a), 2 * a] ∧
    ((2 * a : ℕ) : ℝ) ^ 3 * cubicPressure pauli w ρ M r ![2 * a, 2 * a, 2 * a] ≤
      Real.log (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c) := by
  classical
  have _ : NeZero (2 * a) := ⟨by omega⟩
  have _ : NeZero a := ⟨by omega⟩
  have hfinC : Finite ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * a : ℕ) : ℤ)) := by
    rw [← ker_cubicProjHom_const]
    exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * a : ℕ) : ℤ)) := Fintype.ofFinite _
  have _ : ∀ i, NeZero ((![a, 4 * a, 2 * a] : Fin 3 → ℕ) i) := fun i ↦
    ⟨by fin_cases i <;> simp <;> omega⟩
  have hfinE : Finite ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(a : ℤ), 4 * a, ((2 * a : ℕ) : ℤ)]) := by
    rw [← ker_cubicProjHom_elongated]
    exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(a : ℤ), 4 * a, ((2 * a : ℕ) : ℤ)]) := Fintype.ofFinite _
  have hchain := cubicPressure_untwisting_chain (n := 2 * a) (k := a) rfl (by omega) r w ρ M hr
    hw hρ
  dsimp only at hchain
  have hlog := hchain.2.2.2.2.2.2.2 2 0
  simp only [Matrix.cons_val] at hlog
  have h0 := cubicPressureLog_cubicTorus (2 * a) r w ρ M hr
  have hc : ((2 * a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf0 : cubicPressure pauli w ρ M r ![2 * a, 2 * a, 2 * a] * ((2 * a : ℕ) : ℝ) ^ 3 =
      cubicPressureLog pauli w ρ M r ![2 * a, 2 * a, 2 * a] := by
    rw [cubicPressure, Fin.prod_univ_three]
    simp only [Matrix.cons_val]
    field_simp
  rw [h0] at hf0
  have := le_abs_self (Real.log (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus
      (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c) -
    Real.log (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus ((2 * a : ℕ) : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (cubicTorus ((2 * a : ℕ) : ℤ))) pauli w ρ M (axisCoordSeam 0 (cubicTorus_dvd (2 * a) 0) *
            axisCoordSeam 1 (cubicTorus_dvd (2 * a) 1) *
              axisCoordSeam 2 (cubicTorus_dvd (2 * a) 2)) u))
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hZ0 := integral_photonFermionWeight_pos (QuotientAddGroup.mk' (cubicTorus
    ((2 * a : ℕ) : ℤ))) pauli w ρ M (axisCoordSeam 0 (cubicTorus_dvd (2 * a) 0) *
      axisCoordSeam 1 (cubicTorus_dvd (2 * a) 1) * axisCoordSeam 2 (cubicTorus_dvd (2 * a) 2))
    hr Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') hρ2
  have h02 := Real.log_le_log hZ0 (hchain.2.2.2.1.1.trans hchain.2.2.2.1.2.1)
  simp only [Matrix.cons_val] at h02
  exact ⟨by linarith [hlog, hf0, this], by linarith [hf0, h02]⟩

open Classical in
/-- **[LP1, eq:sides-expectation-comparison] from [LP1, eq:sides-partition-comparison]**
([LP1] `prop:fold-any-side` L4429–4445, proof L4604–4631; a reduction, NOT the source
statement: the owed chessboard eq:sides-partition-comparison L4596–4600 is the hypothesis
`hchess`). Let `N ≥ 4` be any side, `a = (k + 1) h ≥ 4`, `D = D(a, 2a, 2a)` (seam background), `O`
a real trigonometric polynomial, `t > 0` and `v` any `R = (2k + 1)²(4k + 3)` translations. If

  `∫ w_{C(N)} e^{t ∑_κ O(τ_{v κ} F̃)} ≤ e^{f̄ (N³ - V^reg)} (∫ w_D e^{t O^fold})^{R/𝒩}`,

`V^reg = (2a - h)²(4a - h)/2`, `𝒩 = 16 (k + 1)³` the cells of `D` and `f̄ = pressureCeiling`, then
`μ_{C(N)}(O) ≤ μ_D^t(O) + |Q| Δ'(N, 2a, h) / t`, `|Q| = h³/2`,
`Δ' = anySideDefect (f(a, 4a, 2a)) f_∞ f̄ N (2a) h`. The parameters are `r > 0`, `w > 0`,
`|ρ| < 1`, `M` real. -/
theorem integral_le_integral_tilted_diagTorus_add_anySideDefect {N a h k : ℕ} [NeZero N]
    [NeZero a]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : 0 < h) (ha : a = (k + 1) * h) (ha4 : 4 ≤ a) (hN : 4 ≤ N) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {t : ℝ} (ht : 0 < t)
    (v : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) → Fin 3 → ℤ)
    (hchess : ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ N) 1) c *
        Real.exp (t * ∑ κ, O (translateField (v κ) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2 (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * ((N : ℝ) ^ 3 -
          (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]))) :
    ∫ F, O F ∂(Measure.map (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2)
        (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N) pauli w
          ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r))) ≤
      ∫ F, O F ∂((((chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r).map
          (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
        (periodicExtension (QuotientAddGroup.mk (s := diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          ((2 * a : ℕ) : ℤ))) 2)) +
      (h : ℝ) ^ 3 / 2 * anySideDefect
        (cubicPressure pauli w ρ M r ![2 * a / 2, 2 * (2 * a), 2 * a])
        (cubicPressureInf pauli w ρ M r) (pressureCeiling w ρ M r) N ((2 * a : ℕ) : ℝ) h /
          t := by
  have _ : NeZero (2 * a) := ⟨by have := NeZero.ne a; omega⟩
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hC0 := isProbabilityMeasure_chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
    (cubicBackground (fun _ : Fin 3 ↦ N) 1) hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  have hCprob : IsProbabilityMeasure (Measure.map (periodicExtension (cubicProjHom
      fun _ : Fin 3 ↦ N) 2) (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom
        fun _ : Fin 3 ↦ N) pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r))) :=
    inferInstance
  have hDlaw := isProbabilityMeasure_chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ)
    ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1)
    hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  have hDprob : IsProbabilityMeasure ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M
        (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r).map (fieldStrength _ r 1))).map
      (periodicExtension (QuotientAddGroup.mk (s := diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        ((2 * a : ℕ) : ℤ))) 2)) :=
    inferInstance
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  have hObd : ∀ F, |O F| ≤ ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ := fun F ↦ by
    have h' := (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).norm_coe_le_norm F
    rwa [hO, Complex.norm_real, Real.norm_eq_abs] at h'
  have hτ : ∀ κ, MeasurePreserving (translateField (v κ) 2)
      (Measure.map (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2)
        (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N) pauli w
          ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r)))
      (Measure.map (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2)
        (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ N) pauli w
          ρ M (cubicBackground (fun _ : Fin 3 ↦ N) 1) r))) := fun κ ↦
    measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic hr w ρ M N (v κ)
  have hg : ∀ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)],
      MeasurePreserving (foldMap 2 q) ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r).map (fieldStrength _ r 1))).map
        (periodicExtension QuotientAddGroup.mk 2))
      ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ)
        ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M
          (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r).map (fieldStrength _ r 1))).map
        (periodicExtension QuotientAddGroup.mk 2)) := fun q ↦
    measurePreserving_foldMap 2 q (measurePreserving_torusAct_chamberLaw_diagTorus
      Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul w ρ M hr q)
  have hZC := integral_photonFermionWeight_pos (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
    (cubicBackground (fun _ : Fin 3 ↦ N) 1) hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  have hZD := integral_photonFermionWeight_pos (QuotientAddGroup.mk' (diagTorus (a : ℤ)
    ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M
    (diagTorusBackground a (2 * a) (2 * a) 1 1 1) hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
  -- the counts `R = (2k + 1)²(4k + 3)` and `𝒩 = 16 (k + 1)³`
  have hcardι : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) =
      (2 * k + 1) ^ 2 * (4 * k + 3) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Fin.prod_univ_three, Matrix.cons_val]
    push_cast
    ring
  have hcardκ : (Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) : ℝ) =
      16 * ((k : ℝ) + 1) ^ 3 := by
    have hp : ∀ i, (![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)] : Fin 3 → ℤ) i =
        2 * (h : ℤ) * (((fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1) i : ℕ) : ℤ) := by
      intro i
      subst ha
      fin_cases i <;> simp <;> ring
    have hW := nat_card_torusWallGroup_diagTorus (A := ![0, 0, -1]) (by simp) (by simp)
      (w := (h : ℤ)) (by exact_mod_cast hh) (a := (a : ℤ)) (b := ((2 * a : ℕ) : ℤ))
      (c' := ((2 * a : ℕ) : ℤ)) (c := fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1)
      (fun i ↦ Nat.succ_pos _) hp
    rw [Nat.card_eq_fintype_card] at hW
    rw [hW, Fin.prod_univ_three]
    simp only [Matrix.cons_val]
    push_cast
    ring
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hm2 : ((2 * a : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) * h := by
    rw [ha]
    push_cast
    ring
  have hh0 : (h : ℝ) ≠ 0 := hhR.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hVreg : 0 < (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2 := by
    rw [hm2, show (2 * ((k : ℝ) + 1) * h - h) ^ 2 * (2 * (2 * ((k : ℝ) + 1) * h) - h) / 2 =
      ((2 * k + 1) * h) ^ 2 * ((4 * k + 3) * h) / 2 by ring]
    exact div_pos (mul_pos (pow_pos (mul_pos (by positivity) hhR) 2)
      (mul_pos (by positivity) hhR)) two_pos
  have hRN : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
      Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
        ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) =
      ((((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2) /
        ((2 * a : ℕ) : ℝ) ^ 3 := by
    rw [hcardι, hcardκ, hm2]
    field_simp
    ring
  have hRQ : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) *
      ((h : ℝ) ^ 3 / 2) = (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2 := by
    rw [hcardι, hm2]
    ring
  -- the pressure bounds
  have hC : (N : ℝ) ^ 3 * cubicPressureInf pauli w ρ M r ≤ Real.log
      (∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ N) 1) c) := by
    rw [log_integral_photonFermionWeight_cubic_eq w ρ M N]
    exact mul_le_mul_of_nonneg_left (cubicPressureInf_le Matrix.isHermitian_pauli
      Matrix.pauli_mul_add_pauli_mul hw' (hw 0).le (hw 3).le hρ hr fun _ ↦ hN) (by positivity)
  have hD := (log_integral_photonFermionWeight_diagTorus_bounds hr hw hρ M ha4).1
  -- the unnormalized chessboard in the normalized laws
  have hG1 : Measurable fun x : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ Real.exp (t *
      ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
        O (translateField (v κ) 2 x)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun κ _ ↦ hOc.comp (continuous_translateField (v κ) 2)))).measurable
  have hG2 : Measurable fun x : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ Real.exp (t *
      ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
        ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)], O (foldMap 2 q x)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun q _ ↦ hOc.comp (continuous_foldMap 2 q)))).measurable
  have hDfold : ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
      Real.exp (t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
          ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)], O (foldMap 2 q
            (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
              ((2 * a : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c)))) =
        Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c)) :=
    fun c ↦ congrArg (fun x ↦ Real.exp (t * x)) (sum_foldMap_periodicExtension 2 O _)
  have hgm : Measurable fun x : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
        ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)], O (foldMap 2 q x) :=
    (continuous_const.mul (continuous_finsetSum _
      fun q _ ↦ hOc.comp (continuous_foldMap 2 q))).measurable
  have htilt : ((((chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M
        (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r).map (fieldStrength _ r 1))).map
      (periodicExtension QuotientAddGroup.mk 2)).tilted (fun x ↦
        t * ∑ q : torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
          ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)], O (foldMap 2 q x)) =
      (((chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) r).map
          (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
        (periodicExtension QuotientAddGroup.mk 2) := by
    rw [← map_tilted_comp (measurable_periodicExtension _ 2) hgm]
    congr 2
    funext u
    simp only [Function.comp_apply]
    exact congrArg (t * ·) (sum_foldMap_periodicExtension 2 O u)
  -- Jensen, the chessboard and the convexity of the tilted logarithm
  refine le_of_le_of_eq (integral_le_integral_tilted_add_anySideDefect (Q := (h : ℝ) ^ 3 / 2)
    (fD := cubicPressure pauli w ρ M r ![2 * a / 2, 2 * (2 * a), 2 * a])
    (fInf := cubicPressureInf pauli w ρ M r) (fBar := pressureCeiling w ρ M r) (n := (N : ℝ))
    (m := ((2 * a : ℕ) : ℝ)) (h := (h : ℝ)) hOc.measurable hObd hτ hg (sum_foldMap_foldMap 2 O)
    ht hZC hZD (Nat.cast_pos.2 (by omega)) hVreg hRN hRQ hC hD ?_) ?_
  · rw [integral_map_periodicExtension_chamberLaw _ _ w ρ M _ hG1, mul_inv_cancel_left₀ hZC.ne']
    erw [integral_map_periodicExtension_chamberLaw (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) pauli w ρ M
        (diagTorusBackground a (2 * a) (2 * a) 1 1 1) hG2]
    rw [mul_inv_cancel_left₀ hZD.ne']
    simp only [hDfold]
    exact hchess
  · rw [htilt]

open Classical in
/-- **The hypothesis `hchess` of `integral_le_integral_tilted_diagTorus_add_anySideDefect` holds
for the zero polynomial at every side `N ≥ 2a`** (the witness): both insertions are `1`, and
`Z_{C(N)} ≤ e^{f̄ (N³ - V^reg)} Z_D^{R/𝒩}` follows from `N³ f(N, N, N) ≤ (N³ - V^reg) f̄ +
V^reg f(2a, 2a, 2a)` (the uniform ceiling `log_integral_photonFermionWeight_div_le` and the
monotonicity `cubicPressure_antitone`) and `(2a)³ f(2a, 2a, 2a) ≤ log Z_D`
(eq:slab-partition-chain, `log_integral_photonFermionWeight_diagTorus_bounds`). -/
theorem integral_photonFermionWeight_le_anySide_zero {N a h k : ℕ} [NeZero N] [NeZero a]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : 0 < h) (ha : a = (k + 1) * h) (ha4 : 4 ≤ a) (hN : 2 * a ≤ N) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (v : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) → Fin 3 → ℤ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ N) 1) c *
        Real.exp (t * ∑ κ, (0 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
          (translateField (v κ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2 (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * ((N : ℝ) ^ 3 -
          (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2
            (0 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])) := by
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hD1 : ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
      Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2
        (0 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (fieldStrength _ r 1 c)) = 1 :=
    fun c ↦ by simp [CubicalCochain.torusFold]
  simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one, hD1]
  set ZC := ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) r 1,
    photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
      (cubicBackground (fun _ : Fin 3 ↦ N) 1) c with hZCdef
  set ZD := ∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
      ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
    photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c with hZDdef
  have hZC : 0 < ZC := integral_photonFermionWeight_pos _ pauli w ρ M _ hr
    Matrix.pauli_mul_add_pauli_mul hw' hρ2
  have hZD : 0 < ZD := integral_photonFermionWeight_pos _ pauli w ρ M _ hr
    Matrix.pauli_mul_add_pauli_mul hw' hρ2
  -- the pressures
  set fN := cubicPressure pauli w ρ M r fun _ ↦ N
  set f2 := cubicPressure pauli w ρ M r ![2 * a, 2 * a, 2 * a]
  have hlogC : Real.log ZC = (N : ℝ) ^ 3 * fN := log_integral_photonFermionWeight_cubic_eq w ρ M N
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (by omega)) 3
  have hfN : fN ≤ pressureCeiling w ρ M r := by
    have h1 := log_integral_photonFermionWeight_div_le (cubicProjHom fun _ : Fin 3 ↦ N) w ρ M
      (cubicBackground (fun _ : Fin 3 ↦ N) 1) hr hw' hρ2
    rw [← hZCdef, hlogC] at h1
    have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      ring
    rwa [hcard, mul_div_cancel_left₀ _ hN0.ne'] at h1
  have hf2 : fN ≤ f2 := cubicPressure_antitone Matrix.isHermitian_pauli
    Matrix.pauli_mul_add_pauli_mul hw' (hw 0).le (hw 3).le hρ hr
    (fun i ↦ by fin_cases i <;> simp <;> omega) fun i ↦ by fin_cases i <;> simp <;> omega
  have hD := (log_integral_photonFermionWeight_diagTorus_bounds hr hw hρ M ha4).2
  rw [← hZDdef] at hD
  -- the counts
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hm2 : ((2 * a : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) * h := by
    rw [ha]
    push_cast
    ring
  have hcardι : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) =
      (2 * k + 1) ^ 2 * (4 * k + 3) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Fin.prod_univ_three, Matrix.cons_val]
    push_cast
    ring
  have hcardκ : (Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) : ℝ) =
      16 * ((k : ℝ) + 1) ^ 3 := by
    have hp : ∀ i, (![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)] : Fin 3 → ℤ) i =
        2 * (h : ℤ) * (((fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1) i : ℕ) : ℤ) := by
      intro i
      subst ha
      fin_cases i <;> simp <;> ring
    have hW := nat_card_torusWallGroup_diagTorus (A := ![0, 0, -1]) (by simp) (by simp)
      (w := (h : ℤ)) (by exact_mod_cast hh) (a := (a : ℤ)) (b := ((2 * a : ℕ) : ℤ))
      (c' := ((2 * a : ℕ) : ℤ)) (c := fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1)
      (fun i ↦ Nat.succ_pos _) hp
    rw [Nat.card_eq_fintype_card] at hW
    rw [hW, Fin.prod_univ_three]
    simp only [Matrix.cons_val]
    push_cast
    ring
  have hh0 : (h : ℝ) ≠ 0 := hhR.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  set q := (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
    Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) with hqdef
  set V := (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2 with hVdef
  have hqV : q * ((2 * a : ℕ) : ℝ) ^ 3 = V := by
    rw [hqdef, hcardι, hcardκ, hVdef, hm2]
    field_simp
    ring
  have hq0 : 0 ≤ q := by
    rw [hqdef]
    positivity
  have hV0 : 0 ≤ V := by
    rw [hVdef, hm2, show (2 * ((k : ℝ) + 1) * h - h) ^ 2 * (2 * (2 * ((k : ℝ) + 1) * h) - h) / 2 =
      ((2 * k + 1) * h) ^ 2 * ((4 * k + 3) * h) / 2 by ring]
    positivity
  have hVN : V ≤ (N : ℝ) ^ 3 := by
    have hm3 : ((2 * a : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN) 3
    have hV' : V ≤ ((2 * a : ℕ) : ℝ) ^ 3 := by
      rw [← hqV]
      have hq1 : q ≤ 1 := by
        rw [hqdef, hcardι, hcardκ, div_le_one (by positivity)]
        nlinarith [sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      nlinarith [pow_pos (show (0 : ℝ) < ((2 * a : ℕ) : ℝ) from Nat.cast_pos.2 (by omega)) 3]
    linarith
  -- the comparison of the logarithms
  have hlog : Real.log ZC ≤ pressureCeiling w ρ M r * ((N : ℝ) ^ 3 - V) + q * Real.log ZD := by
    rw [hlogC]
    have h1 : q * (((2 * a : ℕ) : ℝ) ^ 3 * f2) ≤ q * Real.log ZD := mul_le_mul_of_nonneg_left hD hq0
    have h2 : q * (((2 * a : ℕ) : ℝ) ^ 3 * f2) = V * f2 := by rw [← hqV]; ring
    linarith [mul_le_mul_of_nonneg_left hfN (sub_nonneg.2 hVN), mul_le_mul_of_nonneg_left hf2 hV0]
  calc ZC = Real.exp (Real.log ZC) := (Real.exp_log hZC).symm
    _ ≤ Real.exp (pressureCeiling w ρ M r * ((N : ℝ) ^ 3 - V) + q * Real.log ZD) :=
        Real.exp_le_exp.2 hlog
    _ = Real.exp (pressureCeiling w ρ M r * ((N : ℝ) ^ 3 - V)) * ZD ^ q := by
        rw [Real.exp_add, Real.rpow_def_of_pos hZD, mul_comm q]

end AbelianGauge
