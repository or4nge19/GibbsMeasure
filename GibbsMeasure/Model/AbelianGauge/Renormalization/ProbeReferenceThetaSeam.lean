/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaScalarPart

/-!
# The reference error of the interacting response with the stop at the antiperiodic base

QED3.tex 31a47c5, thm:interacting-reference-error, eq:interacting-Theta-bound (l.19335–19345)
for `Θ_m^{(0)}`, with the small-field measure of prop:interacting-complement (l.19078–19084)
obtained from the stop density at the antiperiodic base `a(t) + A_χ`, `α_χ = π/q`
(l.948–949), by `exists_smallFieldMeasure_representation_of_seamStop'`: the stop identity is
asked at the base at which the stop identity of the chamber terminal density is stated
(eq:term-iterated-density l.14140–14148). Each statement is an application of the one before.

* `rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_terminalSmall'`
* `exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_rowSupport`
* `exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_markedField`
* `exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_scalarPart`

(namespace `AbelianGauge`).
-/

@[expose] public section

noncomputable section

universe v w₁ w₂ w₃ w₄

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial SimpleGraph EuclideanSpace
open scoped ComplexOrder ContDiff Topology

namespace AbelianGauge

section SeamBase

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- WEAKER THAN THE PRINT, said first: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_stop_of_terminalSmall'` (the stop
density `Ystop`, `P`, `𝒞` abstract, the marks in `‖t_c‖ < t_x`, the items of
`rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`, and the premises at a field asked
at every field of `[-π, π]³ × {χ_* = 1}`, also at those with `dirMean A ≠ 0`), whose statement
this is with the stop identity `hstop` at the antiperiodic base `a(t) + A_χ`, `α_χ = π/q`
(l.948–949), in place of the fine field `a(t)` itself.
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}` with the
small-field measure of the stop at the antiperiodic base** (QED3.tex 31a47c5 l.19335–19345;
prop:interacting-complement l.19078–19084, l.19114–19119), a REDUCTION. PREMISES, named first:
`hstop` (at `a(t) + A_χ`), `hG` (of `exists_smallFieldMeasure_representation_of_seamStop'`);
`hΦ`, `hLa`, `hL4` (l.19085–19088); `hmix`, `hϖ` (eq:interacting-mixed-logarithm
l.18974–18978) and `hw1`, `hw1M` (eq:interacting-one-cell-error l.18213–18215) at the fields of
`[-π, π]³ × {χ_* = 1}`. DISCHARGED: the measure of mass at most one, the representation on the
polydisc `|t|_∞ < t_x/2` and the null complement of the set. Conclusion: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`,
`Θ ≤ d! r^{-d} (2 e κ^s + λ_L) ≤ 8 d! r^{-d} κ^s`.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it). -/
theorem rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_terminalSmall'
    (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hside : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p)
    {σ' Cext : Type*} {Ystop : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Cext → ℂ}
    [Fintype σ'] [DecidableEq σ']
    {P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {𝒞 : (σ' → ℂ) → Cext}
    {a : (σ' → ℂ) → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ}
    {G : (σ' → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ} {tx : ℝ}
    (hstop : ∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, c θ A ≠ 0) ∧ ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
        ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
          Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ m
            (a t + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    (hG : ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
        Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    (ha0 : a 0 = 0) (htx : 0 < tx)
    {Φ Rsf Lc : (σ' → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ}
    {wc : σ' → ℂ → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ}
    {ρt B r R M₁ κ₁ sκ ϖ ϖp ν : ℝ} {d : ℕ}
    (hRsf : ∀ t : σ' → ℂ, Rsf t =
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
              ((2 * Real.pi) ^ 3)⁻¹ • ∫ F in towerGood (Fin 3) L b k N
                  (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
                  (towerCurlScale L (Fin 3) k * p),
                fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
                  w ρ εv q M₀ m ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
                    θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a t)
              ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
            (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
              ((2 * Real.pi) ^ 3)⁻¹ • ∫ F, fineWeight (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
                (fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
                  θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
              ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
                (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)))
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t)
    (hLa : DifferentiableOn ℂ Lc (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ' ↦ 4),
        monomial β ((∑ n ∈ range (4 * Fintype.card σ' + 1), ∑ v : Fin n → σ',
          C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n Lc 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
        ν ^ Fintype.card σ')
    (hmix : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ S : Finset σ', 2 ≤ S.card → ∀ t : σ' → ℂ,
      (∀ c, ‖t c‖ ≤ tx / 2) → ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ)
    (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ c, DiffContOnCl ℂ (fun sκ ↦ wc c sκ x) (Metric.ball 0 R))
    (hw1M : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖wc c z x‖ ≤ M₁)
    {ψ : (σ' → ℝ) → ℝ}
    (hψ : ∀ x : σ' → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₀ : ℝ} (hc₀ : (c₀ : ℂ) = iteratedDeriv d (fun sκ ↦ Complex.exp (ℓ₀ sκ)) 0)
    {cs : List σ'} (hcs : cs.Nodup) (hcsu : ∀ i, i ∈ cs)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ' ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρt) (hρx : ρt < tx / 2)
    (hGb : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, ∀ t : σ' → ℂ, (∀ c, ‖t c‖ = ρt) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N p, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hwc : ∀ c sκ x, wc c sκ x = G (Pi.single c sκ) x - ℓ₀ sκ)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)))
    (hN : DiffContOnCl ℂ (fun sκ ↦ Complex.exp (ℓ₀ sκ)) (Metric.ball 0 (4 * r)))
    (hN1 : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2)
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hrx : 2 * r ≤ tx / 2) (hκ0 : 0 ≤ κ₁) (hM₁ : 2 * M₁ ≤ κ₁)
    (hκ1 : κ₁ ≤ 1) (hs0 : 0 ≤ sκ) (hjet : 2 * ϖp ≤ κ₁ ^ Fintype.card σ')
    (hNκ : (Fintype.card σ' : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2) (hN2 : 2 ≤ Fintype.card σ') (hν : 0 ≤ ν)
    (hνκ : ν ≤ κ₁ ^ sκ) (hd0 : d ≠ 0) (hd4 : d ≤ 4) :
    |ProbabilityTheory.centeredMixedDeriv d c₀ cs ψ| ^ (1 / (Fintype.card σ' : ℝ)) ≤
        (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (d.factorial : ℝ) / r ^ d * κ₁ ^ sκ := by
  obtain ⟨vsf, hfin, hsupp, -, -, hhi, hrep⟩ :=
    exists_smallFieldMeasure_representation_of_seamStop' hL hL2 k N b hq hσ hσσ hw hρ0 hρ1 M₀ m εv
      hM₀ f hf hl hk hside hv h28 hC₀ hp hstop hG ha0 htx
  have := hfin
  refine rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation_of_null_compl (μ := vsf) hhi
    (fun t ht ↦ ?_) hΦ hLa hL4 hmix hϖ hw1 hw1M hsupp hψ hc₀ hcs hcsu htx hΦa hGa hGc hGm hρ hρx
    hGb hG0 hℓ₀0 hwc hℓ₀ hN hN1 hr hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ hN2 hν hνκ hd0 hd4
  rw [hRsf]
  exact hrep t fun i ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht i)).trans (by linarith)

end SeamBase

open Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: as
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_rowSupport`
(the stop density `Ystop`, `P`, `𝒞` abstract, the marks in `‖t_c‖ < t_x`, a parameter `κ ≤ 1`
with `2 M_1 ≤ κ` in place of `κ̄_1`, the one-cell error on a circle, the field premises asked at
every field of `[-π, π]³ × {χ_* = 1}`, also at those with `dirMean A ≠ 0`; the lattice of the
stop not tied to the lattice of the determinant part; `W`, `V_0` and the data of the fields
abstract functions of the field), whose statement this is with the stop identity `hstop` at
the antiperiodic base `aw(t) + A_χ`, `α_χ = π/q` (l.948–949), in place of the fine field
`aw(t)` itself.
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}` with the
small-field measure of the stop at the antiperiodic base and eq:interacting-mixed-logarithm
from the tree logarithm and the differentiated tree norms** (QED3.tex 31a47c5 l.19335–19345;
prop:interacting-complement l.19078–19084, l.19114–19119; prop:interacting-mixed-logarithm
l.18969–18989), a REDUCTION. PREMISES, named first: as that statement, with `hstop` at
`aw(t) + A_χ`. APPLICATION of
`exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_rowSupport` and of
`rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_terminalSmall'`. BINDER
ORDER and conclusion: as that statement.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it). -/
theorem exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_rowSupport
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ (s : Type w₁) [DecidableEq s] [Fintype s],
      ∀ (kt Nt : ℕ),
      ∀ [NeZero Nt],
      ∀ (κb : Type w₂),
      ∀ [Fintype κb],
      ∀ (bt : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      ∀ (q : ℝ),
      0 < q →
      ∀ (σ : Fin 3 → Matrix s s ℂ),
      (∀ μ, (σ μ).IsHermitian) →
      (∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) →
      ∀ (wt : Fin 4 → ℝ),
      (∀ i, 0 < wt i) →
      ∀ (ρs : ℝ),
      0 ≤ ρs →
      |ρs| < 1 →
      ∀ (M₀ mt εv : ℝ),
      (0 < M₀ - ρs / 2 * ∑ i, wt i) →
      ∀ (Fc : Type w₃),
      ∀ [NormedAddCommGroup Fc],
      ∀ [InnerProductSpace ℝ Fc],
      ∀ [FiniteDimensional ℝ Fc],
      ∀ [MeasurableSpace Fc],
      ∀ [BorelSpace Fc],
      ∀ (f : Fc →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize
        L Nt kt) i)) (Fin 3) 1)),
      (∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ :
        Fin 3 ↦ towerSize L Nt kt) i))) 1, ∑ c, u c * x.ofLp c = 0) →
      ∀ (lt : List (Fin 3)),
      lt.Nodup →
      2 + 1 < 2 + lt.length →
      (∀ μ ∈ lt, 2 ≤ towerSize L Nt kt) →
      ∀ (vt : ℝ),
      3 ≤ vt →
      ∀ (p₀ : ℕ),
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (C₀ : ℝ),
      1 ≤ C₀ →
      ∀ (pt : ℝ),
      1 ≤ pt →
      ∀ (Cext : Type w₄),
      ∀ (Ystop : (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ) → Cext → ℂ),
      ∀ (P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod
        Nt) (Fin 3) → ℝ),
      ∀ (𝒞 : (↥F → ℂ) → Cext),
      ∀ (aw : (↥F → ℂ) → LatticeLink (Fin 3 → ZMod (towerSize L Nt kt)) (Fin 3) → ℂ),
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ) → ℂ),
      ∀ (tx : ℝ),
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t
        : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) Nt pt, dirMean A
        = 0 → Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        wt ρs bt kt Nt (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ mt (aw t +
        chamberSeamField (towerSize L Nt kt) fun _ ↦ Real.pi / q) (towerCurlScale L (Fin 3) kt • (A
        + fun lt ↦ θ lt.dir / (q * towerCurlScale L (Fin 3) kt * Nt)))) →
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
          Real.pi), ∀ A ∈ terminalSmall (Fin 3) Nt pt, dirMean
        A = 0 → Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A))) →
      aw 0 = 0 →
      0 < tx →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ (ℓ₀ : ℂ → ℂ),
      ∀ (wc : ↥F → ℂ → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ) → ℂ),
      ∀ (ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      ∀ (dd : ℕ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bt kt Nt (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) *
        Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) kt * pt), fineWeight (ZMod.torusCast
        (towerSize L Nt kt)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) wt ρs εv q M₀ mt ((fun lt ↦
        ((towerTransversePotential (Fin 3) L kt Nt Fc lt + θ lt.dir / (q * (towerSize L Nt kt : ℕ))
        : ℝ) : ℂ)) + aw t) ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L Nt kt))).map
        (exactCurvatureSpace (Fin 3) (towerSize L Nt kt)).subtypeL)) / (∫ θ in Set.univ.pi fun _ :
        Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast
        (towerSize L Nt kt)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) wt ρs εv q M₀ mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L kt Nt Fc lt + θ lt.dir / (q * (towerSize L Nt kt : ℕ))
        : ℝ) : ℂ)) ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L Nt kt))).map
        (exactCurvatureSpace (Fin 3) (towerSize L Nt kt)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      DifferentiableOn ℂ Lc (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      weightedCoeffNorm rt (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ↥F ↦ 4), monomial β
        ((∑ n ∈ range (4 * Fintype.card ↥F + 1), ∑ vt : Fin n → ↥F, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Lc 0 (fun lt ↦ Pi.single (vt lt) 1)) * ∏ lt, X (vt lt)).coeff β)) ≤ ν ^
        Fintype.card ↥F →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt, ∀ c, DiffContOnCl ℂ (fun sκ ↦ wc c sκ x) (Metric.ball 0 R)) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖wc c z x‖ ≤ M₁) →
      ∀ (ψ : (↥F → ℝ) → ℝ),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ)) →
      ∀ (c₀ : ℝ),
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ sκ)) 0 →
      ∀ (cs : List ↥F),
      cs.Nodup →
      (∀ i, i ∈ cs) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx /
        2))) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) (tx /
        2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      0 < ρt →
      ρt < tx / 2 →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = ρt) → ‖Complex.exp (G t x)‖ ≤ Bt) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt, G 0 x = 0) →
      ℓ₀ 0 = 0 →
      (∀ c sκ x, wc c sκ x = G (Pi.single c sκ) x - ℓ₀ sκ) →
      DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)) →
      DiffContOnCl ℂ (fun sκ ↦ Complex.exp (ℓ₀ sκ)) (Metric.ball 0 (4 * rt)) →
      (∀ z ∈ Metric.sphere (0 : ℂ) (4 * rt), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2) →
      0 < rt →
      2 * rt ≤ R →
      2 * rt ≤ tx / 2 →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 ≤ sκ →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      0 ≤ ν →
      ν ≤ κ₁ ^ sκ →
      dd ≠ 0 →
      dd ≤ 4 →
      ∀ (D : (↥F → ℂ) → ℂ) (W V₀ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → (↥F
        → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx CV h_G pβ M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg]
        (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin
        3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf :
        ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) →
        ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod Nt) (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod Nt) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
        Nt) (Fin 3) → ℝ)) → Jg → Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3)
        → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) →
        Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → Pg →
        ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz :
        ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3
        → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → Zg → Pg → ℝ) (π' : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod Nt) (Fin 3) → ℝ)) → Zg → Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt)
        (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod Nt) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (DVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf :
        ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) →
        ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → ↥F →
        ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
        Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) → ↥F → ↥F →
        (↥F → ℂ) → Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j)) (A := fun
        j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j)) (fun j X ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (X.image (torusCoarse L
        (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅) (fun j c ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (connectionScale L (L ^
        j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (L ^
        m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr (siteCast
        (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦
        chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ 2 (W x -
        V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦
        1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ 2 (V₀ x)
        t ![Pi.single c 1, Pi.single c' 1]‖ ≤ ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf x c c'
        X t)‖) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G) (E x X u) ≤ eV ^ (1 / 4 - 7 *
        εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ s, bM.ExteriorAlgebra.repr (E x X t)
        s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr (Hf x t
        (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j, ‖bN.repr (Hf x t
        (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF / 4 * eX x X j)) * hLc) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ j, dJ x j j = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32
        * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ExteriorAlgebra.treeRootNorm bN h_G
        (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' • (ExteriorAlgebra.ι ℂ (bN j)
        * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^ (2 * εV)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X t =
        0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s,
        bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM x X)) ≤ KV * pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j',
        HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j') (A₁f x c
        (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j,
        HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c z) (bM i)) j)
        (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S,
        HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', Kc x (Function.update
        (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN
        j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
        (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ (ExteriorAlgebra ℂ Ng)
        (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X (Function.update (Function.update t c' w) c
        z)))) S) (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈
        univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈ Pz x
        c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤ dY x (pos x i k) (π' x j)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dXP x c X ≤ dY x (pos x i k) z
        + (M + 1)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dZ x z X ≤ dY x (pos x i k) z)
        →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X + dXP x c X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 2 * dZ x z X)) * Real.exp (-((κV -
        1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', HasDerivAt (fun w ↦
        A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j') (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr (Hf
        x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t (bM i)) j) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun w ↦
        bN.repr (gF x c (Function.update t c' w) (bM i)) j) (bN.repr (GF x c c' t (bM i)) j) (t c'))
        →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S) (bM.ExteriorAlgebra.repr (DEf x c
        X t) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt
        (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
        (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt (fun w ↦
        bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (bN.ExteriorAlgebra.repr (DDVf
        x c c' t) S) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c ∨ X ∉
        𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s,
        bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ z ∈ Metric.closedBall (t
        c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X
        (Function.update (Function.update t c' z) c w)) S) (bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
        (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈
        univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈ Pz
        x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
        ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 *
        εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp (-(γF * dY x (pos x i k) z)) *
        Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x
        i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dPX x c X ≤ dY x (pos x i k) z)
        →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c c'
        ≤ dY x z' z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX x c X + dPX x c' X + M * dM x X + 2 *
        M + 2) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c c') →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * dZ x z X)) * Real.exp (-((κV -
        1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 → j ∈ Jr₁ x
        c t) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c c' t j j' ≠
        0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y, (((Jr₁ x c t).filter fun j ↦ π' x
        j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y, (((Jr₂ x c c'
        t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY x y z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π'
        x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp (-(γF * dY x (π' x j) z)) *
        Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter (fun j ↦ π' x
        j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp (-(γF * dY x y z)) * Real.exp
        (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
        (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x
        c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY
        x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
        (-(γF * dY x z y')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x c', dsep ≤ dY x z z') →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt
        pt), AnalyticOnNhd ℂ (V₀ x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      tx / 2 ≤ τ → qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 → ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
    |ProbabilityTheory.centeredMixedDeriv dd c₀ cs ψ| ^ (1 / (Fintype.card ↥F : ℝ)) ≤
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_rowSupport hρ hρ1 L hL hL5
      hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, ?_⟩
  intro CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1 hr
    hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ s _ _ kt Nt
    _ κb _ bt q S_hq σ S_hσ S_hσσ wt S_hw ρs S_hρ0 S_hρ1 M₀ mt εv S_hM₀ Fc _ _ _ _ _ f S_hf lt S_hl
    S_hk S_hside vt S_hv p₀ S_h28 C₀ S_hC₀ pt S_hp Cext Ystop P 𝒞 aw G tx S_hstop S_hG S_ha0 S_htx Φ
    Rsf Lc ℓ₀ wc ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν dd S_hRsf S_hΦ S_hLa S_hL4 S_hw1 S_hw1M ψ S_hψ c₀ S_hc₀
    cs S_hcs S_hcsu S_hΦa S_hGa S_hGc S_hGm S_hρ S_hρx S_hGb S_hG0 S_hℓ₀0 S_hwc S_hℓ₀ S_hN S_hN1
    S_hr S_hrR S_hrx S_hκ0 S_hM₁ S_hκ1 S_hs0 S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W V₀ d αG
    ϑ₀ dsep qx CV h_G pβ M Kpol rs CW N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E
    DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc
    γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep hmixed hV₀DD B_hEan B_hE B_hsupp B_hleg B_hfix
    B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV
    B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG'
    B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z
    B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁
    B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hV₀ htxτ hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hpβ
    hN hCW hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol
    B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁
  have HM := H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη
    hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ ((Fin
    3 → ℝ) × (LatticeLink (Fin 3 → ZMod Nt) (Fin 3) → ℝ)) ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc
    (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) Nt pt) G D W V₀ d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs
    tx CW ϖ ϖp N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz
    Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD
    hrep hmixed hV₀DD B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c
    B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP
    B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD
    B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁
    B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hV₀
    S_htx htxτ hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hpβ hN hCW hϖ hϖp S_hN2 B__hsmall₁
    B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0
    B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁
  exact rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_seamStop_of_terminalSmall' hL
    (by omega) kt Nt bt S_hq S_hσ S_hσσ S_hw S_hρ0 S_hρ1 M₀ mt εv S_hM₀ f S_hf S_hl S_hk S_hside
    S_hv S_h28 S_hC₀ S_hp S_hstop S_hG S_ha0 S_htx S_hRsf S_hΦ S_hLa S_hL4 HM.1 HM.2 S_hw1 S_hw1M
    S_hψ S_hc₀ S_hcs S_hcsu S_hΦa S_hGa S_hGc S_hGm S_hρ S_hρx S_hGb S_hG0 S_hℓ₀0 S_hwc S_hℓ₀ S_hN
    S_hN1 S_hr S_hrR S_hrx S_hκ0 S_hM₁ S_hκ1 S_hs0 S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4

/-- WEAKER THAN THE PRINT, said first: as
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_rowSupport_of_markedField` (the stop
density `Ystop` and the map `P` abstract; the logarithm `𝒢`, the part `W`, the tuned mass, the
vacuum energy, the basis of the block kernel, the jet data and the data of the fields binders
with their premises; the bound of the mixed derivative of `V_0` and the analyticity of `V_0`
premises; the field premises asked also at the fields with `dirMean A ≠ 0`), whose statement
this is with the stop identity at the antiperiodic base of the marks `a(t) + A_χ`,
`α_χ = π/e_0` (l.948–949), the base of the stop identity of the chamber terminal density
(thm:term-density, eq:term-iterated-density l.14140–14148), in place of the field of the marks
`a(t)` itself.
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}` at the frame of
the determinant part with the stop at the antiperiodic base** (QED3.tex 31a47c5
l.19335–19345), a REDUCTION. PREMISES, named first: as that statement, with `hstop` at
`a(t) + A_χ`. APPLICATION of
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_rowSupport` at the frame
of the determinant part, with the discharges of that statement. BINDER ORDER and conclusion: as
that statement.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it). -/
theorem exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_markedField
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ (κb : Type w₂),
      ∀ [Fintype κb],
      ∀ (bt : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      0 < ej 0 →
      ρ < 1 →
      ∀ (mt εv : ℝ),
      0 < mj 0 →
      ∀ (vt : ℝ),
      3 ≤ vt →
      ∀ (p₀ : ℕ),
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (C₀ : ℝ),
      1 ≤ C₀ →
      ∀ (pt : ℝ),
      1 ≤ pt →
      ∀ (Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)
        → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
        ℂ) → ℂ),
      ∀ (P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3)
        → ℝ),
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      ∀ (tx : ℝ),
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt, dirMean A = 0 →
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bt k (L * (L ^ m * chamberFlowSide L m
        T K k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + chamberSeamField
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) k • (A + fun lt ↦ θ lt.dir / ((ej 0) * towerCurlScale L (Fin 3) k
        * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))))) →
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
          Real.pi), ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      0 < tx →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ (ℓ₀ : ℂ → ℂ),
      ∀ (wc : ↥F → ℂ → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      ∀ (ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      ∀ (dd : ℕ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bt k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) ∂((stdGaussian
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k))
        k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      DifferentiableOn ℂ Lc (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      weightedCoeffNorm rt (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ↥F ↦ 4), monomial β
        ((∑ n ∈ range (4 * Fintype.card ↥F + 1), ∑ vt : Fin n → ↥F, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Lc 0 (fun lt ↦ Pi.single (vt lt) 1)) * ∏ lt, X (vt lt)).coeff β)) ≤ ν ^
        Fintype.card ↥F →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ∀ c, DiffContOnCl ℂ (fun sκ ↦ wc c sκ x)
        (Metric.ball 0 R)) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖wc c z x‖ ≤
        M₁) →
      ∀ (ψ : (↥F → ℝ) → ℝ),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ)) →
      ∀ (c₀ : ℝ),
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ sκ)) 0 →
      ∀ (cs : List ↥F),
      cs.Nodup →
      (∀ i, i ∈ cs) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      0 < ρt →
      ρt < tx / 2 →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = ρt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, G 0 x = 0) →
      ℓ₀ 0 = 0 →
      (∀ c sκ x, wc c sκ x = G (Pi.single c sκ) x - ℓ₀ sκ) →
      DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)) →
      DiffContOnCl ℂ (fun sκ ↦ Complex.exp (ℓ₀ sκ)) (Metric.ball 0 (4 * rt)) →
      (∀ z ∈ Metric.sphere (0 : ℂ) (4 * rt), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2) →
      0 < rt →
      2 * rt ≤ R →
      2 * rt ≤ tx / 2 →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 ≤ sκ →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      0 ≤ ν →
      ν ≤ κ₁ ^ sκ →
      dd ≠ 0 →
      dd ≤ 4 →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G pβ M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j)) (A := fun
        j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j)) (fun j X ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (X.image (torusCoarse L
        (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅) (fun j c ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (connectionScale L (L ^
        j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (L ^
        m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr (siteCast
        (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦
        chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t
        + W x t - W x 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ‖iteratedFDeriv ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x
        X u))) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦
        1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ‖iteratedFDeriv ℂ 2 ((fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)))
        t ![Pi.single c 1, Pi.single c' 1]‖ ≤ ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf x c c'
        X t)‖) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
        bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦
        Metric.closedBall (0 : ℂ) tx), ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G)
        (E x X u) ≤ eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        s, bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∀ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF /
        4 * eX x X j)) * hLc) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ j, dJ x j j = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x
        X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x
        t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV
        ^ (2 * εV)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X t = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x
        X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM
        x X)) ≤ KV * pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update
        (Function.update t c' w) c z) j j') (A₁f x c (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update
        (Function.update t c' w) c z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i))
        j) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j',
        Kc x (Function.update (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) *
        ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update
        (Function.update t c' w) c z)) (E x X (Function.update (Function.update t c' w) c z)) -
        algebraMap ℂ (ExteriorAlgebra ℂ Ng) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X
        (Function.update (Function.update t c' w) c z)))) S) (bN.ExteriorAlgebra.repr (DVf x c
        (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤
        dY x (pos x i k) (π' x j)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dXP x c X ≤ dY x (pos x i k) z + (M + 1)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dZ x z X ≤ dY x (pos x i k) z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X
        + dXP x c X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 2 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j
        j') (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        i j, HasDerivAt (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t
        (bM i)) j) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
        (bN.repr (GF x c c' t (bM i)) j) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' w)) S) (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ S, HasDerivAt (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c'
        w)) S) (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X)
        →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' z)) S) (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
        (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp
        (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y'))
        + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF *
        dY x z y')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dPX x c X ≤ dY x (pos x i k) z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x
        c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c c' ≤ dY x z' z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX
        x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX
        x c X + dPX x c' X + M * dM x X + 2 * M + 2) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c
        c') →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 4 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j j', A₁f x c t j j' ≠ 0 → j ∈ Jr₁ x c t) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', A₂f x c c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        y, (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ y, (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY
        x y z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j' y, ∑ j ∈ univ.filter (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 *
        εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
        (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) *
        Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x
        c', dsep ≤ dY x z z') →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦
        Metric.ball (0 : ℂ) tx)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), AnalyticOnNhd ℂ ((fun u ↦ ∑ X ∈ 𝒳 x,
        ExteriorAlgebra.algebraMapInv (E x X u))) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx))
        →
      tx / 2 ≤ τ → qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 → ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
    |ProbabilityTheory.centeredMixedDeriv dd c₀ cs ψ| ^ (1 / (Fintype.card ↥F : ℝ)) ≤
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_rowSupport hρ
      hρ1 L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, ?_⟩
  intro CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1 hr
    hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ κb _ bt S_hq
    S_hρ1 mt εv S_hM₀ vt S_hv p₀ S_h28 C₀ S_hC₀ pt S_hp Ystop P G tx S_hstop S_hG S_htx Φ Rsf Lc ℓ₀
    wc ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν dd S_hRsf S_hΦ S_hLa S_hL4 S_hw1 S_hw1M ψ S_hψ c₀ S_hc₀ cs S_hcs
    S_hcsu S_hΦa S_hGa S_hGc S_hGm S_hρ S_hρx S_hGb S_hG0 S_hℓ₀0 S_hwc S_hℓ₀ S_hN S_hN1 S_hr S_hrR
    S_hrx S_hκ0 S_hM₁ S_hκ1 S_hs0 S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W d αG ϑ₀ dsep qx CV
    h_G pβ M Kpol rs CW N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc
    supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV
    εV KV αV CH sF εc εc' C₁ hD hrep hmixed hV₀DD B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX
    B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri
    B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE
    B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0
    B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁
    B_hrow₂ B_hsepQ B_hQc hW hV₀ htxτ hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hpβ hN hCW
    hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS
    B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁
  have hN2 : 2 ≤ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : 1 ≤ L ^ m * chamberFlowSide L m T K k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h3 := Nat.mul_le_mul h1 (Nat.mul_le_mul (le_refl L) h2)
    rw [one_mul, mul_one] at h3
    rw [towerSize_eq]
    exact le_trans (by omega) h3
  obtain ⟨⟨V, hV⟩, hpH, hpC, hw, -, -, -, -, hl, hk, hside⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) k (L * (L ^ m * chamberFlowSide L m T K k)) hN2
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1
    hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ (Fin 2) k
    (L * (L ^ m * chamberFlowSide L m T K k)) κb bt (ej 0) S_hq pauli hpH hpC (![6, 6 * √2, 6 * √2,
    6] : Fin 4 → ℝ) hw ρ hρ.le (abs_lt.2 ⟨by linarith only [hρ], S_hρ1⟩) (ρ / 2 * ∑ i, (![6, 6 * √2,
    6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt εv (by linarith only [S_hM₀]) ↥V V.subtypeₗᵢ hV [0, 1] hl
    hk hside vt S_hv p₀ S_h28 C₀ S_hC₀ pt S_hp (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
    chamberFlowSide L m T K k)))) (Fin 3) → ℂ) Ystop P (fun t l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) (fun
    t l ↦ ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L (L * (L ^ m *
    chamberFlowSide L m T K k)) k) η (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l)
    : ℝ) : ℂ)) G tx S_hstop S_hG (by funext l; simp) S_htx Φ Rsf Lc ℓ₀ wc ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν
    dd S_hRsf S_hΦ S_hLa S_hL4 S_hw1 S_hw1M ψ S_hψ c₀ S_hc₀ cs S_hcs S_hcsu S_hΦa S_hGa S_hGc S_hGm
    S_hρ S_hρx S_hGb S_hG0 S_hℓ₀0 S_hwc S_hℓ₀ S_hN S_hN1 S_hr S_hrR S_hrx S_hκ0 S_hM₁ S_hκ1 S_hs0
    S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W (fun x u ↦ ∑ X ∈ 𝒳 x,
    ExteriorAlgebra.algebraMapInv (E x X u)) d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs CW N Mg Ng Ig Jg Pg
    Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf
    DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep hmixed hV₀DD B_hEan B_hE
    B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet
    B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD
    B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj'
    B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁
    B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hV₀ htxτ hq hsep hαG hϑ₀ hCV hκ2
    hϑL h3 hM hKpol hrs hdsep hpβ hN hCW hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV
    B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0
    B_hεc' B_hC₁ B_hCK₁

/-- WEAKER THAN THE PRINT, said first: as
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_markedField_of_scalarPart` (the stop
density `Ystop` and the map `P` abstract; `𝒢`, `W`, the tuned mass, the vacuum energy, the
basis of the block kernel, the jet data and the data of the fields binders with their premises;
the field premises asked also at the fields with `dirMean A ≠ 0`), whose statement this is with
the stop identity at the antiperiodic base of the marks `a(t) + A_χ`, `α_χ = π/e_0`
(l.948–949), in place of the field of the marks `a(t)` itself.
**thm:interacting-reference-error, eq:interacting-Theta-bound at the frame of the determinant
part with the stop at the antiperiodic base and the derivatives of `V_0` proved** (QED3.tex
31a47c5 l.19335–19345), a REDUCTION. PREMISES, named first: those of
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_markedField` but the
two on `V_0`. DISCHARGED: the analyticity of `V_0(x, ·) = ∑_X E^a_{00}(X; ·)` (l.18508) and the
bound of its mixed second derivative at distinct cells, as in
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_markedField_of_scalarPart`. BINDER
ORDER and conclusion: as that statement.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it). -/
theorem exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_scalarPart
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ (κb : Type w₂),
      ∀ [Fintype κb],
      ∀ (bt : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      0 < ej 0 →
      ρ < 1 →
      ∀ (mt εv : ℝ),
      0 < mj 0 →
      ∀ (vt : ℝ),
      3 ≤ vt →
      ∀ (p₀ : ℕ),
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (C₀ : ℝ),
      1 ≤ C₀ →
      ∀ (pt : ℝ),
      1 ≤ pt →
      ∀ (Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)
        → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
        ℂ) → ℂ),
      ∀ (P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3)
        → ℝ),
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      ∀ (tx : ℝ),
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt, dirMean A = 0 →
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bt k (L * (L ^ m * chamberFlowSide L m
        T K k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + chamberSeamField
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) k • (A + fun lt ↦ θ lt.dir / ((ej 0) * towerCurlScale L (Fin 3) k
        * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))))) →
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
          Real.pi), ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      0 < tx →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ (ℓ₀ : ℂ → ℂ),
      ∀ (wc : ↥F → ℂ → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      ∀ (ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      ∀ (dd : ℕ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bt k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) ∂((stdGaussian
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k))
        k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      DifferentiableOn ℂ Lc (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      weightedCoeffNorm rt (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ↥F ↦ 4), monomial β
        ((∑ n ∈ range (4 * Fintype.card ↥F + 1), ∑ vt : Fin n → ↥F, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Lc 0 (fun lt ↦ Pi.single (vt lt) 1)) * ∏ lt, X (vt lt)).coeff β)) ≤ ν ^
        Fintype.card ↥F →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ∀ c, DiffContOnCl ℂ (fun sκ ↦ wc c sκ x)
        (Metric.ball 0 R)) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖wc c z x‖ ≤
        M₁) →
      ∀ (ψ : (↥F → ℝ) → ℝ),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ)) →
      ∀ (c₀ : ℝ),
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ sκ)) 0 →
      ∀ (cs : List ↥F),
      cs.Nodup →
      (∀ i, i ∈ cs) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      0 < ρt →
      ρt < tx / 2 →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = ρt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt, G 0 x = 0) →
      ℓ₀ 0 = 0 →
      (∀ c sκ x, wc c sκ x = G (Pi.single c sκ) x - ℓ₀ sκ) →
      DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)) →
      DiffContOnCl ℂ (fun sκ ↦ Complex.exp (ℓ₀ sκ)) (Metric.ball 0 (4 * rt)) →
      (∀ z ∈ Metric.sphere (0 : ℂ) (4 * rt), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2) →
      0 < rt →
      2 * rt ≤ R →
      2 * rt ≤ tx / 2 →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 ≤ sκ →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      0 ≤ ν →
      ν ≤ κ₁ ^ sκ →
      dd ≠ 0 →
      dd ≤ 4 →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G pβ M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j)) (A := fun
        j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j)) (fun j X ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (X.image (torusCoarse L
        (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅) (fun j c ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (connectionScale L (L ^
        j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (L ^
        m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr (siteCast
        (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦
        chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t
        + W x t - W x 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ‖iteratedFDeriv ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x
        X u))) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦
        1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
        bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦
        Metric.closedBall (0 : ℂ) tx), ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G)
        (E x X u) ≤ eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        s, bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∀ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF /
        4 * eX x X j)) * hLc) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ j, dJ x j j = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x
        X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x
        t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV
        ^ (2 * εV)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X t = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x
        X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM
        x X)) ≤ KV * pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update
        (Function.update t c' w) c z) j j') (A₁f x c (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update
        (Function.update t c' w) c z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i))
        j) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j',
        Kc x (Function.update (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) *
        ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update
        (Function.update t c' w) c z)) (E x X (Function.update (Function.update t c' w) c z)) -
        algebraMap ℂ (ExteriorAlgebra ℂ Ng) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X
        (Function.update (Function.update t c' w) c z)))) S) (bN.ExteriorAlgebra.repr (DVf x c
        (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤
        dY x (pos x i k) (π' x j)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dXP x c X ≤ dY x (pos x i k) z + (M + 1)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dZ x z X ≤ dY x (pos x i k) z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X
        + dXP x c X + eX x X j) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 2 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j
        j') (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        i j, HasDerivAt (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t
        (bM i)) j) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
        (bN.repr (GF x c c' t (bM i)) j) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' w)) S) (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ S, HasDerivAt (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c'
        w)) S) (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X)
        →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' z)) S) (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
        (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp
        (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y'))
        + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF *
        dY x z y')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dPX x c X ≤ dY x (pos x i k) z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x
        c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c c' ≤ dY x z' z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX
        x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX
        x c X + dPX x c' X + M * dM x X + 2 * M + 2) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c
        c') →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 4 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j j', A₁f x c t j j' ≠ 0 → j ∈ Jr₁ x c t) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', A₂f x c c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        y, (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ y, (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY
        x y z) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j' y, ∑ j ∈ univ.filter (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 *
        εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
        (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) *
        Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x
        c', dsep ≤ dY x z z') →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) (L *
        (L ^ m * chamberFlowSide L m T K k)) pt), AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦
        Metric.ball (0 : ℂ) tx)) →
      tx / 2 ≤ τ → qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 → ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
    |ProbabilityTheory.centeredMixedDeriv dd c₀ cs ψ| ^ (1 / (Fintype.card ↥F : ℝ)) ≤
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_markedField hρ hρ1
      L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, ?_⟩
  intro CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1 hr
    hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ κb _ bt S_hq
    S_hρ1 mt εv S_hM₀ vt S_hv p₀ S_h28 C₀ S_hC₀ pt S_hp Ystop P G tx S_hstop S_hG S_htx Φ Rsf Lc ℓ₀
    wc ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν dd S_hRsf S_hΦ S_hLa S_hL4 S_hw1 S_hw1M ψ S_hψ c₀ S_hc₀ cs S_hcs
    S_hcsu S_hΦa S_hGa S_hGc S_hGm S_hρ S_hρx S_hGb S_hG0 S_hℓ₀0 S_hwc S_hℓ₀ S_hN S_hN1 S_hr S_hrR
    S_hrx S_hκ0 S_hM₁ S_hκ1 S_hs0 S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W d αG ϑ₀ dsep qx CV
    h_G pβ M Kpol rs CW N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc
    supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV
    εV KV αV CH sF εc εc' C₁ hD hrep hmixed B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX
    B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri
    B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE
    B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0
    B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁
    B_hrow₂ B_hsepQ B_hQc hW htxτ hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hpβ hN hCW hϖ
    hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS
    B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁
  have hV₀ : (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin
      3) (L * (L ^ m * chamberFlowSide L m T K k)) pt), AnalyticOnNhd ℂ ((fun u ↦ ∑ X ∈ 𝒳 x,
      ExteriorAlgebra.algebraMapInv (E x X u))) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx))
      := by
    intro x hx
    have hd : DifferentiableOn ℂ (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))
        (Set.univ.pi fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx) :=
      DifferentiableOn.fun_sum (u := 𝒳 x) fun X hX ↦ (B_hEan x hx X hX ∅).congr fun u _ ↦
        (ExteriorAlgebra.repr_empty_eq_algebraMapInv bM (E x X u)).symm
    exact DifferentiableOn.analyticOnNhd_of_finiteDimensional
      (hd.mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall))
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball)
  have hV₀DD : (∀ x ∈ ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall
      (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt), ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀
      b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ 2 ((fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E
      x X u))) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf
      x c c' X t)‖) := by
    intro x hx c c' hcc t ht
    have hmem : t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx :=
      Set.mem_univ_pi.2 fun b ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [ht b, S_htx]
    refine le_of_eq (congrArg norm ?_)
    refine (hV₀ x hx t hmem).iteratedFDeriv_two_single_eq_of_hasDerivAt
      (g := fun y ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DEf x c X y)) hcc ?_ ?_
    · filter_upwards [Metric.closedBall_mem_nhds (t c') (half_pos S_htx)] with z hz
      simpa only [ExteriorAlgebra.repr_empty_eq_algebraMapInv] using
        HasDerivAt.fun_sum (u := 𝒳 x) fun X hX ↦ B_hDEb x hx c c' hcc t ht z hz X hX ∅
    · simpa only [ExteriorAlgebra.repr_empty_eq_algebraMapInv] using
        HasDerivAt.fun_sum (u := 𝒳 x) fun X hX ↦ B_hDDE x hx c c' hcc t ht X hX ∅
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1
    hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ κb bt
    S_hq S_hρ1 mt εv S_hM₀ vt S_hv p₀ S_h28 C₀ S_hC₀ pt S_hp Ystop P G tx S_hstop S_hG S_htx Φ Rsf
    Lc ℓ₀ wc ρt Bt rt R M₁ κ₁ sκ ϖ ϖp ν dd S_hRsf S_hΦ S_hLa S_hL4 S_hw1 S_hw1M ψ S_hψ c₀ S_hc₀ cs
    S_hcs S_hcsu S_hΦa S_hGa S_hGc S_hGm S_hρ S_hρx S_hGb S_hG0 S_hℓ₀0 S_hwc S_hℓ₀ S_hN S_hN1 S_hr
    S_hrR S_hrx S_hκ0 S_hM₁ S_hκ1 S_hs0 S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W d αG ϑ₀ dsep
    qx CV h_G pβ M Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM
    dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc
    εc' C₁ hD hrep hmixed hV₀DD B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol
    B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX
    B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD
    B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep
    B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc
    hW hV₀ htxτ hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hpβ hN hCW hϖ hϖp B__hsmall₁
    B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0
    B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁

end AbelianGauge
