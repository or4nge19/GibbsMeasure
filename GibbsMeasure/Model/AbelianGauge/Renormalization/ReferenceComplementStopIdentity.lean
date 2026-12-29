/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldComplementMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementEntire
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasureAnyMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree

/-!
# The normalized complement at a stop given by its stop identity

QED3.tex 31a47c5 prop:interacting-complement (l.19067–19090, proof l.19092–19262) at a stop whose
trajectory data are binders: the stop density `Y_*`, the field map `P`, the marked connection
`𝒞`, the tuned mass `m_t` and the vacuum energy `ε^v` are abstract, and the only fact read about
the trajectory is the stop identity at the antiperiodic base (thm:term-density l.14140–14152 at
the marks, eq:interacting-terminal-ratio l.18095–18098), in the form of the premise `hstop` of
`exists_smallFieldMeasure_representation_of_seamStop'`. This is the complement step of the
reference roots with the trajectory objects as binders:
`exists_chargeCeiling_analyticOnNhd_complement_and_jet_le_of_seam_flowStop` is its instance at the
tuned flow, whose stop identity is
`exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks`.

* `analyticOnNhd_complement_and_jet_le_of_stopIdentity`

## References

* QED3.tex 31a47c5: l.14140–14152, l.17154–17159, l.18095–18098, l.19052–19262.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial SimpleGraph EuclideanSpace
open scoped ComplexOrder ContDiff Topology

namespace AbelianGauge

open Extraction Polymer

/-- REDUCTION, premises first: `hstop`, the stop identity at the antiperiodic base for the
abstract stop density `Y_*` at the marked connection `𝒞(t)`: one nonzero factor `c(θ, A)` times
the iterated box density at `a(t) + A_χ`, `α_χ = π/q`, with the tuned mass `m_t` and the vacuum
energy `ε^v` as binders (thm:term-density l.14140–14152; the form of the conclusion of
`exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks` at the tuned
flow); `hG`, the logarithm `𝒢` of the terminal ratio (prop:interacting-factor l.18094–18106);
`hℓ`, `hw`, `hmix`, `𝒢(0; ·) = 0` and `B_0 ≤ 1/4`, as in
`exists_chargeCeiling_analyticOnNhd_complement_and_jet_le_of_seam_flowStop`. WEAKER THAN THE
PRINT, said next: everything said there but the flow (here any trajectory whose stop identity
holds: the tower data `k`, `N` with `2 ≤ L^k N`, the charge `q > 0` and the mass `M₀` with
`M₀ > (ρ/2) ∑ w` are binders); no datum is exhibited at which the premises hold together.
**The normalized complement is entire and its fourth jet is small, at a stop given by its stop
identity** (QED3.tex 31a47c5 prop:interacting-complement l.19085–19089, proof l.19157–19262):
`L(t) = ν̄^{a(t)}(F_N \ 𝔊) / ν̄(F_N)` is analytic on `ℂ^F`, and the truncation of its Taylor
polynomial of order `4 N_*` to exponents at most four in every mark has coefficient norm at
radius `t_x/4` at most `λ_L^{N_*}`. Proof: `exists_smallFieldMeasure_representation_of_seamStop'`
(the small-field measure and its representation from `hstop` and `hG`),
`norm_integral_cexp_le_two_of_components` (the small-field part is at most two),
`analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks` and
`weightedCoeffNorm_complementJet_le_pow_of_towerGood_cells`.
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
theorem analyticOnNhd_complement_and_jet_le_of_stopIdentity {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) {L : ℕ} [NeZero L] (hL : Odd L) (hL2 : 2 ≤ L) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN2 : 2 ≤ towerSize L N k) {q M₀ mt εv : ℝ} (hq : 0 < q)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
    {pc : ℕ} (hpc : towerSize L N k = L * pc) {η e B rβ : ℝ}
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {wl : ProbeLattice}
    {F : Finset (Fin 3 → ℕ)} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hrβ : 0 ≤ rβ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ rβ + 2 →
      ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8)
    (hF : ∀ u ∈ F, ∀ μ, u μ < 2 * L) {vt : ℝ} (hv3 : 3 ≤ vt) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * vt ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {pt : ℝ} (hpt1 : 1 ≤ pt)
    {tx : ℝ} (htx : 0 < tx) {Cext : Type*}
    {Ystop : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Cext → ℂ}
    {P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ} {𝒞 : (↥F → ℂ) → Cext}
    (hstop : ∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ,
        ∀ A ∈ terminalSmall (Fin 3) N pt, dirMean A = 0 →
          Ystop (P θ A) (𝒞 t) = c θ A * towerFineDensity L
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ bE k N
            (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q M₀ mt
            ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦ ∑ u : ↥F,
                t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm pc η (latticePoint η wl) β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
              chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q)
            (towerCurlScale L (Fin 3) k •
              (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
    {G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ}
    (hG : ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
        Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) N pt, dirMean A = 0 →
        Ystop (P θ A) (𝒞 t) = Ystop (P θ A) (𝒞 0) * Complex.exp (G t (θ, A)))
    {ℓ₀ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ↥F → ℂ → ℂ}
    {B₀ ϖp κ s t₂ D rad lamL : ℝ}
    (hℓ : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N pt,
      ∀ u, ∀ y : ℂ, ‖y‖ ≤ t₂ → ‖ℓ₀ x u y‖ ≤ B₀ * ‖y‖ ^ 2 / tx ^ 2)
    (hw : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N pt,
      ∀ u, ∀ y : ℂ, ‖y‖ ≤ t₂ → ‖G (Pi.single u y) x - ℓ₀ x u y‖ ≤ 3 / 8 * ‖y‖ / tx)
    (hmix : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N pt,
      ∀ T' : Finset ↥F, 2 ≤ T'.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
        ‖Function.variableSetComponent (fun t ↦ G t x) T' t‖ ≤ ϖp)
    (hG0 : ∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N pt, G 0 x = 0)
    (hB₀ : B₀ ≤ 1 / 4) (hs0 : 0 < s) (hs1 : s < 1) (hκ : 0 ≤ κ)
    (hsep : 2 * ϖp ≤ κ ^ Fintype.card ↥F) (hNκ : (Fintype.card ↥F : ℝ) * κ ^ (1 - s) ≤ 1 / 2)
    (ht₂ : 0 < t₂) (h8 : 8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx) (hN : 1 ≤ Fintype.card ↥F)
    (htN : (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2)
    (htD : 4 * (Fintype.card ↥F : ℝ) * D * t₂ ^ 2 ≤ e ^ 2)
    (hD : 48 * B ^ 2 * (2 * rβ + 4) ^ 3 ≤ D)
    (hϖ₀ : 18 * (N : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
      6 * (N : ℝ) ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4)
    (hrad : rad = tx / 4)
    (hlamL : lamL = ((√(18 * (N : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (D / 2)) ^
          (1 / 3 : ℝ) * (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
        (2 * Fintype.card ↥F * rad / t₂) ^ 4) :
    let Lc : (↥F → ℂ) → ℂ := fun t ↦
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
        ((2 * Real.pi) ^ 3)⁻¹ • ∫ Fc in (towerGood (Fin 3) L bE k N
            (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * pt))ᶜ,
          fineWeight (ZMod.torusCast (towerSize L N k)) chamberGamma
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv q M₀ mt
            ((fun lt ↦ ((towerTransversePotential (Fin 3) L k N Fc lt +
                θ lt.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦ ∑ u : ↥F,
                t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm pc η (latticePoint η wl) β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
        ((2 * Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L N k)) chamberGamma
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv q M₀ mt
            (fun lt ↦ ((towerTransversePotential (Fin 3) L k N Fc lt +
              θ lt.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))
    AnalyticOnNhd ℂ Lc Set.univ ∧
      weightedCoeffNorm rad (∑ ξ ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ↥F ↦ 4),
        monomial ξ ((∑ n ∈ range (4 * Fintype.card ↥F + 1), ∑ vv : Fin n → ↥F,
          C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n Lc 0 (fun lt ↦ Pi.single (vv lt) 1)) *
            ∏ lt, X (vv lt)).coeff ξ)) ≤ lamL ^ Fintype.card ↥F := by
  intro Lc
  have hρa : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hV := (partitionFreeBound_hypotheses_witness (L := L) k N hN2).1
  have hl : ([0, 1] : List (Fin 3)).Nodup := by decide
  have hk : 2 + 1 < 2 + ([0, 1] : List (Fin 3)).length := by decide
  have hside : ∀ μ ∈ ([0, 1] : List (Fin 3)), 2 ≤ towerSize L N k := fun _ _ ↦ hN2
  have HV := exists_smallFieldMeasure_representation_of_seamStop' (Ystop := Ystop) (P := P)
    (𝒞 := 𝒞)
    (a := fun (t : ↥F → ℂ) (l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm pc η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) :
          ℂ))
    (G := G) (tx := tx) hL hL2 k N bE hq isHermitian_pauli pauli_mul_add_pauli_mul
    standardWeights_pos hρ.le hρa M₀ mt εv hM₀ hV.choose.subtypeₗᵢ hV.choose_spec hl hk hside hv3
    h28 hC₀ hpt1 hstop hG (by funext l; simp) htx
  have hfin := HV.choose_spec.1
  have hnull := HV.choose_spec.2.1
  have hhi := HV.choose_spec.2.2.2.2.1
  have hrep := HV.choose_spec.2.2.2.2.2
  have h81 : (1 : ℝ) < 8 * (Fintype.card ↥F : ℝ) := by
    have hc1 : (1 : ℝ) ≤ Fintype.card ↥F := by exact_mod_cast hN
    linarith only [hc1]
  have htt : t₂ < tx := (lt_mul_of_one_lt_left ht₂ h81).trans_le h8
  have hS : MeasurableSet (towerGood (Fin 3) L bE k N
      (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
      (towerCurlScale L (Fin 3) k * pt))ᶜ :=
    (isClosed_towerGood bE k _ _ _).measurableSet.compl
  refine ⟨?_, ?_⟩
  · exact analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks hL k N hq isHermitian_pauli
      (fun i ↦ (standardWeights_pos i).le) hρ.le M₀ mt εv hM₀ hV.choose.subtypeₗᵢ hV.choose_spec hS
      (fun (u : F) l ↦ e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm pc η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l))
  · refine weightedCoeffNorm_complementJet_le_pow_of_towerGood_cells hL hL2 k N bE hq
      isHermitian_pauli pauli_mul_add_pauli_mul standardWeights_pos hρ.le hρa M₀ mt εv hM₀
      hV.choose.subtypeₗᵢ hV.choose_spec hl hk hside hv3 h28 hC₀ hpt1 hpc hη hη1 he hrβ hβ hβz hB₂
      wl hadm F hF hD htN htD (fun t ht ↦ ?_) hϖ₀ hN hrad ht₂ h8 hlamL
    have heq : ∀ (â : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) l,
        ∑ u ∈ F, t u * (â u l : ℂ) = ∑ u : ↥F, t u * (â u l : ℂ) :=
      fun â l ↦ (Finset.sum_coe_sort F fun u ↦ t u * (â u l : ℂ)).symm
    rw [funext (heq fun u l ↦ e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
      (referenceCellForm pc η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l))]
    exact (congrArg (‖·‖) (hrep (fun u ↦ t u) fun i ↦ (ht i).trans htt)).trans_le
      (norm_integral_cexp_le_two_of_components HV.choose hhi hnull hℓ hw hmix hG0 hB₀ htx ht₂.le
        le_rfl hN hs0 hs1 hκ hsep hNκ h8 (fun u ↦ t u) fun u ↦ (ht u).le)

end AbelianGauge

/-- info:
'AbelianGauge.analyticOnNhd_complement_and_jet_le_of_stopIdentity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_complement_and_jet_le_of_stopIdentity
