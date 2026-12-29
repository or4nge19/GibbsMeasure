/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Model.ChamberDirac.DeterminantGauge
public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbationVolume
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourLocality
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The small-field gain of the determinant at the connection level

The small-field core of FBM1 Proposition 6.2 (`prop:determinant-small-field-gain`) on the
chamber operator, on a disc of complex connections near gauge-equivalent real data: the local
determinant term `Ẽ(Z, A)` as a function of a complex connection `A` (`localDeterminantC`: the
link field `e^{i q A}` and the block maps of FBM1's phases `e^{i q τ_k A}`, `expLinkC`, `expPhaseC`,
`nestedPhaseMap`)
and its symmetrized term `E^d(Z, A)` (`symmetrizedTerm`) obey

  `|E^d(Z, B + 𝒞) - E^d(Z, 𝒞)| ≤ 8 ε^{1/4} 2π ℓ₁⁻¹ b² q #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`

whenever the disc `t ↦ t B + 𝒞`, `|t| < e^{-1/4}/4`, lies in a domain of connections closed under
`A ↦ -A`, `A ↦ Ā` on which the data are within the distances of
`exists_localDeterminant_blockedPropagatorC` of real data
(`exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le`): `f(t) = E^d(Z, t B + 𝒞)` is
holomorphic on the disc and bounded by the activity bound of Proposition 6.1 along the four
curves `±(t B + 𝒞)`, `±(t B̄ + 𝒞̄)` (`norm_symmetrizedTerm_add_sub_le_of_bound`). FBM1's
exponential form in the polymer size is the arithmetic transfer `le_exp_neg_of_card_rows`: with
`r = e^{κ+1}`, at most `R₀` rows per walk cube (`#rows(Z) ≤ R₀ #Z`) and a size `d ≤ #Z - 1`
(for the size `d_M` of a wall-connected polymer of cubes this is
`AbelianGauge.Polymer.size_le_card_sub_one`), the bound is at most
`8 ε^{1/4} (2π ℓ₁⁻¹ b² q R₀ 2^(n+4) e^{(κ+1) K_c} C ℓ₁ / b) e^{-κ d}`; the large-`d_M` case of FBM1
(the two terms bounded separately) is `norm_sub_le_eight_mul_rpow_quarter_mul_exp`.

FBM1 states Proposition 6.2 for `𝒜 ∈ R̃_k`, `𝒞 ∈ 𝔛_k` and `X ∈ 𝒫_k` under
eq:determinant-gain-conditions. Its reduction to the disc used here (the local real gauge `λ` with
`‖A₀ - dλ‖ ≤ 2 s_W ‖dA₀‖` on a non-wrapping box `W`, which puts the link field within `ε₁` of
gauge-equivalent real data link by link and the penalty pieces within `v₂`, and the split at
`d_M > v_k / 4`) is not formalized: the domain `𝒟` and its distances are hypotheses of
`exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le`, and the model-level statement on
`R̃_k × 𝔛_k` is owed.

FBM1 Proposition 6.1, analyticity and the activity bound on a domain:
`exists_analyticOnNhd_localDeterminantC`. On an open set `𝒟` of complex connections within the
distances of `exists_localDeterminant_blockedPropagatorC` of real data, `Ẽ(Z, ·)` is bounded by
the activity bound and holomorphic on every complex line through `𝒟` (the proposition along the
curves `t ↦ A + t v`), hence analytic on `𝒟` (Osgood's lemma for locally bounded maps,
`analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`); on `𝒟` closed under `A ↦ -A`,
`A ↦ Ā`, so is `E^d(Z, ·)`; `E^d` is analytic wherever `Ẽ` is analytic at `±A`, `±Ā`
(`analyticAt_symmetrizedTerm`). On FBM1's domain `G̃_k` at FBM1's objects and parameters:
`exists_chargeCeiling_analyticAt_localDeterminantC` and, for `E^d` at FBM1's polymers,
`exists_chargeCeiling_norm_localDeterminantC_le_exp_size` (`LocalDeterminantDomain`, through the
local gauges of `IsLocallyGaugeBounded.exists_abs_sub_gradient_le`).

FBM1 Proposition 6.1, gauge invariance: `localDeterminantC_gauge` and
`symmetrizedTerm_localDeterminantC_gauge` give `Ẽ(Z, A - dλ) = Ẽ(Z, A)` and
`E^d(Z, A - dλ) = E^d(Z, A)` for every real `λ` and every complex `A` (the gauge acts on the whole
torus) when the coarse projection `P` does not move; `localDeterminantC_gauge_conj` when it moves
with the gauge by the coarse diagonal `e^{i q λ(ctr ·)}`, as FBM1's `L`-block projection with
transported phases does (at FBM1's objects: `localDeterminantC_coarseTransportMap_gauge`,
`symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge`, `LocalDeterminantDomain`).
Locality ("depending only on bonds meeting `X`"): `localDeterminantC_congr`, `Ẽ(Z, ·)`
reads the link field and the phases `τ_k A` only on the enlarged cubes `W_k` of the corners with
`X'_k ⊆ Z` (from `blockedPropagatorC_congr` and `localDeterminant_congr`). The local form:
`localDeterminantC_gauge_of_near`, `A' = A - dλ` only on a set of links containing those based in
the `L`-blocks meeting the `W_k`, for odd `L` and `L`-blocks containing the blocks of side `L^k`
read by `τ_k` (`hβk`, `norm_nestedPhaseMap_le_of_blockIndex`); on lattice links
(`LatticeLink ≃ CubicalCell _ _ 1`, `LatticeGauge.Abelian.gradient_equivCubicalCell_symm`) this is
`localDeterminantC_comp_gauge_of_near`, the hypothesis `hf` of
`AbelianGauge.Extraction.isGaugeCovariant_determinantShift_symmetrizedTerm` at
`f Z a = Ẽ(Z, a ∘ equivCubicalCell⁻¹)` for any `near Z` containing those links. At the carrier's
walk supports `X'_k = cubeNeighbours k`, aligned `L`-blocks of side `L ℓ₁ ∣ s` and
`near Z = {l | cubeIndex s K l.site ∈ Z}` the hypothesis on `near` is discharged
(`cubeIndex_eq_of_block_eq`, `localDeterminantC_comp_gauge_of_cubeIndex`). The
geometric hypotheses are those of `submatrix_blockedPropagatorC_eq_of_chart` (FBM1's `4 L ℓ₁ < s`)
and the sup range `L ℓ₁` of the penalty pieces (witness:
`torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero` at `P = P_L`).

Also here (homes of inputs): `analyticAt_of_forall_eq_comp_linearEquiv` (analyticity along a linear
change of variables).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Propositions 6.1 and 6.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Metric Complex
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's local determinant term `Ẽ(Z, A)` at a complex connection** `A`: the term of the
polymer propagator `S_y(Z)` of the blocked operator of the link field `e^{i q A}`, with the block
maps `𝒬(A)`, `𝒬♯(A)` of FBM1's phases `e^{i q τ_k A}` (`nestedPhaseMap p L k lift`: the sums of
the six-path averages `τ A` along the nested block centres up to the blocks of side `L^k`) and the
local operators `F_y(A^W)` of the fold (`blockedPropagatorC`): a function of `A` alone.

The depth `k` is that of the blocks of the coarse projection `P`. At FBM1's step `k₀` (unit
blocks of side `ℓ₁ = L^{k₀}`) FBM1's `Ẽ` is this term at depth `k₀` with FBM1's transported
`P = P_L(A)` (FBM1.tex l.1488–1500). On the torus it is also the term at depth `k₀ + 1` with the
untransported block mean `Π`, since `e^{i q τ_{k₀+1} A}(c) = φ_A(z, c) U_A(z', z)`
(`localDeterminantC_succ_torusLift_eq` in `Model/ChamberDirac/CoarseTransport`, where the
activity bound and analyticity of Proposition 6.1, the small-field core of Proposition 6.2 and
the `δZ` expansion are stated at FBM1's objects). -/
def localDeterminantC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [DecidableEq B₁] [Fintype B₁]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
    (Su P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) : ℂ :=
  localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2)
    (blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q (nestedPhaseMap p L k lift) A))
    (blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
      (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q (nestedPhaseMap p L k lift) A))
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q (nestedPhaseMap p L k lift) A)) P X' Z)

/-- **The integrand of FBM1's local determinant term at a complex connection**
(eq:local-determinant-definition, `k ≥ 1`; QED3.tex 31a47c5 l.8259–8261):
`y ↦ Tr [γ₅ 𝓑_y 𝒬 S_y(Z, A) 𝒬♯ 𝓑_y]` with the data of `localDeterminantC`, so that
`Ẽ(Z, A) = -i ℓ₁⁻¹ b² ∫₀^∞ (this) dy` (`localDeterminantC_eq_integral`). -/
def localDeterminantIntegrandC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [DecidableEq B₁] [Fintype B₁]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
    (Su P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (y : ℝ) : ℂ :=
  (Su * (coarsePenaltyInverse Su P b bL y *
    blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A) *
    blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
      (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q (nestedPhaseMap p L k lift) A))
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q (nestedPhaseMap p L k lift) A)) P X' Z y *
    blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q (nestedPhaseMap p L k lift) A) *
    coarsePenaltyInverse Su P b bL y)).trace

/-- `Ẽ(Z, A) = -i ℓ₁⁻¹ b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 S_y(Z, A) 𝒬♯ 𝓑_y] dy` (eq:local-determinant-definition,
`k ≥ 1`). -/
theorem localDeterminantC_eq_integral {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [DecidableEq B₁] [Fintype B₁]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
    (Su P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A =
      -Complex.I * (((ℓ₁ : ℝ)⁻¹ * b ^ 2 : ℝ) : ℂ) * ∫ y in Set.Ioi (0 : ℝ),
        localDeterminantIntegrandC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A y :=
  rfl

/-- **FBM1's polymer propagator `S_y(Z, A)` at a complex connection** `A` (QED3.tex 31a47c5
eq:weakened-walk-definitions l.7505–7506): `blockedPropagatorC` at the link field `e^{i q A}` and
the block maps `𝒬(A)`, `𝒬♯(A)` of the phases `e^{i q τ_k A}`, the data of `localDeterminantC`; it
is the propagator inserted in `localDeterminantC` (`localDeterminantC_eq_blockedPropagatorAtC`,
`rfl`). Its penalty coefficients are those of `blockPenaltyCoeffs ℓ₁⁻¹ b bL y`, so `Ẽ(Z, A)`
carries the factor `ℓ₁⁻¹ b²` in place of FBM1's `b_k²`. -/
def blockedPropagatorAtC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [DecidableEq B₁] [Fintype B₁]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
    (P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    ℝ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
    (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q (nestedPhaseMap p L k lift) A))
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q (nestedPhaseMap p L k lift) A)) P X' Z

/-- `Ẽ(Z, A)` is the local determinant of the propagator `S_y(Z, A)` of `blockedPropagatorAtC`. -/
theorem localDeterminantC_eq_blockedPropagatorAtC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [DecidableEq B₁] [Fintype B₁]
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
    (Su P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A =
      localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2)
        (blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (expPhaseC q (nestedPhaseMap p L k lift) A))
        (blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift P X' Z A) :=
  rfl

/-! ### FBM1's phase map on gradients and its locality -/

section NestedPhaseMap

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

open LatticeGauge.Abelian in
/-- **The nested phases of a gradient** are the increments from the nested block centres:
`τ_k (df)(v) = f(v) - f(p (ctr (lift v)))`, `ctr` the centre of the block of side `L^k`, for a
section `lift` of `p` (`nestedContourSumₗ_gradient`). On FBM1's torus the section is
`torusLift` (`ZMod.torusCast_torusLift`). -/
theorem nestedPhaseMap_gradient (L k : ℕ) {lift : X → Fin (n + 1) → ℤ}
    (hlift : ∀ x, p (lift x) = x) (f : X → ℝ) (v : X × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L k lift (fun l ↦ ((f ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift v.1)))) : ℝ) : ℂ) := by
  refine (nestedPhaseMap_ofReal p L k lift (fun l ↦
    f ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
      f (linkEquiv.symm l).1) v).trans ?_
  congr 1
  have hg : (fun l : LatticeLink X (Fin (n + 1)) ↦
      f ((linkEquiv.symm (linkEquiv (l.site, l.dir))).1 +
        p (Pi.single (linkEquiv.symm (linkEquiv (l.site, l.dir))).2 1)) -
        f (linkEquiv.symm (linkEquiv (l.site, l.dir))).1) =
      gradient (fun ν ↦ p (Pi.single ν 1)) f := by
    funext l
    simp only [Equiv.symm_apply_apply, gradient_apply, LatticeLink.target]
  rw [hg, nestedContourSumₗ_gradient, hlift]

/-- **Locality of the nested phases**: for odd `L`, if `|A| ≤ ε` on the links based at the images
of the sites of the block of side `L^k` of `lift v`, then `|τ_k A (v)| ≤ (n + 1) L^k ε`
(`LatticeGauge.Abelian.norm_complexExtend_nestedContourSumₗ_le_of_block`). -/
theorem norm_nestedPhaseMap_le_of_blockIndex {L : ℕ} (hL : Odd L) (k : ℕ)
    (lift : X → Fin (n + 1) → ℤ) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (v : X × SignedPerm (Fin (n + 1))) {ε : ℝ}
    (hA : ∀ z μ, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift v.1) →
      ‖A (linkEquiv (p z, μ))‖ ≤ ε) :
    ‖nestedPhaseMap p L k lift A v‖ ≤ (n + 1) * L ^ k * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hA (lift v.1) 0 rfl)
  rw [nestedPhaseMap_apply]
  refine (Abelian.norm_complexExtend_nestedContourSumₗ_le_of_block p hL k _ hε hA).trans ?_
  rw [Fintype.card_fin]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hL.pos)
  refine mul_le_mul_of_nonneg_right ?_ hε
  push_cast
  nlinarith

end NestedPhaseMap

/-! ### Holomorphy of the connection data along affine curves -/

section Curves

variable {L V : Type*} (q : ℝ)

theorem differentiable_expLinkC_affine (B₀ C₀ : L → ℂ) (l : L) :
    Differentiable ℂ fun t : ℂ ↦ expLinkC q (t • B₀ + C₀) l := by
  simp only [expLinkC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiable_coe_expPhaseC_affine (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ)) (B₀ C₀ : L → ℂ) (v : V) :
    Differentiable ℂ fun t : ℂ ↦ (expPhaseC q τ (t • B₀ + C₀) v : ℂ) := by
  simp only [coe_expPhaseC, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiable_coe_inv_expPhaseC_affine (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ)) (B₀ C₀ : L → ℂ)
    (v : V) : Differentiable ℂ fun t : ℂ ↦ (((expPhaseC q τ (t • B₀ + C₀) v)⁻¹ : ℂˣ) : ℂ) := by
  simp only [Units.val_inv_eq_inv_val]
  exact (differentiable_coe_expPhaseC_affine q τ B₀ C₀ v).inv fun t ↦
    (expPhaseC q τ (t • B₀ + C₀) v).ne_zero

end Curves

/-! ### FBM1 Proposition 6.1 on a domain of complex connections -/

/-- **Input of `exists_chargeCeiling_analyticAt_localDeterminantC`, hence of the corrected finals**:
the analyticity and the activity bound of FBM1 Proposition 6.1 on a domain of complex connections
(reduction of FBM1 Prop 6.1 to the domain data below; NOT the source statement).
With the constants of `exists_localDeterminant_blockedPropagatorC`, uniform in the coefficient
`b ∈ [b₀, b₁]` (the smallness conditions at `b₁`), and the data and
smallness conditions of `exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le`, let `𝒟` be an
open set of complex connections on which the compressed penalty pieces are bounded by `q₀`, the
link field `e^{i q A}` and its inverse are within `ε₁` of the real link field link by link and the
penalty pieces within `v₂` of the reference data, of sup range `L ℓ₁`. Then for every `Z`:

* `|Ẽ(Z, A)| ≤ 2π ℓ₁⁻¹ b² q₀ #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b` on `𝒟`;
* `Ẽ(Z, ·)` (`localDeterminantC`) is analytic on `𝒟`;
* if `𝒟` is closed under `A ↦ -A` and `A ↦ Ā`, its symmetrized term `E^d(Z, ·)` obeys the same
  bound and is analytic on `𝒟`.

`Ẽ(Z, ·)` is bounded on `𝒟` and holomorphic on every complex line `t ↦ A + t v` through `𝒟`
(`exists_localDeterminant_blockedPropagatorC` along the curve), hence analytic (Osgood's lemma for
locally bounded maps, `analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`); so is
`E^d(Z, ·)`, along the four curves of `differentiableOn_symmetrizedTerm`. FBM1 states Proposition
6.1 on its model domain `G̃_k`: at FBM1's objects and parameters that is
`exists_chargeCeiling_analyticAt_localDeterminantC` (`LocalDeterminantDomain`), from this theorem
through the local gauges of `G̃_k`. -/
theorem exists_analyticOnNhd_localDeterminantC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (P : Matrix (B₁ × s) (B₁ × s) ℂ), P * P = P →
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * P = P * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) →
      ∀ (q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
        (𝒟 : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)), IsOpen 𝒟 →
      ∀ q₀ : ℝ, 0 ≤ q₀ →
      (∀ A ∈ 𝒟, ∀ x i j, ‖(blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A) *
            penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) i j‖ ≤
              q₀) →
      ∀ ε₁ h v₁ v₂ : ℝ, 0 ≤ ε₁ → 0 ≤ h →
      (∀ A ∈ 𝒟, ∀ l, ‖expLinkC q A l - u l‖ ≤ ε₁ ∧
        ‖(expLinkC q A l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r' : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ σ', ‖bondHopping γ w ρ r' (Fin.last (n + 1)) σ σ'‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ A ∈ 𝒟, ∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A) *
                blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
                blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ A ∈ 𝒟, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) a x e
                ≠ 0 →
        ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂)) * (C * ℓ₁) ≤
        1 / 2 →
      ∀ Z : Finset κ',
      (∀ A ∈ 𝒟, ‖localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z A‖ ≤
        2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q₀ * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b) ∧
      AnalyticOnNhd ℂ (localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z) 𝒟 ∧
      ((∀ A ∈ 𝒟, -A ∈ 𝒟) → (∀ A ∈ 𝒟, star A ∈ 𝒟) →
        (∀ A ∈ 𝒟, ‖symmetrizedTerm (localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc
            Γ b bL q k lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z) A‖ ≤
          2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q₀ *
            (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
              (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b) ∧
        AnalyticOnNhd ℂ (symmetrizedTerm (localDeterminantC γ w ρ p β₁ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z)) 𝒟) ∧
      ∀ A ∈ 𝒟, ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift P X' Z A
            y) : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_localDeterminant_blockedPropagatorC γ w ρ
    hn hγ hγγ hw hρ hw0 L hb₀ hb₀₁ hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu
      hφ₁ hφL hsmall P hPP hSP q k lift 𝒟 h𝒟 q₀ hq₀ hq ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hPs hvG
    hrq Z ↦ ?_⟩
  set τ := nestedPhaseMap p L k lift with hτdef
  set Su : Matrix (B₁ × s) (B₁ × s) ℂ := (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ with hSudef
  have hSuSu : Su * Su = 1 := by
    rw [hSudef, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  generalize hKb : 2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q₀ *
    (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
      (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b = Kb
  -- holomorphy and the bound along every affine curve in `𝒟`
  have hcurve : ∀ U : Set ℂ, IsOpen U →
      ∀ B₀ C₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
      (∀ t ∈ U, t • B₀ + C₀ ∈ 𝒟) →
      DifferentiableOn ℂ (fun t ↦ localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        b bL q k lift Su P X' Z (t • B₀ + C₀)) U ∧
      (∀ t ∈ U, ‖localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        b bL q k lift Su P X' Z (t • B₀ + C₀)‖ ≤ Kb) ∧
      ∀ t ∈ U, ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift P X' Z
            (t • B₀ + C₀) y) : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z :=
      fun U hU B₀ C₀ hmem ↦ by
    obtain ⟨-, hd, hbd, hpr⟩ := hspec b hb₀b hbb₁ N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1
      sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Su P hSuSu hPP
        hSP
      U hU (fun t ↦ expLinkC q (t • B₀ + C₀))
      (fun l ↦ (differentiable_expLinkC_affine q B₀ C₀ l).differentiableOn)
      (fun t _ l ↦ expLinkC_ne_zero q _ l)
      (fun t ↦ blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ (t • B₀ + C₀)))
      (fun t ↦ blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q τ (t • B₀ + C₀)))
      (fun i j ↦ by
        simp only [blockAverageUnits_apply]
        split_ifs
        · exact ((differentiable_coe_expPhaseC_affine q τ B₀ C₀ j.1).mul_const _).differentiableOn
        · exact differentiableOn_const _)
      (fun i j ↦ by
        simp only [blockLiftUnits_apply]
        split_ifs
        · exact (differentiable_coe_inv_expPhaseC_affine q τ B₀ C₀ i.1).differentiableOn
        · exact differentiableOn_const _)
      (fun t _ ↦ kronecker_one_mul_blockLiftUnits _ _ Γ) q₀ hq₀
      (fun t ht ↦ hq _ (hmem t ht)) ε₁ h v₁ v₂ hε₁ hh (fun t ht ↦ hzu _ (hmem t ht)) hhop hv₁
      (fun t ht ↦ hV₂ _ (hmem t ht)) (fun t ht ↦ hPs _ (hmem t ht)) hvG hrq
    exact ⟨hd Z, fun t ht ↦ by rw [← hKb]; exact hbd Z t ht, fun t ht y ↦ hpr Z t ht y⟩
  have hprop : ∀ A ∈ 𝒟, ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift P X' Z A
        y) : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z := fun A hA y ↦ by
    have h := (hcurve Set.univ isOpen_univ 0 A fun t _ ↦ by simpa using hA).2.2 0 trivial y
    rwa [smul_zero, zero_add] at h
  generalize hEdef : localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift Su
    P X'
    Z = E at hcurve ⊢
  have hbound : ∀ A ∈ 𝒟, ‖E A‖ ≤ Kb := fun A hA ↦ by
    simpa using (hcurve Set.univ isOpen_univ 0 A fun t _ ↦ by simpa using hA).2.1 0 trivial
  -- the lines through a point of `𝒟`, on a conjugation invariant open set of parameters
  have hline : ∀ A ∈ 𝒟, ∀ v : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∀ t ∈ U, starRingEnd ℂ t ∈ U) ∧
        (∀ t ∈ U, t • v + A ∈ 𝒟) ∧ ∀ t ∈ U, starRingEnd ℂ t • v + A ∈ 𝒟 := fun A hA v ↦ by
    refine ⟨{t : ℂ | t • v + A ∈ 𝒟} ∩ {t : ℂ | starRingEnd ℂ t • v + A ∈ 𝒟},
      (h𝒟.preimage (by fun_prop)).inter (h𝒟.preimage (by fun_prop)), by simpa using hA,
      fun t ht ↦ ⟨ht.2, by simpa using ht.1⟩, fun t ht ↦ ht.1, fun t ht ↦ ht.2⟩
  have hlineE : ∀ A ∈ 𝒟, ∀ v, DifferentiableAt ℂ (fun t : ℂ ↦ E (A + t • v)) 0 := fun A hA v ↦ by
    obtain ⟨U, hU, hU0, -, hUA, -⟩ := hline A hA v
    simpa only [add_comm A] using ((hcurve U hU v A hUA).1 0 hU0).differentiableAt
      (hU.mem_nhds hU0)
  refine ⟨hbound, analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul h𝒟
    (fun A hA ↦ ⟨Kb, Filter.eventually_of_mem (h𝒟.mem_nhds hA) hbound⟩) hlineE,
    fun hneg hstar ↦ ?_, hprop⟩
  have hboundS : ∀ A ∈ 𝒟, ‖symmetrizedTerm E A‖ ≤ Kb := fun A hA ↦
    norm_fourTermMean_le (hbound A hA) (hbound _ (hneg A hA)) (hbound _ (hstar A hA))
      (hbound _ (hneg _ (hstar A hA)))
  refine ⟨hboundS, analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul h𝒟
    (fun A hA ↦ ⟨Kb, Filter.eventually_of_mem (h𝒟.mem_nhds hA) hboundS⟩) fun A hA v ↦ ?_⟩
  obtain ⟨U, hU, hU0, hUc, hUA, hUA'⟩ := hline A hA v
  have hst : ∀ t : ℂ, t • star v + star A = star (starRingEnd ℂ t • v + A) := fun t ↦ by
    rw [star_add, star_smul]
    simp
  have h₂ := (hcurve U hU (-v) (-A) fun t ht ↦ by
    rw [smul_neg, ← neg_add]
    exact hneg _ (hUA t ht)).1
  have h₃ := (hcurve U hU (star v) (star A) fun t ht ↦ by
    rw [hst]
    exact hstar _ (hUA' t ht)).1
  have h₄ := (hcurve U hU (-star v) (-star A) fun t ht ↦ by
    rw [smul_neg, ← neg_add, hst]
    exact hneg _ (hstar _ (hUA' t ht))).1
  have hS := differentiableOn_symmetrizedTerm (A := fun t : ℂ ↦ t • v + A) hU hUc
    (hcurve U hU v A hUA).1
    (h₂.congr fun t _ ↦ by rw [smul_neg, neg_add])
    (h₃.congr fun t _ ↦ by rw [hst])
    (h₄.congr fun t _ ↦ by rw [smul_neg, ← neg_add, hst])
  simpa only [add_comm A] using (hS 0 hU0).differentiableAt (hU.mem_nhds hU0)

/-- **`E^d` is analytic where `Ẽ` is analytic at the four points** (FBM1 Proposition 6.1, "they
define analytic functions" for `E^d`): if `Ẽ` is analytic at `A`, `-A`, `Ā` and `-Ā`, then
`E^d = symmetrizedTerm Ẽ` is analytic at `A`. On the open set of such `A` it is continuous and
holomorphic along every complex line (`DifferentiableAt.conj_conj` for the conjugated terms), hence
analytic (Osgood's lemma, `analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`). -/
theorem analyticAt_symmetrizedTerm {Y : Type*} [Fintype Y] {e : (Y → ℂ) → ℂ} {A : Y → ℂ}
    (h₁ : AnalyticAt ℂ e A) (h₂ : AnalyticAt ℂ e (-A)) (h₃ : AnalyticAt ℂ e (star A))
    (h₄ : AnalyticAt ℂ e (-star A)) : AnalyticAt ℂ (symmetrizedTerm e) A := by
  have hstar : Continuous (star : (Y → ℂ) → Y → ℂ) := continuous_star
  have hso : IsOpen {x : Y → ℂ | AnalyticAt ℂ e x ∧ AnalyticAt ℂ e (-x) ∧
      AnalyticAt ℂ e (star x) ∧ AnalyticAt ℂ e (-star x)} :=
    (isOpen_analyticAt ℂ e).inter (((isOpen_analyticAt ℂ e).preimage continuous_neg).inter
      (((isOpen_analyticAt ℂ e).preimage hstar).inter
        ((isOpen_analyticAt ℂ e).preimage (continuous_neg.comp hstar))))
  have hc : ∀ x : Y → ℂ, AnalyticAt ℂ e x → AnalyticAt ℂ e (-x) → AnalyticAt ℂ e (star x) →
      AnalyticAt ℂ e (-star x) → ContinuousAt (symmetrizedTerm e) x := fun x c₁ c₂ c₃ c₄ ↦ by
    have d₂ : ContinuousAt (fun y ↦ e (-y)) x :=
      c₂.continuousAt.comp continuous_neg.continuousAt
    have d₃ : ContinuousAt (fun y ↦ e (star y)) x := c₃.continuousAt.comp hstar.continuousAt
    have d₄ : ContinuousAt (fun y ↦ e (-star y)) x :=
      ContinuousAt.comp (f := fun y : Y → ℂ ↦ -star y) c₄.continuousAt
        (continuous_neg.comp hstar).continuousAt
    change ContinuousAt (fun y ↦ (e y + e (-y) + starRingEnd ℂ (e (star y)) +
      starRingEnd ℂ (e (-star y))) / 4) x
    exact (((c₁.continuousAt.add d₂).add (Complex.continuous_conj.continuousAt.comp d₃)).add
      (Complex.continuous_conj.continuousAt.comp d₄)).div_const 4
  have hline : ∀ x : Y → ℂ, ∀ v : Y → ℂ, AnalyticAt ℂ e (star x) →
      DifferentiableAt ℂ (fun t : ℂ ↦ starRingEnd ℂ (e (star (x + t • v)))) 0 := fun x v hx ↦ by
    have hg : DifferentiableAt ℂ (fun t : ℂ ↦ e (star x + t • star v)) 0 :=
      DifferentiableAt.comp (0 : ℂ) (by simpa using hx.differentiableAt) (by fun_prop)
    have h := hg.conj_conj
    rw [map_zero] at h
    convert h using 1
    funext t
    simp [star_add, star_smul]
  refine analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul hso (fun x hx ↦ ?_)
    (fun x hx v ↦ ?_) A ⟨h₁, h₂, h₃, h₄⟩
  · have h := hc x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    exact ⟨‖symmetrizedTerm e x‖ + 1,
      (h.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun y hy ↦ hy.le⟩
  · have d₁ : DifferentiableAt ℂ (fun t : ℂ ↦ e (x + t • v)) 0 :=
      DifferentiableAt.comp (0 : ℂ) (by simpa using hx.1.differentiableAt) (by fun_prop)
    have d₂ : DifferentiableAt ℂ (fun t : ℂ ↦ e (-(x + t • v))) 0 :=
      DifferentiableAt.comp (0 : ℂ) (by simpa using hx.2.1.differentiableAt) (by fun_prop)
    have d₄ : DifferentiableAt ℂ (fun t : ℂ ↦ starRingEnd ℂ (e (-star (x + t • v)))) 0 := by
      have h := hline (-x) (-v) (by simpa using hx.2.2.2)
      convert h using 2 with t
      simp [star_add, star_neg, add_comm]
    change DifferentiableAt ℂ (fun t : ℂ ↦ (e (x + t • v) + e (-(x + t • v)) +
      starRingEnd ℂ (e (star (x + t • v))) + starRingEnd ℂ (e (-star (x + t • v)))) / 4) 0
    exact (((d₁.add d₂).add (hline x v hx.2.2.1)).add d₄).div_const 4

/-! ### The small-field gain -/

/-- **The small-field core of FBM1 Proposition 6.2 on the chamber operator** (the gain of the
determinant at the connection level, on a disc near gauge-equivalent real data). With the constants
of `exists_localDeterminant_blockedPropagatorC`: for real reference data as there, FBM1's phase
map `τ_k` (`nestedPhaseMap p L k lift`, every depth `k` and every `lift`), the coarse involution
`1 ⊗ Γ` and a coarse projection `P` commuting with it, a domain `𝒟` of complex connections closed
under `A ↦ -A`, `A ↦ Ā` on which the link field `e^{i q A}` and its inverse are within `ε₁` of the
real link field link by link (`v₁ ≥ e^{ϑ/ℓ₁} ε₁ h`) and the penalty
pieces within `v₂` of the reference data (with the smallness conditions there, compressed penalty
pieces bounded by `q₀` and penalty pieces of sup range `L ℓ₁`), and `0 < ε`, `256 ε < 1`
with `t B + 𝒞 ∈ 𝒟` for `|t| < e^{-1/4}/4`,

  `|E^d(Z, B + 𝒞) - E^d(Z, 𝒞)|`
  `  ≤ 8 ε^{1/4} · 2π ℓ₁⁻¹ b² q₀ #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`

for the symmetrized term `E^d(Z, ·)` of `localDeterminantC`. -/
theorem exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b bL : ℝ} (hb : 0 < b) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (P : Matrix (B₁ × s) (B₁ × s) ℂ), P * P = P →
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * P = P * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) →
      ∀ (q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
        (𝒟 : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)),
      (∀ A ∈ 𝒟, -A ∈ 𝒟) → (∀ A ∈ 𝒟, star A ∈ 𝒟) →
      ∀ q₀ : ℝ, 0 ≤ q₀ →
      (∀ A ∈ 𝒟, ∀ x i j, ‖(blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A) *
            penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) i j‖ ≤
              q₀) →
      ∀ ε₁ h v₁ v₂ : ℝ, 0 ≤ ε₁ → 0 ≤ h →
      (∀ A ∈ 𝒟, ∀ l, ‖expLinkC q A l - u l‖ ≤ ε₁ ∧
        ‖(expLinkC q A l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r' : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ σ', ‖bondHopping γ w ρ r' (Fin.last (n + 1)) σ σ'‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ A ∈ 𝒟, ∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A) *
                blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
                blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ A ∈ 𝒟, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) a x e
                ≠ 0 →
        ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂)) * (C * ℓ₁) ≤
        1 / 2 →
      ∀ (Bc 𝒞 : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (ε : ℝ), 0 < ε →
      256 * ε < 1 → (∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹, t • Bc + 𝒞 ∈ 𝒟) →
      ∀ Z : Finset κ',
      ‖symmetrizedTerm (localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
          b bL q k lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z) (Bc + 𝒞) -
        symmetrizedTerm (localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
          b bL q k lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z) 𝒞‖ ≤
        8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q₀ *
          (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_localDeterminant_blockedPropagatorC γ w ρ
    hn hγ hγγ hw hρ hw0 L hb le_rfl hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu
      hφ₁ hφL
    hsmall P hPP hSP q k lift 𝒟 h𝒟neg h𝒟star q₀ hq₀ hq ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hPs hvG
    hrq Bc 𝒞 ε hε hε1 hcurve Z ↦ ?_⟩
  set τ := nestedPhaseMap p L k lift with hτdef
  set Su : Matrix (B₁ × s) (B₁ × s) ℂ := (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ with hSudef
  have hSuSu : Su * Su = 1 := by
    rw [hSudef, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  have hball : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹,
      starRingEnd ℂ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹ := fun t ht ↦ by
    simpa only [mem_ball, dist_zero_right, Complex.norm_conj] using ht
  refine norm_symmetrizedTerm_add_sub_le_of_bound hε hε1 fun B₀ C₀ hBC ↦ ?_
  have hmem : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹, t • B₀ + C₀ ∈ 𝒟 := fun t ht ↦ by
    have hst : t • star Bc + star 𝒞 = star (starRingEnd ℂ t • Bc + 𝒞) := by
      rw [star_add, star_smul]
      simp
    rcases hBC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcurve t ht
    · rw [smul_neg, ← neg_add]
      exact h𝒟neg _ (hcurve t ht)
    · rw [hst]
      exact h𝒟star _ (hcurve _ (hball t ht))
    · rw [smul_neg, ← neg_add, hst]
      exact h𝒟neg _ (h𝒟star _ (hcurve _ (hball t ht)))
  obtain ⟨-, hd, hbd, -⟩ := hspec b le_rfl le_rfl N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1
    sc K hNK hdvd hodd hN3
    hsc κ' X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Su P hSuSu hPP hSP
    (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) isOpen_ball (fun t ↦ expLinkC q (t • B₀ + C₀))
    (fun l ↦ (differentiable_expLinkC_affine q B₀ C₀ l).differentiableOn)
    (fun t _ l ↦ expLinkC_ne_zero q _ l)
    (fun t ↦ blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ (t • B₀ + C₀)))
    (fun t ↦ blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (expPhaseC q τ (t • B₀ + C₀)))
    (fun i j ↦ by
      simp only [blockAverageUnits_apply]
      split_ifs
      · exact ((differentiable_coe_expPhaseC_affine q τ B₀ C₀ j.1).mul_const _).differentiableOn
      · exact differentiableOn_const _)
    (fun i j ↦ by
      simp only [blockLiftUnits_apply]
      split_ifs
      · exact (differentiable_coe_inv_expPhaseC_affine q τ B₀ C₀ i.1).differentiableOn
      · exact differentiableOn_const _)
    (fun t _ ↦ kronecker_one_mul_blockLiftUnits _ _ Γ) q₀ hq₀
    (fun t ht ↦ hq _ (hmem t ht)) ε₁ h v₁ v₂ hε₁ hh (fun t ht ↦ hzu _ (hmem t ht)) hhop hv₁
    (fun t ht ↦ hV₂ _ (hmem t ht)) (fun t ht ↦ hPs _ (hmem t ht)) hvG hrq
  exact ⟨hd Z, fun t ht ↦ hbd Z t ht⟩

/-- **The exponential form of the walk decay** (the polymer-size form of the bound of FBM1
Proposition 6.2): with
`r = e^{κ+1}`, `κ ≥ 0`, at most `R₀` rows per walk cube and a size `d ≤ #Z - 1`, the bound of
`exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le` is at most
`8 ε^{1/4} (2π ℓ₁⁻¹ b² q R₀ 2^(n+4) e^{(κ+1) K_c} C ℓ₁ / b) e^{-κ d}`. -/
theorem le_exp_neg_of_card_rows {κ R₀ d ε ℓ₁ b q C : ℝ} {Kc nZ rows : ℕ} (hκ : 0 ≤ κ)
    (hR₀ : 0 ≤ R₀) (hrows : (rows : ℝ) ≤ R₀ * nZ) (hd : d ≤ nZ - 1) (hε : 0 ≤ ε)
    (hℓ₁ : 0 ≤ ℓ₁) (hb : 0 < b) (hq : 0 ≤ q) (hC : 0 ≤ C) :
    8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (ℓ₁⁻¹ * b ^ 2) * q *
        (rows * (2 ^ (n + 4) * Real.exp (κ + 1) ^ Kc * (C * ℓ₁) / Real.exp (κ + 1) ^ nZ)) / b) ≤
      8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (ℓ₁⁻¹ * b ^ 2) * q * R₀ * 2 ^ (n + 4) *
        Real.exp (κ + 1) ^ Kc * (C * ℓ₁) / b) * Real.exp (-(κ * d)) := by
  have hpow : Real.exp (κ + 1) ^ nZ = Real.exp ((κ + 1) * nZ) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hkey : (rows : ℝ) / Real.exp (κ + 1) ^ nZ ≤ R₀ * Real.exp (-(κ * d)) := by
    rw [hpow, div_le_iff₀ (Real.exp_pos _)]
    have h1 : (nZ : ℝ) ≤ Real.exp nZ := by linarith [Real.add_one_le_exp (nZ : ℝ)]
    have h2 : Real.exp nZ ≤ Real.exp (-(κ * d)) * Real.exp ((κ + 1) * nZ) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc (rows : ℝ) ≤ R₀ * nZ := hrows
      _ ≤ R₀ * Real.exp nZ := mul_le_mul_of_nonneg_left h1 hR₀
      _ ≤ R₀ * (Real.exp (-(κ * d)) * Real.exp ((κ + 1) * nZ)) :=
          mul_le_mul_of_nonneg_left h2 hR₀
      _ = _ := by ring
  have hA : 0 ≤ 8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (ℓ₁⁻¹ * b ^ 2) * q * 2 ^ (n + 4) *
      Real.exp (κ + 1) ^ Kc * (C * ℓ₁) / b) := by positivity
  have hre : 8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (ℓ₁⁻¹ * b ^ 2) * q *
        (rows * (2 ^ (n + 4) * Real.exp (κ + 1) ^ Kc * (C * ℓ₁) / Real.exp (κ + 1) ^ nZ)) / b) =
      8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (ℓ₁⁻¹ * b ^ 2) * q * 2 ^ (n + 4) *
        Real.exp (κ + 1) ^ Kc * (C * ℓ₁) / b) * ((rows : ℝ) / Real.exp (κ + 1) ^ nZ) := by
    ring
  rw [hre]
  calc _ ≤ 8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (ℓ₁⁻¹ * b ^ 2) * q * 2 ^ (n + 4) *
        Real.exp (κ + 1) ^ Kc * (C * ℓ₁) / b) * (R₀ * Real.exp (-(κ * d))) :=
        mul_le_mul_of_nonneg_left hkey hA
    _ = _ := by ring

/-! ### Gauge invariance of the local determinant terms of a connection -/

section GaugeConnection

/-- **FBM1 Proposition 6.1, gauge covariance of `Ẽ(Z, A)` with a coarse projection moving with
the gauge**: a real gauge transformation `A ↦ A - dλ` acts on the link field by the gauge
`e^{-i q λ}` (`expLinkC`) and, through `τ_k(dλ)(v) = λ(v) - λ(ctr v)` (`nestedPhaseMap_gradient`,
`ctr` the centre of the block of side `L^k`), on the phases by the same gauge and the block-constant
phase `e^{i q λ(ctr ·)}`. The first conjugates the propagators
(`localDeterminant_blockedPropagatorC_gauge`); the second is a coarse diagonal `W` that commutes
with `S`, and the coarse projection `P'` paired with `A - dλ` is `W P W⁻¹`
(`P'(e, e') = e^{i q λ(ctr x)} P(e, e') e^{-i q λ(ctr x')}` for `β₁ x = e`, `β₁ x' = e'`), so the
whole trace is conjugated (`localDeterminant_conj_conj`). The hypotheses: `lift` is a section of
`p`, every unit block lies in one block of side `L^k`, every label of `B₁` is a unit block, `S`
acts within the spinors over one unit block. FBM1's `L`-block projection with transported phases
satisfies `hP'` (`localDeterminantC_coarseTransportMap_gauge`); a fixed `P` joining only unit blocks
in one block of side `L^k` is the case `P' = P` (`localDeterminantC_gauge`). -/
theorem localDeterminantC_gauge_conj {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₁ : Function.Surjective β₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P P' : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    (hP' : ∀ x x' (σ σ' : s), P' (β₁ x, σ) (β₁ x', σ') =
      Complex.exp (I * q * lam (p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift x))))) *
        P (β₁ x, σ) (β₁ x', σ') *
        Complex.exp (-(I * q * lam (p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift x')))))))
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
      lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P' X' Z A' =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A := by
  set τ := nestedPhaseMap p L k lift with hτdef
  set ctr : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N :=
    fun x ↦ p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift x))) with hctrdef
  have hτ : ∀ (f : (Fin (n + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ) := nestedPhaseMap_gradient p L k hlift
  have hctr : ∀ x x', β₁ x = β₁ x' → ctr x = ctr x' := fun x x' h ↦
    congrArg (fun z ↦ p (blockCenter (L ^ k) z)) (hβ₁k x x' h)
  set g : (Fin (n + 1) → ZMod N) → Circle := fun x ↦ Circle.exp (-(q * lam x)) with hg
  set c : (Fin (n + 1) → ZMod N) → Circle := fun x ↦ Circle.exp (q * lam (ctr x)) with hc
  set ct : B₁ → Circle := fun e ↦ c (Function.surjInv hβ₁ e) with hct
  have hct' : ∀ x, ct (β₁ x) = c x := fun x ↦ by
    simp only [hct, hc, hctr _ _ (Function.surjInv_eq hβ₁ (β₁ x))]
  have hz : expLinkC q A' = expLinkC q A * fun l ↦ (gaugeLinkField p g l : ℂ) := by
    funext l
    simp only [expLinkC, Pi.mul_apply, gaugeLinkField, Circle.coe_mul, Circle.coe_inv, hg,
      Circle.coe_exp, hA]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  set ψ := expPhaseC q τ A with hψdef
  have hψ : ∀ v, (expPhaseC q τ A' v : ℂ) = ψ v * (g v.1 : ℂ) * (c v.1 : ℂ) := fun v ↦ by
    have hτA : τ A' = τ A - τ (fun l ↦ ((lam ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ)) := by
      rw [← map_sub]
      congr 1
      funext l
      rw [hA l, Pi.sub_apply]
    rw [coe_expPhaseC, hψdef, coe_expPhaseC, hτA, Pi.sub_apply, hτ, hg, hc, Circle.coe_exp,
      Circle.coe_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  set W : Matrix (B₁ × s) (B₁ × s) ℂ := diagonal fun e ↦ (ct e.1 : ℂ) with hW
  set W' : Matrix (B₁ × s) (B₁ × s) ℂ := diagonal fun e ↦ ((ct e.1)⁻¹ : Circle) with hW'
  have hWW' : W * W' = 1 := by
    rw [hW, hW', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext e
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hW'W : W' * W = 1 := by
    rw [hW, hW', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext e
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hcomm : ∀ {T : Matrix (B₁ × s) (B₁ × s) ℂ}, (∀ e e', T e e' ≠ 0 → ct e.1 = ct e'.1) →
      W * T * W' = T ∧ W' * T * W = T := fun {T} hT ↦ by
    refine ⟨?_, ?_⟩ <;> ext e e' <;> rw [hW, hW', mul_diagonal, diagonal_mul] <;>
      by_cases h0 : T e e' = 0
    · simp [h0]
    · rw [hT e e' h0, mul_comm, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
        one_mul]
    · simp [h0]
    · rw [hT e e' h0, mul_comm, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
        one_mul]
  have hSuW := hcomm (T := Su) fun e e' h ↦ by rw [hSu e e' h]
  have hPW : P' = W * P * W' := by
    ext ⟨e, σ⟩ ⟨e', σ'⟩
    obtain ⟨x, rfl⟩ := hβ₁ e
    obtain ⟨x', rfl⟩ := hβ₁ e'
    rw [hP' x x' σ σ', hW, hW', mul_diagonal, diagonal_mul, hct', hct']
    simp only [hc, hctrdef, Circle.coe_inv, Circle.coe_exp, ← Complex.exp_neg]
    push_cast
    ring_nf
  have hPW' : W' * P' * W = P := by
    rw [hPW]
    simp only [Matrix.mul_assoc]
    rw [hW'W, Matrix.mul_one, ← Matrix.mul_assoc, hW'W, Matrix.one_mul]
  set D := gaugeDiag (n := n) (s := s) g with hD
  have hQ : blockAverageUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A') =
      W * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ * D := by
    ext e v
    rw [hD, hW, mul_diagonal, diagonal_mul, blockAverageUnits_apply, blockAverageUnits_apply]
    split_ifs with h
    · rw [hψ, ← h.1, hct']
      ring
    · simp
  have hQ' : blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A') =
      Dᴴ * (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ * W') := by
    ext v e
    rw [hD, hW', gaugeDiag, diagonal_conjTranspose, diagonal_mul, mul_diagonal,
      blockLiftUnits_apply, blockLiftUnits_apply]
    split_ifs with h
    · rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, hψ, ← h.1, hct', Pi.star_apply,
        Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_inv]
      field_simp
    · simp
  have hG : ∀ y, blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
      (W * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        ψ)
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * W')
      P' X' Z y = blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
      (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
      P X' Z y := fun y ↦ by
    have h1 : ∀ (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
        (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ),
        Q' * W' * (W * Q) = Q' * Q := fun Q' Q ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc W', hW'W, Matrix.one_mul]
    have h2 : ∀ (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
        (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ),
        Q' * W' * P' * (W * Q) = Q' * P * Q := fun Q' Q ↦ by
      calc Q' * W' * P' * (W * Q) = Q' * (W' * P' * W) * Q := by simp only [Matrix.mul_assoc]
        _ = Q' * P * Q := by rw [hPW']
    rw [blockedPropagatorC, blockedPropagatorC, h1, h2]
  rw [localDeterminantC, localDeterminantC, ← hτdef, hz, hQ, hQ',
    localDeterminant_blockedPropagatorC_gauge γ w ρ p L ℓ₁ M sc Γ g (ℓ₁ : ℝ)⁻¹ b bL _ _ _ P' X' Z
      hp Su bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2)]
  rw [funext hG]
  have key := localDeterminant_conj_conj Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2)
    (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    (blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q A)
      (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
      P X' Z) (U := 1) (U' := 1) (Matrix.mul_one 1) hWW' hW'W
  rw [hSuW.1, ← hPW] at key
  simpa only [Matrix.mul_one, Matrix.one_mul] using key

/-- **FBM1 Proposition 6.1, gauge invariance of `Ẽ(Z, A)` as a function of the connection**: a
real gauge transformation `A ↦ A - dλ` leaves `localDeterminantC` unchanged when the coarse
projection `P` joins only unit blocks in one block of side `L^k`: it commutes with the coarse
diagonal `e^{i q λ(ctr ·)}`, so `P' = P` in `localDeterminantC_gauge_conj` (witnesses:
`AbelianGauge.one_kronecker_apply_ne_zero` for `S = 1 ⊗ Γ`, `eq_of_blockMeanUnits_apply_ne_zero`
for `P = P_L` when `L^k` is the side of the `L`-blocks). -/
theorem localDeterminantC_gauge {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₁ : Function.Surjective β₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    (hPk : ∀ e e', P e e' ≠ 0 → ∀ x x', β₁ x = e.1 → β₁ x' = e'.1 →
      blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
      lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A' =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A := by
  refine localDeterminantC_gauge_conj γ w ρ hp hβ₁ L ℓ₁ M sc Γ b bL q k hlift hβ₁k hSu X' Z lam
    (fun x x' σ σ' ↦ ?_) hA
  by_cases h0 : P (β₁ x, σ) (β₁ x', σ') = 0
  · simp [h0]
  · rw [hPk _ _ h0 x x' rfl rfl, mul_comm, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]

/-- **`E^d = symmetrizedTerm ∘ Ẽ` is gauge invariant** (FBM1 Proposition 6.1, "the functions
`E^d_k` are gauge invariant"): under `A ↦ A - dλ` the four arguments `A`, `-A`, `Ā`, `-Ā` move by
the real gauges `λ`, `-λ`, `λ`, `-λ` (`localDeterminantC_gauge`). -/
theorem symmetrizedTerm_localDeterminantC_gauge {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₁ : Function.Surjective β₁) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    (hPk : ∀ e e', P e e' ≠ 0 → ∀ x x', β₁ x = e.1 → β₁ x' = e'.1 →
      blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
      lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    symmetrizedTerm (localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z) A' =
      symmetrizedTerm (localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z) A := by
  have hD := fun (lam' : (Fin (n + 1) → ZMod N) → ℝ)
      (a a' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
      (h : ∀ l, a' l = a l - ((lam' ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - lam' (linkEquiv.symm l).1 : ℝ) : ℂ)) ↦
    localDeterminantC_gauge γ w ρ hp hβ₁ L ℓ₁ M sc Γ b bL q k hlift hβ₁k hSu hPk X' Z lam' h
  have hs : ∀ l, (star A') l = (star A) l - ((lam ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ) := fun l ↦ by
    rw [Pi.star_apply, Pi.star_apply, hA l, star_sub, Complex.star_def, Complex.conj_ofReal]
  simp only [symmetrizedTerm]
  rw [hD lam A A' hA, hD (-lam) (-A) (-A') (fun l ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hA l, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring),
    hD lam (star A) (star A') hs, hD (-lam) (-star A) (-star A') (fun l ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hs l, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring)]

omit [Fintype s] in
/-- The coarse block mean `P_L` of labels `π` joins only unit blocks with the same center when the
center is a function of the label (witness of `hPk` in `localDeterminantC_gauge`, at
`ctr x = blockIndex (L ^ k) (lift x)`). -/
theorem eq_of_blockMeanUnits_apply_ne_zero {N : ℕ} {B₁ Bc C : Type*} [DecidableEq Bc]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {π : B₁ → Bc} {ψL : B₁ → ℂˣ} [Fintype B₁]
    {ctr : (Fin (n + 1) → ZMod N) → C}
    (hπ : ∀ x x', π (β₁ x) = π (β₁ x') → ctr x = ctr x') {e e' : B₁ × s}
    (h : blockMeanUnits (s := s) π ψL e e' ≠ 0) (x x' : Fin (n + 1) → ZMod N) (hx : β₁ x = e.1)
    (hx' : β₁ x' = e'.1) : ctr x = ctr x' := by
  rw [blockMeanUnits_apply] at h
  exact hπ x x' (by rw [hx, hx']; exact (ite_ne_right_iff.1 h).1.1)

end GaugeConnection

/-! ### Locality and local gauge invariance of the local determinant terms -/

section LocalGauge

/-- **FBM1 Proposition 6.1, locality of `Ẽ(Z, A)`** ("depending only on bonds meeting `X`"): the
local determinant term of `Z` reads the connection `A` only through the link field and the
phases `τ_k A` on the enlarged cubes `W_k` of the corners `k` with `X'_k ⊆ Z`. The propagators
agree (`blockedPropagatorC_congr`), and a nonzero entry of `S_y(Z)` lies under the cutoff of such a
corner (`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`), inside `W_k`, where
`𝒬`, `𝒬♯` agree (`localDeterminant_congr`). Hypotheses: the geometry of
`submatrix_blockedPropagatorC_eq_of_chart` and the sup range `L ℓ₁` of the penalty pieces at
every phase (witness: `torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero` at
`P = blockMeanUnits π 1`). -/
theorem localDeterminantC_congr {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B₁ : Type*} [DecidableEq B₁]
    [Fintype B₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) {L ℓ₁ sc : ℕ} [NeZero L] [NeZero ℓ₁]
    (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ) (Su P : Matrix (B₁ × s) (B₁ × s) ℂ)
    (hR : ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) e x x',
      penaltyPiece (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hagree : ∀ c, X' c ⊆ Z →
      (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours c) → A (linkEquiv (x, μ)) = A'
          (linkEquiv (x, μ))) ∧
      ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours c) →
        nestedPhaseMap p L k lift A v = nestedPhaseMap p L k lift A' v) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A' := by
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have hs : 0 < sc := by omega
  set τ := nestedPhaseMap (ZMod.torusCast N) L k lift with hτdef
  have hψ : ∀ k, X' k ⊆ Z → ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → expPhaseC q τ A v =
      expPhaseC q τ A' v :=
    fun k hk v hv ↦ Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, (hagree k hk).2 v hv])
  have hG : ∀ y, blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL
      (expLinkC q A) (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A))
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q τ A)) P X' Z y =
      blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ (ℓ₁ : ℝ)⁻¹ b bL
      (expLinkC q A') (blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A'))
      (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (expPhaseC q τ A')) P X' Z y := fun y ↦
    blockedPropagatorC_congr γ w ρ hNK hdvd hodd hN3 hsc M Γ _ b bL (hR _) (hR _) X' Z (fun k hk ↦
      ⟨fun x μ hx ↦ by simp only [expLinkC, (hagree k hk).1 x μ hx], fun i j hi hj ↦
        ⟨by simpa only [Matrix.mul_one] using
            blockLiftUnits_mul_mul_blockAverageUnits_apply_congr _ (1 : Matrix (B₁ × s) (B₁ × s) ℂ)
              (hψ k hk i.1 hi) (hψ k hk j.1 hj),
          blockLiftUnits_mul_mul_blockAverageUnits_apply_congr _ P (hψ k hk i.1 hi)
              (hψ k hk j.1 hj)⟩⟩) y
  have hcut : ∀ (k : Fin (n + 1) → ZMod K) (x : Fin (n + 1) → ZMod N),
      cosCubePartition sc k x ≠ 0 → x ∈ cubeSites sc K (cubeNeighbours k) := fun k x hx ↦
    mem_cubeSites_cubeNeighbours_of_circleDist_lt hNK fun ν ↦ by
      have h1 := lt_of_cosCubePartition_ne_zero sc hs k hx ν
      have h2 : (0 : ℝ) < sc := by exact_mod_cast hs
      have h3 : (circleDist (x ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) : ℝ) <
          sc := by linarith
      have h4 : circleDist (x ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < sc := by
        exact_mod_cast h3
      omega
  rw [localDeterminantC, localDeterminantC, ← hτdef, funext hG]
  refine localDeterminant_congr _ _ _ fun y a a' h ↦ ?_
  rw [← hG y] at h
  obtain ⟨⟨k, hk, ha⟩, k', hk', ha'⟩ :=
    exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero X' Z h
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [blockAverageUnits_apply, blockAverageUnits_apply, hψ k hk a.1 (hcut k _ ha)]
  · rw [blockLiftUnits_apply, blockLiftUnits_apply, hψ k' hk' a'.1 (hcut k' _ ha')]

/-- **FBM1 Proposition 6.1, local gauge invariance of `Ẽ(Z, A)`**: if `A' = A - dλ` on a set
`near` of links containing every link based in an `L`-block meeting the enlarged cube `W_k` of a
corner `k` with `X'_k ⊆ Z`, then `Ẽ(Z, A') = Ẽ(Z, A)`. The global gauge `A - dλ` leaves `Ẽ`
unchanged (`localDeterminantC_gauge`), and it agrees with `A'` on the links and, through `τ_k`
(which for odd `L` reads the links of the block of side `L^k` of its site,
`norm_nestedPhaseMap_le_of_blockIndex`, inside an `L`-block by `hβk`), on the phases over every
`W_k` (`localDeterminantC_congr`). -/
theorem localDeterminantC_gauge_of_near {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : Function.Surjective β₁) {L ℓ₁ sc : ℕ} [NeZero L]
    [NeZero ℓ₁] (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hL : Odd L)
    (hβk : ∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    (hPk : ∀ e e', P e e' ≠ 0 → ∀ x x', β₁ x = e.1 → β₁ x' = e'.1 →
      blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    (hR : ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) e x x',
      penaltyPiece (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (near : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈ near)
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l ∈ near, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A' =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z A := by
  rw [← localDeterminantC_gauge γ w ρ hp hβ₁ L ℓ₁ M sc Γ b bL q k hlift hβ₁k hSu hPk X' Z lam
    (A := A) (A' := fun l ↦ A l - ((lam ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ)) fun l ↦ rfl]
  refine localDeterminantC_congr γ w ρ hp β₁ hNK hdvd hodd hN3 hsc M Γ b bL q k lift Su P hR X' Z
    fun c hc ↦ ⟨fun x μ hx ↦ hA _ (hnear c hc x μ ⟨x, rfl, hx⟩), fun v hv ↦ ?_⟩
  have h0 := norm_nestedPhaseMap_le_of_blockIndex p hL k lift (A' - fun l ↦ A l -
    ((lam ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
      lam (linkEquiv.symm l).1 : ℝ) : ℂ)) v (ε := 0) fun z μ hz ↦ by
      simp only [Pi.sub_apply, hA _ (hnear c hc (p z) μ ⟨v.1, (hβk z v.1 hz).symm, hv⟩), sub_self,
        norm_zero, le_refl]
  rw [mul_zero, norm_le_zero_iff, map_sub, Pi.sub_apply, sub_eq_zero] at h0
  exact h0

/-- **The gradient along the links as `1`-cells** (the bridge `LatticeLink ≃ CubicalCell _ _ 1`):
`(∇λ)(l) = λ(x + e μ) - λ(x)` for the cell `l = (x; μ)`. -/
theorem _root_.LatticeGauge.Abelian.gradient_equivCubicalCell_symm {X ι : Type*} [AddCommGroup X]
    [LinearOrder ι] (e : ι → X) (lam : X → ℝ) (l : CubicalCell X ι 1) :
    Abelian.gradient e lam (LatticeLink.equivCubicalCell.symm l) =
      lam ((linkEquiv.symm l).1 + e (linkEquiv.symm l).2) - lam (linkEquiv.symm l).1 :=
  rfl

/-- **FBM1 Proposition 6.1, local gauge invariance of `Ẽ(Z, ·)` on lattice links** (the form of
the hypothesis `hf` of `AbelianGauge.Extraction.isGaugeCovariant_determinantShift_symmetrizedTerm`
for `f Z a = Ẽ(Z, a ∘ equivCubicalCell⁻¹)`): if `a' = a - ∇λ` on a set `near` of links containing
the links based in the `L`-blocks meeting the enlarged cubes `W_k`, `X'_k ⊆ Z`, then
`Ẽ(Z, a') = Ẽ(Z, a)` (`localDeterminantC_gauge_of_near`,
`LatticeGauge.Abelian.gradient_equivCubicalCell_symm`). -/
theorem localDeterminantC_comp_gauge_of_near {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : Function.Surjective β₁) {L ℓ₁ sc : ℕ} [NeZero L]
    [NeZero ℓ₁] (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hL : Odd L)
    (hβk : ∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    (hPk : ∀ e e', P e e' ≠ 0 → ∀ x x', β₁ x = e.1 → β₁ x' = e'.1 →
      blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    (hR : ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) e x x',
      penaltyPiece (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (near : Set (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1))))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      (⟨x, μ⟩ : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1))) ∈ near)
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {a a' : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ}
    (ha : ∀ l ∈ near, a' l = a l - (Abelian.gradient (Pi.single · 1) lam l : ℂ)) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z
        (a' ∘ LatticeLink.equivCubicalCell.symm) =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P X' Z
        (a ∘ LatticeLink.equivCubicalCell.symm) :=
  localDeterminantC_gauge_of_near γ w ρ hp hβ₁ hNK hdvd hodd hN3 hsc M Γ b bL q k hlift hL hβk hβ₁k
    hSu hPk hR X' Z
    (LatticeLink.equivCubicalCell.symm ⁻¹' near)
    (fun k hk x μ hx ↦ by
      rw [Set.mem_preimage, LatticeLink.equivCubicalCell_symm_linkEquiv]
      exact hnear k hk x μ hx)
    lam fun l hl ↦ by
      rw [Function.comp_apply, Function.comp_apply, ha _ hl,
        LatticeGauge.Abelian.gradient_equivCubicalCell_symm, hp]

/-- **Aligned blocks lie in one cube**: for aligned blocks `β` of a side `a ∣ s`, two sites of
one block lie in the same cube of side `s`. -/
theorem cubeIndex_eq_of_block_eq {N K a sc : ℕ} (ha : a ∣ sc) {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks a β) {x x' : Fin (n + 1) → ZMod N}
    (hb : β x' = β x) : cubeIndex sc K x' = cubeIndex sc K x := funext fun ν ↦ by
  have hq : (x ν).val / sc = (x' ν).val / sc := by
    obtain ⟨c, rfl⟩ := ha
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ((hβ.2 x' x).1 hb ν).symm]
  simp only [cubeIndex, hq]

/-- **FBM1 Proposition 6.1, local gauge invariance of `Ẽ(Z, ·)` at the walk cubes `□^{~1}`**: with
`X'_k = cubeNeighbours k` (the carrier's walk supports, `K_c = 3^(n+1)`), aligned `L`-blocks
`β` of side `L ℓ₁ ∣ s` containing the blocks of side `L^k` read by `τ_k`, if `a' = a - ∇λ` on the
links based in
the cubes of `Z`, then `Ẽ(Z, a') = Ẽ(Z, a)`: the hypothesis `hnear` of
`localDeterminantC_comp_gauge_of_near` holds at `near = {l | cubeIndex s K l.site ∈ Z}`
(`cubeIndex_eq_of_block_eq`). Every set of links containing those (e.g. the
links within distance one of the cubes of `Z`) gives the same conclusion. -/
theorem localDeterminantC_comp_gauge_of_cubeIndex {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : Function.Surjective β₁) {L ℓ₁ sc : ℕ} [NeZero L]
    [NeZero ℓ₁] (hβ : IsTorusBlocks (L * ℓ₁) β) (hdvd : L * ℓ₁ ∣ sc) (hNK : sc * K = N)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 4 * (L * ℓ₁) < sc)
      (M : ℝ) (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hL : Odd L)
    (hβk : ∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    (hPk : ∀ e e', P e e' ≠ 0 → ∀ x x', β₁ x = e.1 → β₁ x' = e'.1 →
      blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    (hR : ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) e x x',
      penaltyPiece (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (Z : Finset (Fin (n + 1) → ZMod K)) (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {a a' : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ}
    (ha : ∀ l, cubeIndex sc K l.site ∈ Z →
      a' l = a l - (Abelian.gradient (Pi.single · 1) lam l : ℂ)) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P cubeNeighbours Z
        (a' ∘ LatticeLink.equivCubicalCell.symm) =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P cubeNeighbours Z
        (a ∘ LatticeLink.equivCubicalCell.symm) := by
  have hs : 0 < sc := by omega
  exact localDeterminantC_comp_gauge_of_near γ w ρ hp hβ₁ hNK hdvd hodd hN3 hsc M Γ b bL q k hlift
    hL hβk hβ₁k hSu hPk hR cubeNeighbours Z {l | cubeIndex sc K l.site ∈ Z}
    (fun k hk x μ ⟨x', hb, hx'⟩ ↦
      hk (by rw [← cubeIndex_eq_of_block_eq hdvd hβ hb]; exact hx'))
    lam ha

end LocalGauge

section LinearChange

variable {n : ℕ} {s : Type*} [DecidableEq s]

/-- **Analyticity along a linear change of variables**: if `f = g ∘ P` for a linear equivalence
`P` of finite-dimensional spaces of cochains, `f` is analytic at `D` when `g` is analytic at
`P D`. -/
theorem analyticAt_of_forall_eq_comp_linearEquiv {Y Y' : Type*} [Fintype Y] [Fintype Y']
    {f : (Y → ℂ) → ℂ} {g : (Y' → ℂ) → ℂ} (P : (Y → ℂ) ≃ₗ[ℂ] (Y' → ℂ)) {D : Y → ℂ}
    (hg : AnalyticAt ℂ g (P D)) (h : ∀ D, f D = g (P D)) : AnalyticAt ℂ f D := by
  have hP : AnalyticAt ℂ P D :=
    (LinearMap.toContinuousLinearMap (P : (Y → ℂ) →ₗ[ℂ] (Y' → ℂ))).analyticAt D
  have hf : f = g ∘ P := funext h
  rw [hf]
  exact hg.comp hP

end LinearChange

end AffineSignedPerm
