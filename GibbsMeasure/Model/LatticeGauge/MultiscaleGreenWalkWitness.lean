/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockSpinNonflat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkLocal

/-!
# A non-flat witness of the hypotheses of the walk expansion of `G'`

Witnesses (no printed counterpart) of the hypotheses of
`LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator` (T. Bałaban, CMP 99
(1985), 389, (3.90)), which contain those of `weightedRowNorm_chartInverse_multiscaleOperator_le`
((3.42) in the row norm) and of `weightedRowNorm_lie_cutoffDiagonal_chartInverse_le` ((3.89)).

* `exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator`: for `d ≥ 2`, `L ≥ 2`,
  `k ≥ 1` and `a > 0`, on the torus `(ℤ/2 L^q)^ι` for some `q`, the two-layer geometry and the
  non-flat field of `exists_twoLayer_plaquetteHolonomy_and_ne_one` (a field that is not constant,
  with a plaquette not `1`), the contour average of the cells, a separation, a decay rate, and a
  cube side `s = L^p` meet every hypothesis, including `M` sufficiently large (`2^d ε₈₉ < 1`) and
  cells of side at most `s / 8`.
* `exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator`: the expansion at that
  witness, with the domains of the cubes the supports of their cutoffs.
* `cosCubePartition_cutoff_bounds`: the cutoffs of the cubes of side `s` meet the cutoff
  hypotheses of `exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le` with constants of
  order `L^k / s`.
* `exists_hypotheses_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`: every hypothesis of the
  level-uniform (3.42) and (3.89) (`exists_weightedRowNorm_chartInverse_multiscaleOperator_le`,
  `exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`) at a non-flat field of depth `2`:
  nested centred boxes `Ω₀ ⊇ Ω₁ ⊇ Ω₂` (a domain sequence, `isDomainSequence_torusBox`) with `Ω₁`
  a proper subset and `Ω₂` nonempty, so that both separations are non-vacuous, the Dirichlet
  domain `S = Ω₀` a proper subset, the local gauges of rs17 §51.5
  (`exists_local_gauge_of_norm_plaquette_le`), and the cutoff of a cube of side `8 L²`, not
  constant.

* `cutoff_bounds_of_abs_sub_le_mul_torusDist`: a cutoff Lipschitz in the `ℓ¹` distance meets the
  cutoff hypotheses of (3.89) in the scales of every geometry.
* `exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le`: the hypotheses of the
  level-uniform (3.42) at the depth-`2` geometry and the averaging hypotheses at the flat geometry,
  for one field (the data of the next three witnesses).
* `exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`: every hypothesis of
  the level-uniform (3.90) from local operators
  (`exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`) at two cubes, one with the
  local geometry `Ω` and the proper Dirichlet domain `Ω₀`, one with the flat geometry (its layers
  differ from those of `Ω`), and the non-constant cutoffs `cos θ`, `sin θ` of a transition of the
  `ℓ¹` distance to `Ω₁`;
  `exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`: the expansion there.

What stays degenerate is said here: in the first two witnesses the geometry has `Ω j` the whole
torus for `j < k` and `Ω k` the block of the origin, so the separation hypothesis is vacuous there;
the fields are constant-curvature fields of one flux quantum (a central `U(1)` background); the
cube side is one side `s` for all layers.
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **Witness of the hypotheses of the walk expansion of `G'`**
(`isUnit_and_hasSum_walkProd_multiscaleOperator`; they contain those of
`weightedRowNorm_chartInverse_multiscaleOperator_le` and
`weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`): for `d ≥ 2` (directions `μ₀ < ν₀`),
`L ≥ 2`, `k ≥ 1` and `a > 0` there are `q`, a geometry `Ω` of depth `k` on `(ℤ/2 L^q)^ι`, a field
`U` that is not constant and has its plaquette at the origin in the plane `(μ₀, ν₀)` not `1`,
`γ > 0` with the contour average of the cells an averaging of the cells with lower bound `γ` at
the coupling `a`, a separation `ϱ > 1`, a rate `ε > 0` with `multiscaleError < 1` and
`2 d log L ≤ (ε / 2)(ϱ - 1)`, and a cube side `s` with `s N' = 2 L^q`, `N' ≥ 2`, `8 L^k ≤ s` and
`2^d ε₈₉ < 1` for the bound `ε₈₉` of `weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`. -/
theorem exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {k : ℕ} (hk : 1 ≤ k) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (q : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)))
      (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)) (γ ϱ ε : ℝ)
      (s N' : ℕ),
      (∃ l l', U l ≠ U l') ∧ plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      IsMultiscaleGeometry L k Ω ∧ 0 < γ ∧
      IsCellAverage L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q contourFamily k Ω U)) a γ ∧
      1 < ϱ ∧
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L 2 q)))).dist x y) ∧
      0 < ε ∧ multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1 ∧
      2 * Fintype.card ι * Real.log L ≤ ε / 2 * (ϱ - 1) ∧
      s * N' = towerSize L 2 q ∧ 0 < s ∧ 2 ≤ N' ∧ 8 * L ^ k ≤ s ∧
      2 ^ Fintype.card ι * (Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k)) *
        (Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
          Fintype.card κ * a * (L ^ (k * Fintype.card ι) * Fintype.card κ)) *
        ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
            layerSumConst (Fintype.card ι) L ε))) < 1 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : 0 < L := by omega
  obtain ⟨γ, ε₁, ϱH, hγ, hε₁, H⟩ := exists_isCellAverage_gaugeAverageKernel_of_plaquette ι κ hL ha
  obtain ⟨ε, hε, -, hE⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  set ϱ := max ϱH (2 + 4 * Fintype.card ι * Real.log L / ε) with hϱdef
  have hX : 0 ≤ 4 * Fintype.card ι * Real.log L / ε := by positivity
  have hϱ2 : 2 + 4 * Fintype.card ι * Real.log L / ε ≤ ϱ := le_max_right _ _
  have hϱ : 1 < ϱ := by linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ ε / 2 * (ϱ - 1) := by
    have h1 : ε / 2 * (4 * Fintype.card ι * Real.log L / ε) =
        2 * Fintype.card ι * Real.log L := by
      rw [show ε / 2 * (4 * Fintype.card ι * Real.log L / ε) =
        2 * Fintype.card ι * Real.log L * (ε / ε) by ring, div_self hε.ne', mul_one]
    calc 2 * Fintype.card ι * Real.log L = ε / 2 * (4 * Fintype.card ι * Real.log L / ε) := h1.symm
      _ ≤ ε / 2 * (ϱ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hLS := layerSumConst_pos (Fintype.card ι) L hL0 hε
  set Y : ℝ := Fintype.card ι * (2 * (L : ℝ) ^ k) *
      (Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
        Fintype.card κ * a * (L ^ (k * Fintype.card ι) * Fintype.card κ)) *
      ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
        ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
          Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
          layerSumConst (Fintype.card ι) L ε)) with hY
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (2 ^ Fintype.card ι * Real.pi * Y) hL1
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (Real.pi / ε₁) hL1
  set p' := p + k + 3 with hp'
  set q := p' + m₀ + k + 1 with hq
  have hkq : k < q := by omega
  have hsmall : Real.pi / ((L : ℝ) ^ (q - k)) ^ 2 ≤ ε₁ := by
    have hmq : m₀ ≤ q - k := by omega
    have h1 : (L : ℝ) ^ m₀ ≤ (L : ℝ) ^ (q - k) := pow_le_pow_right₀ hL1.le hmq
    have h0 : (1 : ℝ) ≤ (L : ℝ) ^ (q - k) := one_le_pow₀ hL1.le
    have h2 : (L : ℝ) ^ (q - k) ≤ ((L : ℝ) ^ (q - k)) ^ 2 := by nlinarith
    have h3 : Real.pi < (L : ℝ) ^ m₀ * ε₁ := (div_lt_iff₀ hε₁).1 hm₀
    have h4 : (L : ℝ) ^ m₀ * ε₁ ≤ ((L : ℝ) ^ (q - k)) ^ 2 * ε₁ :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hε₁.le
    rw [div_le_iff₀ (pow_pos (pow_pos (by linarith) _) 2)]
    linarith
  obtain ⟨Ω, U, hgeom, -, hsep, hU, hne, -, -⟩ :=
    exists_twoLayer_plaquetteHolonomy_and_ne_one (κ := κ) hL hk hkq hμν ϱ
  have hsepH : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱH * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L 2 q)))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hQ := H 2 q k Ω hgeom hkq.le hsepH univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily U _
    (by positivity) hsmall hU
  have hpq : p' ≤ q := by omega
  have hsN : L ^ p' * (L ^ (q - p') * 2) = towerSize L 2 q := by
    rw [towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hpq]
  have h8 : 8 * L ^ k ≤ L ^ p' := by
    calc 8 * L ^ k = 2 ^ 3 * L ^ k := by norm_num
      _ ≤ L ^ 3 * L ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 3)
      _ = L ^ (k + 3) := by ring
      _ ≤ L ^ p' := Nat.pow_le_pow_right hL0 (by omega)
  have hN' : 2 ≤ L ^ (q - p') * 2 := by
    have := Nat.one_le_pow (q - p') L hL0
    omega
  have hspos : (0 : ℝ) < ((L ^ p' : ℕ) : ℝ) := by positivity
  have hsR : 2 ^ Fintype.card ι * Real.pi * Y < ((L ^ p' : ℕ) : ℝ) := by
    push_cast
    exact hp.trans_le (pow_le_pow_right₀ hL1.le (by omega))
  refine ⟨q, Ω, U, γ, ϱ, ε, L ^ p', L ^ (q - p') * 2, exists_ne_of_plaquetteHolonomy_ne_one hne,
    hne, hgeom, hγ, hQ, hϱ, hsep, hε, hE, hcond, hsN, pow_pos hL0 _, hN', h8, ?_⟩
  refine lt_of_eq_of_lt (b := 2 ^ Fintype.card ι * Real.pi * Y / ((L ^ p' : ℕ) : ℝ)) ?_
    ((div_lt_one hspos).2 hsR)
  rw [hY]
  ring

/-- **The walk expansion of `G'` at a non-flat field** (T. Bałaban, CMP 99 (1985), 389,
Theorem 3.7, (3.90), at the witness of
`exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator`): for `d ≥ 2`, `L ≥ 2`, `k ≥ 1`
and `a > 0` there are a torus `(ℤ/2 L^q)^ι`, a geometry of depth `k`, a field that is not
constant, and a cube side `s` with `s N' = 2 L^q`, `N' ≥ 2`, such that the torus operator of the
contour average is invertible and its inverse is the absolutely convergent sum of the walk terms
of the cutoffs of the cubes of side `s`, with the domain of each cube the support of its
cutoff. -/
theorem exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {k : ℕ} (hk : 1 ≤ k) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ}
    (ha : 0 < a) :
    ∃ (q : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)))
      (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)) (s N' : ℕ),
      (∃ l l', U l ≠ U l') ∧ s * N' = towerSize L 2 q ∧ 2 ≤ N' ∧
      IsUnit (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q contourFamily k Ω U)) a) ∧
      HasSum (fun ω : (m : ℕ) × (Fin (m + 1) → (ι → ZMod N')) ↦
        walkProd (fun c ↦ cutoffDiagonal
            (fun x : (ι → ZMod (towerSize L 2 q)) × κ ↦ cosCubePartition s c x.1) *
            chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L 2 q)) × κ //
                x.1 ∈ univ.filter (fun y ↦ cosCubePartition s c y ≠ 0)} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q contourFamily k Ω U)) a).submatrix
                Subtype.val Subtype.val) *
            cutoffDiagonal
              (fun x : (ι → ZMod (towerSize L 2 q)) × κ ↦ cosCubePartition s c x.1))
          (fun c ↦ ⁅cutoffDiagonal
              (fun x : (ι → ZMod (towerSize L 2 q)) × κ ↦ cosCubePartition s c x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q contourFamily k Ω U)) a⁆ *
            chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L 2 q)) × κ //
                x.1 ∈ univ.filter (fun y ↦ cosCubePartition s c y ≠ 0)} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q contourFamily k Ω U)) a).submatrix
                Subtype.val Subtype.val) *
            cutoffDiagonal
              (fun x : (ι → ZMod (towerSize L 2 q)) × κ ↦ cosCubePartition s c x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q contourFamily k Ω U)) a)) := by
  obtain ⟨q, Ω, U, γ, ϱ, ε, s, N', hne, -, hgeom, hγ, hQ, hϱ, hsep, hε, hE, hcond, hsN, hs, hN',
    hsL, hM⟩ :=
    exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator (κ := κ) hL hk hμν ha
  have : NeZero N' := ⟨by omega⟩
  have h := isUnit_and_hasSum_walkProd_multiscaleOperator hgeom ha.le hγ hQ hϱ hsep hε hE hcond
    hsN hs hN' hsL (fun c ↦ univ.filter (fun y ↦ cosCubePartition s c y ≠ 0))
    (fun c x hx ↦ mem_filter.2 ⟨mem_univ x, hx⟩) hM
  exact ⟨q, Ω, U, s, N', hne, hsN, hN', h.1, h.2.1⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator

/-! ### The cube cutoffs and a non-flat witness of the level-uniform bounds -/

namespace LatticeGauge.Multiscale

section CubeCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {L : ℕ}

/-- **The cube cutoffs meet the cutoff hypotheses of (3.89)** with constants of order `L^k / s`:
the cutoff `h_c` of a cube of side `s` has `|h_c| ≤ 1`, differences along a bond at most
`(π d L^k / s) / ℓ(x)`, lattice Laplacian at most `(2 π d² L^{2k} / s) / ℓ(x)²` and variation at
most `2 π d L^k / s` across a cell. For `s = M L^k` all three are `O(M⁻¹)`, for every level. -/
theorem cosCubePartition_cutoff_bounds [NeZero n] (hL : 1 ≤ L) {s : ℕ} (hs : 0 < s) {N : ℕ}
    (c : ι → ZMod N) :
    (∀ x : ι → ZMod n, |cosCubePartition s c x| ≤ 1) ∧
    (∀ x μ, |cosCubePartition s c (x + Pi.single μ 1) - cosCubePartition s c x| ≤
      Real.pi * Fintype.card ι * (L : ℝ) ^ k / s / layerScale L k Ω x) ∧
    (∀ x, |∑ μ, (cosCubePartition s c (x + Pi.single μ 1) +
        cosCubePartition s c (x - Pi.single μ 1) - 2 * cosCubePartition s c x)| ≤
      2 * Real.pi * Fintype.card ι ^ 2 * ((L : ℝ) ^ k) ^ 2 / s / layerScale L k Ω x ^ 2) ∧
    (∀ x y, layerCorner L k Ω x = layerCorner L k Ω y →
      |cosCubePartition s c x - cosCubePartition s c y| ≤
        2 * Real.pi * Fintype.card ι * (L : ℝ) ^ k / s) := by
  have hL0 : 0 < L := hL
  have hℓ : ∀ x : ι → ZMod n, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL0 x
  have hℓk : ∀ x : ι → ZMod n, layerScale L k Ω x ≤ (L : ℝ) ^ k := fun x ↦ layerScale_le_pow hL x
  have hpi : 0 ≤ Real.pi / s := div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
  have hstep : ∀ (x : ι → ZMod n) (v : ι → ZMod n), (∀ ν, circleDist (v ν) ≤ 1) →
      |cosCubePartition s c (x + v) - cosCubePartition s c x| ≤
        Real.pi / s * Fintype.card ι := fun x v hv ↦ by
    refine (abs_cosCubePartition_sub_le s c _ x).trans
      (mul_le_mul_of_nonneg_left ?_ hpi)
    calc ∑ ν, (circleDist ((x + v) ν - x ν) : ℝ) ≤ ∑ _ν : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun ν _ ↦ by
            rw [Pi.add_apply, add_sub_cancel_left]
            exact_mod_cast hv ν
      _ = Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hfwd : ∀ (x : ι → ZMod n) μ,
      |cosCubePartition s c (x + Pi.single μ 1) - cosCubePartition s c x| ≤
      Real.pi / s * Fintype.card ι := fun x μ ↦
    hstep x _ fun ν ↦ circleDist_single_apply_le μ ν
  have hbwd : ∀ (x : ι → ZMod n) μ,
      |cosCubePartition s c (x - Pi.single μ 1) - cosCubePartition s c x| ≤
      Real.pi / s * Fintype.card ι := fun x μ ↦ by
    rw [show x - Pi.single μ 1 = x + -Pi.single μ 1 from sub_eq_add_neg _ _]
    exact hstep x _ fun ν ↦ by
      rw [Pi.neg_apply, circleDist_neg]
      exact circleDist_single_apply_le μ ν
  refine ⟨fun x ↦ abs_le.2 ⟨by linarith [cosCubePartition_nonneg s c x],
      cosCubePartition_le_one s c x⟩, fun x μ ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · refine (hfwd x μ).trans ?_
    rw [div_div, le_div_iff₀ (mul_pos (Nat.cast_pos.2 hs) (hℓ x))]
    calc Real.pi / s * Fintype.card ι * (s * layerScale L k Ω x)
        = Real.pi * Fintype.card ι * layerScale L k Ω x * ((s : ℝ) / s) := by ring
      _ = Real.pi * Fintype.card ι * layerScale L k Ω x := by
          rw [div_self (Nat.cast_pos.2 hs).ne', mul_one]
      _ ≤ Real.pi * Fintype.card ι * (L : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (hℓk x) (by positivity)
  · have hsum : |∑ μ, (cosCubePartition s c (x + Pi.single μ 1) +
        cosCubePartition s c (x - Pi.single μ 1) - 2 * cosCubePartition s c x)| ≤
        2 * Real.pi / s * Fintype.card ι ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ μ, |cosCubePartition s c (x + Pi.single μ 1) +
            cosCubePartition s c (x - Pi.single μ 1) - 2 * cosCubePartition s c x|
          ≤ ∑ _μ : ι, 2 * (Real.pi / s * Fintype.card ι) := Finset.sum_le_sum fun μ _ ↦ by
            rw [show cosCubePartition s c (x + Pi.single μ 1) +
              cosCubePartition s c (x - Pi.single μ 1) - 2 * cosCubePartition s c x =
              (cosCubePartition s c (x + Pi.single μ 1) - cosCubePartition s c x) +
                (cosCubePartition s c (x - Pi.single μ 1) - cosCubePartition s c x) by ring]
            exact (abs_add_le _ _).trans (by linarith [hfwd x μ, hbwd x μ])
        _ = 2 * Real.pi / s * Fintype.card ι ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    refine hsum.trans ?_
    rw [div_div, le_div_iff₀ (mul_pos (Nat.cast_pos.2 hs) (pow_pos (hℓ x) 2))]
    have hℓ2 : layerScale L k Ω x ^ 2 ≤ ((L : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (hℓ x).le (hℓk x) 2
    calc 2 * Real.pi / s * Fintype.card ι ^ 2 * (s * layerScale L k Ω x ^ 2)
        = 2 * Real.pi * Fintype.card ι ^ 2 * layerScale L k Ω x ^ 2 * ((s : ℝ) / s) := by ring
      _ = 2 * Real.pi * Fintype.card ι ^ 2 * layerScale L k Ω x ^ 2 := by
          rw [div_self (Nat.cast_pos.2 hs).ne', mul_one]
      _ ≤ 2 * Real.pi * Fintype.card ι ^ 2 * ((L : ℝ) ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_left hℓ2 (by positivity)
  · refine (abs_cosCubePartition_sub_le s c x y).trans ?_
    calc Real.pi / s * ∑ ν, (circleDist (x ν - y ν) : ℝ)
        ≤ Real.pi / s * ∑ _ν : ι, 2 * (L : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ ↦ by
            exact_mod_cast circleDist_sub_le_of_layerCorner_eq hL hxy ν) hpi
      _ = 2 * Real.pi * Fintype.card ι * (L : ℝ) ^ k / s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

end CubeCutoff

section Transition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {L : ℕ}

omit [DecidableEq ι] in
/-- **The `ℓ¹` distance to a set is `1`-Lipschitz**: `g(x) ≤ g(z) + ‖x - z‖₁` for
`g(x) = min_{y ∈ T} ‖x - y‖₁`. -/
theorem inf'_torusDist_le_inf'_torusDist_add (T : Finset (ι → ZMod n)) (hT : T.Nonempty)
    (x z : ι → ZMod n) :
    T.inf' hT (torusDist x) ≤ T.inf' hT (torusDist z) + torusDist x z := by
  obtain ⟨y, hy, hyz⟩ := Finset.exists_mem_eq_inf' hT (torusDist z)
  rw [hyz]
  exact (Finset.inf'_le _ hy).trans ((torusDist_triangle x z y).trans_eq (add_comm _ _))

/-- **The transition `t ↦ (π/2) min(1, max(0, (t - 1)/W))` is `π / (2W)`-Lipschitz.** -/
theorem abs_pi_div_two_mul_min_max_sub_le {W : ℝ} (hW : 0 < W) (u v : ℝ) :
    |Real.pi / 2 * min 1 (max 0 ((u - 1) / W)) - Real.pi / 2 * min 1 (max 0 ((v - 1) / W))| ≤
      Real.pi / 2 * |u - v| / W := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |min 1 (max 0 ((u - 1) / W)) - min 1 (max 0 ((v - 1) / W))|
      ≤ max |1 - 1| |max 0 ((u - 1) / W) - max 0 ((v - 1) / W)| :=
        abs_min_sub_min_le_max _ _ _ _
    _ = |max 0 ((u - 1) / W) - max 0 ((v - 1) / W)| := by
        rw [sub_self, abs_zero]
        exact max_eq_right (abs_nonneg _)
    _ ≤ |(u - 1) / W - (v - 1) / W| := by
        rw [max_comm 0, max_comm 0]
        exact abs_max_sub_max_le_abs _ _ _
    _ = |u - v| / W := by
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hW]

/-- **The cutoff bounds of (3.89) from a Lipschitz bound**: if `|χ(x) - χ(z)| ≤ c ‖x - z‖₁`,
`c ≥ 0`, then for every multiscale geometry of depth `k`, `|χ(x + e_μ) - χ(x)| ≤ c L^k / ℓ(x)`,
the lattice Laplacian `|Δχ(x)| ≤ 2 d c L^{2k} / ℓ(x)²`, and the variation of `χ` across a cell is
at most `d c L^k` (`torusDist_le_of_layerCorner_eq`). -/
theorem cutoff_bounds_of_abs_sub_le_mul_torusDist [NeZero n] (hgeom : IsMultiscaleGeometry L k Ω)
    {χ : (ι → ZMod n) → ℝ} {c : ℝ} (hc : 0 ≤ c) (hχ : ∀ x z, |χ x - χ z| ≤ c * torusDist x z) :
    (∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ c * (L : ℝ) ^ k / layerScale L k Ω x) ∧
    (∀ x, |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| ≤
      2 * Fintype.card ι * c * ((L : ℝ) ^ k) ^ 2 / layerScale L k Ω x ^ 2) ∧
    (∀ x y, layerCorner L k Ω x = layerCorner L k Ω y →
      |χ x - χ y| ≤ Fintype.card ι * c * (L : ℝ) ^ k) := by
  have hL : 1 ≤ L := hgeom.one_le
  have hℓ : ∀ x : ι → ZMod n, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL x
  have hℓk : ∀ x : ι → ZMod n, layerScale L k Ω x ≤ (L : ℝ) ^ k := fun x ↦ layerScale_le_pow hL x
  have hfwd : ∀ (x : ι → ZMod n) μ, |χ (x + Pi.single μ 1) - χ x| ≤ c := fun x μ ↦ by
    refine (hχ _ _).trans (mul_le_of_le_one_right hc ?_)
    rw [torusDist_comm]
    exact torusDist_add_single_le x μ
  have hbwd : ∀ (x : ι → ZMod n) μ, |χ (x - Pi.single μ 1) - χ x| ≤ c := fun x μ ↦ by
    refine (hχ _ _).trans (mul_le_of_le_one_right hc ?_)
    have h := torusDist_add_single_le (x - Pi.single μ 1) μ
    rwa [sub_add_cancel] at h
  refine ⟨fun x μ ↦ (hfwd x μ).trans ?_, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [le_div_iff₀ (hℓ x)]
    exact mul_le_mul_of_nonneg_left (hℓk x) hc
  · have hsum : |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| ≤
        2 * Fintype.card ι * c := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ μ, |χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x|
          ≤ ∑ _μ : ι, 2 * c := Finset.sum_le_sum fun μ _ ↦ by
            rw [show χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x =
              (χ (x + Pi.single μ 1) - χ x) + (χ (x - Pi.single μ 1) - χ x) by ring]
            exact (abs_add_le _ _).trans (by linarith [hfwd x μ, hbwd x μ])
        _ = 2 * Fintype.card ι * c := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    refine hsum.trans ?_
    rw [le_div_iff₀ (pow_pos (hℓ x) 2)]
    have h2 : layerScale L k Ω x ^ 2 ≤ ((L : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (hℓ x).le (hℓk x) 2
    have h0 : 0 ≤ 2 * (Fintype.card ι : ℝ) * c := by positivity
    exact mul_le_mul_of_nonneg_left h2 h0
  · refine (hχ x y).trans ?_
    have h1 := torusDist_le_of_layerCorner_eq hgeom hxy
    have h2 : (L : ℝ) ^ layer k Ω x ≤ (L : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast hL) (layer_le k Ω x)
    calc c * torusDist x y ≤ c * (Fintype.card ι * (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
            hc
      _ = Fintype.card ι * c * (L : ℝ) ^ k := by ring

end Transition

section UniformWitness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **Witness of the hypotheses of the level-uniform (3.42) at depth `2` and at the flat
geometry** (`exists_weightedRowNorm_chartInverse_multiscaleOperator_le`): for `d ≥ 2` (directions
`μ₀ < ν₀`), `L ≥ 2` and `a > 0` there is `γ > 0` such that for every separation `ϱ₀` and every
`α₀ > 0` there are a torus `(ℤ/L² N)^ι`, `N ≥ 16`, nested centred boxes `Ω₀ ⊇ Ω₁ ⊇ Ω₂` forming a
domain sequence of depth `2` (`isDomainSequence_torusBox`; `Ω₀` and `Ω₁` proper subsets, `Ω₂`
nonempty, every site outside `Ω₁` farther than `ϱ₀ L` from `Ω₂`, every site outside `Ω₀` farther
than `ϱ₀` from `Ω₁`), a field `U` that is not constant and has a plaquette not `1`, `δ ≥ 0` and
`α ≥ 0` with `α + δ ≤ α₀`, such that the contour average of the cells is an averaging kernel
within `δ` of the axial cell sum whose cell matrix is an averaging of the cells with lower bound
`γ` at the coupling `a`, both for `Ω` and for the flat geometry (no domain: every site has layer
`0` and is its own cell), and the field has local gauges at the sites of `Ω₁` (rs17 §51.5,
`exists_local_gauge_of_norm_plaquette_le`). -/
theorem exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ ϱ₀ α₀ : ℝ, 0 < α₀ →
      ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
        (U : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary (𝔼 →L[ℂ] 𝔼)) (δ α : ℝ),
        16 ≤ N ∧ (∃ l l', U l ≠ U l') ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∉ Ω 1) ∧ (Ω 2).Nonempty ∧
        IsMultiscaleGeometry L 2 Ω ∧
        (∀ j, 1 ≤ j → j < 2 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y) ∧
        (∀ x ∉ Ω 0, ∀ y ∈ Ω 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y) ∧
        IsAveragingKernel univ.toList L 2 Ω U (gaugeAverageKernel L N 2 contourFamily 2 Ω U) δ ∧
        0 ≤ δ ∧
        IsCellAverage L 2 Ω U
          (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a γ ∧
        0 ≤ α ∧ α + δ ≤ α₀ ∧
        (∀ x ∈ Ω 1, ∃ g : (ι → ZMod (towerSize L N 2)) → unitary (𝔼 →L[ℂ] 𝔼),
          (∀ l : LatticeLink (ι → ZMod (towerSize L N 2)) ι, torusDist x l.site ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer 2 Ω x →
            ‖(gaugeLink g U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer 2 Ω x) ∧
          ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer 2 Ω x →
            ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer 2 Ω x) ^ 2) ∧
        IsAveragingKernel univ.toList L 2 (fun _ ↦ ∅) U
          (gaugeAverageKernel L N 2 contourFamily 2 (fun _ ↦ ∅) U) δ ∧
        IsCellAverage L 2 (fun _ ↦ ∅) U (cellKernelMatrix L 2 (fun _ ↦ ∅)
          (gaugeAverageKernel L N 2 contourFamily 2 (fun _ ↦ ∅) U)) a γ := by
  classical
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : 0 < L := by omega
  have hL1' : 1 ≤ L := by omega
  have h := exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (MonoidHom.id (unitary (𝔼 →L[ℂ] 𝔼))) zero_le_one (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  obtain ⟨γ, εc, ϱc, hγ, hεc, Hc⟩ := h
  refine ⟨γ, hγ, fun ϱ₀ α₀ hα₀ ↦ ?_⟩
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (𝔼 →L[ℂ] 𝔼) hL1' (3 * comparisonRadius (Fintype.card ι) L)
  set gac := gaugeAverageConst (Fintype.card ι) with hgac
  have hgac0 : 0 ≤ gac := by simp only [hgac, gaugeAverageConst]; positivity
  set ε := min εc (min εg (α₀ / (Cg + gac * (L : ℝ) ^ 2 + 1))) with hεdef
  have hε0 : 0 < ε := lt_min hεc (lt_min hεg (div_pos hα₀ (by positivity)))
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ, G = ⌈max ϱ₀ (max ϱc ϱg)⌉₊ + 1 := ⟨_, rfl⟩
  have hGϱ : max ϱ₀ (max ϱc ϱg) ≤ (G : ℝ) := by
    have h1 := Nat.le_ceil (max ϱ₀ (max ϱc ϱg))
    have h2 : ((⌈max ϱ₀ (max ϱc ϱg)⌉₊ : ℕ) : ℝ) ≤ G := by exact_mod_cast (by omega)
    linarith
  have hϱ₀G : ϱ₀ ≤ G := (le_max_left _ _).trans hGϱ
  have hϱcG : ϱc ≤ G := ((le_max_left _ _).trans (le_max_right _ _)).trans hGϱ
  have hϱgG : ϱg ≤ G := ((le_max_right _ _).trans (le_max_right _ _)).trans hGϱ
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ, P = ⌈4 * Real.pi / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 4 * G + 3 + νg + P + 16 := ⟨_, rfl⟩
  have hN0 : NeZero N := ⟨by omega⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL0
  have hLL2 : L ≤ L ^ 2 := by nlinarith
  have hn : towerSize L N 2 = L ^ 2 * N := towerSize_eq 2
  -- the radii of the boxes
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℕ → ℕ, r 0 = L ^ 2 + G * L + G ∧ r 1 = L ^ 2 + G * L ∧
      r 2 = L ^ 2 :=
    ⟨fun j ↦ if j = 0 then L ^ 2 + G * L + G else if j = 1 then L ^ 2 + G * L else L ^ 2,
      by simp, by simp, by simp⟩
  have h2r : r 0 + r 0 < towerSize L N 2 := by
    have e1 : G * L ≤ G * L ^ 2 := Nat.mul_le_mul_left G hLL2
    have e2 : G ≤ G * L ^ 2 := Nat.le_mul_of_pos_right G (by positivity)
    have e3 : L ^ 2 * (4 * G + 3) ≤ L ^ 2 * N := Nat.mul_le_mul_left _ (by omega)
    rw [hn, hr0]
    nlinarith
  have hr2n : r 2 < towerSize L N 2 := by
    have : r 2 ≤ r 0 := by rw [hr2, hr0]; omega
    omega
  obtain ⟨Ω, hΩj⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)), ∀ j,
      Ω j = torusBox (0 - fun _ ↦ ((r j : ℕ) : ZMod (towerSize L N 2))) (2 * r j) :=
    ⟨_, fun _ ↦ rfl⟩
  have hΩ : IsDomainSequence L N 2 1 (G : ℝ) Ω := by
    rw [show Ω = _ from funext hΩj]
    refine isDomainSequence_torusBox (fun j hj ↦ ?_) (fun _ _ _ ν ↦ ?_) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) (by omega) (fun j hj _ ↦ ?_)
    · rw [hn, one_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow L hj) N
    · simp
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp
      · rw [hr1, one_mul, pow_one]
        exact dvd_add (dvd_pow_self L two_ne_zero) (dvd_mul_left L G)
      · simp [hr2]
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [zero_add, hr1, hr0]
        omega
      · simp only [Nat.reduceAdd, hr2, hr1]
        omega
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [zero_add, hr0, hr1, pow_zero, mul_one]
        rw [show L ^ 2 + G * L + G - (L ^ 2 + G * L) = G by omega]
      · simp only [Nat.reduceAdd, hr1, hr2, pow_one]
        rw [show L ^ 2 + G * L - L ^ 2 = G * L by omega]
        exact_mod_cast le_rfl
  have hgeom : IsMultiscaleGeometry L 2 Ω := hΩ.isMultiscaleGeometry
  have hsepG := hΩ.separated_of_one_le
  have hsepX : ∀ X : ℝ, X ≤ G → ∀ j, 1 ≤ j → j < 2 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      X * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y :=
    fun X hX j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hX (by positivity)) (hsepG j hj hjk x hx y hy)
  have hS : ∀ x ∉ Ω 0, ∀ y ∈ Ω 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y := fun x hx y hy ↦ by
    have h1 := hΩ.separated 0 (by norm_num) x hx y hy
    simp only [pow_zero, mul_one] at h1
    exact lt_of_le_of_lt hϱ₀G h1
  -- a site outside `Ω₀` and a site of `Ω₂`
  have hfar : (fun _ ↦ ((r 0 : ℕ) : ZMod (towerSize L N 2))) ∉ Ω 0 := by
    intro hx
    rw [hΩj, mem_torusBox_iff_val] at hx
    have h1 := hx μ₀
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add] at h1
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt h2r] at h1
    omega
  have hzero : (0 : ι → ZMod (towerSize L N 2)) ∈ Ω 2 := by
    rw [hΩj, mem_torusBox_iff_val]
    intro ν
    simp only [Pi.sub_apply, sub_sub_cancel]
    rw [ZMod.val_natCast_of_lt hr2n, hr2]
    omega
  -- the field
  set ε' : ℝ := 4 * Real.pi / (N : ℝ) ^ 2 with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hε'ε : ε' ≤ ε := by
    have hPN : ((⌈4 * Real.pi / ε⌉₊ : ℕ) : ℝ) ≤ N := by
      rw [← hPdef]
      exact_mod_cast (by omega : P ≤ N)
    have hNP : 4 * Real.pi / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans hPN
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    have h2 : 4 * Real.pi ≤ ε * N := by
      have := (div_le_iff₀ hε0).1 hNP
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [hε', div_le_iff₀ (by positivity)]
    linarith
  have hM3 : 3 ≤ towerSize L N 2 := by
    rw [hn]
    calc 3 ≤ 1 * 16 := by norm_num
      _ ≤ L ^ 2 * N := Nat.mul_le_mul hL2 (by omega)
  have hκ : 4 * Real.pi * ((L : ℝ) ^ 2) ^ 2 ≤ ε' * ((towerSize L N 2 : ℕ) : ℝ) ^ 2 := by
    refine le_of_eq ?_
    rw [hn, hε']
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    ring
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) (k := 2) hM3 hμν hL1' Ω hκ
  obtain ⟨hMk, hQ⟩ := Hc N 2 2 Ω hgeom le_rfl (hsepX ϱc hϱcG) univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily U ε' hε'0
    (hε'ε.trans (min_le_left _ _)) hU
  have hνg : νg * L ^ 2 ≤ towerSize L N 2 := by
    rw [hn, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  -- the flat geometry: no domain, every site of layer `0`
  have hgeom0 : IsMultiscaleGeometry L 2
      (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) :=
    ⟨hL1', hgeom.pow_dvd, fun _ _ _ ↦ Finset.Subset.refl _,
      fun _ _ _ _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  have hU0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        ε' / layerScale L 2 (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) p.site ^ 2 :=
    fun p ↦ by
      have h0 : layer 2 (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) p.site = 0 :=
        Nat.eq_zero_of_not_pos fun h ↦
          Finset.notMem_empty _ (mem_of_le_layer hgeom0.nested le_rfl h)
      rw [layerScale, h0, pow_zero, one_pow, div_one]
      exact (hU p).trans (div_le_self hε'0 (one_le_pow₀ (one_le_layerScale hL1' _)))
  obtain ⟨hMk0, hQ0⟩ := Hc N 2 2 (fun _ ↦ ∅) hgeom0 le_rfl
    (fun _ _ _ _ _ _ hy ↦ absurd hy (Finset.notMem_empty _)) univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily U ε' hε'0
    (hε'ε.trans (min_le_left _ _)) hU0
  refine ⟨N, hN0, Ω, U, 1 * gac * ((L : ℝ) ^ 2 * ε'), Cg * ε', by omega,
    exists_ne_of_plaquetteHolonomy_ne_one hne, hne, ⟨_, hfar⟩,
    ⟨_, fun h ↦ hfar (hΩ.antitone 0 (by norm_num) h)⟩, ⟨0, hzero⟩,
    hgeom, hsepX ϱ₀ hϱ₀G, hS, hMk,
    mul_nonneg (mul_nonneg zero_le_one hgac0) (mul_nonneg (by positivity) hε'0), hQ,
    mul_nonneg hCg hε'0, ?_, fun x _ ↦ ?_, hMk0, hQ0⟩
  · have hle : ε' ≤ α₀ / (Cg + gac * (L : ℝ) ^ 2 + 1) :=
      hε'ε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : (0 : ℝ) < Cg + gac * (L : ℝ) ^ 2 + 1 := by positivity
    have h1 := (le_div_iff₀ hpos).1 hle
    nlinarith [hε'0, mul_nonneg hgac0 (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 2)]
  · obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N 2) 2 Ω hgeom.nested (hsepX ϱg hϱgG) hνg U ε'
      hε'0 (hε'ε.trans ((min_le_right _ _).trans (min_le_left _ _))) hU x
    exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩


/-- **Witness of the hypotheses of the level-uniform (3.42) and (3.89) at depth `2`, with every
separation non-vacuous** (`exists_weightedRowNorm_chartInverse_multiscaleOperator_le`,
`exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`): for `d ≥ 2` (directions `μ₀ < ν₀`),
`L ≥ 2` and `a > 0` there is `γ > 0` such that for every separation `ϱ₀` and every `α₀ > 0` there
are a torus `(ℤ/L² N)^ι`, nested centred boxes `Ω₀ ⊇ Ω₁ ⊇ Ω₂` forming a domain sequence of depth
`2` (`isDomainSequence_torusBox`; `Ω₁` a proper subset, `Ω₂` nonempty, every site outside `Ω₁`
farther than `ϱ₀ L` from `Ω₂`), the Dirichlet domain `S = Ω₀`, a proper subset whose complement
is farther than `ϱ₀` from `Ω₁`, a field `U` that is not constant and has a plaquette not `1`, the
contour average of the cells, an averaging kernel within `δ` of the axial cell sum whose cell
matrix is an averaging of the cells with lower bound `γ` at the coupling `a`, `α ≥ 0` with
`α + δ ≤ α₀` and local gauges at the sites of `Ω₁` (rs17 §51.5,
`exists_local_gauge_of_norm_plaquette_le`), and the cutoff `χ` of a cube of side `8 L²`
(`cosCubePartition`), not constant, with the cutoff bounds of (3.89)
(`cosCubePartition_cutoff_bounds`). -/
theorem exists_hypotheses_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ ϱ₀ α₀ : ℝ, 0 < α₀ →
      ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
        (U : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (S : Finset (ι → ZMod (towerSize L N 2))) (δ α : ℝ)
        (χ : (ι → ZMod (towerSize L N 2)) → ℝ) (ε₁ ε₂ ε₃ : ℝ),
        (∃ l l', U l ≠ U l') ∧ plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        (∃ x, x ∉ S) ∧ (∃ x, x ∉ Ω 1) ∧ (Ω 2).Nonempty ∧ (∃ x y, χ x ≠ χ y) ∧
        IsMultiscaleGeometry L 2 Ω ∧
        (∀ j, 1 ≤ j → j < 2 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y) ∧
        (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y) ∧
        IsAveragingKernel univ.toList L 2 Ω U (gaugeAverageKernel L N 2 contourFamily 2 Ω U) δ ∧
        0 ≤ δ ∧
        IsCellAverage L 2 Ω U
          (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a γ ∧
        0 ≤ α ∧ α + δ ≤ α₀ ∧
        (∀ x ∈ Ω 1, ∃ g : (ι → ZMod (towerSize L N 2)) → unitary (𝔼 →L[ℂ] 𝔼),
          (∀ l : LatticeLink (ι → ZMod (towerSize L N 2)) ι, torusDist x l.site ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer 2 Ω x →
            ‖(gaugeLink g U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer 2 Ω x) ∧
          ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer 2 Ω x →
            ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer 2 Ω x) ^ 2) ∧
        (∀ x, |χ x| ≤ 1) ∧
        (∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ ε₁ / layerScale L 2 Ω x) ∧
        (∀ x, |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| ≤
          ε₂ / layerScale L 2 Ω x ^ 2) ∧
        (∀ x y, layerCorner L 2 Ω x = layerCorner L 2 Ω y → |χ x - χ y| ≤ ε₃) := by
  classical
  have hL1' : 1 ≤ L := by omega
  obtain ⟨γ, hγ, H⟩ :=
    exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le (κ := κ) hL hμν ha
  refine ⟨γ, hγ, fun ϱ₀ α₀ hα₀ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, U, δ, α, hN16, hU, hne, hS', hΩ1, hΩ2, hgeom, hsep, hS, hMk, hδ, hQ, hα,
    hαδ, hloc, -, -⟩ := H ϱ₀ α₀ hα₀
  have hn : towerSize L N 2 = L ^ 2 * N := towerSize_eq 2
  -- the cutoff of a cube of side `8 L²`
  have hs : 0 < 8 * L ^ 2 := by positivity
  obtain ⟨hχ1, hχ2, hχ3, hχ4⟩ := cosCubePartition_cutoff_bounds (n := towerSize L N 2) (k := 2)
    (Ω := Ω) hL1' hs (0 : ι → ZMod 1)
  have hx₀ : cosCubePartition (8 * L ^ 2) (0 : ι → ZMod 1)
      (fun μ ↦ cubeCorner (8 * L ^ 2) (towerSize L N 2) ((0 : ι → ZMod 1) μ) +
        (((8 * L ^ 2) / 2 : ℕ) : ZMod (towerSize L N 2))) = 1 := by
    unfold cosCubePartition
    refine Finset.prod_eq_one fun μ _ ↦ ?_
    rw [sub_self]
    exact cosCutoff_eq_one (by norm_num [circleDist])
  have h16 : 8 * L ^ 2 * 2 ≤ towerSize L N 2 := by
    have := Nat.mul_le_mul_left (L ^ 2) hN16
    rw [hn]
    omega
  have hcd : circleDist ((8 * L ^ 2 : ℕ) : ZMod (towerSize L N 2)) = 8 * L ^ 2 := by
    have h1 := circleDist_intCast_of_le (n := towerSize L N 2) (z := ((8 * L ^ 2 : ℕ) : ℤ))
      (by positivity) (by exact_mod_cast h16)
    rwa [Int.cast_natCast, Int.natAbs_natCast] at h1
  have hx₁ : cosCubePartition (8 * L ^ 2) (0 : ι → ZMod 1)
      ((fun μ ↦ cubeCorner (8 * L ^ 2) (towerSize L N 2) ((0 : ι → ZMod 1) μ) +
        (((8 * L ^ 2) / 2 : ℕ) : ZMod (towerSize L N 2))) +
        Pi.single μ₀ ((8 * L ^ 2 : ℕ) : ZMod (towerSize L N 2))) = 0 := by
    refine cosCubePartition_eq_zero_of_le _ hs _ (μ := μ₀) ?_
    simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    rw [hcd]
    push_cast
    have : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
    linarith
  have hχne : ∃ x y, cosCubePartition (8 * L ^ 2) (0 : ι → ZMod 1) x ≠
      cosCubePartition (8 * L ^ 2) (0 : ι → ZMod 1) (n := towerSize L N 2) y :=
    ⟨_, _, (hx₀.trans_ne one_ne_zero).trans_eq hx₁.symm⟩
  exact ⟨N, hN0, Ω, U, Ω 0, δ, α, cosCubePartition (8 * L ^ 2) (0 : ι → ZMod 1), _, _, _, hU,
    hne, hS', hΩ1, hΩ2, hχne, hgeom, hsep, hS, hMk, hδ, hQ, hα, hαδ, hloc, hχ1, hχ2, hχ3, hχ4⟩

/-- **Witness of the hypotheses of the level-uniform (3.90) from local operators**
(`exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`), every one non-vacuous: for
`d ≥ 2` (directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there is `γ > 0` such that for every `B ≥ 0`,
separation `ϱ₀` and `α₀ > 0` there are, on a torus `(ℤ/L² N)^ι`, the depth-`2` geometry `Ω` and
the non-flat field `U` of `exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le`,
and two cubes: cube `0` with the local geometry `Ω` and the Dirichlet domain `Ω₀` (a proper
subset), cube `1` with the flat geometry (its layers differ from those of `Ω` on `Ω₂`) and the
whole torus; both local geometries are contained in `Ω`. The cutoffs `f₀ = cos θ`, `f₁ = sin θ`,
`θ = (π/2) min(1, max(0, (g - 1)/W))`, `g` the `ℓ¹` distance to `Ω₁`
and `W` an integer width, are not constant, square-sum to `1` and meet
the cutoff bounds of (3.89) with `ε₁ = (π/2) L²/W`, `ε₂ = d π L⁴/W`, `ε₃ = d π L²/(2W)`; the layers
agree on the supports and their bond neighbours, at most `2` cutoffs meet a site or a row, and
`2 ε < 1` for `ε = (d (1 + L²) ε₁ + ε₂ + a ε₃) B √m`. -/
theorem exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ B ϱ₀ α₀ : ℝ, 0 ≤ B → 0 < α₀ →
      ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
        (U : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (Ω' : Fin 2 → ℕ → Finset (ι → ZMod (towerSize L N 2)))
        (S : Fin 2 → Finset (ι → ZMod (towerSize L N 2))) (δ α : Fin 2 → ℝ)
        (f : Fin 2 → (ι → ZMod (towerSize L N 2)) → ℝ) (ε₁ ε₂ ε₃ : ℝ),
        (∃ l l', U l ≠ U l') ∧ plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        (∃ x, x ∉ S 0) ∧ (∃ x, x ∉ Ω 1) ∧ (Ω 2).Nonempty ∧ Ω' 0 = Ω ∧
        (∀ i j, Ω' i j ⊆ Ω j) ∧
        (∃ x, layer 2 (Ω' 1) x ≠ layer 2 Ω x) ∧ (∀ i, ∃ x y, f i x ≠ f i y) ∧
        IsMultiscaleGeometry L 2 Ω ∧ (∀ i, IsMultiscaleGeometry L 2 (Ω' i)) ∧
        (∀ i j, 1 ≤ j → j < 2 → ∀ x ∉ Ω' i j, ∀ y ∈ Ω' i (j + 1), ϱ₀ * (L : ℝ) ^ j <
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y) ∧
        (∀ i, ∀ x ∉ S i, ∀ y ∈ Ω' i 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y) ∧
        (∀ i, IsAveragingKernel univ.toList L 2 (Ω' i) U
          (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U) (δ i)) ∧
        (∀ i, 0 ≤ δ i) ∧
        (∀ i, IsCellAverage L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
          (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a γ) ∧
        (∀ i, 0 ≤ α i) ∧ (∀ i, α i + δ i ≤ α₀) ∧
        (∀ i, ∀ x ∈ Ω' i 1, ∃ g : (ι → ZMod (towerSize L N 2)) → unitary (𝔼 →L[ℂ] 𝔼),
          (∀ l : LatticeLink (ι → ZMod (towerSize L N 2)) ι, torusDist x l.site ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer 2 (Ω' i) x →
            ‖(gaugeLink g U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α i / (L : ℝ) ^ layer 2 (Ω' i) x) ∧
          ∀ z, torusDist x z ≤
              3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer 2 (Ω' i) x →
            ‖linkDivergence (gaugeLink g U) z‖ ≤ α i / ((L : ℝ) ^ layer 2 (Ω' i) x) ^ 2) ∧
        (∀ x, ∑ i, f i x ^ 2 = 1) ∧ (∀ i x, f i x ≠ 0 → x ∈ S i) ∧ (∀ i x, |f i x| ≤ 1) ∧
        (∀ i x μ, |f i (x + Pi.single μ 1) - f i x| ≤ ε₁ / layerScale L 2 (Ω' i) x) ∧
        (∀ i x, |∑ μ, (f i (x + Pi.single μ 1) + f i (x - Pi.single μ 1) - 2 * f i x)| ≤
          ε₂ / layerScale L 2 (Ω' i) x ^ 2) ∧
        (∀ i x y, layerCorner L 2 (Ω' i) x = layerCorner L 2 (Ω' i) y →
          |f i x - f i y| ≤ ε₃) ∧
        (∀ i x, f i x ≠ 0 → layer 2 (Ω' i) x = layer 2 Ω x ∧ ∀ μ,
          layer 2 (Ω' i) (x + Pi.single μ 1) = layer 2 Ω (x + Pi.single μ 1) ∧
          layer 2 (Ω' i) (x - Pi.single μ 1) = layer 2 Ω (x - Pi.single μ 1)) ∧
        (∀ x, ∃ s : Finset (Fin 2), s.card ≤ 2 ∧ ∀ i ∉ s, f i x = 0) ∧
        (∀ x : (ι → ZMod (towerSize L N 2)) × κ, ∃ s : Finset (Fin 2), s.card ≤ 2 ∧
          ∀ i ∉ s, f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N 2)) × κ, f i y.1 ≠ 0 →
            multiscaleOperator L 2 Ω U (cellKernelMatrix L 2 Ω
              (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a x y = 0) ∧
        (2 : ℕ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
          (B * Real.sqrt (Fintype.card κ))) < 1 := by
  classical
  have hL0 : 0 < L := by omega
  have hL1' : 1 ≤ L := by omega
  obtain ⟨γ, hγ, H⟩ :=
    exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le (κ := κ) hL hμν ha
  refine ⟨γ, hγ, fun B ϱ₀ α₀ hB hα₀ ↦ ?_⟩
  -- the width of the transition
  set C : ℝ := Fintype.card ι * (1 + (L : ℝ) ^ 2) * (Real.pi / 2 * (L : ℝ) ^ 2) +
    Fintype.card ι * Real.pi * (L : ℝ) ^ 4 + a * (Fintype.card ι * Real.pi * (L : ℝ) ^ 2 / 2)
    with hC
  have hC0 : 0 ≤ C := by positivity
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ⌈2 * C * (B * Real.sqrt (Fintype.card κ))⌉₊ + 1 := ⟨_, rfl⟩
  have hWpos : (0 : ℝ) < W := by rw [hW]; positivity
  have hWC : 2 * C * (B * Real.sqrt (Fintype.card κ)) < W := by
    rw [hW]
    push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  obtain ⟨N, hN0, Ω, U, δ, α, -, hUne, hne, hS0, hΩ1, hΩ2, hgeom, hsep, hS, hMk, hδ, hQ, hα,
    hαδ, hloc, hMk0, hQ0⟩ := H (max ϱ₀ (W + 1)) α₀ hα₀
  have hΩ1ne : (Ω 1).Nonempty := hΩ2.mono (hgeom.nested 1 le_rfl (by norm_num))
  have hgeom0 : IsMultiscaleGeometry L 2
      (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) :=
    ⟨hL1', hgeom.pow_dvd, fun _ _ _ ↦ Finset.Subset.refl _,
      fun _ _ _ _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  have hflat : ∀ z, layer 2 (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) z = 0 :=
    fun z ↦ Nat.eq_zero_of_not_pos fun h ↦
      Finset.notMem_empty _ (mem_of_le_layer hgeom0.nested le_rfl h)
  have hout : ∀ z, z ∉ Ω 1 → layer 2 Ω z = 0 := fun z hz ↦
    Nat.eq_zero_of_not_pos fun h ↦ hz (mem_of_le_layer hgeom.nested le_rfl h)
  -- the `ℓ¹` distance to `Ω₁` and the transition
  set g : (ι → ZMod (towerSize L N 2)) → ℝ := fun x ↦ (Ω 1).inf' hΩ1ne (torusDist x) with hg
  set θ : (ι → ZMod (towerSize L N 2)) → ℝ :=
    fun x ↦ Real.pi / 2 * min 1 (max 0 ((g x - 1) / W)) with hθ
  have hgL : ∀ x z, |g x - g z| ≤ torusDist x z := fun x z ↦ abs_sub_le_iff.2
    ⟨by linarith [inf'_torusDist_le_inf'_torusDist_add (Ω 1) hΩ1ne x z],
      by linarith [inf'_torusDist_le_inf'_torusDist_add (Ω 1) hΩ1ne z x, torusDist_comm x z]⟩
  have hθL : ∀ x z, |θ x - θ z| ≤ Real.pi / (2 * W) * torusDist x z := fun x z ↦ by
    refine (abs_pi_div_two_mul_min_max_sub_le hWpos (g x) (g z)).trans ?_
    rw [show Real.pi / (2 * W) * torusDist x z = Real.pi / 2 * torusDist x z / W by
      field_simp]
    gcongr
    exact hgL x z
  have hθ0 : ∀ y, g y ≤ 1 → θ y = 0 := fun y hy ↦ by
    change Real.pi / 2 * min 1 (max 0 ((g y - 1) / W)) = 0
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hWpos.le),
      min_eq_right zero_le_one, mul_zero]
  have hθ1 : ∀ x, (W : ℝ) + 1 ≤ g x → θ x = Real.pi / 2 := fun x hx ↦ by
    change Real.pi / 2 * min 1 (max 0 ((g x - 1) / W)) = Real.pi / 2
    rw [min_eq_left (le_max_of_le_right ((one_le_div hWpos).2 (by linarith))), mul_one]
  have hin : ∀ y ∈ Ω 1, g y ≤ 1 := fun y hy ↦
    ((Finset.inf'_le _ hy).trans_eq (torusDist_self y)).trans zero_le_one
  have hfar : ∀ x ∉ Ω 0, (W : ℝ) + 1 ≤ g x := fun x hx ↦ by
    refine Finset.le_inf' hΩ1ne _ fun y hy ↦ ?_
    have h1 := hS x hx y hy
    have h2 : (((addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))).dist x y : ℕ) : ℝ) ≤
        torusNatDist x y := by exact_mod_cast dist_le_torusNatDist x y
    rw [torusDist_eq_torusNatDist]
    linarith [le_max_right ϱ₀ ((W : ℝ) + 1)]
  -- the two cutoffs
  set f₀ : (ι → ZMod (towerSize L N 2)) → ℝ := fun x ↦ Real.cos (θ x) with hf₀
  set f₁ : (ι → ZMod (towerSize L N 2)) → ℝ := fun x ↦ Real.sin (θ x) with hf₁
  have hc0 : 0 ≤ Real.pi / (2 * W) := by positivity
  have hL₀ : ∀ x z, |f₀ x - f₀ z| ≤ Real.pi / (2 * W) * torusDist x z := fun x z ↦
    (Real.abs_cos_sub_cos_le _ _).trans (hθL x z)
  have hL₁ : ∀ x z, |f₁ x - f₁ z| ≤ Real.pi / (2 * W) * torusDist x z := fun x z ↦
    (Real.abs_sin_sub_sin_le _ _).trans (hθL x z)
  -- the cutoff bounds of (3.89) at the two local geometries
  have hb : ∀ (Ω'' : ℕ → Finset (ι → ZMod (towerSize L N 2))), IsMultiscaleGeometry L 2 Ω'' →
      ∀ (χ : (ι → ZMod (towerSize L N 2)) → ℝ),
      (∀ x z, |χ x - χ z| ≤ Real.pi / (2 * W) * torusDist x z) →
      (∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤
        Real.pi / 2 * (L : ℝ) ^ 2 / W / layerScale L 2 Ω'' x) ∧
      (∀ x, |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| ≤
        Fintype.card ι * Real.pi * (L : ℝ) ^ 4 / W / layerScale L 2 Ω'' x ^ 2) ∧
      (∀ x y, layerCorner L 2 Ω'' x = layerCorner L 2 Ω'' y →
        |χ x - χ y| ≤ Fintype.card ι * Real.pi * (L : ℝ) ^ 2 / (2 * W)) := fun Ω'' hΩ'' χ hχ ↦ by
    obtain ⟨h1, h2, h3⟩ := cutoff_bounds_of_abs_sub_le_mul_torusDist hΩ'' hc0 hχ
    refine ⟨fun x μ ↦ (h1 x μ).trans_eq ?_, fun x ↦ (h2 x).trans_eq ?_,
      fun x y hxy ↦ (h3 x y hxy).trans_eq ?_⟩ <;> field_simp
  obtain ⟨hb₀₁, hb₀₂, hb₀₃⟩ := hb Ω hgeom f₀ hL₀
  obtain ⟨hb₁₁, hb₁₂, hb₁₃⟩ := hb _ hgeom0 f₁ hL₁
  -- the support of `f₁` and its bond neighbours lie outside `Ω₁`
  have hsupp₁ : ∀ x, f₁ x ≠ 0 → ∀ z, torusDist x z ≤ 1 → z ∉ Ω 1 := fun x hx z hz hzΩ ↦ by
    have hgx : 1 < g x := by
      by_contra h
      exact hx (by simp only [hf₁, hθ0 x (not_lt.1 h), Real.sin_zero])
    have h1 := inf'_torusDist_le_inf'_torusDist_add (Ω 1) hΩ1ne x z
    have h2 := (Finset.inf'_le (torusDist z) hzΩ).trans_eq (torusDist_self z)
    change g x ≤ g z + torusDist x z at h1
    linarith
  have hlay₁ : ∀ x, f₁ x ≠ 0 → ∀ z, torusDist x z ≤ 1 →
      layer 2 (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) z = layer 2 Ω z :=
    fun x hx z hz ↦ (hflat z).trans (hout z (hsupp₁ x hx z hz)).symm
  have hplus : ∀ (x : ι → ZMod (towerSize L N 2)) μ, torusDist x (x + Pi.single μ 1) ≤ 1 :=
    fun x μ ↦ torusDist_add_single_le x μ
  have hminus : ∀ (x : ι → ZMod (towerSize L N 2)) μ, torusDist x (x - Pi.single μ 1) ≤ 1 :=
    fun x μ ↦ by
      have h := torusDist_add_single_le (x - Pi.single μ 1) μ
      rwa [sub_add_cancel, torusDist_comm] at h
  -- values far and near
  obtain ⟨x₀, hx₀⟩ := hS0
  obtain ⟨y₀, hy₀⟩ := hΩ1ne
  have hθx₀ := hθ1 x₀ (hfar x₀ hx₀)
  have hθy₀ := hθ0 y₀ (hin y₀ hy₀)
  obtain ⟨z₂, hz₂⟩ := hΩ2
  refine ⟨N, hN0, Ω, U, ![Ω, fun _ ↦ ∅], ![Ω 0, univ], fun _ ↦ δ, fun _ ↦ α, ![f₀, f₁],
    Real.pi / 2 * (L : ℝ) ^ 2 / W, Fintype.card ι * Real.pi * (L : ℝ) ^ 4 / W,
    Fintype.card ι * Real.pi * (L : ℝ) ^ 2 / (2 * W), hUne, hne, ⟨x₀, hx₀⟩, hΩ1, ⟨z₂, hz₂⟩, rfl,
    Fin.forall_fin_two.2 ⟨fun _ ↦ subset_rfl, fun _ ↦ empty_subset _⟩, ⟨z₂, ?_⟩, ?_, hgeom, ?_,
    ?_, ?_, ?_, fun _ ↦ hδ, ?_, fun _ ↦ hα, fun _ ↦ hαδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- the flat layer differs from that of `Ω` on `Ω₂`
    change layer 2 (fun _ ↦ (∅ : Finset (ι → ZMod (towerSize L N 2)))) z₂ ≠ layer 2 Ω z₂
    rw [hflat]
    exact (Nat.lt_of_lt_of_le two_pos (Nat.le_findGreatest le_rfl hz₂)).ne
  · -- the cutoffs are not constant
    refine Fin.forall_fin_two.2 ⟨⟨y₀, x₀, ?_⟩, ⟨y₀, x₀, ?_⟩⟩
    · change Real.cos (θ y₀) ≠ Real.cos (θ x₀)
      rw [hθx₀, hθy₀, Real.cos_zero, Real.cos_pi_div_two]
      exact one_ne_zero
    · change Real.sin (θ y₀) ≠ Real.sin (θ x₀)
      rw [hθx₀, hθy₀, Real.sin_zero, Real.sin_pi_div_two]
      exact zero_ne_one
  · exact Fin.forall_fin_two.2 ⟨hgeom, hgeom0⟩
  · refine Fin.forall_fin_two.2 ⟨fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy),
      fun _ _ _ _ _ _ hy ↦ absurd hy (Finset.notMem_empty _)⟩
  · refine Fin.forall_fin_two.2 ⟨fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy),
      fun x hx ↦ absurd (mem_univ x) hx⟩
  · exact Fin.forall_fin_two.2 ⟨hMk, hMk0⟩
  · exact Fin.forall_fin_two.2 ⟨hQ, hQ0⟩
  · exact Fin.forall_fin_two.2 ⟨hloc, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  · intro x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hf₀, hf₁,
      Real.cos_sq_add_sin_sq]
  · refine Fin.forall_fin_two.2 ⟨fun x hx ↦ ?_, fun x _ ↦ mem_univ x⟩
    by_contra hx'
    exact hx (by
      change Real.cos (θ x) = 0
      rw [hθ1 x (hfar x hx'), Real.cos_pi_div_two])
  · exact Fin.forall_fin_two.2 ⟨fun x ↦ Real.abs_cos_le_one _, fun x ↦ Real.abs_sin_le_one _⟩
  · exact Fin.forall_fin_two.2 ⟨hb₀₁, hb₁₁⟩
  · exact Fin.forall_fin_two.2 ⟨hb₀₂, hb₁₂⟩
  · exact Fin.forall_fin_two.2 ⟨hb₀₃, hb₁₃⟩
  · refine Fin.forall_fin_two.2 ⟨fun x _ ↦ ⟨rfl, fun μ ↦ ⟨rfl, rfl⟩⟩, fun x hx ↦ ⟨?_, fun μ ↦
      ⟨hlay₁ x hx _ (hplus x μ), hlay₁ x hx _ (hminus x μ)⟩⟩⟩
    exact hlay₁ x hx x (by rw [torusDist_self]; exact zero_le_one)
  · exact fun x ↦ ⟨univ, by simp, fun i hi ↦ absurd (mem_univ i) hi⟩
  · exact fun x ↦ ⟨univ, by simp, fun i hi ↦ absurd (mem_univ i) hi⟩
  · have hcoef : Fintype.card ι * (1 + (L : ℝ) ^ 2) * (Real.pi / 2 * (L : ℝ) ^ 2 / W) +
        Fintype.card ι * Real.pi * (L : ℝ) ^ 4 / W +
        a * (Fintype.card ι * Real.pi * (L : ℝ) ^ 2 / (2 * W)) = C / W := by
      rw [hC]
      ring
    rw [hcoef, show ((2 : ℕ) : ℝ) * (C / W * (B * Real.sqrt (Fintype.card κ))) =
      2 * C * (B * Real.sqrt (Fintype.card κ)) / W by push_cast; ring]
    exact (div_lt_one hWpos).2 hWC

/-- **The level-uniform (3.90) at a non-flat witness**
(`exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local` at the data of
`exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L² N)^ι`, the depth-`2`
geometry `Ω` with `Ω₀` and `Ω₁` proper, a field `U` that is not constant, two cubes with local
geometries `Ω` and the flat geometry (whose layers differ from those of `Ω`), Dirichlet domains
`Ω₀` and the whole torus, cutoffs that are not constant, `B ≥ 0` and `ε₁, ε₂, ε₃` with
`2 ε < 1`, `ε = (d (1 + L²) ε₁ + ε₂ + a ε₃) B √m`, such that `Δ'_a` (the gauge average kernels
of `Ω`) is invertible, `G' = Δ'_a⁻¹` is the absolutely convergent sum of the walk terms over the
two local propagators, and `∑_y ℓ(y)⁻² |G'(x, y)| ≤ 2 B √m / (1 - 2 ε)` for every row `x`. -/
theorem exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (U : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (Ω' : Fin 2 → ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (S : Fin 2 → Finset (ι → ZMod (towerSize L N 2)))
      (f : Fin 2 → (ι → ZMod (towerSize L N 2)) → ℝ) (B ε₁ ε₂ ε₃ : ℝ),
      (∃ l l', U l ≠ U l') ∧ (∃ x, x ∉ S 0) ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ x, layer 2 (Ω' 1) x ≠ layer 2 Ω x) ∧ (∀ i, ∃ x y, f i x ≠ f i y) ∧ 0 ≤ B ∧
      (2 : ℕ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 ∧
      IsUnit (multiscaleOperator L 2 Ω U
          (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → Fin 2) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
                (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1),
              multiscaleOperator L 2 Ω U
                (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L 2 (Ω' i) U (cellKernelMatrix L 2 (Ω' i)
                (gaugeAverageKernel L N 2 contourFamily 2 (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 2)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L 2 Ω U
          (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a)) ∧
      (weightedRowNorm (fun _ y : (ι → ZMod (towerSize L N 2)) × κ ↦
          (⟨(layerScale L 2 Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L 2 Ω U
            (cellKernelMatrix L 2 Ω (gaugeAverageKernel L N 2 contourFamily 2 Ω U)) a)) : ℝ) ≤
        (2 : ℕ) * (B * Real.sqrt (Fintype.card κ)) /
          (1 - (2 : ℕ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) := by
  classical
  obtain ⟨γ, hγ, H⟩ :=
    exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local (κ := κ) hL hμν ha
  obtain ⟨B, ϱ₀, α₀, hB, hα₀, hT⟩ :=
    exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨N, hN0, Ω, U, Ω', S, δ, α, f, ε₁, ε₂, ε₃, hUne, -, hS0, hΩ1, -, -, -, hlayne, hfne,
    hgeom, hgeom', hsep, hS, hM, hδ, hQ, hα, hαδ, hloc, hpart, hfS, hf, hf₁, hf₂, hf₃, hlay,
    hNₚ, hNₜ, hq⟩ := H B ϱ₀ α₀ hB hα₀
  obtain ⟨h1, h2, h3⟩ := hT N 2 2 Ω hgeom contourFamily univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) U (Fin 2) Ω' S δ α f ε₁ ε₂ ε₃ 2 2 hgeom' hsep hS hM hδ
    hQ hα hαδ hloc hpart hfS hf hf₁ hf₂ hf₃ hlay hNₚ hNₜ hq
  exact ⟨N, hN0, Ω, U, Ω', S, f, B, ε₁, ε₂, ε₃, hUne, hS0, hΩ1, hlayne, hfne, hB, hq, h1, h2,
    h3⟩

end UniformWitness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.cosCubePartition_cutoff_bounds' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.cosCubePartition_cutoff_bounds

/-- info:
'LatticeGauge.Multiscale.exists_hypotheses_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_hypotheses_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le

/-- info:
'LatticeGauge.Multiscale.inf'_torusDist_le_inf'_torusDist_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inf'_torusDist_le_inf'_torusDist_add

/-- info:
'LatticeGauge.Multiscale.abs_pi_div_two_mul_min_max_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.abs_pi_div_two_mul_min_max_sub_le

/-- info:
'LatticeGauge.Multiscale.cutoff_bounds_of_abs_sub_le_mul_torusDist' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.cutoff_bounds_of_abs_sub_le_mul_torusDist

/-- info:
'LatticeGauge.Multiscale.exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_hypotheses_weightedRowNorm_chartInverse_multiscaleOperator_le

/-- info:
'LatticeGauge.Multiscale.exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_hypotheses_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local
