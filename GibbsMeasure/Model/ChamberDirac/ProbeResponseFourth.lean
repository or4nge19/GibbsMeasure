/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledResponseFourth
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Model.AbelianGauge.ProbePeriodic
public import GibbsMeasure.Model.AbelianGauge.ProbeQuarticResponse
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusTranslate

/-!
# The free fourth-order coefficient: the fixed-`R` limit for the printed probe

[QED3] `prop:response-fourth`, first line of eq:response-fourth-errors: for the standard chamber
weights, a smooth compactly supported two-form `β` vanishing off the cube `[q, q + D]` and
`R ≥ D + 1`, along `η = R/N`, the quartic logarithmic coefficient `b_ch(η, R)` of the free
determinant ratio with the probe connection `B = ηA_{η,ν}` — `A_{η,ν}` the printed sampled periodic
probe eq:response-periodic-probe — converges to `b_R(f) = -6 tr (S^R iγ·a^R)⁴`:

* `MeasureTheory.Lp.quarticTorusResponse_compSubConst`: translation covariance of the torus
  quartic response, `q₄^R_c(A(· - v)) = q₄^R_{c - v}(A)`;
* `AbelianGauge.probeTorusFourthResponse_translateForm`: hence `b_R` of the translate `β(· - v)` in
  the box `c` is `b_R` of `β` in the box `c - v`;
* `AbelianGauge.abs_tsum_probePotential_cubeAverage_add_sub_le`: at the sites `x + k` and
  `x - e_ν + k` of `(ℤ/n)³` the printed `A_{η,ν}` is `a^R_ν(η(x̂ + k))` up to `7Bη`;
* `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`: the first line of
  eq:response-fourth-errors (`QED3/QED3.tex` 31a47c5 L15936–15939) for the printed sampled probe
  (L15883–15884), host form (quotients with unit steps, Clifford matrices, `ρ, m̄ > 0`), for every
  box `c + [0, R)³` leaving a margin `⅛` around the cube (`b_R` does not depend on the box,
  `probeTorusFourthResponse_eq_of_vanishing`);
* `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe_doubledPauli`: host form of
  `prop:response-fourth` (L15935–15944) for the chamber spin matrices `γ_ν = diag(σ_ν, -σ_ν)`:
  both lines of eq:response-fourth-errors (the second is
  `AbelianGauge.exists_norm_probeTorusFourthResponse_sub_le`, with a constant unchanged by every
  real translate of `β`), the two traces exist (`𝔖₄`) and `b_R(f)`, `b(f)` are real (the
  chirality `[[0, 1], [1, 0]]`);
* `AffineSignedPerm.tendsto_quarticChamberResponse_twoForm`: **[QED3] `prop:response-fourth` at
  the source's hypotheses** (L15866–15899): the canonical quotient `cubicProjHom`, `0 < ρ < 1`,
  `0 < m̄ ≤ 1`, a real smooth compactly supported two-form `β` with a cube `[q, q + D]` containing
  `supp β`, every `R ≥ D + 1`; `b_R(f)` in the box centring the cube, the same in every box
  containing it; every conclusion of L15936–15943, with the exponential `e^{-m̄(R - D_β)}` of
  L15940.

* `AffineSignedPerm.lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol_one`,
  `AffineSignedPerm.tendsto_eSchattenNorm_four_fourierEmbedding_sub_standard`: the `κ = 1`
  (standard weights) forms `R_0 = J S^R_{m̄} J*` of L15988 and eq:short-response-S4.

The source identification holds for every probe position: the response reductions take a
Schwartz potential seen on the box `[0, R)³`, and they are instantiated at the potential
`a[β(· + v)]` of the translate centring the cube in that box, which there equals the shifted
periodization `a^R(· + v)` (`periodise_eq_of_mem`); `b_R` of that translate in the box `[0, R)³`
is `b_R` of `β` in the box `v + [0, R)³` (`probeTorusFourthResponse_translateForm`), hence in
every admissible box. No periodic `a^R` is passed as a Schwartz field.

The proof translates the probe by the lattice vector `ηk_N`, `k_N = ⌊v/η⌋`, which leaves `b_ch`
unchanged (`quarticChamberResponse_translate`), where `v` centres the cube in `[0, R)³`; the
translated field is then uniformly within `13Bη` of the fixed potential `a[β(· + v)]` at the
sites, and `tendsto_quarticChamberResponse` applies.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), §`subsec:response-conventions` and
  `prop:response-fourth` (L15866–16069).
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp SchwartzMap Set
open CubicalCell (linkEquiv)
open CubicalCochain (cubicProjHom cubicProjHom_single)
open scoped Topology ContDiff

noncomputable section

namespace MeasureTheory.Lp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

/-- **Translation covariance of the torus quartic response**: the torus response of the
translate `A(· - v)` in the box `c` is the torus response of `A` in the box `c - v`. -/
theorem quarticTorusResponse_compSubConst (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quarticTorusResponse hγ hM hR c (SchwartzMap.compSubConstCLM ℂ v A) =
      quarticTorusResponse hγ hM hR (fun μ ↦ c μ - v μ) A := by
  unfold quarticTorusResponse
  congr 1
  have hY := (isSchatten_four_diracTorusResolvent hγ hM hR).comp_right four_pos
    (diracTorusVertex hR (fun μ ↦ c μ - v μ) A.toBoundedContinuousFunction)
  have key := ContinuousLinearMap.trace_pow_four_comp_comp_of_comp_eq_id
    (adjoint_boxPhase_comp_boxPhase R halfShift v) hY
  rw [← diracTorusResolvent_comp_diracTorusVertex_compSubConst hγ hM hR c A v] at key
  exact key

end MeasureTheory.Lp

namespace AbelianGauge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}

/-- **`b_R` of a translated probe**: `b_R` of `β(· - v)` in the box `c` is `b_R` of `β` in the
box `c - v`. -/
theorem probeTorusFourthResponse_translateForm (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (v : ProbeSpace) :
    probeTorusFourthResponse hγ hM hR c (contDiff_hasCompactSupport_translateForm hβ v) =
      probeTorusFourthResponse hγ hM hR (fun μ ↦ c μ - v μ) hβ := by
  rw [probeTorusFourthResponse, probeTorusFourthResponse, continuumProbeVertex_translateForm γ hβ v,
    quarticTorusResponse_compSubConst]
  rfl

variable {R : ℝ}

/-- **The printed sampled probe at shifted sites** ([QED3] L16010–16012 at the periodized
probe): for `ηn = R`, a shift `k ∈ ℤ³` and `x ∈ (ℤ/n)³`, `A_{η,ν}(x + k)` and
`A_{η,ν}(x - e_ν + k)` are `a^R_ν(η(x̂ + k))` up to `7Bη` (`x̂ = torusLift x`, `a^R = a[β^R]`,
`B` the second-derivative bound of `β^R`). -/
theorem abs_tsum_probePotential_cubeAverage_add_sub_le (hR : 0 < R)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) {B : ℝ}
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (periodise R (β μ ν))) y| ≤ B) {n : ℕ}
    [NeZero n] {η : ℝ} (hη : 0 < η) (hηn : η * n = R) (x : Fin 3 → ZMod n) (k : Fin 3 → ℤ)
    (ν : Fin 3) :
    |∑' z : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν)) ν
        (fun i ↦ (latticePoint η (ZMod.torusLift (x + cubicProjHom (fun _ ↦ n) k)) +
          (η / 2) • unitVec ν) i + R * z i) -
        continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
          (latticePoint η (ZMod.torusLift x + k))| ≤ 7 * B * η ∧
    |∑' z : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν)) ν
        (fun i ↦ (latticePoint η (ZMod.torusLift (x - Pi.single ν 1 + cubicProjHom (fun _ ↦ n) k)) +
          (η / 2) • unitVec ν) i + R * z i) -
        continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
          (latticePoint η (ZMod.torusLift x + k))| ≤ 7 * B * η := by
  have hβR : ∀ μ ν, ContDiff ℝ ∞ (periodise R (β μ ν)) :=
    fun μ ν ↦ contDiff_periodise hR (hβ μ ν).1 (hβ μ ν).2
  have hβc : ∀ μ ν, Continuous (β μ ν) ∧ HasCompactSupport (β μ ν) :=
    fun μ ν ↦ ⟨(hβ μ ν).1.continuous, (hβ μ ν).2⟩
  have hper := isPeriodicCochain_probeSource (isTorusPeriodic_periodise (β := β) hηn)
  have hsq : 0 < √η := Real.sqrt_pos.2 hη
  have key : ∀ (c : Fin 3 → ZMod n) (y : ProbeLattice), c = cubicProjHom (fun _ ↦ n) y →
      √η * ∑' z : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν)) ν
        (fun i ↦ (latticePoint η (ZMod.torusLift c) + (η / 2) • unitVec ν) i + R * z i) =
        probeSource η (fun μ ν ↦ periodise R (β μ ν)) (linkEquiv (y, ν)) := by
    rintro c y rfl
    exact (torusProbeSource_periodise_link hR hβc η _ ν).symm.trans
      (descend_apply_cubicProjHom hper y _)
  have hdiv : ∀ {S a : ℝ}, |√η * S - √η * a| ≤ 7 * B * η * √η → |S - a| ≤ 7 * B * η := by
    intro S a h
    rw [← mul_sub, abs_mul, abs_of_pos hsq] at h
    exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hsq
  constructor
  · have h := abs_probeSource_link_sub_le hβR hη hB (ZMod.torusLift x + k) ν
    rw [← key (x + cubicProjHom (fun _ ↦ n) k) (ZMod.torusLift x + k)
      (by rw [map_add, cubicProjHom_torusLift])] at h
    exact hdiv h
  · have h := abs_probeSource_link_sub_single_sub_le hβR hη hB (ZMod.torusLift x + k) ν
    rw [← key (x - Pi.single ν 1 + cubicProjHom (fun _ ↦ n) k)
      (ZMod.torusLift x + k - Pi.single ν 1) (by
      rw [map_sub, map_add, cubicProjHom_torusLift, cubicProjHom_single]; abel)] at h
    exact hdiv h

end AbelianGauge

namespace AffineSignedPerm

open AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fixed-`R` limit for a link field given by the printed formula on the links**: if
`A_N(x, ν) = ∑_z a^0_{η,ν}(ηx + ηe_ν/2 + Rz)` ([QED3] eq:response-periodic-probe) at `η = R/N`,
then `b_ch(η, R) → b_R(f)` (first line of eq:response-fourth-errors). -/
theorem tendsto_quarticChamberResponse_of_link_eq
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (2 + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ρ : ℝ} (hρ : 0 < ρ)
    {mbar : ℝ} (hmbar : 0 < mbar) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) {q : Fin 3 → ℝ} {D : ℝ}
    (hβq : ∀ μ ν y, β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D) {R : ℝ} (hR : 0 < R)
    (hDR : D + 1 ≤ R) {c : Fin 3 → ℝ} (hc : ∀ i, c i + 1 / 8 ≤ q i ∧ q i + D + 1 / 8 ≤ c i + R)
    {A : ∀ N : ℕ+, CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1 → ℝ}
    (hAl : ∀ N x ν, A N (linkEquiv (x, ν)) = ∑' z : Fin 3 → ℤ, probePotential (R / (N : ℕ))
      (fun μ ν ↦ cubeAverage (R / (N : ℕ)) (β μ ν)) ν
      (fun i ↦ (latticePoint (R / (N : ℕ)) (ZMod.torusLift x) +
        (R / (N : ℕ) / 2) • unitVec ν) i + R * z i)) :
    Tendsto (fun N : ℕ+ ↦ quarticChamberResponse (p N) γ ![6, 6 * √2, 6 * √2, 6] ρ
        (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
        (constantLink fun _ ↦ Real.pi / (N : ℕ)) (fun b ↦ R / (N : ℕ) * A N b)) atTop
      (𝓝 (probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar hR c
        hβ)) := by
  -- the periodized two-form
  have hβR : ∀ μ ν, ContDiff ℝ ∞ (periodise R (β μ ν)) :=
    fun μ ν ↦ contDiff_periodise hR (hβ μ ν).1 (hβ μ ν).2
  obtain ⟨B, hB⟩ := exists_abs_partialDeriv_partialDeriv_periodise_le hR hβ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0 0 0)
  have hapc : ∀ ν, Continuous (continuumPotential β ν) ∧
      HasCompactSupport (continuumPotential β ν) :=
    fun ν ↦ ⟨(continuous_finsetSum _ fun μ _ ↦ (contDiff_partialDeriv (hβ μ ν).1 μ).continuous).neg,
      hasCompactSupport_neg_sum _ fun μ _ ↦ hasCompactSupport_partialDeriv (hβ μ ν).2 μ⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, ∀ ν y,
      |continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν y| ≤ C₀ := by
    have h : ∀ ν, ∃ C, ∀ y, |periodise R (continuumPotential β ν) y| ≤ C :=
      fun ν ↦ exists_abs_periodise_le hR (hapc ν).1 (hapc ν).2
    choose C hC using h
    refine ⟨∑ ν, C ν, fun ν y ↦ ?_⟩
    rw [continuumPotential_periodise hR hβ]
    exact (hC ν y).trans (Finset.single_le_sum (f := C) (fun ν _ ↦ (abs_nonneg _).trans (hC ν 0))
      (Finset.mem_univ _))
  -- the translation centring the cube in `[0, R)³`
  obtain ⟨vs, hvs⟩ : ∃ vs : ProbeSpace, vs = fun i ↦ q i - (R - D) / 2 := ⟨_, rfl⟩
  have hβ' := contDiff_hasCompactSupport_translateForm hβ (-vs)
  have hsupp : ∀ ν (y : ProbeSpace), continuumPotential β ν (fun i ↦ y i + vs i) ≠ 0 →
      ∀ i, 0 < y i ∧ y i < R := by
    intro ν y hy i
    by_contra h
    refine hy (continuumPotential_eq_zero hβq ν fun hQ ↦ h ?_)
    have := hQ i
    simp only [hvs] at this
    constructor <;> linarith [this.1, this.2]
  have hK4 : ∀ ν (Y : ProbeSpace), (∀ i, 0 ≤ Y i ∧ Y i ≤ R) →
      continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν (Y + vs) =
        continuumPotential (translateForm (-vs) β) ν Y := by
    intro ν Y hY
    rw [continuumPotential_periodise hR hβ, continuumPotential_translateForm]
    have e1 : periodise R (continuumPotential β ν) (Y + vs) =
        periodise R (fun y ↦ continuumPotential β ν fun μ ↦ y μ + vs μ) Y :=
      (periodise_comp_add R (continuumPotential β ν) vs Y).symm
    rw [e1, periodise_eq_of_mem R (hsupp ν) hY]
    congr 1
    funext μ
    simp
  -- the lattice shifts
  have hη : ∀ N : ℕ+, 0 < R / (N : ℕ) := fun N ↦ div_pos hR (Nat.cast_pos.2 N.pos)
  have hηn : ∀ N : ℕ+, R / (N : ℕ) * (N : ℕ) = R :=
    fun N ↦ div_mul_cancel₀ R (Nat.cast_ne_zero.2 N.ne_zero)
  have hηR : ∀ N : ℕ+, R / (N : ℕ) ≤ R := fun N ↦ div_le_self hR.le (Nat.one_le_cast.2 N.pos)
  obtain ⟨k, hk⟩ : ∃ k : ℕ+ → Fin 3 → ℤ, k = fun (N : ℕ+) i ↦ ⌊vs i / (R / (N : ℕ))⌋ := ⟨_, rfl⟩
  have hkv : ∀ N : ℕ+, ‖latticePoint (R / (N : ℕ)) (k N) - vs‖ ≤ R / (N : ℕ) := fun N ↦
    (pi_norm_le_iff_of_nonneg (hη N).le).2 fun i ↦ by
      have h1 := Int.floor_le (vs i / (R / (N : ℕ)))
      have h2 := Int.lt_floor_add_one (vs i / (R / (N : ℕ)))
      have h3 : R / (N : ℕ) * (vs i / (R / (N : ℕ))) = vs i :=
        mul_div_cancel₀ _ (hη N).ne'
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.sub_apply, latticePoint, hk]
      constructor <;> nlinarith [hη N]
  -- the site estimate against the fixed potential `a[β(· + v)]`
  have hsite : ∀ (N : ℕ+) (x : Fin 3 → ZMod (N : ℕ)) ν (S : ℝ),
      |S - continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
        (latticePoint (R / (N : ℕ)) (ZMod.torusLift x + k N))| ≤ 7 * B * (R / (N : ℕ)) →
      |S - probeVectorPotential hβ' ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤
        13 * B * (R / (N : ℕ)) := by
    intro N x ν S hS
    have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    have hY : ∀ i, 0 ≤ latticePoint (R / (N : ℕ)) (ZMod.torusLift x) i ∧
        latticePoint (R / (N : ℕ)) (ZMod.torusLift x) i ≤ R := fun i ↦ by
      simp only [latticePoint, ZMod.torusLift_apply, Int.cast_natCast]
      refine ⟨mul_nonneg (hη N).le (Nat.cast_nonneg _), ?_⟩
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (ZMod.val_lt (x i)).le)
        (hη N).le).trans_eq (hηn N)
    have h4 := hK4 ν _ hY
    have hpt : probeVectorPotential hβ' ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ)) =
        continuumPotential (translateForm (-vs) β) ν
          (latticePoint (R / (N : ℕ)) (ZMod.torusLift x)) := by
      rw [probeVectorPotential_apply]
      congr 1
    have hL := abs_continuumPotential_sub_le hβR hB ν
      (latticePoint (R / (N : ℕ)) (ZMod.torusLift x + k N))
      (latticePoint (R / (N : ℕ)) (ZMod.torusLift x) + vs)
    rw [latticePoint_add, add_sub_add_left_eq_sub] at hL
    rw [hpt, ← h4]
    have hS' := hS
    rw [latticePoint_add] at hS'
    calc |S - continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
          (latticePoint (R / (N : ℕ)) (ZMod.torusLift x) + vs)|
        ≤ |S - continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
            (latticePoint (R / (N : ℕ)) (ZMod.torusLift x) + latticePoint (R / (N : ℕ)) (k N))| +
          |continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
            (latticePoint (R / (N : ℕ)) (ZMod.torusLift x) + latticePoint (R / (N : ℕ)) (k N)) -
            continuumPotential (fun μ ν ↦ periodise R (β μ ν)) ν
              (latticePoint (R / (N : ℕ)) (ZMod.torusLift x) + vs)| := abs_sub_le _ _ _
      _ ≤ 7 * B * (R / (N : ℕ)) + 6 * B * (R / (N : ℕ)) :=
          add_le_add hS' (hL.trans (mul_le_mul_of_nonneg_left (hkv N)
            (mul_nonneg (by norm_num) hB0)))
      _ = 13 * B * (R / (N : ℕ)) := by ring
  -- the shifted field
  have hA' : ∀ (N : ℕ+) x ν, |A N ⟨(linkEquiv (x, ν)).site + cubicProjHom (fun _ ↦ (N : ℕ)) (k N),
      (linkEquiv (x, ν)).dirs⟩ -
        probeVectorPotential hβ' ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤
      13 * B * (R / (N : ℕ)) := fun N x ν ↦ by
    have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    change |A N (linkEquiv (x + cubicProjHom (fun _ ↦ (N : ℕ)) (k N), ν)) - _| ≤ _
    rw [hAl]
    exact hsite N x ν _
      (abs_tsum_probePotential_cubeAverage_add_sub_le hR hβ hB (hη N) (hηn N) x (k N) ν).1
  have hA'' : ∀ (N : ℕ+) x ν, |A N ⟨(linkEquiv (x - p N (Pi.single ν 1), ν)).site +
      cubicProjHom (fun _ ↦ (N : ℕ)) (k N), (linkEquiv (x - p N (Pi.single ν 1), ν)).dirs⟩ -
        probeVectorPotential hβ' ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤
      13 * B * (R / (N : ℕ)) := fun N x ν ↦ by
    have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    change |A N (linkEquiv (x - p N (Pi.single ν 1) + cubicProjHom (fun _ ↦ (N : ℕ)) (k N),
      ν)) - _| ≤ _
    rw [hp, hAl]
    exact hsite N x ν _
      (abs_tsum_probePotential_cubeAverage_add_sub_le hR hβ hB (hη N) (hηn N) x (k N) ν).2
  have hC : ∀ (N : ℕ+) (b : CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1),
      |A N ⟨b.site + cubicProjHom (fun _ ↦ (N : ℕ)) (k N), b.dirs⟩| ≤
      C₀ + 7 * B * R := fun N b ↦ by
    have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    change |A N (linkEquiv (x + cubicProjHom (fun _ ↦ (N : ℕ)) (k N), ν))| ≤ _
    rw [hAl]
    have h := (abs_tsum_probePotential_cubeAverage_add_sub_le hR hβ hB (hη N) (hηn N) x
      (k N) ν).1
    have h' := hC₀ ν (latticePoint (R / (N : ℕ)) (ZMod.torusLift x + k N))
    have h'' : 7 * B * (R / (N : ℕ)) ≤ 7 * B * R :=
      mul_le_mul_of_nonneg_left (hηR N) (mul_nonneg (by norm_num) hB0)
    have aux : ∀ {S a : ℝ}, |S - a| ≤ 7 * B * (R / (N : ℕ)) → |a| ≤ C₀ → |S| ≤ C₀ + 7 * B * R :=
      fun {S a} h1 h2 ↦ by
        have := abs_sub_abs_le_abs_sub S a
        linarith
    exact aux h h'
  have hε : Tendsto (fun N : ℕ+ ↦ 13 * B * (R / (N : ℕ))) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ+ ↦ R / ((N : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat R).comp tendsto_PNat_val_atTop_atTop
    simpa using h.const_mul (13 * B)
  have main := tendsto_quarticChamberResponse hp hγ hγγ sum_smul_bondDirection_standard hρ
    standardWeights_pos hmbar hR (probeVectorPotential hβ')
    (A := fun N b ↦ A N ⟨b.site + cubicProjHom (fun _ ↦ (N : ℕ)) (k N), b.dirs⟩) hC hε hA' hA''
  -- the limit is `b_R(f)`
  have hres : ∀ {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂), M₁ = M₂ →
      diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) h₁ R =
        diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) h₂ R := by
    rintro M₁ M₂ h₁ h₂ rfl
    rfl
  have hvan : ∀ c' : Fin 3 → ℝ, (∀ i, c' i ≤ q i ∧ q i + D < c' i + R) →
      ∀ x ∉ EuclideanSpace.boxIco c' R,
        continuumProbeVertex (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν))) hβ x = 0 := by
    intro c' hc' x hx
    refine continuumProbeVertex_eq_zero _ hβ hβq fun hQ ↦ hx ?_
    intro μ
    exact ⟨(hc' μ).1.trans (hQ μ).1, (hQ μ).2.trans_lt (hc' μ).2⟩
  have hlim : -6 * ((diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
        (div_pos hmbar (lightCoeff_pos standardWeights_pos)) R ∘L
      diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν)))
        (probeVectorPotential hβ')).toBoundedContinuousFunction) ^ 4).trace =
      probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar hR c
        hβ := by
    rw [hres (div_pos hmbar (lightCoeff_pos standardWeights_pos)) hmbar
      (by rw [lightCoeff_standard, div_one])]
    refine ((probeTorusFourthResponse_eq _ hmbar hR 0 hβ').symm.trans ?_)
    rw [probeTorusFourthResponse_translateForm _ hmbar hR 0 hβ (-vs)]
    refine (Eq.trans ?_ (probeTorusFourthResponse_eq_of_vanishing _ hmbar hR hβ
      (hvan vs fun i ↦ ?_) (hvan c fun i ↦ ?_)))
    · congr 1
      funext μ
      simp
    · simp only [hvs]
      constructor <;> linarith
    · constructor <;> linarith [hc i]
  rw [← hlim]
  exact main.congr fun N ↦ quarticChamberResponse_translate (p N) γ _ ρ _ _
    (cubicProjHom (fun _ ↦ (N : ℕ)) (k N)) (constantLink_translate _ _) _

/-- **[QED3] `prop:response-fourth`, first line of eq:response-fourth-errors** (`QED3/QED3.tex`
31a47c5 L15936–15939), host form for the printed sampled probe (L15883–15884): for a quotient
`p_N` with unit steps (the source's is `cubicProjHom`), Hermitian Clifford matrices `γ`, the
standard chamber weights, `ρ > 0`, `m̄ > 0`, smooth compactly supported components `β` vanishing
off the cube `[q, q + D]` and `R ≥ D + 1`, along `η = R/N`, the quartic logarithmic coefficient
`b_ch(η, R) = (log N₀)⁽⁴⁾(0)` of the free determinant ratio with the positive free mass `m = m̄η`
(chamber mass `m̄η + (ρ/2)∑ᵢ wᵢ`), the antiperiodic background and the probe connection
`B = ηA_{η,ν}`, `A_{η,ν}(c) = ∑_z a^0_{η,ν}(ηc + ηe_ν/2 + Rz)` (eq:response-periodic-probe,
`a^0_{η,ν} = -∑_{μ≠ν} δ_{η,μ} J_η β_{μν}`), converges to `b_R(f) = -6 tr (S^R iγ·a^R)⁴`, computed
in any box `c + [0, R)³` leaving a margin `⅛` around the cube. -/
theorem tendsto_quarticChamberResponse_sampledProbe
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (2 + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ρ : ℝ} (hρ : 0 < ρ)
    {mbar : ℝ} (hmbar : 0 < mbar) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) {q : Fin 3 → ℝ} {D : ℝ}
    (hβq : ∀ μ ν y, β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D) {R : ℝ} (hR : 0 < R)
    (hDR : D + 1 ≤ R) {c : Fin 3 → ℝ}
    (hc : ∀ i, c i + 1 / 8 ≤ q i ∧ q i + D + 1 / 8 ≤ c i + R) :
    Tendsto (fun N : ℕ+ ↦ quarticChamberResponse (p N) γ ![6, 6 * √2, 6 * √2, 6] ρ
        (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
        (constantLink fun _ ↦ Real.pi / (N : ℕ))
        (fun b ↦ R / (N : ℕ) * ∑' z : Fin 3 → ℤ, probePotential (R / (N : ℕ))
          (fun μ ν ↦ cubeAverage (R / (N : ℕ)) (β μ ν)) (linkEquiv.symm b).2
          (fun i ↦ (latticePoint (R / (N : ℕ)) (ZMod.torusLift (linkEquiv.symm b).1) +
            (R / (N : ℕ) / 2) • unitVec (linkEquiv.symm b).2) i + R * z i))) atTop
      (𝓝 (probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar hR c
        hβ)) :=
  tendsto_quarticChamberResponse_of_link_eq hp hγ hγγ hρ hmbar hβ hβq hR hDR hc
    (A := fun N b ↦ ∑' z : Fin 3 → ℤ, probePotential (R / (N : ℕ))
      (fun μ ν ↦ cubeAverage (R / (N : ℕ)) (β μ ν)) (linkEquiv.symm b).2
      (fun i ↦ (latticePoint (R / (N : ℕ)) (ZMod.torusLift (linkEquiv.symm b).1) +
        (R / (N : ℕ) / 2) • unitVec (linkEquiv.symm b).2) i + R * z i))
    fun N x ν ↦ by simp only [Equiv.symm_apply_apply]

open MeasureTheory.Lp in
/-- **`R_0 = J S^R J*` at `κ = 1`** ([QED3], proof of `prop:response-fourth`, L15988): the
fibre multiplier `J (m̄ + iγ · P_k)⁻¹ J*` is `J S^R_{m̄} J*`. -/
theorem lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol_one
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {mbar : ℝ}
    (hmbar : 0 < mbar) (R : ℝ) {C : ℝ}
    (hC : ∀ k : Fin 3 → ℤ, ‖toEuclideanCLM (𝕜 := ℂ) (lightLift (n := 2) (Ring.inverse
      (lightDiracSymbol γ 1 mbar fun μ ↦
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ)))‖ ≤ C) :
    lp.diagonal (fun k ↦ toEuclideanCLM (𝕜 := ℂ) (lightLift (n := 2) (Ring.inverse
      (lightDiracSymbol γ 1 mbar fun μ ↦
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ)))) hC =
      lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) (fun _ ↦ le_rfl) ∘L
        diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar R ∘L
        lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit))
          (fun _ ↦ le_rfl) := by
  have hres : ∀ {M₁ : ℝ} (h₁ : 0 < M₁), M₁ = mbar →
      diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) h₁ R =
        diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar R := by
    rintro M₁ h₁ rfl
    rfl
  rw [lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol hγ hγγ one_pos hmbar R hC,
    hres (div_pos hmbar one_pos) (div_one mbar), inv_one, Complex.ofReal_one, one_smul]

open MeasureTheory.Lp in
/-- **eq:short-response-S4 at the standard weights** ([QED3], proof of `prop:response-fourth`,
L15990–15993): `‖ι R_η ι* - J S^R_{m̄} J*‖_{𝔖₄} → 0` along `η = R/N`. -/
theorem tendsto_eSchattenNorm_four_fourierEmbedding_sub_standard
    {p : ∀ N : ℕ+, (Fin 3 → ℤ) →+ (Fin 3 → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin 3 → Matrix s s ℂ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) {mbar : ℝ}
    (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℕ+ ↦ (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ) (Complex.ofReal (R / (N : ℕ)) • Ring.inverse
          (chamberDirac (p N) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (constantLink fun _ ↦ Real.pi / (N : ℕ)))) ∘L
          adjoint (fourierEmbedding (N : ℕ)) -
        lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) (fun _ ↦ le_rfl) ∘L
          diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar R ∘L
          lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit))
            (fun _ ↦ le_rfl)).eSchattenNorm 4) atTop (𝓝 0) := by
  have h := tendsto_eSchattenNorm_four_fourierEmbedding_sub hp hγ hγγ
    sum_smul_bondDirection_standard hρ standardWeights_pos hmbar hR
  have hres : ∀ {M₁ : ℝ} (h₁ : 0 < M₁), M₁ = mbar →
      diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) h₁ R =
        diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ) hmbar R := by
    rintro M₁ h₁ rfl
    rfl
  rw [hres (div_pos hmbar (lightCoeff_pos standardWeights_pos))
    (by rw [lightCoeff_standard, div_one]), lightCoeff_standard, inv_one, Complex.ofReal_one,
    one_smul] at h
  exact h

omit [DecidableEq s] [Fintype s] in
theorem spinLift_neg (A : Matrix s s ℂ) : spinLift (-A) = -spinLift A := by
  ext a b
  simp [spinLift]

/-- The doubled-spin chirality `[[0, 1], [1, 0]]` lifted to the label-free spinors is an
involution anticommuting with the lifted `γ_ν = diag(σ_ν, -σ_ν)`. -/
theorem spinLift_doubledPauliChirality :
    toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2)
        (Fin 2 ⊕ Fin 2) ℂ)) * toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks 0 1 1 0)) = 1 ∧
      ∀ μ : Fin (2 + 1), toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks 0 1 1 0)) *
          toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli μ) 0 0 (-pauli μ))) =
        -(toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli μ) 0 0 (-pauli μ))) *
          toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks 0 1 1 0))) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← map_mul, ← spinLift_mul, fromBlocks_multiply]
    simp [fromBlocks_one, spinLift_one]
  · rw [← map_mul, ← map_mul, ← map_neg, ← spinLift_mul, ← spinLift_mul, ← spinLift_neg,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
    simp

open ComplexConjugate in
/-- **Host form of [QED3] `prop:response-fourth`** (`QED3/QED3.tex` 31a47c5 L15935–15944; proof
L15946–16118; the statement at the source's hypotheses is
`tendsto_quarticChamberResponse_twoForm`), clause by clause:
the first line of eq:response-fourth-errors is `tendsto_quarticChamberResponse_sampledProbe`;
the second (torus removal) is `AbelianGauge.exists_norm_probeTorusFourthResponse_sub_le`;
"the displayed traces exist" is `AbelianGauge.isSchatten_four_continuumProbeTorusVertex`,
`AbelianGauge.isSchatten_four_continuumProbeVertex`; "and are real" is
`AbelianGauge.conj_probeTorusFourthResponse`, `AbelianGauge.conj_probeFourthResponse` at the
chirality `spinLift_doubledPauliChirality`. Stated for every quotient `p_N` with unit steps, the
chamber spin matrices `γ_ν = diag(σ_ν, -σ_ν)`, the standard chamber weights, `ρ > 0`, `m̄ > 0`
(the source fixes `0 < ρ < 1`, `0 < m̄ ≤ 1`; the bounds are not used) and smooth compactly
supported components `β` (no antisymmetry) vanishing off the cube `[q, q + D]`, `D ≥ 0`:

* for every `R ≥ D + 1`, along `η = R/N`, `b_ch(η, R) → b_R(f)` for the printed sampled periodic
  probe, `b_R(f)` computed in any box `c + [0, R)³` leaving a margin `⅛` around the cube; the trace
  of `b_R(f)` exists (`S^R iγ·a^R ∈ 𝔖₄`) and `b_R(f)` is real;
* the trace of `b(f)` exists (`S iγ·a ∈ 𝔖₄`) and `b(f)` is real;
* `|b_R(f) - b(f)| ≤ C e^{-m̄(R - D)}` for `R ≥ D + 1`, with `C` unchanged by every real translate
  of `β` and uniform in the positions of the cube and of the box. -/
theorem tendsto_quarticChamberResponse_sampledProbe_doubledPauli
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {ρ : ℝ} (hρ : 0 < ρ) {mbar : ℝ}
    (hmbar : 0 < mbar) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) {q : Fin 3 → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hβq : ∀ μ ν y, β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D) :
    (∀ (R : ℝ) (hR : 0 < R), D + 1 ≤ R → ∀ c : Fin 3 → ℝ,
      (∀ i, c i + 1 / 8 ≤ q i ∧ q i + D + 1 / 8 ≤ c i + R) →
      Tendsto (fun N : ℕ+ ↦ quarticChamberResponse (p N)
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * ∑' z : Fin 3 → ℤ, probePotential (R / (N : ℕ))
            (fun μ ν ↦ cubeAverage (R / (N : ℕ)) (β μ ν)) (linkEquiv.symm b).2
            (fun i ↦ (latticePoint (R / (N : ℕ)) (ZMod.torusLift (linkEquiv.symm b).1) +
              (R / (N : ℕ) / 2) • unitVec (linkEquiv.symm b).2) i + R * z i))) atTop
        (𝓝 (probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar hR c hβ)) ∧
      (diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar R * diracTorusVertex hR c (continuumProbeVertex
            (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli ν) 0 0 (-pauli ν))))
            hβ).toBoundedContinuousFunction).IsSchatten 4 ∧
      conj (probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar hR c hβ) =
        probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar hR c hβ) ∧
    (diracResolvent (isCliffordFamily_toEuclideanCLM_spinLift
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hmbar *
      mulL 2 volume (continuumProbeVertex
        (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli ν) 0 0 (-pauli ν))))
        hβ).toBoundedContinuousFunction).IsSchatten 4 ∧
    conj (probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hmbar hβ) =
      probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hmbar hβ ∧
    ∃ C, ∀ (v : ProbeSpace) (q' c : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R), D + 1 ≤ R →
      (∀ μ ν y, translateForm v β μ ν y ≠ 0 → ∀ i, q' i ≤ y i ∧ y i ≤ q' i + D) →
      (∀ i, c i + 1 / 8 ≤ q' i ∧ q' i + D + 1 / 8 ≤ c i + R) →
        ‖probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
            isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
            hmbar hR c (contDiff_hasCompactSupport_translateForm hβ v) -
          probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
            isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
            hmbar (contDiff_hasCompactSupport_translateForm hβ v)‖ ≤
          C * Real.exp (-(mbar * (R - D))) := by
  obtain ⟨hU2, hUγ⟩ := spinLift_doubledPauliChirality
  have hvan : ∀ (R : ℝ) (c : Fin 3 → ℝ), (∀ i, c i + 1 / 8 ≤ q i ∧ q i + D + 1 / 8 ≤ c i + R) →
      ∀ x ∉ EuclideanSpace.boxIco c R, continuumProbeVertex
        (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli ν) 0 0 (-pauli ν))))
        hβ x = 0 := by
    intro R c hc x hx
    refine continuumProbeVertex_eq_zero _ hβ hβq fun hQ ↦ hx ?_
    intro μ
    exact ⟨by linarith [(hc μ).1, (hQ μ).1], by linarith [(hc μ).2, (hQ μ).2]⟩
  refine ⟨fun R hR hDR c hc ↦ ⟨tendsto_quarticChamberResponse_sampledProbe hp
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hρ hmbar hβ
      hβq hR hDR hc, isSchatten_four_continuumProbeTorusVertex (hM := hmbar) _ hR c hβ
      (hvan R c hc), conj_probeTorusFourthResponse _ hmbar hU2 hUγ hR c hβ (hvan R c hc)⟩,
    isSchatten_four_continuumProbeVertex (hM := hmbar) _ hβ,
    conj_probeFourthResponse _ hmbar hU2 hUγ hβ,
    exists_norm_probeTorusFourthResponse_sub_le _ hmbar hβ hD⟩

open ComplexConjugate in
/-- **[QED3] `prop:response-fourth`** (`QED3/QED3.tex` 31a47c5: statement L15935–15944, setting
L15866–15899, chamber conventions L731–774), at the source's hypotheses: the standard chamber
weights `(6, 6√2, 6√2, 6)` and spin matrices `γ_ν = diag(σ_ν, -σ_ν)`, `0 < ρ < 1`, `0 < m̄ ≤ 1`,
a real smooth compactly supported two-form `β` (`β_{νμ} = -β_{μν}`) and a coordinate cube
`Q = [q, q + D]` of side `D ≥ 0` containing `supp β`; the antiperiodic chamber on the canonical
quotient `ℤ³ → (ℤ/N)³` at `η = R/N` (that is, `R/η ∈ ℕ`), the positive free mass `m = m̄η`
(chamber mass `m̄η + (ρ/2)∑ᵢ wᵢ`) and the probe connection `B = ηA_{η,ν}`, `A_{η,ν}` the sampled
periodic probe eq:response-periodic-probe (L15883–15884):

* for every `R ≥ D + 1`, `b_ch(η, R) → b_R(f) = -6 tr (S^R iγ·a^R)⁴` as `η = R/N ↓ 0`; `b_R(f)` is
  computed in the box `q - (R - D)/2 + [0, R)³` centring `Q`, and is the same in every box
  `c + [0, R)³` containing `Q`; its trace exists (`S^R iγ·a^R ∈ 𝔖₄`) and `b_R(f)` is real;
* the trace of `b(f) = -6 tr (S iγ·a)⁴` exists (`S iγ·a ∈ 𝔖₄`) and `b(f)` is real;
* `|b_R(f) - b(f)| ≤ C e^{-m̄(R - D)}` for every `R ≥ D + 1`, with one `C` for every probe position
  (every real translate `β(· - v)`, whose cube is `Q + v`).

Derived from the host form `tendsto_quarticChamberResponse_sampledProbe_doubledPauli` (quotients
with unit steps, `ρ > 0`, `m̄ > 0`, component arrays, every box with margin `⅛`); the bounds
`ρ < 1`, `m̄ ≤ 1` and the antisymmetry of `β` are not used. -/
theorem tendsto_quarticChamberResponse_twoForm {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) {mbar : ℝ}
    (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (_hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) :
    (∀ (R : ℝ) (hDR : D + 1 ≤ R),
      Tendsto (fun N : ℕ+ ↦ quarticChamberResponse
          (cubicProjHom (fun _ ↦ (N : ℕ)) : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
          (constantLink fun _ ↦ Real.pi / (N : ℕ))
          (fun b ↦ R / (N : ℕ) * ∑' z : Fin 3 → ℤ, probePotential (R / (N : ℕ))
            (fun μ ν ↦ cubeAverage (R / (N : ℕ)) (β μ ν)) (linkEquiv.symm b).2
            (fun i ↦ (latticePoint (R / (N : ℕ)) (ZMod.torusLift (linkEquiv.symm b).1) +
              (R / (N : ℕ) / 2) • unitVec (linkEquiv.symm b).2) i + R * z i))) atTop
        (𝓝 (probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q - fun _ ↦ (R - D) / 2) hβ)) ∧
      (∀ c : Fin 3 → ℝ, (∀ i, c i ≤ q i ∧ q i + D < c i + R) →
        probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR) c hβ =
        probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q - fun _ ↦ (R - D) / 2) hβ) ∧
      (diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 R * diracTorusVertex ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
            (q - fun _ ↦ (R - D) / 2) (continuumProbeVertex
            (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli ν) 0 0 (-pauli ν))))
            hβ).toBoundedContinuousFunction).IsSchatten 4 ∧
      conj (probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q - fun _ ↦ (R - D) / 2) hβ) =
        probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q - fun _ ↦ (R - D) / 2) hβ) ∧
    (diracResolvent (isCliffordFamily_toEuclideanCLM_spinLift
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hmbar.1 *
      mulL 2 volume (continuumProbeVertex
        (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli ν) 0 0 (-pauli ν))))
        hβ).toBoundedContinuousFunction).IsSchatten 4 ∧
    conj (probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hmbar.1
        hβ) =
      probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hmbar.1
        hβ ∧
    ∃ C, ∀ (v : ProbeSpace) (R : ℝ) (hDR : D + 1 ≤ R),
      ‖probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q + v - fun _ ↦ (R - D) / 2) (contDiff_hasCompactSupport_translateForm hβ v) -
        probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 (contDiff_hasCompactSupport_translateForm hβ v)‖ ≤
        C * Real.exp (-(mbar * (R - D))) := by
  have hβq : ∀ μ ν y, β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D := fun μ ν y hy i ↦
    ⟨(hQ μ ν (subset_tsupport _ hy)).1 i, (hQ μ ν (subset_tsupport _ hy)).2 i⟩
  have hcen : ∀ R : ℝ, D + 1 ≤ R → ∀ (q' : Fin 3 → ℝ) (i : Fin 3),
      (q' - fun _ ↦ (R - D) / 2 : Fin 3 → ℝ) i + 1 / 8 ≤ q' i ∧
        q' i + D + 1 / 8 ≤ (q' - fun _ ↦ (R - D) / 2 : Fin 3 → ℝ) i + R := by
    intro R hDR q' i
    simp only [Pi.sub_apply]
    constructor <;> linarith
  have hvan : ∀ (R : ℝ) (c : Fin 3 → ℝ), (∀ i, c i ≤ q i ∧ q i + D < c i + R) →
      ∀ x ∉ EuclideanSpace.boxIco c R, continuumProbeVertex
        (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (fromBlocks (pauli ν) 0 0 (-pauli ν))))
        hβ x = 0 := by
    intro R c hc x hx
    refine continuumProbeVertex_eq_zero _ hβ hβq fun hx' ↦ hx ?_
    intro μ
    exact ⟨(hc μ).1.trans (hx' μ).1, (hx' μ).2.trans_lt (hc μ).2⟩
  have H := tendsto_quarticChamberResponse_sampledProbe_doubledPauli
    (p := fun N ↦ cubicProjHom fun _ ↦ (N : ℕ)) (fun N μ ↦ cubicProjHom_single _ μ) hρ.1
    hmbar.1 hβ hD hβq
  refine ⟨fun R hDR ↦ ?_, H.2.1, H.2.2.1, H.2.2.2.imp fun C hC v R hDR ↦ ?_⟩
  · have hR : 0 < R := (add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR
    have h1 := H.1 R hR hDR (q - fun _ ↦ (R - D) / 2) (hcen R hDR q)
    refine ⟨h1.1, fun c hc ↦ ?_, h1.2.1, h1.2.2⟩
    refine probeTorusFourthResponse_eq_of_vanishing _ hmbar.1 hR hβ (hvan R c hc)
      (hvan R (q - fun _ ↦ (R - D) / 2) fun i ↦ ?_)
    obtain ⟨h₁, h₂⟩ := hcen R hDR q i
    exact ⟨by linarith, by linarith⟩
  · refine hC v (q + v) (q + v - fun _ ↦ (R - D) / 2) R
      ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR) hDR (fun μ ν y hy i ↦ ?_)
      (hcen R hDR (q + v))
    obtain ⟨h₁, h₂⟩ := hβq μ ν (y - v) hy i
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ ⊢
    exact ⟨by linarith, by linarith⟩

end AffineSignedPerm
