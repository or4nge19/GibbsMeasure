/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SpatialBlock
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Gram
public import GibbsMeasure.Specification.ReflectionPositivity.SlabTransfer

/-!
# The pressure of the coordinate tori

On the rectangular torus `∏ᵢ ℤ/mᵢ` with the antiperiodic background, the partition function
without external field is a trace of powers of one positive operator of the cross-section
([LP1, eq:slab-pressure-trace]): in a time direction `μ`,

`Z(m) = c₀^{m_μ} Tr (X X⋆)^{m_μ}`,

with the source-free slice operator `X = crossX k` of the cross-section `k = (m_ν)_{ν ≠ μ}`, which
does not depend on the time side (`spatialBlock_eq`). Hence, with `u(m) = log Z(m)`
(`cubicPressureLog`), `p u(m^{μ ↦ q}) ≤ q u(m^{μ ↦ p})` for `2 ≤ p ≤ q` and `u` is convex in each
side ([LP1, prop:slab-pressure]: Schatten norms decrease and `log Tr T^s` is convex). The pressure
`f(m) = u(m) / ∏ mᵢ` is non-increasing in each side and converges to its infimum `f_∞` as all sides
tend to infinity.

## Main results

* `CrossSpace k`, `crossX`, `crossTrace`: the cross-section, its source-free slice operator, and
  `Tr (X X⋆)^q`;
* `toReal_shiftedPartition_zero_eq_crossTrace` ([LP1, eq:slab-pressure-trace]): `Z(m) =
  c₀^{m_μ} Tr (X X⋆)^{m_μ}` for `m_μ ≥ 2`;
* `hasAntitoneRatioOn_cubicPressureLog`, `isSeparatelyConvexOn_cubicPressureLog`: the ratio and
  convexity properties of `log Z` in each side, on the sides `≥ 2`;
* `cubicPressure_antitone`, `tendsto_cubicPressure_atTop`, `tendsto_cubicPressure_of_tendsto`
  ([LP1, prop:slab-pressure], first part): the pressure `f = cubicPressure` is non-increasing in
  each side and converges, as all sides tend to infinity, to its infimum `f_∞ = cubicPressureInf`
  over the tori of [LP1] (sides `≥ 4`), which is finite (`bddBelow_cubicPressure`) and is also the
  infimum over the sides `≥ 2` (`iInf_cubicPressure_add_two`); `cubicPressureError_le` (the upper
  bound of eq:slab-pressure-error): `f(N/2, 2N, N) - f(N, N, N) ≤ f(N/2, N/2, N/2) - f_∞`.

The partition chain `Z_{C(n)} ≤ Z_{D'} ≤ Z_D ≤ Z_{C(n/2, 2n, n)}` (eq:slab-partition-chain, every
even `n ≥ 8`) is `AbelianGauge.integral_photonFermionWeight_untwisting_chain`, and the whole of
prop:slab-pressure, with `Δ(n) ≥ 0` and the bound `n³ Δ(n)` of the logarithmic ratios, is
`AbelianGauge.cubicPressure_untwisting_chain` (both in `DiagonalMinusHolder`, which identifies the
coordinate tori of the chain with those of `cubicPressureLog`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.4 `prop:slab-pressure`, `eq:slab-pressure-trace`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm
open scoped InnerProductSpace ENNReal

namespace AbelianGauge

/-! ### The cross-section -/

section Cross

variable {n : ℕ}

/-- **The cross-section** `∏ⱼ ℤ/kⱼ` of a coordinate torus. -/
abbrev CrossSpace (k : Fin n → ℕ) := ∀ j : Fin n, ZMod (k j)

/-- The unit steps of the cross-section. -/
def crossSteps (k : Fin n → ℕ) : Fin n → CrossSpace k := fun j ↦ Pi.single j 1

/-- The antiperiodic background of the cross-section: `-1` on the links leaving the last layer. -/
def crossBackground (k : Fin n → ℕ) (b : CubicalCell (CrossSpace k) (Fin n) 1) : Circle :=
  if (linkEquiv.symm b).1 (linkEquiv.symm b).2 = -1 then -1 else 1

variable (k : Fin n → ℕ) [∀ j, NeZero (k j)] (s : Type*) [Fintype s] [DecidableEq s]

/-- The fermion modes of the link plane of the cross-section. -/
abbrev CrossModes := Finset (SlabIndex (s ⊕ s) n (CrossSpace k) ×ₗ Fin 2)

/-- The modes carry the discrete measurable structure. -/
instance : MeasurableSpace (CrossModes k s) := ⊤

instance : MeasurableSingletonClass (CrossModes k s) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

variable {s} (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M r : ℝ)
  (V : unitaryGroup (s ⊕ s) ℂ) (ev : s ⊕ s → ℝ)

/-- **The source-free slice operator of the cross-section** `k`: the slice operator without
magnetic field of the weighted half-slab matrices in the frame `V`, the same for every time cycle
(`slabMatrix_eq`). -/
def crossX : Lp ℂ 2 (sliceMeasure (crossSteps k) r (0 + 1) (CrossModes k s)) →L[ℂ]
    Lp ℂ 2 (sliceMeasure (crossSteps k) r (0 + 1) (CrossModes k s)) :=
  sliceX (crossSteps k) r 0 (slabCharge (s ⊕ s)) 0 0
    (slabMatrix (1 : ZMod 2) (crossSteps k)
      (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
        (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (crossBackground k))

/-- The constant `c₀ = (2π)^{|Y¹|/2} r^{|Y⁰|}` of the measures of one slice. -/
def crossConst : ℝ :=
  √(2 * Real.pi) ^ Fintype.card (CubicalCell (CrossSpace k) (Fin n) 1) *
    r ^ Fintype.card (CubicalCell (CrossSpace k) (Fin n) 0)

theorem crossConst_pos {r : ℝ} (hr : 0 < r) : 0 < crossConst k r := by
  unfold crossConst
  positivity

variable (s) in
/-- A countable Hilbert basis of the mirror space of the cross-section. -/
def crossBasis :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (sliceMeasure (crossSteps k) r (0 + 1)
      (CrossModes k s)))).choose ℂ (Lp ℂ 2 (sliceMeasure (crossSteps k) r (0 + 1)
        (CrossModes k s))) :=
  (exists_hilbertBasis ℂ _).choose_spec.choose

/-- **`Tr (X X⋆)^q`** for the source-free slice operator `X` of the cross-section `k`. -/
def crossTrace (q : ℕ) : ℝ :=
  (∑' j, ‖⟪crossBasis k s r j, ((crossX k σ w ρ M r V ev *
    star (crossX k σ w ρ M r V ev)) ^ q) (crossBasis k s r j)⟫_ℂ‖ₑ).toReal

theorem crossConst_congr {k k' : Fin n → ℕ} [∀ j, NeZero (k j)] [∀ j, NeZero (k' j)]
    (h : k = k') (r : ℝ) : crossConst k r = crossConst k' r := by
  subst h
  rfl

theorem crossTrace_congr {k k' : Fin n → ℕ} [∀ j, NeZero (k j)] [∀ j, NeZero (k' j)]
    (h : k = k') (q : ℕ) :
    crossTrace k σ w ρ M r V ev q = crossTrace k' σ w ρ M r V ev q := by
  subst h
  rfl

/-- **The source-free slice operator is Hilbert–Schmidt.** -/
theorem tsum_enorm_crossX_apply_sq_ne_top {r : ℝ} (hr : 0 < r) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps k) r (0 + 1) (CrossModes k s)))) :
    ∑' i, ‖crossX k σ w ρ M r V ev (b i)‖ₑ ^ 2 ≠ ⊤ := by
  have := sigmaFinite_sliceMeasure (e := crossSteps k) (k := 0 + 1) (I := CrossModes k s) hr
  have hN := measurable_slabMatrix_apply (1 : ZMod 2) (crossSteps k)
    (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (crossBackground k) (r := r)
  have hNC := exists_norm_slabMatrix_le (1 : ZMod 2) (crossSteps k)
    (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (crossBackground k) (r := r)
  have hk := memLp_halfKernelMul hr (slabCharge (s ⊕ s)) 0 0 hN hNC.choose_spec
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_sliceX hk) hk _

end Cross

/-! ### Traces of powers of `X X⋆` -/

/-- A constant word is a power. -/
theorem list_prod_ofFn_const {M : Type*} [Monoid M] (a : M) (N : ℕ) :
    (List.ofFn fun _ : Fin N ↦ a).prod = a ^ N := by
  rw [List.ofFn_const, List.prod_replicate]

section Gram

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **For a Hilbert–Schmidt `X`, the traces of the powers of `X X⋆` are finite nonnegative
reals**: `∑ᵢ ⟪bᵢ, (X X⋆)^q bᵢ⟫ = (Tr (X X⋆)^q).toReal`, `q ≠ 0`. -/
theorem tsum_inner_pow_mul_star_eq (b : HilbertBasis ι ℂ E) {X : E →L[ℂ] E}
    (hX : ∑' i, ‖X (b i)‖ₑ ^ 2 ≠ ⊤) {q : ℕ} (hq : q ≠ 0) :
    ∑' i, ‖⟪b i, ((X * star X) ^ q) (b i)⟫_ℂ‖ₑ ≠ ⊤ ∧
      ∑' i, ⟪b i, ((X * star X) ^ q) (b i)⟫_ℂ =
        ((∑' i, ‖⟪b i, ((X * star X) ^ q) (b i)⟫_ℂ‖ₑ).toReal : ℂ) := by
  have hT : 0 ≤ X * star X := mul_star_self_nonneg X
  have htr1 : ∑' i, ‖⟪b i, (X * star X) (b i)⟫_ℂ‖ₑ ≠ ⊤ := by
    refine ne_of_eq_of_ne (tsum_congr fun i ↦ ?_)
      (ContinuousLinearMap.tsum_enorm_star_apply_sq_ne_top b hX)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.inner_mul_adjoint_apply,
      ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hpow := ne_top_of_le_ne_top (ENNReal.pow_ne_top htr1)
    (ContinuousLinearMap.tsum_enorm_inner_pow_apply_le b hT hq)
  exact ⟨hpow, (ContinuousLinearMap.hasSum_inner_apply_of_nonneg b
    (CStarAlgebra.pow_nonneg _ _ hT) hpow).tsum_eq⟩

/-- If `Tr (X X⋆)^2 ≠ 0` then `Tr (X X⋆) ≠ 0`: `Tr T^2 ≤ (Tr T)^2`. -/
theorem tsum_inner_mul_star_ne_zero (b : HilbertBasis ι ℂ E) {X : E →L[ℂ] E}
    (h : ∑' i, ‖⟪b i, ((X * star X) ^ 2) (b i)⟫_ℂ‖ₑ ≠ 0) :
    ∑' i, ‖⟪b i, ((X * star X) ^ 1) (b i)⟫_ℂ‖ₑ ≠ 0 := fun h0 ↦ by
  rw [pow_one] at h0
  have h2 := ContinuousLinearMap.tsum_enorm_inner_pow_apply_le b (mul_star_self_nonneg X)
    two_ne_zero
  rw [h0, zero_pow two_ne_zero] at h2
  exact h (le_antisymm h2 bot_le)

/-- Replacing a constant word by a power identifies its real partition function. -/
theorem eq_mul_trace_of_const_word (b : HilbertBasis ι ℂ E) {X Y : E →L[ℂ] E}
    {N : ℕ} {Z c t : ℝ}
    (hXY : X = Y)
    (ht : ∑' i, ⟪b i, ((Y * star Y) ^ N) (b i)⟫_ℂ = (t : ℂ))
    (hZ : (Z : ℂ) = (c : ℂ) * ∑' i, ⟪b i,
      (List.ofFn fun _ : Fin N ↦ X ∘L ContinuousLinearMap.adjoint X).prod (b i)⟫_ℂ) :
    Z = c * t := by
  subst X
  apply Complex.ofReal_injective
  rw [hZ, Complex.ofReal_mul, ← ht, list_prod_ofFn_const]
  rfl

/-- Positivity from the second power onwards suffices for all positive powers. -/
theorem tsum_inner_pow_mul_star_ne_zero_ne_top (b : HilbertBasis ι ℂ E) {X : E →L[ℂ] E}
    (hX : ∑' i, ‖X (b i)‖ₑ ^ 2 ≠ ⊤)
    (hpos : ∀ k : ℕ, 2 ≤ k →
      0 < (∑' i, ‖⟪b i, ((X * star X) ^ k) (b i)⟫_ℂ‖ₑ).toReal)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑' i, ‖⟪b i, ((X * star X) ^ q) (b i)⟫_ℂ‖ₑ ≠ 0 ∧
    ∑' i, ‖⟪b i, ((X * star X) ^ q) (b i)⟫_ℂ‖ₑ ≠ ⊤ := by
  refine ⟨?_, (tsum_inner_pow_mul_star_eq b hX (by omega)).1⟩
  rcases hq.eq_or_lt with h | h
  · subst q
    exact tsum_inner_mul_star_ne_zero b (ENNReal.toReal_pos_iff.mp (hpos 2 le_rfl)).1.ne'
  exact (ENNReal.toReal_pos_iff.mp (hpos q h)).1.ne'

/-- Adding a linear term to the log trace preserves both the ratio and convexity bounds. -/
theorem tracePressure_bounds (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E} (hT : 0 ≤ T)
    (h : ∀ k : ℕ, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ 0 ∧
      (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ ⊤)
    (c : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    let u := fun k : ℕ ↦ k * c + Real.log (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ).toReal
    p * u q ≤ q * u p ∧ ∀ k : ℕ, p ≤ k → k ≤ q →
      ((q : ℝ) - p) * u k ≤ ((q : ℝ) - k) * u p + ((k : ℝ) - p) * u q := by
  dsimp only
  constructor
  · linarith only [MeasureTheory.GibbsMeasure.mul_log_trace_pow_le b hT hp hpq
      (fun k hk ↦ (h k hk).2) (fun k hk ↦ (h k hk).1)]
  intro k hpk hkq
  linarith only [MeasureTheory.GibbsMeasure.mul_log_trace_pow_le_add b hT hp hpk hkq
    (fun j hj ↦ (h j hj).2) (fun j hj ↦ (h j hj).1)]

end Gram

/-! ### The pressure trace -/

section TraceBounds

variable {n : ℕ} (k : Fin n → ℕ) [∀ j, NeZero (k j)]
  {s : Type*} [Fintype s] [DecidableEq s] (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ} (V : unitaryGroup (s ⊕ s) ℂ)
  (ev : s ⊕ s → ℝ) (hr : 0 < r)
  (hpos : ∀ j : ℕ, 2 ≤ j → 0 < crossTrace k σ w ρ M r V ev j)

include hr hpos

/-- The nonzero finite range of the extended trace, for any cross-section. -/
theorem crossTrace_tsum_ne_zero_ne_top (j : ℕ) (hj : 1 ≤ j) :
    (∑' i, ‖⟪crossBasis k s r i, ((crossX k σ w ρ M r V ev *
      star (crossX k σ w ρ M r V ev)) ^ j) (crossBasis k s r i)⟫_ℂ‖ₑ) ≠ 0 ∧
    (∑' i, ‖⟪crossBasis k s r i, ((crossX k σ w ρ M r V ev *
      star (crossX k σ w ρ M r V ev)) ^ j) (crossBasis k s r i)⟫_ℂ‖ₑ) ≠ ⊤ := by
  unfold crossTrace at hpos
  exact tsum_inner_pow_mul_star_ne_zero_ne_top (crossBasis k s r)
    (tsum_enorm_crossX_apply_sq_ne_top k σ w ρ M V ev hr _) hpos hj

/-- The pressure bounds for a fixed cross-section with positive trace from power two. -/
theorem crossTrace_pressure_bounds {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    let u := fun j : ℕ ↦ j * Real.log (crossConst k r) + Real.log (crossTrace k σ w ρ M r V ev j)
    p * u q ≤ q * u p ∧ ∀ j : ℕ, p ≤ j → j ≤ q →
      ((q : ℝ) - p) * u j ≤ ((q : ℝ) - j) * u p + ((j : ℝ) - p) * u q := by
  unfold crossTrace
  exact tracePressure_bounds (crossBasis k s r) (mul_star_self_nonneg (crossX k σ w ρ M r V ev))
    (crossTrace_tsum_ne_zero_ne_top k σ w ρ M V ev hr hpos) (Real.log (crossConst k r)) hp hpq

end TraceBounds

section Trace

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {r : ℝ} {V : unitaryGroup (s ⊕ s) ℂ} {ev : s ⊕ s → ℝ}

theorem crossTrace_eq_tsum (k : Fin n → ℕ) [∀ j, NeZero (k j)] (hr : 0 < r) {q : ℕ}
    (hq : q ≠ 0) :
    ∑' j, ⟪crossBasis k s r j, ((crossX k σ w ρ M r V ev *
      star (crossX k σ w ρ M r V ev)) ^ q) (crossBasis k s r j)⟫_ℂ =
        (crossTrace k σ w ρ M r V ev q : ℂ) :=
  (tsum_inner_pow_mul_star_eq _ (tsum_enorm_crossX_apply_sq_ne_top k σ w ρ M V ev hr _) hq).2

/-- The source-free slice in direction `μ` is the operator of its transverse torus.
Its length in direction `μ` does not enter the operator. -/
theorem sliceX_zero_eq_crossX {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)]
    (μ : Fin (n + 1)) :
    sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0 (spatialSlice 0 (slicePullback m μ 0))
      (slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ)) =
      crossX (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev := by
  have hS : slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
      (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
        (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) =
      slabMatrix (r := r) (1 : ZMod 2) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) :=
    funext fun u ↦ slabMatrix_eq _ _ _ _ _ _ _ _ u
  have h0 : spatialSlice 0 (slicePullback m μ 0) = 0 := by
    rw [show slicePullback m μ 0 = 0 from map_zero _]
    rfl
  have hX1 := congrArg₂ (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0) h0 hS
  refine hX1.trans ?_
  unfold crossX
  rfl

/-- **The pressure trace** ([LP1, eq:slab-pressure-trace]): on the rectangular torus `∏ᵢ ℤ/mᵢ`
with the antiperiodic background and `m_μ ≥ 2`, `Z = c₀^{m_μ} Tr (X X⋆)^{m_μ}` with the
source-free slice operator `X` of the cross-section `(m_{μ.succAbove j})_j`. -/
theorem toReal_shiftedPartition_zero_eq_crossTrace {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)]
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw0 : 0 ≤ w 0)
    (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| ≤ 1) (hr : 0 < r) (μ : Fin (n + 1))
    (hm : 2 ≤ m μ)
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) :
    (RandomField.shiftedPartition volume
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
        (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) (r := r)) 0).toReal =
      crossConst (fun j ↦ m (μ.succAbove j)) r ^ m μ *
        crossTrace (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev (m μ) := by
  have hz := toReal_shiftedPartition_zero_eq_trace hσ hσσ hw0 hwl hρ M hr μ hm V hV hev
    (crossBasis (fun j ↦ m (μ.succAbove j)) s r)
  have ht := crossTrace_eq_tsum M (fun j ↦ m (μ.succAbove j)) hr (σ := σ) (w := w)
    (ρ := ρ) (V := V) (ev := ev) (q := m μ) (by omega)
  have hX := sliceX_zero_eq_crossX M (m := m) (r := r) (V := V) (ev := ev)
    (σ := σ) (w := w) (ρ := ρ) μ
  apply Complex.ofReal_injective
  refine hz.trans (Eq.trans ?_ (Complex.ofReal_mul _ _).symm)
  refine congrArg₂ (· * ·) rfl (Eq.trans ?_ ht)
  refine tsum_congr fun j ↦ ?_
  simp only [hX, list_prod_ofFn_const, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]
  unfold sliceSteps crossSteps
  with_reducible_and_instances rfl

end Trace

/-! ### The pressure -/

section Pressure

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M r : ℝ)

/-- **The logarithm of the partition function** of the rectangular torus `∏ᵢ ℤ/mᵢ` with the
antiperiodic background (`0` if a side vanishes). -/
def cubicPressureLog (m : Fin (n + 1) → ℕ) : ℝ :=
  if h : ∀ i, 0 < m i then
    haveI : ∀ i, NeZero (m i) := fun i ↦ ⟨(h i).ne'⟩
    Real.log (RandomField.shiftedPartition volume
      (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
      (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) (r := r)) 0).toReal
  else 0

theorem cubicPressureLog_eq {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] :
    cubicPressureLog σ w ρ M r m = Real.log (RandomField.shiftedPartition volume
      (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
      (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) (r := r)) 0).toReal := by
  rw [cubicPressureLog, dite_eq_left fun i ↦ Nat.pos_of_ne_zero (NeZero.ne (m i))]

/-- **The pressure** `f(m) = log Z(m) / ∏ᵢ mᵢ` of the rectangular torus `∏ᵢ ℤ/mᵢ` with the
antiperiodic background ([LP1, §4.4]). -/
def cubicPressure (m : Fin (n + 1) → ℕ) : ℝ :=
  cubicPressureLog σ w ρ M r m / ∏ i, (m i : ℝ)

/-- **The infinite-volume pressure** `f_∞ = inf f` ([LP1, prop:slab-pressure]), the infimum over
the tori of [LP1]: the sides `≥ 4`, i.e. the period lattices of systole `≥ 4` of [LP1, §2.1]. -/
def cubicPressureInf : ℝ :=
  ⨅ m : {m : Fin (n + 1) → ℕ // ∀ i, 4 ≤ m i}, cubicPressure σ w ρ M r m

variable {σ w ρ M r}

/-- **The pressure trace in one side**: for sides `m ≥ 2` and `q ≥ 2`, the torus with the side `μ`
replaced by `q` has `log Z = q log c₀ + log Tr (X X⋆)^q`, `X` the source-free slice operator of the
cross-section of `m` in the direction `μ`, and `Tr (X X⋆)^q > 0`. -/
theorem cubicPressureLog_update (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r)
    {V : unitaryGroup (s ⊕ s) ℂ} {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) {m : Fin (n + 1) → ℕ} (hm : ∀ i, 2 ≤ m i)
    (μ : Fin (n + 1)) [∀ j, NeZero (m (μ.succAbove j))] {q : ℕ} (hq : 2 ≤ q) :
    cubicPressureLog σ w ρ M r (Function.update m μ q) =
        q * Real.log (crossConst (fun j ↦ m (μ.succAbove j)) r) +
          Real.log (crossTrace (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev q) ∧
      0 < crossTrace (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev q := by
  have hpos : ∀ i, 0 < Function.update m μ q i := fun i ↦ by
    rcases eq_or_ne i μ with rfl | h
    · rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
      have := hm i
      omega
  have : ∀ i, NeZero (Function.update m μ q i) := fun i ↦ ⟨(hpos i).ne'⟩
  have hZ := toReal_shiftedPartition_zero_eq_crossTrace M hσ hσσ hw0 hwl hρ.le hr μ
    (m := Function.update m μ q) (by rw [Function.update_self]; exact hq) hV hev
  have hk : (fun j ↦ Function.update m μ q (μ.succAbove j)) = fun j ↦ m (μ.succAbove j) :=
    funext fun j ↦ Function.update_of_ne (μ.succAbove_ne j) _ _
  rw [crossConst_congr hk, crossTrace_congr σ w ρ M r V ev hk, Function.update_self] at hZ
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  have hZpos : 0 < (RandomField.shiftedPartition volume
      (fieldStrength (fun ν ↦ cubicProjHom (Function.update m μ q) (Pi.single ν 1)) r 1)
      (chamberWeight (cubicProjHom (Function.update m μ q)) σ w ρ M
        (cubicBackground (Function.update m μ q) 1) (r := r)) 0).toReal := by
    rw [toReal_shiftedPartition_photonFermion_zero]
    exact integral_photonFermionWeight_pos _ σ w ρ M _ hr hσσ hw hρ2
  have hc := pow_pos (crossConst_pos (fun j ↦ m (μ.succAbove j)) hr) q
  have ht : 0 < crossTrace (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev q :=
    pos_of_mul_pos_right (hZ ▸ hZpos) hc.le
  refine ⟨?_, ht⟩
  rw [cubicPressureLog_eq, hZ, Real.log_mul hc.ne' ht.ne', Real.log_pow]

/-- **The traces of the powers of `X X⋆` are finite and nonzero** for the cross-section of sides
`m ≥ 2`. -/
theorem crossTrace_ne_zero_ne_top (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r)
    {V : unitaryGroup (s ⊕ s) ℂ} {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) {m : Fin (n + 1) → ℕ} (hm : ∀ i, 2 ≤ m i)
    (μ : Fin (n + 1)) [∀ j, NeZero (m (μ.succAbove j))] {q : ℕ} (hq : 1 ≤ q) :
    ∑' j, ‖⟪crossBasis (fun j ↦ m (μ.succAbove j)) s r j,
        ((crossX (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev *
          star (crossX (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev)) ^ q)
            (crossBasis (fun j ↦ m (μ.succAbove j)) s r j)⟫_ℂ‖ₑ ≠ 0 ∧
      ∑' j, ‖⟪crossBasis (fun j ↦ m (μ.succAbove j)) s r j,
        ((crossX (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev *
          star (crossX (fun j ↦ m (μ.succAbove j)) σ w ρ M r V ev)) ^ q)
            (crossBasis (fun j ↦ m (μ.succAbove j)) s r j)⟫_ℂ‖ₑ ≠ ⊤ := by
  exact crossTrace_tsum_ne_zero_ne_top (fun j ↦ m (μ.succAbove j)) σ w ρ M V ev hr
    (fun _ hk ↦ (cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm μ hk).2)
    q hq

/-- **`p log Z(m^{μ ↦ q}) ≤ q log Z(m^{μ ↦ p})`** for `2 ≤ p ≤ q` on the sides `≥ 2`
([LP1, prop:slab-pressure]: Schatten norms decrease as the exponent increases). -/
theorem hasAntitoneRatioOn_cubicPressureLog (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    HasAntitoneRatioOn (cubicPressureLog σ w ρ M r) (fun _ ↦ 2) := by
  obtain ⟨V, ev, hV, hev⟩ := exists_unitary_conj_diagonal
    (γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν))
    (fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg) (fromBlocks_neg_anticomm hσσ)
  intro m hm μ p q hp hpq
  have hm' : ∀ i, 2 ≤ m i := hm
  have : ∀ j, NeZero (m (μ.succAbove j)) := fun j ↦ ⟨by have := hm' (μ.succAbove j); omega⟩
  have hp' : 2 ≤ p := hp
  obtain ⟨hq_eq, -⟩ := cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ
    (hp'.trans hpq)
  obtain ⟨hp_eq, -⟩ := cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ hp'
  rw [hq_eq, hp_eq]
  exact (crossTrace_pressure_bounds (fun j ↦ m (μ.succAbove j)) σ w ρ M V ev hr
    (fun _ hk ↦ (cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ hk).2)
    (by omega : 1 ≤ p) hpq).1

/-- **`log Z` is convex in each side** on the sides `≥ 2` ([LP1, prop:slab-pressure]: Hölder's
inequality for the traces of powers). -/
theorem isSeparatelyConvexOn_cubicPressureLog (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    IsSeparatelyConvexOn (cubicPressureLog σ w ρ M r) (fun _ ↦ 2) := by
  obtain ⟨V, ev, hV, hev⟩ := exists_unitary_conj_diagonal
    (γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν))
    (fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg) (fromBlocks_neg_anticomm hσσ)
  intro m hm μ p k q hp hpk hkq
  have hm' : ∀ i, 2 ≤ m i := hm
  have : ∀ j, NeZero (m (μ.succAbove j)) := fun j ↦ ⟨by have := hm' (μ.succAbove j); omega⟩
  have hp' : 2 ≤ p := hp
  obtain ⟨hk_eq, -⟩ := cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ
    (hp'.trans hpk)
  obtain ⟨hp_eq, -⟩ := cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ hp'
  obtain ⟨hq_eq, -⟩ := cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ
    ((hp'.trans hpk).trans hkq)
  rw [hk_eq, hp_eq, hq_eq]
  exact (crossTrace_pressure_bounds (fun j ↦ m (μ.succAbove j)) σ w ρ M V ev hr
    (fun _ hk ↦ (cubicPressureLog_update (M := M) hσ hσσ hw hw0 hwl hρ hr hV hev hm' μ hk).2)
    (by omega : 1 ≤ p) (hpk.trans hkq)).2 k hpk hkq

/-- **[LP1, prop:slab-pressure], first part: the pressure is non-increasing in each side**:
`f(m') ≤ f(m)` for `2 ≤ m ≤ m'` sidewise, `f(m) = log Z(m) / ∏ᵢ mᵢ`. -/
theorem cubicPressure_antitone (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r)
    {m m' : Fin (n + 1) → ℕ} (hm : ∀ i, 2 ≤ m i) (hmm' : m ≤ m') :
    cubicPressure σ w ρ M r m' ≤ cubicPressure σ w ρ M r m :=
  div_prod_le_div_prod (fun _ ↦ two_pos)
    (hasAntitoneRatioOn_cubicPressureLog hσ hσσ hw hw0 hwl hρ hr) hm hmm'

/-- **[LP1, prop:slab-pressure], first part: the pressure converges to its infimum** `f_∞` as all
sides tend to infinity. -/
theorem tendsto_cubicPressure (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    Filter.Tendsto (fun k : Fin (n + 1) → ℕ ↦
        cubicPressure σ w ρ M r ((fun _ : Fin (n + 1) ↦ (2 : ℕ)) + k)) Filter.atTop
      (nhds (⨅ k : Fin (n + 1) → ℕ,
        cubicPressure σ w ρ M r ((fun _ : Fin (n + 1) ↦ (2 : ℕ)) + k))) :=
  tendsto_div_prod_add_atTop (fun _ ↦ two_pos)
    (isSeparatelyConvexOn_cubicPressureLog hσ hσσ hw hw0 hwl hρ hr)
    (hasAntitoneRatioOn_cubicPressureLog hσ hσσ hw hw0 hwl hρ hr)

/-- **The pressure is bounded below** on the sides `≥ 2`, uniformly in the volume
([LP1, prop:slab-pressure]: `f_∞ ∈ ℝ`). -/
theorem exists_le_cubicPressure (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    ∃ C, ∀ m : Fin (n + 1) → ℕ, (∀ i, 2 ≤ m i) → C ≤ cubicPressure σ w ρ M r m := by
  obtain ⟨C, hC⟩ := exists_le_div_prod (fun _ ↦ two_pos)
    (isSeparatelyConvexOn_cubicPressureLog (M := M) hσ hσσ hw hw0 hwl hρ hr)
    (hasAntitoneRatioOn_cubicPressureLog (M := M) hσ hσσ hw hw0 hwl hρ hr)
  exact ⟨C, fun m hm ↦ hC m hm⟩

/-- **`f_∞` is finite**: the pressure is bounded below on the sides `≥ 4`. -/
theorem bddBelow_cubicPressure (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    BddBelow (Set.range fun m : {m : Fin (n + 1) → ℕ // ∀ i, 4 ≤ m i} ↦
      cubicPressure σ w ρ M r m) := by
  obtain ⟨C, hC⟩ := exists_le_cubicPressure (M := M) hσ hσσ hw hw0 hwl hρ hr
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨m, hm⟩, rfl⟩
  exact hC m fun i ↦ (hm i).trans' (by norm_num)

theorem cubicPressureInf_le (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r)
    {m : Fin (n + 1) → ℕ} (hm : ∀ i, 4 ≤ m i) :
    cubicPressureInf σ w ρ M r ≤ cubicPressure σ w ρ M r m :=
  ciInf_le (bddBelow_cubicPressure (M := M) hσ hσσ hw hw0 hwl hρ hr) ⟨m, hm⟩

/-- **The infimum over the sides `≥ 2` is `f_∞`**: by the monotonicity in each side, a torus with
a side `< 4` is beaten by the torus with that side raised to `4`. -/
theorem iInf_cubicPressure_add_two (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    ⨅ k : Fin (n + 1) → ℕ, cubicPressure σ w ρ M r ((fun _ : Fin (n + 1) ↦ (2 : ℕ)) + k) =
      cubicPressureInf σ w ρ M r := by
  obtain ⟨C, hC⟩ := exists_le_cubicPressure (M := M) hσ hσσ hw hw0 hwl hρ hr
  have hbdd : BddBelow (Set.range fun k : Fin (n + 1) → ℕ ↦
      cubicPressure σ w ρ M r ((fun _ : Fin (n + 1) ↦ (2 : ℕ)) + k)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hC _ fun i ↦ Nat.le_add_right _ _
  have : Nonempty {m : Fin (n + 1) → ℕ // ∀ i, 4 ≤ m i} := ⟨⟨fun _ ↦ 4, fun _ ↦ le_rfl⟩⟩
  refine le_antisymm (le_ciInf fun m ↦ ?_) (le_ciInf fun k ↦ ?_)
  · obtain ⟨m, hm⟩ := m
    have h := ciInf_le hbdd fun i ↦ m i - 2
    have hm2 : (fun _ : Fin (n + 1) ↦ (2 : ℕ)) + (fun i ↦ m i - 2) = m := funext fun i ↦ by
      change 2 + (m i - 2) = m i
      have := hm i
      omega
    rwa [hm2] at h
  · refine (cubicPressureInf_le (M := M) hσ hσσ hw hw0 hwl hρ hr
      (m := fun i ↦ max (2 + k i) 4) fun i ↦ le_max_right _ _).trans ?_
    exact cubicPressure_antitone (M := M) hσ hσσ hw hw0 hwl hρ hr
      (fun i ↦ Nat.le_add_right _ _) fun i ↦ le_max_left _ _

/-- **The pressure converges to `f_∞` along every family of sides all tending to infinity**
([LP1, prop:slab-pressure]: "convergence in any manner with all sides tending to infinity"). -/
theorem tendsto_cubicPressure_of_tendsto (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r)
    {ι : Type*} {l : Filter ι} {m : ι → Fin (n + 1) → ℕ}
    (hm : ∀ j, Filter.Tendsto (fun i ↦ m i j) l Filter.atTop) :
    Filter.Tendsto (fun i ↦ cubicPressure σ w ρ M r (m i)) l
      (nhds (cubicPressureInf σ w ρ M r)) := by
  have hk : Filter.Tendsto (fun i ↦ fun j ↦ m i j - 2) l Filter.atTop :=
    Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_all.2 fun j ↦
      (Filter.tendsto_atTop.1 (hm j) (b j + 2)).mono fun i hi ↦ by
        change b j ≤ m i j - 2
        omega
  have h2 : ∀ᶠ i in l, (fun _ : Fin (n + 1) ↦ (2 : ℕ)) + (fun j ↦ m i j - 2) = m i :=
    (Filter.eventually_all.2 fun j ↦ Filter.tendsto_atTop.1 (hm j) 2).mono fun i hi ↦
      funext fun j ↦ by
        change 2 + (m i j - 2) = m i j
        have := hi j
        omega
  rw [← iInf_cubicPressure_add_two (M := M) hσ hσσ hw hw0 hwl hρ hr]
  refine ((tendsto_cubicPressure (M := M) hσ hσσ hw hw0 hwl hρ hr).comp hk).congr' ?_
  filter_upwards [h2] with i hi
  simp only [Function.comp_apply, hi]

/-- **[LP1, prop:slab-pressure]: `f(n₁, …) → f_∞` as `min_μ n_μ → ∞`** (`atTop` on the sides: all
of them tend to infinity). -/
theorem tendsto_cubicPressure_atTop (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| < 1) (hr : 0 < r) :
    Filter.Tendsto (cubicPressure σ w ρ M r) Filter.atTop (nhds (cubicPressureInf σ w ρ M r)) :=
  tendsto_cubicPressure_of_tendsto (M := M) hσ hσσ hw hw0 hwl hρ hr (m := id) fun j ↦
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ h j) fun b ↦ ⟨fun _ ↦ b, le_rfl⟩

/-- **The pressure error is at most the pressure excess** ([LP1, eq:slab-pressure-error], the
upper bound): `f(N/2, 2N, N) - f(N, N, N) ≤ f(N/2, N/2, N/2) - f_∞` for `N ≥ 4`. It needs only the
monotonicity in each side. -/
theorem cubicPressureError_le {σ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1) (hr : 0 < r) {N : ℕ}
    (hN : 4 ≤ N) :
    cubicPressure σ w ρ M r ![N / 2, 2 * N, N] - cubicPressure σ w ρ M r ![N, N, N] ≤
      cubicPressure σ w ρ M r ![N / 2, N / 2, N / 2] - cubicPressureInf σ w ρ M r := by
  have h1 := cubicPressure_antitone (M := M) hσ hσσ hw hw0 hwl hρ hr
    (m := ![N / 2, N / 2, N / 2]) (m' := ![N / 2, 2 * N, N])
    (fun i ↦ by fin_cases i <;> simp <;> omega) (fun i ↦ by fin_cases i <;> simp <;> omega)
  have h2 := cubicPressureInf_le (M := M) hσ hσσ hw hw0 hwl hρ hr (m := ![N, N, N])
    (fun i ↦ by fin_cases i <;> simp <;> omega)
  linarith

end Pressure

end AbelianGauge

/-- info: 'AbelianGauge.eq_mul_trace_of_const_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eq_mul_trace_of_const_word

/-- info: 'AbelianGauge.tsum_inner_pow_mul_star_ne_zero_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.tsum_inner_pow_mul_star_ne_zero_ne_top

/-- info: 'AbelianGauge.tracePressure_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.tracePressure_bounds

/-- info: 'AbelianGauge.crossTrace_tsum_ne_zero_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.crossTrace_tsum_ne_zero_ne_top

/-- info: 'AbelianGauge.crossTrace_pressure_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.crossTrace_pressure_bounds

/-- info: 'AbelianGauge.sliceX_zero_eq_crossX' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sliceX_zero_eq_crossX
