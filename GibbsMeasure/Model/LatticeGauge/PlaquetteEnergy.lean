/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonUniqueness
public import GibbsMeasure.Model.LatticeGauge.VolumeTransfer
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SpecialUnitary
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.GroupTheory.Index

/-!
# The plaquette-energy density of the `SU(n)` Wilson measure

On the lattice `aℤᵈ` of spacing `a`, a gauge field assigns `U(b) ∈ SU(n)` to the positively
oriented bonds; the **plaquette energy** is `a_p(U) = 1 - Re tr U(∂p)/n ∈ [0, 2]`
(`normalizedPlaquetteEnergy`, the carrier's `plaquetteEnergy` `n - Re tr` divided by `n`; for
`SU(2)` it is `1 - ½ tr ∂U(p)`), and the plaquette `p` sits at its
barycentre `x(p) = a(x + ½e_μ + ½e_ν)` (`latticeBarycentre`). The **smeared plaquette-energy
density** of a test `f` is `𝒪_a(f) = a⁻¹ ∑_p f(x(p)) a_p` (`smearedPlaquetteEnergy`).

* `wilsonGibbsStates μ β`: the Gibbs states of the Wilson action `∑_p a_p` at inverse coupling
  `β` over the single-bond prior `μ` (the Haar probability): the Gibbs measures of the carrier's
  Wilson specification `gibbsSpecificationOfAbsolutelySummable (wilsonPotential _ ρ) μ (β / n)`,
  whose plaquette term is `(β / n)(n - Re tr U(∂p)) = β a_p` (`wilsonPotential` uses the energy
  `n - Re tr`). `periodicWilsonGibbsStates μ β`: those invariant under a finite-index subgroup of
  the lattice translations (`IsLatticePeriodic`).
* On the cubic torus `aℤᵈ / 2Naℤᵈ` (`(ℤ/2N)ᵈ`, sites `a x`, `x ∈ {0, …, 2N - 1}ᵈ`), a test on the
  torus is a `2Na`-periodic function on `ℝᵈ`, read at the barycentres `torusBarycentre a p`. The
  **sourced partition function** `Z[w] = ∫ exp[-∑_p (β - a⁻¹ w(x(p))) a_p(U)] dU` against the
  product of `μ` over the bonds (`sourcedTorusPartition`), and the **connected correlation**
  `S^T(f₁, …, f_k) = ∂_{z₁} ⋯ ∂_{z_k} log (Z[∑ᵢ zᵢ fᵢ] / Z[0])|_{z = 0}`
  (`torusConnectedCorrelation`), with complex sources.
* `latticeCentredMoment ρ ν a f`: the moment `ρ(∏_q (𝒪_a(f_q) - ν(𝒪_a(f_q))))` with integrating
  law `ρ` and centring law `ν`.
* The tori `T_{2L^m}`, `m ∈ ℤ`, at cutoff `K` (spacing `L^{-K}`, `2L^{m+K}` sites per side):
  `torusCutoffCorrelation`; tests on `T_ℓ` are `ℓ`-periodic functions (`IsTorusPeriodic`),
  compactly supported functions are read on `T_ℓ` through `torusPeriodise`; a family `S m b k f`
  is the continuum limit (`IsTorusContinuumLimit`) if the correlations at inverse coupling `L^K b`
  converge to it along all cutoffs, for real Lipschitz tuples with empty common support.
* **Dilation** (`sourcedTorusPartition_dilate`, `torusConnectedCorrelation_dilate`): spacing
  `ca` and tests `f(c⁻¹ ·)` give the same partition function for the sources `c w(c⁻¹ ·)`, and
  `S^T_a(f) = c^k S^T_{ca}(f(c⁻¹ ·))`; with `a = L^{-K}`, `c = L^z` this is the finite dilation
  identity `S^T_{k;K,ℓ,β}(f) = L^{zk} S^T_{k;K-z,L^zℓ,β}(f^{[z]})`, and its limit form is the
  dilation law of the continuum limits `IsTorusContinuumLimit.eq_zpow_mul`:
  `S_k^{(ℓ,b)}(f) = L^{zk} S_k^{(L^zℓ, L^zb)}(f(L^{-z} ·))`.

## References

* K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974), §III (the action).
* YMM1 (ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YMM1.tex`, revision of 2026-10-26),
  Introduction (`𝒪_K`, the periodic Gibbs states), (III-16-25) (`Z_{K,ℓ,β}[w]`), Theorem A
  (the connected correlation), §§ Infinite-volume lattice states ((IV-13-6), (IV-14-6),
  (IV-14-9)), (IV-13-25) (centred moments), Proposition IV-12-2 and (IV-150-43) (dilation).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix

namespace LatticeGauge

variable {d n : ℕ}

local notation "SU" n => Matrix.specialUnitaryGroup (Fin n) ℂ

/-! ### The defining representation and the plaquette energy -/

/-- The defining representation `SU(n) →ₜ* U(n)`, the inclusion. -/
def specialUnitaryRep (n : ℕ) : (SU n) →ₜ* Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.specialUnitaryGroup.toUnitary,
    Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous⟩

/-- **The normalized plaquette energy** `a_p(U) = 1 - Re tr U(∂p) / n` of the defining
representation, the carrier's `plaquetteEnergy` (`n - Re tr`) divided by `n`; for `SU(2)` it is
`1 - ½ tr ∂U(p) ∈ [0, 2]`. -/
def normalizedPlaquetteEnergy {X ι : Type*} [Add X] [LT ι] (e : ι → X)
    (U : LatticeLink X ι → SU n) (p : LatticePlaquette X ι) : ℝ :=
  (n : ℝ)⁻¹ * plaquetteEnergy Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy e U p)

/-! ### The infinite lattice `aℤᵈ` -/

/-- **The barycentre** `a(x + ½e_μ + ½e_ν)` of the plaquette at `x` in the directions `μ < ν`. -/
def latticeBarycentre (a : ℝ) (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun ν ↦ a * ((p.site ν : ℝ) + ((if ν = p.dir1 then 1 / 2 else 0) +
    (if ν = p.dir2 then 1 / 2 else 0)))

/-- **The smeared plaquette-energy density** `𝒪_a(f) = a⁻¹ ∑_p f(x(p)) a_p(U)` on `aℤᵈ` (a finite
sum for compactly supported `f`). -/
def smearedPlaquetteEnergy (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : LatticeLink (Fin d → ℤ) (Fin d) → SU n) : ℝ :=
  a⁻¹ * ∑' p : LatticePlaquette (Fin d → ℤ) (Fin d),
    f (latticeBarycentre a p) * normalizedPlaquetteEnergy (fun i ↦ Pi.single i 1) U p

/-- The translation of a gauge field on `ℤᵈ` by `v`: `(τ_v U)(x, μ) = U(x + v, μ)`. -/
def linkShift {G : Type*} (v : Fin d → ℤ) (U : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    LatticeLink (Fin d → ℤ) (Fin d) → G :=
  fun l ↦ U ⟨l.site + v, l.dir⟩

theorem measurable_linkShift {G : Type*} [MeasurableSpace G] (v : Fin d → ℤ) :
    Measurable (linkShift (G := G) v) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- **Periodic laws**: invariant under the translations of a finite-index subgroup of `ℤᵈ`. -/
def IsLatticePeriodic {G : Type*} [MeasurableSpace G]
    (ν : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) : Prop :=
  ∃ Γ : AddSubgroup (Fin d → ℤ), Γ.FiniteIndex ∧ ∀ v ∈ Γ, ν.map (linkShift v) = ν

variable (d) in
/-- **The Gibbs states of the Wilson action** `β ∑_p a_p` on the bonds of `ℤᵈ`, over the
single-bond prior `μ`: the Gibbs measures (DLR, Georgii) of the Wilson specification of the carrier
at coupling `β / n`, whose plaquette term `(β / n)(n - Re tr U(∂p))` is `β a_p`. -/
def wilsonGibbsStates (μ : Measure (SU n)) [IsProbabilityMeasure μ] (β : ℝ) :
    Set (ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → SU n)) :=
  GP (gibbsSpecificationOfAbsolutelySummable
    (Φ := wilsonPotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) (specialUnitaryRep n)) μ (β / n))

variable (d) in
/-- **The periodic Gibbs states** at inverse coupling `β`: Gibbs states invariant under a
finite-index subgroup of the lattice translations. -/
def periodicWilsonGibbsStates (μ : Measure (SU n)) [IsProbabilityMeasure μ] (β : ℝ) :
    Set (ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → SU n)) :=
  {ν | ν ∈ wilsonGibbsStates d μ β ∧
    IsLatticePeriodic (ν : Measure (LatticeLink (Fin d → ℤ) (Fin d) → SU n))}

/-- **The centred moment** `σ_{ρ,ν}(f₁, …, f_k) = ρ(∏_q (𝒪_a(f_q) - ν(𝒪_a(f_q))))` of a tuple of
tests: integrating law `ρ`, centring law `ν` (YMM1 (IV-13-25)); the empty product is `1`. -/
def latticeCentredMoment (ρ ν : Measure (LatticeLink (Fin d → ℤ) (Fin d) → SU n)) (a : ℝ) {k : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ U, ∏ i, (smearedPlaquetteEnergy a (f i) U - ∫ U', smearedPlaquetteEnergy a (f i) U' ∂ν) ∂ρ

/-! ### The cubic torus `aℤᵈ / 2Naℤᵈ` -/

/-- **The barycentre on the torus** `a(x + ½e_μ + ½e_ν)`, `x ∈ {0, …, 2N - 1}ᵈ` the representative
of the base site; a `2Na`-periodic test reads it as the point of the torus. -/
def torusBarycentre (a : ℝ) {N : ℕ} (p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun ν ↦ a * (((p.site ν).val : ℝ) + ((if ν = p.dir1 then 1 / 2 else 0) +
    (if ν = p.dir2 then 1 / 2 else 0)))

theorem torusBarycentre_mul (c a : ℝ) {N : ℕ}
    (p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d)) :
    torusBarycentre (c * a) p = c • torusBarycentre a p := by
  ext ν
  simp only [torusBarycentre, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The sourced partition function of the Wilson torus** (complex source `w`):
`Z[w] = ∫ exp[-∑_p (β - a⁻¹ w(x(p))) a_p(U)] dU`, against the product of `μ` over the bonds. -/
def sourcedTorusPartition (μ : Measure (SU n)) (a β : ℝ) (N : ℕ) [NeZero N]
    (w : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  ∫ U, Complex.exp (-∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      ((β : ℂ) - (a : ℂ)⁻¹ * w (torusBarycentre a p)) *
        (normalizedPlaquetteEnergy (fun i ↦ Pi.single i 1) U p : ℂ))
    ∂Measure.pi fun _ : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ↦ μ

/-- **The connected correlation of the Wilson torus**
`S^T(f₁, …, f_k) = ∂_{z₁} ⋯ ∂_{z_k} log (Z[∑ᵢ zᵢ fᵢ] / Z[0])|_{z = 0}`, complex derivatives in the
complex source strengths. -/
def torusConnectedCorrelation (μ : Measure (SU n)) (a β : ℝ) (N : ℕ) [NeZero N] {k : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℂ :=
  iteratedFDeriv ℂ k (fun z : Fin k → ℂ ↦ Complex.log
      (sourcedTorusPartition μ a β N (fun x ↦ ∑ i, z i * (f i x : ℂ)) /
        sourcedTorusPartition μ a β N (0 : EuclideanSpace ℝ (Fin d) → ℂ))) 0
    (fun i ↦ Pi.single i 1)

/-! ### The tori `T_{2L^m}` and their cutoffs -/

/-- **A function on the torus** `ℝᵈ / ℓℤᵈ`, read as an `ℓ`-periodic function on `ℝᵈ`. -/
def IsTorusPeriodic (ℓ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
    f (x + WithLp.toLp 2 fun μ ↦ ℓ * (z μ : ℝ)) = f x

/-- **The periodisation** `∑_{z ∈ ℤᵈ} φ(x + ℓz)` of a function on `ℝᵈ`: for a compactly supported
`φ` (a finite sum at each point), the function on the torus `ℝᵈ / ℓℤᵈ` it represents. -/
def torusPeriodise (ℓ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ∑' z : Fin d → ℤ, φ (x + WithLp.toLp 2 fun μ ↦ ℓ * (z μ : ℝ))

/-- **The connected correlation on the torus `T_{2L^m}` at cutoff `K`**: the lattice
`L^{-K}ℤᵈ / 2L^mℤᵈ` (spacing `L^{-K}`, `2L^{m+K}` sites per side; `m ∈ ℤ`, `K + m ≥ 1`) at inverse
coupling `β`. -/
def torusCutoffCorrelation (μ : Measure (SU n)) (L : ℕ) [NeZero L] (m : ℤ) (K : ℕ) (β : ℝ)
    {k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℂ :=
  torusConnectedCorrelation μ ((L : ℝ) ^ (-(K : ℤ))) β (L ^ (m + K).toNat) f

/-- **The continuum limits on the tori `T_{2L^m}`**: for every `m ∈ ℤ`, label `b > 0`, order
`k ≥ 2` and real Lipschitz functions on `T_{2L^m}` whose supports have empty common intersection,
`S m b k f` is the limit, along all cutoffs `K → ∞`, of the connected correlations at inverse
coupling `L^K b`. -/
def IsTorusContinuumLimit (μ : Measure (SU n)) (L : ℕ) [NeZero L]
    (S : ℤ → ℝ → (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) : Prop :=
  ∀ (m : ℤ) (b : ℝ), 0 < b → ∀ k, 2 ≤ k → ∀ f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ i, IsTorusPeriodic (2 * (L : ℝ) ^ m) (f i)) → (∀ i, ∃ C, LipschitzWith C (f i)) →
    ⋂ i, tsupport (f i) = ∅ →
    Filter.Tendsto (fun K : ℕ ↦ torusCutoffCorrelation μ L m K ((L : ℝ) ^ K * b) f) Filter.atTop
      (nhds (S m b k f : ℂ))

/-! ### Dilation -/

/-- The connected correlation depends on the number of sites only through its value. -/
theorem torusConnectedCorrelation_congr_sites (μ : Measure (SU n)) (a β : ℝ) {N N' : ℕ}
    [NeZero N] [NeZero N'] (h : N = N') {k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    torusConnectedCorrelation μ a β N f = torusConnectedCorrelation μ a β N' f := by
  subst h
  rfl

/-- **Dilation of the partition function**: at spacing `ca` the sources `c w(c⁻¹ ·)` give the
partition function of `w` at spacing `a`. -/
theorem sourcedTorusPartition_dilate (μ : Measure (SU n)) {c : ℝ} (hc : c ≠ 0) (a β : ℝ)
    (N : ℕ) [NeZero N] (w : EuclideanSpace ℝ (Fin d) → ℂ) :
    sourcedTorusPartition μ (c * a) β N (fun x ↦ c * w (c⁻¹ • x)) =
      sourcedTorusPartition μ a β N w := by
  unfold sourcedTorusPartition
  congr 1
  funext U
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [torusBarycentre_mul, inv_smul_smul₀ hc]
  congr 2
  rw [Complex.ofReal_mul, mul_inv, mul_assoc, mul_left_comm ((a : ℂ)⁻¹),
    inv_mul_cancel_left₀ (by exact_mod_cast hc)]

/-- **Dilation of the connected correlations**: `S^T_a(f) = c^k S^T_{ca}(f(c⁻¹ ·))`. -/
theorem torusConnectedCorrelation_dilate (μ : Measure (SU n)) {c : ℝ} (hc : c ≠ 0) (a β : ℝ)
    (N : ℕ) [NeZero N] {k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    torusConnectedCorrelation μ a β N f =
      (c : ℂ) ^ k * torusConnectedCorrelation μ (c * a) β N (fun i x ↦ f i (c⁻¹ • x)) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  set g : (Fin k → ℂ) ≃L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := Fin k → ℂ) (Units.mk0 (c : ℂ) hc')
  have hg (z : Fin k → ℂ) : g z = (c : ℂ) • z := rfl
  set F : (Fin k → ℂ) → ℂ := fun z ↦ Complex.log
    (sourcedTorusPartition μ (c * a) β N (fun x ↦ ∑ i, z i * (f i (c⁻¹ • x) : ℂ)) /
      sourcedTorusPartition μ (c * a) β N (0 : EuclideanSpace ℝ (Fin d) → ℂ))
  have hfun : (fun z : Fin k → ℂ ↦ Complex.log
      (sourcedTorusPartition μ a β N (fun x ↦ ∑ i, z i * (f i x : ℂ)) /
        sourcedTorusPartition μ a β N (0 : EuclideanSpace ℝ (Fin d) → ℂ))) = F ∘ g := by
    funext z
    simp only [Function.comp_apply, F, hg]
    have h1 := sourcedTorusPartition_dilate μ hc a β N (fun x ↦ ∑ i, z i * (f i x : ℂ))
    have h0 := sourcedTorusPartition_dilate μ hc a β N (0 : EuclideanSpace ℝ (Fin d) → ℂ)
    simp only [Pi.zero_apply, mul_zero] at h0
    rw [← h1, ← h0]
    congr 3
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold torusConnectedCorrelation
  rw [hfun, ← iteratedFDerivWithin_univ, ← Set.preimage_univ (f := g),
    g.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (Set.mem_univ _),
    iteratedFDerivWithin_univ, _root_.map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : (fun i : Fin k ↦ (g : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) (Pi.single i 1)) =
      fun i ↦ (c : ℂ) • (Pi.single i 1 : Fin k → ℂ) := funext fun i ↦ hg _
  rw [hv, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-! ### The dilation law of the continuum limits -/

theorem isTorusPeriodic_comp_smul {ℓ c : ℝ} (hc : c ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTorusPeriodic ℓ f) : IsTorusPeriodic (c * ℓ) fun x ↦ f (c⁻¹ • x) := by
  intro z x
  have h : c⁻¹ • (WithLp.toLp 2 fun μ ↦ c * ℓ * (z μ : ℝ)) =
      (WithLp.toLp 2 fun μ ↦ ℓ * (z μ : ℝ) : EuclideanSpace ℝ (Fin d)) := by
    ext μ
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  simp only [smul_add, h]
  exact hf z _

theorem tsupport_comp_smul {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (fun x ↦ f (c • x)) = (fun x ↦ c • x) ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (Homeomorph.smulOfNeZero c hc)

/-- **The dilation law of the continuum limits on the tori** (YMM1 (IV-150-43), the limit form of
Proposition IV-12-2): `S_n^{(ℓ,b)}(f) = L^{zn} S_n^{(L^zℓ, L^zb)}(f(L^{-z} ·))` on `T_ℓ`,
`ℓ = 2L^m`, for every `z ∈ ℤ`. At each cutoff `K ≥ z` the identity is
`torusConnectedCorrelation_dilate` with `c = L^z` (the torus `T_ℓ` at cutoff `K` is the torus
`T_{L^zℓ}` at cutoff `K - z`, at the same inverse coupling); it passes to the limits. -/
theorem IsTorusContinuumLimit.eq_zpow_mul {μ : Measure (SU n)} {L : ℕ} [NeZero L]
    {S : ℤ → ℝ → (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    (hS : IsTorusContinuumLimit μ L S) (m z : ℤ) {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 2 ≤ k)
    {f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : ∀ i, IsTorusPeriodic (2 * (L : ℝ) ^ m) (f i))
    (hlip : ∀ i, ∃ C, LipschitzWith C (f i)) (hsupp : ⋂ i, tsupport (f i) = ∅) :
    S m b k f = (L : ℝ) ^ (z * k) * S (m + z) ((L : ℝ) ^ z * b) k
      (fun i x ↦ f i ((L : ℝ) ^ (-z) • x)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set c : ℝ := (L : ℝ) ^ z with hcdef
  have hc0 : 0 < c := zpow_pos hL0 z
  have hc : c ≠ 0 := hc0.ne'
  have hcinv : (L : ℝ) ^ (-z) = c⁻¹ := zpow_neg _ _
  set f' : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ f i ((L : ℝ) ^ (-z) • x)
    with hf'def
  have hf' : f' = fun i x ↦ f i (c⁻¹ • x) := by rw [hf'def, hcinv]
  have hper' : ∀ i, IsTorusPeriodic (2 * (L : ℝ) ^ (m + z)) (f' i) := by
    intro i
    have h := isTorusPeriodic_comp_smul hc (hper i)
    rw [hf']
    have he : c * (2 * (L : ℝ) ^ m) = 2 * (L : ℝ) ^ (m + z) := by
      rw [hcdef, zpow_add₀ hL0.ne']
      ring
    rwa [he] at h
  have hlip' : ∀ i, ∃ C, LipschitzWith C (f' i) := by
    intro i
    obtain ⟨C, hC⟩ := hlip i
    exact ⟨C * ‖(L : ℝ) ^ (-z)‖₊, hC.comp (lipschitzWith_smul _)⟩
  have hsupp' : ⋂ i, tsupport (f' i) = ∅ := by
    have hz : (L : ℝ) ^ (-z) ≠ 0 := (zpow_pos hL0 _).ne'
    simp only [hf'def, tsupport_comp_smul hz, ← Set.preimage_iInter, hsupp, Set.preimage_empty]
  have h1 := hS m b hb k hk f hper hlip hsupp
  have h2 := hS (m + z) (c * b) (mul_pos hc0 hb) k hk f' hper' hlip' hsupp'
  have htoNat : Filter.Tendsto (fun K : ℕ ↦ ((K : ℤ) - z).toNat) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun B ↦ ⟨B + z.toNat, fun K hK ↦ ?_⟩
    omega
  have h3 := (h2.comp htoNat).const_mul ((c : ℂ) ^ k)
  have heq : ∀ᶠ K : ℕ in Filter.atTop, torusCutoffCorrelation μ L m K ((L : ℝ) ^ K * b) f =
      (c : ℂ) ^ k * torusCutoffCorrelation μ L (m + z) ((K : ℤ) - z).toNat
        ((L : ℝ) ^ ((K : ℤ) - z).toNat * (c * b)) f' := by
    filter_upwards [Filter.eventually_ge_atTop z.toNat] with K hK
    have hKz : (((K : ℤ) - z).toNat : ℤ) = (K : ℤ) - z := Int.toNat_of_nonneg (by omega)
    have ha : c * (L : ℝ) ^ (-(K : ℤ)) = (L : ℝ) ^ (-((((K : ℤ) - z).toNat : ℕ) : ℤ)) := by
      rw [hKz, hcdef, ← zpow_add₀ hL0.ne']
      congr 1
      ring
    have hβ : (L : ℝ) ^ K * b = (L : ℝ) ^ ((K : ℤ) - z).toNat * (c * b) := by
      rw [← zpow_natCast, ← zpow_natCast, hKz, hcdef, ← mul_assoc, ← zpow_add₀ hL0.ne']
      congr 2
      ring
    have hN : (m + (K : ℤ)).toNat = (m + z + ((((K : ℤ) - z).toNat : ℕ) : ℤ)).toNat := by
      rw [hKz]
      congr 1
      ring
    unfold torusCutoffCorrelation
    rw [torusConnectedCorrelation_dilate μ hc, ha, hβ, hf']
    exact congrArg _ (torusConnectedCorrelation_congr_sites μ _ _ (congrArg (L ^ ·) hN) _)
  have h4 := tendsto_nhds_unique h1 (h3.congr' (heq.mono fun K hK ↦ hK.symm))
  have hzk : (L : ℝ) ^ (z * k) = c ^ k := by rw [hcdef, _root_.zpow_mul, zpow_natCast]
  rw [hzk]
  exact_mod_cast h4

end LatticeGauge
