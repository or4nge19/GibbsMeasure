/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.PolarizationKernel
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryMinimum
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryComparison

/-!
# The vacuum polarisation coefficient through the `SU(n)` background field

T. Bałaban, CMP 109 (1987), (5.7)–(5.9), for the gauge group `SU(n)`, every `n ≥ 2`: the
coefficient `π_{μν}(y)` of the polarisation tensor of a term `E` of the fine field read through a
chart `ψ = (Z, λ)` of the `SU(n)` background field (`IsSpecialUnitaryBackgroundFieldChart`, one
averaging step from `(ℤ/LN)^ι` to `(ℤ/N)^ι`) is a polarisation kernel
(`IsSpecialUnitaryBackgroundFieldChart.isPolarizationKernel`). The functional of the coarse data
is `specialUnitaryChartComp ψ E : b ↦ E (Z (P b))`, `P` the traceless projection; on traceless
colours its polarisation tensor is that of `β ↦ E (Z β)`.

**The kernel identities from the polarisation tensor** (any functional `F` of the coarse data,
analytic at `0`, with `Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`):
bond exchange from the symmetry of `F″(0)` (`coeff_neg_of_polarization`); the lattice Ward
identity from the transversality `∑_{c′} Π(c, a; c′, (∂ω)(c′)) = 0` for traceless generators `ω`
(`sum_coeff_sub_eq_zero_of_polarization`); the hypercubic covariance of `π` from that of `Π`
(`coeff_signedPerm_of_polarization`), the reflection of all the directions in particular
(`coeff_neg_sub_add_of_polarization`). Together: `isPolarizationKernel_of_polarization`.

**Transversality on the traceless fields.** The Ward–Takahashi identity holds for gauge
invariance in the directions of submodules of generators and fields
(`fderiv_fderiv_gaugeChartDeriv_eq_zero_of_submodule`). For the `SU(n)` chart, with traceless
generators and data: `P (G (ω, b))` is the traceless coarse gauge chart, the background field
is covariant (`IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialGaugeChart`), and
`(specialUnitaryChartComp ψ E)′(0) = 0` (`E′(0)` is a sum of traces and `Z` is traceless).

**Symmetries through the unique critical orbit.** For a coarse constraint `G` and an averaging
map `M` with the hypotheses of the minimum theorem (`hG … hMc`; at (0.4) `coarseLogC` and
`torusSpecialUnitaryBlockAverageMap`, at (0.12) `barycentricCoarseLogC r` and [CA]'s `𝓜`), a
symmetry `(T_f, T_c)` of the `SU(n)` problem (Hermitian and traceless fields kept, real Wilson
action kept, `G` covariant near the flat field) moves the background field within its gauge orbit
(`IsSpecialUnitaryBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry`, from
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`, the minimiser of
CMP 102 Theorem 1 for `SU(n)`; `M` enters only through `M (exp (i Z)) = exp (i G Z)`). With an
inverse symmetry, for `E` invariant under `T_f` and the gauge transformations equal to `1` at the
block centres on the Hermitian fields, the functional is `T_c`-invariant on the Hermitian data,
which determine `F″(0)`
(`IsSpecialUnitaryBackgroundFieldChart.fderiv_fderiv_apply_map_eq_of_symmetry`). Instances: the
hypercubic group about the centre of the block `0` (`polarization_latticeIsometry`), the unitary
conjugations (`polarization_fieldConj`, hence the colour factor by Schur's lemma on `𝔰𝔩(n)`,
`Matrix.exists_eq_smul_trace_mul`) and the translations by whole blocks (`polarization_shift`);
hence `π` exists (`IsSpecialUnitaryBackgroundFieldChart.exists_polarization_eq_mul_trace_sub`).
Each instance takes the covariance of `G` under its map as a hypothesis (`hGr`, `hGc`, `hGsh`;
the Ward identity `hGω`), witnessed at (0.4) by `eventually_coarseLogC_latticeIsometryCLM`,
`eventually_coarseLogC_fieldConj`, `coarseLogC_fieldShift`, `eventually_coarseLogC_gaugeChart`,
and at (0.12) by `eventually_barycentricCoarseLogC_unitary_fieldConj`,
`barycentricCoarseLogC_fieldShift`, `eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform`
and `eventually_barycentricCoarseLogC_gaugeChart_uniform`.

**One kernel for `SU(2)`.** For `n = 2` the coefficient of the `U(2)` chart
(`BackgroundField/PolarizationKernel.lean`) is that of the `SU(2)` chart
(`IsSpecialUnitaryBackgroundFieldChart.coeff_eq_of_card_eq_two`, from
`IsSpecialUnitaryBackgroundFieldChart.polarization_eq_of_card_eq_two`).

**Not here**: the background field of `k ≥ 2` averaging steps and the limit `T ↗ ℤ^d`.
-/

@[expose] public section

open Filter Topology Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The kernel identities from the polarisation tensor -/

section Generic

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {N : ℕ} [NeZero N]
  {F : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) → ℂ} {π : (ι → ZMod N) → ι → ι → ℂ}

/-- **Bond exchange** (CMP 109 (5.8)) for any functional of the coarse data analytic at `0`:
`π_{νμ}(-y) = π_{μν}(y)`. -/
theorem coeff_neg_of_polarization (hF : AnalyticAt ℂ F 0) (hn : 1 < Fintype.card n)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization F ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ ν : ι) : π (-y) ν μ = π y μ ν := by
  obtain ⟨b, hb, hbb⟩ := exists_traceless_trace_mul_self_eq_two hn
  have h := polarization_comm hF ⟨y, μ⟩ ⟨0, ν⟩ b b
  rw [hπ _ _ _ _ _ _ hb, hπ _ _ _ _ _ _ hb, hbb, sub_zero, zero_sub] at h
  linear_combination -h / 2

/-- **The coefficient is divergence free in its second bond** from the transversality of the
polarisation tensor at traceless generators: `∑_ν (π_{μν}(y) - π_{μν}(y + e_ν)) = 0`. -/
theorem sum_coeff_sub_coeff_add_eq_zero_of_polarization (hn : 1 < Fintype.card n)
    (hward : ∀ ω : (ι → ZMod N) → Matrix n n ℂ, (∀ x, (ω x).trace = 0) →
      ∀ (c : LatticeLink (ι → ZMod N) ι) (a : Matrix n n ℂ), a.trace = 0 →
        ∑ c', polarization F c a c' (gaugeChartDeriv (Matrix n n ℂ) N (ω, 0) c') = 0)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization F ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ : ι) : ∑ ν, (π y μ ν - π (y + Pi.single ν 1) μ ν) = 0 := by
  obtain ⟨b, hb, hbb⟩ := exists_traceless_trace_mul_self_eq_two hn
  have h := hward (Pi.single 0 b) (fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simpa using hb
    · simp [Pi.single_eq_of_ne hx]) ⟨y, μ⟩ b hb
  have hd (c : LatticeLink (ι → ZMod N) ι) :
      gaugeChartDeriv (Matrix n n ℂ) N (Pi.single 0 b, 0) c =
        ((if c.site = 0 then 1 else 0) - (if c.site + Pi.single c.dir 1 = 0 then 1 else 0) : ℂ) •
          b := by
    rw [gaugeChartDeriv_apply]
    simp only [Pi.zero_apply, add_zero, LatticeLink.target, Pi.single_apply, sub_smul, ite_smul,
      one_smul, zero_smul]
  have hterm (c : LatticeLink (ι → ZMod N) ι) :
      polarization F ⟨y, μ⟩ b c (gaugeChartDeriv (Matrix n n ℂ) N (Pi.single 0 b, 0) c) =
        2 * (π (y - c.site) μ c.dir *
          ((if c.site = 0 then 1 else 0) - (if c.site + Pi.single c.dir 1 = 0 then 1 else 0))) := by
    rw [hd, hπ y c.site μ c.dir b _ (by rw [Matrix.trace_smul, hb, smul_zero]), Matrix.mul_smul,
      Matrix.trace_smul, hbb, smul_eq_mul]
    ring
  simp only [hterm] at h
  rw [← Finset.mul_sum, mul_eq_zero, or_iff_right two_ne_zero] at h
  set G : LatticeLink (ι → ZMod N) ι → ℂ := fun c ↦ π (y - c.site) μ c.dir *
    ((if c.site = 0 then 1 else 0) - (if c.site + Pi.single c.dir 1 = 0 then 1 else 0)) with hG
  rw [← h, Fintype.sum_equiv LatticeLink.equivProd G (fun p ↦ G ⟨p.1, p.2⟩) (fun c ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [hG, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    add_eq_zero_iff_eq_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero,
    sub_neg_eq_add]

/-- **The lattice Ward identity** (CMP 109 (5.9)) from the transversality of the polarisation
tensor at traceless generators: `∑_μ (π_{μν}(y - e_μ) - π_{μν}(y)) = 0`. -/
theorem sum_coeff_sub_eq_zero_of_polarization (hF : AnalyticAt ℂ F 0) (hn : 1 < Fintype.card n)
    (hward : ∀ ω : (ι → ZMod N) → Matrix n n ℂ, (∀ x, (ω x).trace = 0) →
      ∀ (c : LatticeLink (ι → ZMod N) ι) (a : Matrix n n ℂ), a.trace = 0 →
        ∑ c', polarization F c a c' (gaugeChartDeriv (Matrix n n ℂ) N (ω, 0) c') = 0)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization F ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (ν : ι) : ∑ μ, (π (y - Pi.single μ 1) μ ν - π y μ ν) = 0 := by
  have h := sum_coeff_sub_coeff_add_eq_zero_of_polarization hn hward hπ (-y) ν
  have hx (μ : ι) : π (y - Pi.single μ 1) μ ν - π y μ ν =
      -(π (-y) ν μ - π (-y + Pi.single μ 1) ν μ) := by
    rw [← coeff_neg_of_polarization hF hn hπ y,
      ← coeff_neg_of_polarization hF hn hπ (y - Pi.single μ 1),
      show -(y - Pi.single μ 1) = -y + Pi.single μ 1 by abel]
    ring
  simp only [hx, Finset.sum_neg_distrib, h, neg_zero]

omit [NeZero N] in
/-- **The coefficient is hypercubic covariant** if the polarisation tensor is: for a signed
permutation `r` with `Π(r c, ± a; r c′, ± a′) = Π(c, a; c′, a′)` (`-` on the reversed links),
`π_{σμ σν}(r y - ε_μ e_{σμ} + ε_ν e_{σν}) = s_μ s_ν π_{μν}(y)`, `σ = r.right`,
`s_μ = r.left (σ μ)`, `ε_μ = 1` if `s_μ = -1` and `0` otherwise. -/
theorem coeff_signedPerm_of_polarization (hn : 1 < Fintype.card n) (r : SignedPerm ι)
    (hcov : ∀ (c c' : LatticeLink (ι → ZMod N) ι) (a a' : Matrix n n ℂ),
      polarization F
          (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
            (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
              (fun i ↦ r.left (r.right i)) c)
          (if r.left (r.right c.dir) = 1 then a else -a)
          (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
            (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
              (fun i ↦ r.left (r.right i)) c')
          (if r.left (r.right c'.dir) = 1 then a' else -a') =
        polarization F c a c' a')
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization F ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ ν : ι) :
    π (r • y - (if r.left (r.right μ) = 1 then 0 else Pi.single (r.right μ) 1) +
        (if r.left (r.right ν) = 1 then 0 else Pi.single (r.right ν) 1)) (r.right μ) (r.right ν) =
      (((r.left (r.right μ) * r.left (r.right ν) : ℤˣ) : ℤ) : ℂ) * π y μ ν := by
  obtain ⟨b, hb0, hbb⟩ := exists_traceless_trace_mul_self_eq_two hn
  have hsmul (t : ℤˣ) : (if t = 1 then b else -b) = ((t : ℤ) : ℂ) • b := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp
  have htr : ((((r.left (r.right ν) : ℤˣ) : ℤ) : ℂ) • b).trace = 0 := by
    rw [Matrix.trace_smul, hb0, smul_zero]
  have key := hcov ⟨y, μ⟩ ⟨0, ν⟩ b b
  simp only [linkMap_inr, smul_zero, zero_sub, hsmul] at key
  rw [hπ _ _ _ _ _ _ hb0, hπ _ _ _ _ _ _ htr, smul_mul_smul_comm, Matrix.trace_smul, hbb,
    smul_eq_mul, sub_neg_eq_add, sub_zero] at key
  have hu : (((r.left (r.right μ) : ℤˣ) : ℤ) : ℂ) * ((r.left (r.right ν) : ℤˣ) : ℤ) *
      ((((r.left (r.right μ) : ℤˣ) : ℤ) : ℂ) * ((r.left (r.right ν) : ℤˣ) : ℤ)) = 1 := by
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ))
      (Int.units_mul_self (r.left (r.right μ) * r.left (r.right ν)))
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
  push_cast
  linear_combination ((((r.left (r.right μ) : ℤˣ) : ℤ) : ℂ) * ((r.left (r.right ν) : ℤˣ) : ℤ) / 2) *
    key - π (r • y - (if r.left (r.right μ) = 1 then 0 else Pi.single (r.right μ) 1) +
      (if r.left (r.right ν) = 1 then 0 else Pi.single (r.right ν) 1)) (r.right μ) (r.right ν) * hu

omit [NeZero N] in
/-- **Reflection of all the directions** (CMP 109 (5.7), `ε = -1`) if the polarisation tensor is
covariant under it: `π_{μν}(-y - e_μ + e_ν) = π_{μν}(y)`. -/
theorem coeff_neg_sub_add_of_polarization (hn : 1 < Fintype.card n)
    (hcov : ∀ (c c' : LatticeLink (ι → ZMod N) ι) (a a' : Matrix n n ℂ),
      polarization F
          (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
            (MulAction.toPerm (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1) :
              AffineSignedPerm ι)) (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right
              (fun i ↦ (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
                ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right i)) c)
          (if (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
              ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right c.dir) = 1 then a else -a)
          (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
            (MulAction.toPerm (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1) :
              AffineSignedPerm ι)) (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right
              (fun i ↦ (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
                ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right i)) c')
          (if (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
              ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right c'.dir) = 1 then a'
            else -a') =
        polarization F c a c' a')
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization F ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ ν : ι) : π (-y - Pi.single μ 1 + Pi.single ν 1) μ ν = π y μ ν := by
  have h := coeff_signedPerm_of_polarization hn (SemidirectProduct.inl fun _ ↦ -1) hcov hπ y μ ν
  have hy : (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι) • y = -y := by
    rw [SignedPerm.inl_smul]
    funext i
    simp
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simpa [hy, hne] using h

/-- **A coefficient of a polarisation tensor with the kernel symmetries is a polarisation
kernel** (CMP 109 (5.7)–(5.9)): for `F` analytic at `0`, `n ≥ 2`,
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`, the polarisation tensor
transverse at traceless generators and covariant under the reflection of all the directions. -/
theorem isPolarizationKernel_of_polarization (hF : AnalyticAt ℂ F 0) (hn : 1 < Fintype.card n)
    (hward : ∀ ω : (ι → ZMod N) → Matrix n n ℂ, (∀ x, (ω x).trace = 0) →
      ∀ (c : LatticeLink (ι → ZMod N) ι) (a : Matrix n n ℂ), a.trace = 0 →
        ∑ c', polarization F c a c' (gaugeChartDeriv (Matrix n n ℂ) N (ω, 0) c') = 0)
    (hcov : ∀ (c c' : LatticeLink (ι → ZMod N) ι) (a a' : Matrix n n ℂ),
      polarization F
          (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
            (MulAction.toPerm (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1) :
              AffineSignedPerm ι)) (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right
              (fun i ↦ (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
                ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right i)) c)
          (if (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
              ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right c.dir) = 1 then a else -a)
          (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
            (MulAction.toPerm (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1) :
              AffineSignedPerm ι)) (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right
              (fun i ↦ (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
                ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right i)) c')
          (if (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).left
              ((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι).right c'.dir) = 1 then a'
            else -a') =
        polarization F c a c' a')
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization F ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace) :
    IsPolarizationKernel (Pi.single · 1) fun μ ν y ↦ π y μ ν where
  ward ν y := sum_coeff_sub_eq_zero_of_polarization hF hn hward hπ y ν
  reflect μ ν y := coeff_neg_sub_add_of_polarization hn hcov hπ y μ ν
  exchange μ ν y := coeff_neg_of_polarization hF hn hπ y ν μ

end Generic

/-! ### The Ward–Takahashi identity on submodules -/

section Ward

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

/-- **The Ward–Takahashi identity for gauge invariance in the directions of submodules**: if `E`
is analytic at `0` with `E′(0) = 0`, and invariant near `0` under the gauge chart for generators
in a submodule `W` and fields in a submodule `V`, then `E″(0) (∂ω, B) = 0` for `ω ∈ W`, `B ∈ V`,
`∂ω = G′(0) (ω, 0)` the infinitesimal gauge transformation. -/
theorem fderiv_fderiv_gaugeChartDeriv_eq_zero_of_submodule
    (E : (LatticeLink (ι → ZMod M) ι → A) → ℂ) (hE : AnalyticAt ℂ E 0)
    (hE' : fderiv ℂ E 0 = 0) (W : Submodule ℂ ((ι → ZMod M) → A))
    (V : Submodule ℂ (LatticeLink (ι → ZMod M) ι → A))
    (hinv : ∀ᶠ p : W × V in 𝓝 0, E (coarseGaugeChart ((p.1 : W) : (ι → ZMod M) → A)
      ((p.2 : V) : LatticeLink (ι → ZMod M) ι → A)) = E (p.2 : V))
    {ω : (ι → ZMod M) → A} (hω : ω ∈ W) {B : LatticeLink (ι → ZMod M) ι → A} (hB : B ∈ V) :
    fderiv ℂ (fderiv ℂ E) 0 (gaugeChartDeriv A M (ω, 0)) B = 0 := by
  set G := fun p : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) ↦
    coarseGaugeChart p.1 p.2 with hG
  set J : W × V →L[ℂ] ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) :=
    W.subtypeL.prodMap V.subtypeL with hJ
  have hG0 : G 0 = 0 := coarseGaugeChart_zero_zero
  have hEG : AnalyticAt ℂ E (G 0) := by rw [hG0]; exact hE
  have hGa : AnalyticAt ℂ G 0 := analyticAt_coarseGaugeChart
  have hsnd : AnalyticAt ℂ (Prod.snd : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) →
      LatticeLink (ι → ZMod M) ι → A) 0 :=
    (ContinuousLinearMap.snd ℂ ((ι → ZMod M) → A) (LatticeLink (ι → ZMod M) ι → A)).analyticAt 0
  have hEs : AnalyticAt ℂ E ((Prod.snd : ((ι → ZMod M) → A) ×
      (LatticeLink (ι → ZMod M) ι → A) → LatticeLink (ι → ZMod M) ι → A) 0) := by
    simpa using hE
  -- second derivatives along the inclusion `J`
  have key (f : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) → ℂ)
      (hf : AnalyticAt ℂ f 0) (u v : W × V) :
      fderiv ℂ (fderiv ℂ (f ∘ J)) 0 u v = fderiv ℂ (fderiv ℂ f) 0 (J u) (J v) := by
    have h0 : J 0 = 0 := map_zero _
    have hd : ∀ᶠ y in 𝓝 (J 0), DifferentiableAt ℂ f y := by
      rw [h0]
      exact hf.eventually_analyticAt.mono fun y hy ↦ hy.differentiableAt
    have hd' : DifferentiableAt ℂ (fderiv ℂ f) (J 0) := by
      rw [h0]
      exact hf.fderiv.differentiableAt
    have h := fderiv_fderiv_comp_continuousLinearMap_apply J hd hd' u v
    rw [h0] at h
    exact h
  have heq : (E ∘ G) ∘ J =ᶠ[𝓝 0] (E ∘ Prod.snd) ∘ J := hinv
  have h := congrArg (fun T ↦ T ((⟨ω, hω⟩, 0) : W × V) ((0, ⟨B, hB⟩) : W × V))
    ((heq.fderiv (𝕜 := ℂ)).fderiv_eq (𝕜 := ℂ))
  rw [key _ (hEG.comp hGa), key _ (hEs.comp hsnd)] at h
  have hJ1 : J ((⟨ω, hω⟩, 0) : W × V) = (ω, 0) := by simp [hJ]
  have hJ2 : J ((0, ⟨B, hB⟩) : W × V) = (0, B) := by simp [hJ]
  rw [hJ1, hJ2] at h
  have h₁ := fderiv_fderiv_comp_apply hEG hGa (ω, 0) (0, B)
  have h₂ := fderiv_fderiv_comp_apply (g := Prod.snd) hEs hsnd (ω, 0) (0, B)
  rw [h, h₂, hG0] at h₁
  have hD : fderiv ℂ G 0 = gaugeChartDeriv A M := hasFDerivAt_coarseGaugeChart_zero.fderiv
  have hsnd' : fderiv ℂ (Prod.snd : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) →
      LatticeLink (ι → ZMod M) ι → A) 0 = ContinuousLinearMap.snd ℂ _ _ :=
    fderiv_snd
  have hsnd'' : fderiv ℂ (fderiv ℂ (Prod.snd : ((ι → ZMod M) → A) ×
      (LatticeLink (ι → ZMod M) ι → A) → LatticeLink (ι → ZMod M) ι → A)) 0 = 0 := by
    have : fderiv ℂ (Prod.snd : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) →
        LatticeLink (ι → ZMod M) ι → A) = fun _ ↦ ContinuousLinearMap.snd ℂ _ _ :=
      funext fun _ ↦ fderiv_snd
    rw [this]
    simp
  have hB' : gaugeChartDeriv A M (0, B) = B := by
    funext c
    rw [gaugeChartDeriv_apply]
    simp
  rw [hD, hB', hsnd', hsnd'', hE'] at h₁
  simpa using h₁.symm

end Ward

/-! ### The functional of the coarse data through the `SU(n)` chart -/

section Functional

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}
  {φ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
    tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}

variable (φ) in
/-- **A functional of the fine field read through a chart of the `SU(n)` background field**, as
a functional of all the coarse data: `b ↦ E (Z (P b))`, `P` the traceless projection. On
traceless data it is `E ∘ Z`. -/
noncomputable def specialUnitaryChartComp
    (E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ)
    (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) : ℂ :=
  E ((φ (tracelessProj n (LatticeLink (ι → ZMod N) ι) b)).1 :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)

namespace IsSpecialUnitaryBackgroundFieldChart

/-- The background field read on all the coarse data tends to `0` at `0`. -/
theorem tendsto_coe_fst_tracelessProj (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ) :
    Tendsto (fun b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ ↦
      ((φ (tracelessProj n (LatticeLink (ι → ZMod N) ι) b)).1 :
        LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
  have hP : Tendsto (tracelessProj n (LatticeLink (ι → ZMod N) ι)) (𝓝 0) (𝓝 0) := by
    simpa using (tracelessProj n (LatticeLink (ι → ZMod N) ι)).continuous.tendsto 0
  exact hφ.tendsto_coe_fst.comp hP

/-- **The functional through the `SU(n)` chart is analytic at `0`**, for the chart of any coarse
constraint `G` (at (0.4) `coarseLogC`, at (0.12) `barycentricCoarseLogC r`). -/
theorem analyticAt_specialUnitaryChartComp
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0) :
    AnalyticAt ℂ (specialUnitaryChartComp φ E) 0 := by
  set P := tracelessProj n (LatticeLink (ι → ZMod N) ι)
  set Φ : tracelessAxialFields n L N o ×
      StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
    (tracelessAxialFields n L N o).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _)
  have hφ' : AnalyticAt ℂ φ (P 0) := by rw [map_zero]; exact hφ.2.1
  have h1 : AnalyticAt ℂ (Φ ∘ φ ∘ P) 0 := (Φ.analyticAt _).comp (hφ'.comp (P.analyticAt 0))
  have h0 : (Φ ∘ φ ∘ P) 0 = 0 := by
    simp only [Function.comp_apply, map_zero]
    rw [hφ.1]
    rfl
  have hE' : AnalyticAt ℂ E ((Φ ∘ φ ∘ P) 0) := by rw [h0]; exact hE
  exact hE'.comp h1

/-- **The linear term vanishes** (CMP 109 (4.14) for `SU(n)`): for `E` invariant near `0` under
the unitary conjugations, `E′(0)` is a sum of traces (`exists_fderiv_eq_sum_trace`) and the
background field is traceless, so `(specialUnitaryChartComp ψ E)′(0) = 0`. -/
theorem fderiv_specialUnitaryChartComp_eq_zero
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z) :
    fderiv ℂ (specialUnitaryChartComp φ E) 0 = 0 := by
  set P := tracelessProj n (LatticeLink (ι → ZMod N) ι)
  set Φ : tracelessAxialFields n L N o ×
      StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
    (tracelessAxialFields n L N o).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _) with hΦ
  have hφ' : AnalyticAt ℂ φ (P 0) := by rw [map_zero]; exact hφ.2.1
  have hg : AnalyticAt ℂ (φ ∘ P) 0 := hφ'.comp (P.analyticAt 0)
  have h0 : (Φ ∘ φ ∘ P) 0 = 0 := by
    simp only [Function.comp_apply, map_zero]
    rw [hφ.1]
    rfl
  have hE' : DifferentiableAt ℂ E ((Φ ∘ φ ∘ P) 0) := by rw [h0]; exact hE.differentiableAt
  have hcomp : specialUnitaryChartComp φ E = E ∘ (Φ ∘ φ ∘ P) := rfl
  obtain ⟨κ, hκ⟩ := exists_fderiv_eq_sum_trace hE.differentiableAt hEc
  have hd : fderiv ℂ (Φ ∘ (φ ∘ P)) 0 = Φ ∘L fderiv ℂ (φ ∘ P) 0 :=
    (Φ.hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt).fderiv
  ext1 v
  rw [hcomp, fderiv_comp 0 hE' ((Φ.analyticAt _).comp hg).differentiableAt,
    ContinuousLinearMap.comp_apply, h0, hκ, hd, ContinuousLinearMap.comp_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hmem := coe_mem_tracelessFields o (fderiv ℂ (φ ∘ P) 0 v).1
  rw [show (Φ (fderiv ℂ (φ ∘ P) 0 v) : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
    (fderiv ℂ (φ ∘ P) 0 v).1 from rfl, hmem c, mul_zero]

/-- **Gauge invariance through the `SU(n)` chart for traceless generators and data**: for `E`
invariant near `0` under the gauge chart, `b ↦ E (Z (P b))` is invariant near `0` under the
coarse gauge chart of traceless generators on traceless data, for the chart of a constraint `G`
covariant under the gauge charts near `0`
(`IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialGaugeChart`). -/
theorem eventually_specialUnitaryChartComp_coarseGaugeChart
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G) (ho : o.Nodup)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ}
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2) :
    ∀ᶠ p : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      specialUnitaryChartComp φ E (coarseGaugeChart ((p.1 : tracelessFields n (ι → ZMod N)) :
          (ι → ZMod N) → Matrix n n ℂ)
        ((p.2 : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
          LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) =
        specialUnitaryChartComp φ E ((p.2 : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
          LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) := by
  have h1 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.1) (𝓝 0) (𝓝 0) := by
    simpa using continuous_fst.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have h2 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.2) (𝓝 0) (𝓝 0) := by
    simpa using continuous_snd.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have hq : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ (p.1, (φ p.2).1)) (𝓝 0) (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact h1.prodMk_nhds (hφ.tendsto_fst.comp h2)
  have hq' : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        (((p.1 : tracelessFields n (ι → ZMod N)) : (ι → ZMod N) → Matrix n n ℂ),
          ((φ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_coe_prod_tracelessAxialFields.comp hq
  filter_upwards [hφ.eventually_tracelessAxialGaugeChart ho hG hGt hGω,
    hq.eventually (eventually_coe_tracelessAxialGaugeChart ho), hq'.eventually hEω]
    with p h₁ h₂ h₃
  simp only [specialUnitaryChartComp, tracelessProj_coe]
  change E ((φ (tracelessCoarseGaugeChart p.1 p.2)).1 :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = _
  rw [h₁, h₂]
  exact h₃

/-- **The polarisation tensor through the `SU(n)` chart is transverse at traceless generators**
(CMP 109 (4.15), first identity, for `SU(n)`): `∑_{c′} Π(c, a; c′, (∂ω)(c′)) = 0` for traceless
`ω` and `a`, for the chart of a coarse constraint `G` covariant under the gauge charts near `0` (at
(0.4) `eventually_coarseLogC_gaugeChart`). -/
theorem sum_polarization_gaugeChartDeriv_eq_zero
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G) (ho : o.Nodup)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2)
    (ω : (ι → ZMod N) → Matrix n n ℂ) (hω : ∀ x, (ω x).trace = 0)
    (c : LatticeLink (ι → ZMod N) ι) (a : Matrix n n ℂ) (ha : a.trace = 0) :
    ∑ c', polarization (specialUnitaryChartComp φ E) c a c'
      (gaugeChartDeriv (Matrix n n ℂ) N (ω, 0) c') = 0 := by
  have hF := hφ.analyticAt_specialUnitaryChartComp hE
  have hmem : Pi.single c a ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
    refine mem_tracelessFields.2 fun l ↦ ?_
    by_cases hl : l = c
    · subst hl
      simpa using ha
    · simp [hl]
  have h := fderiv_fderiv_gaugeChartDeriv_eq_zero_of_submodule _ hF
    (hφ.fderiv_specialUnitaryChartComp_eq_zero hE hEc) (tracelessFields n (ι → ZMod N))
    (tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hφ.eventually_specialUnitaryChartComp_coarseGaugeChart ho hG hGt hGω hEω)
    (mem_tracelessFields.2 hω) hmem
  rw [fderiv_fderiv_apply_comm_of_analyticAt hF] at h
  rw [← h]
  conv_rhs => rw [← Finset.univ_sum_single (gaugeChartDeriv (Matrix n n ℂ) N (ω, 0))]
  rw [map_sum]
  rfl

end IsSpecialUnitaryBackgroundFieldChart

end Functional

/-! ### Symmetries of the `SU(n)` problem: the unique critical orbit -/

section Symmetry

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The restriction to the traceless fields of a continuous linear map keeping them. -/
noncomputable def tracelessRestrict {Y : Type*} [Fintype Y]
    (T : (Y → Matrix n n ℂ) →L[ℂ] (Y → Matrix n n ℂ))
    (hT : ∀ b ∈ tracelessFields n Y, T b ∈ tracelessFields n Y) :
    tracelessFields n Y →L[ℂ] tracelessFields n Y :=
  (T ∘L (tracelessFields n Y).subtypeL).codRestrict _ fun b ↦ hT _ b.2

omit [DecidableEq n] in
@[simp]
theorem coe_tracelessRestrict {Y : Type*} [Fintype Y]
    (T : (Y → Matrix n n ℂ) →L[ℂ] (Y → Matrix n n ℂ))
    (hT : ∀ b ∈ tracelessFields n Y, T b ∈ tracelessFields n Y) (b : tracelessFields n Y) :
    (tracelessRestrict n T hT b : Y → Matrix n n ℂ) = T b :=
  rfl

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {φ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
    tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}

namespace IsSpecialUnitaryBackgroundFieldChart

open scoped ComplexOrder in
/-- **A symmetry of the `SU(n)` variational problem moves the background field within its orbit,
half of it** (the unique critical orbit,
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`), for the chart of a
coarse constraint `G` and an averaging map `M` with the hypotheses of that theorem (at (0.4)
`coarseLogC`, `torusSpecialUnitaryBlockAverageMap`:
`minimumHypotheses_torusSpecialUnitaryBlockAverageMap`; at (0.12) and [CA]'s `𝓜`:
`eventually_minimumHypotheses_extendedBlockAverageMap`). Let `Tf`, `Tc` be complex continuous
linear maps of the fine fields and of the coarse data which keep the Hermitian fields and the
traceless fields, with `Tf` preserving the real Wilson action of the Hermitian fields and `G`
covariant near the flat field (`M` enters only through `M (exp (i Z)) = exp (i G Z)`, `hGM`). For
Hermitian traceless `b` near `0`, `Tf (Z b)` competes for the data `Tc b` with the action of
`Z b`; hence the action of `Z (Tc b)` is at most that of `Z b`, and if they are equal,
`exp (i Tf (Z b))` is a gauge transform of `exp (i Z (Tc b))` by an `SU(n)`-valued transformation
equal to `1` at the block centres. -/
theorem eventually_wilsonActionC_le_of_symmetry
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (Tf : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
    (Tc : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))
    (hTf : ∀ Z, fieldStar Z = Z → fieldStar (Tf Z) = Tf Z)
    (hTc : ∀ b, fieldStar b = b → fieldStar (Tc b) = Tc b)
    (hTf₀ : ∀ Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι),
      Tf Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι))
    (hTc₀ : ∀ b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι),
      Tc b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hW : ∀ Z, fieldStar Z = Z →
      (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 (Tf Z)).re =
        (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 Z).re)
    (hC : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (Tf Z) = Tc (G Z)) :
    ∀ᶠ b : tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b →
      ∃ (hZ : fieldStar (Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) =
            Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        (hZ' : fieldStar ((φ (tracelessRestrict n Tc hTc₀ b)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
            (φ (tracelessRestrict n Tc hTc₀ b)).1),
        (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
            ((φ (tracelessRestrict n Tc hTc₀ b)).1 :
            LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).re ≤
          (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
            ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).re ∧
        ((wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
            ((φ (tracelessRestrict n Tc hTc₀ b)).1 :
            LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).re =
          (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
            ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).re →
          ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ z, u (torusBlockCenter L N z) = 1) ∧
            specialUnitaryField (Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
                hZ (hTf₀ _ (coe_mem_tracelessFields o (φ b).1)) =
              gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (specialUnitaryField ((φ (tracelessRestrict n Tc hTc₀ b)).1 :
                  LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) hZ'
                  (coe_mem_tracelessFields o _))) := by
  have hmin := hφ.eventually_isMinOn_gaugeTransform_map hG hGs hGt hGM hMG ha hc ho ho' hε hMc
  set Tc' := tracelessRestrict n Tc hTc₀ with hTc'
  have hTc0 : Tendsto Tc' (𝓝 0) (𝓝 0) := by simpa using Tc'.continuous.tendsto 0
  have hZ0 := hφ.tendsto_coe_fst
  have hW0 : Tendsto (fun b ↦ Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Tf.continuous.tendsto 0).comp hZ0
  filter_upwards [hTc0.eventually hmin, hφ.eventually_tracelessAxialStar hG.2.1 hGs,
    hφ.eventually_coarseLogC_eq hGt, hZ0.eventually hC,
    hW0.eventually (eventually_norm_plaquetteHolonomy_expField_sub_one_le hε), hW0.eventually hGM]
    with b hbmin hbstar hbeq hbcov hbpl hbM hb
  have hbs : tracelessStar n _ b = b := Subtype.ext (by rw [coe_tracelessStar]; exact hb)
  have hZb : fieldStar ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
      (φ b).1 := by
    have h := congrArg Subtype.val (hbstar hbs).1
    rwa [coe_tracelessAxialStar] at h
  have hWb : fieldStar (Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) =
      Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) := hTf _ hZb
  have hWtr := hTf₀ _ (coe_mem_tracelessFields o (φ b).1)
  have hRb : fieldStar ((Tc' b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = Tc' b := hTc _ hb
  obtain ⟨hZ', hU⟩ := hbmin hRb
  have hM : M (specialUnitaryField _ hWb hWtr) =
      specialUnitaryField _ hRb (Tc' b).2 := by
    refine hbM hWb hWtr _ hRb (Tc' b).2 ?_
    rw [hbcov hZb, hbeq]
    rfl
  have hpl : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField _ hWb hWtr) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε := fun p ↦ by
    rw [← coe_plaquetteHolonomy_toUnitaryField, toUnitaryField_specialUnitaryField,
      coe_plaquetteHolonomy_unitaryField]
    exact hbpl p
  obtain ⟨hle, hgauge⟩ := hU _ hpl hM
  have hSW := plaquetteAction_toUnitaryField_specialUnitaryField _ hWb hWtr
  rw [hW _ hZb] at hSW
  have hSZ := plaquetteAction_toUnitaryField_specialUnitaryField _ hZ'
    (coe_mem_tracelessFields o (φ (Tc' b)).1)
  refine ⟨hWb, hZ', by rw [← hSW, ← hSZ]; exact hle, fun heq ↦ hgauge ?_⟩
  rw [hSW, hSZ, heq]

open scoped ComplexOrder in
/-- **A symmetry of the `SU(n)` problem with an inverse moves the background field within its
orbit**: for Hermitian traceless `b` near `0`, `exp (i Tf (Z b))` is a gauge transform of
`exp (i Z (Tc b))` by a unitary transformation equal to `1` at the block centres; `(G, M)` as in
`IsSpecialUnitaryBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry`. -/
theorem eventually_exists_gaugeTransform_of_symmetry
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (Tf Tf' : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
    (Tc Tc' : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))
    (hTf : ∀ Z, fieldStar Z = Z → fieldStar (Tf Z) = Tf Z)
    (hTf' : ∀ Z, fieldStar Z = Z → fieldStar (Tf' Z) = Tf' Z)
    (hTc : ∀ b, fieldStar b = b → fieldStar (Tc b) = Tc b)
    (hTc' : ∀ b, fieldStar b = b → fieldStar (Tc' b) = Tc' b)
    (hTf₀ : ∀ Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι),
      Tf Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι))
    (hTf₀' : ∀ Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι),
      Tf' Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι))
    (hTc₀ : ∀ b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι),
      Tc b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hTc₀' : ∀ b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι),
      Tc' b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hW : ∀ Z, fieldStar Z = Z →
      (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 (Tf Z)).re =
        (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 Z).re)
    (hW' : ∀ Z, fieldStar Z = Z →
      (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 (Tf' Z)).re =
        (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 Z).re)
    (hC : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (Tf Z) = Tc (G Z))
    (hC' : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (Tf' Z) = Tc' (G Z))
    (hinv : ∀ b, Tc' (Tc b) = b) :
    ∀ᶠ b : tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b →
      ∃ (hZ : fieldStar (Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) =
            Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        (hZ' : fieldStar ((φ (tracelessRestrict n Tc hTc₀ b)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
            (φ (tracelessRestrict n Tc hTc₀ b)).1)
        (u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)), (∀ z, u (torusBlockCenter L N z) = 1) ∧
          unitaryField (Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) hZ =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField ((φ (tracelessRestrict n Tc hTc₀ b)).1 :
                LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) hZ') := by
  set Tr := tracelessRestrict n Tc hTc₀
  have hTr : Tendsto Tr (𝓝 0) (𝓝 0) := by simpa using Tr.continuous.tendsto 0
  filter_upwards [hφ.eventually_wilsonActionC_le_of_symmetry ho ho' hG hGs hGt hGM hMG ha hc hε
      hMc Tf Tc hTf hTc hTf₀ hTc₀ hW hC,
    hTr.eventually (hφ.eventually_wilsonActionC_le_of_symmetry ho ho' hG hGs hGt hGM hMG ha hc hε
      hMc Tf' Tc' hTf' hTc' hTf₀' hTc₀' hW' hC')] with b h₁ h₂ hb
  obtain ⟨hZ, hZ', hle, hgauge⟩ := h₁ hb
  have hRb : fieldStar ((Tr b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = Tr b := hTc _ hb
  obtain ⟨-, -, hle', -⟩ := h₂ hRb
  have hback : tracelessRestrict n Tc' hTc₀' (Tr b) = b := Subtype.ext (hinv _)
  rw [hback] at hle'
  obtain ⟨u, hu, h⟩ := hgauge (le_antisymm hle hle')
  refine ⟨hZ, hZ', Matrix.specialUnitaryGroup.toUnitary ∘ u, fun z ↦ by simp [hu z], ?_⟩
  have h' := congrArg toUnitaryField h
  rwa [toUnitaryField_gaugeTransform, toUnitaryField_specialUnitaryField,
    toUnitaryField_specialUnitaryField] at h'

open scoped ComplexOrder in
/-- **The second derivative of the functional through the `SU(n)` chart is invariant under a
symmetry of the problem with an inverse**: for `E` analytic at `0`, invariant under `Tf` and under
the gauge transformations equal to `1` at the block centres on the Hermitian fields near `0`, and
`Tc` commuting with the traceless projection, `F″(0) (Tc u) (Tc v) = F″(0) u v`,
`F = specialUnitaryChartComp ψ E`; `(G, M)` as in
`IsSpecialUnitaryBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry`. -/
theorem fderiv_fderiv_apply_map_eq_of_symmetry
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (Tf Tf' : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
    (Tc Tc' : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))
    (hTf : ∀ Z, fieldStar Z = Z → fieldStar (Tf Z) = Tf Z)
    (hTf' : ∀ Z, fieldStar Z = Z → fieldStar (Tf' Z) = Tf' Z)
    (hTc : ∀ b, fieldStar b = b → fieldStar (Tc b) = Tc b)
    (hTc' : ∀ b, fieldStar b = b → fieldStar (Tc' b) = Tc' b)
    (hTf₀ : ∀ Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι),
      Tf Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι))
    (hTf₀' : ∀ Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι),
      Tf' Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι))
    (hTc₀ : ∀ b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι),
      Tc b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hTc₀' : ∀ b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι),
      Tc' b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hW : ∀ Z, fieldStar Z = Z →
      (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 (Tf Z)).re =
        (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 Z).re)
    (hW' : ∀ Z, fieldStar Z = Z →
      (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 (Tf' Z)).re =
        (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1 Z).re)
    (hC : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (Tf Z) = Tc (G Z))
    (hC' : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (Tf' Z) = Tc' (G Z))
    (hinv : ∀ b, Tc' (Tc b) = b)
    (hTcP : ∀ b, (tracelessProj n (LatticeLink (ι → ZMod N) ι) (Tc b) :
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = Tc (tracelessProj n _ b))
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hET : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z → E (Tf Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (u v : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
    fderiv ℂ (fderiv ℂ (specialUnitaryChartComp φ E)) 0 (Tc u) (Tc v) =
      fderiv ℂ (fderiv ℂ (specialUnitaryChartComp φ E)) 0 u v := by
  refine fderiv_fderiv_apply_map_eq_of_eventually_fieldStar
    (hφ.analyticAt_specialUnitaryChartComp hE) Tc ?_ u v
  set P := tracelessProj n (LatticeLink (ι → ZMod N) ι) with hP
  set Tr := tracelessRestrict n Tc hTc₀
  have hP0 : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
  have hTr : Tendsto Tr (𝓝 0) (𝓝 0) := by simpa using Tr.continuous.tendsto 0
  have hZ0 := hφ.tendsto_coe_fst
  have hW0 : Tendsto (fun b ↦ Tf ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Tf.continuous.tendsto 0).comp hZ0
  have hpair := ((hZ0.comp hTr).prodMk_nhds hW0).comp hP0
  filter_upwards [hP0.eventually (hφ.eventually_exists_gaugeTransform_of_symmetry ho ho' hG hGs hGt
      hGM hMG ha hc hε hMc Tf Tf' Tc Tc' hTf hTf' hTc hTc' hTf₀ hTf₀' hTc₀ hTc₀' hW hW' hC hC'
      hinv),
    hpair.eventually hEg, (hZ0.comp hP0).eventually hET,
    hP0.eventually (hφ.eventually_tracelessAxialStar hG.2.1 hGs)] with b hgauge hEg' hET' hbstar
    hb
  have hPb : fieldStar ((P b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = P b := by
    rw [← coe_tracelessStar, ← tracelessProj_fieldStar, hb]
  obtain ⟨hZ, hZ', w, hw, h⟩ := hgauge hPb
  have hPT : P (Tc b) = Tr (P b) := Subtype.ext (hTcP b)
  have hZb : fieldStar ((φ (P b)).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
      (φ (P b)).1 := by
    have h := congrArg Subtype.val (hbstar (Subtype.ext (by rw [coe_tracelessStar]; exact hPb))).1
    rwa [coe_tracelessAxialStar] at h
  simp only [Function.comp_apply] at hEg' hET'
  change E ((φ (P (Tc b))).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
    E ((φ (P b)).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
  rw [hPT]
  exact (hEg' hZ' hZ (coe_mem_tracelessFields o _) (hTf₀ _ (coe_mem_tracelessFields o _)) w hw
    h).symm.trans (hET' hZb)

end IsSpecialUnitaryBackgroundFieldChart

end Symmetry

/-! ### Traceless fields under the symmetries -/

section TracelessSymmetry

variable {n : Type*} [Fintype n] [DecidableEq n] {X ι : Type*} [AddCommGroup X]

theorem cubicalFieldCLM_mem_tracelessFields (e : ι → X) (φ' : X ≃ X) (σ : Equiv.Perm ι)
    (s : ι → ℤˣ) {Z : LatticeLink X ι → Matrix n n ℂ}
    (hZ : Z ∈ tracelessFields n (LatticeLink X ι)) :
    cubicalFieldCLM e φ' σ s Z ∈ tracelessFields n (LatticeLink X ι) :=
  mem_tracelessFields.2 fun l ↦ by
    rw [cubicalFieldCLM_apply]
    split_ifs
    · exact hZ _
    · rw [Matrix.trace_neg, hZ _, neg_zero]

theorem coe_tracelessProj_cubicalFieldCLM (e : ι → X) (φ' : X ≃ X) (σ : Equiv.Perm ι)
    (s : ι → ℤˣ) (Z : LatticeLink X ι → Matrix n n ℂ) :
    (tracelessProj n _ (cubicalFieldCLM e φ' σ s Z) : LatticeLink X ι → Matrix n n ℂ) =
      cubicalFieldCLM e φ' σ s (tracelessProj n _ Z) := by
  funext l
  simp only [coe_tracelessProj_apply, cubicalFieldCLM_apply]
  split_ifs
  · rfl
  · rw [Matrix.trace_neg, neg_div, neg_smul]
    abel

theorem trace_units_mul_mul_inv (g : (Matrix n n ℂ)ˣ) (a : Matrix n n ℂ) :
    ((g : Matrix n n ℂ) * a * ((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).trace = a.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem fieldConj_mem_tracelessFields {Y : Type*} (g : (Matrix n n ℂ)ˣ) {Z : Y → Matrix n n ℂ}
    (hZ : Z ∈ tracelessFields n Y) : fieldConj g Z ∈ tracelessFields n Y :=
  mem_tracelessFields.2 fun l ↦ by rw [fieldConj_apply, trace_units_mul_mul_inv]; exact hZ l

theorem coe_tracelessProj_fieldConj {Y : Type*} (g : (Matrix n n ℂ)ˣ) (Z : Y → Matrix n n ℂ) :
    (tracelessProj n Y (fieldConj g Z) : Y → Matrix n n ℂ) =
      fieldConj g (tracelessProj n Y Z) := by
  funext l
  simp only [coe_tracelessProj_apply, fieldConj_apply, trace_units_mul_mul_inv]
  rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]

theorem fieldStar_fieldConj_toUnits {Y : Type*} (u : unitary (Matrix n n ℂ))
    (Z : Y → Matrix n n ℂ) :
    fieldStar (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (fieldStar Z) := by
  funext l
  change star ((u : Matrix n n ℂ) * Z l * star (u : Matrix n n ℂ)) =
    (u : Matrix n n ℂ) * star (Z l) * star (u : Matrix n n ℂ)
  rw [star_mul, star_mul, star_star, mul_assoc]

theorem fieldConj_toUnits_single {Y : Type*} [DecidableEq Y] (u : unitary (Matrix n n ℂ))
    (y : Y) (x : Matrix n n ℂ) :
    fieldConj (Unitary.toUnits u) (Pi.single y x) =
      Pi.single y ((u : Matrix n n ℂ) * x * star (u : Matrix n n ℂ)) := by
  funext z
  rw [fieldConj_apply]
  by_cases h : z = y
  · subst h
    simp only [Pi.single_eq_same]
    rfl
  · simp [Pi.single_eq_of_ne h]

theorem fieldStar_fieldShiftCLM {Y : Type*} [AddCommGroup Y] (t : Y)
    (Z : LatticeLink Y ι → Matrix n n ℂ) :
    fieldStar (fieldShiftCLM t Z) = fieldShiftCLM t (fieldStar Z) :=
  rfl

theorem fieldShiftCLM_mem_tracelessFields {Y : Type*} [AddCommGroup Y] (t : Y)
    {Z : LatticeLink Y ι → Matrix n n ℂ} (hZ : Z ∈ tracelessFields n (LatticeLink Y ι)) :
    fieldShiftCLM t Z ∈ tracelessFields n (LatticeLink Y ι) :=
  mem_tracelessFields.2 fun _ ↦ hZ _

end TracelessSymmetry

/-! ### The polarisation tensor through the `SU(n)` chart: symmetries and the kernel -/

section Kernel

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}
  {φ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
    tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
  {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ}

namespace IsSpecialUnitaryBackgroundFieldChart

open scoped ComplexOrder in
/-- **The polarisation tensor through the `SU(n)` chart is hypercubic covariant** (CMP 109
(1.21), second line, for `SU(n)`): for `(G, M)` as in `eventually_wilsonActionC_le_of_symmetry`
with `G` covariant under `r` and `r⁻¹` near `0` (about the centre of the block `0`; at (0.4) for odd
`L` or `r` a permutation of the axes, `eventually_coarseLogC_latticeIsometryCLM`), and `E`
analytic at `0`, invariant under `r` and under the gauge transformations equal to `1` at the block
centres on the Hermitian fields near `0`, `Π(r c, ± a; r c′, ± a′) = Π(c, a; c′, a′)`. -/
theorem polarization_latticeIsometry
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (r : SignedPerm ι)
    (hGr : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ) (blockSignedPerm L r) Z) =
        latticeIsometryCLM (ZMod N) (Matrix n n ℂ) (SemidirectProduct.inr r) (G Z))
    (hGr' : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ) (blockSignedPerm L r⁻¹) Z) =
        latticeIsometryCLM (ZMod N) (Matrix n n ℂ) (SemidirectProduct.inr r⁻¹) (G Z))
    (hE : AnalyticAt ℂ E 0)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ) (blockSignedPerm L r) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (c c' : LatticeLink (ι → ZMod N) ι) (a a' : Matrix n n ℂ) :
    polarization (specialUnitaryChartComp φ E)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
          (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
            (fun i ↦ r.left (r.right i)) c)
        (if r.left (r.right c.dir) = 1 then a else -a)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
          (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
            (fun i ↦ r.left (r.right i)) c')
        (if r.left (r.right c'.dir) = 1 then a' else -a') =
      polarization (specialUnitaryChartComp φ E) c a c' a' := by
  have hsingle (x : LatticeLink (ι → ZMod N) ι) (y : Matrix n n ℂ) :
      latticeIsometryCLM (ZMod N) (Matrix n n ℂ) (SemidirectProduct.inr r) (Pi.single x y) =
        Pi.single (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
          (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
            (fun i ↦ r.left (r.right i)) x) (if r.left (r.right x.dir) = 1 then y else -y) := by
    rw [latticeIsometryCLM_inr, cubicalFieldCLM_single]
  have key := hφ.fderiv_fderiv_apply_map_eq_of_symmetry ho ho' hG hGs hGt hGM hMG ha hc hε hMc
    (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ) (blockSignedPerm L r))
    (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ) (blockSignedPerm L r⁻¹))
    (latticeIsometryCLM (ZMod N) (Matrix n n ℂ) (SemidirectProduct.inr r))
    (latticeIsometryCLM (ZMod N) (Matrix n n ℂ) (SemidirectProduct.inr r⁻¹))
    (fun Z hZ ↦ by rw [latticeIsometryCLM_blockSignedPerm, fieldStar_cubicalFieldCLM, hZ])
    (fun Z hZ ↦ by rw [latticeIsometryCLM_blockSignedPerm, fieldStar_cubicalFieldCLM, hZ])
    (fun b hb ↦ by rw [latticeIsometryCLM_inr, fieldStar_cubicalFieldCLM, hb])
    (fun b hb ↦ by rw [latticeIsometryCLM_inr, fieldStar_cubicalFieldCLM, hb])
    (fun Z hZ ↦ by
      rw [latticeIsometryCLM_blockSignedPerm]
      exact cubicalFieldCLM_mem_tracelessFields _ _ _ _ hZ)
    (fun Z hZ ↦ by
      rw [latticeIsometryCLM_blockSignedPerm]
      exact cubicalFieldCLM_mem_tracelessFields _ _ _ _ hZ)
    (fun b hb ↦ by
      rw [latticeIsometryCLM_inr]
      exact cubicalFieldCLM_mem_tracelessFields _ _ _ _ hb)
    (fun b hb ↦ by
      rw [latticeIsometryCLM_inr]
      exact cubicalFieldCLM_mem_tracelessFields _ _ _ _ hb)
    (fun Z _ ↦ by
      rw [latticeIsometryCLM_blockSignedPerm,
        wilsonActionC_cubicalFieldCLM (isCubical_toPerm_blockSignedPerm r) _ traceCLM_mul_comm Z])
    (fun Z _ ↦ by
      rw [latticeIsometryCLM_blockSignedPerm,
        wilsonActionC_cubicalFieldCLM (isCubical_toPerm_blockSignedPerm r⁻¹) _ traceCLM_mul_comm Z])
    hGr hGr'
    (latticeIsometryCLM_inr_inv_apply r)
    (fun b ↦ by
      rw [latticeIsometryCLM_inr]
      exact coe_tracelessProj_cubicalFieldCLM _ _ _ _ b)
    hE hEr hEg (Pi.single c a) (Pi.single c' a')
  rw [hsingle, hsingle] at key
  exact key

open scoped ComplexOrder in
/-- **The polarisation tensor through the `SU(n)` chart is invariant under the unitary
conjugations** (CMP 109 (1.21), first step, for `SU(n)`):
`Π(c, u a u⋆; c′, u b u⋆) = Π(c, a; c′, b)`, for `(G, M)` as in
`eventually_wilsonActionC_le_of_symmetry` with `G` covariant under every constant unitary
conjugation near `0` (at (0.4) `eventually_coarseLogC_fieldConj`, at (0.12) one radius for all
unitaries, `eventually_barycentricCoarseLogC_unitary_fieldConj`). -/
theorem polarization_fieldConj
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (hGc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), fieldStar Z = Z →
        G (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (G Z))
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (u : unitary (Matrix n n ℂ)) (c c' : LatticeLink (ι → ZMod N) ι) (a b : Matrix n n ℂ) :
    polarization (specialUnitaryChartComp φ E) c ((u : Matrix n n ℂ) * a * star (u : Matrix n n ℂ))
        c' ((u : Matrix n n ℂ) * b * star (u : Matrix n n ℂ)) =
      polarization (specialUnitaryChartComp φ E) c a c' b := by
  have key := hφ.fderiv_fderiv_apply_map_eq_of_symmetry ho ho' hG hGs hGt hGM hMG ha hc hε hMc
    (fieldConj (Unitary.toUnits u)) (fieldConj (Unitary.toUnits u⁻¹))
    (fieldConj (Unitary.toUnits u)) (fieldConj (Unitary.toUnits u⁻¹))
    (fun Z hZ ↦ by rw [fieldStar_fieldConj_toUnits, hZ])
    (fun Z hZ ↦ by rw [fieldStar_fieldConj_toUnits, hZ])
    (fun b hb ↦ by rw [fieldStar_fieldConj_toUnits, hb])
    (fun b hb ↦ by rw [fieldStar_fieldConj_toUnits, hb])
    (fun Z hZ ↦ fieldConj_mem_tracelessFields _ hZ) (fun Z hZ ↦ fieldConj_mem_tracelessFields _ hZ)
    (fun b hb ↦ fieldConj_mem_tracelessFields _ hb) (fun b hb ↦ fieldConj_mem_tracelessFields _ hb)
    (fun Z _ ↦ by rw [wilsonActionC_fieldConj _ _ traceCLM_mul_comm])
    (fun Z _ ↦ by rw [wilsonActionC_fieldConj _ _ traceCLM_mul_comm])
    (hGc u) (hGc u⁻¹)
    (fun b ↦ by rw [map_inv, fieldConj_inv_fieldConj]) (fun b ↦ coe_tracelessProj_fieldConj _ b)
    hE ((hEc u).mono fun _ h _ ↦ h) hEg (Pi.single c a) (Pi.single c' b)
  rw [fieldConj_toUnits_single, fieldConj_toUnits_single] at key
  exact key

open scoped ComplexOrder in
/-- **The polarisation tensor through the `SU(n)` chart is translation invariant** (CMP 109
(1.21), second line, for translations, `SU(n)`): for `(G, M)` as in
`eventually_wilsonActionC_le_of_symmetry` with `G` translation covariant near `0` (at (0.4)
`coarseLogC_fieldShift`, at (0.12) `barycentricCoarseLogC_fieldShift`) and `E` invariant on the
Hermitian fields near `0` under the translation by `L s`, `Π(c - s, a; c′ - s, b) = Π(c, a; c′, b)`.
-/
theorem polarization_shift
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (hGsh : ∀ s : ι → ZMod N, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      fieldStar Z = Z → G (fieldShift (fineShift L N s) Z) = fieldShift s (G Z))
    (hE : AnalyticAt ℂ E 0) (s : ι → ZMod N)
    (hEs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      E (fieldShift (fineShift L N s) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (c c' : LatticeLink (ι → ZMod N) ι) (a b : Matrix n n ℂ) :
    polarization (specialUnitaryChartComp φ E) ⟨c.site - s, c.dir⟩ a ⟨c'.site - s, c'.dir⟩ b =
      polarization (specialUnitaryChartComp φ E) c a c' b := by
  have hsingle (x : LatticeLink (ι → ZMod N) ι) (y : Matrix n n ℂ) :
      fieldShiftCLM s (Pi.single x y) = Pi.single ⟨x.site - s, x.dir⟩ y := by
    funext z
    change (Pi.single x y : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (linkTranslate s z) =
      (Pi.single ((linkTranslate s).symm x) y : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) z
    by_cases h : z = (linkTranslate s).symm x
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
      exact fun h' ↦ h (by rw [← h', Equiv.symm_apply_apply])
  have key := hφ.fderiv_fderiv_apply_map_eq_of_symmetry ho ho' hG hGs hGt hGM hMG ha hc hε hMc
    (fieldShiftCLM (fineShift L N s)) (fieldShiftCLM (fineShift L N (-s)))
    (fieldShiftCLM s) (fieldShiftCLM (-s))
    (fun Z hZ ↦ by rw [fieldStar_fieldShiftCLM, hZ])
    (fun Z hZ ↦ by rw [fieldStar_fieldShiftCLM, hZ])
    (fun b hb ↦ by rw [fieldStar_fieldShiftCLM, hb])
    (fun b hb ↦ by rw [fieldStar_fieldShiftCLM, hb])
    (fun Z hZ ↦ fieldShiftCLM_mem_tracelessFields _ hZ)
    (fun Z hZ ↦ fieldShiftCLM_mem_tracelessFields _ hZ)
    (fun b hb ↦ fieldShiftCLM_mem_tracelessFields _ hb)
    (fun b hb ↦ fieldShiftCLM_mem_tracelessFields _ hb)
    (fun Z _ ↦ by rw [fieldShiftCLM_apply, wilsonActionC_fieldShift])
    (fun Z _ ↦ by rw [fieldShiftCLM_apply, wilsonActionC_fieldShift])
    ((hGsh s).mono fun Z h hZ ↦ by
      rw [fieldShiftCLM_apply, fieldShiftCLM_apply]
      exact h hZ)
    ((hGsh (-s)).mono fun Z h hZ ↦ by
      rw [fieldShiftCLM_apply, fieldShiftCLM_apply]
      exact h hZ)
    (fun b ↦ by
      rw [fieldShiftCLM_apply, fieldShiftCLM_apply, fieldShift_fieldShift, neg_add_cancel,
        fieldShift_zero])
    (fun b ↦ by funext l; rfl)
    hE hEs hEg (Pi.single c a) (Pi.single c' b)
  rw [hsingle, hsingle] at key
  exact key

open scoped ComplexOrder in
/-- **The factor `δ^{ab}` through the `SU(n)` chart** (Schur's lemma on `𝔰𝔩(n)`,
`Matrix.exists_eq_smul_trace_mul`): `Π(c, a; c′, b) = π(c, c′) tr (a b)` for traceless `b`; `(G, M)`
as in `polarization_fieldConj`. -/
theorem exists_polarization_eq_mul_trace
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (hGc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), fieldStar Z = Z →
        G (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (G Z))
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (c c' : LatticeLink (ι → ZMod N) ι) : ∃ π : ℂ, ∀ a b : Matrix n n ℂ, b.trace = 0 →
      polarization (specialUnitaryChartComp φ E) c a c' b = π * (a * b).trace := by
  have hinv : Matrix.IsUnitaryConjInvariant
      (polarizationForm (specialUnitaryChartComp φ E) c c') := by
    intro u hu X Y'
    simpa [polarizationForm_apply] using
      hφ.polarization_fieldConj ho ho' hG hGs hGt hGM hMG ha hc hε hMc hGc hE hEc hEg ⟨u, hu⟩ c c'
        X Y'
  obtain ⟨π, hπ⟩ := Matrix.exists_eq_smul_trace_mul hinv
  exact ⟨π, fun a b hb ↦ by rw [← polarizationForm_apply, hπ a b hb]⟩

open scoped ComplexOrder in
/-- **The vacuum polarisation tensor through the `SU(n)` chart** (CMP 109 (1.21), colour and
translations, `SU(n)`): `Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`; `(G, M)`
as in `polarization_fieldConj` and `polarization_shift`. -/
theorem exists_polarization_eq_mul_trace_sub
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (hGc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), fieldStar Z = Z →
        G (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (G Z))
    (hGsh : ∀ s : ι → ZMod N, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      fieldStar Z = Z → G (fieldShift (fineShift L N s) Z) = fieldShift s (G Z))
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEs : ∀ s : ι → ZMod N, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      fieldStar Z = Z → E (fieldShift (fineShift L N s) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1) :
    ∃ π : (ι → ZMod N) → ι → ι → ℂ, ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ),
      b.trace = 0 → polarization (specialUnitaryChartComp φ E) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace := by
  have h (y : ι → ZMod N) (μ ν : ι) :=
    hφ.exists_polarization_eq_mul_trace ho ho' hG hGs hGt hGM hMG ha hc hε hMc hGc hE hEc hEg
      ⟨y, μ⟩ ⟨0, ν⟩
  choose π hπ using h
  refine ⟨π, fun x x' μ ν a b hb ↦ ?_⟩
  have hs := hφ.polarization_shift ho ho' hG hGs hGt hGM hMG ha hc hε hMc hGsh hE x' (hEs x') hEg
    ⟨x, μ⟩ ⟨x', ν⟩ a b
  rw [← hs, ← hπ (x - x') μ ν a b hb]
  simp only [sub_self]

open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient through the `SU(n)` background field is a polarisation
kernel** (CMP 109 (5.7)–(5.9), gauge group `SU(n)`, every `n ≥ 2`), on the coarse torus, for
`(G, M)` as in `eventually_wilsonActionC_le_of_symmetry` with `G` covariant near `0` under the gauge
charts and the reflection `-1` about the centre of the block `0` (at (0.4) for odd `L`:
`eventually_coarseLogC_gaugeChart`, `eventually_coarseLogC_latticeIsometryCLM`), and a term `E`
analytic at `0`, invariant near `0` under the unitary conjugations and the
gauge chart, on the Hermitian fields near `0` under the reflection `-1`, and on the traceless
Hermitian fields near `0` under the gauge transformations equal to `1` at the block centres. -/
theorem isPolarizationKernel
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hn : 1 < Fintype.card n)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    (hGr : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) =
        latticeIsometryCLM (ZMod N) (Matrix n n ℂ)
          (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1)) (G Z))
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    {π : (ι → ZMod N) → ι → ι → ℂ}
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp φ E) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace) :
    IsPolarizationKernel (Pi.single · 1) fun μ ν y ↦ π y μ ν :=
  have hinv : (SemidirectProduct.inl fun _ : ι ↦ (-1 : ℤˣ) : SignedPerm ι)⁻¹ =
      SemidirectProduct.inl fun _ ↦ -1 := by
    rw [← map_inv]
    congr 1
  isPolarizationKernel_of_polarization (hφ.analyticAt_specialUnitaryChartComp hE) hn
    (fun ω hω c a ha ↦ hφ.sum_polarization_gaugeChartDeriv_eq_zero ho hG hGt hGω hE hEc hEω ω hω
      c a ha)
    (hφ.polarization_latticeIsometry ho ho' hG hGs hGt hGM hMG ha hc hε hMc _ hGr
      (by rw [hinv]; exact hGr) hE hEr hEg) hπ

open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient through the `SU(n)` background field exists and is a
polarisation kernel**: there is `π` with `Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on
traceless `b`, and every such `π` is a polarisation kernel; for `(G, M)` as in
`isPolarizationKernel` with `G` also covariant under the constant unitary conjugations and the
translations by whole blocks, and `E` as in `isPolarizationKernel`, also invariant on the
Hermitian fields near `0` under the translations by whole blocks. -/
theorem exists_isPolarizationKernel
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ G)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hn : 1 < Fintype.card n)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε})
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    (hGc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), fieldStar Z = Z →
        G (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (G Z))
    (hGsh : ∀ s : ι → ZMod N, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      fieldStar Z = Z → G (fieldShift (fineShift L N s) Z) = fieldShift s (G Z))
    (hGr : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), fieldStar Z = Z →
      G (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) =
        latticeIsometryCLM (ZMod N) (Matrix n n ℂ)
          (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1)) (G Z))
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEs : ∀ s : ι → ZMod N, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      fieldStar Z = Z → E (fieldShift (fineShift L N s) Z) = E Z)
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields n _ → p.2 ∈ tracelessFields n _ →
        ∀ u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1) :
    ∃ π : (ι → ZMod N) → ι → ι → ℂ, (∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ),
      b.trace = 0 → polarization (specialUnitaryChartComp φ E) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace) ∧
      IsPolarizationKernel (Pi.single · 1) fun μ ν y ↦ π y μ ν := by
  obtain ⟨π, hπ⟩ := hφ.exists_polarization_eq_mul_trace_sub ho ho' hG hGs hGt hGM hMG ha hc hε
    hMc hGc hGsh hE hEc hEs hEg
  exact ⟨π, hπ, hφ.isPolarizationKernel ho ho' hn hG hGs hGt hGM hMG ha hc hε hMc hGω hGr hE hEc
    hEω hEr hEg hπ⟩

end IsSpecialUnitaryBackgroundFieldChart

end Kernel

/-! ### One kernel for `SU(2)` -/

section Two

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}
  {ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
    axialFields (Matrix n n ℂ) L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
  {φ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
    tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
  {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ}

/-- **For `n = 2` the coefficients of the `U(2)` and `SU(2)` background fields are one kernel**:
a coefficient representing the polarisation tensor of `b ↦ E (Z_U b)` on traceless colours is
the coefficient representing that of `specialUnitaryChartComp ψ E`. -/
theorem IsSpecialUnitaryBackgroundFieldChart.coeff_eq_of_card_eq_two (hn : Fintype.card n = 2)
    (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o (traceCLM n) ψ)
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ) (hE : AnalyticAt ℂ E 0)
    {π π' : (ι → ZMod N) → ι → ι → ℂ}
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (hπ' : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp φ E) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π' (x - x') μ ν * (a * b).trace) :
    π = π' := by
  funext y μ ν
  obtain ⟨b, hb, hbb⟩ := exists_traceless_trace_mul_self_eq_two (n := n) (by omega)
  have h := hφ.polarization_eq_of_card_eq_two hn hψ hE ⟨y, μ⟩ ⟨0, ν⟩ hb hb
  rw [hπ _ _ _ _ _ _ hb, sub_zero, hbb] at h
  have h' := hπ' y 0 μ ν b b hb
  rw [sub_zero, hbb] at h'
  have h2 : π y μ ν * 2 = π' y μ ν * 2 := h.trans h'
  linear_combination h2 / 2

end Two

end LatticeGauge
