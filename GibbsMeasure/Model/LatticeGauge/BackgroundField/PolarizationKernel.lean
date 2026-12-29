/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Euclidean
public import GibbsMeasure.Model.LatticeGauge.WardIdentity
public import GibbsMeasure.Model.LatticeGauge.PolarizationKernel

/-!
# The vacuum polarisation coefficient through the background field is a polarisation kernel

T. Bałaban, CMP 109 (1987), (5.7)–(5.9), for the coefficient `π_{μν}(y)` of the polarisation
tensor of a term `E` of the fine field read through a chart `ψ = (Z, λ)` of the background field
(`IsBackgroundFieldChart`, one averaging step from `(ℤ/LN)^ι` to `(ℤ/N)^ι`, `G ⊆ U(n)`):
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`
(`IsBackgroundFieldChart.exists_polarization_eq_mul_trace_sub`). For `n ≥ 2`:

* **bond exchange** (5.8) (`IsBackgroundFieldChart.coeff_neg`): `π_{νμ}(-y) = π_{μν}(y)`, from the
  symmetry of the second derivative;
* **reflection of all the directions** ((5.7), `ε = -1`;
  `IsBackgroundFieldChart.coeff_neg_sub_add`): `π_{μν}(-y - e_μ + e_ν) = π_{μν}(y)`, for odd `L`,
  from the hypercubic covariance
  `IsBackgroundFieldChart.coeff_signedPerm_of_polarization_eq_mul_trace` at the signed
  permutation `-1`;
* **the lattice Ward identity** (5.9) (`IsBackgroundFieldChart.sum_coeff_sub_eq_zero`):
  `∑_μ (π_{μν}(y - e_μ) - π_{μν}(y)) = 0`, from the transversality of the polarisation tensor of a
  gauge invariant functional of the coarse data (`sum_polarization_gaugeChartDeriv_eq_zero`,
  CMP 109 (4.15)), the gauge covariance of the background field
  (`IsBackgroundFieldChart.eventually_axialGaugeChart`, CMP 102 (181)), and the bond exchange.

Hence `π` is a polarisation kernel on the coarse torus
(`IsBackgroundFieldChart.isPolarizationKernel`), and a pointwise limit of such coefficients as the
tori grow is a polarisation kernel on `ℤ^ι` (`IsPolarizationKernel.of_tendsto_torus`), to which
the moment identities and the typed coefficient of
`GibbsMeasure.Model.LatticeGauge.PolarizationMoment` apply.

**The hypotheses on `E`** are those of a term of the inductive class read in the logarithmic
coordinates of the fine field at the flat field: analyticity at `0`, invariance under the constant
unitary conjugations, under the block-constant gauge transformations near `1` (`gaugeChart`), under
the gauge transformations equal to `1` at the block centres and under the reflection `-1` on the
Hermitian fields. **Not here**: the background field of `k ≥ 2` averaging steps (the minimal
configurations `U_k(V)` of CMP 102b Theorem 1 on `k` levels), and the existence of the limit
`T ↗ ℤ^d` of `π` with its decay (CMP 109 Theorem 3, the localised representation (1.7)).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι} {τ : Matrix n n ℂ →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
    axialFields (Matrix n n ℂ) L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
  {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} {π : (ι → ZMod N) → ι → ι → ℂ}

omit [DecidableEq n] in
/-- For `n ≥ 2` there is a traceless colour `b` with `tr (b b) = 2`. -/
theorem exists_traceless_trace_mul_self_eq_two (hn : 1 < Fintype.card n) :
    ∃ b : Matrix n n ℂ, b.trace = 0 ∧ (b * b).trace = 2 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  refine ⟨Matrix.single i i 1 - Matrix.single j j 1, by simp [Matrix.trace_sub], ?_⟩
  simp only [sub_mul, mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_zero]
  norm_num

namespace IsBackgroundFieldChart

/-- **Bond exchange** (CMP 109 (5.8)): `π_{νμ}(-y) = π_{μν}(y)`. -/
theorem coeff_neg (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (hn : 1 < Fintype.card n) (hE : AnalyticAt ℂ E 0)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ ν : ι) : π (-y) ν μ = π y μ ν := by
  obtain ⟨b, hb, hbb⟩ := exists_traceless_trace_mul_self_eq_two hn
  have h := polarization_comm (hψ.analyticAt_comp hE) ⟨y, μ⟩ ⟨0, ν⟩ b b
  rw [hπ _ _ _ _ _ _ hb, hπ _ _ _ _ _ _ hb, hbb, sub_zero, zero_sub] at h
  linear_combination -h / 2

/-- **Reflection of all the directions** (CMP 109 (5.7), `ε = -1`): for odd `L`,
`π_{μν}(-y - e_μ + e_ν) = π_{μν}(y)`. -/
theorem coeff_neg_sub_add (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : Matrix n n ℂ, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : Matrix n n ℂ, τ (a * star a) = 0 → a = 0) (hn : 1 < Fintype.card n)
    (hL : Odd L) (hE : AnalyticAt ℂ E 0)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2)
        (u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ ν : ι) :
    π (-y - Pi.single μ 1 + Pi.single ν 1) μ ν = π y μ ν := by
  have h := hψ.coeff_signedPerm_of_polarization_eq_mul_trace ho ho' hτ hpos hfaith hn
    (SemidirectProduct.inl fun _ ↦ -1) (Or.inl hL) hE hEr hEg hπ y μ ν
  have hy : (SemidirectProduct.inl fun _ ↦ -1 : SignedPerm ι) • y = -y := by
    rw [SignedPerm.inl_smul]
    funext i
    simp
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simpa [hy, hne] using h

/-- The background field is gauge covariant through the gauge chart: a term invariant under the
block-constant gauge transformations near `1` gives a functional of the coarse data invariant
under the coarse gauge chart near `0`. -/
theorem eventually_comp_coarseGaugeChart (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (ho : o.Nodup) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2) :
    ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) in 𝓝 0,
      E ((ψ (coarseGaugeChart p.1 p.2)).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        E ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) := by
  have hZ : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := by
    have := (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
    simpa [Function.comp_def] using this
  have hq : Tendsto (fun p : ((ι → ZMod N) → Matrix n n ℂ) ×
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ↦
        (p.1, ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))) (𝓝 0) (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact (continuous_fst.tendsto _).prodMk_nhds (hZ.comp (continuous_snd.tendsto _))
  filter_upwards [hψ.eventually_axialGaugeChart ho hτ, hq.eventually hEω] with p h₁ h₂
  rw [h₁, coe_axialGaugeChart ho]
  exact h₂

/-- A term invariant under the constant unitary conjugations gives a functional of the coarse
data invariant under them. -/
theorem eventually_comp_fieldConj (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (u : unitary (Matrix n n ℂ)) :
    ∀ᶠ b in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
      E ((ψ (fieldConj (Unitary.toUnits u) b)).1 :
        LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) := by
  have hZ : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := by
    have := (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
    simpa [Function.comp_def] using this
  filter_upwards [hψ.eventually_axialConj hτ (Unitary.toUnits u) analyticAt_coarseLogC_zero
      (eventually_coarseLogC_fieldConj _), hZ.eventually (hEc u)]
    with b h₁ h₂
  rw [h₁, coe_axialConj]
  exact h₂

/-- **The polarisation coefficient is divergence free in its second bond**:
`∑_ν (π_{μν}(y) - π_{μν}(y + e_ν)) = 0`, from the transversality of the polarisation tensor
(CMP 109 (4.15)) at the generator `ω = δ_x b`. -/
theorem sum_coeff_sub_coeff_add_eq_zero (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (ho : o.Nodup) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hn : 1 < Fintype.card n)
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ : ι) : ∑ ν, (π y μ ν - π (y + Pi.single ν 1) μ ν) = 0 := by
  obtain ⟨b, hb, hbb⟩ := exists_traceless_trace_mul_self_eq_two hn
  have h := sum_polarization_gaugeChartDeriv_eq_zero
    (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
    (hψ.analyticAt_comp hE) (hψ.eventually_comp_coarseGaugeChart ho hτ hEω)
    (hψ.eventually_comp_fieldConj hτ hEc) (Pi.single 0 b) ⟨y, μ⟩ b
  -- the infinitesimal gauge transformation of `δ_0 b` is a multiple of `b` on every link
  have hd (c : LatticeLink (ι → ZMod N) ι) :
      gaugeChartDeriv (Matrix n n ℂ) N (Pi.single 0 b, 0) c =
        ((if c.site = 0 then 1 else 0) - (if c.site + Pi.single c.dir 1 = 0 then 1 else 0) : ℂ) •
          b := by
    rw [gaugeChartDeriv_apply]
    simp only [Pi.zero_apply, add_zero, LatticeLink.target, Pi.single_apply, sub_smul, ite_smul,
      one_smul, zero_smul]
  have hterm (c : LatticeLink (ι → ZMod N) ι) :
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
          ⟨y, μ⟩ b c (gaugeChartDeriv (Matrix n n ℂ) N (Pi.single 0 b, 0) c) =
        2 * (π (y - c.site) μ c.dir *
          ((if c.site = 0 then 1 else 0) - (if c.site + Pi.single c.dir 1 = 0 then 1 else 0))) := by
    rw [hd, hπ y c.site μ c.dir b _ (by rw [Matrix.trace_smul, hb, smul_zero]), Matrix.mul_smul,
      Matrix.trace_smul, hbb, smul_eq_mul]
    ring
  simp only [hterm] at h
  rw [← Finset.mul_sum, mul_eq_zero, or_iff_right two_ne_zero] at h
  set F : LatticeLink (ι → ZMod N) ι → ℂ := fun c ↦ π (y - c.site) μ c.dir *
    ((if c.site = 0 then 1 else 0) - (if c.site + Pi.single c.dir 1 = 0 then 1 else 0)) with hF
  rw [← h, Fintype.sum_equiv LatticeLink.equivProd F (fun p ↦ F ⟨p.1, p.2⟩) (fun c ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [hF, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    add_eq_zero_iff_eq_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero,
    sub_neg_eq_add]

/-- **The lattice Ward identity** (CMP 109 (5.9)): `∑_μ (π_{μν}(y - e_μ) - π_{μν}(y)) = 0`. -/
theorem sum_coeff_sub_eq_zero (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (ho : o.Nodup) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hn : 1 < Fintype.card n)
    (hE : AnalyticAt ℂ E 0)
    (hEc : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEω : ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      E (gaugeChart L N q.1 q.2) = E q.2)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (ν : ι) : ∑ μ, (π (y - Pi.single μ 1) μ ν - π y μ ν) = 0 := by
  have h := hψ.sum_coeff_sub_coeff_add_eq_zero ho hτ hn hE hEc hEω hπ (-y) ν
  have hx (μ : ι) : π (y - Pi.single μ 1) μ ν - π y μ ν =
      -(π (-y) ν μ - π (-y + Pi.single μ 1) ν μ) := by
    rw [← hψ.coeff_neg hn hE hπ y, ← hψ.coeff_neg hn hE hπ (y - Pi.single μ 1),
      show -(y - Pi.single μ 1) = -y + Pi.single μ 1 by abel]
    ring
  simp only [hx, Finset.sum_neg_distrib, h, neg_zero]

/-- **The vacuum polarisation coefficient is a polarisation kernel** (CMP 109 (5.7)–(5.9)) on the
coarse torus, for `n ≥ 2`, odd `L` and a term `E` analytic at `0` and invariant under the constant
unitary conjugations, the block-constant gauge transformations near `1`, the gauge
transformations equal to `1` at the block centres and the reflection `-1` on the Hermitian
fields. -/
theorem isPolarizationKernel (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : Matrix n n ℂ, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : Matrix n n ℂ, τ (a * star a) = 0 → a = 0) (hn : 1 < Fintype.card n)
    (hL : Odd L) (hE : AnalyticAt ℂ E 0)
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
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2)
        (u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace) :
    IsPolarizationKernel (Pi.single · 1) fun μ ν y ↦ π y μ ν where
  ward ν y := hψ.sum_coeff_sub_eq_zero ho hτ hn hE hEc hEω hπ y ν
  reflect μ ν y := hψ.coeff_neg_sub_add ho ho' hτ hpos hfaith hn hL hE hEr hEg hπ y μ ν
  exchange μ ν y := hψ.coeff_neg hn hE hπ y ν μ

end IsBackgroundFieldChart

end LatticeGauge
