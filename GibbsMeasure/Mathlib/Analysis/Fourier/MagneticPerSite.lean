/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorus

/-!
# The per-site log-determinant and its constant-curvature coefficient

For two families `h₀(s)`, `h₁(s)` of exponentially decaying kernels on `ℤ^ι` with second-order
jets in the field `s` and invertible symbols along their segment (the hypotheses of
`HasTwistedJet.exists_torus_det_expansion`), the logarithm of the determinant ratio of their
magnetic periodizations per site of the torus `(ℤ/N)^ι` has a limit along the tori on which the
phase `s Θ` is quantized, and this limit has the jet expansion of the Jacobi integral. Its
coefficient of `s²`, read on the quantized fluxes only, is the real part of the regulator
transgression of the jets.

* `MagneticKernel.torusLogDetPerSite N θ k₀ k₁`:
  `N^{-d} (log |det T_N(k₁)| - log |det T_N(k₀)|)` (`0` for `N = 0`).
* `MagneticKernel.quantizedAtTop θ`: the large tori on which the phase `θ` is quantized;
  `IsTorusQuantized.mul`: quantization passes to multiples, so this filter is proper as soon as
  `θ` is quantized on one torus (`quantizedAtTop_neBot`).
* `MagneticKernel.perSiteLogDet θ k₀ k₁`: **the per-site log-determinant difference**, the limit
  of `torusLogDetPerSite` along `quantizedAtTop θ`.
* `HasTwistedJet.exists_abs_perSiteLogDet_sub_le`: **the per-site limit exists and has the jet
  expansion**: for `|s| ≤ s₀` with `s Θ` quantized on some torus, `torusLogDetPerSite` converges
  along the quantized tori and
  `|perSiteLogDet - Re (∑_{j ≤ 2} s^j (…)_j)| ≤ C |s|³`, the coefficient of `s²` being the
  regulator transgression `𝒯₂ = MagneticSymbol.regulatorTransgression Θ 0 J₀ J₁`.
* `MagneticKernel.quantizedFluxes Θ`, `MagneticKernel.curvatureCoeff Θ h₀ h₁`: **the
  constant-curvature coefficient**, the limit along the quantized fluxes `s → 0` of the second
  symmetric difference `(P(s) + P(-s) - 2 P(0)) / (2 s²)` of
  `P(s) = perSiteLogDet (s Θ) (h₀ s) (h₁ s)`.
* `HasTwistedJet.tendsto_perSiteLogDet_secondDifference`: **the second symmetric difference
  converges to `Re 𝒯₂`** along the quantized fluxes; `HasTwistedJet.curvatureCoeff_eq`: so the
  coefficient is `Re 𝒯₂` whenever the quantized fluxes accumulate at `0`;
  `nhdsWithin_quantizedFluxes_neBot`: they do when `c Θ` has integer entries for some `c ≠ 0`.

The coefficient is defined from the determinants of finite matrices on the tori, with no
reference to jets; that it equals the jet quantity `Re 𝒯₂` is the content of
`HasTwistedJet.curvatureCoeff_eq`.

Searched: Mathlib at the pin (no per-site determinant limit; `Filter.Tendsto.limUnder_eq`,
`frequently_iff_neBot`, `mem_closure_of_tendsto`, `Complex.norm_exp` used); carrier:
`HasTwistedJet.exists_torus_det_expansion` (`MagneticTorus`), `regulatorTransgression`
(`MagneticTransgression`).
-/

@[expose] public section

open Complex Filter Topology
open scoped NNReal Matrix.Norms.L2Operator

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The per-site log-determinant on the quantized tori -/

section PerSite

omit [Fintype ι] [DecidableEq ι] in
/-- **Quantization passes to multiples**: if the phase is `N`-periodic, it is `mN`-periodic. -/
theorem IsTorusQuantized.mul {N : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (hq : IsTorusQuantized N θ)
    (m : ℕ) : IsTorusQuantized (m * N) θ := by
  intro v w
  have e : ((m * N : ℕ) : ℤ) • w = (N : ℤ) • ((m : ℤ) • w) := by
    rw [smul_smul, Nat.cast_mul, mul_comm]
  rw [e]
  exact hq v _

variable (ι) in
/-- The tori `(ℤ/N)^ι`, `N → ∞`, on which the phase `θ` is quantized. -/
def quantizedAtTop (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) : Filter ℕ :=
  atTop ⊓ 𝓟 {N | IsTorusQuantized N θ}

omit [Fintype ι] [DecidableEq ι] in
/-- The quantized tori form a proper filter as soon as `θ` is quantized on one torus. -/
theorem quantizedAtTop_neBot {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {N : ℕ} (hN : 0 < N)
    (hq : IsTorusQuantized N θ) : (quantizedAtTop ι θ).NeBot := by
  refine frequently_iff_neBot.1 (frequently_atTop.2 fun a ↦ ⟨(a + 1) * N, ?_, hq.mul _⟩)
  nlinarith

/-- **The per-site log-determinant difference on the torus** `(ℤ/N)^ι`:
`N^{-d} (log |det T_N(k₁)| - log |det T_N(k₀)|)`, `0` for `N = 0`. -/
noncomputable def torusLogDetPerSite (N : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (k₀ k₁ : (ι → ℤ) → Matrix n n ℂ) : ℝ :=
  if h : N = 0 then 0 else
    haveI : NeZero N := ⟨h⟩
    ((N : ℝ) ^ Fintype.card ι)⁻¹ *
      (Real.log ‖(magneticPeriodize N θ k₁).det‖ - Real.log ‖(magneticPeriodize N θ k₀).det‖)

theorem torusLogDetPerSite_eq {N : ℕ} [NeZero N] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (k₀ k₁ : (ι → ℤ) → Matrix n n ℂ) :
    torusLogDetPerSite N θ k₀ k₁ = ((N : ℝ) ^ Fintype.card ι)⁻¹ *
      (Real.log ‖(magneticPeriodize N θ k₁).det‖ - Real.log ‖(magneticPeriodize N θ k₀).det‖) := by
  rw [torusLogDetPerSite, dite_eq_right (NeZero.ne N)]

/-- If `det T_N(k₁) = det T_N(k₀) · exp (N^d z)` with `det T_N(k₀) ≠ 0`, the per-site
log-determinant difference is `Re z`. -/
theorem torusLogDetPerSite_eq_re {N : ℕ} [NeZero N] {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {k₀ k₁ : (ι → ℤ) → Matrix n n ℂ} {z : ℂ} (h₀ : (magneticPeriodize N θ k₀).det ≠ 0)
    (h : (magneticPeriodize N θ k₁).det =
      (magneticPeriodize N θ k₀).det * Complex.exp ((N : ℂ) ^ Fintype.card ι * z)) :
    torusLogDetPerSite N θ k₀ k₁ = z.re := by
  have hN : (N : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hre : ((N : ℂ) ^ Fintype.card ι * z).re = (N : ℝ) ^ Fintype.card ι * z.re := by
    rw [show (N : ℂ) ^ Fintype.card ι = (((N : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [torusLogDetPerSite_eq, h, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.2 h₀)
    (Real.exp_pos _).ne', Real.log_exp, hre, add_sub_cancel_left, ← mul_assoc,
    inv_mul_cancel₀ hN, one_mul]

variable (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k₀ k₁ : (ι → ℤ) → Matrix n n ℂ)

/-- **The per-site log-determinant difference**: the limit of `torusLogDetPerSite` along the
tori on which `θ` is quantized (`quantizedAtTop`). -/
noncomputable def perSiteLogDet : ℝ :=
  limUnder (quantizedAtTop ι θ) fun N ↦ torusLogDetPerSite N θ k₀ k₁

end PerSite

/-! ### The per-site limit of two families with jets -/

section Expansion

variable {ε : ℝ≥0}

/-- **The per-site limit exists and has the jet expansion of the Jacobi integral**: for two
families with jets as in `HasTwistedJet.exists_torus_det_expansion`, for `|s| ≤ s₀` and `s Θ`
quantized on some torus, `torusLogDetPerSite` converges along the quantized tori, and its limit
`perSiteLogDet` is within `C |s|³` of
`Re (∑_{j ≤ 1} s^j ∫₀¹ Tr_□ (starInv Θ (J_t) ⋆ (J₁ - J₀))_j dt + s² 𝒯₂)`. -/
theorem HasTwistedJet.exists_abs_perSiteLogDet_sub_le (Θ : ι → ι → ℝ) (hε : 0 < ε)
    {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} {J₀ J₁ : TJet ι n} {B₀ B₁ : ℝ}
    (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment J₀ J₁ t).k₀ κ)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C : ℝ, ∀ s : ℝ, |s| ≤ s₀ → ∀ N₀ : ℕ, 0 < N₀ →
      IsTorusQuantized N₀ (s • intPhase Θ) →
      Tendsto (fun N ↦ torusLogDetPerSite N (s • intPhase Θ) (h₀ s) (h₁ s))
        (quantizedAtTop ι (s • intPhase Θ))
        (𝓝 (perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s))) ∧
      |perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) -
        ((∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
            (J₁.symb - J₀.symb)).c₀) +
          (s : ℂ) * (∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
            (J₁.symb - J₀.symb)).c₁) +
          (s : ℂ) ^ 2 * MagneticSymbol.regulatorTransgression Θ 0 J₀.symb J₁.symb).re| ≤
        C * |s| ^ 3 := by
  obtain ⟨ε', hε'0, -, s₀, hs₀, C, H⟩ := HasTwistedJet.exists_torus_det_expansion Θ hε hh₀ hh₁ hu
  refine ⟨s₀, hs₀, C, fun s hs N₀ hN₀ hq₀ ↦ ?_⟩
  obtain ⟨hexp, K, hK⟩ := H s hs
  set Λ : ℂ := ∫ t in (0 : ℝ)..1, ((Ring.inverse
    (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
      TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) *
    TwistedL1.ofKernel (h₁ s - h₀ s)).kernel 0).trace with hΛ
  have := quantizedAtTop_neBot hN₀ hq₀
  -- on every quantized torus the per-site difference is `Re Λ` up to `K e^{-ε' N}`
  have hb : ∀ᶠ N in quantizedAtTop ι (s • intPhase Θ),
      |torusLogDetPerSite N (s • intPhase Θ) (h₀ s) (h₁ s) - Λ.re| ≤
        K * Real.exp (-(ε' * N)) := by
    refine Filter.mem_inf_of_inter (Ioi_mem_atTop 0) (mem_principal_self _) fun N ⟨hN, hqN⟩ ↦ ?_
    change |torusLogDetPerSite N (s • intPhase Θ) (h₀ s) (h₁ s) - Λ.re| ≤
      K * Real.exp (-(ε' * N))
    have : NeZero N := ⟨Nat.pos_iff_ne_zero.1 hN⟩
    obtain ⟨W, hW, hdet₀, hdet⟩ := hK N hqN
    rw [torusLogDetPerSite_eq_re hdet₀ hdet, Complex.add_re, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm W).trans hW
  have hlim : Tendsto (fun N ↦ torusLogDetPerSite N (s • intPhase Θ) (h₀ s) (h₁ s))
      (quantizedAtTop ι (s • intPhase Θ)) (𝓝 Λ.re) := by
    have hK0 : Tendsto (fun N : ℕ ↦ K * Real.exp (-(ε' * N))) (quantizedAtTop ι
        (s • intPhase Θ)) (𝓝 0) := by
      have : Tendsto (fun N : ℕ ↦ K * Real.exp (-(ε' * N))) atTop (𝓝 (K * 0)) := by
        refine tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
        exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast hε'0))
      rw [mul_zero] at this
      exact this.mono_left inf_le_left
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) (hb.mono fun N hN ↦ ?_) hK0)
    rw [Real.norm_eq_abs]
    exact hN
  have hP : perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) = Λ.re := hlim.limUnder_eq
  refine ⟨by rw [hP]; exact hlim, ?_⟩
  rw [hP, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hexp

end Expansion

/-! ### The constant-curvature coefficient -/

section Coefficient

variable (Θ : ι → ι → ℝ) (h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ)

variable (ι) in
/-- **The quantized fluxes**: the `s ≠ 0` for which the phase `s Θ` is quantized on some torus. -/
def quantizedFluxes (Θ : ι → ι → ℝ) : Set ℝ :=
  {s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsTorusQuantized N (s • intPhase Θ)}

/-- **The constant-curvature coefficient** of the per-site log-determinant difference
`P(s) = perSiteLogDet (s Θ) (h₀ s) (h₁ s)`: its coefficient of `s²`, the limit along the quantized
fluxes of the second symmetric difference `(P(s) + P(-s) - 2 P(0)) / (2 s²)`. -/
noncomputable def curvatureCoeff : ℝ :=
  limUnder (𝓝[quantizedFluxes ι Θ] 0) fun s ↦
    (perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) +
        perSiteLogDet ((-s) • intPhase Θ) (h₀ (-s)) (h₁ (-s)) -
      2 * perSiteLogDet ((0 : ℝ) • intPhase Θ) (h₀ 0) (h₁ 0)) / (2 * s ^ 2)

omit [DecidableEq ι] in
theorem isTorusQuantized_zero_smul (N : ℕ) : IsTorusQuantized N ((0 : ℝ) • intPhase Θ) := by
  intro v w
  simp [phase]

omit [DecidableEq ι] in
theorem IsTorusQuantized.neg_smul {N : ℕ} {s : ℝ} (hq : IsTorusQuantized N (s • intPhase Θ)) :
    IsTorusQuantized N ((-s) • intPhase Θ) := by
  classical
  refine isTorusQuantized_smul_intPhase_iff.2 fun a b ↦ ?_
  obtain ⟨z, hz⟩ := isTorusQuantized_smul_intPhase_iff.1 hq a b
  exact ⟨-z, by push_cast; linarith⟩

variable {Θ}

omit [DecidableEq ι] in
/-- **The quantized fluxes accumulate at `0`** when `c Θ` has integer entries for some `c ≠ 0`:
`s = 2π c / m` is quantized on the torus of size `m`. -/
theorem nhdsWithin_quantizedFluxes_neBot {c : ℝ} (hc : c ≠ 0)
    (hΘ : ∀ a b, ∃ z : ℤ, c * Θ a b = z) : (𝓝[quantizedFluxes ι Θ] (0 : ℝ)).NeBot := by
  classical
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
    (f := fun m : ℕ ↦ 2 * Real.pi * c / (m + 1)) (b := atTop) ?_ (Eventually.of_forall
      fun m ↦ ⟨?_, m + 1, m.succ_pos, ?_⟩))
  · have := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi * c)).comp
      (tendsto_add_atTop_nat 1)
    refine this.congr fun m ↦ ?_
    simp [Function.comp_apply]
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hc)
      (Nat.cast_add_one_ne_zero m)
  · refine isTorusQuantized_smul_intPhase_iff.2 fun a b ↦ ?_
    obtain ⟨z, hz⟩ := hΘ a b
    refine ⟨z, ?_⟩
    have hm : ((m : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    calc 2 * Real.pi * c / ((m : ℝ) + 1) * Θ a b * ((m + 1 : ℕ) : ℝ)
        = 2 * Real.pi * (c * Θ a b) := by push_cast; field_simp
      _ = 2 * Real.pi * z := by rw [hz]

variable {h₀ h₁} {ε : ℝ≥0}

/-- **The second symmetric difference of the per-site log-determinant difference converges
along the quantized fluxes**: for two families with jets as in
`HasTwistedJet.exists_torus_det_expansion`, the quotient `(P(s) + P(-s) - 2 P(0)) / (2 s²)`,
`P(s) = perSiteLogDet (s Θ) (h₀ s) (h₁ s)`, tends to
`Re 𝒯₂ = Re (MagneticSymbol.regulatorTransgression Θ 0 J₀ J₁)` along the quantized fluxes
`s → 0`. This is the limit that defines `curvatureCoeff`; where the quantized fluxes do not
accumulate at `0` the filter is `⊥` and the statement is empty. -/
theorem HasTwistedJet.tendsto_perSiteLogDet_secondDifference (hε : 0 < ε) {J₀ J₁ : TJet ι n}
    {B₀ B₁ : ℝ} (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment J₀ J₁ t).k₀ κ)) :
    Tendsto (fun s ↦
      (perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) +
          perSiteLogDet ((-s) • intPhase Θ) (h₀ (-s)) (h₁ (-s)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase Θ) (h₀ 0) (h₁ 0)) / (2 * s ^ 2))
      (𝓝[quantizedFluxes ι Θ] 0)
      (𝓝 (MagneticSymbol.regulatorTransgression Θ 0 J₀.symb J₁.symb).re) := by
  obtain ⟨s₀, hs₀, C, H⟩ := HasTwistedJet.exists_abs_perSiteLogDet_sub_le Θ hε hh₀ hh₁ hu
  set a₀ : ℂ := ∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
    (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
    (J₁.symb - J₀.symb)).c₀
  set a₁ : ℂ := ∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
    (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
    (J₁.symb - J₀.symb)).c₁
  set T : ℂ := MagneticSymbol.regulatorTransgression Θ 0 J₀.symb J₁.symb
  set P : ℝ → ℝ := fun s ↦ perSiteLogDet (s • intPhase Θ) (h₀ s) (h₁ s) with hP
  -- the expansion at the quantized fluxes, at their opposites and at `0`
  have hE (s : ℝ) (hs : |s| ≤ s₀) (hq : ∃ N : ℕ, 0 < N ∧ IsTorusQuantized N (s • intPhase Θ)) :
      |P s - (a₀ + (s : ℂ) * a₁ + (s : ℂ) ^ 2 * T).re| ≤ C * |s| ^ 3 := by
    obtain ⟨N, hN, hqN⟩ := hq
    exact (H s hs N hN hqN).2
  have h0 : P 0 = a₀.re := by
    have := hE 0 (by simpa using hs₀.le) ⟨1, one_pos, isTorusQuantized_zero_smul Θ 1⟩
    simpa [sub_eq_zero] using this
  have hlim : Tendsto (fun s ↦ (P s + P (-s) - 2 * P 0) / (2 * s ^ 2))
      (𝓝[quantizedFluxes ι Θ] 0) (𝓝 T.re) := by
    have hev : ∀ᶠ s in 𝓝[quantizedFluxes ι Θ] (0 : ℝ),
        |(P s + P (-s) - 2 * P 0) / (2 * s ^ 2) - T.re| ≤ C * |s| := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds
        (0 : ℝ) hs₀)] with s ⟨hs0, N, hN, hqN⟩ hsb
      have hs : |s| ≤ s₀ := by simpa [Real.dist_eq] using hsb
      have hpos := hE s hs ⟨N, hN, hqN⟩
      have hneg := hE (-s) (by rwa [abs_neg]) ⟨N, hN, hqN.neg_smul Θ⟩
      rw [abs_neg] at hneg
      have hs2 : 0 < 2 * s ^ 2 := by positivity
      have hre : (a₀ + (s : ℂ) * a₁ + (s : ℂ) ^ 2 * T).re +
          (a₀ + ((-s : ℝ) : ℂ) * a₁ + ((-s : ℝ) : ℂ) ^ 2 * T).re - 2 * a₀.re =
          2 * s ^ 2 * T.re := by
        simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        ring
      have hdiv : (P s + P (-s) - 2 * a₀.re) / (2 * s ^ 2) - T.re =
          (P s + P (-s) - 2 * a₀.re - T.re * (2 * s ^ 2)) / (2 * s ^ 2) := by
        field_simp
      rw [h0, hdiv, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
      calc |P s + P (-s) - 2 * a₀.re - T.re * (2 * s ^ 2)|
          = |(P s - (a₀ + (s : ℂ) * a₁ + (s : ℂ) ^ 2 * T).re) +
              (P (-s) - (a₀ + ((-s : ℝ) : ℂ) * a₁ + ((-s : ℝ) : ℂ) ^ 2 * T).re)| := by
            congr 1
            linear_combination hre
        _ ≤ C * |s| ^ 3 + C * |s| ^ 3 := (abs_add_le _ _).trans (add_le_add hpos hneg)
        _ = C * |s| * (2 * s ^ 2) := by
            rw [show |s| ^ 3 = |s| * s ^ 2 by rw [pow_succ', sq_abs]]
            ring
    have hC : Tendsto (fun s : ℝ ↦ C * |s|) (𝓝[quantizedFluxes ι Θ] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ C * |s|) (𝓝 0) (𝓝 (C * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) (hev.mono fun s hs ↦ ?_) hC)
    rwa [Real.norm_eq_abs]
  exact hlim

/-- **The constant-curvature coefficient is the real part of the regulator transgression**: for
two families with jets as in `HasTwistedJet.exists_torus_det_expansion`, if the quantized fluxes
accumulate at `0`, the coefficient of `s²` of the per-site log-determinant difference
(`curvatureCoeff`, defined from the determinants on the tori) is
`Re 𝒯₂ = Re (MagneticSymbol.regulatorTransgression Θ 0 J₀ J₁)`: the limit of
`HasTwistedJet.tendsto_perSiteLogDet_secondDifference`. -/
theorem HasTwistedJet.curvatureCoeff_eq (hε : 0 < ε) {J₀ J₁ : TJet ι n} {B₀ B₁ : ℝ}
    (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment J₀ J₁ t).k₀ κ))
    [(𝓝[quantizedFluxes ι Θ] (0 : ℝ)).NeBot] :
    curvatureCoeff Θ h₀ h₁ = (MagneticSymbol.regulatorTransgression Θ 0 J₀.symb J₁.symb).re :=
  (HasTwistedJet.tendsto_perSiteLogDet_secondDifference hε hh₀ hh₁ hu).limUnder_eq

end Coefficient

end MagneticKernel
