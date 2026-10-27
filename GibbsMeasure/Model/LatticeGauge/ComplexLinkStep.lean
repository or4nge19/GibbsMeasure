/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexPlaquetteStep
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingStep

/-!
# One averaging step: the coarse links

For a complexified field `exp (i Z)` on the fine torus `(ℤ/LN)^ι` with `‖Z‖ ≤ ρ` and plaquettes
within `δ` of `1` within `2 d L + 2 L + 2` of the centre of the block of a coarse link `c`, the
analytic double-contour average satisfies

  `‖coarseLogC L N Z c‖ ≤ L ρ + C_S δ + C ρ²`

(`exists_norm_coarseLogC_le`), `C_S = linkStokesConstant ι L`, with `ρ₀, C` depending on `d`, `L`
and `A` only. The three terms: the straight path of `L` links, the loops of the double-contour
average bounded by Stokes through the curl (`norm_linearAverageC_le_of_curl`, from the closed-word
bound `Abelian.abs_pathSum_le_of_pathEnd_eq_zero` through real dual vectors), and the Cauchy
remainder of `coarseLogC` about its linearisation (`exists_norm_coarseLogC_sub_linearAverageC_le`).
The curl is controlled by the plaquettes, `‖curl Z‖ ≤ ‖∂ exp (i Z) - 1‖ + 12 ρ²`
(`norm_curlC_le_of_expField`).

With the plaquette step `exists_norm_plaquetteHolonomy_coarseLogC_sub_one_le` this is the one-step
recursion of the tower: at spacing `η` with `ρ = η a` and `δ = η² b`, the next level has spacing
`L η` and `a' ≤ a + (C/L) η (b + a²)`, `b' ≤ e^{2 R η a} b + (C / L²) η² b²`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace Metric Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The constant of the Stokes bound of the loops of one block average**: `K² d² V`, `K =
2 d L + 2 L` the bound on the lengths of the loops and `V = e^{K + 2} (2 / (1 - e^{-1}))^d` the
bound on the number of plaquettes within `K + 2` of a site divided by `d²`
(`Abelian.card_filter_torusDist_plaquette_le`). -/
noncomputable def linkStokesConstant (L : ℕ) : ℝ :=
  (2 * Fintype.card ι * L + 2 * L : ℝ) ^ 2 * ((Fintype.card ι : ℝ) ^ 2 *
    (Real.exp (2 * Fintype.card ι * L + 2 * L + 2) * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι))

omit [LinearOrder ι] in
theorem linkStokesConstant_nonneg (L : ℕ) : 0 ≤ linkStokesConstant ι L := by
  have h : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  unfold linkStokesConstant
  positivity

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The linearised average of a coarse link: the straight path and Stokes**: if `‖Z‖ ≤ ρ` and
the curls of `Z` within `2 d L + 2 L + 2` of the centre of the block of `c` are at most `β`, the
linearised average `Q Z c` is at most `L ρ + C_S β`. Through a real dual vector of `Q Z c`, the
abelian block average of `φ ∘ Z` differs from its straight path of `L` links by the loops, each
bounded by the curl mass (`Abelian.abs_pathSum_le_of_pathEnd_eq_zero`). -/
theorem norm_linearAverageC_le_of_curl (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) {ρ β : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ ρ) (hβ0 : 0 ≤ β)
    (hβ : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L + 2 →
        ‖curlC (Pi.single · 1) Z p‖ ≤ β) :
    ‖linearAverageC L N Z c‖ ≤ L * ρ + linkStokesConstant ι L * β := by
  classical
  obtain ⟨φ, hφ1, hφx⟩ := exists_dual_vector'' ℝ (linearAverageC L N Z c)
  have hφ (a : A) : |φ a| ≤ ‖a‖ := by
    have h := φ.le_opNorm a
    rw [Real.norm_eq_abs] at h
    nlinarith [norm_nonneg a, norm_nonneg φ]
  set y := torusBlockCenter L N c.site with hy
  set Kl : ℝ := 2 * Fintype.card ι * L + 2 * L with hKl
  set V : ℝ := (Fintype.card ι : ℝ) ^ 2 *
    (Real.exp (Kl + 2) * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) with hV
  have hS : linkStokesConstant ι L = Kl ^ 2 * V := rfl
  -- the loops
  have hloop : ∀ m ∈ blockOffsets L, ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      |Abelian.pathSum (Pi.single · 1) (fun l ↦ φ (Z l)) y (blockLoopWord L c.dir Γ Γ')| ≤
        Kl ^ 2 * (V * β) := by
    intro m hm Γ hΓ Γ' hΓ'
    have hclosed : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (blockLoopWord L c.dir Γ Γ') =
        0 := pathEnd_blockLoopWord hΓ hΓ' 0
    have hlen : ((blockLoopWord L c.dir Γ Γ').length : ℝ) ≤ Kl := by
      rw [hKl]
      exact_mod_cast Abelian.length_blockLoopWord_le hm hΓ hΓ' c.dir
    have hmass : Abelian.curlMass (L * N) (fun l ↦ φ (Z l)) y
        ((blockLoopWord L c.dir Γ Γ').length + 2) ≤ V * β := by
      calc Abelian.curlMass (L * N) (fun l ↦ φ (Z l)) y
            ((blockLoopWord L c.dir Γ Γ').length + 2)
          ≤ Abelian.curlMass (L * N) (fun l ↦ φ (Z l)) y (Kl + 2) :=
            Abelian.curlMass_mono _ (torusDist_self y).le (by linarith)
        _ ≤ ∑ _p ∈ univ.filter (fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦
              torusDist p.site y ≤ Kl + 2), β := by
            refine sum_le_sum fun p hp ↦ ?_
            rw [mem_filter] at hp
            refine le_trans (le_of_eq ?_) ((hφ _).trans (hβ p hp.2))
            rw [map_curlC]
        _ = (#(univ.filter fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦
              torusDist p.site y ≤ Kl + 2) : ℝ) * β := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ V * β :=
            mul_le_mul_of_nonneg_right (Abelian.card_filter_torusDist_plaquette_le y (Kl + 2)) hβ0
    refine (Abelian.abs_pathSum_le_of_pathEnd_eq_zero _ y hclosed).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2) hmass
      (Abelian.curlMass_nonneg _ _ _) (by positivity)
  -- the straight path
  have hstr : |Abelian.pathSum (Pi.single · 1) (fun l ↦ φ (Z l)) y
      (List.replicate L (c.dir, true))| ≤ L * ρ := by
    have h := Abelian.norm_pathSum_le (e := (Pi.single · 1)) (A := fun l ↦ φ (Z l)) (x := y)
      (w := List.replicate L (c.dir, true)) (ε := ρ)
      fun l _ ↦ by rw [Real.norm_eq_abs]; exact (hφ _).trans (hZ l)
    rwa [List.length_replicate, Real.norm_eq_abs] at h
  have hK := Abelian.abs_torusBlockAverage_sub_pathSum_le (fun l ↦ φ (Z l)) c hloop
  have htri := abs_sub_abs_le_abs_sub (Abelian.torusBlockAverage L N (fun l ↦ φ (Z l)) c)
    (Abelian.pathSum (Pi.single · 1) (fun l ↦ φ (Z l)) y (List.replicate L (c.dir, true)))
  have hφx' : φ (linearAverageC L N Z c) = ‖linearAverageC L N Z c‖ := by simpa using hφx
  have hval : ‖linearAverageC L N Z c‖ = Abelian.torusBlockAverage L N (fun l ↦ φ (Z l)) c := by
    rw [← hφx', map_linearAverageC]
  rw [hval, hS]
  have := le_abs_self (Abelian.torusBlockAverage L N (fun l ↦ φ (Z l)) c)
  nlinarith

variable (A L) in
/-- **The Cauchy remainder of a coarse link**: on a ball of radius `r` uniform in the volume,
`‖coarseLogC L N Z c - Q Z c‖ ≤ C ‖Z‖²`. -/
theorem exists_norm_coarseLogC_sub_linearAverageC_le :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
      (c : LatticeLink (ι → ZMod N) ι), ‖Z‖ ≤ r →
      ‖coarseLogC L N Z c - linearAverageC L N Z c‖ ≤ C * ‖Z‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  refine ⟨R / 4, by positivity, 8 * 1 / R ^ 2, by positivity, fun N _ Z c hZ ↦ ?_⟩
  set f : (LatticeLink (ι → ZMod (L * N)) ι → A) → A := fun W ↦ coarseLogC L N W c with hf
  have han : AnalyticOnNhd ℂ f (ball 0 R) := (hball N c).1
  have hM : ∀ W ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R, ‖f W‖ ≤ 1 := (hball N c).2
  have hf0 : f 0 = 0 := by simp [hf, coarseLogC_zero]
  have hd : fderiv ℂ f 0 Z = linearAverageC L N Z c := by
    refine fderiv_apply_eq_of_hasDerivAt_real_line (han 0 (mem_ball_self hR)).differentiableAt ?_
    have h := hasDerivAt_pi.1 (hasDerivAt_coarseLogC_smul_zero (A := A) (L := L) (N := N) Z) c
    simpa [hf] using h
  have h := norm_sub_sub_fderiv_zero_le hR han hM (ρ := ‖Z‖) hZ le_rfl
    (by rw [norm_zero]; exact norm_nonneg Z) (y := 0)
  rw [sub_zero, hf0, sub_zero, hd] at h
  refine h.trans (le_of_eq ?_)
  ring

variable (A L) in
/-- **One averaging step, the coarse links**: see the module documentation. -/
theorem exists_norm_coarseLogC_le :
    ∃ ρ₀ > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
      (c : LatticeLink (ι → ZMod N) ι) (ρ δ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ → 0 ≤ δ →
      (∀ l, ‖Z l‖ ≤ ρ) →
      (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L + 2 →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ δ) →
      ‖coarseLogC L N Z c‖ ≤ L * ρ + linkStokesConstant ι L * δ + C * ρ ^ 2 := by
  obtain ⟨r, hr, C₂, hC₂, hrem⟩ := exists_norm_coarseLogC_sub_linearAverageC_le (ι := ι) A L
  have hCS := linkStokesConstant_nonneg (ι := ι) L
  refine ⟨min (1 / 4) r, lt_min (by norm_num) hr, 12 * linkStokesConstant ι L + C₂,
    add_nonneg (by positivity) hC₂, fun N _ Z c ρ δ hρ0 hρ hδ0 hZ hp ↦ ?_⟩
  have hρ4 : 4 * ρ ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) r]
  have hρr : ρ ≤ r := hρ.trans (min_le_right _ _)
  have hZn : ‖Z‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0).2 hZ
  have hcurl : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L + 2 →
        ‖curlC (Pi.single · 1) Z p‖ ≤ δ + 12 * ρ ^ 2 := fun p hp' ↦ by
    have h := norm_curlC_le_of_expField (Pi.single · 1) Z p (fun l _ ↦ hZ l) hρ4
    have := hp p hp'
    linarith
  have hlin := norm_linearAverageC_le_of_curl Z c hZ (add_nonneg hδ0 (by positivity)) hcurl
  have hrm := hrem N Z c (hZn.trans hρr)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZn 2) hC₂
  have htri := norm_sub_norm_le (coarseLogC L N Z c) (linearAverageC L N Z c)
  linarith

end LatticeGauge
