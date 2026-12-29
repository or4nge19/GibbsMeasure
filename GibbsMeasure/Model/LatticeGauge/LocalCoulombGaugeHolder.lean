/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalCoulombGauge
public import GibbsMeasure.Model.LatticeGauge.TorusCutoffHeat
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventLocal
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# Hölder regularity of the local Coulomb potential from plaquettes

A gauge field whose plaquettes are within `ε / m²` of `1` on a box of side of order `m` has a local
Coulomb gauge `U^g = exp (i B)`, `B` self-adjoint, `‖B‖ ≤ C ε / m`, `d₀* B = 0`
(`exists_local_logCoulombGauge_of_plaquette_le`). This file proves that `B` is Hölder at the
scale `m` with the exponent `α` (prefactor `m^{-1-α}`), from the plaquettes alone (no difference
of the curvature): the curl of `B` is the plaquette defect to first order, gauge invariant, and the
flat Hodge identity turns `d₀* B = 0` and the curl bound into a local Hölder bound.

## Main statements

* `LatticePlaquette.inCornerBox_of_torusDist_le`: a plaquette based within `K` of `x₀` is a
  plaquette of the corner box of side `2 K + 2` with corner `x₀ - K`;
* `norm_latticeDerivCLM_sub_latticeDerivCLM_le_of_curlC`: the curl components
  `D_μ B_ν - D_ν B_μ` of a link field are its plaquette curls (or their negatives, or `0`);
* `sum_latticeDerivCLM_neg_apply_eq_divergence`: the backward differences of the components sum to
  the divergence `d₀* B`;
* `norm_plaquetteHolonomy_sub_one_le_of_shear`: the plaquettes of the shear field
  `U(y, ν₂) = V(y_{ν₁})` are within `sup_t ‖V(t + 1) - V(t)‖` of `1`;
* `norm_sub_local_logCoulombGauge_le_of_plaquette`: **the Hölder bound of the local Coulomb
  potential**: `‖B(x + Σ l, ν) - B(x, ν)‖ ≤ H m^{-1-α} |l|^α` within `R m` of `x₀`,
  `H = (2 d C_α + 6 (1 + 2 d)) C ε + (d C_α + 6 d) (ε + 12 (C ε)²)`, `C_α = 32 / (1 - α)`, for
  every `0 ≤ α < 1`, with `ε₀`, `C` depending on the fibre algebra, `d` and `R` only
  (`norm_curlC_le_of_eq_exp`, `norm_plaquetteHolonomy_gaugeTransform_sub_one`,
  `LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le`); its hypotheses hold at the shear fields
  (the `example`);
* `exists_local_gauge_holder_of_plaquette_le`: one gauge with `‖U^g - 1‖ ≤ C ε / m`, the quadratic
  link divergence `‖d₀* U^g‖ ≤ C ε² / m²` and Hölder link coefficients
  `‖U^g(x + Σ l, ν) - U^g(x, ν)‖ ≤ H m^{-1-α} |l|^α` (`‖e^{i B} - e^{i B'}‖ ≤ ‖B - B'‖`).
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- **A plaquette based within `K` of `x₀` is a plaquette of the corner box of side `2 K + 2`
with corner `x₀ - K`** (`exists_cornerBoxSite_eq_add_valMinAbs` at the minimal representatives of
`p.site - x₀`). -/
theorem LatticePlaquette.inCornerBox_of_torusDist_le [Fintype ι] [LT ι] {n : ℕ} [NeZero n]
    {p : LatticePlaquette (ι → ZMod n) ι} {x₀ : ι → ZMod n} {K : ℕ}
    (hp : torusDist p.site x₀ ≤ K) :
    p.InCornerBox (fun ν ↦ x₀ ν - (K : ZMod n)) (2 * K + 2) := by
  have hc (ν : ι) : ((p.site - x₀) ν).valMinAbs.natAbs ≤ K := by
    have h := natAbs_valMinAbs_le_torusDist x₀ p.site ν
    rw [torusDist_comm] at h
    exact_mod_cast h.trans hp
  obtain ⟨i, hi, hi'⟩ := exists_cornerBoxSite_eq_add_valMinAbs x₀ (p.site - x₀) hc
  refine ⟨i, ?_, hi' _, hi' _⟩
  rw [hi]
  funext ν
  simp [ZMod.coe_valMinAbs]

/-- **The curl components of a link field are its plaquette curls**: `D_μ B_ν - D_ν B_μ` at `y`
is the curl of `B` at the plaquette at `y` spanned by `μ < ν`, its negative for `ν < μ`, and `0`
for `μ = ν`; so it is bounded by any bound of the curls at the plaquettes based at `y`. -/
theorem norm_latticeDerivCLM_sub_latticeDerivCLM_le_of_curlC [LinearOrder ι] {X : Type*}
    [AddCommGroup X] (e : ι → X) (B : LatticeLink X ι → A) (y : X) {κ : ℝ} (hκ : 0 ≤ κ)
    (hB : ∀ p : LatticePlaquette X ι, p.site = y → ‖curlC e B p‖ ≤ κ) (μ ν : ι) :
    ‖(LatticeResolvent.latticeDerivCLM A e 1 μ (fun z ↦ B ⟨z, ν⟩) -
      LatticeResolvent.latticeDerivCLM A e 1 ν (fun z ↦ B ⟨z, μ⟩)) y‖ ≤ κ := by
  simp only [Pi.sub_apply, LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul]
  rcases lt_trichotomy μ ν with h | rfl | h
  · have h1 := hB ⟨y, μ, ν, h⟩ rfl
    rw [curlC_eq_sub] at h1
    convert h1 using 2
    abel
  · simpa using hκ
  · have h1 := hB ⟨y, ν, μ, h⟩ rfl
    rw [curlC_eq_sub] at h1
    rw [← norm_neg]
    convert h1 using 2
    abel

/-- **The backward differences of the components of a link field sum to its divergence**:
`Σ_μ D⁻_μ B_μ = d₀* B` at unit spacing, `B_μ(y) = B(y, μ)`. -/
theorem sum_latticeDerivCLM_neg_apply_eq_divergence [Fintype ι] {X : Type*} [AddCommGroup X]
    (e : ι → X) (B : LatticeLink X ι → A) (z : X) :
    (∑ μ, LatticeResolvent.latticeDerivCLM A (-e) 1 μ (fun y ↦ B ⟨y, μ⟩)) z =
      divergence e B z := by
  rw [Finset.sum_apply, divergence_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul, Pi.neg_apply, ← sub_eq_add_neg]

/-- **The plaquettes of a shear field**: for `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂`
(`ν₁ ≠ ν₂`), every plaquette holonomy is `1` or `V(t + 1) V(t)⁻¹` or its inverse, so it is within
`δ` of `1` if consecutive values of `V` are within `δ` of each other. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_shear [LinearOrder ι] {n : ℕ} {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) (V : ZMod n → unitary A) {δ : ℝ} (hV : ∀ t, ‖(V (t + 1) : A) - V t‖ ≤ δ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (hU : ∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hV 0)
  obtain ⟨x, d₁, d₂, h₁₂⟩ := p
  simp only [plaquetteHolonomy, squareHolonomy, hU]
  by_cases h₁ : d₁ = ν₂
  · have h₂ : d₂ ≠ ν₂ := fun h ↦ (h₁ ▸ h ▸ h₁₂).ne rfl
    simp only [h₁, h₂, ↓reduceIte, mul_one, inv_one]
    by_cases h₃ : d₂ = ν₁
    · subst h₃
      rw [Pi.add_apply, Pi.single_eq_same, ← CStarRing.norm_coe_unitary_sub, norm_sub_rev]
      exact hV _
    · rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h₃), add_zero, mul_inv_cancel,
        OneMemClass.coe_one, sub_self, norm_zero]
      exact hδ
  · by_cases h₂ : d₂ = ν₂
    · simp only [h₁, h₂, ↓reduceIte, one_mul, inv_one, mul_one]
      by_cases h₃ : d₁ = ν₁
      · subst h₃
        rw [Pi.add_apply, Pi.single_eq_same, ← CStarRing.norm_coe_unitary_sub]
        exact hV _
      · rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h₃), add_zero, mul_inv_cancel,
          OneMemClass.coe_one, sub_self, norm_zero]
        exact hδ
    · simpa [h₁, h₂] using hδ

variable [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **Hölder regularity of the local Coulomb potential from plaquettes**: for an observation radius
`R m` there are `ε₀ > 0` and `C`, depending on `A`, `d` and `R` only, such that if the plaquettes
of the corner box of side `2 (R' + 2) m + 2`, `R' = d (R + 2) + 4`, around `x₀` are within
`ε / m²` of `1`, `ε ≤ ε₀`, on a torus of side `n ≥ 2 (R' + 2) m + 4`, the local Coulomb gauge
`U^g = exp (i B)` (`exists_local_logCoulombGauge_of_plaquette_le` at radius `R'`) has, for every
`0 ≤ α < 1` (one gauge and one potential for all `α`) and every component `ν`, between any two
sites within `R m` of `x₀` joined by a word `l` of unit steps,
`‖B(x + Σ l, ν) - B(x, ν)‖ ≤ H m^{-1-α} |l|^α`,
`H = (2 d C_α + 6 (1 + 2 d)) C ε + (d C_α + 6 d) (ε + 12 (C ε)²)`, `C_α = 32 / (1 - α)`.
Proof: the curl of `B` at a plaquette is its holonomy defect to first order
(`norm_curlC_le_of_eq_exp`), gauge invariant (`norm_plaquetteHolonomy_gaugeTransform_sub_one`),
so `‖D_μ B_ν - D_ν B_μ‖ ≤ (ε + 12 (C ε)²) / m²`; `d₀* B = 0`; then
`LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le` with the cutoff
`torusCutoff m (R m + m - 1) x₀` (`s = m`, `A₁ = m⁻¹`, `A₂ = 2 d / m²`, `a = C ε / m`). The
constants precede `n`, `m`, `x₀` and the field; the gauge and the potential precede `α`. -/
theorem norm_sub_local_logCoulombGauge_le_of_plaquette [FiniteDimensional ℂ A] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε →
      ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((Fintype.card ι * (R + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε / m ^ 2) →
      ∃ (g : (ι → ZMod n) → unitary A) (B : LatticeLink (ι → ZMod n) ι → A),
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist l.site x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 →
          IsSelfAdjoint (B l) ∧
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) = exp (I • B l) ∧ ‖B l‖ ≤ C * ε / m) ∧
        (∀ z, torusDist z x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m →
          divergence (Pi.single · 1) B z = 0) ∧
        ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ (ν : ι) (x : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ μ, v = Pi.single μ 1 ∨ v = -Pi.single μ 1) →
          torusDist x₀ x ≤ R * m → torusDist x₀ (x + l.sum) ≤ R * m →
          ‖B ⟨x + l.sum, ν⟩ - B ⟨x, ν⟩‖ ≤
            ((2 * Fintype.card ι * (32 / (1 - α)) + 6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
              (Fintype.card ι * (32 / (1 - α)) + 6 * Fintype.card ι) *
                (ε + 12 * (C * ε) ^ 2)) * (m : ℝ) ^ (-1 - α) * (l.length : ℝ) ^ α := by
  classical
  obtain ⟨ε₁, hε₁, C₁, hC₁, hcoul⟩ :=
    exists_local_logCoulombGauge_of_plaquette_le A (ι := ι) (Fintype.card ι * (R + 2) + 4)
  refine ⟨min ε₁ (1 / (4 * (C₁ + 1))), by positivity, C₁, hC₁,
    fun n _ m hm hn x₀ U ε hε0 hε hU ↦ ?_⟩
  obtain ⟨g, B, hB, hdiv⟩ := hcoul n m hm hn x₀ U ε hε0 (hε.trans (min_le_left _ _)) hU
  refine ⟨g, B, hB, hdiv, fun α hα0 hα1 ν x l hl hx hx' ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hm1]
  have hmpos : 0 < m := hm
  have hCε : 4 * (C₁ * ε / m) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₁ + 1))).1
      (hε.trans (min_le_right _ _))
    have h2 : 4 * (C₁ * ε) ≤ 1 := by nlinarith only [h1, hε0]
    calc 4 * (C₁ * ε / m) = 4 * (C₁ * ε) / m := by ring
      _ ≤ 4 * (C₁ * ε) := div_le_self (by positivity) hm1
      _ ≤ 1 := h2
  have hR' : (((Fintype.card ι * (R + 2) + 4 : ℕ) : ℝ) * m) =
      ((Fintype.card ι * (R + 2) : ℕ) : ℝ) * m + 4 * m := by push_cast; ring
  set K₁ : ℝ := ((Fintype.card ι * (R + 2) : ℕ) : ℝ) * m with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set χ : (ι → ZMod n) → ℝ := torusCutoff m (R * m + (m - 1)) x₀ with hχ
  have hsupp : ∀ y, χ y ≠ 0 → torusDist y x₀ ≤ K₁ := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    have hle : R * m + (m - 1) + (m - 1) ≤ (R + 2) * m := by
      have e : (R + 2) * m = R * m + 2 * m := by ring
      rw [e]
      generalize R * m = P
      omega
    have hle' : ((R * m + (m - 1) + (m - 1) : ℕ) : ℝ) ≤ (((R + 2) * m : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [torusDist_comm]
    calc torusDist x₀ y ≤ Fintype.card ι * ((R * m + (m - 1) + (m - 1) : ℕ) : ℝ) := h0
      _ ≤ Fintype.card ι * (((R + 2) * m : ℕ) : ℝ) := by gcongr
      _ = K₁ := by rw [hK₁]; push_cast; ring
  set P : Set (ι → ZMod n) := {y | torusDist y x₀ ≤ K₁ + 1} with hP
  have hstep : ∀ (y : ι → ZMod n) (μ : ι), torusDist (y + Pi.single μ 1) y ≤ 1 ∧
      torusDist (y + -Pi.single μ 1) y ≤ 1 := by
    intro y μ
    refine ⟨?_, ?_⟩
    · rw [torusDist_comm]
      exact torusDist_add_single_le y μ
    · have h2 := torusDist_add_single_le (y + -Pi.single μ 1) μ
      rwa [neg_add_cancel_right] at h2
  have hPχ : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ μ, y + Pi.single μ 1 ∈ P ∧ y + -Pi.single μ 1 ∈ P := by
    intro y hy
    have h0 := hsupp y hy
    refine ⟨show torusDist y x₀ ≤ K₁ + 1 by linarith only [h0], fun μ ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle (y + Pi.single μ 1) y x₀
      change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h0, h1, (hstep y μ).1]
    · have h1 := torusDist_triangle (y + -Pi.single μ 1) y x₀
      change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h0, h1, (hstep y μ).2]
  have hκ : 0 ≤ (ε + 12 * (C₁ * ε) ^ 2) / (m : ℝ) ^ 2 := by positivity
  have hcurl : ∀ y ∈ P, ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = y →
      ‖curlC (Pi.single · 1) B p‖ ≤ (ε + 12 * (C₁ * ε) ^ 2) / (m : ℝ) ^ 2 := by
    intro y hy p hp
    have hy' : torusDist p.site x₀ ≤ K₁ + 1 := hp ▸ hy
    have hlinks : ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p),
        ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
          unitary A) : A) = exp (I • B l) ∧ ‖B l‖ ≤ C₁ * ε / m := by
      intro l hl
      have h4 := torusDist_le_of_mem_pathLinks hl
      have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
      have ht := torusDist_triangle l.site p.site x₀
      have hs : torusDist l.site x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 := by
        rw [hR']
        linarith only [h4, hlen, ht, hy', hm1]
      exact ⟨(hB l hs).2.1, (hB l hs).2.2⟩
    have hc := norm_curlC_le_of_eq_exp (Pi.single · 1 : ι → ι → ZMod n)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) B p hlinks hCε
    rw [norm_plaquetteHolonomy_gaugeTransform_sub_one] at hc
    have hbox : torusDist p.site x₀ ≤ (((Fintype.card ι * (R + 2) + 4 + 2) * m : ℕ) : ℝ) := by
      have e : (((Fintype.card ι * (R + 2) + 4 + 2) * m : ℕ) : ℝ) = K₁ + 6 * m := by
        rw [hK₁]; push_cast; ring
      rw [e]
      linarith only [hy', hm1]
    have hp' := hU p (LatticePlaquette.inCornerBox_of_torusDist_le hbox)
    calc ‖curlC (Pi.single · 1) B p‖ ≤ ε / (m : ℝ) ^ 2 + 3 / 4 * (4 * (C₁ * ε / m)) ^ 2 :=
          hc.trans (add_le_add_left hp' _)
      _ = (ε + 12 * (C₁ * ε) ^ 2) / (m : ℝ) ^ 2 := by field_simp; ring
  have hdivχ : ∀ y, χ y ≠ 0 →
      (∑ μ, LatticeResolvent.latticeDerivCLM A (-(Pi.single · 1 : ι → ι → ZMod n)) 1 μ
        (fun z ↦ B ⟨z, μ⟩)) y = 0 ∧
      (∑ μ, LatticeResolvent.latticeDerivCLM A (-(Pi.single · 1 : ι → ι → ZMod n)) 1 μ
        (fun z ↦ B ⟨z, μ⟩)) (y + Pi.single ν 1) = 0 := by
    intro y hy
    have h0 := hsupp y hy
    rw [sum_latticeDerivCLM_neg_apply_eq_divergence, sum_latticeDerivCLM_neg_apply_eq_divergence]
    refine ⟨hdiv y ?_, hdiv _ ?_⟩
    · rw [hR']
      linarith only [h0, hm1]
    · have h1 := torusDist_triangle (y + Pi.single ν 1) y x₀
      rw [hR']
      linarith only [h0, h1, (hstep y ν).1, hm1]
  have hx1 : χ x = 1 := by
    refine torusCutoff_eq_one hmpos ?_
    push_cast
    linarith only [hx]
  have hx1' : χ (x + l.sum) = 1 := by
    refine torusCutoff_eq_one hmpos ?_
    push_cast
    linarith only [hx']
  have h := LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le (E := A)
    (Pi.single · 1 : ι → ι → ZMod n) (h := 1) (s := m) (A₁ := (m : ℝ)⁻¹)
    (A₂ := 2 * Fintype.card ι / (m : ℝ) ^ 2) (a := C₁ * ε / m)
    (κ := (ε + 12 * (C₁ * ε) ^ 2) / (m : ℝ) ^ 2) one_pos hm0 hα0 hα1 χ
    (fun μ z ↦ B ⟨z, μ⟩) ν P hdivχ
    (fun y ↦ (abs_of_nonneg (torusCutoff_nonneg _ _ x₀ y)).trans_le
      (torusCutoff_le_one hmpos _ x₀ y))
    (fun μ y ↦ abs_latticeDerivCLM_torusCutoff_le hmpos _ x₀ y μ)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hmpos _ x₀ y) hPχ
    (fun y hy ↦ (hB ⟨y, ν⟩ (show torusDist y x₀ ≤ _ by
      rw [hR']; linarith only [show torusDist y x₀ ≤ K₁ + 1 from hy, hm1])).2.2)
    (fun μ y hy ↦ norm_latticeDerivCLM_sub_latticeDerivCLM_le_of_curlC _ B y hκ
      (hcurl y hy) μ ν) hκ hl hx1 hx1'
  refine h.trans (le_of_eq ?_)
  have e1 : (m : ℝ) ^ (1 - α) = (m : ℝ) ^ 2 * (m : ℝ) ^ (-1 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hm0]
    congr 1
    push_cast
    ring
  have e2 : (m : ℝ) ^ (2 - α) = (m : ℝ) ^ 3 * (m : ℝ) ^ (-1 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hm0]
    congr 1
    push_cast
    ring
  rw [e1, e2, one_mul]
  generalize (m : ℝ) ^ (-1 - α) = q
  generalize 32 / (1 - α) = c
  field_simp
  ring

variable (A) in
/-- **The local Coulomb gauge from plaquettes, with Hölder link coefficients**: for an
observation radius `R m` there are `ε₀ > 0` and `C`, depending on `A`, `d` and `R` only, such that
under the plaquette hypothesis of `norm_sub_local_logCoulombGauge_le_of_plaquette` one gauge `g`
makes `‖U^g - 1‖ ≤ C ε / m` on the links based within `R' m + 1` of `x₀` (`R' = d (R + 2) + 4`),
the link divergence `‖d₀* U^g‖ ≤ C ε² / m²` within `R' m`, and the link coefficients Hölder:
`‖U^g(x + Σ l, ν) - U^g(x, ν)‖ ≤ H m^{-1-α} |l|^α` within `R m` of `x₀`, for every `0 ≤ α < 1`
(the gauge precedes `α`), with the constant `H` of
`norm_sub_local_logCoulombGauge_le_of_plaquette` at `C`. Proof: `U^g = exp (i B)` with the
Hölder potential `B` of that theorem; `‖e^{i B} - 1‖ ≤ 2 ‖B‖` (`norm_exp_sub_one_le_two_mul`), the
quadratic divergence (`norm_divergence_exp_le_of_divergence_eq_zero`, as in
`exists_local_gauge_linkDivergence_le`), and `‖e^{i B} - e^{i B'}‖ ≤ ‖B - B'‖` for self-adjoint
`B`, `B'` (`selfAdjoint.norm_expUnitary_sub_expUnitary_le`). -/
theorem exists_local_gauge_holder_of_plaquette_le [FiniteDimensional ℂ A] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε →
      ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((Fintype.card ι * (R + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε / m ^ 2) →
      ∃ g : (ι → ZMod n) → unitary A,
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist l.site x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) - 1‖ ≤ C * ε / m) ∧
        (∀ z, torusDist z x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m →
          ‖divergence (Pi.single · 1) (fun l ↦ ((gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g U l : unitary A) : A)) z‖ ≤
            C * ε ^ 2 / m ^ 2) ∧
        ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ (ν : ι) (x : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ μ, v = Pi.single μ 1 ∨ v = -Pi.single μ 1) →
          torusDist x₀ x ≤ R * m → torusDist x₀ (x + l.sum) ≤ R * m →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
              ⟨x + l.sum, ν⟩ : unitary A) : A) -
            ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
              ⟨x, ν⟩ : unitary A) : A)‖ ≤
            ((2 * Fintype.card ι * (32 / (1 - α)) + 6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
              (Fintype.card ι * (32 / (1 - α)) + 6 * Fintype.card ι) *
                (ε + 12 * (C * ε) ^ 2)) * (m : ℝ) ^ (-1 - α) * (l.length : ℝ) ^ α := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, h⟩ := norm_sub_local_logCoulombGauge_le_of_plaquette A (ι := ι) R
  refine ⟨min ε₁ (1 / (C₁ + 1)), by positivity, 2 * C₁ + 2 * Fintype.card ι * C₁ ^ 2,
    by positivity, fun n _ m hm hn x₀ U ε hε0 hε hU ↦ ?_⟩
  obtain ⟨g, B, hB, hdiv, hH⟩ := h n m hm hn x₀ U ε hε0 (hε.trans (min_le_left _ _)) hU
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hCε : C₁ * ε ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < C₁ + 1)).1 (hε.trans (min_le_right _ _))
    nlinarith only [h1, hε0]
  have hb1 : C₁ * ε / m ≤ 1 := (div_le_self (by positivity) hm1).trans hCε
  have hCC : C₁ ≤ 2 * C₁ + 2 * Fintype.card ι * C₁ ^ 2 := by
    have : 0 ≤ 2 * (Fintype.card ι : ℝ) * C₁ ^ 2 := by positivity
    linarith only [this, hC₁]
  refine ⟨g, fun l hl ↦ ?_, fun z hz ↦ ?_, fun α hα0 hα1 ν x l hl hx hx' ↦ ?_⟩
  · obtain ⟨-, he, hn'⟩ := hB l hl
    have hIB : ‖I • B l‖ = ‖B l‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [he]
    refine (norm_exp_sub_one_le_two_mul (hIB.le.trans (hn'.trans hb1))).trans ?_
    rw [hIB]
    calc 2 * ‖B l‖ ≤ 2 * (C₁ * ε / m) := by gcongr
      _ = 2 * C₁ * ε / m := by ring
      _ ≤ (2 * C₁ + 2 * Fintype.card ι * C₁ ^ 2) * ε / m := by
          gcongr
          have : 0 ≤ 2 * (Fintype.card ι : ℝ) * C₁ ^ 2 := by positivity
          linarith only [this]
  · have hnear (j : ι) : torusDist (z - Pi.single j 1) x₀ ≤
        (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 := by
      have h1 := torusDist_triangle (z - Pi.single j 1) z x₀
      have h2 := torusDist_add_single_le (z - Pi.single j 1) j
      rw [sub_add_cancel] at h2
      linarith only [h1, h2, hz]
    have hz' : torusDist z x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 := by
      linarith only [hz]
    have heq : divergence (Pi.single · 1) (fun l ↦ ((gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) g U l : unitary A) : A)) z =
        divergence (Pi.single · 1) (fun l ↦ exp (I • B l)) z := by
      rw [divergence_apply, divergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hB ⟨z - Pi.single j 1, j⟩ (hnear j)).2.1, (hB ⟨z, j⟩ hz').2.1]
    rw [heq]
    have hBj (j : ι) : ‖B ⟨z - Pi.single j 1, j⟩‖ ≤ C₁ * ε / m ∧ ‖B ⟨z, j⟩‖ ≤ C₁ * ε / m :=
      ⟨(hB ⟨z - Pi.single j 1, j⟩ (hnear j)).2.2, (hB ⟨z, j⟩ hz').2.2⟩
    refine (norm_divergence_exp_le_of_divergence_eq_zero (Pi.single · 1 : ι → ι → ZMod n) B
      hb1 hBj (hdiv z hz)).trans ?_
    calc 2 * (Fintype.card ι : ℝ) * (C₁ * ε / m) ^ 2 =
          2 * Fintype.card ι * C₁ ^ 2 * ε ^ 2 / m ^ 2 := by ring
      _ ≤ (2 * C₁ + 2 * Fintype.card ι * C₁ ^ 2) * ε ^ 2 / m ^ 2 := by
          gcongr
          linarith only [hC₁]
  · have hR1 : ∀ y : ι → ZMod n, torusDist x₀ y ≤ R * m →
        torusDist y x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 := by
      intro y hy
      rw [torusDist_comm]
      have e : (((Fintype.card ι * (R + 2) + 4 : ℕ) : ℝ) * m) =
          ((Fintype.card ι : ℝ) * (R + 2) + 4) * m := by push_cast; ring
      rw [e]
      have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      have hRm : (R : ℝ) * m ≤ ((Fintype.card ι : ℝ) * (R + 2) + 4) * m := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith only [hd, Nat.cast_nonneg (α := ℝ) R, Fintype.card_pos_iff.2 ⟨ν⟩,
          (Nat.one_le_cast (α := ℝ)).2 (Fintype.card_pos_iff.2 ⟨ν⟩)]
      linarith only [hy, hRm]
    obtain ⟨hsa₁, he₁, -⟩ := hB ⟨x + l.sum, ν⟩ (hR1 _ hx')
    obtain ⟨hsa₂, he₂, -⟩ := hB ⟨x, ν⟩ (hR1 _ hx)
    rw [he₁, he₂]
    have hlip := selfAdjoint.norm_expUnitary_sub_expUnitary_le
      (⟨B ⟨x + l.sum, ν⟩, hsa₁⟩ : selfAdjoint A) ⟨B ⟨x, ν⟩, hsa₂⟩
    rw [selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe] at hlip
    refine hlip.trans ((hH α hα0 hα1 ν x l hl hx hx').trans ?_)
    have hCα : 0 ≤ 32 / (1 - α) := div_nonneg (by norm_num) (by linarith only [hα1])
    have hmp : 0 ≤ (m : ℝ) ^ (-1 - α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hlp : 0 ≤ (l.length : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    gcongr

/-- **The hypotheses of `norm_sub_local_logCoulombGauge_le_of_plaquette` hold at the shear
fields**: for `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂` (`ν₁ ≠ ν₂`), with consecutive
values of `V` within `ε / m²` of each other, every plaquette is within `ε / m²` of `1`
(`norm_plaquetteHolonomy_sub_one_le_of_shear`), so the local Coulomb potential `B` of such a field
(`U^g = exp (i B)`) is Hölder with the constant of the theorem. These fields are curved wherever
`V(t + 1) ≠ V(t)` (the square at `y` spanned by `ν₁`, `ν₂` has holonomy
`V(y_{ν₁} + 1) V(y_{ν₁})⁻¹`); at the matrix fibre the abelian phases `exp (i (ε / m²) φ(t))` with
`|φ(t + 1) - φ(t)| ≤ 1` and `φ(t₀ + 1) ≠ φ(t₀)` are such `V` (the abelian-phase example of
`CovariantLaplacianLocalHolder`). -/
example [FiniteDimensional ℂ A] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (ν₁ ν₂ : ι), ν₁ ≠ ν₂ → ∀ (V : ZMod n → unitary A) (ε : ℝ), 0 ≤ ε →
      ε ≤ ε₀ → (∀ t, ‖(V (t + 1) : A) - V t‖ ≤ ε / m ^ 2) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary A,
      (∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1) →
      ∃ (g : (ι → ZMod n) → unitary A) (B : LatticeLink (ι → ZMod n) ι → A),
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist l.site x₀ ≤ (Fintype.card ι * (R + 2) + 4 : ℕ) * m + 1 →
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) = exp (I • B l)) ∧
        ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ (ν : ι) (x : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ μ, v = Pi.single μ 1 ∨ v = -Pi.single μ 1) →
          torusDist x₀ x ≤ R * m → torusDist x₀ (x + l.sum) ≤ R * m →
          ‖B ⟨x + l.sum, ν⟩ - B ⟨x, ν⟩‖ ≤
            ((2 * Fintype.card ι * (32 / (1 - α)) + 6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
              (Fintype.card ι * (32 / (1 - α)) + 6 * Fintype.card ι) *
                (ε + 12 * (C * ε) ^ 2)) * (m : ℝ) ^ (-1 - α) * (l.length : ℝ) ^ α := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ := norm_sub_local_logCoulombGauge_le_of_plaquette A (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun n _ m hm hn x₀ ν₁ ν₂ hν V ε hε0 hε hV U hU ↦ ?_⟩
  obtain ⟨g, B, hB, -, hH⟩ := h n m hm hn x₀ U ε hε0 hε
    (fun p _ ↦ norm_plaquetteHolonomy_sub_one_le_of_shear hν V hV U hU p)
  exact ⟨g, B, fun l hl ↦ (hB l hl).2.1, hH⟩

end LatticeGauge

/-- info:
'LatticeGauge.LatticePlaquette.inCornerBox_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LatticePlaquette.inCornerBox_of_torusDist_le

/-- info:
'LatticeGauge.norm_latticeDerivCLM_sub_latticeDerivCLM_le_of_curlC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_latticeDerivCLM_sub_latticeDerivCLM_le_of_curlC

/-- info:
'LatticeGauge.sum_latticeDerivCLM_neg_apply_eq_divergence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.sum_latticeDerivCLM_neg_apply_eq_divergence

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_shear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_shear

/-- info:
'LatticeGauge.norm_sub_local_logCoulombGauge_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_sub_local_logCoulombGauge_le_of_plaquette

/-- info:
'LatticeGauge.exists_local_gauge_holder_of_plaquette_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_local_gauge_holder_of_plaquette_le
