/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbeSobolev

/-!
# The sampled probe is the continuum potential up to `O(η)`

[QED3], proof of `prop:response-fourth` (L16010–16012): "Smooth averaging and the
fundamental theorem of calculus give `A_{η,ν}(c) = a^R_ν(ηc) + O_{R,β}(η)` uniformly in `c`, and
the same holds for `A^-_{η,ν}`." Here `A_{η,ν}(c) = (J_η a'_{η,ν})(ηc + ηe_ν/2)` is the cube average
(`cubeAverage`) of the mesh potential `a'_{η,ν} = -∑_{μ≠ν} δ_{η,μ} β_{μν}` (`probePotential`) at
the bond midpoints, `A^-_{η,ν}(c) = A_{η,ν}(c - e_ν)`, and `a_ν = -∑_{μ≠ν} ∂_μ β_{μν}` is the
continuum potential `a = d^*β` (`continuumPotential`). If every second partial derivative of `β`
is bounded by `B`:

* `abs_centeredDiff_sub_partialDeriv_le`: `|δ_{η,μ} φ - ∂_μ φ| ≤ Bη/2` (the fundamental theorem of
  calculus, through the mean value bound on `t ↦ φ(y + te_μ) - t ∂_μ φ(y)`);
* `abs_probePotential_sub_continuumPotential_le`: `|a'_{η,ν} - a_ν| ≤ Bη`;
* `abs_probePotential_sub_le`: `a'_{η,ν}` is `6B`-Lipschitz (sup norm);
* `abs_cubeAverage_probePotential_sub_continuumPotential_le`: `|(J_η a'_{η,ν})(c) - a_ν(y)| ≤ 7Bη`
  whenever `‖c - y‖ ≤ η/2` (smooth averaging, `abs_cubeAverage_sub_le`);
* at the lattice objects, `â = √η A` (`probeSource`): `abs_probeSource_link_sub_le` (`A`) and
  `abs_probeSource_link_sub_single_sub_le` (`A^-`) on `ℤ³`, and on the torus `∏ᵢ ℤ/mᵢ`
  (`torusProbeSource`) `abs_torusProbeSource_link_sub_le` and, for a two-form periodic for the
  periods `η mᵢ` (`IsTorusPeriodic`), `abs_torusProbeSource_link_sub_torusStep_sub_le`:
  `|â(c) - √η a_ν(ηc)| ≤ 7Bη√η` and `|â(c - e_ν) - √η a_ν(ηc)| ≤ 7Bη√η`, uniformly in `c`.

For the `R`-periodization `β^R` of [QED3]'s compactly supported `β` (period `R = ηn`, so
`A_{η,ν} = J_η a'_{η,ν}[β^R]` at the midpoints and `a^R = a[β^R]`) the torus statements are the
printed sentence with the constant `O_{R,β}(η) = 7Bη`, `B` the second-derivative bound of `β^R`.
The periodization `β^R` itself (and its identification with the printed sum over `Rℤ³`) is the
assembly of `prop:response-fourth` (lane Wave 2A, slice 10h). The bound `B` exists for every
smooth compactly supported `β` (`exists_abs_partialDeriv_partialDeriv_le`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), eq:response-lattice-probe,
  eq:response-periodic-probe (L15874–15885) and proof of `prop:response-fourth` (L16010–16012).
-/

@[expose] public section

noncomputable section

open Finset Set CubicalCochain
open scoped ContDiff

namespace AbelianGauge

/-- The derivative of `φ` along the line `t ↦ y + t e_μ` is `∂_μ φ`. -/
theorem hasDerivAt_comp_add_smul_unitVec {g : ProbeSpace → ℝ} (hg : Differentiable ℝ g)
    (y : ProbeSpace) (μ : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (y + s • unitVec μ)) (partialDeriv μ g (y + t • unitVec μ)) t := by
  have := (hg (y + t • unitVec μ)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const (unitVec μ)).const_add y)
  simpa [partialDeriv, Function.comp_def] using this

/-- Along a coordinate line, `|∂_μ g(y + te_μ) - ∂_μ g(y)| ≤ B|t|` if `|∂_μ ∂_μ g| ≤ B`. -/
theorem abs_partialDeriv_add_smul_sub_le {g : ProbeSpace → ℝ} (hg : ContDiff ℝ ∞ g) {B : ℝ}
    {μ : Fin 3} (hB : ∀ y, |partialDeriv μ (partialDeriv μ g) y| ≤ B) (y : ProbeSpace) (t : ℝ) :
    |partialDeriv μ g (y + t • unitVec μ) - partialDeriv μ g y| ≤ B * |t| := by
  have hd : Differentiable ℝ (partialDeriv μ g) :=
    (contDiff_partialDeriv hg μ).differentiable (by simp)
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ partialDeriv μ g (y + s • unitVec μ))
    (fun s _ ↦ (hasDerivAt_comp_add_smul_unitVec hd y μ s).hasDerivWithinAt)
    (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hB _) (mem_univ 0) (mem_univ t)
  simpa [Real.norm_eq_abs] using this

/-- **The centred difference is the derivative up to `O(η)`**: `|δ_{η,μ} φ(y) - ∂_μ φ(y)| ≤ Bη/2`
if `|∂_μ ∂_μ φ| ≤ B`. -/
theorem abs_centeredDiff_sub_partialDeriv_le {φ : ProbeSpace → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {η B : ℝ} (hη : 0 < η) {μ : Fin 3} (hB : ∀ y, |partialDeriv μ (partialDeriv μ φ) y| ≤ B)
    (y : ProbeSpace) : |centeredDiff η μ φ y - partialDeriv μ φ y| ≤ B * η / 2 := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
  have hψ : ∀ t, HasDerivAt (fun s : ℝ ↦ φ (y + s • unitVec μ) - s * partialDeriv μ φ y)
      (partialDeriv μ φ (y + t • unitVec μ) - partialDeriv μ φ y) t := fun t ↦ by
    have h := (hasDerivAt_comp_add_smul_unitVec hφd y μ t).sub
      ((hasDerivAt_id' t).mul_const (partialDeriv μ φ y))
    rwa [one_mul] at h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ ↦ φ (y + s • unitVec μ) - s * partialDeriv μ φ y) (a := -(η / 2))
    (b := η / 2) (C := B * (η / 2)) (fun t _ ↦ (hψ t).hasDerivWithinAt) (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_partialDeriv_add_smul_sub_le hφ hB y t).trans
        (mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht.1, ht.2.le⟩) hB0))
    (η / 2) (right_mem_Icc.2 (by linarith))
  simp only [Real.norm_eq_abs] at hmv
  have e₂ : y + (-(η / 2)) • unitVec μ = y - (η / 2) • unitVec μ := by
    rw [neg_smul, ← sub_eq_add_neg]
  have hkey : centeredDiff η μ φ y - partialDeriv μ φ y =
      ((φ (y + (η / 2) • unitVec μ) - η / 2 * partialDeriv μ φ y) -
        (φ (y + (-(η / 2)) • unitVec μ) - -(η / 2) * partialDeriv μ φ y)) / η := by
    rw [e₂, centeredDiff]
    field_simp
    ring
  rw [hkey, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  calc _ ≤ B * (η / 2) * (η / 2 - -(η / 2)) := hmv
    _ = B * η / 2 * η := by ring

/-- **The mesh potential is the continuum potential up to `O(η)`**: `|a'_{η,ν} - a_ν| ≤ Bη` if
the second partial derivatives of `β` are bounded by `B`. -/
theorem abs_probePotential_sub_continuumPotential_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (ν : Fin 3)
    (y : ProbeSpace) : |probePotential η β ν y - continuumPotential β ν y| ≤ B * η := by
  unfold probePotential continuumPotential
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  calc |∑ μ ∈ univ.filter (· ≠ ν), (partialDeriv μ (β μ ν) y - centeredDiff η μ (β μ ν) y)|
      ≤ ∑ μ ∈ univ.filter (· ≠ ν), |partialDeriv μ (β μ ν) y - centeredDiff η μ (β μ ν) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _μ ∈ univ.filter (· ≠ ν), B * η / 2 := Finset.sum_le_sum fun μ _ ↦ by
        rw [abs_sub_comm]
        exact abs_centeredDiff_sub_partialDeriv_le (hβ μ ν) hη (fun w ↦ hB μ μ μ ν w) y
    _ = B * η := by rw [Finset.sum_const, card_filter_ne_fin_three, nsmul_eq_mul]; ring

/-- **The mesh potential is `6B`-Lipschitz** (sup norm) if the second partial derivatives of `β`
are bounded by `B`. -/
theorem abs_probePotential_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (ν : Fin 3)
    (w y : ProbeSpace) :
    |probePotential η β ν w - probePotential η β ν y| ≤ 6 * B * ‖w - y‖ := by
  have hd : Differentiable ℝ (probePotential η β ν) :=
    (contDiff_probePotential hβ ν).differentiable (by simp)
  have hbound : ∀ ξ, ‖fderiv ℝ (probePotential η β ν) ξ‖ ≤ 6 * B := fun ξ ↦ by
    have h := norm_le_of_abs_apply_unitVec_le (fderiv ℝ (probePotential η β ν) ξ) (B := 2 * B)
      fun i ↦ by
        change |partialDeriv i (probePotential η β ν) ξ| ≤ 2 * B
        rw [partialDeriv_probePotential hβ]
        unfold probePotential
        rw [abs_neg]
        calc |∑ μ ∈ univ.filter (· ≠ ν), centeredDiff η μ (partialDeriv i (β μ ν)) ξ|
            ≤ ∑ μ ∈ univ.filter (· ≠ ν), |centeredDiff η μ (partialDeriv i (β μ ν)) ξ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _μ ∈ univ.filter (· ≠ ν), B := Finset.sum_le_sum fun μ _ ↦
              abs_centeredDiff_le ((contDiff_partialDeriv (hβ μ ν) i).differentiable (by simp))
                hη (fun w ↦ hB μ i μ ν w) ξ
          _ = 2 * B := by rw [Finset.sum_const, card_filter_ne_fin_three, nsmul_eq_mul]; norm_num
    linarith
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun ξ _ ↦ hd ξ) (fun ξ _ ↦ hbound ξ)
    (mem_univ y) (mem_univ w)
  rwa [Real.norm_eq_abs] at this

/-- **The sampled probe is the continuum potential up to `O(η)`** ([QED3], proof of
`prop:response-fourth`, L16010–16012, "smooth averaging and the fundamental theorem of
calculus"): `|(J_η a'_{η,ν})(c) - a_ν(y)| ≤ 7Bη` whenever `‖c - y‖ ≤ η/2` (sup norm), if the
second partial derivatives of `β` are bounded by `B`. -/
theorem abs_cubeAverage_probePotential_sub_continuumPotential_le
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ}
    (hη : 0 < η) (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (ν : Fin 3) {c y : ProbeSpace} (hcy : ‖y - c‖ ≤ η / 2) :
    |cubeAverage η (probePotential η β ν) c - continuumPotential β ν y| ≤ 7 * B * η := by
  have h1 := abs_cubeAverage_sub_le
    (continuous_probePotential η (fun μ ν ↦ (hβ μ ν).continuous) ν) hη
    (abs_probePotential_sub_le hβ hη hB ν) hcy
  have h2 := abs_probePotential_sub_continuumPotential_le hβ hη hB ν y
  calc |cubeAverage η (probePotential η β ν) c - continuumPotential β ν y|
      = |(cubeAverage η (probePotential η β ν) c - probePotential η β ν y) +
          (probePotential η β ν y - continuumPotential β ν y)| := by congr 1; ring
    _ ≤ |cubeAverage η (probePotential η β ν) c - probePotential η β ν y| +
          |probePotential η β ν y - continuumPotential β ν y| := abs_add_le _ _
    _ ≤ 6 * B * η + B * η := add_le_add h1 h2
    _ = 7 * B * η := by ring

/-- The lattice point and the midpoint of the link `(x, ν)` are `η/2` apart. -/
theorem norm_latticePoint_sub_midpoint {η : ℝ} (hη : 0 ≤ η) (x : ProbeLattice) (ν : Fin 3) :
    ‖latticePoint η x - (latticePoint η x + (η / 2) • unitVec ν)‖ = η / 2 := by
  rw [sub_add_cancel_left, norm_neg, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- The lattice point `ηx` and the midpoint of the link `(x - e_ν, ν)` are `η/2` apart. -/
theorem norm_latticePoint_sub_midpoint_sub_single {η : ℝ} (hη : 0 ≤ η) (x : ProbeLattice)
    (ν : Fin 3) :
    ‖latticePoint η x - (latticePoint η (x - Pi.single ν 1) + (η / 2) • unitVec ν)‖ = η / 2 := by
  have e : latticePoint η x - (latticePoint η (x - Pi.single ν 1) + (η / 2) • unitVec ν) =
      (η / 2) • unitVec ν := by
    funext i
    by_cases h : i = ν
    · subst h; simp [latticePoint, unitVec]; ring
    · simp [latticePoint, unitVec, h]
  rw [e, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- **The sampled probe `A_{η,ν}` on `ℤ³`** ([QED3], proof of `prop:response-fourth`,
L16010–16012): the probe source `â = √η A` of the link `(x, ν)` satisfies
`|â(x, ν) - √η a_ν(ηx)| ≤ 7Bη√η`, uniformly in `x`, if the second partial derivatives of `β` are
bounded by `B`. -/
theorem abs_probeSource_link_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (x : ProbeLattice)
    (ν : Fin 3) :
    |probeSource η β (CubicalCell.linkEquiv (x, ν)) -
        √η * continuumPotential β ν (latticePoint η x)| ≤ 7 * B * η * √η := by
  rw [probeSource_link, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg η), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cubeAverage_probePotential_sub_continuumPotential_le hβ
    hη hB ν (norm_latticePoint_sub_midpoint hη.le x ν).le) (Real.sqrt_nonneg η)

/-- **The sampled probe `A^-_{η,ν}` on `ℤ³`** ([QED3], proof of `prop:response-fourth`,
L16010–16012): `A^-_{η,ν}(x) = A_{η,ν}(x - e_ν)`, and `|â(x - e_ν, ν) - √η a_ν(ηx)| ≤ 7Bη√η`,
uniformly in `x`, if the second partial derivatives of `β` are bounded by `B`. -/
theorem abs_probeSource_link_sub_single_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (x : ProbeLattice)
    (ν : Fin 3) :
    |probeSource η β (CubicalCell.linkEquiv (x - Pi.single ν 1, ν)) -
        √η * continuumPotential β ν (latticePoint η x)| ≤ 7 * B * η * √η := by
  rw [probeSource_link, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg η), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cubeAverage_probePotential_sub_continuumPotential_le hβ
    hη hB ν (norm_latticePoint_sub_midpoint_sub_single hη.le x ν).le) (Real.sqrt_nonneg η)

variable {m : Fin 3 → ℕ}

/-- **The sampled probe `A_{η,ν}` on the torus** ([QED3], proof of `prop:response-fourth`,
L16010–16012): on `∏ᵢ ℤ/mᵢ`, `|â(c, ν) - √η a_ν(ηc)| ≤ 7Bη√η` uniformly in `c`, `ηc` the
lattice point of the representative `ZMod.torusLift c`, if the second partial derivatives of `β`
are bounded by `B`. -/
theorem abs_torusProbeSource_link_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (c : ∀ i, ZMod (m i)) (ν : Fin 3) :
    |torusProbeSource m η β (CubicalCell.linkEquiv (c, ν)) -
        √η * continuumPotential β ν (latticePoint η (ZMod.torusLift c))| ≤ 7 * B * η * √η :=
  abs_probeSource_link_sub_le hβ hη hB (ZMod.torusLift c) ν

/-- **The sampled probe `A^-_{η,ν}` on the torus** ([QED3], proof of `prop:response-fourth`,
L16010–16012): for a two-form periodic for the periods `η mᵢ` of the torus,
`|â(c - e_ν, ν) - √η a_ν(ηc)| ≤ 7Bη√η` uniformly in `c`, if the second partial derivatives of
`β` are bounded by `B`. -/
theorem abs_torusProbeSource_link_sub_torusStep_sub_le [∀ i, NeZero (m i)]
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ}
    (hη : 0 < η) (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hper : IsTorusPeriodic (m := m) η β) (c : ∀ i, ZMod (m i)) (ν : Fin 3) :
    |torusProbeSource m η β (CubicalCell.linkEquiv (c - torusStep m ν, ν)) -
        √η * continuumPotential β ν (latticePoint η (ZMod.torusLift c))| ≤ 7 * B * η * √η := by
  have hc : c - torusStep m ν = cubicProjHom m (ZMod.torusLift c - Pi.single ν 1) := by
    rw [map_sub, cubicProjHom_torusLift]
  have h := descend_apply_cubicProjHom (isPeriodicCochain_probeSource hper)
    (ZMod.torusLift c - Pi.single ν 1) (Set.powersetCard.ofCard (Finset.card_singleton ν))
  rw [torusProbeSource, CubicalCell.linkEquiv_apply, hc, h]
  exact abs_probeSource_link_sub_single_sub_le hβ hη hB (ZMod.torusLift c) ν

/-- **Witness for the second-derivative bound**: every smooth compactly supported two-form has
bounded second partial derivatives. -/
theorem exists_abs_partialDeriv_partialDeriv_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    ∃ B, ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B := by
  have hk : ∀ k : Fin 3 × Fin 3 × Fin 3 × Fin 3, ∃ C, ∀ y,
      ‖partialDeriv k.1 (partialDeriv k.2.1 (β k.2.2.1 k.2.2.2)) y‖ ≤ C := fun k ↦ by
    have h := contDiff_hasCompactSupport_partialDeriv k.1 _
      (contDiff_hasCompactSupport_partialDeriv k.2.1 _ (hβ k.2.2.1 k.2.2.2))
    exact h.1.continuous.bounded_above_of_compact_support h.2
  choose C hC using hk
  refine ⟨∑ k, C k, fun a b μ ν y ↦ ?_⟩
  have h := hC (a, b, μ, ν) y
  rw [Real.norm_eq_abs] at h
  exact h.trans (Finset.single_le_sum (f := C) (fun k _ ↦ (norm_nonneg _).trans (hC k 0))
    (Finset.mem_univ _))

end AbelianGauge
