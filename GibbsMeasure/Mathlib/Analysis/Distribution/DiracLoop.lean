/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracChain
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Bochner.List
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Trace
public import GibbsMeasure.Mathlib.Data.List.Permutation

/-!
# Dirac loops, their transversality and their large-momentum expansion

For a Clifford family `γ` on a finite-dimensional `F`, the **Dirac loop** of a list of legs
`(κ_j, X_j)` is `diracLoop γ L = ∫ tr chain_L(v) dv` at unit mass (`clmTrace` is the trace of
`F →L[ℂ] F`), absolutely convergent when `d < n + 1` (`IsCliffordFamily.integrable_diracChain`,
from the decay `IsCliffordFamily.norm_diracChain_sub_le`). The **symmetrized loop**
`diracLoopSym γ ℓ` sums the loops over all orders of an indexed family of legs.

* **Transversality**: the symmetrized loop vanishes if one leg is a gauge leg `(k, Y(k))`
  (`IsCliffordFamily.diracLoopSym_eq_zero_of_eq_gauge`): the Ward identity for chains and
  translation invariance of `∫ dv`. Hence it vanishes at a zero leg momentum when the vertex lies
  in the span of the `γ_μ` (`IsCliffordFamily.diracLoopSym_update_zero_eq_zero`), by continuity
  in the momenta (`IsCliffordFamily.continuousAt_diracLoop_map`) and linearity in the vertex.
* **Nested differences**: for vertices in the span of the `γ_μ` and `d < n`, the symmetrized loop
  is the symmetrized `∫ tr δ(ℓ ∘ π)`, by inclusion–exclusion
  (`IsCliffordFamily.diracLoopSym_eq_sum_integral_diracDeltaChain`).
* **Expansion**: with the chain coefficient `chainCoeff γ L = ∫ tr ∑_w w₀` and the loop coefficient
  `loopCoeff γ ℓ = ∑_π chainCoeff γ (ℓ ∘ π)`, for `n` even, a chirality `U` and `|t| ≤ 1`:
  `|∫ tr δ(t L) - tⁿ c(L)| ≤ C t^{n+2}` (`IsCliffordFamily.norm_integral_diracDeltaChain_sub_le`,
  using the parity `integral_clmTrace_diracDeltaChain_legScale_neg_one`) and
  `|loopSym(t κ) - tⁿ Φ| ≤ C t^{n+2}` (`IsCliffordFamily.norm_diracLoopSym_legsScale_sub_le`), with
  explicit constants.
* **The loop coefficient is transverse**: `Φ` vanishes when a leg is `(k, Y(k))`
  (`IsCliffordFamily.loopCoeff_update_gauge`).

This is the momentum-space form of the gauge invariance used in [PR1] §2.2 to reduce the
large-mass coefficient to the field strength.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.

## Searches

Mathlib `d13f23b7` has no Dirac symbol or loop; the carrier has the symbol (`DiracResolvent`),
its Ward identity (`DiracWard`) and the chain and word calculus (`DiracChain`), and no loops.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-! ### Bounds and integrability of chains -/

theorem continuous_diracChain {M : ℝ} (hM : M ≠ 0) (L : List (V × (F →L[ℂ] F))) :
    Continuous (diracChain γ M L) := by
  induction L with
  | nil => exact continuous_diracSymbol γ hM
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    exact ((continuous_diracSymbol γ hM).mul continuous_const).mul
      (ih.comp (continuous_id.sub continuous_const))

/-- **The decay of a chain** at unit mass:
`‖chain L (v - a)‖ ≤ ∏ ‖X‖ · (2 (1 + ‖a‖ + ∑ ‖κ‖) (1 + ‖v‖)⁻¹)^{n+1}`. -/
theorem IsCliffordFamily.norm_diracChain_sub_le (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (v a : V) :
    ‖diracChain γ 1 L (v - a)‖ ≤ (L.map fun p ↦ ‖p.2‖).prod *
      (2 * (1 + ‖a‖ + (L.map fun p ↦ ‖p.1‖).sum) * (1 + ‖v‖)⁻¹) ^ (L.length + 1) := by
  have hs : ∀ a : V, ‖diracSymbol γ 1 (v - a)‖ ≤ 2 * (1 + ‖a‖) * (1 + ‖v‖)⁻¹ := fun a ↦
    calc ‖diracSymbol γ 1 (v - a)‖ ≤ 2 * (1 + ‖v - a‖)⁻¹ := hγ.norm_diracSymbol_one_le _
      _ ≤ 2 * ((1 + ‖a‖) * (1 + ‖v‖)⁻¹) := by gcongr; exact one_add_norm_sub_inv_le v a
      _ = _ := by ring
  induction L generalizing a with
  | nil => simpa [diracChain] using hs a
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have hR : 0 ≤ (L.map fun p ↦ ‖p.1‖).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    have hP : 0 ≤ (L.map fun p ↦ ‖p.2‖).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    rw [diracChain_cons, sub_sub]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    set R := (L.map fun p ↦ ‖p.1‖).sum
    have hle : 2 * (1 + ‖a‖) * (1 + ‖v‖)⁻¹ ≤ 2 * (1 + ‖a‖ + (‖κ‖ + R)) * (1 + ‖v‖)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg κ]) (by positivity)
    have hle' : 2 * (1 + ‖a + κ‖ + R) * (1 + ‖v‖)⁻¹ ≤
        2 * (1 + ‖a‖ + (‖κ‖ + R)) * (1 + ‖v‖)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith [norm_add_le a κ]) (by positivity)
    calc ‖diracSymbol γ 1 (v - a) * (κ, X).2 * diracChain γ 1 L (v - (a + κ))‖
        ≤ ‖diracSymbol γ 1 (v - a)‖ * ‖X‖ * ‖diracChain γ 1 L (v - (a + κ))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * (1 + ‖a + κ‖ + R) * (1 + ‖v‖)⁻¹ * 0 +
            2 * (1 + ‖a‖ + (‖κ‖ + R)) * (1 + ‖v‖)⁻¹) * ‖X‖ *
          ((L.map fun p ↦ ‖p.2‖).prod *
            (2 * (1 + ‖a + κ‖ + R) * (1 + ‖v‖)⁻¹) ^ (L.length + 1)) := by
          gcongr
          · rw [mul_zero, zero_add]; exact (hs a).trans hle
          · exact ih (a + κ)
      _ ≤ (2 * (1 + ‖a‖ + (‖κ‖ + R)) * (1 + ‖v‖)⁻¹) * ‖X‖ *
          ((L.map fun p ↦ ‖p.2‖).prod *
            (2 * (1 + ‖a‖ + (‖κ‖ + R)) * (1 + ‖v‖)⁻¹) ^ (L.length + 1)) := by
          rw [mul_zero, zero_add]
          gcongr
      _ = _ := by ring

/-- The decay bound in integrable form. -/
theorem IsCliffordFamily.integrable_diracChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hL : d < L.length + 1) :
    Integrable (diracChain γ 1 L) := by
  set C := (L.map fun p ↦ ‖p.2‖).prod * (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum)) ^ (L.length + 1)
  have hint : Integrable (fun v : V ↦ C * (1 + ‖v‖) ^ (-((L.length + 1 : ℕ) : ℝ))) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hL)).const_mul _
  refine hint.mono' (continuous_diracChain one_ne_zero L).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have h := hγ.norm_diracChain_sub_le L v 0
  rw [sub_zero, norm_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  have e : (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum) * (1 + ‖v‖)⁻¹) ^ (L.length + 1) =
      (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum)) ^ (L.length + 1) *
        ((1 + ‖v‖) ^ (L.length + 1))⁻¹ := by rw [mul_pow, inv_pow]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, e]
  simp only [C]
  ring

variable [FiniteDimensional ℂ F]

/-- The trace of operators on a finite-dimensional space, as a linear map. -/
noncomputable abbrev clmTrace (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] : (F →L[ℂ] F) →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ F).comp (ContinuousLinearMap.coeLM ℂ)

/-- **The Dirac loop** `∫ tr chain_L(v) dv` at unit mass. -/
noncomputable def diracLoop (γ : Fin d → F →L[ℂ] F) (L : List (V × (F →L[ℂ] F))) : ℂ :=
  ∫ v, clmTrace F (diracChain γ 1 L v)

/-- **The symmetrized Dirac loop**: the sum of the loops over all orders of the legs. -/
noncomputable def diracLoopSym (γ : Fin d → F →L[ℂ] F) {n : ℕ} (ℓ : Fin n → V × (F →L[ℂ] F)) :
    ℂ :=
  ((List.finRange n).permutations'.map fun π ↦ diracLoop γ (π.map ℓ)).sum

theorem IsCliffordFamily.integrable_clmTrace_diracChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hL : d < L.length + 1) :
    Integrable fun v ↦ clmTrace F (diracChain γ 1 L v) :=
  (clmTrace F).toContinuousLinearMap.integrable_comp (hγ.integrable_diracChain L hL)

/-- **Transversality**: the symmetrized loop vanishes if one leg is the gauge leg `(k, Y(k))`. -/
theorem IsCliffordFamily.diracLoopSym_eq_zero_of_eq_gauge (hγ : IsCliffordFamily γ) {n : ℕ}
    (hn : d < n) (ℓ : Fin n → V × (F →L[ℂ] F)) (i : Fin n) (k : V)
    (hi : ℓ i = (k, gaugeVertex γ k)) : diracLoopSym γ ℓ = 0 := by
  have hperm : List.Perm (List.finRange n).permutations'
      (i :: (List.finRange n).erase i).permutations' :=
    (List.perm_cons_erase (List.mem_finRange i)).permutations'
  rw [diracLoopSym, (hperm.map _).sum_eq, List.permutations', List.sum_map_flatMap]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨π', hπ', rfl⟩ := List.mem_map.1 hx
  have hlen : π'.length = n - 1 := by
    rw [(List.mem_permutations'.1 hπ').length_eq, List.length_erase_of_mem (List.mem_finRange i),
      List.length_finRange]
  have hmap : ((List.permutations'Aux i π').map fun π ↦ diracLoop γ (π.map ℓ)) =
      (List.permutations'Aux (k, gaugeVertex γ k) (π'.map ℓ)).map (diracLoop γ) := by
    rw [← hi, ← List.map_map_permutations'Aux, List.map_map]
    rfl
  rw [hmap]
  have hint : ∀ l ∈ List.permutations'Aux (k, gaugeVertex γ k) (π'.map ℓ),
      Integrable fun v ↦ clmTrace F (diracChain γ 1 l v) := fun l hl ↦ by
    refine hγ.integrable_clmTrace_diracChain l ?_
    rw [List.length_of_mem_permutations'Aux hl, List.length_map, hlen]
    omega
  rw [show (diracLoop γ : List (V × (F →L[ℂ] F)) → ℂ) =
    fun l ↦ ∫ v, clmTrace F (diracChain γ 1 l v) from rfl, ← integral_list_sum_map _ hint]
  have htr : ∀ v, ((List.permutations'Aux (k, gaugeVertex γ k) (π'.map ℓ)).map
      fun l ↦ clmTrace F (diracChain γ 1 l v)).sum = clmTrace F (diracChain γ 1 (π'.map ℓ)
        (v - k) - diracChain γ 1 (π'.map ℓ) v) := fun v ↦ by
    rw [← hγ.sum_diracChain_permutations'Aux one_ne_zero k (π'.map ℓ) v, map_list_sum,
      List.map_map]
    rfl
  simp_rw [htr, map_sub]
  have hI : Integrable fun v ↦ clmTrace F (diracChain γ 1 (π'.map ℓ) v) := by
    refine hγ.integrable_clmTrace_diracChain _ ?_
    rw [List.length_map, hlen]
    omega
  rw [integral_sub (hI.comp_sub_right k) hI,
    integral_sub_right_eq_self (fun v ↦ clmTrace F (diracChain γ 1 (π'.map ℓ) v)) k, sub_self]

/-! ### Linearity in the vertices and continuity in the momenta -/

section Legs

variable {ι : Type*} [DecidableEq ι]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem diracChain_map_update_add (M : ℝ) (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι}
    (hπ : π.Nodup) {i : ι} (hi : i ∈ π) (κ : V) (X X' : F →L[ℂ] F) (v : V) :
    diracChain γ M (π.map (Function.update ℓ i (κ, X + X'))) v =
      diracChain γ M (π.map (Function.update ℓ i (κ, X))) v +
        diracChain γ M (π.map (Function.update ℓ i (κ, X'))) v := by
  induction π generalizing v with
  | nil => simp at hi
  | cons j π ih =>
    rw [List.nodup_cons] at hπ
    simp only [List.map_cons, diracChain_cons]
    by_cases hj : j = i
    · subst hj
      have h : ∀ Z : F →L[ℂ] F, π.map (Function.update ℓ j (κ, Z)) = π.map ℓ := fun Z ↦
        List.map_congr_left fun x hx ↦ Function.update_of_ne (fun (h : x = j) ↦ hπ.1 (h ▸ hx)) _ _
      simp only [Function.update_self, h, mul_add, add_mul]
    · have hi' : i ∈ π := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hj
        · exact h
      simp only [Function.update_of_ne hj, ih hπ.2 hi', mul_add]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem diracChain_map_update_smul (M : ℝ) (ℓ : ι → V × (F →L[ℂ] F)) {π : List ι}
    (hπ : π.Nodup) {i : ι} (hi : i ∈ π) (κ : V) (c : ℂ) (X : F →L[ℂ] F) (v : V) :
    diracChain γ M (π.map (Function.update ℓ i (κ, c • X))) v =
      c • diracChain γ M (π.map (Function.update ℓ i (κ, X))) v := by
  induction π generalizing v with
  | nil => simp at hi
  | cons j π ih =>
    rw [List.nodup_cons] at hπ
    simp only [List.map_cons, diracChain_cons]
    by_cases hj : j = i
    · subst hj
      have h : ∀ Z : F →L[ℂ] F, π.map (Function.update ℓ j (κ, Z)) = π.map ℓ := fun Z ↦
        List.map_congr_left fun x hx ↦ Function.update_of_ne (fun (h : x = j) ↦ hπ.1 (h ▸ hx)) _ _
      simp only [Function.update_self, h, mul_smul_comm, smul_mul_assoc]
    · have hi' : i ∈ π := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hj
        · exact h
      simp only [Function.update_of_ne hj, ih hπ.2 hi', mul_smul_comm]

omit [FiniteDimensional ℂ F] [DecidableEq ι] in
theorem continuous_diracChain_map {S : Type*} [TopologicalSpace S] {M : ℝ} (hM : M ≠ 0)
    (π : List ι) (κ : S → ι → V) (X : ι → F →L[ℂ] F) (hκ : ∀ j, Continuous fun s ↦ κ s j) :
    Continuous fun p : S × V ↦ diracChain γ M (π.map fun j ↦ (κ p.1 j, X j)) p.2 := by
  induction π with
  | nil => exact (continuous_diracSymbol γ hM).comp continuous_snd
  | cons j π ih =>
    simp only [List.map_cons, diracChain_cons]
    refine (((continuous_diracSymbol γ hM).comp continuous_snd).mul continuous_const).mul ?_
    exact ih.comp (continuous_fst.prodMk (continuous_snd.sub ((hκ j).comp continuous_fst)))

omit [DecidableEq ι] in
/-- **Continuity of a loop in its momenta** at `0`, under a uniform bound on `[-1, 1]`. -/
theorem IsCliffordFamily.continuousAt_diracLoop_map (hγ : IsCliffordFamily γ) (π : List ι)
    (hπ : d < π.length + 1) (κ : ℝ → ι → V) (X : ι → F →L[ℂ] F)
    (hκ : ∀ j, Continuous fun s ↦ κ s j) (B : ι → ℝ)
    (hB : ∀ s, |s| ≤ 1 → ∀ j, ‖κ s j‖ ≤ B j) :
    ContinuousAt (fun s ↦ diracLoop γ (π.map fun j ↦ (κ s j, X j))) 0 := by
  have hcont := continuous_diracChain_map (γ := γ) one_ne_zero π κ X hκ
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦ (norm_nonneg _).trans (hB 0 (by simp) j)
  refine continuousAt_of_dominated (bound := fun v ↦ Module.finrank ℂ F *
    ((π.map fun j ↦ ‖X j‖).prod * (2 * (1 + (π.map B).sum)) ^ (π.length + 1) *
      (1 + ‖v‖) ^ (-((π.length + 1 : ℕ) : ℝ)))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s ↦ ((clmTrace F).toContinuousLinearMap.continuous.comp
      (hcont.comp (Continuous.prodMk_right s))).aestronglyMeasurable
  · have hs : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      exact (by simpa [Real.dist_eq] using hs : |s| < 1).le
    filter_upwards [hs] with s hs
    refine Eventually.of_forall fun v ↦ ?_
    refine (norm_trace_le_finrank_mul (diracChain γ 1 (π.map fun j ↦ (κ s j, X j)) v)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := hγ.norm_diracChain_sub_le (π.map fun j ↦ (κ s j, X j)) v 0
    rw [sub_zero, norm_zero, add_zero, List.map_map, List.map_map, List.length_map] at h
    simp only [Function.comp_def] at h
    refine h.trans ?_
    have hR : (π.map fun j ↦ ‖κ s j‖).sum ≤ (π.map B).sum :=
      List.sum_le_sum fun j _ ↦ hB s hs j
    have e : (2 * (1 + (π.map B).sum) * (1 + ‖v‖)⁻¹) ^ (π.length + 1) =
        (2 * (1 + (π.map B).sum)) ^ (π.length + 1) *
          (1 + ‖v‖) ^ (-((π.length + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow (2 * _), inv_pow]
    rw [mul_assoc ((π.map fun j ↦ ‖X j‖).prod), ← e]
    refine mul_le_mul_of_nonneg_left ?_ (List.prod_nonneg fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; positivity)
    have h0 : 0 ≤ (π.map fun j ↦ ‖κ s j‖).sum :=
      List.sum_nonneg fun x hx ↦ by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; positivity
    gcongr
  · exact ((integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hπ)
      ).const_mul _).const_mul _
  · exact Eventually.of_forall fun v ↦ ((clmTrace F).toContinuousLinearMap.continuous.comp
      (hcont.comp (Continuous.prodMk_left v))).continuousAt

end Legs

/-! ### Linearity, and vanishing at a zero leg momentum -/

theorem mem_permutations'_finRange {n : ℕ} {π : List (Fin n)}
    (hπ : π ∈ (List.finRange n).permutations') :
    π.Nodup ∧ (∀ i, i ∈ π) ∧ π.length = n := by
  have h := List.mem_permutations'.1 hπ
  exact ⟨h.nodup_iff.2 (List.nodup_finRange n), fun i ↦ h.mem_iff.2 (List.mem_finRange i),
    by rw [h.length_eq, List.length_finRange]⟩

theorem IsCliffordFamily.diracLoopSym_update_add (hγ : IsCliffordFamily γ) {n : ℕ}
    (hn : d < n + 1) (ℓ : Fin n → V × (F →L[ℂ] F)) (i : Fin n) (κ : V) (X X' : F →L[ℂ] F) :
    diracLoopSym γ (Function.update ℓ i (κ, X + X')) =
      diracLoopSym γ (Function.update ℓ i (κ, X)) +
        diracLoopSym γ (Function.update ℓ i (κ, X')) := by
  simp only [diracLoopSym]
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun π hπ ↦ ?_
  obtain ⟨hnd, hmem, hlen⟩ := mem_permutations'_finRange hπ
  have hint : ∀ Z : F →L[ℂ] F,
      Integrable fun v ↦ clmTrace F (diracChain γ 1 (π.map (Function.update ℓ i (κ, Z))) v) :=
    fun Z ↦ hγ.integrable_clmTrace_diracChain _ (by rw [List.length_map, hlen]; exact hn)
  simp only [diracLoop, diracChain_map_update_add 1 ℓ hnd (hmem i), map_add]
  exact integral_add (hint X) (hint X')

omit [CompleteSpace F] in
theorem diracLoopSym_update_smul {n : ℕ}
    (ℓ : Fin n → V × (F →L[ℂ] F)) (i : Fin n) (κ : V) (c : ℂ) (X : F →L[ℂ] F) :
    diracLoopSym γ (Function.update ℓ i (κ, c • X)) =
      c • diracLoopSym γ (Function.update ℓ i (κ, X)) := by
  simp only [diracLoopSym, List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun π hπ ↦ ?_
  obtain ⟨hnd, hmem, -⟩ := mem_permutations'_finRange hπ
  simp only [Function.comp_apply, diracLoop, diracChain_map_update_smul 1 ℓ hnd (hmem i),
    map_smul, integral_smul]

/-- **The symmetrized loop vanishes at a zero leg momentum** with a Clifford vertex: from
transversality at `(s k, Y(s k))`, homogeneity in the vertex and continuity as `s → 0`. -/
theorem IsCliffordFamily.diracLoopSym_update_zero_eq_zero (hγ : IsCliffordFamily γ) {n : ℕ}
    (hn : d < n) (ℓ : Fin n → V × (F →L[ℂ] F)) (i : Fin n) {X : F →L[ℂ] F}
    (hX : X ∈ Submodule.span ℂ (Set.range γ)) :
    diracLoopSym γ (Function.update ℓ i (0, X)) = 0 := by
  have hY : ∀ k : V, diracLoopSym γ (Function.update ℓ i (0, gaugeVertex γ k)) = 0 := by
    intro k
    set f : ℝ → ℂ := fun s ↦ diracLoopSym γ (Function.update ℓ i (s • k, gaugeVertex γ k))
    have hf : ∀ s : ℝ, s ≠ 0 → f s = 0 := by
      intro s hs
      have h := hγ.diracLoopSym_eq_zero_of_eq_gauge hn
        (Function.update ℓ i (s • k, gaugeVertex γ (s • k))) i (s • k) (by simp)
      rw [gaugeVertex_smul, diracLoopSym_update_smul] at h
      exact (smul_eq_zero.1 h).resolve_left (by exact_mod_cast hs)
    have hfun : ∀ s : ℝ, Function.update ℓ i (s • k, gaugeVertex γ k) = fun j ↦
        (Function.update (fun j ↦ (ℓ j).1) i (s • k) j,
          Function.update (fun j ↦ (ℓ j).2) i (gaugeVertex γ k) j) := fun s ↦ by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have hcont : ContinuousAt f 0 := by
      have hf' : f = fun s ↦ ((List.finRange n).permutations'.map fun π ↦
          diracLoop γ (π.map fun j ↦ (Function.update (fun j ↦ (ℓ j).1) i (s • k) j,
            Function.update (fun j ↦ (ℓ j).2) i (gaugeVertex γ k) j))).sum := by
        funext s
        simp only [f, diracLoopSym, hfun]
      rw [hf']
      refine tendsto_list_sum _ fun π hπ ↦ ?_
      obtain ⟨-, -, hlen⟩ := mem_permutations'_finRange hπ
      refine hγ.continuousAt_diracLoop_map π (by omega) _ _ (fun j ↦ ?_)
        (fun j ↦ ‖(ℓ j).1‖ + ‖k‖) fun s hs j ↦ ?_
      · by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact continuous_id.smul continuous_const
        · simpa [Function.update_of_ne hj] using continuous_const
      · by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg (ℓ j).1, norm_nonneg k, abs_nonneg s]
        · simp only [Function.update_of_ne hj]
          linarith [norm_nonneg k]
    have h0 : f 0 = diracLoopSym γ (Function.update ℓ i (0, gaugeVertex γ k)) := by
      simp [f]
    rw [← h0]
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_nhds_unique ht ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hf s hs).symm
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨μ, rfl⟩ := hX
    have hγμ : γ μ = ((2 * Real.pi * Complex.I : ℂ)⁻¹) •
        gaugeVertex γ (EuclideanSpace.single μ 1) := by
      rw [gaugeVertex, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
      simp [cliffordDot]
    rw [hγμ, diracLoopSym_update_smul, hY, smul_zero]
  | zero =>
    have h := hY 0
    rwa [gaugeVertex_zero] at h
  | add X X' _ _ hX hX' =>
    rw [hγ.diracLoopSym_update_add (by omega), hX, hX', add_zero]
  | smul c X _ hX => rw [diracLoopSym_update_smul, hX, smul_zero]

/-! ### The symmetrized loop as a sum of nested difference chains -/

/-- **The symmetrized loop is the symmetrized integral of the nested difference chains**, when
all vertices lie in the span of the `γ_μ`: by inclusion–exclusion, every other term has a leg
with zero momentum and vanishes. -/
theorem IsCliffordFamily.diracLoopSym_eq_sum_integral_diracDeltaChain (hγ : IsCliffordFamily γ)
    {n : ℕ} (hn : d < n) (ℓ : Fin n → V × (F →L[ℂ] F))
    (hX : ∀ i, (ℓ i).2 ∈ Submodule.span ℂ (Set.range γ)) :
    diracLoopSym γ ℓ = ((List.finRange n).permutations'.map fun π ↦
      ∫ v, clmTrace F (diracDeltaChain γ 1 (π.map ℓ) v)).sum := by
  have hπ : ∀ π ∈ (List.finRange n).permutations', ∫ v, clmTrace F
      (diracDeltaChain γ 1 (π.map ℓ) v) = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((-1 : ℂ) ^ (Finset.univ \ S).card) • diracLoop γ (π.map (legMask ℓ S)) := by
    intro π hπ
    obtain ⟨hnd, hmem, hlen⟩ := mem_permutations'_finRange hπ
    have hfin : π.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i ↦ by simp [hmem i]
    have hint : ∀ S : Finset (Fin n), Integrable fun v ↦
        clmTrace F (diracChain γ 1 (π.map (legMask ℓ S)) v) := fun S ↦
      hγ.integrable_clmTrace_diracChain _ (by rw [List.length_map, hlen]; omega)
    simp_rw [diracDeltaChain_map_eq_sum_powerset 1 ℓ π hnd, hfin, map_sum, map_smul]
    rw [integral_finsetSum (μ := volume) (Finset.univ.powerset) (f := fun S v ↦
      ((-1 : ℂ) ^ (Finset.univ \ S).card) • clmTrace F (diracChain γ 1 (π.map (legMask ℓ S)) v))
      fun S _ ↦ (hint S).smul ((-1 : ℂ) ^ (Finset.univ \ S).card)]
    simp_rw [integral_smul]
    rfl
  rw [List.map_congr_left hπ, List.sum_map_finsetSum,
    Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_powerset_self _)]
  · simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, one_smul, diracLoopSym]
    congr 2
    funext π
    congr 2
    funext i
    simp [legMask]
  · intro S _ hS
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra h
      push Not at h
      exact hS (Finset.eq_univ_of_forall h)
    have hupd : legMask ℓ S = Function.update (legMask ℓ S) i (0, (ℓ i).2) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [legMask, hi]
      · rw [Function.update_of_ne hj]
    rw [show ((List.finRange n).permutations'.map fun π ↦ ((-1 : ℂ) ^ (Finset.univ \ S).card) •
        diracLoop γ (π.map (legMask ℓ S))).sum = ((-1 : ℂ) ^ (Finset.univ \ S).card) •
          diracLoopSym γ (legMask ℓ S) by rw [diracLoopSym, List.smul_sum, List.map_map]; rfl,
      hupd, hγ.diracLoopSym_update_zero_eq_zero hn _ i (hX i), smul_zero]

/-! ### Nested difference chains: bounds, parity -/

omit [FiniteDimensional ℂ F] in
theorem continuous_diracDeltaChain {M : ℝ} (hM : M ≠ 0) (L : List (V × (F →L[ℂ] F))) :
    Continuous (diracDeltaChain γ M L) := by
  induction L with
  | nil => exact continuous_diracSymbol γ hM
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    exact ((continuous_diracSymbol γ hM).mul continuous_const).mul
      ((ih.comp (continuous_id.sub continuous_const)).sub ih)

omit [FiniteDimensional ℂ F] in
/-- **The decay of a nested difference chain** at unit mass. -/
theorem IsCliffordFamily.norm_diracDeltaChain_sub_le (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (v a : V) :
    ‖diracDeltaChain γ 1 L (v - a)‖ ≤ 2 ^ L.length * (L.map fun p ↦ ‖p.2‖).prod *
      (2 * (1 + ‖a‖ + (L.map fun p ↦ ‖p.1‖).sum) * (1 + ‖v‖)⁻¹) ^ (L.length + 1) := by
  have hs : ∀ a : V, ‖diracSymbol γ 1 (v - a)‖ ≤ 2 * (1 + ‖a‖) * (1 + ‖v‖)⁻¹ := fun a ↦
    calc ‖diracSymbol γ 1 (v - a)‖ ≤ 2 * (1 + ‖v - a‖)⁻¹ := hγ.norm_diracSymbol_one_le _
      _ ≤ 2 * ((1 + ‖a‖) * (1 + ‖v‖)⁻¹) := by gcongr; exact one_add_norm_sub_inv_le v a
      _ = _ := by ring
  induction L generalizing a with
  | nil => simpa [diracDeltaChain] using hs a
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have hR : 0 ≤ (L.map fun p ↦ ‖p.1‖).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    have hP : 0 ≤ (L.map fun p ↦ ‖p.2‖).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    rw [diracDeltaChain_cons, sub_sub]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    set R := (L.map fun p ↦ ‖p.1‖).sum
    set ρ := (1 + ‖v‖)⁻¹
    have hρ : 0 ≤ ρ := by positivity
    set W := 2 * (1 + ‖a‖ + (‖κ‖ + R)) * ρ
    have hW : 0 ≤ W := by positivity
    have hle : 2 * (1 + ‖a‖) * ρ ≤ W :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg κ]) hρ
    have hle1 : 2 * (1 + ‖a + κ‖ + R) * ρ ≤ W :=
      mul_le_mul_of_nonneg_right (by linarith [norm_add_le a κ]) hρ
    have hle2 : 2 * (1 + ‖a‖ + R) * ρ ≤ W :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg κ]) hρ
    have h1 : ‖diracDeltaChain γ 1 L (v - (a + κ))‖ ≤
        2 ^ L.length * (L.map fun p ↦ ‖p.2‖).prod * W ^ (L.length + 1) :=
      (ih (a + κ)).trans (by gcongr)
    have h2 : ‖diracDeltaChain γ 1 L (v - a)‖ ≤
        2 ^ L.length * (L.map fun p ↦ ‖p.2‖).prod * W ^ (L.length + 1) :=
      (ih a).trans (by gcongr)
    calc ‖diracSymbol γ 1 (v - a) * (κ, X).2 *
          (diracDeltaChain γ 1 L (v - (a + κ)) - diracDeltaChain γ 1 L (v - a))‖
        ≤ ‖diracSymbol γ 1 (v - a)‖ * ‖X‖ *
          (‖diracDeltaChain γ 1 L (v - (a + κ))‖ + ‖diracDeltaChain γ 1 L (v - a)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (norm_sub_le _ _)
            (norm_nonneg _) (by positivity))
      _ ≤ W * ‖X‖ * (2 ^ L.length * (L.map fun p ↦ ‖p.2‖).prod * W ^ (L.length + 1) +
            2 ^ L.length * (L.map fun p ↦ ‖p.2‖).prod * W ^ (L.length + 1)) := by
          gcongr
          exact (hs a).trans hle
      _ = _ := by ring

omit [FiniteDimensional ℂ F] in
theorem IsCliffordFamily.integrable_diracDeltaChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hL : d < L.length + 1) :
    Integrable (diracDeltaChain γ 1 L) := by
  set C := 2 ^ L.length * (L.map fun p ↦ ‖p.2‖).prod *
    (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum)) ^ (L.length + 1)
  have hint : Integrable (fun v : V ↦ C * (1 + ‖v‖) ^ (-((L.length + 1 : ℕ) : ℝ))) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hL)).const_mul _
  refine hint.mono' (continuous_diracDeltaChain one_ne_zero L).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have h := hγ.norm_diracDeltaChain_sub_le L v 0
  rw [sub_zero, norm_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  have e : (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum) * (1 + ‖v‖)⁻¹) ^ (L.length + 1) =
      (2 * (1 + (L.map fun p ↦ ‖p.1‖).sum)) ^ (L.length + 1) *
        ((1 + ‖v‖) ^ (L.length + 1))⁻¹ := by rw [mul_pow, inv_pow]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, e]
  simp only [C]
  ring

theorem IsCliffordFamily.integrable_clmTrace_diracDeltaChain (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hL : d < L.length + 1) :
    Integrable fun v ↦ clmTrace F (diracDeltaChain γ 1 L v) :=
  (clmTrace F).toContinuousLinearMap.integrable_comp (hγ.integrable_diracDeltaChain L hL)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- **Chirality reverses a nested difference chain**: if `U² = 1`, `U` anticommutes with the
`γ_μ` and every vertex anticommutes with `U`, then `U δ(L)(v) U = (-1)ⁿ δ(-L)(-v)`. -/
theorem mul_diracDeltaChain_mul {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (M : ℝ) (L : List (V × (F →L[ℂ] F)))
    (hL : ∀ p ∈ L, U * p.2 * U = -p.2) (v : V) :
    U * diracDeltaChain γ M L v * U =
      (-1 : ℂ) ^ L.length • diracDeltaChain γ M (legScale (-1) L) (-v) := by
  induction L generalizing v with
  | nil =>
    simp [diracDeltaChain, legScale, mul_diracSymbol_mul_eq_neg hU2 hUγ]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have hX : U * X * U = -X := hL (κ, X) (by simp)
    have hL' : ∀ p ∈ L, U * p.2 * U = -p.2 := fun p hp ↦ hL p (by simp [hp])
    have key : ∀ A B C : F →L[ℂ] F, U * (A * B * C) * U = (U * A * U) * (U * B * U) *
        (U * C * U) := fun A B C ↦ by
      calc U * (A * B * C) * U = U * A * (U * U) * B * (U * U) * C * U := by
            rw [hU2]; noncomm_ring
        _ = _ := by noncomm_ring
    rw [diracDeltaChain_cons, key, mul_diracSymbol_mul_eq_neg hU2 hUγ, hX, mul_sub, sub_mul,
      ih hL', ih hL']
    simp only [legScale, List.map_cons, diracDeltaChain_cons, List.length_cons, neg_one_smul]
    rw [show -v - -κ = -(v - κ) by abel, ← smul_sub, pow_succ, mul_neg_one, neg_smul,
      mul_smul_comm, mul_neg, neg_mul, smul_neg]

omit [CompleteSpace F] in
theorem clmTrace_mul_comm (A B : F →L[ℂ] F) : clmTrace F (A * B) = clmTrace F (B * A) :=
  LinearMap.trace_mul_comm ℂ (A : F →ₗ[ℂ] F) B

omit [CompleteSpace F] in
/-- **Parity of the loop of a nested difference chain**: reversing all leg momenta multiplies
`∫ tr δ(L)` by `(-1)ⁿ`, for vertices anticommuting with a chirality. -/
theorem integral_clmTrace_diracDeltaChain_legScale_neg_one {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (M : ℝ) (L : List (V × (F →L[ℂ] F)))
    (hL : ∀ p ∈ L, U * p.2 * U = -p.2) :
    ∫ v, clmTrace F (diracDeltaChain γ M (legScale (-1) L) v) =
      (-1 : ℂ) ^ L.length * ∫ v, clmTrace F (diracDeltaChain γ M L v) := by
  have h : ∀ v, clmTrace F (diracDeltaChain γ M L v) =
      (-1 : ℂ) ^ L.length * clmTrace F (diracDeltaChain γ M (legScale (-1) L) (-v)) := by
    intro v
    rw [← smul_eq_mul, ← map_smul, ← mul_diracDeltaChain_mul hU2 hUγ M L hL v, clmTrace_mul_comm,
      ← mul_assoc, hU2, one_mul]
  simp_rw [h]
  rw [integral_const_mul, integral_neg_eq_self (fun v ↦ clmTrace F
    (diracDeltaChain γ M (legScale (-1) L) v)), ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem legScale_legScale (s t : ℝ) (L : List (V × (F →L[ℂ] F))) :
    legScale s (legScale t L) = legScale (s * t) L := by
  simp [legScale, List.map_map, Function.comp_def, smul_smul]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem length_legScale (t : ℝ) (L : List (V × (F →L[ℂ] F))) :
    (legScale t L).length = L.length := by
  simp [legScale]

omit [FiniteDimensional ℂ F] in
theorem continuous_diracWord_zero {M : ℝ} (hM : M ≠ 0) (w : List (V × (F →L[ℂ] F))) :
    Continuous (diracWord γ M 0 w) := by
  induction w with
  | nil => exact continuous_const
  | cons p w ih =>
    obtain ⟨q, B⟩ := p
    simp only [diracWord, zero_smul, sub_zero]
    exact ((continuous_diracSymbol γ hM).mul continuous_const).mul ih

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem length_chainWords (L : List (V × (F →L[ℂ] F))) :
    (chainWords γ L).length = ∏ j ∈ Finset.range L.length, (2 * j + 1) := by
  induction L with
  | nil => simp [chainWords]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    simp only [chainWords, List.length_map, List.length_flatMap, length_wordDelta,
      List.length_cons, Finset.prod_range_succ]
    rw [← ih, List.map_congr_left fun w hw ↦ length_of_mem_chainWords hw, List.map_const',
      List.sum_replicate, smul_eq_mul, mul_comm]

/-- `∫ (2 (1 + ‖v‖)⁻¹)^k < ∞` for `k > d`. -/
theorem integrable_two_mul_one_add_norm_inv_pow {k : ℕ} (hk : d < k) :
    Integrable fun v : V ↦ (2 * (1 + ‖v‖)⁻¹) ^ k := by
  refine ((integrable_one_add_norm (E := V) (r := k)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hk)).const_mul (2 ^ k)).congr
    (Eventually.of_forall fun v ↦ ?_)
  simp only
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖), Real.rpow_natCast, mul_pow, inv_pow]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem chainConst_nonneg (L : List (V × (F →L[ℂ] F))) : 0 ≤ chainConst L := by
  unfold chainConst
  have hR : 0 ≤ (L.map fun p ↦ ‖p.1‖).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  refine mul_nonneg (pow_nonneg (by positivity) _) (List.prod_nonneg fun x hx ↦ ?_)
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  positivity

/-- **The quartic-type coefficient of a chain**: `c(L) = ∫ tr ∑_{w} w₀(v) dv`. -/
noncomputable def chainCoeff (γ : Fin d → F →L[ℂ] F) (L : List (V × (F →L[ℂ] F))) : ℂ :=
  ∫ v, clmTrace F ((chainWords γ L).map fun w ↦ diracWord γ 1 0 w v).sum

/-- **The large-momentum expansion of the loop of a nested difference chain**: for an even
number `n` of legs whose vertices anticommute with a chirality, and `|t| ≤ 1`,
`|∫ tr δ(t L) - tⁿ c(L)| ≤ C t^{n+2}` with an explicit `C`. -/
theorem IsCliffordFamily.norm_integral_diracDeltaChain_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (L : List (V × (F →L[ℂ] F))) (hL : Even L.length) (hd : d < L.length + 1)
    (hLU : ∀ p ∈ L, U * p.2 * U = -p.2) {t : ℝ} (ht : |t| ≤ 1) :
    ‖(∫ v, clmTrace F (diracDeltaChain γ 1 (legScale t L) v)) - (t : ℂ) ^ L.length *
        chainCoeff γ L‖ ≤
      Module.finrank ℂ F * ((chainWords γ L).length * (2 * 5 ^ (2 * L.length + 1) *
        chainConst L)) * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * L.length + 1)) *
          t ^ (L.length + 2) := by
  set n := L.length
  have hLt : ∀ p ∈ legScale t L, U * p.2 * U = -p.2 := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact hLU p' hp'
  have hpar := integral_clmTrace_diracDeltaChain_legScale_neg_one hU2 hUγ 1 (legScale t L) hLt
  rw [legScale_legScale, neg_one_mul, length_legScale, hL.neg_one_pow, one_mul] at hpar
  have hI1 := hγ.integrable_clmTrace_diracDeltaChain (legScale t L)
    (by rw [length_legScale]; omega)
  have hI2 := hγ.integrable_clmTrace_diracDeltaChain (legScale (-t) L)
    (by rw [length_legScale]; omega)
  set W : V → F →L[ℂ] F := fun v ↦ (chainWords γ L).map (fun w ↦ diracWord γ 1 0 w v) |>.sum
  have hWc : Continuous W := continuous_list_sum _ fun w _ ↦ continuous_diracWord_zero one_ne_zero w
  have hρ := integrable_two_mul_one_add_norm_inv_pow (d := d) (k := 2 * n + 1) (by omega)
  have hWb : ∀ v, ‖W v‖ ≤ (chainWords γ L).length * (chainConst L *
      (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1)) := fun v ↦ by
    refine List.norm_sum_map_le_length_mul _ _ fun w hw ↦ ?_
    obtain ⟨-, h0, -, -⟩ := hγ.exists_norm_diracWord_sub_le w v
    rw [length_of_mem_chainWords hw] at h0
    exact h0.trans (by gcongr; exact hγ.wordWeight_le_chainConst hw)
  have hWi : Integrable W := (hρ.const_mul (chainWords γ L).length |>.const_mul (chainConst L)
    |>.mono' hWc.aestronglyMeasurable (Eventually.of_forall fun v ↦ (hWb v).trans
      (le_of_eq (by ring))))
  have hWti : Integrable fun v ↦ clmTrace F (W v) :=
    (clmTrace F).toContinuousLinearMap.integrable_comp hWi
  have e : (∫ v, clmTrace F (diracDeltaChain γ 1 (legScale t L) v)) - (t : ℂ) ^ n *
      chainCoeff γ L = (1 / 2 : ℂ) * ∫ v, clmTrace F (diracDeltaChain γ 1 (legScale t L) v +
        diracDeltaChain γ 1 (legScale (-t) L) v - (2 * (t : ℂ) ^ n) • W v) := by
    have h3 : (fun v ↦ clmTrace F (diracDeltaChain γ 1 (legScale t L) v +
        diracDeltaChain γ 1 (legScale (-t) L) v - (2 * (t : ℂ) ^ n) • W v)) =
        fun v ↦ (clmTrace F (diracDeltaChain γ 1 (legScale t L) v) +
          clmTrace F (diracDeltaChain γ 1 (legScale (-t) L) v)) -
            (2 * (t : ℂ) ^ n) * clmTrace F (W v) := by
      funext v; rw [map_sub, map_add, map_smul, smul_eq_mul]
    have i1 : ∫ v, (clmTrace F (diracDeltaChain γ 1 (legScale t L) v) +
        clmTrace F (diracDeltaChain γ 1 (legScale (-t) L) v)) -
          (2 * (t : ℂ) ^ n) * clmTrace F (W v) =
        (∫ v, (clmTrace F (diracDeltaChain γ 1 (legScale t L) v) +
          clmTrace F (diracDeltaChain γ 1 (legScale (-t) L) v))) -
            ∫ v, (2 * (t : ℂ) ^ n) * clmTrace F (W v) :=
      integral_sub (hI1.add hI2) (hWti.const_mul _)
    have hc : chainCoeff γ L = ∫ v, clmTrace F (W v) := rfl
    rw [h3, i1, integral_add hI1 hI2, hpar, integral_const_mul, hc, ← two_mul, mul_sub,
      ← mul_assoc, ← mul_assoc, ← mul_assoc]
    norm_num
  rw [e, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)).trans ?_
  set K := (chainWords γ L).length * (2 * 5 ^ (2 * n + 1) * chainConst L)
  have hpt : ∀ v, ‖clmTrace F (diracDeltaChain γ 1 (legScale t L) v +
      diracDeltaChain γ 1 (legScale (-t) L) v - (2 * (t : ℂ) ^ n) • W v)‖ ≤
        Module.finrank ℂ F * (K * (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1) * t ^ (n + 2)) := fun v ↦
    (norm_trace_le_finrank_mul _).trans (mul_le_mul_of_nonneg_left
      (hγ.norm_diracDeltaChain_add_neg_sub_le L hL v ht) (Nat.cast_nonneg _))
  have hint : Integrable fun v : V ↦
      Module.finrank ℂ F * (K * (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1) * t ^ (n + 2)) :=
    ((hρ.const_mul K).mul_const _).const_mul _
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun v ↦ norm_nonneg
    (clmTrace F (diracDeltaChain γ 1 (legScale t L) v + diracDeltaChain γ 1 (legScale (-t) L) v -
      (2 * (t : ℂ) ^ n) • W v))) hint (Eventually.of_forall hpt)
  have ht2 : 0 ≤ t ^ (n + 2) := by
    rw [show n + 2 = 2 * (n / 2 + 1) by obtain ⟨m, hm⟩ := hL; omega, pow_mul]
    positivity
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * 5 ^ (2 * n + 1)) (chainConst_nonneg L))
  have h0 : 0 ≤ ∫ v : V, Module.finrank ℂ F * (K * (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1) *
      t ^ (n + 2)) := integral_nonneg fun (v : V) ↦ by
    have h2 : (0 : ℝ) ≤ 2 * (1 + ‖v‖)⁻¹ := by positivity
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hK (pow_nonneg h2 _)) ht2)
  have e2 : ∫ v : V, Module.finrank ℂ F * (K * (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1) * t ^ (n + 2)) =
      Module.finrank ℂ F * K * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1)) * t ^ (n + 2) := by
    rw [integral_const_mul, integral_mul_const, integral_const_mul]
    ring
  rw [e2] at hmono h0
  linarith

/-! ### The loop coefficient -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem chainConst_perm {L L' : List (V × (F →L[ℂ] F))} (h : L.Perm L') :
    chainConst L = chainConst L' := by
  unfold chainConst
  rw [(h.map _).sum_eq, (h.map _).prod_eq, h.length_eq]

/-- Scale the leg momenta of an indexed family of legs by `t`. -/
def legsScale {n : ℕ} (t : ℝ) (ℓ : Fin n → V × (F →L[ℂ] F)) : Fin n → V × (F →L[ℂ] F) :=
  fun i ↦ (t • (ℓ i).1, (ℓ i).2)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem map_legsScale {n : ℕ} (t : ℝ) (ℓ : Fin n → V × (F →L[ℂ] F)) (π : List (Fin n)) :
    π.map (legsScale t ℓ) = legScale t (π.map ℓ) := by
  simp [legScale, legsScale, List.map_map, Function.comp_def]

/-- **The loop coefficient** `Φ(ℓ) = ∑_π c(ℓ ∘ π)`: the coefficient of `tⁿ` in the symmetrized
loop at momenta `t κ`. -/
noncomputable def loopCoeff (γ : Fin d → F →L[ℂ] F) {n : ℕ} (ℓ : Fin n → V × (F →L[ℂ] F)) : ℂ :=
  ((List.finRange n).permutations'.map fun π ↦ chainCoeff γ (π.map ℓ)).sum

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem mul_mem_span_mul {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    {X : F →L[ℂ] F} (hX : X ∈ Submodule.span ℂ (Set.range γ)) : U * X * U = -X := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨μ, rfl⟩ := hX
    rw [hUγ, neg_mul, mul_assoc, hU2, mul_one]
  | zero => simp
  | add X X' _ _ hX hX' => rw [mul_add, add_mul, hX, hX', neg_add]
  | smul c X _ hX => rw [mul_smul_comm, smul_mul_assoc, hX, smul_neg]

/-- **The large-momentum expansion of the symmetrized loop**: for `n` even, `d < n`, vertices in
the span of the `γ_μ`, a chirality `U`, and `|t| ≤ 1`,
`|loopSym(t κ) - tⁿ Φ| ≤ C t^{n+2}` with an explicit constant. -/
theorem IsCliffordFamily.norm_diracLoopSym_legsScale_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : ℕ}
    (hn : Even n) (hd : d < n) (ℓ : Fin n → V × (F →L[ℂ] F))
    (hX : ∀ i, (ℓ i).2 ∈ Submodule.span ℂ (Set.range γ)) {t : ℝ} (ht : |t| ≤ 1) :
    ‖diracLoopSym γ (legsScale t ℓ) - (t : ℂ) ^ n * loopCoeff γ ℓ‖ ≤
      (List.finRange n).permutations'.length * (Module.finrank ℂ F *
        ((∏ j ∈ Finset.range n, (2 * j + 1) : ℕ) * (2 * 5 ^ (2 * n + 1) *
          chainConst (List.ofFn ℓ))) * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1)) *
            t ^ (n + 2)) := by
  rw [hγ.diracLoopSym_eq_sum_integral_diracDeltaChain hd (legsScale t ℓ) hX, loopCoeff,
    ← List.sum_map_mul_left, List.sum_map_sub_sum_map]
  refine List.norm_sum_map_le_length_mul _ _ (C := Module.finrank ℂ F *
    ((∏ j ∈ Finset.range n, (2 * j + 1) : ℕ) * (2 * 5 ^ (2 * n + 1) *
      chainConst (List.ofFn ℓ))) * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1)) *
        t ^ (n + 2)) fun π hπ ↦ ?_
  · obtain ⟨-, -, hlen⟩ := mem_permutations'_finRange hπ
    have hperm : (π.map ℓ).Perm (List.ofFn ℓ) := by
      rw [List.ofFn_eq_map]
      exact (List.mem_permutations'.1 hπ).map ℓ
    have h := hγ.norm_integral_diracDeltaChain_sub_le hU2 hUγ (π.map ℓ)
      (by rw [List.length_map, hlen]; exact hn) (by rw [List.length_map, hlen]; omega)
      (fun p hp ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
        exact mul_mem_span_mul hU2 hUγ (hX i)) ht
    rw [List.length_map, hlen, length_chainWords, List.length_map, hlen,
      chainConst_perm hperm] at h
    simp only [map_legsScale]
    exact_mod_cast h

/-- **Transversality of the loop coefficient**: it vanishes when a leg is a gauge leg
`(k, Y(k))`. -/
theorem IsCliffordFamily.loopCoeff_update_gauge (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {n : ℕ}
    (hn : Even n) (hd : d < n) (ℓ : Fin n → V × (F →L[ℂ] F))
    (hX : ∀ i, (ℓ i).2 ∈ Submodule.span ℂ (Set.range γ)) (i : Fin n) (k : V) :
    loopCoeff γ (Function.update ℓ i (k, gaugeVertex γ k)) = 0 := by
  set ℓ' := Function.update ℓ i (k, gaugeVertex γ k)
  have hY : gaugeVertex γ k ∈ Submodule.span ℂ (Set.range γ) := by
    rw [gaugeVertex, cliffordDot]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩))
  have hX' : ∀ j, (ℓ' j).2 ∈ Submodule.span ℂ (Set.range γ) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [ℓ'] using hY
    · simpa [ℓ', Function.update_of_ne hj] using hX j
  set C := (List.finRange n).permutations'.length * (Module.finrank ℂ F *
    ((∏ j ∈ Finset.range n, (2 * j + 1) : ℕ) * (2 * 5 ^ (2 * n + 1) *
      chainConst (List.ofFn ℓ'))) * (∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ (2 * n + 1)))
  have hzero : ∀ t : ℝ, t ≠ 0 → diracLoopSym γ (legsScale t ℓ') = 0 := by
    intro t ht
    have e : legsScale t ℓ' = Function.update (legsScale t ℓ) i
        (t • k, ((t⁻¹ : ℝ) : ℂ) • gaugeVertex γ (t • k)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [legsScale, ℓ', Function.update_self, gaugeVertex_smul, smul_smul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one, one_smul]
      · simp [legsScale, ℓ', Function.update_of_ne hj]
    rw [e, diracLoopSym_update_smul,
      hγ.diracLoopSym_eq_zero_of_eq_gauge hd _ i (t • k) (by simp), smul_zero]
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖loopCoeff γ ℓ'‖ ≤ C * t ^ 2 := by
    intro t ht0 ht1
    have h := hγ.norm_diracLoopSym_legsScale_sub_le hU2 hUγ hn hd ℓ' hX'
      (t := t) (by rw [abs_of_pos ht0]; exact ht1)
    rw [hzero t ht0.ne', zero_sub, norm_neg, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le] at h
    have htn : 0 < t ^ n := pow_pos ht0 n
    have : t ^ n * ‖loopCoeff γ ℓ'‖ ≤ t ^ n * (C * t ^ 2) := by
      refine h.trans (le_of_eq ?_)
      simp only [C]
      ring
    exact le_of_mul_le_mul_left this htn
  by_contra hne
  have hpos : 0 < ‖loopCoeff γ ℓ'‖ := norm_pos_iff.2 hne
  have hC : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have := hbound 1 one_pos le_rfl
    nlinarith
  obtain ⟨t, ht0, ht1, hlt⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ C * t ^ 2 < ‖loopCoeff γ ℓ'‖ := by
    refine ⟨min 1 (‖loopCoeff γ ℓ'‖ / (2 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
    set s := min 1 (‖loopCoeff γ ℓ'‖ / (2 * (C + 1)))
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s ≤ ‖loopCoeff γ ℓ'‖ / (2 * (C + 1)) := min_le_right _ _
    have h1 : C * s ^ 2 ≤ (C + 1) * s := by
      have : C * s ^ 2 ≤ C * s := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs0.le hs1) hC
      nlinarith
    have h2 : (C + 1) * s ≤ ‖loopCoeff γ ℓ'‖ / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rw [le_div_iff₀ (by positivity)] at hs2
      nlinarith
    linarith
  exact absurd (hbound t ht0 ht1) (not_le.2 hlt)

end ContinuousLinearMap
