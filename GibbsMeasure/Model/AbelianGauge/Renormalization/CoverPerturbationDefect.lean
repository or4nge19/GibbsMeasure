/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverParametrixImage
public import GibbsMeasure.Model.ChamberDirac.PerturbationFarProducts

/-!
# The defects of the walk expansion at the image level of an odd cover

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). This file proves the single factor
of theorem F for the DEFECTS `⁅h_k, F'⁆ S_k h_k` at the image level, as a REDUCTION on the
agreement of the auxiliary operators (`hR`) and of the operators along the charts on the pairs of
chamber spinors that touch the cutoff (`hF`), for operators of finite sup range `r` under the
deeper window `3 s_c + 4 r + 3 ≤ 4 a J`.

* `AffineSignedPerm.perturbedParametrixDefect_apply_eq_of_chart_of_cutoff`: the volume
  independence of the defects needs the operators to agree only on the window pairs with one end
  under the cutoff (`(h x - h z) F'(x, z)` vanishes on the others).
* `AffineSignedPerm.perturbedParametrixDefect_apply_eq_of_chart_gauge_of_cutoff`: the same up to
  a gauge.
* `AffineSignedPerm.exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero`: for `F'` of sup
  range `r` and the deeper window, a defect lives on the image of its chart (its rows lie within
  `r` of the cutoff, hence within `a J` of the centre of the cube).
* `AbelianGauge.OddCover.isWeightedImage_sum_perturbedParametrixDefect`: REDUCTION on `hR`, `hF`:
  the sum over the lifts of a corner of the defects of the cover is the `fermionSign`-weighted
  image of the defect of the smaller torus.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell Parametrix

namespace AffineSignedPerm

section Chart

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]

/-- **The defects do not depend on the volume, on the pairs that touch the cutoff**: under the
hypotheses of `perturbedParametrixDefect_apply_eq_of_chart`, it suffices that the entries of
`F'₁` and `F'₂` agree along the charts at the pairs of chamber spinors over the window with one
end under the cutoff of `k₁`: the other pairs enter `⁅h_k, F'⁆` with the factor `h(x) - h(z) = 0`
on both tori. -/
theorem perturbedParametrixDefect_apply_eq_of_chart_of_cutoff {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁]
    [NeZero N₂] {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
    (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L * ℓ₁))
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₁ k₁ = R₂ k₂)
    (hF : ∀ x z, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → z.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ x.1.1) ≠ 0 ∨
        cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z.1.1) ≠ 0) →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) z) =
        F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) z))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    perturbedParametrixDefect L ℓ₁ J sc R₁ F₁ k₁
        (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
      perturbedParametrixDefect L ℓ₁ J sc R₂ F₂ k₂
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ z : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J),
      z ∈ chartWindow N₁ (L * ℓ₁) J ↔ z ∈ chartWindow N₂ (L * ℓ₁) J :=
    fun z ↦ mem_chartWindow_iff_of_le (by omega) (by omega) z
  have hcut : ∀ z, z ∈ chartWindow N₁ (L * ℓ₁) J →
      cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z) =
        cosCubePartition sc k₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ z) :=
    fun z hz ↦ by
      rw [cosCubePartition_chartSite (by omega) hz,
        cosCubePartition_chartSite (by omega) ((hW z).1 hz), hoff]
  have hop := perturbedLocalOperator_eq_of_chart h₁ h₂ hk hR
    fun x' hx' y' hy' ↦ hF x' y' (mem_chartRows.1 hx').1 hy' (Or.inl (mem_chartRows.1 hx').2)
  simp only [perturbedParametrixDefect, cutoffMatrix, mul_diagonal]
  rw [cornerChart, cornerChart,
    mul_chartInverse_apply_of_eq_some _ _ _ _ (chartPEquiv_apply_of_mem hy),
    mul_chartInverse_apply_of_eq_some _ _ _ _ (chartPEquiv_apply_of_mem ((hW _).1 hy)), hop]
  simp only [chartIndex] at hcut ⊢
  rw [hcut _ hy]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_toMatrix_symm_chartPEquiv_apply, mul_toMatrix_symm_chartPEquiv_apply]
  by_cases hz : z.1.1 ∈ chartWindow N₁ (L * ℓ₁) J
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
      ite_eq_left_of_eq_true _ _ (eq_true ((hW _).1 hz)), lie_diagonal_apply, lie_diagonal_apply]
    by_cases hc :
        cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ x.1.1) ≠ 0 ∨
          cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z.1.1) ≠ 0
    · have := hF x z hx hz hc
      simp only [chartIndex] at this ⊢
      rw [this, hcut _ hx, hcut _ hz]
    · rw [not_or, not_not, not_not] at hc
      simp only [chartIndex]
      rw [← hcut _ hx, ← hcut _ hz, hc.1, hc.2]
      simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
      ite_eq_right_of_eq_false _ _ (eq_false (mt (hW _).2 hz))]

/-- **The defects of two tori agree along the charts up to a gauge, on the pairs that touch the
cutoff** (REDUCTION, premises first: `hR` as in `perturbedParametrixDefect_apply_eq_of_chart_gauge`;
`hF`, the operators agree along the charts up to the gauge `h` at the pairs of chamber spinors
over the window with one end under the cutoff of `k₁`): the defect of the second torus at `k₂` is
the defect of the first at `k₁` along the charts, up to the same gauge. -/
theorem perturbedParametrixDefect_apply_eq_of_chart_gauge_of_cutoff {N₁ N₂ K₁ K₂ : ℕ}
    [NeZero N₁] [NeZero N₂] {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
    (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L * ℓ₁))
    (h : (Fin (n + 1) → ZMod N₂) → Circle)
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₂ k₂ = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))ᴴ *
          R₁ k₁ * gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))
    (hF : ∀ x z, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → z.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ x.1.1) ≠ 0 ∨
        cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z.1.1) ≠ 0) →
      F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) z) =
        star (h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ x.1.1) : ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
            (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) z) *
          h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ z.1.1))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    perturbedParametrixDefect L ℓ₁ J sc R₂ F₂ k₂
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) =
      star (h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ x.1.1) : ℂ) *
        perturbedParametrixDefect L ℓ₁ J sc R₁ F₁ k₁
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) *
        h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y.1.1) := by
  have key := perturbedParametrixDefect_gauge L ℓ₁ J sc h
    (gaugeDiag (n := n) (s := s) h * F₂ * (gaugeDiag (n := n) (s := s) h)ᴴ)
    (fun k ↦ gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) * R₂ k *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ) R₂ k₂
    (gaugeDiag_conj_conj_symm _ _).symm
  rw [gaugeDiag_conj_conj_symm] at key
  have hR' : R₁ k₁ = gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)) * R₂ k₂ *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))ᴴ := by
    rw [hR, gaugeDiag_conj_symm_conj]
  have hF' : ∀ x z, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → z.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ x.1.1) ≠ 0 ∨
        cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z.1.1) ≠ 0) →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) z) =
        (gaugeDiag (n := n) (s := s) h * F₂ * (gaugeDiag (n := n) (s := s) h)ᴴ)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) z) :=
    fun x z hx hz hc ↦ by
      rw [gaugeDiag_conj_symm_apply, hF x z hx hz hc]
      exact (circle_mul_star_mul_mul_star _ _ _).symm
  have hvol := perturbedParametrixDefect_apply_eq_of_chart_of_cutoff h₁ h₂ hk (R₁ := R₁)
    (R₂ := fun k ↦ gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) * R₂ k *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ)
    hR' hF' hx hy
  rw [key, gaugeDiag_conj_apply, ← hvol]
  try rfl

end Chart

section Support

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **A defect lives on the image of its chart** under the deeper window: for `F'` of sup range
`r` and `3 s_c + 4 r + 3 ≤ 4 a J` (`a = L ℓ₁`), a nonzero entry of `⁅h_k, F'⁆ S_k h_k` has its
column over the chamber of the chart of `k` (a column of `S_k`) and its row too: the row lies
within `r` of a site under the cutoff (`exists_cosCubePartition_ne_zero_of_perturbedParametrix
Defect_ne_zero_left`), hence within `r + 3 s_c / 4 < a J` of the centre of the cube. -/
theorem exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero (L ℓ₁ : ℕ) [NeZero L]
    [NeZero ℓ₁] (J sc : ℕ)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {r : ℕ} (hsc : 0 < sc)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (hwin : 3 * sc + 4 * r + 3 ≤ 4 * (L * ℓ₁ * J))
    (hF' : ∀ a d, F' a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r) (k : Fin (n + 1) → ZMod K)
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedParametrixDefect L ℓ₁ J sc R F' k a b ≠ 0) :
    (∃ x, cornerChart (s := s) (N := N) (L * ℓ₁) J sc k x = some a) ∧
      ∃ y, cornerChart (s := s) (N := N) (L * ℓ₁) J sc k y = some b := by
  constructor
  · obtain ⟨d, hd, hdist⟩ :=
      exists_cosCubePartition_ne_zero_of_perturbedParametrixDefect_ne_zero_left L ℓ₁ J sc R F'
        hF' k h
    have hcd : ∀ ν, 4 * circleDist (d.1.1 ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) <
        3 * sc := fun ν ↦ by
      have h1 := lt_of_cosCubePartition_ne_zero sc hsc k hd ν
      have h2 : (4 * circleDist (d.1.1 ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) :
          ℝ) < 3 * sc := by linarith
      exact_mod_cast h2
    have had : ∀ ν, circleDist (a.1.1 ν - d.1.1 ν) ≤ r := fun ν ↦
      (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν).trans hdist
    obtain ⟨y, hyW, hey, -⟩ := exists_chartSite_eq_of_le (a := L * ℓ₁) (J := J) (s := sc) (k := k)
      (ZMod.torusCast_single N) (by have := chartWidth_add_eq (L * ℓ₁) J; omega) a.1.1
      fun ν ↦ by
        have h1 := circleDist_sub_le (a.1.1 ν) (d.1.1 ν)
          (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))
        have h2 := hcd ν
        have h3 := had ν
        omega
    exact ⟨((y, a.1.2), a.2),
      chartPEquiv_eq_some_iff.2 ⟨hyW, by simp only [chartIndex, hey, Prod.mk.eta]⟩⟩
  · rw [perturbedParametrixDefect, cutoffMatrix, mul_diagonal] at h
    have h1 := left_ne_zero_of_mul h
    rw [Matrix.mul_apply] at h1
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact (exists_eq_some_of_chartInverse_apply_ne_zero _ _ (right_ne_zero_of_mul hc)).2

end Support

end AffineSignedPerm

namespace AbelianGauge.OddCover

open AffineSignedPerm

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K]

/-- **Theorem F, single factor for the DEFECTS at the image level** (REDUCTION, premises first:
`hR` at every lift of `k₁` as in `isWeightedImage_sum_perturbedParametrixPiece`, and `hF`, the
operators agree along the charts up to the antiperiodic sign at the pairs of chamber spinors over
the window with one end under the cutoff of `k₁`; ROUTE NOTE: theorem F is not in the print).
For `sc K = N`, the block side `L ℓ₁ ∣ N`, the charts embedded in the smaller torus
(`2 L ℓ₁ (J_c + 1) ≤ N`), operators `F₁`, `F₂` of sup range `r` and the deeper window
`3 s_c + 4 r + 3 ≤ 4 L ℓ₁ J_c`, the sum over the lifts of `k₁` of the defects `⁅h_k, F₂⁆ S_k h_k`
of the cover is the `fermionSign`-weighted image of the defect of the smaller torus at `k₁`. The
rows of a defect reach `r` beyond the cutoff; the deeper window keeps them on the image of the
chart (`exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero`). -/
theorem isWeightedImage_sum_perturbedParametrixDefect {s : Type*} [DecidableEq s] [Fintype s]
    {L ℓ₁ Jc sc : ℕ} [NeZero L] [NeZero ℓ₁] {r : ℕ} (hN : sc * K = N) (ha : L * ℓ₁ ∣ N)
    (hside : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (hwin : 3 * sc + 4 * r + 3 ≤ 4 * (L * ℓ₁ * Jc))
    {R₁ : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod (J * K)) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hr₁ : ∀ a d, F₁ a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r)
    (hr₂ : ∀ a d, F₂ a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r)
    (k₁ : Fin (n + 1) → ZMod K)
    (hR : ∀ k, siteProj J K k = k₁ → R₂ k = (gaugeDiag (n := n) (s := s)
        (fermionSignCircle ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
          R₁ k₁ * gaugeDiag (n := n) (s := s)
        (fermionSignCircle ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))
    (hF : ∀ k, siteProj J K k = k₁ → ∀ x z, x.1.1 ∈ chartWindow N (L * ℓ₁) Jc →
      z.1.1 ∈ chartWindow N (L * ℓ₁) Jc →
      (cosCubePartition sc k₁ (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁ x.1.1) ≠ 0 ∨
        cosCubePartition sc k₁ (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁ z.1.1) ≠ 0) →
      F₂ (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
          (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) =
        star (fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) :
            ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) x)
            (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) z) *
          fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k z.1.1)) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixDefect L ℓ₁ Jc sc R₂ F₂ k)
      (perturbedParametrixDefect L ℓ₁ Jc sc R₁ F₁ k₁) := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hN, h, zero_mul])
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
    hside.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  have hW : ∀ y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc),
      y ∈ chartWindow N (L * ℓ₁) Jc ↔ y ∈ chartWindow (J * N) (L * ℓ₁) Jc :=
    fun y ↦ mem_chartWindow_iff_of_le (n := n) (J := Jc) hside hJN y
  have hproj : ∀ k : Fin (n + 1) → ZMod (J * K),
      ∀ z : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s,
      chamberProj J N (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) =
        chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) z :=
    fun k z ↦ by simp only [chartIndex, chamberProj, siteProj_chartSite Jc sc hN ha]
  refine IsWeightedImage.sum_of_charts _
    (fun k ↦ cornerChart (s := s) (N := J * N) (L * ℓ₁) Jc sc k)
    (cornerChart (s := s) (N := N) (L * ℓ₁) Jc sc k₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk x a hx
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
    rw [hproj, (Finset.mem_filter.1 hk).2]
    exact chartPEquiv_apply_of_mem ((hW _).2 hxW)
  · intro k _ x i hx
    obtain ⟨hxW, -⟩ := chartPEquiv_eq_some_iff.1 hx
    exact ⟨_, chartPEquiv_apply_of_mem ((hW _).1 hxW)⟩
  · intro x a hx
    obtain ⟨hxW, hxa⟩ := chartPEquiv_eq_some_iff.1 hx
    simp only [chartIndex, chamberProj, Prod.mk.injEq] at hxa
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxa
    obtain ⟨k, hk, hkz⟩ := exists_siteProj_eq_chartSite_eq Jc sc hN ha k₁ x.1.1 h1.symm
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩,
      chartPEquiv_eq_some_iff.2 ⟨(hW _).1 hxW, ?_⟩⟩
    simp only [chartIndex, hkz, h2, h3, Prod.mk.eta]
  · intro k hk k' hk' x a hx hx'
    obtain ⟨-, hxa⟩ := chartPEquiv_eq_some_iff.1 hx
    obtain ⟨-, hxa'⟩ := chartPEquiv_eq_some_iff.1 hx'
    have h := congrArg (fun i ↦ i.1.1) (hxa.trans hxa'.symm)
    simp only [chartIndex] at h
    exact eq_of_chartSite_eq Jc sc hN ha
      (((Finset.mem_filter.1 hk).2).trans ((Finset.mem_filter.1 hk').2).symm) h
  · intro k _ a b h
    exact exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero L ℓ₁ Jc sc R₂ F₂ hsc hJN
      hwin hr₂ k h
  · intro i j h
    exact exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero L ℓ₁ Jc sc R₁ F₁ hsc hside
      hwin hr₁ k₁ h
  · intro k hk x y a b hx hy
    have hk' := (Finset.mem_filter.1 hk).2
    subst hk'
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
    obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hy
    rw [hproj, hproj, perturbedParametrixDefect_apply_eq_of_chart_gauge_of_cutoff hside hJN
      (fun ν ↦ chartResidue_siteProj hN ha k ν) fermionSignCircle (hR k rfl) (hF k rfl)
      ((hW _).2 hxW) ((hW _).2 hyW)]
    simp only [chartIndex, coe_fermionSignCircle, star_fermionSign]
    have key : ∀ u v P : ℂ, v * v = 1 → u * P * v * v = u * P := fun u v P hv ↦ by
      rw [mul_assoc (u * P), hv, mul_one]
    exact key _ _ _ (fermionSign_mul_self _)

end AbelianGauge.OddCover
