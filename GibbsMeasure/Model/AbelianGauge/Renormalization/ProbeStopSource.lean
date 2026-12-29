/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportBox
public import GibbsMeasure.Model.AbelianGauge.ProbeSampledPotential

/-!
# The two stop clauses at the carrier's probe

The two clauses of eq:interacting-external-probe-bound (QED3.tex 31a47c5 l.17253–17255) that
the stop-level probe gain takes as premises, `L^k |ĉ| ≤ C_β / e` and `L^{2k} G ≤ C_β / e` for a
bound `G` of the first differences of `ĉ`, at the carrier's stop probe
`ĉ = e⁻¹ L^{-k/2} S`, `S` the periodized bond source `periodizedSource` of a smooth two-form `β`
supported in a sup-norm cube (the print's `W_ν(x) = √η g_ν(ηx + ηe_ν/2)` of l.17187 at `η' = η`,
`r' = 1`, periodized on `C(n_*)`, l.17146–17147, read at the stop scale: `G_ν(c) = L^{k/2} W_ν(x)`
at `c = x η / a_*`, `a_* = η L^k`, l.17186 and l.17223–17228), with the printed
`C_β = 2 √h (1 + h + 3h²) |β|_{C³}` (eq:interacting-uniform-probe-constants, l.17194).

WEAKER than the print, said first: ONE copy (the first cell, no wall map; the cell copies
`ĉ_c` and the marks `t_c` of l.17143–17152 are not used, nor the identification of the stop probe
of the probe gain with a cell copy); the two clauses separately (the print bounds the sum of the
three norms of `|a(t)|_ext`), and the Hölder part of the external norm is not used; the first
differences carry `6 B η^{3/2}` where the print has `2 a_s^{3/2} |β|_{C²}` after rescaling
(l.17205–17207): the carrier's Lipschitz bound of the probe potential is in the sup norm
(`abs_probePotential_sub_le`, three directions), and `6 a^{3/2} ≤ 2 √h (1 + h + 3h²)` still holds
at `a ≤ h`; one bound `B` serves the first and the second partial derivatives of `β` (the print's
`|β|_{C¹} ≤ |β|_{C²} ≤ |β|_{C³}`); the separation of the periodic copies is the hypothesis
`2 (r + 5η/2) < n η` (the print derives it from the placement condition of l.17135–17138 and
`ℓ_* - 3ℓ_*/(8L) > 1 + 2η_*`, l.17232–17234).

* `abs_probePotential_le`, `abs_probeSource_le`: `|a'_{η,ν}| ≤ 2 B` and `|â| ≤ 2 B √η`
  (l.17205: `|D^0 g_ν|_∞ ≤ 2 |β|_{C¹}`).
* `abs_probeSource_link_add_single_sub_le`: the first differences of the covering source are at
  most `6 B η √η`.
* `eq_of_torusCell_eq_of_norm_le`, `periodizedSource_torusCell_eq`: two bonds within `R` of `z`
  with one torus image are equal when `2R < nη`, and then the periodized source at the image of
  a bond within `R` is the covering source at that bond (one copy, l.17232–17240).
* `abs_periodizedSource_le`, `abs_periodizedSource_link_add_single_sub_le`: the sup bound and the
  first-difference bound pass to the periodized source.
* `two_mul_sqrt_mul_le_probeConst`: the printed `C_β` dominates `2 √a B` and `6 B a √a` at `a ≤ h`.
* `stopClauses_mul_periodizedSource`: the two stop clauses at `ĉ = e⁻¹ L^{-k/2} S`, in the premise
  form of `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop`, with the printed
  `C_β`.
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain LatticeGauge LatticeGauge.Abelian
open scoped ContDiff

namespace AbelianGauge

section StopSource

/-- **The probe potential is bounded by twice the first-derivative bound** (QED3.tex 31a47c5
l.17205, `|D^0 g_ν|_∞ ≤ 2 |β|_{C¹}` before averaging): `|a'_{η,ν}| ≤ 2 B` if `|∂_a β_{μν}| ≤ B`. -/
theorem abs_probePotential_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Differentiable ℝ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) (ν : Fin 3) (y : ProbeSpace) :
    |probePotential η β ν y| ≤ 2 * B := by
  unfold probePotential
  rw [abs_neg]
  calc |∑ μ ∈ univ.filter (· ≠ ν), centeredDiff η μ (β μ ν) y|
      ≤ ∑ μ ∈ univ.filter (· ≠ ν), |centeredDiff η μ (β μ ν) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _μ ∈ univ.filter (· ≠ ν), B := Finset.sum_le_sum fun μ _ ↦
        abs_centeredDiff_le (hβ μ ν) hη (fun w ↦ hB μ μ ν w) y
    _ = 2 * B := by rw [Finset.sum_const, card_filter_ne_fin_three, nsmul_eq_mul]; norm_num

/-- **The covering probe source is bounded** (QED3.tex 31a47c5 l.17203–17205, cube averaging has
norm one): `|â(b)| ≤ 2 B √η` on every bond if `|∂_a β_{μν}| ≤ B`. -/
theorem abs_probeSource_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Differentiable ℝ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) (b : CubicalCell ProbeLattice (Fin 3) 1) :
    |probeSource η β b| ≤ √η * (2 * B) := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b
  rw [probeSource_link, abs_mul, abs_of_nonneg (Real.sqrt_nonneg η)]
  exact mul_le_mul_of_nonneg_left (abs_cubeAverage_le hη (abs_probePotential_le hβ hη hB ν) _)
    (Real.sqrt_nonneg η)

/-- **The first differences of the covering probe source** (QED3.tex 31a47c5 l.17205–17207, the
first-difference norm of `G` before rescaling): `|â(x + e_{ν'}, ν) - â(x, ν)| ≤ 6 B η √η` if the
second partial derivatives of `β` are bounded by `B` (sup-norm Lipschitz bound `6B` of the probe
potential, `abs_probePotential_sub_le`; the print has `2 |β|_{C²}` per coordinate). -/
theorem abs_probeSource_link_add_single_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) (x : ProbeLattice)
    (ν' ν : Fin 3) :
    |probeSource η β (CubicalCell.linkEquiv (x + Pi.single ν' 1, ν)) -
        probeSource η β (CubicalCell.linkEquiv (x, ν))| ≤ √η * (6 * B * η) := by
  have hc : Continuous (probePotential η β ν) :=
    continuous_probePotential η (fun μ ν ↦ (hβ μ ν).continuous) ν
  have h₁ : Continuous fun w ↦ probePotential η β ν (w + η • unitVec ν') :=
    hc.comp (continuous_id.add continuous_const)
  have e1 : probeSource η β (CubicalCell.linkEquiv (x + Pi.single ν' 1, ν)) =
      √η * cubeAverage η (fun w ↦ probePotential η β ν (w + η • unitVec ν'))
        (latticePoint η x + (η / 2) • unitVec ν) := by
    rw [probeSource_link, cubeAverage_comp_add, latticePoint_add_single]
    congr 2
    abel
  rw [e1, probeSource_link, ← mul_sub, ← cubeAverage_sub h₁ hc, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg η)]
  refine mul_le_mul_of_nonneg_left (abs_cubeAverage_le hη (fun w ↦ ?_) _) (Real.sqrt_nonneg η)
  have h := abs_probePotential_sub_le hβ hη hB ν (w + η • unitVec ν') w
  rwa [add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
    abs_of_pos hη] at h

/-- **Two bonds near the support with one torus image are equal** (QED3.tex 31a47c5
l.17232–17234, distinct periodic copies are far apart): on `(ℤ/n)³`, bonds whose base sites lie
within `R` of `z` (physical sup norm) and have the same image are equal when `2R < n η`. -/
theorem eq_of_torusCell_eq_of_norm_le {n : ℕ} {η : ℝ} (hη : 0 < η) {z : ProbeSpace} {R : ℝ}
    (hsep : 2 * R < n * η) {b₁ b₂ : CubicalCell ProbeLattice (Fin 3) 1}
    (hb₁ : ‖latticePoint η b₁.site - z‖ ≤ R) (hb₂ : ‖latticePoint η b₂.site - z‖ ≤ R)
    (h : RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 b₁ =
      RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 b₂) : b₁ = b₂ := by
  obtain ⟨⟨x₁, μ₁⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b₁
  obtain ⟨⟨x₂, μ₂⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b₂
  have hcell : ∀ (x : ProbeLattice) (μ : Fin 3),
      RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (CubicalCell.linkEquiv (x, μ)) =
        CubicalCell.linkEquiv (cubicProjHom (fun _ : Fin 3 ↦ n) x, μ) := fun _ _ ↦ rfl
  have hsite : ∀ (x : ProbeLattice) (μ : Fin 3), (CubicalCell.linkEquiv (x, μ)).site = x := by
    intro x μ
    simp [CubicalCell.linkEquiv]
  rw [hcell, hcell] at h
  have h' := CubicalCell.linkEquiv.injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hx, rfl⟩ := h'
  rw [hsite] at hb₁ hb₂
  have hx' : x₁ = x₂ := by
    funext i
    have hi : ((x₁ i : ℤ) : ZMod n) = ((x₂ i : ℤ) : ZMod n) := congrFun hx i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
    have h1 : |η * x₁ i - z i| ≤ R := (norm_le_pi_norm (latticePoint η x₁ - z) i).trans hb₁
    have h2 : |η * x₂ i - z i| ≤ R := (norm_le_pi_norm (latticePoint η x₂ - z) i).trans hb₂
    have h3 : |η * x₂ i - η * x₁ i| < n * η := by
      have := abs_sub_le (η * x₂ i) (z i) (η * x₁ i)
      rw [abs_sub_comm (z i) (η * x₁ i)] at this
      linarith
    have e : η * |((x₂ i : ℤ) : ℝ) - x₁ i| = |η * x₂ i - η * x₁ i| := by
      rw [← mul_sub, abs_mul, abs_of_pos hη]
    have h4 : η * |((x₂ i : ℤ) : ℝ) - x₁ i| < η * n := by
      rw [e]
      linarith
    have h5 : |((x₂ i : ℤ) : ℝ) - x₁ i| < n := lt_of_mul_lt_mul_left h4 hη.le
    have h6 : |x₂ i - x₁ i| < (n : ℤ) := by exact_mod_cast h5
    have := Int.eq_zero_of_abs_lt_dvd hi h6
    omega
  rw [hx']

/-- **One copy at a bond near the support** (QED3.tex 31a47c5 l.17232–17240, "it involves at
most one periodic copy"): if the covering source vanishes off the bonds based within `R` of `z`
and `2R < nη`, then at the torus image of a bond based within `R` of `z` the periodized source is
the covering source. -/
theorem periodizedSource_torusCell_eq {n : ℕ} {η : ℝ} (hη : 0 < η)
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {R : ℝ}
    (hfin : (Function.support (probeSource η g)).Finite)
    (hsupp : ∀ b : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g b ≠ 0 →
      ‖latticePoint η b.site - z‖ ≤ R)
    (hsep : 2 * R < n * η) {b : CubicalCell ProbeLattice (Fin 3) 1}
    (hb : ‖latticePoint η b.site - z‖ ≤ R) :
    periodizedSource (fun _ ↦ n) η g
        (RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 b) = probeSource η g b := by
  classical
  have hS : ((Finsupp.ofSupportFinite _ hfin).support :
      Set (CubicalCell ProbeLattice (Fin 3) 1)) ⊆ {b' | ‖latticePoint η b'.site - z‖ ≤ R} := by
    intro b' hb'
    exact hsupp b' (by
      simpa only [Finsupp.ofSupportFinite_coe] using
        Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hb'))
  have hinj : Set.InjOn (RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1)
      {b' | ‖latticePoint η b'.site - z‖ ≤ R} :=
    fun b₁ hb₁ b₂ hb₂ h12 ↦ eq_of_torusCell_eq_of_norm_le hη hsep hb₁ hb₂ h12
  rw [periodizedSource, dite_eq_left hfin, Finsupp.mapDomain_apply' _ _ hS hinj hb]
  simp only [Finsupp.ofSupportFinite_coe]

/-- **The sup bound passes to the periodized source** (QED3.tex 31a47c5 l.17232–17240): if the
covering source vanishes off the bonds based within `R` of `z`, `2R < nη`, and `|â| ≤ S`, then
`|S_per| ≤ S` on every bond of `(ℤ/n)³`. -/
theorem abs_periodizedSource_le {n : ℕ} {η : ℝ} (hη : 0 < η)
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {R S : ℝ}
    (hfin : (Function.support (probeSource η g)).Finite)
    (hsupp : ∀ b : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g b ≠ 0 →
      ‖latticePoint η b.site - z‖ ≤ R)
    (hsep : 2 * R < n * η) (hS : ∀ b, |probeSource η g b| ≤ S)
    (b : CubicalCell (Fin 3 → ZMod n) (Fin 3) 1) :
    |periodizedSource (fun _ ↦ n) η g b| ≤ S := by
  by_cases h0 : periodizedSource (fun _ ↦ n) η g b = 0
  · rw [h0, abs_zero]
    exact (abs_nonneg _).trans (hS (CubicalCell.linkEquiv (0, 0)))
  · obtain ⟨a, ha, rfl⟩ := exists_probeSource_ne_zero_of_periodizedSource_ne_zero h0
    rw [periodizedSource_torusCell_eq hη hfin hsupp hsep (hsupp a ha)]
    exact hS a

/-- **The first-difference bound passes to the periodized source** (QED3.tex 31a47c5
l.17235–17240, "each of the three norms compares bonds whose endpoints are at distance at most
`1 + 2η_*`, so it involves at most one periodic copy"): if the covering source vanishes off the
bonds based within `R` of `z`, `2(R + η) < nη`, and its first differences are at most `G`, then
`|S_per(x + e_ν, μ) - S_per(x, μ)| ≤ G` on `(ℤ/n)³`. -/
theorem abs_periodizedSource_link_add_single_sub_le {n : ℕ} {η : ℝ} (hη : 0 < η)
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {R G : ℝ}
    (hfin : (Function.support (probeSource η g)).Finite)
    (hsupp : ∀ b : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g b ≠ 0 →
      ‖latticePoint η b.site - z‖ ≤ R)
    (hsep : 2 * (R + η) < n * η)
    (hG : ∀ (y : ProbeLattice) (μ ν : Fin 3),
      |probeSource η g (CubicalCell.linkEquiv (y + Pi.single ν 1, μ)) -
        probeSource η g (CubicalCell.linkEquiv (y, μ))| ≤ G)
    (x : Fin 3 → ZMod n) (μ ν : Fin 3) :
    |periodizedSource (fun _ ↦ n) η g (CubicalCell.linkEquiv (x + Pi.single ν 1, μ)) -
        periodizedSource (fun _ ↦ n) η g (CubicalCell.linkEquiv (x, μ))| ≤ G := by
  have hR : ∀ b : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g b ≠ 0 →
      ‖latticePoint η b.site - z‖ ≤ R + η := fun b hb ↦ (hsupp b hb).trans (by linarith)
  have hcell : ∀ (y : ProbeLattice) (μ : Fin 3),
      RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (CubicalCell.linkEquiv (y, μ)) =
        CubicalCell.linkEquiv (cubicProjHom (fun _ : Fin 3 ↦ n) y, μ) := fun _ _ ↦ rfl
  have hsite : ∀ (y : ProbeLattice) (μ : Fin 3), (CubicalCell.linkEquiv (y, μ)).site = y := by
    intro y μ
    simp [CubicalCell.linkEquiv]
  have hproj : ∀ y : ProbeLattice, cubicProjHom (fun _ : Fin 3 ↦ n) (y + Pi.single ν 1) =
      cubicProjHom (fun _ : Fin 3 ↦ n) y + Pi.single ν 1 := fun y ↦ by
    rw [map_add, cubicProjHom_single]
  have hn : ‖η • unitVec ν‖ = η := by
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_pos hη]
  have hup : ∀ y : ProbeLattice,
      ‖latticePoint η (y + Pi.single ν 1) - z‖ ≤ ‖latticePoint η y - z‖ + η := fun y ↦ by
    rw [latticePoint_add_single]
    calc ‖latticePoint η y + η • unitVec ν - z‖ = ‖(latticePoint η y - z) + η • unitVec ν‖ := by
          congr 1
          abel
      _ ≤ ‖latticePoint η y - z‖ + ‖η • unitVec ν‖ := norm_add_le _ _
      _ = ‖latticePoint η y - z‖ + η := by rw [hn]
  have hdown : ∀ y : ProbeLattice,
      ‖latticePoint η y - z‖ ≤ ‖latticePoint η (y + Pi.single ν 1) - z‖ + η := fun y ↦ by
    rw [latticePoint_add_single]
    calc ‖latticePoint η y - z‖ = ‖(latticePoint η y + η • unitVec ν - z) - η • unitVec ν‖ := by
          congr 1
          abel
      _ ≤ ‖latticePoint η y + η • unitVec ν - z‖ + ‖η • unitVec ν‖ := norm_sub_le _ _
      _ = ‖latticePoint η y + η • unitVec ν - z‖ + η := by rw [hn]
  have key : ∀ y : ProbeLattice, ‖latticePoint η y - z‖ ≤ R + η →
      periodizedSource (fun _ ↦ n) η g
          (CubicalCell.linkEquiv (cubicProjHom (fun _ : Fin 3 ↦ n) y, μ)) =
        probeSource η g (CubicalCell.linkEquiv (y, μ)) := fun y hy ↦ by
    rw [← hcell]
    exact periodizedSource_torusCell_eq hη hfin hR hsep (by rw [hsite]; exact hy)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 μ ν)
  by_cases h0 : periodizedSource (fun _ ↦ n) η g (CubicalCell.linkEquiv (x, μ)) = 0
  · by_cases h1 : periodizedSource (fun _ ↦ n) η g
        (CubicalCell.linkEquiv (x + Pi.single ν 1, μ)) = 0
    · rw [h0, h1, sub_zero, abs_zero]
      exact hG0
    · obtain ⟨b, hb, hbx⟩ := exists_probeSource_ne_zero_of_periodizedSource_ne_zero h1
      obtain ⟨⟨y, μ'⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b
      rw [hcell] at hbx
      have h' := CubicalCell.linkEquiv.injective hbx
      simp only [Prod.mk.injEq] at h'
      obtain ⟨hy, rfl⟩ := h'
      have hyR : ‖latticePoint η y - z‖ ≤ R := by
        have := hsupp _ hb
        rwa [hsite] at this
      obtain ⟨y₀, rfl⟩ : ∃ y₀ : ProbeLattice, y = y₀ + Pi.single ν 1 :=
        ⟨y - Pi.single ν 1, (sub_add_cancel _ _).symm⟩
      rw [hproj] at hy
      have hx₀ : cubicProjHom (fun _ : Fin 3 ↦ n) y₀ = x := add_right_cancel hy
      rw [← hx₀, ← hproj, key (y₀ + Pi.single ν 1) (hyR.trans (by linarith)),
        key y₀ ((hdown y₀).trans (by linarith))]
      exact hG y₀ μ' ν
  · obtain ⟨b, hb, hbx⟩ := exists_probeSource_ne_zero_of_periodizedSource_ne_zero h0
    obtain ⟨⟨y, μ'⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b
    rw [hcell] at hbx
    have h' := CubicalCell.linkEquiv.injective hbx
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hy, rfl⟩ := h'
    have hyR : ‖latticePoint η y - z‖ ≤ R := by
      have := hsupp _ hb
      rwa [hsite] at this
    rw [← hy, ← hproj, key (y + Pi.single ν 1) ((hup y).trans (by linarith)),
      key y (hyR.trans (by linarith))]
    exact hG y μ' ν

/-- **The printed `C_β` dominates the two rescaled bounds** (QED3.tex 31a47c5 l.17194 and
l.17205–17212): `2 √a B ≤ C_β` and `6 B a √a ≤ C_β` for `C_β = 2 √h (1 + h + 3h²) B`, `0 ≤ a ≤ h`,
`B ≥ 0` (the second from `3h ≤ 1 + h + 3h²`). -/
theorem two_mul_sqrt_mul_le_probeConst {a h B : ℝ} (ha : 0 ≤ a) (hah : a ≤ h) (hB : 0 ≤ B) :
    2 * √a * B ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B ∧
      6 * B * a * √a ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B := by
  have hsq : √a ≤ √h := Real.sqrt_le_sqrt hah
  have hh : 0 ≤ h := ha.trans hah
  have hs0 : 0 ≤ √a := Real.sqrt_nonneg a
  have hsh : 0 ≤ √h := Real.sqrt_nonneg h
  have hp3 : 3 * h ≤ 1 + h + 3 * h ^ 2 := by nlinarith [sq_nonneg (3 * h - 1)]
  have hp1 : 1 ≤ 1 + h + 3 * h ^ 2 := by nlinarith
  constructor
  · calc 2 * √a * B ≤ 2 * √h * 1 * B := by nlinarith
      _ ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B := by
          have := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ 2 * √h)
          nlinarith
  · have h1 : a * √a ≤ h * √h := mul_le_mul hah hsq hs0 hh
    calc 6 * B * a * √a = 2 * (3 * B) * (a * √a) := by ring
      _ ≤ 2 * (3 * B) * (h * √h) := by nlinarith
      _ = 2 * √h * (3 * h) * B := by ring
      _ ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B := by
          have := mul_le_mul_of_nonneg_left hp3 (by positivity : (0 : ℝ) ≤ 2 * √h)
          nlinarith

/-- **The two stop clauses at the carrier's stop probe** (QED3.tex 31a47c5 l.17253–17255 with
l.17186–17212 and l.17223–17240), in the premise form of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop`. WEAKER than the print,
said first: one copy (the first cell), the clauses separately, `6 B` for `2 |β|_{C²}`, one bound
`B` of the first and second partial derivatives, and the separation `2 (r + 5η/2) < n η` as a
hypothesis (module docstring). For a smooth two-form `β` supported in `‖y - z‖ ≤ r` with
`|∂_a β_{μν}| ≤ B` and `|∂_a ∂_b β_{μν}| ≤ B` (`B > 0`), on `(ℤ/n)³` at the scale `N = L^k`
with `a_* = η N ≤ h`, the stop probe `ĉ(l) = e⁻¹ N^{-1/2} S(l)` (`S` the periodized source,
read on links) obeys, with `G = e⁻¹ N^{-1/2} · 6 B η √η > 0` and the printed
`C_β = 2 √h (1 + h + 3h²) B`: `|ĉ(x + e_ν, μ) - ĉ(x, μ)| ≤ G`, `N² G ≤ C_β / e` and
`N |ĉ| ≤ C_β / e` on every link. -/
theorem stopClauses_mul_periodizedSource {n N : ℕ} {η e B r h : ℝ} (hη : 0 < η) (he : 0 < e)
    (hN : 0 < N) (hB : 0 < B) {g : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hg : ∀ μ ν, ContDiff ℝ ∞ (g μ ν)) {z : ProbeSpace}
    (hgz : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (g μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (g μ ν)) y| ≤ B)
    (hsep : 2 * (r + 3 * η / 2 + η) < n * η) (hah : η * N ≤ h)
    (ĉ : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η g (LatticeLink.equivCubicalCell l)) :
    (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
      |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ∧
    0 < e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)) ∧
    (N : ℝ) ^ 2 * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ≤
      2 * √h * (1 + h + 3 * h ^ 2) * B / e ∧
    ∀ l, (N : ℝ) * |ĉ l| ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := by
  have hfin := finite_support_probeSource hgz hη
  have hsupp : ∀ b : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g b ≠ 0 →
      ‖latticePoint η b.site - z‖ ≤ r + 3 * η / 2 :=
    fun b hb ↦ norm_latticePoint_sub_le_of_probeSource_ne_zero hgz hη.le hb
  have hgd : ∀ μ ν, Differentiable ℝ (g μ ν) := fun μ ν ↦ (hg μ ν).differentiable (by simp)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨s, hs⟩ : ∃ s : ℝ, √(N : ℝ) = s := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hN0
  have hNs : (N : ℝ) = s * s := by rw [← hs, Real.mul_self_sqrt hN0.le]
  have hκ : 0 < e⁻¹ * s⁻¹ := mul_pos (inv_pos.2 he) (inv_pos.2 hs0)
  have hsqrt : √(η * N) = √η * s := by rw [Real.sqrt_mul hη.le, hs]
  obtain ⟨hc1, hc2⟩ := two_mul_sqrt_mul_le_probeConst (mul_nonneg hη.le hN0.le) hah hB.le
  rw [hsqrt] at hc1 hc2
  rw [hNs] at hc2
  have hdiv : ∀ c : ℝ, c ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B →
      e⁻¹ * c ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := fun c hc ↦ by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hc (inv_nonneg.2 he.le)
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  rw [hs]
  refine ⟨fun μ ν x ↦ ?_,
    mul_pos hκ (mul_pos (Real.sqrt_pos.2 hη) (mul_pos (mul_pos (by norm_num) hB) hη)), ?_,
    fun l ↦ ?_⟩
  · rw [hĉ, hĉ, hs, ← mul_sub, abs_mul, abs_of_pos hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    simp only [LatticeLink.equivCubicalCell_apply]
    exact abs_periodizedSource_link_add_single_sub_le hη hfin hsupp (by linarith)
      (fun y μ ν ↦ abs_probeSource_link_add_single_sub_le hg hη hB₂ y ν μ) x μ ν
  · rw [hNs]
    calc (s * s) ^ 2 * (e⁻¹ * s⁻¹ * (√η * (6 * B * η))) =
          e⁻¹ * (6 * B * (η * (s * s)) * (√η * s)) * (s * s⁻¹) := by ring
      _ = e⁻¹ * (6 * B * (η * (s * s)) * (√η * s)) := by rw [hss, mul_one]
      _ ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := hdiv _ hc2
  · have hS := abs_periodizedSource_le hη hfin hsupp (by linarith)
      (abs_probeSource_le hgd hη hB₁) (LatticeLink.equivCubicalCell l)
    rw [hĉ, hs, abs_mul, abs_of_pos hκ, hNs]
    calc s * s * (e⁻¹ * s⁻¹ *
          |periodizedSource (fun _ ↦ n) η g (LatticeLink.equivCubicalCell l)|) ≤
          s * s * (e⁻¹ * s⁻¹ * (√η * (2 * B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hκ.le)
          (mul_nonneg hs0.le hs0.le)
      _ = e⁻¹ * (2 * (√η * s) * B) * (s * s⁻¹) := by ring
      _ = e⁻¹ * (2 * (√η * s) * B) := by rw [hss, mul_one]
      _ ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := hdiv _ hc1

end StopSource

end AbelianGauge
