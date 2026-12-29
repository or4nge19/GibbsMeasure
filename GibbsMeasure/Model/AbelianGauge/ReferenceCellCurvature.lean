/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFluxSplit
public import GibbsMeasure.Model.AbelianGauge.ReferenceProductBound
public import GibbsMeasure.Model.AbelianGauge.ProbeCellSmooth
public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux
public import GibbsMeasure.Specification.RandomField.TorusCellCoboundary

/-!
# The curvature of the periodized cell sources and the norm of the field of the marks

QED3.tex 31a47c5 l.17242–17269 and the proof of prop:interacting-complement l.19157–19160,
l.19180–19190: on the torus `(ℤ/n)³` with `2L` reference cells of side `pη/2` in each direction
(`n = L p`), the curvature of the periodized source `â_c` of the copy of the placed probe in the
cell `c` is the periodized plaquette sample of its test two-form, and distinct cell curvatures
have disjoint plaquette supports. Hence for the field `∑_u x_u e⁻¹ â_{κ u}` of real marks the
squared curvature norm is `e⁻² v_η ∑_u x_u²` ("disjoint supports imply
`‖G_z‖² = v_η |z|₂² ≤ 1/4`"), and the same identity at the imaginary parts of complex marks gives
`|d Im a(t)|² = (v_η / e²) ∑_c (Im t_c)² ≤ 𝐃`.

* `coboundary_periodizedSource`: `d â = (f^η)_{[η]}` periodized, on the torus.
* `pairing_referenceCellSample_eq_zero`: distinct cell curvatures are orthogonal.
* `sum_sq_coboundary_sum_mul_periodizedSource`: `‖d (∑_u x_u e⁻¹ â_{κ u})‖² = e⁻² v_η ∑_u x_u²`.
* `norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource_le`: on `|x_u| < t_2`,
  `‖G‖² ≤ 1/4` and `‖G‖² ≤ 𝐃`.
* `sum_sq_coboundary_im_sum_mul_periodizedSource_le`: on `‖t_u‖ < t_2`, `|d Im a(t)|² ≤ 𝐃`.

## References

* QED3.tex 31a47c5 l.17128–17146, l.17242–17269, l.19055–19060, l.19157–19190.
-/

@[expose] public section

noncomputable section

open CubicalCochain
open scoped ContDiff

namespace AbelianGauge

/-- A wall layer of a continuous two-form is continuous. -/
theorem continuous_wallLayer {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) (n : ℕ) (η : ℝ) (c : Fin 3 → ℕ) (μ₀ : Fin 3) :
    ∀ μ ν, Continuous (wallLayer n η c μ₀ β μ ν) := by
  intro μ ν
  unfold wallLayer
  split_ifs
  · rw [translateForm_eq]
    exact (hβ μ ν).comp (continuous_sub_right _)
  · rw [reflectForm_eq]
    exact continuous_const.mul ((hβ μ ν).comp (contDiff_reflectPoint μ₀ _).continuous)

/-- The copy of a continuous placed probe in a reference cell is continuous. -/
theorem continuous_referenceCellForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) (p : ℕ) (η : ℝ) (v : ProbeSpace) (c : Fin 3 → ℕ) :
    ∀ μ ν, Continuous (referenceCellForm p η v β c μ ν) := by
  intro μ ν
  have h0 : ∀ μ ν, Continuous (translateForm v β μ ν) := fun μ ν ↦ by
    rw [translateForm_eq]
    exact (hβ μ ν).comp (continuous_sub_right _)
  exact continuous_wallLayer (continuous_wallLayer (continuous_wallLayer h0 p (η / 2) c 0)
    p (η / 2) c 1) p (η / 2) c 2 μ ν

/-- **The curvature of the periodized source** (QED3.tex 31a47c5 l.17144–17146 and
eq:cells-source-curvature, periodized): on the torus `∏ᵢ ℤ/mᵢ`, for a continuous two-form `g`
of bounded support, the coboundary of the periodized bond source is the periodized plaquette
sample of the test two-form, `d â = (f^η)_{[η]}`. -/
theorem coboundary_periodizedSource {m : Fin 3 → ℕ} {η : ℝ} (hη : 0 < η)
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hgc : ∀ μ ν, Continuous (g μ ν)) {z : ProbeSpace}
    {r : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) :
    coboundary (R := ℝ) (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (m i))) 1
        ⇑(periodizedSource m η g) = ⇑(periodizedSample m η (probeTest η g)) := by
  have h1 := finite_support_probeSource hg hη
  have hs : ∀ μ ν y, probeTest η g μ ν y ≠ 0 → ‖y - z‖ ≤ r + η := fun μ ν y hy ↦ by
    by_contra h
    exact hy (probeTest_eq_zero_of_far hg hη.le μ ν (lt_of_not_ge h))
  have h2 := finite_support_plaquetteSample hs hη
  have hc : coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1
      ⇑(Finsupp.ofSupportFinite _ h1) = plaquetteSample η (probeTest η g) := by
    rw [Finsupp.ofSupportFinite_coe]
    exact coboundary_probeSource hη.ne' hgc
  have h3 : (Function.support (coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1
      ⇑(Finsupp.ofSupportFinite _ h1))).Finite := by
    rw [hc]
    exact h2
  have h4 : Finsupp.ofSupportFinite _ h3 = Finsupp.ofSupportFinite _ h2 :=
    Finsupp.ext fun σ ↦ congrFun hc σ
  have hφ : ∀ (x : ProbeLattice) (i : Fin 3), cubicProjHom m (x + Pi.single i 1) =
      cubicProjHom m x + Pi.single i 1 := fun x i ↦ by
    rw [map_add, cubicProjHom_single]
  rw [periodizedSource, dite_eq_left h1, RandomField.coboundary_mapDomain_torusCell hφ _ h3, h4]
  exact congrArg DFunLike.coe (periodizedSample_eq h2).symm

/-- **Distinct reference cell curvatures are orthogonal** (QED3.tex 31a47c5 l.17242–17269,
"distinct cell curvatures also have disjoint plaquette supports", eq:cells-orthogonality): on the
torus `(ℤ/n)³`, `n = L p`, with `2L` cells of side `pη/2` in each direction, for a two-form `β`
supported in `‖y - z‖ ≤ r` whose support, placed at `v`, keeps the margin `r + 2η` inside
`[ℓ/8, 7ℓ/8]`, `ℓ = pη/2`, the periodized plaquette samples of its copies in two distinct cells
have pairing zero. -/
theorem pairing_referenceCellSample_eq_zero {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    {η : ℝ} (hη : 0 < η) {n p L : ℕ} (hn : n = L * p) (v : ProbeSpace)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + v) μ ∧
      (z + v) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L) (hcc : c ≠ c') :
    RandomField.pairing (referenceCellSample n p η v β c)
      ⇑(referenceCellSample n p η v β c') = 0 := by
  have hℓ : 0 < (p : ℝ) * (η / 2) := by
    have h0 := hadm 0
    nlinarith [h0.1, h0.2]
  have hs : ∀ d : Fin 3 → ℕ, ∀ μ ν y, probeTest η (referenceCellForm p η v β d) μ ν y ≠ 0 →
      ‖y - wallCentre p (η / 2) d (z + v)‖ ≤ r + η := fun d μ ν y hy ↦ by
    by_contra h
    exact hy (probeTest_eq_zero_of_far
      (wallForm_support (translateForm_support hsupp v) p (η / 2) d) hη.le μ ν (lt_of_not_ge h))
  have hfin := fun d ↦ finite_support_plaquetteSample_referenceCellForm hsupp p hη v d
  obtain ⟨μ, hμ⟩ : ∃ μ, c μ ≠ c' μ := by
    by_contra h
    push Not at h
    exact hcc (funext h)
  simp only [referenceCellSample]
  rw [periodizedSample_eq (hfin c), periodizedSample_eq (hfin c')]
  refine pairing_mapDomain_plaquetteSample_eq_zero (hs c) (hs c') hη ⟨μ, fun k ↦ ?_⟩
    (hfin c) (hfin c')
  have hx := wallCentre_mem_cell (z := z + v) (n := p) (η := η / 2) (r := r + 2 * η) c μ (hadm μ)
  have hy := wallCentre_mem_cell (z := z + v) (n := p) (η := η / 2) (r := r + 2 * η) c' μ
    (hadm μ)
  have hsep := le_abs_sub_sub_of_cells (hc μ) (hc' μ) hμ hx hy hℓ k
  have h2 : η * (n : ℝ) * k = 2 * L * (p * (η / 2)) * k := by
    rw [hn]
    push_cast
    ring
  change r + η + (r + η) + 2 * η < |wallCentre p (η / 2) c (z + v) μ -
    wallCentre p (η / 2) c' (z + v) μ - η * (n : ℝ) * k|
  rw [h2]
  linarith

/-- **The curvature norm of the field of the marks** (QED3.tex 31a47c5 l.19157–19160, "disjoint
supports imply `‖G_z‖² = v_η |z|₂²`", with l.17242–17269): on the torus `(ℤ/n)³`, `n = L p`,
`L ≥ 1`, for a smooth two-form `β` supported in `‖y - z‖ ≤ r`, placed on the mesh at `v = η w`
with the margin `r + 2η` inside `[ℓ/8, 7ℓ/8]`, `ℓ = pη/2`, and an injective labelling `κ` of a
finite mark type by cells `κ u ∈ {0, …, 2L - 1}³`: for all real `x` and `e`,
`∑_σ (d (∑_u x_u e⁻¹ â_{κ u}))(σ)² = e⁻² v_η ∑_u x_u²`, `â_c` the periodized source of the copy
in the cell `c` and `v_η` the lattice variance of `β`. -/
theorem sum_sq_coboundary_sum_mul_periodizedSource {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r)
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) {n p L : ℕ} [NeZero n]
    (hn : n = L * p) (hL : 0 < L) (w : ProbeLattice)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + latticePoint η w) μ ∧
      (z + latticePoint η w) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    {σ' : Type*} [Fintype σ'] {κ : σ' → Fin 3 → ℕ} (hκ : Function.Injective κ)
    (hκL : ∀ u μ, κ u μ < 2 * L) (e : ℝ) (x : σ' → ℝ) :
    ∑ σ, coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
        (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
          (referenceCellForm p η (latticePoint η w) β (κ u)) b)) σ ^ 2 =
      e⁻¹ ^ 2 * latticeVariance η β * ∑ u, x u ^ 2 := by
  classical
  have hcont := continuous_referenceCellForm (fun μ ν ↦ (hβ μ ν).continuous) p η
    (latticePoint η w)
  have hsuppc : ∀ d, ∀ μ ν y, referenceCellForm p η (latticePoint η w) β d μ ν y ≠ 0 →
      ‖y - wallCentre p (η / 2) d (z + latticePoint η w)‖ ≤ r :=
    fun d ↦ wallForm_support (translateForm_support hsupp _) p (η / 2) d
  have hd : ∀ u, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
      ⇑(periodizedSource (fun _ ↦ n) η (referenceCellForm p η (latticePoint η w) β (κ u))) =
      ⇑(referenceCellSample n p η (latticePoint η w) β (κ u)) := fun u ↦
    coboundary_periodizedSource hη (hcont (κ u)) (hsuppc (κ u))
  have hfun : (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η w) β (κ u)) b)) =
      ∑ u, (x u * e⁻¹) • ⇑(periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η (latticePoint η w) β (κ u))) := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun, map_sum]
  simp only [coboundary_smul, hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfit : 2 * (r + η + η) < η * (n : ℝ) := by
    have h0 := hadm 0
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hpp : η * p ≤ η * (L * p) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg p) hL1) hη.le
    rw [hn]
    push_cast
    nlinarith [h0.1, h0.2]
  have hP : ∀ u u', ∑ σ, referenceCellSample n p η (latticePoint η w) β (κ u) σ *
      referenceCellSample n p η (latticePoint η w) β (κ u') σ =
      if u = u' then latticeVariance η β else 0 := by
    intro u u'
    rw [← RandomField.pairing_eq_sum_mul]
    split_ifs with huu
    · rw [huu, pairing_self_eq_normSq, normSq_referenceCellSample hβ hsupp hη hfit p w (κ u')]
    · exact pairing_referenceCellSample_eq_zero hr hsupp hη hn _ hadm (hκL u) (hκL u')
        (hκ.ne huu)
  have key : ∀ σ, (∑ u, x u * e⁻¹ * referenceCellSample n p η (latticePoint η w) β (κ u) σ) ^ 2 =
      ∑ u, ∑ u', x u * e⁻¹ * (x u' * e⁻¹) *
        (referenceCellSample n p η (latticePoint η w) β (κ u) σ *
          referenceCellSample n p η (latticePoint η w) β (κ u') σ) := fun σ ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring
  simp only [key]
  rw [Finset.sum_comm]
  have h2 : ∀ u, ∑ σ, ∑ u', x u * e⁻¹ * (x u' * e⁻¹) *
      (referenceCellSample n p η (latticePoint η w) β (κ u) σ *
        referenceCellSample n p η (latticePoint η w) β (κ u') σ) =
      (x u * e⁻¹) ^ 2 * latticeVariance η β := fun u ↦ by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hP]
    rw [Finset.sum_eq_single u (fun u' _ hu' ↦ by rw [ite_eq_right (Ne.symm hu'), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ u) h), ite_eq_left rfl, sq]
  simp only [h2]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- **The relabelled curvature of the field of the marks** (QED3.tex 31a47c5 l.19157–19160):
under the hypotheses of `sum_sq_coboundary_sum_mul_periodizedSource`, the plaquette field
`G = d (∑_u x_u e⁻¹ â_{κ u})` read on the lattice plaquettes has `‖G‖² = e⁻² v_η ∑_u x_u²`. -/
theorem norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    {n p L : ℕ} [NeZero n] (hn : n = L * p) (hL : 0 < L) (w : ProbeLattice)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + latticePoint η w) μ ∧
      (z + latticePoint η w) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    {σ' : Type*} [Fintype σ'] {κ : σ' → Fin 3 → ℕ} (hκ : Function.Injective κ)
    (hκL : ∀ u μ, κ u μ < 2 * L) (e : ℝ) (x : σ' → ℝ) :
    ‖plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
        (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
          (referenceCellForm p η (latticePoint η w) β (κ u)) b))))‖ ^ 2 =
      e⁻¹ ^ 2 * latticeVariance η β * ∑ u, x u ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  exact sum_sq_coboundary_sum_mul_periodizedSource hβ hr hsupp hη hn hL w hadm hκ hκL e x

/-- **The curvature of the field of real marks on the polydisc** (QED3.tex 31a47c5
l.19157–19160: `‖G_z‖² = v_η |z|₂² ≤ 1/4`, and `≤ 𝐃` by `v_η ≤ 𝐃`, l.17255, used at
eq:interacting-real-complement l.19174–19175): under the hypotheses of
`sum_sq_coboundary_sum_mul_periodizedSource`, if `v_η ≤ 𝐃`, `e > 0` and
`t_2 ≤ e min {N_*^{-1/2}, (2 √(N_* 𝐃))⁻¹}` (in the squared form `N_* t_2² ≤ e²`,
`4 N_* 𝐃 t_2² ≤ e²`, which reads the reciprocal of zero as `+∞`, l.19063–19064;
`N_*` the number of marks), then at real marks with `|x_u| < t_2` the relabelled curvature
`G` of `∑_u x_u e⁻¹ â_{κ u}` has `‖G‖² ≤ 1/4` and `‖G‖² ≤ 𝐃`. -/
theorem norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource_le
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    {n p L : ℕ} [NeZero n] (hn : n = L * p) (hL : 0 < L) (w : ProbeLattice)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + latticePoint η w) μ ∧
      (z + latticePoint η w) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    {σ' : Type*} [Fintype σ'] {κ : σ' → Fin 3 → ℕ} (hκ : Function.Injective κ)
    (hκL : ∀ u μ, κ u μ < 2 * L) {e D t₂ : ℝ} (he : 0 < e) (hv : latticeVariance η β ≤ D)
    (htN : (Fintype.card σ' : ℝ) * t₂ ^ 2 ≤ e ^ 2)
    (htD : 4 * (Fintype.card σ' : ℝ) * D * t₂ ^ 2 ≤ e ^ 2) (x : σ' → ℝ)
    (hx : ∀ u, |x u| < t₂) :
    ‖plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
        (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
          (referenceCellForm p η (latticePoint η w) β (κ u)) b))))‖ ^ 2 ≤ 1 / 4 ∧
    ‖plaquetteRelabel 2 n (WithLp.toLp 2 (coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
        (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
          (referenceCellForm p η (latticePoint η w) β (κ u)) b))))‖ ^ 2 ≤ D := by
  rw [norm_sq_plaquetteRelabel_coboundary_sum_mul_periodizedSource hβ hr hsupp hη hn hL w hadm
    hκ hκL e x]
  have hv0 : 0 ≤ latticeVariance η β := latticeVariance_nonneg hη.le β
  have hA0 : 0 ≤ ∑ u, x u ^ 2 := Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  have hA : ∑ u, x u ^ 2 ≤ Fintype.card σ' * t₂ ^ 2 := by
    calc ∑ u, x u ^ 2 ≤ ∑ _u : σ', t₂ ^ 2 := Finset.sum_le_sum fun u _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx u).le 2
      _ = Fintype.card σ' * t₂ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : e⁻¹ ^ 2 * e ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ he.ne', one_pow]
  have hq0 : 0 ≤ e⁻¹ ^ 2 := sq_nonneg _
  have hD0 : 0 ≤ D := hv0.trans hv
  constructor
  · calc e⁻¹ ^ 2 * latticeVariance η β * ∑ u, x u ^ 2
        ≤ e⁻¹ ^ 2 * D * (Fintype.card σ' * t₂ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv hq0) hA hA0 (mul_nonneg hq0 hD0)
      _ = e⁻¹ ^ 2 * (4 * Fintype.card σ' * D * t₂ ^ 2) / 4 := by ring
      _ ≤ e⁻¹ ^ 2 * e ^ 2 / 4 := by gcongr
      _ = 1 / 4 := by rw [hq]
  · calc e⁻¹ ^ 2 * latticeVariance η β * ∑ u, x u ^ 2
        ≤ e⁻¹ ^ 2 * latticeVariance η β * (Fintype.card σ' * t₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg hq0 hv0)
      _ ≤ e⁻¹ ^ 2 * latticeVariance η β * e ^ 2 :=
          mul_le_mul_of_nonneg_left htN (mul_nonneg hq0 hv0)
      _ = latticeVariance η β := by rw [mul_right_comm, hq, one_mul]
      _ ≤ D := hv

/-- **The imaginary part of the field of complex marks** (QED3.tex 31a47c5 l.19180–19190: the
modulus bound `exp((v_η / 2e²) ∑_c (Im t_c)²)` "is at most `e^{𝐃/2}`" on `|t|_∞ ≤ t_2`): under
the hypotheses of `sum_sq_coboundary_sum_mul_periodizedSource`, if `v_η ≤ 𝐃`, `e > 0` and
`N_* t_2² ≤ e²` (`t_2 ≤ e N_*^{-1/2}`, l.19055), then at complex marks with `‖t_u‖ < t_2` the
curvature of the imaginary part of `∑_u t_u e⁻¹ â_{κ u}` has squared norm at most `𝐃`. -/
theorem sum_sq_coboundary_im_sum_mul_periodizedSource_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r)
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) {n p L : ℕ} [NeZero n]
    (hn : n = L * p) (hL : 0 < L) (w : ProbeLattice)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + latticePoint η w) μ ∧
      (z + latticePoint η w) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    {σ' : Type*} [Fintype σ'] {κ : σ' → Fin 3 → ℕ} (hκ : Function.Injective κ)
    (hκL : ∀ u μ, κ u μ < 2 * L) {e D t₂ : ℝ} (he : 0 < e) (hv : latticeVariance η β ≤ D)
    (htN : (Fintype.card σ' : ℝ) * t₂ ^ 2 ≤ e ^ 2) (ζ : σ' → ℂ) (hζ : ∀ u, ‖ζ u‖ < t₂) :
    ∑ σ, coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
        (fun b ↦ (∑ u, ζ u * ((e⁻¹ * periodizedSource (fun _ ↦ n) η
          (referenceCellForm p η (latticePoint η w) β (κ u)) b : ℝ) : ℂ)).im) σ ^ 2 ≤ D := by
  have him : (fun b ↦ (∑ u, ζ u * ((e⁻¹ * periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η w) β (κ u)) b : ℝ) : ℂ)).im) =
      fun b ↦ ∑ u, (ζ u).im * (e⁻¹ * periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η (latticePoint η w) β (κ u)) b) := by
    funext b
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Complex.im_mul_ofReal _ _
  rw [him, sum_sq_coboundary_sum_mul_periodizedSource hβ hr hsupp hη hn hL w hadm hκ hκL e]
  have hv0 : 0 ≤ latticeVariance η β := latticeVariance_nonneg hη.le β
  have hA : ∑ u, (ζ u).im ^ 2 ≤ Fintype.card σ' * t₂ ^ 2 := by
    calc ∑ u, (ζ u).im ^ 2 ≤ ∑ _u : σ', t₂ ^ 2 := Finset.sum_le_sum fun u _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hζ u).le) 2
      _ = Fintype.card σ' * t₂ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : e⁻¹ ^ 2 * e ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ he.ne', one_pow]
  calc e⁻¹ ^ 2 * latticeVariance η β * ∑ u, (ζ u).im ^ 2
      ≤ e⁻¹ ^ 2 * latticeVariance η β * (Fintype.card σ' * t₂ ^ 2) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (sq_nonneg _) hv0)
    _ ≤ e⁻¹ ^ 2 * latticeVariance η β * e ^ 2 :=
        mul_le_mul_of_nonneg_left htN (mul_nonneg (sq_nonneg _) hv0)
    _ = latticeVariance η β := by rw [mul_right_comm, hq, one_mul]
    _ ≤ D := hv

end AbelianGauge
