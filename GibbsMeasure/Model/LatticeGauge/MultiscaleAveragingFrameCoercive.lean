/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageCoarse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoerciveBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorDecay
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageCellSumComparison

/-!
# Coercivity of the `1`-form operator at the kernel of a uniformly averaging frame

NO PRINTED COUNTERPART: T. Bałaban, CMP 99 (1985), 389, Theorem 3.11, p. 416, states that `Δ_a`
and `G` are positive definite, without a constant. Here the lower bound is quantitative, by the
carrier's route (the coercivity of the gauge-fixed form,
`sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum`), for the averaging `Q'` the kernel
`cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)` of every uniformly averaging
frame family `Φ` (`IsUniformAveragingFrame`; the leaf's frame is that of
the tower `finestAverageTower L 𝓜`, the (0.4) frame `contourFrame` another instance). AGAINST THE
PRINT'S SETTING, FIRST: the print's operator is on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, here
the first domain is the torus; the line sums are the covariant model of (3.16), p. 393
(`levelLineSumMatrix`), ANOTHER OBJECT than the print's `Q_j(U)` of (3.15); the hypothesis on the
background is the plaquettes only, weaker than (3.35); the volume hypothesis `4 L^k ≤ L^K N`.
The first three theorems below read only the frame's conjunct `IsAveragingKernel` (the kernel
within `C₀ ε` of the axial cell sum), the averaging of the cells at every coupling following from
it; the fourth, `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette`,
also reads the conjunct `IsCellAverage` (through
`IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`).

* `IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le`:
  at every coupling `b > 0` the kernel is an averaging of the cells and `Q' G'² Q'*` is invertible
  with the weighted bound of its inverse (CMP 99 Theorem 3.2 in `L²`), constants first;
* `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed`: the coercivity of the gauge-fixed
  form with the Landau projection of the kernel (the slice of the covariant cell sum moved to the
  kernel of the frame and absorbed, `sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum`);
* `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`: the lower bound
  `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩` of the `1`-form operator with the kernel of the frame (the premise
  `K₃` of `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le`);
* `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette`: that reduction with
  its premise discharged: `G⁻¹ + E` invertible with the background Green decay
  `2 K₃ e^{2 d t} e^{-t D}`, every constant chosen before the volume, the field and `E`.
-/

@[expose] public section

open Real Finset Matrix

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The kernel of a uniformly averaging frame family at every coupling: an averaging of the
cells, and the weighted bound of `(Q' G'² Q'*)⁻¹`** (CMP 99 (1985), 389, Theorem 3.2 in `L²`, at the
kernel of the frame; the abstract form of
`Multiscale.exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map`,
whose kernel is that of the frame `contourFrame`; AGAINST THE PRINT'S SETTING, FIRST: the Dirichlet
set `S` is any union of cells, the plaquettes only, weaker than (3.35)): if `Φ` is uniformly
averaging at `(M₀, a, γ, ε₁, ϱ, C₀)` with `ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, then
for `L ≥ 2` and every coupling `b > 0` there are `γ_b > 0`, `C_K ≥ 0`, a separation `ϱ₀` and
`ε₂ > 0`, chosen before the volume, the depth, the domains, the contour family, the field and `S`,
such that at every field with `‖φ U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₂`: the kernel is an averaging
kernel within `C₀ ε` of the axial cell sum of `ρ ∘ φ ∘ U`, its cell matrix is an averaging of the
cells at `(b, γ_b)`, and on every union `S` of cells `Q' G'² Q'*` (at the coupling `b`) is
invertible with `∑ ℓ^{d+4} ‖(Q' G'² Q'*)⁻¹ f‖² ≤ C_K ∑ ‖f‖² / ℓ^{d+4}`. Only the conjunct
`IsAveragingKernel` of the frame is read: the averaging of the cells at `b` is
`IsAveragingKernel.isCellAverage`, the lower bound of `Q' G' Q'*`
`sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel`, the weighted bound
`exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le_of_lower`. -/
theorem IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [Nonempty κ] (hL : 2 ≤ L) {b : ℝ} (hb : 0 < b) :
    ∃ γb CK ϱ₀ ε₂ : ℝ, 0 < γb ∧ 0 ≤ CK ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
          (C₀ * ε) ∧
        IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b γb ∧
        ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
        IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b) ∧
        ∀ f : CornerIndex L k Ω S κ → ℂ,
          ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
              ‖((cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  classical
  -- a cell constant `εc ≤ 1` with a positive cell bound at the coupling `b`
  obtain ⟨εc, hεc0, hεc1, hεcs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) b := by
    have hm : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) b := lt_min (by positivity) hb
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt hm (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) b εc := cellBound_half_pos hεcs
  have hγb : 0 < cellBound (Fintype.card ι) (1 / 2) b εc / 4 := by positivity
  obtain ⟨CK, ϱ₂, hCK, -, H2⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le_of_lower (ι := ι) (κ := κ)
      (by omega : 1 ≤ L) hb hγb (4 + b)
  -- the smallness of the distance `C₀ ε` of the kernel to the axial cell sum
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ,
      s = min (1 / 16) (cellBound (Fintype.card ι) (1 / 2) b εc / (4 * b)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hsdef]
    exact lt_min (by norm_num) (by positivity)
  have hs16 : s ≤ 1 / 16 := by
    rw [hsdef]
    exact min_le_left _ _
  have hsb : b * s ≤ cellBound (Fintype.card ι) (1 / 2) b εc / 4 := by
    have h := min_le_right (1 / 16 : ℝ) (cellBound (Fintype.card ι) (1 / 2) b εc / (4 * b))
    rw [← hsdef] at h
    calc b * s ≤ b * (cellBound (Fintype.card ι) (1 / 2) b εc / (4 * b)) :=
          mul_le_mul_of_nonneg_left h hb.le
      _ = cellBound (Fintype.card ι) (1 / 2) b εc / 4 := by field_simp
  refine ⟨cellBound (Fintype.card ι) (1 / 2) b εc / 4, CK, max ϱ ϱ₂,
    min ε₁ (min (εc / (Cρ + 1)) (s / (C₀ + 1))), hγb, hCK,
    lt_min hε₁ (lt_min (by positivity) (by positivity)),
    fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₂ hU ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max ϱ ϱ₂) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  obtain ⟨hM, -⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' (le_max_left _ _)) o ho ho' F hF U ε hε
    (hε₂.trans (min_le_left _ _)) hU
  have hρε : Cρ * ε ≤ εc := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1
      (hε₂.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [hh, hε]
  have hδ : C₀ * ε ≤ s := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < C₀ + 1)).1
      (hε₂.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh, hε]
  have hδ₀ : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε
  have hδ16 : C₀ * ε ≤ 1 / 16 := hδ.trans hs16
  -- the plaquettes of the represented field, on the cells
  have hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hcellc : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ εc / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦
      (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox hgeom hV hc hp).trans
        (div_le_div_of_nonneg_right hρε (sq_nonneg _))
  have hcorner : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ 1 / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦ (hcellc c hc p hp).trans (div_le_div_of_nonneg_right hεc1 (sq_nonneg _))
  -- the kernel is an averaging of the cells at the coupling `b`
  have hsq : (C₀ * ε) ^ 2 ≤ s := by
    have h1 : (C₀ * ε) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hδ₀ hδ 2
    nlinarith only [h1, hs0, hs16]
  have hbsq : b * (C₀ * ε) ^ 2 ≤ cellBound (Fintype.card ι) (1 / 2) b εc / 4 :=
    (mul_le_mul_of_nonneg_left hsq hb.le).trans hsb
  have hQb : IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b
      (cellBound (Fintype.card ι) (1 / 2) b εc / 4) :=
    (hM.isCellAverage hgeom ho ho' hεc0.le hcellc (θ := 1 / 2) (by norm_num) (by norm_num)
      hb.le).mono (by linarith only [hbsq])
  have hcoef : cornerLowerConst (Fintype.card ι) (4 + b) b ≤
      (1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) * cornerLowerConst (Fintype.card ι) 1 b := by
    have h₁ := cornerLowerConst_add_le_half (d := Fintype.card ι) Fintype.card_pos hb.le
    have h₂ : 1 / 2 ≤ 1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2 := by nlinarith only [hδ16, hδ₀]
    have hc : 0 ≤ cornerLowerConst (Fintype.card ι) 1 b := by
      unfold cornerLowerConst
      positivity
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ hc]
  refine ⟨hM, hQb, fun S hS ↦ H2 (towerSize L N K) k Ω (fun l ↦ ρ (φ (U l))) _ hgeom hQb
    (hsep' (le_max_right _ _)) S fun v ↦ ?_⟩
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho'
    (by norm_num : (0 : ℝ) ≤ 1) hcorner hM hδ₀ (by nlinarith only [hδ16, hδ₀]) hb hγb hQb S hS v
  refine (sum_le_sum fun i _ ↦ ?_).trans hlow
  calc
    _ ≤ ((1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) * cornerLowerConst (Fintype.card ι) 1 b) *
        layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (layerScale_pos hgeom.one_le _).le _)) (sq_nonneg _)
    _ = _ := by
      dsimp only [cornerLowerConst]
      ring

/-- NO PRINTED COUNTERPART: an internal step toward CMP 99 (1985), 389, (3.26), p. 395, with the
averaging `Q'` the kernel of a uniformly averaging frame (the abstract form of (3.18)–(3.19),
p. 393). AGAINST THE PRINT'S SETTING, FIRST: the print's operator is on `Ω₀` with Dirichlet
conditions, here the first domain is the torus; the line sums are the covariant model of (3.16);
the plaquettes only, weaker than (3.35); the volume hypothesis `4 L^k ≤ L^K N`.

**Coercivity of the gauge-fixed form with the Landau projection of the kernel of a uniformly
averaging frame family, uniformly** (the abstract form of
`Multiscale.exists_sum_mul_norm_sq_le_gaugeFixed_gaugeAverage_of_plaquette_map`, whose kernel is
that of the frame `contourFrame`): if `Φ` is uniformly averaging at `(M₀, a₀, γ, ε₁, ϱ₁, C₀)` with
`ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, then for `L ≥ 2` and `a > 0` there are
`K₁ ≥ 0`, `ϱ₀` and `ε₂ > 0`, chosen from the frame data, `C_ρ`, `L` and `a` before `N`, `K`, `k`,
`Ω`, `o`, `ϱ`, `F`, `U` and `A`, such that on every multiscale geometry of depth `k ≤ K` on the
tower torus with `M₀ ≤ L N` and `4 L^k ≤ L^K N`, separated by `ϱ ≥ ϱ₀`, for every contour family and
every field with `‖φ U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₂`, with `Q'` the kernel of the frame and `R'`
its Landau projection at the coupling `1` (at the represented field `ρ ∘ φ ∘ U`),
`∑_b ℓ_b⁻² ‖A_b‖² ≤ K₁ (‖C A‖² + ‖R' D* A‖² + lineAverageEnergy a A)`. The proof is that of the
print's average with the analytic inputs of the kernel from
`IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le` at the coupling
`1` and its distance `δ = C₀ ε` to the axial cell sum
(`IsAveragingKernel.exists_norm_cellKernelMatrix_mulVec_sub_le`). -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed [NeZero L]
    {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a₀ γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a₀ γ ε₁ ϱ₁ C₀ Φ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [Nonempty κ] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₁ ϱ₀ ε₂ : ℝ, 0 ≤ K₁ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ A : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K₁ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))) *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) 1 *ᵥ
              (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω (fun l ↦ ρ (φ (U l))) a A) := by
  have hL1 : 1 ≤ L := one_le_two.trans hL
  -- the kernel of the frame at the coupling `1`
  obtain ⟨γM, CKM, ϱM, εM, hγM, hCKM, hεM, HM⟩ :=
    hΦ.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le hε₁ hC₀ hCρ hρ hL one_pos
  obtain ⟨ϱGM, hϱGM, hθ1M, hsM⟩ :=
    exists_one_lt_and_multiscaleError_le (Fintype.card ι) (Fintype.card κ) L 1 γM
  have hCGM : 0 ≤ greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1 γM ϱGM :=
    greenScaleConst_nonneg hγM
  set CGM : ℝ := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1 γM ϱGM
  -- the covariant cell sum at a reference cell constant `εc`
  obtain ⟨εc, hεc0, hεcs⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) 1 := by
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt
      (lt_min (by positivity) one_pos : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) 1)
      (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨CKc, ϱK, hCKc, -, hKall⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le ι κ hL1 one_pos hεc0.le hεcs
  have hγc : 0 < cellBound (Fintype.card ι) (1 / 2) 1 εc := cellBound_half_pos hεcs
  obtain ⟨ϱGc, hϱGc, hθ1c, hsc⟩ := exists_one_lt_and_multiscaleError_le (Fintype.card ι)
    (Fintype.card κ) L 1 (cellBound (Fintype.card ι) (1 / 2) 1 εc)
  have hCGc : 0 ≤ greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
      (cellBound (Fintype.card ι) (1 / 2) 1 εc) ϱGc := greenScaleConst_nonneg hγc
  set CGc : ℝ := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
    (cellBound (Fintype.card ι) (1 / 2) 1 εc) ϱGc
  -- the slice constant
  have hg := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
  have hp := patchConst_nonneg (Fintype.card ι) L
  have hm : (0 : ℝ) ≤ max 1 a⁻¹ := le_max_of_le_left zero_le_one
  have hcP : 0 ≤ 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ := by positivity
  set cP : ℝ := 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
  -- one `ε₂` for the seven smallness conditions, by continuity at `0`
  have hev : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε in nhds (0 : ℝ), f ε < c := fun f hf h0 c hc ↦
    (hf.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; exact hc))
  have ev1 := hev (fun ε ↦ ε) continuous_id rfl εM hεM
  have ev2 := hev (fun ε ↦ Cρ * ε) (by fun_prop) (by simp) εc hεc0
  have ev3 := hev (fun ε ↦ 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * (Cρ * ε) ^ 2)
    (by fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev4 := hev (fun ε ↦ (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * (Cρ * ε) ^ 2)
    (by fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev5 := hev (fun ε ↦
      let κ₀ := Cρ * ε
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      4 * cP * (e + e'c) * CGc)
    (by dsimp only; fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev6 := hev (fun ε ↦
      let κ₀ := Cρ * ε
      let δ := C₀ * ε
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
      let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
      let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
      let δ₂ := 2 * (2 + 4 * η₁ * CGc) * (4 * cP * (e + e'c) * CGc) + 4 * η₁ * CGc
      let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
      8 * K₂ * CGM * (e + e'M) + δ₂)
    (by dsimp only; fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev7 := hev (fun ε ↦
      let κ₀ := Cρ * ε
      let δ := C₀ * ε
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
      let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
      let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
      let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
      let c₁ := 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
      3 * (4 * K₂) * (e + e'M) * c₁)
    (by dsimp only; fun_prop) (by simp) (1 / 2) (by norm_num)
  obtain ⟨ε₂, ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hpos⟩ :=
    ((((((((ev1.and ev2).and ev3).and ev4).and ev5).and ev6).and ev7).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 _)).exists
  have hε₂ : 0 < ε₂ := hpos
  have hc1' : ε₂ < εM := hc1
  have hc2' : Cρ * ε₂ < εc := hc2
  refine ⟨(let κ₀ := Cρ * ε₂
      let δ := C₀ * ε₂
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
      let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
      let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
      let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
      let c₁ := 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
      18 * (1 + c₁) * (4 * K₂) * (1 + (e + e'M) * CGM) + 3 * CGM),
    max (max (max (max (max (sliceSeparation (Fintype.card ι) L)
      (2 * ((Fintype.card ι : ℝ) + 3) * L)) ϱK) ϱGc) ϱGM) ϱM, ε₂, ?_, hε₂,
    fun N K _ k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep F hF U ε hε hεε hU A ↦ ?_⟩
  · dsimp only
    positivity
  obtain ⟨h5ϱ, hϱM⟩ := max_le_iff.1 hϱ
  obtain ⟨h4ϱ, hϱGM'⟩ := max_le_iff.1 h5ϱ
  obtain ⟨h3ϱ, hϱGc'⟩ := max_le_iff.1 h4ϱ
  obtain ⟨h2ϱ, hϱK⟩ := max_le_iff.1 h3ϱ
  obtain ⟨hϱs, hϱ'⟩ := max_le_iff.1 h2ϱ
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  -- the plaquettes at `ε₂`, and those of the represented field
  have hU₂ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right hεε (sq_nonneg _))
  have hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε₂ / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU₂ p) hCρ)
  -- the covariant cell sum of the represented field
  have hcellc : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ εc / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦
      (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox hgeom hV hc hp).trans
        (div_le_div_of_nonneg_right hc2'.le (sq_nonneg _))
  have hQc : IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
      (layerCellSumMatrix o L k Ω (fun l ↦ ρ (φ (U l)))) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 εc) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' hεc0.le hcellc (by norm_num) (by norm_num)
      zero_le_one
  have hBc := isUnit_multiscaleOperatorOn hgeom zero_le_one hγc hQc univ
  obtain ⟨hG1c, hG2c, hG3c, -, hG5c, -⟩ := multiscaleOperatorOn_scale_bounds_le hgeom
    zero_le_one hγc hQc univ hϱGc (hsepr hϱGc') hθ1c hsc
  have hKc := fun f ↦ hKall (towerSize L N K) k Ω (fun l ↦ ρ (φ (U l))) o hgeom ho ho' hcellc
    (hsepr hϱK) univ (fun x _ ↦ mem_univ x) f
  -- the kernel of the frame at the field
  obtain ⟨hM, hQM, hKMall⟩ := HM N K k Ω hgeom hkK hM₀ (hsepr hϱM) o ho ho' F hF U ε₂ hε₂.le
    hc1'.le hU₂
  obtain ⟨hKuM, hKM⟩ := hKMall univ (fun x _ ↦ mem_univ x)
  have hBM := isUnit_multiscaleOperatorOn hgeom zero_le_one hγM hQM univ
  obtain ⟨hG1M, hG2M, hG3M, hG4M, hG5M, hG6M⟩ := multiscaleOperatorOn_scale_bounds_le hgeom
    zero_le_one hγM hQM univ hϱGM (hsepr hϱGM') hθ1M hsM
  exact sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum hgeom hL h4L ho ho' hsep hϱs hϱ'
    (mul_nonneg hCρ hε₂.le) hV hc3.le hc4.le ha hCGc hCKc hBc
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBc) hG2c hG1c hG3c hG5c hKc hQM.supp
    hQM.norm_apply_le hCGM hCKM hBM hKuM hG2M hG1M hG3M hG4M hG5M hG6M hKM
    (fun c hc ↦ hM.exists_norm_cellKernelMatrix_mulVec_sub_le hc) hc5.le hc6.le hc7.le A

attribute [local instance] instDecidableEqLevelBondRows

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ`; here the first domain is the whole torus. The averaging of the gauge
functions is the kernel of a uniformly averaging frame family (the abstract form of the print's
`Q'_j(U)` of (3.18)–(3.19), p. 393); the line sums are the covariant model of (3.16)
(`levelLineSumMatrix`), ANOTHER OBJECT than the print's `Q_j(U)`; the part `Δ' - Δ'_π` of the
print's operator is absent; the plaquettes only, weaker than (3.35); the volume hypothesis
`4 L^k ≤ L^K N`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The operator of the `1`-forms with the kernel of a uniformly averaging frame family is bounded
below in the scale norm, uniformly in the volume, the depth, the domains, the contour family and
the field** (the abstract form of
`Multiscale.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_of_plaquette_map`,
whose kernel is that of the frame `contourFrame`): if `Φ` is uniformly averaging at
`(M₀, a₀, γ, ε₁, ϱ₁, C₀)` with `ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, then for `L ≥ 2`
and every coupling `a > 0` there are `K₃ > 0`, `ϱ₀` and `ε₂ > 0`, chosen from the frame data, `C_ρ`,
`L` and `a` before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U` and `v`, such that on every multiscale
geometry of depth `k ≤ K` on the tower torus with `M₀ ≤ L N` and `4 L^k ≤ L^K N`, separated by
`ϱ ≥ ϱ₀`, for every contour family and every field with `‖φ U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₂`, for
every `v` on the `1`-form coordinates of the torus, `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩`,
`T = multiscaleOneFormOperator univ L k Ω (ρ ∘ φ ∘ U) Q' Q a`, `Q'` the kernel of the frame and `Q`
the covariant line sums of `ρ ∘ φ ∘ U`: the Landau projections of `Q'` at the couplings `a` and `1`
coincide (`multiscaleLandauProjection_eq_of_ker`, with `G'` and `Q' G'² Q'*` invertible at both,
`IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le`), and the
gauge-fixed form is coercive (`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed`). For
an empty colour space both sides vanish. -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator [NeZero L]
    {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a₀ γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a₀ γ ε₁ ϱ₁ C₀ Φ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₂ : ℝ, 0 < K₃ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω
            (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a *ᵥ v)) := by
  cases isEmpty_or_nonempty κ
  · refine ⟨1, 0, 1, one_pos, one_pos,
      fun N K _ k Ω o _ _ _ _ _ _ ϱ _ _ F _ U ε _ _ _ v ↦ ?_⟩
    have : IsEmpty (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) :=
      ⟨fun i ↦ isEmptyElim i.1.2⟩
    simp [dotProduct]
  obtain ⟨K₀, ϱ₂, ε₂, hK₀, hε₂, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_gaugeFixed hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    hΦ.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨γ1, _, ϱ1, ε1, hγ1, _, hε1, H1⟩ :=
    hΦ.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le hε₁ hC₀ hCρ hρ hL one_pos
  have hK1 : (0 : ℝ) < 2 * K₀ + 1 := by linarith
  refine ⟨2 * K₀ + 1, max (max ϱ₂ ϱa) ϱ1, min (min ε₂ εa) ε1, hK1,
    lt_min (lt_min hε₂ hεa) hε1,
    fun N K _ k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep F hF U ε hε hεε hU v ↦ ?_⟩
  obtain ⟨h2ϱ, hϱ1⟩ := max_le_iff.1 hϱ
  obtain ⟨hϱ2, hϱa⟩ := max_le_iff.1 h2ϱ
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  -- the kernel of the frame at the couplings `a` and `1`, and its Landau projection
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hM₀ (hsepr hϱa) o ho ho' F hF U ε hε
    (hεε.trans ((min_le_left _ _).trans (min_le_right _ _))) hU
  obtain ⟨-, hQ1, hK1'⟩ := H1 N K k Ω hgeom hkK hM₀ (hsepr hϱ1) o ho ho' F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hB1 := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ1 hQ1 univ
  have hKua := (hKa univ (fun x _ ↦ mem_univ x)).1
  have hKu1 := (hK1' univ (fun x _ ↦ mem_univ x)).1
  have hRa : multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a =
      multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) 1 :=
    multiscaleLandauProjection_eq_of_ker hgeom hQa.supp hQ1.supp univ (fun x _ ↦ mem_univ _)
      hBa hKua hB1 hKu1 fun _ ↦ Iff.rfl
  have hP := isStarProjection_multiscaleLandauProjection univ hKu1
  -- the compression to `BondOn univ κ` of the lower bound of the uncompressed operator
  rw [multiscaleOneFormOperator, hRa, ← inv_mul_le_iff₀ hK1]
  refine le_trans (le_of_eq ?_) (sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
    (Γ := fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((2 * K₀ + 1) * layerScale L k Ω x.1.1 ^ 2)⁻¹)
    (fun w ↦ ?_) v)
  · rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_inv]
    ring
  · refine le_trans ?_ (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
      ((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id (Subtype.val :
        {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → (ι → ZMod (towerSize L N K)) × κ))
      (covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))
      (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))))
      (fun b : LevelBond univ L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq w).symm)
    rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]
    have hc := H N K k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ2 hsep F hF U ε hε
      (hεε.trans ((min_le_left _ _).trans (min_le_left _ _))) hU w
    have h1 : 0 ≤ ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))) *ᵥ w) p‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ x, ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) 1 *ᵥ
          (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ w)) x‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ lineAverageEnergy univ o L k Ω (fun l ↦ ρ (φ (U l))) a w := by
      unfold lineAverageEnergy
      refine sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_
      split_ifs
      · exact mul_nonneg (by unfold levelBondWeight; exact div_nonneg ha.le (by positivity))
          (sq_nonneg _)
      · exact le_rfl
    have hsum : ∑ x, ((2 * K₀ + 1) * layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 =
        (2 * K₀ + 1)⁻¹ * ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_inv]
      ring
    rw [hsum, inv_mul_le_iff₀ hK1]
    nlinarith [mul_nonneg hK₀ h1, mul_nonneg hK₀ h2, mul_nonneg hK₀ h3]

open scoped Matrix.Norms.L2Operator in
/-- **Statement 4 on the operator of record for every uniformly averaging frame family, with the
lower bound proved** (the reduction
`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le` with its premise
`K₃` discharged by
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`; the abstract form
of the covariant
`exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette`;
AGAINST THE PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the `1`-form averages are the
covariant line sums `levelLineSumMatrix` at the represented field, ANOTHER OBJECT than the print's
(3.15); the part `E` is a binder whose block Schur bound `𝒩_ν(S E S) ≤ e₀` is a premise; the volume
hypothesis `4 L^k ≤ L^K N` of the coercivity; NO PRINTED COUNTERPART: toward Theorem 3.12, p. 423,
(3.133), p. 422): `K₃ > 0` and the constants `c_g, c_K, λ, λ_K, ϱK, εK` are chosen from the frame's
data, `Cρ`, `L` and `a`, before `ν, ϱ`, `e₀, t`, the volume, the depth, the domains, the field and
`E`; then for every field whose plaquettes are within `ε ℓ(p)⁻²` of `1` (read through `φ`), every
`e₀ ≤ K₃⁻¹`, every `E` with `𝒩_ν(S E S) ≤ e₀` and every `t` with the budget
`2 d e t² + 4 d L² Cρ ε t + t c_ν (m₀ + p₀ + e₀) ≤ K₃⁻¹ / 4`, the operator `G⁻¹ + E` (the `1`-form
operator of the kernel of the frame and the line sums at `ρ ∘ φ ∘ U`) is invertible and the blocks
of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of the corners `y`, `z` are at most
`2 K₃ e^{2 d t} e^{-t D(y, z)}`. `K₃` is twice the constant of the lower bound of `G⁻¹`:
`|Re ⟨v, E v⟩| ≤ e₀ ∑ ℓ⁻² ‖v‖²` (`abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm`). -/
theorem IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₃ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₃ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧
    0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
            E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6, H⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, by positivity, h1, h2, h3, h4,
    h5.trans_le (le_max_left _ _), lt_min h6 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      hϱL e₀ t he₀ ht ht1 htν hbud E hE ↦ ?_⟩
  refine H N K k Ω hgeom hkK hM' ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond hϱL (2 * K₀) e₀ t (by positivity) ht
    ht1 htν hbud E hE fun v ↦ ?_
  have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U ε
    hε (hεK.trans (min_le_right _ _)) hU v
  have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₀ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
    rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
  have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
  have k3 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette
