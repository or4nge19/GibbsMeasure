/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellPhotonBaseStopRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelPhotonBaseRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFrameClosedConditionsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopRatioLeafData

/-!
# The kernel rows and the one-cell logarithms of the stop at the leaf's data

QED3.tex 31a47c5 l.17382–17384, l.17438–17442, l.17471–17488 (the coarse kernel rows) and
prop:interacting-one-cell l.18185–18216 (the one-cell logarithms of the stop density) at the data
of the leaf reduction (eq:rgfl-physical-scales l.13338–13342, eq:rgfl-reference-stop
l.13484–13491), in the frame's text with the frame's `let` bodies: the join's named premise of the
kernel rows and one-cell logarithms, composed from the coarse-kernel rows in function form, the
one-cell logarithm at the photon base, and the leaf regime theorems of both.

* `AbelianGauge.exists_oneCellLog_rows_of_dirMean_eq_zero`: the one-cell rows off the mean by the
  twist re-indexing.
* `AbelianGauge.natCast_mul_norm_sum_coe_smul_marks_le`: the sum-over-marks bound at the marks of a
  cell set.
* `AbelianGauge.le_and_le_mul_sqrt_of_eq_div`: the stop charge below the mesh charge.
* `AbelianGauge.eventually_exists_chargeCeiling_stopKernelRows_leafData`: the coarse-kernel rows of
  the stop at the leaf's data.
* `AbelianGauge.eventually_exists_chargeCeiling_oneCellLog_leafData`: the one-cell logarithms of
  the stop density at the leaf's data, at every field of the small-field set.
* `AbelianGauge.stopKernelRows_oneCellLog_of_contDiff`: the join's named premise N1 in its `let`
  form, for smooth probes.
* `AbelianGauge.stopKernelRows_oneCellLog_of_contDiff_witness`: its hypotheses together with N1's
  probe premises at the leaf's probe class and a leaf datum below every ceiling.

## References

* QED3.tex 31a47c5: l.13338–13342, l.13484–13491, l.17251–17255, l.17382–17384, l.17438–17442,
  l.17471–17488, l.17926–17928, l.18131–18136, l.18185–18216.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- **The one-cell logarithm rows off the mean, by the twist re-indexing** (QED3.tex 31a47c5
l.18131–18136 and prop:interacting-one-cell l.18185–18216, read at every field of the frame's
small-field set; ruling 481): if `g` has the four rows of the frame's one-cell premise (continuity
on the disc, `exp g` the ratio `Y` read through `P θ A = A + θ_{dir}/s`, `g(0) = 0`, the bound
against `ℓ_{c₁}`) at every twist `θ ∈ ℝ³` and every MEAN-ZERO field of `terminalSmall`, then
`g' c (θ, A) = g c (θ + s Ā, A - Ā)` (`Ā` the directional mean of `A`) has them at every field of
`box ×ˢ terminalSmall`, for every set `box` of twists, without the mean clause: the re-indexing
keeps `P θ A` (`add_div_dirConst_eq_sub_add`) and the small-field set and lands at mean zero
(`sub_dirConst_dirMean_mem_terminalSmall`). -/
theorem exists_oneCellLog_rows_of_dirMean_eq_zero {N : ℕ} [NeZero N] {ι κ : Type*}
    {pt s R M : ℝ} (hs : s ≠ 0) (box : Set (Fin 3 → ℝ))
    (Y : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ι → ℂ → ℂ) (ℓ : κ → ℂ → ℂ)
    (g : ι → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ → ℂ)
    (h1 : ∀ x ∈ (Set.univ : Set (Fin 3 → ℝ)) ×ˢ terminalSmall (Fin 3) N pt, dirMean x.2 = 0 →
      ∀ c, ContinuousOn (g c x) (Metric.ball 0 R))
    (h2 : ∀ x ∈ (Set.univ : Set (Fin 3 → ℝ)) ×ˢ terminalSmall (Fin 3) N pt, dirMean x.2 = 0 →
      ∀ c, Set.EqOn (Complex.exp ∘ g c x)
        (Y (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ x.1 l.dir / s) c)
        (Metric.ball 0 R))
    (h3 : ∀ x ∈ (Set.univ : Set (Fin 3 → ℝ)) ×ˢ terminalSmall (Fin 3) N pt, dirMean x.2 = 0 →
      ∀ c, g c x 0 = 0)
    (h4 : ∀ x ∈ (Set.univ : Set (Fin 3 → ℝ)) ×ˢ terminalSmall (Fin 3) N pt, dirMean x.2 = 0 →
      ∀ c (c₁ : κ), ∀ t ∈ Metric.ball (0 : ℂ) R, ‖g c x t - ℓ c₁ t‖ ≤ M) (c₁ : κ) :
    ∃ g' : ι → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ box ×ˢ terminalSmall (Fin 3) N pt, ∀ c, ContinuousOn (g' c x) (Metric.ball 0 R)) ∧
      (∀ x ∈ box ×ˢ terminalSmall (Fin 3) N pt, ∀ c, Set.EqOn (Complex.exp ∘ g' c x)
        (Y (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ x.1 l.dir / s) c)
        (Metric.ball 0 R)) ∧
      (∀ x ∈ box ×ˢ terminalSmall (Fin 3) N pt, ∀ c, g' c x 0 = 0) ∧
      (∀ x ∈ box ×ˢ terminalSmall (Fin 3) N pt, ∀ c, ∀ t ∈ Metric.ball (0 : ℂ) R,
        ‖g' c x t - ℓ c₁ t‖ ≤ M) := by
  refine ⟨fun c x ↦ g c (x.1 + s • dirMean x.2,
    x.2 - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean x.2 l.dir), ?_, ?_, ?_, ?_⟩
  · intro x hx c
    have hm := sub_dirConst_dirMean_mem_terminalSmall hx.2
    exact h1 (x.1 + s • dirMean x.2,
      x.2 - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean x.2 l.dir)
      ⟨Set.mem_univ _, hm.1⟩ hm.2 c
  · intro x hx c
    have hm := sub_dirConst_dirMean_mem_terminalSmall hx.2
    have hP := add_div_dirConst_eq_sub_add x.2 x.1 (dirMean x.2) hs
    have h := h2 (x.1 + s • dirMean x.2,
      x.2 - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean x.2 l.dir)
      ⟨Set.mem_univ _, hm.1⟩ hm.2 c
    rw [hP]
    exact h
  · intro x hx c
    have hm := sub_dirConst_dirMean_mem_terminalSmall hx.2
    exact h3 (x.1 + s • dirMean x.2,
      x.2 - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean x.2 l.dir)
      ⟨Set.mem_univ _, hm.1⟩ hm.2 c
  · intro x hx c
    have hm := sub_dirConst_dirMean_mem_terminalSmall hx.2
    exact h4 (x.1 + s • dirMean x.2,
      x.2 - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean x.2 l.dir)
      ⟨Set.mem_univ _, hm.1⟩ hm.2 c c₁

/-- **The sum-over-marks bound of the marked field at the marks of a cell set** (QED3.tex
31a47c5 l.17251–17255 at every `t` of the polydisc of independent complex marks, l.17926–17928):
for the marks `ĉ_c = e⁻¹ N^{-1/2} S_c` of
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm` indexed by the cells of `F` and every
`t : F → ℂ`,
`N ‖(∑_{c ∈ F} t_c ĉ_c)(l)‖ ≤ ‖t‖ C_β / e` with `C_β = 2 √h (1 + h + 3h²) B` (the hypothesis `hĉ`
of `exists_stopKernelRows_functionForm_photonBase` at `σ = F`). Proof: the cited bound at
`τ = ‖t‖` and `t` extended by `0` off `F` (`Finset.sum_coe_sort`). -/
theorem natCast_mul_norm_sum_coe_smul_marks_le {n N L p : ℕ} (hnp : n = L * p) {η e B r h : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hN : 0 < N) (hB : 0 < B) (hr : 0 ≤ r)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (t : ↥F → ℂ) (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)) :
    (N : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
      ‖t‖ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := by
  classical
  have ht : ∀ c ∈ F, ‖(fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0 : (Fin 3 → ℕ) → ℂ) c‖ ≤
      ‖t‖ := fun c hc ↦ by
    simp only [hc, ↓reduceDIte]
    exact norm_le_pi_norm t ⟨c, hc⟩
  have hC : ∀ l', (∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l' =
      ∑ c ∈ F, (fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0 : (Fin 3 → ℕ) → ℂ) c *
        ((e⁻¹ * (√(N : ℝ))⁻¹ * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
          (LatticeLink.equivCubicalCell l') : ℝ) : ℂ) := fun l' ↦ by
    rw [Finset.sum_apply, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [c.2, ↓reduceDIte, Subtype.coe_eta, Pi.smul_apply, smul_eq_mul, hĉ]
  exact (stopClauses_norm_sum_mul_periodizedSource_referenceCellForm hnp hη hη1 he hN hB hr
    (norm_nonneg t) hβ hβz hB₁ hB₂ hah v hadm F hF _ ht _ hC).2 l

/-- **The stop charge below the mesh charge** (QED3.tex 31a47c5 eq:rgfl-reference-stop
l.13484–13491: `e_* = e √(η L^{k_*})` with `η L^{k_*} ∈ {h/L, h/L²}`): for `h ≥ 0`, `e ≥ 0`,
`L ≥ 1`, `q = e √x` and `x = h/L` or `x = h/L²`: `x ≤ h` and `q ≤ e √h`. -/
theorem le_and_le_mul_sqrt_of_eq_div {x h e q Lr : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (hL : 1 ≤ Lr)
    (hq : q = e * √x) (hx : x = h / Lr ∨ x = h / Lr ^ 2) : x ≤ h ∧ q ≤ e * √h := by
  have hxh : x ≤ h := by
    rcases hx with h1 | h1 <;> rw [h1]
    · exact div_le_self hh hL
    · exact div_le_self hh (one_le_pow₀ hL)
  refine ⟨hxh, ?_⟩
  rw [hq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxh) he


open Classical in
/-- HYPOTHESIS ADDED, said first: the smoothness `hβ` of the admitted probes (N1's text binds
none; the leaf's probe class is smooth). **The coarse-kernel rows of the stop at the leaf's data**
(QED3.tex 31a47c5 l.17382–17384, l.17438–17442, l.17471–17488 at the photon base of
eq:terminal-common-gauge l.14871–14875, at the data of eq:rgfl-physical-scales l.13338–13342 and
eq:rgfl-reference-stop l.13484–13491), a THEOREM: the rows `B_hQ`, `B_hK`, `B_hdA₁`, `B_hJr₁`,
`B_hJr₂`, `B_hfib₁`, `B_hfib₂`, `B_hrow₁`, `B_hcol₁`, `B_hrow₂` of the join's premise N1 in its
`let` text, in N1's binder order (`C^F₀`, `γ^F₀` before `L`, ruling 496), below one ceiling and
for `N ≥ 3`. Proof: `exists_stopKernelRows_functionForm_photonBase` at `σ = F`,
`N' = L (L^m K'_{k_*})`, `k = k₀ + 1`, `μ = μ_*`, `q_k = e_*`, `Q₀ = e^{-v̂_{K-k}}`,
`p_t = v_*^{19}` and the photon constants of `exists_photonConstants` (`C_c = γ_c = 1`); its
hypotheses from the window `stopCoarseWindow_of_le` (`eventually_le_natCast_pow`), the frame's
leaf regime theorem `exists_chargeCeiling_topPairFrame_closedConditions_leafData` (level, side,
mesh, cell and stop-charge rows), the joint regime theorem
`eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData` at
`𝒮_F = S(C^F₀, γ^F₀)`, `C₀ = C_calib(C_P, γ_P)` (the mass row, `p_t ≥ 0`, the fourth stop
condition, `e_*^{1-ε} ≤ 2 c_δ`), the sum-over-marks bound `natCast_mul_norm_sum_coe_smul_marks_le`
and the disjointness `disjoint_coarseMarkSupports_of_admittedPlacement` (`8L < N'`). No mass gap is
claimed. -/
theorem eventually_exists_chargeCeiling_stopKernelRows_leafData {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) :
    ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      let k : ℕ := k₀ + 1
      let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
      let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let CH : ℝ := legDerivConst M CFc
      let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
      let C₁ : ℝ := 226 * CFc ^ 2
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let eV : ℝ := q (k₀ + 1)
      let εV : ℝ := orderedEpsilon
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K
          k))))).filter fun y ↦ ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)))
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ := fun x t j j' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))) (ofLex j).1 (ofLex j').1
          else 0
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
          (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
          (2 * εV)) ∧
      (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ)
          (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2) → ℂ)
          (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2))
          (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
              (A₁f x c (Function.update t c' w) j j') (t c)) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
              HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
              (t c')) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 →
              j ∈ Jr₁ x c t) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
              c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
              (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
              (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
              univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈
              Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
              (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
              (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
              (-(γF * dY x z y'))))) := by
  obtain ⟨M₀D, cδD, hcδD, HD⟩ := exists_stopKernelRows_functionForm_photonBase hρ hρ1.le
  filter_upwards [HD] with CF₀ HD1
  filter_upwards [HD1] with γF₀ HD2
  intro L _ hL hLfl κb _ bE hbE
  have hL8 : 4 ^ 8 ≤ L := (leafData_flowParameters hLfl).1
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  refine (exists_photonConstants (ι := Fin 3) (by norm_num : (0 : ℝ) ≤ 399 / 400)
    (by norm_num : (399 / 400 : ℝ) < 1) L hL bE).elim fun CP hP₁ ↦ hP₁.elim fun γP hP ↦ ?_
  have hCP : 0 ≤ CP := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hP.1
  have hC₀ : 0 ≤ terminalCalibConst CP γP 1 1 :=
    zero_le_one.trans (one_le_terminalCalibConst CP γP zero_le_one one_pos)
  filter_upwards [eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData hρ hρ1
      hL hLfl bE hbE, exists_chargeCeiling_topPairFrame_closedConditions_leafData hL hLfl,
    eventually_le_natCast_pow hL1 M₀D, eventually_ge_atTop 1] with m HSm HFm hM₀ hm1
  intro mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  refine (HSm mbar hmbar hmbar1 r hr 0 (responseScaleConst CF₀ γF₀) 0 0
    (terminalCalibConst CP γP 1 1) 0 1 cδD 0 0 le_rfl le_rfl hC₀ le_rfl one_pos hcδD le_rfl
    (by norm_num)).elim fun cs hcs ↦ hcs.2.2.elim fun eS heS ↦ ?_
  refine (HFm mbar hmbar hmbar1 r B hr hB 0 0 0 1 1 le_rfl le_rfl one_pos one_pos
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) rfl).elim fun eF heF ↦ ?_
  refine ⟨min eS eF, lt_min heS.1 heF.1, fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦
    ⟨3, fun N hN w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩⟩
  have hS := heS.2 e he (heΘ.trans (min_le_left _ _)) vK Tr N K hvK hTr hKN (by omega) k₀ hk₀
  have hF := heF.2 e he (heΘ.trans (min_le_right _ _)) vK Tr N K ℓ hvK hTr hℓ hKN (by omega) k₀
    hk₀
  have hqf : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  subst hqf
  have hS2 := hS.2.1
  have hS4 := hS.2.2.2.1
  have hS17 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS19 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS23 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hF9 := hF.2.2.2.2.2.2.2.2.1
  have hF11 := hF.2.2.2.2.2.2.2.2.2.2.1
  have hF12 := hF.2.2.2.2.2.2.2.2.2.2.2.1
  have hF13 := hF.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF15 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF16 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF17 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF18 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF19 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh0 : (0 : ℝ) < h := by
    rw [hh]
    exact Nat.cast_pos.2 (pow_pos (by omega) _)
  obtain ⟨hah, hqe⟩ := le_and_le_mul_sqrt_of_eq_div (Nat.cast_nonneg _) he.le
    (Nat.one_le_cast.2 hL1.le) hF18 hF19
  rw [← hh] at hah hqe
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    have := Real.sqrt_pos.2 hh0
    positivity
  have hm8 : 8 * L < L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) := by
    have h1 : L ≤ L ^ m := Nat.le_self_pow (by omega) L
    have h2 : 10 ≤ L ^ m * chamberFlowSide L m Tr K (k₀ + 1) := by
      calc 10 = 5 * 2 := by norm_num
        _ ≤ L ^ m * chamberFlowSide L m Tr K (k₀ + 1) := Nat.mul_le_mul (hL5.trans h1) hF9
    calc 8 * L < 10 * L := by omega
      _ ≤ (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) * L := Nat.mul_le_mul_right _ h2
      _ = L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) := Nat.mul_comm _ _
  have hcw := stopCoarseWindow_of_le (k := k₀ + 1) hL hL5 hm1
    (by omega : 1 ≤ chamberFlowSide L m Tr K (k₀ + 1)) hM₀
  have hsum : ∀ (t : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) → ℂ) l,
      ((L ^ (k₀ + 1) : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e) :=
    fun t l ↦ by
      rw [hCβ]
      exact natCast_mul_norm_sum_coe_smul_marks_le (N := L ^ (k₀ + 1)) hF15 hF12 hF13 he
        (pow_pos (by omega) _) hB hr (hβ p hp) hβz hB₁ hB₂ hah _ hw _ hF16 ĉ hĉ t l
  exact HD2 (CP := CP) (γP := γP) hCP hP.2.1 hP.2.2.2.1 1 1 L hL hL1 m hm1 (k₀ + 1) (by omega)
    (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hS2 le_rfl (hF11 (k₀ + 1) le_rfl)
    (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) hcw.1 hcw.2.1 hcw.2.2.1
    hcw.2.2.2.1 hcw.2.2.2.2.1 hcw.2.2.2.2.2 (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
    (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (depthLogCharge L vK (K - (k₀ + 1)) ^ 19)
    (αχ (k₀ + 1)) ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) (fun c ↦ ĉ c) e h Cβ
    orderedEpsilon (Real.exp_pos _) hF17 hh0 hCβ0 hqe (by norm_num [orderedEpsilon]) hsum hS19
    hS4 hS23 hS17 (fun c c' hcc ↦ disjoint_coarseMarkSupports_of_admittedPlacement hF15
      (by omega) hm8 hF12 hF13 hr hβz _ hw ĉ hĉ _ hF16 c c' hcc)

/-- HYPOTHESIS ADDED, said first: the smoothness `hβ` of the admitted probes (N1's text binds
none; the leaf's probe class is smooth). **The one-cell logarithms of the stop density at the
leaf's data, at every field of the frame's small-field set** (QED3.tex 31a47c5
prop:interacting-one-cell l.18185–18216 with prop:interacting-factor l.18094–18107, at the data
of eq:rgfl-physical-scales l.13338–13342 and eq:rgfl-reference-stop l.13484–13491), a THEOREM: the
rows `hgc`, `hge`, `hg0`, `hgM` of the join's premise N1 in its `let` text, on all of
`Ω_sf = [-π, π]³ × {|curl A| ≤ p_t}` (ruling 481), in N1's binder order after `C^F₀`, `γ^F₀`
(which these rows do not read), below one ceiling and for `N ≥ 3`. Proof:
`exists_oneCellLog_referenceStop_photonBase` at `α = 399/400`, `ε = ε̄`, `κ_d = 7 κ₀ + 7`,
`p₀ = 9`, `r_f = 2`, `c_f = c_fl`, `D = 2r + 4`, `μ_m = μ_*`, `h = h' = 3(ρ + 1)`, `p_t = v_*^{19}`
and the tuned initial pair; its closed hypotheses from
`exists_chargeCeiling_topPairFrame_closedConditions_leafData` (regime, level, side, mesh, cell
fit, stop charge) and `eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData` at
the package's constants (the mass window, the strip, charge, row and photon-domain rows); the
fields of nonzero mean by `exists_oneCellLog_rows_of_dirMean_eq_zero`. No mass gap is claimed. -/
theorem eventually_exists_chargeCeiling_oneCellLog_leafData {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) :
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      let k : ℕ := k₀ + 1
      let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
      let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
      let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
          ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberTerminalDensity ρ
          ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)))
          (accumulatedDeterminant (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
          (A := fun n ↦ LatticeLink (Fin 3 → ZMod (L ^ n *
          (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
          (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
          (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
          (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding else
          ∅) (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1)
          then (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ n *
          (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦ Cn
          (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
          (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun n ↦ chamberDeterminantTerm ρ L (L ^ m)
          (chamberFlowSide L m Tr K n) n (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - n))) (fun _ ↦ Real.pi / Real.exp
          (-depthLogCharge L vK (K - n)))) (k₀ + 1)) (extendFamily _
          (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt n).1)
          (k₀ + 1)).1.1) (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
      ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
          (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
              (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
              (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
              (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
          (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
              (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) q αχ (ĉ 0)) s‖ ≤ M₁) := by
  intro L _ hL hLfl κb _ bE hbE
  obtain ⟨hL8, hL2400, -, hκd, hε0, hε200, hεα, hα0, hα1, -⟩ := leafData_flowParameters hLfl
  have hL1 : 1 < L := by omega
  refine (exists_oneCellLog_referenceStop_photonBase hρ hρ1.le L hL hL8 hL2400 hα0 hα1 bE hbE hLfl
    hε0 hε200 hεα).elim fun 𝒮 hG₁ ↦ hG₁.2.elim fun 𝒮F hG₂ ↦ hG₂.elim fun 𝒮s hG₃ ↦
    hG₃.elim fun CR hG₄ ↦ hG₄.elim fun C₀ hG₅ ↦ hG₅.elim fun Cdm hG₆ ↦ hG₆.elim fun γdm hG₇ ↦
    hG₇.elim fun cδ hG ↦ ?_
  filter_upwards [hG.2.2.2.2.2.2 (7 * decay₀ + 7) le_rfl hκd,
    eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData hρ hρ1 hL hLfl bE hbE,
    exists_chargeCeiling_topPairFrame_closedConditions_leafData hL hLfl] with m HGm HSm HFm
  intro mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  refine (HGm ((9 : ℕ) : ℝ)).elim fun ē hē ↦ ?_
  refine (HSm mbar hmbar hmbar1 r hr 𝒮 𝒮F 𝒮s CR C₀ Cdm γdm cδ (3 * (ρ + 1)) (3 * (ρ + 1))
    (zero_le_one.trans hG₁.1) (zero_le_one.trans hG.2.2.1) (zero_le_one.trans hG.2.2.2.1)
    hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.1 (by linarith) (by linarith)).elim fun cs hcs ↦
    hcs.2.2.elim fun eS heS ↦ ?_
  refine (HFm mbar hmbar hmbar1 r B hr hB 0 0 0 1 ē le_rfl le_rfl one_pos hē.1
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) rfl).elim fun eF heF ↦ ?_
  refine ⟨min eS eF, lt_min heS.1 heF.1, fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦
    ⟨3, fun N hN w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩⟩
  have hS := heS.2 e he (heΘ.trans (min_le_left _ _)) vK Tr N K hvK hTr hKN (by omega) k₀ hk₀
  have hF := heF.2 e he (heΘ.trans (min_le_right _ _)) vK Tr N K ℓ hvK hTr hℓ hKN (by omega) k₀
    hk₀
  have hqf : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  subst hqf
  intro k F txp pt Ωsf mt εv Ystop P' M₁
  have hh0 : (0 : ℝ) < h := by
    rw [hh]
    exact Nat.cast_pos.2 (pow_pos (by omega) _)
  have hF19 : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨
      (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2 := by
    rw [hh]
    exact hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGd := hē.2 2 Tr K vK mbar orderedFluctuationConstant hF.1 hF.2.1 le_rfl hF.2.2.1 hF.2.2.2.1
    hF.2.2.2.2.1 hF.2.2.2.2.2.1 orderedFluctuationConstant_eq_sizeConst_mul_count₀.ge (by norm_num)
    hmbar hF.2.2.2.2.2.2.1 k₀ hk₀ hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
    hF.2.2.2.2.2.2.2.2.2.2.1 _ (fun _ ↦ rfl) αχ hαχ (β p) z ((L : ℝ) ^ (-(N : ℤ))) r B
    hF.2.2.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.2.2.1 hr hB (hβ p hp) hβz hB₁ hB₂
    hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ℓ * L ^ N) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)
    hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw h e Cβ (2 * r + 4) hh0 he
    hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF19 hCβ le_rfl ĉ hĉ
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hS.2.1 le_rfl hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1
    (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1)) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))
    (sum_norm_bondHopping_chamberGamma_standard_last_le hρ.le)
    (sum_norm_bondHopping_neg_transpose_chamberGamma_standard_last_le hρ.le) hcs.1 hcs.2.1
    hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hS.2.2.1 (depthLogCharge L vK (K - (k₀ + 1)) ^ 19) hS.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hS.2.2.2.2.1 mt hS.1 εv F
  refine Exists.elim hGd fun g hg ↦ ?_
  exact exists_oneCellLog_rows_of_dirMean_eq_zero
    (s := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
      ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))
    (mul_ne_zero (Real.exp_pos _).ne' (Nat.cast_ne_zero.2 (NeZero.ne _)))
    (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)
    (fun A c s ↦ Ystop A (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) /
      Ystop A (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
    (fun c₁ : Fin 3 → ℕ ↦ chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K)
      (fun i ↦ Real.exp (-depthLogCharge L vK (K - i))) αχ (ĉ c₁)) g hg.1 hg.2.1 hg.2.2.1
    hg.2.2.2 0

open Classical in
/-- HYPOTHESIS ADDED, said first (M3, ruling 495): the smoothness `hβ` of the admitted probes
(`β p μ ν` is `C^∞` for `adm p`), which N1's text does not bind; the join's leaf supplies it (its
probe class is smooth with compact support). **The kernel rows and the one-cell logarithms of the
stop at the leaf's data: the join's named premise N1** (QED3.tex 31a47c5 l.17382–17384,
eq:interacting-terminal-input l.17409–17422, l.17438–17442, l.17471–17488,
prop:interacting-one-cell l.18185–18216, at the data of eq:rgfl-physical-scales l.13338–13342 and
eq:rgfl-reference-stop l.13484–13491), a THEOREM. The statement is, token for token, the `let`
form of N1: the left-hand side of the conversion `stopKernelRows_oneCellLog_iff_compact`
(ReferenceStopFieldJoinPremises, QED-TWIN's branch, `Iff.rfl`), with the one-cell rows on all of
`Ω_sf` (ruling 481). The constants `C^F₀`, `γ^F₀` are chosen before `L`, those of
`exists_stopKernelRows_functionForm_photonBase` (uniform in `L`, ruling 496). Proof: the rows from
`eventually_exists_chargeCeiling_stopKernelRows_leafData`, the one-cell logarithms from
`eventually_exists_chargeCeiling_oneCellLog_leafData`, the ceiling their minimum and `N_Θ` their
maximum. No mass gap is claimed. -/
theorem stopKernelRows_oneCellLog_of_contDiff {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) :
    ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      let k : ℕ := k₀ + 1
      let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
      let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
      let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
      let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
          ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberTerminalDensity ρ
          ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)))
          (accumulatedDeterminant (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
          (A := fun n ↦ LatticeLink (Fin 3 → ZMod (L ^ n *
          (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
          (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
          (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
          (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding else
          ∅) (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1)
          then (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ n *
          (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦ Cn
          (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
          (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun n ↦ chamberDeterminantTerm ρ L (L ^ m)
          (chamberFlowSide L m Tr K n) n (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - n))) (fun _ ↦ Real.pi / Real.exp
          (-depthLogCharge L vK (K - n)))) (k₀ + 1)) (extendFamily _
          (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt n).1)
          (k₀ + 1)).1.1) (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let CH : ℝ := legDerivConst M CFc
      let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
      let C₁ : ℝ := 226 * CFc ^ 2
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let eV : ℝ := q (k₀ + 1)
      let εV : ℝ := orderedEpsilon
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K
          k))))).filter fun y ↦ ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)))
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ := fun x t j j' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))) (ofLex j).1 (ofLex j').1
          else 0
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
          (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
          (2 * εV)) ∧
      (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ)
          (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2) → ℂ)
          (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2))
          (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
              (A₁f x c (Function.update t c' w) j j') (t c)) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
              HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
              (t c')) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 →
              j ∈ Jr₁ x c t) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
              c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
              (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
              (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
              univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈
              Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
              (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
              (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
              (-(γF * dY x z y'))))) ∧
      ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
          (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
              (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
              (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
              (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
          (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
              (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) q αχ (ĉ 0)) s‖ ≤ M₁) := by
  filter_upwards [eventually_exists_chargeCeiling_stopKernelRows_leafData hρ hρ1 adm β hβ] with
    CF₀ H₁
  filter_upwards [H₁] with γF₀ H₂
  intro L _ hL hLfl κb _ bE hbE
  filter_upwards [H₂ L hL hLfl bE hbE,
    eventually_exists_chargeCeiling_oneCellLog_leafData hρ hρ1 adm β hβ L hL hLfl bE hbE] with
    m HR HG
  intro mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  refine (HR mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂).elim fun e₁ he₁ ↦
    (HG mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂).elim fun e₂ he₂ ↦
    ⟨min e₁ e₂, lt_min he₁.1 he₂.1, fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  refine (he₁.2 e he (heΘ.trans (min_le_left _ _)) vK Tr ℓ hvK hTr hℓ).elim fun N₁ hN₁ ↦
    (he₂.2 e he (heΘ.trans (min_le_right _ _)) vK Tr ℓ hvK hTr hℓ).elim fun N₂ hN₂ ↦
    ⟨max N₁ N₂, fun N hN w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩
  have hR := hN₁ N (le_of_max_le_left hN) w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
  have hG := hN₂ N (le_of_max_le_right hN) w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
  exact ⟨hR.1, hR.2, hG⟩


/-- **Joint witness** for `stopKernelRows_oneCellLog_of_contDiff` (rulings 452, 454) at the leaf's
probe class: at `ρ = 1/2`, the probe set `Unit` with every probe admitted and the antisymmetric
bump two-form `β` of `exists_leafData_probeBall_witness` (non-constant, `β_{01}(0) = 1`), the
discharger's hypotheses `0 < ρ < 1` and `hβ` hold together with the premises N1 binds for that
probe (`z = 0`, `r = 1`, the derivative bound `B > 0`) and, at every `L` with the leaf's condition
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16`, every `m ≥ 2`, `m̄ > 0` and every ceiling `e₀ > 0`, a leaf
datum below it (`v_K`, `T_r`, `ℓ`, `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`, the stop `k₀ + 1 = k_*`) with an
admitted placement `w`. The discharger has no regime-dependent hypothesis: its regime rows are
discharged inside by the leaf regime theorems. -/
theorem stopKernelRows_oneCellLog_of_contDiff_witness {L : ℕ} [NeZero L]
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) {m : ℕ}
    (hm : 2 ≤ m) {mbar : ℝ} (hmbar : 0 < mbar) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ (ρ : ℝ) (β : Unit → Fin 3 → Fin 3 → ProbeSpace → ℝ) (B : ℝ), 0 < ρ ∧ ρ < 1 ∧
      (∀ p, (fun _ : Unit ↦ True) p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) ∧ β () 0 1 0 = 1 ∧
      (∀ μ ν y, β () μ ν y ≠ 0 → ‖y - 0‖ ≤ 1) ∧ (0 : ℝ) ≤ 1 ∧ 0 < B ∧
      (∀ i μ ν y, |partialDeriv i (β () μ ν) y| ≤ B) ∧
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β () μ ν)) y| ≤ B) ∧
      ∃ (e vK : ℝ) (Tr N K ℓ k₀ : ℕ) (w : ProbeLattice), 0 < e ∧ e ≤ e₀ ∧
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) ∧
        Tr + 1 = m + depthSizeExp L 2 vK 0 ∧ L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) ∧
        K = N + (Int.log L mbar⁻¹).toNat ∧ 3 ≤ K ∧ k₀ + 1 = stopLevel L m 2 Tr K vK ∧
        ∀ y : ProbeSpace,
          ‖y - ((0 : ProbeSpace) + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ 1 + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8 := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) (leafData_flowParameters hLfl).1
  obtain ⟨β, B, hB, hβ, hβz, hB₁, hB₂, h01, e, vK, Tr, N, K, ℓ, k₀, w, he, hee, hvK, hTr, hℓ,
    hKN, hK3, hk₀, hw⟩ := exists_leafData_probeBall_witness hL13 hm hmbar he₀
  exact ⟨1 / 2, fun _ ↦ β, B, by norm_num, by norm_num, fun _ _ ↦ hβ, h01, hβz, zero_le_one, hB,
    hB₁, hB₂, e, vK, Tr, N, K, ℓ, k₀, w, he, hee, hvK, hTr, hℓ, hKN, hK3, hk₀, hw⟩

end AbelianGauge

/-- info: 'AbelianGauge.exists_oneCellLog_rows_of_dirMean_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_oneCellLog_rows_of_dirMean_eq_zero

/-- info: 'AbelianGauge.natCast_mul_norm_sum_coe_smul_marks_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.natCast_mul_norm_sum_coe_smul_marks_le

/-- info: 'AbelianGauge.le_and_le_mul_sqrt_of_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.le_and_le_mul_sqrt_of_eq_div

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_stopKernelRows_leafData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_stopKernelRows_leafData

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_oneCellLog_leafData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_oneCellLog_leafData

/-- info: 'AbelianGauge.stopKernelRows_oneCellLog_of_contDiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopKernelRows_oneCellLog_of_contDiff

/-- info: 'AbelianGauge.stopKernelRows_oneCellLog_of_contDiff_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopKernelRows_oneCellLog_of_contDiff_witness
