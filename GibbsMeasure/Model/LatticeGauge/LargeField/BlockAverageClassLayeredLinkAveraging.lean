/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLinkAveraging

/-!
# T2 TRANSFERRED to every member of `IsBlockAverage`

T. Bałaban, CMP 98 (1985) 17, Proposition 5, the remainder bound (157), in the form CMP 102 (1985)
277, (72), for the member's normalised tower: at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed (T2′).

* `IsBlockAverage.exists_isLayeredLinkAveraging_towerStepUnits` — for every member `𝓐` there is
  ONE step `S` carrying at once: the one-step bundle `IsStepChart`; the agreement clause with the
  normalised member (`IsBlockAverage.exists_isStepChart`); the tower identification O3
  (`IsBlockAverage.exists_towerStepUnits_eq`, radius `ρ₁`); and T2 (lane BAL-P4's
  `IsStepChart.isLayeredLinkAveraging`): the retained rows
  `Φ z j c = -i log towerStepUnits S (exp (i z)) j c` satisfy `IsLayeredLinkAveraging Φ ρ C` on the
  layered ball of every domain sequence of separation `ϱ ≥ ϱ₀`. The link to the member is per
  retained row `(j, c)`, through the cut: for `z` in the layered ball with Hermitian traceless
  values, the field `Zc` equal to `z` on the cone of `c` (both end points of a link with their sites
  of level `j` in `{c₋, c₊}`) and `0` off it is Hermitian traceless with `L^{K-j} ‖Zc‖ ≤ ρ₁`
  (`norm_toFun_le_of_mem_cone`), so O3 applies to `Zc` from the level `j`, and
  `Φ z j c = towerStepChart S Zc j c` (T2-0, `IsStepChart.towerStepUnits_apply_congr`): the row
  `(j, c)` of `Φ` is the level-`j` value at `c` of the member's normalised tower run from
  `exp (i Zc)`. The member's normalised tower is never evaluated off the cut field (there it leaves
  every ball of the normaliser); no new definition is made.
* Witnesses: at the double-contour average (0.4) (`M₀ = 1`) and at the Lie mean (`M₀ = 3`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **T2 at the flat background TRANSFERRED to every member of `IsBlockAverage`**: the remainder
bound (157) of CMP 98 Proposition 5 in the form CMP 102b (72), at the flat background (`U₀ = 1`),
the §F use of CMP 102b; the regular-background form is owed (T2′). For every member there is one
step `S` with the bundle `IsStepChart L M₀ S r B`, the agreement clause with the normalised member
(CMP 98 (63), (89) with `𝓐` in place of the printed average; a READING, not a printed object), the
tower identification O3 with a radius `ρ₁` fixed before the torus, the depth and the level, and
constants `ρ > 0`, `C ≥ 0`, `ϱ₀` (those of `IsStepChart.isLayeredLinkAveraging`: `C = C₃ L`,
`C₃ = 16 d C₁″ / L²`, `C₁″ = 8 B L^d / r²`; `‖z‖` the layered norm of CMP 102b (43), only its link
part used; by an ALTERNATIVE PROOF, column sums) such that on every tower `M₀ ≤ N`, every depth and
every domain sequence of separation `ϱ ≥ ϱ₀` the retained rows `Φ` of the composite satisfy
`IsLayeredLinkAveraging Φ ρ C`, and at every `z` of the layered ball with Hermitian traceless values
and every retained row `(j, c)` the cut `Zc` of `z` to the cone of `c` has `L^{K-j} ‖Zc‖ ≤ ρ₁` and
`Φ z j c = towerStepChart S Zc j c`, the level-`j` value at `c` of the member's normalised tower
run from `exp (i Zc)` (by O3).

`IsLayeredLinkAveraging` is for the retained rows of the composite of an extension `S` of the
normalised member to fields of units (existential; pinned by the agreement clause on `SU(n)`
fields near the flat field only). The member enters row by row: for `z` Hermitian traceless in the
layered ball, the row `(j, c)` is the level-`j` value of the member's normalised recursion run
from the CUT of `z` to the cone of the row. Not stated: differentiability of the rows
(`isLayeredLinkAveraging_towerStepUnits_and_differentiableAt` gives it for the same `S`); T1 for
the member; the member's tower at a field that is not a cut; anything at a regular background. -/
theorem IsBlockAverage.exists_isLayeredLinkAveraging_towerStepUnits
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L M₀ S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((𝓐 M (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₁ > 0, (∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ₁ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((𝓐 (towerSize L N m) (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))))) ∧
        ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
            IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) ρ C ∧
            ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
              fieldStar (ScaledSup.toFun z) = ScaledSup.toFun z →
              ScaledSup.toFun z ∈
                tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
              ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
                ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
                  (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
                      towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                    (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                      towerIndex L N K j (l.site + Pi.single l.dir 1) =
                        c.1.site + Pi.single c.1.dir 1)
                    then ScaledSup.toFun z l else 0) ∧
                  fieldStar Zc = Zc ∧
                  Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) ∧
                  (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₁ ∧
                  -(I • localLog ℂ (Matrix n n ℂ)
                      (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)) =
                    towerStepChart S Zc j c := by
  obtain ⟨S, r, B, hS, hag, ρ₁, hρ₁, hO3⟩ := h𝓐.exists_towerStepUnits_eq hL
  obtain ⟨ρT, hρT, C, hC, ϱT, HT⟩ := hS.isLayeredLinkAveraging hL
  obtain ⟨ρlog, hρlog, hlog⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂ : ℝ, ρ₂ = min ρ₁ (ρlog / 4) := ⟨_, rfl⟩
  have hρ₂0 : 0 < ρ₂ := by
    rw [hρ₂]
    exact lt_min hρ₁ (by linarith)
  have hρ₂1 : ρ₂ ≤ ρ₁ := by
    rw [hρ₂]
    exact min_le_left _ _
  have hρ₂2 : ρ₂ ≤ ρlog / 4 := by
    rw [hρ₂]
    exact min_le_right _ _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρT (ρ₂ / L) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min hρT (div_pos hρ₂0 hL0)
  have hρT' : ρ ≤ ρT := by
    rw [hρ]
    exact min_le_left _ _
  have hρL : L * ρ ≤ ρ₂ := by
    have h : ρ ≤ ρ₂ / L := by
      rw [hρ]
      exact min_le_right _ _
    rw [le_div_iff₀ hL0] at h
    linarith
  refine ⟨S, r, B, hS, hag, ρ₁, hρ₁, hO3, ρ, hρ0, C, hC,
    max ϱT (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN ↦ ⟨?_, fun z hz hzs hzt j c ↦ ?_⟩⟩
  · intro z hz
    exact HT ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN z (Metric.ball_subset_ball hρT' hz)
  have hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
  have hc := (mem_retainedBonds.1 c.2).1
  obtain ⟨Zc, hZc⟩ : ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
      ∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
              towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) =
                c.1.site + Pi.single c.1.dir 1)
        then ScaledSup.toFun z l else 0 := ⟨_, fun _ ↦ rfl⟩
  have hw : (0 : ℝ) ≤ L * levelSpacing L (K - j) :=
    mul_nonneg hL0.le (levelSpacing_pos (by omega) _).le
  have hZcn : ‖Zc‖ ≤ ‖z‖ * (L * levelSpacing L (K - j)) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg z) hw)).2 fun l ↦ by
      rw [hZc l]
      split_ifs with hl
      · exact norm_toFun_le_of_mem_cone hΩ hϱ' hj hc z hl.1
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg z) hw
  have hLe : (L : ℝ) ^ (K - (j : ℕ)) * (L * levelSpacing L (K - j)) = L := by
    rw [levelSpacing, mul_left_comm, mul_inv_cancel₀ (pow_pos hL0 _).ne', mul_one]
  have hZc₂ : (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₂ :=
    calc (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖
        ≤ (L : ℝ) ^ (K - (j : ℕ)) * (‖z‖ * (L * levelSpacing L (K - j))) :=
          mul_le_mul_of_nonneg_left hZcn (by positivity)
      _ = L * ‖z‖ := by rw [mul_left_comm, hLe, mul_comm]
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hL0.le
      _ ≤ ρ₂ := hρL
  have hZcs : fieldStar Zc = Zc := by
    funext l
    rw [fieldStar_apply, hZc l]
    split_ifs
    · exact congrFun hzs l
    · exact star_zero _
  have hZct : Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) := fun l ↦ by
    rw [hZc l]
    split_ifs
    · exact hzt l
    · exact Matrix.trace_zero n ℂ
  refine ⟨Zc, hZc, hZcs, hZct, hZc₂.trans hρ₂1, ?_⟩
  have hcong := hS.towerStepUnits_apply_congr hN (expField (ScaledSup.toFun z)) (expField Zc) hj
    c.1 fun l h1 h2 ↦ by
      change expUnit (I • ScaledSup.toFun z l) = expUnit (I • Zc l)
      rw [hZc l, ite_eq_left ⟨h1, h2⟩]
  obtain ⟨-, -, hnorm, hunits, -⟩ :=
    hO3 N K hN j hj Zc hZcs hZct (hZc₂.trans hρ₂1) j le_rfl hj
  have hsm : ‖I • towerStepChart S Zc j c‖ < ρlog := by
    rw [norm_smul, Complex.norm_I, one_mul]
    calc ‖towerStepChart S Zc j c‖ ≤ ‖towerStepChart S Zc j‖ := norm_le_pi_norm _ _
      _ ≤ 2 * (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ := hnorm
      _ < ρlog := by linarith
  rw [hcong, hunits, coe_expField, hlog _ (mem_ball_zero_iff.2 hsm), smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]

/-- **Witness at the double-contour average (0.4) of CMP 109** (`M₀ = 1`; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′)): T2 TRANSFERRED to
the member `torusSpecialUnitaryBlockAverageMap`. -/
theorem exists_isLayeredLinkAveraging_torusSpecialUnitaryBlockAverageMap (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₁ > 0, (∀ (N K : ℕ) [NeZero N], 1 ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ₁ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
                       (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))))) ∧
        ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → 1 ≤ N →
            IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) ρ C ∧
            ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
              fieldStar (ScaledSup.toFun z) = ScaledSup.toFun z →
              ScaledSup.toFun z ∈
                tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
              ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
                ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
                  (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
                      towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                    (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                      towerIndex L N K j (l.site + Pi.single l.dir 1) =
                        c.1.site + Pi.single c.1.dir 1)
                    then ScaledSup.toFun z l else 0) ∧
                  fieldStar Zc = Zc ∧
                  Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) ∧
                  (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₁ ∧
                  -(I • localLog ℂ (Matrix n n ℂ)
                      (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)) =
                    towerStepChart S Zc j c :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_isLayeredLinkAveraging_towerStepUnits hL

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at a threshold `ω` of `IsLieMeanThreshold`,
which exists at every rank `n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T2′)): T2 TRANSFERRED to
the member `lieMeanExtendedBlockAverageMap ω L`. -/
theorem exists_isLayeredLinkAveraging_lieMeanExtendedBlockAverageMap {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 3 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₁ > 0, (∀ (N K : ℕ) [NeZero N], 3 ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ₁ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((lieMeanExtendedBlockAverageMap ω L (towerSize L N m)
                       (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))))) ∧
        ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → 3 ≤ N →
            IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) ρ C ∧
            ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
              fieldStar (ScaledSup.toFun z) = ScaledSup.toFun z →
              ScaledSup.toFun z ∈
                tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
              ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
                ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
                  (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
                      towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                    (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                      towerIndex L N K j (l.site + Pi.single l.dir 1) =
                        c.1.site + Pi.single c.1.dir 1)
                    then ScaledSup.toFun z l else 0) ∧
                  fieldStar Zc = Zc ∧
                  Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) ∧
                  (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₁ ∧
                  -(I • localLog ℂ (Matrix n n ℂ)
                      (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)) =
                    towerStepChart S Zc j c :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isLayeredLinkAveraging_towerStepUnits hL

end Member

end LatticeGauge
