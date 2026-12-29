/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlFormChart

/-!
# CMP 102b P4c for every chart: (88) lines 3–4 and (89), at every step and at the Lie mean

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (87)–(89) (D.md:89–105). P4c of the (0.4) chart
(`exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le`, TowerLinearizingMapCurlForm, and
its restricted form
`exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le`,
TowerRestrictedCurlForm) reads the chart through its (73) and through the layered-chart property
T1 at (0.4) (`isLayeredChart_structureNewCoordC`: the bound `‖D(A′)‖ ≤ 2 K ‖A′‖²` of
`IsLayeredChart.linearizingMap_spec` and `‖H‖ ≤ η`). Here P4c is stated for EVERY chart: every
`Φ` with the fields (1)–(2) of the bundle `IsLayeredChart` reviewed by RV89 (T1, with the flat
`H`), `D = linearizingMap (Φ - Φ′(0)) H`, at every point `A′` of the ball of
`IsLayeredChart.linearizingMap_spec` at which `D′(A′)` has the bound (73): REDUCTIONS to the
chart-free entry kernel of `Δ₁ H` (premise `hKΔ`), for the restricted form also to the kernel bound
(161) (premise `hH`), to T1 and to (73) at `A′` (premise `hw0`). At every normalised step with the
one-step bundle the premises are discharged (a THEOREM on `IsStepChart`); the Lie mean `𝓜` of
CMP 109 (0.10) is a witness. The constants are explicit in the point forms; at a step they are
WEAKER THAN THE PRINT: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L
only".

* `exists_norm_curlForm_terms_fderiv_linearizingMap_le_of_rate`: (88) lines 3–4 and (89) at `Δ₁`
  for every chart with (73) at `A′`;
* `exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_linearizingMap_le_of_rate`: the same at the
  restricted curl form `Δ₁^c` (`c_p = 1_{p ⊂ Ω₀}`), the form consumed by the split of (98);
* `exists_norm_curlForm_terms_fderiv_linearizingMap_le_towerStepUnits`: P4c at every step with the
  bundle, every tower `M₀ ≤ N` (no guard `2 (R + 1) ≤ L N`), a THEOREM on the bundle;
* `exists_norm_curlForm_terms_fderiv_linearizingMap_le_lieMean_separated`: the witness at `𝓜`
  (`M₀ = 3`, LABEL 6) on the separated two-layer sequence.
-/

@[expose] public section

open Finset Matrix Metric NormedSpace

universe uA

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b P4c for every chart: (88) lines 3–4 and (89)** (D.md:91–105; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; uniformity in `N`, `K`, `Ω`
is not asserted here: the chart constants are bound after the tower). A REDUCTION to the entry
kernel of `Δ₁ H` at `(B₁, δ₁, ϱ₁)` (premise `hKΔ`), to T1 (`IsLayeredChart Φ H ρc M η`: every `Φ`
with the fields (1)–(2) of the bundle reviewed by RV89) and to the bound (73) at the point `A′`
(premise `hw0`, for `D = linearizingMap (Φ - Φ′(0)) H`). For every rate `δ > 0` there is `ϱ₀`,
depending on `d`, `L ≥ 2`, `δ₁`, `δ` and `ϱ₁` only (chosen before the algebra, the chart and the
point), such that for every finite-dimensional C⋆-algebra, every tower (no volume bound), every
depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every chart `Φ` with T1,
every `A′` with `‖A′‖ < min (ρc / 8) (1 / (4 K η + 1))` (`K = 24 M / ρc²`, the ball of
`IsLayeredChart.linearizingMap_spec`) at which `D′(A′)` has (73) with a constant `K₄`, every fine
link `l` and value `u`, with `B = B₁ K₄ d L^{d+3} S_L(δ₁/2) L^{d+4} S(δ)`:
* (88), lines 3–4: `‖Σ_{l′} A′(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B ‖A′‖² ℓ(l)^{-3} ‖u‖`;
* (89): `‖Σ_{l′} (H D(A′))(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B η 2 K ‖A′‖³ ℓ(l)^{-3} ‖u‖` — journal p.
  291: the lane of round 19 reports the power `ε₃³` from the scan; review RV122 could not open the
  scan; the extract D.md:105 reads `ε₃²`; the compiled cubic bound implies the square bound for
  `ε₃ ≤ 1`. The same lane reports no sign between the two terms of (89) on the scan; the extract
  D.md:103 shows none either. Used: their difference, the sign forced by (87).
The proof of `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le` with the pairing of
`exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le_of_rate` and T1 of the chart in
place of T1 at (0.4); no guard `2 (R + 1) ≤ L N`. Not stated (as in the (0.4) form): that these
expressions are the derivatives of `⟨A′, Δ₁ H D(·)⟩` and `½ ⟨H D(·), Δ₁ H D(·)⟩`. -/
theorem exists_norm_curlForm_terms_fderiv_linearizingMap_le_of_rate [Nonempty ι]
    (hL : 2 ≤ L) {B₁ δ₁ ϱ₁ : ℝ} (hB₁ : 0 ≤ B₁) (hδ₁ : 0 < δ₁)
    (hKΔ : ∀ ϱ : ℝ, ϱ₁ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ (A' : ScaledSup (layerCurlScaling A L K N Ω)) (K₄ : ℝ), 0 ≤ K₄ →
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
            (c : retainedBonds L N K Ω j),
            ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
                Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun A' l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) *
              ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (D A')) l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) *
              (η * (2 * (24 * M / ρc ^ 2))) * ‖A'‖ ^ 3 *
              (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨ϱ₀, H⟩ := exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le_of_rate
    (ι := ι) (L := L) hL hB₁ hδ₁ hKΔ hδ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨ϱ₀, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₄ hA' hw0 l u ↦ ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖D A'‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2 := by
    rw [hD]
    exact (hDB A' (mem_ball_zero_iff.2 hA')).2.1
  have hHD : ‖towerFlatVariationalH A L K N Ω o (D A')‖ ≤
      η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) :=
    ((towerFlatVariationalH A L K N Ω o).le_opNorm _).trans
      (mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη)
  have hX1 : ∀ l', ‖ScaledSup.toFun A' l'‖ ≤ ‖A'‖ * (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg A')).1 le_rfl).1 l'
  have hX2 : ∀ l', ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (D A')) l'‖ ≤
      ‖towerFlatVariationalH A L K N Ω o (D A')‖ * (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg _)).1 le_rfl).1 l'
  have h1 := H ϱ hϱ A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw0 _ ‖A'‖ (norm_nonneg _) hX1 l u
  have h2 := H ϱ hϱ A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw0 _ _ (norm_nonneg _) hX2 l u
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ / 2 / 2 / 4) (by linarith)
  have h2' : 0 ≤ 1 + 2 / (δ / 2 / 2) := by
    have : 0 < δ / 2 / 2 := by linarith
    positivity
  refine ⟨h1.trans (le_of_eq (by ring)), h2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hHD (by positivity)) (norm_nonneg A')) (by positivity))
    (norm_nonneg u)).trans_eq (by ring)

open Classical in
/-- **CMP 102b P4c at the restricted curl form `Δ₁^c`, for every chart: (88) lines 3–4 and (89)**
(D.md:91–105 on the plaquettes of `Ω₀`, F.md:87–93; at the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the
chart constants are bound after the tower). A REDUCTION to the entry kernel of `Δ₁ H` (premise
`hKΔ`), to the kernel bound (161) (premise `hH`), to T1 (every `Φ` with the fields (1)–(2) of the
bundle reviewed by RV89) and to the bound (73) at the point `A′` (premise `hw0`, for
`D = linearizingMap (Φ - Φ′(0)) H`). For every rate `δ > 0` there is `ϱ₀` (from `d`, `L ≥ 2`, `δ₁`,
`δ₀`, `δ`, `ϱ₁`, `ϱH`; before the algebra, the chart and the point) such that, with
`c_p = 1_{p ⊂ Ω₀}`, `K = 24 M / ρc²` and `B = B₄ + 8 d B₆` (the constants of
`exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le_of_rate`), at every
`A′` with `‖A′‖ < min (ρc / 8) (1 / (4 K η + 1))` at which `D′(A′)` has (73):
* (88), lines 3–4: `‖∑_p c_p • (curl A′(p) * curl (H D′(A′)(δ_l u))(p))‖ ≤ B ‖A′‖² ℓ(l)^{-3} ‖u‖`;
* (89): `‖∑_p c_p • (curl (H D(A′))(p) * curl (H D′(A′)(δ_l u))(p))‖ ≤ B η 2 K ‖A′‖³ ℓ(l)^{-3} ‖u‖`
  — the power of the READING of the scan (journal p. 291): `ε₃³` after (89). READING. The lane of
  round 19 reports no sign between the two terms of (89) on the scan (journal p. 291); review RV122
  could not open the scan; the extract D.md:103 shows none either. Used: their difference, the sign
  forced by (87).
The form consumed by the derivative of `V` through the split (TowerRestrictedCurlFormPairing,
TowerActionSplitGradient). The proof of
`exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le` with the point
pairing and T1 of the chart; no guard `2 (R + 1) ≤ L N`. -/
theorem exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_linearizingMap_le_of_rate
    [Nonempty ι]
    (hL : 2 ≤ L) {B₁ δ₁ ϱ₁ : ℝ} (hB₁ : 0 ≤ B₁) (hδ₁ : 0 < δ₁)
    (hKΔ : ∀ ϱ : ℝ, ϱ₁ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀) (hδ₀ : 0 < δ₀)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρc M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ (A' : ScaledSup (layerCurlScaling A L K N Ω)) (K₄ : ℝ), 0 ≤ K₄ →
        ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
            (c : retainedBonds L N K Ω j),
            ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
                Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun A') p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) +
              8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
                ((L : ℝ) ^ (Fintype.card ι + 4) *
                  (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                    Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))))) *
              ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (D A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) +
              8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
                ((L : ℝ) ^ (Fintype.card ι + 4) *
                  (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                    Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))))) *
              (η * (2 * (24 * M / ρc ^ 2))) * ‖A'‖ ^ 3 *
              (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨ϱ₀, H⟩ :=
    exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le_of_rate
      (ι := ι) (L := L) hL hB₁ hδ₁ hKΔ hB₀ hδ₀ hH hδ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨ϱ₀, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₄ hA' hw0 l u ↦ ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖D A'‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2 := by
    rw [hD]
    exact (hDB A' (mem_ball_zero_iff.2 hA')).2.1
  have hHD : ‖towerFlatVariationalH A L K N Ω o (D A')‖ ≤
      η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) :=
    ((towerFlatVariationalH A L K N Ω o).le_opNorm _).trans
      (mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη)
  have hX1 : ∀ l', ‖ScaledSup.toFun A' l'‖ ≤ ‖A'‖ * (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg A')).1 le_rfl).1 l'
  have hX2 : ∀ l', ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (D A')) l'‖ ≤
      ‖towerFlatVariationalH A L K N Ω o (D A')‖ * (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg _)).1 le_rfl).1 l'
  have h1 := H ϱ hϱ A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw0 _ ‖A'‖ (norm_nonneg _) hX1 l u
  have h2 := H ϱ hϱ A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw0 _ _ (norm_nonneg _) hX2 l u
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ / 2 / 2 / 4) (by linarith)
  have h2' : 0 ≤ 1 + 2 / (δ / 2 / 2) := by
    have : 0 < δ / 2 / 2 := by linarith
    positivity
  have hC0 := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2) (by linarith)
  refine ⟨h1.trans (le_of_eq (by ring)), h2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hHD (by positivity)) (norm_nonneg A')) (by positivity))
    (norm_nonneg u)).trans_eq (by ring)

end Uniform

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b P4c at every step with the bundle: (88) lines 3–4 and (89)** (D.md:91–105; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN
THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d
and L only": `a`, `B`, `ϱ₀` depend on `d`, `L ≥ 2`, the kernel constants, the bundle constants
`(rS, BS)` and the algebra `A`. For every normalised step `S` with `IsStepChart L M₀ S rS BS`
(every `M₀`), every tower `M₀ ≤ N` (no guard `2 (R + 1) ≤ L N`), every depth, domain sequence with
`ϱ ≥ ϱ₀` and complete axial order, with `Φ` the retained rows of the composite of `S` and
`D = linearizingMap (Φ - Φ′(0)) H`, every `A′` of the layered ball of radius `a`, every fine link
`l` and value `u`: `‖Σ_{l′} A′(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B ‖A′‖² ℓ(l)^{-3} ‖u‖` and
`‖Σ_{l′} (H D(A′))(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B ‖A′‖³ ℓ(l)^{-3} ‖u‖`. A THEOREM on the bundle
(no further hypothesis): `exists_norm_curlForm_terms_fderiv_linearizingMap_le_of_rate` with the
kernel of `Δ₁ H` discharged (`Multiscale.exists_norm_curlForm_flatVariationalH_col_le`), T1 at a
step (`isLayeredChart_towerStepUnits_of_le`) and the (73) of
`exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits` at the rate `δ₀ / 2`. The
statement of `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le` for every step in
place of the (0.4) chart. A member of `IsBlockAverage` enters through the step of
`IsBlockAverage.exists_isStepChart` (LABEL 6, a READING). -/
theorem exists_norm_curlForm_terms_fderiv_linearizingMap_le_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
            retainedBonds L N K Ω j → A,
          D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun A' l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (D A')) l' *
            ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
              (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                  (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ D A'
                    (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, -, H⟩ :=
    exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits (ι := ι) (A := A) hL hrS hBS
  obtain ⟨a, ha, K₄, hK₄, ϱ₁, H₁⟩ := H (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀)
  obtain ⟨B₁, δ₁, ϱΔ, hB₁, hδ₁, HΔ⟩ :=
    Multiscale.exists_norm_curlForm_flatVariationalH_col_le ι hL
  have hKΔ : ∀ ϱ : ℝ, ϱΔ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
    fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' x ν c ↦
      HΔ ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho' hΩ.separated_of_one_le x ν c
  obtain ⟨ϱ₂, HP⟩ := exists_norm_curlForm_terms_fderiv_linearizingMap_le_of_rate (ι := ι)
    (L := L) hL hB₁ hδ₁ hKΔ (half_pos hδ₀)
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hrS hBS
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2 / 2 / 2 / 4) (by linarith)
  have h2 : 0 ≤ 1 + 2 / (δ₀ / 2 / 2 / 2) := by
    have : 0 < δ₀ / 2 / 2 / 2 := by linarith
    positivity
  have hT2 : 0 ≤ η * (2 * (24 * M / ρc ^ 2)) := by positivity
  refine ⟨min a (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
    lt_min ha (lt_min (by linarith) (by positivity)),
    B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
      ((L : ℝ) ^ (Fintype.card ι + 4) *
        (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4))))) *
      (1 + η * (2 * (24 * M / ρc ^ 2))), by positivity,
    max ϱ₁ (max ϱ₂ ϱc), fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ D hD A' hA' l u ↦ ?_⟩
  have hch : IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η := by
    rw [hΦ]
    exact Hc M₀ S hS ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) N K Mc Ω hΩ hN
      o ho ho'
  have hw0 := H₁ M₀ S hS ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' Φ hΦ A'
    (hA'.trans_le (min_le_left _ _))
  subst hD
  have h := HP ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) A N K Mc Ω hΩ o ho ho'
    Φ ρc M η hch _ rfl A' K₄ hK₄ (hA'.trans_le (min_le_right _ _)) hw0 l u
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hA0 := norm_nonneg A'
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hT2)) (pow_nonneg hA0 2))
      (by positivity)) (norm_nonneg u)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
      (pow_nonneg hA0 3)) (by positivity)) (norm_nonneg u)

end Step

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **Witness of P4c at the Lie mean `𝓜` of CMP 109 (0.10), a member that is not the (0.4)
average** (at a threshold `ω` of `IsLieMeanThreshold`, which exists at every rank `n ≥ 1`:
`isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): (88) lines 3–4 and (89) of
`exists_norm_curlForm_terms_fderiv_linearizingMap_le_towerStepUnits` TRANSFERRED to the member
`lieMeanExtendedBlockAverageMap ω L`, for one step `S` with the bundle and the agreement clause
(CMP 98 (63), (89) with `𝓜` in place of the printed average; a READING, not a printed object;
LABEL 6), on the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` for EVERY
`ϱ ≥ ϱ₀` (depth `1`, a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on
both levels, a complete axial order; its side `N ≥ 4 d + 7` gives `3 ≤ N`). WHAT IT DOES NOT SHOW:
that `S` differs from a step of (0.4) (not asserted; ruling 38 item 4 of the review RV117); that
`D′(A′)` or the two expressions are nonzero, or that the bounds are attained. The constants are
those of the step form: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L
only". -/
theorem exists_norm_curlForm_terms_fderiv_linearizingMap_le_lieMean_separated [Nonempty ι]
    {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (rS BS : ℝ),
      IsStepChart L 3 S rS BS ∧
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
      ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 3 ≤ N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
          ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →
              (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → (Matrix n n ℂ),
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) (j : Fin (1 + 1))
                (c : retainedBonds L N 1 Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) → (j : Fin (1 + 1)) →
              retainedBonds L N 1 Ω j → (Matrix n n ℂ),
            D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o) →
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : Matrix n n ℂ),
            ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun A' l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                  ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                    (fderiv ℂ D A'
                      (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
              B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
            ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (D A')) l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                  ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                    (fderiv ℂ D A'
                      (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩‖ ≤
              B * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨S, rS, BS, hS, hag⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart
  have hrS := hS.pos
  have hBS : 0 ≤ BS := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 0 < M := ⟨4, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hrS (hS.norm_le M hM.1)
  obtain ⟨a, ha, B, hB, ϱ₁, H⟩ :=
    exists_norm_curlForm_terms_fderiv_linearizingMap_le_towerStepUnits (ι := ι)
      (A := Matrix n n ℂ) hL hrS hBS
  refine ⟨S, rS, BS, hS, hag, a, ha, B, hB, ϱ₁, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hN3 : 3 ≤ N := by
    by_contra h
    exact not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega) hNg
  exact ⟨N, hN0, Ω, hΩ, hN3, hx, hz, hy, hr0, hr1, o, ho, ho',
    H 3 S hS ϱ hϱ N 1 1 Ω hΩ hN3 o ho ho'⟩

end Member

end LatticeGauge
