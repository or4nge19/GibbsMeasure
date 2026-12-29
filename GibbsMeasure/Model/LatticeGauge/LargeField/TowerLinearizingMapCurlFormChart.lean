/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRestrictedCurlForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapTransposeChart

/-!
# CMP 102b P4c: the pairing forms for every map with the bound (73); P6 for every chart

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. T.
Bałaban, CMP 102 (1985) 277, (87)–(90) (D.md:89–110). The pairing of a field of size `(-1)` with
`Δ₁ H D′(A′)(δ_l u)` (`exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le`,
TowerLinearizingMapCurlForm) and the pairing with the restricted `Δ₁^c H D′(A′)(δ_l u)`
(`exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le`,
TowerRestrictedCurlForm) read the (0.4) chart only through its (73)
(`exists_norm_fderiv_towerFlatLinearizingMap_single_le`, used once) and through the guard
`2 (R + 1) ≤ L N` and the ball that this (73) carries. Here they are stated for EVERY map `D` of the
layered space into the retained rows whose derivative at the point `A′` has the bound (73) at a
positive rate `δ` with a constant `K₄`: REDUCTIONS to the chart-free entry kernel of `Δ₁ H` (premise
`hKΔ`, the form of `Multiscale.exists_norm_curlForm_flatVariationalH_col_le` on domain sequences),
for the restricted pairing also to the kernel bound (161) of the flat `H` (premise `hH`, through
P6), and to (73) at `A′` (premise `hw0`), with no ball, no chart and no volume bound. P6 "for every
chart" (every `Φ` with the fields (1)–(2) of the bundle `IsLayeredChart` reviewed by RV89, with T2
`IsLayeredLinkAveraging` — premise `IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review RV122 as
a premise only together with T1 — and the locality of the rows on the cone of their link) is
compiled here as ONE statement, with (161) discharged and exported. The constants are explicit; at a
chart they are WEAKER THAN THE PRINT: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend
on d and L only".

* `exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le_of_rate`: the pairing with
  `Δ₁ H D′(A′)(δ_l u)` for every map with (73) at `A′`;
* `exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le_of_rate`: the
  pairing with the restricted `Δ₁^c H D′(A′)(δ_l u)` (`c_p = 1_{p ⊂ Ω₀}`) for every map with (73);
* `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_isLayeredChart`: P6 in functional form
  for every chart, one statement (T1, T2, the locality; (161) discharged and exported).
-/

@[expose] public section

open Finset Matrix NormedSpace

universe uA uE

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b P4c, the pairing with `Δ₁ H D′(A′)(δ_l u)`, for every map with the bound (73)**
((87)–(89) with (73), D.md:89–105; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed; the constant `K₄` of the map is bound after the tower: no
uniformity in `N`, `K`, `Ω` is asserted here). A REDUCTION to the entry kernel of `Δ₁ H` at
`(B₁, δ₁, ϱ₁)` (premise `hKΔ`: `|(Δ₁ H)((x, ν), c)| ≤ B₁ ℓ(x)⁻² m_c^{-d} e^{-δ₁ D(x̄, c₋)} m_c⁻¹`,
the form of the chart-free `Multiscale.exists_norm_curlForm_flatVariationalH_col_le` on domain
sequences) and to the bound (73) at the point `A′` (premise `hw0`: `‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄
‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖` for every link, value and row). For every rate `δ > 0` there
is `ϱ₀`, depending on `d`, `L ≥ 2`, `δ₁`, `δ` and `ϱ₁` only (chosen before the algebra, the map and
the field), such that for every finite-dimensional C⋆-algebra, every tower (no volume bound), every
depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every map `D` and point `A′`
with (73) at `A′`, every fine field `X` with `‖X(l′)‖ ≤ M ℓ(l′)⁻¹`, every fine link `l` and value
`u`: `‖Σ_{l′} X(l′) (Δ₁ H D′(A′)(δ_l u))(l′)‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖`,
`B = B₁ K₄ d L^{d+3} S_L(δ₁/2) L^{d+4} S(δ)`, `S(δ) = L (2 d (L (1 + 2 / (δ / 4)) S_L(δ / 16)))`,
`S_L = Multiscale.layerSumConst d L`. The proof of
`exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le` with the (0.4) (73) replaced by `hw0`
and the kernel by `hKΔ`; its guard `2 (R + 1) ≤ L N` and its ball are not needed (they served the
(0.4) (73) only). -/
theorem exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le_of_rate [Nonempty ι]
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
      ∀ (D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A) (A' : ScaledSup (layerCurlScaling A L K N Ω)) (K₄ : ℝ),
        0 ≤ K₄ →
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
        ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖X l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            X l' *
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
              M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  refine ⟨max ϱ₁ (max (max 2 (1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁))
      (max (1 + 8 * Fintype.card ι * Real.log L / δ₁)
        (1 + 64 * (Fintype.card ι + 4) * Real.log L / δ))),
    fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' D A' K₄ hK₄ hw0 X M hM hX l u ↦ ?_⟩
  have hϱ₁ : ϱ₁ ≤ ϱ := le_trans (le_max_left _ _) hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hϱ
  have hϱa : 1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱc : 1 + 8 * Fintype.card ι * Real.log L / δ₁ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱd : 1 + 64 * (Fintype.card ι + 4) * Real.log L / δ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hϱ1' : 0 < ϱ - 1 := by linarith
  have hνδ₁ : δ₁ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁ := by
    have h := le_sub_iff_add_le'.2 hϱa
    rw [div_le_iff₀ hδ₁] at h
    have h' : ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₁ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱ1']
      nlinarith
    linarith
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ δ₁ / 2 / 2 * (ϱ - 1) := by
    have h := le_sub_iff_add_le'.2 hϱc
    rw [div_le_iff₀ hδ₁] at h
    nlinarith
  have h64 := le_sub_iff_add_le'.2 hϱd
  rw [div_le_iff₀ hδ] at h64
  have hdl := mul_nonneg hd.le hlog
  have hθb : Real.log L / (ϱ - 1) ≤ δ / 2 / 2 := by
    rw [div_le_iff₀ hϱ1']
    nlinarith
  have hbδ : δ / 2 + ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ := by
    have h' : ((Fintype.card ι : ℝ) + 4) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱ1']
      nlinarith
    linarith
  have hcondb : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 4 / 2 * (ϱ - 1) := by
    nlinarith
  have hΔ := hKΔ ϱ hϱ₁ N K Mc Ω hΩ o ho ho'
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hW : 0 ≤ K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
      Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := by positivity
  have hw : ∀ j c, ‖fderiv ℂ D A'
      (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      (K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
        Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖) *
      Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := fun j c ↦
    (hw0 l u j c).trans (le_of_eq (by ring))
  have key := norm_sum_mul_matrix_towerFlatVariationalH_le hΩ hϱ1 o _ hB₁ hΔ
    (by linarith : (0 : ℝ) < δ₁ / 2) hνδ₁ hcondν (by linarith : (0 : ℝ) < δ / 2) hθb hbδ hcondb
    X hM hX _ l.site hW hw
  refine key.trans (le_of_eq ?_)
  have hℓ' : Multiscale.layerScale L K Ω l.site ≠ 0 := hℓ.ne'
  have e : Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
      Fintype.card ι * (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι *
        (Multiscale.layerScale L K Ω l.site ^ 4)⁻¹) =
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
    have h4 : Multiscale.layerScale L K Ω l.site ^ 4 =
        Multiscale.layerScale L K Ω l.site * Multiscale.layerScale L K Ω l.site ^ 3 := by ring
    calc Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
          Fintype.card ι * (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι *
            (Multiscale.layerScale L K Ω l.site ^ 4)⁻¹)
        = (Multiscale.layerScale L K Ω l.site * (Multiscale.layerScale L K Ω l.site)⁻¹) *
            (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
            (Multiscale.layerScale L K Ω l.site ^ Fintype.card ι /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) := by
          rw [h4, mul_inv]
          ring
      _ = (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
          rw [mul_inv_cancel₀ hℓ', div_self (pow_ne_zero _ hℓ'), one_mul, mul_one]
  rw [← e]
  ring

open Classical in
/-- **CMP 102b P4c at the restricted curl form `Δ₁^c`, the pairing, for every map with the bound
(73)** ((87)–(89) with (73) on the plaquettes of `Ω₀`, D.md:89–105, F.md:87–93; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; the constant `K₄`
of the map is bound after the tower: no uniformity in `N`, `K`, `Ω` is asserted here). A REDUCTION
to the entry kernel of `Δ₁ H` at `(B₁, δ₁, ϱ₁)` (premise `hKΔ`), to the kernel bound (161) of the
flat `H` at `(B₀, δ₀, ϱH)` (premise `hH`) and to the bound (73) at the point `A′` (premise `hw0`).
For every rate `δ > 0` there is `ϱ₀` (from `d`, `L ≥ 2`, `δ₁`, `δ₀`, `δ`, `ϱ₁` and `ϱH`; chosen
before the algebra, the map and the field) such that for every finite-dimensional C⋆-algebra, every
tower (no volume bound), every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial
order, every map `D` and point `A′` with (73) at `A′`, every fine field `X` with
`‖X(l′)‖ ≤ M ℓ(l′)⁻¹`, every fine link `l` and value `u`, with `c_p = 1_{p ⊂ Ω₀}`: `‖∑_p c_p • (curl
X(p) * curl (H D′(A′)(δ_l u))(p))‖ ≤ (B₄ + 8 d B₆) M ‖A′‖ ℓ(l)^{-3} ‖u‖` — the pairing
`⟨X, Δ₁^c H D′(A′) δ_l u⟩`. `B₄ = B₁ K₄ d L^{d+3} S_L(δ₁/2) L^{d+4} S(δ)` is the whole-torus pairing
(`exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le_of_rate`);
`B₆ = B₀ K₄ d L^{d+3} S_L(δ₀/2) L^{d+4} S(δ)` is P6
(`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate`) for the correction on the plaquettes
leaving `Ω₀`, a field of size `(-3)`. The proof of
`exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le` with these two point
forms; no guard `2 (R + 1) ≤ L N` and no ball. -/
theorem exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le_of_rate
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
      ∀ (D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A) (A' : ScaledSup (layerCurlScaling A L K N Ω)) (K₄ : ℝ),
        0 ≤ K₄ →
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
        ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖X l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) X p *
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
              M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨ϱ₄, H₄⟩ := exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le_of_rate
    (ι := ι) (L := L) hL hB₁ hδ₁ hKΔ hδ
  obtain ⟨ϱ₆, H₆⟩ := exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate (ι := ι)
    (L := L) hL hB₀ hδ₀ hH hδ
  refine ⟨max ϱ₄ (max ϱ₆ 2),
    fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' D A' K₄ hK₄ hw0 X M hM hX l u ↦ ?_⟩
  have hϱ4 : ϱ₄ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ2 : 2 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      W = ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
        (fderiv ℂ D A'
          (ScaledSup.ofFun _ (Pi.single l u)))) := ⟨_, rfl⟩
  have hXM : ∀ l', ‖X l'‖ ≤ M := fun l' ↦ (hX l').trans (mul_le_of_le_one_right hM
    (inv_le_one_of_one_le₀ (Multiscale.one_le_layerScale (k := K) (Ω := Ω) (by omega) _)))
  have hsplit := sum_smul_eq_sum_sub_sum_one_sub_smul
    (fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0)
    (fun p ↦ curl (Pi.single · 1) X p * curl (Pi.single · 1) W p)
  have hfull := sum_curl_mul_curl_eq_curlForm
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) X W
  have hcorr := sum_smul_curl_mul_curl_eq_sum_mul
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (fun p ↦ 1 - if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0) X W
  beta_reduce at hsplit hcorr
  have hF := norm_sum_sub_indicator_mul_curl_single_smul_curl_le hΩ hϱ2 X hM hXM
  have h1 := H₄ ϱ hϱ4 A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw0 X M hM hX l u
  have h2 := H₆ ϱ hϱ6 A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw0 _
    (8 * Fintype.card ι * M) (by positivity) hF l u
  rw [← hW] at h1 h2
  rw [← hW, hsplit, hfull, hcorr]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **CMP 102b P6 in functional form for every chart, ONE statement** ((90) line 2, D.md:107–110,
with (73), C.md:201; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after
the tower). WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART
against "depend on d and L only": the constants are explicit in the chart constants
`(ρT, C, ρc, M, η)`, `d`, `L`, `δ` and the constants `(B₀, δ₀, ϱH)` of (161); the algebra enters
only through the chart constants. The kernel bound (161) of the flat `H` is DISCHARGED
(`Multiscale.exists_norm_flatVariationalH_le`) and exported. A REDUCTION, per chart, to T2
(`IsLayeredLinkAveraging Φ ρT C`; premise `IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review
RV122 as a premise only together with T1), to `0 ≤ C`, to T1 (`IsLayeredChart Φ H ρc M η`: every `Φ`
with the fields (1)–(2) of the bundle reviewed by RV89) and to the locality of the rows on the cone
of their link (assumed at every field; read at `0` and at one field of the ball). For every rate
`δ ∈ (0, δ₀)` there is `ϱ₀`, depending on `d`, `L ≥ 2`, `δ` and the constants of (161) only (chosen
BEFORE the algebra and the chart), such that for every finite-dimensional C⋆-algebra, every tower
(no volume bound), every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order and
every chart `Φ` with these properties, with `D = linearizingMap (Φ - Φ′(0)) H` (`H` the flat `H`)
and the radius `a` and the constants `g, K, E, S, X` of
`exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart`, every `A′` with
`‖A′‖ < a`, every normed complex space `V`, every family `φ l′ : A →L[ℂ] V` with
`‖φ l′‖ ≤ M_φ ℓ(l′)⁻³`, every fine link `l` and value `u`: `‖Σ_{l′} φ l′ ((H D′(A′)(δ_l u))(l′))‖ ≤
B₀ (4 L C E) d L^{d+3} S_L(δ₀/2) L^{d+4} S(δ) M_φ ‖A′‖ ℓ(l)^{-3} ‖u‖`. The composition of the (73)
of `exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart` (`K₄ = 4 L C E`) with
`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate`. Before this statement, P6 for every
chart was one statement only at every step with the bundle. -/
theorem exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_isLayeredChart [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρT C ρc M η : ℝ),
        IsLayeredLinkAveraging Φ ρT C → 0 ≤ C →
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
        (∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ¬ ((towerIndex L N K j l.site = c.1.site ∨
              towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
          fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0) →
      ∀ g Kc E S X a : ℝ, g = (δ₀ - δ) / 2 → Kc = 24 * M / ρc ^ 2 →
        E = Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) →
        S = L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))) →
        X = Fintype.card ι * L * C * E * (B₀ * L * S) →
        a = min (min (min (ρc / 8) (1 / (4 * Kc * η + 1))) (1 / (2 * Kc * η + 1)))
          (min (min ρT ρc / 2) (1 / (8 * X + 1))) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (V : Type uE) [NormedAddCommGroup V] [NormedSpace ℂ V]
          (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A →L[ℂ] V) (MF : ℝ), 0 ≤ MF →
        (∀ l', ‖F l'‖ ≤ MF * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            F l' (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH A L K N Ω o)) A'
                (ScaledSup.ofFun _ (Pi.single l u)))) l')‖ ≤
            B₀ * (4 * L * C * E) * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) *
              MF * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, HH⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  have hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
    fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' x ν c ↦
      ((HH ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho'
        hΩ.separated_of_one_le).2.2 x ν c).1
  refine ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨ϱ₁, H₁⟩ := exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart
    (ι := ι) (L := L) hL hB₀ hH hδ hδδ₀
  obtain ⟨ϱ₂, H₂⟩ := exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate (ι := ι)
    (L := L) hL hB₀ hδ₀ hH hδ
  refine ⟨max ϱ₁ ϱ₂, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρT C ρc M η hT hC hch hloc g Kc E S
    X a hg hKc hE hS hX ha A' hA' V _ _ F MF hMF hF l u ↦ ?_⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  exact H₂ ϱ ((le_max_right _ _).trans hϱ) A N K Mc Ω hΩ o ho ho'
    (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o)) A'
    (4 * L * C * E) (by positivity)
    (H₁ ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρT C ρc M η hT hC hch hloc g Kc
      E S X a hg hKc hE hS hX ha A' hA') V F MF hMF hF l u

end Uniform

end LatticeGauge
