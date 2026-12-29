/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapTransposeFunctional
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateMember

/-!
# CMP 102b P6 for every map with the bound (73), and at every step with the bundle

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–110): the second line `𝔇*(A′) H* F` of (90), tested
on `δ_l u`, is `Σ_{l′} F(l′) (H D′(A′) δ_l u)(l′)`. The present statements of P6
(`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`, TowerLinearizingMapTranspose; its
functional form `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le`) read the (0.4) chart only
through its (73) (`exists_norm_fderiv_towerFlatLinearizingMap_single_le`, used once) and through
the guard `2 (R + 1) ≤ L N` that this (73) carries. Here P6 is stated for EVERY map `D` of the
layered space into the retained rows whose derivative at `A′` has the bound (73) at a positive rate
`δ` with a constant `K₄`: a REDUCTION to (161) (premise `hH`) and to (73) at `A′` (premise `hw0`),
at one point `A′`, with no ball, no chart and no volume bound. "P6 for every chart" (every `Φ`
with the fields (1)–(2) of the bundle `IsLayeredChart` reviewed by RV89, T2 and the locality) is
its composition with `exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart`;
the composition is compiled at every normalised step with the bundle, with (161) and (73)
discharged. The constant is `B₁ K₄ d L^{d+3} S_L(δ₁/2) L^{d+4} S(δ)`, explicit, `(B₁, δ₁)` of
(161). At a step the constants are WEAKER THAN THE PRINT: S4 COMPILED AT A FIXED GROUP (a
READING); PART against "depend on d and L only".

* `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate` (**P6, functional form, for every
  map with (73)**): families `φ l′ : A →L[ℂ] E` of size `(-3)`, any normed complex space `E`;
* `exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate` (**P6, multiplication form**): its
  corollary at `E = A`, `φ l′ = F(l′) ·` (`‖F(l′) ·‖ ≤ ‖F(l′)‖`);
* `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_towerStepUnits`: the functional P6 at every
  step with `IsStepChart`, every tower `M₀ ≤ N`, a THEOREM on the bundle;
* `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_lieMean_separated`: the witness at the Lie
  mean `𝓜` (`M₀ = 3`, LABEL 6) on the separated two-layer sequence.
-/

@[expose] public section

open Finset Matrix NormedSpace

universe uA uE

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b P6 in functional form, for every map with the bound (73)** (D.md:107–110; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; the constant `K₄`
of the map is bound after the tower: no uniformity in `N`, `K`, `Ω` is asserted here). A REDUCTION
to the kernel bound (161) of the flat `H` at `(B₁, δ₁, ϱH)` (premise `hH`) and to the bound (73) at
the point `A′` (premise `hw0`: `‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`
for every link, value and row). For every rate `δ > 0` there is `ϱ₀`, depending on `d`, `L ≥ 2`,
`δ₁`, `δ` and `ϱH` only (chosen before the algebra, the map and the field), such that for every
finite-dimensional C⋆-algebra, every tower (no volume bound), every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order, every map `D` and point `A′` with (73) at `A′`, EVERY
normed complex space `E` and every family `φ l′ : A →L[ℂ] E` with `‖φ l′‖ ≤ M ℓ(l′)⁻³` (size
`(-3)`), every fine link `l` and value `u`: `‖Σ_{l′} φ l′ ((H D′(A′)(δ_l u))(l′))‖ ≤ B M ‖A′‖
ℓ(l)^{-3} ‖u‖`, `B = B₁ K₄ d L^{d+3} S_L(δ₁/2) L^{d+4} S(δ)`,
`S(δ) = L (2 d (L (1 + 2 / (δ / 4)) S_L(δ / 16)))`, `S_L = Multiscale.layerSumConst d L`: the second
line `𝔇*(A′) H* F` of (90), of size `O(1) ε₃ |F|_(-3) (L^j η)^{-3}` with `ε₃ ↦ ‖A′‖`. The proof of
`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le` with the (0.4) (73) replaced by `hw0`; its
guard `2 (R + 1) ≤ L N` is not needed (it served the (0.4) (73) only). -/
theorem exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate [Nonempty ι]
    (hL : 2 ≤ L) {B₁ δ₁ ϱH : ℝ} (hB₁ : 0 ≤ B₁) (hδ₁ : 0 < δ₁)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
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
        ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
          (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A →L[ℂ] E) (M : ℝ), 0 ≤ M →
        (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            F l' (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)))) l')‖ ≤
            B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) *
              M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  refine ⟨max ϱH (max (max 2 (1 + 2 * (Fintype.card ι + 3) * Real.log L / δ₁))
      (max (1 + 8 * Fintype.card ι * Real.log L / δ₁)
        (1 + 64 * (Fintype.card ι + 4) * Real.log L / δ))),
    fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' D A' K₄ hK₄ hw0 E _ _ F M hM hF l u ↦ ?_⟩
  have hϱH : ϱH ≤ ϱ := le_trans (le_max_left _ _) hϱ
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
  have hker := fun x ν c ↦ hH ϱ hϱH N K Mc Ω hΩ o ho ho' x ν c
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
  have hXΔ : ∀ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖F l'‖ * ‖((1 : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
          (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) *ᵥ
          fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
          ((l'.site, l'.dir), ())‖ ≤
        M * B₁ * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l'.site)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := fun l' c ↦ by
    rw [one_mulVec]
    have hℓ3 : 0 ≤ M * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹ := by
      have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
        l'.site
      positivity
    exact (mul_le_mul (hF l') (hker l'.site l'.dir c) (norm_nonneg _) hℓ3).trans
      (le_of_eq (by ring))
  have key := norm_sum_clm_matrix_towerFlatVariationalH_le hΩ hϱ1 o 1 hB₁
    (by linarith : (0 : ℝ) < δ₁ / 2) hνδ₁ hcondν (by linarith : (0 : ℝ) < δ / 2) hθb hbδ hcondb
    F hM hXΔ _ l.site hW hw
  have hsum1 : ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, F l'
      (∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
        (1 : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
          (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (fderiv ℂ D A'
            (ScaledSup.ofFun _ (Pi.single l u)))) ⟨b.1.1, b.1.2⟩) =
      ∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι, F l'
        (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (fderiv ℂ D A'
            (ScaledSup.ofFun _ (Pi.single l u)))) l') :=
    Finset.sum_congr rfl fun l' _ ↦ congrArg (F l') (by simp [Matrix.one_apply])
  rw [← hsum1]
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

/-- **CMP 102b P6, multiplication form, for every map with the bound (73)** (D.md:107–110; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; the constant
`K₄` of the map is bound after the tower: no uniformity in `N`, `K`, `Ω` is asserted here): the
statement of `exists_norm_sum_mul_towerFlatVariationalH_fderiv_le` (TowerLinearizingMapTranspose)
for every map `D` with (73) at `A′` in place of the (0.4) linearising map, a REDUCTION to (161)
(premise `hH`) and to (73) at `A′` (premise `hw0`), with the explicit constant
`B = B₁ K₄ d L^{d+3} S_L(δ₁/2) L^{d+4} S(δ)` and no volume bound: for a fine field `F` with
`‖F(l′)‖ ≤ M ℓ(l′)⁻³`, `‖Σ_{l′} F(l′) (H D′(A′)(δ_l u))(l′)‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖`. The
corollary of `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate` at `E = A` and
`φ l′ = ContinuousLinearMap.mul ℂ A (F l′)`, `‖φ l′‖ ≤ ‖F(l′)‖`. -/
theorem exists_norm_sum_mul_towerFlatVariationalH_fderiv_le_of_rate [Nonempty ι]
    (hL : 2 ≤ L) {B₁ δ₁ ϱH : ℝ} (hB₁ : 0 ≤ B₁) (hδ₁ : 0 < δ₁)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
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
        ∀ (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            F l' * ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)))) l'‖ ≤
            B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) *
              M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨ϱ₀, H⟩ := exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate (ι := ι) (L := L)
    hL hB₁ hδ₁ hH hδ
  refine ⟨ϱ₀, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' D A' K₄ hK₄ hw F M hM hF l u ↦ ?_⟩
  have h := H ϱ hϱ A N K Mc Ω hΩ o ho ho' D A' K₄ hK₄ hw A
    (fun l' ↦ ContinuousLinearMap.mul ℂ A (F l')) M hM
    (fun l' ↦ (ContinuousLinearMap.opNorm_mul_apply_le ℂ A (F l')).trans (hF l')) l u
  simpa only [ContinuousLinearMap.mul_apply'] using h

end Uniform

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P6 in functional form at every step with the bundle** (D.md:107–110; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE
PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L
only": `a`, `B`, `ϱ₀` depend on `d`, `L ≥ 2`, the constants of (161), the bundle constants
`(rS, BS)` and the algebra `A` (through T1 and T2 for a variable step). For every normalised step
`S` with `IsStepChart L M₀ S rS BS` (every `M₀`), every tower `M₀ ≤ N` (no guard
`2 (R + 1) ≤ L N`), every depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order, with `Φ`
the retained rows of the composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`, every `A′` of
the layered ball of radius `a`, every normed complex space `E` and family `φ l′ : A →L[ℂ] E` of
size `(-3)`: `‖Σ_{l′} φ l′ ((H D′(A′)(δ_l u))(l′))‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖`. A THEOREM on the
bundle (no further hypothesis): `exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate` at
the (73) of `exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits` at the rate `δ₀ / 2`
(`δ₀` of (161)), with the same (161). The statement of
`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le` for every step in place of the (0.4)
chart. A member of `IsBlockAverage` enters through the step of `IsBlockAverage.exists_isStepChart`
(LABEL 6, a READING). -/
theorem exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_towerStepUnits [Nonempty ι]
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
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
          (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A →L[ℂ] E) (M : ℝ), 0 ≤ M →
        (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site ^ 3)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            F l' (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
              (fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH A L K N Ω o)) A'
                (ScaledSup.ofFun _ (Pi.single l u)))) l')‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, H⟩ :=
    exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits (ι := ι) (A := A) hL hrS hBS
  obtain ⟨a, ha, K₄, hK₄, ϱ₁, H₁⟩ := H (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀)
  obtain ⟨ϱ₂, HP⟩ := exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_of_rate (ι := ι)
    (L := L) hL hB₀ hδ₀ hH (half_pos hδ₀)
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2 / 2 / 2 / 4) (by linarith)
  have h2 : 0 ≤ 1 + 2 / (δ₀ / 2 / 2 / 2) := by
    have : 0 < δ₀ / 2 / 2 / 2 := by linarith
    positivity
  refine ⟨a, ha, B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
      ((L : ℝ) ^ (Fintype.card ι + 4) *
        (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4))))), by positivity,
    max ϱ₁ ϱ₂, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ A' hA' E _ _ F M hM hF l u ↦ ?_⟩
  exact HP ϱ ((le_max_right _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ A' K₄ hK₄
    (H₁ M₀ S hS ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' Φ hΦ A' hA') E F M hM hF l u

end Step

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **Witness of P6 in functional form at the Lie mean `𝓜` of CMP 109 (0.10), a member that is not
the (0.4) average** (at a threshold `ω` of `IsLieMeanThreshold`, which exists at every rank `n ≥ 1`:
`isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): the functional P6 of
`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_towerStepUnits` TRANSFERRED to the member
`lieMeanExtendedBlockAverageMap ω L`, for one step `S` with the bundle and the agreement clause
(CMP 98 (63), (89) with `𝓜` in place of the printed average; a READING, not a printed object;
LABEL 6), on the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` for EVERY
`ϱ ≥ ϱ₀` (depth `1`, a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on
both levels, a complete axial order; its side `N ≥ 4 d + 7` gives `3 ≤ N`). WHAT IT DOES NOT SHOW:
that `S` differs from a step of (0.4) (not asserted; ruling 38 item 4 of the review RV117); that
the pairing is nonzero or that the bound is attained. The constants are those of the step form:
S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only". -/
theorem exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_lieMean_separated [Nonempty ι]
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
              (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix n n ℂ,
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) (j : Fin (1 + 1))
                (c : retainedBonds L N 1 Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
          ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
            (F : LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ →L[ℂ] E) (M : ℝ), 0 ≤ M →
          (∀ l', ‖F l'‖ ≤ M * (Multiscale.layerScale L 1 Ω l'.site ^ 3)⁻¹) →
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : Matrix n n ℂ),
            ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              F l' (ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o)) A'
                  (ScaledSup.ofFun _ (Pi.single l u)))) l')‖ ≤
              B * M * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨S, rS, BS, hS, hag⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart
  have hrS := hS.pos
  have hBS : 0 ≤ BS := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 0 < M := ⟨4, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hrS (hS.norm_le M hM.1)
  obtain ⟨a, ha, B, hB, ϱ₁, H⟩ :=
    exists_norm_sum_clm_towerFlatVariationalH_fderiv_le_towerStepUnits (ι := ι)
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
