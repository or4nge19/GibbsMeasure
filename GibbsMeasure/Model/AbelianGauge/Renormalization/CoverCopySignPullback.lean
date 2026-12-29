/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSeamPullback

/-!
# The sign of the copy and the pullback data on tori of sides `N ∣ T`

The premises of `weakenedDiracPrimitive_apply_eq_signed_of_cover`
(`Renormalization/DiracPrimitiveSignedCover`) that are geometry of the common lift (QED3.tex
31a47c5 prop:rgcov-common-lifts l.13070–13088; the period characters, l.12925–12930), at the unit
blocks `torusBlockIndex ℓ N_i` of two site tori of sides `ℓ N₁ ∣ ℓ N₂`, `N₂ = J N₁` with `J` odd:

* `OddCover.val_intCast_ediv_div`: `⌊((z / ℓ) mod M) / N₁⌋ = ⌊(z mod ℓ M) / (ℓ N₁)⌋`;
* `Extraction.copySign_latticeProj_latticeCoarse`: the sign `copySign` of the copy of `B_u` at the
  block of a covering site `z` is the antiperiodic sign `(-1)^{∑ ⌊(z mod ℓ N₂) / (ℓ N₁)⌋}` of the
  site torus;
* `Extraction.copySign_torusBlockIndex_eq_of_cubeIndex_mem`: the premise `hσ` at `σ = copySign`;
* `Extraction.exists_cubeIndex_mem_of_copySign_ne_zero`: the premise `hoff` at `σ = copySign`
  (the separation of the copies);
* `OddCover.linkPhaseC_chamberSeamField_signedPullback_of_eq`: the seam link field of the top
  torus is the signed pullback of the seam link field of the smaller torus, for a top side `T'`
  with `T' = J T`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

universe u v

namespace AbelianGauge

namespace OddCover

/-- **The deck cell of a block**: for a covering coordinate `a`, the deck cell
`⌊((a / ℓ) mod M) / N₁⌋` of its block of side `ℓ` on the torus of side `M`, read at the side
`N₁`, is the deck cell `⌊(a mod ℓ M) / (ℓ N₁)⌋` of `a` on the torus of side `ℓ M`, read at the
side `ℓ N₁`. -/
theorem val_intCast_ediv_div (ℓ M N₁ : ℕ) [NeZero ℓ] [NeZero M] [NeZero N₁] (a : ℤ) :
    ((a / (ℓ : ℤ) : ℤ) : ZMod M).val / N₁ = ((a : ℤ) : ZMod (ℓ * M)).val / (ℓ * N₁) := by
  have hℓ : (0 : ℤ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have hN : (0 : ℤ) < N₁ := by exact_mod_cast NeZero.pos N₁
  have h1 : (((a / (ℓ : ℤ) : ℤ) : ZMod M).val : ℤ) = a / ℓ % M := ZMod.val_intCast _
  have h2 : ((((a : ℤ) : ZMod (ℓ * M)).val : ℕ) : ℤ) = a % ((ℓ * M : ℕ) : ℤ) :=
    ZMod.val_intCast _
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Int.natCast_ediv, Int.natCast_ediv, h1, h2]
  push_cast
  have hd0 : 0 ≤ a / ℓ % M := Int.emod_nonneg _ hM.ne'
  have hd1 : a / ℓ % M < M := Int.emod_lt_of_pos _ hM
  have hr0 : 0 ≤ a % ℓ := Int.emod_nonneg _ hℓ.ne'
  have hr1 : a % ℓ < ℓ := Int.emod_lt_of_pos _ hℓ
  have e1 : (ℓ : ℤ) * (a / ℓ) + a % ℓ = a := Int.mul_ediv_add_emod a ℓ
  have e2 : (M : ℤ) * (a / ℓ / M) + a / ℓ % M = a / ℓ := Int.mul_ediv_add_emod (a / ℓ) M
  have p1 : (ℓ : ℤ) * (a / ℓ % M) ≤ ℓ * (M - 1) :=
    mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt hd1) hℓ.le
  have hmod : a % ((ℓ : ℤ) * M) = ℓ * (a / ℓ % M) + a % ℓ :=
    ((Int.ediv_emod_unique (q := a / ℓ / M) (mul_pos hℓ hM)).2
      ⟨by linear_combination e1 + (ℓ : ℤ) * e2,
      add_nonneg (mul_nonneg hℓ.le hd0) hr0, by linarith⟩).2
  have hu0 : 0 ≤ a / ℓ % M % N₁ := Int.emod_nonneg _ hN.ne'
  have hu1 : a / ℓ % M % N₁ < N₁ := Int.emod_lt_of_pos _ hN
  have e3 : (N₁ : ℤ) * (a / ℓ % M / N₁) + a / ℓ % M % N₁ = a / ℓ % M :=
    Int.mul_ediv_add_emod (a / ℓ % M) N₁
  have p2 : (ℓ : ℤ) * (a / ℓ % M % N₁) ≤ ℓ * (N₁ - 1) :=
    mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt hu1) hℓ.le
  have hdiv : ((ℓ : ℤ) * (a / ℓ % M) + a % ℓ) / (ℓ * N₁) = a / ℓ % M / N₁ :=
    ((Int.ediv_emod_unique (r := ℓ * (a / ℓ % M % N₁) + a % ℓ) (mul_pos hℓ hN)).2
      ⟨by linear_combination (ℓ : ℤ) * e3, add_nonneg (mul_nonneg hℓ.le hu0) hr0,
        by linarith⟩).1
  rw [hmod, hdiv]

/-- **The seam link field of the top torus is the signed pullback of the seam link field of the
smaller torus, for a top side `T' = J T`** ([CV1, §4.1]; QED3.tex 31a47c5 l.12925–12930):
`linkPhaseC_chamberSeamField_signedPullback` after the substitution `T' = J T`, with the
reduction `torusReduce` and the antiperiodic sign `e^{iπ ∑ ⌊x_μ / T⌋}` written out. -/
theorem linkPhaseC_chamberSeamField_signedPullback_of_eq {J T T' : ℕ} [NeZero J] [NeZero T]
    [NeZero T'] (hT : T' = J * T) (hTT : T ∣ T') (hJ : Odd J) {q : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) :
    linkPhaseC q (chamberSeamField T' αχ) =
      (fun c ↦ linkPhaseC q (chamberSeamField T αχ)
          (linkEquiv (Abelian.torusReduce (Fin 3) hTT (linkEquiv.symm c).1,
            (linkEquiv.symm c).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast T')
          (fun x : Fin 3 → ZMod T' ↦ Circle.exp (Real.pi * (∑ μ, (x μ).val / T : ℕ))) l : ℂ) := by
  subst hT
  exact linkPhaseC_chamberSeamField_signedPullback hJ hχ

end OddCover

namespace Extraction

open OddCover LatticeGauge.Abelian

/-- **The sign of the copy at the block of a covering site is the antiperiodic sign of the site
torus** ([CV1, §4.1]; QED3.tex 31a47c5 l.12925–12930, `χ(J_c w) = χ(w)` for odd `J_c`): for
`N₂ = J N₁` with `J` odd, a covering site `z` whose block of side `ℓ` lies in `B_u` (the
reduction to `(ℤ/N₁)³` injective on `B_u`), `copySign` of the copy of `B_u` at the reduction of
the block is `(-1)^{∑_μ ⌊(z_μ mod ℓ N₂) / (ℓ N₁)⌋}`
(`latticeFermionSign_mul_latticeFermionSign_mul_eq_fermionSign`, `val_intCast_ediv_div`). -/
theorem copySign_latticeProj_latticeCoarse {ℓ N₁ N₂ J : ℕ} [NeZero ℓ] [NeZero N₁] [NeZero N₂]
    [NeZero J] (hJ : Odd J) (hN₂ : N₂ = J * N₁) {Bu : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ))) {z : Fin 3 → ℤ}
    (hz : latticeCoarse ℓ z ∈ Bu) :
    copySign N₁ N₂ Bu (latticeProj N₂ (latticeCoarse ℓ z)) =
      (-1 : ℂ) ^ ∑ μ, (latticeProj (ℓ * N₂) z μ).val / (ℓ * N₁) := by
  subst hN₂
  rw [copySign_latticeProj (injOn_latticeProj_of_dvd (Dvd.intro_left J rfl) hBu) hz,
    latticeFermionSign_mul_latticeFermionSign_mul_eq_fermionSign hJ, fermionSign]
  exact congrArg _ (Finset.sum_congr rfl fun μ _ ↦ val_intCast_ediv_div ℓ (J * N₁) N₁ (z μ))

/-- PREMISES, said first: the sites over the cubes of `Ỹ` lie in `B`, the blocks of the sites of
`B` in `B_u`, the reduction to `(ℤ/N₁)³` is injective on `B_u`; `X̃ ⊆ Ỹ`; `N₂ = J N₁`, `J` odd.
**The sign `copySign` on the unit blocks over the copy of a polymer is the antiperiodic sign**
(the premise `hσ` of `weakenedDiracPrimitive_apply_eq_signed_of_cover` at the unit blocks
`torusBlockIndex ℓ N₂` and `σ = copySign N₁ N₂ B_u`; QED3.tex 31a47c5 l.12925–12930,
prop:rgcov-common-lifts l.13070–13088). -/
theorem copySign_torusBlockIndex_eq_of_cubeIndex_mem {ℓ N₁ N₂ J K₂ sc : ℕ} [NeZero ℓ]
    [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₂] [NeZero sc] (hJ : Odd J) (hN₂ : N₂ = J * N₁)
    (hK : sc * K₂ = ℓ * N₂) {Bu B Yt Xt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse ℓ z ∈ Bu)
    (hXt : Xt ⊆ Yt) {v : Fin 3 → ZMod (ℓ * N₂)}
    (hv : cubeIndex sc K₂ v ∈ Xt.image (latticeProj K₂)) :
    copySign N₁ N₂ Bu (torusBlockIndex ℓ N₂ v) = (-1 : ℂ) ^ ∑ μ, (v μ).val / (ℓ * N₁) := by
  obtain ⟨y, hy, hyv⟩ := mem_image.1 hv
  obtain ⟨z, hz, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK hyv.symm
  have hzB := hBY z (by rw [hz]; exact hXt hy)
  have hb : torusBlockIndex ℓ N₂ (latticeProj (ℓ * N₂) z) = latticeProj N₂ (latticeCoarse ℓ z) :=
    torusCoarse_latticeProj z
  rw [hb]
  exact copySign_latticeProj_latticeCoarse hJ hN₂ hBu (hBBu z hzB)

/-- PREMISES, said first: as in `copySign_torusBlockIndex_eq_of_cubeIndex_mem` (no oddness).
**The separation of the copies at the unit blocks** (the premise `hoff` of
`weakenedDiracPrimitive_apply_eq_signed_of_cover` at `σ = copySign N₁ N₂ B_u`; QED3.tex
31a47c5 prop:rgcov-common-lifts l.13070–13088, the proof of prop:rgcov-supported-rows
l.13150–13156): a unit block `c` of the top torus in the copy of `B_u` whose reduction is the
block of a site over the reduction of `X̃` is the block of a site over the copy of `X̃`. -/
theorem exists_cubeIndex_mem_of_copySign_ne_zero {ℓ N₁ N₂ K₁ K₂ sc : ℕ} [NeZero ℓ] [NeZero N₁]
    [NeZero N₂] [NeZero K₁] [NeZero K₂] [NeZero sc] (hN : N₁ ∣ N₂) (hK₁ : sc * K₁ = ℓ * N₁)
    (hK₂ : sc * K₂ = ℓ * N₂) {Bu B Yt Xt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B) (hBBu : ∀ z ∈ B, latticeCoarse ℓ z ∈ Bu)
    (hXt : Xt ⊆ Yt) {c : Fin 3 → ZMod N₂} (hc : copySign N₁ N₂ Bu c ≠ 0)
    (h : ∃ v, torusBlockIndex ℓ N₁ v = torusReduce (Fin 3) hN c ∧
      cubeIndex sc K₁ v ∈ Xt.image (latticeProj K₁)) :
    ∃ v, torusBlockIndex ℓ N₂ v = c ∧ cubeIndex sc K₂ v ∈ Xt.image (latticeProj K₂) := by
  obtain ⟨bt, hbt, rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hc)
  obtain ⟨v, hvb, hvc⟩ := h
  obtain ⟨y, hy, hyv⟩ := mem_image.1 hvc
  obtain ⟨z, hz, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₁ hyv.symm
  have hzB := hBY z (by rw [hz]; exact hXt hy)
  have hb₁ : torusBlockIndex ℓ N₁ (latticeProj (ℓ * N₁) z) = latticeProj N₁ (latticeCoarse ℓ z) :=
    torusCoarse_latticeProj z
  have hzbt : latticeCoarse ℓ z = bt := hBu (mem_coe.2 (hBBu z hzB)) (mem_coe.2 hbt) (by
    rw [← hb₁, hvb, torusReduce_latticeProj])
  have hb₂ : torusBlockIndex ℓ N₂ (latticeProj (ℓ * N₂) z) = latticeProj N₂ (latticeCoarse ℓ z) :=
    torusCoarse_latticeProj z
  refine ⟨latticeProj (ℓ * N₂) z, by rw [hb₂, hzbt], ?_⟩
  rw [cubeIndex_latticeProj hK₂, hz]
  exact mem_image_of_mem _ hy

end Extraction

end AbelianGauge
