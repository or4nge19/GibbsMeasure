/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroFamilies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverRowWitnessCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OddCover
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedImageNorm

/-!
# The level-zero diagonal parameter products along the cover

QED3.tex 31a47c5 prop:rgcov-projected-system (l.12974–12981), proof l.13050–13051: "The
zero-level diagonal parameter products are unchanged, since cubes meeting their supports have
unique corresponding lifts." At level zero the diagonal family is `H_0(s)` (`levelZeroDiagonal`,
eq:local-level-zero-families l.7760–7763), whose entry at a chamber site `c` is the product of
`s_□` over `Cub(c)`, the cubes of side `s_c` meeting `K_c = {c' : |c' - c|_∞ ≤ 2L}`
(`levelZeroCubes`, l.7757–7759). Along the reduction `p` of the sites `(ℤ/N)^{n+1} → (ℤ/N₁)^{n+1}`
and of the cube indices `(ℤ/K)^{n+1} → (ℤ/K₁)^{n+1}` (`s_c K₁ = N₁`, `N₁ ∣ N`, `K₁ ∣ K`), `p`
maps `Cub(c)` onto `Cub(p c)`: a site within `2L` of `p c` lifts to a site within `2L` of `c`.
It is injective on `Cub(c)` when `s_c K = N`, `4L + 1 ≤ s_c` and `K₁ ≠ 1`: one coordinate
interval of `K_c` meets at most two consecutive cubes (l.7874–7875), whose indices stay distinct
modulo `K₁`.

* `AbelianGauge.OddCover.image_torusReduce_levelZeroCubes`: `p(Cub(c)) = Cub(p c)`;
* `AbelianGauge.OddCover.injOn_torusReduce_levelZeroCubes`: the lifts are unique;
* `AbelianGauge.OddCover.prod_levelZeroCubes_torusReduce`: the products are unchanged;
* `AbelianGauge.OddCover.isWeightedImage_levelZeroDiagonal_torusReduce`: on the cover,
  `H_0(p^* t)` is the weighted image of `H_0(t)` for every weight;
* `AbelianGauge.OddCover.periodize_levelZeroDiagonal_torusReduce`: the projection of
  `H_0(p^* t)` is `H_0(t)`.
-/

@[expose] public section

open Finset
open AffineSignedPerm (levelZeroCubes mem_levelZeroCubes natCast_val_div_eq_or_eq_add_one
  levelZeroDiagonal)
open LatticeGauge.Abelian (torusReduce torusReduce_apply)

namespace AbelianGauge.OddCover

variable {n : ℕ}

/-- **The cubes meeting `K_c` reduce onto the cubes meeting `K_{p c}`** (QED3.tex 31a47c5
l.13050–13051, the "corresponding lifts"): for `s_c K₁ = N₁`, `N₁ ∣ N` and `K₁ ∣ K`, the
reduction of the cube indices maps `Cub(c)` onto `Cub(p c)`. Cube indices commute with the
reduction (`cubeIndex_torusReduce`), the reduction does not increase the sup distance, and a site
within `2L` of `p c` lifts to a site within `2L` of `c` (add the minimal representative of the
difference). -/
theorem image_torusReduce_levelZeroCubes {N N₁ sc K K₁ L : ℕ} [NeZero N] [NeZero N₁]
    (hN₁ : sc * K₁ = N₁) (h : N₁ ∣ N) (hK : K₁ ∣ K) (x : Fin (n + 1) → ZMod N) :
    (levelZeroCubes sc K L x).image (torusReduce (Fin (n + 1)) hK) =
      levelZeroCubes sc K₁ L (torusReduce (Fin (n + 1)) h x) := by
  ext b
  rw [Finset.mem_image, mem_levelZeroCubes]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_levelZeroCubes.1 ha
    exact ⟨torusReduce (Fin (n + 1)) h c, (ZMod.torusSupDist_castHom_le h c x).trans hc,
      cubeIndex_torusReduce h hK hN₁ c⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨LatticeGauge.cubeIndex sc K (x + fun μ ↦
      (((c μ - torusReduce (Fin (n + 1)) h x μ).valMinAbs : ℤ) : ZMod N)),
      mem_levelZeroCubes.2 ⟨_, ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_, rfl⟩, ?_⟩
    · refine le_trans (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (n := N)
        (k := (c μ - torusReduce (Fin (n + 1)) h x μ).valMinAbs) ?_)
        ((ZMod.natAbs_valMinAbs_le_torusSupDist c _ μ).trans hc)
      simp only [Pi.add_apply, add_sub_cancel_left]
    · rw [← cubeIndex_torusReduce h hK hN₁]
      congr 1
      funext μ
      simp only [map_add, Pi.add_apply, torusReduce_apply, map_intCast, ZMod.coe_valMinAbs,
        add_sub_cancel]

/-- **The lifts are unique** (QED3.tex 31a47c5 l.13050–13051, "unique corresponding lifts"): when
the cubes of side `s_c` tile `(ℤ/N)^{n+1}` (`s_c K = N`), `4L + 1 ≤ s_c` and `K₁ ≠ 1`, the
reduction of the cube indices modulo `K₁ ∣ K` is injective on `Cub(c)`: in each coordinate the
cubes of `Cub(c)` take two consecutive indices (`natCast_val_div_eq_or_eq_add_one`,
l.7874–7875), which differ by `1 ≠ 0` modulo `K₁`. -/
theorem injOn_torusReduce_levelZeroCubes {N sc K K₁ L : ℕ} [NeZero N] (hN : sc * K = N)
    (hL : 4 * L + 1 ≤ sc) (hK : K₁ ∣ K) (hK₁ : K₁ ≠ 1) (x : Fin (n + 1) → ZMod N) :
    Set.InjOn (torusReduce (Fin (n + 1)) hK) (levelZeroCubes sc K L x) := by
  subst hN
  have hne : (1 : ZMod K₁) ≠ 0 := by
    have := ZMod.nontrivial_iff.2 hK₁
    exact one_ne_zero
  intro a ha a' ha' he
  obtain ⟨c, hc, rfl⟩ := mem_levelZeroCubes.1 (Finset.mem_coe.1 ha)
  obtain ⟨c', hc', rfl⟩ := mem_levelZeroCubes.1 (Finset.mem_coe.1 ha')
  funext μ
  have e : ZMod.castHom hK (ZMod K₁) ((((c μ).val / sc : ℕ)) : ZMod K) =
      ZMod.castHom hK (ZMod K₁) ((((c' μ).val / sc : ℕ)) : ZMod K) := congrFun he μ
  change ((((c μ).val / sc : ℕ)) : ZMod K) = ((((c' μ).val / sc : ℕ)) : ZMod K)
  rcases natCast_val_div_eq_or_eq_add_one hL ((ZMod.torusSupDist_le_iff.1 hc) μ) with h1 | h1 <;>
    rcases natCast_val_div_eq_or_eq_add_one hL ((ZMod.torusSupDist_le_iff.1 hc') μ) with
      h2 | h2 <;>
    rw [h1, h2] at e ⊢ <;> rw [map_add, map_one] at e <;>
    first
    | exact absurd (add_left_cancel (e.symm.trans (add_zero _).symm)) hne
    | exact absurd (add_left_cancel (e.trans (add_zero _).symm)) hne

/-- **The zero-level diagonal parameter products are unchanged** (QED3.tex 31a47c5
l.13050–13051): for parameters `t` on the cubes of the smaller torus, the product of `p^* t` over
`Cub(c)` is the product of `t` over `Cub(p c)`, for every site `c`, when `s_c K = N`,
`s_c K₁ = N₁`, `4L + 1 ≤ s_c` and `K₁ ≠ 1` (at `s_c = M` the print's `M ≥ L²`, `L ≥ 5`,
l.7875, give the first bound, and its `ℓ_1 / (LM) ≥ 13`, l.12926, gives `K₁ = ℓ_1 / M ≥ 13`).
Values in any commutative monoid. -/
theorem prod_levelZeroCubes_torusReduce {N N₁ sc K K₁ L : ℕ} [NeZero N] [NeZero N₁]
    (hN : sc * K = N) (hN₁ : sc * K₁ = N₁) (h : N₁ ∣ N) (hK : K₁ ∣ K) (hL : 4 * L + 1 ≤ sc)
    (hK₁ : K₁ ≠ 1) {M : Type*} [CommMonoid M] (t : (Fin (n + 1) → ZMod K₁) → M)
    (x : Fin (n + 1) → ZMod N) :
    ∏ a ∈ levelZeroCubes sc K L x, t (torusReduce (Fin (n + 1)) hK a) =
      ∏ b ∈ levelZeroCubes sc K₁ L (torusReduce (Fin (n + 1)) h x), t b := by
  rw [← image_torusReduce_levelZeroCubes hN₁ h hK x,
    Finset.prod_image (injOn_torusReduce_levelZeroCubes hN hL hK hK₁ x)]

/-- **`H_0` along the cover is the weighted image of `H_0`** (QED3.tex 31a47c5 l.13050–13051 at
the level of the operator; the parameter family `Õ(s) = O_2(p^* s)` of l.12953 for `O_2 = H_0`,
which reads no connection): on the cover `(ℤ/JN)^{n+1} → (ℤ/N)^{n+1}` with the cube indices
reduced modulo `K₁ ∣ K` (`s_c K = J N`, `s_c K₁ = N`, `4L + 1 ≤ s_c`, `K₁ ≠ 1`), `H_0(p^* t)` is
the `w`-weighted image of `H_0(t)` along `chamberProj J N`, for every weight `w`: its diagonal
entries are those of `H_0(t)` pulled back along the projection. -/
theorem isWeightedImage_levelZeroDiagonal_torusReduce {J N sc K K₁ L : ℕ} [NeZero J] [NeZero N]
    {s : Type*} [Fintype s] [DecidableEq s] (hN : sc * K = J * N) (hN₁ : sc * K₁ = N)
    (hK : K₁ ∣ K) (hL : 4 * L + 1 ≤ sc) (hK₁ : K₁ ≠ 1)
    (w : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (t : (Fin (n + 1) → ZMod K₁) → ℂ) :
    Matrix.IsWeightedImage (chamberProj J N) w
      (levelZeroDiagonal sc K L fun c ↦ t (torusReduce (Fin (n + 1)) hK c))
      (levelZeroDiagonal sc K₁ L t) := by
  have h1 := (Matrix.IsWeightedImage.one (π := chamberProj J N) (w := w)).diagonal_mul_mul_diagonal
    (fun b ↦ ∏ a ∈ levelZeroCubes sc K₁ L b.1.1, t a) fun _ ↦ 1
  simp only [Function.comp_def, Matrix.mul_one, Matrix.diagonal_one] at h1
  have hfun : (fun x : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
      ∏ a ∈ levelZeroCubes sc K L x.1.1, t (torusReduce (Fin (n + 1)) hK a)) =
      fun x ↦ ∏ a ∈ levelZeroCubes sc K₁ L (chamberProj J N x).1.1, t a :=
    funext fun x ↦ prod_levelZeroCubes_torusReduce hN hN₁ (Dvd.intro_left J rfl) hK hL hK₁ t x.1.1
  exact (congrArg (fun f : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s → ℂ ↦
    Matrix.IsWeightedImage (chamberProj J N) w (Matrix.diagonal f)
      (levelZeroDiagonal sc K₁ L t)) hfun).mpr h1

/-- **The projection of `H_0(p^* t)` is `H_0(t)`** (QED3.tex 31a47c5 l.13050–13051 at the level
of the operator, with the projected kernel eq:rgcov-signed-image-kernel l.12963–12966 as
`Matrix.periodize`): along a lift `σ` of the chamber sites at which the weight is `1`, the
periodization of `H_0(p^* t)` is `H_0(t)`, under the hypotheses of
`isWeightedImage_levelZeroDiagonal_torusReduce`. -/
theorem periodize_levelZeroDiagonal_torusReduce {J N sc K K₁ L : ℕ} [NeZero J] [NeZero N]
    {s : Type*} [Fintype s] [DecidableEq s] (hN : sc * K = J * N) (hN₁ : sc * K₁ = N)
    (hK : K₁ ∣ K) (hL : 4 * L + 1 ≤ sc) (hK₁ : K₁ ≠ 1)
    (w : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (t : (Fin (n + 1) → ZMod K₁) → ℂ)
    (σ : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s →
      ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s)
    (hσ : ∀ i, chamberProj J N (σ i) = i) (hw : ∀ i, w (σ i) = 1) :
    Matrix.periodize σ (chamberProj J N) w
        (levelZeroDiagonal sc K L fun c ↦ t (torusReduce (Fin (n + 1)) hK c)) =
      levelZeroDiagonal sc K₁ L t :=
  (isWeightedImage_levelZeroDiagonal_torusReduce hN hN₁ hK hL hK₁ w t).periodize_eq σ hσ hw

end AbelianGauge.OddCover
