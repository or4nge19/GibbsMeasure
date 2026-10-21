/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorReflectionPositivity
public import GibbsMeasure.Model.AbelianGauge.ChamberLawReflection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Torus

/-!
# The boundary characters of the rectangular torus as backgrounds

A fermion boundary character of the rectangular torus `∏ᵢ ℤ/Lᵢ` of sides `L : Fin (n + 1) → ℕ`,
`Lᵢ ≥ 1` (the coordinate tori `C(n₁, n₂, n₃)` of LPM1; the cubic torus of side `L₀` is
`L = fun _ ↦ L₀`), is `χ(L_ν e_ν) = (-1)^{c {ν}}`. It is realized by the background link field
`cubicBackground L c = (-1)^{seam c}`: `-1` on the links crossing the seam `x_ν = -1 → 0` of each
direction `ν` with odd `c {ν}` (the seam cochain of `CubicalCochain.Torus`); its holonomy around
the coordinate cycle in direction `ν` is `(-1)^{c {ν}}` (`prod_cubicBackground_line`). The
antiperiodic tori of [M], [Q] are `c = 1`.

On the even cubic torus `(ℤ/2N)ⁿ⁺¹` (sides `fun _ ↦ 2 * N`), at the coordinate link and site
mirrors `x_μ = -1/2` and `x_μ = 0`, a character with `c {μ}` odd is admissible: its background is
the background of the character with `c {μ}` lowered by one, which is reflection invariant and
trivial on the cut links, times the seam of the mirror, up to a gauge transformation
(`cubicBackground_eq_mul_torusLink_seam`, `cubicBackground_eq_mul_torusSite_seam`). Hence the law
`chamberLaw` with background `cubicBackground (fun _ ↦ 2 * N) c` is reflection positive at these
mirrors (`isReflectionPositiveOn_chamberLaw_cubicBackground_torusLink`, `…_torusSite`). If
`c {μ}` is even, no decomposition of this form exists: the holonomy around the cycle normal to the
mirror is `1` for the background, `-1` for the seam times any admissible background
(`not_exists_admissible_torusLink`, `not_exists_admissible_torusSite`).

## References

* [M] the QED₃ manuscript, Definition 4.2.
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.1.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell LatticeGauge AffineSignedPerm
  MeasureTheory.GibbsMeasure

/-! ### The coordinate reflections on a coordinate axis -/

namespace MeasureTheory.GibbsMeasure

variable {d N : ℕ}

/-- The link reflection maps the coordinate axis `t e_μ` to itself: `t ↦ -1 - t`. -/
theorem torusReflAt_single (μ : Fin d) (t : ZMod (2 * N)) :
    torusReflAt N μ (Pi.single μ t) = Pi.single μ (-1 - t) := by
  ext i
  rcases eq_or_ne i μ with rfl | hi
  · rw [torusReflAt_apply_self, Pi.single_eq_same, Pi.single_eq_same]
  · rw [torusReflAt_apply_of_ne hi, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]

end MeasureTheory.GibbsMeasure

/-! ### The seams and reflections of the coordinate mirrors on links -/

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ} {N : ℕ} [NeZero N]

/-- The seam of the link mirror on a link of the normal direction: `-1` exactly from
`x_μ = N - 1` to `x_μ = N`. -/
theorem torusLink_seam_linkEquiv_self (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) :
    (torusLink N μ).seam (linkEquiv (x, μ)) = if (x μ).val + 1 = N then -1 else 1 := by
  have hs : (linkEquiv (x, μ) :
      CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1).site = x := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [val_torusLink_height]
  simp only [torusLink_normal, torusLink_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_same]
  have hx := (x μ).val_lt
  split_ifs <;> first | rfl | omega

/-- The seam of the link mirror is trivial on the links transverse to the normal. -/
theorem torusLink_seam_linkEquiv_of_ne {μ ν : Fin (n + 1)} (hν : ν ≠ μ)
    (x : Fin (n + 1) → ZMod (2 * N)) :
    (torusLink N μ).seam (linkEquiv (x, ν)) = 1 := by
  have hs : (linkEquiv (x, ν) :
      CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1).site = x := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [val_torusLink_height]
  simp only [torusLink_normal, torusLink_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_of_ne hν]
  have hx := (x μ).val_lt
  split_ifs <;> first | rfl | omega

/-- The seam of the site mirror on a link of the normal direction: `-1` exactly from `x_μ = N`
to `x_μ = N + 1`. -/
theorem torusSite_seam_linkEquiv_self (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) :
    (torusSite N μ).seam (linkEquiv (x, μ)) = if (x μ).val = N then -1 else 1 := by
  have hs : (linkEquiv (x, μ) :
      CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1).site = x := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [val_torusSite_height]
  simp only [torusSite_normal, torusSite_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_same]
  have hx := (x μ).val_lt
  split_ifs <;> first | rfl | omega

/-- The seam of the site mirror is trivial on the links transverse to the normal. -/
theorem torusSite_seam_linkEquiv_of_ne {μ ν : Fin (n + 1)} (hν : ν ≠ μ)
    (x : Fin (n + 1) → ZMod (2 * N)) :
    (torusSite N μ).seam (linkEquiv (x, ν)) = 1 := by
  have hs : (linkEquiv (x, ν) :
      CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1).site = x := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [val_torusSite_height]
  simp only [torusSite_normal, torusSite_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_of_ne hν]
  have hx := (x μ).val_lt
  split_ifs <;> first | rfl | omega

/-- The photon reflection of the link mirror is `torusReflAt`: `x_μ ↦ -1 - x_μ`. -/
theorem torusLink_photon_toFun (μ : Fin (n + 1)) :
    (torusLink N μ).photon.toLatticeReflection.toFun = torusReflAt N μ := by
  rw [torusLink_photon, SplitReflection.congrSteps_toFun]
  rfl

/-- The photon reflection of the link mirror fixes the directions. -/
theorem torusLink_photon_dirs (μ : Fin (n + 1)) :
    (torusLink N μ).photon.toLatticeReflection.dirs = Equiv.refl _ := by
  rw [torusLink_photon, SplitReflection.congrSteps_dirs]
  rfl

/-- The photon reflection of the link mirror reverses exactly the normal direction. -/
theorem torusLink_photon_sign (μ : Fin (n + 1)) :
    (torusLink N μ).photon.toLatticeReflection.sign = fun i ↦ if i = μ then -1 else 1 := by
  rw [torusLink_photon, SplitReflection.congrSteps_sign]
  rfl

/-- The photon reflection of the link mirror cuts the cells cut by `torusReflAt`. -/
theorem torusLink_photon_cut (μ : Fin (n + 1)) (k : ℕ) :
    (torusLink N μ).photon.toLatticeReflection.cut k =
      (LatticeReflection.torusLink N μ).cut k := by
  rw [torusLink_photon, SplitReflection.congrSteps_cut]
  rfl

/-- The photon reflection of the site mirror is `hatReflAt`: `x_μ ↦ -x_μ`. -/
theorem torusSite_photon_toFun (μ : Fin (n + 1)) :
    (torusSite N μ).photon.toLatticeReflection.toFun = hatReflAt N μ := by
  rw [torusSite_photon, SplitReflection.congrSteps_toFun]
  rfl

/-- The photon reflection of the site mirror fixes the directions. -/
theorem torusSite_photon_dirs (μ : Fin (n + 1)) :
    (torusSite N μ).photon.toLatticeReflection.dirs = Equiv.refl _ := by
  rw [torusSite_photon, SplitReflection.congrSteps_dirs]
  rfl

/-- The photon reflection of the site mirror reverses exactly the normal direction. -/
theorem torusSite_photon_sign (μ : Fin (n + 1)) :
    (torusSite N μ).photon.toLatticeReflection.sign = fun i ↦ if i = μ then -1 else 1 := by
  rw [torusSite_photon, SplitReflection.congrSteps_sign]
  rfl

/-- The site mirror cuts no cell. -/
theorem torusSite_photon_cut (μ : Fin (n + 1)) (k : ℕ) :
    (torusSite N μ).photon.toLatticeReflection.cut k = ∅ := by
  rw [torusSite_photon, SplitReflection.congrSteps_cut]
  exact LatticeReflection.torusSite_cut μ

end AffineSignedPerm.MirrorHeight

namespace AbelianGauge

variable {n : ℕ}

section Background

variable (L : Fin (n + 1) → ℕ)

/-- **The background of a boundary character of the rectangular torus** of sides `L`:
`(-1)^{seam c}`, i.e. `-1` on the links crossing the seam `x_ν = -1 → 0` of each direction `ν`
with odd `c {ν}`. -/
noncomputable def cubicBackground (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) :
    CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle :=
  fun b ↦ (-1 : Circle) ^ seam (n := L) c b

/-- **The holonomy of the background** around the coordinate cycle of the `1`-subset `I` through
`x` is `(-1)^{c I}`: the background realizes the character `χ(L_ν e_ν) = (-1)^{c {ν}}`. -/
theorem prod_cubicBackground_line [∀ i, NeZero (L i)] (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (x : ∀ i, ZMod (L i)) (I : Set.powersetCard (Fin (n + 1)) 1) :
    ∏ y ∈ Finset.univ.filter (fun y : ∀ i, ZMod (L i) ↦
        ∀ i ∉ (I : Finset (Fin (n + 1))), y i = x i), cubicBackground L c ⟨y, I⟩ =
      (-1 : Circle) ^ c I := by
  have hpow : ∀ (s : Finset (∀ i, ZMod (L i))) (f : (∀ i, ZMod (L i)) → ℤ),
      ∏ y ∈ s, (-1 : Circle) ^ f y = (-1 : Circle) ^ ∑ y ∈ s, f y := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have h := congrFun (periods_seam (n := L) x c) I
  rw [periods_apply] at h
  rw [← h, ← hpow]
  exact Finset.prod_congr (by congr) fun _ _ ↦ rfl

/-- The background on the link `x → x + e ν`: `(-1)^{c {ν}}` on the seam `x_ν = -1`, `1`
elsewhere. -/
theorem cubicBackground_linkEquiv (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (x : ∀ i, ZMod (L i)) (ν : Fin (n + 1)) :
    cubicBackground L c (linkEquiv (x, ν)) =
      if x ν = -1 then (-1 : Circle) ^ c (Set.powersetCard.ofSingleton ν) else 1 := by
  rw [cubicBackground, seam_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h1 ν (Finset.mem_singleton_self ν)) h2
  · exact absurd (fun i hi ↦ (Finset.mem_singleton.1 hi) ▸ h2) h1
  · rfl

/-- The background is trivial on the links of a direction `ν` with even `c {ν}`. -/
theorem cubicBackground_linkEquiv_of_even {c : Set.powersetCard (Fin (n + 1)) 1 → ℤ}
    {ν : Fin (n + 1)} (hc : Even (c (Set.powersetCard.ofSingleton ν)))
    (x : ∀ i, ZMod (L i)) :
    cubicBackground L c (linkEquiv (x, ν)) = 1 := by
  rw [cubicBackground_linkEquiv, hc.neg_one_zpow, ite_self]

end Background

variable (N : ℕ) [NeZero N]

/-! ### Holonomies around the coordinate cycles through `0` -/

/-- A gauge link field has trivial holonomy around the coordinate cycle `t ↦ t e_μ`. -/
theorem prod_gaugeLinkField_single (g : (Fin (n + 1) → ZMod (2 * N)) → Circle)
    (μ : Fin (n + 1)) :
    ∏ t : ZMod (2 * N),
      gaugeLinkField (cubicTorusProjHom (n + 1) N) g (linkEquiv (Pi.single μ t, μ)) = 1 := by
  simp only [gaugeLinkField_linkEquiv, cubicTorusProjHom_single, ← Pi.single_add]
  have h : ∏ t : ZMod (2 * N), g (Pi.single μ (t + 1)) = ∏ t, g (Pi.single μ t) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, h, inv_mul_cancel]

/-- The seam of the link mirror has holonomy `-1` around the coordinate cycle normal to it. -/
theorem prod_torusLink_seam_single (μ : Fin (n + 1)) :
    ∏ t : ZMod (2 * N), (MirrorHeight.torusLink N μ).seam (linkEquiv (Pi.single μ t, μ)) =
      -1 := by
  have hN := NeZero.pos N
  have h : ∀ t : ZMod (2 * N), t.val + 1 = N ↔ t = ((N - 1 : ℕ) : ZMod (2 * N)) := fun t ↦ by
    rw [ZMod.eq_natCast_iff_val_eq (by omega)]
    omega
  simp only [MirrorHeight.torusLink_seam_linkEquiv_self, Pi.single_eq_same, h]
  simp

/-- The seam of the site mirror has holonomy `-1` around the coordinate cycle normal to it. -/
theorem prod_torusSite_seam_single (μ : Fin (n + 1)) :
    ∏ t : ZMod (2 * N), (MirrorHeight.torusSite N μ).seam (linkEquiv (Pi.single μ t, μ)) =
      -1 := by
  have hN := NeZero.pos N
  have h : ∀ t : ZMod (2 * N), t.val = N ↔ t = (N : ZMod (2 * N)) := fun t ↦
    (ZMod.eq_natCast_iff_val_eq (by omega)).symm
  simp only [MirrorHeight.torusSite_seam_linkEquiv_self, Pi.single_eq_same, h]
  simp

/-- A background invariant under the link reflection and trivial on its cut links has trivial
holonomy around the coordinate cycle normal to the mirror: the reflection pairs the link from `t`
with the link from `-2 - t`, and the unpaired links are cut. -/
theorem prod_eq_one_of_reflectLinkField_torusLink {μ : Fin (n + 1)}
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (MirrorHeight.torusLink N μ).photon.toLatticeReflection τ₀ = τ₀)
    (hcut : ∀ b ∈ (MirrorHeight.torusLink N μ).photon.toLatticeReflection.cut 1, τ₀ b = 1) :
    ∏ t : ZMod (2 * N), τ₀ (linkEquiv (Pi.single μ t, μ)) = 1 := by
  have hrefl : ∀ t : ZMod (2 * N), τ₀ (linkEquiv (Pi.single μ t, μ)) =
      (τ₀ (linkEquiv (Pi.single μ (-1 - t - 1), μ)))⁻¹ := fun t ↦ by
    have h := congrFun hτ₀ (linkEquiv (Pi.single μ t, μ))
    rw [reflectLinkField_linkEquiv, MirrorHeight.torusLink_photon_toFun,
      MirrorHeight.torusLink_photon_dirs, MirrorHeight.torusLink_photon_sign] at h
    simp only [Equiv.refl_apply, ite_true, cubicTorusProjHom_single, torusReflAt_single,
      ← Pi.single_sub, Units.val_neg, Units.val_one, Int.reduceNeg, zpow_neg_one] at h
    rw [← h]
  refine Finset.prod_ninvolution (fun t ↦ -1 - t - 1) (fun t ↦ ?_) (fun t ht ↦ ?_)
    (fun _ ↦ Finset.mem_univ _) (fun t ↦ by ring)
  · rw [hrefl t, inv_mul_cancel]
  · intro heq
    apply ht
    apply hcut
    rw [MirrorHeight.torusLink_photon_cut, LatticeReflection.mem_torusLink_cut_iff]
    refine ⟨Finset.mem_singleton_self μ, ?_⟩
    change torusReflAt N μ (Pi.single μ t) - Pi.single μ 1 = Pi.single μ t
    rw [torusReflAt_single, ← Pi.single_sub, heq]

/-- A background invariant under the site reflection has trivial holonomy around the coordinate
cycle normal to the mirror: the reflection pairs the link from `t` with the link from `-1 - t`,
and leaves no link fixed. -/
theorem prod_eq_one_of_reflectLinkField_torusSite {μ : Fin (n + 1)}
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (MirrorHeight.torusSite N μ).photon.toLatticeReflection τ₀ = τ₀) :
    ∏ t : ZMod (2 * N), τ₀ (linkEquiv (Pi.single μ t, μ)) = 1 := by
  have hrefl : ∀ t : ZMod (2 * N), τ₀ (linkEquiv (Pi.single μ t, μ)) =
      (τ₀ (linkEquiv (Pi.single μ (-1 - t), μ)))⁻¹ := fun t ↦ by
    have h := congrFun hτ₀ (linkEquiv (Pi.single μ t, μ))
    rw [reflectLinkField_linkEquiv, MirrorHeight.torusSite_photon_toFun,
      MirrorHeight.torusSite_photon_dirs, MirrorHeight.torusSite_photon_sign] at h
    simp only [Equiv.refl_apply, ite_true, cubicTorusProjHom_single, hatReflAt_sub_single,
      torusReflAt_single, Units.val_neg, Units.val_one, Int.reduceNeg, zpow_neg_one] at h
    rw [← h]
  refine Finset.prod_ninvolution (fun t ↦ -1 - t) (fun t ↦ ?_) (fun t _ heq ↦ ?_)
    (fun _ ↦ Finset.mem_univ _) (fun t ↦ by ring)
  · rw [hrefl t, inv_mul_cancel]
  · refine torusReflAt_ne_self μ (Pi.single μ t : Fin (n + 1) → ZMod (2 * N)) ?_
    rw [torusReflAt_single, heq]

/-! ### The link mirror -/

/-- The gauge carrying the seam `x_μ = -1 → 0` to the seam of the link mirror: `-1` on
`0 ≤ x_μ < N`. -/
noncomputable def torusLinkGauge (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) : Circle :=
  if (x μ).val < N then -1 else 1

/-- **A character odd in the normal direction is admissible at the link mirror**: its background
is the reflection-invariant background of the character with `c {μ}` lowered by one, times the
seam of the mirror, up to a gauge transformation. -/
theorem cubicBackground_eq_mul_torusLink_seam (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Odd (c (Set.powersetCard.ofSingleton μ))) :
    cubicBackground (fun _ ↦ 2 * N) c =
      cubicBackground (fun _ ↦ 2 * N) (c - Pi.single (Set.powersetCard.ofSingleton μ) 1) *
        (MirrorHeight.torusLink N μ).seam *
          gaugeLinkField (cubicTorusProjHom (n + 1) N) (torusLinkGauge N μ) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.mul_apply, Pi.mul_apply, gaugeLinkField_linkEquiv, cubicTorusProjHom_single,
    cubicBackground_linkEquiv, cubicBackground_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · rw [Pi.sub_apply, Pi.single_eq_same, hc.neg_one_zpow, (hc.sub_odd odd_one).neg_one_zpow,
      ite_self, MirrorHeight.torusLink_seam_linkEquiv_self]
    have hx := (x ν).val_lt
    have hN := NeZero.pos N
    have h1 : x ν = -1 ↔ (x ν).val + 1 = 2 * N := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    simp only [torusLinkGauge, Pi.add_apply, Pi.single_eq_same, ZMod.val_add_one_eq_ite, h1]
    split_ifs <;> first | omega | simp
  · have hne : Set.powersetCard.ofSingleton ν ≠ Set.powersetCard.ofSingleton μ :=
      Set.powersetCard.ofSingleton.injective.ne hν
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero,
      MirrorHeight.torusLink_seam_linkEquiv_of_ne hν]
    simp only [torusLinkGauge, Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero, mul_one,
      inv_mul_cancel]

/-- A background even in the normal direction is invariant under the link reflection. -/
theorem reflectLinkField_cubicBackground_torusLink (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    reflectLinkField (MirrorHeight.torusLink N μ).photon.toLatticeReflection
      (cubicBackground (fun _ ↦ 2 * N) c) = cubicBackground (fun _ ↦ 2 * N) c := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [reflectLinkField_linkEquiv, MirrorHeight.torusLink_photon_toFun,
    MirrorHeight.torusLink_photon_dirs, MirrorHeight.torusLink_photon_sign, Equiv.refl_apply]
  rcases eq_or_ne ν μ with rfl | hν
  · rw [cubicBackground_linkEquiv_of_even _ hc, cubicBackground_linkEquiv_of_even _ hc, one_zpow]
  · rw [cubicBackground_linkEquiv, cubicBackground_linkEquiv]
    simp [hν, torusReflAt_apply_of_ne hν]

/-- A background even in the normal direction is trivial on the links cut by the link mirror. -/
theorem cubicBackground_eq_one_of_mem_cut_torusLink (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Even (c (Set.powersetCard.ofSingleton μ)))
    {b : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1}
    (hb : b ∈ (MirrorHeight.torusLink N μ).photon.toLatticeReflection.cut 1) :
    cubicBackground (fun _ ↦ 2 * N) c b = 1 := by
  rw [MirrorHeight.torusLink_photon_cut, LatticeReflection.mem_torusLink_cut_iff] at hb
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain rfl : μ = ν := Finset.mem_singleton.1 hb.1
  exact cubicBackground_linkEquiv_of_even _ hc x

/-! ### The site mirror -/

/-- The gauge carrying the seam `x_μ = -1 → 0` to the seam of the site mirror: `-1` on
`0 ≤ x_μ ≤ N`. -/
noncomputable def torusSiteGauge (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) : Circle :=
  if (x μ).val ≤ N then -1 else 1

/-- **A character odd in the normal direction is admissible at the site mirror.** -/
theorem cubicBackground_eq_mul_torusSite_seam (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Odd (c (Set.powersetCard.ofSingleton μ))) :
    cubicBackground (fun _ ↦ 2 * N) c =
      cubicBackground (fun _ ↦ 2 * N) (c - Pi.single (Set.powersetCard.ofSingleton μ) 1) *
        (MirrorHeight.torusSite N μ).seam *
          gaugeLinkField (cubicTorusProjHom (n + 1) N) (torusSiteGauge N μ) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.mul_apply, Pi.mul_apply, gaugeLinkField_linkEquiv, cubicTorusProjHom_single,
    cubicBackground_linkEquiv, cubicBackground_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · rw [Pi.sub_apply, Pi.single_eq_same, hc.neg_one_zpow, (hc.sub_odd odd_one).neg_one_zpow,
      ite_self, MirrorHeight.torusSite_seam_linkEquiv_self]
    have hx := (x ν).val_lt
    have hN := NeZero.pos N
    have h1 : x ν = -1 ↔ (x ν).val + 1 = 2 * N := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    simp only [torusSiteGauge, Pi.add_apply, Pi.single_eq_same, ZMod.val_add_one_eq_ite, h1]
    split_ifs <;> first | omega | simp
  · have hne : Set.powersetCard.ofSingleton ν ≠ Set.powersetCard.ofSingleton μ :=
      Set.powersetCard.ofSingleton.injective.ne hν
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero,
      MirrorHeight.torusSite_seam_linkEquiv_of_ne hν]
    simp only [torusSiteGauge, Pi.add_apply, Pi.single_eq_of_ne hν.symm, add_zero, mul_one,
      inv_mul_cancel]

/-- A background even in the normal direction is invariant under the site reflection. -/
theorem reflectLinkField_cubicBackground_torusSite (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    reflectLinkField (MirrorHeight.torusSite N μ).photon.toLatticeReflection
      (cubicBackground (fun _ ↦ 2 * N) c) = cubicBackground (fun _ ↦ 2 * N) c := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [reflectLinkField_linkEquiv, MirrorHeight.torusSite_photon_toFun,
    MirrorHeight.torusSite_photon_dirs, MirrorHeight.torusSite_photon_sign, Equiv.refl_apply]
  rcases eq_or_ne ν μ with rfl | hν
  · rw [cubicBackground_linkEquiv_of_even _ hc, cubicBackground_linkEquiv_of_even _ hc, one_zpow]
  · rw [cubicBackground_linkEquiv, cubicBackground_linkEquiv]
    simp [hν, hatReflAt_apply_of_ne hν]

/-- The site mirror cuts no link. -/
theorem not_mem_cut_torusSite (μ : Fin (n + 1))
    (b : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1) :
    b ∉ (MirrorHeight.torusSite N μ).photon.toLatticeReflection.cut 1 := by
  rw [MirrorHeight.torusSite_photon_cut]
  exact Set.notMem_empty b

/-! ### Reflection positivity of the laws of the characters -/

variable {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {r : ℝ}

/-- **Reflection positivity at the coordinate link mirror of the law of a boundary character**
odd in the normal direction (e.g. the antiperiodic torus `C(2N)`, `c = 1`). -/
theorem isReflectionPositiveOn_chamberLaw_cubicBackground_torusLink
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1))
    (hc : Odd (c (Set.powersetCard.ofSingleton μ))) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M (cubicBackground (fun _ ↦ 2 * N) c) r).map
        (fieldStrength _ r 1))
      (pullback (R := ℝ) (torusReflAt N μ) (LatticeReflection.torusLink N μ).dirs
        (LatticeReflection.torusLink N μ).sign (Pi.single · 1) 2)
      (torusUpperCells N μ 2) := by
  have hc' : Even ((c - Pi.single (Set.powersetCard.ofSingleton μ) 1 :
      Set.powersetCard (Fin (n + 1)) 1 → ℤ) (Set.powersetCard.ofSingleton μ)) := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hc.sub_odd odd_one
  rw [cubicBackground_eq_mul_torusLink_seam N c μ hc, chamberLaw_mul_gaugeLinkField]
  exact MirrorHeight.isReflectionPositiveOn_chamberLaw_torusLink N μ hσ hσσ hw hρ M
    (reflectLinkField_cubicBackground_torusLink N _ μ hc')
    (fun _ hb ↦ cubicBackground_eq_one_of_mem_cut_torusLink N _ μ hc' hb) hr

/-- **Reflection positivity at the coordinate site mirror of the law of a boundary character**
odd in the normal direction. -/
theorem isReflectionPositiveOn_chamberLaw_cubicBackground_torusSite
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1))
    (hc : Odd (c (Set.powersetCard.ofSingleton μ))) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M (cubicBackground (fun _ ↦ 2 * N) c) r).map
        (fieldStrength _ r 1))
      (pullback (R := ℝ) (hatReflAt N μ) (LatticeReflection.torusLink N μ).dirs
        (LatticeReflection.torusLink N μ).sign (Pi.single · 1) 2)
      (torusSiteUpperCells N μ 2) := by
  have hc' : Even ((c - Pi.single (Set.powersetCard.ofSingleton μ) 1 :
      Set.powersetCard (Fin (n + 1)) 1 → ℤ) (Set.powersetCard.ofSingleton μ)) := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hc.sub_odd odd_one
  rw [cubicBackground_eq_mul_torusSite_seam N c μ hc, chamberLaw_mul_gaugeLinkField]
  exact MirrorHeight.isReflectionPositiveOn_chamberLaw_torusSite N μ hσ hσσ hw hρ M
    (reflectLinkField_cubicBackground_torusSite N _ μ hc')
    (fun b hb ↦ absurd hb (not_mem_cut_torusSite N μ b)) hr

/-! ### The obstruction for characters even in the normal direction -/

/-- **No admissible decomposition at the link mirror for a character even in the normal
direction**: the background of `c` is not an admissible background times the seam, up to a gauge
transformation, since the holonomies around the cycle normal to the mirror differ. -/
theorem not_exists_admissible_torusLink (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    ¬ ∃ (τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle)
      (g : (Fin (n + 1) → ZMod (2 * N)) → Circle),
      reflectLinkField (MirrorHeight.torusLink N μ).photon.toLatticeReflection τ₀ = τ₀ ∧
      (∀ b ∈ (MirrorHeight.torusLink N μ).photon.toLatticeReflection.cut 1, τ₀ b = 1) ∧
      cubicBackground (fun _ ↦ 2 * N) c =
        τ₀ * (MirrorHeight.torusLink N μ).seam *
          gaugeLinkField (cubicTorusProjHom (n + 1) N) g := by
  rintro ⟨τ₀, g, hτ₀, hcut, h⟩
  have hhol := congrArg (fun τ ↦ ∏ t : ZMod (2 * N), τ (linkEquiv (Pi.single μ t, μ))) h
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, cubicBackground_linkEquiv_of_even _ hc,
    Finset.prod_const_one, prod_torusLink_seam_single, prod_gaugeLinkField_single,
    prod_eq_one_of_reflectLinkField_torusLink N hτ₀ hcut, mul_one, one_mul] at hhol
  exact Circle.neg_ne_self 1 hhol.symm

/-- **No admissible decomposition at the site mirror for a character even in the normal
direction.** -/
theorem not_exists_admissible_torusSite (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    ¬ ∃ (τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle)
      (g : (Fin (n + 1) → ZMod (2 * N)) → Circle),
      reflectLinkField (MirrorHeight.torusSite N μ).photon.toLatticeReflection τ₀ = τ₀ ∧
      cubicBackground (fun _ ↦ 2 * N) c =
        τ₀ * (MirrorHeight.torusSite N μ).seam *
          gaugeLinkField (cubicTorusProjHom (n + 1) N) g := by
  rintro ⟨τ₀, g, hτ₀, h⟩
  have hhol := congrArg (fun τ ↦ ∏ t : ZMod (2 * N), τ (linkEquiv (Pi.single μ t, μ))) h
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, cubicBackground_linkEquiv_of_even _ hc,
    Finset.prod_const_one, prod_torusSite_seam_single, prod_gaugeLinkField_single,
    prod_eq_one_of_reflectLinkField_torusSite N hτ₀, mul_one, one_mul] at hhol
  exact Circle.neg_ne_self 1 hhol.symm

end AbelianGauge
