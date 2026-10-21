/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CubicBackground
public import GibbsMeasure.Model.AbelianGauge.CubicMirror

/-!
# The boundary characters of the rectangular torus at its coordinate mirrors

On the rectangular torus `∏ᵢ ℤ/Nᵢ` of sides `N : Fin (n + 1) → ℕ` (the cubic torus `(ℤ/L)ⁿ⁺¹` is
`N = fun _ ↦ L`), the background `cubicBackground N c` of a boundary character
`χ(N_ν e_ν) = (-1)^{c {ν}}` is, at every coordinate mirror `x_μ = c₀/2` with `N μ ≥ 2`
(`MirrorHeight.cubicCoord`, one site wall and one link wall for odd `N μ`), the background with
`c {μ}` lowered by one times the seam of the mirror, up to a gauge transformation
(`exists_cubicBackground_eq_mul_cubicCoord_seam`). For `c {μ}` odd the lowered background is
reflection invariant and trivial on the cut links, so the law `chamberLaw` of the character is
reflection positive and invariant at the mirror
(`isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord`,
`measurePreserving_chamberLaw_cubicBackground_cubicCoord`, which also cover `N μ = 1`); this
covers the antiperiodic tori of LPM1 (`c = 1`) for all sides, even or odd. For `c {μ}` even no
such decomposition exists (`not_exists_admissible_cubicCoord`).

## References

* LPM1 (QED₃ infinite-lattice reflection positivity), §5.3.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm

/-! ### The coordinate reflection on a coordinate axis -/

namespace CubicalCochain.LatticeReflection

variable {d : ℕ}

/-- The coordinate reflection maps the coordinate axis `t e_μ` to itself: `t ↦ c - t`. -/
theorem cubicCoord_toFun_single (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) (t : ZMod (N μ)) :
    (cubicCoord N μ c).toFun (Pi.single μ t) = Pi.single μ (c - t) := by
  rw [cubicCoord_toFun]
  ext i
  rcases eq_or_ne i μ with rfl | hi
  · rw [Function.update_self, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]

end CubicalCochain.LatticeReflection

/-! ### Sides `1` -/

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

open scoped ComplexConjugate ComplexOrder in
/-- **Every law is reflection positive on the observables of no coordinate**: they are
constant. -/
theorem isReflectionPositiveOn_empty (μ : Measure (S → E)) (θ : (S → E) → S → E) :
    IsReflectionPositiveOn μ θ ∅ := by
  intro G hG _
  have hc : ∀ F F', G F = G F' := fun F F' ↦ by
    have hm := hG (measurableSet_singleton (G F'))
    rw [cylinderEvents_empty, MeasurableSpace.measurableSet_bot_iff] at hm
    rcases hm with h | h
    · have hF' : F' ∈ G ⁻¹' {G F'} := rfl
      rw [h] at hF'
      exact absurd hF' (Set.notMem_empty F')
    · have hF : F ∈ G ⁻¹' {G F'} := by
        rw [h]
        exact Set.mem_univ F
      exact hF
  have h : ∀ F, conj (G (θ F)) * G F = ((‖G F‖ ^ 2 : ℝ) : ℂ) := fun F ↦ by
    rw [hc (θ F) F, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [h]
  rw [integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun _ ↦ sq_nonneg _)

end RandomField

namespace CubicalCochain

variable {d : ℕ}

/-- If the side `N μ` of the normal direction is `1`, no cell lies in the open slab of the
coordinate mirror. -/
theorem cubicUpperCells_one {N : Fin d → ℕ} (μ : Fin d) (c : ℤ) (k : ℕ) (hN : N μ = 1) :
    cubicUpperCells N μ c k = ∅ := by
  have : NeZero (N μ) := ⟨by omega⟩
  ext e
  simp only [cubicUpperCells, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have := (cubicHeight N μ c e.site).val_lt
  split_ifs <;> omega

end CubicalCochain

/-! ### The seam and the reflection of a coordinate mirror on links -/

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ} (N : Fin (n + 1) → ℕ)

/-- The seam of the coordinate mirror `x_μ = c/2` on a link of the normal direction: `-1` exactly
on the link from doubled height `N μ - 1` or `N μ`, i.e. the link whose doubled heights cross
`N μ`. -/
theorem cubicCoord_seam_linkEquiv_self (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ)
    (x : ∀ i, ZMod (N i)) :
    (cubicCoord N μ hN c).seam (linkEquiv (x, μ)) =
      if (cubicHeight N μ c x).val + 1 = N μ ∨ (cubicHeight N μ c x).val = N μ then -1
        else 1 := by
  have : NeZero (N μ) := ⟨by omega⟩
  have hs : (linkEquiv (x, μ) : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1).site = x :=
    rfl
  have hh : ((cubicCoord N μ hN c).height x).val = (cubicHeight N μ c x).val := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [hh]
  simp only [cubicCoord_normal, cubicCoord_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_same]
  have hx := (cubicHeight N μ c x).val_lt
  split_ifs <;> first | rfl | omega

/-- The seam of a coordinate mirror is trivial on the links transverse to the normal. -/
theorem cubicCoord_seam_linkEquiv_of_ne {μ ν : Fin (n + 1)} (hN : 2 ≤ N μ) (hν : ν ≠ μ) (c : ℤ)
    (x : ∀ i, ZMod (N i)) :
    (cubicCoord N μ hN c).seam (linkEquiv (x, ν)) = 1 := by
  have : NeZero (N μ) := ⟨by omega⟩
  have hs : (linkEquiv (x, ν) : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1).site = x :=
    rfl
  have hh : ((cubicCoord N μ hN c).height x).val = (cubicHeight N μ c x).val := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [hh]
  simp only [cubicCoord_normal, cubicCoord_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_of_ne hν]
  have hx := (cubicHeight N μ c x).val_lt
  split_ifs <;> first | rfl | omega

/-- The photon reflection of the coordinate mirror is `x_μ ↦ c - x_μ`. -/
theorem cubicCoord_photon_toFun (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) :
    (cubicCoord N μ hN c).photon.toLatticeReflection.toFun =
      (LatticeReflection.cubicCoord N μ c).toFun := by
  have : NeZero (N μ) := ⟨by omega⟩
  rw [cubicCoord_photon, SplitReflection.congrSteps_toFun]
  rfl

/-- The photon reflection of the coordinate mirror fixes the directions. -/
theorem cubicCoord_photon_dirs (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) :
    (cubicCoord N μ hN c).photon.toLatticeReflection.dirs = Equiv.refl _ := by
  have : NeZero (N μ) := ⟨by omega⟩
  rw [cubicCoord_photon, SplitReflection.congrSteps_dirs]
  rfl

/-- The photon reflection of the coordinate mirror reverses exactly the normal direction. -/
theorem cubicCoord_photon_sign (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) :
    (cubicCoord N μ hN c).photon.toLatticeReflection.sign =
      fun i ↦ if i = μ then -1 else 1 := by
  have : NeZero (N μ) := ⟨by omega⟩
  rw [cubicCoord_photon, SplitReflection.congrSteps_sign]
  rfl

/-- The photon reflection of the coordinate mirror cuts the cells cut by
`LatticeReflection.cubicCoord`. -/
theorem cubicCoord_photon_cut (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) (k : ℕ) :
    (cubicCoord N μ hN c).photon.toLatticeReflection.cut k =
      (LatticeReflection.cubicCoord N μ c).cut k := by
  have : NeZero (N μ) := ⟨by omega⟩
  rw [cubicCoord_photon, SplitReflection.congrSteps_cut]
  rfl

/-- The photon reflection of the coordinate mirror maps the link from `t e_μ` to the link from
`(c - t - 1) e_μ`. -/
theorem cubicCoord_photon_cellMap_single (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ)
    (t : ZMod (N μ)) :
    (cubicCoord N μ hN c).photon.toLatticeReflection.cellMap (linkEquiv (Pi.single μ t, μ)) =
      linkEquiv (Pi.single μ (c - t - 1), μ) := by
  rw [cellMap_linkEquiv, cubicCoord_photon_toFun, cubicCoord_photon_dirs,
    cubicCoord_photon_sign]
  simp only [Equiv.refl_apply, ↓reduceIte, cubicProjHom_single,
    LatticeReflection.cubicCoord_toFun_single, Pi.single_sub]

end AffineSignedPerm.MirrorHeight

namespace AbelianGauge

variable {n : ℕ} (N : Fin (n + 1) → ℕ)

/-- **The gauge of a coordinate mirror** `x_μ = c₀/2`: in the doubled height `a` of `x` and the
coordinate `v = x_μ` read in `[0, N μ)`, it is `-1` iff `a ≤ N μ ∧ 2v + 1 ≤ a + N μ` or
`N μ + 2v + 1 ≤ a`, i.e. iff the `μ`-links from `x` up to the link from `x_μ = N μ - 1`, followed
in the unwrapped doubled heights `a, a + 2, …`, cross the level `N μ` or `3 N μ` (the seam). Its
link field moves the seam `x_μ = -1 → 0` onto the seam of the mirror
(`exists_cubicBackground_eq_mul_cubicCoord_seam`). -/
noncomputable def cubicCoordGauge (μ : Fin (n + 1)) (c₀ : ℤ) (x : ∀ i, ZMod (N i)) : Circle :=
  if ((cubicHeight N μ c₀ x).val ≤ N μ ∧
      2 * (x μ).val + 1 ≤ (cubicHeight N μ c₀ x).val + N μ) ∨
      N μ + 2 * (x μ).val + 1 ≤ (cubicHeight N μ c₀ x).val then -1 else 1

/-- **Every character is the seam of a coordinate mirror times the lowered character**, up to a
gauge transformation. -/
theorem exists_cubicBackground_eq_mul_cubicCoord_seam
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c₀ : ℤ) :
    ∃ g : (∀ i, ZMod (N i)) → Circle,
      cubicBackground N c =
        cubicBackground N (c - Pi.single (Set.powersetCard.ofSingleton μ) 1) *
          (MirrorHeight.cubicCoord N μ hN c₀).seam *
            gaugeLinkField (cubicProjHom N) g := by
  have : NeZero (N μ) := ⟨by omega⟩
  refine ⟨cubicCoordGauge N μ c₀, funext fun b ↦ ?_⟩
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.mul_apply, Pi.mul_apply, gaugeLinkField_linkEquiv, cubicProjHom_single,
    cubicBackground_linkEquiv, cubicBackground_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · have hz : (-1 : Circle) ^ c (Set.powersetCard.ofSingleton ν) =
        (-1 : Circle) ^ (c (Set.powersetCard.ofSingleton ν) - 1) * -1 := by
      rw [← zpow_add_one, sub_add_cancel]
    rw [Pi.sub_apply, Pi.single_eq_same, hz, MirrorHeight.cubicCoord_seam_linkEquiv_self]
    have hx := (x ν).val_lt
    have ha := (cubicHeight N ν c₀ x).val_lt
    have h1 : x ν = -1 ↔ (x ν).val + 1 = N ν := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    simp only [cubicCoordGauge, val_cubicHeight_add_single_self, Pi.add_apply, Pi.single_eq_same,
      ZMod.val_add_one_eq_ite, h1]
    split_ifs <;> first | omega | simp
  · have hne : Set.powersetCard.ofSingleton ν ≠ Set.powersetCard.ofSingleton μ :=
      Set.powersetCard.ofSingleton.injective.ne hν
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero,
      MirrorHeight.cubicCoord_seam_linkEquiv_of_ne N hN hν]
    simp only [cubicCoordGauge, cubicHeight_add_single_of_ne hν, Pi.add_apply,
      Pi.single_eq_of_ne hν.symm, add_zero, mul_one, inv_mul_cancel]

/-- A background even in the normal direction is invariant under the coordinate reflection. -/
theorem reflectLinkField_cubicBackground_cubicCoord
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c₀ : ℤ)
    (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    reflectLinkField (MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection
      (cubicBackground N c) = cubicBackground N c := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [reflectLinkField_linkEquiv, MirrorHeight.cubicCoord_photon_toFun,
    MirrorHeight.cubicCoord_photon_dirs, MirrorHeight.cubicCoord_photon_sign, Equiv.refl_apply]
  rcases eq_or_ne ν μ with rfl | hν
  · rw [cubicBackground_linkEquiv_of_even _ hc, cubicBackground_linkEquiv_of_even _ hc, one_zpow]
  · rw [cubicBackground_linkEquiv, cubicBackground_linkEquiv]
    simp [hν, LatticeReflection.cubicCoord_toFun]

/-- A background even in the normal direction is trivial on the cut links. -/
theorem cubicBackground_eq_one_of_mem_cut_cubicCoord
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c₀ : ℤ)
    (hc : Even (c (Set.powersetCard.ofSingleton μ)))
    {b : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1}
    (hb : b ∈ (MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection.cut 1) :
    cubicBackground N c b = 1 := by
  have : NeZero (N μ) := ⟨by omega⟩
  rw [MirrorHeight.cubicCoord_photon_cut, mem_cubicCoord_cut_iff] at hb
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain rfl : μ = ν := Finset.mem_singleton.1 hb.1
  exact cubicBackground_linkEquiv_of_even _ hc x

/-! ### Holonomies around the coordinate cycles through `0` -/

/-- The background has holonomy `(-1)^{c {μ}}` around the coordinate cycle `t ↦ t e_μ`. -/
theorem prod_cubicBackground_linkEquiv_single (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) [NeZero (N μ)] :
    ∏ t : ZMod (N μ), cubicBackground N c (linkEquiv (Pi.single μ t, μ)) =
      (-1 : Circle) ^ c (Set.powersetCard.ofSingleton μ) := by
  simp only [cubicBackground_linkEquiv, Pi.single_eq_same]
  simp

/-- A gauge link field has trivial holonomy around the coordinate cycle `t ↦ t e_μ`. -/
theorem prod_gaugeLinkField_cubicProjHom_single (g : (∀ i, ZMod (N i)) → Circle)
    (μ : Fin (n + 1)) [NeZero (N μ)] :
    ∏ t : ZMod (N μ),
      gaugeLinkField (cubicProjHom N) g (linkEquiv (Pi.single μ t, μ)) = 1 := by
  simp only [gaugeLinkField_linkEquiv, cubicProjHom_single, ← Pi.single_add]
  have h : ∏ t : ZMod (N μ), g (Pi.single μ (t + 1)) = ∏ t, g (Pi.single μ t) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, h, inv_mul_cancel]

/-- **The seam of a coordinate mirror has holonomy `-1`** around the coordinate cycle normal to
it: it is the background of the character `c = e_{{μ}}` up to a gauge transformation. -/
theorem prod_cubicCoord_seam_single (μ : Fin (n + 1)) [NeZero (N μ)] (hN : 2 ≤ N μ) (c₀ : ℤ) :
    ∏ t : ZMod (N μ), (MirrorHeight.cubicCoord N μ hN c₀).seam (linkEquiv (Pi.single μ t, μ)) =
      -1 := by
  obtain ⟨g, hg⟩ := exists_cubicBackground_eq_mul_cubicCoord_seam N
    (Pi.single (Set.powersetCard.ofSingleton μ) 1) μ hN c₀
  have hhol := congrArg (fun τ ↦ ∏ t : ZMod (N μ), τ (linkEquiv (Pi.single μ t, μ))) hg
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, prod_cubicBackground_linkEquiv_single,
    prod_gaugeLinkField_cubicProjHom_single, sub_self, Pi.single_eq_same, Pi.zero_apply,
    zpow_one, zpow_zero, one_mul, mul_one] at hhol
  exact hhol.symm

/-- A background invariant under the coordinate reflection and trivial on its cut links has
trivial holonomy around the coordinate cycle normal to the mirror: the reflection pairs the link
from `t` with the link from `c₀ - t - 1`, and the unpaired links are cut. -/
theorem prod_eq_one_of_reflectLinkField_cubicCoord {μ : Fin (n + 1)} [NeZero (N μ)]
    (hN : 2 ≤ N μ) {c₀ : ℤ} {τ₀ : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection τ₀ = τ₀)
    (hcut : ∀ b ∈ (MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection.cut 1,
      τ₀ b = 1) :
    ∏ t : ZMod (N μ), τ₀ (linkEquiv (Pi.single μ t, μ)) = 1 := by
  have hsign : (((MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection.sign μ : ℤˣ) :
      ℤ) = -1 := by
    rw [MirrorHeight.cubicCoord_photon_sign]
    simp
  have hrefl : ∀ t : ZMod (N μ), τ₀ (linkEquiv (Pi.single μ t, μ)) =
      (τ₀ (linkEquiv (Pi.single μ (c₀ - t - 1), μ)))⁻¹ := fun t ↦ by
    have h := congrFun hτ₀ (linkEquiv (Pi.single μ t, μ))
    rw [reflectLinkField, MirrorHeight.cubicCoord_photon_cellMap_single] at h
    change _ ^ orientation (R := ℤ) _ _ ({μ} : Finset (Fin (n + 1))) = _ at h
    rw [orientation_singleton, hsign, zpow_neg_one] at h
    rw [← h]
  refine Finset.prod_ninvolution (fun t ↦ c₀ - t - 1) (fun t ↦ ?_) (fun t ht heq ↦ ht ?_)
    (fun _ ↦ Finset.mem_univ _) (fun t ↦ by ring)
  · rw [hrefl t, inv_mul_cancel]
  · refine hcut _ ⟨?_, ?_⟩
    · rw [MirrorHeight.cubicCoord_photon_cellMap_single, heq]
    · change orientation (R := ℤ) _ _ ({μ} : Finset (Fin (n + 1))) = -1
      rw [orientation_singleton, hsign]

/-- If the side `N μ` of the normal direction is `1`, every background is invariant under the
coordinate reflection: the reflection fixes every site, every link along `e_μ` starts on the seam,
and the background is `±1` there. -/
theorem reflectLinkField_cubicBackground_one (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) [NeZero (N μ)] (c₀ : ℤ) (hN : N μ = 1) :
    reflectLinkField ((SplitReflection.cubicCoord N μ c₀).congrSteps
      (cubicProjHom_steps N)).toLatticeReflection (cubicBackground N c) =
        cubicBackground N c := by
  have hsub : Subsingleton (ZMod (N μ)) := ZMod.subsingleton_iff.mpr hN
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [reflectLinkField_linkEquiv, SplitReflection.congrSteps_toFun,
    SplitReflection.congrSteps_dirs, SplitReflection.congrSteps_sign,
    SplitReflection.cubicCoord_toLatticeReflection, LatticeReflection.cubicCoord_dirs,
    LatticeReflection.cubicCoord_sign, Equiv.refl_apply, cubicBackground_linkEquiv,
    cubicBackground_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · rcases Int.even_or_odd (c (Set.powersetCard.ofSingleton ν)) with hk | hk <;>
      simp [eq_iff_true_of_subsingleton, hk.neg_one_zpow]
  · have h1 : ¬((1 : ℤˣ) = -1) := by decide
    simp only [hν, ite_false, h1, Units.val_one, zpow_one, sub_zero,
      LatticeReflection.cubicCoord_toFun, Function.update_of_ne hν]

variable {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {r : ℝ}

/-- **Reflection positivity at the coordinate mirror `x_μ = c₀/2` of the rectangular torus of
sides `N` of the law of a boundary character** odd in the normal direction (e.g. the
antiperiodic tori, `c = 1`, for even and odd sides). If `N μ = 1`, no cell is upper
(`cubicUpperCells_one`). -/
theorem isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord [∀ i, NeZero (N i)]
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ)
    (hc : Odd (c (Set.powersetCard.ofSingleton μ))) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((chamberLaw (cubicProjHom N) σ w ρ M (cubicBackground N c) r).map
        (fieldStrength _ r 1))
      (pullback (R := ℝ) (LatticeReflection.cubicCoord N μ c₀).toFun
        (LatticeReflection.cubicCoord N μ c₀).dirs (LatticeReflection.cubicCoord N μ c₀).sign
        (Pi.single · 1) 2)
      (cubicUpperCells N μ c₀ 2) := by
  rcases Nat.lt_or_ge (N μ) 2 with hN1 | hN
  · rw [cubicUpperCells_one μ c₀ 2 (by have := NeZero.pos (N μ); omega)]
    exact RandomField.isReflectionPositiveOn_empty _ _
  obtain ⟨g, hg⟩ := exists_cubicBackground_eq_mul_cubicCoord_seam N c μ hN c₀
  have hc' : Even ((c - Pi.single (Set.powersetCard.ofSingleton μ) 1 :
      Set.powersetCard (Fin (n + 1)) 1 → ℤ) (Set.powersetCard.ofSingleton μ)) := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hc.sub_odd odd_one
  rw [hg, chamberLaw_mul_gaugeLinkField]
  exact MirrorHeight.isReflectionPositiveOn_chamberLaw_cubicCoord N μ hN c₀ hσ hσσ hw hρ M
    (reflectLinkField_cubicBackground_cubicCoord N _ μ hN c₀ hc')
    (fun _ hb ↦ cubicBackground_eq_one_of_mem_cut_cubicCoord N _ μ hN c₀ hc' hb) hr

/-- **Invariance at the coordinate mirror `x_μ = c₀/2` of the rectangular torus of sides `N` of
the law of a boundary character** odd in the normal direction. If `N μ = 1`, every background is
invariant (`reflectLinkField_cubicBackground_one`). -/
theorem measurePreserving_chamberLaw_cubicBackground_cubicCoord [∀ i, NeZero (N i)]
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ)
    (hc : Odd (c (Set.powersetCard.ofSingleton μ))) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (M : ℝ) (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (LatticeReflection.cubicCoord N μ c₀).toFun
        (LatticeReflection.cubicCoord N μ c₀).dirs (LatticeReflection.cubicCoord N μ c₀).sign
        (Pi.single · 1) 2)
      ((chamberLaw (cubicProjHom N) σ w ρ M (cubicBackground N c) r).map
        (fieldStrength _ r 1))
      ((chamberLaw (cubicProjHom N) σ w ρ M (cubicBackground N c) r).map
        (fieldStrength _ r 1)) := by
  rcases Nat.lt_or_ge (N μ) 2 with hN1 | hN
  · have h := measurePreserving_pullback_map_fieldStrength_chamberLaw w ρ M (cubicBackground N c)
      hσ hσσ ((SplitReflection.cubicCoord N μ c₀).congrSteps
        (cubicProjHom_steps N)).toLatticeReflection (m := Pi.single μ 1)
      (by rw [dotProduct_single_one_self]; exact one_dvd 2)
      (by
        rw [SplitReflection.congrSteps_signedPerm]
        exact LatticeReflection.signedPerm_cubicCoord N μ c₀ _) hr (g := 1)
      (by
        rw [gaugeLinkField_one, mul_one,
          reflectLinkField_cubicBackground_one N c μ c₀ (by have := NeZero.pos (N μ); omega)])
    simp only [SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
      SplitReflection.congrSteps_sign] at h
    rwa [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicProjHom N (Pi.single μ 1)) (1 + 1)
      = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
        congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicProjHom_steps N).symm] at h
  obtain ⟨g, hg⟩ := exists_cubicBackground_eq_mul_cubicCoord_seam N c μ hN c₀
  have hc' : Even ((c - Pi.single (Set.powersetCard.ofSingleton μ) 1 :
      Set.powersetCard (Fin (n + 1)) 1 → ℤ) (Set.powersetCard.ofSingleton μ)) := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hc.sub_odd odd_one
  rw [hg, chamberLaw_mul_gaugeLinkField]
  exact MirrorHeight.measurePreserving_chamberLaw_cubicCoord N μ hN c₀ hσ hσσ M
    (reflectLinkField_cubicBackground_cubicCoord N _ μ hN c₀ hc') hr

/-- **No admissible decomposition at a coordinate mirror for a character even in the normal
direction**: the holonomies around the cycle normal to the mirror differ. -/
theorem not_exists_admissible_cubicCoord (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c₀ : ℤ) (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    ¬ ∃ (τ₀ : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1 → Circle)
      (g : (∀ i, ZMod (N i)) → Circle),
      reflectLinkField (MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection τ₀ = τ₀ ∧
      (∀ b ∈ (MirrorHeight.cubicCoord N μ hN c₀).photon.toLatticeReflection.cut 1, τ₀ b = 1) ∧
      cubicBackground N c =
        τ₀ * (MirrorHeight.cubicCoord N μ hN c₀).seam *
          gaugeLinkField (cubicProjHom N) g := by
  have : NeZero (N μ) := ⟨by omega⟩
  rintro ⟨τ₀, g, hτ₀, hcut, h⟩
  have hhol := congrArg (fun τ ↦ ∏ t : ZMod (N μ), τ (linkEquiv (Pi.single μ t, μ))) h
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, prod_cubicBackground_linkEquiv_single,
    hc.neg_one_zpow, prod_cubicCoord_seam_single, prod_gaugeLinkField_cubicProjHom_single,
    prod_eq_one_of_reflectLinkField_cubicCoord N hN hτ₀ hcut, mul_one, one_mul] at hhol
  exact Circle.neg_ne_self 1 hhol.symm

end AbelianGauge
