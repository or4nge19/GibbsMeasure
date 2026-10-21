/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CubicBackground
public import GibbsMeasure.Model.AbelianGauge.CubicMirror

/-!
# The boundary characters of the cubic torus of any side at its coordinate mirrors

On the cubic torus `(ℤ/L)ⁿ⁺¹` of any side `L ≥ 2`, the background `cubicBackground L c` of a
boundary character `χ(L e_ν) = (-1)^{c {ν}}` is, at every coordinate mirror `x_μ = c₀/2`
(`MirrorHeight.cubicCoord`, one site wall and one link wall for odd `L`), the background with
`c {μ}` lowered by one times the seam of the mirror, up to a gauge transformation
(`exists_cubicBackground_eq_mul_cubicCoord_seam`). For `c {μ}` odd the lowered background is
reflection invariant and trivial on the cut links, so the law `chamberLaw` of the character is
reflection positive and invariant at the mirror
(`isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord`,
`measurePreserving_chamberLaw_cubicBackground_cubicCoord`); this covers the antiperiodic torus
`C(L)` of LPM1 (`c = 1`) for every side `L`, even or odd. For `c {μ}` even no such decomposition
exists (`not_exists_admissible_cubicCoord`).

## References

* LPM1 (QED₃ infinite-lattice reflection positivity), §5.3.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm

/-! ### The coordinate reflection on a coordinate axis -/

namespace CubicalCochain.LatticeReflection

variable {d : ℕ}

/-- The coordinate reflection maps the coordinate axis `t e_μ` to itself: `t ↦ c - t`. -/
theorem cubicCoord_toFun_single (L : ℕ) (μ : Fin d) (c : ℤ) (t : ZMod L) :
    (cubicCoord L μ c).toFun (Pi.single μ t) = Pi.single μ (c - t) := by
  rw [cubicCoord_toFun]
  ext i
  rcases eq_or_ne i μ with rfl | hi
  · rw [Function.update_self, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]

end CubicalCochain.LatticeReflection

/-! ### The torus of side `1` -/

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

/-- On the torus of side `1` no cell lies in the open slab of a coordinate mirror. -/
theorem cubicUpperCells_one (μ : Fin d) (c : ℤ) (k : ℕ) : cubicUpperCells 1 μ c k = ∅ := by
  ext e
  simp only [cubicUpperCells, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have := (cubicHeight 1 μ c e.site).val_lt
  split_ifs <;> omega

end CubicalCochain

/-! ### The seam and the reflection of a coordinate mirror on links -/

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ} (L : ℕ) [NeZero L] (hL : 2 ≤ L)

/-- The seam of the coordinate mirror `x_μ = c/2` on a link of the normal direction: `-1` exactly
on the link from doubled height `L - 1` or `L`, i.e. the link whose doubled heights cross `L`. -/
theorem cubicCoord_seam_linkEquiv_self (μ : Fin (n + 1)) (c : ℤ) (x : Fin (n + 1) → ZMod L) :
    (cubicCoord L hL μ c).seam (linkEquiv (x, μ)) =
      if (cubicHeight L μ c x).val + 1 = L ∨ (cubicHeight L μ c x).val = L then -1 else 1 := by
  have hs : (linkEquiv (x, μ) : CubicalCell (Fin (n + 1) → ZMod L) (Fin (n + 1)) 1).site = x :=
    rfl
  have hh : ((cubicCoord L hL μ c).height x).val = (cubicHeight L μ c x).val := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [hh]
  simp only [cubicCoord_normal, cubicCoord_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_same]
  have hx := (cubicHeight L μ c x).val_lt
  split_ifs <;> first | rfl | omega

/-- The seam of a coordinate mirror is trivial on the links transverse to the normal. -/
theorem cubicCoord_seam_linkEquiv_of_ne {μ ν : Fin (n + 1)} (hν : ν ≠ μ) (c : ℤ)
    (x : Fin (n + 1) → ZMod L) :
    (cubicCoord L hL μ c).seam (linkEquiv (x, ν)) = 1 := by
  have hs : (linkEquiv (x, ν) : CubicalCell (Fin (n + 1) → ZMod L) (Fin (n + 1)) 1).site = x :=
    rfl
  have hh : ((cubicCoord L hL μ c).height x).val = (cubicHeight L μ c x).val := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  rw [hh]
  simp only [cubicCoord_normal, cubicCoord_period, dotProduct_single_one_self, Int.ediv_one,
    Pi.single_eq_of_ne hν]
  have hx := (cubicHeight L μ c x).val_lt
  split_ifs <;> first | rfl | omega

/-- The photon reflection of the coordinate mirror is `x_μ ↦ c - x_μ`. -/
theorem cubicCoord_photon_toFun (μ : Fin (n + 1)) (c : ℤ) :
    (cubicCoord L hL μ c).photon.toLatticeReflection.toFun =
      (LatticeReflection.cubicCoord L μ c).toFun := by
  rw [cubicCoord_photon, SplitReflection.congrSteps_toFun]
  rfl

/-- The photon reflection of the coordinate mirror fixes the directions. -/
theorem cubicCoord_photon_dirs (μ : Fin (n + 1)) (c : ℤ) :
    (cubicCoord L hL μ c).photon.toLatticeReflection.dirs = Equiv.refl _ := by
  rw [cubicCoord_photon, SplitReflection.congrSteps_dirs]
  rfl

/-- The photon reflection of the coordinate mirror reverses exactly the normal direction. -/
theorem cubicCoord_photon_sign (μ : Fin (n + 1)) (c : ℤ) :
    (cubicCoord L hL μ c).photon.toLatticeReflection.sign =
      fun i ↦ if i = μ then -1 else 1 := by
  rw [cubicCoord_photon, SplitReflection.congrSteps_sign]
  rfl

/-- The photon reflection of the coordinate mirror cuts the cells cut by
`LatticeReflection.cubicCoord`. -/
theorem cubicCoord_photon_cut (μ : Fin (n + 1)) (c : ℤ) (k : ℕ) :
    (cubicCoord L hL μ c).photon.toLatticeReflection.cut k =
      (LatticeReflection.cubicCoord L μ c).cut k := by
  rw [cubicCoord_photon, SplitReflection.congrSteps_cut]
  rfl

/-- The photon reflection of the coordinate mirror maps the link from `t e_μ` to the link from
`(c - t - 1) e_μ`. -/
theorem cubicCoord_photon_cellMap_single (μ : Fin (n + 1)) (c : ℤ) (t : ZMod L) :
    (cubicCoord L hL μ c).photon.toLatticeReflection.cellMap (linkEquiv (Pi.single μ t, μ)) =
      linkEquiv (Pi.single μ (c - t - 1), μ) := by
  rw [cellMap_linkEquiv, cubicCoord_photon_toFun, cubicCoord_photon_dirs,
    cubicCoord_photon_sign]
  simp only [Equiv.refl_apply, ↓reduceIte, cubicProjHom_single,
    LatticeReflection.cubicCoord_toFun_single, Pi.single_sub]

end AffineSignedPerm.MirrorHeight

namespace AbelianGauge

variable {n : ℕ} (L : ℕ) [NeZero L] (hL : 2 ≤ L)

/-- **The gauge of a coordinate mirror** `x_μ = c₀/2`: in the doubled height `a` of `x` and the
coordinate `v = x_μ` read in `[0, L)`, it is `-1` iff `a ≤ L ∧ 2v + 1 ≤ a + L` or
`L + 2v + 1 ≤ a`, i.e. iff the `μ`-links from `x` up to the link from `x_μ = L - 1`, followed in
the unwrapped doubled heights `a, a + 2, …`, cross the level `L` or `3L` (the seam). Its link
field moves the seam `x_μ = -1 → 0` onto the seam of the mirror
(`exists_cubicBackground_eq_mul_cubicCoord_seam`). -/
noncomputable def cubicCoordGauge (μ : Fin (n + 1)) (c₀ : ℤ) (x : Fin (n + 1) → ZMod L) :
    Circle :=
  if ((cubicHeight L μ c₀ x).val ≤ L ∧ 2 * (x μ).val + 1 ≤ (cubicHeight L μ c₀ x).val + L) ∨
      L + 2 * (x μ).val + 1 ≤ (cubicHeight L μ c₀ x).val then -1 else 1

/-- **Every character is the seam of a coordinate mirror times the lowered character**, up to a
gauge transformation. -/
theorem exists_cubicBackground_eq_mul_cubicCoord_seam
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ) :
    ∃ g : (Fin (n + 1) → ZMod L) → Circle,
      cubicBackground L c =
        cubicBackground L (c - Pi.single (Set.powersetCard.ofSingleton μ) 1) *
          (MirrorHeight.cubicCoord L hL μ c₀).seam *
            gaugeLinkField (cubicProjHom (n + 1) L) g := by
  refine ⟨cubicCoordGauge L μ c₀, funext fun b ↦ ?_⟩
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.mul_apply, Pi.mul_apply, gaugeLinkField_linkEquiv, cubicProjHom_single,
    cubicBackground_linkEquiv, cubicBackground_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · have hz : (-1 : Circle) ^ c (Set.powersetCard.ofSingleton ν) =
        (-1 : Circle) ^ (c (Set.powersetCard.ofSingleton ν) - 1) * -1 := by
      rw [← zpow_add_one, sub_add_cancel]
    rw [Pi.sub_apply, Pi.single_eq_same, hz, MirrorHeight.cubicCoord_seam_linkEquiv_self]
    have hx := (x ν).val_lt
    have ha := (cubicHeight L ν c₀ x).val_lt
    have h1 : x ν = -1 ↔ (x ν).val + 1 = L := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    simp only [cubicCoordGauge, val_cubicHeight_add_single_self, Pi.add_apply, Pi.single_eq_same,
      ZMod.val_add_one_eq_ite, h1]
    split_ifs <;> first | omega | simp
  · have hne : Set.powersetCard.ofSingleton ν ≠ Set.powersetCard.ofSingleton μ :=
      Set.powersetCard.ofSingleton.injective.ne hν
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero,
      MirrorHeight.cubicCoord_seam_linkEquiv_of_ne L hL hν]
    simp only [cubicCoordGauge, cubicHeight_add_single_of_ne hν, Pi.add_apply,
      Pi.single_eq_of_ne hν.symm, add_zero, mul_one, inv_mul_cancel]

/-- A background even in the normal direction is invariant under the coordinate reflection. -/
theorem reflectLinkField_cubicBackground_cubicCoord
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ)
    (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    reflectLinkField (MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection
      (cubicBackground L c) = cubicBackground L c := by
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
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ)
    (hc : Even (c (Set.powersetCard.ofSingleton μ)))
    {b : CubicalCell (Fin (n + 1) → ZMod L) (Fin (n + 1)) 1}
    (hb : b ∈ (MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection.cut 1) :
    cubicBackground L c b = 1 := by
  rw [MirrorHeight.cubicCoord_photon_cut, mem_cubicCoord_cut_iff] at hb
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain rfl : μ = ν := Finset.mem_singleton.1 hb.1
  exact cubicBackground_linkEquiv_of_even _ hc x

/-! ### Holonomies around the coordinate cycles through `0` -/

/-- The background has holonomy `(-1)^{c {μ}}` around the coordinate cycle `t ↦ t e_μ`. -/
theorem prod_cubicBackground_linkEquiv_single (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) :
    ∏ t : ZMod L, cubicBackground L c (linkEquiv (Pi.single μ t, μ)) =
      (-1 : Circle) ^ c (Set.powersetCard.ofSingleton μ) := by
  simp only [cubicBackground_linkEquiv, Pi.single_eq_same]
  simp

/-- A gauge link field has trivial holonomy around the coordinate cycle `t ↦ t e_μ`. -/
theorem prod_gaugeLinkField_cubicProjHom_single (g : (Fin (n + 1) → ZMod L) → Circle)
    (μ : Fin (n + 1)) :
    ∏ t : ZMod L,
      gaugeLinkField (cubicProjHom (n + 1) L) g (linkEquiv (Pi.single μ t, μ)) = 1 := by
  simp only [gaugeLinkField_linkEquiv, cubicProjHom_single, ← Pi.single_add]
  have h : ∏ t : ZMod L, g (Pi.single μ (t + 1)) = ∏ t, g (Pi.single μ t) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, h, inv_mul_cancel]

/-- **The seam of a coordinate mirror has holonomy `-1`** around the coordinate cycle normal to
it: it is the background of the character `c = e_{{μ}}` up to a gauge transformation. -/
theorem prod_cubicCoord_seam_single (μ : Fin (n + 1)) (c₀ : ℤ) :
    ∏ t : ZMod L, (MirrorHeight.cubicCoord L hL μ c₀).seam (linkEquiv (Pi.single μ t, μ)) =
      -1 := by
  obtain ⟨g, hg⟩ := exists_cubicBackground_eq_mul_cubicCoord_seam L hL
    (Pi.single (Set.powersetCard.ofSingleton μ) 1) μ c₀
  have hhol := congrArg (fun τ ↦ ∏ t : ZMod L, τ (linkEquiv (Pi.single μ t, μ))) hg
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, prod_cubicBackground_linkEquiv_single,
    prod_gaugeLinkField_cubicProjHom_single, sub_self, Pi.single_eq_same, Pi.zero_apply,
    zpow_one, zpow_zero, one_mul, mul_one] at hhol
  exact hhol.symm

/-- A background invariant under the coordinate reflection and trivial on its cut links has
trivial holonomy around the coordinate cycle normal to the mirror: the reflection pairs the link
from `t` with the link from `c₀ - t - 1`, and the unpaired links are cut. -/
theorem prod_eq_one_of_reflectLinkField_cubicCoord {μ : Fin (n + 1)} {c₀ : ℤ}
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod L) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection τ₀ = τ₀)
    (hcut : ∀ b ∈ (MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection.cut 1,
      τ₀ b = 1) :
    ∏ t : ZMod L, τ₀ (linkEquiv (Pi.single μ t, μ)) = 1 := by
  have hsign : (((MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection.sign μ : ℤˣ) :
      ℤ) = -1 := by
    rw [MirrorHeight.cubicCoord_photon_sign]
    simp
  have hrefl : ∀ t : ZMod L, τ₀ (linkEquiv (Pi.single μ t, μ)) =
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

/-- On the torus of side `1` every background is invariant under the coordinate reflection:
every link starts on the seam, and the background is `±1`. -/
theorem reflectLinkField_cubicBackground_one (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (c₀ : ℤ) :
    reflectLinkField ((SplitReflection.cubicCoord 1 μ c₀).congrSteps
      (cubicProjHom_steps (n + 1) 1)).toLatticeReflection (cubicBackground 1 c) =
        cubicBackground 1 c := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [reflectLinkField_linkEquiv, SplitReflection.congrSteps_dirs,
    SplitReflection.congrSteps_sign, cubicBackground_linkEquiv, cubicBackground_linkEquiv,
    ite_eq_left (Subsingleton.elim _ _), ite_eq_left (Subsingleton.elim _ _)]
  change ((-1 : Circle) ^ c (Set.powersetCard.ofSingleton ν)) ^
    (((LatticeReflection.cubicCoord 1 μ c₀).sign ν : ℤˣ) : ℤ) = _
  rw [LatticeReflection.cubicCoord_sign]
  rcases Int.even_or_odd (c (Set.powersetCard.ofSingleton ν)) with hk | hk
  · split_ifs <;> simp [hk.neg_one_zpow]
  · split_ifs <;> simp [hk.neg_one_zpow]

variable {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {r : ℝ}

/-- **Reflection positivity at the coordinate mirror `x_μ = c₀/2` of the cubic torus of side
`L ≥ 2` of the law of a boundary character** odd in the normal direction (e.g. the antiperiodic
torus `C(L)`, `c = 1`, for even and odd `L`). The statement also holds for `L = 1`, where no
cell is upper (`cubicUpperCells_one`). -/
theorem isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ)
    (hc : Odd (c (Set.powersetCard.ofSingleton μ))) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((chamberLaw (cubicProjHom (n + 1) L) σ w ρ M (cubicBackground L c) r).map
        (fieldStrength _ r 1))
      (pullback (R := ℝ) (LatticeReflection.cubicCoord L μ c₀).toFun
        (LatticeReflection.cubicCoord L μ c₀).dirs (LatticeReflection.cubicCoord L μ c₀).sign
        (Pi.single · 1) 2)
      (cubicUpperCells L μ c₀ 2) := by
  rcases Nat.lt_or_ge L 2 with hL1 | hL
  · obtain rfl : L = 1 := by have := NeZero.pos L; omega
    rw [cubicUpperCells_one]
    exact RandomField.isReflectionPositiveOn_empty _ _
  obtain ⟨g, hg⟩ := exists_cubicBackground_eq_mul_cubicCoord_seam L hL c μ c₀
  have hc' : Even ((c - Pi.single (Set.powersetCard.ofSingleton μ) 1 :
      Set.powersetCard (Fin (n + 1)) 1 → ℤ) (Set.powersetCard.ofSingleton μ)) := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hc.sub_odd odd_one
  rw [hg, chamberLaw_mul_gaugeLinkField]
  exact MirrorHeight.isReflectionPositiveOn_chamberLaw_cubicCoord L hL μ c₀ hσ hσσ hw hρ M
    (reflectLinkField_cubicBackground_cubicCoord L hL _ μ c₀ hc')
    (fun _ hb ↦ cubicBackground_eq_one_of_mem_cut_cubicCoord L hL _ μ c₀ hc' hb) hr

/-- **Invariance at the coordinate mirror `x_μ = c₀/2` of the cubic torus of side `L ≥ 2` of the
law of a boundary character** odd in the normal direction. The statement also holds for `L = 1`,
where every background is invariant (`reflectLinkField_cubicBackground_one`). -/
theorem measurePreserving_chamberLaw_cubicBackground_cubicCoord
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (μ : Fin (n + 1)) (c₀ : ℤ)
    (hc : Odd (c (Set.powersetCard.ofSingleton μ))) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (M : ℝ) (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (LatticeReflection.cubicCoord L μ c₀).toFun
        (LatticeReflection.cubicCoord L μ c₀).dirs (LatticeReflection.cubicCoord L μ c₀).sign
        (Pi.single · 1) 2)
      ((chamberLaw (cubicProjHom (n + 1) L) σ w ρ M (cubicBackground L c) r).map
        (fieldStrength _ r 1))
      ((chamberLaw (cubicProjHom (n + 1) L) σ w ρ M (cubicBackground L c) r).map
        (fieldStrength _ r 1)) := by
  rcases Nat.lt_or_ge L 2 with hL1 | hL
  · obtain rfl : L = 1 := by have := NeZero.pos L; omega
    have h := measurePreserving_pullback_map_fieldStrength_chamberLaw w ρ M (cubicBackground 1 c)
      hσ hσσ ((SplitReflection.cubicCoord 1 μ c₀).congrSteps
        (cubicProjHom_steps (n + 1) 1)).toLatticeReflection (m := Pi.single μ 1)
      (by rw [dotProduct_single_one_self]; exact one_dvd 2)
      (by
        rw [SplitReflection.congrSteps_signedPerm]
        exact LatticeReflection.signedPerm_cubicCoord 1 μ c₀ _) hr (g := 1)
      (by rw [gaugeLinkField_one, mul_one, reflectLinkField_cubicBackground_one])
    simp only [SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
      SplitReflection.congrSteps_sign] at h
    rwa [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicProjHom (n + 1) 1 (Pi.single μ 1)) (1 + 1)
      = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
        congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicProjHom_steps (n + 1) 1).symm] at h
  obtain ⟨g, hg⟩ := exists_cubicBackground_eq_mul_cubicCoord_seam L hL c μ c₀
  have hc' : Even ((c - Pi.single (Set.powersetCard.ofSingleton μ) 1 :
      Set.powersetCard (Fin (n + 1)) 1 → ℤ) (Set.powersetCard.ofSingleton μ)) := by
    rw [Pi.sub_apply, Pi.single_eq_same]
    exact hc.sub_odd odd_one
  rw [hg, chamberLaw_mul_gaugeLinkField]
  exact MirrorHeight.measurePreserving_chamberLaw_cubicCoord L hL μ c₀ hσ hσσ M
    (reflectLinkField_cubicBackground_cubicCoord L hL _ μ c₀ hc') hr

/-- **No admissible decomposition at a coordinate mirror for a character even in the normal
direction**: the holonomies around the cycle normal to the mirror differ. -/
theorem not_exists_admissible_cubicCoord (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (μ : Fin (n + 1)) (c₀ : ℤ) (hc : Even (c (Set.powersetCard.ofSingleton μ))) :
    ¬ ∃ (τ₀ : CubicalCell (Fin (n + 1) → ZMod L) (Fin (n + 1)) 1 → Circle)
      (g : (Fin (n + 1) → ZMod L) → Circle),
      reflectLinkField (MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection τ₀ = τ₀ ∧
      (∀ b ∈ (MirrorHeight.cubicCoord L hL μ c₀).photon.toLatticeReflection.cut 1, τ₀ b = 1) ∧
      cubicBackground L c =
        τ₀ * (MirrorHeight.cubicCoord L hL μ c₀).seam *
          gaugeLinkField (cubicProjHom (n + 1) L) g := by
  rintro ⟨τ₀, g, hτ₀, hcut, h⟩
  have hhol := congrArg (fun τ ↦ ∏ t : ZMod L, τ (linkEquiv (Pi.single μ t, μ))) h
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, prod_cubicBackground_linkEquiv_single,
    hc.neg_one_zpow, prod_cubicCoord_seam_single, prod_gaugeLinkField_cubicProjHom_single,
    prod_eq_one_of_reflectLinkField_cubicCoord L hL hτ₀ hcut, mul_one, one_mul] at hhol
  exact Circle.neg_ne_self 1 hhol.symm

end AbelianGauge
