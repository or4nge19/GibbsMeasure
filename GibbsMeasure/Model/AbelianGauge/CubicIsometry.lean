/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLawIsometry
public import GibbsMeasure.Model.AbelianGauge.CubicSymmetry
public import GibbsMeasure.Model.AbelianGauge.CubicPeriods

/-!
# The lattice isometries of the rectangular cubic tori

An element `g = (v, r)` of `W = ℤⁿ⁺¹ ⋊ SignedPerm` with directions `σ = r.right` maps the
rectangular cubic torus of sides `N` onto the torus of sides `N'` with `N' (σ i) = N i`:
`(g x)_j = v_j + t_j x_{σ⁻¹ j}` (`cubicIsometry`, a `LatticeIsometry` along the steps of
`cubicProjHom`). It covers the action of `g` on `ℤⁿ⁺¹` (`cubicIsometry_cubicProjHom`), and for
equal sides it is the action `x ↦ g • x` of `W` on `Fin (n + 1) → ZMod L`
(`cubicIsometry_const_toFun`). The pullback of a boundary character `c'` of `N'` is the character
`c' ∘ σ` of `N` times the gauge link field of `translateGauge`
(`pullbackLinkField_cubicBackground`, `exists_pullbackLinkField_cubicBackground`), so
the law of every boundary character is covariant under `W` (`map_pullbackConfig_chamberLaw_cubic`,
`map_pullback_map_fieldStrength_chamberLaw_cubic`, `shiftedPartition_pullback_cubic`; LPM1 §3.1:
`μ_{g𝕋} = ((g⁻¹)^*)_* μ_𝕋`). The coordinate transposition between `C(N)` and `C(N ∘ swap μ ν)`
(`cubicTransposition`) maps the antiperiodic background exactly to the antiperiodic background
(`pullbackLinkField_cubicTransposition_cubicBackground_one`), which identifies the shifted
partition functions of the two tori (`shiftedPartition_pullback_cubicTransposition`), the step
that changes the time direction of the slab trace (LPM1 Proposition `thm:slab-gaussian`).

## References

* LPM1 (QED₃ infinite-lattice reflection positivity), §3.1 and Proposition `thm:slab-gaussian`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm

namespace CubicalCochain

variable {n : ℕ}

/-- The sides along the relabelled coordinate: `N (σ⁻¹ j) = N' j`. -/
theorem cubicSide_symm {N N' : Fin (n + 1) → ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hN : ∀ i, N' (σ i) = N i) (j : Fin (n + 1)) : N (σ.symm j) = N' j := by
  rw [← hN, Equiv.apply_symm_apply]

/-- **The map of `g ∈ W`** from the torus of sides `N` to that of sides `N'`:
`(g x)_j = v_j + t_j x_{σ⁻¹ j}`, the coordinate `x_{σ⁻¹ j}` read in `ZMod (N' j)` through
`N (σ⁻¹ j) = N' j`. -/
def cubicMap (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (x : ∀ i, ZMod (N i)) (j : Fin (n + 1)) :
    ZMod (N' j) :=
  (translationPart g j : ZMod (N' j)) + ((g.right.left j : ℤˣ) : ℤ) •
    ZMod.ringEquivCongr (cubicSide_symm hN j) (x (g.right.right.symm j))

/-- **The map covers the action of `g` on `ℤⁿ⁺¹`.** -/
theorem cubicMap_cubicProjHom (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (v : Fin (n + 1) → ℤ) :
    cubicMap N N' g hN (cubicProjHom N v) = cubicProjHom N' (g • v) := by
  funext j
  simp only [cubicMap, cubicProjHom_apply, ZMod.ringEquivCongr_intCast]
  rw [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Units.smul_def, Equiv.Perm.inv_def,
    zsmul_eq_mul, smul_eq_mul]
  push_cast
  rfl

/-- The sides of the inverse: `N (σ⁻¹ j) = N' j` along the directions of `g⁻¹`. -/
theorem cubicSide_inv {N N' : Fin (n + 1) → ℕ} {g : AffineSignedPerm (Fin (n + 1))}
    (hN : ∀ i, N' (g.right.right i) = N i) (j : Fin (n + 1)) : N (g⁻¹.right.right j) = N' j :=
  cubicSide_symm hN j

/-- `g⁻¹` undoes `g`. -/
theorem cubicMap_inv_cubicMap (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (x : ∀ i, ZMod (N i)) :
    cubicMap N' N g⁻¹ (cubicSide_inv hN) (cubicMap N N' g hN x) = x := by
  obtain ⟨v, rfl⟩ := cubicProjHom_surjective N x
  rw [cubicMap_cubicProjHom, cubicMap_cubicProjHom, inv_smul_smul]

/-- `g` undoes `g⁻¹`. -/
theorem cubicMap_cubicMap_inv (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (y : ∀ i, ZMod (N' i)) :
    cubicMap N N' g hN (cubicMap N' N g⁻¹ (cubicSide_inv hN) y) = y := by
  obtain ⟨v, rfl⟩ := cubicProjHom_surjective N' y
  rw [cubicMap_cubicProjHom, cubicMap_cubicProjHom, smul_inv_smul]

/-- **The map is cubical**: the step `e_i` goes to `t_{σ i} e_{σ i}`. -/
theorem cubicMap_add_single (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (x : ∀ i, ZMod (N i)) (i : Fin (n + 1)) :
    cubicMap N N' g hN (x + cubicProjHom N (Pi.single i 1)) =
      cubicMap N N' g hN x + ((g.right.left (g.right.right i) : ℤˣ) : ℤ) •
        cubicProjHom N' (Pi.single (g.right.right i) 1) := by
  obtain ⟨v, rfl⟩ := cubicProjHom_surjective N x
  rw [← map_add, cubicMap_cubicProjHom, cubicMap_cubicProjHom, smul_add_single, map_add,
    map_zsmul]

/-- **The lattice isometry of `g ∈ W`** from the cubic torus of sides `N` to that of sides `N'`,
`N' (σ i) = N i`: `(g x)_j = v_j + t_j x_{σ⁻¹ j}`. -/
noncomputable def cubicIsometry (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) :
    LatticeIsometry (fun μ ↦ cubicProjHom N (Pi.single μ 1))
      (fun μ ↦ cubicProjHom N' (Pi.single μ 1)) where
  toFun := cubicMap N N' g hN
  invFun := cubicMap N' N g⁻¹ (cubicSide_inv hN)
  left_inv := cubicMap_inv_cubicMap N N' g hN
  right_inv := cubicMap_cubicMap_inv N N' g hN
  dirs := g.right.right
  sign i := g.right.left (g.right.right i)
  map_add_step := cubicMap_add_single N N' g hN

theorem cubicIsometry_dirs (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) : (cubicIsometry N N' g hN).dirs = g.right.right :=
  rfl

theorem cubicIsometry_sign (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (i : Fin (n + 1)) :
    (cubicIsometry N N' g hN).sign i = g.right.left (g.right.right i) :=
  rfl

/-- **The isometry covers the action of `g` on `ℤⁿ⁺¹`.** -/
theorem cubicIsometry_cubicProjHom (N N' : Fin (n + 1) → ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (v : Fin (n + 1) → ℤ) :
    (cubicIsometry N N' g hN).toFun (cubicProjHom N v) = cubicProjHom N' (g • v) :=
  cubicMap_cubicProjHom N N' g hN v

/-- **For equal sides the isometry is the action of `W`** on `Fin (n + 1) → ZMod L`. -/
theorem cubicIsometry_const_toFun (L : ℕ) (g : AffineSignedPerm (Fin (n + 1)))
    (x : Fin (n + 1) → ZMod L) :
    (cubicIsometry (fun _ ↦ L) (fun _ ↦ L) g fun _ ↦ rfl).toFun x = g • x := by
  funext j
  change cubicMap (fun _ ↦ L) (fun _ ↦ L) g (fun _ ↦ rfl) x j = (g • x) j
  rw [cubicMap, ZMod.ringEquivCongr_refl_apply, AffineSignedPerm.smul_apply,
    SignedPerm.smul_apply, Units.smul_def, Equiv.Perm.inv_def]

/-- **The coordinate transposition** from `C(N)` to `C(N ∘ swap μ ν)`. -/
noncomputable def cubicTransposition (N : Fin (n + 1) → ℕ) (μ ν : Fin (n + 1)) :
    LatticeIsometry (fun i ↦ cubicProjHom N (Pi.single i 1))
      (fun i ↦ cubicProjHom (N ∘ Equiv.swap μ ν) (Pi.single i 1)) :=
  cubicIsometry N (N ∘ Equiv.swap μ ν)
    (SemidirectProduct.inr (SemidirectProduct.inr (Equiv.swap μ ν))) fun i ↦ by simp

/-- **The quotient presentation of the rectangular cubic torus as a lattice isometry**: for a
period lattice `Γ = ker (cubicProjHom N)`, the identification `cubicQuotientEquiv` of
`(Fin (n + 1) → ℤ) ⧸ Γ` with `∀ i, ZMod (N i)`, along the unit steps, with the identity directions
and the signs `+1`. -/
noncomputable def cubicQuotientIsometry (N : Fin (n + 1) → ℕ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ) :
    LatticeIsometry (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1))
      (fun μ ↦ cubicProjHom N (Pi.single μ 1)) where
  toEquiv := (cubicQuotientEquiv N hΓ).toEquiv
  dirs := Equiv.refl _
  sign _ := 1
  map_add_step x i := by
    change cubicQuotientEquiv N hΓ (x + QuotientAddGroup.mk' Γ (Pi.single i 1)) = _
    rw [map_add, QuotientAddGroup.mk'_apply, cubicQuotientEquiv_mk, Units.val_one, one_zsmul]
    rfl

theorem cubicQuotientIsometry_toFun_mk (N : Fin (n + 1) → ℕ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ) (v : Fin (n + 1) → ℤ) :
    (cubicQuotientIsometry N hΓ).toFun (v : (Fin (n + 1) → ℤ) ⧸ Γ) = cubicProjHom N v :=
  rfl

end CubicalCochain

namespace AbelianGauge

variable {n : ℕ}

/-- The shift of the seams under `g`: the seam of direction `σ ν` of the image torus pulls back
to the level `x_ν = A ν - 1`. -/
def cubicIsometryShift (g : AffineSignedPerm (Fin (n + 1))) (ν : Fin (n + 1)) : ℤ :=
  if g.right.left (g.right.right ν) = 1 then -translationPart g (g.right.right ν)
  else translationPart g (g.right.right ν) + 1

/-- **The pullback of a boundary character** of `N'` under `g` is the character `c' ∘ σ` of `N`
times the gauge link field of `translateGauge`: the seams move to the levels
`cubicIsometryShift g - 1`. -/
theorem pullbackLinkField_cubicBackground (N N' : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (c' : Set.powersetCard (Fin (n + 1)) 1 → ℤ) :
    pullbackLinkField (cubicIsometry N N' g hN) (cubicBackground N' c') =
      cubicBackground N (fun I ↦ c' (Set.powersetCard.map 1 g.right.right.toEmbedding I)) *
        gaugeLinkField (cubicProjHom N)
          (translateGauge N (fun I ↦ c' (Set.powersetCard.map 1 g.right.right.toEmbedding I))
            (cubicProjHom N (cubicIsometryShift g))) := by
  set σ := g.right.right
  set c'' : Set.powersetCard (Fin (n + 1)) 1 → ℤ :=
    fun I ↦ c' (Set.powersetCard.map 1 σ.toEmbedding I)
  set A : Fin (n + 1) → ℤ := cubicIsometryShift g
  set a : ∀ i, ZMod (N i) := cubicProjHom N A
  rw [← cubicBackground_translate N c'' (cubicProjHom_single N) a]
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨u, rfl⟩ := cubicProjHom_surjective N x
  have hb : (⟨(linkEquiv (cubicProjHom N u, ν) :
      CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1).site + -a,
      (linkEquiv (cubicProjHom N u, ν) : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1).dirs⟩ :
        CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1) =
        linkEquiv (cubicProjHom N u + -a, ν) := rfl
  rw [pullbackLinkField_linkEquiv, hb, cubicBackground_linkEquiv, cubicBackground_linkEquiv,
    cubicIsometry_cubicProjHom, cubicIsometry_dirs, cubicIsometry_sign]
  have hc : c'' (Set.powersetCard.ofSingleton ν) = c' (Set.powersetCard.ofSingleton (σ ν)) := by
    simp only [c'']
    congr 1
  rw [hc]
  set t := g.right.left (σ ν)
  have hpow (z : Circle) (hz : z * z = 1) : z ^ ((t : ℤˣ) : ℤ) = z := by
    rcases Int.units_eq_one_or t with h | h
    · rw [h, Units.val_one, zpow_one]
    · rw [h, Units.val_neg, Units.val_one, zpow_neg_one]
      exact (eq_inv_of_mul_eq_one_left hz).symm
  have hsq : ((-1 : Circle) ^ c' (Set.powersetCard.ofSingleton (σ ν))) *
      ((-1 : Circle) ^ c' (Set.powersetCard.ofSingleton (σ ν))) = 1 := by
    rw [← zpow_add, ← two_mul, zpow_mul]
    simp
  have hcond : ((cubicProjHom N' (g • u) - if t = -1 then
      cubicProjHom N' (Pi.single (σ ν) 1) else 0) (σ ν) = -1) ↔
        (cubicProjHom N u + -a) ν = -1 := by
    have h1 : ((cubicProjHom N' (g • u) - if t = -1 then
        cubicProjHom N' (Pi.single (σ ν) 1) else 0) (σ ν) = -1) ↔
          (N' (σ ν) : ℤ) ∣ (g • u) (σ ν) - (if t = -1 then 1 else 0) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero (b := (-1 : ZMod (N' (σ ν))))]
      split_ifs <;> simp only [Pi.sub_apply, cubicProjHom_apply, Pi.single_eq_same,
        Pi.zero_apply, sub_zero, sub_neg_eq_add] <;> push_cast <;> ring_nf
    have h2 : (cubicProjHom N u + -a) ν = -1 ↔ (N ν : ℤ) ∣ u ν - A ν + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero (b := (-1 : ZMod (N ν)))]
      simp only [a, Pi.add_apply, Pi.neg_apply, cubicProjHom_apply]
      push_cast
      ring_nf
    rw [h1, h2, hN ν]
    have hg : (g • u) (σ ν) = translationPart g (σ ν) + (t : ℤ) * u ν := by
      rw [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Units.smul_def, smul_eq_mul]
      simp [σ, t]
    rw [hg]
    simp only [A, cubicIsometryShift, show g.right.left (g.right.right ν) = t from rfl,
      show translationPart g (g.right.right ν) = translationPart g (σ ν) from rfl]
    rcases Int.units_eq_one_or t with h | h
    · rw [h]
      simp only [Units.val_one, one_mul, ite_true, show ¬((1 : ℤˣ) = -1) by decide, ite_false]
      constructor <;> intro hd <;> convert hd using 1 <;> ring
    · rw [h]
      simp only [show ¬((-1 : ℤˣ) = 1) by decide, ite_false, ite_true, Units.val_neg,
        Units.val_one]
      rw [← dvd_neg]
      constructor <;> intro hd <;> convert hd using 1 <;> ring
  by_cases hx : (cubicProjHom N u + -a) ν = -1
  · rw [ite_eq_left (hcond.2 hx), ite_eq_left hx, hpow _ hsq]
  · rw [ite_eq_right (fun h ↦ hx (hcond.1 h)), ite_eq_right hx, one_zpow]

/-- **The pullback of a boundary character** of `N'` under `g` is the character `c' ∘ σ` of `N`,
up to a gauge transformation. -/
theorem exists_pullbackLinkField_cubicBackground (N N' : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (c' : Set.powersetCard (Fin (n + 1)) 1 → ℤ) :
    ∃ h : (∀ i, ZMod (N i)) → Circle,
      pullbackLinkField (cubicIsometry N N' g hN) (cubicBackground N' c') =
        cubicBackground N (fun I ↦ c' (Set.powersetCard.map 1 g.right.right.toEmbedding I)) *
          gaugeLinkField (cubicProjHom N) h :=
  ⟨_, pullbackLinkField_cubicBackground N N' g hN c'⟩

/-- The translation gauge of the zero translation is trivial. -/
theorem translateGauge_zero (N : Fin (n + 1) → ℕ) (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) :
    translateGauge N c 0 = 1 := by
  funext x
  simp [translateGauge]

/-- The transposition maps the antiperiodic background to the antiperiodic background. -/
theorem pullbackLinkField_cubicTransposition_cubicBackground_one (N : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] (μ ν : Fin (n + 1)) :
    pullbackLinkField (cubicTransposition N μ ν) (cubicBackground (N ∘ Equiv.swap μ ν) 1) =
      cubicBackground N 1 := by
  have hA : cubicIsometryShift
      (SemidirectProduct.inr (SemidirectProduct.inr (Equiv.swap μ ν)) :
        AffineSignedPerm (Fin (n + 1))) = 0 := by
    funext i
    simp [cubicIsometryShift, translationPart_inr]
  have h := pullbackLinkField_cubicBackground N (N ∘ Equiv.swap μ ν)
    (SemidirectProduct.inr (SemidirectProduct.inr (Equiv.swap μ ν))) (fun i ↦ by simp) 1
  rw [hA, map_zero, show (fun I ↦ (1 : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (Set.powersetCard.map 1 _ I)) = 1 from rfl, translateGauge_zero, gaugeLinkField_one,
    mul_one] at h
  exact h

/-- **The pullback of a boundary character to a quotient presentation** of the rectangular
torus: on the link `v → v + e_ν` it is `(-1)^{c {ν}}` if `x_ν ≡ -1 mod N ν`, `1` otherwise. -/
theorem pullbackLinkField_cubicQuotientIsometry_cubicBackground (N : Fin (n + 1) → ℕ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ)
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (v : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) :
    pullbackLinkField (cubicQuotientIsometry N hΓ) (cubicBackground N c)
        (linkEquiv ((v : (Fin (n + 1) → ℤ) ⧸ Γ), ν)) =
      if (N ν : ℤ) ∣ v ν + 1 then (-1 : Circle) ^ c (Set.powersetCard.ofSingleton ν) else 1 := by
  rw [pullbackLinkField_linkEquiv]
  have hs : (cubicQuotientIsometry N hΓ).sign ν = 1 := rfl
  have hd : (cubicQuotientIsometry N hΓ).dirs ν = ν := rfl
  rw [hs, hd, ite_eq_right (show ¬((1 : ℤˣ) = -1) by decide), sub_zero, Units.val_one, zpow_one,
    cubicQuotientIsometry_toFun_mk, cubicBackground_linkEquiv, cubicProjHom_apply]
  exact if_congr (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one,
    add_eq_zero_iff_eq_neg]) rfl rfl

variable {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  (hσ : ∀ μ, (σ μ).IsHermitian)
  (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {r : ℝ}

include hσ hσσ in
/-- **`W`-covariance of the law of a boundary character of the cubic torus**: `g` carries the law
of the character `c'` on the torus of sides `N'` to the law of the character `c' ∘ σ` on the
torus of sides `N`. -/
theorem map_pullbackConfig_chamberLaw_cubic (N N' : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N' i)] (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (c' : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (hr : 0 < r) :
    (chamberLaw (cubicProjHom N') σ w ρ M (cubicBackground N' c') r).map
        (pullbackConfig (cubicIsometry N N' g hN) r 1) =
      chamberLaw (cubicProjHom N) σ w ρ M
        (cubicBackground N (fun I ↦ c' (Set.powersetCard.map 1 g.right.right.toEmbedding I)))
          r := by
  rw [map_pullbackConfig_chamberLaw (cubicIsometry N N' g hN) hσ hσσ w ρ M _ hr,
    pullbackLinkField_cubicBackground, chamberLaw_mul_gaugeLinkField]

include hσ hσσ in
/-- **`W`-covariance of the field-strength law of a boundary character.** -/
theorem map_pullback_map_fieldStrength_chamberLaw_cubic (N N' : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N' i)] (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (c' : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (hr : 0 < r) :
    ((chamberLaw (cubicProjHom N') σ w ρ M (cubicBackground N' c') r).map
        (fieldStrength _ r 1)).map
        (pullback (cubicIsometry N N' g hN).toFun (cubicIsometry N N' g hN).dirs
          (cubicIsometry N N' g hN).sign (fun μ ↦ cubicProjHom N' (Pi.single μ 1)) (1 + 1)) =
      (chamberLaw (cubicProjHom N) σ w ρ M
        (cubicBackground N (fun I ↦ c' (Set.powersetCard.map 1 g.right.right.toEmbedding I)))
          r).map (fieldStrength _ r 1) := by
  rw [map_pullback_map_fieldStrength_chamberLaw (cubicIsometry N N' g hN) hσ hσσ w ρ M _ hr,
    pullbackLinkField_cubicBackground, chamberLaw_mul_gaugeLinkField]

include hσ hσσ in
/-- **`W`-covariance of the shifted partition functions** of a boundary character:
`Z_N(g* β) = Z_{N'}(β)`. -/
theorem shiftedPartition_pullback_cubic (N N' : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N' i)] (g : AffineSignedPerm (Fin (n + 1)))
    (hN : ∀ i, N' (g.right.right i) = N i) (c' : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (hr : 0 < r) (β : CubicalCell (∀ i, ZMod (N' i)) (Fin (n + 1)) 2 → ℝ) :
    RandomField.shiftedPartition volume
        (fieldStrength (fun μ ↦ cubicProjHom N (Pi.single μ 1)) r 1)
        (chamberWeight (cubicProjHom N) σ w ρ M
          (cubicBackground N (fun I ↦ c' (Set.powersetCard.map 1 g.right.right.toEmbedding I)))
          (r := r))
        (pullback (cubicIsometry N N' g hN).toFun (cubicIsometry N N' g hN).dirs
          (cubicIsometry N N' g hN).sign (fun μ ↦ cubicProjHom N' (Pi.single μ 1)) 2 β) =
      RandomField.shiftedPartition volume
        (fieldStrength (fun μ ↦ cubicProjHom N' (Pi.single μ 1)) r 1)
        (chamberWeight (cubicProjHom N') σ w ρ M (cubicBackground N' c') (r := r)) β := by
  rw [← shiftedPartition_pullback (cubicIsometry N N' g hN) hσ hσσ w ρ M _ hr β,
    pullbackLinkField_cubicBackground]
  congr 1
  funext c
  simp only [chamberWeight]
  rw [mul_right_comm, det_chamberDirac_mul_gaugeLinkField]

include hσ hσσ in
/-- **The transposition of two directions** identifies the antiperiodic shifted partition
functions of `C(N)` and `C(N ∘ swap μ ν)` (LPM1 Proposition `thm:slab-gaussian`). -/
theorem shiftedPartition_pullback_cubicTransposition (N : Fin (n + 1) → ℕ)
    [∀ i, NeZero (N i)] (μ ν : Fin (n + 1)) [∀ i, NeZero ((N ∘ Equiv.swap μ ν) i)] (hr : 0 < r)
    (β : CubicalCell (∀ i, ZMod ((N ∘ Equiv.swap μ ν) i)) (Fin (n + 1)) 2 → ℝ) :
    RandomField.shiftedPartition volume
        (fieldStrength (fun i ↦ cubicProjHom N (Pi.single i 1)) r 1)
        (chamberWeight (cubicProjHom N) σ w ρ M (cubicBackground N 1) (r := r))
        (pullback (cubicTransposition N μ ν).toFun (cubicTransposition N μ ν).dirs
          (cubicTransposition N μ ν).sign
          (fun i ↦ cubicProjHom (N ∘ Equiv.swap μ ν) (Pi.single i 1)) 2 β) =
      RandomField.shiftedPartition volume
        (fieldStrength (fun i ↦ cubicProjHom (N ∘ Equiv.swap μ ν) (Pi.single i 1)) r 1)
        (chamberWeight (cubicProjHom (N ∘ Equiv.swap μ ν)) σ w ρ M
          (cubicBackground (N ∘ Equiv.swap μ ν) 1) (r := r)) β := by
  have h := shiftedPartition_pullback (cubicTransposition N μ ν) hσ hσσ w ρ M
    (cubicBackground (N ∘ Equiv.swap μ ν) 1) hr β
  rwa [pullbackLinkField_cubicTransposition_cubicBackground_one] at h

include hσ hσσ in
/-- **The partition function in a quotient presentation of the rectangular cubic torus**: on
`(Fin (n + 1) → ℤ) ⧸ Γ`, `Γ = ker (cubicProjHom N)`, a background equal to `-1` exactly on the
`ν`-links from `x_ν ≡ -1 mod N ν` has the partition function of the antiperiodic background
`cubicBackground N 1` of `∀ i, ZMod (N i)` (`shiftedPartition_pullback` along
`cubicQuotientIsometry`). -/
theorem integral_photonFermionWeight_cubicQuotient (N : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
    [DecidableEq ((Fin (n + 1) → ℤ) ⧸ Γ)] (hΓ : (cubicProjHom N).ker = Γ)
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle)
    (hτ : ∀ (v : Fin (n + 1) → ℤ) ν,
      τ (linkEquiv ((v : (Fin (n + 1) → ℤ) ⧸ Γ), ν)) = if (N ν : ℤ) ∣ v ν + 1 then -1 else 1)
    (hr : 0 < r) :
    ∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' Γ) σ w ρ M τ c =
      ∫ c : Configuration (fun μ ↦ cubicProjHom N (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom N) σ w ρ M (cubicBackground N 1) c := by
  have hτ' : pullbackLinkField (cubicQuotientIsometry N hΓ) (cubicBackground N 1) = τ := by
    funext b
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      rw [pullbackLinkField_cubicQuotientIsometry_cubicBackground, hτ, Pi.one_apply, zpow_one]
  have h := shiftedPartition_pullback (cubicQuotientIsometry N hΓ) hσ hσσ w ρ M
    (cubicBackground N 1) hr 0
  rw [map_zero, hτ'] at h
  rw [← toReal_shiftedPartition_photonFermion_zero, ← toReal_shiftedPartition_photonFermion_zero,
    h]

end AbelianGauge
