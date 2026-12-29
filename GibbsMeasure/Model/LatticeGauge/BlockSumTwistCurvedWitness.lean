/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerReadBall
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing

/-!
# A witness with curvature at depth two for the bound on `B_n` on the cone of a link

Said first: the objects are the carrier's averaged fields `levelFieldN` (the block average (0.4)
of T. Bałaban, CMP 109 (1987), iterated: a READING of the print's `Ūⁿ`), on HERMITIAN fields, at
any nontrivial C*-algebra `A` with a nonzero self-adjoint element `σ`, `d = 2`, `L = 2`, the
coarsest torus `(ℤ/15)²`, depth `K = 2`, spacing `η = 1/4` (so `L^K η = 1`), the level `0`.

* `exists_levelFieldN_twistField_sub_ne_zero_of_coneBallGauge_curved`: the hypotheses of
  `exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge` met at a CURVED background
  `exp (i Z₀)` (`Z₀ = τ σ` on one link and `0` elsewhere: a plaquette `exp (i τ σ) ≠ 1`, not
  central when `σ` is not) and a twist, with the gauge of the cube `u = 1`, at DEPTH TWO, the left
  side `‖Ū⁰(exp (i Y') U₀)(c) - Ū⁰(U₀)(c)‖` POSITIVE, and the conclusion.
-/

@[expose] public section

open Complex
open scoped Real

namespace LatticeGauge

section Witness

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

/-- Said first: a WITNESS for `exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge` (the
bound on `B_n`, CMP 99b extract B.md:317, PDF p. 406, on the cone of a link, the gauge and the
fields asked on a fine ball), applied there at any nontrivial C*-algebra `A` with a nonzero
self-adjoint `σ`, `d = 2`, `L = 2`, `(ℤ/15)²`, `K = 2`, `η = 1/4`, the link `c = ⟨0, 0⟩` of level
`0` (DEPTH TWO), the gauge of the cube `u = 1`. The background `U₀ = exp (i Z₀)` is CURVED: `Z₀` is
`τ σ` on the fine link `⟨0, 0⟩` and `0` elsewhere, so the plaquette at `0` is `exp (i τ σ) ≠ 1`
(not central when `σ` is not). The twist `Y'` is the lattice gradient of a CENTRAL field `φ` (`0` at
the embedded site of `c`, `(s / 8) 1` elsewhere), so `exp (i Y') U₀ = v · U₀` for the central gauge
`v = exp (i φ)` and the left side is `‖v̄(c₊)⁻¹ - 1‖ > 0`. It does NOT show: a twist with curvature
or a non-central twist (the twist is a central pure gauge); that the left side reads the curvature
of the background (it is the same at every background); that the left side is of the size of the
right side; layers; the first inequality of (3.37) alone.

**The bound on `B_n` on the cone at a curved background at depth two, with a non-zero left side**:
with the constants `r`, `C_B` of the statement there are `s ≤ r`, a background field `Z₀` in the
curl-aware ball of radius `r` with a plaquette of `exp (i Z₀)` different from `1`, a twist `Y'` in
the ball of radius `s`, the link `c` and a plaquette `p` such that the left side at the level `0`
is positive and at most `C_B s L^2 η`. -/
theorem exists_levelFieldN_twistField_sub_ne_zero_of_coneBallGauge_curved (σ : selfAdjoint A)
    (hσ : σ ≠ 0) :
    ∃ (r CB s : ℝ) (Z₀ Y' : FineField (Fin 2) A 2 15 2)
      (c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2))
      (p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 2)) (Fin 2)),
      0 < r ∧ 0 ≤ CB ∧ 0 < s ∧ s ≤ r ∧
      (∀ l, ‖(Z₀ l : A)‖ ≤ 1 / 4 * r) ∧
      (∀ q, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) q‖ ≤ (1 / 4) ^ 2 * r) ∧
      (∀ l, ‖(Y' l : A)‖ ≤ 1 / 4 * s) ∧
      (∀ q, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) q‖ ≤ (1 / 4) ^ 2 * s) ∧
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) p ≠ 1 ∧
      0 < ‖((levelFieldN A 2 15 2 (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') 0 c :
          unitary A) : A) - levelFieldN A 2 15 2 (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) 0 c‖ ∧
      ‖((levelFieldN A 2 15 2 (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') 0 c :
          unitary A) : A) - levelFieldN A 2 15 2 (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) 0 c‖ ≤
        CB * s * (((2 : ℕ) : ℝ) ^ (2 - 0) * (1 / 4)) := by
  obtain ⟨r, hr, CB, hCB, H⟩ := exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge
    (ι := Fin 2) (A := A) 2 le_rfl
  have hπ : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  -- the radius of the twist
  set s : ℝ := min r 1 with hsdef
  have hs0 : 0 < s := lt_min hr one_pos
  have hsr : s ≤ r := min_le_left _ _
  have hs1 : s ≤ 1 := min_le_right _ _
  -- the curved background
  have hσn : 0 < ‖(σ : A)‖ := norm_pos_iff.2 fun h ↦ hσ (Subtype.ext h)
  set τ : ℝ := s / (64 * ‖(σ : A)‖) with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτσ : ‖((τ • σ : selfAdjoint A) : A)‖ = s / 64 := by
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hτ0.le, hτdef]
    field_simp [hσn.ne']
  obtain ⟨Z₀, hZ0a, hZ0o⟩ : ∃ Z₀ : FineField (Fin 2) A 2 15 2,
      Z₀ ⟨0, 0⟩ = τ • σ ∧ ∀ l, l ≠ ⟨0, 0⟩ → Z₀ l = 0 :=
    ⟨fun l ↦ if l = ⟨0, 0⟩ then τ • σ else 0, by simp, fun l hl ↦ by simp [hl]⟩
  have hZn : ∀ l, ‖(Z₀ l : A)‖ ≤ s / 64 := fun l ↦ by
    by_cases hl : l = ⟨0, 0⟩
    · rw [hl, hZ0a]
      exact hτσ.le
    · rw [hZ0o l hl, ZeroMemClass.coe_zero, norm_zero]
      positivity
  have hZl : ∀ l, ‖(Z₀ l : A)‖ ≤ 1 / 4 * r := fun l ↦ by linarith [hZn l]
  have hZc : ∀ q, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) q‖ ≤ (1 / 4) ^ 2 * r := fun q ↦ by
    have h := norm_curlC_le_four_mul_of_forall_norm_le (Pi.single · 1) hZn q
    linarith
  have h1 : (1 : ZMod (towerSize 2 15 2)) ≠ 0 := by decide
  have hcurv : plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Z₀ l))
      ⟨0, 0, 1, by decide⟩ ≠ 1 := by
    have hf : (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) =
        fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 2)) (Fin 2) ↦
          if l = ⟨0, 0⟩ then selfAdjoint.expUnitary (τ • σ) else 1 := by
      funext l
      by_cases hl : l = ⟨0, 0⟩
      · rw [ite_eq_left hl, hl, hZ0a]
      · rw [ite_eq_right hl, hZ0o l hl, selfAdjoint.expUnitary_zero]
    rw [hf, plaquetteHolonomy_single_link_eq h1]
    intro he
    have hlt : ‖(τ • σ : selfAdjoint A)‖ < π := by
      change ‖((τ • σ : selfAdjoint A) : A)‖ < π
      rw [hτσ]
      linarith
    have h2 := argSelfAdjoint_expUnitary hlt
    rw [he, argSelfAdjoint_one] at h2
    have h3 := hτσ
    rw [← h2, ZeroMemClass.coe_zero, norm_zero] at h3
    linarith
  -- the central twist: the lattice gradient of `φ`, `0` at the embedded site of `c`
  set c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2) := ⟨0, 0⟩ with hcdef
  set a : selfAdjoint A := (s / 8) • (1 : selfAdjoint A) with hadef
  have ha : ‖(a : A)‖ = s / 8 := by
    rw [hadef, selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hane : a ≠ 0 := fun h ↦ by
    have h' := congrArg (fun x : selfAdjoint A ↦ ‖(x : A)‖) h
    simp only [ZeroMemClass.coe_zero, norm_zero] at h'
    rw [ha] at h'
    linarith
  set g : unitary A := selfAdjoint.expUnitary a with hgdef
  have hg : g ≠ 1 := by
    intro he
    have hlt : ‖a‖ < π := by
      change ‖(a : A)‖ < π
      rw [ha]
      linarith
    have h2 := argSelfAdjoint_expUnitary hlt
    rw [← hgdef, he, argSelfAdjoint_one] at h2
    exact hane h2.symm
  obtain ⟨φ, hφ0, hφa⟩ : ∃ φ : (Fin 2 → ZMod (towerSize 2 15 2)) → selfAdjoint A,
      φ (levelEmbedN 2 15 2 0 c.site) = 0 ∧
        ∀ x, x ≠ levelEmbedN 2 15 2 0 c.site → φ x = a :=
    ⟨fun x ↦ if x = levelEmbedN 2 15 2 0 c.site then 0 else a, by simp, fun x hx ↦ by simp [hx]⟩
  have hφ' : ∀ x, φ x = 0 ∨ φ x = a := fun x ↦ by
    by_cases hx : x = levelEmbedN 2 15 2 0 c.site
    · left
      rw [hx, hφ0]
    · right
      exact hφa x hx
  have hcen : ∀ (b : A) x, Commute b (φ x : A) := fun b x ↦ by
    rcases hφ' x with h | h <;> rw [h]
    · exact Commute.zero_right b
    · rw [hadef, selfAdjoint.val_smul, selfAdjoint.val_one]
      exact (Commute.one_right b).smul_right _
  have hφn : ∀ x y, ‖(φ x : A) - φ y‖ ≤ s / 8 := fun x y ↦ by
    rcases hφ' x with h₁ | h₁ <;> rcases hφ' y with h₂ | h₂ <;> rw [h₁, h₂] <;>
      simp only [ZeroMemClass.coe_zero, sub_self, sub_zero, zero_sub, norm_neg, norm_zero, ha] <;>
      first | positivity | exact le_rfl
  set u : (Fin 2 → ZMod (towerSize 2 15 2)) → unitary A :=
    fun x ↦ selfAdjoint.expUnitary (φ x) with hudef
  have hu : u (levelEmbedN 2 15 2 0 c.site) = 1 := by
    change selfAdjoint.expUnitary (φ (levelEmbedN 2 15 2 0 c.site)) = 1
    rw [hφ0, selfAdjoint.expUnitary_zero]
  have hug : ∀ x, x ≠ levelEmbedN 2 15 2 0 c.site → u x = g := fun x hx ↦ by
    change selfAdjoint.expUnitary (φ x) = g
    rw [hφa x hx]
  obtain ⟨Y', hY'⟩ : ∃ Y' : FineField (Fin 2) A 2 15 2,
      ∀ l, Y' l = φ l.site - φ (l.site + Pi.single l.dir 1) := ⟨_, fun _ ↦ rfl⟩
  have hYl : ∀ l, ‖(Y' l : A)‖ ≤ 1 / 4 * s := fun l ↦ by
    rw [hY', AddSubgroupClass.coe_sub]
    linarith [hφn l.site (l.site + Pi.single l.dir 1)]
  have hYc : ∀ q, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) q‖ ≤ (1 / 4) ^ 2 * s := fun q ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) q = 0 := by
      rw [curlC_eq_sub]
      simp only [hY', AddSubgroupClass.coe_sub]
      rw [add_right_comm q.site (Pi.single q.dir2 1) (Pi.single q.dir1 1)]
      abel
    rw [e, norm_zero]
    positivity
  -- the twisted background is a gauge transform of the background by the central gauge `u`
  have hTV : twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y' =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) := by
    funext l
    rw [gaugeTransform_apply]
    have hc : Commute ((φ l.site - φ (l.site + Pi.single l.dir 1) : selfAdjoint A) : A)
        (φ (l.site + Pi.single l.dir 1)) := by
      rw [AddSubgroupClass.coe_sub]
      exact (hcen _ _).symm.sub_left (Commute.refl _)
    have hexp : selfAdjoint.expUnitary (Y' l) =
        u l.site * (u (l.site + Pi.single l.dir 1))⁻¹ := by
      change selfAdjoint.expUnitary (Y' l) = selfAdjoint.expUnitary (φ l.site) *
        (selfAdjoint.expUnitary (φ (l.site + Pi.single l.dir 1)))⁻¹
      rw [hY', eq_mul_inv_iff_mul_eq, ← Commute.expUnitary_add hc, sub_add_cancel]
    have hU : Commute (selfAdjoint.expUnitary (Z₀ l)) (u (l.site + Pi.single l.dir 1)) := by
      refine Subtype.ext ?_
      change (selfAdjoint.expUnitary (Z₀ l) : A) * selfAdjoint.expUnitary (φ (l.site +
        Pi.single l.dir 1)) = (selfAdjoint.expUnitary (φ (l.site + Pi.single l.dir 1)) : A) *
          selfAdjoint.expUnitary (Z₀ l)
      rw [selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe]
      exact (((hcen _ _).smul_right I).exp_right).eq
    change selfAdjoint.expUnitary (Y' l) * selfAdjoint.expUnitary (Z₀ l) =
      u l.site * selfAdjoint.expUnitary (Z₀ l) * (u (l.site + Pi.single l.dir 1))⁻¹
    rw [hexp, mul_assoc, mul_assoc, hU.inv_right.eq]
  -- the bound on `B_n` on the cone, the gauge of the cube `1`
  have hσK : ((2 : ℕ) : ℝ) ^ 2 * (1 / 4) ≤ 1 := by norm_num
  have hcone : towerIndex 2 15 0 0 c.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rw [towerIndex_self]
    exact Finset.mem_insert_self _ _
  have hB := H 15 (by norm_num [coarsePlaquetteRadius]) 2 (1 / 4) (by norm_num) hσK
    (Nat.zero_le 2) c (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y' 1 Z₀ Y' s hs0 hsr
    (fun l _ ↦ hZl l) (fun q _ ↦ hZc q) (fun l _ ↦ hYl l) (fun q _ ↦ hYc q)
    (fun l _ ↦ by rw [gaugeTransform_one])
    (fun l _ ↦ Subtype.ext (by rw [coe_frameConjInv_apply]; simp)) 0 le_rfl (Nat.zero_le 2) c hcone
  -- the left side is `‖g⁻¹ - 1‖`
  have hne : levelEmbedN 2 15 2 0 (LatticeLink.target (Pi.single · 1) c) ≠
      levelEmbedN 2 15 2 0 c.site := by
    intro h
    have h' := levelEmbedN_injective (L := 2) (N := 15) (K := 2) (ι := Fin 2) (Nat.zero_le 2) h
    have h'' := congrFun h' 0
    change c.site 0 + (Pi.single (0 : Fin 2) (1 : ZMod (towerSize 2 15 0)) :
      Fin 2 → ZMod (towerSize 2 15 0)) 0 = c.site 0 at h''
    simp only [Pi.single_eq_same, add_eq_left] at h''
    exact absurd h'' (by decide)
  have hlhs : ((levelFieldN A 2 15 2 (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') 0 c :
      unitary A) : A) - levelFieldN A 2 15 2 (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) 0 c =
        (levelFieldN A 2 15 2 (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) 0 c : A) *
          (((g⁻¹ : unitary A) : A) - 1) := by
    rw [hTV, levelFieldN_gaugeTransform u _ (Nat.zero_le 2), gaugeTransform_apply,
      levelGaugeN_eq u (Nat.zero_le 2), levelGaugeN_eq u (Nat.zero_le 2), hu, hug _ hne, one_mul,
      Submonoid.coe_mul, mul_sub, mul_one]
  have hg' : ((g⁻¹ : unitary A) : A) ≠ 1 := fun h ↦ hg (inv_eq_one.1 (Subtype.ext h))
  refine ⟨r, CB, s, Z₀, Y', c, ⟨0, 0, 1, by decide⟩, hr, hCB, hs0, hsr, hZl, hZc, hYl, hYc,
    hcurv, ?_, hB⟩
  rw [hlhs, CStarRing.norm_coe_unitary_mul]
  exact norm_pos_iff.2 (sub_ne_zero.2 hg')

end Witness

end LatticeGauge
