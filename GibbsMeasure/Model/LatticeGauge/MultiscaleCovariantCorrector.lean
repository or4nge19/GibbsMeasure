/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellFrame

/-!
# The covariant profile corrector of the cells at a regular background

The gluing of local gauge functions across the layers (`MultiscaleGlue`) restores the sums of the
glued field on the cells with the profile corrector `P r` of the cells
(`layerProfileCorrector`, `x ↦ ∑_c S_c⁻¹ χ_c(x) r_c`). At a gauge field `U` the cell sums are
covariant (`Q'(U)`, the covariant model of T. Bałaban, CMP 99 (1985), 389, (3.19)), and the
corrector is read in the frame of the cells: `x ↦ T(x)⁻¹ (P r)(x)`, `T` the axial transport to
the cell corner (`layerTransport`). Its covariant cell sums are those of `P r`, and

* `sum_sum_div_norm_covariantCorrector_sub_sq_le`: **its covariant gradient energy** satisfies
  `∑_{μ, x} ℓ(x)⁻² ‖U(x, μ) T(x + e_μ)⁻¹ P(x + e_μ) - T(x)⁻¹ P(x)‖² ≤
  4 d 36^d (2 L² + (d L² κ₀)²) ∑_c ℓ(c)^{-d-4} ‖r_c‖²`
  on a geometry with `L^k < n` separated by `ϱ ≥ 4 d L` whose layers jump by at most one along a
  bond, under `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`: the flat bound
  (`sum_sum_div_norm_layerProfileCorrector_add_single_sub_sq_le`, constant `4 d L² 36^d`) with a
  frame defect. On a bond leaving a cell one end of each profile vanishes, so the frame does not
  enter; inside a cell the frame is within `d L² κ₀ / ℓ` of flat
  (`norm_layerTransport_mul_sub_layerTransport_le`), against the mass bound of the squared
  profile `∑ χ_c² ≤ 36^d ℓ(c)^{-d} (∑ χ_c)²` (`sum_cellProfile_sq_le_div_mul_sq`).

This is the corrector of the covariant gluing (item 2 of the CMP 99b block at a regular
background, route R3). The hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`
(`MultiscaleLevelLineDefectWitness`, a central `U(1)` background). The cell sums are the covariant
model of the averages, weaker than CMP 99 (3.19) in the object.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The mass of the squared cell profile**: `∑ χ_c² ≤ 36^d ℓ(c)^{-d} (∑ χ_c)²`. -/
theorem sum_cellProfile_sq_le_div_mul_sq (hgeom : IsMultiscaleGeometry L k Ω)
    (c : ι → ZMod n) :
    ∑ y, cellProfile L k Ω c y ^ 2 ≤
      36 ^ Fintype.card ι / layerScale L k Ω c ^ Fintype.card ι *
        (∑ y, cellProfile L k Ω c y) ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  set b : ℝ := ((L ^ layer k Ω c : ℕ) : ℝ) with hb
  have hb1 : 1 ≤ b := by rw [hb]; exact_mod_cast Nat.one_le_pow _ _ hL
  have hb0 : 0 < b := by linarith
  have hℓ : layerScale L k Ω c = b := by rw [layerScale, hb, Nat.cast_pow]
  rw [sum_cellProfile hgeom c, hℓ]
  refine (sum_cellProfile_sq_le hgeom c).trans ?_
  rw [← hb]
  set d := Fintype.card ι
  have e : 36 / b * (b ^ 6 / 36) = b ^ 5 := by
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have h3 : b ^ 3 ≤ b * (b + 1) * (b + 2) := by nlinarith
  have h1 : b ^ 6 / 36 ≤ (b * (b + 1) * (b + 2) / 6) ^ 2 := by
    calc b ^ 6 / 36 = (b ^ 3 / 6) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc (b ^ 5) ^ d = (36 / b * (b ^ 6 / 36)) ^ d := by rw [e]
    _ = 36 ^ d / b ^ d * (b ^ 6 / 36) ^ d := by rw [mul_pow, div_pow]
    _ ≤ 36 ^ d / b ^ d * ((b * (b + 1) * (b + 2) / 6) ^ 2) ^ d := by gcongr
    _ = _ := by rw [pow_right_comm]

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- `sum_sum_div_norm_covariantCorrector_sub_sq_le` from the plaquettes within `rP ℓ(y)` of a site
`y` of positive layer, `rP ≥ 2 d`. -/
theorem sum_sum_div_norm_covariantCorrector_sub_sq_le_of_near (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {r : (ι → ZMod n) → 𝔼} (hr : ∀ c, layerCorner L k Ω c ≠ c → r c = 0) :
    ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
          (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (layerProfileCorrector L k Ω r x)‖ ^ 2 ≤
      4 * Fintype.card ι * 36 ^ Fintype.card ι *
        (2 * (L : ℝ) ^ 2 + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀) ^ 2) *
        ∑ c, (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * ‖r c‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set d := Fintype.card ι with hd
  set S : (ι → ZMod n) → ℝ := fun c ↦ ∑ y, cellProfile L k Ω c y with hSdef
  have hSpos : ∀ c, 0 < S c := fun c ↦ by
    simp only [hSdef]; rw [sum_cellProfile hgeom]; positivity
  have hℓ0 : ∀ x, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL x
  set R := ∑ c, (layerScale L k Ω c ^ (d + 4))⁻¹ * ‖r c‖ ^ 2 with hR
  have hR0 : 0 ≤ R := sum_nonneg fun c _ ↦ by have := hℓ0 c; positivity
  have hsupp : ∀ c y, r c ≠ 0 → cellProfile L k Ω c y ≠ 0 → layerCorner L k Ω y = c :=
    fun c y hrc hy ↦ layerCorner_eq_of_cellProfile_ne_zero hgeom
      (by by_contra h; exact hrc (hr c h)) hy
  have hμ : ∀ μ : ι, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
      ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
        (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (layerProfileCorrector L k Ω r x)‖ ^ 2 ≤
      4 * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) * R := by
    intro μ
    obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
      ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ⟩; omega⟩
    -- the flat differences of the profiles and the frame defects
    set v : (ι → ZMod n) → (ι → ZMod n) → 𝔼 := fun x c ↦
      ((S c)⁻¹ * (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x)) • r c
      with hv
    set a : (ι → ZMod n) → (ι → ZMod n) → ℝ := fun x c ↦
      if layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x then
        (d : ℝ) * (L : ℝ) ^ 2 * κ₀ / layerScale L k Ω x *
          ((S c)⁻¹ * cellProfile L k Ω c (x + Pi.single μ 1)) * ‖r c‖ else 0 with ha
    set W : (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼 := fun x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) *
        (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) * (((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hW
    set w : (ι → ZMod n) → (ι → ZMod n) → 𝔼 := fun x c ↦
      W x (((S c)⁻¹ * cellProfile L k Ω c (x + Pi.single μ 1)) • r c) -
        ((S c)⁻¹ * cellProfile L k Ω c x) • r c with hw
    have hWn : ∀ x z, ‖W x z‖ = ‖z‖ := fun x z ↦ by
      change ‖((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) z))‖ = ‖z‖
      rw [Unitary.norm_map, Unitary.norm_map, Unitary.norm_map]
    -- the covariant difference in the frame at `x` is `∑_c w x c`
    have hdiff : ∀ x, ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
        (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (layerProfileCorrector L k Ω r x)‖ = ‖∑ c, w x c‖ := fun x ↦ by
      have hsum : ∑ c, w x c = W x (layerProfileCorrector L k Ω r (x + Pi.single μ 1)) -
          layerProfileCorrector L k Ω r x := by
        simp only [hw, sum_sub_distrib, layerProfileCorrector, map_sum, hSdef]
      rw [hsum, ← Unitary.norm_map (layerTransport o L k Ω U x), map_sub,
        coe_unitary_apply_inv_apply]
      rfl
    -- the support of `v` and of `w`
    have hzero : ∀ x c, c ∉ ({layerCorner L k Ω x, layerCorner L k Ω (x + Pi.single μ 1)} :
        Finset (ι → ZMod n)) → v x c = 0 ∧ w x c = 0 := fun x c hc ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hc
      by_cases hrc : r c = 0
      · simp only [hv, hw, hrc, smul_zero, map_zero, sub_zero, and_self]
      · have h1 : cellProfile L k Ω c x = 0 := by
          by_contra h
          exact hc.1 (hsupp c x hrc h).symm
        have h2 : cellProfile L k Ω c (x + Pi.single μ 1) = 0 := by
          by_contra h
          exact hc.2 (hsupp c _ hrc h).symm
        simp only [hv, hw, h1, h2, sub_self, mul_zero, zero_smul, map_zero, and_self]
    -- the frame defect
    have hwb : ∀ x c, ‖w x c‖ ≤ ‖v x c‖ + a x c := fun x c ↦ by
      have ha0 : 0 ≤ a x c := by
        simp only [ha]
        split_ifs
        · have := hSpos c
          have := hℓ0 x
          have := cellProfile_nonneg (L := L) (k := k) (Ω := Ω) c (x + Pi.single μ 1)
          positivity
        · exact le_rfl
      by_cases h1 : cellProfile L k Ω c x = 0
      · have e1 : w x c = W x (((S c)⁻¹ * cellProfile L k Ω c (x + Pi.single μ 1)) • r c) := by
          simp only [hw, h1, mul_zero, zero_smul, sub_zero]
        have e2 : v x c = ((S c)⁻¹ * cellProfile L k Ω c (x + Pi.single μ 1)) • r c := by
          simp only [hv, h1, sub_zero]
        rw [e1, hWn, ← e2]
        linarith
      by_cases h2 : cellProfile L k Ω c (x + Pi.single μ 1) = 0
      · have e1 : w x c = -(((S c)⁻¹ * cellProfile L k Ω c x) • r c) := by
          simp only [hw, h2, mul_zero, zero_smul, map_zero, zero_sub]
        have e2 : v x c = -(((S c)⁻¹ * cellProfile L k Ω c x) • r c) := by
          simp only [hv, h2, zero_sub, mul_neg, neg_smul]
        rw [e1, ← e2]
        linarith
      by_cases hrc : r c = 0
      · have e1 : w x c = 0 := by simp only [hw, hrc, smul_zero, map_zero, sub_zero]
        rw [e1, norm_zero]
        linarith [norm_nonneg (v x c)]
      have hxc := hsupp c x hrc h1
      have hyc := hsupp c _ hrc h2
      have hxy : layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x := hyc.trans hxc.symm
      have hB := norm_layerTransport_mul_sub_layerTransport_le_of_near hgeom hn ho ho' hsep hϱ hκ₀
        hrP hU x μ hxy
      set s := (S c)⁻¹ * cellProfile L k Ω c (x + Pi.single μ 1) with hs
      set s' := (S c)⁻¹ * cellProfile L k Ω c x with hs'
      have hs0 : 0 ≤ s := by
        have := hSpos c
        have := cellProfile_nonneg (L := L) (k := k) (Ω := Ω) c (x + Pi.single μ 1)
        positivity
      have hax : a x c = (d : ℝ) * (L : ℝ) ^ 2 * κ₀ / layerScale L k Ω x * s * ‖r c‖ := by
        simp only [ha, ite_eq_left hxy, hs]
      -- `W x z - z = (T(x) U - T(x + e_μ)) T(x + e_μ)⁻¹ z`
      have hWz : ∀ z, W x z - z =
          (((layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
            ((layerTransport o L k Ω U (x + Pi.single μ 1) : unitary (𝔼 →L[ℂ] 𝔼)) :
              𝔼 →L[ℂ] 𝔼))
            ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) :
              𝔼 →L[ℂ] 𝔼) z) := fun z ↦ by
        have h1 : ((layerTransport o L k Ω U (x + Pi.single μ 1) : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
              unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) z) = z := coe_unitary_apply_inv_apply _ z
        have h2 : W x z = ((layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
              unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) z) := rfl
        calc W x z - z = ((layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) :
              𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
                unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) z) -
              ((layerTransport o L k Ω U (x + Pi.single μ 1) : unitary (𝔼 →L[ℂ] 𝔼)) :
                𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
                  unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) z) := by rw [h1, h2]
          _ = _ := rfl
      have hWb : ∀ z, ‖W x z - z‖ ≤ (d : ℝ) * (L : ℝ) ^ 2 * κ₀ / layerScale L k Ω x * ‖z‖ :=
        fun z ↦ by
          rw [hWz]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [Unitary.norm_map]
          exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      have e1 : w x c = (W x (s • r c) - s • r c) + (s - s') • r c := by
        simp only [hw, hs, hs', sub_smul]
        abel
      have e2 : ‖v x c‖ = |s - s'| * ‖r c‖ := by
        simp only [hv, hs, hs', norm_smul, Real.norm_eq_abs, mul_sub]
      rw [e1, e2, hax]
      refine (norm_add_le _ _).trans ?_
      have h3 := hWb (s • r c)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at h3
      rw [norm_smul, Real.norm_eq_abs]
      linarith [h3]
    -- pointwise: two cells at most
    have hpt : ∀ x, ‖∑ c, w x c‖ ^ 2 ≤ 4 * ∑ c, ‖v x c‖ ^ 2 + 4 * ∑ c, a x c ^ 2 := fun x ↦ by
      set T : Finset (ι → ZMod n) := {layerCorner L k Ω x, layerCorner L k Ω (x + Pi.single μ 1)}
      rw [← sum_subset (subset_univ T) fun c _ hc ↦ (hzero x c hc).2]
      have hT : (#T : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have h1 : ‖∑ c ∈ T, w x c‖ ^ 2 ≤ 2 * ∑ c ∈ T, ‖w x c‖ ^ 2 := by
        calc ‖∑ c ∈ T, w x c‖ ^ 2 ≤ (∑ c ∈ T, ‖w x c‖) ^ 2 := by
              gcongr
              exact norm_sum_le _ _
          _ ≤ #T * ∑ c ∈ T, ‖w x c‖ ^ 2 := sq_sum_le_card_mul_sum_sq
          _ ≤ 2 * ∑ c ∈ T, ‖w x c‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hT (sum_nonneg fun _ _ ↦ by positivity)
      have h2 : ∑ c ∈ T, ‖w x c‖ ^ 2 ≤ ∑ c, (2 * ‖v x c‖ ^ 2 + 2 * a x c ^ 2) := by
        refine (sum_le_sum fun c _ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
          fun _ _ _ ↦ by positivity)
        have hb := hwb x c
        have h0 := norm_nonneg (w x c)
        have hsq := mul_le_mul hb hb h0 (h0.trans hb)
        nlinarith [hsq, sq_nonneg (‖v x c‖ - a x c)]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
      linarith
    -- the flat part (as in `sum_sum_div_norm_layerProfileCorrector_add_single_sub_sq_le`)
    have hwgt : ∀ x c, (layerScale L k Ω x ^ 2)⁻¹ * ‖v x c‖ ^ 2 ≤
        (L : ℝ) ^ 2 * (layerScale L k Ω c ^ 2)⁻¹ * ‖v x c‖ ^ 2 := fun x c ↦ by
      by_cases hvc : v x c = 0
      · rw [hvc, norm_zero]; simp
      have hc : c = layerCorner L k Ω x ∨ c = layerCorner L k Ω (x + Pi.single μ 1) := by
        by_contra h
        exact hvc (hzero x c (by simpa using h)).1
      have hsc : layerScale L k Ω c ≤ L * layerScale L k Ω x := by
        rcases hc with rfl | rfl
        · rw [layerScale_layerCorner hgeom]
          nlinarith [hℓ0 x]
        · rw [layerScale_layerCorner hgeom]
          exact layerScale_le_mul hgeom.one_le (hadj x μ)
      have h1 : (layerScale L k Ω x ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 * (layerScale L k Ω c ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by have := hℓ0 x; positivity)
          (by have := hℓ0 c; positivity)]
        have := hℓ0 c
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hnorm : ∀ x c, ‖v x c‖ ^ 2 = ((S c)⁻¹) ^ 2 *
        ((cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2 * ‖r c‖ ^ 2) :=
      fun x c ↦ by
        simp only [hv, norm_smul, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
        ring
    have hcell : ∀ c, ((S c)⁻¹) ^ 2 * ∑ x, (cellProfile L k Ω c (x + Pi.single μ 1) -
        cellProfile L k Ω c x) ^ 2 ≤ 2 * 36 ^ d / layerScale L k Ω c ^ (d + 2) := fun c ↦ by
      set β : ℝ := ((L ^ layer k Ω c : ℕ) : ℝ) with hβ
      have hβ1 : 1 ≤ β := by rw [hβ]; exact_mod_cast Nat.one_le_pow _ _ hL
      have hβc : layerScale L k Ω c = β := by rw [layerScale, hβ, Nat.cast_pow]
      have hB := sum_cellProfile_add_single_sub_sq_le hgeom c μ
      have hSc : S c = (β * (β + 1) * (β + 2) / 6) ^ (d' + 1) := by
        simp only [hSdef]; rw [sum_cellProfile hgeom, hd']
      rw [hd', show d' + 1 - 1 = d' from rfl] at hB
      rw [hSc, hβc, hd]
      rw [hd']
      calc (((β * (β + 1) * (β + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 * ∑ x,
            (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2
          ≤ (((β * (β + 1) * (β + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 *
            (β ^ 2 * (β + 1) * (β ^ 5) ^ d') := by gcongr
        _ ≤ 2 * 36 ^ (d' + 1) / β ^ (d' + 3) := profileConstant_le hβ1 d'
        _ = 2 * 36 ^ (d' + 1) / β ^ (d' + 1 + 2) := by ring_nf
    have hflat : ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ∑ c, ‖v x c‖ ^ 2 ≤
        2 * (L : ℝ) ^ 2 * 36 ^ d * R := by
      calc ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ∑ c, ‖v x c‖ ^ 2
          ≤ ∑ x, ∑ c, (L : ℝ) ^ 2 * (layerScale L k Ω c ^ 2)⁻¹ * ‖v x c‖ ^ 2 := by
            refine sum_le_sum fun x _ ↦ ?_
            rw [mul_sum]
            exact sum_le_sum fun c _ ↦ hwgt x c
        _ = (L : ℝ) ^ 2 * ∑ c, (layerScale L k Ω c ^ 2)⁻¹ * (((S c)⁻¹) ^ 2 *
            ∑ x, (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2) *
              ‖r c‖ ^ 2 := by
            simp only [hnorm, mul_sum, sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun c _ ↦ sum_congr rfl fun x _ ↦ ?_
            ring
        _ ≤ (L : ℝ) ^ 2 * ∑ c, (layerScale L k Ω c ^ 2)⁻¹ *
            (2 * 36 ^ d / layerScale L k Ω c ^ (d + 2)) * ‖r c‖ ^ 2 := by
            gcongr with c
            exact hcell c
        _ = 2 * (L : ℝ) ^ 2 * 36 ^ d * R := by
            rw [hR, mul_sum, mul_sum]
            refine sum_congr rfl fun c _ ↦ ?_
            have := hℓ0 c
            field_simp
            ring
    -- the frame part
    have hframe : ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ∑ c, a x c ^ 2 ≤
        (d * (L : ℝ) ^ 2 * κ₀) ^ 2 * 36 ^ d * R := by
      have hptc : ∀ x c, (layerScale L k Ω x ^ 2)⁻¹ * a x c ^ 2 ≤
          (d * (L : ℝ) ^ 2 * κ₀) ^ 2 * ((layerScale L k Ω c ^ 4)⁻¹ * ((S c)⁻¹ ^ 2 *
            cellProfile L k Ω c (x + Pi.single μ 1) ^ 2 * ‖r c‖ ^ 2)) := fun x c ↦ by
        by_cases hac : a x c = 0
        · rw [hac, zero_pow two_ne_zero, mul_zero]
          have := hℓ0 c
          have := hSpos c
          positivity
        have hxy : layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x := by
          by_contra h
          exact hac (by simp only [ha, ite_eq_right h])
        have hrc : r c ≠ 0 := fun h ↦ hac (by simp only [ha, h, norm_zero, mul_zero,
          ite_self])
        have h2 : cellProfile L k Ω c (x + Pi.single μ 1) ≠ 0 := fun h ↦ hac (by
          simp only [ha, h, mul_zero, zero_mul, ite_self])
        have hxc : layerCorner L k Ω x = c := hxy.symm.trans (hsupp c _ hrc h2)
        have hℓ : layerScale L k Ω x = layerScale L k Ω c := by
          rw [← hxc, layerScale_layerCorner hgeom]
        simp only [ha, ite_eq_left hxy, hℓ]
        refine le_of_eq ?_
        ring
      calc ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ∑ c, a x c ^ 2
          ≤ ∑ x, ∑ c, (d * (L : ℝ) ^ 2 * κ₀) ^ 2 * ((layerScale L k Ω c ^ 4)⁻¹ *
            ((S c)⁻¹ ^ 2 * cellProfile L k Ω c (x + Pi.single μ 1) ^ 2 * ‖r c‖ ^ 2)) := by
            refine sum_le_sum fun x _ ↦ ?_
            rw [mul_sum]
            exact sum_le_sum fun c _ ↦ hptc x c
        _ = (d * (L : ℝ) ^ 2 * κ₀) ^ 2 * ∑ c, (layerScale L k Ω c ^ 4)⁻¹ * ((S c)⁻¹ ^ 2 *
            (∑ x, cellProfile L k Ω c (x + Pi.single μ 1) ^ 2) * ‖r c‖ ^ 2) := by
            rw [sum_comm]
            simp only [mul_sum, sum_mul]
            rfl
        _ ≤ (d * (L : ℝ) ^ 2 * κ₀) ^ 2 * ∑ c, (layerScale L k Ω c ^ 4)⁻¹ * ((S c)⁻¹ ^ 2 *
            (36 ^ d / layerScale L k Ω c ^ d * S c ^ 2) * ‖r c‖ ^ 2) := by
            gcongr with c
            exact (sum_comp_add_right (Pi.single μ 1) fun y ↦ cellProfile L k Ω c y ^ 2).trans_le
              (sum_cellProfile_sq_le_div_mul_sq hgeom c)
        _ = (d * (L : ℝ) ^ 2 * κ₀) ^ 2 * 36 ^ d * R := by
            rw [hR, mul_sum, mul_sum]
            refine sum_congr rfl fun c _ ↦ ?_
            have := hℓ0 c
            have := hSpos c
            field_simp
            ring
    calc ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
            (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              (layerProfileCorrector L k Ω r x)‖ ^ 2
        ≤ ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * (4 * ∑ c, ‖v x c‖ ^ 2 + 4 * ∑ c, a x c ^ 2) := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [hdiff]
          exact mul_le_mul_of_nonneg_left (hpt x) (by have := hℓ0 x; positivity)
      _ = 4 * ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ∑ c, ‖v x c‖ ^ 2 +
          4 * ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ∑ c, a x c ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ ↦ ?_
          ring
      _ ≤ 4 * (2 * (L : ℝ) ^ 2 * 36 ^ d * R) + 4 * ((d * (L : ℝ) ^ 2 * κ₀) ^ 2 * 36 ^ d * R) := by
          gcongr
      _ = 4 * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) * R := by ring
  calc _ ≤ ∑ _μ : ι, 4 * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) * R :=
        sum_le_sum fun μ _ ↦ hμ μ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← hd]; ring

/-- **The covariant profile corrector**: the profile corrector `P r` of the cells read in the frame
of the cells, `x ↦ T(x)⁻¹ (P r)(x)`, has covariant gradient energy
`∑_{μ, x} ℓ(x)⁻² ‖U(x, μ) T(x + e_μ)⁻¹ P(x + e_μ) - T(x)⁻¹ P(x)‖² ≤
4 d 36^d (2 L² + (d L² κ₀)²) ∑_c ℓ(c)^{-d-4} ‖r_c‖²` for `r` vanishing off the corners, on a
geometry with `L^k < n` separated by `ϱ ≥ 4 d L` whose layers jump by at most one along a bond,
under `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`. The hypothesis on the background has the compiled non-flat
instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem sum_sum_div_norm_covariantCorrector_sub_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {r : (ι → ZMod n) → 𝔼} (hr : ∀ c, layerCorner L k Ω c ≠ c → r c = 0) :
    ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
          (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (layerProfileCorrector L k Ω r x)‖ ^ 2 ≤
      4 * Fintype.card ι * 36 ^ Fintype.card ι *
        (2 * (L : ℝ) ^ 2 + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀) ^ 2) *
        ∑ c, (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * ‖r c‖ ^ 2 :=
  sum_sum_div_norm_covariantCorrector_sub_sq_le_of_near hgeom hn ho ho' hsep hϱ hκ₀ le_rfl
    (fun p _ ↦ hU p) hadj hr

end LatticeGauge.Multiscale
