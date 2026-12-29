/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.MultiscaleSlice
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariantCorrector

/-!
# The local gauge of an admissible patch at a regular background

On the torus `(ℤ/n)^ι` with a multiscale geometry (`4 L^k ≤ n`) and a gauge field `U` with values
in the unitary group of any C⋆-algebra whose plaquettes satisfy `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` (the
variable-scale form of the first half of CMP 102b (2)), an admissible patch `(j, c)`
(`IsAdmissiblePatch`: its cube `nearBase + [0, 4 L^j)^d` has layers `j` and `j - 1`) carries

* `exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch`: **a local gauge** `g`, the axial
  gauge of the cube (`exists_cornerBoxAxialGauge`), in which every link of the cube is within
  `4 d L² κ₀ / L^j` of `1` (`norm_sub_one_le_of_cornerBoxTransport_eq_one`): the plaquettes of the
  cube are within `L² κ₀ L^{-2j}` of `1`, since their layers are at least `j - 1`;
* `norm_layerTransport_sub_one_le_of_isAdmissiblePatch`: in a gauge whose links of the cube are
  within `η` of `1`, **the frame of a cell of the near blocks** (`layerTransport`, the axial
  transport from the cell corner) is within `d L^j η` of `1`: the axial words of the cell stay in
  the cube (`exists_eq_of_mem_pathLinks_axialWord`);
* `norm_sum_layerTransport_gaugeInv_le_of_isAdmissiblePatch`: a field `g⁻¹ λ` read back from such a
  gauge, `λ` with vanishing flat sums on a cell of the near blocks, has **covariant cell sum**
  `∑_{cell} T(x) g(x)⁻¹ λ(x)` of norm at most `d L^j η ∑_{cell} ‖λ‖`
  (`layerTransport_gaugeTransform`);
* `exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le`: **the covariant cell
  sums of any field restored on a set of cells** by the covariant profile corrector
  (`sum_sum_div_norm_covariantCorrector_sub_sq_le`), at the cost of
  `4 d 36^d (2 L² + (d L² κ₀)²) ∑_c ℓ(c)^{-d-4} ‖(covariant cell sum)_c‖²` in the weighted covariant
  gradient energy.

These are the first half of the patch step of the covariant multiscale slice (the covariant model
of the averages, weaker than CMP 99 (3.19) in the object; the slice `hP` at `U` is not yet
proved): the flat local field of a patch (`exists_patchField`) is built for the one-form read in
the local gauge, read back, and its covariant cell sums are restored.

Every constant depends on `d` and `L` only: the colour space and the C⋆-algebra do not enter. This
replaces, for the patches of the covariant multiscale slice (item 2 of the CMP 99b block at a
regular background, route R3), the local Coulomb gauges of
`exists_local_gauge_of_norm_plaquette_le`, whose constants depend on the algebra (through the
nonlinear Coulomb chart of
`exists_local_logCoulombGauge_of_plaquette_le`); the patches need the link bound only, not the
divergence. The hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`
(`MultiscaleLevelLineDefectWitness`, a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- `exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch` from the plaquettes of the corner
box `nearBase + [0, 4 L^j)^d` of the patch only. -/
theorem exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch_of_inCornerBox
    {A : Type*} [CStarAlgebra A]
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod n) ι → unitary A} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hadm : IsAdmissiblePatch L k Ω j c)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox (nearBase L j c) (4 * L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ∃ g : (ι → ZMod n) → unitary A, ∀ (x : ι → ZMod n) (μ : ι),
      (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨x, μ⟩ :
        unitary A) : A) - 1‖ ≤ 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hjn : 4 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hL hj)) h4
  obtain ⟨g, -, hg⟩ := exists_cornerBoxAxialGauge ho ho' hjn (nearBase L j c) U
  refine ⟨g, fun x μ hx hxμ ↦ ?_⟩
  set δ : ℝ := (L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ j) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (nearBase L j c) (4 * L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) p :
          unitary A) : A) - 1‖ ≤ δ := by
    intro p hp
    obtain ⟨i, hi, -, -⟩ := id hp
    rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]
    refine (hU p hp).trans ?_
    have hval : ∀ ν, (p.site ν - nearBase L j c ν).val < 4 * L ^ j := fun ν ↦ by
      rw [← hi]
      simp only [cornerBoxSite, add_sub_cancel_left, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (i ν).2
    have hlay := (hadm p.site hval).2
    have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω p.site := by
      rw [layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hlay
    have hℓ0 : 0 < layerScale L k Ω p.site := layerScale_pos hL _
    have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
    rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hLj.le hℓ 2
    nlinarith [mul_le_mul_of_nonneg_left h2 hκ₀]
  set i : ι → Fin (4 * L ^ j) := fun ν ↦ ⟨(x ν - nearBase L j c ν).val, hx ν⟩ with hi
  have hsite : cornerBoxSite (nearBase L j c) i = x := by
    funext ν
    simp [cornerBoxSite, hi]
  have h := norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hbox hδ0 hg i (μ := μ) hxμ
  rw [hsite] at h
  refine h.trans (le_of_eq ?_)
  rw [hδ]
  have hLj : (L : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The local gauge of an admissible patch** (colour-uniform): on a geometry with `4 L^k ≤ n`,
at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, an admissible patch `(j, c)` has a gauge `g` in
which every link of its cube `nearBase + [0, 4 L^j)^d` is within `4 d L² κ₀ / L^j` of `1`. The
hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch {A : Type*} [CStarAlgebra A]
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod n) ι → unitary A} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hadm : IsAdmissiblePatch L k Ω j c) :
    ∃ g : (ι → ZMod n) → unitary A, ∀ (x : ι → ZMod n) (μ : ι),
      (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨x, μ⟩ :
        unitary A) : A) - 1‖ ≤ 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j :=
  exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch_of_inCornerBox hgeom h4 ho ho'
    hκ₀ hj hadm fun p _ ↦ hU p

/-- **The frame of a near cell in a gauge with small links on the patch cube**: on a geometry with
`4 L^k ≤ n`, if every link of the cube `nearBase + [0, 4 L^j)^d` of an admissible patch `(j, c)` is
within `η` of `1`, the axial transport from the corner of the cell of a site `x` of the near blocks
(`layerTransport`) is within `d L^j η` of `1`: its word has at most `d L^j` steps and stays in the
cube. -/
theorem norm_layerTransport_sub_one_le_of_isAdmissiblePatch {A : Type*} [CStarAlgebra A]
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    {V : LatticeLink (ι → ZMod n) ι → unitary A} {η : ℝ} (hη : 0 ≤ η) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (hV : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j → ‖((V ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η)
    {x : ι → ZMod n} (hx : IsNearBlock L j c (blockCorner L j x)) :
    ‖((layerTransport o L k Ω V x : unitary A) : A) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * η := by
  have hL : 0 < L := hgeom.one_le
  have hLj : L ^ j ≤ L ^ k := Nat.pow_le_pow_right hL hj
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h4j : 4 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_left 4 hLj) h4
  have h3j : 3 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_right _ (by norm_num)) h4j
  set c₁ := layerCorner L k Ω x with hc₁
  have hc₁c : layerCorner L k Ω c₁ = c₁ := layerCorner_layerCorner hL hgeom.nested hgeom.block x
  have hxoff : ∀ ν, (x ν - nearBase L j c ν).val < 3 * L ^ j :=
    (isNearBlock_blockCorner_iff hL hLn h3j hc x).1 hx
  have hlayx : layer k Ω x ≤ j :=
    (hadm x fun ν ↦ (hxoff ν).trans_le (Nat.mul_le_mul_right _ (by norm_num))).1
  have hc₁off : ∀ ν, (c₁ ν - nearBase L j c ν).val < 3 * L ^ j := by
    refine (isNearBlock_blockCorner_iff hL hLn h3j hc c₁).1 ?_
    rw [hc₁, blockCorner_layerCorner_of_layer_le hL hlayx]
    exact hx
  have hlay₁ : layer k Ω c₁ = layer k Ω x := layer_layerCorner hL hgeom.nested hgeom.block x
  set m : ι → ℕ := fun ν ↦ (x ν - c₁ ν).val with hm
  have hmlt : ∀ ν, m ν < L ^ j := fun ν ↦
    (val_sub_lt_of_layerCorner_eq hgeom hc₁c rfl ν).trans_le
      (Nat.pow_le_pow_right hL (hlay₁ ▸ hlayx))
  -- the coordinates of a site of the cell, offset `t < L^j` from the corner
  have hcoord : ∀ (ν : ι) (t : ℕ), t < L ^ j →
      (c₁ ν - nearBase L j c ν + (t : ZMod n)).val = (c₁ ν - nearBase L j c ν).val + t := by
    intro ν t ht
    have htn : (t : ZMod n).val = t := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_add_of_lt (by rw [htn]; have := hc₁off ν; omega), htn]
  have hT : layerTransport o L k Ω V x =
      pathHolonomy (Pi.single · 1) V c₁ (axialWord o fun ν ↦ (m ν : ℤ)) := rfl
  rw [hT]
  refine (norm_pathHolonomy_sub_one_le (η := η) fun l hl ↦ ?_).trans ?_
  · rcases l with ⟨z, μ⟩
    obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord ho (p := 0)
      (fun κ ↦ by simp) (fun _ _ ↦ rfl) (by simpa using hl)
    dsimp only at hsite hqd
    have hq0 : ∀ κ, 0 ≤ q κ ∧ q κ ≤ m κ := fun κ ↦ by
      have := hq κ
      simpa [min_eq_left (Nat.cast_nonneg (m κ)), max_eq_right (Nat.cast_nonneg (m κ))] using this
    have hz : ∀ ν, z ν - nearBase L j c ν =
        c₁ ν - nearBase L j c ν + (((q ν).toNat : ℕ) : ZMod n) := fun ν ↦ by
      have e1 : z ν = c₁ ν + (q ν : ZMod n) := by
        rw [hsite]
        simp [Finset.sum_apply, Pi.single_apply]
      have e2 : (((q ν).toNat : ℕ) : ZMod n) = (q ν : ZMod n) := by
        have h := Int.toNat_of_nonneg (hq0 ν).1
        exact_mod_cast congrArg (fun t : ℤ ↦ (t : ZMod n)) h
      rw [e1, e2]
      ring
    have htle : ∀ ν, (q ν).toNat ≤ m ν := fun ν ↦ by
      have := (hq0 ν).2
      omega
    refine hV z μ (fun ν ↦ ?_) ?_
    · rw [hz ν, hcoord ν _ ((htle ν).trans_lt (hmlt ν))]
      have := hc₁off ν
      have := hmlt ν
      have := htle ν
      omega
    · rw [hz μ, hcoord μ _ ((htle μ).trans_lt (hmlt μ))]
      have hqd' : (q μ).toNat + 1 ≤ m μ := by
        have h1 : q μ + 1 ≤ max 0 (m μ : ℤ) := hqd
        rw [max_eq_right (Nat.cast_nonneg (m μ))] at h1
        have := (hq0 μ).1
        omega
      have := hc₁off μ
      have := hmlt μ
      omega
  · have hlen : ((axialWord o fun ν ↦ (m ν : ℤ)).length : ℝ) ≤ Fintype.card ι * (L : ℝ) ^ j := by
      have h1 : (axialWord o fun ν ↦ (m ν : ℤ)).length = (o.map m).sum := by
        rw [length_axialWord]
        simp
      have h2 : (o.map m).sum ≤ o.length * L ^ j := by
        have := List.sum_le_length_nsmul (o.map m) (L ^ j) fun a ha ↦ by
          obtain ⟨ν, -, rfl⟩ := List.mem_map.1 ha
          exact (hmlt ν).le
        simpa using this
      have h3 : o.length ≤ Fintype.card ι := ho.length_le_card
      rw [h1]
      calc (((o.map m).sum : ℕ) : ℝ) ≤ ((o.length * L ^ j : ℕ) : ℝ) := by exact_mod_cast h2
        _ ≤ ((Fintype.card ι * L ^ j : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right _ h3
        _ = _ := by push_cast; ring
    exact mul_le_mul_of_nonneg_right hlen hη

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant cell sum of a flat field read back from a local gauge**: on a geometry with
`4 L^k ≤ n`, for an admissible patch `(j, c)` and a gauge `g` in which every link of its cube is
within `η` of `1`, a field `λ` with vanishing flat sum on a cell of the near blocks has
`‖∑_{cell} T(x) g(x)⁻¹ λ(x)‖ ≤ d L^j η ∑_{cell} ‖λ‖`: in the gauge `g` the frame of the cell is
within `d L^j η` of `1` (`norm_layerTransport_sub_one_le_of_isAdmissiblePatch`). -/
theorem norm_sum_layerTransport_gaugeInv_le_of_isAdmissiblePatch
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {η : ℝ} (hη : 0 ≤ η) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    {c₁ : ι → ZMod n} (hnear : IsNearBlock L j c (blockCorner L j c₁))
    (lam : (ι → ZMod n) → 𝔼)
    (hlam : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lam x = 0) :
    ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          ((((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x))‖ ≤
      Fintype.card ι * (L : ℝ) ^ j * η *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), ‖lam x‖ := by
  have hL : 0 < L := hgeom.one_le
  have hLj : L ^ j ≤ L ^ k := Nat.pow_le_pow_right hL hj
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h4j : 4 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_left 4 hLj) h4
  have h3j : 3 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_right _ (by norm_num)) h4j
  set F := univ.filter (fun x ↦ layerCorner L k Ω x = c₁) with hF
  -- the layer of the cell is at most `j`, so its sites are in the near block of `c₁`
  have hc₁off := (isNearBlock_blockCorner_iff hL hLn h3j hc c₁).1 hnear
  have hlay₁ : layer k Ω c₁ ≤ j :=
    (hadm c₁ fun ν ↦ (hc₁off ν).trans_le (Nat.mul_le_mul_right _ (by norm_num))).1
  have hnearx : ∀ x ∈ F, IsNearBlock L j c (blockCorner L j x) := fun x hx ↦ by
    have hxc := (mem_filter.1 hx).2
    have hlx : layer k Ω x ≤ j := by
      rw [← layer_layerCorner hL hgeom.nested hgeom.block x, hxc]
      exact hlay₁
    rw [← blockCorner_layerCorner_of_layer_le hL hlx, hxc]
    exact hnear
  -- the frame of the cell in the gauge `g`
  set Tg : (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼 := fun x ↦
    ((layerTransport o L k Ω (gaugeLink g U) x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hTg
  have hkey : ∀ x ∈ F, ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
      ((((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x)) =
        (((g c₁)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (Tg x (lam x) - lam x) +
          (((g c₁)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) := by
    intro x hx
    have hxc := (mem_filter.1 hx).2
    have h := layerTransport_gaugeTransform (L := L) (k := k) (Ω := Ω) ho ho' g U x
    rw [hxc] at h
    have hgrp : layerTransport o L k Ω U x * (g x)⁻¹ =
        (g c₁)⁻¹ * layerTransport o L k Ω (gaugeLink g U) x := by
      rw [h]
      group
    rw [← map_add, sub_add_cancel, ← coe_unitary_mul_apply, hgrp, coe_unitary_mul_apply]
  rw [sum_congr rfl hkey, sum_add_distrib, ← map_sum, ← map_sum, hlam, map_zero, add_zero,
    Unitary.norm_map]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hT := norm_layerTransport_sub_one_le_of_isAdmissiblePatch hgeom h4 ho hη hj hc hadm hg
    (hnearx x hx) (o := o)
  calc ‖Tg x (lam x) - lam x‖ = ‖(Tg x - 1) (lam x)‖ := by simp
    _ ≤ ‖Tg x - 1‖ * ‖lam x‖ := (Tg x - 1).le_opNorm (lam x)
    _ ≤ Fintype.card ι * (L : ℝ) ^ j * η * ‖lam x‖ :=
        mul_le_mul_of_nonneg_right hT (norm_nonneg _)

/-- `exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le` from the plaquettes
within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 2 d`. -/
theorem exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (Near : (ι → ZMod n) → Prop) [DecidablePred Near] (f : (ι → ZMod n) → 𝔼) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → Near c₁ →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x) -
            ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 ≤
        4 * Fintype.card ι * 36 ^ Fintype.card ι *
          (2 * (L : ℝ) ^ 2 + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀) ^ 2) *
          ∑ c₁ ∈ univ.filter (fun c₁ : ι → ZMod n ↦ layerCorner L k Ω c₁ = c₁ ∧ Near c₁),
            (layerScale L k Ω c₁ ^ (Fintype.card ι + 4))⁻¹ *
              ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
                ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x)‖ ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : (ι → ZMod n) → 𝔼, ∀ c₁, r c₁ =
      if layerCorner L k Ω c₁ = c₁ ∧ Near c₁ then
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hr0 : ∀ c₁, layerCorner L k Ω c₁ ≠ c₁ → r c₁ = 0 := fun c₁ h ↦
    (hr c₁).trans (ite_eq_right fun h' ↦ h h'.1)
  refine ⟨fun z ↦ f z - (((layerTransport o L k Ω U z)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
    (layerProfileCorrector L k Ω r z), fun c₁ hc₁ hN ↦ ?_, ?_⟩
  · have hx : ∀ x, ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (f x - (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (layerProfileCorrector L k Ω r x)) =
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) -
          layerProfileCorrector L k Ω r x := fun x ↦ by
      rw [map_sub, coe_unitary_apply_inv_apply]
    simp only [hx, sum_sub_distrib]
    rw [sum_layerCorner_layerProfileCorrector hgeom hr0 hc₁, hr c₁, ite_eq_left ⟨hc₁, hN⟩,
      sub_self]
  · have hcorr := sum_sum_div_norm_covariantCorrector_sub_sq_le_of_near hgeom hn ho ho' hsep hϱ
      hκ₀ hrP hU hadj hr0
    have e : ∀ μ x, ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1) -
        (((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
        (f x - (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (layerProfileCorrector L k Ω r x))) -
        ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ =
      ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((layerTransport o L k Ω U (x + Pi.single μ 1))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (layerProfileCorrector L k Ω r (x + Pi.single μ 1))) -
        (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (layerProfileCorrector L k Ω r x)‖ := fun μ x ↦ by
      rw [map_sub, ← norm_neg]
      congr 1
      abel
    simp only [e]
    refine hcorr.trans (le_of_eq ?_)
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [hr c₁]
    split_ifs <;> simp

/-- **Restoring the covariant cell sums of a field on a set of cells**: on a geometry with
`L^k < n` separated by `ϱ ≥ 4 d L` whose layers jump by at most one along a bond, at a gauge field
with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, every field `f` differs from a field `λ` with vanishing covariant
sums on the cells of a set `Near` by the covariant profile corrector of its covariant cell sums
there, of weighted covariant gradient energy at most
`4 d 36^d (2 L² + (d L² κ₀)²) ∑_{c ∈ Near} ℓ(c)^{-d-4} ‖∑_{cell c} T f‖²`. The hypothesis on the
background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (Near : (ι → ZMod n) → Prop) [DecidablePred Near] (f : (ι → ZMod n) → 𝔼) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → Near c₁ →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x) -
            ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 ≤
        4 * Fintype.card ι * 36 ^ Fintype.card ι *
          (2 * (L : ℝ) ^ 2 + (Fintype.card ι * (L : ℝ) ^ 2 * κ₀) ^ 2) *
          ∑ c₁ ∈ univ.filter (fun c₁ : ι → ZMod n ↦ layerCorner L k Ω c₁ = c₁ ∧ Near c₁),
            (layerScale L k Ω c₁ ^ (Fintype.card ι + 4))⁻¹ *
              ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
                ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x)‖ ^ 2 :=
  exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le_of_near hgeom hn ho
    ho' hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hadj Near f

end LatticeGauge.Multiscale
