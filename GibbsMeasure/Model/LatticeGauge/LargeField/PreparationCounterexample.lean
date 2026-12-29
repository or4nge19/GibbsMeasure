/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AverageStokes
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp

/-!
# Mixed data along a traceless generator

This file proves the counterexample to the preparation clause CMP 102b (11) owed in Divergences
E0-INTERFACE (research note rs31 §2): `not_forall_exists_mixedCurvatureSmall_preparation`. Its
data are fields along one traceless generator `t₀` of `SU(n)`, `l ↦ exp (i B(l) t₀)` for a real
field `B`. Such fields are abelian, and their block average and plaquettes are computed exactly by
the abelian ones:

* `plaquetteHolonomy_lineField`: the plaquette of `exp (i B t₀)` is `exp (i (curl B)(p) t₀)`;
* `toUnitaryField_expTracelessPart_smul`: for `tr t₀ = 0`, the special unitary field
  `l ↦ exp (i (B(l) t₀)₀)` (`Matrix.specialUnitaryGroup.expTracelessPart`) is `exp (i B t₀)` in
  `U(n)`;
* `toUnitary_torusSpecialUnitaryBlockAverageMap_lineField`: **the special unitary block average of
  a field along a traceless generator** whose loops are within `π` is the exponential of the
  abelian block average, `exp (i (Q B)(c) t₀)`: the arguments of the loops are `t₀` times their
  path sums, so the generator of the average is traceless and the special unitary average is the
  double-contour average (`blockAverage_lineField`);
* `toUnitary_torusSpecialUnitaryBlockAverageMap_of_readLinks`: the same for a field read as
  `exp (i a t₀)` on the links of the average only, `‖t₀‖ ≤ 1`, `|a| ≤ B`, `2 (d + 1) L B < π`;
* `toUnitary_plaquetteHolonomy_of_forall_mem_links`: a plaquette whose four links are read as
  `exp (i m t₀)` is `exp (i (curl m)(p) t₀)`.

**(7) for such data** (`mixedCurvatureSmall_of_line`, one step, `Ω_0` the torus): the bonds of a
plaquette of `Λ_0` are retained (`mem_retainedBonds_last_of_isMixedPlaquette`) and the links read
by the average on a coarse bond off the data are retained
(`mem_retainedBonds_last_of_mem_blockAverageReadLinks`), so the mixed holonomies are
`exp (i (curl a)(p) t₀)` on `Λ_0` and `exp (i (curl b)(p) t₀)` on `Λ_1` when `b = Q a` on the coarse
bonds off the data (`norm_mixedHolonomy_last_sub_one_lt`, `norm_mixedHolonomy_zero_sub_one_lt`).

The domains of the counterexample are one step deep (`K = 1`): `Ω_0` the torus and `Ω_1` a
quadrant slab `x_μ, x_ν < L M m` (`isDomainSequence_slab`). For a domain sequence the retained
bonds of the coarsest level are those with an end point in the image of `Ω_K`
(`mem_retainedBonds_zero_iff`, from `levelSites_zero`), and those of the finest level (`K ≥ 1`)
the bonds with an end point in `Ω_0` and none in `Ω_1` (`mem_retainedBonds_last_iff`).

The coarse data are column-flat (`exists_curl_eq_zero_of_sum_rows`): a coarse field whose curls
vanish off the `μ ν` plane and whose planar `μ ν` curls sum to `0` over the rows `-1, …, q - 1` of
each column is corrected on the `μ` links of the rows `0, …, q - 1` to a field flat on those rows.
For the abelian block average `Q a` of a fine field whose curvature is planar and odd under the
reflection `x_ν ↦ L (q - 2) + 2 L - 2 - x_ν` the hypotheses hold
(`exists_curl_eq_zero_torusBlockAverage`, through `curl_torusBlockAverage_eq_sum`, `d Q = Q₂ d`).

**The counterexample** (blocks of side `3`): the fine data `exists_preparationData` (curvature `t`
on a window around the corner block `-1`, odd under the reflection across the slab) and the
column-flat coarse data have (7) (`curl_eq_zero_and_eq_of_isMixedPlaquette_slab`). A field of
depth `0` whose fibre lies in theirs (`exists_mixedData_eq_of_eq_empty`) is `exp (i a t₀)` off the
slab and averages to `exp (i b t₀)` on the coarse links touching it, so its average is flat on the
corner plaquette while the five side cells of the kernel carry `sin t`
(`plaquetteHolonomy_baseAxial_eq_of_side`), against Theorem C (`five_mul_sin_le_of_corner`):
`not_forall_exists_mixedCurvatureSmall_slab`, `not_forall_exists_mixedCurvatureSmall_preparation`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Fields along a generator -/

section Line

variable {ι : Type*} [LinearOrder ι]

/-- **The plaquettes of a field along a generator**: `exp (i B t₀)(∂p) = exp (i (curl B)(p) t₀)`.
-/
theorem plaquetteHolonomy_lineField {A X : Type*} [CStarAlgebra A] [AddCommGroup X] (e : ι → X)
    (t₀ : selfAdjoint A) (B : LatticeLink X ι → ℝ) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (lineField t₀ B) p =
      selfAdjoint.expUnitary (Abelian.curl e B p • t₀) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_lineField, Abelian.curl_apply]
  have h₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  congr 2
  simp only [plaquetteWord, Abelian.pathSum_cons, Abelian.pathSum_nil, stepTarget, ↓reduceIte,
    Bool.false_eq_true, h₁, h₂]
  ring

variable [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {L N : ℕ}

omit [LinearOrder ι] [Fintype ι] in
/-- **A field along a traceless generator in `SU(n)`**: for `tr t₀ = 0`, the special unitary
field `l ↦ exp (i (B(l) t₀)₀)` is `exp (i B t₀)` in `U(n)`. -/
theorem toUnitaryField_expTracelessPart_smul {t₀ : selfAdjoint (Matrix n n ℂ)}
    (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (B : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    toUnitaryField (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart (B l • t₀)) =
      lineField t₀ B := by
  funext l
  refine Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero ?_
  rw [selfAdjoint.val_smul, Matrix.trace_smul, ht₀, smul_zero]

omit [LinearOrder ι] in
/-- **The special unitary block average of a field along a traceless generator** whose loops are
within `π` is `exp (i (Q B)(c) t₀)`, `Q B = Abelian.torusBlockAverage L N B`: the arguments of the
loops are `t₀` times their path sums, so the generator is traceless
(`toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero`) and the average is the
double-contour average of the field (`blockAverage_lineField`). -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap_lineField [DecidableEq ι]
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0)
    {B : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hU : toUnitaryField U = lineField t₀ B)
    (c : LatticeLink (ι → ZMod N) ι)
    (hsmall : ∀ t ∈ loopIndex (ι := ι) L, ‖Abelian.pathSum (Pi.single · 1) B
      (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2) • t₀‖ < Real.pi) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
      selfAdjoint.expUnitary (Abelian.torusBlockAverage L N B c • t₀) := by
  have htr : ((torusSpecialUnitaryBlockGenerator L N U c : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0 := by
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [hU, pathHolonomy_lineField, argSelfAdjoint_expUnitary (hsmall t ht),
      Matrix.trace_smul, selfAdjoint.val_smul, Matrix.trace_smul, ht₀, smul_zero, smul_zero]
  rw [toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c htr, hU]
  exact blockAverage_lineField _ L t₀ B _ c.dir hsmall

/-- **The special unitary average of a field read as `exp (i a t₀)`**: if `W = exp (i (a t₀)₀)` on
the links read by the average on `c` (`blockAverageReadLinks`), `tr t₀ = 0`, `‖t₀‖ ≤ 1`,
`|a| ≤ B` and `2 (d + 1) L B < π` (the loops of the average have at most `2 (d + 1) L` steps), the
average on `c` is `exp (i (Q a)(c) t₀)` in `U(n)`. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap_of_readLinks
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (ht₁ : ‖t₀‖ ≤ 1)
    (a : LatticeLink (ι → ZMod (L * N)) ι → ℝ) {B : ℝ} (ha : ∀ l, |a l| ≤ B)
    (hB : 2 * (Fintype.card ι + 1) * L * B < Real.pi) (c : LatticeLink (ι → ZMod N) ι)
    (hW : ∀ l ∈ blockAverageReadLinks L N c,
      W l = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀)) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N W c) =
      selfAdjoint.expUnitary (Abelian.torusBlockAverage L N a c • t₀) := by
  rw [torusSpecialUnitaryBlockAverageMap_apply_congr hW]
  refine toUnitary_torusSpecialUnitaryBlockAverageMap_lineField _ ht₀
    (toUnitaryField_expTracelessPart_smul ht₀ a) c fun t ht ↦ ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (ha ⟨torusBlockCenter L N c.site, c.dir⟩)
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
      2 * (Fintype.card ι + 1) * L := by
    have h₁ := length_le_of_mem_contourFamily hn hΓ
    have h₂ := length_le_of_mem_contourFamily hn hΓ'
    rw [length_blockLoopWord]
    have h : t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L := by nlinarith
    exact_mod_cast h
  have hps := Abelian.norm_pathSum_le (e := (Pi.single · (1 : ZMod (L * N)))) (A := a)
    (x := torusBlockCenter L N c.site) (w := blockLoopWord L c.dir t.2.1 t.2.2) (ε := B)
    fun l _ ↦ by rw [Real.norm_eq_abs]; exact ha l
  calc ‖Abelian.pathSum (Pi.single · 1) a (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) • t₀‖
      = ‖Abelian.pathSum (Pi.single · 1) a (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2)‖ * ‖t₀‖ := norm_smul _ _
    _ ≤ (2 * (Fintype.card ι + 1) * L * B) * 1 :=
        mul_le_mul (hps.trans (mul_le_mul_of_nonneg_right hlen hB0)) ht₁ (norm_nonneg _)
          (by positivity)
    _ < Real.pi := by rw [mul_one]; exact hB

/-- **A plaquette whose links are read as `exp (i m t₀)`** is `exp (i (curl m)(p) t₀)` in
`U(n)` (`plaquetteHolonomy_lineField`). -/
theorem toUnitary_plaquetteHolonomy_of_forall_mem_links {M : ℕ}
    (W : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    (t₀ : selfAdjoint (Matrix n n ℂ)) (m : LatticeLink (ι → ZMod M) ι → ℝ)
    (p : LatticePlaquette (ι → ZMod M) ι)
    (hW : ∀ l ∈ p.links (Pi.single · 1),
      Matrix.specialUnitaryGroup.toUnitary (W l) = selfAdjoint.expUnitary (m l • t₀)) :
    Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) W p) =
      selfAdjoint.expUnitary (curl (Pi.single · 1) m p • t₀) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, map_pathHolonomy, ← plaquetteHolonomy_eq_pathHolonomy]
  obtain ⟨x, α, β, h⟩ := p
  rw [plaquetteHolonomy_congr (U' := lineField t₀ m) (Pi.single · 1) x h
    (hW _ (by simp [LatticePlaquette.mem_links])) (hW _ (by simp [LatticePlaquette.mem_links]))
    (hW _ (by simp [LatticePlaquette.mem_links])) (hW _ (by simp [LatticePlaquette.mem_links])),
    plaquetteHolonomy_lineField]
  rfl

end Line

/-! ### The retained bonds of the finest and of the coarsest level -/

section Retained

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

omit [NeZero L] [NeZero N] in
/-- **`Λ_K` on the coarsest level is the image of `Ω_K`** for a domain sequence. -/
theorem levelSites_zero (hΩ : IsDomainSequence L N K M ϱ Ω) :
    levelSites L N K Ω 0 = (Ω K).image (towerIndex L N K 0) := by
  unfold levelSites
  congr 1
  ext x
  simp only [mem_filter, Nat.sub_zero]
  constructor
  · rintro ⟨hx0, hxl⟩
    exact (hΩ.mem_iff_le_layer le_rfl hx0).2 hxl.ge
  · intro hx
    have hx0 := hΩ.antitone_le (Nat.zero_le K) le_rfl hx
    exact ⟨hx0, le_antisymm (Multiscale.layer_le K Ω x)
      ((hΩ.mem_iff_le_layer le_rfl hx0).1 hx)⟩

omit [NeZero L] [NeZero N] in
theorem levelSites_of_eq_zero (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i = 0) :
    levelSites L N K Ω i = (Ω K).image (towerIndex L N K i) := by
  subst hi
  exact levelSites_zero hΩ

/-- **The retained bonds of the coarsest level** are the bonds with an end point in the image of
`Ω_K`. -/
theorem mem_retainedBonds_zero_iff (hΩ : IsDomainSequence L N K M ϱ Ω) {i : Fin (K + 1)}
    (hi : (i : ℕ) = 0) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    b ∈ retainedBonds L N K Ω i ↔ b.site ∈ (Ω K).image (towerIndex L N K i) ∨
      b.target (Pi.single · 1) ∈ (Ω K).image (towerIndex L N K i) := by
  rw [mem_retainedBonds, levelInnerSites_of_eq_zero hi, levelSites_of_eq_zero hΩ hi]
  simp

/-- **The retained bonds of the finest level** (`K ≥ 1`) are the bonds with an end point in `Ω_0`
and none in `Ω_1`. -/
theorem mem_retainedBonds_last_iff (hΩ : IsDomainSequence L N K M ϱ Ω) (hK : 1 ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    b ∈ retainedBonds L N K Ω (Fin.last K) ↔
      (b.site ∈ Ω 0 ∨ b.target (Pi.single · 1) ∈ Ω 0) ∧ b.site ∉ Ω 1 ∧
        b.target (Pi.single · 1) ∉ Ω 1 := by
  have h1 : Ω 1 ⊆ Ω 0 := hΩ.antitone_le (Nat.zero_le 1) hK
  have hs (x : ι → ZMod (towerSize L N K)) :
      x ∈ levelSites L N K Ω K ↔ x ∈ Ω 0 ∧ x ∉ Ω 1 := by
    conv_lhs => rw [← towerIndex_self (L := L) (N := N) x]
    rw [mem_levelSites_towerIndex_iff hΩ le_rfl, Nat.sub_self]
    refine and_congr_right fun hx0 ↦ ?_
    rw [hΩ.mem_iff_le_layer hK hx0]
    omega
  have hi (x : ι → ZMod (towerSize L N K)) : x ∈ levelInnerSites L N K Ω K ↔ x ∈ Ω 1 := by
    conv_lhs => rw [← towerIndex_self (L := L) (N := N) x]
    rw [mem_levelInnerSites_towerIndex_iff hΩ le_rfl, Nat.sub_self]
    constructor
    · rintro ⟨hx0, hxl⟩
      exact (hΩ.mem_iff_le_layer hK hx0).2 hxl
    · intro hx
      exact ⟨h1 hx, (hΩ.mem_iff_le_layer hK (h1 hx)).1 hx⟩
  rw [mem_retainedBonds]
  change ((b.site ∈ levelSites L N K Ω K ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω K) ∧
    b.site ∉ levelInnerSites L N K Ω K ∧ b.target (Pi.single · 1) ∉ levelInnerSites L N K Ω K) ↔ _
  rw [hs, hs, hi, hi]
  tauto

/-- **The quadrant slab is a domain sequence of one step**: `Ω_0` the torus and `Ω_1` the sites
with `x_μ, x_ν < L M m`, a union of cubes of side `M L`; the separation is vacuous. -/
theorem isDomainSequence_slab (μ ν : ι) (m : ℕ) :
    IsDomainSequence L N 1 M ϱ (fun j ↦ if j = 0 then univ else
      univ.filter fun x : ι → ZMod (towerSize L N 1) ↦
        (x μ).val < L * (M * m) ∧ (x ν).val < L * (M * m)) where
  antitone j hj := by
    obtain rfl : j = 0 := by omega
    simp
  cubes j hj x y hxy hx := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    obtain rfl : j = 1 := by omega
    simp only [one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and] at hx ⊢
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp at hx
    have hML : 0 < M * L := Nat.mul_pos hM (NeZero.pos L)
    have hc (κ : ι) (hκ : (x κ).val < L * (M * m)) : (y κ).val < L * (M * m) := by
      have h := hxy κ
      rw [pow_one] at h
      rw [show L * (M * m) = m * (M * L) by ring] at hκ ⊢
      rw [← Nat.div_lt_iff_lt_mul hML] at hκ ⊢
      rwa [← h]
    exact ⟨hc μ hx.1, hc ν hx.2⟩
  separated j hj x hx := by
    obtain rfl : j = 0 := by omega
    simp at hx

end Retained

/-! ### The column-flat coarse data -/

section Column

variable {ι : Type*} [LinearOrder ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **The column-flat coarse data** (research note rs31 §2.3, the coarse data of the
counterexample to CMP 102b (11)): for a real field `z` on `(ℤ/N)^ι` whose curls vanish off the
`μ ν` plane, whose `μ ν` curls depend on the `μ`, `ν` coordinates only and sum to `0` over the
rows `-1, 0, …, q - 1` of every column (`q + 1 < N`), there is a field `b` whose curls vanish off
the `μ ν` plane and on the `μ ν` plaquettes of the rows `-1, …, q - 1`, and which is `z` off the
`μ` links of the rows `0, …, q - 1` (`curl_add_sum_range_min_eq_zero`,
`curl_add_sum_range_min_of_ne`). The row of `y` above `-1` is `(y + 1).val`. -/
theorem exists_curl_eq_zero_of_sum_rows {μ ν : ι} (h : μ < ν) (z : LatticeLink (ι → ZMod N) ι → ℝ)
    {q : ℕ} (hq : q + 1 < N)
    (hoff : ∀ p : LatticePlaquette (ι → ZMod N) ι, p.dir1 ≠ μ ∨ p.dir2 ≠ ν →
      curl (Pi.single · 1) z p = 0)
    (hpl : ∀ x x' : ι → ZMod N, x μ = x' μ → x ν = x' ν →
      curl (Pi.single · 1) z ⟨x, μ, ν, h⟩ = curl (Pi.single · 1) z ⟨x', μ, ν, h⟩)
    (hcol : ∀ x : ι → ZMod N, ∑ i ∈ range (q + 1),
      curl (Pi.single · 1) z ⟨Function.update x ν (-1 + i), μ, ν, h⟩ = 0) :
    ∃ b : LatticeLink (ι → ZMod N) ι → ℝ,
      (∀ p : LatticePlaquette (ι → ZMod N) ι, (p.dir1 = μ → p.dir2 = ν → (p.site ν + 1).val ≤ q) →
        curl (Pi.single · 1) b p = 0) ∧
      ∀ l : LatticeLink (ι → ZMod N) ι,
        (l.dir = μ → (l.site ν + 1).val = 0 ∨ q + 1 ≤ (l.site ν + 1).val) → b l = z l := by
  refine ⟨fun l ↦ if l.dir = μ then z l + ∑ i ∈ range (min (l.site ν - (-1)).val (q + 1)),
      curl (Pi.single · 1) z ⟨Function.update l.site ν (-1 + i), μ, ν, h⟩ else z l,
    fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · by_cases hd : p.dir1 = μ ∧ p.dir2 = ν
    · obtain ⟨x, α, β, hαβ⟩ := p
      obtain ⟨rfl, rfl⟩ : μ = α ∧ ν = β := ⟨hd.1.symm, hd.2.symm⟩
      have hj : (x ν + 1).val < q + 1 := Nat.lt_succ_of_le (hp rfl rfl)
      have hx : Function.update x ν (-1 + ((x ν + 1).val : ZMod N)) = x := by
        rw [ZMod.natCast_zmod_val, show (-1 : ZMod N) + (x ν + 1) = x ν by ring,
          Function.update_eq_self]
      have h0 := curl_add_sum_range_min_eq_zero h z (-1) hq x hj
      rwa [hx] at h0
    · rw [curl_add_sum_range_min_of_ne h z (-1) (q + 1) hpl p (by tauto)]
      exact hoff p (by tauto)
  · dsimp only
    split_ifs with hμ
    · rw [sub_neg_eq_add]
      rcases hl hμ with h0 | h1
      · rw [h0, Nat.zero_min, range_zero, sum_empty, add_zero]
      · rw [min_eq_right h1, hcol, add_zero]
    · rfl

end Column

/-! ### The coarse data of a reflection-odd planar curvature -/

section Average

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The curl of the abelian block average** is the block average `Q₂` of the fine curls over
the `L × L` squares (`Abelian.curl_torusBlockAverage`, `Abelian.curl_torusLineAverage`). -/
theorem curl_torusBlockAverage_eq_sum (a : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (z : ι → ZMod N) {α β : ι} (h : α < β) :
    curl (Pi.single · 1) (Abelian.torusBlockAverage L N a) ⟨z, α, β, h⟩ =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s ∈ range L, ∑ t ∈ range L,
        curl (Pi.single · 1) a ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 +
          s • Pi.single α 1 + t • Pi.single β 1, α, β, h⟩ := by
  have h₁ := congrFun (Abelian.curl_torusBlockAverage (L := L) (N := N) a) ⟨z, α, β, h⟩
  rw [Abelian.curl_torusLineAverage] at h₁
  exact h₁

/-- **The coarse data of a reflection-odd planar curvature** (research note rs31 §2.3): if the
curls of a real field `a` on `(ℤ/LN)^ι` vanish off the `μ ν` plane, depend on the `μ`, `ν`
coordinates only and are odd under the reflection `x_ν ↦ c - x_ν`, `c = L (q - 2) + 2 L - 2`
(`2 ≤ q`, `q + 1 < N`), there is a coarse field `b` whose curls vanish off the `μ ν` plane and on
the `μ ν` plaquettes of the rows `-1, …, q - 1`, equal to the abelian block average `Q a` off the
`μ` links of the rows `0, …, q - 1` (`exists_curl_eq_zero_of_sum_rows`; the column sums of the
coarse curls vanish by the reflection of the kernel,
`sum_sum_blockOffsets_smul_sum_range_sum_range_eq_zero`). -/
theorem exists_curl_eq_zero_torusBlockAverage {μ ν : ι} (h : μ < ν)
    (a : LatticeLink (ι → ZMod (L * N)) ι → ℝ) {q : ℕ} (hq2 : 2 ≤ q) (hq : q + 1 < N)
    (hoff : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι, p.dir1 ≠ μ ∨ p.dir2 ≠ ν →
      curl (Pi.single · 1) a p = 0)
    (hpl : ∀ x x' : ι → ZMod (L * N), x μ = x' μ → x ν = x' ν →
      curl (Pi.single · 1) a ⟨x, μ, ν, h⟩ = curl (Pi.single · 1) a ⟨x', μ, ν, h⟩)
    (hodd : ∀ x, curl (Pi.single · 1) a ⟨Function.update x ν
      (((L * ((q - 2 : ℕ) : ZMod N).val + 2 * L - 2 : ℕ) : ZMod (L * N)) - x ν), μ, ν, h⟩ =
        -curl (Pi.single · 1) a ⟨x, μ, ν, h⟩) :
    ∃ b : LatticeLink (ι → ZMod N) ι → ℝ,
      (∀ p : LatticePlaquette (ι → ZMod N) ι, (p.dir1 = μ → p.dir2 = ν → (p.site ν + 1).val ≤ q) →
        curl (Pi.single · 1) b p = 0) ∧
      ∀ l : LatticeLink (ι → ZMod N) ι,
        (l.dir = μ → (l.site ν + 1).val = 0 ∨ q + 1 ≤ (l.site ν + 1).val) →
          b l = Abelian.torusBlockAverage L N a l := by
  refine exists_curl_eq_zero_of_sum_rows h _ hq (fun p hp ↦ ?_) (fun x x' hμ hν ↦ ?_) fun x ↦ ?_
  · obtain ⟨x, α, β, hαβ⟩ := p
    rw [curl_torusBlockAverage_eq_sum]
    exact sum_eq_zero fun n _ ↦ by
      rw [sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦ hoff _ hp, mul_zero]
  · rw [curl_torusBlockAverage_eq_sum, curl_torusBlockAverage_eq_sum]
    refine sum_congr rfl fun n _ ↦ congrArg _ (sum_congr rfl fun s _ ↦
      sum_congr rfl fun t _ ↦ hpl _ _ ?_ ?_) <;>
    simp [torusBlockCenter, hμ, hν]
  · have hinj : Set.InjOn (fun i : ℕ ↦ (-1 + i : ZMod N)) (range (q + 1)) := by
      intro i hi j hj hij
      have hi' : i < N := by simp only [coe_range, Set.mem_Iio] at hi; omega
      have hj' : j < N := by simp only [coe_range, Set.mem_Iio] at hj; omega
      have h' : ((i : ℕ) : ZMod N) = (j : ℕ) := add_left_cancel hij
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h'
      exact h'
    rw [← sum_image (g := fun i : ℕ ↦ (-1 + i : ZMod N))
      (f := fun k ↦ curl (Pi.single · 1) (Abelian.torusBlockAverage L N a)
        ⟨Function.update x ν k, μ, ν, h⟩) hinj]
    simp only [curl_torusBlockAverage_eq_sum, ← smul_eq_mul]
    refine sum_sum_blockOffsets_smul_sum_range_sum_range_eq_zero h.ne
      (fun y ↦ curl (Pi.single · 1) a ⟨y, μ, ν, h⟩) _ hodd x _ fun k hk ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    have hi' : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
    refine mem_image.2 ⟨q - i, mem_range.2 (by omega), ?_⟩
    rw [Nat.cast_sub hi', Nat.cast_sub hq2]
    push_cast
    ring

end Average

/-! ### The curvature of mixed data along a traceless generator -/

section Curvature

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N M : ℕ}
  [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))}

/-- **The bonds of a plaquette of `Λ_0` are retained** (one step, `Ω_0` the torus): no corner of
the plaquette is in `Ω_1`, and the bonds join corners. -/
theorem mem_retainedBonds_last_of_isMixedPlaquette (hΩ : IsDomainSequence L N 1 M ϱ Ω)
    (h0 : Ω 0 = univ) {p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι}
    (hp : IsMixedPlaquette Ω (Fin.last 1) p) :
    ∀ l ∈ p.links (Pi.single · 1), l ∈ retainedBonds L N 1 Ω (Fin.last 1) := by
  have hc : ∀ x : ι → ZMod (towerSize L N 1),
      x ∉ (Ω 1).image (towerIndex L N 1 1) → x ∉ Ω 1 := fun x hx hx1 ↦
    hx (mem_image.2 ⟨x, hx1, towerIndex_self x⟩)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp.2.resolve_left (by simp)
  have hu : ∀ x : ι → ZMod (towerSize L N 1), x ∈ Ω 0 := fun x ↦ by rw [h0]; exact mem_univ x
  intro l hl
  rw [mem_retainedBonds_last_iff hΩ le_rfl]
  rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
    simp only [LatticeLink.target_mk]
  · exact ⟨Or.inl (hu _), hc _ h₁, hc _ h₂⟩
  · exact ⟨Or.inl (hu _), hc _ h₂, hc _ h₄⟩
  · refine ⟨Or.inl (hu _), hc _ h₃, ?_⟩
    rw [add_right_comm]
    exact hc _ h₄
  · exact ⟨Or.inl (hu _), hc _ h₁, hc _ h₃⟩

/-- **The links read by the average on a coarse bond off the data are retained** (one step,
`Ω_0` the torus): their end points lie in the blocks of the end points of the bond
(`torusBlockIndex_mem_of_mem_blockAverageReadLinks`), outside `Ω_1`. -/
theorem mem_retainedBonds_last_of_mem_blockAverageReadLinks (hΩ : IsDomainSequence L N 1 M ϱ Ω)
    (h0 : Ω 0 = univ) {c : LatticeLink (ι → ZMod (towerSize L N 0)) ι}
    (hc : c ∉ retainedBonds L N 1 Ω 0) {r : LatticeLink (ι → ZMod (L * towerSize L N 0)) ι}
    (hr : r ∈ blockAverageReadLinks L (towerSize L N 0) c) :
    r ∈ retainedBonds L N 1 Ω (Fin.last 1) := by
  rw [mem_retainedBonds_zero_iff hΩ rfl] at hc
  have hti (x : ι → ZMod (towerSize L N 1)) :
      towerIndex L N 1 0 x = torusBlockIndex L (towerSize L N 0) x := by
    funext κ
    simp only [towerIndex, torusBlockIndex, Nat.sub_zero, pow_one]
    rfl
  have key (x : ι → ZMod (towerSize L N 1))
      (hx : torusBlockIndex L (towerSize L N 0) x = c.site ∨
        torusBlockIndex L (towerSize L N 0) x = c.site + Pi.single c.dir 1) :
      x ∉ Ω 1 := by
    intro hx1
    have hm : towerIndex L N 1 0 x ∈ (Ω 1).image (towerIndex L N 1 0) := mem_image_of_mem _ hx1
    rw [hti] at hm
    rcases hx with h | h
    · exact hc (Or.inl (h ▸ hm))
    · refine hc (Or.inr ?_)
      rw [LatticeLink.target, ← h]
      exact hm
  obtain ⟨h₁, h₂⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hr
  exact (mem_retainedBonds_last_iff hΩ le_rfl r).2
    ⟨Or.inl (by rw [h0]; exact mem_univ _), key _ h₁, key _ h₂⟩

/-- **(7) on a plaquette of `Λ_0` for data along a traceless generator**: if the data of the
finest level are `exp (i (a t₀)₀)`, `tr t₀ = 0`, `‖t₀‖ ≤ 1`, the mixed holonomy of a plaquette of
`Λ_0` is `exp (i (curl a)(p) t₀)`, within `|curl a (p)|` of `1`. -/
theorem norm_mixedHolonomy_last_sub_one_lt (hΩ : IsDomainSequence L N 1 M ϱ Ω) (h0 : Ω 0 = univ)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (ht₁ : ‖t₀‖ ≤ 1)
    (a : LatticeLink (ι → ZMod (towerSize L N 1)) ι → ℝ) (Φ : MixedField ι n L N 1 Ω)
    (hΦ₁ : ∀ l (h : l ∈ retainedBonds L N 1 Ω (Fin.last 1)),
      Φ (Fin.last 1) ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀))
    {ε₁ : ℝ} {p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι}
    (hp : IsMixedPlaquette Ω (Fin.last 1) p) (ha : |curl (Pi.single · 1) a p| < ε₁) :
    ‖((mixedHolonomy Ω Φ (Fin.last 1) p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ <
      ε₁ := by
  have htr (r : ℝ) : ((r • t₀ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
    rw [selfAdjoint.val_smul, Matrix.trace_smul, ht₀, smul_zero]
  have hl : ∀ l ∈ p.links (Pi.single · 1), Matrix.specialUnitaryGroup.toUnitary
      (mixedLink Ω Φ (Fin.last 1) l) = selfAdjoint.expUnitary (a l • t₀) := by
    intro l hl
    have hr := mem_retainedBonds_last_of_isMixedPlaquette hΩ h0 hp l hl
    unfold mixedLink
    split_ifs with hr'
    · exact (congrArg _ (hΦ₁ l hr')).trans
        (Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr _))
    · exact absurd hr hr'
  have hh := toUnitary_plaquetteHolonomy_of_forall_mem_links (mixedLink Ω Φ (Fin.last 1)) t₀ a p hl
  have hcoe : ((mixedHolonomy Ω Φ (Fin.last 1) p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) = ((selfAdjoint.expUnitary (curl (Pi.single · 1) a p • t₀) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    rw [← hh]
    rfl
  rw [hcoe]
  calc _ ≤ ‖curl (Pi.single · 1) a p • t₀‖ := Unitary.norm_expUnitary_sub_one_le _
    _ = |curl (Pi.single · 1) a p| * ‖t₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |curl (Pi.single · 1) a p| * 1 := mul_le_mul_of_nonneg_left ht₁ (abs_nonneg _)
    _ < ε₁ := by rw [mul_one]; exact ha

/-- **(7) on a coarse plaquette for data along a traceless generator**: if the data are
`exp (i (a t₀)₀)` on the finest level and `exp (i (b t₀)₀)` on the coarsest, `tr t₀ = 0`,
`‖t₀‖ ≤ 1`, `|a| ≤ B`, `2 (d + 1) L B < π`, and `b = Q a` on the bonds of `p` off the data, the
mixed holonomy of `p` is `exp (i (curl b)(p) t₀)`: on such a bond the mixed data are the average
of the data of the finest level, whose read links are retained
(`mem_retainedBonds_last_of_mem_blockAverageReadLinks`), so it is `exp (i (Q a) t₀)`
(`toUnitary_torusSpecialUnitaryBlockAverageMap_of_readLinks`). -/
theorem norm_mixedHolonomy_zero_sub_one_lt (hΩ : IsDomainSequence L N 1 M ϱ Ω) (h0 : Ω 0 = univ)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (ht₁ : ‖t₀‖ ≤ 1)
    (a : LatticeLink (ι → ZMod (towerSize L N 1)) ι → ℝ) {B : ℝ} (ha : ∀ l, |a l| ≤ B)
    (hB : 2 * (Fintype.card ι + 1) * L * B < Real.pi)
    (b : LatticeLink (ι → ZMod (towerSize L N 0)) ι → ℝ) (Φ : MixedField ι n L N 1 Ω)
    (hΦ₁ : ∀ l (h : l ∈ retainedBonds L N 1 Ω (Fin.last 1)),
      Φ (Fin.last 1) ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀))
    (hΦ₀ : ∀ l (h : l ∈ retainedBonds L N 1 Ω 0),
      Φ 0 ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (b l • t₀))
    {ε₁ : ℝ} {p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι}
    (hbz : ∀ l ∈ p.links (Pi.single · 1), l ∉ retainedBonds L N 1 Ω 0 →
      b l = Abelian.torusBlockAverage L (towerSize L N 0) a l)
    (hb : |curl (Pi.single · 1) b p| < ε₁) :
    ‖((mixedHolonomy Ω Φ 0 p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁ := by
  have htr (r : ℝ) : ((r • t₀ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
    rw [selfAdjoint.val_smul, Matrix.trace_smul, ht₀, smul_zero]
  have hl : ∀ l ∈ p.links (Pi.single · 1), Matrix.specialUnitaryGroup.toUnitary
      (mixedLink Ω Φ 0 l) = selfAdjoint.expUnitary (b l • t₀) := by
    intro l hl
    unfold mixedLink
    split_ifs with hr hi
    · exact (congrArg _ (hΦ₀ l hr)).trans
        (Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr _))
    · rw [hbz l hl hr]
      refine toUnitary_torusSpecialUnitaryBlockAverageMap_of_readLinks _ ht₀ ht₁ a ha hB l
        fun r hr' ↦ ?_
      have hret := mem_retainedBonds_last_of_mem_blockAverageReadLinks hΩ h0 hr hr'
      unfold extendRetained
      split_ifs with h'
      · exact hΦ₁ r h'
      · exact absurd hret h'
    · exact absurd (by simp) hi
  have hh := toUnitary_plaquetteHolonomy_of_forall_mem_links (mixedLink Ω Φ 0) t₀ b p hl
  have hcoe : ((mixedHolonomy Ω Φ 0 p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      ((selfAdjoint.expUnitary (curl (Pi.single · 1) b p • t₀) : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) := by
    rw [← hh]
    rfl
  rw [hcoe]
  calc _ ≤ ‖curl (Pi.single · 1) b p • t₀‖ := Unitary.norm_expUnitary_sub_one_le _
    _ = |curl (Pi.single · 1) b p| * ‖t₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |curl (Pi.single · 1) b p| * 1 := mul_le_mul_of_nonneg_left ht₁ (abs_nonneg _)
    _ < ε₁ := by rw [mul_one]; exact hb

/-- **(7) for mixed data along a traceless generator** (one step, `Ω_0` the torus, CMP 102b
(1985) (7)): data `exp (i (a t₀)₀)` on the finest level and `exp (i (b t₀)₀)` on the coarsest,
with `tr t₀ = 0`, `‖t₀‖ ≤ 1`, `|a| ≤ B`, `2 (d + 1) L B < π`, have curvature `< ε₁` when
`|curl a| < ε₁` on the plaquettes of `Λ_0`, and on those of `Λ_1` `|curl b| < ε₁` and `b = Q a` on
the bonds off the data (`norm_mixedHolonomy_last_sub_one_lt`,
`norm_mixedHolonomy_zero_sub_one_lt`). -/
theorem mixedCurvatureSmall_of_line (hΩ : IsDomainSequence L N 1 M ϱ Ω) (h0 : Ω 0 = univ)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (ht₁ : ‖t₀‖ ≤ 1)
    (a : LatticeLink (ι → ZMod (towerSize L N 1)) ι → ℝ) {B : ℝ} (ha : ∀ l, |a l| ≤ B)
    (hB : 2 * (Fintype.card ι + 1) * L * B < Real.pi)
    (b : LatticeLink (ι → ZMod (towerSize L N 0)) ι → ℝ) (Φ : MixedField ι n L N 1 Ω)
    (hΦ₁ : ∀ l (h : l ∈ retainedBonds L N 1 Ω (Fin.last 1)),
      Φ (Fin.last 1) ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀))
    (hΦ₀ : ∀ l (h : l ∈ retainedBonds L N 1 Ω 0),
      Φ 0 ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (b l • t₀)) {ε₁ : ℝ}
    (hfine : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      IsMixedPlaquette Ω (Fin.last 1) p → |curl (Pi.single · 1) a p| < ε₁)
    (hcoarse : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι, IsMixedPlaquette Ω 0 p →
      |curl (Pi.single · 1) b p| < ε₁ ∧ ∀ l ∈ p.links (Pi.single · 1),
        l ∉ retainedBonds L N 1 Ω 0 → b l = Abelian.torusBlockAverage L (towerSize L N 0) a l) :
    MixedCurvatureSmall Ω ε₁ Φ := by
  intro i p hp
  rcases i with ⟨_ | _ | i, hi⟩
  · exact norm_mixedHolonomy_zero_sub_one_lt hΩ h0 ht₀ ht₁ a ha hB b Φ hΦ₁ hΦ₀
      (hcoarse p hp).2 (hcoarse p hp).1
  · exact norm_mixedHolonomy_last_sub_one_lt hΩ h0 ht₀ ht₁ a Φ hΦ₁ hp (hfine p hp)
  · omega

/-- **The coarse image of the quadrant slab** is the coarse quadrant: a site of the coarsest level
is the block of a site with `x_μ, x_ν < L q` iff `w_μ, w_ν < q`. -/
theorem mem_image_towerIndex_slab_iff {μ ν : ι} {q : ℕ} (w : ι → ZMod (towerSize L N 0)) :
    w ∈ (univ.filter fun x : ι → ZMod (towerSize L N 1) ↦
        (x μ).val < L * q ∧ (x ν).val < L * q).image (towerIndex L N 1 0) ↔
      (w μ).val < q ∧ (w ν).val < q := by
  have hL := NeZero.pos L
  constructor
  · rintro hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨-, hxμ, hxν⟩ := mem_filter.1 hx
    rw [val_towerIndex (Nat.zero_le 1), val_towerIndex (Nat.zero_le 1), Nat.sub_zero, pow_one,
      Nat.div_lt_iff_lt_mul hL, Nat.div_lt_iff_lt_mul hL, mul_comm q]
    exact ⟨hxμ, hxν⟩
  · rintro ⟨hμ, hν⟩
    have hv (κ : ι) : (((L * (w κ).val : ℕ) : ZMod (towerSize L N 1))).val = L * (w κ).val := by
      rw [ZMod.val_natCast]
      refine Nat.mod_eq_of_lt ?_
      change L * (w κ).val < L * towerSize L N 0
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (w κ)) hL
    refine mem_image.2 ⟨fun κ ↦ ((L * (w κ).val : ℕ) : ZMod (towerSize L N 1)),
      mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [hv]
      exact Nat.mul_lt_mul_of_pos_left hμ hL
    · rw [hv]
      exact Nat.mul_lt_mul_of_pos_left hν hL
    · funext κ
      rw [← ZMod.natCast_zmod_val (towerIndex L N 1 0 _ κ), val_towerIndex (Nat.zero_le 1), hv,
        Nat.sub_zero, pow_one, Nat.mul_div_cancel_left _ hL, ZMod.natCast_zmod_val]

/-- **The successor in `ℤ/P`** has value `0` (wrap) or `x.val + 1`. -/
theorem _root_.ZMod.val_add_one_eq_zero_or {P : ℕ} [NeZero P] (x : ZMod P) :
    (x + 1).val = 0 ∨ (x + 1).val = x.val + 1 := by
  have h1 : (x + 1).val = (x.val + 1) % P := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt x)) with h | h
  · exact Or.inr (by rw [h1, Nat.mod_eq_of_lt h])
  · have h' : x.val + 1 = P := h
    exact Or.inl (by rw [h1, h', Nat.mod_self])

/-- **The plaquettes with a corner in the quadrant** `{w | w_μ, w_ν < q}` of `(ℤ/P)^ι`
(`q < P`; the coarse geometry of the counterexample to CMP 102b (11)): a `μ ν` plaquette has
`(p.site ν + 1).val ≤ q`, and a `μ` link of `p` with no end point in the quadrant has `l.site ν`
outside the rows `0, …, q - 1`: its `μ` coordinates bound those of every corner of `p`. -/
theorem quadrant_of_mem_corner {P : ℕ} [NeZero P] {μ ν : ι} (hμν : μ ≠ ν) {q : ℕ}
    {p : LatticePlaquette (ι → ZMod P) ι}
    (hp : ∃ w, (w = p.site ∨ w = p.site + Pi.single p.dir1 1 ∨ w = p.site + Pi.single p.dir2 1 ∨
      w = p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) ∧ (w μ).val < q ∧ (w ν).val < q) :
    (p.dir1 = μ → p.dir2 = ν → (p.site ν + 1).val ≤ q) ∧
      ∀ l ∈ p.links (Pi.single · 1), ¬ ((l.site μ).val < q ∧ (l.site ν).val < q) →
        ¬ ((l.target (Pi.single · 1) μ).val < q ∧ (l.target (Pi.single · 1) ν).val < q) →
          l.dir = μ → (l.site ν + 1).val = 0 ∨ q + 1 ≤ (l.site ν + 1).val := by
  obtain ⟨w, hw, hwμ, hwν⟩ := hp
  obtain ⟨x, d₁, d₂, h₁₂⟩ := p
  dsimp only at hw ⊢
  have hne : d₁ ≠ d₂ := h₁₂.ne
  refine ⟨fun h₁ h₂ ↦ ?_, fun l hl hs ht hd ↦ ?_⟩
  · subst h₁ h₂
    rcases hw with h | h | h | h <;> subst w <;>
      (try simp [hne.symm] at hwν) <;>
      rcases ZMod.val_add_one_eq_zero_or (x d₂) with h | h <;> omega
  · by_contra hc
    simp only [not_or, not_le] at hc
    have hlν : (l.site ν).val < q := by
      rcases ZMod.val_add_one_eq_zero_or (l.site ν) with h | h <;> omega
    have h₀ : q ≤ (l.site μ).val := not_lt.1 fun h ↦ hs ⟨h, hlν⟩
    have h₁ : q ≤ (l.site μ + 1).val := by
      refine not_lt.1 fun h ↦ ht ⟨?_, ?_⟩
      · simpa [LatticeLink.target, hd] using h
      · simpa [LatticeLink.target, hd, Pi.single_apply, hμν.symm] using hlν
    rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
      dsimp only at hd h₀ h₁ <;> subst hd <;>
      rcases hw with h | h | h | h <;> subst w <;>
      (try simp [hne, hne.symm] at hwμ h₀ h₁) <;> omega

/-- **The coarse plaquettes of `Λ_1` for the quadrant slab** (the coarse half of (7) for the
counterexample to CMP 102b (11)): for `Ω_1 = {x | x_μ, x_ν < L q}` and a coarse field `b` flat
off the `μ ν` plane and on the `μ ν` plaquettes of the rows `-1, …, q - 1`, equal to `Q a` off the
`μ` links of the rows `0, …, q - 1` (`exists_curl_eq_zero_torusBlockAverage`), every plaquette
of `Λ_1` is flat for `b`, and `b = Q a` on its bonds off the data (`quadrant_of_mem_corner`). -/
theorem curl_eq_zero_and_eq_of_isMixedPlaquette_slab (hΩ : IsDomainSequence L N 1 M ϱ Ω)
    {μ ν : ι} (hμν : μ ≠ ν) {q : ℕ}
    (h1 : Ω 1 = univ.filter fun x ↦ (x μ).val < L * q ∧ (x ν).val < L * q)
    (a : LatticeLink (ι → ZMod (towerSize L N 1)) ι → ℝ)
    {b : LatticeLink (ι → ZMod (towerSize L N 0)) ι → ℝ}
    (hb : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
      (p.dir1 = μ → p.dir2 = ν → (p.site ν + 1).val ≤ q) → curl (Pi.single · 1) b p = 0)
    (hbQ : ∀ l : LatticeLink (ι → ZMod (towerSize L N 0)) ι,
      (l.dir = μ → (l.site ν + 1).val = 0 ∨ q + 1 ≤ (l.site ν + 1).val) →
        b l = Abelian.torusBlockAverage L (towerSize L N 0) a l)
    {p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι} (hp : IsMixedPlaquette Ω 0 p) :
    curl (Pi.single · 1) b p = 0 ∧ ∀ l ∈ p.links (Pi.single · 1),
      l ∉ retainedBonds L N 1 Ω 0 → b l = Abelian.torusBlockAverage L (towerSize L N 0) a l := by
  have hC (w : ι → ZMod (towerSize L N 0)) :
      w ∈ (Ω 1).image (towerIndex L N 1 0) ↔ (w μ).val < q ∧ (w ν).val < q := by
    rw [h1]
    exact mem_image_towerIndex_slab_iff w
  obtain ⟨hG2, hG3⟩ := quadrant_of_mem_corner hμν (q := q) (p := p) (by
    rcases hp.1 with h | h | h | h
    · exact ⟨_, Or.inl rfl, (hC _).1 h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), (hC _).1 h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), (hC _).1 h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), (hC _).1 h⟩)
  refine ⟨hb p hG2, fun l hl hr ↦ hbQ l (hG3 l hl (fun h ↦ hr ?_) fun h ↦ hr ?_)⟩
  · exact (mem_retainedBonds_zero_iff hΩ (i := 0) rfl l).2 (Or.inl ((hC l.site).2 h))
  · exact (mem_retainedBonds_zero_iff hΩ (i := 0) rfl l).2
      (Or.inr ((hC (l.target (Pi.single · 1))).2 h))

/-- **The data of depth `0` are a field of the finest level** (one step, `Ω_0` the torus,
`Ω_1 = ∅`, the domains `truncatedDomains Ω 0`): every mixed field `Φ₀` is the mixed data of the
field `U = Φ₀ (Fin.last 1)` (all its bonds are retained, none of the coarsest level is), and if
`Φ₀` has (7) at `ε₁`, every plaquette of `U` is within `ε₁` of `1`. -/
theorem exists_mixedData_eq_of_eq_empty (hΩ : IsDomainSequence L N 1 M ϱ Ω) (h0 : Ω 0 = univ)
    (h1 : Ω 1 = ∅) (Φ₀ : MixedField ι n L N 1 Ω) {ε₁ : ℝ}
    (hΦ₀ : MixedCurvatureSmall Ω ε₁ Φ₀) :
    ∃ U : LevelField ι n L N 1, mixedData Ω U = Φ₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ < ε₁ := by
  have hall (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) :
      l ∈ retainedBonds L N 1 Ω (Fin.last 1) :=
    (mem_retainedBonds_last_iff hΩ le_rfl l).2 ⟨Or.inl (by rw [h0]; exact mem_univ _),
      by rw [h1]; simp, by rw [h1]; simp⟩
  have hlink : mixedLink Ω Φ₀ (Fin.last 1) = fun l ↦ Φ₀ (Fin.last 1) ⟨l, hall l⟩ := by
    funext l
    unfold mixedLink
    rw [dite_eq_left_of_eq_true (eq_true (hall l))]
  refine ⟨fun l ↦ Φ₀ (Fin.last 1) ⟨l, hall l⟩, ?_, fun p ↦ ?_⟩
  · funext i l
    rcases i with ⟨_ | _ | i, hi⟩
    · exfalso
      have h := l.2
      rw [mem_retainedBonds_zero_iff hΩ (i := ⟨0, hi⟩) rfl] at h
      change l.1.site ∈ (Ω 1).image _ ∨ _ ∈ (Ω 1).image _ at h
      rw [h1, image_empty] at h
      rcases h with h | h <;> exact notMem_empty _ h
    · change finestAverage L N 1 _ l.1 = _
      rw [finestAverage_self_apply]
      rfl
    · omega
  · have hp : IsMixedPlaquette Ω (Fin.last 1) p := by
      refine ⟨Or.inl ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · change p.site ∈ (Ω 0).image (towerIndex L N 1 1)
        rw [h0]
        exact mem_image.2 ⟨p.site, mem_univ _, towerIndex_self _⟩
      all_goals
        change _ ∉ (Ω 1).image (towerIndex L N 1 1)
        rw [h1]
        simp
    have h := hΦ₀ (Fin.last 1) p hp
    rwa [mixedHolonomy, hlink] at h

/-- **Mixed fields along a generator** (one step): for real fields `a` on the finest level and `b`
on the coarsest, the mixed field `exp (i (a t₀)₀)` on the retained bonds of the finest level and
`exp (i (b t₀)₀)` on those of the coarsest. -/
theorem exists_mixedField_expTracelessPart (t₀ : selfAdjoint (Matrix n n ℂ))
    (a : LatticeLink (ι → ZMod (towerSize L N 1)) ι → ℝ)
    (b : LatticeLink (ι → ZMod (towerSize L N 0)) ι → ℝ) :
    ∃ Φ : MixedField ι n L N 1 Ω,
      (∀ l (h : l ∈ retainedBonds L N 1 Ω (Fin.last 1)),
        Φ (Fin.last 1) ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀)) ∧
      ∀ l (h : l ∈ retainedBonds L N 1 Ω 0),
        Φ 0 ⟨l, h⟩ = Matrix.specialUnitaryGroup.expTracelessPart (b l • t₀) :=
  ⟨fun i ↦ Fin.cases (motive := fun i ↦ ↥(retainedBonds L N 1 Ω i) → _)
    (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart (b l.1 • t₀))
    (fun j ↦ Fin.cases (motive := fun j : Fin 1 ↦ ↥(retainedBonds L N 1 Ω j.succ) → _)
      (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart (a l.1 • t₀))
      (fun k ↦ k.elim0) j) i, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Curvature

/-! ### The fine data of the counterexample -/

section Data

variable {ι : Type*} [LinearOrder ι]

/-- **The fine data of the counterexample** (research note rs31 (2.6)–(2.7), blocks of side `3`):
for `t ≥ 0`, `2 ≤ q`, `q + 2 ≤ N`, a real field `a` on `(ℤ/3N)^ι` with `|a| ≤ 100 t` whose curls
lie in `[-t, t]`, vanish off the `μ ν` plane, depend on the `μ`, `ν` coordinates only, are odd under
the reflection `x_ν ↦ 3 (q - 2) + 4 - x_ν` of `exists_curl_eq_zero_torusBlockAverage`, and are `t`
on the `μ ν` plaquettes of the window `x_μ, x_ν ∈ {-3, …, 1}`: the curvature
`t (1_W(x) 1_W(y) - 1_W(x) 1_W(c - y))` (`exists_curl_eq_planar_sub_reflect`). -/
theorem exists_preparationData {N : ℕ} [NeZero N] {μ ν : ι} (h : μ < ν) {t : ℝ} (ht : 0 ≤ t)
    {q : ℕ} (hq2 : 2 ≤ q) (hq : q + 2 ≤ N) :
    ∃ a : LatticeLink (ι → ZMod (3 * N)) ι → ℝ, (∀ l, |a l| ≤ 100 * t) ∧
      (∀ p, |curl (Pi.single · 1) a p| ≤ t) ∧
      (∀ p : LatticePlaquette (ι → ZMod (3 * N)) ι, p.dir1 ≠ μ ∨ p.dir2 ≠ ν →
        curl (Pi.single · 1) a p = 0) ∧
      (∀ x x' : ι → ZMod (3 * N), x μ = x' μ → x ν = x' ν →
        curl (Pi.single · 1) a ⟨x, μ, ν, h⟩ = curl (Pi.single · 1) a ⟨x', μ, ν, h⟩) ∧
      (∀ x, curl (Pi.single · 1) a ⟨Function.update x ν
        (((3 * ((q - 2 : ℕ) : ZMod N).val + 2 * 3 - 2 : ℕ) : ZMod (3 * N)) - x ν), μ, ν, h⟩ =
          -curl (Pi.single · 1) a ⟨x, μ, ν, h⟩) ∧
      ∀ x : ι → ZMod (3 * N), x μ ∈ (Icc (-3 : ℤ) 1).image (fun k : ℤ ↦ (k : ZMod (3 * N))) →
        x ν ∈ (Icc (-3 : ℤ) 1).image (fun k : ℤ ↦ (k : ZMod (3 * N))) →
          curl (Pi.single · 1) a ⟨x, μ, ν, h⟩ = t := by
  set W := (Icc (-3 : ℤ) 1).image (fun k : ℤ ↦ (k : ZMod (3 * N))) with hW
  set c : ZMod (3 * N) := ((3 * ((q - 2 : ℕ) : ZMod N).val + 2 * 3 - 2 : ℕ) : ZMod (3 * N))
    with hc
  set g : ZMod (3 * N) → ZMod (3 * N) → ℝ := fun X Y ↦ if X ∈ W ∧ Y ∈ W then t else 0 with hg
  obtain ⟨b, hb0, hbb, hb⟩ := exists_curl_eq_planar_sub_reflect h g c
  have hg01 (X Y : ZMod (3 * N)) : 0 ≤ g X Y ∧ g X Y ≤ t := by
    simp only [hg]
    split_ifs <;> constructor <;> linarith
  have hW5 : W.card ≤ 5 := card_image_le.trans (by rw [Int.card_Icc]; rfl)
  have hsum : ∑ X, ∑ Y, |g X Y| ≤ 25 * t := by
    have e (X Y : ZMod (3 * N)) : |g X Y| = if Y ∈ W then (if X ∈ W then t else 0) else 0 := by
      by_cases hX : X ∈ W <;> by_cases hY : Y ∈ W <;> simp [hg, hX, hY, abs_of_nonneg ht]
    rw [sum_congr rfl fun X _ ↦ sum_congr rfl fun Y _ ↦ e X Y]
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have h5 : (W.card : ℝ) ≤ 5 := by exact_mod_cast hW5
    have h25 : (W.card : ℝ) * (W.card * t) ≤ 5 * (5 * t) :=
      mul_le_mul h5 (mul_le_mul_of_nonneg_right h5 ht) (by positivity) (by norm_num)
    linarith
  have hcv : c = ((3 * (q : ℤ) - 2 : ℤ) : ZMod (3 * N)) := by
    have hv : ((q - 2 : ℕ) : ZMod N).val = q - 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hc, hv, show 3 * (q - 2) + 2 * 3 - 2 = 3 * q - 2 by omega]
    push_cast [Nat.cast_sub (show 2 ≤ 3 * q by omega)]
    ring
  have hcW (Y : ZMod (3 * N)) (hY : Y ∈ W) : c - Y ∉ W := by
    intro hcY
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hY
    obtain ⟨k, hk, hkY⟩ := mem_image.1 hcY
    rw [mem_Icc] at hk hk'
    have hz : ((3 * (q : ℤ) - 2 - k' - k : ℤ) : ZMod (3 * N)) = 0 := by
      push_cast
      rw [hcv] at hkY
      push_cast at hkY
      rw [hkY]
      ring
    have hd := Int.le_of_dvd (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
    push_cast at hd
    omega
  refine ⟨fun l ↦ b l.dir (l.site μ) (l.site ν), fun l ↦ (hbb _ _ _).trans (by linarith),
    fun p ↦ ?_, fun p hp ↦ ?_, fun x x' hμ hν ↦ ?_, fun x ↦ ?_, fun x hx hy ↦ ?_⟩
  · rw [hb p]
    split_ifs
    · obtain ⟨h₁, h₂⟩ := hg01 (p.site μ) (p.site ν)
      obtain ⟨h₃, h₄⟩ := hg01 (p.site μ) (c - p.site ν)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    · simpa using ht
  · rw [hb p]
    split_ifs with h'
    · exact absurd h' (by tauto)
    · rfl
  · rw [hb, hb]
    simp only [hμ, hν]
  · rw [hb, hb]
    simp only [and_self, ↓reduceIte, Function.update_self, Function.update_of_ne h.ne,
      sub_sub_cancel, neg_sub]
  · rw [hb]
    simp only [and_self, ↓reduceIte, hg, hx, hy, hcW _ hy, and_false, sub_zero]

end Data

/-! ### The side cells of the corner kernel -/

section Side

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **A site with a coordinate `-3`, `-2` or `-1` in `μ` or `ν` is off the quadrant slab**
`x_μ, x_ν < 3 q` of `(ℤ/3N)^ι` (`q + 1 ≤ N`). -/
theorem not_lt_slab_of_intCast {N : ℕ} [NeZero N] {μ ν α : ι} (hα : α = μ ∨ α = ν) {q : ℕ}
    (hqN : q + 1 ≤ N) {x : ι → ZMod (3 * N)} {k : ℤ} (hk₁ : -3 ≤ k) (hk₂ : k ≤ -1)
    (hx : x α = (k : ZMod (3 * N))) : ¬((x μ).val < 3 * q ∧ (x ν).val < 3 * q) := by
  have hv : ((x α).val : ℤ) = k + 3 * N := by
    rw [hx, ZMod.val_intCast, ← Int.add_mul_emod_self_left k ((3 * N : ℕ) : ℤ) 1, mul_one]
    push_cast
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rintro ⟨hμ, hν⟩
  rcases hα with rfl | rfl <;> omega

/-- **The side cells of the corner kernel keep their holonomy in the axial gauge** (research note
rs31 §2.2): if `U = exp (i a t₀)` on the links with no end point in the quadrant slab
`x_μ, x_ν < 3 q`, a `μ ν` plaquette `p` whose `α` coordinate is `-2 + v`, `v ∈ {-1, 0}`,
`α ∈ {μ, ν}`, and `y_α = -2`, then `V(∂p) = exp (i (curl a)(p) t₀)` for `V = baseAxial U y`: `p`
and the box between `y` and its site lie in the rows `-3, -2, -1` of `α`, off the slab
(`not_lt_slab_of_intCast`), where the data commute (`plaquetteHolonomy_baseAxial_of_forall_box`). -/
theorem plaquetteHolonomy_baseAxial_eq_of_side {A : Type*} [CStarAlgebra A] {N : ℕ} [NeZero N]
    {μ ν : ι} (hμν : μ ≠ ν) {q : ℕ} (hqN : q + 1 ≤ N) (t₀ : selfAdjoint A)
    (a : LatticeLink (ι → ZMod (3 * N)) ι → ℝ) (U : LatticeLink (ι → ZMod (3 * N)) ι → unitary A)
    (hU : ∀ l : LatticeLink (ι → ZMod (3 * N)) ι,
      ¬((l.site μ).val < 3 * q ∧ (l.site ν).val < 3 * q) →
      ¬((l.target (Pi.single · 1) μ).val < 3 * q ∧ (l.target (Pi.single · 1) ν).val < 3 * q) →
        U l = selfAdjoint.expUnitary (a l • t₀))
    {p : LatticePlaquette (ι → ZMod (3 * N)) ι} (hp₁ : p.dir1 = μ) (hp₂ : p.dir2 = ν)
    {y : ι → ZMod (3 * N)} {α : ι} (hα : α = μ ∨ α = ν) (hy : y α = ((-2 : ℤ) : ZMod (3 * N)))
    {v : ℤ} (hv₁ : -1 ≤ v) (hv₂ : v ≤ 0) (hsite : p.site α = ((-2 + v : ℤ) : ZMod (3 * N))) :
    plaquetteHolonomy (Pi.single · 1) (baseAxial U y) p =
      selfAdjoint.expUnitary (curl (Pi.single · 1) a p • t₀) := by
  have hout (x : ι → ZMod (3 * N)) (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ 1)
      (hx : x α = p.site α + (j : ZMod (3 * N))) : ¬((x μ).val < 3 * q ∧ (x ν).val < 3 * q) :=
    not_lt_slab_of_intCast hα hqN (k := -2 + v + j) (by omega) (by omega)
      (by rw [hx, hsite]; push_cast; ring)
  have hsingle (κ : ι) : (Pi.single κ 1 : ι → ZMod (3 * N)) α =
      ((if α = κ then 1 else 0 : ℤ) : ZMod (3 * N)) := by
    by_cases h : α = κ
    · subst h
      simp
    · simp [h]
  have hite (κ : ι) : (0 : ℤ) ≤ (if α = κ then 1 else 0) ∧ (if α = κ then 1 else 0 : ℤ) ≤ 1 := by
    split_ifs <;> norm_num
  have hcorner : ∀ x, (x = p.site ∨ x = p.site + Pi.single μ 1 ∨ x = p.site + Pi.single ν 1 ∨
      x = p.site + Pi.single μ 1 + Pi.single ν 1) →
      ¬((x μ).val < 3 * q ∧ (x ν).val < 3 * q) := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hout _ 0 le_rfl zero_le_one (by simp)
    · exact hout _ _ (hite μ).1 (hite μ).2 (by rw [Pi.add_apply, hsingle])
    · exact hout _ _ (hite ν).1 (hite ν).2 (by rw [Pi.add_apply, hsingle])
    · refine hout _ ((if α = μ then 1 else 0) + (if α = ν then 1 else 0)) ?_ ?_ ?_
      · linarith [(hite μ).1, (hite ν).1]
      · rcases hα with rfl | rfl <;> simp [hμν, hμν.symm]
      · rw [Pi.add_apply, Pi.add_apply, hsingle, hsingle]
        push_cast
        ring
  have htg (x : ι → ZMod (3 * N)) (d : ι) :
      LatticeLink.target (Pi.single · (1 : ZMod (3 * N))) ⟨x, d⟩ = x + Pi.single d 1 := rfl
  have hlinks : ∀ l ∈ p.links (Pi.single · 1), U l = lineField t₀ a l := by
    intro l hl
    rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;> refine hU _ ?_ ?_ <;>
      (try simp only [htg, hp₁, hp₂]) <;> refine hcorner _ ?_ <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact Or.inr (Or.inr (Or.inr (add_right_comm _ _ _)))
  have hoff : Abelian.torusOffset y p.site α = v := by
    simp only [Abelian.torusOffset]
    rw [hsite, hy, ← Int.cast_sub, show -2 + v - -2 = v by ring]
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> push_cast <;> omega
  refine (plaquetteHolonomy_baseAxial_of_forall_box U y p fun r hr κ hκ ↦ ?_).trans ?_
  · obtain ⟨hr₁, hr₂⟩ := hr α
    rw [hoff, min_eq_right hv₂] at hr₁
    rw [hoff, max_eq_left hv₂] at hr₂
    have hyr : (y + fun κ' ↦ (r κ' : ZMod (3 * N))) α = ((-2 + r α : ℤ) : ZMod (3 * N)) := by
      rw [Pi.add_apply, hy]
      push_cast
      ring
    rw [hU ⟨y + fun κ' ↦ (r κ' : ZMod (3 * N)), κ⟩
      (not_lt_slab_of_intCast hα hqN (k := -2 + r α) (by omega) (by omega) hyr) ?_,
      plaquetteHolonomy_congr_of_links hlinks, plaquetteHolonomy_lineField]
    · refine Commute.expUnitary ?_
      rw [selfAdjoint.val_smul, selfAdjoint.val_smul]
      exact ((Commute.refl _).smul_left _).smul_right _
    · refine not_lt_slab_of_intCast hα hqN (k := -2 + r α + if α = κ then 1 else 0) ?_ ?_ ?_
      · linarith [(hite κ).1]
      · split_ifs with h
        · subst h
          rw [hoff, max_eq_left hv₂] at hκ
          omega
        · omega
      · change ((y + fun κ' ↦ (r κ' : ZMod (3 * N))) + (Pi.single κ 1 : ι → ZMod (3 * N))) α = _
        rw [Pi.add_apply, hyr, hsingle]
        push_cast
        ring
  · rw [plaquetteHolonomy_congr_of_links hlinks, plaquetteHolonomy_lineField]
    rfl

end Side

/-! ### The corner contradiction -/

section Corner

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The corner contradiction** (research note rs31 §2.2, the certificate (2.13); blocks of side
`3`): let `t₀` be traceless, `‖t₀‖ ≤ 1`, with a probe `φ` (`‖φ‖ ≤ 1`,
`φ (exp (i θ t₀) - 1) = sin θ`), and `U` a special unitary field on `(ℤ/3N)^ι` whose plaquettes are
within `δ` of `1`, equal to `exp (i (a t₀)₀)` on the links off the quadrant slab `x_μ, x_ν < 3 q`,
whose block average is `exp (i (b t₀)₀)` on the coarse links with an end point in the quadrant
`w_μ, w_ν < q`, where `curl a = θ` on the window `x_μ, x_ν ∈ {-3, …, 1}`, `|a| ≤ B`, and `b` is
column-flat (`exists_curl_eq_zero_torusBlockAverage`). Then `5 sin θ - 4 δ - 430 κ² (9 δ)² ≤ 0`,
`κ = π (d + 1) (2 d + 3)`: the average is flat on the corner plaquette `(-1; μ ν)`, while the five
side cells of its kernel carry `sin θ` (`le_map_plaquetteHolonomy_torusBlockAverageMap_sub_one`,
`plaquetteHolonomy_baseAxial_eq_of_side`). -/
theorem five_mul_sin_le_of_corner {N : ℕ} [NeZero N] {μ ν : ι} (hμν : μ < ν) {q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q + 1 ≤ N) (hN : 2 * ((2 * Fintype.card ι + 3) * 3 + 1) ≤ 3 * N)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (ht₁ : ‖t₀‖ ≤ 1)
    (φ : Matrix n n ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1)
    (hφt : ∀ θ : ℝ, φ ((selfAdjoint.expUnitary (θ • t₀) : Matrix n n ℂ) - 1) = Real.sin θ)
    (a : LatticeLink (ι → ZMod (3 * N)) ι → ℝ) {B : ℝ} (ha : ∀ l, |a l| ≤ B)
    (hB : 2 * (Fintype.card ι + 1) * 3 * B < Real.pi) {θ : ℝ}
    (hθ : ∀ x : ι → ZMod (3 * N), x μ ∈ (Icc (-3 : ℤ) 1).image (fun k : ℤ ↦ (k : ZMod (3 * N))) →
      x ν ∈ (Icc (-3 : ℤ) 1).image (fun k : ℤ ↦ (k : ZMod (3 * N))) →
        curl (Pi.single · 1) a ⟨x, μ, ν, hμν⟩ = θ)
    (b : LatticeLink (ι → ZMod N) ι → ℝ)
    (hb : ∀ p : LatticePlaquette (ι → ZMod N) ι,
      (p.dir1 = μ → p.dir2 = ν → (p.site ν + 1).val ≤ q) → curl (Pi.single · 1) b p = 0)
    (hbQ : ∀ l : LatticeLink (ι → ZMod N) ι,
      (l.dir = μ → (l.site ν + 1).val = 0 ∨ q + 1 ≤ (l.site ν + 1).val) →
        b l = Abelian.torusBlockAverage 3 N a l)
    (U : LatticeLink (ι → ZMod (3 * N)) ι → Matrix.specialUnitaryGroup n ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (3 ^ 2 * δ) ≤ 1)
    (hnδ : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * 3 : ℕ) : ℝ) ^ 2 * δ) < 2)
    (hUp : ∀ p : LatticePlaquette (ι → ZMod (3 * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hUf : ∀ l : LatticeLink (ι → ZMod (3 * N)) ι,
      ¬((l.site μ).val < 3 * q ∧ (l.site ν).val < 3 * q) →
      ¬((l.target (Pi.single · 1) μ).val < 3 * q ∧ (l.target (Pi.single · 1) ν).val < 3 * q) →
        U l = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀))
    (hUc : ∀ c : LatticeLink (ι → ZMod N) ι,
      ((c.site μ).val < q ∧ (c.site ν).val < q) ∨
        ((c.target (Pi.single · 1) μ).val < q ∧ (c.target (Pi.single · 1) ν).val < q) →
        torusSpecialUnitaryBlockAverageMap 3 N U c =
          Matrix.specialUnitaryGroup.expTracelessPart (b c • t₀)) :
    5 * Real.sin θ - 4 * δ - 430 * (Real.pi * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2 * (3 ^ 2 * δ) ^ 2 ≤ 0 := by
  have hne : μ ≠ ν := hμν.ne
  have htr (r : ℝ) : ((r • t₀ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
    rw [selfAdjoint.val_smul, Matrix.trace_smul, ht₀, smul_zero]
  set z : ι → ZMod N := fun _ ↦ ((N - 1 : ℕ) : ZMod N) with hz
  have hzv (κ : ι) : (z κ).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
  have hy (κ : ι) : torusBlockCenter 3 N z κ = ((-2 : ℤ) : ZMod (3 * N)) := by
    change ((3 * (z κ).val + 3 / 2 : ℕ) : ZMod (3 * N)) = _
    rw [hzv κ, show 3 * (N - 1) + 3 / 2 = 3 * N - 2 by omega, Nat.cast_sub (by omega),
      ZMod.natCast_self]
    push_cast
    ring
  have hU' : ∀ l : LatticeLink (ι → ZMod (3 * N)) ι,
      ¬((l.site μ).val < 3 * q ∧ (l.site ν).val < 3 * q) →
      ¬((l.target (Pi.single · 1) μ).val < 3 * q ∧ (l.target (Pi.single · 1) ν).val < 3 * q) →
        toUnitaryField U l = selfAdjoint.expUnitary (a l • t₀) := fun l h₁ h₂ ↦ by
    change Matrix.specialUnitaryGroup.toUnitary (U l) = _
    rw [hUf l h₁ h₂]
    exact Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr _)
  have hside : ∀ m ∈ blockOffsets (ι := ι) 3, ∀ s ∈ range 3, ∀ t ∈ range 3,
      ¬(1 ≤ m μ + s ∧ 1 ≤ m ν + t) →
      Real.sin θ ≤ φ (((plaquetteHolonomy (Pi.single · 1)
        (baseAxial (toUnitaryField U) (torusBlockCenter 3 N z))
        ⟨torusBlockCenter 3 N z + ∑ κ, m κ • Pi.single κ 1 + s • Pi.single μ 1 +
          t • Pi.single ν 1, μ, ν, hμν⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1) := by
    intro m hm s hs t ht hside
    rw [mem_blockOffsets] at hm
    rw [mem_range] at hs ht
    have hb3 (κ : ι) : -1 ≤ m κ ∧ m κ ≤ 1 := by
      have := hm κ
      norm_num at this
      omega
    obtain ⟨hmμ₁, hmμ₂⟩ := hb3 μ
    obtain ⟨hmν₁, hmν₂⟩ := hb3 ν
    have hxμ : (torusBlockCenter 3 N z + ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (3 * N)) +
        s • (Pi.single μ 1 : ι → ZMod (3 * N)) + t • (Pi.single ν 1 : ι → ZMod (3 * N))) μ =
        ((-2 + (m μ + s) : ℤ) : ZMod (3 * N)) := by
      simp [Finset.sum_apply, Pi.single_apply, hy, hne]
      ring
    have hxν : (torusBlockCenter 3 N z + ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (3 * N)) +
        s • (Pi.single μ 1 : ι → ZMod (3 * N)) + t • (Pi.single ν 1 : ι → ZMod (3 * N))) ν =
        ((-2 + (m ν + t) : ℤ) : ZMod (3 * N)) := by
      simp [Finset.sum_apply, Pi.single_apply, hy, hne.symm]
      ring
    have hwin (v : ℤ) (h₁ : -3 ≤ v) (h₂ : v ≤ 1) :
        ((v : ℤ) : ZMod (3 * N)) ∈ (Icc (-3 : ℤ) 1).image (fun k : ℤ ↦ (k : ZMod (3 * N))) :=
      mem_image.2 ⟨v, mem_Icc.2 ⟨h₁, h₂⟩, rfl⟩
    have hcurl : curl (Pi.single · 1) a ⟨torusBlockCenter 3 N z + ∑ κ, m κ • Pi.single κ 1 +
        s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, hμν⟩ = θ :=
      hθ _ (by rw [hxμ]; exact hwin _ (by omega) (by omega))
        (by rw [hxν]; exact hwin _ (by omega) (by omega))
    have hV : plaquetteHolonomy (Pi.single · 1)
        (baseAxial (toUnitaryField U) (torusBlockCenter 3 N z))
        ⟨torusBlockCenter 3 N z + ∑ κ, m κ • Pi.single κ 1 + s • Pi.single μ 1 +
          t • Pi.single ν 1, μ, ν, hμν⟩ = selfAdjoint.expUnitary (curl (Pi.single · 1) a
        ⟨torusBlockCenter 3 N z + ∑ κ, m κ • Pi.single κ 1 + s • Pi.single μ 1 +
          t • Pi.single ν 1, μ, ν, hμν⟩ • t₀) := by
      by_cases hμ0 : m μ + s ≤ 0
      · exact plaquetteHolonomy_baseAxial_eq_of_side hne hqN t₀ a _ hU' rfl rfl (Or.inl rfl)
          (hy μ) (v := m μ + s) (by omega) hμ0 hxμ
      · exact plaquetteHolonomy_baseAxial_eq_of_side hne hqN t₀ a _ hU' rfl rfl (Or.inr rfl)
          (hy ν) (v := m ν + t) (by omega) (by omega) hxν
    rw [hV, hcurl, hφt]
  have hC := le_map_plaquetteHolonomy_torusBlockAverageMap_sub_one (toUnitaryField U) z hμν
    (a := Real.sin θ) φ hφ (fun p _ ↦ hUp p) hN hδ hside
  have hz1 : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have hlinks : ∀ c ∈ (⟨z, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod N) ι).links (Pi.single · 1),
      torusBlockAverageMap (A := Matrix n n ℂ) 3 N (toUnitaryField U) c = lineField t₀ b c := by
    intro c hc
    have hRM : 2 * (2 * (Fintype.card ι + 1) * 3 + 1) ≤ 3 * N := by omega
    rw [← toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c
      (trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near U c hδ0 hRM (fun p _ ↦ hUp p) hnδ)]
    change _ = selfAdjoint.expUnitary (b c • t₀)
    by_cases hr : ((c.site μ).val < q ∧ (c.site ν).val < q) ∨
        ((c.target (Pi.single · 1) μ).val < q ∧ (c.target (Pi.single · 1) ν).val < q)
    · rw [hUc c hr]
      exact Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr _)
    have hzμ : (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod N) μ = 0 := by
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
      exact hz1
    have hzν : (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod N) ν = 0 := by
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, add_zero]
      exact hz1
    obtain ⟨-, hG3⟩ := quadrant_of_mem_corner hne (p := ⟨z, μ, ν, hμν⟩) (q := q)
      ⟨z + Pi.single μ 1 + Pi.single ν 1, Or.inr (Or.inr (Or.inr rfl)),
        by rw [hzμ, ZMod.val_zero]; omega, by rw [hzν, ZMod.val_zero]; omega⟩
    have hnot1 : ¬((c.site μ).val < q ∧ (c.site ν).val < q) := fun h ↦ hr (Or.inl h)
    have hnot2 : ¬((c.target (Pi.single · 1) μ).val < q ∧
        (c.target (Pi.single · 1) ν).val < q) := fun h ↦ hr (Or.inr h)
    rw [hbQ c (hG3 c hc hnot1 hnot2)]
    refine toUnitary_torusSpecialUnitaryBlockAverageMap_of_readLinks U ht₀ ht₁ a ha hB c
      fun r hr' ↦ ?_
    obtain ⟨h1, h2⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hr'
    have hoff (x : ι → ZMod (3 * N)) (hx : torusBlockIndex 3 N x = c.site ∨
        torusBlockIndex 3 N x = c.site + Pi.single c.dir 1) :
        ¬((x μ).val < 3 * q ∧ (x ν).val < 3 * q) := by
      rintro ⟨hxμ, hxν⟩
      have hb' : (torusBlockIndex 3 N x μ).val < q ∧ (torusBlockIndex 3 N x ν).val < q := by
        rw [val_torusBlockIndex, val_torusBlockIndex]
        omega
      rcases hx with hx | hx <;> rw [hx] at hb'
      · exact hnot1 hb'
      · exact hnot2 hb'
    exact hUf r (hoff _ h1) (hoff _ h2)
  have h0 : curl (Pi.single · 1) b ⟨z, μ, ν, hμν⟩ = 0 := hb _ fun _ _ ↦ by
    change (((N - 1 : ℕ) : ZMod N) + 1).val ≤ q
    rw [hz1, ZMod.val_zero]
    omega
  have hp1 : plaquetteHolonomy (Pi.single · 1)
      (torusBlockAverageMap (A := Matrix n n ℂ) 3 N (toUnitaryField U)) ⟨z, μ, ν, hμν⟩ =
        selfAdjoint.expUnitary ((0 : ℝ) • t₀) := by
    rw [plaquetteHolonomy_congr_of_links hlinks, plaquetteHolonomy_lineField]
    exact congrArg (fun r : ℝ ↦ selfAdjoint.expUnitary (r • t₀)) h0
  rw [hp1, hφt, Real.sin_zero] at hC
  exact hC

end Corner

/-! ### The counterexample to CMP 102b (11) -/

section Counterexample

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **(11) fails on the quadrant slab** (one step, blocks of side `3`; research note rs31 §2): for
`Ω_0` the torus, `Ω_1 = {x | x_μ, x_ν < 3 q}`, a traceless generator `t₀` with a probe `φ`
(`Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one`), `0 < t < ε₁` and the smallness
conditions of `five_mul_sin_le_of_corner` with `5 sin t - 4 ε₁ - 430 κ² (9 ε₁)² > 0`, the mixed
data `exp (i a t₀)`, `exp (i b t₀)` of `exists_preparationData` and
`exists_curl_eq_zero_torusBlockAverage` have (7) at `ε₁` (`mixedCurvatureSmall_of_line`), but no
data of depth `0` with (7) at `ε₁` has a fibre inside theirs: its field would contradict
`five_mul_sin_le_of_corner`. -/
theorem not_forall_exists_mixedCurvatureSmall_slab {N M : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize 3 N 1))} (hΩ : IsDomainSequence 3 N 1 M ϱ Ω)
    (h0 : Ω 0 = univ) {μ ν : ι} (hμν : μ < ν) {q : ℕ}
    (h1 : Ω 1 = univ.filter fun x ↦ (x μ).val < 3 * q ∧ (x ν).val < 3 * q) (hq2 : 2 ≤ q)
    (hqN : q + 2 ≤ N) (hN : 2 * ((2 * Fintype.card ι + 3) * 3 + 1) ≤ 3 * N)
    {t₀ : selfAdjoint (Matrix n n ℂ)} (ht₀ : (t₀ : Matrix n n ℂ).trace = 0) (ht₁ : ‖t₀‖ ≤ 1)
    (φ : Matrix n n ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1)
    (hφt : ∀ θ : ℝ, φ ((selfAdjoint.expUnitary (θ • t₀) : Matrix n n ℂ) - 1) = Real.sin θ)
    {t ε₁ : ℝ} (ht : 0 < t) (htε : t < ε₁)
    (hB : 2 * (Fintype.card ι + 1) * 3 * (100 * t) < Real.pi)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (3 ^ 2 * ε₁) ≤ 1)
    (hnδ : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * 3 : ℕ) : ℝ) ^ 2 * ε₁) < 2)
    (hpos : 0 < 5 * Real.sin t - 4 * ε₁ - 430 * (Real.pi * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2 * (3 ^ 2 * ε₁) ^ 2) :
    ¬ (∀ k < 1, ∀ Φ : MixedField ι n 3 N 1 (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ →
      ∃ Φ₀ : MixedField ι n 3 N 1 (truncatedDomains Ω k),
        MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ₀ ∧
        ∀ U : LevelField ι n 3 N 1, mixedData (truncatedDomains Ω k) U = Φ₀ →
          mixedData (truncatedDomains Ω (k + 1)) U = Φ) := by
  intro h₁₁
  obtain ⟨a, ha, hacurl, haoff, hapl, haodd, hawin⟩ :=
    exists_preparationData (N := N) hμν ht.le hq2 hqN
  obtain ⟨b, hbflat, hbQ⟩ := exists_curl_eq_zero_torusBlockAverage (L := 3) (N := N) hμν a hq2
    (by omega) haoff hapl haodd
  have hΩ' := isDomainSequence_truncatedDomains hΩ (0 + 1)
  have h0' : truncatedDomains Ω (0 + 1) 0 = univ := by simp [truncatedDomains, h0]
  have h1' : truncatedDomains Ω (0 + 1) 1 =
      univ.filter fun x ↦ (x μ).val < 3 * q ∧ (x ν).val < 3 * q := by
    simp [truncatedDomains, h1]
  have hΩ'' := isDomainSequence_truncatedDomains hΩ 0
  have h0'' : truncatedDomains Ω 0 0 = univ := by simp [truncatedDomains, h0]
  have h1'' : truncatedDomains Ω 0 1 = ∅ := by simp [truncatedDomains]
  obtain ⟨Φ, hΦ₁, hΦ₀⟩ := exists_mixedField_expTracelessPart (Ω := truncatedDomains Ω (0 + 1))
    t₀ a b
  have hΦ7 : MixedCurvatureSmall (truncatedDomains Ω (0 + 1)) ε₁ Φ :=
    mixedCurvatureSmall_of_line hΩ' h0' ht₀ ht₁ a ha hB b Φ hΦ₁ hΦ₀
      (fun p _ ↦ (hacurl p).trans_lt htε) fun p hp ↦ by
        obtain ⟨hc, hQ⟩ := curl_eq_zero_and_eq_of_isMixedPlaquette_slab hΩ' hμν.ne h1' a hbflat
          hbQ hp
        exact ⟨by rw [hc, abs_zero]; exact ht.trans htε, hQ⟩
  obtain ⟨Φ₀, hΦ₀7, hfib⟩ := h₁₁ 0 Nat.zero_lt_one Φ hΦ7
  obtain ⟨U, hU, hUp⟩ := exists_mixedData_eq_of_eq_empty hΩ'' h0'' h1'' Φ₀ hΦ₀7
  have hfib' := hfib U hU
  have hUf : ∀ l : LatticeLink (ι → ZMod (3 * N)) ι,
      ¬((l.site μ).val < 3 * q ∧ (l.site ν).val < 3 * q) →
      ¬((l.target (Pi.single · 1) μ).val < 3 * q ∧ (l.target (Pi.single · 1) ν).val < 3 * q) →
        U l = Matrix.specialUnitaryGroup.expTracelessPart (a l • t₀) := by
    intro l hs ht'
    have hr : l ∈ retainedBonds 3 N 1 (truncatedDomains Ω (0 + 1)) (Fin.last 1) :=
      (mem_retainedBonds_last_iff hΩ' le_rfl l).2 ⟨Or.inl (by rw [h0']; exact mem_univ _),
        by rw [h1']; exact fun hm ↦ hs (mem_filter.1 hm).2,
        by rw [h1']; exact fun hm ↦ ht' (mem_filter.1 hm).2⟩
    rw [← hΦ₁ l hr, ← congrFun (congrFun hfib' (Fin.last 1)) ⟨l, hr⟩]
    change U l = finestAverage 3 N 1 U l
    exact (finestAverage_self_apply U l).symm
  have hUc : ∀ c : LatticeLink (ι → ZMod N) ι,
      ((c.site μ).val < q ∧ (c.site ν).val < q) ∨
        ((c.target (Pi.single · 1) μ).val < q ∧ (c.target (Pi.single · 1) ν).val < q) →
        torusSpecialUnitaryBlockAverageMap 3 N U c =
          Matrix.specialUnitaryGroup.expTracelessPart (b c • t₀) := by
    intro c hc
    have hr := (mem_retainedBonds_zero_iff hΩ' (i := 0) rfl c).2 (by
      rw [h1']
      rcases hc with h | h
      · exact Or.inl ((mem_image_towerIndex_slab_iff c.site).2 h)
      · exact Or.inr ((mem_image_towerIndex_slab_iff _).2 h))
    rw [← hΦ₀ c hr, ← congrFun (congrFun hfib' 0) ⟨c, hr⟩]
    change _ = finestAverage 3 N 0 U c
    have hself : finestAverage 3 N (0 + 1) U = U := finestAverage_self U
    refine Eq.trans ?_ (congrFun (finestAverage_succ (i := 0) le_rfl U) c).symm
    rw [hself]
    rfl
  have hUp' : ∀ p : LatticePlaquette (ι → ZMod (3 * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField (L := 3) (N := N) U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ ε₁ := by
    intro p
    have hmap : plaquetteHolonomy (Pi.single · 1) (toUnitaryField (L := 3) (N := N) U) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) := by
      simp [plaquetteHolonomy, squareHolonomy, toUnitaryField]
      rfl
    rw [hmap]
    exact (hUp p).le
  have hle := five_mul_sin_le_of_corner hμν (by omega) (by omega) hN ht₀ ht₁ φ hφ hφt a ha hB
    hawin b hbflat hbQ U (ht.trans htε).le hδ hnδ hUp' hUf hUc
  linarith

/-- **The negation of CMP 102b (11) in the form of the former T1 hypothesis `h₁₁`** (Divergences
E0-INTERFACE; research note rs31 §2): for `|ι| ≥ 2`, `|n| ≥ 2`, `M ≥ 1` and every `ϱ` there are
`t₁ > 0` and `N₀` such that for every `N ≥ N₀` and `0 < ε₁ < t₁` a one-step domain sequence `Ω`
(blocks of side `3`: `Ω_0` the torus, `Ω_1` the quadrant slab `x_μ, x_ν < 6 M`,
`isDomainSequence_slab`) violates the former T1 hypothesis `h₁₁`: there are data of depth `1` with
(7) at `ε₁` and no data of depth `0` with (7) at `ε₁` whose fibre lies in theirs
(`not_forall_exists_mixedCurvatureSmall_slab` at `t = 9 ε₁ / 10`). -/
theorem not_forall_exists_mixedCurvatureSmall_preparation (hι : 2 ≤ Fintype.card ι)
    (hn : 2 ≤ Fintype.card n) {M : ℕ} (hM : 0 < M) (ϱ : ℝ) :
    ∃ t₁ > 0, ∃ N₀ : ℕ, ∀ N [NeZero N], N₀ ≤ N → ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < t₁ →
      ∃ Ω : ℕ → Finset (ι → ZMod (towerSize 3 N 1)), IsDomainSequence 3 N 1 M ϱ Ω ∧
        ¬ (∀ k < 1, ∀ Φ : MixedField ι n 3 N 1 (truncatedDomains Ω (k + 1)),
          MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ →
          ∃ Φ₀ : MixedField ι n 3 N 1 (truncatedDomains Ω k),
            MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ₀ ∧
            ∀ U : LevelField ι n 3 N 1, mixedData (truncatedDomains Ω k) U = Φ₀ →
              mixedData (truncatedDomains Ω (k + 1)) U = Φ) := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card n)
  obtain ⟨α, β, hαβ⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨μ, ν, hμν⟩ : ∃ μ ν : ι, μ < ν := by
    rcases lt_or_gt_of_ne hαβ with h | h
    · exact ⟨α, β, h⟩
    · exact ⟨β, α, h⟩
  obtain ⟨t₀, ht₀, ht₁, φ, hφ, hφt⟩ :=
    Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one hij
  set κ : ℝ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκ
  set C : ℝ := 34830 * κ ^ 2 + 378 * κ + Fintype.card n * (6 * (Fintype.card ι + 1)) ^ 2 +
    540 * (Fintype.card ι + 1) + 2 with hC
  have hκ0 : 0 ≤ κ := by positivity
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hC2 : 2 ≤ C := by
    have : 0 ≤ (Fintype.card n : ℝ) * (6 * (Fintype.card ι + 1)) ^ 2 := by positivity
    nlinarith [sq_nonneg κ]
  refine ⟨1 / (2 * C), by positivity, 2 * M + 4 * Fintype.card ι + 8,
    fun N _ hN ε₁ hε₁ hε₁t ↦ ⟨_, isDomainSequence_slab μ ν 2, ?_⟩⟩
  have hCε : C * ε₁ < 1 / 2 := by
    rw [lt_div_iff₀ (by linarith)] at hε₁t
    linarith
  have hle (X : ℝ) (hX : X ≤ C) : X * ε₁ ≤ C * ε₁ := mul_le_mul_of_nonneg_right hX hε₁.le
  have hsq : 0 ≤ 34830 * κ ^ 2 := by positivity
  have hnd : 0 ≤ (Fintype.card n : ℝ) * (6 * (Fintype.card ι + 1)) ^ 2 := by positivity
  have hε14 : ε₁ ≤ 1 / 4 := by nlinarith
  refine not_forall_exists_mixedCurvatureSmall_slab (isDomainSequence_slab (ϱ := ϱ) μ ν 2)
    (by simp) hμν
    (q := M * 2) (by simp) (by omega) (by omega) (by omega) ht₀ ht₁ φ hφ hφt
    (t := 9 * ε₁ / 10) (by positivity) (by linarith) ?_ ?_ ?_ ?_
  · have h1 := hle (540 * (Fintype.card ι + 1)) (by nlinarith)
    nlinarith [Real.pi_gt_three]
  · have h1 := hle (378 * κ) (by nlinarith)
    nlinarith
  · have h1 := hle ((Fintype.card n : ℝ) * (6 * (Fintype.card ι + 1)) ^ 2) (by nlinarith)
    push_cast
    nlinarith
  · have hs := Real.sin_gt_sub_cube (x := 9 * ε₁ / 10) (by positivity)
    have h1 := hle (34830 * κ ^ 2 + 1) (by nlinarith)
    have hA : 0 < 1 / 2 - ε₁ - 34830 * κ ^ 2 * ε₁ := by nlinarith
    nlinarith [mul_pos hε₁ hA, mul_nonneg (sq_nonneg ε₁) (by linarith : (0 : ℝ) ≤ 1 - ε₁)]

end Counterexample

end LatticeGauge
