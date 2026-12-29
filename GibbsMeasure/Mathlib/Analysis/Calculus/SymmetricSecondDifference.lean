/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Symmetric second differences along punctured filters

For `P : ℝ → ℝ` the **symmetric second difference quotient** at `0` is
`D_s P = (P s + P (-s) - 2 P 0) / (2 s²)`. Its limit along a filter `𝓝[S] 0` (for instance along
the fluxes at which a magnetic family is quantized) is the coefficient of `s²` of `P`; where
`𝓝[S] 0 = ⊥` every limit statement is empty and no coefficient is determined, so the coefficient
identities below carry the nontriviality of the source filter.

* `map_const_mul_nhdsWithin_preimage`, `nhdsWithin_preimage_const_mul_neBot_iff`: `σ ↦ a σ`,
  `a ≠ 0`, maps `𝓝[(a * ·)⁻¹' S] 0` onto `𝓝[S] 0`; the two are nontrivial together;
* `tendsto_secondDiff_comp_const_mul_iff`, `limUnder_secondDiff_comp_const_mul`: **the coefficient
  of `s²` scales with the square of the variable**: `D_σ (P (a ·)) = a² D_{a σ} P`, so
  `D_σ (P (a ·)) → a² b` along `𝓝[(a * ·)⁻¹' S] 0` iff `D_s P → b` along `𝓝[S] 0` (the
  reparametrization lemma);
* `limUnder_secondDiff_eq_of_tendsto`, `eq_of_tendsto_secondDiff`: **the coefficient of `s²` of a
  pointwise limit is determined by the approximating family**: if `a s → P s` along nontrivial
  filters `G s` for `|s| ≤ r` and `c D_s P → B` along a nontrivial `𝓝[E] 0`, `E` symmetric, then `B`
  is the limit of `c D_s` of the limits of `a s`; two such `(P, r, B)` have the same `B`
  (independence of the presentation).
-/

@[expose] public section

open Filter Topology

/-- **Scaling the variable maps the punctured filters onto each other**: for `a ≠ 0`,
`σ ↦ a σ` maps `𝓝[(a * ·)⁻¹' S] 0` onto `𝓝[S] 0` (a homeomorphism fixing `0`). -/
theorem map_const_mul_nhdsWithin_preimage {a : ℝ} (ha : a ≠ 0) (S : Set ℝ) :
    map (a * ·) (𝓝[(a * ·) ⁻¹' S] (0 : ℝ)) = 𝓝[S] 0 := by
  have h := (Homeomorph.mulLeft₀ a ha).isOpenEmbedding.map_nhdsWithin_preimage_eq S 0
  simp only [Homeomorph.coe_mulLeft₀, mul_zero] at h
  exact h

/-- The filters `𝓝[(a * ·)⁻¹' S] 0` and `𝓝[S] 0`, `a ≠ 0`, are nontrivial together. -/
theorem nhdsWithin_preimage_const_mul_neBot_iff {a : ℝ} (ha : a ≠ 0) (S : Set ℝ) :
    (𝓝[(a * ·) ⁻¹' S] (0 : ℝ)).NeBot ↔ (𝓝[S] (0 : ℝ)).NeBot := by
  rw [← map_const_mul_nhdsWithin_preimage ha S, map_neBot_iff]

/-- **The symmetric second difference quotient of `P (a ·)`** is `a²` times that of `P` at `a σ`,
for `a ≠ 0` and every `σ` (both sides vanish at `σ = 0`). -/
theorem secondDiff_comp_const_mul (P : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (σ : ℝ) :
    (P (a * σ) + P (-(a * σ)) - 2 * P 0) / (2 * σ ^ 2) =
      a ^ 2 * ((P (a * σ) + P (-(a * σ)) - 2 * P 0) / (2 * (a * σ) ^ 2)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · field_simp

/-- **The coefficient of `s²` scales with the square of the variable** (the
reparametrization lemma): for `a ≠ 0`, `D_σ (P (a ·)) → a² b` along `𝓝[(a * ·)⁻¹' S] 0` iff
`D_s P → b` along `𝓝[S] 0`, `D_s P = (P s + P (-s) - 2 P 0) / (2 s²)`. -/
theorem tendsto_secondDiff_comp_const_mul_iff {P : ℝ → ℝ} {S : Set ℝ} {a b : ℝ} (ha : a ≠ 0) :
    Tendsto (fun σ ↦ (P (a * σ) + P (-(a * σ)) - 2 * P 0) / (2 * σ ^ 2))
        (𝓝[(a * ·) ⁻¹' S] 0) (𝓝 (a ^ 2 * b)) ↔
      Tendsto (fun s ↦ (P s + P (-s) - 2 * P 0) / (2 * s ^ 2)) (𝓝[S] 0) (𝓝 b) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have e : (fun σ ↦ (P (a * σ) + P (-(a * σ)) - 2 * P 0) / (2 * σ ^ 2)) =
      (fun s ↦ a ^ 2 * ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2))) ∘ (a * ·) :=
    funext fun σ ↦ secondDiff_comp_const_mul P ha σ
  rw [e, ← tendsto_map'_iff, map_const_mul_nhdsWithin_preimage ha S]
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul (a ^ 2)⟩
  have h' := h.const_mul (a ^ 2)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ ha2, one_mul] at h'
  exact h'

/-- **The coefficient of `s²` as a limit scales with the square of the variable**: along a
nontrivial `𝓝[S] 0` on which `D_s P` converges, the limit of `D_σ (P (a ·))` along
`𝓝[(a * ·)⁻¹' S] 0` is `a²` times that of `D_s P`, `a ≠ 0`. -/
theorem limUnder_secondDiff_comp_const_mul {P : ℝ → ℝ} {S : Set ℝ} {a b : ℝ} (ha : a ≠ 0)
    [(𝓝[S] (0 : ℝ)).NeBot]
    (h : Tendsto (fun s ↦ (P s + P (-s) - 2 * P 0) / (2 * s ^ 2)) (𝓝[S] 0) (𝓝 b)) :
    limUnder (𝓝[(a * ·) ⁻¹' S] 0)
        (fun σ ↦ (P (a * σ) + P (-(a * σ)) - 2 * P 0) / (2 * σ ^ 2)) =
      a ^ 2 * limUnder (𝓝[S] 0) (fun s ↦ (P s + P (-s) - 2 * P 0) / (2 * s ^ 2)) := by
  have : (𝓝[(a * ·) ⁻¹' S] (0 : ℝ)).NeBot :=
    (nhdsWithin_preimage_const_mul_neBot_iff ha S).2 ‹_›
  rw [((tendsto_secondDiff_comp_const_mul_iff ha).2 h).limUnder_eq, h.limUnder_eq]

/-- **The coefficient of `s²` of a pointwise limit is determined by the approximating family**:
let `a s → P s` along nontrivial filters `G s` for `|s| ≤ r`, `r > 0`, at the `s` of a
symmetric set `E` and at `0`, and let `c D_s P → B` along a nontrivial `𝓝[E] 0`. Then `B` is the
limit along `𝓝[E] 0` of `c D_s` of the limits `limUnder (G s) (a s)`: an expression in the family
`a` and the filters alone, in which neither `P` nor `r` occurs. -/
theorem limUnder_secondDiff_eq_of_tendsto {β : Type*} {a : ℝ → β → ℝ} {G : ℝ → Filter β}
    {E : Set ℝ} (hG : ∀ s ∈ E, (G s).NeBot) (hG0 : (G 0).NeBot) (hE : ∀ s ∈ E, -s ∈ E)
    (hE0 : (𝓝[E] (0 : ℝ)).NeBot) {P : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hP : ∀ s, |s| ≤ r → Tendsto (a s) (G s) (𝓝 (P s))) {c B : ℝ}
    (hB : Tendsto (fun s ↦ c * ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2))) (𝓝[E] 0) (𝓝 B)) :
    B = limUnder (𝓝[E] 0) (fun s ↦ c * ((limUnder (G s) (a s) + limUnder (G (-s)) (a (-s)) -
      2 * limUnder (G 0) (a 0)) / (2 * s ^ 2))) := by
  have := hG0
  have := hE0
  have hev : ∀ᶠ s in 𝓝[E] (0 : ℝ), c * ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2)) =
      c * ((limUnder (G s) (a s) + limUnder (G (-s)) (a (-s)) - 2 * limUnder (G 0) (a 0)) /
        (2 * s ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hr)] with s hs hsb
    have hs' : |s| ≤ r := by simpa [Real.dist_eq] using hsb
    have : (G s).NeBot := hG s hs
    have : (G (-s)).NeBot := hG (-s) (hE s hs)
    rw [(hP s hs').limUnder_eq, (hP (-s) (by rwa [abs_neg])).limUnder_eq,
      (hP 0 (by simpa using hr.le)).limUnder_eq]
  exact ((hB.congr' hev).limUnder_eq).symm

/-- **Two presentations of the coefficient of `s²` of the same limit agree**:
if `a s → P s` (`|s| ≤ r`) and `a s → P' s` (`|s| ≤ r'`) along the same nontrivial
filters `G s`, and `c D_s P → B`, `c D_s P' → B'` along a nontrivial `𝓝[E] 0`, `E` symmetric, then
`B = B'` (`limUnder_secondDiff_eq_of_tendsto`). -/
theorem eq_of_tendsto_secondDiff {β : Type*} {a : ℝ → β → ℝ} {G : ℝ → Filter β}
    {E : Set ℝ} (hG : ∀ s ∈ E, (G s).NeBot) (hG0 : (G 0).NeBot) (hE : ∀ s ∈ E, -s ∈ E)
    (hE0 : (𝓝[E] (0 : ℝ)).NeBot) {P P' : ℝ → ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hP : ∀ s, |s| ≤ r → Tendsto (a s) (G s) (𝓝 (P s)))
    (hP' : ∀ s, |s| ≤ r' → Tendsto (a s) (G s) (𝓝 (P' s))) {c B B' : ℝ}
    (hB : Tendsto (fun s ↦ c * ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2))) (𝓝[E] 0) (𝓝 B))
    (hB' : Tendsto (fun s ↦ c * ((P' s + P' (-s) - 2 * P' 0) / (2 * s ^ 2))) (𝓝[E] 0)
      (𝓝 B')) : B = B' :=
  (limUnder_secondDiff_eq_of_tendsto hG hG0 hE hE0 hr hP hB).trans
    (limUnder_secondDiff_eq_of_tendsto hG hG0 hE hE0 hr' hP' hB').symm

/-! ### Axiom guards -/

/-- info: 'map_const_mul_nhdsWithin_preimage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_const_mul_nhdsWithin_preimage

/-- info: 'nhdsWithin_preimage_const_mul_neBot_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nhdsWithin_preimage_const_mul_neBot_iff

/-- info: 'secondDiff_comp_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondDiff_comp_const_mul

/-- info: 'tendsto_secondDiff_comp_const_mul_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_secondDiff_comp_const_mul_iff

/-- info: 'limUnder_secondDiff_comp_const_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms limUnder_secondDiff_comp_const_mul

/-- info: 'limUnder_secondDiff_eq_of_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms limUnder_secondDiff_eq_of_tendsto

/-- info: 'eq_of_tendsto_secondDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_tendsto_secondDiff
