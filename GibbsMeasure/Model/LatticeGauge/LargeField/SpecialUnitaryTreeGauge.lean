/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.CombGauge
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitary
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# The axial (tree) gauge of a special unitary field with small plaquettes

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, proof of
Proposition 1, (45)–(46): in the axial gauge `V₀ = V^{v₀}` from a site `y` (the transport along
every axial word from `y` is `1`), a configuration whose plaquettes are within `α₀` of `1` on a
region has its links there within `|x - y|₁ α₀` of `1`, hence `V₀ = e^{i A}` with `A` small. Here
for `SU(n)`, every `n` and every dimension, with the generator a TRACELESS HERMITIAN field on every
link — the form in which the special unitary configurations `exp (i Z)` of the carrier
(`specialUnitaryField`) are read. Two regions: the ball of radius `R` about `y` (the axial gauge
`baseAxial` of `AveragePlaquette.lean`) and an integer box (the comb gauge `combGauge` of
`LargeField/CombGauge.lean`, any order of the directions); Bałaban's `Δ(p')` of (46), the four
blocks of a coarse plaquette, is a box.

## Main results

* `exists_specialUnitaryField_eq_of_norm_sub_one_le`: a special unitary field whose links on some
  set are within `η < 2 / n` of `1` is `exp (i Z)` there, `Z` traceless Hermitian on every link,
  `‖Z‖ ≤ π / 2 · η` (the intrinsic argument `Unitary.argSelfAdjoint`, traceless by
  `Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`).
* `map_baseAxial`: a group homomorphism commutes with the axial gauge.
* `exists_specialUnitaryField_eq_baseAxial`: **the axial gauge on a ball** — plaquettes within
  `R + 1` of `y` within `δ` of `1`, `R δ < 2 / n`: the axial gauge from `y` is `exp (i Z)` on the
  links within `R` of `y`, `‖Z‖ ≤ π / 2 · R δ` (Bałaban: `|A_b| < 2 |b₋ - y| α₀`).
* `exists_specialUnitaryField_eq_gaugeTransform_combGauge`: **the comb gauge on a box** — the
  plaquettes of an integer box within `ϖ` of `1`, every point of the box within `s` of `y` in each
  coordinate, `(d - 1) s ϖ < 2 / n`: the comb gauge from `y` is `exp (i Z)` on the links of the
  box, `‖Z‖ ≤ π / 2 · (d - 1) s ϖ`.
* `exists_specialUnitaryField_eq_baseAxial_of_norm_le` (witness): every special unitary field
  `exp (i Z₀)` with `‖Z₀‖ ≤ θ` satisfies the hypotheses of the ball form with `δ = 4 θ`.

The gauge freedom of the print is the full gauge group (`v₀(y)` is free); the carrier fixes
`v₀(y) = 1`. Plaquette norms are gauge invariant (`norm_plaquetteHolonomy_gaugeTransform_sub_one`),
so the hypotheses on `U` are hypotheses on the gauge transformed field.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A special unitary field near `1` on a set is `exp (i Z)` there**: if `0 ≤ η < 2 / n`, there
is a traceless Hermitian field `Z` (on every link), `‖Z‖ ≤ π / 2 · η`, with `exp (i Z(l)) = V(l)`
at every link `l` where `‖V(l) - 1‖ ≤ η`; `Z(l)` is the intrinsic argument of `V(l)` there and
`0` elsewhere. -/
theorem exists_specialUnitaryField_eq_of_norm_sub_one_le {Y : Type*}
    (V : Y → Matrix.specialUnitaryGroup n ℂ) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < 2 / Fintype.card n) :
    ∃ (Z : Y → Matrix n n ℂ) (hZ : fieldStar Z = Z) (ht : Z ∈ tracelessFields n Y),
      (∀ l, ‖Z l‖ ≤ Real.pi / 2 * η) ∧
        ∀ l, ‖(V l : Matrix n n ℂ) - 1‖ ≤ η → specialUnitaryField Z hZ ht l = V l := by
  classical
  have h2 : η < 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
    · rw [h, Nat.cast_zero, div_zero] at hη
      linarith
    · have h1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast h
      have : 2 / (Fintype.card n : ℝ) ≤ 2 := div_le_self (by norm_num) h1
      linarith
  set u : Y → unitary (Matrix n n ℂ) := fun l ↦ Matrix.specialUnitaryGroup.toUnitary (V l)
    with hu
  set Z : Y → Matrix n n ℂ := fun l ↦
    if ‖(V l : Matrix n n ℂ) - 1‖ ≤ η then (Unitary.argSelfAdjoint (u l) : Matrix n n ℂ) else 0
    with hZdef
  have hZ : fieldStar Z = Z := by
    funext l
    rw [fieldStar_apply]
    by_cases h : ‖(V l : Matrix n n ℂ) - 1‖ ≤ η
    · simp only [hZdef, h, ↓reduceIte]
      exact selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint (u l)).2
    · simp only [hZdef, h, ↓reduceIte, star_zero]
  have ht : Z ∈ tracelessFields n Y := mem_tracelessFields.2 fun l ↦ by
    by_cases h : ‖(V l : Matrix n n ℂ) - 1‖ ≤ η
    · simp only [hZdef, h, ↓reduceIte]
      exact Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt (V l).2 (h.trans_lt hη)
    · simp only [hZdef, h, ↓reduceIte, Matrix.trace_zero]
  refine ⟨Z, hZ, ht, fun l ↦ ?_, fun l h ↦ ?_⟩
  · by_cases h : ‖(V l : Matrix n n ℂ) - 1‖ ≤ η
    · simp only [hZdef, h, ↓reduceIte]
      exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (u l)).trans
        (mul_le_mul_of_nonneg_left h (by positivity))
    · simp only [hZdef, h, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity) hη0
  · refine Subtype.ext ?_
    rw [coe_specialUnitaryField]
    simp only [hZdef, h, ↓reduceIte]
    exact exp_I_smul_argSelfAdjoint (u := u l) (h.trans_lt h2)

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

omit [NeZero M] in
/-- **A group homomorphism commutes with the axial gauge from a site.** -/
theorem map_baseAxial {G H F : Type*} [Group G] [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (φ : F) (U : LatticeLink (ι → ZMod M) ι → G) (y : ι → ZMod M) (l : LatticeLink (ι → ZMod M) ι) :
    φ (baseAxial U y l) = baseAxial (φ ∘ U) y l := by
  simp only [baseAxial, baseFrame, gaugeTransform_apply, map_mul, map_inv, map_pathHolonomy,
    Function.comp_apply]

omit [Fintype ι] in
/-- The plaquettes of a special unitary field read in `U(n)`. -/
theorem coe_plaquetteHolonomy_comp_toUnitary {X : Type*} [AddCommGroup X] (e : ι → X)
    (U : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ) (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (Matrix.specialUnitaryGroup.toUnitary ∘ U) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((plaquetteHolonomy e U p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  have h : Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy e U p) =
      plaquetteHolonomy e (Matrix.specialUnitaryGroup.toUnitary ∘ U) p := by
    simp [plaquetteHolonomy, squareHolonomy]
  rw [← h, Matrix.specialUnitaryGroup.coe_toUnitary]

/-- **The axial gauge of a special unitary field on a ball** (T. Bałaban, CMP 98 (1985), 17, proof
of Proposition 1, before (46): `|V₀,b - 1| < |b₋ - y| α₀`, `V₀,b = e^{i A_b}`): if the plaquettes
within `R + 1` of `y` are within `δ` of `1`, the torus has side `M ≥ 2 (R + 1)` and
`R δ < 2 / n`, the axial gauge from `y` is `exp (i Z)` on every link within `R` of `y`, for a
traceless Hermitian field `Z` with `‖Z‖ ≤ π / 2 · R δ` on every link. -/
theorem exists_specialUnitaryField_eq_baseAxial
    (U : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (y : ι → ZMod M) {R : ℕ} (hRM : 2 * (R + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ R + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hR : R * δ < 2 / Fintype.card n) :
    ∃ (Z : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (ht : Z ∈ tracelessFields n _), (∀ l, ‖Z l‖ ≤ Real.pi / 2 * (R * δ)) ∧
        ∀ l : LatticeLink (ι → ZMod M) ι, torusDist l.site y ≤ R →
          specialUnitaryField Z hZ ht l = baseAxial U y l := by
  obtain ⟨Z, hZ, ht, hn, he⟩ := exists_specialUnitaryField_eq_of_norm_sub_one_le
    (baseAxial U y) (mul_nonneg (Nat.cast_nonneg R) hδ) hR
  refine ⟨Z, hZ, ht, hn, fun l hl ↦ he l ?_⟩
  have h := norm_baseAxial_sub_one_le_of_le (U := Matrix.specialUnitaryGroup.toUnitary ∘ U) hδ y
    hRM (fun p hp' ↦ by rw [coe_plaquetteHolonomy_comp_toUnitary]; exact hp p hp') l hl
  rwa [← map_baseAxial, Matrix.specialUnitaryGroup.coe_toUnitary] at h

/-- **The comb gauge of a special unitary field on a box** (T. Bałaban, CMP 98 (1985), 17, proof
of Proposition 1 on `Δ(p')` of (46); YM3_main Lemma I-10-51 at every dimension and every `n`): if
the plaquettes of the integer box `[a, b]` (read on the torus `(ℤ/K)^ι`) are within `ϖ` of `1`,
`y` lies in the box, every point of the box is within `s` of `y` in each coordinate,
`2 (b - y), 2 (y - a) < K` and `(d - 1) s ϖ < 2 / n`, then for every order `o` of the directions
the comb gauge from `y` is `exp (i Z)` on every link of the box, for a traceless Hermitian field `Z`
with `‖Z‖ ≤ π / 2 · (d - 1) s ϖ` on every link. -/
theorem exists_specialUnitaryField_eq_gaugeTransform_combGauge {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {K : ℕ} [NeZero K]
    {U : LatticeLink (ι → ZMod K) ι → Matrix.specialUnitaryGroup n ℂ} {a b : ι → ℤ} {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ϖ)
    {y : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    {s : ℕ} (hs : ∀ μ, b μ - y μ ≤ s ∧ y μ - a μ ≤ s)
    (hsϖ : ((Fintype.card ι - 1 : ℕ) : ℝ) * s * ϖ < 2 / Fintype.card n) :
    ∃ (Z : LatticeLink (ι → ZMod K) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (ht : Z ∈ tracelessFields n _),
      (∀ l, ‖Z l‖ ≤ Real.pi / 2 * (((Fintype.card ι - 1 : ℕ) : ℝ) * s * ϖ)) ∧
        ∀ (m : ι → ℤ) (ν : ι), m ∈ integerBox a b → m + Pi.single ν 1 ∈ integerBox a b →
          specialUnitaryField Z hZ ht ⟨ZMod.torusCast K m, ν⟩ =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (combGauge o (ZMod.torusCast K y) U) U ⟨ZMod.torusCast K m, ν⟩ := by
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (combGauge o (ZMod.torusCast K y) U) U with hV
  obtain ⟨Z, hZ, ht, hn, he⟩ := exists_specialUnitaryField_eq_of_norm_sub_one_le V
    (mul_nonneg (by positivity) hϖ) hsϖ
  refine ⟨Z, hZ, ht, hn, fun m ν hm hm' ↦ he _ ?_⟩
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (ho' ν)
  have hmap : Matrix.specialUnitaryGroup.toUnitary (V ⟨ZMod.torusCast K m, ν⟩) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge (o₁ ++ ν :: o₂) (ZMod.torusCast K y)
          (Matrix.specialUnitaryGroup.toUnitary ∘ U)) (Matrix.specialUnitaryGroup.toUnitary ∘ U)
          ⟨ZMod.torusCast K m, ν⟩ := by
    simp only [hV, combGauge, gaugeTransform_apply, map_mul, map_inv, map_pathHolonomy,
      Function.comp_apply]
  have h := norm_gaugeTransform_combGauge_sub_one_le ho ho'
    (W := Matrix.specialUnitaryGroup.toUnitary ∘ U)
    (fun p hp hp' ↦ by rw [coe_plaquetteHolonomy_comp_toUnitary]; exact hW p hp hp') hy hK hm hm'
  rw [← hmap, Matrix.specialUnitaryGroup.coe_toUnitary] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hϖ)
  have hlen : (o₁ ++ ν :: o₂).length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup ho]
    congr 1
    ext μ
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact ho' μ
  have h₂ : o₂.length ≤ Fintype.card ι - 1 := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hsum : (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum ≤ (Fintype.card ι - 1) * s := by
    calc (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum
        ≤ (o₂.map fun μ ↦ (m μ - y μ).natAbs).length • s :=
          List.sum_le_length_nsmul _ _ fun k hk ↦ by
            obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hk
            have := hm μ
            have := hs μ
            omega
      _ ≤ (Fintype.card ι - 1) * s := by
          rw [List.length_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ h₂
  exact_mod_cast hsum

/-- **Witness of the ball form**: every special unitary field `exp (i Z₀)`, `Z₀` traceless
Hermitian with `‖Z₀‖ ≤ θ` on every link, has every plaquette within `4 θ` of `1`; so if
`0 ≤ θ`, `4 R θ < 2 / n` and `M ≥ 2 (R + 1)`, its axial gauge from any site `y` is `exp (i Z)`
on the links within `R` of `y`, with `Z` traceless Hermitian and `‖Z‖ ≤ π / 2 · 4 R θ`. -/
theorem exists_specialUnitaryField_eq_baseAxial_of_norm_le
    (Z₀ : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) (hZ₀ : fieldStar Z₀ = Z₀)
    (ht₀ : Z₀ ∈ tracelessFields n _) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : ∀ l, ‖Z₀ l‖ ≤ θ)
    (y : ι → ZMod M) {R : ℕ}
    (hRM : 2 * (R + 1) ≤ M) (hR : R * (4 * θ) < 2 / Fintype.card n) :
    ∃ (Z : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (ht : Z ∈ tracelessFields n _), (∀ l, ‖Z l‖ ≤ Real.pi / 2 * (R * (4 * θ))) ∧
        ∀ l : LatticeLink (ι → ZMod M) ι, torusDist l.site y ≤ R →
          specialUnitaryField Z hZ ht l = baseAxial (specialUnitaryField Z₀ hZ₀ ht₀) y l := by
  refine exists_specialUnitaryField_eq_baseAxial _ (mul_nonneg (by norm_num) hθ0) y hRM
    (fun p _ ↦ ?_) hR
  rw [← coe_plaquetteHolonomy_comp_toUnitary, plaquetteHolonomy_eq_pathHolonomy]
  have h := norm_pathHolonomy_sub_one_le (e := (Pi.single · 1))
    (U := Matrix.specialUnitaryGroup.toUnitary ∘ specialUnitaryField Z₀ hZ₀ ht₀) (η := θ)
    (x := p.site) (w := plaquetteWord p) fun l _ ↦ by
      have hs : star (Z₀ l) = Z₀ l := by
        have := congrFun hZ₀ l
        rwa [fieldStar_apply] at this
      have hsa : Z₀ l ∈ selfAdjoint (Matrix n n ℂ) := selfAdjoint.mem_iff.2 hs
      have h1 := Unitary.norm_expUnitary_sub_one_le (⟨Z₀ l, hsa⟩ : selfAdjoint (Matrix n n ℂ))
      rw [selfAdjoint.expUnitary_coe] at h1
      have h2 : ‖(⟨Z₀ l, hsa⟩ : selfAdjoint (Matrix n n ℂ))‖ = ‖Z₀ l‖ := rfl
      exact h1.trans (h2.trans_le (hθ l))
  have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rwa [hlen] at h

end LatticeGauge
