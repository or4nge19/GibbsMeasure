/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassContinuity

/-!
# The links of the averages of a member of `IsBlockAverage` near a block

T. Bałaban writes his block averages as an exponential times the straight transport of the coarse
bond: `Ū(c) = exp [i ∑ L^{-d} (1/i) log U(Γ_{c,x}) U(c)^{-1}] U(c)` (CMP 98 (1985), 17, (43),
p. 24) and `Ū(c) = exp [i ∑ …] U(c)` for the symmetrised average (CMP 109 (1987), 249, (0.12),
p. 254), and bounds the plaquettes of the averages (CMP 98 Propositions 1–2, (51)–(54), p. 26).
The carrier localises those propositions to a block for the double-contour average of unitary
fields (`TowerLevelBound`): the links of the levels inside a small block are near `1`
(`norm_levelFieldN_sub_one_le_of_near`). This file proves the same for every member `𝓐` of
`LatticeGauge.IsBlockAverage` (a variable), every dimension and every `n`. No numbered statement
of the print is a link bound; the statements below are the carrier's.

* `combGauge_torusBlockCenter_add_single`: the comb gauge from a block centre is, at the centre
  of the next block along `μ`, the straight transport of `L` steps (in every order of the
  directions: the two centres differ along `μ` only).
* `IsBlockAverage.exists_eq_exp_of_doubleBlockLinks`: near the flat field on the double block of
  a coarse link the average is `exp (i g)` with `‖g‖ ≤ C ρ`
  (`IsBlockAverage.exists_uniform_bound` at the intrinsic chart of the field).
* `IsBlockAverage.exists_eq_exp_mul_pathHolonomy_of_near`: **the form of CMP 98 (43) for a
  member.** If the fine plaquettes within `2 (d + 1) L` of the centre of the block of `c.site`
  are within `δ ≤ δ₀` of `1`, the average on `c` is `exp (i g)` times the straight transport,
  `‖g‖ ≤ C δ` (the comb gauge of CMP 98 (45)–(46) on the double block, covariance, and the comb
  gauge at the two centres).
* `IsBlockAverage.exists_norm_sub_one_le_of_near`: **the one-step link bound**
  `‖𝓐 U (c) - 1‖ ≤ C δ + L b`, `b` a bound of the `L` links of the straight transport; the
  coefficient of `b` is exactly `L` (the form of `norm_torusBlockAverageMap_sub_one_le_of_near`).
* `norm_finestAverage_sub_one_le_of_towerIndex_eq`: the tower induction for links, for ANY
  one-step maps with the one-step link bound from a level on (a lemma about a variable family;
  the form of `norm_levelFieldN_sub_one_le_of_towerIndex_eq`).
* `torusDist_le_of_towerIndex_mem_corners_of_near`: a finest plaquette over the corners of a
  plaquette of level `i + 1` near the centre of a block of level `i` inside the block of level
  `K - j` of `c` is within `4 (d + 1) L^j` of `c`.
* `IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near`: **the links of the levels inside
  a small block, for a member** (the form of `norm_levelFieldN_sub_one_le_of_near`): constants
  `c₀, c₁ ≥ 0` chosen before the base torus, the depth, the field, the site and the scale.
* `IsBlockAverage.exists_norm_finestAverage_specialUnitaryField_sub_one_le_of_near`: the link
  statement at the small fields `exp (i Z₀)`, at constants of its own, with the regime
  `c₀ L^{2j} 4 θ ≤ 1` as a hypothesis.
* `IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near_and_witness`: ONE pair `c₀, c₁`
  carrying the link statement and, at the same `c₀`, for every scale `j` a `θ > 0` in the regime
  `c₀ L^{2j} 4 θ ≤ 1` such that every field `exp (i Z₀)` with `‖Z₀‖ ≤ θ` meets the plaquette and
  link premises at `a = 4 θ`.

**Constants.** `C`, `δ₀`, `c₀`, `c₁` depend on `d`, `n`, `L` and on the member (they come from
the germ of the field `analytic` on one torus of side `max M₀ 3` and from the constants of
(54) at the member); the radius `4 (d + 1) L^j` is explicit. The print's constants depend on `d`
(and `L`); constants uniform over the members are not proved here (for the extended block
average, uniform in `ω`: OWED, lgt `docs/ym/Divergences.md`, the row of CMP 109 p. 254).

**The guard.** Every step used is onto a torus of side at least `M₀` and at least `3`. The
statements on the levels read only levels `i > K - j ≥ 0`, so the guards are on the level `1`
(`M₀ ≤ L N`, `3 ≤ L N`) and the step onto the level `0` is never applied: on a tower over
`N = 2` with `L ≥ 2` nothing is asked of the level `0`. A bound for the links of the level `0`
itself would need the one-step link bound on the coarsest torus (side `N ≥ max M₀ 3`).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The comb gauge from a block centre at the centre of the next block** along `μ` is the
straight transport of `L` steps along `μ`, in every order `o` of the directions that contains
`μ`: the two centres differ along `μ` only, so the comb between them has one tooth. On a torus of
at least three blocks per direction (the displacement `L` is the representative of least absolute
value). -/
theorem combGauge_torusBlockCenter_add_single {ι : Type*} [LinearOrder ι] {G : Type*} [Group G]
    {o : List ι} (ho : o.Nodup) {L M : ℕ} [NeZero L] [NeZero M] (hM : 3 ≤ M) (z : ι → ZMod M)
    {μ : ι} (hμ : μ ∈ o) (W : LatticeLink (ι → ZMod (L * M)) ι → G) :
    combGauge o (torusBlockCenter L M z) W (torusBlockCenter L M (z + Pi.single μ 1)) =
      pathHolonomy (Pi.single · 1) W (torusBlockCenter L M z) (List.replicate L (μ, true)) := by
  have hL := NeZero.pos L
  have hLM : 2 * L < L * M :=
    calc 2 * L < L * 3 := by omega
      _ ≤ L * M := Nat.mul_le_mul_left L hM
  have hw : (fun ν ↦ ((torusBlockCenter L M (z + Pi.single μ 1)) ν -
      (torusBlockCenter L M z) ν).valMinAbs) = (Pi.single μ (L : ℤ) : ι → ℤ) := by
    funext ν
    rw [torusBlockCenter_add_single]
    simp only [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply]
    by_cases hν : ν = μ
    · subst hν
      rw [Pi.single_eq_same, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact ZMod.valMinAbs_natCast_of_le_half (by omega)
    · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν, smul_zero, ZMod.valMinAbs_zero]
  unfold combGauge
  rw [hw, axialWord_single ho hμ, Int.natAbs_natCast]
  simp

/-- **A member near the flat field on a double block** (the logarithm of the average): there are
`C ≥ 0` and `ρ₀ > 0`, chosen before the torus, the link and the field, such that on every torus of
side at least `M₀`, if every link of the double block of the coarse link `c` is within `ρ ≤ ρ₀` of
`1`, the average on `c` is `exp (i g)` with `‖g‖ ≤ C ρ`. From
`IsBlockAverage.exists_uniform_bound` at the intrinsic chart of the field on the double block
(`exists_specialUnitaryField_eq_of_norm_sub_one_le`); `C` is `π / 2` times its constant. The
constants depend on `d`, `n`, `L` and the member. -/
theorem IsBlockAverage.exists_eq_exp_of_doubleBlockLinks
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (c : LatticeLink (ι → ZMod M) ι) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
        (∀ l ∈ doubleBlockLinks L M c,
          ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ρ) →
        ∃ g : Matrix n n ℂ, ((𝓐 M W c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
          exp (Complex.I • g) ∧ ‖g‖ ≤ C * ρ := by
  obtain ⟨C₁, r, hC₁, hr, H⟩ := h𝓐.exists_uniform_bound
  have hπ := Real.pi_pos
  have hπ0 : Real.pi ≠ 0 := hπ.ne'
  refine ⟨Real.pi / 2 * C₁, min (1 / ((Fintype.card n : ℝ) + 1)) (r / Real.pi),
    mul_nonneg (by positivity) hC₁, lt_min (by positivity) (div_pos hr hπ),
    fun M _ hM W c ρ hρ0 hρ hW ↦ ?_⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨0, ?_, ?_⟩
    · ext i
      exact isEmptyElim i
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hC₁) hρ0
  have hk : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hρ1 : ρ ≤ 1 / ((Fintype.card n : ℝ) + 1) := hρ.trans (min_le_left _ _)
  have hρ2 : ρ ≤ r / Real.pi := hρ.trans (min_le_right _ _)
  have hρn : ρ < 2 / (Fintype.card n : ℝ) := by
    refine hρ1.trans_lt ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨Z, hZ, ht, hZn, hZe⟩ := exists_specialUnitaryField_eq_of_norm_sub_one_le W hρ0 hρn
  have hϖr : Real.pi / 2 * ρ < r := by
    have h1 : Real.pi / 2 * ρ ≤ Real.pi / 2 * (r / Real.pi) :=
      mul_le_mul_of_nonneg_left hρ2 (by positivity)
    have h2 : Real.pi / 2 * (r / Real.pi) = r / 2 := by field_simp
    linarith
  obtain ⟨g, hg, hgn⟩ := H M hM W c
    (fun v ν ↦ Z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩) (Real.pi / 2 * ρ)
    (mul_nonneg (by positivity) hρ0) hϖr fun v ν hv hv' ↦ by
      have hl := mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hv hv'
      refine ⟨?_, mem_tracelessFields.1 ht _, hZn _, ?_⟩
      · have h := congrFun hZ ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩
        rwa [fieldStar_apply] at h
      · exact (congrArg (fun u : Matrix.specialUnitaryGroup n ℂ ↦ (u : Matrix n n ℂ))
          (hZe _ (hW _ hl))).symm
  exact ⟨g, hg, hgn.trans_eq (by ring)⟩

/-- **The average of a member is `exp (i g)` times the straight transport** (the form of
T. Bałaban's averages, CMP 98 (1985), 17, (43), p. 24, and CMP 109 (1987), 249, (0.12), p. 254,
for every member, with a bound on `g`): there are `C ≥ 0` and `δ₀ > 0`, chosen before the torus,
the link and the field, such that on every coarse torus of side `M ≥ M₀`, `M ≥ 3`, if every fine
plaquette within `2 (d + 1) L` of the centre of the block of `c.site` is within `δ`,
`0 ≤ δ ≤ δ₀`, of `1`, then `𝓐 U (c) = exp (i g) · U(c)`, `U(c)` the transport along the `L`
links from the centre of the block of `c.site` in the direction of `c`, with `‖g‖ ≤ C δ`. Proof:
the comb gauge `u` from the centre (CMP 98 (45)–(46), p. 24–25) puts the double block of `c` within
`2 (d - 1) L δ` of `1` (`norm_gaugeTransform_combGauge_sub_one_le_of_mem_doubleBlockLinks`), so the
average of the gauged field is `exp (i g)` (`IsBlockAverage.exists_eq_exp_of_doubleBlockLinks`);
by covariance `𝓐 U (c) = u(c₋)⁻¹ 𝓐 (U^u) (c) u(c₊)`, and `u(c₋) = 1`, `u(c₊) = U(c)`
(`combGauge_torusBlockCenter_add_single`). The constants depend on `d`, `n`, `L` and the member. -/
theorem IsBlockAverage.exists_eq_exp_mul_pathHolonomy_of_near
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 3 ≤ M →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (c : LatticeLink (ι → ZMod M) ι) (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          torusDist p.site (torusBlockCenter L M c.site) ≤
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) →
        ∃ g : Matrix n n ℂ, ((𝓐 M U c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
          exp (Complex.I • g) * ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
            (List.replicate L (c.dir, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) ∧
          ‖g‖ ≤ C * δ := by
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := h𝓐.exists_eq_exp_of_doubleBlockLinks
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  refine ⟨C * k, ρ₀ / (k + 1), mul_nonneg hC hk0, div_pos hρ₀ (by linarith),
    fun M _ hM hM3 U c δ hδ0 hδ hp ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ,
      u = combGauge Finset.univ.toList (torusBlockCenter L M c.site) U := ⟨_, rfl⟩
  have hdom : ∀ l ∈ doubleBlockLinks L M c,
      ‖((LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ k * δ := fun l hl ↦ by
    have h := norm_gaugeTransform_combGauge_sub_one_le_of_mem_doubleBlockLinks hM3 hδ0 hp hl
    rwa [torusCast_blockCentreLift, ← hu, ← hk] at h
  have hkδ : k * δ ≤ ρ₀ := by
    have h1 : k * δ ≤ k * (ρ₀ / (k + 1)) := mul_le_mul_of_nonneg_left hδ hk0
    have h2 : k * (ρ₀ / (k + 1)) ≤ ρ₀ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [hρ₀.le, hk0]
    exact h1.trans h2
  obtain ⟨g, hg, hgn⟩ := H M hM _ c (k * δ) (mul_nonneg hk0 hδ0) hkδ hdom
  refine ⟨g, ?_, hgn.trans_eq (by ring)⟩
  have hcov := congrFun (h𝓐.gaugeTransform M u U) c
  rw [gaugeTransform_apply, Function.comp_apply, Function.comp_apply] at hcov
  have hu1 : u (torusBlockCenter L M c.site) = 1 := by
    rw [hu]
    exact combGauge_self _ _ _
  have hu2 : u (torusBlockCenter L M (LatticeLink.target (Pi.single · 1) c)) =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true)) := by
    rw [hu]
    exact combGauge_torusBlockCenter_add_single (Finset.nodup_toList _) hM3 c.site
      (Finset.mem_toList.2 (Finset.mem_univ _)) U
  rw [hu1, hu2, one_mul] at hcov
  have hX : 𝓐 M U c = 𝓐 M (LatticeGauge.gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u U) c *
        pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
          (List.replicate L (c.dir, true)) := by
    rw [hcov, inv_mul_cancel_right]
  rw [hX, Submonoid.coe_mul, hg]

/-- **The one-step link bound of a member**: there are `C ≥ 0` and `δ₀ > 0`, chosen before the
torus, the link and the field, such that on every coarse torus of side `M ≥ M₀`, `M ≥ 3`, if every
fine plaquette within `2 (d + 1) L` of the centre of the block of `c.site` is within `δ`,
`0 ≤ δ ≤ δ₀`, of `1` and the `L` links of the straight transport of `c` are within `b` of `1`, then
`‖𝓐 U (c) - 1‖ ≤ C δ + L b`. The coefficient of `b` is exactly `L`: the average is `exp (i g)`
times the straight transport (`IsBlockAverage.exists_eq_exp_mul_pathHolonomy_of_near`),
`‖exp (i g) - 1‖ ≤ 2 ‖g‖` and right multiplication by a unitary is isometric. The form of
`norm_torusBlockAverageMap_sub_one_le_of_near` (the double-contour average of unitary fields,
with the explicit constant `π / 2 (2 (d + 1) L)²`); here the constants depend on `d`, `n`, `L` and
the member. -/
theorem IsBlockAverage.exists_norm_sub_one_le_of_near
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 3 ≤ M →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (c : LatticeLink (ι → ZMod M) ι) (δ b : ℝ), 0 ≤ δ → δ ≤ δ₀ →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          torusDist p.site (torusBlockCenter L M c.site) ≤
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) →
        (∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M c.site)
          (List.replicate L (c.dir, true)),
          ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ b) →
        ‖((𝓐 M U c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ C * δ + L * b := by
  obtain ⟨C, δ₀, hC, hδ₀, H⟩ := h𝓐.exists_eq_exp_mul_pathHolonomy_of_near
  refine ⟨2 * C, min δ₀ (1 / (C + 1)), by positivity, lt_min hδ₀ (by positivity),
    fun M _ hM hM3 U c δ b hδ0 hδ hp hlink ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := H M hM hM3 U c δ hδ0 (hδ.trans (min_le_left _ _)) hp
  obtain ⟨T, hT⟩ : ∃ T : Matrix.specialUnitaryGroup n ℂ, T = pathHolonomy (Pi.single · 1) U
      (torusBlockCenter L M c.site) (List.replicate L (c.dir, true)) := ⟨_, rfl⟩
  rw [← hT] at hg
  have hTn : ‖((T : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ L * b := by
    have h := norm_pathHolonomy_sub_one_le (e := (Pi.single · 1))
      (U := Matrix.specialUnitaryGroup.toUnitary ∘ U) (η := b)
      (x := torusBlockCenter L M c.site) (w := List.replicate L (c.dir, true)) fun l hl ↦ by
        rw [Function.comp_apply, Matrix.specialUnitaryGroup.coe_toUnitary]
        exact hlink l hl
    rwa [← map_pathHolonomy, Matrix.specialUnitaryGroup.coe_toUnitary, List.length_replicate,
      ← hT] at h
  have hg1 : ‖Complex.I • g‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : δ * (C + 1) ≤ 1 := (le_div_iff₀ (by linarith)).1 (hδ.trans (min_le_right _ _))
    nlinarith
  have h2 : ‖exp (Complex.I • g) - 1‖ ≤ 2 * C * δ := by
    calc ‖exp (Complex.I • g) - 1‖ ≤ 2 * ‖Complex.I • g‖ :=
          NormedSpace.norm_exp_sub_one_le_two_mul hg1
      _ = 2 * ‖g‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ 2 * C * δ := by linarith
  have e : exp (Complex.I • g) * (T : Matrix n n ℂ) - 1 =
      (exp (Complex.I • g) - 1) * (T : Matrix n n ℂ) + ((T : Matrix n n ℂ) - 1) := by
    noncomm_ring
  rw [hg, e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hTn)
  have h3 := CStarRing.norm_mul_coe_unitary (exp (Complex.I • g) - 1)
    (Matrix.specialUnitaryGroup.toUnitary T)
  rw [Matrix.specialUnitaryGroup.coe_toUnitary] at h3
  rw [h3]
  exact h2

/-- **The tower induction for links, for any one-step maps** (a lemma about a variable family
`A`; the form of `norm_levelFieldN_sub_one_le_of_towerIndex_eq` for `finestAverage`). It ASSUMES
(`hA`) that every step `A j`, `i₀ ≤ j < K`, has the one-step link bound with constants `C`, `δ₀`:
if the plaquettes of a field of level `j + 1` within `2 (d + 1) L` of the centre of the block of
`c.site` are within `δ`, `0 ≤ δ ≤ δ₀`, of `1` and the `L` links of the straight transport of `c`
are within `b`, then `‖A j W (c) - 1‖ ≤ C δ + L b`; for a member of `IsBlockAverage` this premise
is `IsBlockAverage.exists_norm_sub_one_le_of_near` (on the levels of side `≥ max M₀ 3`). Then: if
the finest links with both ends in blocks of level `t ≤ i₀` of a set `S` are within `b K` of `1`,
the plaquettes of the average of level `i + 1` near the centres of the blocks of level `i` over
`S` are within `δ (i + 1) ∈ [0, δ₀]` of `1`, and `C δ (i + 1) + L b (i + 1) ≤ b i` for
`i₀ ≤ i < K`, every link of level `i ≥ i₀` with both ends in blocks of `S` has the average within
`b i` of `1` (the straight transport of a link stays in the blocks of its two ends,
`torusBlockIndex_torusBlockCenter_add_nsmul`). -/
theorem norm_finestAverage_sub_one_le_of_towerIndex_eq {N K : ℕ} [NeZero N]
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {C δ₀ : ℝ} {t i₀ : ℕ}
    (hti₀ : t ≤ i₀)
    (hA : ∀ j, i₀ ≤ j → j < K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (W : LevelField ι n L N (j + 1)) (δ b : ℝ), 0 ≤ δ → δ ≤ δ₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
        torusDist p.site (torusBlockCenter L (towerSize L N j) c.site) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) →
      (∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) c.site)
        (List.replicate L (c.dir, true)),
        ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ b) →
      ‖((A j W c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ C * δ + L * b)
    (V : LevelField ι n L N K) (S : Set (ι → ZMod (towerSize L N t))) {b δ : ℕ → ℝ}
    (hδ : ∀ i, i₀ ≤ i → i < K → 0 ≤ δ (i + 1) ∧ δ (i + 1) ≤ δ₀)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K t l.site ∈ S →
      towerIndex L N K t (l.site + Pi.single l.dir 1) ∈ S →
      ‖((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ b K)
    (hp : ∀ i, i₀ ≤ i → i < K → ∀ z : ι → ZMod (towerSize L N i), towerIndex L N i t z ∈ S →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (i + 1))) ι,
        torusDist p.site (torusBlockCenter L (towerSize L N i) z) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ finestAverage L N (i + 1) V l A) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ (i + 1))
    (hb : ∀ i, i₀ ≤ i → i < K → C * δ (i + 1) + L * b (i + 1) ≤ b i)
    {i : ℕ} (hti : i₀ ≤ i) (hiK : i ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hl : towerIndex L N i t l.site ∈ S)
    (hl' : towerIndex L N i t (l.site + Pi.single l.dir 1) ∈ S) :
    ‖((finestAverage L N i V l A : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      b i := by
  suffices key : ∀ j (hj : j ≤ K), i₀ ≤ j → ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j t l.site ∈ S → towerIndex L N j t (l.site + Pi.single l.dir 1) ∈ S →
      ‖((finestAverage L N j V l A : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        b j from key i hiK hti l hl hl'
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _ l hl hl'
    rw [finestAverage_self_apply_of_map V l A]
    exact hV l hl hl'
  | of_succ j hjK ih =>
    intro hij l hl hl'
    have e : finestAverage L N j V l A = A j (fun l ↦ finestAverage L N (j + 1) V l A) l :=
      congrFun (finestAverage_succ (by omega) V A) l
    rw [e]
    have hin : ∀ s ≤ L, towerIndex L N (j + 1) t (torusBlockCenter L (towerSize L N j) l.site +
        s • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N j))) ∈ S := fun s hs ↦ by
      refine Set.mem_of_eq_of_mem
        (towerIndex_succ_eq_towerIndex_torusBlockIndex (hti₀.trans hij) _) ?_
      rcases torusBlockIndex_torusBlockCenter_add_nsmul l.site l.dir hs with h | h
      · exact Set.mem_of_eq_of_mem (congrArg (towerIndex L N j t) h) hl
      · exact Set.mem_of_eq_of_mem (congrArg (towerIndex L N j t) h) hl'
    refine (hA j hij hjK l _ (δ (j + 1)) (b (j + 1)) (hδ j hij hjK).1 (hδ j hij hjK).2
      (fun p hp' ↦ hp j hij hjK l.site hl p hp') (fun l'' hl'' ↦ ?_)).trans (hb j hij hjK)
    obtain ⟨s, hs, rfl⟩ := mem_pathLinks_replicate_true.1 hl''
    refine ih (by omega) _ (hin s hs.le) ?_
    have e' : torusBlockCenter L (towerSize L N j) l.site +
        s • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N j)) + Pi.single l.dir 1 =
        torusBlockCenter L (towerSize L N j) l.site +
          (s + 1) • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N j)) := by
      rw [succ_nsmul, add_assoc]
    exact Set.mem_of_eq_of_mem (congrArg (towerIndex L N (j + 1) t) e') (hin (s + 1) hs)

/-- **A finest plaquette over a plaquette near a block centre is near the fine site**: let `z` be
a site of level `i` in the block of level `K - j` of the fine site `c` (`K - j ≤ i < K`), `p` a
plaquette of level `i + 1` within `2 (d + 1) L` of the centre of the block of `z`, and `q` a finest
plaquette whose corners lie over the corners of `p`. Then `q.site` is within `4 (d + 1) L^j` of `c`
(`torusDist_le_two_of_mem_corners`, `LargeField.torusDist_towerIndex_succ_le_of_near`,
`torusDist_le_pow_mul_torusDist_towerIndex`). -/
theorem torusDist_le_of_towerIndex_mem_corners_of_near {N K j i : ℕ} [NeZero N] (hjK : j ≤ K)
    (hji : K - j ≤ i) (hiK : i + 1 ≤ K) (c : ι → ZMod (towerSize L N K))
    {z : ι → ZMod (towerSize L N i)}
    (hz : towerIndex L N i (K - j) z = towerIndex L N K (K - j) c)
    {p : LatticePlaquette (ι → ZMod (towerSize L N (i + 1))) ι}
    (hp : torusDist p.site (torusBlockCenter L (towerSize L N i) z) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ))
    {q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hq : ∀ x ∈ q.corners (Pi.single · 1),
      towerIndex L N K (i + 1) x ∈ p.corners (Pi.single · 1)) :
    torusDist q.site c ≤ 4 * (Fintype.card ι + 1) * (L : ℝ) ^ j := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (L : ℝ) ^ (K - (i + 1)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (L : ℝ) ^ (i - (K - j)) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hL1
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_pow₀ hL1
  have hLj : (L : ℝ) ^ j = P * Q * L := by
    rw [hP, hQ, ← pow_add, ← pow_succ]
    congr 1
    omega
  -- the site `z` is in the block of level `K - j` of `c`
  have h4 := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) (k := i) (i := K - j)
    hji z (towerIndex L N K i c)
  rw [hz, LargeField.towerIndex_towerIndex hji (by omega) c, torusDist_self, mul_zero, zero_add,
    ← hQ] at h4
  -- the site of `p` is near the site of level `i + 1` of `c`
  have h7 := LargeField.torusDist_towerIndex_succ_le_of_near hiK c h4 hp
  -- the site of `q` lies over a corner of `p`
  have hqs : towerIndex L N K (i + 1) q.site ∈ p.corners (Pi.single · 1) :=
    hq _ (by rw [corners_eq]; exact Set.mem_insert _ _)
  rw [corners_eq] at hqs
  have h2 := torusDist_le_two_of_mem_corners p.site p.dir1 p.dir2 hqs
  have h8 := (torusDist_triangle (towerIndex L N K (i + 1) q.site) p.site
    (towerIndex L N K (i + 1) c)).trans (add_le_add h2 h7)
  have h5 := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) (k := K) (i := i + 1)
    hiK q.site c
  rw [← hP] at h5
  have hc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  rw [hc] at h8
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have h9 := mul_le_mul_of_nonneg_left h8 hP0
  have hQL : 1 ≤ Q * L := one_le_mul_of_one_le_of_one_le hQ1 hL1
  have hX1 : P ≤ P * (Q * L) := le_mul_of_one_le_right hP0 hQL
  have hX2 : P * L ≤ P * (Q * L) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hQ1) hP0
  rw [hLj]
  nlinarith [mul_le_mul_of_nonneg_left hX1 hd0, mul_le_mul_of_nonneg_left hX2 hd0]

/-- **The links of the levels inside a small block, for every member of `IsBlockAverage`** (the
carrier's localisation of T. Bałaban's CMP 98 (1985), 17, Propositions 1–2, p. 26, to a block:
`norm_levelFieldN_sub_one_le_of_near` for the double-contour average of unitary fields; here for
the class, along the tower `fun m ↦ 𝓐 (towerSize L N m)`). There are `c₀, c₁ ≥ 0`, chosen before
the base torus, the depth, the field, the site and the scale, such that for `L ≥ 2`, every base
torus with `M₀ ≤ L N` and `3 ≤ L N`, every depth `K`, fine site `c`, `j ≤ K` and `a ≥ 0` with
`c₀ L^{2j} a ≤ 1`: if the finest plaquettes within `4 (d + 1) L^j` of `c` are within `a` of `1` and
the finest links with both ends in the block of level `K - j` of `c` are within `d L^j a` of `1`,
then every link of level `i ∈ (K - j, K]` with both ends in that block has the average within
`L^{K-i} d L^j a + c₁ L^{2(K-i)} a` of `1`. Proof: the tower induction for links
(`norm_finestAverage_sub_one_le_of_towerIndex_eq`) with the one-step link bound of the member
(`IsBlockAverage.exists_norm_sub_one_le_of_near`); the plaquettes of the level `i + 1` near the
block centres are within `2 L^{2(K-i-1)} a` of `1` by (54) for the member AT EACH PLAQUETTE
(`IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul`), whose cone lies
within `4 (d + 1) L^j` of `c` (`torusDist_le_of_towerIndex_mem_corners_of_near`).
**Constants**: `c₀ = 3 C₀ + 2 / ϖ₀ + 2 / δ₀` (`C₀`, `ϖ₀` those of (54), `δ₀` that of the one-step
link bound) and `c₁` the one-step link constant; they depend on `d`, `n`, `L` and the member; the
radius is explicit. **Levels**: only levels `i > K - j ≥ 0` are read, so every step used is onto a
level `≥ 1` (side `≥ L N`) and the step onto the level `0` is never applied. -/
theorem IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N → 3 ≤ L * N →
      ∀ (U : LevelField ι n L N K) (c : ι → ZMod (towerSize L N K)) (j : ℕ), j ≤ K →
      ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ a) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
        towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
        ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          Fintype.card ι * (L : ℝ) ^ j * a) →
      ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
        towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
        ‖((finestAverage L N i U l fun m (V : LevelField ι n L N (m + 1)) ↦
            𝓐 (towerSize L N m) V : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
            c₁ * ((L : ℝ) ^ (2 * (K - i)) * a) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, HP⟩ :=
    h𝓐.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  obtain ⟨C, δ₀, hC, hδ₀, HL⟩ := h𝓐.exists_norm_sub_one_le_of_near
  refine ⟨3 * C₀ + 2 / ϖ₀ + 2 / δ₀, C, by positivity, hC,
    fun N K _ hM hN3 U c j hjK a ha hc₀ hp hfine i hi hiK l hl hl' ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (L : ℝ) ^ (2 * j) * a := ⟨_, rfl⟩
  rw [← hε] at hc₀
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have e3 : (3 * C₀ + 2 / ϖ₀ + 2 / δ₀) * ε = 3 * (C₀ * ε) + 2 * ε / ϖ₀ + 2 * ε / δ₀ := by ring
  rw [e3] at hc₀
  have t1 : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε0
  have t2 : 0 ≤ 2 * ε / ϖ₀ := div_nonneg (by positivity) hϖ₀.le
  have t3 : 0 ≤ 2 * ε / δ₀ := div_nonneg (by positivity) hδ₀.le
  have h1 : C₀ * ε ≤ 1 / 3 := by linarith
  have h2 : 2 * ε ≤ ϖ₀ := by
    have h : 2 * ε / ϖ₀ ≤ 1 := by linarith
    rwa [div_le_one hϖ₀] at h
  have h3 : 2 * ε ≤ δ₀ := by
    have h : 2 * ε / δ₀ ≤ 1 := by linarith
    rwa [div_le_one hδ₀] at h
  have hpow : ∀ m, m ≤ j → (L : ℝ) ^ (2 * m) * a ≤ ε := fun m hm ↦ by
    rw [hε]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha
  have hside : ∀ i', 1 ≤ i' → M₀ ≤ towerSize L N i' ∧ 3 ≤ towerSize L N i' := fun i' hi' ↦
    ⟨le_towerSize_of_le (i₀ := 1) hM hi', le_towerSize_of_le (i₀ := 1) hN3 hi'⟩
  -- the plaquettes of the levels above `K - j` near the centres of the blocks in the block of `c`
  have hplaq : ∀ i', K - j < i' → i' < K → ∀ z : ι → ZMod (towerSize L N i'),
      towerIndex L N i' (K - j) z = towerIndex L N K (K - j) c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (i' + 1))) ι,
        torusDist p.site (torusBlockCenter L (towerSize L N i') z) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ finestAverage L N (i' + 1) U l
            fun m (V : LevelField ι n L N (m + 1)) ↦ 𝓐 (towerSize L N m) V) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          2 * ((L : ℝ) ^ (2 * (K - (i' + 1))) * a) := by
    intro i' hi' hi'K z hz p hp'
    have hα := hpow (K - (i' + 1)) (by omega)
    have hα0 : 0 ≤ (L : ℝ) ^ (2 * (K - (i' + 1))) * a := by positivity
    have hq' : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1),
          towerIndex L N K (i' + 1) x ∈ p.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (2 * (K - (i' + 1))) * a / (L : ℝ) ^ (2 * (K - (i' + 1))) := fun q hq ↦ by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hL0)]
      exact hp q (torusDist_le_of_towerIndex_mem_corners_of_near hjK (by omega) hi'K c hz hp' hq)
    have key := HP N K (i' + 1) hi'K (hside (i' + 1) (by omega)).1 (hside (i' + 1) (by omega)).2
      U _ hα0 ((mul_le_mul_of_nonneg_left hα hC₀).trans h1) (by linarith) p hq'
    exact key.1.trans key.2
  refine norm_finestAverage_sub_one_le_of_towerIndex_eq
    (fun m (V : LevelField ι n L N (m + 1)) ↦ 𝓐 (towerSize L N m) V) (C := C) (δ₀ := δ₀)
    (t := K - j) (i₀ := K - j + 1) (Nat.le_succ _)
    (fun m hm _ c' W δ b hδ0 hδ hW hlk ↦ HL (towerSize L N m) (hside m (by omega)).1
      (hside m (by omega)).2 W c' δ b hδ0 hδ hW hlk)
    U {towerIndex L N K (K - j) c}
    (b := fun i ↦ (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
      C * ((L : ℝ) ^ (2 * (K - i)) * a))
    (δ := fun i ↦ 2 * ((L : ℝ) ^ (2 * (K - i)) * a))
    (fun i' hi' hi'K ↦ ⟨?_, ?_⟩) (fun l' h1' h2' ↦ (hfine l' h1' h2').trans ?_)
    (fun i' hi' hi'K z hz p hp' ↦ hplaq i' (by omega) hi'K z hz p hp') (fun i' hi' hi'K ↦ ?_)
    (by omega) hiK l hl hl'
  · positivity
  · have := hpow (K - (i' + 1)) (by omega)
    linarith
  · have hCa : 0 ≤ C * a := mul_nonneg hC ha
    simp only [Nat.sub_self, pow_zero, one_mul, mul_zero]
    linarith
  · have e1 : (L : ℝ) ^ (K - i') = L * (L : ℝ) ^ (K - (i' + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have e2 : (L : ℝ) ^ (2 * (K - i')) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (K - (i' + 1))) := by
      rw [← pow_add]
      congr 1
      omega
    have hX0 : 0 ≤ (L : ℝ) ^ (2 * (K - (i' + 1))) * a := by positivity
    have hq : (2 : ℝ) + L ≤ (L : ℝ) ^ 2 := by nlinarith
    rw [e1, e2]
    nlinarith [mul_nonneg (mul_nonneg hC hX0) (sub_nonneg.2 hq)]

/-- **The link statement for a member at small fields**: there are `c₀, c₁ ≥ 0` such that on
every base torus with `M₀ ≤ L N` and `3 ≤ L N`, for every finest field `exp (i Z₀)`, `Z₀` traceless
Hermitian with `‖Z₀‖ ≤ θ` on every link, every fine site `c` and every `j ≤ K` with
`c₀ L^{2j} 4 θ ≤ 1`, every link of level `i ∈ (K - j, K]` in the block of level `K - j` of `c` has
the average within `L^{K-i} d L^j 4 θ + c₁ L^{2(K-i)} 4 θ` of `1`. Proof: such a field has every
plaquette within `4 θ` of `1` (`norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul`)
and every link within `θ` of `1`, so `IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near`
applies at `a = 4 θ`. This statement binds its own `c₀, c₁` (it does not tie them to the constants
of that theorem) and takes the regime `c₀ L^{2j} 4 θ ≤ 1` as a hypothesis. The link statement
together with a `θ > 0` in the regime whose small fields meet its premises, at ONE pair of
constants: `IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near_and_witness`. -/
theorem IsBlockAverage.exists_norm_finestAverage_specialUnitaryField_sub_one_le_of_near
    (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N → 3 ≤ L * N →
      ∀ (Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
        (hZ₀ : fieldStar Z₀ = Z₀)
        (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι)) (θ : ℝ),
        (∀ l, ‖Z₀ l‖ ≤ θ) → ∀ (c : ι → ZMod (towerSize L N K)) (j : ℕ), j ≤ K →
        c₀ * ((L : ℝ) ^ (2 * j) * (4 * θ)) ≤ 1 →
        ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
          towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
          towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
          ‖((finestAverage L N i (specialUnitaryField Z₀ hZ₀ ht₀) l
              fun m (V : LevelField ι n L N (m + 1)) ↦ 𝓐 (towerSize L N m) V :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * (4 * θ)) +
              c₁ * ((L : ℝ) ^ (2 * (K - i)) * (4 * θ)) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, H⟩ := h𝓐.exists_norm_finestAverage_sub_one_le_of_near hL
  refine ⟨c₀, c₁, hc₀, hc₁,
    fun N K _ hM hN3 Z₀ hZ₀ ht₀ θ hθ c j hjK hc i hi hiK l hl hl' ↦ ?_⟩
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hθ ⟨c, l.dir⟩)
  have hlink : ∀ l', ‖((specialUnitaryField Z₀ hZ₀ ht₀ l' : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ θ := fun l' ↦ by
    have hs : star (Z₀ l') = Z₀ l' := by
      have h := congrFun hZ₀ l'
      rwa [fieldStar_apply] at h
    have hsa : Z₀ l' ∈ selfAdjoint (Matrix n n ℂ) := selfAdjoint.mem_iff.2 hs
    have h1 := Unitary.norm_expUnitary_sub_one_le (⟨Z₀ l', hsa⟩ : selfAdjoint (Matrix n n ℂ))
    rw [selfAdjoint.expUnitary_coe] at h1
    have h2 : ‖(⟨Z₀ l', hsa⟩ : selfAdjoint (Matrix n n ℂ))‖ = ‖Z₀ l'‖ := rfl
    exact h1.trans (h2.trans_le (hθ l'))
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hdP : 1 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hd hP
  refine H N K hM hN3 _ c j hjK (4 * θ) (by linarith) hc
    (fun p _ ↦ norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul Z₀ hZ₀ ht₀ hθ p)
    (fun l' _ _ ↦ (hlink l').trans ?_) i hi hiK l hl hl'
  nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hdP)]

/-- **The links of the levels inside a small block for a member, with a witness of the premises at
the same constants.** There are `c₀, c₁ ≥ 0` such that (1) the statement of
`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near` holds at `c₀, c₁`, and (2) at the
same `c₀`, for every scale `j` there is `θ > 0` with `c₀ L^{2j} 4 θ ≤ 1` such that on every tower
(every base torus `N`, every depth `K`) every finest field `exp (i Z₀)`, `Z₀` traceless Hermitian
with `‖Z₀‖ ≤ θ` on every link, has every plaquette within `4 θ` of `1`
(`norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul`) and every link within
`d L^j 4 θ` of `1`. So for these fields the premises of (1) at `a = 4 θ` hold together: the
regime `c₀ L^{2j} a ≤ 1` (the one premise that depends on the constants; the proof's
`θ = (4 (c₀ + 1) L^{2j})⁻¹` reads only `c₀`, `L` and `j`; the statement chooses `θ` after `c₀`, `c₁`
and `j`, before the torus, the depth and the field), the plaquettes near any fine site `c` and the
links of the block of `c`, on every base torus with `M₀ ≤ L N` and `3 ≤ L N` and for every
`j ≤ K`. The statement quantifies over the
family `Z₀` (`Z₀ = 0` is one member); no particular non-constant field is exhibited. -/
theorem IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near_and_witness
    (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
      (∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N → 3 ≤ L * N →
        ∀ (U : LevelField ι n L N K) (c : ι → ZMod (towerSize L N K)) (j : ℕ), j ≤ K →
        ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * (L : ℝ) ^ j →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ a) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
          towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
          ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            Fintype.card ι * (L : ℝ) ^ j * a) →
        ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
          towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
          towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
          ‖((finestAverage L N i U l fun m (V : LevelField ι n L N (m + 1)) ↦
              𝓐 (towerSize L N m) V : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
              c₁ * ((L : ℝ) ^ (2 * (K - i)) * a)) ∧
      ∀ j : ℕ, ∃ θ : ℝ, 0 < θ ∧ c₀ * ((L : ℝ) ^ (2 * j) * (4 * θ)) ≤ 1 ∧
        ∀ (N K : ℕ) (Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
          (hZ₀ : fieldStar Z₀ = Z₀)
          (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι)),
          (∀ l, ‖Z₀ l‖ ≤ θ) →
          (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z₀ hZ₀ ht₀) p :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 4 * θ) ∧
          ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ‖((specialUnitaryField Z₀ hZ₀ ht₀ l : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * (4 * θ) := by
  obtain ⟨c₀, c₁, h0, h1, H⟩ := h𝓐.exists_norm_finestAverage_sub_one_le_of_near hL
  refine ⟨c₀, c₁, h0, h1, H, fun j ↦ ?_⟩
  have hx : (0 : ℝ) < 4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)) := by positivity
  have hθ0 : (0 : ℝ) ≤ (4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)))⁻¹ := (inv_pos.2 hx).le
  refine ⟨(4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)))⁻¹, inv_pos.2 hx, ?_, ?_⟩
  · have hnn : (0 : ℝ) ≤ (L : ℝ) ^ (2 * j) * (4 * (4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)))⁻¹) := by
      positivity
    calc c₀ * ((L : ℝ) ^ (2 * j) * (4 * (4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)))⁻¹))
        ≤ (c₀ + 1) * ((L : ℝ) ^ (2 * j) * (4 * (4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)))⁻¹)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j))) * (4 * ((c₀ + 1) * (L : ℝ) ^ (2 * j)))⁻¹ := by
          ring
      _ = 1 := mul_inv_cancel₀ hx.ne'
  · intro N K Z₀ hZ₀ ht₀ hθ
    refine ⟨fun p ↦ norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul Z₀ hZ₀ ht₀ hθ p,
      fun l ↦ ?_⟩
    have hs : star (Z₀ l) = Z₀ l := by
      have h := congrFun hZ₀ l
      rwa [fieldStar_apply] at h
    have hsa : Z₀ l ∈ selfAdjoint (Matrix n n ℂ) := selfAdjoint.mem_iff.2 hs
    have e1 := Unitary.norm_expUnitary_sub_one_le (⟨Z₀ l, hsa⟩ : selfAdjoint (Matrix n n ℂ))
    rw [selfAdjoint.expUnitary_coe] at e1
    have e2 : ‖(⟨Z₀ l, hsa⟩ : selfAdjoint (Matrix n n ℂ))‖ = ‖Z₀ l‖ := rfl
    have hd : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    have hdP : 1 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hd hP
    refine (e1.trans (e2.trans_le (hθ l))).trans ?_
    nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hdP)]

end LatticeGauge

/-- info:
'LatticeGauge.combGauge_torusBlockCenter_add_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.combGauge_torusBlockCenter_add_single

/-- info:
'LatticeGauge.IsBlockAverage.exists_eq_exp_of_doubleBlockLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_eq_exp_of_doubleBlockLinks

/-- info:
'LatticeGauge.IsBlockAverage.exists_eq_exp_mul_pathHolonomy_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_eq_exp_mul_pathHolonomy_of_near

/-- info:
'LatticeGauge.IsBlockAverage.exists_norm_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_norm_sub_one_le_of_near

/-- info:
'LatticeGauge.norm_finestAverage_sub_one_le_of_towerIndex_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_finestAverage_sub_one_le_of_towerIndex_eq

/-- info:
'LatticeGauge.torusDist_le_of_towerIndex_mem_corners_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusDist_le_of_towerIndex_mem_corners_of_near

/-- info:
'LatticeGauge.IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near

/-- info:
'LatticeGauge.IsBlockAverage.exists_norm_finestAverage_specialUnitaryField_sub_one_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_norm_finestAverage_specialUnitaryField_sub_one_le_of_near

/-- info:
'LatticeGauge.IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near_and_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near_and_witness
