/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassSecondOrder
public import GibbsMeasure.Model.LatticeGauge.LargeField.SpecialUnitaryTreeGauge
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteLinear
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvatureEstimate
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogTaylor

/-!
# CMP 98 Proposition 1 (51) for every member of `IsBlockAverage`, printed leading constant `L²`

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, Proposition 1,
(51): if the plaquettes of `V` on `Δ(p')` (46), the four blocks of the coarse plaquette `p'`, are
within `α₀` of `1` (44), then `|V̄(∂p') - 1| < L² α₀ + C₀ (L² α₀)²`. Here (51) is TRANSFERRED to
every member `𝓐` of `IsBlockAverage` (a variable), every dimension and every `n`, with the
plaquette hypothesis of
`LargeField.norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_sq` (YM3 (I-10-98),
`d = 3`, `SU(2)`, the Lie-mean `𝓜`). The printed average (42) is NOT a member: it is covariant at
the corner `c₋` of its block and has another linear part, so the printed proposition is not a
case of the theorem here; `C₀` and `ϖ₀` depend on `d`, `L`, `n` and the member.

* `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le`: **(51) for a member**: there are
  `C₀ ≥ 0` and `ϖ₀ > 0`, chosen before the torus, the plaquette and the field, such that on every
  coarse torus of side `N ≥ max M₀ 3`, if every fine plaquette with corners over the four blocks of
  `p'` is within `ϖ ≤ ϖ₀` of `1`, then `|∂(𝓐 W)(p') - 1| ≤ L² ϖ + C₀ ϖ²`. The leading constant is
  `L²`, the row sum of the kernel of (48), as printed. No quantitative field of the class is used:
  `C₀` and `ϖ₀` come from the second-order constant of ONE torus
  (`IsBlockAverage.exists_uniform_secondOrder`), `d`, `n` and `L`.
* `IsBlockAverage.exists_norm_plaquetteHolonomy_specialUnitaryField_sub_one_le` (witness): every
  small field `exp (i Z₀)`, `‖Z₀‖ ≤ θ`, satisfies the premises with `ϖ = 4 θ`.
* `exists_norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le`: the instance at
  the double-contour average (0.4) of CMP 109 (`M₀ = 1`).

The proof follows the print's steps with the average a variable: the comb gauge from the block
centre on the box of `Δ(p')` (`exists_specialUnitaryField_eq_gaugeTransform_combGauge`, in place
of the print's tree gauge (45)–(46)) writes the gauge transformed field as `exp (i Z)` there;
covariance (`gaugeTransform`) conjugates the coarse plaquette; the four coarse links are
`1 + i Q Z` to second order, with (47) from the germ of `analytic` on one torus
(`exists_uniform_secondOrder`); identity (48)
with (49) on the squares and the four-link expansion (50)
(`norm_plaquetteHolonomy_sub_one_le_of_linearAverageC`). The comparison with YM3's (I-10-98): its
hypotheses and leading term are those of (51) here; its constants `oneStepCurvatureConstant`,
`oneStepCurvatureRadius` are explicit, those here are not.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

omit [Fintype n] [DecidableEq n] [NeZero L] in
/-- The links of the plaquette word of `p` are the boundary links of `p`. -/
theorem mem_links_of_mem_pathLinks_plaquetteWord {K : ℕ} {p : LatticePlaquette (ι → ZMod K) ι}
    {l : LatticeLink (ι → ZMod K) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p)) :
    l ∈ p.links (Pi.single · 1) := by
  simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, List.mem_cons, List.mem_nil_iff,
    or_false, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true] at hl
  rw [LatticePlaquette.mem_links]
  rcases hl with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (LatticeLink.ext (by abel_nf) rfl)))
  · exact Or.inr (Or.inr (Or.inr (LatticeLink.ext (by abel_nf) rfl)))

/-- **A coarse link to second order from its logarithm** (CMP 98 (47), the algebra): if
`‖g - Q‖ ≤ C₂ t²`, `‖Q‖ ≤ q t`, `0 ≤ t ≤ 1`, `q + C₂ ≤ a` and `a t ≤ 1`, then
`‖exp (i g) - 1 - i Q‖ ≤ (C₂ + a²) t²` and `‖exp (i g) - 1‖ ≤ (a + a²) t`. -/
theorem norm_exp_I_smul_sub_one_sub_le {A : Type*} [CStarAlgebra A] {g Q : A} {C₂ q a t : ℝ}
    (hC₂ : 0 ≤ C₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hgQ : ‖g - Q‖ ≤ C₂ * t ^ 2)
    (hQ : ‖Q‖ ≤ q * t) (ha : q + C₂ ≤ a) (hat : a * t ≤ 1) :
    ‖exp (Complex.I • g) - 1 - Complex.I • Q‖ ≤ (C₂ + a ^ 2) * t ^ 2 ∧
      ‖exp (Complex.I • g) - 1‖ ≤ (a + a ^ 2) * t := by
  have htt : t ^ 2 ≤ t := by nlinarith
  have hg1 : ‖g‖ ≤ a * t := by
    have h1 := norm_le_insert' g Q
    have h2 : C₂ * t ^ 2 ≤ C₂ * t := mul_le_mul_of_nonneg_left htt hC₂
    have h3 : (q + C₂) * t ≤ a * t := mul_le_mul_of_nonneg_right ha ht0
    linarith only [h1, h2, h3, hgQ, hQ]
  have hIg : ‖Complex.I • g‖ = ‖g‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hexp : ‖exp (Complex.I • g) - 1 - Complex.I • g‖ ≤ ‖g‖ ^ 2 := by
    have h1 := NormedSpace.norm_exp_sub_one_sub_le (Complex.I • g)
    have h2 := Real.exp_sub_one_sub_le_sq (norm_nonneg (Complex.I • g)) (by rw [hIg]; linarith)
    rw [hIg] at h1 h2
    linarith
  have hg2 : ‖g‖ ^ 2 ≤ a ^ 2 * t ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg g) hg1 2
  refine ⟨?_, ?_⟩
  · have e : exp (Complex.I • g) - 1 - Complex.I • Q =
        (exp (Complex.I • g) - 1 - Complex.I • g) + Complex.I • (g - Q) := by
      rw [smul_sub]
      abel
    have hIQ : ‖Complex.I • (g - Q)‖ = ‖g - Q‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hIQ]
    linarith only [hexp, hg2, hgQ]
  · have e : exp (Complex.I • g) - 1 =
        (exp (Complex.I • g) - 1 - Complex.I • g) + Complex.I • g := by abel
    have h3 : a ^ 2 * t ^ 2 ≤ a ^ 2 * t := mul_le_mul_of_nonneg_left htt (sq_nonneg a)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hIg]
    linarith only [hexp, hg2, h3, hg1]

/-- **The comb gauge over the four blocks of a coarse plaquette** (CMP 98, proof of Proposition 1,
(45)–(46); YM3 Lemma I-10-51 at every dimension and every `n`): on a coarse torus of side
`N ≥ 3`, if every fine plaquette with corners over the four blocks of `p'` is within `ϖ ≥ 0` of `1`
and `(d - 1) 2L ϖ < 2 / n`, the comb gauge from the centre of the block of `p'.site` gives
`W^u = exp (i Z)` on every link with both end points over the four blocks, for a traceless
Hermitian field `Z` with `‖Z‖ ≤ π / 2 · (d - 1) 2L ϖ` on every link. -/
theorem exists_specialUnitaryField_eq_combGauge_of_mem_corners {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (p' : LatticePlaquette (ι → ZMod N) ι)
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) {ϖ : ℝ}
    (hϖ0 : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ ϖ)
    (htree : ((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) * ϖ < 2 / Fintype.card n) :
    ∃ Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ, fieldStar Z = Z ∧
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) ∧
      (∀ l, ‖Z l‖ ≤ Real.pi / 2 * (((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) * ϖ)) ∧
      ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusBlockIndex L N l.site ∈ p'.corners (Pi.single · 1) →
        torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ p'.corners (Pi.single · 1) →
          ((LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W) W l :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = exp (Complex.I • Z l) := by
  classical
  have hL := NeZero.pos L
  have hLN : ((L * N : ℕ) : ℤ) ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hN
    push_cast at h3 ⊢
    linarith
  have h2L : 2 * (L / 2 : ℕ) ≤ L := Nat.mul_div_le L 2
  have hsm (κ : ι) : 0 ≤ (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ ∧
      0 ≤ (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ ∧
      (Pi.single p'.dir1 (L : ℤ) : ι → ℤ) κ + (Pi.single p'.dir2 (L : ℤ) : ι → ℤ) κ ≤ L := by
    have hμν : p'.dir1 ≠ p'.dir2 := p'.dir1_lt_dir2.ne
    by_cases h : κ = p'.dir1
    · subst h; simp [Pi.single_eq_of_ne hμν]
    · by_cases h' : κ = p'.dir2
      · subst h'; simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have hlow (κ : ι) : blockBoxLow L p'.site κ = blockCentreLift L p'.site κ - (L / 2 : ℕ) := rfl
  have hy : blockCentreLift L p'.site ∈
      integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') := fun κ ↦ by
    rw [plaquetteBoxHigh_apply, hlow]
    have := hsm κ
    constructor <;> omega
  have hK : ∀ κ, 2 * (plaquetteBoxHigh L p' κ - blockCentreLift L p'.site κ) <
      ((L * N : ℕ) : ℤ) ∧ 2 * (blockCentreLift L p'.site κ - blockBoxLow L p'.site κ) <
        ((L * N : ℕ) : ℤ) := fun κ ↦ by
    rw [plaquetteBoxHigh_apply, hlow]
    have := hsm κ
    constructor <;> omega
  have hs : ∀ κ, plaquetteBoxHigh L p' κ - blockCentreLift L p'.site κ ≤ ((2 * L : ℕ) : ℤ) ∧
      blockCentreLift L p'.site κ - blockBoxLow L p'.site κ ≤ ((2 * L : ℕ) : ℤ) := fun κ ↦ by
    rw [plaquetteBoxHigh_apply, hlow]
    have := hsm κ
    push_cast
    constructor <;> omega
  have hWb : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ϖ := by
    intro p hp hp'
    have hconv : ∀ v : ι → ℤ, (∀ κ, p.site κ ≤ v κ ∧
        v κ ≤ (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 : ι → ℤ) κ) →
        v ∈ integerBox (blockBoxLow L p'.site) (plaquetteBoxHigh L p') := fun v hv κ ↦ by
      have := hp κ
      have := hp' κ
      have := hv κ
      constructor <;> omega
    have hsg (d κ : ι) : (0 : ℤ) ≤ (Pi.single d (1 : ℤ) : ι → ℤ) κ ∧
        (Pi.single d (1 : ℤ) : ι → ℤ) κ ≤ 1 := by
      by_cases h : κ = d
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hc : ∀ x ∈ (⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
        LatticePlaquette (ι → ZMod (L * N)) ι).corners (Pi.single · 1),
        torusBlockIndex L N x ∈ p'.corners (Pi.single · 1) := by
      intro x hx
      rw [corners_eq] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have e₁ : ZMod.torusCast (L * N) p.site + Pi.single p.dir1 1 =
          ZMod.torusCast (L * N) (p.site + Pi.single p.dir1 1) := by
        rw [map_add, ZMod.torusCast_single]
      have e₂ : ZMod.torusCast (L * N) p.site + Pi.single p.dir2 1 =
          ZMod.torusCast (L * N) (p.site + Pi.single p.dir2 1) := by
        rw [map_add, ZMod.torusCast_single]
      have e₃ : ZMod.torusCast (L * N) p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 =
          ZMod.torusCast (L * N) (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) := by
        rw [map_add, map_add, ZMod.torusCast_single, ZMod.torusCast_single]
      rcases hx with rfl | rfl | rfl | rfl
      · exact torusBlockIndex_torusCast_mem_corners p' hp
      · rw [e₁]
        refine torusBlockIndex_torusCast_mem_corners p' (hconv _ fun κ ↦ ?_)
        have := hsg p.dir1 κ
        have := hsg p.dir2 κ
        simp only [Pi.add_apply]
        constructor <;> omega
      · rw [e₂]
        refine torusBlockIndex_torusCast_mem_corners p' (hconv _ fun κ ↦ ?_)
        have := hsg p.dir1 κ
        have := hsg p.dir2 κ
        simp only [Pi.add_apply]
        constructor <;> omega
      · rw [e₃]
        exact torusBlockIndex_torusCast_mem_corners p' hp'
    exact hW _ hc
  obtain ⟨Z, hZs, hZt, hZn, hZV⟩ := exists_specialUnitaryField_eq_gaugeTransform_combGauge
    (Finset.nodup_toList (Finset.univ : Finset ι))
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hϖ0 hWb hy hK (s := 2 * L) hs htree
  rw [torusCast_blockCentreLift] at hZV
  refine ⟨Z, hZs, hZt, hZn, fun l h₁ h₂ ↦ ?_⟩
  obtain ⟨m, hm, hm', hml⟩ := exists_lift_of_mem_corners hN h₁ h₂
  have hl' : l = ⟨ZMod.torusCast (L * N) m, l.dir⟩ := by rw [hml]
  rw [hl', ← hZV m l.dir hm hm', coe_specialUnitaryField]

/-- **CMP 98 Proposition 1 (51) TRANSFERRED to every member of `IsBlockAverage`, with the printed
leading constant `L²`** (the printed average (42) is not a member): there are `C₀ ≥ 0` and
`ϖ₀ > 0`, depending on `d`, `L`, `n` and the member, such that on every coarse torus `(ℤ/N)^ι` with
`N ≥ M₀` and `N ≥ 3`, for every coarse plaquette `p'` and every fine field `W`, if every fine
plaquette with corners over the four blocks of `p'` (Bałaban's `Δ(p')`, (46)) is within `ϖ` of `1`
((44)) and `ϖ ≤ ϖ₀`, then `|∂(𝓐 W)(p') - 1| ≤ L² ϖ + C₀ ϖ²`. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], M₀ ≤ N → 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N W) p' : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  classical
  obtain ⟨C₂, r₂, hC₂, hr₂, hsec⟩ := h𝓐.exists_uniform_secondOrder
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ,
      K₁ = Real.pi / 2 * (((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * (2 * (Fintype.card ι : ℝ) * L + 2 * L) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = q + C₂ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = a + a ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (1 / 4) (min (r₂ / 2) (min (1 / (a + 1))
      (min (1 / (b + 1)) (1 / ((Fintype.card n : ℝ) + 1))))) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact lt_min (by norm_num) (lt_min (by linarith) (lt_min (one_div_pos.2 (by linarith))
      (lt_min (one_div_pos.2 (by linarith)) (by positivity))))
  have hC₀ : 0 ≤ K₁ ^ 2 * (12 * (L : ℝ) ^ 2 + 4 * (C₂ + a ^ 2) + 13 * b ^ 2) := by
    have h1 := sq_nonneg a
    have h2 := sq_nonneg b
    have h3 := sq_nonneg (L : ℝ)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨K₁ ^ 2 * (12 * (L : ℝ) ^ 2 + 4 * (C₂ + a ^ 2) + 13 * b ^ 2), τ / (K₁ + 1), hC₀,
    div_pos hτ0 (by linarith), fun N _ hMN hN p' W ϖ hW hϖ ↦ ?_⟩
  have hL0 := NeZero.pos L
  have h00 : (0 : ι → ℤ) ∈ (blockOffsets L : Finset (ι → ℤ)) :=
    mem_blockOffsets.2 fun _ ↦ by simp only [Pi.zero_apply]; constructor <;> omega
  have hϖ0 : 0 ≤ ϖ := (norm_nonneg _).trans (hW _ fun x hx ↦
    corners_squarePlaquette_subset L p' h00 hL0 hL0 hx)
  rcases isEmpty_or_nonempty n with hn | hn
  · have e : ((plaquetteHolonomy (Pi.single · 1) (𝓐 N W) p' : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1 = 0 := by
      ext i
      exact isEmptyElim i
    rw [e, norm_zero]
    exact add_nonneg (by positivity) (mul_nonneg hC₀ (sq_nonneg _))
  -- the constants
  have hK1 : 0 < K₁ + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = K₁ * ϖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ mul_nonneg hK₁0 hϖ0
  have htτ : t ≤ τ := by
    have h1 : ϖ * (K₁ + 1) ≤ τ := (le_div_iff₀ hK1).1 hϖ
    rw [ht]
    nlinarith
  have ht4 : 4 * t ≤ 1 := by
    have : τ ≤ 1 / 4 := by rw [hτ]; exact min_le_left _ _
    linarith
  have ht1 : t ≤ 1 := by linarith
  have htr : t < r₂ := by
    have : τ ≤ r₂ / 2 := by rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hat : a * t ≤ 1 := by
    have h1 : t ≤ 1 / (a + 1) := htτ.trans (by
      rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : t * (a + 1) ≤ 1 := (le_div_iff₀ (by linarith)).1 h1
    nlinarith
  have hbt : b * t ≤ 1 := by
    have h1 : t ≤ 1 / (b + 1) := htτ.trans (by
      rw [hτ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have h2 : t * (b + 1) ≤ 1 := (le_div_iff₀ (by linarith)).1 h1
    nlinarith
  have htree : ((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) * ϖ < 2 / Fintype.card n := by
    have hk : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
    have h1 : t ≤ 1 / ((Fintype.card n : ℝ) + 1) := htτ.trans (by
      rw [hτ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    have h2 : ((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) * ϖ ≤ t := by
      have h0 : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) * ϖ := by positivity
      have hπ := Real.two_le_pi
      rw [ht, hK₁]
      nlinarith
    have h3 : 1 / ((Fintype.card n : ℝ) + 1) < 2 / Fintype.card n := by
      rw [div_lt_div_iff₀ (by positivity) hk]
      linarith
    linarith
  -- the comb gauge: `W^u = exp (i Z)` over the four blocks (CMP 98 (45)–(46))
  obtain ⟨Z, hZs, hZt, hZn, hVZ⟩ :=
    exists_specialUnitaryField_eq_combGauge_of_mem_corners hN p' W hϖ0 hW htree
  have hZn' : ∀ l, ‖Z l‖ ≤ t := fun l ↦ (hZn l).trans_eq (by rw [ht, hK₁]; ring)
  obtain ⟨u, hu⟩ : ∃ u, u = combGauge Finset.univ.toList (torusBlockCenter L N p'.site) W :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = LatticeGauge.gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u W := ⟨_, rfl⟩
  rw [← hu, ← hV] at hVZ
  -- covariance: the coarse plaquette is conjugated, the fine plaquettes too
  have hcoarse : ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N V) p' :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N W) p' : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ := by
    rw [hV, h𝓐.gaugeTransform N u W, plaquetteHolonomy_gaugeTransform,
      norm_coe_specialUnitary_mul_mul_inv_sub_one]
  have hfine : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ := fun p ↦ by
    rw [hV, plaquetteHolonomy_gaugeTransform, norm_coe_specialUnitary_mul_mul_inv_sub_one]
  rw [← hcoarse]
  -- (47)–(50) with the four links to second order
  have key := norm_plaquetteHolonomy_sub_one_le_of_linearAverageC (A := Matrix n n ℂ)
    (Matrix.specialUnitaryGroup.toUnitary ∘ 𝓐 N V) (Matrix.specialUnitaryGroup.toUnitary ∘ V) Z
    p'.site p'.dir1_lt_dir2 (δ := ϖ) (s := t) (E := (C₂ + a ^ 2) * t ^ 2) (r := b * t) ht4
    (fun m hm i hi j hj p hp ↦ by
      have hc : p.corners (Pi.single · 1) ⊆
          {x | torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)} := by
        rw [hp]
        exact corners_squarePlaquette_subset L p' hm (Finset.mem_range.1 hi)
          (Finset.mem_range.1 hj)
      refine ⟨?_, fun l hl ↦ ⟨?_, hZn' l⟩⟩
      · rw [coe_plaquetteHolonomy_comp_toUnitary, hfine]
        exact hW p fun x hx ↦ hc hx
      · have hl' := mem_links_of_mem_pathLinks_plaquetteWord hl
        rw [Function.comp_apply, Matrix.specialUnitaryGroup.coe_toUnitary]
        exact hVZ l (hc ⟨l, hl', Or.inl rfl⟩) (hc ⟨l, hl', Or.inr rfl⟩))
    (fun c hc ↦ by
      have hcc := mem_corners_of_mem_links hc
      obtain ⟨g, hg, hgQ⟩ := hsec N hMN V Z c t ht0 htr fun l hl ↦ by
        rw [mem_doubleBlockLinks] at hl
        have hb' : ∀ x, (torusBlockIndex L N x = c.site ∨
            torusBlockIndex L N x = c.site + Pi.single c.dir 1) →
            torusBlockIndex L N x ∈ p'.corners (Pi.single · 1) := fun x hx ↦ by
          rcases hx with hx | hx
          · rw [hx]; exact hcc.1
          · rw [hx]; exact hcc.2
        refine ⟨?_, hZt l, hZn' l, hVZ l (hb' _ hl.1) (hb' _ hl.2)⟩
        have := congrFun hZs l
        rwa [fieldStar_apply] at this
      have hQ : ‖linearAverageC L N Z c‖ ≤ q * t := by
        have h := norm_linearAverageC_le Z c ht0 fun l _ ↦ hZn' l
        calc _ ≤ 2 * ((2 * Fintype.card ι * L + 2 * L) * t) := h
          _ = q * t := by rw [hq]; ring
      have hWc : ((Matrix.specialUnitaryGroup.toUnitary ∘ 𝓐 N V) c : Matrix n n ℂ) =
          exp (Complex.I • g) := by
        rw [Function.comp_apply, Matrix.specialUnitaryGroup.coe_toUnitary, hg]
      rw [hWc, hb]
      exact norm_exp_I_smul_sub_one_sub_le hC₂ ht0 ht1 hgQ hQ ha.ge hat)
  rw [coe_plaquetteHolonomy_comp_toUnitary] at key
  have h3 : (b * t) ^ 3 ≤ (b * t) ^ 2 :=
    pow_le_pow_of_le_one (mul_nonneg hb0 ht0) hbt (by norm_num)
  have h4 : (b * t) ^ 4 ≤ (b * t) ^ 2 :=
    pow_le_pow_of_le_one (mul_nonneg hb0 ht0) hbt (by norm_num)
  have e : K₁ ^ 2 * (12 * (L : ℝ) ^ 2 + 4 * (C₂ + a ^ 2) + 13 * b ^ 2) * ϖ ^ 2 =
      12 * (L : ℝ) ^ 2 * t ^ 2 + 4 * ((C₂ + a ^ 2) * t ^ 2) + 13 * (b * t) ^ 2 := by
    rw [ht]
    ring
  calc ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N V) p' : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * (ϖ + 12 * t ^ 2) +
        (4 * ((C₂ + a ^ 2) * t ^ 2) + 8 * (b * t) ^ 2 + 4 * (b * t) ^ 3 + (b * t) ^ 4) := key
    _ ≤ (L : ℝ) ^ 2 * ϖ +
        K₁ ^ 2 * (12 * (L : ℝ) ^ 2 + 4 * (C₂ + a ^ 2) + 13 * b ^ 2) * ϖ ^ 2 := by
      rw [e]
      linarith only [h3, h4]

/-- **Witness of the premises of (51)**: for every member, every small special unitary field
`exp (i Z₀)`, `Z₀` traceless Hermitian with `‖Z₀‖ ≤ θ` on every link, has every plaquette within
`4 θ` of `1`, so (51) holds for it with `ϖ = 4 θ`. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_specialUnitaryField_sub_one_le
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], M₀ ≤ N → 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) (hZ₀ : fieldStar Z₀ = Z₀)
        (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι)) (θ : ℝ),
        (∀ l, ‖Z₀ l‖ ≤ θ) → 4 * θ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N (specialUnitaryField Z₀ hZ₀ ht₀)) p' :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ 2 * (4 * θ) + C₀ * (4 * θ) ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := h𝓐.exists_norm_plaquetteHolonomy_sub_one_le
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hMN hN p' Z₀ hZ₀ ht₀ θ hθ hθϖ ↦
    h N hMN hN p' _ (4 * θ) (fun p _ ↦ ?_) hθϖ⟩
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

/-- **(51) at the double-contour average (0.4) of CMP 109** (the member at `M₀ = 1`,
`isBlockAverage_torusSpecialUnitaryBlockAverageMap`), every dimension and every `n`. -/
theorem exists_norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N W) p' :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι)
    (n := n) (L := L)).exists_norm_plaquetteHolonomy_sub_one_le
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hN ↦ h N (by have := NeZero.pos N; omega) hN⟩

end LatticeGauge
