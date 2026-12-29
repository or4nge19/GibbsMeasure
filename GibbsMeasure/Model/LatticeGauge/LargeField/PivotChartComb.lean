/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CombGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DetExp
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTrace
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The chart hypothesis at the block field: the comb gauge of a double block

YM3_main.tex (upstream `5d883a6`), L38914–38939: "every `P ∈ 𝒬_{k+1}(Y; a_P°, a_P°, a_P°)` has the
block field `V` used above. In fact, with `V₀ = 𝓜^k U`, (II-41-62)
`V = e^{iq} V₀, |q| ≤ C_Q L⁻¹ sup |A′|, |∂V₀ - 1| ≤ 2 L⁻² a_P°`. […] On a double block, the comb
gauge of `V₀` has a real logarithm of norm at most `4π L⁻¹ a_P°`. In this fixed gauge,
`V = e^{iq^h} e^{ia⁰}`, and the logarithm of this product has norm at most
`2 (C_Q + 4π) L⁻¹ a_P° ≤ ς_{0,c}`. This verifies the chart hypothesis uniformly."

* `exists_lift_of_mem_doubleBlockLinks`: every bond of the double block `𝖣_c` of a coarse bond
  `c` lifts to a bond of the integer box of the pair of blocks (`blockBoxLow`, `blockBoxHigh`),
  both endpoints in the box (`N ≥ 3`: the pair does not wrap).
* `exists_exp_eq_gaugeTransform_combGauge`: **the comb gauge of `V₀` on a double block has a real
  logarithm of norm at most `4π L⁻¹ a`** (Lemma I-10-51 at `s = 2L`, `ϖ = 2 L⁻² a`), of
  determinant one.
* `seriesLog_exp_mul_bounds`: the logarithm of `e^{iQ} e^{ia⁰}` is traceless and at most
  `2 (|Q| + |a⁰|)` for `|Q| + |a⁰| ≤ 1/8`.
* `exists_gaugeTransform_expField_of_combGauge`: **from the display (II-41-62) to the chart
  hypothesis**: `V^h = e^{iã}` on `𝖣_c`, `|ã| ≤ 2 (C_Q + 4π) L⁻¹ a ≤ ς_{0,c}` when
  `a ≤ ς_{0,c}/(2 C_Q + 8π)` (eq:potential-background-radius).
* `pivotValue_pivotJacobian_bounds_of_combGauge`: (eq:potential-pivot-bounds) at such a `V`.

Owed (lgt Divergences YM3-STEP-PROGRAMME, R15-2): the display (II-41-62) for the block field
`V = 𝓜^k 𝐔` of `P ∈ 𝒬_{k+1}(Y; a_P°, a_P°, a_P°)`, i.e. Proposition I-27-78 (I-27-82, L38784–38820:
the centered iteration of I-39-36 and its one-step factorization) on the endpoint double-block
towers, and the tower curvature estimate `|∂V₀ - 1| ≤ 2 L⁻² a_P°` for `V₀ = 𝓜^k U`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Real NormedSpace

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The box of a double block -/

section Box

omit [Fintype ι] [LinearOrder ι] in
/-- **The offset of a site of a block pair**: if the block index of `x` along `ν` is `z_ν + j`
(`j ≤ 1`), the offset `(x_ν - L z_ν) mod LN` of `x` from the lower corner `L z` of the block `z`
lies in `[L j, L j + L)` (`N ≥ 3`). -/
theorem emod_mem_of_torusBlockIndex (hN : 3 ≤ N) {x : ι → ZMod (L * N)} {z : ι → ZMod N}
    {ν : ι} {j : ℕ} (hj : j ≤ 1) (h : torusBlockIndex L N x ν = z ν + j) :
    (L : ℤ) * j ≤ (((x ν).val : ℤ) - L * (z ν).val) % (L * N) ∧
      (((x ν).val : ℤ) - L * (z ν).val) % (L * N) < L * j + L := by
  have hL := NeZero.pos L
  have hv := (x ν).val_lt
  have hz := (z ν).val_lt
  have hq : (x ν).val / L = ((z ν).val + j) % N := by
    have h' := congrArg ZMod.val h
    rw [val_torusBlockIndex, ZMod.val_add, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show j < N by omega)] at h'
    exact h'
  have hdiv := Nat.div_add_mod (x ν).val L
  have hmod := Nat.mod_lt (x ν).val hL
  have hLN : (L : ℤ) * N ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hN
    push_cast at h3
    linarith
  have hv' : ((x ν).val : ℤ) < L * N := by exact_mod_cast hv
  set q := (x ν).val / L with hqdef
  set r := (x ν).val % L
  have hvq : ((x ν).val : ℤ) = L * q + r := by exact_mod_cast hdiv.symm
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hz] at hq
    have e : ((x ν).val : ℤ) - L * (z ν).val = r := by rw [hvq, hq]; ring
    rw [e, Int.emod_eq_of_lt (by positivity) (by omega)]
    push_cast
    omega
  · rcases lt_or_ge ((z ν).val + 1) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hq
      have e : ((x ν).val : ℤ) - L * (z ν).val = L + r := by rw [hvq, hq]; push_cast; ring
      rw [e, Int.emod_eq_of_lt (by positivity) (by omega)]
      push_cast
      omega
    · have hzN : (z ν).val = N - 1 := by omega
      have hq0 : q = 0 := by rw [hq, show (z ν).val + 1 = N by omega, Nat.mod_self]
      have e : ((x ν).val : ℤ) - L * (z ν).val = (L + r) - L * N := by
        rw [hvq, hq0, hzN, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e, Int.sub_emod_right, Int.emod_eq_of_lt (by positivity) (by omega)]
      push_cast
      omega

/-- **The bonds of a double block lift to the box of the pair** (`N ≥ 3`, so the pair does not
wrap): a bond `l` of the double block `𝖣_c` (both endpoints in the blocks of `c₋`, `c₊`) is the
image of a bond of `ℤ^ι` with both endpoints in the integer box of the pair
(`blockBoxLow L c₋`, `blockBoxHigh L c₋ c.dir L`): the lift of a site `x` is `L c₋ + D x`,
`D x = (x - L c₋) mod LN` coordinatewise. -/
theorem exists_lift_of_mem_doubleBlockLinks (hN : 3 ≤ N) {c : LatticeLink (ι → ZMod N) ι}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∈ doubleBlockLinks L N c) :
    ∃ m : ι → ℤ, m ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) ∧
      m + Pi.single l.dir 1 ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) ∧
        ZMod.torusCast (L * N) m = l.site := by
  rw [mem_doubleBlockLinks] at hl
  obtain ⟨h₁, h₂⟩ := hl
  have hL := NeZero.pos L
  have hLN : (L : ℤ) * N ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hN
    push_cast at h3
    linarith
  have hlow : ∀ ν, blockBoxLow L c.site ν = (L : ℤ) * (c.site ν).val := fun ν ↦ by
    simp only [blockBoxLow, blockCentreLift]
    push_cast
    ring
  let D : (ι → ZMod (L * N)) → ι → ℤ := fun x ν ↦
    (((x ν).val : ℤ) - L * (c.site ν).val) % (L * N)
  have hbox : ∀ x : ι → ZMod (L * N), (torusBlockIndex L N x = c.site ∨
      torusBlockIndex L N x = c.site + Pi.single c.dir 1) → ∀ ν, (0 : ℤ) ≤ D x ν ∧
        D x ν < L + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν := by
    intro x hx ν
    obtain ⟨j, hj1, hjx, hjν⟩ : ∃ j : ℕ, j ≤ 1 ∧ torusBlockIndex L N x ν = c.site ν + j ∧
        (L : ℤ) * j ≤ (Pi.single c.dir (L : ℤ) : ι → ℤ) ν := by
      rcases hx with hx | hx
      · exact ⟨0, by omega, by rw [hx]; simp, by
          by_cases hν : ν = c.dir
          · subst hν; simp
          · simp [Pi.single_eq_of_ne hν]⟩
      · by_cases hν : ν = c.dir
        · subst hν
          exact ⟨1, le_rfl, by rw [hx]; simp, by simp⟩
        · exact ⟨0, by omega, by rw [hx]; simp [Pi.single_eq_of_ne hν], by
            simp [Pi.single_eq_of_ne hν]⟩
    have h := emod_mem_of_torusBlockIndex hN hj1 hjx
    have hj0 : (0 : ℤ) ≤ L * j := by positivity
    simp only [D]
    exact ⟨by omega, by omega⟩
  have hmem : ∀ x : ι → ZMod (L * N), (torusBlockIndex L N x = c.site ∨
      torusBlockIndex L N x = c.site + Pi.single c.dir 1) →
        blockBoxLow L c.site + D x ∈
          integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) := by
    intro x hx ν
    have h := hbox x hx ν
    have hhigh : blockBoxHigh L c.site c.dir L ν =
        blockBoxLow L c.site ν + (L - 1) + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν := by
      simp only [blockBoxHigh, blockBoxLow, blockCentreLift]
      have : (L / 2 : ℕ) ≤ L := Nat.div_le_self L 2
      push_cast
      ring
    rw [Pi.add_apply, hhigh]
    constructor <;> omega
  have hcast : ∀ x : ι → ZMod (L * N), ZMod.torusCast (L * N) (blockBoxLow L c.site + D x) = x :=
    fun x ↦ funext fun ν ↦ by
      simp only [D]
      rw [ZMod.torusCast_apply, Pi.add_apply, hlow, Int.cast_add,
        show ((L : ℤ) * N) = ((L * N : ℕ) : ℤ) by push_cast; ring, ZMod.intCast_mod]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hD : D (l.site + Pi.single l.dir 1) = D l.site + Pi.single l.dir 1 := funext fun ν ↦ by
    set v := (l.site ν).val
    set P : ℤ := L * (c.site ν).val
    set δ : ℤ := (Pi.single l.dir (1 : ℤ) : ι → ℤ) ν
    have hδ : δ = 0 ∨ δ = 1 := by
      by_cases hν : ν = l.dir
      · subst hν; simp [δ]
      · simp [δ, Pi.single_eq_of_ne hν]
    have hval : (((l.site + Pi.single l.dir 1 : ι → ZMod (L * N)) ν).val : ℤ) =
        ((v : ℤ) + δ) % (L * N) := by
      have e : (l.site + Pi.single l.dir 1 : ι → ZMod (L * N)) ν =
          (((v : ℤ) + δ : ℤ) : ZMod (L * N)) := by
        have hδc : ((δ : ℤ) : ZMod (L * N)) =
            (Pi.single l.dir (1 : ZMod (L * N)) : ι → _) ν := by
          by_cases hν : ν = l.dir
          · subst hν; simp [δ]
          · simp [δ, Pi.single_eq_of_ne hν]
        rw [Int.cast_add, hδc, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.add_apply]
      rw [e, ZMod.val_intCast]
      push_cast
      rfl
    have hb := hbox l.site h₁ ν
    have hsingle : (Pi.single c.dir (L : ℤ) : ι → ℤ) ν ≤ L := by
      by_cases hν : ν = c.dir
      · subst hν; simp
      · simp [Pi.single_eq_of_ne hν]
    change ((((l.site + Pi.single l.dir 1 : ι → ZMod (L * N)) ν).val : ℤ) - P) % (L * N) =
      (v - P) % (L * N) + δ
    rw [hval]
    have key : ((v + δ) % (L * N) - P) % (L * N) = ((v - P) % (L * N) + δ) % (L * N) := by
      change Int.ModEq _ _ _
      calc (v + δ) % (L * N) - P ≡ v + δ - P [ZMOD (L * N)] :=
            (Int.mod_modEq _ _).sub_right _
        _ = (v - P) + δ := by ring
        _ ≡ (v - P) % (L * N) + δ [ZMOD (L * N)] := ((Int.mod_modEq _ _).symm).add_right _
    have hb' : (0 : ℤ) ≤ (v - P) % (L * N) ∧
        (v - P) % (L * N) < L + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν := hb
    rw [key, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨blockBoxLow L c.site + D l.site, hmem _ h₁, ?_, hcast _⟩
  rw [add_assoc, ← hD]
  convert hmem _ h₂ using 2

end Box

/-! ### The logarithm of the gauged block field -/

section Chart

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The logarithm of `e^{iQ} e^{ia⁰}`** (L38934–38936: "`V = e^{iq^h} e^{ia⁰}`, and the
logarithm of this product has norm at most `2 (C_Q + 4π) L⁻¹ a_P°`"): for a traceless `Q`, a
matrix `u = e^{ia⁰}` of determinant `1` and `|Q| + |a⁰| ≤ σ ≤ 1/8`, the product `X = e^{iQ} u` is
within `1` of `1`, its logarithmic series is traceless (`#n ≤ 3`), `e^{log X} = X`, and
`|log X| ≤ 2 σ`. -/
theorem seriesLog_exp_mul_bounds (hn : Fintype.card n < 4) {Q a u : Matrix n n ℂ}
    (hQ : Q.trace = 0) (hu : u.det = 1) (hua : NormedSpace.exp (Complex.I • a) = u) {σ : ℝ}
    (hσ : ‖Q‖ + ‖a‖ ≤ σ) (hσ8 : σ ≤ 1 / 8) :
    ‖NormedSpace.exp (Complex.I • Q) * u - 1‖ < 1 ∧
      (seriesLog ℂ (NormedSpace.exp (Complex.I • Q) * u)).trace = 0 ∧
      NormedSpace.exp (seriesLog ℂ (NormedSpace.exp (Complex.I • Q) * u)) =
        NormedSpace.exp (Complex.I • Q) * u ∧
      ‖seriesLog ℂ (NormedSpace.exp (Complex.I • Q) * u)‖ ≤ 2 * σ := by
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ
  have h1 : ‖NormedSpace.exp (Complex.I • Q) - 1‖ ≤ Real.exp ‖Q‖ - 1 := by
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖u - 1‖ ≤ Real.exp ‖a‖ - 1 := by
    rw [← hua]
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  have h3 : ‖NormedSpace.exp (Complex.I • Q) * u - 1‖ ≤ Real.exp (‖Q‖ + ‖a‖) - 1 := by
    have e : NormedSpace.exp (Complex.I • Q) * u - 1 =
        (NormedSpace.exp (Complex.I • Q) - 1) * (u - 1) + (NormedSpace.exp (Complex.I • Q) - 1) +
          (u - 1) := by noncomm_ring
    rw [e, Real.exp_add]
    have hm := norm_mul_le (NormedSpace.exp (Complex.I • Q) - 1) (u - 1)
    have h₀ := norm_nonneg (NormedSpace.exp (Complex.I • Q) - 1)
    have h₀' := norm_nonneg (u - 1)
    have hQ1 := Real.add_one_le_exp ‖Q‖
    have ha1 := Real.add_one_le_exp ‖a‖
    refine (norm_add₃_le).trans ?_
    nlinarith [norm_nonneg Q, norm_nonneg a]
  have hexp : Real.exp σ - 1 ≤ σ + σ ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := σ) (by rw [abs_of_nonneg hσ0]; linarith)
    linarith [(abs_le.1 this).2]
  have ht : ‖NormedSpace.exp (Complex.I • Q) * u - 1‖ ≤ 9 / 8 * σ := by
    refine h3.trans ?_
    have := Real.exp_le_exp.2 hσ
    nlinarith
  have hlt : ‖NormedSpace.exp (Complex.I • Q) * u - 1‖ < 1 := by linarith
  have hdet : (NormedSpace.exp (Complex.I • Q) * u).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_exp_l2Op, hu, Matrix.trace_smul, hQ, smul_zero,
      Complex.exp_zero, one_mul]
  refine ⟨hlt, Matrix.trace_seriesLog_eq_zero_of_det_eq_one hlt hdet hn, exp_seriesLog hlt,
    ?_⟩
  refine (NormedSpace.norm_seriesLog_le hlt).trans ?_
  set t := ‖NormedSpace.exp (Complex.I • Q) * u - 1‖
  have ht0 : 0 ≤ t := norm_nonneg _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The comb gauge of the real block field on a double block** (L38929–38930: "On a double
block, the comb gauge of `V₀` has a real logarithm of norm at most `4π L⁻¹ a_P°`"; Lemma I-10-51
with `s = 2L`, `ϖ = 2 L⁻² a`, three dimensions): for a special unitary `V₀` whose plaquettes in the
box of the pair of `c` are within `2 L⁻² a` of `1` (`8 a < L`), the comb gauge `h` from the centre
of `c₋` gives, on every bond `l` of `𝖣_c`, `V₀^h(l) = e^{i a⁰}` with `|a⁰| ≤ 4π L⁻¹ a` and
`det V₀^h(l) = 1`. -/
theorem exists_exp_eq_gaugeTransform_combGauge (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    {a : ℝ} (ha : 0 ≤ a) (ha8 : 8 * a < L)
    {V₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι}
    (hV₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V₀)
          ⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 2 * a / L ^ 2)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∈ doubleBlockLinks L N c) :
    ∃ a₀ : Matrix n n ℂ, NormedSpace.exp (Complex.I • a₀) =
        ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList (ZMod.torusCast (L * N) (blockCentreLift L c.site))
            (toUnitaryField V₀)) (toUnitaryField V₀) l : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) ∧ ‖a₀‖ ≤ 4 * π * a / L ∧
      (((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList (ZMod.torusCast (L * N) (blockCentreLift L c.site))
            (toUnitaryField V₀)) (toUnitaryField V₀) l : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)).det = 1 := by
  have hL := NeZero.pos L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hLN : (L : ℤ) * N ≥ 3 * L := by
    have h3 : ((L * 3 : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left L hN
    push_cast at h3
    linarith
  have h2L : 2 * (L / 2 : ℕ) ≤ L := Nat.mul_div_le L 2
  have h2L' : L ≤ 2 * (L / 2 : ℕ) + 1 := by omega
  obtain ⟨m, hm, hm', hml⟩ := exists_lift_of_mem_doubleBlockLinks hN hl
  have hl' : l = ⟨ZMod.torusCast (L * N) m, l.dir⟩ := by rw [hml]
  have hy : blockCentreLift L c.site ∈
      integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) := fun ν ↦ by
    have : (0 : ℤ) ≤ (Pi.single c.dir (L : ℤ) : ι → ℤ) ν := by
      by_cases hν : ν = c.dir
      · subst hν; simp
      · simp [Pi.single_eq_of_ne hν]
    simp only [blockBoxLow, blockBoxHigh]
    omega
  have hK : ∀ ν, 2 * (blockBoxHigh L c.site c.dir L ν - blockCentreLift L c.site ν) <
      ((L * N : ℕ) : ℤ) ∧ 2 * (blockCentreLift L c.site ν - blockBoxLow L c.site ν) <
        ((L * N : ℕ) : ℤ) := fun ν ↦ by
    have : (Pi.single c.dir (L : ℤ) : ι → ℤ) ν ≤ L := by
      by_cases hν : ν = c.dir
      · subst hν; simp
      · simp [Pi.single_eq_of_ne hν]
    simp only [blockBoxLow, blockBoxHigh]
    push_cast
    omega
  have hs : ∀ ν, blockBoxHigh L c.site c.dir L ν - blockBoxLow L c.site ν ≤ ((2 * L : ℕ) : ℤ) :=
    fun ν ↦ by
      have : (Pi.single c.dir (L : ℤ) : ι → ℤ) ν ≤ L := by
        by_cases hν : ν = c.dir
        · subst hν; simp
        · simp [Pi.single_eq_of_ne hν]
      simp only [blockBoxLow, blockBoxHigh]
      push_cast
      omega
  have hϖ : (0 : ℝ) ≤ 2 * a / L ^ 2 := by positivity
  have h2 : 2 * ((2 * L : ℕ) : ℝ) * (2 * a / L ^ 2) < 2 := by
    push_cast
    rw [show 2 * (2 * (L : ℝ)) * (2 * a / L ^ 2) = 8 * a / L by field_simp; ring,
      div_lt_iff₀ hL0]
    linarith
  obtain ⟨hexp, hnorm⟩ := exp_argSelfAdjoint_gaugeTransform_combGauge hd
    (Finset.nodup_toList (Finset.univ : Finset ι))
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hϖ hV₀ hs h2 hy hK hm hm'
  refine ⟨((Unitary.argSelfAdjoint _ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ),
    by rw [hl']; exact hexp, ?_, ?_⟩
  · rw [hl']
    refine hnorm.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  · have e : combGauge Finset.univ.toList (ZMod.torusCast (L * N) (blockCentreLift L c.site))
        (toUnitaryField V₀) = Matrix.specialUnitaryGroup.toUnitary ∘
          combGauge Finset.univ.toList (ZMod.torusCast (L * N) (blockCentreLift L c.site)) V₀ :=
      funext fun x ↦ (map_pathHolonomy V₀ Matrix.specialUnitaryGroup.toUnitary _ _).symm
    rw [e]
    simp only [gaugeTransform_apply, Function.comp_apply, toUnitaryField, ← map_inv, ← map_mul,
      Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 (SetLike.coe_mem _)).2

/-- **(II-41-62) gives the chart hypothesis on a double block** (YM3_main.tex L38914–38939): if, on
the bonds of the double block `𝖣_c`, the block field is `V = e^{iq} V₀` with `|q| ≤ C_Q L⁻¹ a` and
`V₀` special unitary with `|∂V₀ - 1| ≤ 2 L⁻² a` on the plaquettes of the box of the pair (the
display (II-41-62), `a = a_P°`), and `a ≤ ς_{0,c}/(2 C_Q + 8π)` (eq:potential-background-radius,
L38917–38920), then "in this fixed gauge" — the comb gauge `h` of `V₀` from the centre of `c₋` —
`V^h = e^{iq^h} e^{ia⁰} = e^{iã}` on `𝖣_c` with `ã` the logarithm of the product (`0` off `𝖣_c`) and
`|ã| ≤ 2 (C_Q + 4π) L⁻¹ a ≤ ς_{0,c}`: the hypothesis `hloc` of
`pivotValue_pivotJacobian_bounds_of_gaugeTransform` at `c` ("This verifies the chart hypothesis
uniformly"). Three dimensions, `#n ≤ 3` (`G = SU(2)`), `N ≥ 3`. The display (II-41-62) itself, for
`V = 𝓜^k 𝐔` of `P ∈ 𝒬_{k+1}(Y; a_P°, a_P°, a_P°)`, is Proposition I-27-78 (I-27-82) on the endpoint
double-block towers with the tower estimate for `U`; owed (lgt Divergences YM3-STEP-PROGRAMME,
R15-2). -/
theorem exists_gaugeTransform_expField_of_combGauge (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) {CQ a : ℝ} (hCQ : 0 ≤ CQ) (ha : 0 ≤ a)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) L / (2 * CQ + 8 * π))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    {V₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {q : Form ι n (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (hV : ∀ l ∈ doubleBlockLinks L N c,
      V l = expUnit (Complex.I • (q l : Matrix n n ℂ)) * Unitary.toUnits (toUnitaryField V₀ l))
    (hq : ∀ l ∈ doubleBlockLinks L N c, ‖q l‖ ≤ CQ * a / L)
    (hV₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V₀)
          ⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 2 * a / L ^ 2) :
    ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)) (ã : Form ι n (ι → ZMod (L * N))),
      ‖ã‖ ≤ 2 * (CQ + 4 * π) * a / L ∧
        2 * (CQ + 4 * π) * a / L ≤ pivotChartRadius (Fintype.card ι) L ∧
      ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
          expField (fun l ↦ (ã l : Matrix n n ℂ)) l := by
  classical
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hς := pivotChartRadius_le (Fintype.card ι) L
  have hr := averageLogRadius_le (Fintype.card ι) L
  have hς0 := pivotChartRadius_pos (Fintype.card ι) L
  have hden : 0 < 2 * CQ + 8 * π := by positivity
  have haς' : a * (2 * CQ + 8 * π) ≤ pivotChartRadius (Fintype.card ι) L :=
    (le_div_iff₀ hden).1 haς
  have hbound : 2 * (CQ + 4 * π) * a / L ≤ pivotChartRadius (Fintype.card ι) L := by
    rw [div_le_iff₀ hL0]
    nlinarith
  have hσ8 : (CQ + 4 * π) * a / L ≤ 1 / 8 := by
    have : 2 * ((CQ + 4 * π) * a / L) ≤ 1 / 32 := by
      calc 2 * ((CQ + 4 * π) * a / L) = 2 * (CQ + 4 * π) * a / L := by ring
        _ ≤ 1 / 32 := by linarith
    linarith
  have ha8 : 8 * a < L := by
    have : a * (8 * π) ≤ 1 / 32 := by nlinarith [pi_pos]
    nlinarith [pi_gt_three]
  set h := combGauge Finset.univ.toList (ZMod.torusCast (L * N) (blockCentreLift L c.site))
    (toUnitaryField V₀) with hh
  -- the gauged block field on a bond of `𝖣_c` is `e^{i Ad(h) q} V₀^h`
  have hX : ∀ l ∈ doubleBlockLinks L N c,
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        NormedSpace.exp (Complex.I • (tracelessConj n (h l.site : Matrix n n ℂ) (q l) :
          Matrix n n ℂ)) * ((gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) h (toUnitaryField V₀) l :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    intro l hl
    have e1 : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V l = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
            (expField (fun l ↦ (q l : Matrix n n ℂ)) * (Unitary.toUnits ∘ toUnitaryField V₀))
              l := by
      simp only [gaugeTransform_apply]
      rw [hV l hl]
      rfl
    rw [e1, ← congrFun (expField_tracelessConj_mul_gaugeTransform L h
      (Unitary.toUnits ∘ toUnitaryField V₀) q) l]
    simp only [Pi.mul_apply, Units.val_mul, expField, coe_expUnit, gaugeTransform_apply,
      Function.comp_apply, Submonoid.coe_mul]
    rfl
  -- the logarithm of the product on a bond of `𝖣_c`
  have hdata : ∀ l ∈ doubleBlockLinks L N c,
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 ∧
      (seriesLog ℂ ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).trace = 0 ∧
      NormedSpace.exp (seriesLog ℂ ((gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)) = ((gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) :
              Matrix n n ℂ) ∧
      ‖seriesLog ℂ ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
          2 * ((CQ + 4 * π) * a / L) := by
    intro l hl
    obtain ⟨a₀, hexp, hnorm, hdet⟩ := exists_exp_eq_gaugeTransform_combGauge hN hd ha ha8 hV₀ hl
    rw [hX l hl]
    refine seriesLog_exp_mul_bounds hn ?_ hdet hexp ?_ hσ8
    · have hmem := LinearMap.mem_ker.1 (tracelessConj n (h l.site : Matrix n n ℂ) (q l)).2
      rwa [Matrix.traceLinearMap_apply] at hmem
    · have hQ : ‖(tracelessConj n (h l.site : Matrix n n ℂ) (q l) : Matrix n n ℂ)‖ = ‖q l‖ :=
        norm_tracelessConj_unitary _ _
      rw [hQ]
      have h₁ := hq l hl
      calc ‖q l‖ + ‖a₀‖ ≤ CQ * a / L + 4 * π * a / L := add_le_add h₁ hnorm
        _ = (CQ + 4 * π) * a / L := by ring
  have hB0 : 0 ≤ 2 * (CQ + 4 * π) * a / L :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [pi_pos])) ha) hL0.le
  refine ⟨h, fun l ↦ if hl : l ∈ doubleBlockLinks L N c then
    ⟨(-Complex.I) • seriesLog ℂ ((gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ), by
      rw [tracelessSubmodule, LinearMap.mem_ker, map_smul, Matrix.traceLinearMap_apply,
        (hdata l hl).2.1, smul_zero]⟩ else 0, ?_, hbound, fun l hl ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hB0).2 fun l ↦ ?_
    by_cases hl : l ∈ doubleBlockLinks L N c
    · simp only [hl, ↓reduceDIte]
      rw [← Submodule.norm_coe, Submodule.coe_mk, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (hdata l hl).2.2.2.trans (le_of_eq (by ring))
    · simp only [hl, ↓reduceDIte, norm_zero]
      exact hB0
  · refine Units.ext ?_
    simp only [expField, coe_expUnit, hl, ↓reduceDIte, Submodule.coe_mk]
    rw [smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
      one_smul, (hdata l hl).2.2.1]

/-- **(eq:potential-pivot-bounds) at the block field, from (II-41-62)** (L38914–38939 with
L38842–38861): if the block field is `V = e^{iq} V₀` with `|q| ≤ C_Q L⁻¹ a`, `V₀` special unitary
with `|∂V₀ - 1| ≤ 2 L⁻² a` on the plaquettes of every double block, and
`a ≤ ς_{0,c}/(2 C_Q + 8π)`, the pivot value and Jacobian of `V` obey (eq:potential-pivot-bounds) at
`r₁ = r_*/40` (`pivotValue_pivotJacobian_bounds_of_gaugeTransform` with the chart hypothesis of
`exists_gaugeTransform_expField_of_combGauge`). Reduction to the display (II-41-62), owed for
`V = 𝓜^k 𝐔` (R15-2). -/
theorem pivotValue_pivotJacobian_bounds_of_combGauge [Nonempty n] (hL : Odd L) (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) {CQ a : ℝ} (hCQ : 1 ≤ CQ) (ha : 0 ≤ a)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) L / (2 * CQ + 8 * π))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    {V₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {q : Form ι n (ι → ZMod (L * N))}
    (hV : ∀ l, V l = expUnit (Complex.I • (q l : Matrix n n ℂ)) *
      Unitary.toUnits (toUnitaryField V₀ l))
    (hq : ∀ l, ‖q l‖ ≤ CQ * a / L)
    (hV₀ : ∀ (c : LatticeLink (ι → ZMod N) ι) (p : LatticePlaquette (ι → ℤ) ι),
      p.site ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V₀)
          ⟨ZMod.torusCast (L * N) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 2 * a / L ^ 2)
    {r₁ s₃ ρ₃ CP rP : ℝ} (hr₁ : r₁ = averageLogRadius (Fintype.card ι) L / 40)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hCP : CP = max CQ (2 * (L : ℝ) ^ 2 / r₁)) (hrP : rP = s₃ / 2 / (2 * CP))
    {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP) (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotValue L N V 𝒜 c‖ ≤ 2 * CP * ‖𝒜‖ ∧ 2 * CP * ‖𝒜‖ ≤ 1 ∧
      ‖pivotJacobian L N V 𝒜 c‖ ≤ ‖𝒜‖ / (4 * rP) ∧ ‖𝒜‖ / (4 * rP) < 1 / 4 := by
  refine pivotValue_pivotJacobian_bounds_of_gaugeTransform hL hN hd (fun c' ↦ ?_) hr₁ hs₃ hρ₃
    hCP hrP hCQ h𝒜 c
  obtain ⟨h, ã, hã, hbd, heq⟩ := exists_gaugeTransform_expField_of_combGauge hN hd hn
    (by linarith) ha haς (V := V) (V₀ := V₀) (q := q) (c := c') (fun l _ ↦ hV l)
    (fun l _ ↦ hq l) (hV₀ c')
  exact ⟨h, ã, hã.trans hbd, heq⟩

end Chart

end LatticeGauge.LargeField
