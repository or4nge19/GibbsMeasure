/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoulombGaugeChart
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.TorusCutoff

/-!
# The local Coulomb gauge from plaquette smallness on a box

rs17 solution §51.4: a gauge field whose plaquettes are within `ε / m²` of `1` on a box of side
of order `m` has, on a smaller box, a gauge in which its logarithm `B` is in the Coulomb gauge,
`d₀* B = 0`, with `‖B‖_∞ ≤ C ε / m`. The construction: the axial gauge of the box
(`exists_cornerBoxAxialGauge`), the argument field `A = arg V` of the axial field, cut off by
`torusCutoff` and transplanted to an auxiliary torus of side of order `m`, and the nonlinear
Coulomb gauge there (`exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero`).

## Main statements

* `norm_curlC_argSelfAdjoint_le`: **rs17 (51.13)**, curl part: the argument field `arg V` of a
  unitary field near `1` on the links of a plaquette has
  `‖curl (arg V)(p)‖ ≤ ‖V(∂p) - 1‖ + 12 (π β / 2)²` if `‖V - 1‖ ≤ β`, `2 π β ≤ 1`, there
  (`norm_curlC_le_of_expField`, CMP 98 (49));
* `curlC_smul_site`, `norm_curlC_smul_site_le`: the product rule of a cutoff and
  `‖curl (χ F)‖ ≤ κ + 2 w a` (rs17 (51.14));
* the chart `y ↦ x₀ + ⌊y⌉` of the auxiliary torus `(ℤ/M)^ι` into `(ℤ/n)^ι` (`⌊·⌉` the minimal
  representative, `ZMod.valMinAbs`) and its inverse `z ↦ ⌊z - x₀⌉`: unit steps
  (`add_valMinAbs_add_single`, `intCast_valMinAbs_add_single_sub`), inversion
  (`add_valMinAbs_intCast_valMinAbs_sub`), the corner box (`exists_cornerBoxSite_eq_add_valMinAbs`);
* `exists_transplant_argSelfAdjoint`: the argument field of the axial gauge, cut off and
  transplanted to the auxiliary torus of side `2 K + 4`, `K = (R + 2) m`:
  `‖A_c‖_X ≤ C_A ε` (rs17 (51.13)–(51.14));
* `exists_local_logCoulombGauge_of_plaquette_le`: **rs17 (51.15)**, the local Coulomb gauge:
  `U^g = exp (i B)` within `R m + 1` of `x₀`, `B` self-adjoint, `‖B‖_∞ ≤ C ε / m`, `d₀* B = 0`
  within `R m`, from plaquettes within `ε / m²` of `1` on the box of side `2 (R + 2) m + 2`;
  `C`, `ε₀` depend on `A`, `d`, `R` only;
* `exists_local_gauge_linkDivergence_le`: **rs17 (51.15)–(51.16)**, the local hypotheses of the
  scalar multiscale estimates: `‖U^g - 1‖ ≤ C ε / m` within `R m + 1` and the quadratic link
  divergence `‖d₀* U^g‖ ≤ C ε² / m²` within `R m` (`norm_divergence_exp_le_of_divergence_eq_zero`).

The chart is the expression `x₀ + ⌊y⌉`, not a new definition. It is not an instance of the
FBM1 §3.3 chart `chartSite` (`Model/ChamberDirac/TorusChart`), nor conversely: `chartSite` reads
the representative `val y ∈ [0, 2 w)` from a block-aligned corner through a homomorphism
`ℤ^{n+1} →+ X` (the chamber of a fold, aligned blocks of side `a`, side `2 w`), so at the cast it
is `y ↦ c + val y`, which differs from `x₀ + ⌊y⌉` wherever `val y > M / 2`; here the box is
centred at `x₀`, any `ι`, any side `M`, and no alignment or fold is needed.
-/

@[expose] public section

open Complex NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The argument field of a unitary field near `1` -/

section Arg

variable [LinearOrder ι] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- `exp (i arg u) = u` for a unitary `u` within `2` of `1`. -/
theorem exp_I_smul_argSelfAdjoint {u : unitary A} (hu : ‖(u : A) - 1‖ < 2) :
    exp (I • (Unitary.argSelfAdjoint u : A)) = u := by
  have h := congrArg (fun v : unitary A ↦ (v : A)) (expUnitary_argSelfAdjoint hu)
  simpa [selfAdjoint.expUnitary_coe] using h

/-- `exp (-(i arg u)) = u⋆` for a unitary `u` within `2` of `1`. -/
theorem exp_neg_I_smul_argSelfAdjoint {u : unitary A} (hu : ‖(u : A) - 1‖ < 2) :
    exp (-(I • (Unitary.argSelfAdjoint u : A))) = star (u : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h1 : exp (-(I • (Unitary.argSelfAdjoint u : A))) * exp (I • (Unitary.argSelfAdjoint u : A))
      = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
      NormedSpace.exp_zero]
  rw [exp_I_smul_argSelfAdjoint hu] at h1
  calc exp (-(I • (Unitary.argSelfAdjoint u : A))) =
        exp (-(I • (Unitary.argSelfAdjoint u : A))) * ((u : A) * star (u : A)) := by
        rw [Unitary.mul_star_self_of_mem u.2, mul_one]
    _ = star (u : A) := by rw [← mul_assoc, h1, one_mul]

/-- **rs17 (51.13), curl part**: for a unitary field `V` within `β` of `1` on the links of a
plaquette, `2 π β ≤ 1`, the argument field `arg V` (self-adjoint, `exp (i arg V) = V`) has
`‖curl (arg V)(p)‖ ≤ ‖V(∂p) - 1‖ + 12 (π β / 2)²`, from `‖arg V‖ ≤ (π / 2) ‖V - 1‖`
(`Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one`) and `norm_curlC_le_of_expField`. -/
theorem norm_curlC_argSelfAdjoint_le (V : LatticeLink X ι → unitary A) (p : LatticePlaquette X ι)
    {β : ℝ} (hβ : 2 * π * β ≤ 1)
    (hV : ∀ l ∈ pathLinks e p.site (plaquetteWord p), ‖(V l : A) - 1‖ ≤ β) :
    ‖curlC e (fun l ↦ (Unitary.argSelfAdjoint (V l) : A)) p‖ ≤
      ‖((plaquetteHolonomy e V p : unitary A) : A) - 1‖ + 12 * (π / 2 * β) ^ 2 := by
  have hmem : ⟨p.site, p.dir1⟩ ∈ pathLinks e p.site (plaquetteWord p) ∧
      ⟨p.site + e p.dir1, p.dir2⟩ ∈ pathLinks e p.site (plaquetteWord p) ∧
      ⟨p.site + e p.dir2, p.dir1⟩ ∈ pathLinks e p.site (plaquetteWord p) ∧
      ⟨p.site, p.dir2⟩ ∈ pathLinks e p.site (plaquetteWord p) := by
    have e1 : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
    simp [pathLinks, plaquetteWord, stepLink, stepTarget, e1]
  have hβ2 : β < 2 := by have := Real.pi_gt_three; nlinarith
  have h2 (l : LatticeLink X ι) (hl : l ∈ pathLinks e p.site (plaquetteWord p)) :
      ‖(V l : A) - 1‖ < 2 := (hV l hl).trans_lt hβ2
  have h := norm_curlC_le_of_expField e (fun l ↦ (Unitary.argSelfAdjoint (V l) : A)) p
    (r := π / 2 * β) (fun l hl ↦ (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (V l)).trans
      (mul_le_mul_of_nonneg_left (hV l hl) (by positivity))) (by nlinarith)
  rw [coe_plaquetteHolonomy_expField, exp_I_smul_argSelfAdjoint (h2 _ hmem.1),
    exp_I_smul_argSelfAdjoint (h2 _ hmem.2.1), exp_neg_I_smul_argSelfAdjoint (h2 _ hmem.2.2.1),
    exp_neg_I_smul_argSelfAdjoint (h2 _ hmem.2.2.2)] at h
  have hhol : ((plaquetteHolonomy e V p : unitary A) : A) = (V ⟨p.site, p.dir1⟩ : A) *
      (V ⟨p.site + e p.dir1, p.dir2⟩ : A) * star (V ⟨p.site + e p.dir2, p.dir1⟩ : A) *
      star (V ⟨p.site, p.dir2⟩ : A) := rfl
  rw [hhol]
  refine h.trans (le_of_eq ?_)
  ring

end Arg

/-! ### Cutting off a field -/

section Cutoff

variable [LinearOrder ι] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The curl of a field cut off by a site function** (the product rule of rs17 (51.14)):
`curl (χ F)(p) = χ(x) curl F(p) + (χ(x + e₁) - χ(x)) F(x + e₁, 2) - (χ(x + e₂) - χ(x)) F(x + e₂, 1)`
at `p = (x, 1, 2)`: exactly two first differences of `χ`, each against a value of `F`. -/
theorem curlC_smul_site (χ : X → ℝ) (F : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlC e (fun l ↦ χ l.site • F l) p = χ p.site • curlC e F p +
      (χ (p.site + e p.dir1) - χ p.site) • F ⟨p.site + e p.dir1, p.dir2⟩ -
      (χ (p.site + e p.dir2) - χ p.site) • F ⟨p.site + e p.dir2, p.dir1⟩ := by
  simp only [curlC, curl_apply, sub_smul, smul_sub, smul_add]
  abel

/-- **The cut-off field in the curl-aware norm** (rs17 (51.14)): for `0 ≤ χ ≤ 1` with first
differences at most `w`, `‖F‖_∞ ≤ a`, and `‖curl F(p)‖ ≤ κ` wherever `χ(p) ≠ 0`,
`‖curl (χ F)(p)‖ ≤ κ + 2 w a` (`curlC_smul_site`). -/
theorem norm_curlC_smul_site_le (χ : X → ℝ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) {w : ℝ}
    (hdχ : ∀ x μ, |χ (x + e μ) - χ x| ≤ w) (F : LatticeLink X ι → A) {a κ : ℝ}
    (hF : ∀ l, ‖F l‖ ≤ a) (hκ : 0 ≤ κ) (p : LatticePlaquette X ι)
    (hc : χ p.site ≠ 0 → ‖curlC e F p‖ ≤ κ) :
    ‖curlC e (fun l ↦ χ l.site • F l) p‖ ≤ κ + 2 * w * a := by
  rw [curlC_smul_site]
  have h1 : ‖χ p.site • curlC e F p‖ ≤ κ := by
    by_cases h : χ p.site = 0
    · rw [h, zero_smul, norm_zero]
      exact hκ
    · rw [norm_smul, Real.norm_of_nonneg (hχ0 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)).trans (hc h)
  have h2 (y : X) (μ : ι) (l : LatticeLink X ι) : ‖(χ (y + e μ) - χ y) • F l‖ ≤ w * a := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hdχ y μ) (hF l) (norm_nonneg _) ((abs_nonneg _).trans (hdχ y μ))
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith [h2 p.site p.dir1 ⟨p.site + e p.dir1, p.dir2⟩,
    h2 p.site p.dir2 ⟨p.site + e p.dir2, p.dir1⟩]

end Cutoff

/-! ### The chart of an auxiliary torus around a site -/

section Chart

variable [Fintype ι] [DecidableEq ι] {n M : ℕ} [NeZero n] [NeZero M]

omit [CStarAlgebra A] [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- A residue `a + k` whose minimal representative `a.valMinAbs + k` is less than half the
modulus has that representative: `(a + k).valMinAbs = a.valMinAbs + k`. -/
theorem _root_.ZMod.valMinAbs_add_intCast_of_two_mul_natAbs_lt (a : ZMod M) {k : ℤ}
    (h : 2 * (a.valMinAbs + k).natAbs < M) : (a + k).valMinAbs = a.valMinAbs + k := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_⟩
  rw [Set.mem_Ioc]
  rcases Int.natAbs_eq (a.valMinAbs + k) with hk | hk <;> omega

omit [CStarAlgebra A] [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- The minimal representative of a small integer is the integer. -/
theorem _root_.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt {k : ℤ} (h : 2 * k.natAbs < M) :
    ((k : ZMod M)).valMinAbs = k := by
  have := ZMod.valMinAbs_add_intCast_of_two_mul_natAbs_lt (0 : ZMod M) (k := k)
  simpa [ZMod.valMinAbs_zero] using this (by simpa [ZMod.valMinAbs_zero] using h)

omit [CStarAlgebra A] [Fintype ι] [NeZero n] in
/-- **The chart takes a unit step to a unit step** away from the antipode of the auxiliary
torus: `x₀ + ⌊y + e_μ⌉ = x₀ + ⌊y⌉ + e_μ` for the minimal representatives `⌊·⌉`. -/
theorem add_valMinAbs_add_single (x₀ : ι → ZMod n) (y : ι → ZMod M) (μ : ι)
    (h : 2 * ((y μ).valMinAbs + 1).natAbs < M) :
    (fun ν ↦ x₀ ν + (((y + Pi.single μ 1 : ι → ZMod M) ν).valMinAbs : ZMod n)) =
      (fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n)) + Pi.single μ 1 := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have h1 := ZMod.valMinAbs_add_intCast_of_two_mul_natAbs_lt (y ν) (k := 1) (by simpa using h)
    simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_one] at h1 ⊢
    rw [h1]
    push_cast
    ring
  · simp [Pi.single_eq_of_ne hν]

omit [CStarAlgebra A] [Fintype ι] [NeZero M] in
/-- **The inverse chart takes a unit step to a unit step** near `x₀`:
`⌊z + t e_μ - x₀⌉ = ⌊z - x₀⌉ + t e_μ` in the auxiliary torus, for `t = ± 1`. -/
theorem intCast_valMinAbs_add_single_sub (x₀ z : ι → ZMod n) (μ : ι) {t : ℤ}
    (h : 2 * ((z μ - x₀ μ).valMinAbs + t).natAbs < n) :
    (fun ν ↦ ((((z + Pi.single μ (t : ZMod n) : ι → ZMod n) ν - x₀ ν).valMinAbs : ℤ) :
      ZMod M)) =
      (fun ν ↦ (((z ν - x₀ ν).valMinAbs : ℤ) : ZMod M)) + Pi.single μ (t : ZMod M) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have h1 := ZMod.valMinAbs_add_intCast_of_two_mul_natAbs_lt (z ν - x₀ ν) (k := t) h
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [show z ν + (t : ZMod n) - x₀ ν = z ν - x₀ ν + t by ring, h1]
    push_cast
    ring
  · simp [Pi.single_eq_of_ne hν]

omit [CStarAlgebra A] [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- **The chart inverts the inverse chart** on the sites of `x₀ + ⌊M/2⌋`-neighbourhood:
`x₀ + ⌊⌊z - x₀⌉⌉ = z` if every `2 |⌊z_ν - x₀_ν⌉| < M`. -/
theorem add_valMinAbs_intCast_valMinAbs_sub (x₀ z : ι → ZMod n)
    (h : ∀ ν, 2 * (z ν - x₀ ν).valMinAbs.natAbs < M) :
    (fun ν ↦ x₀ ν + ((((((z ν - x₀ ν).valMinAbs : ℤ) : ZMod M)).valMinAbs : ℤ) : ZMod n)) = z := by
  funext ν
  rw [ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt (h ν), ZMod.coe_valMinAbs]
  ring

omit [CStarAlgebra A] [Fintype ι] [DecidableEq ι] [NeZero n] [NeZero M] in
/-- **The chart lands in the corner box**: a site `x₀ + ⌊y⌉` with every `|⌊y_ν⌉| ≤ K` is a site
`cornerBoxSite (x₀ - K) i` of the box of side `2 K + 2`, with `i ν + 1 < 2 K + 2`. -/
theorem exists_cornerBoxSite_eq_add_valMinAbs (x₀ : ι → ZMod n) {K : ℕ} (y : ι → ZMod M)
    (hy : ∀ ν, (y ν).valMinAbs.natAbs ≤ K) :
    ∃ i : ι → Fin (2 * K + 2), cornerBoxSite (fun ν ↦ x₀ ν - (K : ZMod n)) i =
      (fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n)) ∧ ∀ ν, (i ν : ℕ) + 1 < 2 * K + 2 := by
  refine ⟨fun ν ↦ ⟨((y ν).valMinAbs + K).toNat, by have := hy ν; omega⟩, ?_,
    fun ν ↦ by have := hy ν; simp only; omega⟩
  funext ν
  have h0 : 0 ≤ (y ν).valMinAbs + K := by have := hy ν; omega
  have e : ((((y ν).valMinAbs + K).toNat : ℕ) : ZMod n) = (((y ν).valMinAbs + K : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  simp only [cornerBoxSite, e, Int.cast_add, Int.cast_natCast]
  ring

omit [CStarAlgebra A] [DecidableEq ι] [NeZero n] in
/-- The cutoff `torusCutoff W r x` vanishes at `z` unless every `|z_ν - x_ν| ≤ r + W - 1`. -/
theorem natAbs_valMinAbs_le_of_torusCutoff_ne_zero {W r : ℕ} {x z : ι → ZMod M}
    (h : torusCutoff W r x z ≠ 0) (ν : ι) : (z ν - x ν).valMinAbs.natAbs ≤ r + (W - 1) := by
  by_contra hlt
  push Not at hlt
  exact h (Finset.prod_eq_zero (Finset.mem_univ ν) (smoothWindow_eq_zero hlt))

end Chart

/-! ### The local Coulomb gauge -/

section Local

variable [Fintype ι] [LinearOrder ι]

/-- The adjoint of `exp (i a)` for self-adjoint `a` is `exp (-(i a))`. -/
theorem star_exp_I_smul_of_isSelfAdjoint {a : A} (ha : IsSelfAdjoint a) :
    star (exp (I • a)) = exp (-(I • a)) := by
  rw [star_exp, star_smul, Complex.star_def, Complex.conj_I, ha.star_eq, neg_smul]

/-- **The transplanted argument field has a small curl** (rs17 (51.13) on the auxiliary torus):
if a unitary field `V` on `(ℤ/n)^ι` is within `β` of `1` on the links `(x₀ + ⌊y⌉, μ)` with every
`|⌊y_ν⌉| ≤ K`, `2 π β ≤ 1`, and its plaquettes at these sites are within `δ` of `1`, then the
field `F(y, μ) = arg V (x₀ + ⌊y⌉, μ)` (`0` off `|⌊y⌉| ≤ K`) on the auxiliary torus `(ℤ/M)^ι`,
`2 K < M`, has `‖curl F(q)‖ ≤ δ + 12 (π β / 2)²` at the plaquettes based at `|⌊y⌉| < K`
(`add_valMinAbs_add_single`, `norm_curlC_argSelfAdjoint_le`). -/
theorem norm_curlC_transplant_le {n M : ℕ} [NeZero n] [NeZero M] (x₀ : ι → ZMod n)
    (V : LatticeLink (ι → ZMod n) ι → unitary A) {K : ℕ} (hKM : 2 * K < M) {β δ : ℝ}
    (hβπ : 2 * π * β ≤ 1)
    (hbox : ∀ y : ι → ZMod M, (∀ ν, (y ν).valMinAbs.natAbs ≤ K) → ∀ μ,
      ‖(V ⟨fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n), μ⟩ : A) - 1‖ ≤ β)
    (hplaq : ∀ y : ι → ZMod M, (∀ ν, (y ν).valMinAbs.natAbs ≤ K) → ∀ (μ ν : ι) (h : μ < ν),
      ‖((plaquetteHolonomy (Pi.single · 1) V ⟨fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n), μ, ν, h⟩ :
        unitary A) : A) - 1‖ ≤ δ)
    (q : LatticePlaquette (ι → ZMod M) ι) (hq : ∀ ν, (q.site ν).valMinAbs.natAbs + 1 ≤ K) :
    ‖curlC (Pi.single · 1) (fun l : LatticeLink (ι → ZMod M) ι ↦
      if ∀ ν, (l.site ν).valMinAbs.natAbs ≤ K then
        (Unitary.argSelfAdjoint (V ⟨fun ν ↦ x₀ ν + ((l.site ν).valMinAbs : ZMod n), l.dir⟩) : A)
      else 0) q‖ ≤ δ + 12 * (π / 2 * β) ^ 2 := by
  classical
  set φ : (ι → ZMod M) → ι → ZMod n := fun y ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n) with hφ
  have hstepK (y : ι → ZMod M) (hy : ∀ ν, (y ν).valMinAbs.natAbs + 1 ≤ K) (μ ν : ι) :
      ((y + Pi.single μ 1 : ι → ZMod M) ν).valMinAbs.natAbs ≤ K := by
    by_cases hν : ν = μ
    · subst hν
      have h1 := ZMod.valMinAbs_add_intCast_of_two_mul_natAbs_lt (y ν) (k := 1)
        (by have := hy ν; omega)
      simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_one] at h1 ⊢
      rw [h1]
      have := hy ν
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
      have := hy ν
      omega
  have hstepφ (y : ι → ZMod M) (hy : ∀ ν, (y ν).valMinAbs.natAbs + 1 ≤ K) (μ : ι) :
      φ (y + Pi.single μ 1) = φ y + Pi.single μ 1 :=
    add_valMinAbs_add_single x₀ y μ (by have := hy μ; omega)
  have hyK (ν : ι) : (q.site ν).valMinAbs.natAbs ≤ K := (Nat.le_succ _).trans (hq ν)
  have hcurl_eq : curlC (Pi.single · 1) (fun l : LatticeLink (ι → ZMod M) ι ↦
      if ∀ ν, (l.site ν).valMinAbs.natAbs ≤ K then
        (Unitary.argSelfAdjoint (V ⟨φ l.site, l.dir⟩) : A) else 0) q =
      curlC (Pi.single · 1) (fun l ↦ (Unitary.argSelfAdjoint (V l) : A))
        ⟨φ q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ := by
    simp only [curlC, curl_apply]
    rw [ite_eq_left hyK, ite_eq_left hyK, ite_eq_left (hstepK _ hq q.dir1),
      ite_eq_left (hstepK _ hq q.dir2), hstepφ _ hq, hstepφ _ hq]
  rw [hcurl_eq]
  refine (norm_curlC_argSelfAdjoint_le (Pi.single · 1) V _ hβπ fun l hl ↦ ?_).trans
    (add_le_add_left (hplaq _ hyK _ _ _) _)
  have e1 : φ q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 - Pi.single q.dir1 1 =
      φ q.site + Pi.single q.dir2 1 := by abel
  simp only [pathLinks, plaquetteWord, stepLink, stepTarget, List.mem_cons,
    List.not_mem_nil, or_false, ite_true, Bool.false_eq_true, ite_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact hbox _ hyK _
  · rw [← hstepφ _ hq]
    exact hbox _ (hstepK _ hq _) _
  · rw [e1, ← hstepφ _ hq]
    exact hbox _ (hstepK _ hq _) _
  · rw [show φ q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 - Pi.single q.dir1 1 -
      Pi.single q.dir2 1 = φ q.site by abel]
    exact hbox _ hyK _

variable (A) in
/-- **The argument field transplanted to the auxiliary torus** (rs17 (51.13)–(51.14)): for an
observation radius `R m` there are `ε₁ > 0`, `C_A > 0`, depending on `d` and `R` only, such that
if the plaquettes of the corner box of side `2 K + 2`, `K = (R + 2) m`, around `x₀` are within
`ε / m²` of `1`, `ε ≤ ε₁`, on a torus of side `n ≥ 2 K + 4`, there are a gauge transformation `v`
(the axial gauge of the box) and a self-adjoint field `A_c` on the auxiliary torus of side
`2 K + 4` with `‖A_c‖_∞ ≤ C_A ε / m`, `‖curl A_c‖_∞ ≤ C_A ε / m²`, and
`U^v(z, μ) = exp (i A_c(⌊z - x₀⌉, μ))` within `R m + 1` of `x₀`: `A_c = χ · arg U^v ∘ (x₀ + ⌊·⌉)`
with the cutoff `χ = torusCutoff m ((R + 1) m) 0`. -/
theorem exists_transplant_argSelfAdjoint (R : ℕ) :
    ∃ ε₁ > 0, ∃ CA > 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m → 2 * ((R + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε →
      ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((R + 2) * m : ℕ) : ZMod n)) (2 * ((R + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε / m ^ 2) →
      ∃ (v : (ι → ZMod n) → unitary A)
        (Ac : LatticeLink (ι → ZMod (2 * ((R + 2) * m) + 4)) ι → A),
        (∀ l, IsSelfAdjoint (Ac l)) ∧ (∀ l, ‖Ac l‖ ≤ CA * ε / m) ∧
        (∀ q, ‖curlC (Pi.single · 1) Ac q‖ ≤ CA * ε / m ^ 2) ∧
        ∀ z : ι → ZMod n, torusDist z x₀ ≤ R * m + 1 → ∀ μ,
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U ⟨z, μ⟩ :
            unitary A) : A) = exp (I • Ac ⟨fun ν ↦
              (((z ν - x₀ ν).valMinAbs : ℤ) : ZMod (2 * ((R + 2) * m) + 4)), μ⟩) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  set b₀ : ℝ := d * (2 * R + 6) with hb₀
  set b : ℝ := π / 2 * b₀ with hb
  have hb₀0 : 0 ≤ b₀ := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨min 1 (1 / (2 * π * b₀ + 1)), by positivity, 1 + 2 * b + 12 * b ^ 2, by positivity,
    fun n _ m hm hn x₀ U ε hε0 hε hU ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hεπ : ε * (2 * π * b₀ + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set K : ℕ := (R + 2) * m with hK
  have hK2 : 2 ≤ K := by rw [hK]; nlinarith
  set M : ℕ := 2 * K + 4 with hM
  have : NeZero M := ⟨by omega⟩
  set δ : ℝ := ε / m ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set cB : ι → ZMod n := fun ν ↦ x₀ ν - (K : ZMod n) with hcB
  -- the axial gauge of the box
  have hnd : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have hmem (μ : ι) : μ ∈ (Finset.univ : Finset ι).toList :=
    Finset.mem_toList.2 (Finset.mem_univ μ)
  obtain ⟨v, -, hv⟩ := exists_cornerBoxAxialGauge (G := unitary A) hnd hmem (ℓ := 2 * K + 2)
    (by omega) cB U
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U with hV
  have hVp (p : LatticePlaquette (ι → ZMod n) ι) (hp : p.InCornerBox cB (2 * K + 2)) :
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ := by
    rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one]
    exact hU p hp
  set β : ℝ := (Fintype.card ι : ℝ) * ((2 * K + 2 : ℕ) : ℝ) * δ with hβ
  have hβb : β ≤ b₀ * ε / m := by
    have hℓ : ((2 * K + 2 : ℕ) : ℝ) ≤ (2 * R + 6) * m := by
      rw [hK]
      push_cast
      nlinarith
    calc β ≤ d * ((2 * R + 6) * m) * (ε / m ^ 2) := by
          rw [hβ]
          gcongr
      _ = b₀ * ε / m := by
          rw [hb₀]
          field_simp
  have hβ0 : 0 ≤ β := by positivity
  have hβπ : 2 * π * β ≤ 1 := by
    have h1 : b₀ * ε / m ≤ b₀ * ε := div_le_self (by positivity) hm1
    have h2 : 2 * π * β ≤ 2 * π * (b₀ * ε) := by gcongr; exact hβb.trans h1
    nlinarith only [h2, hεπ, hε0, Real.pi_pos]
  have hβ2 : β < 2 := by have := Real.pi_gt_three; nlinarith only [this, hβπ, hβ0]
  have hpβ : π / 2 * β ≤ b * ε / m :=
    calc π / 2 * β ≤ π / 2 * (b₀ * ε / m) := by gcongr
      _ = b * ε / m := by rw [hb]; ring
  -- the box bounds read through the chart
  have hbox (y : ι → ZMod M) (hy : ∀ ν, (y ν).valMinAbs.natAbs ≤ K) (μ : ι) :
      ‖(V ⟨fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n), μ⟩ : A) - 1‖ ≤ β := by
    obtain ⟨i, hi, hiμ⟩ := exists_cornerBoxSite_eq_add_valMinAbs (M := M) x₀ y hy
    have h := norm_sub_one_le_of_cornerBoxTransport_eq_one hnd hmem hVp hδ0 hv i (hiμ μ)
    rwa [hi] at h
  have hplaq (y : ι → ZMod M) (hy : ∀ ν, (y ν).valMinAbs.natAbs ≤ K) (μ ν : ι) (h : μ < ν) :
      ‖((plaquetteHolonomy (Pi.single · 1) V
        ⟨fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n), μ, ν, h⟩ : unitary A) : A) - 1‖ ≤ δ := by
    obtain ⟨i, hi, hiμ⟩ := exists_cornerBoxSite_eq_add_valMinAbs (M := M) x₀ y hy
    exact hVp _ ⟨i, hi, hiμ _, hiμ _⟩
  -- the transplanted field
  set F : LatticeLink (ι → ZMod M) ι → A := fun l ↦
    if ∀ ν, (l.site ν).valMinAbs.natAbs ≤ K then
      (Unitary.argSelfAdjoint (V ⟨fun ν ↦ x₀ ν + ((l.site ν).valMinAbs : ZMod n), l.dir⟩) : A)
    else 0 with hFdef
  set χ : (ι → ZMod M) → ℝ := fun y ↦ torusCutoff m ((R + 1) * m) 0 y with hχ
  have hF (l : LatticeLink (ι → ZMod M) ι) : ‖F l‖ ≤ π / 2 * β := by
    simp only [hFdef]
    split_ifs with h
    · exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
        (mul_le_mul_of_nonneg_left (hbox _ h _) (by positivity))
    · rw [norm_zero]
      positivity
  have hFsa (l : LatticeLink (ι → ZMod M) ι) : IsSelfAdjoint (F l) := by
    simp only [hFdef]
    split_ifs
    · exact (Unitary.argSelfAdjoint _).2
    · exact IsSelfAdjoint.zero _
  have hχ0 (y : ι → ZMod M) : 0 ≤ χ y := torusCutoff_nonneg _ _ _ _
  have hχ1 (y : ι → ZMod M) : χ y ≤ 1 := torusCutoff_le_one (by omega) _ _ _
  have hsupp (y : ι → ZMod M) (hy : χ y ≠ 0) (ν : ι) : (y ν).valMinAbs.natAbs + 1 ≤ K := by
    have h := natAbs_valMinAbs_le_of_torusCutoff_ne_zero hy ν
    simp only [Pi.zero_apply, sub_zero] at h
    have e : K = (R + 1) * m + m := by rw [hK]; ring
    generalize (R + 1) * m = P at h e
    omega
  refine ⟨v, fun l ↦ χ l.site • F l, fun l ↦ (IsSelfAdjoint.all (χ l.site)).smul (hFsa l),
    fun l ↦ ?_, fun q ↦ ?_, fun z hz μ ↦ ?_⟩
  · -- the value bound
    have h1 : ‖χ l.site • F l‖ ≤ π / 2 * β := by
      rw [norm_smul, Real.norm_of_nonneg (hχ0 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)).trans (hF l)
    have h3 : b * ε / m ≤ (1 + 2 * b + 12 * b ^ 2) * ε / m := by
      gcongr
      nlinarith only [hb0]
    exact h1.trans (hpβ.trans h3)
  · -- the curl bound (rs17 (51.14))
    have h := norm_curlC_smul_site_le (Pi.single · 1) χ hχ0 hχ1
      (fun y μ ↦ abs_torusCutoff_add_single_sub_le (by omega) _ _ _ _) F hF (by positivity) q
      (fun hq ↦ norm_curlC_transplant_le x₀ V (by omega) hβπ hbox hplaq q (hsupp _ hq))
    have hpβ0 : 0 ≤ π / 2 * β := by positivity
    have hsq : (π / 2 * β) ^ 2 ≤ b ^ 2 * ε / m ^ 2 := by
      calc (π / 2 * β) ^ 2 ≤ (b * ε / m) ^ 2 := pow_le_pow_left₀ hpβ0 hpβ 2
        _ = b ^ 2 * ε ^ 2 / m ^ 2 := by ring
        _ ≤ b ^ 2 * ε / m ^ 2 := by
            gcongr
            nlinarith only [hε0, hε1]
    have hlin : 2 * (m : ℝ)⁻¹ * (π / 2 * β) ≤ 2 * b * ε / m ^ 2 := by
      calc 2 * (m : ℝ)⁻¹ * (π / 2 * β) ≤ 2 * (m : ℝ)⁻¹ * (b * ε / m) := by gcongr
        _ = 2 * b * ε / m ^ 2 := by field_simp
    have he : (1 + 2 * b + 12 * b ^ 2) * ε / m ^ 2 =
        δ + 12 * (b ^ 2 * ε / m ^ 2) + 2 * b * ε / m ^ 2 := by
      rw [hδ]
      ring
    rw [he]
    linarith only [h, hsq, hlin]
  · -- the relation `U^v = exp (i A_c ∘ ⌊· - x₀⌉)` near `x₀`
    have hcoord (ν : ι) : (z ν - x₀ ν).valMinAbs.natAbs ≤ R * m + 1 := by
      have h := natAbs_valMinAbs_le_torusDist x₀ z ν
      rw [torusDist_comm] at h
      exact_mod_cast h.trans hz
    have e : K = R * m + 2 * m := by rw [hK]; ring
    have hyv (ν : ι) : ((((z ν - x₀ ν).valMinAbs : ℤ) : ZMod M)).valMinAbs =
        (z ν - x₀ ν).valMinAbs :=
      ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt (by
        have := hcoord ν
        generalize R * m = P at this e
        omega)
    set y : ι → ZMod M := fun ν ↦ (((z ν - x₀ ν).valMinAbs : ℤ) : ZMod M) with hy
    have hyK (ν : ι) : (y ν).valMinAbs.natAbs ≤ K := by
      rw [hy, hyv]
      have := hcoord ν
      generalize R * m = P at this e
      omega
    have hφy : (fun ν ↦ x₀ ν + ((y ν).valMinAbs : ZMod n)) = z :=
      add_valMinAbs_intCast_valMinAbs_sub x₀ z fun ν ↦ by
        have := hcoord ν
        generalize R * m = P at this e
        omega
    have hχy : χ y = 1 := by
      refine torusCutoff_eq_one (by omega) ?_
      have hd0 : torusDist 0 y = torusDist z x₀ := by
        simp only [torusDist, Pi.zero_apply, zero_sub, ZMod.natAbs_valMinAbs_neg, hy, hyv]
      rw [hd0]
      have hm' : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm']
      push_cast
      linarith only [hz]
    change (V ⟨z, μ⟩ : A) = exp (I • (χ y • F ⟨y, μ⟩))
    rw [hχy, one_smul]
    simp only [hFdef]
    rw [ite_eq_left hyK, hφy]
    have h := hbox y hyK μ
    rw [hφy] at h
    exact (exp_I_smul_argSelfAdjoint (h.trans_lt hβ2)).symm

omit [Fintype ι] [LinearOrder ι] in
/-- A gauge transformation `e^{i ω} v` acts as `v` followed by the frames `e^{i ω}`:
`U^{e^{i ω} v}(l) = e^{i ω(l₋)} U^v(l) e^{-i ω(l₊)}`. -/
theorem coe_gaugeTransform_expUnitary_mul {X : Type*} [AddCommGroup X] (e : ι → X)
    (ω : X → selfAdjoint A) (v : X → unitary A) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) :
    ((gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (ω x) * v x) U l : unitary A) : A) =
      exp (I • (ω l.site : A)) *
        ((gaugeTransform LatticeLink.site (LatticeLink.target e) v U l : unitary A) : A) *
        exp (-(I • (ω (l.target e) : A))) := by
  have h1 : ((gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun x ↦ selfAdjoint.expUnitary (ω x) * v x) U l : unitary A) : A) =
      exp (I • (ω l.site : A)) * (v l.site : A) * (U l : A) *
        star (exp (I • (ω (l.target e) : A)) * (v (l.target e) : A)) := rfl
  have h2 : ((gaugeTransform LatticeLink.site (LatticeLink.target e) v U l : unitary A) : A) =
      (v l.site : A) * (U l : A) * star (v (l.target e) : A) := rfl
  rw [h1, h2, star_mul, star_exp_I_smul_of_isSelfAdjoint (ω _).2]
  simp only [mul_assoc]

variable (A) in
/-- **The local Coulomb gauge** (rs17 §51.4, (51.13)–(51.15)): for an observation radius `R m`
there are `ε₀ > 0` and `C`, depending on `A`, `d` and `R` only, such that if the plaquettes of
the corner box of side `2 K + 2`, `K = (R + 2) m`, around `x₀` are within `ε / m²` of `1`,
`ε ≤ ε₀`, on a torus of side `n ≥ 2 K + 4`, then a gauge transformation `g` makes the field
`exp (i B)` on the links based within `R m + 1` of `x₀`, with `B` self-adjoint,
`‖B‖ ≤ C ε / m`, and `d₀* B = 0` at the sites within `R m` of `x₀`. Construction: the
transplanted argument field `A_c` of the axial gauge `v` (`exists_transplant_argSelfAdjoint`), the
Coulomb gauge `ω` of `A_c` on the auxiliary torus
(`exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero`), pulled back by `⌊· - x₀⌉`:
`g = e^{i ω ⌊· - x₀⌉} v`, `B(l) = B(A_c, ω)(⌊l - x₀⌉)`. The constants precede `n`, `m`, `x₀`
and the field. -/
theorem exists_local_logCoulombGauge_of_plaquette_le [FiniteDimensional ℂ A] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m → 2 * ((R + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε →
      ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((R + 2) * m : ℕ) : ZMod n)) (2 * ((R + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε / m ^ 2) →
      ∃ (g : (ι → ZMod n) → unitary A) (B : LatticeLink (ι → ZMod n) ι → A),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist l.site x₀ ≤ R * m + 1 →
          IsSelfAdjoint (B l) ∧
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) = exp (I • B l) ∧ ‖B l‖ ≤ C * ε / m) ∧
        ∀ z, torusDist z x₀ ≤ R * m → divergence (Pi.single · 1) B z = 0 := by
  classical
  obtain ⟨ε₁, hε₁, CA, hCA, htr⟩ := exists_transplant_argSelfAdjoint A (ι := ι) R
  set c : ℝ := 2 * R + 8 with hc
  set H : ℝ := 2 + 32 * (Fintype.card ι : ℝ) ^ 2 * c with hH
  have hH0 : 0 ≤ H := by positivity
  obtain ⟨r₀, hr₀, hcoul⟩ :=
    exists_isSelfAdjoint_divergence_coarseGaugeChart_eq_zero A (ι := ι) (c := c) (by positivity)
  obtain ⟨ρ₂, hρ₂, C₂, -, hchart⟩ := exists_norm_coarseGaugeChart_sub_le A (ι := ι)
  obtain ⟨ρs, hρs, hsa⟩ := exists_isSelfAdjoint_linkChart A
  refine ⟨min ε₁ (min (r₀ / CA) (min ρ₂ ρs / ((2 * H + 1) * CA))), by positivity,
    (2 * H + 2) * CA, by positivity, fun n _ m hm hn x₀ U ε hε0 hε hU ↦ ?_⟩
  have hεr : CA * ε ≤ r₀ := by
    have h := (le_div_iff₀ hCA).1 (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h]
  have hερ : (2 * H + 1) * (CA * ε) ≤ min ρ₂ ρs := by
    have h := (le_div_iff₀ (by positivity)).1
      (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h]
  have hCAε : 0 ≤ CA * ε := by positivity
  have hρ₂' : 2 * H * (CA * ε) ≤ ρ₂ := by
    nlinarith only [hερ, min_le_left ρ₂ ρs, hCAε]
  have hρ₂'' : CA * ε ≤ ρ₂ := by nlinarith only [hερ, min_le_left ρ₂ ρs, hCAε, hH0]
  have hρs' : 2 * H * (CA * ε) ≤ ρs := by
    nlinarith only [hερ, min_le_right ρ₂ ρs, hCAε]
  have hρs'' : CA * ε ≤ ρs := by nlinarith only [hερ, min_le_right ρ₂ ρs, hCAε, hH0]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M : ℕ := 2 * ((R + 2) * m) + 4 with hM
  have : NeZero M := ⟨by omega⟩
  obtain ⟨v, Ac, hAcsa, hAcn, hcurl, hrel⟩ :=
    htr n m hm hn x₀ U ε hε0 (hε.trans (min_le_left _ _)) hU
  have hMc : (M : ℝ) ≤ c * m := by
    rw [hM, hc]
    push_cast
    nlinarith
  obtain ⟨ω, hωsa, hω, hdω, hdiv, hBn⟩ :=
    hcoul M m (CA * ε) hm1 hMc hCAε hεr Ac hAcsa hAcn (fun q ↦ (hcurl q).trans_eq (by ring))
  rw [← hH] at hω hdω hBn
  -- the pullback by `⌊· - x₀⌉`
  set ψ : (ι → ZMod n) → ι → ZMod M := fun z ν ↦ (((z ν - x₀ ν).valMinAbs : ℤ) : ZMod M)
    with hψ
  have hcoord (z : ι → ZMod n) {s : ℝ} (hz : torusDist z x₀ ≤ s) (ν : ι) :
      ((z ν - x₀ ν).valMinAbs.natAbs : ℝ) ≤ s := by
    have h := natAbs_valMinAbs_le_torusDist x₀ z ν
    rw [torusDist_comm] at h
    exact h.trans hz
  have hψstep (z : ι → ZMod n) (μ : ι) {t : ℤ}
      (h : 2 * ((z μ - x₀ μ).valMinAbs + t).natAbs < n) :
      ψ (z + Pi.single μ (t : ZMod n)) = ψ z + Pi.single μ (t : ZMod M) :=
    intCast_valMinAbs_add_single_sub x₀ z μ h
  refine ⟨fun z ↦ selfAdjoint.expUnitary ⟨ω (ψ z), hωsa _⟩ * v z,
    fun l ↦ coarseGaugeChart ω Ac ⟨ψ l.site, l.dir⟩, fun l hl ↦ ⟨?_, ?_, ?_⟩, fun z hz ↦ ?_⟩
  · -- `B` is self-adjoint
    exact hsa _ _ _ (hωsa _) (hAcsa _) (hωsa _) ((hω _).trans hρs')
      ((hAcn _).trans ((div_le_self hCAε hm1).trans hρs'')) ((hω _).trans hρs')
  · -- `U^g = exp (i B)`
    obtain ⟨z, μ⟩ := l
    have hzμ : 2 * ((z μ - x₀ μ).valMinAbs + (1 : ℤ)).natAbs < n := by
      have h := hcoord z hl μ
      have h' : (z μ - x₀ μ).valMinAbs.natAbs ≤ R * m + 1 := by exact_mod_cast h
      have e : 2 * ((R + 2) * m) = 2 * (R * m) + 4 * m := by ring
      generalize R * m = P at h' e
      omega
    have ht : ψ (LatticeLink.target (Pi.single · 1) ⟨z, μ⟩) = ψ z + Pi.single μ 1 := by
      have h := hψstep z μ hzμ
      simpa using h
    rw [coe_gaugeTransform_expUnitary_mul, hrel z hl μ, ht]
    have hx := (hchart M m (CA * ε) (2 * H * (CA * ε)) 0 hm1 hρ₂'' hρ₂' Ac ω ω ⟨ψ z, μ⟩
      (hAcn _) (hω _) (hω _) (hdω _) (hdω _) (by simp) (by simp)).2.2.2
    rw [hx]
    rfl
  · -- the size of `B`
    exact (hBn _).trans_eq (by ring)
  · -- `d₀* B = 0` near `x₀`
    have hstep (j : ι) : ψ (z - Pi.single j 1) = ψ z - Pi.single j 1 := by
      have hzj : 2 * ((z j - x₀ j).valMinAbs + (-1 : ℤ)).natAbs < n := by
        have h := hcoord z hz j
        have h' : (z j - x₀ j).valMinAbs.natAbs ≤ R * m := by exact_mod_cast h
        have e : 2 * ((R + 2) * m) = 2 * (R * m) + 4 * m := by ring
        generalize R * m = P at h' e
        omega
      have h := hψstep z j hzj
      simpa [sub_eq_add_neg, Pi.single_neg] using h
    have h0 := congrFun hdiv (ψ z)
    rw [divergence_apply] at h0 ⊢
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    simp only [hstep]

variable (A) in
/-- **The local Landau-gauge alternative** (rs17 (51.15)–(51.16), the local hypotheses of the
scalar multiscale estimates): for an observation radius `R m` there are `ε₀ > 0` and `C`,
depending on `A`, `d`, `R` only, such that if the plaquettes of the corner box of side
`2 (R + 2) m + 2` around `x₀` are within `ε / m²` of `1`, `ε ≤ ε₀`, on a torus of side
`n ≥ 2 (R + 2) m + 4`, a gauge transformation `g` gives `‖U^g - 1‖ ≤ C ε / m` on the links based
within `R m + 1` of `x₀` and a quadratic link divergence `‖d₀* U^g (z)‖ ≤ C ε² / m²` within `R m`
(`exists_local_logCoulombGauge_of_plaquette_le`, `norm_divergence_exp_le_of_divergence_eq_zero`,
`NormedSpace.norm_exp_sub_one_le_two_mul`). -/
theorem exists_local_gauge_linkDivergence_le [FiniteDimensional ℂ A] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m → 2 * ((R + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε →
      ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((R + 2) * m : ℕ) : ZMod n)) (2 * ((R + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε / m ^ 2) →
      ∃ g : (ι → ZMod n) → unitary A,
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist l.site x₀ ≤ R * m + 1 →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) - 1‖ ≤ C * ε / m) ∧
        ∀ z, torusDist z x₀ ≤ R * m →
          ‖divergence (Pi.single · 1) (fun l ↦ ((gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g U l : unitary A) : A)) z‖ ≤
            C * ε ^ 2 / m ^ 2 := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, h⟩ := exists_local_logCoulombGauge_of_plaquette_le A (ι := ι) R
  refine ⟨min ε₁ (1 / (C₁ + 1)), by positivity,
    max (2 * C₁) (2 * Fintype.card ι * C₁ ^ 2), by positivity,
    fun n _ m hm hn x₀ U ε hε0 hε hU ↦ ?_⟩
  obtain ⟨g, B, hB, hdiv⟩ := h n m hm hn x₀ U ε hε0 (hε.trans (min_le_left _ _)) hU
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hCε : C₁ * ε ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < C₁ + 1)).1
      (hε.trans (min_le_right _ _))
    nlinarith only [h1, hε0]
  have hb1 : C₁ * ε / m ≤ 1 := (div_le_self (by positivity) hm1).trans hCε
  refine ⟨g, fun l hl ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨-, he, hn'⟩ := hB l hl
    have hIB : ‖I • B l‖ = ‖B l‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [he]
    refine (norm_exp_sub_one_le_two_mul (hIB.le.trans (hn'.trans hb1))).trans ?_
    rw [hIB]
    calc 2 * ‖B l‖ ≤ 2 * (C₁ * ε / m) := by gcongr
      _ = 2 * C₁ * ε / m := by ring
      _ ≤ max (2 * C₁) (2 * Fintype.card ι * C₁ ^ 2) * ε / m := by
          gcongr
          exact le_max_left _ _
  · have hnear (j : ι) : torusDist (z - Pi.single j 1) x₀ ≤ R * m + 1 := by
      have h1 := torusDist_triangle (z - Pi.single j 1) z x₀
      have h2 := torusDist_add_single_le (z - Pi.single j 1) j
      rw [sub_add_cancel] at h2
      linarith only [h1, h2, hz]
    have hz' : torusDist z x₀ ≤ R * m + 1 := by linarith only [hz]
    have heq : divergence (Pi.single · 1) (fun l ↦ ((gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) g U l : unitary A) : A)) z =
        divergence (Pi.single · 1) (fun l ↦ exp (I • B l)) z := by
      rw [divergence_apply, divergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hB ⟨z - Pi.single j 1, j⟩ (hnear j)).2.1, (hB ⟨z, j⟩ hz').2.1]
    rw [heq]
    have hBj (j : ι) : ‖B ⟨z - Pi.single j 1, j⟩‖ ≤ C₁ * ε / m ∧ ‖B ⟨z, j⟩‖ ≤ C₁ * ε / m :=
      ⟨(hB ⟨z - Pi.single j 1, j⟩ (hnear j)).2.2, (hB ⟨z, j⟩ hz').2.2⟩
    have hd := norm_divergence_exp_le_of_divergence_eq_zero (Pi.single · 1 : ι → ι → ZMod n) B
      (b := C₁ * ε / m) hb1 (z := z) hBj (hdiv z hz)
    refine hd.trans ?_
    calc 2 * (Fintype.card ι : ℝ) * (C₁ * ε / m) ^ 2 =
          2 * Fintype.card ι * C₁ ^ 2 * ε ^ 2 / m ^ 2 := by ring
      _ ≤ max (2 * C₁) (2 * Fintype.card ι * C₁ ^ 2) * ε ^ 2 / m ^ 2 := by
          gcongr
          exact le_max_right _ _

end Local

end LatticeGauge
