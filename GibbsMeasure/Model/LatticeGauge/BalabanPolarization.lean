/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanKernel
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricCovariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricHypercubic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DetExp

/-!
# The symmetries of the level terms in logarithmic coordinates

The coefficient `π` of the vacuum polarisation tensor of the first level (CMP 109 (1.20)–(1.21))
exists once the term sum in logarithmic coordinates `E = D.termSumAtExp 1 g`
(`Z ↦ E^{(1)}(g, exp (i Z₀), 𝐉(exp (i Z₀)))`, `Z₀` the traceless part) has the symmetries read by
`IsSpecialUnitaryBackgroundFieldChart.exists_polarization_eq_mul_trace_sub`. They follow from the
conclusions of CMP 109 Theorem 3 that `IsBalabanRepresentation` reads, gauge invariance (1.19)
under `SL(N, ℂ)` and lattice symmetry (p. 263), as soon as the pairs `(exp (i Z₀), 𝐉)` near the
flat field lie in the domains of the terms (`tracelessExpPair`):

* `EffectiveActionData.eventually_termSumAtExp_fieldConj`: invariance under the global
  conjugations by `U(N)` (a constant `SL(N, ℂ)` gauge transformation up to a scalar);
* `EffectiveActionData.eventually_termSumAtExp_gaugeTransform`: invariance on the traceless
  Hermitian fields under the `U(N)`-valued gauge transformations equal to `1` somewhere (they are
  then `SU(N)`-valued);
* `EffectiveActionData.eventually_termSumAtExp_fieldShift`: invariance on the Hermitian fields
  under the translations by whole blocks (lattice symmetry, a cubical bijection preserving the
  blocks of side `L`);
* `EffectiveActionData.eventually_termSumAtExp_gaugeChart`: invariance under the gauge chart (the
  Ward identity), (1.19) at the frames `exp (i ω₀)` (`ω₀` traceless, `SL(N, ℂ)`-valued), the
  traces of the chart adding up near the flat field by Lie's formula `det (exp A) = exp (tr A)`
  (`Matrix.det_exp_l2Op`);
* `EffectiveActionData.eventually_termSumAtExp_reflection`: invariance on the Hermitian fields
  under the reflection about the centres of the blocks for odd `L` (lattice symmetry; the
  reflection `x ↦ L - 1 - x` maps the block `q` to the block `-q`, `cubeIndex_natCast_sub`).

**The domains near the flat field.** On Bałaban's domains (conditions (i)–(iv)) the pairs near
the flat field lie in the domains by CMP 109 p. 262 (the pairs of (i)–(iii) at smaller radii
satisfy (iv), `BalabanParameters.RegularPairsInDomains`, with
`eventually_tracelessExpPair_mem_regularDomains`).
Hence for a representation the coefficient exists and the coupling kernel of the first level is
read off it (`IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq`), with CMP 109
p. 262 the one statement read as a hypothesis; for `N ≥ 2` and odd `L` the coefficient is a
polarisation kernel (`IsBalabanRepresentation.exists_isPolarizationKernel_one`, for one-step maps
`T` and a coarse constraint `G` with the minimum hypotheses and the covariances of `G`; at CMP
109's double-contour average (0.4)
`IsBalabanRepresentation.exists_isPolarizationKernel_one_coarseLogC`; at [CA]'s extended map `𝓜`
and the constraint (0.12), one pair of tolerances for every level,
`IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- **The traceless part commutes with the conjugation by a unit**: `tr (g a g⁻¹) = tr a` and
`g 1 g⁻¹ = 1`. -/
theorem Matrix.tracelessPartCLM_units_conj {n : Type*} [Fintype n] [DecidableEq n]
    (g : (Matrix n n ℂ)ˣ) (a : Matrix n n ℂ) :
    Matrix.tracelessPartCLM n ((g : Matrix n n ℂ) * a * ((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
      (g : Matrix n n ℂ) * Matrix.tracelessPartCLM n a * ((g⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) := by
  rw [Matrix.tracelessPartCLM_apply, Matrix.tracelessPartCLM_apply, Matrix.trace_units_conj,
    mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]

namespace LatticeGauge

/-! ### Exponentials of traceless parts -/

section ExpTraceless

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The determinant of `exp (i X)`** is `exp (i tr X)` (`Matrix.det_exp_l2Op`). -/
theorem det_coe_expUnit_I_smul (X : Matrix n n ℂ) :
    ((expUnit (Complex.I • X) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det =
      Complex.exp (Complex.I * X.trace) := by
  rw [coe_expUnit, Matrix.det_exp_l2Op, Matrix.trace_smul, smul_eq_mul]

/-- **The exponential of the traceless part**: `exp (i X₀) = exp (-i tr X / n) exp (i X)`. -/
theorem coe_expUnit_I_smul_tracelessPart (X : Matrix n n ℂ) :
    ((expUnit (Complex.I • Matrix.tracelessPartCLM n X) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      Complex.exp (-(Complex.I * (X.trace / Fintype.card n))) •
        ((expUnit (Complex.I • X) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  have h : Complex.I • Matrix.tracelessPartCLM n X = Complex.I • X +
      algebraMap ℂ (Matrix n n ℂ) (-(Complex.I * (X.trace / Fintype.card n))) := by
    rw [Matrix.tracelessPartCLM_apply, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      neg_smul, sub_eq_add_neg]
  rw [coe_expUnit, coe_expUnit, h, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (Algebra.commutes _ _).symm
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix n n ℂ)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix n n ℂ)).symm ▸ edist_lt_top _ _),
    ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    Complex.exp_eq_exp_ℂ]

/-- **The inverse exponential of the traceless part**:
`exp (-i X₀) = exp (i tr X / n) exp (-i X)`. -/
theorem coe_expUnit_I_smul_tracelessPart_inv (X : Matrix n n ℂ) :
    (((expUnit (Complex.I • Matrix.tracelessPartCLM n X))⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) = Complex.exp (Complex.I * (X.trace / Fintype.card n)) •
        (((expUnit (Complex.I • X))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  have h := coe_expUnit_I_smul_tracelessPart (-X)
  rw [map_neg, smul_neg, smul_neg, Matrix.trace_neg, neg_div, mul_neg, neg_neg] at h
  rw [coe_expUnit_inv, coe_expUnit_inv, ← coe_expUnit, ← coe_expUnit, h]

end ExpTraceless

/-! ### Conjugations and constant gauge transformations -/

section Conj

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)

/-- **A central factor does not change a constant gauge transformation of pairs.** -/
theorem pairGaugeTransform_const_mul_of_commute {s g : Aˣ} (hs : ∀ a : A, (s : A) * a = a * s)
    (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    pairGaugeTransform e (fun _ ↦ s * g) P = pairGaugeTransform e (fun _ ↦ g) P := by
  have hc (Y : A) : (s : A) * Y * ↑s⁻¹ = Y := by rw [hs, mul_assoc, Units.mul_inv, mul_one]
  refine Prod.ext (funext fun l ↦ Units.ext ?_) (funext fun l ↦ ?_)
  · simp only [pairGaugeTransform, gaugeTransform_apply, mul_inv_rev, Units.val_mul]
    rw [← hc ((g : A) * ↑(P.1 l) * ↑g⁻¹)]
    simp only [mul_assoc]
  · simp only [pairGaugeTransform, mul_inv_rev, Units.val_mul]
    rw [← hc ((g : A) * P.2 l * ↑g⁻¹)]
    simp only [mul_assoc]

end Conj

/-! ### The term sums at gauge transformed pairs -/

variable {N : ℕ}

/-- **The term sum is invariant under the `G^c`-valued gauge transformations of a pair lying in
the domains of all the localisation domains** (CMP 109 (1.19)), `G^c = Unitary.complexification G
hG`. -/
theorem EffectiveActionData.termSum_pairGaugeTransform {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CStarAlgebra A] {n' M L : ℕ} [NeZero n']
    {D : EffectiveActionData ι A n' M L} {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n' M L j)) → Set (ConfigPair (ι → ZMod n') ι A)}
    {γ g : ℝ} {j : ℕ} (hD : D.IsGaugeInvariantAt G hG 𝒰 γ j) (hg : g ∈ Set.Icc 0 γ)
    {P : ConfigPair (ι → ZMod n') ι A} (hP : ∀ Xc, IsLocalizationDomain _ Xc → P ∈ 𝒰 j Xc)
    {w : (ι → ZMod n') → Aˣ} (hw : ∀ x, w x ∈ Unitary.complexification G hG) :
    D.termSum j g (pairGaugeTransform (Pi.single · 1) w P) = D.termSum j g P := by
  unfold EffectiveActionData.termSum
  exact finsum_congr fun Xc ↦ finsum_congr fun hXc ↦ hD Xc hXc g hg P (hP Xc hXc) w hw

/-! ### The pairs of the term sum in logarithmic coordinates -/

section Pairs

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {n' : ℕ}

variable (n') in
/-- **The pair `(exp (i Z₀), 𝐉(exp (i Z₀)))`** of the traceless part `Z₀` of a field and its
holomorphic current of the traceless projection at spacing `L^{-j}`: the argument of the term sum
in logarithmic coordinates (`EffectiveActionData.termSumAtExp_eq`). -/
noncomputable def tracelessExpPair (L j : ℕ) (Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) :
    ConfigPair (ι → ZMod n') ι (Matrix n n ℂ) :=
  (expField fun l ↦ Matrix.tracelessPartCLM n (Z l),
    current (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L j)
      (expField fun l ↦ Matrix.tracelessPartCLM n (Z l)))

theorem tracelessExpPair_tracelessPart (L j : ℕ) (Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) :
    tracelessExpPair n' L j (fun l ↦ Matrix.tracelessPartCLM n (Z l)) =
      tracelessExpPair n' L j Z := by
  have h : (fun l ↦ Matrix.tracelessPartCLM n (Matrix.tracelessPartCLM n (Z l))) =
      fun l ↦ Matrix.tracelessPartCLM n (Z l) :=
    funext fun l ↦ Matrix.tracelessPartCLM_of_trace_eq_zero (Matrix.trace_tracelessPartCLM _)
  simp only [tracelessExpPair, h]

variable [LinearOrder ι] {M L : ℕ} (D : EffectiveActionData ι (Matrix n n ℂ) n' M L)

omit [LinearOrder ι] in
theorem EffectiveActionData.termSumAtExp_eq (j : ℕ) (g : ℝ)
    (Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) :
    D.termSumAtExp j g Z = D.termSum j g (tracelessExpPair n' L j Z) :=
  rfl

omit [LinearOrder ι] in
/-- **The real pair of `exp (i Z)` for a traceless Hermitian `Z`** is `tracelessExpPair`. -/
theorem realPair_unitaryField {Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ}
    (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (j : ℕ) :
    realPair n' L (Matrix.tracelessPartCLM n) j (unitaryField Z hZ) =
      tracelessExpPair n' L j Z := by
  have hT : (fun l ↦ Matrix.tracelessPartCLM n (Z l)) = Z :=
    funext fun l ↦ Matrix.tracelessPartCLM_of_trace_eq_zero (htr l)
  have hU : Unitary.toUnits ∘ unitaryField Z hZ = expField Z :=
    funext fun l ↦ Units.ext ((coe_unitaryField Z hZ l).trans (coe_expField Z l).symm)
  rw [realPair_eq_expField _ _ hU, tracelessExpPair, hT]

end Pairs

/-! ### The pairs near the flat field lie in the regularity domains -/

section Near

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {n' M L : ℕ} [NeZero n'] [NeZero L]

/-- **The pairs near the flat field lie in the regularity domains** with positive constants
(CMP 109 Lemma 4 without (iv), `expField_mem_regularSet`, at the traceless part). -/
theorem eventually_tracelessExpPair_mem_regularDomains {α₀ α₁ bc : ℝ} {side : ℕ → ℕ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hbc : 0 < bc) (j : ℕ) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ),
      ∀ Xc, tracelessExpPair n' L j Z ∈ regularDomains n' M L (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) α₀ α₁ side bc j Xc := by
  set T := Matrix.tracelessPartCLM n
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hξ : 0 < levelSpacing L j := inv_pos.2 (pow_pos hL j)
  have hρ : 0 < regularPairRadius (Fintype.card ι) ‖T‖ (levelSpacing L j) α₀ α₁ α₀ :=
    regularPairRadius_pos (norm_nonneg _) hξ hα₀ hα₁ hα₀
  have hδ : 0 < regularPairRadius (Fintype.card ι) ‖T‖ (levelSpacing L j) α₀ α₁ α₀ / (‖T‖ + 1) :=
    div_pos hρ (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) hδ]
    with Z hZ Xc
  have hZ' : ‖Z‖ < _ := mem_ball_zero_iff.1 hZ
  have hr : ‖T‖ * ‖Z‖ < regularPairRadius (Fintype.card ι) ‖T‖ (levelSpacing L j) α₀ α₁ α₀ := by
    rw [lt_div_iff₀ (by positivity)] at hZ'
    nlinarith [norm_nonneg T, norm_nonneg Z]
  exact expField_mem_regularSet _ _ (r := ‖T‖ * ‖Z‖)
    (fun l ↦ (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm Z l)
      (norm_nonneg _))) (by positivity)
    (fun l ↦ mem_complexLieAlgebra_specialUnitarySubgroup_iff.2
      (LinearMap.mem_ker.2 (Matrix.trace_tracelessPartCLM _)))
    (fun a ↦ mem_complexLieAlgebra_specialUnitarySubgroup_iff.2
      (LinearMap.mem_ker.2 (Matrix.trace_tracelessPartCLM a))) hξ hbc hr

end Near

/-! ### The torus -/

section Torus

/-- **A function on the torus invariant under the unit steps is constant.** -/
theorem eq_of_forall_add_single_one {ι β : Type*} [Finite ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    {f : (ι → ZMod n) → β} (hf : ∀ x μ, f (x + Pi.single μ 1) = f x) (x y : ι → ZMod n) :
    f y = f x := by
  have := Fintype.ofFinite ι
  have h1 (x : ι → ZMod n) (μ : ι) (k : ℕ) : f (x + Pi.single μ (k : ZMod n)) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Pi.single μ ((k + 1 : ℕ) : ZMod n) =
          (Pi.single μ (k : ZMod n) : ι → ZMod n) + Pi.single μ 1 := by
        rw [Nat.cast_succ, Pi.single_add]
      rw [h, ← add_assoc, hf, ih]
  have h2 (S : Finset ι) (x : ι → ZMod n) (c : ι → ℕ) :
      f (x + ∑ μ ∈ S, Pi.single μ (c μ : ZMod n)) = f x := by
    induction S using Finset.induction_on generalizing x with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, h1, ih]
  have hy : y = x + ∑ μ, Pi.single μ (((y - x) μ).val : ZMod n) := by
    simp only [ZMod.natCast_zmod_val, Finset.univ_sum_single]
    abel
  rw [hy, h2]

/-- **Adding a multiple of `L` shifts the block index** of side `L` on `(ℤ/LK)^ι` by the
multiple. -/
theorem cubeIndex_add_natCast_mul {ι : Type*} {L K K' : ℕ} [NeZero (L * K)] (hL : 0 < L)
    (hK : K' = K) (x : ι → ZMod (L * K)) (a : ι → ℕ) :
    cubeIndex L K' (x + fun i ↦ ((L * a i : ℕ) : ZMod (L * K))) =
      cubeIndex L K' x + fun i ↦ (a i : ZMod K') := by
  subst hK
  funext i
  simp only [cubeIndex, Pi.add_apply]
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ hL, ZMod.natCast_mod, Nat.cast_add]

/-- **The reflection `x ↦ L - 1 - x` of `(ℤ/LK)^ι` maps the block of index `q` to the block of
index `-q`** (blocks of side `L`). -/
theorem cubeIndex_natCast_sub {ι : Type*} {L K K' : ℕ} [NeZero K] (hL : 0 < L) (hK : K' = K)
    (x : ι → ZMod (L * K)) :
    cubeIndex L K' (fun i ↦ ((L - 1 : ℕ) : ZMod (L * K)) - x i) = -cubeIndex L K' x := by
  subst K'
  have : NeZero (L * K) := ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.1 hL) (NeZero.ne K)⟩
  funext i
  simp only [cubeIndex, Pi.neg_apply]
  set q := (x i).val / L
  set r := (x i).val % L
  have hr : r < L := Nat.mod_lt _ hL
  have hq : q < K := (Nat.div_lt_iff_lt_mul hL).2 (by
    have := ZMod.val_lt (x i)
    exact lt_of_lt_of_eq this (Nat.mul_comm L K))
  have hv : (x i : ZMod (L * K)) = ((L * q + r : ℕ) : ZMod (L * K)) := by
    rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hval : ((L - 1 : ℕ) : ZMod (L * K)) - x i =
      ((L * (K - q) + (L - 1 - r) : ℕ) : ZMod (L * K)) := by
    have hLK : ((L : ℕ) : ZMod (L * K)) * ((K : ℕ) : ZMod (L * K)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    rw [hv, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.le,
      Nat.cast_sub (by omega : r ≤ L - 1), Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    linear_combination (-1 : ZMod (L * K)) * hLK
  rw [hval, ZMod.val_natCast, Nat.mod_mul_right_div_self, Nat.mul_add_div hL,
    Nat.div_eq_of_lt (by omega : L - 1 - r < L), add_zero, ZMod.natCast_mod,
    Nat.cast_sub hq.le, ZMod.natCast_self, zero_sub]

/-- **The reflection about the centres of the blocks** (`blockSignedPerm` of `-1`, odd `L`) is
`x ↦ L - 1 - x` on `(ℤ/LK)^ι`. -/
theorem toPerm_blockSignedPerm_inl_neg_one_apply {ι : Type*} {L K : ℕ} (hL : Odd L)
    (x : ι → ZMod (L * K)) (i : ι) :
    (MulAction.toPerm (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ (-1 : ℤˣ) :
      SignedPerm ι)) x) i = ((L - 1 : ℕ) : ZMod (L * K)) - x i := by
  have h2 : L / 2 + L / 2 = L - 1 := by
    have := Nat.two_mul_odd_div_two (Nat.odd_iff.1 hL)
    omega
  rw [MulAction.toPerm_apply, blockSignedPerm_smul, Pi.add_apply, SignedPerm.smul_apply,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, inv_one, Equiv.Perm.coe_one, id_eq,
    Pi.sub_apply, Units.neg_smul, one_smul, ← h2, Nat.cast_add]
  abel

end Torus

/-! ### The symmetries of the term sum in logarithmic coordinates -/

section Symmetries

variable [NeZero N] {L K M : ℕ} [NeZero L] [NeZero K]
  {D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (L * K) M L}
  {𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (L * K) M L j)) →
    Set (ConfigPair (Fin 4 → ZMod (L * K)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))} {γ g : ℝ}

/-- **The term sum in logarithmic coordinates is invariant under the global conjugations by
`U(N)`** near the flat field (CMP 109 (1.19) at a constant gauge transformation): `u` times a
scalar `c`, `c^N = det u⁻¹`, is a constant `SL(N, ℂ)` frame inducing the same conjugation. -/
theorem EffectiveActionData.eventually_termSumAtExp_fieldConj
    (hD : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N))
      (isClosed_specialUnitarySubgroup _) 𝒰 γ 1) (hg : g ∈ Set.Icc 0 γ)
    (hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      ∀ Xc, IsLocalizationDomain _ Xc → tracelessExpPair (L * K) L 1 Z ∈ 𝒰 1 Xc)
    (u : unitary (Matrix (Fin N) (Fin N) ℂ)) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      D.termSumAtExp 1 g (fieldConj (Unitary.toUnits u) Z) = D.termSumAtExp 1 g Z := by
  set g₀ : (Matrix (Fin N) (Fin N) ℂ)ˣ := Unitary.toUnits u
  have hdet : (g₀ : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g₀.isUnit).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((g₀ : Matrix (Fin N) (Fin N) ℂ).det)⁻¹
    (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hc
    exact inv_ne_zero hdet hc.symm
  set s : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    Units.map (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ)).toMonoidHom (Units.mk0 c hc0)
  have hs_coe : (s : Matrix (Fin N) (Fin N) ℂ) = algebraMap ℂ _ c := rfl
  have hs (a : Matrix (Fin N) (Fin N) ℂ) : (s : Matrix (Fin N) (Fin N) ℂ) * a = a * s := by
    rw [hs_coe]
    exact Algebra.commutes c a
  have hv : s * g₀ ∈ Unitary.complexification (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) := by
    rw [complexification_specialUnitarySubgroup, mem_specialLinearUnits_iff, Units.val_mul,
      Matrix.det_mul, hs_coe, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, hc, mul_one, inv_mul_cancel₀ hdet]
  have hproj (h : (Matrix (Fin N) (Fin N) ℂ)ˣ) (a : Matrix (Fin N) (Fin N) ℂ) :
      Matrix.tracelessPartCLM (Fin N) ((h : Matrix (Fin N) (Fin N) ℂ) * a *
        ((h⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) =
        h * Matrix.tracelessPartCLM (Fin N) a *
          ((h⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.tracelessPartCLM_units_conj h a
  filter_upwards [hU] with Z hZ
  have hT : (fun l ↦ Matrix.tracelessPartCLM (Fin N) (fieldConj g₀ Z l)) =
      fieldConj g₀ (fun l ↦ Matrix.tracelessPartCLM (Fin N) (Z l)) :=
    funext fun l ↦ Matrix.tracelessPartCLM_units_conj g₀ (Z l)
  have hP : tracelessExpPair (L * K) L 1 (fieldConj g₀ Z) =
      pairGaugeTransform (Pi.single · 1) (fun _ ↦ s * g₀) (tracelessExpPair (L * K) L 1 Z) := by
    rw [pairGaugeTransform_const_mul_of_commute _ hs, tracelessExpPair, tracelessExpPair, hT,
      expField_fieldConj (Pi.single · 1), pairGaugeTransform_current _ _ hproj]
  rw [D.termSumAtExp_eq, D.termSumAtExp_eq, hP,
    EffectiveActionData.termSum_pairGaugeTransform hD hg hZ fun _ ↦ hv]

omit [NeZero N] in
/-- **The term sum in logarithmic coordinates is invariant on the traceless Hermitian fields
under the gauge transformations equal to `1` at the block centres** near the flat field
(CMP 109 (1.19)): such a `U(N)`-valued transformation between two `SU(N)` fields has constant
determinant along the links, hence is `SU(N)`-valued, a transformation of `G^c = SL(N, ℂ)`. -/
theorem EffectiveActionData.eventually_termSumAtExp_gaugeTransform
    (hD : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N))
      (isClosed_specialUnitarySubgroup _) 𝒰 γ 1) (hg : g ∈ Set.Icc 0 γ)
    (hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      ∀ Xc, IsLocalizationDomain _ Xc → tracelessExpPair (L * K) L 1 Z ∈ 𝒰 1 Xc) :
    ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) ×
        (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2),
        p.1 ∈ tracelessFields (Fin N) _ → p.2 ∈ tracelessFields (Fin N) _ →
        ∀ u : (Fin 4 → ZMod (L * K)) → unitary (Matrix (Fin N) (Fin N) ℂ),
        (∀ z, u (torusBlockCenter L K z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → D.termSumAtExp 1 g p.2 = D.termSumAtExp 1 g p.1 := by
  have hfst : Tendsto (fun p : (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ) × (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ) ↦ p.1) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto (0, 0)
  filter_upwards [hfst.eventually hU] with p hp h₁ h₂ ht₁ ht₂ u hu1 h
  have hdet1 (Z : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
      (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (l) :
      ((unitaryField Z hZ l : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ).det = 1 := by
    rw [← toUnitary_specialUnitaryField Z hZ htr l, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 (specialUnitaryField Z hZ htr l).2).2
  have hstep (x : Fin 4 → ZMod (L * K)) (μ : Fin 4) :
      ((u (x + Pi.single μ 1) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ).det =
      ((u x : unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ).det := by
    have hl0 := congrFun h ⟨x, μ⟩
    rw [gaugeTransform_apply] at hl0
    have hl : ((unitaryField p.2 h₂ ⟨x, μ⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ).det = ((u x * unitaryField p.1 h₁ ⟨x, μ⟩ *
          (u (x + Pi.single μ 1))⁻¹ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ).det :=
      congrArg (fun w : unitary (Matrix (Fin N) (Fin N) ℂ) ↦ (w : Matrix (Fin N) (Fin N) ℂ).det)
        hl0
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.det_mul, Matrix.det_mul, hdet1 _ h₂ ht₂,
      hdet1 _ h₁ ht₁, mul_one] at hl
    have hinv : (((u (x + Pi.single μ 1))⁻¹ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ).det * ((u (x + Pi.single μ 1) :
          unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
      rw [← Matrix.det_mul, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
        Matrix.det_one]
    have hl' : 1 = ((u x : unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ).det *
        (((u (x + Pi.single μ 1))⁻¹ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
          Matrix (Fin N) (Fin N) ℂ).det := hl
    calc _ = ((u x : unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ).det *
          ((((u (x + Pi.single μ 1))⁻¹ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ).det * ((u (x + Pi.single μ 1) :
              unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ).det) := by
            rw [← mul_assoc, ← hl', one_mul]
      _ = _ := by rw [hinv, mul_one]
  have hw (x : Fin 4 → ZMod (L * K)) : (Unitary.toUnits ∘ u) x ∈
      Unitary.complexification (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) := by
    rw [complexification_specialUnitarySubgroup, mem_specialLinearUnits_iff, Function.comp_apply,
      Unitary.val_toUnits_apply,
      eq_of_forall_add_single_one (f := fun x ↦ ((u x : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ).det) hstep (torusBlockCenter L K 0) x, hu1,
      OneMemClass.coe_one, Matrix.det_one]
  have e₁ : realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField p.1 h₁) =
      tracelessExpPair (L * K) L 1 p.1 := realPair_unitaryField h₁ ht₁ 1
  have e₂ : realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField p.2 h₂) =
      tracelessExpPair (L * K) L 1 p.2 := realPair_unitaryField h₂ ht₂ 1
  have eg : realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField p.2 h₂) =
      pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ u)
        (realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField p.1 h₁)) :=
    (congrArg (realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1) h).trans
      (realPair_gaugeTransform Matrix.tracelessPartCLM_unitary_conj 1 u _)
  have hP : ∀ Xc, IsLocalizationDomain _ Xc →
      realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField p.1 h₁) ∈ 𝒰 1 Xc :=
    fun Xc hX ↦ e₁ ▸ hp Xc hX
  calc D.termSumAtExp 1 g p.2
      = D.termSum 1 g (realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1
          (unitaryField p.2 h₂)) := by rw [e₂]; rfl
    _ = D.termSum 1 g (realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1
          (unitaryField p.1 h₁)) := by
        rw [eg]
        exact EffectiveActionData.termSum_pairGaugeTransform hD hg hP hw
    _ = D.termSumAtExp 1 g p.1 := by rw [e₁]; rfl

omit [NeZero N] in
/-- **The term sum in logarithmic coordinates is invariant on the Hermitian fields under the
translations by whole blocks** near the flat field (CMP 109 p. 263, lattice symmetry): the
translation by `L s` is a cubical bijection of the fine torus preserving the blocks of side `L`,
and the real pairs of `exp (i Z₀)` and of its translate lie in the domains. -/
theorem EffectiveActionData.eventually_termSumAtExp_fieldShift
    (hD : D.IsSymmetricAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 γ 1) (hg : g ∈ Set.Icc 0 γ)
    (hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      ∀ Xc, IsLocalizationDomain _ Xc → tracelessExpPair (L * K) L 1 Z ∈ 𝒰 1 Xc)
    (s : Fin 4 → ZMod K) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      fieldStar Z = Z →
        D.termSumAtExp 1 g (fieldShift (fineShift L K s) Z) = D.termSumAtExp 1 g Z := by
  set t := fineShift L K s
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hsh : Tendsto (fieldShift t : (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ) → _) (𝓝 0) (𝓝 0) := by
    have h := (fieldShiftCLM (A := Matrix (Fin N) (Fin N) ℂ) (ι := Fin 4) t).continuous.tendsto 0
    rw [map_zero] at h
    exact h
  filter_upwards [hU, hsh.eventually hU] with Z hZ hZs hstar
  set W : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ :=
    fun l ↦ Matrix.tracelessPartCLM (Fin N) (Z l) with hWdef
  have hW : fieldStar W = W := funext fun l ↦
    (Matrix.isSelfAdjoint_tracelessPartCLM (congrFun hstar l)).star_eq
  have htr : W ∈ tracelessFields (Fin N) _ := fun l ↦ Matrix.trace_tracelessPartCLM _
  have hWs : fieldStar (fieldShift t W) = fieldShift t W := funext fun l ↦ congrFun hW _
  have htrs : fieldShift t W ∈ tracelessFields (Fin N) _ := fun l ↦ htr _
  have e1 : tracelessExpPair (L * K) L 1 Z =
      realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField W hW) := by
    rw [realPair_unitaryField hW htr, hWdef, tracelessExpPair_tracelessPart]
  have e2 : tracelessExpPair (L * K) L 1 (fieldShift t Z) =
      realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1
        (unitaryField (fieldShift t W) hWs) := by
    rw [realPair_unitaryField hWs htrs, ← tracelessExpPair_tracelessPart]
    rfl
  have hcub : cubicalFieldMap (Pi.single · 1) (Equiv.addRight (-t)) 1 (fun _ ↦ 1)
      (unitaryField W hW) = unitaryField (fieldShift t W) hWs := by
    funext l
    simp [cubicalFieldMap, linkMap, fieldShift, unitaryField]
    rfl
  have hneg : -t = fun i ↦ ((L * (K - (s i).val) : ℕ) : ZMod (L * K)) := by
    funext i
    rw [Nat.cast_mul, Nat.cast_sub (ZMod.val_lt (s i)).le, mul_sub, ← Nat.cast_mul,
      ZMod.natCast_self, zero_sub]
    simp [t, fineShift]
  have hKdiv : L * K / L ^ 1 = K := by rw [pow_one, Nat.mul_div_cancel_left _ hL]
  have hblock (x y : Fin 4 → ZMod (L * K)) :
      cubeIndex (L ^ 1) (L * K / L ^ 1) x = cubeIndex (L ^ 1) (L * K / L ^ 1) y ↔
        cubeIndex (L ^ 1) (L * K / L ^ 1) (Equiv.addRight (-t) x) =
          cubeIndex (L ^ 1) (L * K / L ^ 1) (Equiv.addRight (-t) y) := by
    simp only [Equiv.coe_addRight, hneg, pow_one]
    rw [cubeIndex_add_natCast_mul hL (by simpa using hKdiv),
      cubeIndex_add_natCast_mul hL (by simpa using hKdiv), add_left_inj]
  have hcubical : IsCubical (Pi.single · 1) (Equiv.addRight (-t)) 1 (fun _ ↦ (1 : ℤˣ)) := by
    intro x i
    change x + Pi.single i 1 + -t = x + -t + ((1 : ℤˣ) : ℤ) • Pi.single i 1
    rw [Units.val_one, one_smul]
    abel
  have hadm : IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (unitaryField W hW) :=
    fun Xc hX ↦ e1 ▸ hZ Xc hX
  have hadm' : IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1
      (cubicalFieldMap (Pi.single · 1) (Equiv.addRight (-t)) 1 (fun _ ↦ 1)
        (unitaryField W hW)) :=
    fun Xc hX ↦ by rw [hcub]; exact e2 ▸ hZs Xc hX
  rw [D.termSumAtExp_eq, D.termSumAtExp_eq, e2, e1, ← hcub]
  exact hD _ _ _ hcubical hblock g hg _ hadm hadm'

/-- **The term sum in logarithmic coordinates is invariant under the gauge chart** near the flat
field (CMP 109 (1.19) at the frames `exp (i ω₀(block x))`, `ω₀` the traceless part, which are
`SL(N, ℂ)`-valued): the traceless part of the chart `-i log (exp (i ω) exp (i Z) exp (-i ω′))` has
the exponential `exp (i ω₀) exp (i Z₀) exp (-i ω₀′)`, the traces adding up near the flat field
(`det (exp A) = exp (tr A)`). This is the Ward identity read by the polarisation kernel. -/
theorem EffectiveActionData.eventually_termSumAtExp_gaugeChart
    (hD : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N))
      (isClosed_specialUnitarySubgroup _) 𝒰 γ 1) (hg : g ∈ Set.Icc 0 γ)
    (hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      ∀ Xc, IsLocalizationDomain _ Xc → tracelessExpPair (L * K) L 1 Z ∈ 𝒰 1 Xc) :
    ∀ᶠ q : ((Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ) ×
        (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) in 𝓝 0,
      D.termSumAtExp 1 g (gaugeChart L K q.1 q.2) = D.termSumAtExp 1 g q.2 := by
  set T := Matrix.tracelessPartCLM (Fin N)
  have htrc : Continuous fun X : Matrix (Fin N) (Fin N) ℂ ↦ X.trace :=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).continuous_of_finiteDimensional
  -- the traces of the chart add up near the flat field
  have htr : ∀ᶠ q : ((Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ) ×
      (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) in 𝓝 0,
      ∀ l : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4),
        ‖(gaugeChart L K q.1 q.2 l).trace - ((q.1 (torusBlockIndex L K l.site)).trace +
          (q.2 l).trace - (q.1 (torusBlockIndex L K (l.target (Pi.single · 1)))).trace)‖ <
          2 * Real.pi := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    have hc : ContinuousAt (fun q : ((Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ) ×
        (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) ↦
        (gaugeChart L K q.1 q.2 l).trace - ((q.1 (torusBlockIndex L K l.site)).trace +
          (q.2 l).trace - (q.1 (torusBlockIndex L K (l.target (Pi.single · 1)))).trace)) 0 := by
      have h1 : ContinuousAt (fun q : ((Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ) ×
          (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) ↦
          gaugeChart L K q.1 q.2 l) 0 :=
        (continuous_apply l).continuousAt.comp
          (analyticAt_gaugeChart (L := L) (N := K) (A := Matrix (Fin N) (Fin N) ℂ)).continuousAt
      exact (htrc.continuousAt.comp h1).sub ((((htrc.comp ((continuous_apply _).comp
        continuous_fst)).add (htrc.comp ((continuous_apply l).comp continuous_snd))).sub
          (htrc.comp ((continuous_apply _).comp continuous_fst))).continuousAt)
    have h0 : (gaugeChart L K (0 : (Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ)
        (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) l).trace -
        (((0 : (Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ)
          (torusBlockIndex L K l.site)).trace +
          ((0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) l).trace -
          ((0 : (Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ)
            (torusBlockIndex L K (l.target (Pi.single · 1)))).trace) = 0 := by
      simp [gaugeChart_zero_zero]
    have hball := hc.preimage_mem_nhds (Metric.ball_mem_nhds _ Real.two_pi_pos)
    refine Filter.mem_of_superset hball fun q hq ↦ ?_
    have hq' := Metric.mem_ball.1 hq
    rw [Prod.fst_zero, Prod.snd_zero, h0, dist_zero_right] at hq'
    exact hq'
  have hsnd : Tendsto (fun q : ((Fin 4 → ZMod K) → Matrix (Fin N) (Fin N) ℂ) ×
      (LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) ↦ q.2)
      (𝓝 0) (𝓝 0) := continuous_snd.tendsto' 0 0 rfl
  filter_upwards [eventually_expField_gaugeChart (L := L) (N := K)
    (A := Matrix (Fin N) (Fin N) ℂ), htr, hsnd.eventually hU] with q hexp htrq hq
  -- the traceless frames are `SL(N, ℂ)`-valued
  set w : (Fin 4 → ZMod (L * K)) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    blockFrames L K fun z ↦ T (q.1 z) with hwdef
  have hw (x : Fin 4 → ZMod (L * K)) : w x ∈
      Unitary.complexification (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) := by
    rw [complexification_specialUnitarySubgroup, mem_specialLinearUnits_iff, hwdef, blockFrames,
      det_coe_expUnit_I_smul, Matrix.trace_tracelessPartCLM, mul_zero, Complex.exp_zero]
  have hproj (h : (Matrix (Fin N) (Fin N) ℂ)ˣ) (a : Matrix (Fin N) (Fin N) ℂ) :
      T ((h : Matrix (Fin N) (Fin N) ℂ) * a *
        ((h⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) =
        h * T a * ((h⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.tracelessPartCLM_units_conj h a
  have hcard : (Fintype.card (Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact Nat.cast_ne_zero.2 (NeZero.ne N)
  -- the exponential field of the traceless part of the chart
  have hfield : (expField fun l ↦ T (gaugeChart L K q.1 q.2 l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w
        (expField fun l ↦ T (q.2 l)) := by
    funext l
    apply Units.ext
    set a := q.1 (torusBlockIndex L K l.site)
    set a' := q.1 (torusBlockIndex L K (l.target (Pi.single · 1)))
    set Y := gaugeChart L K q.1 q.2 l
    have hl : ((expUnit (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) = (expUnit (Complex.I • a) : (Matrix (Fin N) (Fin N) ℂ)ˣ) *
          ((expUnit (Complex.I • q.2 l) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) *
          (((expUnit (Complex.I • a'))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) := by
      have := congrArg (fun V : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ ((V l : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) hexp
      simpa only [gaugeTransform_apply, Units.val_mul, blockFrames, expField] using this
    -- the traces add up
    have htrY : Y.trace = a.trace + (q.2 l).trace - a'.trace := by
      have hdet := congrArg Matrix.det hl
      rw [det_coe_expUnit_I_smul, Matrix.det_mul, Matrix.det_mul, det_coe_expUnit_I_smul,
        det_coe_expUnit_I_smul] at hdet
      have hinv : (((expUnit (Complex.I • a'))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ).det = Complex.exp (-(Complex.I * a'.trace)) := by
        rw [Complex.exp_neg, ← det_coe_expUnit_I_smul]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
      rw [hinv, ← Complex.exp_add, ← Complex.exp_add] at hdet
      have h1 : Complex.exp (Complex.I * (Y.trace - (a.trace + (q.2 l).trace - a'.trace))) = 1 := by
        rw [mul_sub, Complex.exp_sub, hdet, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
        congr 1
        ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
      have hlt := htrq l
      have hk0 : k = 0 := by
        have hn : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ < 2 * Real.pi := by
          rw [← hk, norm_mul, Complex.norm_I, one_mul]
          exact hlt
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
          Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos] at hn
        have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hk0, Int.cast_zero, zero_mul, mul_eq_zero] at hk
      rcases hk with h | h
      · exact absurd h Complex.I_ne_zero
      · exact sub_eq_zero.1 h
    rw [gaugeTransform_apply, Units.val_mul, Units.val_mul]
    simp only [hwdef, blockFrames, expField]
    rw [coe_expUnit_I_smul_tracelessPart, coe_expUnit_I_smul_tracelessPart,
      coe_expUnit_I_smul_tracelessPart, coe_expUnit_I_smul_tracelessPart_inv, hl, htrY]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hP : tracelessExpPair (L * K) L 1 (gaugeChart L K q.1 q.2) =
      pairGaugeTransform (Pi.single · 1) w (tracelessExpPair (L * K) L 1 q.2) := by
    rw [tracelessExpPair, tracelessExpPair, hfield, pairGaugeTransform_current _ _ hproj]
  rw [D.termSumAtExp_eq, D.termSumAtExp_eq, hP,
    EffectiveActionData.termSum_pairGaugeTransform hD hg hq hw]

omit [NeZero N] [NeZero L] in
/-- **The term sum in logarithmic coordinates is invariant on the Hermitian fields under the
reflection about the centres of the blocks** near the flat field, for odd `L` (CMP 109 p. 263,
lattice symmetry): the reflection `x ↦ L - 1 - x` is a cubical bijection of the fine torus mapping
the blocks of side `L` to blocks, and the real pairs of `exp (i Z₀)` and of its reflection lie in
the domains. -/
theorem EffectiveActionData.eventually_termSumAtExp_reflection (hL : Odd L)
    (hD : D.IsSymmetricAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 γ 1) (hg : g ∈ Set.Icc 0 γ)
    (hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      ∀ Xc, IsLocalizationDomain _ Xc → tracelessExpPair (L * K) L 1 Z ∈ 𝒰 1 Xc) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
      fieldStar Z = Z → D.termSumAtExp 1 g (latticeIsometryCLM (ZMod (L * K))
        (Matrix (Fin N) (Fin N) ℂ) (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) =
        D.termSumAtExp 1 g Z := by
  set r : SignedPerm (Fin 4) := SemidirectProduct.inl fun _ ↦ -1 with hr
  set φ : (Fin 4 → ZMod (L * K)) ≃ (Fin 4 → ZMod (L * K)) := MulAction.toPerm (blockSignedPerm L r)
  set σ : Equiv.Perm (Fin 4) := r.right
  set sg : Fin 4 → ℤˣ := fun i ↦ r.left (r.right i)
  set S := latticeIsometryCLM (ZMod (L * K)) (Matrix (Fin N) (Fin N) ℂ) (blockSignedPerm L r)
  have hS : S = cubicalFieldCLM (Pi.single · 1) φ σ sg := latticeIsometryCLM_blockSignedPerm r
  have hL0 : 0 < L := hL.pos
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by
    have h := S.continuous.tendsto 0
    rw [map_zero] at h
    exact h
  filter_upwards [hU, hSt.eventually hU] with Z hZ hZs hstar
  set W : LatticeLink (Fin 4 → ZMod (L * K)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ :=
    fun l ↦ Matrix.tracelessPartCLM (Fin N) (Z l) with hWdef
  have hW : fieldStar W = W := funext fun l ↦
    (Matrix.isSelfAdjoint_tracelessPartCLM (congrFun hstar l)).star_eq
  have htr : W ∈ tracelessFields (Fin N) _ := fun l ↦ Matrix.trace_tracelessPartCLM _
  have hTS : (fun l ↦ Matrix.tracelessPartCLM (Fin N) (S Z l)) = S W := by
    funext l
    rw [hS, cubicalFieldCLM_apply, cubicalFieldCLM_apply]
    split_ifs
    · rfl
    · exact map_neg _ _
  have hWs : fieldStar (S W) = S W := by rw [hS, fieldStar_cubicalFieldCLM, ← hS, hW]
  have htrs : S W ∈ tracelessFields (Fin N) _ := by
    rw [hS]
    exact cubicalFieldCLM_mem_tracelessFields _ _ _ _ htr
  have e1 : tracelessExpPair (L * K) L 1 Z =
      realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField W hW) := by
    rw [realPair_unitaryField hW htr, hWdef, tracelessExpPair_tracelessPart]
  have e2 : tracelessExpPair (L * K) L 1 (S Z) =
      realPair (L * K) L (Matrix.tracelessPartCLM (Fin N)) 1 (unitaryField (S W) hWs) := by
    rw [realPair_unitaryField hWs htrs, ← tracelessExpPair_tracelessPart, hTS]
  have hsg (i : Fin 4) : sg i ≠ 1 := by
    simp only [sg, hr, SemidirectProduct.left_inl]
    decide
  have hcub : cubicalFieldMap (Pi.single · 1) φ σ sg (unitaryField W hW) =
      unitaryField (S W) hWs := by
    funext l
    rw [cubicalFieldMap, ite_eq_right (hsg _)]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    apply Subtype.ext
    simp only [unitaryField, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, OneMemClass.coe_one]
    rw [show S W l = -W ((linkMap (Pi.single · 1) φ σ sg).symm l) by
      rw [hS, cubicalFieldCLM_apply, ite_eq_right (hsg _)], smul_neg]
    exact exp_neg_mul_exp_cstar _
  have hKdiv : L * K / L ^ 1 = K := by rw [pow_one, Nat.mul_div_cancel_left _ hL0]
  have hφ (x : Fin 4 → ZMod (L * K)) :
      φ x = fun i ↦ ((L - 1 : ℕ) : ZMod (L * K)) - x i :=
    funext fun i ↦ toPerm_blockSignedPerm_inl_neg_one_apply hL x i
  have hblock (x y : Fin 4 → ZMod (L * K)) :
      cubeIndex (L ^ 1) (L * K / L ^ 1) x = cubeIndex (L ^ 1) (L * K / L ^ 1) y ↔
        cubeIndex (L ^ 1) (L * K / L ^ 1) (φ x) = cubeIndex (L ^ 1) (L * K / L ^ 1) (φ y) := by
    simp only [pow_one]
    rw [hφ, hφ, cubeIndex_natCast_sub hL0 hKdiv, cubeIndex_natCast_sub hL0 hKdiv, neg_inj]
  have hadm : IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (unitaryField W hW) :=
    fun Xc hX ↦ e1 ▸ hZ Xc hX
  have hadm' : IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1
      (cubicalFieldMap (Pi.single · 1) φ σ sg (unitaryField W hW)) :=
    fun Xc hX ↦ by rw [hcub]; exact e2 ▸ hZs Xc hX
  rw [D.termSumAtExp_eq, D.termSumAtExp_eq, e2, e1, ← hcub]
  exact hD _ _ _ (isCubical_toPerm_blockSignedPerm r) hblock g hg _ hadm hadm'

end Symmetries

/-! ### The coefficient of the first level of a representation -/

open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient of the first level of a representation of the Wilson
torus exists, and the coupling kernel is read off it** (CMP 109 (1.20)–(1.21) at one averaging
step): on the torus `(ℤ/2L^{m+1})⁴` of a level `k ≥ 1` of the representation whose earlier steps
run in Bałaban's regime, with `ε₀` below the one-step threshold, a positive cube gauge constant
and the regular pairs at smaller radii in Bałaban's domains (CMP 109 p. 262,
`BalabanParameters.RegularPairsInDomains`), there is `π` with
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` for the polarisation tensor of the level-1 term
sum in logarithmic coordinates read through the `SU(N)` chart, and
`couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u = Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩`. -/
theorem IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq [NeZero N] {L : ℕ}
    [NeZero L] {o : List (Fin 4)} {𝔭 : BalabanParameters} {γ g₀ : ℝ} {x : ℕ → ℝ}
    {D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L}
    (hR : IsBalabanRepresentation N L 𝔭 γ g₀ x D) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hε₀ : 0 < 𝔭.ε₀) (hε₀' : 2 * ((Fintype.card (Fin 4) : ℝ) + 1) ^ 2 * 𝔭.ε₀ < 1)
    (hcG : 0 < 𝔭.cubeGauge) (hγ : 0 < γ) {k m : ℕ} (hk : 1 ≤ k)
    (hreg : ∀ i < k, (γ ^ 2)⁻¹ ≤ x i) (hp : ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1)
    (hpairs : 𝔭.RegularPairsInDomains N L (m + 1)) :
    ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
            (coarseLogC L (towerSize L 2 m)))
            ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
          π (x - x') μ ν * (a * b).trace) ∧
      ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u =
        (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
          ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  obtain ⟨-, hcoup, -, hcl, -⟩ := hR.2.1 k hreg (m + 1) hp
  obtain ⟨hDa, hDg, hDs⟩ := hcl 1 le_rfl hk
  obtain ⟨α₀', α₁', h0', h1', hsub⟩ := hpairs
  have h1m : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hb' : 0 < 𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀' :=
    mul_pos (mul_pos (mul_pos hcG hL) (pow_pos hL _)) h0'
  have hg : (D (m + 1)).coupling 0 ∈ Set.Icc 0 γ := by
    rw [(hcoup 0 (Nat.zero_le k)).2]
    refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
    have h1 : γ⁻¹ ≤ √(x 0) := by
      have h := Real.sqrt_le_sqrt (hreg 0 hk)
      rwa [Real.sqrt_inv, Real.sqrt_sq hγ.le] at h
    simpa using inv_anti₀ (inv_pos.2 hγ) h1
  have : NeZero (cubeCount (towerSize L 2 (m + 1)) (L ^ 𝔭.m') L 1) := by
    have hm : 𝔭.m' + 1 ≤ m + 1 := by
      have := hp 1 hk
      unfold BalabanParameters.volumeFloor at this
      omega
    refine ⟨Nat.pos_iff_ne_zero.1 (Nat.div_pos ?_ (Nat.pos_of_ne_zero (by simp [NeZero.ne L])))⟩
    rw [towerSize_eq, pow_one, ← pow_succ]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hm).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  have h1 : ∀ Xc, IsLocalizationDomain _ Xc →
      flatPair _ _ _ ∈ 𝔭.analyticityDomains N L (m + 1) 1 Xc :=
    fun Xc _ ↦ hsub 1 h1m Xc (flatPair_mem_regularDomains h0' h1' hb' 1 Xc)
  have hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ), ∀ Xc, IsLocalizationDomain _ Xc →
        tracelessExpPair (L * towerSize L 2 m) L 1 Z ∈ 𝔭.analyticityDomains N L (m + 1) 1 Xc :=
    (eventually_tracelessExpPair_mem_regularDomains (M := L ^ 𝔭.m') h0' h1' hb' 1).mono
      fun Z h Xc _ ↦ hsub 1 h1m Xc (h Xc)
  have hsel := (eventually_isAdmissibleAt_selectedBackground_regularDomains (o := o) ho ho' m 1
    (M := L ^ 𝔭.m') (side := fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) h0' h1' hb'
    (G := coarseLogC L (towerSize L 2 m))
    ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩).mono
      fun X h Xc hX ↦ hsub 1 h1m Xc (h Xc hX)
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hκ : 0 < 𝔭.ε₀ * levelSpacing L 1 ^ 2 := by positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ :=
    minimumHypotheses_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L)
      (N := towerSize L 2 m) hκ (LargeField.competitorBound_of_lt hε₀')
  have hφ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := Fin N)
    (L := L) (N := towerSize L 2 m) ho ho'
      ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  obtain ⟨π, hπ⟩ := hφ.exists_polarization_eq_mul_trace_sub ho ho' hG hGs hGt hGM hMG ha hc hκ
    hMc (fun u ↦ (eventually_coarseLogC_fieldConj (Unitary.toUnits u)).mono fun _ h _ ↦ h)
    (fun s ↦ Eventually.of_forall fun Z _ ↦ coarseLogC_fieldShift Z s)
    ((D (m + 1)).analyticAt_termSumAtExp hDa hg h1)
    ((D (m + 1)).eventually_termSumAtExp_fieldConj (K := towerSize L 2 m) hDg hg hU)
    (fun s ↦ (D (m + 1)).eventually_termSumAtExp_fieldShift (K := towerSize L 2 m) hDs hg hU s)
    ((D (m + 1)).eventually_termSumAtExp_gaugeTransform (K := towerSize L 2 m) hDg hg hU)
  exact ⟨π, hπ, fun u ↦ couplingKernelOnTorus_one_eq_of_mem ho ho' hε₀ m hDa hDg h1
    (T := fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) hG hGs hGt hGM hMG ha hc hMc
    hsel hg hπ u⟩


open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient of the first level of a representation is a polarisation
kernel** (CMP 109 (5.7)–(5.9) at one averaging step, `SU(N)`, `N ≥ 2`, odd `L`), for a
representation with one-step maps `T` (on any domains `Dom`) and a coarse constraint `G` on the
torus `(ℤ/2L^{m+1})⁴` with the hypotheses of the minimum theorem for `(G, T m)`
(`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`; `M` continuous on
the plaquettes within `ε₀ L⁻²` of `1`) and `G` covariant near the flat field under the gauge
charts, the constant unitary conjugations, the translations by whole blocks and the reflection
about the centre of the block `0`: under the hypotheses of
`IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq` (CMP 109 p. 262 the one input), the
coefficient `π` of the polarisation tensor of the level-1 term sum through the `SU(N)` chart of
`G` exists, is a polarisation kernel (bond exchange, the Ward identity from the gauge chart,
hypercubic covariance and the reflection), and the coupling kernel of the first level at `T` is
read off it. At CMP 109's double-contour default (0.4):
`IsBalabanRepresentation.exists_isPolarizationKernel_one_coarseLogC`. At [CA]'s `𝓜` and
`barycentricCoarseLogC r`: the minimum hypotheses
(`eventually_minimumHypotheses_extendedBlockAverageMap`), the conjugations
(`eventually_barycentricCoarseLogC_unitary_fieldConj`), the translations
(`barycentricCoarseLogC_fieldShift`), the reflection
(`eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform`) and the gauge charts
(`eventually_barycentricCoarseLogC_gaugeChart_uniform`):
`IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap`. -/
theorem IsBalabanRepresentation.exists_isPolarizationKernel_one [NeZero N] (hN : 2 ≤ N) {L : ℕ}
    [NeZero L] (hLodd : Odd L) {o : List (Fin 4)} {𝔭 : BalabanParameters} {γ g₀ : ℝ} {x : ℕ → ℝ}
    {D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L}
    {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hR : IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom T) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hε₀ : 0 < 𝔭.ε₀) (hcG : 0 < 𝔭.cubeGauge) (hγ : 0 < γ) {k m : ℕ} (hk : 1 ≤ k)
    (hreg : ∀ i < k, (γ ^ 2)⁻¹ ≤ x i) (hp : ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1)
    (hpairs : 𝔭.RegularPairsInDomains N L (m + 1))
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        𝔭.ε₀ * levelSpacing L 1 ^ 2})
    (hGω : ∀ᶠ p : ((Fin 4 → ZMod (towerSize L 2 m)) → Matrix (Fin N) (Fin N) ℂ) ×
        (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        in 𝓝 0,
      G (gaugeChart L (towerSize L 2 m) p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    (hGc : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ), fieldStar Z = Z →
        G (fieldConj (Unitary.toUnits u) Z) = fieldConj (Unitary.toUnits u) (G Z))
    (hGsh : ∀ s : Fin 4 → ZMod (towerSize L 2 m),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ), fieldStar Z = Z →
        G (fieldShift (fineShift L (towerSize L 2 m) s) Z) = fieldShift s (G Z))
    (hGr : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ), fieldStar Z = Z →
      G (latticeIsometryCLM (ZMod (L * towerSize L 2 m)) (Matrix (Fin N) (Fin N) ℂ)
        (blockSignedPerm L (SemidirectProduct.inl fun _ ↦ -1)) Z) =
        latticeIsometryCLM (ZMod (towerSize L 2 m)) (Matrix (Fin N) (Fin N) ℂ)
          (SemidirectProduct.inr (SemidirectProduct.inl fun _ ↦ -1)) (G Z)) :
    ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G)
            ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
          π (x - x') μ ν * (a * b).trace) ∧
      IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
      ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u T =
        (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
          ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  obtain ⟨-, hcoup, -, hcl, -⟩ := hR.2.1 k hreg (m + 1) hp
  obtain ⟨hDa, hDg, hDs⟩ := hcl 1 le_rfl hk
  obtain ⟨α₀', α₁', h0', h1', hsub⟩ := hpairs
  have h1m : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hb' : 0 < 𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀' :=
    mul_pos (mul_pos (mul_pos hcG hL) (pow_pos hL _)) h0'
  have hg : (D (m + 1)).coupling 0 ∈ Set.Icc 0 γ := by
    rw [(hcoup 0 (Nat.zero_le k)).2]
    refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
    have h1 : γ⁻¹ ≤ √(x 0) := by
      have h := Real.sqrt_le_sqrt (hreg 0 hk)
      rwa [Real.sqrt_inv, Real.sqrt_sq hγ.le] at h
    simpa using inv_anti₀ (inv_pos.2 hγ) h1
  have : NeZero (cubeCount (towerSize L 2 (m + 1)) (L ^ 𝔭.m') L 1) := by
    have hm : 𝔭.m' + 1 ≤ m + 1 := by
      have := hp 1 hk
      unfold BalabanParameters.volumeFloor at this
      omega
    refine ⟨Nat.pos_iff_ne_zero.1 (Nat.div_pos ?_ (Nat.pos_of_ne_zero (by simp [NeZero.ne L])))⟩
    rw [towerSize_eq, pow_one, ← pow_succ]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hm).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  have h1 : ∀ Xc, IsLocalizationDomain _ Xc →
      flatPair _ _ _ ∈ 𝔭.analyticityDomains N L (m + 1) 1 Xc :=
    fun Xc _ ↦ hsub 1 h1m Xc (flatPair_mem_regularDomains h0' h1' hb' 1 Xc)
  have hU : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ), ∀ Xc, IsLocalizationDomain _ Xc →
        tracelessExpPair (L * towerSize L 2 m) L 1 Z ∈ 𝔭.analyticityDomains N L (m + 1) 1 Xc :=
    (eventually_tracelessExpPair_mem_regularDomains (M := L ^ 𝔭.m') h0' h1' hb' 1).mono
      fun Z h Xc _ ↦ hsub 1 h1m Xc (h Xc)
  have hsel := (eventually_isAdmissibleAt_selectedBackground_regularDomains (o := o) ho ho' m 1
    (M := L ^ 𝔭.m') (side := fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) h0' h1' hb'
    hG).mono fun X h Xc hX ↦ hsub 1 h1m Xc (h Xc hX)
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hκ : 0 < 𝔭.ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have hφ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := Fin N)
    (L := L) (N := towerSize L 2 m) ho ho' hG
  obtain ⟨π, hπ, hker⟩ := hφ.exists_isPolarizationKernel ho ho'
    (by rw [Fintype.card_fin]; omega) hG hGs hGt hGM hMG ha hc hκ hMc hGω hGc hGsh hGr
    ((D (m + 1)).analyticAt_termSumAtExp hDa hg h1)
    ((D (m + 1)).eventually_termSumAtExp_fieldConj (K := towerSize L 2 m) hDg hg hU)
    (fun s ↦ (D (m + 1)).eventually_termSumAtExp_fieldShift (K := towerSize L 2 m) hDs hg hU s)
    ((D (m + 1)).eventually_termSumAtExp_gaugeChart (K := towerSize L 2 m) hDg hg hU)
    ((D (m + 1)).eventually_termSumAtExp_reflection (K := towerSize L 2 m) hLodd hDs hg hU)
    ((D (m + 1)).eventually_termSumAtExp_gaugeTransform (K := towerSize L 2 m) hDg hg hU)
  exact ⟨π, hπ, hker, fun u ↦ couplingKernelOnTorus_one_eq_of_mem ho ho' hε₀ m hDa hDg h1
    (T := T) hG hGs hGt hGM hMG ha hc hMc hsel hg hπ u⟩

open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient of the first level of a representation is a polarisation
kernel at CMP 109's double-contour average (0.4)** (CMP 109 (5.7)–(5.9) at one averaging step,
`SU(N)`, `N ≥ 2`, odd `L`): under the hypotheses of
`IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq` (the default domains and maps
`torusSpecialUnitaryBlockAverageMap`, the constraint `coarseLogC`), the instance of
`IsBalabanRepresentation.exists_isPolarizationKernel_one` with
`minimumHypotheses_torusSpecialUnitaryBlockAverageMap`, `eventually_coarseLogC_gaugeChart`,
`eventually_coarseLogC_fieldConj`, `coarseLogC_fieldShift` and
`eventually_coarseLogC_latticeIsometryCLM`. -/
theorem IsBalabanRepresentation.exists_isPolarizationKernel_one_coarseLogC [NeZero N]
    (hN : 2 ≤ N) {L : ℕ} [NeZero L] (hLodd : Odd L) {o : List (Fin 4)} {𝔭 : BalabanParameters}
    {γ g₀ : ℝ} {x : ℕ → ℝ}
    {D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L}
    (hR : IsBalabanRepresentation N L 𝔭 γ g₀ x D) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hε₀ : 0 < 𝔭.ε₀) (hε₀' : 2 * ((Fintype.card (Fin 4) : ℝ) + 1) ^ 2 * 𝔭.ε₀ < 1)
    (hcG : 0 < 𝔭.cubeGauge) (hγ : 0 < γ) {k m : ℕ} (hk : 1 ≤ k)
    (hreg : ∀ i < k, (γ ^ 2)⁻¹ ≤ x i) (hp : ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1)
    (hpairs : 𝔭.RegularPairsInDomains N L (m + 1)) :
    ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
            (coarseLogC L (towerSize L 2 m)))
            ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
          π (x - x') μ ν * (a * b).trace) ∧
      IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
      ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u =
        (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
          ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ :=
    minimumHypotheses_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L)
      (N := towerSize L 2 m) (by positivity : 0 < 𝔭.ε₀ * levelSpacing L 1 ^ 2)
      (LargeField.competitorBound_of_lt hε₀')
  exact hR.exists_isPolarizationKernel_one hN hLodd ho ho' hε₀ hcG hγ hk hreg hp hpairs
    (T := fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) hG hGs hGt hGM hMG ha hc hMc
    (eventually_coarseLogC_gaugeChart (A := Matrix (Fin N) (Fin N) ℂ) (ι := Fin 4) (L := L)
      (N := towerSize L 2 m))
    (fun u ↦ (eventually_coarseLogC_fieldConj (Unitary.toUnits u)).mono fun _ h _ ↦ h)
    (fun s ↦ Eventually.of_forall fun Z _ ↦ coarseLogC_fieldShift Z s)
    ((eventually_coarseLogC_latticeIsometryCLM _ (Or.inl hLodd)).mono fun _ h _ ↦ h)

open scoped ComplexOrder in
/-- **The vacuum polarisation coefficient of the first level of a representation at [CA]'s
extended block average is a polarisation kernel** (CMP 109 (5.7)–(5.9) at one averaging step,
`SU(N)`, `N ≥ 2`, odd `L`; [CA] (4.2:eq-increment-1..3) at `T = 𝓜`, I:L808–842): for all small
tolerances `r`, `ε` of `𝓜`, the same at every threshold `ω` (chosen after the tolerances, as
[CA]'s step pair chooses `ω_M(L)` with the contour tolerance) and every level `m`, for every
representation of the Wilson torus whose one-step maps are `𝓜` at `(r, ε, ω)` (on any domains),
with `κ = 𝔭.ε₀ L⁻²` as in
`IsBalabanRepresentation.couplingKernelOnTorus_one_eq_extendedBlockAverageMap` and the hypotheses
of `IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq` (CMP 109 p. 262 the one input):
the coefficient `π` of the polarisation tensor of the level-1 term sum through the `SU(N)` chart
of `barycentricCoarseLogC r` exists, is a polarisation kernel, and the coupling kernel of the
first level at `𝓜` is read off it. The instance of
`IsBalabanRepresentation.exists_isPolarizationKernel_one` with
`eventually_minimumHypotheses_extendedBlockAverageMap` and the covariances of (0.12)
(`eventually_barycentricCoarseLogC_gaugeChart_uniform`,
`eventually_barycentricCoarseLogC_unitary_fieldConj`, `barycentricCoarseLogC_fieldShift`,
`eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform`). One averaging step: NOT the source
statement. -/
theorem IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap
    [NeZero N] (hN : 2 ≤ N) {L : ℕ} [NeZero L] (hLodd : Odd L) {o : List (Fin 4)}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (m : ℕ),
      ∀ (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
        (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
          (L ^ 𝔭.m') L) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))),
      IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) →
      0 < 𝔭.ε₀ → 𝔭.ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) <
        1 / 2 →
      0 < 𝔭.cubeGauge → 0 < γ → ∀ k : ℕ, 1 ≤ k → (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) →
      (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1) → 𝔭.RegularPairsInDomains N L (m + 1) →
      ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
        (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
          (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
          polarization (specialUnitaryChartComp
              (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
                (barycentricCoarseLogC L (towerSize L 2 m) r))
              ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
            π (x - x') μ ν * (a * b).trace) ∧
        IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
        ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u
            (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
              torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) =
          (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
            ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
              (Matrix.tracelessPart (Fin N) (colourDirection N) :
                Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := Fin 4) (n := Fin N)
      (L := L),
    eventually_barycentricCoarseLogC_gaugeChart_uniform (A := Matrix (Fin N) (Fin N) ℂ)
      (ι := Fin 4) (L := L),
    eventually_barycentricCoarseLogC_unitary_fieldConj (A := Matrix (Fin N) (Fin N) ℂ)
      (ι := Fin 4) (L := L),
    eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform (A := Matrix (Fin N) (Fin N) ℂ)
      (ι := Fin 4) (L := L) (SemidirectProduct.inl fun _ ↦ -1) (Or.inl hLodd)]
    with r hr hGω hGc hGr
  filter_upwards [hr] with ε hε ω m 𝔭 γ g₀ x D Dom hR hε₀ hκω hκε hκL hcG hγ k hk hreg hp
    hpairs
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L 2 m) _ (by positivity) hκω hκε
    hκL
  exact hR.exists_isPolarizationKernel_one hN hLodd ho ho' hε₀ hcG hγ hk hreg hp hpairs hG hGs
    hGt hGM hMG ha hc hMc (hGω (towerSize L 2 m))
    (fun u ↦ (hGc (towerSize L 2 m) u).mono fun _ h _ ↦ h)
    (fun s ↦ Eventually.of_forall fun Z _ ↦ barycentricCoarseLogC_fieldShift r Z s)
    ((hGr (towerSize L 2 m)).mono fun _ h _ ↦ h)

end LatticeGauge
