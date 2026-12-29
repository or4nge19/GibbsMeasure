/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FaceTransfer
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ExpGramSeries
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.BigOperators.Fin
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Wilson convolution of a spatial block and its polynomial transfer

YM4/LP §5, "The transfer kernel" (`YM4/LP/YM4_LP.tex` L669–746, upstream `58f1e2e`). For a finite
set `B` of bonds, a group `G` with a probability `ν` invariant under right multiplication and
inversion (the Haar probability of a compact group), a unitary representation `ρ` and `β ∈ ℝ`,
the **block convolution**

  `(C_B p)(w) = ∫ ∏_b e^{β Re tr ρ(w_b u_b⁻¹)} p(u) dν^B(u)` (`LatticeGauge.blockConvolution`)

is LP's convolution `C_𝓑` (kernel `∏_e w_β(u_e v_e⁻¹)`, L704–708) up to the constant factor
`e^{-β|𝓑|}`: for `G = SU(2)`, `ρ` the defining representation and LP's coupling `β`,
`w_β(g) = e^{-β} e^{(β/2) tr g}`, the kernel here at `β/2`. The kernel is symmetric
(`bondWeight_inv`), so `C_B` is also LP's `∫ C_𝓑(v, w) F(v) dv`.

The **coordinate polynomials** of degree `≤ N` (`LatticeGauge.blockPolynomials`) are the complex
span of the monomials of length `≤ N` in the entries of the `ρ(x_b)` and their conjugates — LP's
"polynomial `f` in matrix entries and their conjugates" (L712).

* `blockConvolution_mem_blockPolynomials`: `C_B` maps the polynomials of degree `≤ N` into
  themselves (substitute `u_b = h_b⁻¹ w_b`; the entries of `ρ(h⁻¹ w)` are linear in those of
  `ρ(w)`).
* `eq_zero_of_blockConvolution_eq_zero` (`β > 0`, `ν` positive on open sets, `ρ` continuous):
  `C_B` is injective on them. The kernel is `e^{β ∑ s(w) s(u)}` for the real coordinates `s` of
  the `ρ(x_b)` (`Matrix.sum_realCoord_mul_realCoord`), so `⟨p, C_B p⟩` is the sum of the
  nonnegative terms `β^m/m! ∑_α |∫ s^α p|²` (`MeasureTheory.hasSum_integral_conj_mul_exp_gram`);
  if it vanishes, `p` is orthogonal to every polynomial, `conj p` among them. This is the
  positivity of the convolution spectrum, `λ_d > 0` of (eq:lp-convolution-spectrum) L678–682, on
  each finite-degree polynomial space, which is what LP uses it for at L822–823.
* `exists_blockConvolution_eq`: `C_B` maps the polynomials of degree `≤ N` onto themselves; it is
  what removes an outer layer (`LatticeGauge.map_eq_of_outerLayer`, OuterLayer).
* `exists_blockConvolution_eq_mul` (**(eq:lp-kernel-transfer) L739–741 for polynomial `F`**):
  for polynomials `f` of degree `≤ M` and `F` of degree `≤ N` there is a polynomial `f̂F` of degree
  `≤ M + N` with `f(w) (C_B F)(w) = (C_B f̂F)(w)` for every `w` — LP's `f̂F = C_𝓑⁻¹ M_f C_𝓑 F`,
  defined here by inverting `C_B` on the finite-dimensional polynomial space.
* `exists_mem_blockPolynomials_norm_sub_lt` (LP L953–955): for compact `G` and faithful continuous
  `ρ` the coordinate polynomials are uniformly dense in `C(B → G, ℂ)` (Stone–Weierstrass).

NOT here (Divergences GIBBS-PERIODIC-LP): the printed spectral formula (eq:lp-convolution-spectrum)
`C = ∑_d λ_d Π_d`, `λ_d = 2e^{-β} I_d(β)/β` (it needs the Peter–Weyl decomposition of
`L²(SU(2))` and the Weyl integration formula, which are not in Mathlib or the carrier); the
extension of `f̂` to smooth `F` by the Peter–Weyl series (eq:lp-smooth-transfer) L714–735.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Filter
open scoped ComplexConjugate

namespace LatticeGauge

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  (ρ : G →* unitaryGroup n ℂ) {B : Type*}

/-! ### Coordinate polynomials -/

/-- **The complex coordinates of `ρ(g)`**: the entry `(k, l)` (flag `false`) and its conjugate
(flag `true`). -/
def entryCoord (g : G) (j : (n × n) × Bool) : ℂ :=
  if j.2 then conj ((ρ g : Matrix n n ℂ) j.1.1 j.1.2) else (ρ g : Matrix n n ℂ) j.1.1 j.1.2

/-- **A coordinate monomial** of a block configuration `x : B → G`: `∏ᵢ c_{j i}(ρ(x_{b i}))`. -/
def blockMonomial {m : ℕ} (j : Fin m → B × (n × n) × Bool) (x : B → G) : ℂ :=
  ∏ i, entryCoord ρ (x (j i).1) (j i).2

variable (B) in
/-- **The coordinate polynomials of degree at most `N`** on the block configurations: the complex
span of the coordinate monomials of length `≤ N`, the polynomials of degree `≤ N` in the entries
of the `ρ(x_b)` and their conjugates. -/
def blockPolynomials (N : ℕ) : Submodule ℂ ((B → G) → ℂ) :=
  Submodule.span ℂ {p | ∃ m ≤ N, ∃ j : Fin m → B × (n × n) × Bool, p = blockMonomial ρ j}

/-- The coefficient of the coordinate `(r, l, c)` of `ρ(g)` in the coordinate `(k, l, c)` of
`ρ(a⁻¹ g)`. -/
def entryCoeff (a : G) (c : Bool) (k r : n) : ℂ :=
  if c then (ρ a : Matrix n n ℂ) r k else conj ((ρ a : Matrix n n ℂ) r k)

/-- **The coordinates of `ρ(a⁻¹ g)` are linear in those of `ρ(g)`**:
`ρ(a⁻¹ g)_{kl} = ∑_r conj ρ(a)_{rk} ρ(g)_{rl}`, and conjugated. -/
theorem entryCoord_inv_mul (a g : G) (j : (n × n) × Bool) :
    entryCoord ρ (a⁻¹ * g) j =
      ∑ r, entryCoeff ρ a j.2 j.1.1 r * entryCoord ρ g ((r, j.1.2), j.2) := by
  obtain ⟨⟨k, l⟩, c⟩ := j
  have hm : (ρ (a⁻¹ * g) : Matrix n n ℂ) k l =
      ∑ r, conj ((ρ a : Matrix n n ℂ) r k) * (ρ g : Matrix n n ℂ) r l := by
    rw [map_mul, map_inv, UnitaryGroup.mul_val, UnitaryGroup.inv_val, Matrix.mul_apply]
    rfl
  cases c
  · simp only [entryCoord, entryCoeff, Bool.false_eq_true, ↓reduceIte]
    exact hm
  · simp only [entryCoord, entryCoeff, ↓reduceIte]
    rw [hm, map_sum]
    simp only [map_mul, Complex.conj_conj]

/-- **A translated monomial is a combination of monomials of the same length**:
`m_j(h⁻¹ x) = ∑_σ (∏ᵢ a_{j i, σ i}(h)) m_{j σ}(x)`. -/
theorem blockMonomial_inv_mul {m : ℕ} (j : Fin m → B × (n × n) × Bool) (h x : B → G) :
    blockMonomial ρ j (fun b ↦ (h b)⁻¹ * x b) =
      ∑ σ : Fin m → n, (∏ i, entryCoeff ρ (h (j i).1) (j i).2.2 (j i).2.1.1 (σ i)) *
        blockMonomial ρ (fun i ↦ ((j i).1, ((σ i, (j i).2.1.2), (j i).2.2))) x := by
  simp only [blockMonomial, entryCoord_inv_mul]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.prod_mul_distrib

theorem norm_entryCoord_le_one (g : G) (j : (n × n) × Bool) : ‖entryCoord ρ g j‖ ≤ 1 := by
  have h := entry_norm_bound_of_unitary (ρ g).2 j.1.1 j.1.2
  unfold entryCoord
  split_ifs
  · rwa [RCLike.norm_conj]
  · exact h

theorem norm_entryCoeff_le_one (a : G) (c : Bool) (k r : n) : ‖entryCoeff ρ a c k r‖ ≤ 1 := by
  have h := entry_norm_bound_of_unitary (ρ a).2 r k
  unfold entryCoeff
  split_ifs
  · exact h
  · rwa [RCLike.norm_conj]

theorem norm_blockMonomial_le_one {m : ℕ} (j : Fin m → B × (n × n) × Bool) (x : B → G) :
    ‖blockMonomial ρ j x‖ ≤ 1 := by
  unfold blockMonomial
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_entryCoord_le_one ρ _ _

/-- The conjugate of a monomial is the monomial with the flags flipped. -/
theorem conj_blockMonomial {m : ℕ} (j : Fin m → B × (n × n) × Bool) (x : B → G) :
    conj (blockMonomial ρ j x) =
      blockMonomial ρ (fun i ↦ ((j i).1, ((j i).2.1, !(j i).2.2))) x := by
  unfold blockMonomial
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold entryCoord
  by_cases h : (j i).2.2 <;> simp [h]

/-- **Products of coordinate polynomials**: degrees add. -/
theorem mul_mem_blockPolynomials {M N : ℕ} {f g : (B → G) → ℂ}
    (hf : f ∈ blockPolynomials ρ B M) (hg : g ∈ blockPolynomials ρ B N) :
    f * g ∈ blockPolynomials ρ B (M + N) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [blockPolynomials, blockPolynomials, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, hm, j, rfl⟩, _, ⟨m', hm', j', rfl⟩, rfl⟩
  refine ⟨m + m', by omega, Fin.append j j', funext fun x ↦ ?_⟩
  simp only [Pi.mul_apply, blockMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- The conjugate of a coordinate polynomial is a coordinate polynomial of the same degree. -/
theorem conj_mem_blockPolynomials {N : ℕ} {p : (B → G) → ℂ} (hp : p ∈ blockPolynomials ρ B N) :
    (fun x ↦ conj (p x)) ∈ blockPolynomials ρ B N := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, hm, j, rfl⟩ := hp
    simp only [conj_blockMonomial]
    exact Submodule.subset_span ⟨m, hm, _, rfl⟩
  | zero =>
    have e : (fun x ↦ conj ((0 : (B → G) → ℂ) x)) = 0 := funext fun x ↦ by simp
    rw [e]
    exact zero_mem _
  | add p q _ _ hp hq =>
    have e : (fun x ↦ conj ((p + q) x)) = (fun x ↦ conj (p x)) + fun x ↦ conj (q x) :=
      funext fun x ↦ by simp
    rw [e]
    exact add_mem hp hq
  | smul c p _ hp =>
    have e : (fun x ↦ conj ((c • p) x)) = conj c • fun x ↦ conj (p x) :=
      funext fun x ↦ by simp
    rw [e]
    exact Submodule.smul_mem _ _ hp

/-- The coordinate polynomials of degree `≤ N` form a finite-dimensional space. -/
theorem finiteDimensional_blockPolynomials [Finite B] (N : ℕ) :
    FiniteDimensional ℂ (blockPolynomials ρ B N) := by
  refine FiniteDimensional.span_of_finite ℂ ?_
  have : {p | ∃ m ≤ N, ∃ j : Fin m → B × (n × n) × Bool, p = blockMonomial (B := B) ρ j} ⊆
      Set.range fun q : Σ m : Fin (N + 1), Fin m → B × (n × n) × Bool ↦ blockMonomial ρ q.2 := by
    rintro _ ⟨m, hm, j, rfl⟩
    exact ⟨⟨⟨m, by omega⟩, j⟩, rfl⟩
  exact (Set.finite_range _).subset this

/-! ### Measurability, continuity and bounds -/

section Regularity

variable [MeasurableSpace G]

theorem measurable_entryCoord (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    (j : (n × n) × Bool) : Measurable fun g ↦ entryCoord ρ g j := by
  unfold entryCoord
  split_ifs
  · exact Complex.continuous_conj.measurable.comp (hρ _ _)
  · exact hρ _ _

theorem measurable_entryCoeff (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    (c : Bool) (k r : n) : Measurable fun a ↦ entryCoeff ρ a c k r := by
  unfold entryCoeff
  split_ifs
  · exact hρ _ _
  · exact Complex.continuous_conj.measurable.comp (hρ _ _)

theorem measurable_blockMonomial (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    {m : ℕ} (j : Fin m → B × (n × n) × Bool) : Measurable (blockMonomial ρ j) :=
  Finset.measurable_prod _ fun _ _ ↦ (measurable_entryCoord ρ hρ _).comp (measurable_pi_apply _)

/-- Coordinate polynomials are measurable and bounded. -/
theorem measurable_and_bounded_of_mem_blockPolynomials
    (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l) {N : ℕ} {p : (B → G) → ℂ}
    (hp : p ∈ blockPolynomials ρ B N) : Measurable p ∧ ∃ C, ∀ x, ‖p x‖ ≤ C := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, -, j, rfl⟩ := hp
    exact ⟨measurable_blockMonomial ρ hρ j, 1, norm_blockMonomial_le_one ρ j⟩
  | zero => exact ⟨measurable_const, 0, fun x ↦ by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨hpm, C, hC⟩ := hp
    obtain ⟨hqm, D, hD⟩ := hq
    exact ⟨hpm.add hqm, C + D, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | smul c p _ hp =>
    obtain ⟨hpm, C, hC⟩ := hp
    refine ⟨hpm.const_smul c, ‖c‖ * C, fun x ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

end Regularity

section Continuity

variable [TopologicalSpace G]

theorem continuous_entryCoord (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ))
    (j : (n × n) × Bool) : Continuous fun g ↦ entryCoord ρ g j := by
  unfold entryCoord
  split_ifs
  · exact Complex.continuous_conj.comp (hρc.matrix_elem _ _)
  · exact hρc.matrix_elem _ _

/-- Coordinate polynomials are continuous. -/
theorem continuous_of_mem_blockPolynomials (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ))
    {N : ℕ} {p : (B → G) → ℂ} (hp : p ∈ blockPolynomials ρ B N) : Continuous p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, -, j, rfl⟩ := hp
    exact continuous_finsetProd _ fun i _ ↦
      (continuous_entryCoord ρ hρc _).comp (continuous_apply _)
  | zero => exact continuous_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

end Continuity

/-! ### The block convolution -/

section Convolution

variable [MeasurableSpace G] (ν : Measure G) (β : ℝ) [Fintype B]

/-- **The Wilson convolution of a block** `(C_B p)(w) = ∫ ∏_b e^{β Re tr ρ(w_b u_b⁻¹)} p(u) du`
(LP's `C_𝓑` of L704–708 up to the factor `e^{-β|𝓑|}`, see the module docstring). -/
def blockConvolution (p : (B → G) → ℂ) (w : B → G) : ℂ :=
  ∫ u, ((∏ b, bondWeight ρ β (w b * (u b)⁻¹) : ℝ) : ℂ) * p u ∂Measure.pi fun _ : B ↦ ν

omit [MeasurableSpace G] in
theorem norm_prod_bondWeight_le (x : B → G) :
    ‖((∏ b, bondWeight ρ β (x b) : ℝ) : ℂ)‖ ≤ Real.exp (|β| * Fintype.card n) ^ Fintype.card B := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (bondWeight_pos ρ β _).le)]
  calc ∏ b, bondWeight ρ β (x b) ≤ ∏ _b : B, Real.exp (|β| * Fintype.card n) :=
        Finset.prod_le_prod₀ (fun b _ ↦ (bondWeight_pos ρ β _).le) fun b _ ↦ bondWeight_le ρ β _
    _ = Real.exp (|β| * Fintype.card n) ^ Fintype.card B := by
        rw [Finset.prod_const, Finset.card_univ]

omit [MeasurableSpace G] in
/-- `e^{-|β| n |B|} ≤ ∏_b e^{β Re tr ρ(x_b)}`. -/
theorem exp_neg_pow_le_prod_bondWeight (x : B → G) :
    Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B ≤ ∏ b, bondWeight ρ β (x b) := by
  have h1 : Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B =
      ∏ _b : B, Real.exp (-(|β| * Fintype.card n)) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [h1]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun b _ ↦ Real.exp_le_exp.2 ?_
  have h := UnitaryGroup.abs_re_trace_le_card (ρ (x b))
  have h' : |β * RCLike.re (trace (ρ (x b) : Matrix n n ℂ))| ≤ |β| * Fintype.card n := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg β)
  exact neg_le_of_abs_le h'

variable [MeasurableMul G] [MeasurableInv G] [IsProbabilityMeasure ν]

/-- The integrand of the block convolution of a bounded measurable function is integrable. -/
theorem integrable_bondWeight_mul (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    (w : B → G) {p : (B → G) → ℂ} (hp : Measurable p) {C : ℝ} (hC : ∀ x, ‖p x‖ ≤ C) :
    Integrable (fun u ↦ ((∏ b, bondWeight ρ β (w b * (u b)⁻¹) : ℝ) : ℂ) * p u)
      (Measure.pi fun _ : B ↦ ν) := by
  have hK : Measurable fun u : B → G ↦ ((∏ b, bondWeight ρ β (w b * (u b)⁻¹) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun b _ ↦
      (measurable_bondWeight ρ hρ β).comp
        ((measurable_const_mul (w b)).comp (measurable_pi_apply b).inv))
  refine Integrable.of_bound (hK.mul hp).aestronglyMeasurable
    (Real.exp (|β| * Fintype.card n) ^ Fintype.card B * C) (Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_prod_bondWeight_le ρ β fun b ↦ w b * (u b)⁻¹) (hC u) (norm_nonneg _)
    (by positivity)

omit [MeasurableMul G] [MeasurableInv G] [IsProbabilityMeasure ν] in
theorem blockConvolution_smul (c : ℂ) (p : (B → G) → ℂ) :
    blockConvolution ρ ν β (c • p) = c • blockConvolution ρ ν β p := by
  funext w
  simp only [blockConvolution, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

theorem blockConvolution_add (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    {p q : (B → G) → ℂ} (hp : Measurable p ∧ ∃ C, ∀ x, ‖p x‖ ≤ C)
    (hq : Measurable q ∧ ∃ C, ∀ x, ‖q x‖ ≤ C) :
    blockConvolution ρ ν β (p + q) = blockConvolution ρ ν β p + blockConvolution ρ ν β q := by
  funext w
  simp only [blockConvolution, Pi.add_apply, mul_add]
  exact integral_add (integrable_bondWeight_mul ρ ν β hρ w hp.1 hp.2.choose_spec)
    (integrable_bondWeight_mul ρ ν β hρ w hq.1 hq.2.choose_spec)

/-- **The substitution `u_b = h_b⁻¹ w_b`**: `(C_B p)(w) = ∫ ∏_b e^{β Re tr ρ(h_b)} p(h⁻¹ w) dh`. -/
theorem blockConvolution_eq_integral_inv_mul [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (p : (B → G) → ℂ) (w : B → G) :
    blockConvolution ρ ν β p w = ∫ h, ((∏ b, bondWeight ρ β (h b) : ℝ) : ℂ) *
      p (fun b ↦ (h b)⁻¹ * w b) ∂Measure.pi fun _ : B ↦ ν := by
  let e : (B → G) ≃ᵐ (B → G) := MeasurableEquiv.piCongrRight fun b ↦
    (MeasurableEquiv.inv G).trans (MeasurableEquiv.mulRight (w b))
  have he : MeasurePreserving e (Measure.pi fun _ : B ↦ ν) (Measure.pi fun _ : B ↦ ν) :=
    measurePreserving_pi _ _ fun b ↦
      (measurePreserving_mul_right ν (w b)).comp (Measure.measurePreserving_inv ν)
  rw [blockConvolution, ← he.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  have hb : ∀ b, w b * ((h b)⁻¹ * w b)⁻¹ = h b := fun b ↦ by group
  change ((∏ b, bondWeight ρ β (w b * ((h b)⁻¹ * w b)⁻¹) : ℝ) : ℂ) * p (fun b ↦ (h b)⁻¹ * w b) = _
  simp only [hb]

/-- **The convolution of a monomial** is a combination of monomials of the same length. -/
theorem blockConvolution_blockMonomial [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l) {m : ℕ}
    (j : Fin m → B × (n × n) × Bool) :
    blockConvolution ρ ν β (blockMonomial ρ j) = ∑ σ : Fin m → n,
      (∫ h, ((∏ b, bondWeight ρ β (h b) : ℝ) : ℂ) *
          ∏ i, entryCoeff ρ (h (j i).1) (j i).2.2 (j i).2.1.1 (σ i) ∂Measure.pi fun _ : B ↦ ν) •
        blockMonomial ρ (fun i ↦ ((j i).1, ((σ i, (j i).2.1.2), (j i).2.2))) := by
  funext w
  have hK : Measurable fun h : B → G ↦ ((∏ b, bondWeight ρ β (h b) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun b _ ↦
      (measurable_bondWeight ρ hρ β).comp (measurable_pi_apply b))
  rw [blockConvolution_eq_integral_inv_mul, Finset.sum_apply]
  simp only [blockMonomial_inv_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun σ _ ↦ ?_]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
    ring
  · have hc : Measurable fun h : B → G ↦
        ∏ i, entryCoeff ρ (h (j i).1) (j i).2.2 (j i).2.1.1 (σ i) :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_entryCoeff ρ hρ _ _ _).comp (measurable_pi_apply _)
    refine Integrable.of_bound ((hK.mul (hc.mul measurable_const)).aestronglyMeasurable)
      (Real.exp (|β| * Fintype.card n) ^ Fintype.card B * (1 * 1))
      (Eventually.of_forall fun h ↦ ?_)
    rw [norm_mul, norm_mul, norm_prod]
    exact mul_le_mul (norm_prod_bondWeight_le ρ β h)
      (mul_le_mul (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        norm_entryCoeff_le_one ρ _ _ _ _) (norm_blockMonomial_le_one ρ _ _) (norm_nonneg _)
        zero_le_one) (by positivity) (by positivity)

/-- **The block convolution preserves the coordinate polynomials of degree `≤ N`.** -/
theorem blockConvolution_mem_blockPolynomials [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l) {N : ℕ} {p : (B → G) → ℂ}
    (hp : p ∈ blockPolynomials ρ B N) : blockConvolution ρ ν β p ∈ blockPolynomials ρ B N := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, hm, j, rfl⟩ := hp
    rw [blockConvolution_blockMonomial ρ ν β hρ j]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, hm, _, rfl⟩)
  | zero =>
    have h0 : blockConvolution ρ ν β (0 : (B → G) → ℂ) = 0 := by
      simpa using blockConvolution_smul ρ ν β 0 0
    rw [h0]
    exact zero_mem _
  | add p q hp' hq' hp hq =>
    rw [blockConvolution_add ρ ν β hρ (measurable_and_bounded_of_mem_blockPolynomials ρ hρ hp')
      (measurable_and_bounded_of_mem_blockPolynomials ρ hρ hq')]
    exact add_mem hp hq
  | smul c p _ hp =>
    rw [blockConvolution_smul]
    exact Submodule.smul_mem _ c hp

end Convolution

/-! ### Positivity on the polynomials and the polynomial transfer -/

section Transfer

/-- **The Wilson block kernel is an exponential Gram kernel** in the real coordinates of the
`ρ(x_b)`: `∏_b e^{β Re tr ρ(x_b y_b⁻¹)} = e^{β ∑_{b, j} s_{b j}(x) s_{b j}(y)}`,
`s_{b j}(x) = realCoord (ρ(x_b)) j`. -/
theorem prod_bondWeight_mul_inv_eq_exp [Fintype B] (β : ℝ) (x y : B → G) :
    ∏ b, bondWeight ρ β (x b * (y b)⁻¹) = Real.exp (β * ∑ j : B × ((n × n) ⊕ (n × n)),
      realCoord (ρ (x j.1) : Matrix n n ℂ) j.2 * realCoord (ρ (y j.1) : Matrix n n ℂ) j.2) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  dsimp only
  rw [sum_realCoord_mul_realCoord, bondWeight, map_mul, map_inv, UnitaryGroup.mul_val,
    UnitaryGroup.inv_val, star_eq_conjTranspose, RCLike.re_to_complex]

variable [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [MeasurableInv G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] {β : ℝ}
  [Fintype B]

omit [MeasurableMul G] [MeasurableInv G] in
/-- **The block convolution is injective on the coordinate polynomials** (`β > 0`): the positivity
of the convolution spectrum, LP's `λ_d > 0` (eq:lp-convolution-spectrum, L678–682), on each
finite-degree polynomial space. `⟨p, C_B p⟩ = ∑_m β^m/m! ∑_α |∫ s^α p|²`, so `C_B p = 0` makes `p`
orthogonal to every polynomial in the real coordinates, `conj p` among them. -/
theorem eq_zero_of_blockConvolution_eq_zero (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ))
    (hβ : 0 < β) {N : ℕ} {p : (B → G) → ℂ} (hp : p ∈ blockPolynomials ρ B N)
    (h0 : blockConvolution ρ ν β p = 0) : p = 0 := by
  have hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l := fun k l ↦
    (hρc.matrix_elem k l).measurable
  set π := Measure.pi fun _ : B ↦ ν with hπ
  set s : B × ((n × n) ⊕ (n × n)) → (B → G) → ℝ := fun j x ↦
    realCoord (ρ (x j.1) : Matrix n n ℂ) j.2 with hsdef
  have hs : ∀ j, Measurable (s j) := fun j ↦
    (measurable_realCoord ρ hρ j.2).comp (measurable_pi_apply j.1)
  have hs1 : ∀ j x, |s j x| ≤ 1 := by
    rintro ⟨b, kl | kl⟩ x
    · exact (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary (ρ (x b)).2 kl.1 kl.2)
    · exact (Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary (ρ (x b)).2 kl.1 kl.2)
  obtain ⟨hpm, C, hC⟩ := measurable_and_bounded_of_mem_blockPolynomials ρ hρ hp
  -- products with `p` of bounded measurable functions are integrable
  have hbint : ∀ q : (B → G) → ℂ, Measurable q → (∃ D, ∀ x, ‖q x‖ ≤ D) →
      Integrable (fun x ↦ q x * p x) π := by
    rintro q hq ⟨D, hD⟩
    refine Integrable.of_bound (hq.mul hpm).aestronglyMeasurable (D * C)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hD x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hD x))
  -- the exponential Gram form of `p` vanishes
  have hQ : ∫ z, conj (p z.1) * (Real.exp (β * ∑ j, s j z.1 * s j z.2) : ℂ) * p z.2
      ∂π.prod π = 0 := by
    have hgm : Measurable fun z : (B → G) × (B → G) ↦ ∑ j, s j z.1 * s j z.2 :=
      Finset.measurable_sum _ fun j _ ↦ ((hs j).comp measurable_fst).mul
        ((hs j).comp measurable_snd)
    have hint : Integrable (fun z : (B → G) × (B → G) ↦
        conj (p z.1) * (Real.exp (β * ∑ j, s j z.1 * s j z.2) : ℂ) * p z.2) (π.prod π) := by
      refine Integrable.of_bound ((((Complex.continuous_conj.measurable.comp hpm).comp
        measurable_fst).mul (Complex.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul hgm)))).mul
        (hpm.comp measurable_snd)).aestronglyMeasurable
        (C * Real.exp (|β| * Fintype.card (B × ((n × n) ⊕ (n × n)))) * C)
        (Eventually.of_forall fun z ↦ ?_)
      have hC1 : 0 ≤ C := (norm_nonneg _).trans (hC z.1)
      have he : ‖(Real.exp (β * ∑ j, s j z.1 * s j z.2) : ℂ)‖ ≤
          Real.exp (|β| * Fintype.card (B × ((n × n) ⊕ (n × n)))) := by
        rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_mul_le_card hs1 z.1 z.2) (abs_nonneg β)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (mul_le_mul (hC _) he (norm_nonneg _) hC1) (hC _) (norm_nonneg _)
        (mul_nonneg hC1 (Real.exp_pos _).le)
    rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    have hx : ∫ y, conj (p x) * (Real.exp (β * ∑ j, s j x * s j y) : ℂ) * p y ∂π =
        conj (p x) * blockConvolution ρ ν β p x := by
      rw [blockConvolution, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [prod_bondWeight_mul_inv_eq_exp, hsdef]
      ring
    dsimp only
    rw [hx, h0, Pi.zero_apply, mul_zero]
  -- hence `p` is orthogonal to every real-coordinate monomial
  have hreal : ∀ {m : ℕ} (α : Fin m → B × ((n × n) ⊕ (n × n))),
      ∫ x, ((∏ i, s (α i) x : ℝ) : ℂ) * p x ∂π = 0 := fun α ↦
    integral_monomial_mul_eq_zero_of_integral_conj_mul_exp_gram_eq_zero hs hs1 hβ hpm hC hQ α
  -- the complex coordinates are combinations of the real ones
  have hcoord : ∀ (g : G) (kl : n × n) (c : Bool), entryCoord ρ g (kl, c) =
      ∑ t : Bool, (if t then (if c then -Complex.I else Complex.I) else 1) *
        (realCoord (ρ g : Matrix n n ℂ) (if t then Sum.inr kl else Sum.inl kl) : ℂ) := by
    intro g kl c
    rw [Fintype.sum_bool]
    cases c <;> apply Complex.ext <;> simp [entryCoord, realCoord]
  -- so every complex monomial is orthogonal to `p`
  have hcplx : ∀ {m : ℕ} (j : Fin m → B × (n × n) × Bool),
      ∫ x, blockMonomial ρ j x * p x ∂π = 0 := by
    intro m j
    set e : Fin m → Bool → ℂ := fun i t ↦
      if t then (if (j i).2.2 then -Complex.I else Complex.I) else 1 with he
    set α : (Fin m → Bool) → Fin m → B × ((n × n) ⊕ (n × n)) := fun τ i ↦
      ((j i).1, if τ i then Sum.inr (j i).2.1 else Sum.inl (j i).2.1) with hα
    have hexp : ∀ x, blockMonomial ρ j x * p x =
        ∑ τ : Fin m → Bool, (∏ i, e i (τ i)) * (((∏ i, s (α τ i) x : ℝ) : ℂ) * p x) := by
      intro x
      have hprod : blockMonomial ρ j x = ∏ i, ∑ t : Bool, e i t *
          (s ((j i).1, if t then Sum.inr (j i).2.1 else Sum.inl (j i).2.1) x : ℂ) :=
        Finset.prod_congr rfl fun i _ ↦ hcoord _ (j i).2.1 (j i).2.2
      rw [hprod, Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod, mul_assoc]
    have hτ : ∀ τ : Fin m → Bool, Integrable
        (fun x ↦ (∏ i, e i (τ i)) * (((∏ i, s (α τ i) x : ℝ) : ℂ) * p x)) π := fun τ ↦
      (hbint (fun x ↦ ((∏ i, s (α τ i) x : ℝ) : ℂ)) (Complex.measurable_ofReal.comp
        (Finset.measurable_prod _ fun i _ ↦ hs (α τ i))) ⟨1, fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_prod_le_one_of_abs_le_one hs1 (α τ) x⟩).const_mul _
    rw [integral_congr_ae (Eventually.of_forall hexp), integral_finsetSum _ fun τ _ ↦ hτ τ]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [integral_const_mul, hreal, mul_zero]
  -- and so is every coordinate polynomial, `conj p` among them
  have hpoly : ∀ {N' : ℕ} {q : (B → G) → ℂ}, q ∈ blockPolynomials ρ B N' →
      ∫ x, q x * p x ∂π = 0 := by
    intro N' q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨m, -, j, rfl⟩ := hq
      exact hcplx j
    | zero => simp
    | add q r hq' hr' hq hr =>
      have h1 := measurable_and_bounded_of_mem_blockPolynomials ρ hρ hq'
      have h2 := measurable_and_bounded_of_mem_blockPolynomials ρ hρ hr'
      simp only [Pi.add_apply, add_mul]
      rw [integral_add (hbint q h1.1 h1.2) (hbint r h2.1 h2.2), hq, hr, add_zero]
    | smul c q _ hq =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hq, mul_zero]
  have hconj := hpoly (conj_mem_blockPolynomials ρ hp)
  -- `∫ |p|² = 0`
  have hn2int : Integrable (fun x ↦ ‖p x‖ ^ 2) π :=
    Integrable.of_bound (hpm.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
  have hnorm : ∫ x, ‖p x‖ ^ 2 ∂π = 0 := by
    have h1 : ∫ x, conj (p x) * p x ∂π = ((∫ x, ‖p x‖ ^ 2 ∂π : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.conj_mul', Complex.ofReal_pow]
    exact_mod_cast h1.symm.trans hconj
  have hae : (fun x ↦ ‖p x‖ ^ 2) =ᵐ[π] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hn2int).1 hnorm
  have hae' : p =ᵐ[π] 0 := hae.mono fun x hx ↦ by simpa using hx
  exact (Continuous.ae_eq_iff_eq (μ := π) (continuous_of_mem_blockPolynomials ρ hρc hp)
    continuous_zero).1 hae'

/-- **The block convolution maps the coordinate polynomials of degree `≤ N` onto themselves**
(`β > 0`): it preserves them (`blockConvolution_mem_blockPolynomials`) and is injective there
(`eq_zero_of_blockConvolution_eq_zero`), on a finite-dimensional space. -/
theorem exists_blockConvolution_eq [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ)) (hβ : 0 < β) {N : ℕ} {p : (B → G) → ℂ}
    (hp : p ∈ blockPolynomials ρ B N) :
    ∃ q ∈ blockPolynomials ρ B N, blockConvolution ρ ν β q = p := by
  have hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l := fun k l ↦
    (hρc.matrix_elem k l).measurable
  have := finiteDimensional_blockPolynomials ρ (B := B) N
  let L : blockPolynomials ρ B N →ₗ[ℂ] blockPolynomials ρ B N :=
    { toFun := fun p ↦
        ⟨blockConvolution ρ ν β p, blockConvolution_mem_blockPolynomials ρ ν β hρ p.2⟩
      map_add' := fun p q ↦ Subtype.ext (blockConvolution_add ρ ν β hρ
        (measurable_and_bounded_of_mem_blockPolynomials ρ hρ p.2)
        (measurable_and_bounded_of_mem_blockPolynomials ρ hρ q.2))
      map_smul' := fun c p ↦ Subtype.ext (by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact blockConvolution_smul ρ ν β c (p : (B → G) → ℂ)) }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp ↦ Subtype.ext ?_
    exact eq_zero_of_blockConvolution_eq_zero ρ ν hρc hβ p.2 (congrArg Subtype.val hp)
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨p, hp⟩
  exact ⟨q, q.2, congrArg Subtype.val hq⟩

/-- **YM4/LP (eq:lp-kernel-transfer), L739–741, for polynomial `F`**: for a coordinate polynomial
`f` of degree `≤ M` (LP's "polynomial `f` in matrix entries and their conjugates", L712) and a
coordinate polynomial `F` of degree `≤ N` there is a coordinate polynomial `f̂F` of degree
`≤ M + N` with `f(w) ∫ C_𝓑(v, w) F(v) dv = ∫ C_𝓑(v, w) (f̂F)(v) dv` for every `w` (`β > 0`; the
kernel is symmetric, `bondWeight_inv`). LP's `f̂F = C_𝓑⁻¹ M_f C_𝓑 F` (eq:lp-smooth-transfer, on
polynomials): `C_B` maps the finite-dimensional space of polynomials of degree `≤ M + N` onto
itself (`exists_blockConvolution_eq`). -/
theorem exists_blockConvolution_eq_mul [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ)) (hβ : 0 < β) {M N : ℕ}
    {f F : (B → G) → ℂ} (hf : f ∈ blockPolynomials ρ B M) (hF : F ∈ blockPolynomials ρ B N) :
    ∃ F' ∈ blockPolynomials ρ B (M + N), ∀ w,
      f w * blockConvolution ρ ν β F w = blockConvolution ρ ν β F' w := by
  have hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l := fun k l ↦
    (hρc.matrix_elem k l).measurable
  have htarget : f * blockConvolution ρ ν β F ∈ blockPolynomials ρ B (M + N) :=
    mul_mem_blockPolynomials ρ hf (blockConvolution_mem_blockPolynomials ρ ν β hρ hF)
  obtain ⟨F', hF', h⟩ := exists_blockConvolution_eq ρ ν hρc hβ htarget
  exact ⟨F', hF', fun w ↦ (congrFun h w).symm⟩

end Transfer

/-- **Witness for the measure hypotheses**: the Haar probability of a compact group (LP: of
`SU(2)`) is invariant under right multiplication and inversion (compact groups are unimodular,
`MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace`,
`…isInvInvariant_of_compactSpace`) and positive on nonempty open sets. -/
theorem isMulRightInvariant_isInvInvariant_isOpenPosMeasure_of_haar [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [ν.IsHaarMeasure] : ν.IsMulRightInvariant ∧ ν.IsInvInvariant ∧ ν.IsOpenPosMeasure :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### Density of the coordinate polynomials -/

/-- The coordinate polynomials increase with the degree. -/
theorem blockPolynomials_mono {N N' : ℕ} (h : N ≤ N') :
    blockPolynomials ρ B N ≤ blockPolynomials ρ B N' :=
  Submodule.span_mono fun _ ⟨m, hm, j, hj⟩ ↦ ⟨m, hm.trans h, j, hj⟩

/-- **The coordinate polynomials are uniformly dense** (YM4/LP L953–955: "Matrix-coordinate
polynomials are uniformly dense among continuous functions on the finite product of groups by
Stone–Weierstrass"): for a compact group `G` and a faithful continuous unitary `ρ`, every
continuous `F` on `B → G` is uniformly within `ε` of a coordinate polynomial. -/
theorem exists_mem_blockPolynomials_norm_sub_lt [TopologicalSpace G] [CompactSpace G]
    (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ)) (hρi : Function.Injective ρ)
    (F : C(B → G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∃ p ∈ blockPolynomials ρ B N, ∀ x, ‖F x - p x‖ < ε := by
  classical
  set S : Set C(B → G, ℂ) :=
    {f | ∃ b j, (f : (B → G) → ℂ) = fun x ↦ entryCoord ρ (x b) j} with hS
  set A := StarAlgebra.adjoin ℂ S with hA
  -- every element of `A` is a coordinate polynomial
  have hpoly : ∀ f ∈ A, ∃ N, (f : (B → G) → ℂ) ∈ blockPolynomials ρ B N := by
    intro f hf
    induction hf using StarAlgebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨b, j, hj⟩ := hf
      refine ⟨1, Submodule.subset_span ⟨1, le_rfl, fun _ ↦ (b, j), ?_⟩⟩
      rw [hj]
      funext x
      simp [blockMonomial]
    | algebraMap r =>
      refine ⟨0, ?_⟩
      have e : ((algebraMap ℂ C(B → G, ℂ) r : C(B → G, ℂ)) : (B → G) → ℂ) =
          r • blockMonomial ρ (fun i : Fin 0 ↦ Fin.elim0 i) := by
        funext x
        simp [blockMonomial]
      rw [e]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, le_rfl, _, rfl⟩)
    | add f g _ _ hf hg =>
      obtain ⟨N, hN⟩ := hf
      obtain ⟨M, hM⟩ := hg
      exact ⟨max N M, add_mem (blockPolynomials_mono ρ (le_max_left N M) hN)
        (blockPolynomials_mono ρ (le_max_right N M) hM)⟩
    | mul f g _ _ hf hg =>
      obtain ⟨N, hN⟩ := hf
      obtain ⟨M, hM⟩ := hg
      exact ⟨N + M, mul_mem_blockPolynomials ρ hN hM⟩
    | star f _ hf =>
      obtain ⟨N, hN⟩ := hf
      exact ⟨N, conj_mem_blockPolynomials ρ hN⟩
  -- `A` separates points
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hxy
    have hρb : (ρ (x b) : Matrix n n ℂ) ≠ (ρ (y b) : Matrix n n ℂ) := fun h ↦
      hb (hρi (Subtype.ext h))
    obtain ⟨k, l, hkl⟩ : ∃ k l, (ρ (x b) : Matrix n n ℂ) k l ≠ (ρ (y b) : Matrix n n ℂ) k l := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hρb (Matrix.ext h)
    let e : C(B → G, ℂ) := ⟨fun z ↦ entryCoord ρ (z b) ((k, l), false),
      (continuous_entryCoord ρ hρc _).comp (continuous_apply b)⟩
    have he : e ∈ A := StarAlgebra.subset_adjoin ℂ S ⟨b, ((k, l), false), rfl⟩
    refine ⟨e, ⟨e, he, rfl⟩, ?_⟩
    simpa [e, entryCoord] using hkl
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hF : F ∈ closure (A : Set C(B → G, ℂ)) := by
    have : F ∈ A.topologicalClosure := by rw [hdense]; exact StarSubalgebra.mem_top
    exact this
  obtain ⟨P, hPA, hFP⟩ := Metric.mem_closure_iff.1 hF ε hε
  obtain ⟨N, hN⟩ := hpoly P hPA
  refine ⟨N, P, hN, fun x ↦ ?_⟩
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hFP

end LatticeGauge
