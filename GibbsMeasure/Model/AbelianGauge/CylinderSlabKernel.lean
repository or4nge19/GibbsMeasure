/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainWeight
public import GibbsMeasure.Model.AbelianGauge.ReflectionPositivity

/-!
# Hilbert–Schmidt slab kernels on the cylinder

The variables of the standard collar and of a standard slab interior carry the box measure: the
potentials on `(t, t + r]` (`boxReal`) and counting measure on the integer fluxes
(`collarMeasure`, `interiorMeasure`). A slab integrand dominated by a Gaussian of the slab
(`slabGauss`: `e^{-κ F²}` on the interior and on both collars, `κ > 0`) has a square-integrable
absolute transfer kernel (`lintegral_slabKernel_sq_ne_top`, [LP1] `eq:slab-kernel-bound`), from
the standard collar of one level to the translated standard collar of another:

* the lower and upper collars of an assembled slab carry the collar variables
  (`slabField_slabAssemble_lower`, `slabField_slabAssemble_upper`), so the Gaussian is
  `ω(x) ω(x') ∏_{interior} e^{-κ F²}`, `ω(x) = ∏_{collar} e^{-κ F(x)²}` (`collarGauss`,
  `slabGauss_slabAssemble`);
* the interior integral of `∏ e^{-κ F²}` is at most `r^{#links} C^{#plaquettes}`, uniformly in the
  collars (`lintegral_interior_le`): each interior flux is a variable of its own plaquette, and
  the integer Gaussian sums are uniformly bounded (`tsum_ofReal_exp_neg_sum_sq_le`, rescaled);
* `∫ ω² ≤ r^{#links} C^{#plaquettes}` over the collar variables (`lintegral_collarGauss_sq_le`).

The weight of a slab (`slabWeight`, with a split `θ` of the collar Gaussians) is dominated by the
Gaussian of every exponent `κ ≤ 1/2` with `κ ≤ θ ≤ 1/2 - κ` (`slabWeight_le_slabGauss`), so a slab
integrand dominated by the slab weight is Hilbert–Schmidt
(`lintegral_slabKernel_sq_ne_top_of_slabWeight`). An insertion growing like `e^{λ F²}` on some
cells keeps the kernel Hilbert–Schmidt when the weight of each such cell exceeds `λ`: the split
`θ` puts the Gaussian of a collar cell on the side of its insertion: a slab window is covered by
its interior and its two collars (`sum_slabWindowCells_le`), so `e^{b ∑_A F²} w_θ ≤ e^{-κ F²}` when
`θ` leaves `κ + b` on the collar cells of `A` (`exp_mul_slabWeight_le_slabGauss`).

**Non-vacuity.** The bound is attained by a nonzero kernel: the photon weight of a slab itself has
`0 < ‖𝔖‖₂² < ∞` for every `r > 0`, `δ ≥ 0` and slab height `> 2δ` (`slabWeightHSSq_pos_ne_top`),
in particular on both slabs of an alternating chain of site and link walls
(`slabWeightHSSq_alternating`). On the potentials of the box with zero fluxes
(`fluxFreeBox`, of mass `r^{#links}`) the field strength is a coboundary of values bounded by
`|t| + |t + r|`, so the weight is bounded below (`slabWeight_slabAssemble_ge`,
`abs_coboundary_le`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`thm:slab-operators`, `eq:slab-kernel-bound`).
-/

@[expose] public section

open MeasureTheory Finset CubicalCochain CubicalCell
open scoped ENNReal

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {k : ℕ} {r : ℝ}

/-! ### The collar Gaussian and the domination of the slab weight -/

section Gauss

variable (e hfin δ r) in
/-- **The Gaussian of the collar variables with exponent `κ`**:
`ω_κ(x) = ∏_{collar} e^{-κ F(x)²}`. -/
noncomputable def collarGauss (κ : ℝ) {o : ℤ} (x : CollarCellVar e hfin δ ℝ ℤ k o) : ℝ :=
  ∏ c ∈ collarCells e hfin δ o (k + 1), Real.exp (-(κ * collarField e hfin δ r x c ^ 2))

theorem collarGauss_nonneg (κ : ℝ) {o : ℤ} (x : CollarCellVar e hfin δ ℝ ℤ k o) :
    0 ≤ collarGauss e hfin δ r κ x :=
  Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le

variable (e hfin δ r) in
/-- **The Gaussian of a slab with exponent `κ`**: `e^{-κ F²}` on the `(k + 1)`-cells of its
interior, of its lower collar (the standard collar of `o`) and of its upper collar (the translate
by `v` of the standard collar of `o'`). A slab integrand dominated by it is Hilbert–Schmidt
(`lintegral_slabKernel_sq_ne_top`). -/
noncomputable def slabGauss (κ : ℝ) (v : X) (o' : ℤ) {o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) : ℝ :=
  (∏ σ ∈ interiorCells e hfin δ o H (k + 1), Real.exp (-(κ * slabField e hfin δ r D σ ^ 2))) *
    (∏ c ∈ collarCells e hfin δ o (k + 1), Real.exp (-(κ * slabField e hfin δ r D c ^ 2))) *
    ∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-(κ * slabField e hfin δ r D (cellTranslate v c) ^ 2))

theorem slabGauss_nonneg (κ : ℝ) {v : X} {o' o H : ℤ} (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    0 ≤ slabGauss e hfin δ r κ v o' D :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- **The Gaussian of an assembled slab** is the product of the collar Gaussians and the interior
Gaussian. -/
theorem slabGauss_slabAssemble (κ : ℝ) (hδ0 : 0 ≤ δ) {v : X} {o o' : ℤ}
    (hH : o + δ + δ < h v + o')
    (x : CollarCellVar e hfin δ ℝ ℤ k o) (w : InteriorCellVar e hfin δ ℝ ℤ k o (h v + o'))
    (x' : CollarCellVar e hfin δ ℝ ℤ k o') :
    slabGauss e hfin δ r κ v o' (slabAssemble e hfin δ v o o' (h v + o') x w x') =
      collarGauss e hfin δ r κ x * collarGauss e hfin δ r κ x' *
        ∏ σ ∈ interiorCells e hfin δ o (h v + o') (k + 1),
          Real.exp (-(κ * slabField e hfin δ r
            (slabAssemble e hfin δ v o o' (h v + o') x w x') σ ^ 2)) := by
  have hH0 : o ≤ h v + o' := by omega
  have hlow : (∏ c ∈ collarCells e hfin δ o (k + 1),
      Real.exp (-(κ * slabField e hfin δ r
        (slabAssemble e hfin δ v o o' (h v + o') x w x') c ^ 2))) =
      collarGauss e hfin δ r κ x :=
    Finset.prod_congr rfl fun c hc ↦ by rw [slabField_slabAssemble_lower hH0 x w x' hc]
  have hup : (∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-(κ * slabField e hfin δ r (slabAssemble e hfin δ v o o' (h v + o') x w x')
        (cellTranslate v c) ^ 2))) = collarGauss e hfin δ r κ x' :=
    Finset.prod_congr rfl fun c hc ↦ by rw [slabField_slabAssemble_upper hH x w x' hc]
  rw [slabGauss, hlow, hup]
  ring

/-- **The slab weight is dominated by the slab Gaussian** of every exponent `κ ≤ 1/2` below the
split of the collars: `κ ≤ θ` and `κ ≤ 1/2 - θ`. -/
theorem slabWeight_le_slabGauss {θ : CubicalCell X ι (k + 1) → ℝ} {κ : ℝ} (hκ : κ ≤ 1 / 2)
    (hθ : ∀ c, κ ≤ θ c ∧ κ ≤ 1 / 2 - θ c) {v : X} {o' o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    slabWeight e hfin δ r θ v o' D ≤ slabGauss e hfin δ r κ v o' D := by
  classical
  have hind : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (P : CubicalCell X ι n → Prop)
      [DecidablePred P], (∏ Q ∈ S, if P Q then (1 : ℝ) else 0) ≤ 1 := by
    intro n S P _
    rw [Finset.prod_boole]
    split_ifs <;> norm_num
  have hind0 : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (P : CubicalCell X ι n → Prop)
      [DecidablePred P], 0 ≤ (∏ Q ∈ S, if P Q then (1 : ℝ) else 0) := by
    intro n S P _
    exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hexp : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (a b f : CubicalCell X ι n → ℝ),
      (∀ c, b c ≤ a c) → ∏ c ∈ S, Real.exp (-(a c * f c ^ 2)) ≤
        ∏ c ∈ S, Real.exp (-(b c * f c ^ 2)) := by
    intro n S a b f hab
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun c _ ↦ Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (hab c) (sq_nonneg (f c))
    linarith
  have hint : (∏ σ ∈ interiorCells e hfin δ o H (k + 1),
      Real.exp (-slabField e hfin δ r D σ ^ 2 / 2)) =
      ∏ σ ∈ interiorCells e hfin δ o H (k + 1),
        Real.exp (-((1 / 2 : ℝ) * slabField e hfin δ r D σ ^ 2)) :=
    Finset.prod_congr rfl fun σ _ ↦ by congr 1; ring
  rw [slabWeight, slabGauss, hint]
  have h1 := hexp (interiorCells e hfin δ o H (k + 1)) (fun _ ↦ 1 / 2) (fun _ ↦ κ)
    (slabField e hfin δ r D) fun _ ↦ hκ
  have h2 := hexp (collarCells e hfin δ o (k + 1)) θ (fun _ ↦ κ) (slabField e hfin δ r D)
    fun c ↦ (hθ c).1
  have h3 := hexp (collarCells e hfin δ o' (k + 1)) (fun c ↦ 1 / 2 - θ c) (fun _ ↦ κ)
    (fun c ↦ slabField e hfin δ r D (cellTranslate v c)) fun c ↦ (hθ c).2
  have h4 := hind (interiorCells e hfin δ o H (k + 2))
    fun Q ↦ slabCurl e hfin δ D Q = 0
  have h5 := hind (collarCells e hfin δ o (k + 2)) fun Q ↦ slabCurl e hfin δ D Q = 0
  have h6 := hind0 (interiorCells e hfin δ o H (k + 2)) fun Q ↦ slabCurl e hfin δ D Q = 0
  have h7 := hind0 (collarCells e hfin δ o (k + 2)) fun Q ↦ slabCurl e hfin δ D Q = 0
  have hp : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (f : CubicalCell X ι n → ℝ),
      0 ≤ ∏ c ∈ S, Real.exp (f c) := fun S f ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  calc _ ≤ (∏ σ ∈ interiorCells e hfin δ o H (k + 1),
        Real.exp (-(κ * slabField e hfin δ r D σ ^ 2))) *
        (∏ c ∈ collarCells e hfin δ o (k + 1),
          Real.exp (-(κ * slabField e hfin δ r D c ^ 2))) *
        (∏ c ∈ collarCells e hfin δ o' (k + 1),
          Real.exp (-(κ * slabField e hfin δ r D (cellTranslate v c) ^ 2))) * (1 * 1) :=
        mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (hp _ _) (hp _ _)) h3 (hp _ _)
          (mul_nonneg (hp _ _) (hp _ _))) (mul_le_mul h4 h5 h7 zero_le_one) (mul_nonneg h6 h7)
          (mul_nonneg (mul_nonneg (hp _ _) (hp _ _)) (hp _ _))
    _ = _ := by ring

end Gauss

/-! ### The Gaussian integrals -/

section Integrals

variable (r) in
/-- **The box measure of a potential**: Lebesgue measure on `(t, t + r]`. -/
noncomputable abbrev boxReal (t : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioc t (t + r))

open Classical in
/-- **An interior flux is the variable of its own cell.** -/
theorem slabField_slabAssemble_interior (hδ0 : 0 ≤ δ) {v : X} {o o' : ℤ}
    (x : CollarCellVar e hfin δ ℝ ℤ k o) (w : InteriorCellVar e hfin δ ℝ ℤ k o (h v + o'))
    (x' : CollarCellVar e hfin δ ℝ ℤ k o')
    {σ : CubicalCell X ι (k + 1)} (hσ : σ ∈ interiorCells e hfin δ o (h v + o') (k + 1)) :
    slabField e hfin δ r (slabAssemble e hfin δ v o o' (h v + o') x w x') σ =
      coboundary e k (extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').1) σ +
        r * (w.2 ⟨σ, hσ⟩ : ℝ) := by
  have hw := (mem_interiorCells hfin).1 hσ
  have h0 : σ ∉ collarCells e hfin δ o (k + 1) := fun h0 ↦
    hw.2 (Or.inl ((mem_collarCells hfin).1 h0))
  have h1 : cellTranslate (-v) σ ∉ collarCells e hfin δ o' (k + 1) := by
    intro h1
    refine hw.2 (Or.inr ?_)
    have := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := o') (δ := δ) v
      (cellTranslate (-v) σ)).2 ((mem_collarCells hfin).1 h1)
    rwa [cellTranslate_cellTranslate, neg_add_cancel, cellTranslate_zero, add_comm o'] at this
  rw [slabField, extendCells_of_mem _ (mem_slabWindowCells_of_mem_interiorCells hδ0 hσ)]
  simp only [slabAssemble, assembleCells, h0, h1, hσ, ↓reduceDIte]

/-- **The box measure of `n` potentials** has mass `r^n`. -/
theorem pi_boxReal_univ (t : ℝ) (S : Type*) [Fintype S] :
    (Measure.pi fun _ : S ↦ boxReal r t) Set.univ = ENNReal.ofReal r ^ Fintype.card S := by
  rw [← Set.pi_univ, Measure.pi_pi]
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
    add_sub_cancel_left, Finset.prod_const, Finset.card_univ]

/-- The Gaussian constant `2 + √(2π) / (√(2κ) r)` of the integer sums with exponent `κ`. -/
noncomputable abbrev gaussConst (r κ : ℝ) : ℝ := 2 + √(2 * Real.pi) / (√(2 * κ) * r)

/-- **A Gaussian of integer shifts with exponent `κ > 0`, summed and integrated over the
potentials**: `∫ ∑_z ∏_σ e^{-κ (a_σ(A) + r z_σ)²} ≤ r^{#A} C^{#σ}`, uniformly in `a`. -/
theorem lintegral_tsum_exp_le (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) {S₁ S₂ : Type*}
    [Fintype S₁] [Fintype S₂] (a : (S₁ → ℝ) → S₂ → ℝ) :
    ∫⁻ p, ENNReal.ofReal (∏ σ, Real.exp (-(κ * (a p.1 σ + r * p.2 σ) ^ 2)))
        ∂((Measure.pi fun _ : S₁ ↦ boxReal r t).prod (Measure.count : Measure (S₂ → ℤ))) ≤
      ENNReal.ofReal r ^ Fintype.card S₁ * ENNReal.ofReal (gaussConst r κ) ^ Fintype.card S₂ := by
  refine (lintegral_prod_le _).trans ?_
  have hs : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hin : ∀ A : S₁ → ℝ, ∫⁻ z, ENNReal.ofReal (∏ σ, Real.exp (-(κ * (a A σ + r * z σ) ^ 2)))
      ∂(Measure.count : Measure (S₂ → ℤ)) ≤
      ENNReal.ofReal (gaussConst r κ) ^ Fintype.card S₂ := by
    intro A
    rw [lintegral_count]
    refine le_of_eq_of_le (tsum_congr fun z ↦ ?_) (tsum_ofReal_exp_neg_sum_sq_le
      (r := √(2 * κ) * r) (by positivity) fun σ ↦ √(2 * κ) * a A σ)
    rw [← Real.exp_sum]
    congr 2
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have : (√(2 * κ) * a A σ + √(2 * κ) * r * (z σ : ℝ)) ^ 2 =
        √(2 * κ) ^ 2 * (a A σ + r * z σ) ^ 2 := by ring
    rw [this, hs]
    ring
  calc ∫⁻ A, ∫⁻ z, ENNReal.ofReal (∏ σ, Real.exp (-(κ * (a A σ + r * z σ) ^ 2)))
        ∂(Measure.count : Measure (S₂ → ℤ)) ∂(Measure.pi fun _ : S₁ ↦ boxReal r t)
      ≤ ∫⁻ _, ENNReal.ofReal (gaussConst r κ) ^ Fintype.card S₂
          ∂(Measure.pi fun _ : S₁ ↦ boxReal r t) := lintegral_mono hin
    _ = _ := by rw [lintegral_const, pi_boxReal_univ, mul_comm]

open Classical in
/-- **The interior integral of the interior Gaussian with exponent `κ > 0`** is bounded uniformly
in the collars. -/
theorem lintegral_interior_le (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (hδ0 : 0 ≤ δ) {v : X}
    {o o' : ℤ} (x : CollarCellVar e hfin δ ℝ ℤ k o) (x' : CollarCellVar e hfin δ ℝ ℤ k o') :
    ∫⁻ w, ENNReal.ofReal (∏ σ ∈ interiorCells e hfin δ o (h v + o') (k + 1),
        Real.exp (-(κ * slabField e hfin δ r
          (slabAssemble e hfin δ v o o' (h v + o') x w x') σ ^ 2)))
        ∂(interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o (h v + o')) ≤
      ENNReal.ofReal r ^ Fintype.card (interiorCells e hfin δ o (h v + o') k) *
        ENNReal.ofReal (gaussConst r κ) ^
          Fintype.card (interiorCells e hfin δ o (h v + o') (k + 1)) := by
  rw [interiorMeasure, Measure.pi_count]
  refine le_of_eq_of_le ?_ (lintegral_tsum_exp_le hr hκ t
    (S₁ := interiorCells e hfin δ o (h v + o') k)
    (S₂ := interiorCells e hfin δ o (h v + o') (k + 1)) fun A σ ↦
      coboundary e k (extendCells _ (assembleCells e hfin δ v o o' (h v + o') x.1 A x'.1)) σ)
  refine lintegral_congr fun w ↦ ?_
  congr 1
  rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [slabField_slabAssemble_interior hδ0 x w x' σ.2]
  rfl

open Classical in
/-- **The collar Gaussian with exponent `κ > 0` is square integrable.** -/
theorem lintegral_collarGauss_sq_le (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (o : ℤ) :
    ∫⁻ x, ENNReal.ofReal (collarGauss e hfin δ r κ x) ^ 2
        ∂(collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o) ≤
      ENNReal.ofReal r ^ Fintype.card (collarCells e hfin δ o k) *
        ENNReal.ofReal (gaussConst r (2 * κ)) ^
          Fintype.card (collarCells e hfin δ o (k + 1)) := by
  rw [collarMeasure, Measure.pi_count]
  refine le_of_eq_of_le ?_ (lintegral_tsum_exp_le hr (by positivity : 0 < 2 * κ) t
    (S₁ := collarCells e hfin δ o k)
    (S₂ := collarCells e hfin δ o (k + 1)) fun A σ ↦ coboundary e k (extendCells _ A) σ)
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_pow (collarGauss_nonneg κ x), collarGauss, ← Finset.prod_pow]
  congr 1
  rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [collarField, extendCells_of_mem _ σ.2, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end Integrals

/-! ### The Hilbert–Schmidt bound -/

section HilbertSchmidt

variable {J : Type*} [Fintype J] [MeasurableSpace J]

theorem lintegral_prod_count_le {Z : Type*} [MeasurableSpace Z] (ζ : Measure Z) [SFinite ζ]
    (f : Z → ℝ≥0∞) :
    ∫⁻ q, f q.1 ∂(ζ.prod (Measure.count : Measure J)) ≤
      (∫⁻ x, f x ∂ζ) * (Fintype.card J : ℝ≥0∞) := by
  refine (lintegral_prod_le _).trans (le_of_eq ?_)
  simp only [lintegral_const, Measure.count_univ]
  rw [ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _)]

/-- **The slab kernels dominated by a slab Gaussian are Hilbert–Schmidt** ([LP1]
`eq:slab-kernel-bound` on the cylinder). Take a slab from the standard collar of the level `o` to
the translate by `v` of the standard collar of the level `o'` (`H = h v + o'`, height `> 2δ`). If
`‖g(x, w, x')_{I' I}‖ ≤ C e^{-κ ∑ F²}` (`slabGauss`, `κ > 0`) on the assembled slab, then the
absolute kernel `∫ ‖g(x, w, x')_{I' I}‖ dν(w)` is square integrable in the upper collar variables
and mode `(x', I')` and the lower ones `(x, I)`. -/
theorem lintegral_slabKernel_sq_ne_top (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (hδ0 : 0 ≤ δ)
    {v : X} {o o' H : ℤ} (hHv : H = h v + o') (hH : o + δ + δ < h v + o')
    {g : CollarCellVar e hfin δ ℝ ℤ k o → InteriorCellVar e hfin δ ℝ ℤ k o H →
      CollarCellVar e hfin δ ℝ ℤ k o' → Matrix J J ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x w x' I' I, ‖g x w x' I' I‖ ≤
      C * slabGauss e hfin δ r κ v o' (slabAssemble e hfin δ v o o' H x w x')) :
    ∫⁻ p, (∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o H)) ^ 2
      ∂(((collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o').prod
          (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o).prod
          Measure.count)) ≠ ⊤ := by
  subst hHv
  set ν := interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o (h v + o')
  set ζ := collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o
  set ζ' := collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o'
  set K := ENNReal.ofReal r ^ Fintype.card (interiorCells e hfin δ o (h v + o') k) *
    ENNReal.ofReal (gaussConst r κ) ^ Fintype.card (interiorCells e hfin δ o (h v + o') (k + 1))
  set Kc := ENNReal.ofReal r ^ Fintype.card (collarCells e hfin δ o k) *
    ENNReal.ofReal (gaussConst r (2 * κ)) ^ Fintype.card (collarCells e hfin δ o (k + 1))
  set Kc' := ENNReal.ofReal r ^ Fintype.card (collarCells e hfin δ o' k) *
    ENNReal.ofReal (gaussConst r (2 * κ)) ^ Fintype.card (collarCells e hfin δ o' (k + 1))
  set a : CollarCellVar e hfin δ ℝ ℤ k o → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (collarGauss e hfin δ r κ x)
  set a' : CollarCellVar e hfin δ ℝ ℤ k o' → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (collarGauss e hfin δ r κ x)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hKc : Kc ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hKc' : Kc' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  -- the pointwise bound of the absolute kernel
  have hpt : ∀ p : (CollarCellVar e hfin δ ℝ ℤ k o' × J) × (CollarCellVar e hfin δ ℝ ℤ k o × J),
      ∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ ∂ν ≤ ENNReal.ofReal C * K * a p.2.1 * a' p.1.1 := by
    rintro ⟨⟨x', I'⟩, ⟨x, I⟩⟩
    have hle : ∀ w, ‖g x w x' I' I‖ₑ ≤ ENNReal.ofReal C * (a x * a' x' *
        ENNReal.ofReal (∏ σ ∈ interiorCells e hfin δ o (h v + o') (k + 1),
          Real.exp (-(κ * slabField e hfin δ r
            (slabAssemble e hfin δ v o o' (h v + o') x w x') σ ^ 2)))) := by
      intro w
      have hω := collarGauss_nonneg (e := e) (hfin := hfin) (δ := δ) (r := r) κ x
      have hω' := collarGauss_nonneg (e := e) (hfin := hfin) (δ := δ) (r := r) κ x'
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal ((hg x w x' I' I).trans_eq
        (by rw [slabGauss_slabAssemble κ hδ0 hH x w x']))).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (mul_nonneg hω hω'), ENNReal.ofReal_mul hω]
    calc ∫⁻ w, ‖g x w x' I' I‖ₑ ∂ν
        ≤ ∫⁻ w, ENNReal.ofReal C * (a x * a' x' *
          ENNReal.ofReal (∏ σ ∈ interiorCells e hfin δ o (h v + o') (k + 1),
            Real.exp (-(κ * slabField e hfin δ r
              (slabAssemble e hfin δ v o o' (h v + o') x w x') σ ^ 2)))) ∂ν :=
          lintegral_mono hle
      _ = ENNReal.ofReal C * (a x * a' x' * ∫⁻ w, ENNReal.ofReal
          (∏ σ ∈ interiorCells e hfin δ o (h v + o') (k + 1),
            Real.exp (-(κ * slabField e hfin δ r
              (slabAssemble e hfin δ v o o' (h v + o') x w x') σ ^ 2))) ∂ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      _ ≤ ENNReal.ofReal C * (a x * a' x' * K) := by
        gcongr
        exact lintegral_interior_le hr hκ t hδ0 x x'
      _ = ENNReal.ofReal C * K * a x * a' x' := by ring
  -- the square integral
  have hsq : ∀ p : (CollarCellVar e hfin δ ℝ ℤ k o' × J) × (CollarCellVar e hfin δ ℝ ℤ k o × J),
      (∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ ∂ν) ^ 2 ≤
        (ENNReal.ofReal C * K) ^ 2 * a' p.1.1 ^ 2 * a p.2.1 ^ 2 := fun p ↦
    (pow_le_pow_left₀ zero_le (hpt p) 2).trans (le_of_eq (by ring))
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono hsq).trans (lintegral_prod_le _))
  have hin : ∀ y : CollarCellVar e hfin δ ℝ ℤ k o' × J,
      ∫⁻ q, (ENNReal.ofReal C * K) ^ 2 * a' y.1 ^ 2 * a q.1 ^ 2
        ∂(ζ.prod (Measure.count : Measure J)) ≤
        (ENNReal.ofReal C * K) ^ 2 * a' y.1 ^ 2 * (Kc * (Fintype.card J : ℝ≥0∞)) := by
    intro y
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    gcongr
    exact (lintegral_prod_count_le ζ fun x ↦ a x ^ 2).trans
      (mul_le_mul_of_nonneg_right (lintegral_collarGauss_sq_le hr hκ t o) zero_le)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hin)
  refine ne_top_of_le_ne_top ?_ (lintegral_prod_count_le ζ' fun x ↦
    (ENNReal.ofReal C * K) ^ 2 * a' x ^ 2 * (Kc * (Fintype.card J : ℝ≥0∞)))
  refine ENNReal.mul_ne_top ?_ (ENNReal.natCast_ne_top _)
  have hlin : ∫⁻ x, (ENNReal.ofReal C * K) ^ 2 * a' x ^ 2 * (Kc * (Fintype.card J : ℝ≥0∞)) ∂ζ' =
      (ENNReal.ofReal C * K) ^ 2 * (∫⁻ x, a' x ^ 2 ∂ζ') * (Kc * (Fintype.card J : ℝ≥0∞)) := by
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hKc (ENNReal.natCast_ne_top _)),
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK))]
  rw [hlin]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK))
    (ne_top_of_le_ne_top hKc' (lintegral_collarGauss_sq_le hr hκ t o')))
    (ENNReal.mul_ne_top hKc (ENNReal.natCast_ne_top _))

/-- **The slab kernels dominated by the slab weight are Hilbert–Schmidt**, for a split `θ` of the
collars and an exponent `0 < κ ≤ 1/2` below it (`κ ≤ θ`, `κ ≤ 1/2 - θ`; `θ = κ = 1/4` for the
symmetric split). -/
theorem lintegral_slabKernel_sq_ne_top_of_slabWeight (hr : 0 < r) {θ : CubicalCell X ι (k + 1) → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) (hθ : ∀ c, κ ≤ θ c ∧ κ ≤ 1 / 2 - θ c) (t : ℝ)
    (hδ0 : 0 ≤ δ) {v : X} {o o' H : ℤ} (hHv : H = h v + o') (hH : o + δ + δ < h v + o')
    {g : CollarCellVar e hfin δ ℝ ℤ k o → InteriorCellVar e hfin δ ℝ ℤ k o H →
      CollarCellVar e hfin δ ℝ ℤ k o' → Matrix J J ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x w x' I' I, ‖g x w x' I' I‖ ≤
      C * slabWeight e hfin δ r θ v o' (slabAssemble e hfin δ v o o' H x w x')) :
    ∫⁻ p, (∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o H)) ^ 2
      ∂(((collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o').prod
          (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o).prod
          Measure.count)) ≠ ⊤ :=
  lintegral_slabKernel_sq_ne_top hr hκ t hδ0 hHv hH hC fun x w x' I' I ↦
    (hg x w x' I' I).trans (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss hκ2 hθ _) hC)

end HilbertSchmidt

/-! ### A witness: the photon slab kernel is a nonzero Hilbert–Schmidt kernel -/

section Witness

/-- **The coboundary of a bounded cochain is bounded**: `|du| ≤ 2 (k + 1) K`. -/
theorem abs_coboundary_le {u : CubicalCell X ι k → ℝ} {K : ℝ} (hu : ∀ c, |u c| ≤ K)
    (σ : CubicalCell X ι (k + 1)) : |coboundary e k u σ| ≤ 2 * (k + 1) * K := by
  rw [coboundary_eq_sum_faces]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : (σ.dirs : Finset ι), |(-1 : ℝ) ^ #{i ∈ (σ.dirs : Finset ι) | i < (j : ι)} *
      (u (σ.face e j true) - u (σ.face e j false))| ≤ 2 * K := fun j ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 := abs_le.1 (hu (σ.face e j true))
    have h2 := abs_le.1 (hu (σ.face e j false))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Set.powersetCard.card_eq,
    nsmul_eq_mul]
  push_cast
  ring

open Classical in
theorem abs_extendCells_assembleCells_le {v : X} {o o' H : ℤ} {n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    {y : collarCells e hfin δ o n → ℝ} {u : interiorCells e hfin δ o H n → ℝ}
    {y' : collarCells e hfin δ o' n → ℝ} (hy : ∀ c, |y c| ≤ K) (hu : ∀ c, |u c| ≤ K)
    (hy' : ∀ c, |y' c| ≤ K) (c : CubicalCell X ι n) :
    |extendCells _ (assembleCells e hfin δ v o o' H y u y') c| ≤ K := by
  unfold extendCells assembleCells
  split_ifs <;> simp_all

open Classical in
theorem extendCells_assembleCells_zero {v : X} {o o' H : ℤ} {n : ℕ} (c : CubicalCell X ι n) :
    extendCells _ (assembleCells e hfin δ v o o' H (0 : collarCells e hfin δ o n → ℤ) 0 0) c =
      0 := by
  unfold extendCells assembleCells
  split_ifs <;> rfl

theorem slabWeight_nonneg (θ : CubicalCell X ι (k + 1) → ℝ) {v : X} {o' o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) : 0 ≤ slabWeight e hfin δ r θ v o' D := by
  classical
  unfold slabWeight
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (mul_nonneg ?_ ?_) <;>
    exact Finset.prod_nonneg fun _ _ ↦ by first | exact (Real.exp_pos _).le | split_ifs <;> norm_num

/-- **The box of potentials with zero fluxes**: a set of positive mass of variables. -/
def fluxFreeBox (t : ℝ) (S₁ S₂ : Type*) : Set ((S₁ → ℝ) × (S₂ → ℤ)) :=
  (Set.univ.pi fun _ ↦ Set.Ioc t (t + r)) ×ˢ {0}

theorem measurableSet_fluxFreeBox (t : ℝ) (S₁ S₂ : Type*) [Countable S₁] [Fintype S₂] :
    MeasurableSet (fluxFreeBox (r := r) t S₁ S₂) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).prod (measurableSet_singleton 0)

theorem measure_fluxFreeBox (t : ℝ) (S₁ S₂ : Type*) [Fintype S₁] [Fintype S₂] :
    ((Measure.pi fun _ : S₁ ↦ boxReal r t).prod (Measure.pi fun _ : S₂ ↦
      (Measure.count : Measure ℤ))) (fluxFreeBox (r := r) t S₁ S₂) =
      ENNReal.ofReal r ^ Fintype.card S₁ := by
  rw [fluxFreeBox, Measure.prod_prod, Measure.pi_pi, Measure.pi_count, Measure.count_singleton,
    mul_one]
  simp only [Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Real.volume_Ioc,
    add_sub_cancel_left, Finset.prod_const, Finset.card_univ]

/-- **The slab weight is bounded below on the boxes with zero fluxes**, for a split `0 ≤ θ ≤ 1/2`
of the collars. -/
theorem slabWeight_slabAssemble_ge {θ : CubicalCell X ι (k + 1) → ℝ}
    (hθ : ∀ c, 0 ≤ θ c ∧ θ c ≤ 1 / 2) (t : ℝ) {v : X} {o o' : ℤ}
    {x : CollarCellVar e hfin δ ℝ ℤ k o} {w : InteriorCellVar e hfin δ ℝ ℤ k o (h v + o')}
    {x' : CollarCellVar e hfin δ ℝ ℤ k o'}
    (hx : x ∈ fluxFreeBox (r := r) t _ _) (hw : w ∈ fluxFreeBox (r := r) t _ _)
    (hx' : x' ∈ fluxFreeBox (r := r) t _ _) :
    Real.exp (-(2 * (k + 1) * (|t| + |t + r|)) ^ 2) ^
        (#(interiorCells e hfin δ o (h v + o') (k + 1)) + #(collarCells e hfin δ o (k + 1)) +
          #(collarCells e hfin δ o' (k + 1))) ≤
      slabWeight e hfin δ r θ v o' (slabAssemble e hfin δ v o o' (h v + o') x w x') := by
  classical
  set K₀ := |t| + |t + r|
  set B := 2 * (k + 1) * K₀
  have hK₀ : 0 ≤ K₀ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbox : ∀ a ∈ Set.Ioc t (t + r), |a| ≤ K₀ := fun a ha ↦ by
    rw [abs_le]
    constructor <;> cases abs_cases t <;> cases abs_cases (t + r) <;> linarith [ha.1, ha.2]
  have hA : ∀ c, |extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').1 c| ≤ K₀ :=
    abs_extendCells_assembleCells_le hK₀ (fun c ↦ hbox _ (hx.1 c (Set.mem_univ _)))
      (fun c ↦ hbox _ (hw.1 c (Set.mem_univ _))) (fun c ↦ hbox _ (hx'.1 c (Set.mem_univ _)))
  have hz : ∀ c, extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').2 c = 0 := by
    intro c
    have h1 : x.2 = 0 := hx.2
    have h2 : w.2 = 0 := hw.2
    have h3 : x'.2 = 0 := hx'.2
    simp only [slabAssemble, h1, h2, h3]
    exact extendCells_assembleCells_zero c
  have hF : ∀ σ, |slabField e hfin δ r (slabAssemble e hfin δ v o o' (h v + o') x w x') σ| ≤ B := by
    intro σ
    rw [slabField, hz, Int.cast_zero, mul_zero, add_zero]
    exact abs_coboundary_le hA σ
  have hcurl : ∀ Q, slabCurl e hfin δ (slabAssemble e hfin δ v o o' (h v + o') x w x') Q = 0 := by
    intro Q
    rw [slabCurl, show extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').2 = 0 from
      funext hz, map_zero, Pi.zero_apply]
  have hge : ∀ σ (c : ℝ), 0 ≤ c → c ≤ 1 → Real.exp (-B ^ 2) ≤
      Real.exp (-(c * slabField e hfin δ r
        (slabAssemble e hfin δ v o o' (h v + o') x w x') σ ^ 2)) := by
    intro σ c hc0 hc1
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have := sq_le_sq' (abs_le.1 (hF σ)).1 (abs_le.1 (hF σ)).2
    have hF2 := sq_nonneg
      (slabField e hfin δ r (slabAssemble e hfin δ v o o' (h v + o') x w x') σ)
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) hF2]
  rw [slabWeight]
  simp only [hcurl, ↓reduceIte, Finset.prod_const_one, mul_one]
  have hp : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (f : CubicalCell X ι n → ℝ),
      0 ≤ ∏ σ ∈ S, Real.exp (f σ) := fun S f ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hq : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (f : CubicalCell X ι n → ℝ),
      (∀ σ ∈ S, Real.exp (-B ^ 2) ≤ f σ) → Real.exp (-B ^ 2) ^ #S ≤ ∏ σ ∈ S, f σ := by
    intro n S f hf
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hf
  have he : 0 ≤ Real.exp (-B ^ 2) := (Real.exp_pos _).le
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul (hq _ _ fun σ _ ↦ (hge σ (1 / 2) (by norm_num)
      (by norm_num)).trans_eq (by congr 1; ring))
    (hq _ _ fun σ _ ↦ hge σ (θ σ) (hθ σ).1 (by linarith [(hθ σ).2])) (pow_nonneg he _) (hp _ _))
    (hq _ _ fun σ _ ↦ hge (cellTranslate v σ) (1 / 2 - θ σ) (by linarith [(hθ σ).2])
      (by linarith [(hθ σ).1])) (pow_nonneg he _)
    (mul_nonneg (hp _ _) (hp _ _))

variable (e hfin δ k r) in
/-- **The squared Hilbert–Schmidt norm of the absolute photon slab kernel** of a slab from the
standard collar of the level `o` to the translate by `v` of the standard collar of the level `o'`:
`∫∫ (∫ w(x, w, x') dν(w))² dζ_{o'}(x') dζ_o(x)` on the box measures, one mode, for a split `θ`
of the collars. -/
noncomputable def slabWeightHSSq (θ : CubicalCell X ι (k + 1) → ℝ) (t : ℝ) (v : X) (o o' : ℤ) :
    ℝ≥0∞ :=
  ∫⁻ p, (∫⁻ w, ‖((slabWeight e hfin δ r θ v o'
      (slabAssemble e hfin δ v o o' (h v + o') p.2.1 w p.1.1) : ℝ) : ℂ)‖ₑ
      ∂(interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o (h v + o'))) ^ 2
    ∂(((collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o').prod
        (Measure.count : Measure Unit)).prod
      ((collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o).prod
        (Measure.count : Measure Unit)))

/-- **Witness of non-vacuity**: the photon weight of a slab has a nonzero Hilbert–Schmidt
absolute kernel, `0 < ‖𝔖‖₂² < ∞`, for every `r > 0`, collar half-width `δ ≥ 0` and slab from the
level `o` to the level `h v + o'` of height larger than `2δ`. -/
theorem slabWeightHSSq_pos_ne_top (hr : 0 < r) {θ : CubicalCell X ι (k + 1) → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) (hθ : ∀ c, κ ≤ θ c ∧ κ ≤ 1 / 2 - θ c) (t : ℝ) (hδ0 : 0 ≤ δ)
    {v : X} {o o' : ℤ} (hH : o + δ + δ < h v + o') :
    0 < slabWeightHSSq e hfin δ k r θ t v o o' ∧ slabWeightHSSq e hfin δ k r θ t v o o' ≠ ⊤ := by
  classical
  have hθ' : ∀ c, 0 ≤ θ c ∧ θ c ≤ 1 / 2 := fun c ↦
    ⟨by linarith [(hθ c).1], by linarith [(hθ c).2]⟩
  refine ⟨?_, lintegral_slabKernel_sq_ne_top_of_slabWeight hr hκ hκ2 hθ t hδ0 rfl hH zero_le_one
    (g := fun x w x' (_ _ : Unit) ↦ ((slabWeight e hfin δ r θ v o'
      (slabAssemble e hfin δ v o o' (h v + o') x w x') : ℝ) : ℂ)) fun x w x' _ _ ↦ ?_⟩
  swap
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (slabWeight_nonneg θ _), one_mul]
  set c₀ := Real.exp (-(2 * (k + 1) * (|t| + |t + r|)) ^ 2) ^
    (#(interiorCells e hfin δ o (h v + o') (k + 1)) + #(collarCells e hfin δ o (k + 1)) +
      #(collarCells e hfin δ o' (k + 1)))
  have hc₀ : 0 < c₀ := pow_pos (Real.exp_pos _) _
  set Sc := fluxFreeBox (r := r) t (collarCells e hfin δ o k) (collarCells e hfin δ o (k + 1))
  set Sc' := fluxFreeBox (r := r) t (collarCells e hfin δ o' k) (collarCells e hfin δ o' (k + 1))
  set Si := fluxFreeBox (r := r) t (interiorCells e hfin δ o (h v + o') k)
    (interiorCells e hfin δ o (h v + o') (k + 1))
  set νi := interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o (h v + o')
  have hνi : νi Si = ENNReal.ofReal r ^ Fintype.card (interiorCells e hfin δ o (h v + o') k) :=
    measure_fluxFreeBox t _ _
  -- the kernel on the zero-flux boxes
  have hker : ∀ p : (CollarCellVar e hfin δ ℝ ℤ k o' × Unit) ×
      (CollarCellVar e hfin δ ℝ ℤ k o × Unit), p.1.1 ∈ Sc' → p.2.1 ∈ Sc →
        ENNReal.ofReal c₀ * νi Si ≤ ∫⁻ w, ‖((slabWeight e hfin δ r θ v o'
          (slabAssemble e hfin δ v o o' (h v + o') p.2.1 w p.1.1) : ℝ) : ℂ)‖ₑ ∂νi := by
    rintro ⟨⟨x', u'⟩, ⟨x, u⟩⟩ hx' hx
    rw [← lintegral_indicator_const (measurableSet_fluxFreeBox t _ _)]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ Si
    · rw [Set.indicator_of_mem hw, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (slabWeight_nonneg θ _)]
      exact ENNReal.ofReal_le_ofReal (slabWeight_slabAssemble_ge hθ' t hx hw hx')
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  set ζc := (collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o).prod
    (Measure.count : Measure Unit)
  set ζc' := (collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o').prod
    (Measure.count : Measure Unit)
  have hT : MeasurableSet ((Sc' ×ˢ (Set.univ : Set Unit)) ×ˢ (Sc ×ˢ (Set.univ : Set Unit))) :=
    ((measurableSet_fluxFreeBox t _ _).prod MeasurableSet.univ).prod
      ((measurableSet_fluxFreeBox t _ _).prod MeasurableSet.univ)
  have hlow : (ENNReal.ofReal c₀ * νi Si) ^ 2 *
      (ζc'.prod ζc) ((Sc' ×ˢ (Set.univ : Set Unit)) ×ˢ (Sc ×ˢ (Set.univ : Set Unit))) ≤
      slabWeightHSSq e hfin δ k r θ t v o o' := by
    rw [slabWeightHSSq, ← lintegral_indicator_const hT]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ (Sc' ×ˢ (Set.univ : Set Unit)) ×ˢ (Sc ×ˢ (Set.univ : Set Unit))
    · rw [Set.indicator_of_mem hp]
      exact pow_le_pow_left₀ zero_le (hker p hp.1.1 hp.2.1) 2
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  refine lt_of_lt_of_le ?_ hlow
  have hζ : ζc (Sc ×ˢ (Set.univ : Set Unit)) =
      ENNReal.ofReal r ^ Fintype.card (collarCells e hfin δ o k) := by
    rw [Measure.prod_prod, Measure.count_univ, collarMeasure, measure_fluxFreeBox]
    simp
  have hζ' : ζc' (Sc' ×ˢ (Set.univ : Set Unit)) =
      ENNReal.ofReal r ^ Fintype.card (collarCells e hfin δ o' k) := by
    rw [Measure.prod_prod, Measure.count_univ, collarMeasure, measure_fluxFreeBox]
    simp
  rw [Measure.prod_prod, hζ, hζ', hνi]
  have hr' : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr
  positivity

/-- **Witness of non-vacuity on an alternating chain** of site walls (offset `0`) and link walls
(offset `p`, `p > 2δ`), the cylinder advancing by `v₀`, `h v₀ = 2p`, between consecutive site
walls: the offset classes are `Fin 2` with `![0, p]`. The slab from the class `q` to the class
`q + 1`, read through `![0, v₀] q`, has a nonzero Hilbert–Schmidt photon kernel. That is the slab
from a site wall to the link wall above it (`v = 0`, `0 → p`) and the slab from a link wall to the
next site wall (`v = v₀`, `p → 0`). -/
theorem slabWeightHSSq_alternating (hr : 0 < r) (t : ℝ) (hδ0 : 0 ≤ δ) {p : ℤ} (hp : 2 * δ < p)
    {v₀ : X} (hv₀ : h v₀ = 2 * p) (q : Fin 2) :
    0 < slabWeightHSSq e hfin δ k r (fun _ ↦ 1 / 4) t (![0, v₀] q) (![0, p] q) (![0, p] (q + 1)) ∧
      slabWeightHSSq e hfin δ k r (fun _ ↦ 1 / 4) t (![0, v₀] q) (![0, p] q)
        (![0, p] (q + 1)) ≠ ⊤ := by
  have hθ : ∀ c : CubicalCell X ι (k + 1), (1 / 4 : ℝ) ≤ (fun _ ↦ (1 / 4 : ℝ)) c ∧
      (1 / 4 : ℝ) ≤ 1 / 2 - (fun _ ↦ (1 / 4 : ℝ)) c := fun _ ↦ by norm_num
  fin_cases q
  · exact slabWeightHSSq_pos_ne_top hr (by norm_num) (by norm_num) hθ t hδ0 (by simp; omega)
  · exact slabWeightHSSq_pos_ne_top hr (by norm_num) (by norm_num) hθ t hδ0
      (by simp [hv₀]; omega)

end Witness

/-! ### Insertions absorbed by the slab weight -/

section Domination

/-- **A slab window is covered by its interior and its two collars**, the upper collar the
translate by `v` of the standard collar of `o'`: for nonnegative `g`,
`∑_{window} g ≤ ∑_{interior} g + ∑_{lower collar} g + ∑_{upper collar} g`. -/
theorem sum_slabWindowCells_le (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1) {v : X}
    {o o' H : ℤ} (hH : o' + h v = H) {n : ℕ} {g : CubicalCell X ι n → ℝ} (hg : ∀ c, 0 ≤ g c) :
    ∑ c ∈ slabWindowCells e hfin δ o H n, g c ≤
      ∑ c ∈ interiorCells e hfin δ o H n, g c + ∑ c ∈ collarCells e hfin δ o n, g c +
        ∑ c ∈ collarCells e hfin δ o' n, g (cellTranslate v c) := by
  classical
  have hu : ∀ s t : Finset (CubicalCell X ι n),
      ∑ c ∈ s ∪ t, g c ≤ ∑ c ∈ s, g c + ∑ c ∈ t, g c := fun s t ↦ by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ hg c)
  have himg : ∑ c ∈ collarCells e hfin δ o' n, g (cellTranslate v c) =
      ∑ c ∈ (collarCells e hfin δ o' n).image (cellTranslate v), g c := by
    refine (Finset.sum_image ?_).symm
    intro a _ b _ hab
    simpa [cellTranslate_neg_cellTranslate] using congrArg (cellTranslate (-v)) hab
  rw [himg]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ hg c).trans
    ((hu _ _).trans (add_le_add (hu _ _) le_rfl))
  rw [slabWindowCells, mem_windowCells] at hc
  rcases mem_collar_or_mem_slabWindow hδ0 (Or.inr hδ) hc with h1 | h1 | h1
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_collarCells hfin).2 h1))
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨cellTranslate (-v) c, ?_,
      cellTranslate_cellTranslate_neg v c⟩)
    rw [← hH] at h1
    exact (mem_collarCells hfin).2 ((cellTranslate_mem_collar_iff v _).1
      (by rwa [cellTranslate_cellTranslate_neg]))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_interiorCells hfin).2 h1))

/-- **A slab weight absorbs an insertion growing on part of its window**: for cells `A` of the
window and `b ≥ 0` with `κ + b ≤ 1/2`, if the split `θ` leaves at least `κ + b` on the collar
cells of `A` and at least `κ` on the other collar cells, then `e^{b ∑_A F²} w_θ ≤ e^{-κ F²}`
(`slabGauss`). -/
theorem exp_mul_slabWeight_le_slabGauss [DecidableEq X] (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1)
    {θ : CubicalCell X ι (k + 1) → ℝ} {κ b : ℝ} (hb : 0 ≤ b) (hκb : κ + b ≤ 1 / 2) {v : X}
    {o' o H : ℤ} (hH : o' + h v = H) {A : Finset (CubicalCell X ι (k + 1))}
    (hA : A ⊆ slabWindowCells e hfin δ o H (k + 1))
    (hlow : ∀ c ∈ collarCells e hfin δ o (k + 1), κ + (if c ∈ A then b else 0) ≤ θ c)
    (hup : ∀ c ∈ collarCells e hfin δ o' (k + 1),
      κ + (if cellTranslate v c ∈ A then b else 0) ≤ 1 / 2 - θ c)
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    Real.exp (b * ∑ c ∈ A, slabField e hfin δ r D c ^ 2) * slabWeight e hfin δ r θ v o' D ≤
      slabGauss e hfin δ r κ v o' D := by
  classical
  have hχ : ∀ c, 0 ≤ (if c ∈ A then b else 0) := fun c ↦ by split_ifs <;> simp [hb]
  have hχb : ∀ c, (if c ∈ A then b else 0) ≤ b := fun c ↦ by split_ifs <;> simp [hb]
  have hsum : b * ∑ c ∈ A, slabField e hfin δ r D c ^ 2 =
      ∑ c ∈ slabWindowCells e hfin δ o H (k + 1),
        (if c ∈ A then b else 0) * slabField e hfin δ r D c ^ 2 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA, Finset.mul_sum]
  have hcov := sum_slabWindowCells_le (hfin := hfin) (o := o) hδ0 hδ hH
    (g := fun c ↦ (if c ∈ A then b else 0) * slabField e hfin δ r D c ^ 2)
    fun c ↦ mul_nonneg (hχ c) (sq_nonneg _)
  have key : ∀ E₁ E₂ E₃ P₁ P₂ P₃ Q₁ Q₂ Q₃ I : ℝ, E₁ * P₁ ≤ Q₁ → E₂ * P₂ ≤ Q₂ → E₃ * P₃ ≤ Q₃ →
      0 ≤ E₂ * P₂ → 0 ≤ E₃ * P₃ → 0 ≤ Q₁ → 0 ≤ Q₂ → 0 ≤ Q₃ → 0 ≤ I → I ≤ 1 →
      E₁ * E₂ * E₃ * (P₁ * P₂ * P₃ * I) ≤ Q₁ * Q₂ * Q₃ := by
    intro E₁ E₂ E₃ P₁ P₂ P₃ Q₁ Q₂ Q₃ I h1 h2 h3 h2' h3' hQ₁ hQ₂ hQ₃ hI0 hI1
    calc E₁ * E₂ * E₃ * (P₁ * P₂ * P₃ * I) = E₁ * P₁ * (E₂ * P₂) * (E₃ * P₃) * I := by ring
      _ ≤ Q₁ * Q₂ * Q₃ * 1 := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 h2' hQ₁) h3 h3'
          (mul_nonneg hQ₁ hQ₂)) hI1 hI0 (mul_nonneg (mul_nonneg hQ₁ hQ₂) hQ₃)
      _ = Q₁ * Q₂ * Q₃ := mul_one _
  have hcell : ∀ (χ y x : ℝ), χ * x ^ 2 + y ≤ -(κ * x ^ 2) →
      Real.exp (χ * x ^ 2) * Real.exp y ≤ Real.exp (-(κ * x ^ 2)) := fun χ y x hxy ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hxy
  have hpos : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (f : CubicalCell X ι n → ℝ),
      0 ≤ ∏ c ∈ S, Real.exp (f c) := fun S f ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hind0 : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (P : CubicalCell X ι n → Prop)
      [DecidablePred P], 0 ≤ (∏ Q ∈ S, if P Q then (1 : ℝ) else 0) := fun S P _ ↦
    Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hind1 : ∀ {n : ℕ} (S : Finset (CubicalCell X ι n)) (P : CubicalCell X ι n → Prop)
      [DecidablePred P], (∏ Q ∈ S, if P Q then (1 : ℝ) else 0) ≤ 1 := fun S P _ ↦ by
    rw [Finset.prod_boole]
    split_ifs <;> norm_num
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hsum ▸ hcov))
    (slabWeight_nonneg θ D)).trans ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum, Real.exp_sum, slabWeight,
    slabGauss]
  refine key _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ (mul_nonneg (hpos _ _) (hpos _ _))
    (mul_nonneg (hpos _ _) (hpos _ _)) (hpos _ _) (hpos _ _) (hpos _ _)
    (mul_nonneg (hind0 _ _) (hind0 _ _))
    ((mul_le_mul (hind1 _ _) (hind1 _ _) (hind0 _ _) zero_le_one).trans_eq (one_mul 1))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦ hcell _ _ _ ?_
    nlinarith [mul_nonneg (by linarith [hχb c] : (0 : ℝ) ≤ 1 / 2 - κ - (if c ∈ A then b else 0))
      (sq_nonneg (slabField e hfin δ r D c))]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c hc ↦ hcell _ _ _ ?_
    nlinarith [mul_nonneg (sub_nonneg.2 (hlow c hc)) (sq_nonneg (slabField e hfin δ r D c))]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c hc ↦ hcell _ _ _ ?_
    nlinarith [mul_nonneg (sub_nonneg.2 (hup c hc))
      (sq_nonneg (slabField e hfin δ r D (cellTranslate v c)))]

end Domination

/-! ### The Gaussians of the slabs along a chain -/

section Chain

/-- The collar Gaussian is measurable. -/
theorem measurable_collarGauss (κ : ℝ) (o : ℤ) :
    Measurable (collarGauss e hfin δ r κ : CollarCellVar e hfin δ ℝ ℤ k o → ℝ) := by
  refine measurable_from_prod_countable_left fun z ↦ Continuous.measurable ?_
  have hF (σ : CubicalCell X ι (k + 1)) : Continuous fun A : collarCells e hfin δ o k → ℝ ↦
      collarField e hfin δ r (A, z) σ := by
    simp only [collarField, coboundary_eq_sum_faces]
    exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((continuous_extendCells_apply _ _).sub (continuous_extendCells_apply _ _))).add
        continuous_const
  simp only [collarGauss]
  exact continuous_finsetProd _ fun c _ ↦ Real.continuous_exp.comp
    (continuous_const.mul ((hF c).pow 2)).neg

/-- The slab Gaussian is measurable. -/
theorem measurable_slabGauss (κ : ℝ) (v : X) (o' : ℤ) {o H : ℤ} :
    Measurable (slabGauss e hfin δ r κ v o' : SlabCellVar e hfin δ ℝ ℤ k o H → ℝ) := by
  refine measurable_from_prod_countable_left fun z ↦ Continuous.measurable ?_
  have hF := fun σ ↦ continuous_slabField (r := r) z σ
  simp only [slabGauss]
  exact ((continuous_finsetProd _ fun σ _ ↦ Real.continuous_exp.comp
    (continuous_const.mul ((hF σ).pow 2)).neg).mul (continuous_finsetProd _ fun c _ ↦
      Real.continuous_exp.comp (continuous_const.mul ((hF c).pow 2)).neg)).mul
    (continuous_finsetProd _ fun c _ ↦ Real.continuous_exp.comp
      (continuous_const.mul ((hF _).pow 2)).neg)

/-- **The interior integral of an assembled slab Gaussian** is at most the two collar Gaussians
times a constant. -/
theorem lintegral_slabGauss_slabAssemble_le (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (t : ℝ)
    (hδ0 : 0 ≤ δ) {v : X} {o o' H : ℤ} (hHv : H = h v + o') (hH : o + δ + δ < h v + o')
    (x : CollarCellVar e hfin δ ℝ ℤ k o) (x' : CollarCellVar e hfin δ ℝ ℤ k o') :
    ∫⁻ w, ENNReal.ofReal (slabGauss e hfin δ r κ v o' (slabAssemble e hfin δ v o o' H x w x'))
        ∂(interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) o H) ≤
      ENNReal.ofReal (collarGauss e hfin δ r κ x) * ENNReal.ofReal (collarGauss e hfin δ r κ x') *
        (ENNReal.ofReal r ^ Fintype.card (interiorCells e hfin δ o H k) *
          ENNReal.ofReal (gaussConst r κ) ^ Fintype.card (interiorCells e hfin δ o H (k + 1))) := by
  subst hHv
  simp_rw [slabGauss_slabAssemble κ hδ0 hH x _ x',
    ENNReal.ofReal_mul (mul_nonneg (collarGauss_nonneg κ x) (collarGauss_nonneg κ x')),
    ENNReal.ofReal_mul (collarGauss_nonneg κ x)]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  gcongr
  exact lintegral_interior_le hr hκ t hδ0 x x'

/-- **The product of the slab Gaussians along a chain is integrable** over the variables of the
collars and the interiors of the chain: the interiors integrate to constants
(`lintegral_slabGauss_slabAssemble_le`), and every collar appears in two slabs
(`lintegral_collarGauss_sq_le`). -/
theorem lintegral_prod_slabGauss_ne_top (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (t : ℝ)
    (hδ0 : 0 ≤ δ) {m : ℕ} (s : Fin (m + 1) → X) (o : Fin (m + 1) → ℤ) (ho : o (Fin.last m) = o 0)
    (hH : ∀ l : Fin m, o l.castSucc + δ + δ < h (s l.succ - s l.castSucc) + o l.succ) :
    ∫⁻ w, ∏ l : Fin m, ENNReal.ofReal (slabGauss e hfin δ r κ (s l.succ - s l.castSucc)
        (o (finRotate m l).castSucc) (slabAssemble e hfin δ (s l.succ - s l.castSucc)
          (o l.castSucc) (o (finRotate m l).castSucc) (h (s l.succ - s l.castSucc) + o l.succ)
          (w.1 l) (w.2 l) (w.1 (finRotate m l))))
      ∂((Measure.pi fun j : Fin m ↦
          collarMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) (o j.castSucc)).prod
        (Measure.pi fun l : Fin m ↦ interiorMeasure e hfin δ k (boxReal r t)
          (Measure.count : Measure ℤ) (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ))) ≠
      ⊤ := by
  set K : Fin m → ℝ≥0∞ := fun l ↦
    ENNReal.ofReal r ^ Fintype.card (interiorCells e hfin δ (o l.castSucc)
      (h (s l.succ - s l.castSucc) + o l.succ) k) *
    ENNReal.ofReal (gaussConst r κ) ^ Fintype.card (interiorCells e hfin δ (o l.castSucc)
      (h (s l.succ - s l.castSucc) + o l.succ) (k + 1))
  set a : (j : Fin m) → CollarCellVar e hfin δ ℝ ℤ k (o j.castSucc) → ℝ≥0∞ := fun j x ↦
    ENNReal.ofReal (collarGauss e hfin δ r κ x)
  have hv (l : Fin m) : h (s l.succ - s l.castSucc) + o l.succ =
      h (s l.succ - s l.castSucc) + o (finRotate m l).castSucc := by
    rw [apply_succ_eq_apply_castSucc_finRotate ho l]
  have hH' (l : Fin m) : o l.castSucc + δ + δ <
      h (s l.succ - s l.castSucc) + o (finRotate m l).castSucc := (hv l) ▸ hH l
  -- the interiors
  have hin (x : (j : Fin m) → CollarCellVar e hfin δ ℝ ℤ k (o j.castSucc)) :
      ∫⁻ y, ∏ l : Fin m, ENNReal.ofReal (slabGauss e hfin δ r κ (s l.succ - s l.castSucc)
          (o (finRotate m l).castSucc) (slabAssemble e hfin δ (s l.succ - s l.castSucc)
            (o l.castSucc) (o (finRotate m l).castSucc) (h (s l.succ - s l.castSucc) + o l.succ)
            (x l) (y l) (x (finRotate m l))))
        ∂(Measure.pi fun l : Fin m ↦ interiorMeasure e hfin δ k (boxReal r t)
          (Measure.count : Measure ℤ) (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ)) ≤
      (∏ l, K l) * ((∏ j, a j (x j)) * ∏ j, a j (x j)) := by
    rw [lintegral_pi_prod _ (g := fun l y ↦ ENNReal.ofReal (slabGauss e hfin δ r κ
      (s l.succ - s l.castSucc) (o (finRotate m l).castSucc) (slabAssemble e hfin δ
        (s l.succ - s l.castSucc) (o l.castSucc) (o (finRotate m l).castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ) (x l) y (x (finRotate m l)))))
      fun l ↦ ENNReal.measurable_ofReal.comp ((measurable_slabGauss κ _ _).comp
        ((measurable_slabAssemble _ _ _ _).comp
          ((measurable_const.prodMk measurable_id).prodMk measurable_const)))]
    calc ∏ l : Fin m, ∫⁻ y, ENNReal.ofReal (slabGauss e hfin δ r κ (s l.succ - s l.castSucc)
          (o (finRotate m l).castSucc) (slabAssemble e hfin δ (s l.succ - s l.castSucc)
            (o l.castSucc) (o (finRotate m l).castSucc) (h (s l.succ - s l.castSucc) + o l.succ)
            (x l) y (x (finRotate m l))))
          ∂(interiorMeasure e hfin δ k (boxReal r t) (Measure.count : Measure ℤ) (o l.castSucc)
            (h (s l.succ - s l.castSucc) + o l.succ))
        ≤ ∏ l : Fin m, a l (x l) * a (finRotate m l) (x (finRotate m l)) * K l :=
          Finset.prod_le_prod fun l _ ↦ lintegral_slabGauss_slabAssemble_le hr hκ t hδ0 (hv l)
            (hH' l) (x l) (x (finRotate m l))
      _ = (∏ l, K l) * ((∏ j, a j (x j)) * ∏ j, a j (x j)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Fintype.prod_equiv (finRotate m) (fun l ↦ a (finRotate m l) (x (finRotate m l)))
              (fun j ↦ a j (x j)) fun l ↦ rfl]
          ring
  refine ne_top_of_le_ne_top ?_ ((lintegral_prod_le _).trans (lintegral_mono hin))
  rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun l _ ↦ ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun l _ ↦ ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ?_
  simp_rw [← Finset.prod_mul_distrib]
  rw [lintegral_pi_prod _ (g := fun j z ↦ a j z * a j z)
    fun j ↦ (ENNReal.measurable_ofReal.comp (measurable_collarGauss κ _)).mul
      (ENNReal.measurable_ofReal.comp (measurable_collarGauss κ _))]
  exact ENNReal.prod_ne_top fun j _ ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    ((lintegral_congr fun z ↦ (sq (a j z)).symm).trans_le
      (lintegral_collarGauss_sq_le hr hκ t _))

end Chain

end AbelianGauge
