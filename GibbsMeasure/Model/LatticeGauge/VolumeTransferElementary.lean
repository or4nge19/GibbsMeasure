/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.VolumeTransferPlacement

/-!
# The elementary case of the volume transfer

At coarse bare spacing ([Y] Theorem 6.13 for `K < b⋆`, so `ε L^{b⋆} ≥ 1`) the volume transfer
needs none of Bałaban's outputs. The generating function `z ↦ Z(w_z) / Z(0)` is the Wilson
expectation of `e^{∑ᵢ zᵢ 𝒪(Fᵢ)}`, `𝒪(F) = ∑_p F(x_p) a_p`, and `|𝒪(F)| ≤ 2n ∑_p |F(x_p)|` since
`0 ≤ a_p ≤ 2n` (`n` the dimension of the representation, the unnormalised trace). A cube of side
`2R` contains the barycentres of at most `C(d+1, 2) (2R/ε + 1)^{d+1}` plaquettes (for each of the
`C(d+1, 2)` orientations the barycentres are a translate of `εℤ^{d+1}`), and the Cauchy estimate
for `log` on a weighted ball bounds the connected correlations on each torus by a constant free of
the volume and of the position.

* `card_filter_rectBarycentre_le`: the barycentres in a cube;
* `norm_torusPartition_le_exp_mul`: `|Z(w_z)| ≤ e^{∑ᵢ |zᵢ| 2n ∑_p |Fᵢ(x_p)|} Z(0)`;
* `norm_iteratedFDeriv_log_torusPartition_le`: the connected correlations on one torus;
* `norm_iteratedFDeriv_log_torusPartition_periodise_le`: for periodised sources in a ball, with a
  constant free of the torus and of the position of the ball;
* `norm_iteratedFDeriv_log_torusPartition_periodise_sub_le_of_spacing`: **[Y] Theorem 6.13 for
  `K < b⋆`**, (6.12) on any two tori with the constant `2 log 2 (2(e+1)n)ⁿ ∏ᵢ Bᵢ`,
  `Bᵢ = 2n C(d+1, 2) (2R L^b + 1)^{d+1} ‖Fᵢ‖_∞`. [Y] bounds the covariance (`n = 2`) by
  `2 ‖𝒪(F₁)‖_∞ ‖𝒪(F₂)‖_∞`; here the Cauchy constant replaces the `2`, for every `n`.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.4 (Theorem 6.13, the case `K < b⋆`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set

namespace LatticeGauge

variable {d : ℕ}

/-! ### Counting barycentres -/

open Classical in
/-- At most `2R/ε + 1` of the points `ε (k + c)`, `k ∈ ℕ`, lie within `R` of `y`. -/
theorem card_filter_abs_sub_le {ε : ℝ} (hε : 0 < ε) (c y : ℝ) {R : ℝ} (hR : 0 ≤ R) (M : ℕ) :
    (((Finset.range M).filter fun k : ℕ ↦ |ε * (k + c) - y| ≤ R).card : ℝ) ≤ 2 * R / ε + 1 := by
  set S := (Finset.range M).filter fun k : ℕ ↦ |ε * (k + c) - y| ≤ R
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  · have h0 := abs_le.1 (Finset.mem_filter.1 (S.min'_mem h)).2
    have h1 := abs_le.1 (Finset.mem_filter.1 (S.max'_mem h)).2
    have hsub : S ⊆ Finset.Icc (S.min' h) (S.max' h) := fun k hk ↦
      Finset.mem_Icc.2 ⟨S.min'_le k hk, S.le_max' k hk⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hle : S.min' h ≤ S.max' h := S.min'_le _ (S.max'_mem h)
    have hd : ((S.max' h : ℝ) - S.min' h) ≤ 2 * R / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [h0.1, h1.2]
    calc (S.card : ℝ) ≤ ((S.max' h + 1 - S.min' h : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (S.max' h : ℝ) - S.min' h + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      _ ≤ _ := by linarith

open Classical in
/-- **The barycentres in a cube**: at most `C(d+1, 2) (2R/ε + 1)^{d+1}` plaquettes of the cubic
torus `(ℤ/M)^{d+1}` of spacing `ε` have their barycentre within `R` of `y` in every coordinate. -/
theorem card_filter_rectBarycentre_le {M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (y : Fin (d + 1) → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1)) ↦
      ∀ μ, |rectBarycentre (𝔫 := fun _ ↦ M) ε p μ - y μ| ≤ R).card : ℝ) ≤
      (d + 1).choose 2 * (2 * R / ε + 1) ^ (d + 1) := by
  set S := Finset.univ.filter fun p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1)) ↦
    ∀ μ, |rectBarycentre (𝔫 := fun _ ↦ M) ε p μ - y μ| ≤ R
  set T : Finset (Fin (d + 1) × Fin (d + 1)) := Finset.univ.filter fun q ↦ q.1 < q.2
  have hT : T.card = (d + 1).choose 2 := by
    have := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin (d + 1))))
    rwa [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] at this
  have hmaps : (S : Set _).MapsTo
      (fun p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1)) ↦ (p.dir1, p.dir2)) T :=
    fun p _ ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, p.dir1_lt_dir2⟩
  have hfib : ∀ q ∈ T, ((S.filter fun p ↦ (p.dir1, p.dir2) = q).card : ℝ) ≤
      (2 * R / ε + 1) ^ (d + 1) := by
    intro q _
    set c : Fin (d + 1) → ℝ := fun μ ↦
      1 / 2 + ((if μ = q.1 then 1 / 2 else 0) + (if μ = q.2 then 1 / 2 else 0))
    set A : Fin (d + 1) → Finset ℕ := fun μ ↦
      (Finset.range M).filter fun k : ℕ ↦ |ε * (k + c μ) - y μ| ≤ R
    have hinj := Finset.card_le_card_of_injOn (fun p μ ↦ (p.site μ).val)
      (s := S.filter fun p ↦ (p.dir1, p.dir2) = q) (t := Fintype.piFinset A)
      (fun p hp ↦ by
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.1 hp
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro μ
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
        have hμ := (Finset.mem_filter.1 hpS).2 μ
        rw [rectBarycentre_cubic] at hμ
        have h1 : p.dir1 = q.1 := congrArg Prod.fst hpq
        have h2 : p.dir2 = q.2 := congrArg Prod.snd hpq
        rw [h1, h2] at hμ
        convert hμ using 3
        simp only [c]
        ring)
      (fun p hp p' hp' h ↦ by
        obtain ⟨-, hpq⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        obtain ⟨-, hpq'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp')
        have hs : p.site = p'.site := funext fun μ ↦ ZMod.val_injective _ (congrFun h μ)
        have h1 : p.dir1 = p'.dir1 :=
          (congrArg Prod.fst hpq).trans (congrArg Prod.fst hpq').symm
        have h2 : p.dir2 = p'.dir2 :=
          (congrArg Prod.snd hpq).trans (congrArg Prod.snd hpq').symm
        cases p
        cases p'
        simp only at hs h1 h2
        subst hs h1 h2
        rfl)
    rw [Fintype.card_piFinset] at hinj
    calc _ ≤ ((∏ μ, (A μ).card : ℕ) : ℝ) := by exact_mod_cast hinj
      _ = ∏ μ, ((A μ).card : ℝ) := by push_cast; rfl
      _ ≤ ∏ _μ : Fin (d + 1), (2 * R / ε + 1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun μ _ ↦
          card_filter_abs_sub_le hε _ _ hR M
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, ← hT]
  calc _ ≤ ∑ _q ∈ T, (2 * R / ε + 1) ^ (d + 1) := Finset.sum_le_sum hfib
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The bound on one torus -/

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ)
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν]

include hρ in
/-- **The generating function is dominated by the zero-source one**:
`|Z(w_z)| ≤ e^{∑ᵢ |zᵢ| 2n ∑_p |Fᵢ(x_p)|} Z(0)`, since `Z(w_z)/Z(0)` is the Wilson expectation of
`e^{∑ᵢ zᵢ 𝒪(Fᵢ)}` and `0 ≤ a_p ≤ 2n`. -/
theorem norm_torusPartition_le_exp_mul (ε : ℝ) (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    {n : ℕ} (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (z : Fin n → ℂ) :
    ‖torusPartition ρ β ε (sourceOf F z) ν 𝔫‖ ≤
      Real.exp (∑ i, ‖z i‖ * (2 * Fintype.card n' *
        ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), |F i (rectBarycentre ε p)|)) *
      (torusPartition ρ β ε 0 ν 𝔫).re := by
  set K := ∑ i, ‖z i‖ * (2 * Fintype.card n' *
    ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), |F i (rectBarycentre ε p)|)
  set c : ℝ := Real.exp (-β * Fintype.card n') ^
    Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)))
  have hc : 0 ≤ c := by positivity
  rw [torusPartition_eq_integral, torusPartition_zero (ρ := ρ) (β := β) (ν := ν) (𝔫 := 𝔫) ε,
    Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_torusWilsonWeight ρ β hρ ν 𝔫).const_mul _) (ae_of_all _ fun U ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (torusWilsonWeight_pos ρ β 𝔫 U)]
  refine mul_le_mul_of_nonneg_right ?_ (torusWilsonWeight_pos ρ β 𝔫 U).le
  rw [Complex.norm_exp, Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  simp only [plaquetteSource, sourceOf]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p, ‖(∑ i, z i * (F i (rectBarycentre ε p) : ℂ)) *
        (plaquetteEnergy ρ (plaquetteHolonomy (rectUnit 𝔫) U p) : ℂ)‖
      ≤ ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
          ∑ i, ‖z i‖ * (2 * Fintype.card n' * |F i (rectBarycentre ε p)|) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h := abs_plaquetteEnergy_le ρ (plaquetteHolonomy (rectUnit 𝔫) U p)
        have hs : ‖∑ i, z i * (F i (rectBarycentre ε p) : ℂ)‖ ≤
            ∑ i, ‖z i‖ * |F i (rectBarycentre ε p)| :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
        calc _ ≤ (∑ i, ‖z i‖ * |F i (rectBarycentre ε p)|) * (2 * Fintype.card n') :=
              mul_le_mul hs h (abs_nonneg _) (by positivity)
          _ = _ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = K := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]

include hρ in
/-- **The connected correlations on one torus** at any spacing: if `2n ∑_p |Fᵢ(x_p)| ≤ Bᵢ`,
`Bᵢ > 0`, then `‖∂_{z₁} ⋯ ∂_{zₙ} log Z(w_z)(0)‖ ≤ log 2 · (2 (e + 1) n)ⁿ ∏ᵢ Bᵢ`. -/
theorem norm_iteratedFDeriv_log_torusPartition_le (ε : ℝ) (𝔫 : Fin (d + 1) → ℕ)
    [∀ ν, NeZero (𝔫 ν)] {n : ℕ} (hn : n ≠ 0) (F : Fin n → (Fin (d + 1) → ℝ) → ℝ)
    {B : Fin n → ℝ} (hB : ∀ i, 0 < B i)
    (hFB : ∀ i, 2 * Fintype.card n' *
      ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), |F i (rectBarycentre ε p)| ≤ B i) :
    ‖iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf F z) ν 𝔫)) 0
        (fun l ↦ Pi.single l 1)‖ ≤
      Real.log 2 * (2 * (Real.exp 1 + 1) * n) ^ n * ∏ i, B i := by
  have hr := re_torusPartition_zero_pos ρ β hρ ν 𝔫 ε
  have hZ0 : torusPartition ρ β ε (sourceOf F 0) ν 𝔫 =
      ((torusPartition ρ β ε 0 ν 𝔫).re : ℂ) := by
    rw [sourceOf_zero, torusPartition_zero (ρ := ρ) (β := β) (ν := ν) (𝔫 := 𝔫) ε,
      Complex.ofReal_re]
  have h := norm_iteratedFDeriv_log_sub_le_of_counterterm hn hB one_pos
    (Z := fun z ↦ torusPartition ρ β ε (sourceOf F z) ν 𝔫) (𝓔 := fun _ ↦ 0)
    ((analyticOnNhd_torusPartition ρ β hρ ν 𝔫 ε F).mono (Set.subset_univ _))
    analyticOnNhd_const hr hZ0 rfl (Q := Real.exp 1) (fun z hz ↦ by
      rw [neg_zero, Complex.exp_zero, one_mul, hZ0, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]
      refine (norm_torusPartition_le_exp_mul ρ β hρ ν ε 𝔫 F z).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hr.le)
      rw [div_one] at hz
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hz.le
      rw [mul_comm (B i)]
      exact mul_le_mul_of_nonneg_left (hFB i) (norm_nonneg _))
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, _root_.zero_apply,
    sub_zero, mul_one] at h
  exact h

/-! ### Periodised sources in a ball -/

include hρ in
/-- **The connected correlations of periodised sources in a ball** on the cubic torus
`(ℤ/M)^{d+1}` of spacing `ε`, `d ≥ 1`: for `Fᵢ` vanishing off the closed ball of radius `R` about
`y`, `|Fᵢ| ≤ sᵢ`, and `2R + 2ε ≤ εM`, the mixed logarithmic derivative is at most
`log 2 · (2 (e + 1) n)ⁿ ∏ᵢ Bᵢ`, `Bᵢ = 2n C(d+1, 2) (2R/ε + 1)^{d+1} sᵢ`, free of `M` and `y`. -/
theorem norm_iteratedFDeriv_log_torusPartition_periodise_le [Nonempty n'] (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} [NeZero M] {n : ℕ} (hn : n ≠ 0)
    {F : Fin n → (Fin (d + 1) → ℝ) → ℝ} {y : Fin (d + 1) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hRM : 2 * R + 2 * ε ≤ ε * M)
    (hFy : ∀ i x, F i x ≠ 0 → dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≤ R)
    {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (hFs : ∀ i x, |F i x| ≤ s i) :
    ‖iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε
        (sourceOf (fun i ↦ periodise (ε * M) (F i)) z) ν (fun _ ↦ M))) 0
        (fun l ↦ Pi.single l 1)‖ ≤
      Real.log 2 * (2 * (Real.exp 1 + 1) * n) ^ n *
        ∏ i, (2 * Fintype.card n' * ((d + 1).choose 2 * (2 * R / ε + 1) ^ (d + 1)) * s i) := by
  set k := centreShift ε (ε * M) y
  set Fc : Fin n → (Fin (d + 1) → ℝ) → ℝ := fun i x ↦ F i fun μ ↦ x μ + ε * k μ
  -- the placed sources lie within `R` of `y - ε k`, in the open box `(0, ε M)^{d+1}`
  have hcoord : ∀ i x, Fc i x ≠ 0 → ∀ μ, |x μ - (y μ - ε * k μ)| ≤ R := fun i x hx μ ↦ by
    have h := (PiLp.dist_apply_le _ _ μ).trans (hFy i _ hx)
    rw [Real.dist_eq] at h
    convert h using 2
    ring
  have hsupp : ∀ i x, Fc i x ≠ 0 → ∀ μ, 0 < x μ ∧ x μ < ε * M := fun i x hx μ ↦
    (centreShift_mem (y := y) (R := R) (D := ε / 4) hε (by positivity) (by linarith)
      (fun ν ↦ by
        have h := hcoord i x hx ν
        convert h using 2
        ring) μ).1
  have heq : (fun z ↦ Complex.log (torusPartition ρ β ε
      (sourceOf (fun i ↦ periodise (ε * M) (F i)) z) ν (fun _ ↦ M))) =
      fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf Fc z) ν (fun _ ↦ M)) := by
    funext z
    rw [torusPartition_periodise_eq ρ β ε ν hε.le F Fc k (fun _ _ ↦ rfl) hsupp z]
  rw [heq]
  have hcard : (0 : ℝ) < Fintype.card n' := by exact_mod_cast Fintype.card_pos
  have hch : (0 : ℝ) < (d + 1).choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  refine norm_iteratedFDeriv_log_torusPartition_le ρ β hρ ν ε (fun _ ↦ M) hn Fc
    (fun i ↦ mul_pos (mul_pos (mul_pos two_pos hcard) (mul_pos hch (by positivity))) (hs i))
    fun i ↦ ?_
  classical
  set S := Finset.univ.filter fun p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1)) ↦
    ∀ μ, |rectBarycentre (𝔫 := fun _ ↦ M) ε p μ - (y μ - ε * k μ)| ≤ R
  have hsum : ∑ p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1)),
      |Fc i (rectBarycentre ε p)| ≤ S.card * s i := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ ?_]
    · calc _ ≤ ∑ _p ∈ S, s i := Finset.sum_le_sum fun p _ ↦ hFs i _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · by_contra h
      exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hcoord i _ fun h' ↦ h (by rw [h', abs_zero])⟩)
  have hS := card_filter_rectBarycentre_le (M := M) hε (fun μ ↦ y μ - ε * k μ) hR
  calc 2 * (Fintype.card n' : ℝ) * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1)),
        |Fc i (rectBarycentre ε p)| ≤ 2 * Fintype.card n' * (S.card * s i) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 * Fintype.card n' * (((d + 1).choose 2 * (2 * R / ε + 1) ^ (d + 1)) * s i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (hs i).le) (by positivity)
    _ = _ := by ring

include hρ in
/-- **[Y] Theorem 6.13 in the elementary case `K < b⋆`**: at bare spacing `ε` with
`ε L^b ≥ 1` (`ε = L^{-K} > L^{-b⋆}`), for sources `Fᵢ` vanishing off one closed ball of radius
`R`, `|Fᵢ| ≤ sᵢ`, periodised to any two cubic tori `(ℤ/M₁)^{d+1}`, `(ℤ/M₂)^{d+1}` with
`2R + 2ε ≤ ε Mⱼ`, the connected correlations differ by at most `2 log 2 (2 (e + 1) n)ⁿ ∏ᵢ Bᵢ`,
`Bᵢ = 2n C(d+1, 2) (2R L^b + 1)^{d+1} sᵢ`: a constant free of the tori, of the position of the
ball and of `K`, with none of Bałaban's outputs. -/
theorem norm_iteratedFDeriv_log_torusPartition_periodise_sub_le_of_spacing [Nonempty n']
    (hd : 1 ≤ d) {ε L : ℝ} (hε : 0 < ε) {b : ℕ} (hεb : 1 ≤ ε * L ^ b) {M₁ M₂ : ℕ} [NeZero M₁]
    [NeZero M₂] {n : ℕ} (hn : n ≠ 0) {F : Fin n → (Fin (d + 1) → ℝ) → ℝ} {y : Fin (d + 1) → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hM₁ : 2 * R + 2 * ε ≤ ε * M₁) (hM₂ : 2 * R + 2 * ε ≤ ε * M₂)
    (hFy : ∀ i x, F i x ≠ 0 → dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≤ R)
    {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (hFs : ∀ i x, |F i x| ≤ s i) :
    ‖iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε
          (sourceOf (fun i ↦ periodise (ε * M₁) (F i)) z) ν (fun _ ↦ M₁))) 0
          (fun l ↦ Pi.single l 1) -
        iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε
          (sourceOf (fun i ↦ periodise (ε * M₂) (F i)) z) ν (fun _ ↦ M₂))) 0
          (fun l ↦ Pi.single l 1)‖ ≤
      2 * (Real.log 2 * (2 * (Real.exp 1 + 1) * n) ^ n *
        ∏ i, (2 * Fintype.card n' * ((d + 1).choose 2 * (2 * R * L ^ b + 1) ^ (d + 1)) * s i)) := by
  have hRε : 2 * R / ε ≤ 2 * R * L ^ b := by
    rw [div_le_iff₀ hε]
    nlinarith
  have hmono : ∏ i, (2 * Fintype.card n' * ((d + 1).choose 2 * (2 * R / ε + 1) ^ (d + 1)) * s i) ≤
      ∏ i, (2 * Fintype.card n' * ((d + 1).choose 2 * (2 * R * L ^ b + 1) ^ (d + 1)) * s i) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by have := (hs i).le; positivity) fun i _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)) (by positivity))
        (hs i).le
  have h₁ := norm_iteratedFDeriv_log_torusPartition_periodise_le ρ β hρ ν hd hε hn hR hM₁ hFy hs
    hFs
  have h₂ := norm_iteratedFDeriv_log_torusPartition_periodise_le ρ β hρ ν hd hε hn hR hM₂ hFy hs
    hFs
  have hc : 0 ≤ Real.log 2 * (2 * (Real.exp 1 + 1) * n) ^ n := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  refine (norm_sub_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hmono hc]

end LatticeGauge
