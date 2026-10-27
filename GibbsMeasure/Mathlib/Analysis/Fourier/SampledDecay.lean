/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.SingularDecay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Matrix.Mul

/-!
# Fourier sums of sampled functions decay uniformly in the mesh

For `v : (ι → ℝ) → ℂ`, `ι` finite, sampled on the translate `θ + ηℤ^ι` of the lattice of mesh
`η > 0`, the **sampled Fourier sum** is

  `S(K) = η^{|ι|} ∑_{y ∈ θ + ηℤ^ι} v(y) e^{-i K·y}` (`sampledFourier`).

If `v` is supported in a box of sides at most `ℓ` and `0 < η ≤ 1`, then on the dual cell
`|η K_μ| ≤ π` it decays like the Fourier transform of `v`, uniformly in `η`:

  `|S(K)| ≤ π^j (ℓ + j + 1)^{|ι|} A (1 + ‖K‖)^{-j}`, `‖K‖` the sup norm,

* when `|v| ≤ A` and the `j`-th forward differences along `η e_μ` are at most `A ηʲ`
  (`norm_sampledFourier_le_of_fwdDiff`);
* in particular when `v` is `C^j` with `|v| ≤ A` and `‖D^j v‖ ≤ A`
  (`norm_sampledFourier_le`), by `norm_fwdDiff_iter_le`.

The proof is a discrete integration by parts. The forward difference along `η e_μ` multiplies
the sum by `e^{iηK_μ} - 1` (`sampledFourier_fwdDiff`, `sampledFourier_fwdDiff_iter`), of modulus
at least `(2/π) η |K_μ|` on the dual cell (`two_div_pi_mul_abs_le_norm_exp_mul_I_sub_one`,
Jordan's inequality), and enlarges the support by `η` in the direction `μ`
(`support_fwdDiff_subset`). The number of lattice points in a box `[a, b]`, times `η^{|ι|}`, is at
most `∏_μ (b_μ - a_μ + η)` (`pow_mul_card_sampledBox_le`), which bounds the sum trivially
(`norm_sampledFourier_le_prod`). For `‖K‖ > 1` take `μ` with `|K_μ| = ‖K‖`.

For differences of differences: forward differences commute (`fwdDiff_fwdDiff_iter_comm`), and
`‖Δ_u Δ_v^k f‖ ≤ M ‖u‖ ‖v‖^k` when `‖D^{k+1} f‖ ≤ M` (`norm_fwdDiff_fwdDiff_iter_le`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §5.3, eq:response-midpoint-decay: the same integration by parts in
  three dimensions with the backward difference and the Euclidean norm of `K`, with the constant
  `12^j (ℓ + j + 1)^3`.
-/

@[expose] public section

noncomputable section

open Finset Function fwdDiff

variable {ι : Type*}

/-! ### The sampled sum -/

/-- **The point `θ + η z`** of the translated lattice `θ + ηℤ^ι`. -/
def sampledPoint (θ : ι → ℝ) (η : ℝ) (z : ι → ℤ) : ι → ℝ :=
  θ + η • fun μ ↦ (z μ : ℝ)

theorem sampledPoint_apply (θ : ι → ℝ) (η : ℝ) (z : ι → ℤ) (μ : ι) :
    sampledPoint θ η z μ = θ μ + η * z μ := rfl

theorem sampledPoint_add_single [DecidableEq ι] (θ : ι → ℝ) (η : ℝ) (z : ι → ℤ) (μ : ι) :
    sampledPoint θ η (z + Pi.single μ 1) = sampledPoint θ η z + η • Pi.single μ 1 := by
  ext ν
  simp only [sampledPoint_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

variable [Fintype ι]

/-- **The sampled Fourier sum** `η^{|ι|} ∑_{y ∈ θ + ηℤ^ι} v(y) e^{-i K·y}`. -/
def sampledFourier (η : ℝ) (θ K : ι → ℝ) (v : (ι → ℝ) → ℂ) : ℂ :=
  ((η ^ Fintype.card ι : ℝ) : ℂ) * ∑' z : ι → ℤ,
    v (sampledPoint θ η z) * Complex.exp (-((K ⬝ᵥ sampledPoint θ η z : ℝ) : ℂ) * Complex.I)

/-! ### Lattice points in a box -/

variable [DecidableEq ι]

/-- The lattice points `z` with `θ + η z` in the box `[a, b] = ∏_μ [a_μ, b_μ]`. -/
def sampledBox (θ : ι → ℝ) (η : ℝ) (a b : ι → ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun μ ↦ Icc ⌈(a μ - θ μ) / η⌉ ⌊(b μ - θ μ) / η⌋

theorem mem_sampledBox {θ : ι → ℝ} {η : ℝ} (hη : 0 < η) {a b : ι → ℝ} {z : ι → ℤ}
    (hz : sampledPoint θ η z ∈ Set.Icc a b) : z ∈ sampledBox θ η a b := by
  refine Fintype.mem_piFinset.2 fun μ ↦ mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
  · rw [div_le_iff₀ hη]
    have := hz.1 μ
    rw [sampledPoint_apply] at this
    linarith
  · rw [le_div_iff₀ hη]
    have := hz.2 μ
    rw [sampledPoint_apply] at this
    linarith

/-- **Counting lattice points in a box**: `η^{|ι|} #{z : θ + ηz ∈ [a, b]} ≤ ∏_μ (b_μ - a_μ + η)`
for `a ≤ b`. -/
theorem pow_mul_card_sampledBox_le (θ : ι → ℝ) {η : ℝ} (hη : 0 < η) {a b : ι → ℝ}
    (hab : a ≤ b) :
    η ^ Fintype.card ι * (#(sampledBox θ η a b) : ℝ) ≤ ∏ μ, (b μ - a μ + η) := by
  have h1 (μ : ι) : η * ((#(Icc ⌈(a μ - θ μ) / η⌉ ⌊(b μ - θ μ) / η⌋) : ℕ) : ℝ) ≤
      b μ - a μ + η := by
    rw [Int.card_Icc]
    set s := (a μ - θ μ) / η
    set t := (b μ - θ μ) / η
    have hk : (((⌊t⌋ + 1 - ⌈s⌉).toNat : ℕ) : ℝ) ≤ (b μ - a μ) / η + 1 := by
      have hba : 0 ≤ (b μ - a μ) / η := div_nonneg (sub_nonneg.2 (hab μ)) hη.le
      rcases le_or_gt (⌊t⌋ + 1 - ⌈s⌉) 0 with h | h
      · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
        positivity
      · rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
        push_cast
        have h1 := Int.floor_le t
        have h2 := Int.le_ceil s
        have h3 : t - s = (b μ - a μ) / η := by simp only [s, t]; field_simp; ring
        linarith
    calc η * (((⌊t⌋ + 1 - ⌈s⌉).toNat : ℕ) : ℝ) ≤ η * ((b μ - a μ) / η + 1) :=
          mul_le_mul_of_nonneg_left hk hη.le
      _ = b μ - a μ + η := by field_simp
  rw [sampledBox, Fintype.card_piFinset, Nat.cast_prod, ← card_univ, ← prod_const,
    ← prod_mul_distrib]
  exact prod_le_prod₀ (fun μ _ ↦ by positivity) fun μ _ ↦ h1 μ

/-! ### Functions supported in a box -/

variable {η : ℝ} {θ K : ι → ℝ}

theorem eq_zero_of_notMem_sampledBox (hη : 0 < η) {a b : ι → ℝ} {v : (ι → ℝ) → ℂ}
    (hv : support v ⊆ Set.Icc a b) (g : (ι → ℤ) → ℂ) :
    ∀ z ∉ sampledBox θ η a b, v (sampledPoint θ η z) * g z = 0 := by
  intro z hz
  by_contra h
  exact hz (mem_sampledBox hη (hv (left_ne_zero_of_mul h)))

omit [Fintype ι] [DecidableEq ι] in
theorem summable_mul_of_support_subset_Icc [Finite ι] (hη : 0 < η) {a b : ι → ℝ}
    {v : (ι → ℝ) → ℂ} (hv : support v ⊆ Set.Icc a b) (g : (ι → ℤ) → ℂ) :
    Summable fun z ↦ v (sampledPoint θ η z) * g z := by
  classical
  have := Fintype.ofFinite ι
  exact summable_of_ne_finset_zero (eq_zero_of_notMem_sampledBox hη hv g)

omit [DecidableEq ι] in
/-- **The trivial bound**: `|S(K)| ≤ ∏_μ (b_μ - a_μ + η) A` for `|v| ≤ A` supported in
`[a, b]`. -/
theorem norm_sampledFourier_le_prod (hη : 0 < η) {a b : ι → ℝ} (hab : a ≤ b)
    {v : (ι → ℝ) → ℂ} (hv : support v ⊆ Set.Icc a b) {A : ℝ} (hA : ∀ y, ‖v y‖ ≤ A) :
    ‖sampledFourier η θ K v‖ ≤ (∏ μ, (b μ - a μ + η)) * A := by
  classical
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  rw [sampledFourier, tsum_eq_sum (eq_zero_of_notMem_sampledBox hη hv _), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc η ^ Fintype.card ι * ‖∑ z ∈ sampledBox θ η a b, v (sampledPoint θ η z) *
        Complex.exp (-((K ⬝ᵥ sampledPoint θ η z : ℝ) : ℂ) * Complex.I)‖
      ≤ η ^ Fintype.card ι * ∑ _z ∈ sampledBox θ η a b, A := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (sum_le_sum fun z _ ↦ ?_)) (by positivity)
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hA _
    _ = η ^ Fintype.card ι * (#(sampledBox θ η a b) : ℝ) * A := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (∏ μ, (b μ - a μ + η)) * A :=
        mul_le_mul_of_nonneg_right (pow_mul_card_sampledBox_le θ hη hab) hA0

/-! ### Summation by parts -/

omit [Fintype ι] [DecidableEq ι] in
/-- A forward difference along `h ≥ 0` enlarges the support box by `h` downwards. -/
theorem support_fwdDiff_subset {a b h : ι → ℝ} (hh : 0 ≤ h) {v : (ι → ℝ) → ℂ}
    (hv : support v ⊆ Set.Icc a b) : support (Δ_[h] v) ⊆ Set.Icc (a - h) b := by
  intro y hy
  simp only [mem_support, fwdDiff] at hy
  rcases ne_or_eq (v y) 0 with h0 | h0
  · obtain ⟨h1, h2⟩ := hv h0
    refine ⟨fun μ ↦ ?_, h2⟩
    have h3 := h1 μ
    have h4 := hh μ
    simp only [Pi.sub_apply, Pi.zero_apply] at h3 h4 ⊢
    linarith
  · have h0' : v (y + h) ≠ 0 := fun h' ↦ hy (by rw [h', h0, sub_zero])
    obtain ⟨h1, h2⟩ := hv h0'
    refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
    · have h3 := h1 μ
      simp only [Pi.sub_apply, Pi.add_apply] at h3 ⊢
      linarith
    · have h3 := h2 μ
      have h4 := hh μ
      simp only [Pi.add_apply, Pi.zero_apply] at h3 h4
      linarith

omit [Fintype ι] [DecidableEq ι] in
theorem support_fwdDiff_iter_subset {a b h : ι → ℝ} (hh : 0 ≤ h) {v : (ι → ℝ) → ℂ}
    (hv : support v ⊆ Set.Icc a b) (k : ℕ) :
    support (Δ_[h]^[k] v) ⊆ Set.Icc (a - k • h) b := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [iterate_succ_apply', succ_nsmul, ← sub_sub]
    exact support_fwdDiff_subset hh ih

/-- **Summation by parts**: the forward difference along `η e_μ` multiplies the sampled Fourier
sum by `e^{iηK_μ} - 1`. -/
theorem sampledFourier_fwdDiff (hη : 0 < η) {a b : ι → ℝ} {v : (ι → ℝ) → ℂ}
    (hv : support v ⊆ Set.Icc a b) (μ : ι) :
    sampledFourier η θ K (Δ_[η • Pi.single μ 1] v) =
      (Complex.exp ((η * K μ : ℝ) * Complex.I) - 1) * sampledFourier η θ K v := by
  set h : ι → ℝ := η • Pi.single μ 1
  set e : (ι → ℤ) → ℂ := fun z ↦
    Complex.exp (-((K ⬝ᵥ sampledPoint θ η z : ℝ) : ℂ) * Complex.I)
  set E := Complex.exp ((η * K μ : ℝ) * Complex.I)
  have hv' : support (fun y ↦ v (y + h)) ⊆ Set.Icc (a - h) (b - h) := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := hv hy
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
    · have h3 := h1 ν
      simp only [Pi.sub_apply, Pi.add_apply] at h3 ⊢
      linarith
    · have h3 := h2 ν
      simp only [Pi.sub_apply, Pi.add_apply] at h3 ⊢
      linarith
  have hs1 : Summable fun z ↦ v (sampledPoint θ η z + h) * e z :=
    summable_mul_of_support_subset_Icc hη (v := fun y ↦ v (y + h)) hv' e
  have hs2 : Summable fun z ↦ v (sampledPoint θ η z) * e z :=
    summable_mul_of_support_subset_Icc hη hv e
  -- reindexing `z ↦ z + e_μ`
  have hshift :
      ∑' z, v (sampledPoint θ η z + h) * e z = E * ∑' z, v (sampledPoint θ η z) * e z := by
    rw [← tsum_mul_left, ← (Equiv.addRight (Pi.single μ (1 : ℤ))).tsum_eq
      (fun z ↦ E * (v (sampledPoint θ η z) * e z))]
    refine tsum_congr fun z ↦ ?_
    simp only [Equiv.coe_addRight, sampledPoint_add_single, e, E, h]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    push_cast
    ring
  simp only [sampledFourier, fwdDiff, sub_mul]
  rw [hs1.tsum_sub hs2, hshift]
  ring

/-- **Iterated summation by parts**: `S_{Δ^k v}(K) = (e^{iηK_μ} - 1)^k S_v(K)`. -/
theorem sampledFourier_fwdDiff_iter (hη : 0 < η) {a b : ι → ℝ} {v : (ι → ℝ) → ℂ}
    (hv : support v ⊆ Set.Icc a b) (μ : ι) (k : ℕ) :
    sampledFourier η θ K (Δ_[η • Pi.single μ 1]^[k] v) =
      (Complex.exp ((η * K μ : ℝ) * Complex.I) - 1) ^ k * sampledFourier η θ K v := by
  have hh : (0 : ι → ℝ) ≤ η • Pi.single μ 1 := fun ν ↦ by
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', sampledFourier_fwdDiff hη (support_fwdDiff_iter_subset hh hv k) μ,
      ih, pow_succ]
    ring

/-- **Jordan's inequality for a phase**: `(2/π)|t| ≤ |e^{it} - 1|` for `|t| ≤ π`. -/
theorem two_div_pi_mul_abs_le_norm_exp_mul_I_sub_one {t : ℝ} (ht : |t| ≤ Real.pi) :
    2 / Real.pi * |t| ≤ ‖Complex.exp (t * Complex.I) - 1‖ := by
  rw [mul_comm (t : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have ht2 : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]
    linarith
  have h := Real.mul_le_sin (abs_nonneg (t / 2)) ht2
  have hs : |Real.sin (t / 2)| = Real.sin |t / 2| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (ht2.trans (by linarith [Real.pi_pos]))
  rw [hs]
  rw [abs_div, abs_two] at h ⊢
  have hpi := Real.pi_pos
  calc 2 / Real.pi * |t| = 2 * (2 / Real.pi * (|t| / 2)) := by ring
    _ ≤ 2 * Real.sin (|t| / 2) := by gcongr

/-! ### Mixed differences -/

section Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Forward differences along two steps commute. -/
theorem fwdDiff_fwdDiff_comm {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (u v : M)
    (f : M → G) : Δ_[u] (Δ_[v] f) = Δ_[v] (Δ_[u] f) := by
  funext x
  simp only [fwdDiff, add_right_comm x u v]
  abel

theorem fwdDiff_fwdDiff_iter_comm {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (u v : M)
    (f : M → G) (k : ℕ) : Δ_[u] (Δ_[v]^[k] f) = Δ_[v]^[k] (Δ_[u] f) :=
  Function.Commute.iterate_right (f := fwdDiff u) (g := fwdDiff v)
    (fun f ↦ fwdDiff_fwdDiff_comm u v f) k f

/-- **A mixed difference is bounded by the next derivative**: if `f` is `C^{k+1}` with
`‖D^{k+1} f‖ ≤ M`, then `‖Δ_u Δ_v^k f(x)‖ ≤ M ‖u‖ ‖v‖^k`. -/
theorem norm_fwdDiff_fwdDiff_iter_le {f : E → F} {k : ℕ} (hf : ContDiff ℝ (k + 1) f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ M) (u v x : E) :
    ‖Δ_[u] (Δ_[v]^[k] f) x‖ ≤ M * ‖u‖ * ‖v‖ ^ k := by
  have hk : ContDiff ℝ k f := hf.of_succ
  have hsh : ContDiff ℝ k fun z ↦ f (z + u) := hk.comp (contDiff_id.add contDiff_const)
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hD (y : E) : ‖iteratedFDeriv ℝ k (Δ_[u] f) y‖ ≤ M * ‖u‖ := by
    have e : iteratedFDeriv ℝ k (Δ_[u] f) y =
        iteratedFDeriv ℝ k f (y + u) - iteratedFDeriv ℝ k f y := by
      rw [show Δ_[u] f = (fun z ↦ f (z + u)) - f from rfl,
        iteratedFDeriv_sub_apply hsh.contDiffAt hk.contDiffAt, iteratedFDeriv_comp_add_right]
    rw [e]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (fun z _ ↦ hdiff z) (fun z _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM z)
      convex_univ (Set.mem_univ y) (Set.mem_univ (y + u))
    rwa [add_sub_cancel_left] at h
  rw [fwdDiff_fwdDiff_iter_comm]
  have h := norm_fwdDiff_iter_le (U := Set.univ) isOpen_univ (hk.comp (contDiff_id.add
    contDiff_const) |>.sub hk).contDiffOn (x := x) (v := v) (M := M * ‖u‖)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ hD _)
  exact h

end Mixed

/-! ### Decay -/

/-- **The sampled Fourier sum decays uniformly in the mesh**, finite-difference form: for `v`
supported in a box `[a, b]` of sides at most `ℓ`, with `|v| ≤ A` and `|Δ^j_{η e_μ} v| ≤ A ηʲ`
for every `μ`, and `0 < η ≤ 1`, on the dual cell `|η K_μ| ≤ π`,
`|S(K)| ≤ π^j (ℓ + j + 1)^{|ι|} A (1 + ‖K‖)^{-j}`. -/
theorem norm_sampledFourier_le_of_fwdDiff {j : ℕ} {v : (ι → ℝ) → ℂ} {a b : ι → ℝ}
    (hab : a ≤ b) {ℓ : ℝ} (hℓ : ∀ μ, b μ - a μ ≤ ℓ) (hsupp : support v ⊆ Set.Icc a b) {A : ℝ}
    (hA : ∀ y, ‖v y‖ ≤ A) (hAj : ∀ μ y, ‖(Δ_[η • Pi.single μ 1]^[j] v) y‖ ≤ A * η ^ j)
    (hη : 0 < η) (hη1 : η ≤ 1) (hK : ∀ μ, |η * K μ| ≤ Real.pi) :
    ‖sampledFourier η θ K v‖ ≤
      Real.pi ^ j * (ℓ + j + 1) ^ Fintype.card ι * A * ((1 + ‖K‖) ^ j)⁻¹ := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hpi := Real.pi_pos
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hside (μ : ι) : 0 ≤ b μ - a μ := sub_nonneg.2 (hab μ)
  have hℓ1 : 0 ≤ (ℓ + j + 1) ^ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Fintype.card_eq_zero]
    · obtain ⟨μ⟩ := hι
      exact pow_nonneg (by linarith [hℓ μ, hside μ]) _
  rcases le_or_gt ‖K‖ 1 with hK1 | hK1
  · -- small momenta: the trivial bound
    refine (norm_sampledFourier_le_prod hη hab hsupp hA).trans ?_
    have h1 : ∏ μ, (b μ - a μ + η) ≤ (ℓ + j + 1) ^ Fintype.card ι := by
      rw [← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun μ _ ↦ by linarith [hside μ]) fun μ _ ↦ by linarith [hℓ μ]
    have h2 : (1 : ℝ) ≤ Real.pi ^ j * ((1 + ‖K‖) ^ j)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.two_le_pi]) j
    calc (∏ μ, (b μ - a μ + η)) * A ≤ (ℓ + j + 1) ^ Fintype.card ι * A :=
          mul_le_mul_of_nonneg_right h1 hA0
      _ ≤ (ℓ + j + 1) ^ Fintype.card ι * A * (Real.pi ^ j * ((1 + ‖K‖) ^ j)⁻¹) :=
          le_mul_of_one_le_right (mul_nonneg hℓ1 hA0) h2
      _ = _ := by ring
  -- large momenta: a coordinate attaining the sup norm
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, univ_eq_empty_iff] at h
    rw [Subsingleton.elim K 0, norm_zero] at hK1
    linarith
  obtain ⟨μ, -, hμ⟩ := exists_max_image univ (fun ν ↦ |K ν|) hne
  have hKμ : ‖K‖ ≤ |K μ| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun ν ↦ by
    rw [Real.norm_eq_abs]; exact hμ ν (mem_univ ν)
  set h : ι → ℝ := η • Pi.single μ 1
  have hh : (0 : ι → ℝ) ≤ h := fun ν ↦ by
    simp only [h, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> linarith
  -- the `j`-th difference: support, size and sum
  have hsuppj := support_fwdDiff_iter_subset hh hsupp j
  have habj : a - j • h ≤ b := fun ν ↦ by
    have h4 := hh ν
    simp only [Pi.sub_apply, Pi.zero_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h4 ⊢
    nlinarith [hab ν]
  have hS := norm_sampledFourier_le_prod (θ := θ) (K := K) hη habj hsuppj (hAj μ)
  rw [sampledFourier_fwdDiff_iter hη hsupp μ j, norm_mul, norm_pow] at hS
  have hprod : ∏ ν, (b ν - (a - j • h) ν + η) ≤ (ℓ + j + 1) ^ Fintype.card ι := by
    rw [← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun ν _ ↦ by linarith [habj ν]) fun ν _ ↦ ?_
    have hjη : (j : ℝ) * η ≤ j := mul_le_of_le_one_right hj0 hη1
    simp only [h, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Pi.single_apply,
      Pi.mul_apply, Pi.natCast_apply]
    split_ifs <;> nlinarith [hℓ ν]
  -- the phase factor: `|e^{iηK_μ} - 1| ≥ (2/π) η |K_μ| ≥ η (1 + ‖K‖) / π`
  have hphase : η * (1 + ‖K‖) / Real.pi ≤ ‖Complex.exp ((η * K μ : ℝ) * Complex.I) - 1‖ := by
    refine le_trans ?_ (two_div_pi_mul_abs_le_norm_exp_mul_I_sub_one (hK μ))
    rw [abs_mul, abs_of_pos hη, div_le_iff₀ hpi]
    have : 2 / Real.pi * (η * |K μ|) * Real.pi = 2 * η * |K μ| := by field_simp
    rw [this]
    nlinarith
  have hq0 : 0 < η * (1 + ‖K‖) / Real.pi := by positivity
  have hfin : (η * (1 + ‖K‖) / Real.pi) ^ j * ‖sampledFourier η θ K v‖ ≤
      (ℓ + j + 1) ^ Fintype.card ι * A * η ^ j :=
    calc (η * (1 + ‖K‖) / Real.pi) ^ j * ‖sampledFourier η θ K v‖
        ≤ ‖Complex.exp ((η * K μ : ℝ) * Complex.I) - 1‖ ^ j * ‖sampledFourier η θ K v‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0.le hphase j) (norm_nonneg _)
      _ ≤ (∏ ν, (b ν - (a - j • h) ν + η)) * (A * η ^ j) := hS
      _ ≤ (ℓ + j + 1) ^ Fintype.card ι * (A * η ^ j) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (ℓ + j + 1) ^ Fintype.card ι * A * η ^ j := by ring
  rw [div_pow, mul_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hfin
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hηj : 0 < η ^ j := by positivity
  have key : η ^ j * (‖sampledFourier η θ K v‖ * (1 + ‖K‖) ^ j) ≤
      η ^ j * (Real.pi ^ j * (ℓ + j + 1) ^ Fintype.card ι * A) := by
    calc η ^ j * (‖sampledFourier η θ K v‖ * (1 + ‖K‖) ^ j)
        = η ^ j * (1 + ‖K‖) ^ j * ‖sampledFourier η θ K v‖ := by ring
      _ ≤ (ℓ + j + 1) ^ Fintype.card ι * A * η ^ j * Real.pi ^ j := hfin
      _ = η ^ j * (Real.pi ^ j * (ℓ + j + 1) ^ Fintype.card ι * A) := by ring
  exact le_of_mul_le_mul_left key hηj

omit [DecidableEq ι] in
/-- **The sampled Fourier sum decays uniformly in the mesh** ([PR1] eq:response-midpoint-decay):
for `v` of class `C^j` supported in a box `[a, b]` of sides at most `ℓ`, with `|v| ≤ A` and
`‖D^j v‖ ≤ A`, and `0 < η ≤ 1`, on the dual cell `|η K_μ| ≤ π`,
`|S(K)| ≤ π^j (ℓ + j + 1)^{|ι|} A (1 + ‖K‖)^{-j}`. -/
theorem norm_sampledFourier_le {j : ℕ} {v : (ι → ℝ) → ℂ} (hv : ContDiff ℝ j v) {a b : ι → ℝ}
    (hab : a ≤ b) {ℓ : ℝ} (hℓ : ∀ μ, b μ - a μ ≤ ℓ) (hsupp : support v ⊆ Set.Icc a b) {A : ℝ}
    (hA : ∀ y, ‖v y‖ ≤ A) (hAj : ∀ y, ‖iteratedFDeriv ℝ j v y‖ ≤ A) (hη : 0 < η) (hη1 : η ≤ 1)
    (hK : ∀ μ, |η * K μ| ≤ Real.pi) :
    ‖sampledFourier η θ K v‖ ≤
      Real.pi ^ j * (ℓ + j + 1) ^ Fintype.card ι * A * ((1 + ‖K‖) ^ j)⁻¹ := by
  classical
  refine norm_sampledFourier_le_of_fwdDiff hab hℓ hsupp hA (fun μ y ↦ ?_) hη hη1 hK
  have h := norm_fwdDiff_iter_le (f := v) (U := Set.univ) (k := j) isOpen_univ hv.contDiffOn
    (x := y) (v := η • Pi.single μ 1) (M := A) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ hAj _)
  rwa [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg hη.le] at h
