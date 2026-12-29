/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingKernels

/-!
# The ordered scalar transport of the flat complex averages

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (iii), eq:flat-complex-scalar-transport
(L18833–18843) with eq:flat-averaging-products (L18785–18797) and the proof "Expanding the product
of the scalar means" (L19172–19184):

* `scalarMeanStep`: the one-step scalar mean `𝗊_W`,
  `(𝗊_W λ)(y) = L^{-d} ∑_{x ∈ B(y)} Ad(W(y, x)) λ(x)` (L18789–18792; the printed `L^{-3}` at
  `d = 3`), `W(y, x)` the averaged contour variable `complexContourMean` from the centre of the
  block `y` to `x`;
* `orderedScalarProduct`: `Q'_k(𝐔) = 𝗊_{W_{k-1}} ⋯ 𝗊_{W_0}` (L18787), `W_n = 𝓜^n 𝐔`, finest step
  first (the recursion of `complexLevelAverage`); at `𝐔 = 𝟏` the arithmetic site average
  (L18796–18797, `orderedScalarProduct_one`);
* `orderedScalarProduct_apply`: the second line of eq:flat-complex-scalar-transport,
  `(Q'_k(𝐔) λ)(y) = L^{-dk} ∑_{x ∈ B^k(y)} Ad(T_𝐔(y, x)) λ(x)`, `T_𝐔` the ordered transport
  `scalarTransport` of the first line (L18835–18836), by "the chains of nested blocks correspond
  bijectively to `x ∈ B^k(y)`" (L19173–19174);
* `ContourBudget`: "the one-step contour estimate writes each factor as
  `W_n(z, x') = e^{iζ_n(z, x')}` with `|ζ_n| ≤ κ β_n`" (L19175–19177) as a recursive predicate
  on the field and the budgets;
  `norm_tracelessConj_scalarTransport_sub_le`: `|Ad(T_𝐔(y, x)) − 1| ≤ e^{2∑_n β_n} − 1` from the
  factor bound `|Ad(e^{iζ}) − 1| ≤ e^{2|ζ|} − 1` (L19178–19179, `norm_tracelessConj_exp_le`);
* `contourBudget_gaugeTransform_expField`: the budgets `κ_st (16 κ_st + 8) u₀ θ_n` along the
  background induction of `FlatAveragingBases` (`β_n = ‖B_n‖_∞`, L19140);
* `flatComplexAveraging_scalarTransport`: the third line of eq:flat-complex-scalar-transport,
  `|Ad(T_𝐔(y, x)) − 1| ≤ C_av a'` for `𝐔 = e^{iηA'}`, `a' = ‖A'‖_∞ < c_av`, at
  `C_av = flatAveragingKernelConstant` (its branch `8 κ_st D L⁻¹`, L19178–19184: `e^{2z} − 1 ≤ 4z`
  with `z ≤ 1/8` from `c_av ≤ c_♯/4 ≤ r_st/(64 D)`), in the operator norm on `𝔤ᶜ` and pointwise.

The source is at `d = 3`; here `d = #ι`. The source's `Q'` at the tops of a domain sequence
(L19290–19292) is `orderedScalarMean` (`BackgroundSystem`), defined by the expansion of
`orderedScalarProduct_apply` on the sites of `Ω₀`.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Colour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Ad(S T) = Ad(S) Ad(T)` on `𝔰𝔩(n, ℂ)`: the native inverse of a product of matrices is the
reversed product of the inverses in every case (`Matrix.mul_inv_rev`). -/
theorem tracelessConj_mul (S T : Matrix n n ℂ) :
    tracelessConj n (S * T) = tracelessConj n S ∘ₗ tracelessConj n T := by
  refine LinearMap.ext fun X ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, coe_tracelessConj_apply, ← Matrix.nonsing_inv_eq_ringInverse,
    Matrix.mul_inv_rev, Matrix.mul_assoc]

variable [Nonempty n]

/-- **The factor bound of the transport** (YM3 L19178–19179): for `g = e^{iζ}`,
`‖Ad(g) X‖ ≤ e^{2‖ζ‖} ‖X‖` and `‖Ad(g) X − X‖ ≤ (e^{2‖ζ‖} − 1) ‖X‖` on `𝔰𝔩(n, ℂ)`. -/
theorem norm_tracelessConj_exp_le (ζ : Matrix n n ℂ) (X : tracelessSubmodule n) :
    ‖tracelessConj n (exp (Complex.I • ζ)) X‖ ≤ Real.exp (2 * ‖ζ‖) * ‖X‖ ∧
    ‖tracelessConj n (exp (Complex.I • ζ)) X - X‖ ≤ (Real.exp (2 * ‖ζ‖) - 1) * ‖X‖ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hIζ : ‖Complex.I • ζ‖ = ‖ζ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hnIζ : ‖-(Complex.I • ζ)‖ = ‖ζ‖ := by rw [norm_neg, hIζ]
  have hinv : Ring.inverse (exp (Complex.I • ζ)) = exp (-(Complex.I • ζ)) := Ring.inverse_exp _
  have hg : ‖exp (Complex.I • ζ)‖ ≤ Real.exp ‖ζ‖ := by
    have h := norm_exp_le_exp_norm' (Complex.I • ζ)
    rwa [hIζ] at h
  have hgi : ‖Ring.inverse (exp (Complex.I • ζ))‖ ≤ Real.exp ‖ζ‖ := by
    have h := norm_exp_le_exp_norm' (-(Complex.I • ζ))
    rw [hinv]
    rwa [hnIζ] at h
  have hg1 : ‖exp (Complex.I • ζ) - 1‖ ≤ Real.exp ‖ζ‖ - 1 := by
    have h := norm_exp_sub_one_le (Complex.I • ζ)
    rwa [hIζ] at h
  have hgi1 : ‖Ring.inverse (exp (Complex.I • ζ)) - 1‖ ≤ Real.exp ‖ζ‖ - 1 := by
    have h := norm_exp_sub_one_le (-(Complex.I • ζ))
    rw [hinv]
    rwa [hnIζ] at h
  have hX0 := norm_nonneg (X : Matrix n n ℂ)
  have he1 := Real.one_le_exp (norm_nonneg ζ)
  have he2 : Real.exp (2 * ‖ζ‖) = Real.exp ‖ζ‖ * Real.exp ‖ζ‖ := by rw [two_mul, Real.exp_add]
  change ‖((tracelessConj n (exp (Complex.I • ζ)) X : tracelessSubmodule n) : Matrix n n ℂ)‖ ≤
      Real.exp (2 * ‖ζ‖) * ‖(X : Matrix n n ℂ)‖ ∧
    ‖((tracelessConj n (exp (Complex.I • ζ)) X - X : tracelessSubmodule n) : Matrix n n ℂ)‖ ≤
      (Real.exp (2 * ‖ζ‖) - 1) * ‖(X : Matrix n n ℂ)‖
  rw [Submodule.coe_sub, coe_tracelessConj_apply]
  set g := exp (Complex.I • ζ)
  set gi := Ring.inverse g
  refine ⟨?_, ?_⟩
  · calc ‖g * ((X : Matrix n n ℂ) * gi)‖ ≤ ‖g‖ * (‖(X : Matrix n n ℂ)‖ * ‖gi‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp ‖ζ‖ * (‖(X : Matrix n n ℂ)‖ * Real.exp ‖ζ‖) :=
          mul_le_mul hg (mul_le_mul_of_nonneg_left hgi hX0) (by positivity) (by positivity)
      _ = Real.exp (2 * ‖ζ‖) * ‖(X : Matrix n n ℂ)‖ := by rw [he2]; ring
  · have hsplit : g * ((X : Matrix n n ℂ) * gi) - X =
        (g - 1) * ((X : Matrix n n ℂ) * gi) + (X : Matrix n n ℂ) * (gi - 1) := by noncomm_ring
    rw [hsplit]
    calc ‖(g - 1) * ((X : Matrix n n ℂ) * gi) + (X : Matrix n n ℂ) * (gi - 1)‖
        ≤ ‖g - 1‖ * (‖(X : Matrix n n ℂ)‖ * ‖gi‖) + ‖(X : Matrix n n ℂ)‖ * ‖gi - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _))
      _ ≤ (Real.exp ‖ζ‖ - 1) * (‖(X : Matrix n n ℂ)‖ * Real.exp ‖ζ‖) +
          ‖(X : Matrix n n ℂ)‖ * (Real.exp ‖ζ‖ - 1) :=
          add_le_add (mul_le_mul hg1 (mul_le_mul_of_nonneg_left hgi hX0) (by positivity)
            (by linarith)) (mul_le_mul_of_nonneg_left hgi1 hX0)
      _ = (Real.exp (2 * ‖ζ‖) - 1) * ‖(X : Matrix n n ℂ)‖ := by rw [he2]; ring

end Colour

/-- Summing over the points whose image satisfies `p`, grouped by the image. -/
theorem sum_filter_comp_eq_sum_fiberwise {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (g : α → β) (p : β → Prop) [DecidablePred p] (F : α → M) :
    ∑ x ∈ univ.filter (fun x ↦ p (g x)), F x =
      ∑ b ∈ univ.filter p, ∑ x ∈ univ.filter (fun x ↦ g x = b), F x := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := univ.filter p) fun x hx ↦ by
    simpa using hx]
  refine sum_congr rfl fun b hb ↦ sum_congr ?_ fun _ _ ↦ rfl
  rw [filter_filter]
  refine filter_congr fun x _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [h]
  exact (mem_filter.1 hb).2

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Mean

variable (L N : ℕ)

/-- The recursion of the ordered scalar transport (eq:flat-complex-scalar-transport, first line):
`T_𝐔(y, x) = T_{𝓜𝐔}(y, x₁) W_0(x₁, x)`, `x₁` the block of `x`. -/
theorem scalarTransport_succ (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (x : ι → ZMod (towerSize L N (m + (k + 1)))) :
    scalarTransport L N m (k + 1) U x =
      scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (torusBlockIndex L (towerSize L N (m + k)) x) *
        complexContourMean (Pi.single · 1) U
          (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
          (torusBlockOffset L (towerSize L N (m + k)) x) :=
  rfl

variable [NeZero L] [NeZero N]

/-- **The one-step scalar mean** `𝗊_W` (YM3 eq:flat-averaging-products, L18789–18792):
`(𝗊_W λ)(y) = L^{-d} ∑_{x ∈ B(y)} Ad(W(y, x)) λ(x)` on `𝔤ᶜ`-valued site fields, `W(y, x)` the
averaged contour variable `complexContourMean` from the centre of the block `y` to `x`
(YM3's `L^{-3}` at `d = 3`). -/
noncomputable def scalarMeanStep (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    ((ι → ZMod (L * N)) → tracelessSubmodule n) →ₗ[ℂ] (ι → ZMod N) → tracelessSubmodule n :=
  LinearMap.pi fun y ↦ ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) •
    ∑ x ∈ univ.filter (fun x : ι → ZMod (L * N) ↦ torusBlockIndex L N x = y),
      tracelessConj n (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y)
        (torusBlockOffset L N x)) ∘ₗ LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) x

theorem scalarMeanStep_apply (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n) (y : ι → ZMod N) :
    scalarMeanStep L N W lam y = ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) •
      ∑ x ∈ univ.filter (fun x : ι → ZMod (L * N) ↦ torusBlockIndex L N x = y),
        tracelessConj n (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y)
          (torusBlockOffset L N x)) (lam x) := by
  simp only [scalarMeanStep, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

/-- The native scalar mean indexed by offsets from the block centre. -/
theorem scalarMeanStep_eq_sum_offsets
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n) (y : ι → ZMod N) :
    scalarMeanStep L N W lam y = ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) •
      ∑ q ∈ blockOffsets L,
        tracelessConj n (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) q)
          (lam (torusBlockCenter L N y + ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N)))) := by
  rw [scalarMeanStep_apply]
  congr 1
  symm
  simp only [sum_zsmul_single_one]
  refine sum_nbij' (fun q ↦ torusBlockCenter L N y + fun ν ↦ (q ν : ZMod (L * N)))
    (torusBlockOffset L N) (fun q hq ↦ ?_)
    (fun x _ ↦ mem_blockOffsets.2 (torusBlockOffset_mem_box x))
    (fun q hq ↦ (torusBlockIndex_torusBlockOffset_torusBlockCenter_add y
      (mem_blockOffsets.1 hq)).2) (fun x hx ↦ ?_) (fun q hq ↦ ?_)
  · exact mem_filter.2 ⟨mem_univ _,
      (torusBlockIndex_torusBlockOffset_torusBlockCenter_add y (mem_blockOffsets.1 hq)).1⟩
  · rw [← (mem_filter.1 hx).2]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  · rw [(torusBlockIndex_torusBlockOffset_torusBlockCenter_add y
      (mem_blockOffsets.1 hq)).2]

/-- One step of the expansion (YM3 L19172–19174):
`a Ad(S(x₁)) (𝗊_W λ)(x₁) = ∑_{x ∈ B(x₁)} a L^{-d} Ad(S(x₁) W(x₁, x)) λ(x)`. -/
theorem smul_tracelessConj_scalarMeanStep (S : (ι → ZMod N) → Matrix n n ℂ)
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n) (x₁ : ι → ZMod N) (a : ℝ) :
    ((a : ℝ) : ℂ) • tracelessConj n (S x₁) (scalarMeanStep L N W lam x₁) =
      ∑ x ∈ univ.filter (fun x : ι → ZMod (L * N) ↦ torusBlockIndex L N x = x₁),
        (((a * ((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ)) : ℂ) •
          tracelessConj n (S (torusBlockIndex L N x) *
            complexContourMean (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x))
              (torusBlockOffset L N x)) (lam x) := by
  rw [scalarMeanStep_apply, map_smul, map_sum, smul_smul, smul_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain rfl := (mem_filter.1 hx).2
  rw [tracelessConj_mul, LinearMap.comp_apply]

/-- **The ordered product of the scalar means** `Q'_k(𝐔) = 𝗊_{W_{k-1}} ⋯ 𝗊_{W_0}`
(YM3 eq:flat-averaging-products, L18787), `W_n = 𝓜^n 𝐔`, from level `m + k` to level `m`, the
finest step first (the recursion of `complexLevelAverage`). -/
noncomputable def orderedScalarProduct (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      ((ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n) →ₗ[ℂ]
        (ι → ZMod (towerSize L N m)) → tracelessSubmodule n
  | 0 => fun _ ↦ LinearMap.id
  | k + 1 => fun U ↦
      orderedScalarProduct m k (complexBlockAverage L (towerSize L N (m + k)) U) ∘ₗ
        scalarMeanStep L (towerSize L N (m + k)) U

/-- **eq:flat-complex-scalar-transport, second line** (YM3 L18839–18841; proof L19172–19174:
"Expanding the product of the scalar means gives the formula: the chains of nested blocks
correspond bijectively to `x ∈ B^k(y)`"):
`(Q'_k(𝐔) λ)(y) = L^{-dk} ∑_{x ∈ B^k(y)} Ad(T_𝐔(y, x)) λ(x)`, the sum over the sites of level
`m + k` whose site of level `m` is `y` (YM3's `L^{-3k}` at `d = 3`). -/
theorem orderedScalarProduct_apply (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n)
    (y : ι → ZMod (towerSize L N m)),
    orderedScalarProduct L N m k U lam y =
      ((((L : ℝ) ^ (Fintype.card ι * k))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
            towerIndex L N (m + k) m x = y),
          tracelessConj n (scalarTransport L N m k U x) (lam x)
  | 0, U, lam, y => by
    change lam y = ((((L : ℝ) ^ (Fintype.card ι * 0))⁻¹ : ℝ) : ℂ) •
      ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N m) ↦ towerIndex L N m m x = y),
        tracelessConj n (1 : Matrix n n ℂ) (lam x)
    have h1 : tracelessConj n (1 : Matrix n n ℂ) = LinearMap.id := LinearMap.ext fun X ↦
      Subtype.ext (by rw [coe_tracelessConj_apply, Ring.inverse_one, Matrix.mul_one,
        Matrix.one_mul, LinearMap.id_apply])
    simp [h1, filter_eq']
  | k + 1, U, lam, y => by
    have ih := orderedScalarProduct_apply m k (complexBlockAverage L (towerSize L N (m + k)) U)
      (scalarMeanStep L (towerSize L N (m + k)) U lam) y
    change orderedScalarProduct L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
      (scalarMeanStep L (towerSize L N (m + k)) U lam) y = _
    rw [ih]
    have hfil : univ.filter (fun x : ι → ZMod (towerSize L N (m + (k + 1))) ↦
        towerIndex L N (m + (k + 1)) m x = y) =
        univ.filter (fun x : ι → ZMod (towerSize L N (m + (k + 1))) ↦
          towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) x) = y) :=
      filter_congr fun x _ ↦ Iff.of_eq (congrArg (· = y)
        (towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N)
          (Nat.le_add_right m k) x))
    have hsplit := sum_filter_comp_eq_sum_fiberwise
      (fun x : ι → ZMod (towerSize L N (m + (k + 1))) ↦ torusBlockIndex L (towerSize L N (m + k)) x)
      (fun x₁ ↦ towerIndex L N (m + k) m x₁ = y)
      (fun x ↦ tracelessConj n (scalarTransport L N m (k + 1) U x) (lam x))
    beta_reduce at hsplit
    rw [hfil, hsplit, smul_sum, smul_sum]
    refine sum_congr rfl fun x₁ _ ↦ ?_
    have hA := smul_tracelessConj_scalarMeanStep L (towerSize L N (m + k))
      (scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)) U lam x₁
      ((L : ℝ) ^ (Fintype.card ι * k))⁻¹
    have hc : ((L : ℝ) ^ (Fintype.card ι * k))⁻¹ * ((L : ℝ) ^ Fintype.card ι)⁻¹ =
        ((L : ℝ) ^ (Fintype.card ι * (k + 1)))⁻¹ := by
      rw [← mul_inv, ← pow_add, mul_add, mul_one]
    rw [hc] at hA
    rw [hA, smul_sum]
    exact sum_congr rfl fun x _ ↦ rfl

/-- **Witness: at `𝐔 = 𝟏` the ordered product is the arithmetic site average**
(YM3 L18796–18797, "At the identity, these are the straight bond average and the arithmetic site
average identified in sec:trivial-system-identification"). -/
theorem orderedScalarProduct_one (m k : ℕ)
    (lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n)
    (y : ι → ZMod (towerSize L N m)) :
    orderedScalarProduct L N m k
        (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) lam y =
      ((((L : ℝ) ^ (Fintype.card ι * k))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
            towerIndex L N (m + k) m x = y), lam x := by
  have h1 : tracelessConj n (1 : Matrix n n ℂ) = LinearMap.id := LinearMap.ext fun X ↦
    Subtype.ext (by rw [coe_tracelessConj_apply, Ring.inverse_one, Matrix.mul_one,
    Matrix.one_mul, LinearMap.id_apply])
  rw [orderedScalarProduct_apply]
  simp only [scalarTransport_one, h1, LinearMap.id_apply]

end Mean

section Budget

variable (L N : ℕ)

/-- **The contour budgets along the tower** (YM3 L19175–19177: "The one-step contour estimate
writes each factor as `W_n(z, x') = e^{iζ_n(z, x')}`, with `|ζ_n| ≤ κ β_n`"), from level `m + k`
to level `m`, finest step first: for `k = 0` nothing; for `k + 1`, every averaged contour variable
of the field from a block centre is `e^{iζ}` with `‖ζ‖ ≤ β 0`, and the one-step average has the
budgets `β ∘ succ`. -/
def ContourBudget (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      (ℕ → ℝ) → Prop
  | 0 => fun _ _ ↦ True
  | k + 1 => fun U β ↦
      (∀ (y : ι → ZMod (towerSize L N (m + k))) (o : ι → ℤ),
        o ∈ (blockOffsets L : Finset (ι → ℤ)) → ∃ ζ : Matrix n n ℂ,
          complexContourMean (Pi.single · 1) U (torusBlockCenter L (towerSize L N (m + k)) y) o =
            exp (Complex.I • ζ) ∧ ‖ζ‖ ≤ β 0) ∧
      ContourBudget m k (complexBlockAverage L (towerSize L N (m + k)) U) (β ∘ Nat.succ)

/-- **Witness: the flat field has every nonnegative budget.** -/
theorem contourBudget_one (m : ℕ) : ∀ (k : ℕ) {β : ℕ → ℝ}, (∀ j, 0 ≤ β j) →
    ContourBudget (n := n) L N m k
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) β
  | 0, _, _ => trivial
  | k + 1, β, hβ => by
    refine And.intro (fun y o _ ↦ ⟨0, ?_, by simpa using hβ 0⟩) ?_
    · rw [smul_zero, exp_zero]
      exact complexContourMean_one _ _ _
    · have h1 : complexBlockAverage L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) = 1 :=
        funext fun c ↦ complexBlockAverage_one c
      have ih := contourBudget_one m k (β := β ∘ Nat.succ) fun j ↦ hβ (j + 1)
      rw [← h1] at ih
      exact ih

variable [NeZero L]

/-- Every budget read along the tower is nonnegative (it bounds a norm). -/
theorem contourBudget_nonneg (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) (β : ℕ → ℝ),
    ContourBudget L N m k U β → ∀ j < k, 0 ≤ β j
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, U, β, hbud, j, hj => by
    obtain ⟨h0, hrec⟩ := hbud
    rcases j with _ | j
    · obtain ⟨ζ, -, hζ⟩ := h0
        (torusBlockIndex L (towerSize L N (m + k)) (0 : ι → ZMod (L * towerSize L N (m + k))))
        (torusBlockOffset L (towerSize L N (m + k)) (0 : ι → ZMod (L * towerSize L N (m + k))))
        (torusBlockOffset_mem_blockOffsets _)
      exact (norm_nonneg ζ).trans hζ
    · exact contourBudget_nonneg m k _ _ hrec j (Nat.lt_of_succ_lt_succ hj)

variable [Nonempty n]

/-- **Reduction of eq:flat-complex-scalar-transport, third line, to the contour budgets**
(YM3 L19177–19179: "Consequently, if `z = κβ`, then `|Ad(T_𝐔(y, x)) − 1| ≤ e^{2z} − 1`"): under
`ContourBudget m k U β`, `‖Ad(T_𝐔(y, x)) X − X‖ ≤ (e^{2 ∑_{n<k} β_n} − 1) ‖X‖` on `𝔤ᶜ`.
`flatComplexAveraging_scalarTransport` is the case `𝐔 = e^{iηA'}`. -/
theorem norm_tracelessConj_scalarTransport_sub_le (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) (β : ℕ → ℝ),
    ContourBudget L N m k U β → ∀ (x : ι → ZMod (towerSize L N (m + k))) (X : tracelessSubmodule n),
    ‖tracelessConj n (scalarTransport L N m k U x) X - X‖ ≤
      (Real.exp (2 * ∑ j ∈ range k, β j) - 1) * ‖X‖
  | 0, U, β, _, x, X => by
    change ‖tracelessConj n (1 : Matrix n n ℂ) X - X‖ ≤ _
    have h1 : tracelessConj n (1 : Matrix n n ℂ) = LinearMap.id := LinearMap.ext fun X ↦
      Subtype.ext (by rw [coe_tracelessConj_apply, Ring.inverse_one, Matrix.mul_one,
        Matrix.one_mul, LinearMap.id_apply])
    simp [h1]
  | k + 1, U, β, hbud, x, X => by
    obtain ⟨h0, hrec⟩ := hbud
    obtain ⟨ζ, hζ, hζn⟩ := h0 (torusBlockIndex L (towerSize L N (m + k)) x)
      (torusBlockOffset L (towerSize L N (m + k)) x) (torusBlockOffset_mem_blockOffsets x)
    have ih := norm_tracelessConj_scalarTransport_sub_le m k _ (β ∘ Nat.succ) hrec
      (torusBlockIndex L (towerSize L N (m + k)) x)
    rw [scalarTransport_succ, hζ, tracelessConj_mul, LinearMap.comp_apply]
    obtain ⟨hY1, hY2⟩ := norm_tracelessConj_exp_le ζ X
    set Y := tracelessConj n (exp (Complex.I • ζ)) X
    have h1 := ih Y
    have hsum : ∑ j ∈ range (k + 1), β j = β 0 + ∑ j ∈ range k, (β ∘ Nat.succ) j := by
      rw [sum_range_succ']
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    have hβ0 : 0 ≤ β 0 := (norm_nonneg ζ).trans hζn
    have hS0 : 0 ≤ ∑ j ∈ range k, (β ∘ Nat.succ) j :=
      sum_nonneg fun j hj ↦ contourBudget_nonneg L N m k _ _ hrec j (mem_range.1 hj)
    have hX0 := norm_nonneg X
    have heζ : Real.exp (2 * ‖ζ‖) ≤ Real.exp (2 * β 0) :=
      Real.exp_le_exp.2 (by linarith only [hζn])
    have hb1 : 1 ≤ Real.exp (2 * β 0) := Real.one_le_exp (by positivity)
    have ha0 : 0 ≤ Real.exp (2 * ∑ j ∈ range k, (β ∘ Nat.succ) j) - 1 := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * ∑ j ∈ range k, (β ∘ Nat.succ) j)]
    have hY : ‖Y‖ ≤ Real.exp (2 * β 0) * ‖X‖ :=
      hY1.trans (mul_le_mul_of_nonneg_right heζ hX0)
    have hYX : ‖Y - X‖ ≤ (Real.exp (2 * β 0) - 1) * ‖X‖ :=
      hY2.trans (mul_le_mul_of_nonneg_right (by linarith only [heζ]) hX0)
    calc ‖tracelessConj n (scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
            (torusBlockIndex L (towerSize L N (m + k)) x)) Y - X‖
        ≤ ‖tracelessConj n (scalarTransport L N m k
            (complexBlockAverage L (towerSize L N (m + k)) U)
            (torusBlockIndex L (towerSize L N (m + k)) x)) Y - Y‖ + ‖Y - X‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (Real.exp (2 * ∑ j ∈ range k, (β ∘ Nat.succ) j) - 1) * (Real.exp (2 * β 0) * ‖X‖) +
          (Real.exp (2 * β 0) - 1) * ‖X‖ :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hY ha0)) hYX
      _ = (Real.exp (2 * ∑ j ∈ range (k + 1), β j) - 1) * ‖X‖ := by
          rw [hsum, mul_add, Real.exp_add]; ring

end Budget

variable (L : ℕ) [NeZero L] [Nonempty n]

/-- **The contour budgets of the flat complex averages** (YM3 L19140 `β_n = ‖B_n‖_∞` with
L19175–19177, in the form "`k` remaining steps from scale `θ`" of the background induction of
`FlatAveragingBases`; `#n ≤ 3`, `L ≥ 2`): at the base `(e^{ia})^v` with `s ≤ 2 κ_st u₀ θ` and
`(16 κ_st + 8) u₀ < r_st`, the field has the budgets `β_j = κ_st (16 κ_st + 8) u₀ θ L^j`
(`‖B_j‖_∞ ≤ (16 κ_st + 8) u₀ θ_j` and eq:straightening-contour-bound). -/
theorem contourBudget_gaugeTransform_expField (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ)
    [NeZero N] (m : ℕ) {r H κ u₀ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) (hu₀ : 0 ≤ u₀)
    (hβ : (16 * κ + 8) * u₀ < r) :
    ∀ (k : ℕ) (θ u c s : ℝ) (a : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u → ‖a‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + 2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    0 ≤ s → s ≤ 2 * κ * u₀ * θ →
    (∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1) →
    (∀ y, (v y : Matrix n n ℂ).det = 1) →
    ContourBudget L N m k (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
      (expField fun l ↦ (a l : Matrix n n ℂ)))
      (fun j ↦ κ * (16 * κ + 8) * u₀ * θ * (L : ℝ) ^ j)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, θ, u, c, s, a, v, hθ, hθk, hu0, ha, hu, hc, hs, hsθ, hv, hdet => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hH : 0 ≤ H := by rw [hHd]; unfold straighteningRemainderConstant; positivity
    have hκ : 0 ≤ κ := by
      rw [hκd]; unfold straighteningKappa
      exact inv_nonneg.2 (straighteningRadius_pos (Fintype.card ι) L).le
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hexpc : Real.exp c ≤ 2 := by
      have hterm : 0 ≤ 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
      have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hu2 : u ≤ 2 * u₀ := hu.trans (by
      have := mul_le_mul_of_nonneg_left hexpc hu₀
      linarith only [this])
    have hst := gaugeTransform_expField_step L hn
      (N' := towerSize L N (m + k)) hu₀ (by rw [← hκd, ← hrd]; exact hβ) hθ hθ1 ha hu2 hs
      (by rw [← hκd]; exact hsθ) hv hdet
    have hM := hst.2.1
    have ha₁ := hst.2.2.1
    have hv₁ := hst.2.2.2.1
    have hdet₁ := hst.2.2.2.2.1
    refine hst.2.2.2.2.2.elim fun B hBB ↦ ?_
    have hXB := hBB.1
    have hB := hBB.2
    rw [← hHd] at ha₁
    rw [← hκd] at hv₁ hB
    -- the next state
    have hx : H / L * θ * u ≤ 2 * H * u₀ / L * θ := by
      have : H / L * θ * u ≤ H / L * θ * (2 * u₀) := mul_le_mul_of_nonneg_left hu2 (by positivity)
      calc H / L * θ * u ≤ H / L * θ * (2 * u₀) := this
        _ = 2 * H * u₀ / L * θ := by ring
    have ha₁' : ‖straighteningStep (n := n) L (towerSize L N (m + k)) 1 a‖ ≤
        (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by
      refine ha₁.trans ?_
      have h1 : L * ‖a‖ + H * ‖a‖ ^ 2 ≤ L * (θ * u) + H * (θ * u) ^ 2 := by
        have h2 : ‖a‖ ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
          (mul_le_mul_of_nonneg_left h2 hH)
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (H / L * θ * u)).trans (Real.exp_le_exp.2 hx)
      have hLθu : 0 ≤ L * θ * u := by positivity
      have heq : (L : ℝ) * (θ * u) + H * (θ * u) ^ 2 = (L * θ * u) * (H / L * θ * u + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u) * (H / L * θ * u + 1)
          ≤ (L * θ * u) * Real.exp (2 * H * u₀ / L * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by ring
    have hc' : c + 2 * H * u₀ / L * θ + 2 * H * u₀ / L * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        c + 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hθu : θ * u ≤ θ * (2 * u₀) := mul_le_mul_of_nonneg_left hu2 hθ
    have hκa : κ * ‖a‖ ≤ κ * (2 * u₀ * θ) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha, hθu]) hκ
    have hs₁ : s + κ * ‖a‖ ≤ 2 * κ * u₀ * (L * θ) := by
      have h1 : 2 * κ * u₀ * θ * 2 ≤ 2 * κ * u₀ * θ * L :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      linarith only [hsθ, hκa, h1]
    have ih := contourBudget_gaugeTransform_expField hn hL N m hrd hHd hκd hu₀ hβ k (L * θ)
      (u * Real.exp (2 * H * u₀ / L * θ)) (c + 2 * H * u₀ / L * θ) (s + κ * ‖a‖)
      (straighteningStep L (towerSize L N (m + k)) 1 a)
      (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 a y) (by positivity)
      (by calc (L : ℝ) * θ * L ^ k = θ * L ^ (k + 1) := by ring
            _ ≤ 1 := hθk) (by positivity) ha₁'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hc']; exact hc) (by positivity) hs₁ hv₁ hdet₁
    -- the budget of the first step at the base `e^{iB}`
    have hBr : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
      have : (16 * κ + 8) * u₀ * θ ≤ (16 * κ + 8) * u₀ :=
        mul_le_of_le_one_right (by positivity) hθ1
      rw [← hrd]; linarith only [hB, this, hβ]
    have hfun : ((fun j ↦ κ * (16 * κ + 8) * u₀ * θ * (L : ℝ) ^ j) ∘ Nat.succ) =
        fun j ↦ κ * (16 * κ + 8) * u₀ * (L * θ) * (L : ℝ) ^ j := by
      funext j
      simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ]
      ring
    refine And.intro (fun y o ho ↦ ?_) ?_
    · obtain ⟨he, hζ⟩ := complexContourMean_expField_eq_exp L (N := towerSize L N (m + k)) hBr y ho
      refine ⟨_, (congrArg (fun V ↦ complexContourMean (Pi.single · 1) V
        (torusBlockCenter L (towerSize L N (m + k)) y) o) hXB).trans he, hζ.trans ?_⟩
      rw [← hκd]
      beta_reduce
      rw [pow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left hB hκ).trans_eq (by ring)
    · change ContourBudget L N m k (complexBlockAverage L (towerSize L N (m + k))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
          (expField fun l ↦ (a l : Matrix n n ℂ)))) _
      rw [hfun, hM]
      exact ih

/-- **eq:flat-complex-scalar-transport, third line** (YM3 L18842–18843, proof L19175–19184;
`#n ≤ 3`, `L ≥ 2`): for a bare field `A'` on the level-`(m + k)` torus with
`a' = ‖A'‖_∞ < c_av` (`flatAveragingRadius`), `η = L^{-k}` and `𝐔 = e^{iηA'}`, the ordered
transport `T_𝐔(y, x)` of every site `x` satisfies `|Ad(T_𝐔(y, x)) − 1| ≤ C_av a'` in the
operator norm on `𝔤ᶜ`, with `C_av = flatAveragingKernelConstant` (the source's `8 κ_st D L⁻¹ a'`
through `e^{2z} − 1 ≤ 4z`, `z ≤ 1/8`), and pointwise. -/
theorem flatComplexAveraging_scalarTransport (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ)
    [NeZero N] (m k : ℕ) {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L) (x : ι → ZMod (towerSize L N (m + k))) :
    ‖LinearMap.toContinuousLinearMap (tracelessConj n (scalarTransport L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)) x) - LinearMap.id)‖ ≤
      flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ ∧
    ∀ X : tracelessSubmodule n, ‖tracelessConj n (scalarTransport L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)) x) X - X‖ ≤
      flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ * ‖X‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hη0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ := by positivity
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  have hκr : straighteningKappa (Fintype.card ι) L *
      straighteningRadius (Fintype.card ι) L = 1 := by
    unfold straighteningKappa; exact inv_mul_cancel₀ hr0.ne'
  have hu₀ := norm_nonneg A'
  obtain ⟨f1, -, -, -⟩ := flatAveragingRadius_facts (L := L) hA'
  have hD : 16 * straighteningKappa (Fintype.card ι) L + 8 ≤
      flatBaseConstant (Fintype.card ι) L := by
    unfold flatBaseConstant; linarith
  have hD0 : 0 < flatBaseConstant (Fintype.card ι) L := flatBaseConstant_pos _ L
  have hβ : (16 * straighteningKappa (Fintype.card ι) L + 8) * ‖A'‖ <
      straighteningRadius (Fintype.card ι) L := by
    have := mul_le_mul_of_nonneg_right hD hu₀
    have h16 : ‖A'‖ * (16 * flatBaseConstant (Fintype.card ι) L) =
        16 * (flatBaseConstant (Fintype.card ι) L * ‖A'‖) := by ring
    have hDa := mul_nonneg hD0.le hu₀
    linarith only [this, f1, h16, hDa]
  have hS0 : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
  have hηS : ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ 2 / L := by
    calc ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j
        ≤ ((L : ℝ) ^ k)⁻¹ * (2 / L * (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL k) hη0
      _ = 2 / L := by field_simp
  have hc : 0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L *
      ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 := by
    have hH : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
      unfold straighteningRemainderConstant; positivity
    obtain ⟨-, f3, -, -⟩ := flatAveragingRadius_facts (L := L) hA'
    have h2 : 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L *
        (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤
        2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L * (2 / L) :=
      mul_le_mul_of_nonneg_left hηS (by positivity)
    have h3 : 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L * (2 / L) =
        4 * (straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖) / (L * L) := by
      field_simp; ring
    have h4 : 4 * (straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖) / (L * L) ≤
        Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.log_pos one_lt_two]
    linarith only [h2, h3, h4, show 2 * straighteningRemainderConstant (Fintype.card ι) L *
      ‖A'‖ / L * ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j =
      2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L *
        (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) by ring]
  have hsm : ‖((L : ℝ) ^ k)⁻¹ • A'‖ ≤ ((L : ℝ) ^ k)⁻¹ * ‖A'‖ := by
    rw [norm_smul, Real.norm_of_nonneg hη0]
  have hθk : ((L : ℝ) ^ k)⁻¹ * L ^ k ≤ 1 := by rw [inv_mul_cancel₀ hLk.ne']
  have hbud := contourBudget_gaugeTransform_expField L hn hL N m rfl rfl rfl hu₀ hβ k
    ((L : ℝ) ^ k)⁻¹ ‖A'‖ 0 0 (((L : ℝ) ^ k)⁻¹ • A') 1 hη0 hθk hu₀ hsm
    (by rw [Real.exp_zero, mul_one]) hc le_rfl (by positivity) (fun y ↦ by simp) (fun y ↦ by simp)
  rw [gaugeTransform_one] at hbud
  -- the exponent `2z`
  set κ := straighteningKappa (Fintype.card ι) L with hκdef
  set D := flatBaseConstant (Fintype.card ι) L with hDdef
  have hsum : ∑ j ∈ range k, κ * (16 * κ + 8) * ‖A'‖ * ((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ j =
      κ * (16 * κ + 8) * ‖A'‖ * (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hz : 2 * ∑ j ∈ range k, κ * (16 * κ + 8) * ‖A'‖ * ((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ j ≤
      4 * κ * D * ‖A'‖ / L := by
    rw [hsum]
    have h1 : κ * (16 * κ + 8) * ‖A'‖ * (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤
        κ * (16 * κ + 8) * ‖A'‖ * (2 / L) :=
      mul_le_mul_of_nonneg_left hηS (by positivity)
    have h2 : κ * (16 * κ + 8) * ‖A'‖ * (2 / L) ≤ κ * D * ‖A'‖ * (2 / L) := by
      have : κ * (16 * κ + 8) ≤ κ * D := mul_le_mul_of_nonneg_left hD hκ
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hu₀) (by positivity)
    calc 2 * (κ * (16 * κ + 8) * ‖A'‖ * (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j))
        ≤ 2 * (κ * D * ‖A'‖ * (2 / L)) := by linarith only [h1, h2]
      _ = 4 * κ * D * ‖A'‖ / L := by ring
  have hz0 : 0 ≤ 2 * ∑ j ∈ range k, κ * (16 * κ + 8) * ‖A'‖ * ((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ j := by
    positivity
  -- `κ D a' ≤ 1/16` from `16 D a' < r_st` and `κ r_st = 1`
  have hκD : κ * D * ‖A'‖ ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_left f1.le hκ
    rw [hκr] at h
    linarith only [h]
  have hz1 : 4 * κ * D * ‖A'‖ / L ≤ 1 := by
    rw [div_le_one hL0]
    nlinarith only [hκD, hL1]
  have hexp := Real.abs_exp_sub_one_le (x := 2 * ∑ j ∈ range k,
    κ * (16 * κ + 8) * ‖A'‖ * ((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ j)
    (by rw [abs_of_nonneg hz0]; exact hz.trans hz1)
  rw [abs_of_nonneg hz0, abs_of_nonneg (by linarith [Real.one_le_exp hz0])] at hexp
  have hCav : 8 * κ * D / L ≤ flatAveragingKernelConstant (Fintype.card ι) L := le_max_right _ _
  have hfin : Real.exp (2 * ∑ j ∈ range k, κ * (16 * κ + 8) * ‖A'‖ * ((L : ℝ) ^ k)⁻¹ *
      (L : ℝ) ^ j) - 1 ≤ flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ := by
    calc Real.exp (2 * ∑ j ∈ range k, κ * (16 * κ + 8) * ‖A'‖ * ((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ j) - 1
        ≤ 2 * (4 * κ * D * ‖A'‖ / L) := hexp.trans (by linarith only [hz])
      _ = 8 * κ * D / L * ‖A'‖ := by ring
      _ ≤ flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ :=
          mul_le_mul_of_nonneg_right hCav hu₀
  have hpt : ∀ X : tracelessSubmodule n, ‖tracelessConj n (scalarTransport L N m k
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)) x) X - X‖ ≤
      flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ * ‖X‖ := fun X ↦
    (norm_tracelessConj_scalarTransport_sub_le L N m k _ _ hbud x X).trans
      (mul_le_mul_of_nonneg_right hfin (norm_nonneg X))
  have hCav0 : 0 ≤ flatAveragingKernelConstant (Fintype.card ι) L :=
    le_trans (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) hD0.le) hL0.le) hCav
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCav0 hu₀) fun X ↦ ?_, hpt⟩
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, LinearMap.id_apply]
  exact hpt X

end LatticeGauge.LargeField
