/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusPolarization
public import GibbsMeasure.Model.LatticeGauge.TorusProperTime

/-!
# The coarse reference Hessian is the polarisation tensor of the torus determinants

The coarse reference kernel `coarseReferenceKernel L N o q c m` (`TorusReference`),
`∑_{l,l'} h_{c₁}(l) K^T(l, l') h_{c₂}(l')` with the periodised proper-time reference kernel
`K^T = torusReferenceKernel (L N) q c m` and the linearised background field `h = ψ′(0) δ_c`, is
the polarisation tensor at `0` of the coarse functional
`b ↦ -½ log det (m + D²_W(ψ b)) + log det (m + Δ₀(q ψ b))` read through the background field
`ψ` of W94 (`IsBackgroundFieldChart`), up to an error exponentially small in the volume:

* `LinkFamily.conj_torusResolventKernel`: for a family with real matrices and real `c`, the
  resolvent kernel is real.
* `LinkFamily.det_add_torusOp_ne_zero_of_laplace`: `m + T_0` is invertible for `m > 0` when the
  operator at `B = 0` is the lattice Laplacian.
* `exists_norm_polarization_sub_coarseReferenceKernel_le`: **the polarisation tensor of the coarse
  reference functional differs from `coarseReferenceKernel` by at most `C e^{-θ N}`**, uniformly in
  the coarse links and the chart: `R'(0) = 0` (`LinkFamily.fderiv_torusLogDet_eq_zero`) kills the
  second derivative of the chart, the chain rule gives `ψ′(0)ᵀ R''(0) ψ′(0)`
  (`IsBackgroundFieldChart.polarization_sector`), and the exact torus Hessian `R''(0)` is the
  periodised kernel `K^T` up to the words winding around the torus
  (`LinkFamily.exists_abs_re_torusResolventKernel_sub_torusTotalKernel_le`).
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix ComplexConjugate

/-- The entrywise conjugate of the inverse is the inverse of the entrywise conjugate. -/
theorem Matrix.map_star_inv {p : Type*} [Fintype p] [DecidableEq p] (A : Matrix p p ℂ) :
    A⁻¹.map star = (A.map star)⁻¹ := by
  have h (X : Matrix p p ℂ) : X.map star = Xᵀᴴ := by
    rw [Matrix.transpose_eq_conjTranspose_map_star, Matrix.conjTranspose_conjTranspose]
  rw [h, h, Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv]

/-- The conjugate of the trace is the trace of the entrywise conjugate. -/
theorem Matrix.star_trace_eq_trace_map_star {p : Type*} [Fintype p] (A : Matrix p p ℂ) :
    star A.trace = (A.map star).trace := by
  rw [← Matrix.trace_conjTranspose, ← Matrix.trace_transpose]
  rfl

/-- The entrywise conjugate of a product. -/
theorem Matrix.map_star_mul {p : Type*} [Fintype p] (A B : Matrix p p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

namespace LatticeGauge

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] {F : LinkFamily K ι n}

/-- **The resolvent kernel of a family with real matrices is real**, for real `c`: conjugation
fixes `A = c + T_0` and the second derivative, and changes the sign of the first derivatives. -/
theorem conj_torusResolventKernel (hR : F.HasRealMatrices) (c : ℝ)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    conj (F.torusResolventKernel (c : ℂ) b b') = F.torusResolventKernel (c : ℂ) b b' := by
  have hT : (F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).map star = F.torusOp 0 := by
    rw [torusOp_eq_torusOpW, hR.map_star_torusOpW_zero]
    simp
  have hA : ((c : ℂ) • (1 : Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ) +
      F.torusOp 0).map star = (c : ℂ) • 1 + F.torusOp 0 := by
    ext p p'
    have h1 := congrArg (fun X : Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ ↦ X p p') hT
    simp only [Matrix.map_apply] at h1
    rw [Matrix.map_apply, Matrix.add_apply, star_add, h1, Matrix.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    congr 1
    split_ifs <;> simp
  have h2 : ∀ x y : ℝ, star (I * (x : ℂ) * (I * (y : ℂ))) = I * x * (I * y) := fun x y ↦ by
    rw [show I * (x : ℂ) * (I * y) = ((-(x * y) : ℝ) : ℂ) by
      push_cast
      linear_combination (x * y : ℂ) * Complex.I_sq, Complex.star_def, Complex.conj_ofReal]
  have h1 : ∀ x : ℝ, star (I * (x : ℂ)) = -(I * x) := fun x ↦ by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hX₂ (l l' : LatticeLink (ι → ZMod M) ι) :
      (F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) l * (I * torusPush M y (F.γ m) l'))
        0).map star =
      F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) l * (I * torusPush M y (F.γ m) l')) 0 := by
    rw [hR.map_star_torusOpW_zero]
    simp only [h2]
  have hX₁ (l : LatticeLink (ι → ZMod M) ι) :
      (F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) l) 0).map star =
        -F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) l) 0 := by
    rw [hR.map_star_torusOpW_zero]
    simp only [h1]
    exact F.torusOpW_neg _ 0
  rw [torusResolventKernel, Complex.star_def.symm, star_sub, Matrix.star_trace_eq_trace_map_star,
    Matrix.star_trace_eq_trace_map_star, Matrix.map_star_mul, Matrix.map_star_mul,
    Matrix.map_star_mul, Matrix.map_star_mul, Matrix.map_star_inv, hA, hX₂, hX₁, hX₁]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

theorem im_torusResolventKernel_eq_zero (hR : F.HasRealMatrices) (c : ℝ)
    (b b' : LatticeLink (ι → ZMod M) ι) : (F.torusResolventKernel (c : ℂ) b b').im = 0 :=
  Complex.conj_eq_iff_im.1 (conj_torusResolventKernel hR c b b')

variable (F) in
/-- **`m + T_0` is invertible** for `m > 0` when the operator at `B = 0` is the lattice
Laplacian (diagonal dominance on the torus). -/
theorem det_add_torusOp_ne_zero_of_laplace (hF : F.zeroKernel = laplaceKernel ι n) {m : ℝ}
    (hm : 0 < m) :
    ((m : ℂ) • 1 + F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det ≠ 0 := by
  have hrow := F.sum_norm_torusOp_addScalar_zero_le (M := M) hF
  have hc : latticeShift ι < ‖((m + latticeShift ι : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hA : ((m + latticeShift ι : ℝ) : ℂ) • 1 +
      (F.addScalar (-(latticeShift ι : ℂ))).torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ) =
        (m : ℂ) • 1 + F.torusOp 0 := by
    rw [torusOp_addScalar, ← add_assoc, ← add_smul,
      show ((m + latticeShift ι : ℝ) : ℂ) + -(latticeShift ι : ℂ) = (m : ℂ) by push_cast; ring]
  rw [← hA]
  exact Matrix.det_smul_one_add_ne_zero hrow hc

end LinkFamily

end Torus

/-! ### The reference kernel as a combination of total kernels -/

section Combination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A kernel bounded by `C e^{-δ(|x_l|₁ + |x_{l'}|₁)}` is summable over the pairs of links. -/
theorem summable_of_abs_le_exp {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    {C δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ l l', |K l l'| ≤ C * Real.exp (-(δ * (oneNorm l.site + oneNorm l'.site)))) :
    Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ K p.1 p.2 := by
  have h1 := summable_exp_neg_mul_oneNorm_site (ι := ι) hδ
  have h2 := (h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).mul_left C
  refine Summable.of_norm_bounded h2 fun p ↦ ?_
  rw [Real.norm_eq_abs]
  refine (hK p.1 p.2).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 2
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The total kernel on the torus is linear on summable kernels.** -/
theorem torusTotalKernel_add_smul [Finite ι] {M : ℕ} [NeZero M]
    {K₁ K₂ : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (h₁ : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ K₁ p.1 p.2)
    (h₂ : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ K₂ p.1 p.2)
    (α β : ℝ) (b b' : LatticeLink (ι → ZMod M) ι) :
    torusTotalKernel M (fun l l' ↦ α * K₁ l l' + β * K₂ l l') b b' =
      α * torusTotalKernel M K₁ b b' + β * torusTotalKernel M K₂ b b' := by
  have := Fintype.ofFinite ι
  classical
  have h : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      α * K₁ p.1 p.2 + β * K₂ p.1 p.2 := (h₁.mul_left α).add (h₂.mul_left β)
  have hs (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ)
      (hK : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ K p.1 p.2) :
      Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
        if TorusPair M b b' p then K p.1 p.2 else 0 :=
    Summable.of_norm_bounded hK.norm fun p ↦ by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
  rw [torusTotalKernel_eq_tsum h b b', torusTotalKernel_eq_tsum h₁ b b',
    torusTotalKernel_eq_tsum h₂ b b', ← tsum_mul_left, ← tsum_mul_left,
    ← ((hs K₁ h₁).mul_left α).tsum_add ((hs K₂ h₂).mul_left β)]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> simp

end Combination

/-! ### The coarse polarisation tensor -/

section Chart

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {o : List ι}

/-- **The linearised background fields are uniformly summable**: `∑_l ‖h_c(l)‖ ≤ B`, uniformly in
the volume and the coarse link. -/
theorem exists_sum_norm_abelianBackground_single_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
      ∑ l, ‖abelianBackground L N o (Pi.single c (1 : ℂ)) l‖ ≤ B := by
  obtain ⟨Ch, δh, hCh, hδh, hh⟩ := exists_norm_abelianBackground_le (A := ℂ) L ho ho'
  set T := (2 / (1 - Real.exp (-δh))) ^ Fintype.card ι
  have hT : 0 ≤ T := by
    have : Real.exp (-δh) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-δh) := by linarith
    positivity
  refine ⟨Ch * (Fintype.card ι * T), by positivity, fun N _ c ↦ ?_⟩
  have hsingle (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖abelianBackground L N o (Pi.single c (1 : ℂ)) l‖ ≤
        Ch * Real.exp (-(δh * torusDist (torusBlockCenter L N c.site) l.site)) := by
    refine (hh N _ l).trans (le_of_eq ?_)
    rw [Finset.sum_eq_single c (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, norm_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ c) h), Pi.single_eq_same, norm_one, mul_one,
      torusDist_comm]
  calc ∑ l, ‖abelianBackground L N o (Pi.single c (1 : ℂ)) l‖
      ≤ ∑ l : LatticeLink (ι → ZMod (L * N)) ι,
          Ch * Real.exp (-(δh * torusDist (torusBlockCenter L N c.site) l.site)) :=
        Finset.sum_le_sum fun l _ ↦ hsingle l
    _ = Ch * (Fintype.card ι *
          ∑ x, Real.exp (-(δh * torusDist (torusBlockCenter L N c.site) x))) := by
        rw [← Finset.mul_sum, sum_link_site
          (fun x ↦ Real.exp (-(δh * torusDist (torusBlockCenter L N c.site) x)))]
    _ ≤ Ch * (Fintype.card ι * T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_exp_neg_mul_torusDist_le _ hδh) (Nat.cast_nonneg _)) hCh

/-- **The coarse reference Hessian is the polarisation tensor of the coarse reference
functional, up to `C e^{-θ N}`.** For the background field `ψ` of the holomorphic Wilson action
(`A = ℂ`, `τ = id`) and the coarse functional
`b ↦ -½ log (u₁ det (m + D²_W(ψ b))) + log (u₂ det (m + Δ₀(q ψ b)))`
(`D²_W` the Hermitian Feynman-gauge family, `Δ₀` the Faddeev–Popov family, `u_i` any units putting
the determinants at `0` in the slit plane), its polarisation tensor between the coarse links
`c₁`, `c₂` differs from `coarseReferenceKernel L N o q c m c₁ c₂` by at most `C e^{-θ N}`, with
`C`, `θ > 0` independent of `N`, of the chart, of the units and of the links. -/
theorem exists_norm_polarization_sub_coarseReferenceKernel_le (L : ℕ) [NeZero L]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (q c : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ C θ : ℝ, 0 < θ ∧ ∀ (N : ℕ) [NeZero N]
      {ψ : (LatticeLink (ι → ZMod N) ι → ℂ) →
        axialFields ℂ L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → ℂ)},
      IsBackgroundFieldChart ℂ L N o (ContinuousLinearMap.id ℂ ℂ) ψ → ∀ {u₁ u₂ : ℂ},
      u₁ * ((m : ℂ) • 1 + (feynmanFamily q c).herm.torusOp
        (0 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)).det ∈ Complex.slitPlane →
      u₂ * ((m : ℂ) • 1 + (ghostFamily ι).torusOp
        (0 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)).det ∈ Complex.slitPlane →
      ∀ c₁ c₂ : LatticeLink (ι → ZMod N) ι,
        ‖polarization (fun b ↦ -(1 / 2) * (feynmanFamily q c).herm.torusLogDet (m : ℂ) u₁
            ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ) +
          (ghostFamily ι).torusLogDet (m : ℂ) u₂
            ((q : ℂ) • ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ))) c₁ 1 c₂ 1 -
          coarseReferenceKernel L N o q c m c₁ c₂‖ ≤ C * Real.exp (-(θ * N)) := by
  obtain ⟨Cg, θg, hθg, hg⟩ :=
    (feynmanFamily (ι := ι) q c).herm.exists_abs_re_torusResolventKernel_sub_torusTotalKernel_le
      (zeroKernel_feynmanFamily_herm q c) hm
  obtain ⟨Ch, θh, hθh, hh⟩ :=
    (ghostFamily ι).exists_abs_re_torusResolventKernel_sub_torusTotalKernel_le
      zeroKernel_ghostFamily hm
  obtain ⟨B, hB, hBs⟩ := exists_sum_norm_abelianBackground_single_le (ι := ι) L ho ho'
  obtain ⟨δg, hδg, Dg, -, hDg⟩ := (feynmanFamily (ι := ι) q c).herm.exists_abs_properTimeKernel_le
    (zeroNorm_feynman_le q c) hm
  obtain ⟨δh, hδh, Dh, -, hDh⟩ := (ghostFamily ι).exists_abs_properTimeKernel_le
    zeroNorm_ghost_le hm
  have hsg := summable_of_abs_le_exp hδg hDg
  have hsh := summable_of_abs_le_exp hδh hDh
  set θ := min θg θh
  have hθ : 0 < θ := lt_min hθg hθh
  set E := 1 / 2 * |Cg| + q ^ 2 * |Ch|
  refine ⟨E * B ^ 2, θ, hθ, fun N _ ψ hψ u₁ u₂ h₁ h₂ c₁ c₂ ↦ ?_⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hNM : (N : ℝ) ≤ ((L * N : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp (θ' : ℝ) (hθ' : θ ≤ θ') :
      Real.exp (-(θ' * ((L * N : ℕ) : ℝ))) ≤ Real.exp (-(θ * N)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact mul_le_mul hθ' hNM (Nat.cast_nonneg _) (hθ.le.trans hθ')
  have hdiff (l l' : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖(-(1 / 2) * (feynmanFamily q c).herm.torusResolventKernel (m : ℂ) l l' +
        (q : ℂ) ^ 2 * (ghostFamily ι).torusResolventKernel (m : ℂ) l l') -
          (torusReferenceKernel (L * N) q c m l l' : ℂ)‖ ≤ E * Real.exp (-(θ * N)) := by
    set Rg := (feynmanFamily q c).herm.torusResolventKernel (m : ℂ) l l'
    set Rh := (ghostFamily ι).torusResolventKernel (m : ℂ) l l'
    have hRg : Rg = (Rg.re : ℂ) := Complex.ext rfl (by
      simp [Rg, LinkFamily.im_torusResolventKernel_eq_zero
        (hasRealMatrices_feynmanFamily_herm q c)])
    have hRh : Rh = (Rh.re : ℂ) := Complex.ext rfl (by
      simp [Rh, LinkFamily.im_torusResolventKernel_eq_zero hasRealMatrices_ghostFamily])
    have href : torusReferenceKernel (L * N) q c m l l' =
        -(1 / 2) * torusTotalKernel (L * N) ((feynmanFamily q c).herm.properTimeKernel m) l l' +
          q ^ 2 * torusTotalKernel (L * N) ((ghostFamily ι).properTimeKernel m) l l' :=
      torusTotalKernel_add_smul hsg hsh (-(1 / 2)) (q ^ 2) l l'
    have e : -(1 / 2) * Rg + (q : ℂ) ^ 2 * Rh - (torusReferenceKernel (L * N) q c m l l' : ℂ) =
        ((-(1 / 2) * (Rg.re - torusTotalKernel (L * N)
          ((feynmanFamily q c).herm.properTimeKernel m) l l') +
          q ^ 2 * (Rh.re - torusTotalKernel (L * N) ((ghostFamily ι).properTimeKernel m) l l') :
            ℝ) : ℂ) := by
      rw [href]
      conv_lhs => rw [hRg, hRh]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hg (L * N) l l'
    have h2 := hh (L * N) l l'
    have hq : 0 ≤ q ^ 2 := sq_nonneg q
    calc |-(1 / 2) * (Rg.re - torusTotalKernel (L * N)
          ((feynmanFamily q c).herm.properTimeKernel m) l l') +
          q ^ 2 * (Rh.re - torusTotalKernel (L * N) ((ghostFamily ι).properTimeKernel m) l l')|
        ≤ 1 / 2 * (Cg * Real.exp (-(θg * ((L * N : ℕ) : ℝ)))) +
            q ^ 2 * (Ch * Real.exp (-(θh * ((L * N : ℕ) : ℝ)))) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left h1 (by norm_num)
          · rw [abs_mul, abs_of_nonneg hq]
            exact mul_le_mul_of_nonneg_left h2 hq
      _ ≤ 1 / 2 * (|Cg| * Real.exp (-(θ * N))) + q ^ 2 * (|Ch| * Real.exp (-(θ * N))) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self Cg)
            (hexp θg (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg _)) (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self Ch)
              (hexp θh (min_le_right _ _)) (Real.exp_pos _).le (abs_nonneg _)) hq)
      _ = E * Real.exp (-(θ * N)) := by simp only [E]; ring
  rw [hψ.polarization_sector ho ho' q c h₁ h₂ c₁ c₂, coarseReferenceKernel,
    ← Finset.sum_sub_distrib]
  set h₁' := abelianBackground L N o (Pi.single c₁ (1 : ℂ))
  set h₂' := abelianBackground L N o (Pi.single c₂ (1 : ℂ))
  calc ‖∑ l, ((∑ l', h₁' l * (-(1 / 2) *
          (feynmanFamily q c).herm.torusResolventKernel (m : ℂ) l l' +
          (q : ℂ) ^ 2 * (ghostFamily ι).torusResolventKernel (m : ℂ) l l') * h₂' l') -
        ∑ l', h₁' l * (torusReferenceKernel (L * N) q c m l l' : ℂ) * h₂' l')‖
      ≤ ∑ l, ∑ l', ‖h₁' l‖ * (E * Real.exp (-(θ * N))) * ‖h₂' l'‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ ↦ ?_)
        rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
        gcongr
        exact hdiff l l'
    _ = E * Real.exp (-(θ * N)) * ((∑ l, ‖h₁' l‖) * ∑ l', ‖h₂' l'‖) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        ring
    _ ≤ E * Real.exp (-(θ * N)) * (B * B) := by
        have hE0 : 0 ≤ E := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hBs N c₁) (hBs N c₂)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hB) (by positivity)
    _ = E * B ^ 2 * Real.exp (-(θ * N)) := by ring

end Chart

end LatticeGauge
