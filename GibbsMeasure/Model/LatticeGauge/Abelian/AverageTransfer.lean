/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauMinimizerDecay
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local

/-!
# The straight-line average and the carrier's linearised average differ by a gauge transformation

The carrier's average of the gauge field is the double-contour average of `levelField` /
`averageFrame`; its linearisation at the flat field is `LatticeGauge.linearAverageC`, which in every
real coordinate is the abelian double-contour average `torusBlockAverage`
(`LatticeGauge.map_linearAverageC`). Bałaban's CMP 95 (1.5) uses the straight-line average
`torusLineAverage`. The two **differ by a coarse gradient**,

  `φ (linearAverageC h c) = torusLineAverage (φ ∘ h) c - ∇ (contourPotential (φ ∘ h)) c`

(`map_linearAverageC_eq_torusLineAverage_sub_gradient`, from
`torusBlockAverage_eq_torusLineAverage_sub_gradient`), so neither equals the other; but the
difference is removed by a gauge transformation of the fine field.

**The transfer.** With the centre interpolation `E` (`centreInterp`: `E φ (x) = φ(⌊x⌋) τ(x)`, the
tent `τ` equal to `1` at the centre of the block and decreasing linearly to the block faces,
`centreInterp_torusBlockCenter`) and the contour potential `P` (`contourPotentialₗ`), the gauge
transformation

  `T = 1 + ∇ E P` (`contourTransfer`)

intertwines the averages, `Q_W T = Q_line` (`torusBlockAverage_contourTransfer`,
`toMatrix'_torusBlockAverage_mul_contourTransfer`), and preserves the curl
(`curl_contourTransfer`), since `Q_W ∇χ = ∇(χ ∘ centres)`. Hence the Landau minimiser and the
constrained Green function of the straight-line average transfer to the carrier's average:

* `H_W = T H` is a right inverse of `Q_W`, `Q_W H_W = 1`
  (`toMatrix'_torusBlockAverage_mul_contourTransfer_mul_constrainedMinimizer`), with the curl of
  `H` (`curlMatrix_mul_contourTransfer`);
* `𝔊_W = T 𝔊` has values in `ker Q_W`
  (`toMatrix'_torusBlockAverage_mul_contourTransfer_mul_one_sub`).

`T` maps `{Q_line A = B}` into `{Q_W A = B}` and changes no curl.

**Bounds.** The contour potential is local (`abs_contourPotential_le`: `|P A (z)| ≤ d n M` if
`|A| ≤ M` within `d n` of the centre of `z`), and the tent has the Lipschitz constant `2 / R`,
`R = ⌊n/2⌋ + 1` (`abs_centreInterp_add_single_sub_le`), so `u + ∇ E φ` decays as `u` when
`|φ| ≤ n K e^{-δ d(·, w)}` (`abs_add_gradient_centreInterp_apply_le`) and `T` keeps every coarse
decay with a constant depending on `d` only (`abs_contourTransfer_apply_le`). Hence `T H` and
`T 𝔊` have the bounds of `H` and `𝔊`, uniformly in the level:
`|(T H)(l, c)| ≤ B ℓ⁻¹ e^{-δ d(⌊l⌋, c)}`
(`exists_abs_contourTransfer_mul_constrainedMinimizer_apply_le`) and the block form
`|(T 𝔊 f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m`
(`exists_abs_contourTransfer_mul_one_sub_mulVec_le_of_block`); their curls are those of `H` and
`𝔊` (`curlMatrix_mul_contourTransfer`), bounded by the differences of
`GibbsMeasure.Model.LatticeGauge.Abelian.LandauMinimizerDecay`. For fields with values in a
C⋆-algebra `A` the averages act in every real coordinate
(`map_linearAverageC_eq_torusLineAverage_sub_gradient`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

/-! ### The two averages -/

section Compare

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {n N : ℕ}
  [NeZero n] [NeZero N]

/-- **The carrier's linearised average is the straight-line average up to a coarse gradient**, in
every real coordinate: `φ (Q_W h c) = Q_line (φ ∘ h) c - ∇ (contourPotential (φ ∘ h)) c`. -/
theorem map_linearAverageC_eq_torusLineAverage_sub_gradient (φ : A →L[ℝ] ℝ)
    (h : LatticeLink (ι → ZMod (n * N)) ι → A) (c : LatticeLink (ι → ZMod N) ι) :
    φ (linearAverageC n N h c) = torusLineAverage n N (fun l ↦ φ (h l)) c -
      gradient (Pi.single · 1) (contourPotential n N (fun l ↦ φ (h l))) c := by
  rw [map_linearAverageC, torusBlockAverage_eq_torusLineAverage_sub_gradient]
  rfl

end Compare

/-! ### The gauge transfer -/

section Transfer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

variable (n N) in
/-- **The contour potential as a linear map**: the average over the sites of a block and the
contours of the family of the sums of the field from the centre. -/
noncomputable def contourPotentialₗ :
    (LatticeLink (ι → ZMod (n * N)) ι → ℝ) →ₗ[ℝ] (ι → ZMod N) → ℝ where
  toFun := contourPotential n N
  map_add' A B := by
    funext z
    simp only [contourPotential, Pi.add_apply, pathSum_add, mul_add, sum_add_distrib]
  map_smul' r A := by
    funext z
    simp only [contourPotential, Pi.smul_apply, pathSum_smul, smul_eq_mul, RingHom.id_apply,
      mul_sum]
    exact sum_congr rfl fun m _ ↦ sum_congr rfl fun Γ _ ↦ by ring

variable (n N) in
/-- **The tent of the block centre**: `∏_ν (1 - |o_ν(x)| / R)`, `o(x)` the offset of `x` from the
centre of its block, `R = ⌊n/2⌋ + 1`; it is `1` at the centre and at most `2 / R` on the faces. -/
noncomputable def centreTent (x : ι → ZMod (n * N)) : ℝ :=
  ∏ ν, (1 - |(torusBlockOffset n N x ν : ℝ)| / ((n / 2 : ℕ) + 1 : ℝ))

variable (n N) in
/-- **The centre interpolation**: `E φ (x) = φ(⌊x⌋) τ(x)`, the value of the block at its centre
spread by the tent. -/
noncomputable def centreInterp : ((ι → ZMod N) → ℝ) →ₗ[ℝ] (ι → ZMod (n * N)) → ℝ where
  toFun φ x := φ (torusBlockIndex n N x) * centreTent n N x
  map_add' φ ψ := by
    funext x
    simp only [Pi.add_apply, add_mul]
  map_smul' r φ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

omit [LinearOrder ι] in
theorem centreTent_torusBlockCenter (z : ι → ZMod N) :
    centreTent n N (torusBlockCenter n N z) = 1 := by
  simp [centreTent, torusBlockOffset_torusBlockCenter]

omit [LinearOrder ι] in
/-- **The interpolation takes the given values at the centres.** -/
theorem centreInterp_torusBlockCenter (φ : (ι → ZMod N) → ℝ) (z : ι → ZMod N) :
    centreInterp n N φ (torusBlockCenter n N z) = φ z := by
  change φ (torusBlockIndex n N (torusBlockCenter n N z)) *
    centreTent n N (torusBlockCenter n N z) = φ z
  rw [torusBlockIndex_torusBlockCenter, centreTent_torusBlockCenter, mul_one]

variable (n N) in
/-- **The gauge transfer** `T A = A + ∇ (E (P A))` from the straight-line average to the
double-contour average. -/
noncomputable def contourTransfer :
    (LatticeLink (ι → ZMod (n * N)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (n * N)) ι → ℝ :=
  LinearMap.id + (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)).comp
    ((centreInterp n N).comp (contourPotentialₗ n N))

omit [NeZero n] [NeZero N] in
theorem contourTransfer_apply (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) :
    contourTransfer n N A =
      A + gradient (Pi.single · 1) (centreInterp n N (contourPotential n N A)) :=
  rfl

/-- **The transfer intertwines the averages**: `Q_W (T A) = Q_line A`. -/
theorem torusBlockAverage_contourTransfer (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) :
    torusBlockAverage n N (contourTransfer n N A) = torusLineAverage n N A := by
  have hc : (centreInterp n N (contourPotential n N A)) ∘ torusBlockCenter n N =
      contourPotential n N A :=
    funext fun z ↦ centreInterp_torusBlockCenter _ z
  rw [contourTransfer_apply, map_add, torusBlockAverage_gradient, hc,
    torusBlockAverage_eq_torusLineAverage_sub_gradient, sub_add_cancel]

omit [NeZero n] [NeZero N] in
/-- **The transfer preserves the curl.** -/
theorem curl_contourTransfer (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) :
    curl (Pi.single · 1) (contourTransfer n N A) = curl (Pi.single · 1) A := by
  rw [contourTransfer_apply, map_add, curl_gradient, add_zero]

/-- `Q_W T = Q_line` as matrices. -/
theorem toMatrix'_torusBlockAverage_mul_contourTransfer :
    LinearMap.toMatrix' (torusBlockAverage (ι := ι) n N) *
        LinearMap.toMatrix' (contourTransfer (ι := ι) n N) =
      LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) := by
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  exact LinearMap.ext fun A ↦ torusBlockAverage_contourTransfer A

/-- `curl T = curl` as matrices. -/
theorem curlMatrix_mul_contourTransfer :
    curlMatrix ι (n * N) * LinearMap.toMatrix' (contourTransfer (ι := ι) n N) =
      curlMatrix ι (n * N) := by
  rw [curlMatrix, ← LinearMap.toMatrix'_comp]
  congr 1
  exact LinearMap.ext fun A ↦ curl_contourTransfer A

variable (ι) in
/-- **The transferred Landau minimiser is a right inverse of the carrier's average**:
`Q_W (T H) = 1`, `H = constrainedMinimizer 𝒜⁻¹ Q_line`. -/
theorem toMatrix'_torusBlockAverage_mul_contourTransfer_mul_constrainedMinimizer {a : ℝ}
    (ha : 0 < a) :
    LinearMap.toMatrix' (torusBlockAverage (ι := ι) n N) *
        (LinearMap.toMatrix' (contourTransfer (ι := ι) n N) *
          constrainedMinimizer (lineLandauForm ι n N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))) = 1 := by
  rw [← Matrix.mul_assoc, toMatrix'_torusBlockAverage_mul_contourTransfer,
    mul_constrainedMinimizer_inv_lineLandauForm ι ha]

variable (ι) in
/-- **The transferred constrained Green function has values in `ker Q_W`**:
`Q_W (T (1 - H Q_line) 𝒜⁻¹) = 0`. -/
theorem toMatrix'_torusBlockAverage_mul_contourTransfer_mul_one_sub {a : ℝ} (ha : 0 < a) :
    LinearMap.toMatrix' (torusBlockAverage (ι := ι) n N) *
        (LinearMap.toMatrix' (contourTransfer (ι := ι) n N) *
          ((1 - constrainedMinimizer (lineLandauForm ι n N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) *
              LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) *
            (lineLandauForm ι n N a)⁻¹)) = 0 := by
  rw [← Matrix.mul_assoc, toMatrix'_torusBlockAverage_mul_contourTransfer,
    mul_one_sub_constrainedMinimizer_mul_inv_lineLandauForm ι ha]

end Transfer

/-! ### Bounds of the transfer -/

section Bounds

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

/-- **The contour potential is local**: if `|A| ≤ M` on the links based within `d n` of the centre
of the block `z`, then `|P A (z)| ≤ d n M`. -/
theorem abs_contourPotential_le {A : LatticeLink (ι → ZMod (n * N)) ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (z : ι → ZMod N)
    (hA : ∀ l : LatticeLink (ι → ZMod (n * N)) ι,
      torusDist l.site (torusBlockCenter n N z) ≤ Fintype.card ι * n → |A l| ≤ M) :
    |contourPotential n N A z| ≤ Fintype.card ι * n * M := by
  have hpath : ∀ m ∈ (blockOffsets n : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily m,
      |pathSum (Pi.single · 1) A (torusBlockCenter n N z) Γ| ≤ Fintype.card ι * n * M := by
    intro m hm Γ hΓ
    have hlen := length_le_of_mem_contourFamily hm hΓ
    have hlen' : (Γ.length : ℝ) ≤ Fintype.card ι * n := by exact_mod_cast hlen
    have h := norm_pathSum_le (e := (Pi.single · 1)) (A := A) (x := torusBlockCenter n N z)
      (w := Γ) (ε := M) fun l hl ↦ by
        rw [Real.norm_eq_abs]
        exact hA l ((LatticeGauge.torusDist_le_of_mem_pathLinks hl).trans hlen')
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hlen' hM)
  have hn : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos n)) _
  rw [contourPotential]
  calc |∑ m ∈ blockOffsets n, ((n : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
          pathSum (Pi.single · 1) A (torusBlockCenter n N z) Γ|
      ≤ ∑ m ∈ blockOffsets n, ((n : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ * (Fintype.card ι * n * M) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
        rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun Γ hΓ ↦ ?_)) (inv_pos.2 hn).le
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hpath m hm Γ hΓ) (by positivity)
    _ = Fintype.card ι * n * M := by
        have hc : ∀ m : ι → ℤ, ∑ Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
            (Fintype.card ι * n * M) = Fintype.card ι * n * M := fun m ↦ by
          have hpos := card_contourFamily_pos (ι := ι) m
          rw [← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]
        simp only [hc]
        exact sum_blockOffsets_inv_pow _

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
/-- The offsets from the centre are at most `⌊n/2⌋` in absolute value, for every side `n` (the
real form of `LatticeGauge.abs_torusBlockOffset_le`, which assumes `n` odd). -/
theorem abs_intCast_torusBlockOffset_le (x : ι → ZMod (n * N)) (κ : ι) :
    |(torusBlockOffset n N x κ : ℝ)| ≤ (n / 2 : ℕ) := by
  have h := Nat.mod_lt (x κ).val (NeZero.pos n)
  have h2 : n - 1 ≤ 2 * (n / 2) := by omega
  have h3 : (torusBlockOffset n N x κ) ≤ (n / 2 : ℕ) ∧
      -((n / 2 : ℕ) : ℤ) ≤ torusBlockOffset n N x κ := by
    simp only [torusBlockOffset]
    omega
  have h4 : ((torusBlockOffset n N x κ : ℤ) : ℝ) ≤ (((n / 2 : ℕ) : ℤ) : ℝ) := Int.cast_le.2 h3.1
  have h5 : ((-((n / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((torusBlockOffset n N x κ : ℤ) : ℝ) :=
    Int.cast_le.2 h3.2
  rw [Int.cast_natCast] at h4
  rw [Int.cast_neg, Int.cast_natCast] at h5
  rw [abs_le]
  exact ⟨h5, h4⟩

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
/-- The factor of the tent in one direction. -/
theorem tentFactor_mem (x : ι → ZMod (n * N)) (κ : ι) :
    0 ≤ 1 - |(torusBlockOffset n N x κ : ℝ)| / ((n / 2 : ℕ) + 1 : ℝ) ∧
      1 - |(torusBlockOffset n N x κ : ℝ)| / ((n / 2 : ℕ) + 1 : ℝ) ≤ 1 := by
  have hR : (0 : ℝ) < (n / 2 : ℕ) + 1 := by positivity
  have h := abs_intCast_torusBlockOffset_le (n := n) (N := N) x κ
  constructor
  · rw [sub_nonneg, div_le_one hR]
    linarith
  · have : 0 ≤ |(torusBlockOffset n N x κ : ℝ)| / ((n / 2 : ℕ) + 1 : ℝ) := by positivity
    linarith

omit [LinearOrder ι] [NeZero N] in
theorem centreTent_nonneg (x : ι → ZMod (n * N)) : 0 ≤ centreTent n N x :=
  prod_nonneg fun κ _ ↦ (tentFactor_mem x κ).1

omit [LinearOrder ι] [NeZero N] in
theorem centreTent_le_one (x : ι → ZMod (n * N)) : centreTent n N x ≤ 1 :=
  prod_le_one₀ (fun κ _ ↦ (tentFactor_mem x κ).1) fun κ _ ↦ (tentFactor_mem x κ).2

omit [Fintype ι] [LinearOrder ι] in
/-- One step of the torus in the direction `ν` either stays in the block, advancing the offset by
one, or crosses a face from the last offset to the first. -/
theorem val_add_single_cases [DecidableEq ι] (x : ι → ZMod (n * N)) (ν : ι) :
    ((x ν).val % n + 1 < n ∧ ((x + Pi.single ν 1 : ι → ZMod (n * N)) ν).val = (x ν).val + 1) ∨
      ((x ν).val % n + 1 = n ∧ ((x + Pi.single ν 1 : ι → ZMod (n * N)) ν).val % n = 0) := by
  have hw : ((x + Pi.single ν 1 : ι → ZMod (n * N)) ν).val = ((x ν).val + 1) % (n * N) := by
    rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hv := (x ν).val_lt
  have hn := NeZero.pos n
  have hmod := Nat.mod_lt (x ν).val hn
  rw [hw]
  by_cases h : (x ν).val % n + 1 < n
  · left
    refine ⟨h, Nat.mod_eq_of_lt ?_⟩
    by_contra hge
    have heq : (x ν).val + 1 = n * N := by omega
    have h1 : ((x ν).val + 1) % n = (x ν).val % n + 1 := by
      have hn1 : 1 < n := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt h]
    rw [heq, Nat.mul_mod_right] at h1
    omega
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro N rfl), Nat.add_mod]
    have : (x ν).val % n = n - 1 := by omega
    rw [this]
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel hn, Nat.mod_self]
    · have : n = 1 := by omega
      subst this
      simp

omit [LinearOrder ι] in
/-- **The centre interpolation is Lipschitz at the block scale**: with `R = ⌊n/2⌋ + 1`,
`|E φ (x + e_ν) - E φ (x)| ≤ (2 / R) (|φ(⌊x + e_ν⌋)| + |φ(⌊x⌋)|)`. -/
theorem abs_centreInterp_add_single_sub_le [DecidableEq ι] (φ : (ι → ZMod N) → ℝ)
    (x : ι → ZMod (n * N)) (ν : ι) :
    |centreInterp n N φ (x + Pi.single ν 1) - centreInterp n N φ x| ≤
      2 / ((n / 2 : ℕ) + 1 : ℝ) *
        (|φ (torusBlockIndex n N (x + Pi.single ν 1))| + |φ (torusBlockIndex n N x)|) := by
  set R : ℝ := (n / 2 : ℕ) + 1 with hRdef
  have hR : 0 < R := by positivity
  set y : ι → ZMod (n * N) := x + Pi.single ν 1
  set f : ι → (ι → ZMod (n * N)) → ℝ := fun κ w ↦ 1 - |(torusBlockOffset n N w κ : ℝ)| / R
  have htent : ∀ w, centreTent n N w = f ν w * ∏ κ ∈ univ.erase ν, f κ w := fun w ↦
    (mul_prod_erase univ (fun κ ↦ f κ w) (mem_univ ν)).symm
  have hrest : ∀ w, 0 ≤ ∏ κ ∈ univ.erase ν, f κ w ∧ ∏ κ ∈ univ.erase ν, f κ w ≤ 1 := fun w ↦
    ⟨prod_nonneg fun κ _ ↦ (tentFactor_mem w κ).1,
      prod_le_one₀ (fun κ _ ↦ (tentFactor_mem w κ).1) fun κ _ ↦ (tentFactor_mem w κ).2⟩
  have hoff : ∀ κ, κ ≠ ν → torusBlockOffset n N y κ = torusBlockOffset n N x κ := fun κ hκ ↦ by
    simp only [torusBlockOffset, y, Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
  have hrest_eq : ∏ κ ∈ univ.erase ν, f κ y = ∏ κ ∈ univ.erase ν, f κ x :=
    prod_congr rfl fun κ hκ ↦ by simp only [f, hoff κ (ne_of_mem_erase hκ)]
  have hE : ∀ w, centreInterp n N φ w = φ (torusBlockIndex n N w) * centreTent n N w :=
    fun w ↦ rfl
  have hn := NeZero.pos n
  have hφ0 : 0 ≤ |φ (torusBlockIndex n N y)| + |φ (torusBlockIndex n N x)| := by positivity
  rcases val_add_single_cases (n := n) (N := N) x ν with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the step stays in the block
    set v := (x ν).val
    have hdecomp := Nat.div_add_mod v n
    have hdiv : (v + 1) / n = v / n := by
      rw [show v + 1 = n * (v / n) + (v % n + 1) by omega, Nat.mul_add_div hn,
        Nat.div_eq_of_lt h1, add_zero]
    have hmod : (v + 1) % n = v % n + 1 := by
      rw [show v + 1 = n * (v / n) + (v % n + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hidx : torusBlockIndex n N y = torusBlockIndex n N x := by
      funext κ
      by_cases hκ : κ = ν
      · subst hκ
        simp only [torusBlockIndex, y]
        rw [h2, hdiv]
      · simp only [torusBlockIndex, y, Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
    have hoffν : (torusBlockOffset n N y ν : ℝ) = torusBlockOffset n N x ν + 1 := by
      simp only [torusBlockOffset, y]
      rw [h2, hmod]
      push_cast
      ring
    have hfν : |f ν y - f ν x| ≤ 1 / R := by
      simp only [f, hoffν]
      rw [show 1 - |(torusBlockOffset n N x ν : ℝ) + 1| / R -
          (1 - |(torusBlockOffset n N x ν : ℝ)| / R) =
          (|(torusBlockOffset n N x ν : ℝ)| - |(torusBlockOffset n N x ν : ℝ) + 1|) / R by ring,
        abs_div, abs_of_pos hR]
      gcongr
      have := abs_abs_sub_abs_le_abs_sub (torusBlockOffset n N x ν : ℝ)
        ((torusBlockOffset n N x ν : ℝ) + 1)
      simpa using this
    rw [hE, hE, hidx, htent, htent, hrest_eq, ← mul_sub, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg (hrest x).1]
    calc |φ (torusBlockIndex n N x)| * (|f ν y - f ν x| * ∏ κ ∈ univ.erase ν, f κ x)
        ≤ |φ (torusBlockIndex n N x)| * (1 / R * 1) := by
          gcongr
          · exact (hrest x).1
          · exact (hrest x).2
      _ ≤ 2 / R * (|φ (torusBlockIndex n N x)| + |φ (torusBlockIndex n N x)|) := by
          have : 0 ≤ |φ (torusBlockIndex n N x)| := abs_nonneg _
          field_simp
          linarith
  · -- the step crosses a face
    have hfx : f ν x ≤ 2 / R := by
      have ho : (torusBlockOffset n N x ν : ℝ) = (n : ℝ) - 1 - (n / 2 : ℕ) := by
        simp only [torusBlockOffset, Int.cast_sub, Int.cast_natCast]
        rw [show (x ν).val % n = n - 1 by omega, Nat.cast_sub hn, Nat.cast_one]
      have hge : ((n / 2 : ℕ) : ℝ) - 1 ≤ (n : ℝ) - 1 - (n / 2 : ℕ) := by
        have h3 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h3' : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast h3
        linarith
      have habs : (n : ℝ) - 1 - (n / 2 : ℕ) ≤ |(n : ℝ) - 1 - (n / 2 : ℕ)| := le_abs_self _
      have hRo : R ≤ 2 + |(n : ℝ) - 1 - (n / 2 : ℕ)| := by rw [hRdef]; linarith
      simp only [f, ho]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hR]
      linarith
    have hfy : f ν y ≤ 2 / R := by
      have ho : (torusBlockOffset n N y ν : ℝ) = -((n / 2 : ℕ) : ℝ) := by
        simp only [torusBlockOffset, y, Int.cast_sub, Int.cast_natCast]
        rw [h2]
        simp
      simp only [f, ho, abs_neg, Nat.abs_cast]
      rw [show (1 : ℝ) - ((n / 2 : ℕ) : ℝ) / R = 1 / R by rw [hRdef]; field_simp; ring]
      gcongr
      norm_num
    have hty : centreTent n N y ≤ 2 / R := by
      rw [htent]
      calc f ν y * ∏ κ ∈ univ.erase ν, f κ y ≤ f ν y * 1 :=
            mul_le_mul_of_nonneg_left (hrest y).2 (tentFactor_mem y ν).1
        _ ≤ 2 / R := by rw [mul_one]; exact hfy
    have htx : centreTent n N x ≤ 2 / R := by
      rw [htent]
      calc f ν x * ∏ κ ∈ univ.erase ν, f κ x ≤ f ν x * 1 :=
            mul_le_mul_of_nonneg_left (hrest x).2 (tentFactor_mem x ν).1
        _ ≤ 2 / R := by rw [mul_one]; exact hfx
    rw [hE, hE]
    calc |φ (torusBlockIndex n N y) * centreTent n N y -
          φ (torusBlockIndex n N x) * centreTent n N x|
        ≤ |φ (torusBlockIndex n N y)| * centreTent n N y +
            |φ (torusBlockIndex n N x)| * centreTent n N x := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (centreTent_nonneg y),
            abs_of_nonneg (centreTent_nonneg x)]
      _ ≤ |φ (torusBlockIndex n N y)| * (2 / R) + |φ (torusBlockIndex n N x)| * (2 / R) := by
          gcongr
      _ = _ := by ring

omit [LinearOrder ι] in
/-- Coarse distance of the blocks of two sites within `r` of each other:
`d(⌊x⌋, ⌊y⌋) ≤ r / n + d`. -/
theorem torusDist_torusBlockIndex_le_of_le {x y : ι → ZMod (n * N)} {r : ℝ}
    (h : torusDist x y ≤ r) :
    torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) ≤ r / n + Fintype.card ι := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 := mul_torusDist_torusBlockIndex_le (n := n) (N := N) x y
  rw [div_add' _ _ _ hn.ne', le_div_iff₀ hn]
  nlinarith

/-- **The gradient of an interpolated coarse potential keeps a coarse decay**: if
`|u(l)| ≤ C e^{-δ d(⌊l⌋, w)}` and `|φ(z)| ≤ n K e^{-δ d(z, w)}`, then
`|u(l) + ∇(E φ)(l)| ≤ (C + 4 K (e^{(d+1) δ} + 1)) e^{-δ d(⌊l⌋, w)}`. -/
theorem abs_add_gradient_centreInterp_apply_le {u : LatticeLink (ι → ZMod (n * N)) ι → ℝ}
    {φ : (ι → ZMod N) → ℝ} {C K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (w : ι → ZMod N)
    (hu : ∀ l, |u l| ≤ C * Real.exp (-(δ * torusDist (linkBlock n N l) w)))
    (hφ : ∀ z, |φ z| ≤ n * K * Real.exp (-(δ * torusDist z w)))
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    |u l + gradient (Pi.single · 1) (centreInterp n N φ) l| ≤
      (C + 4 * K * (Real.exp (δ * (Fintype.card ι + 1)) + 1)) *
        Real.exp (-(δ * torusDist (linkBlock n N l) w)) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set R : ℝ := (n / 2 : ℕ) + 1
  have hR : 0 < R := by positivity
  have hnR : (n : ℝ) ≤ 2 * R := by
    have h := Nat.lt_mul_div_succ n (by norm_num : 0 < 2)
    have h' : (n : ℝ) < 2 * ((n / 2 : ℕ) + 1 : ℕ) := by exact_mod_cast h
    push_cast at h'
    linarith
  set z₁ := linkBlock n N l
  set z₂ := torusBlockIndex n N (l.site + Pi.single l.dir 1)
  set D₁ := torusDist z₁ w
  -- the two blocks of the link
  have hz₁₂ : torusDist z₂ z₁ ≤ d + 1 := by
    have h := torusDist_torusBlockIndex_le_of_le (n := n) (N := N)
      (by rw [torusDist_comm]; exact torusDist_add_single_le l.site l.dir :
        torusDist (l.site + Pi.single l.dir 1) l.site ≤ 1)
    have h1n : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast NeZero.pos n
    simp only [z₁, linkBlock]
    linarith
  have hD₂ : Real.exp (-(δ * torusDist z₂ w)) ≤ Real.exp (δ * (d + 1)) * Real.exp (-(δ * D₁)) := by
    have htri := torusDist_triangle z₁ z₂ w
    rw [torusDist_comm z₁ z₂] at htri
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hz₁₂ hδ, mul_le_mul_of_nonneg_left htri hδ]
  have hgrad : gradient (Pi.single · 1) (centreInterp n N φ) l =
      centreInterp n N φ (l.site + Pi.single l.dir 1) - centreInterp n N φ l.site := by
    rw [gradient_apply]
    rfl
  have hE := abs_centreInterp_add_single_sub_le (n := n) (N := N) φ l.site l.dir
  rw [hgrad]
  calc |u l + (centreInterp n N φ (l.site + Pi.single l.dir 1) - centreInterp n N φ l.site)|
      ≤ |u l| + 2 / R * (|φ z₂| + |φ z₁|) := (abs_add_le _ _).trans (add_le_add_right hE _)
    _ ≤ C * Real.exp (-(δ * D₁)) + 2 / R * (n * K * Real.exp (-(δ * torusDist z₂ w)) +
          n * K * Real.exp (-(δ * D₁))) := by
        gcongr
        · exact hu l
        · exact hφ z₂
        · exact hφ z₁
    _ ≤ C * Real.exp (-(δ * D₁)) + 2 / R * (n * K * (Real.exp (δ * (d + 1)) *
          Real.exp (-(δ * D₁))) + n * K * Real.exp (-(δ * D₁))) := by gcongr
    _ = C * Real.exp (-(δ * D₁)) + (2 * n / R) * K * (Real.exp (δ * (d + 1)) + 1) *
          Real.exp (-(δ * D₁)) := by ring
    _ ≤ C * Real.exp (-(δ * D₁)) + 4 * K * (Real.exp (δ * (d + 1)) + 1) *
          Real.exp (-(δ * D₁)) := by
        gcongr
        rw [div_le_iff₀ hR]
        linarith
    _ = _ := by simp only [d]; ring

/-- **The transfer keeps a coarse decay**: if `|u(l)| ≤ C e^{-δ d(⌊l⌋, w)}` then
`|(T u)(l)| ≤ C (1 + 4 d e^{2 d δ} (e^{(d+1) δ} + 1)) e^{-δ d(⌊l⌋, w)}`. -/
theorem abs_contourTransfer_apply_le {u : LatticeLink (ι → ZMod (n * N)) ι → ℝ} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (w : ι → ZMod N)
    (hu : ∀ l, |u l| ≤ C * Real.exp (-(δ * torusDist (linkBlock n N l) w)))
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    |contourTransfer n N u l| ≤ C * (1 + 4 * Fintype.card ι * Real.exp (δ * (2 * Fintype.card ι)) *
      (Real.exp (δ * (Fintype.card ι + 1)) + 1)) *
        Real.exp (-(δ * torusDist (linkBlock n N l) w)) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  -- the contour potential near a block
  have hP : ∀ z : ι → ZMod N, |contourPotential n N u z| ≤
      n * (d * (C * Real.exp (δ * (2 * d)))) * Real.exp (-(δ * torusDist z w)) := fun z ↦ by
    refine (abs_contourPotential_le
      (M := C * Real.exp (δ * (2 * d)) * Real.exp (-(δ * torusDist z w))) (by positivity) z
      fun l' hl' ↦ (hu l').trans ?_).trans (le_of_eq (by ring))
    have hz : torusDist z (linkBlock n N l') ≤ 2 * d := by
      have h := torusDist_torusBlockIndex_le_of_le (n := n) (N := N)
        (by rw [torusDist_comm]; exact hl' : torusDist (torusBlockCenter n N z) l'.site ≤ d * n)
      rw [torusBlockIndex_torusBlockCenter] at h
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
      have : d * n / n = d := by field_simp
      simp only [linkBlock]
      linarith
    have htri := torusDist_triangle z (linkBlock n N l') w
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hz hδ, mul_le_mul_of_nonneg_left htri hδ]
  have h := abs_add_gradient_centreInterp_apply_le (by positivity) hδ w hu hP l
  have hT : contourTransfer n N u l =
      u l + gradient (Pi.single · 1) (centreInterp n N (contourPotential n N u)) l := by
    rw [contourTransfer_apply]
    rfl
  rw [hT]
  refine h.trans (le_of_eq ?_)
  simp only [d]
  ring

end Bounds

/-! ### The transferred operators -/

section Transferred

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The transferred Landau minimiser decays at the block scale**:
`|(T H)(l, c)| ≤ B ℓ^{-1} e^{-δ d(⌊l⌋, c)}`, uniformly in `k` and `N`. -/
theorem exists_abs_contourTransfer_mul_constrainedMinimizer_apply_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (l : LatticeLink (ι → ZMod (L ^ k * N)) ι) (c : LatticeLink (ι → ZMod N) ι),
      |(LinearMap.toMatrix' (contourTransfer (ι := ι) (L ^ k) N) *
          constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))) l c| ≤
        B / (L : ℝ) ^ k * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) c.site)) := by
  obtain ⟨BH, δH, hBH, hδH, hH⟩ :=
    exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le ι hL ha
  set d : ℝ := (Fintype.card ι : ℝ)
  set K := 1 + 4 * d * Real.exp (δH * (2 * d)) * (Real.exp (δH * (d + 1)) + 1)
  refine ⟨BH * K, δH, by positivity, hδH, fun k N _ l c ↦ ?_⟩
  set H := constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
    (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))
  have hcol : (LinearMap.toMatrix' (contourTransfer (ι := ι) (L ^ k) N) * H) l c =
      contourTransfer (L ^ k) N (fun l' ↦ H l' c) l := by
    rw [← LinearMap.toMatrix'_mulVec, mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol]
  have h := abs_contourTransfer_apply_le (n := L ^ k) (N := N) (u := fun l' ↦ H l' c)
    (C := BH / (L : ℝ) ^ k) (by positivity) hδH.le c.site (fun l' ↦ hH k N l' c) l
  refine h.trans (le_of_eq ?_)
  simp only [K, d]
  ring

variable (ι) in
/-- **The transferred constrained Green function has the block form**:
`|(T 𝔊 f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m` for `f` supported on the links based in the block `z'`
with `|f| ≤ m`, uniformly in `k` and `N`. -/
theorem exists_abs_contourTransfer_mul_one_sub_mulVec_le_of_block [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z' : ι → ZMod N)
      (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l, |((LinearMap.toMatrix' (contourTransfer (ι := ι) (L ^ k) N) *
          ((1 - constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
              LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
            (lineLandauForm ι (L ^ k) N a)⁻¹)) *ᵥ f) l| ≤
        B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  obtain ⟨B𝔊, δ𝔊, hB𝔊, hδ𝔊, h𝔊⟩ :=
    exists_abs_one_sub_constrainedMinimizer_mul_inv_lineLandauForm_mulVec_le_of_block ι hL ha
  set d : ℝ := (Fintype.card ι : ℝ)
  set K := 1 + 4 * d * Real.exp (δ𝔊 * (2 * d)) * (Real.exp (δ𝔊 * (d + 1)) + 1)
  refine ⟨B𝔊 * K, δ𝔊, by positivity, hδ𝔊, fun k N _ z' f m hf hm l ↦ ?_⟩
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm l)
  set G := (1 - constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
    (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
      LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
    (lineLandauForm ι (L ^ k) N a)⁻¹
  have hvec : ((LinearMap.toMatrix' (contourTransfer (ι := ι) (L ^ k) N) * G) *ᵥ f) l =
      contourTransfer (L ^ k) N (G *ᵥ f) l := by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  rw [hvec]
  have h := abs_contourTransfer_apply_le (n := L ^ k) (N := N) (u := G *ᵥ f)
    (C := B𝔊 * ((L : ℝ) ^ k) ^ 2 * m) (by positivity) hδ𝔊.le z'
    (fun l' ↦ (h𝔊 k N z' f m hf hm l').trans (le_of_eq (by ring))) l
  refine h.trans (le_of_eq ?_)
  simp only [K, d]
  ring

end Transferred

end LatticeGauge.Abelian
