/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.CurvatureFrame
public import GibbsMeasure.Model.LatticeGauge.TowerTwistBound
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMajorant

/-!
# The constant curvature background on the read region of a coarse link

On the tower of tori `(ℤ/n_j)^ι`, `n_j = L^j N`, the continued source chart on a link `c` of
level `i` reads, at a level `j ≥ i`, the links of `towerBlockPairLinks L N c j`: those whose end
points lie in the blocks of `c₋` and `c₊` (`towerNewCoordC_apply_congr_of_towerIndex`). For a
link `c` within `R` of the origin (`(c₋)_ν + 2 ≤ R`), the averaged constant curvature fields on
these links are bounded explicitly, by a bound independent of the volume `N`; its twist term
`L^{K-j} |c₀_μ|` grows with the depth `K - j` unless `c₀ = 0`.

* `val_lt_and_torusWrap_eq_zero_of_mem_towerBlockPairLinks`: if `(c₋)_ν + 2 ≤ R < n_i` for every
  `ν`, the sites of the read links of level `j` have coordinates `< L^{j-i} R` in the fundamental
  domain `[0, n_j)^ι`, and the read links do not cross its seam (`torusWrap l = 0`);
* `torusCurvatureField_of_torusWrap_eq_zero`: off the seam the torus field is `θ(x̃, e_μ) + c_μ`;
* `abs_torusCurvatureField_towerTwist_le_of_mem_towerBlockPairLinks`: on those links the field of
  level `j` of the tower of averages of `T_{θ,c₀,κ}` is at most
  `L^{K-j} |c₀_μ| + A Θ L^{2K-i-j}`, `A = |ι| R + (2 |ι| L² + 2 c_L) / (L (L - 1))`,
  `c_L = loopFluxConst ι L`, `Θ` a bound on the entries `|θ(e_ν, e_κ)|`
  (`abs_linearCurvatureField_zero_le`, `abs_towerTwist_le`);
* `exists_levelFieldN_curvatureBackground_eq_of_mem_towerBlockPairLinks`: hence, with the flux
  quantized and `|s| 2Θ ‖t₀‖ L^{2K} ≤ π / (2 (c_L + 1))` (the regime in which the loops of the
  averages of every level `j ≤ K` stay within `π`), the averaged field of level `j` of the
  background `U_s = exp (i T_{sθ, sc₀, 0} t₀)` is `exp (i β t₀)` on every read link of level `j`
  of a link `c` within `R` of the origin, `|β| ≤ |s| (L^{K-j} |c₀_μ| + A Θ L^{2K-i-j})`. With
  `c₀ = 0` and `θ = f / (2 ℓ²)`, `ℓ = L^{K-i}` (so `Θ = max |f| / (2 ℓ²)`), this is
  `|β| ≤ A |s| (max |f| / 2) L^{i-j}`, geometric in the number `j - i` of levels between the row
  and the read link; at this reading the regime is `|s| max |f| ‖t₀‖ L^{2i} ≤ π / (2 (c_L + 1))`,
  a range of `s` independent of the depth only for `i = 0`. Not proved here (owed): the bound
  for links `c` away from the origin (translation covariance of the averaged maps), and the
  reindexing that removes the `i` levels coarser than the row, which the row does not read;
* `blockTwist_smul`, `blockSeam_smul`, `towerTwist_smul`, `towerSeam_smul`,
  `levelFieldN_curvatureBackground_eq_lineField_smul`: the twists and seam phases are linear in the
  data, so the averaged field of level `j` of `U_s` is `exp (i s T_j t₀)` with `T_j` the field of
  level `j` at `s = 1`: its generators are linear in `s`;
* `exists_levelFieldN_curvatureBackground_readLink_joint`: the hypotheses hold together at a
  nonflat background (curvature `2π / (L^K N)²` in a coordinate plane, every depth `K`, every row
  level `i ≤ K`, all large `N`, the row `⟨0, a⟩` with `R = 2`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **The read region of a coarse link in coordinates**: if every coordinate of the site `c₋` of
a link `c` of level `i` has `(c₋)_ν + 2 ≤ R < n_i`, the sites of the links of level `j` of the
two end blocks of `c` have coordinates `< L^{j-i} R` in the fundamental domain `[0, n_j)^ι`
(the blocks of side `L^{j-i}` of `c₋` and `c₊ = c₋ + e_μ`), and these links do not cross the
seam of the torus of level `j` (`torusWrap_eq_zero`). -/
theorem val_lt_and_torusWrap_eq_zero_of_mem_towerBlockPairLinks {L N : ℕ} [NeZero L]
    [NeZero N] {i j : ℕ} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {R : ℕ}
    (hR : ∀ ν, (c.site ν).val + 2 ≤ R) (hRn : R < towerSize L N i)
    {l : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hl : l ∈ towerBlockPairLinks L N c j) :
    (∀ ν, (l.site ν).val < L ^ (j - i) * R) ∧ torusWrap l = 0 := by
  obtain ⟨hij, hs, -⟩ := hl
  have hpos : 0 < L ^ (j - i) := pow_pos (NeZero.pos L) _
  have hone : ∀ ν, ((Pi.single c.dir (1 : ZMod (towerSize L N i)) : ι → ZMod _) ν).val ≤ 1 := by
    intro ν
    by_cases h : ν = c.dir
    · subst h
      rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · rw [Pi.single_eq_of_ne h, ZMod.val_zero]
      exact Nat.zero_le _
  have hval : ∀ ν, (l.site ν).val < L ^ (j - i) * R := by
    intro ν
    have hidx : (l.site ν).val / L ^ (j - i) ≤ (c.site ν).val + 1 := by
      rw [← val_towerIndex (L := L) (N := N) hij l.site ν]
      rcases hs with h | h
      · rw [h]
        exact Nat.le_succ _
      · rw [h, LatticeLink.target, Pi.add_apply]
        exact (ZMod.val_add_le _ _).trans (Nat.add_le_add_left (hone ν) _)
    have h1 := (Nat.div_lt_iff_lt_mul hpos).1 (Nat.lt_succ_of_le hidx)
    calc (l.site ν).val < ((c.site ν).val + 1 + 1) * L ^ (j - i) := h1
      _ ≤ R * L ^ (j - i) := Nat.mul_le_mul_right _ (by have := hR ν; omega)
      _ = L ^ (j - i) * R := Nat.mul_comm _ _
  refine ⟨hval, torusWrap_eq_zero ?_⟩
  have h2 : L ^ (j - i) * R < towerSize L N j := by
    rw [towerSize_eq] at hRn ⊢
    calc L ^ (j - i) * R < L ^ (j - i) * (L ^ i * N) := mul_lt_mul_of_pos_left hRn hpos
      _ = L ^ j * N := by rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  have := hval l.dir
  omega

omit [Fintype ι] in
/-- **The torus field off the seam**: on a link `l` that does not cross the seam
(`torusWrap l = 0`) the torus field is `θ(x̃, e_μ) + c_μ`, `x̃` the lift of the site. -/
theorem torusCurvatureField_of_torusWrap_eq_zero {M : ℕ} (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) {l : LatticeLink (ι → ZMod M) ι} (h : torusWrap l = 0) :
    torusCurvatureField M θ c κ l = θ (ZMod.torusLift l.site) (Pi.single l.dir 1) + c l.dir := by
  simp only [torusCurvatureField, h, map_zero, AddMonoidHom.zero_apply, add_zero, sub_zero]

/-- **The averaged constant curvature fields on the read region**: for `L ≥ 2`,
`|θ(e_ν, e_κ)| ≤ Θ` and a link `c` of level `i` with `(c₋)_ν + 2 ≤ R < n_i`, the field of level
`j ≤ K` of the tower of averages of `T_{θ,c₀,κ}` (curvature `(L²)^{K-j} θ`, twist `c^{(K-j)}`,
seam phase `κ^{(K-j)}`) on every link of level `j` of the two end blocks of `c` is at most
`L^{K-j} |c₀_μ| + (|ι| R + (2 |ι| L² + 2 c_L) / (L (L - 1))) Θ L^{2K-i-j}`,
`c_L = loopFluxConst ι L`: off the seam the field is `(L²)^{K-j} θ(x̃, e_μ) + c^{(K-j)}_μ` with
`|x̃_ν| < L^{j-i} R` (`abs_linearCurvatureField_zero_le`), and `abs_towerTwist_le` bounds the
twist, `L^{2(K-j)} ≤ L^{2K-i-j}`. -/
theorem abs_torusCurvatureField_towerTwist_le_of_mem_towerBlockPairLinks {L N K : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {Θ : ℝ}
    (hΘ : ∀ ν κ : ι, |θ (Pi.single ν 1) (Pi.single κ 1)| ≤ Θ) (c₀ : ι → ℝ) (κ : (ι → ℤ) →+ ℝ)
    {i j : ℕ} (hj : j ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {R : ℕ}
    (hR : ∀ ν, (c.site ν).val + 2 ≤ R) (hRn : R < towerSize L N i)
    {l : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hl : l ∈ towerBlockPairLinks L N c j) :
    |torusCurvatureField (towerSize L N j) (((L : ℝ) ^ 2) ^ (K - j) • θ)
        (towerTwist L θ c₀ (K - j)) (towerSeam L θ κ (K - j)) l| ≤
      (L : ℝ) ^ (K - j) * |c₀ l.dir| + ((Fintype.card ι : ℝ) * R +
        (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) / (L * (L - 1))) * Θ *
          (L : ℝ) ^ (2 * K - i - j) := by
  have hij : i ≤ j := hl.1
  obtain ⟨hval, hw⟩ := val_lt_and_torusWrap_eq_zero_of_mem_towerBlockPairLinks hR hRn hl
  rw [torusCurvatureField_of_torusWrap_eq_zero _ _ _ hw]
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ l.dir l.dir)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hsite : ∀ ν, |((ZMod.torusLift l.site ν : ℤ) : ℝ)| ≤ (L : ℝ) ^ (j - i) * R := by
    intro ν
    rw [ZMod.torusLift_apply, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (hval ν).le
  have h1 : |(((L : ℝ) ^ 2) ^ (K - j) • θ) (ZMod.torusLift l.site) (Pi.single l.dir 1)| ≤
      (Fintype.card ι : ℝ) * R * Θ * (L : ℝ) ^ (2 * K - i - j) := by
    rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity)]
    have hb := abs_linearCurvatureField_zero_le hΘ
      (⟨ZMod.torusLift l.site, l.dir⟩ : LatticeLink (ι → ℤ) ι) hsite
    simp only [linearCurvatureField, Pi.zero_apply, add_zero] at hb
    calc ((L : ℝ) ^ 2) ^ (K - j) * |θ (ZMod.torusLift l.site) (Pi.single l.dir 1)| ≤
          ((L : ℝ) ^ 2) ^ (K - j) * (Fintype.card ι * ((L : ℝ) ^ (j - i) * R * Θ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (Fintype.card ι : ℝ) * R * Θ * (L : ℝ) ^ (2 * K - i - j) := by
          have e : 2 * K - i - j = 2 * (K - j) + (j - i) := by omega
          rw [e, pow_add, pow_mul]
          ring
  have h2 := abs_towerTwist_le hL hΘ c₀ (K - j) l.dir
  have hB : 0 ≤ (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L : ℝ) := by
    have := loopFluxConst_nonneg (ι := ι) L
    positivity
  have hLL : (0 : ℝ) < L * (L - 1) := mul_pos (by linarith) (by linarith)
  have hpow : (L : ℝ) ^ (2 * (K - j)) ≤ (L : ℝ) ^ (2 * K - i - j) :=
    pow_le_pow_right₀ hL1.le (by omega)
  have h3 : (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) * Θ *
      (L : ℝ) ^ (2 * (K - j)) / (L * (L - 1)) ≤
      (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) / (L * (L - 1)) * Θ *
        (L : ℝ) ^ (2 * K - i - j) := by
    have e : (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) * Θ *
        (L : ℝ) ^ (2 * (K - j)) / (L * (L - 1)) =
        (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) / (L * (L - 1)) * Θ *
          (L : ℝ) ^ (2 * (K - j)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (div_nonneg hB hLL.le) hΘ0)
  calc _ ≤ |(((L : ℝ) ^ 2) ^ (K - j) • θ) (ZMod.torusLift l.site) (Pi.single l.dir 1)| +
        |towerTwist L θ c₀ (K - j) l.dir| := abs_add_le _ _
    _ ≤ (Fintype.card ι : ℝ) * R * Θ * (L : ℝ) ^ (2 * K - i - j) +
        ((L : ℝ) ^ (K - j) * |c₀ l.dir| +
          (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) * Θ *
            (L : ℝ) ^ (2 * (K - j)) / (L * (L - 1))) := add_le_add h1 h2
    _ ≤ (Fintype.card ι : ℝ) * R * Θ * (L : ℝ) ^ (2 * K - i - j) +
        ((L : ℝ) ^ (K - j) * |c₀ l.dir| +
          (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) / (L * (L - 1)) * Θ *
            (L : ℝ) ^ (2 * K - i - j)) := add_le_add le_rfl (add_le_add le_rfl h3)
    _ = _ := by ring

/-- **The averaged backgrounds on the read region**: for `L ≥ 2`, `|θ(e_ν, e_κ)| ≤ Θ`, the flux
`s θ` quantized along `t₀` on the finest torus and `|s| 2Θ ‖t₀‖ L^{2K} ≤ π / (2 (c_L + 1))` (the
loops of the averages within `π`, `levelFieldN_curvatureBackground`), the averaged field of level
`j ≤ K` of `U_s = exp (i T_{sθ, sc₀, 0} t₀)` is `exp (i β t₀)` on every link of level `j` of the
two end blocks of a link `c` of level `i` with `(c₋)_ν + 2 ≤ R < n_i`, with
`|β| ≤ |s| (L^{K-j} |c₀_μ| + (|ι| R + (2 |ι| L² + 2 c_L) / (L (L - 1))) Θ L^{2K-i-j})`. -/
theorem exists_levelFieldN_curvatureBackground_eq_of_mem_towerBlockPairLinks {A : Type*}
    [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c₀ : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ ν κ : ι, |θ (Pi.single ν 1) (Pi.single κ 1)| ≤ Θ)
    (hκπ : |s| * (2 * Θ) * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {i j : ℕ} (hj : j ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {R : ℕ}
    (hR : ∀ ν, (c.site ν).val + 2 ≤ R) (hRn : R < towerSize L N i)
    {l : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hl : l ∈ towerBlockPairLinks L N c j) :
    ∃ β : ℝ, levelFieldN A L N K (curvatureBackground L N K t₀ θ c₀ s) j l =
        selfAdjoint.expUnitary (β • t₀) ∧
      |β| ≤ |s| * ((L : ℝ) ^ (K - j) * |c₀ l.dir| + ((Fintype.card ι : ℝ) * R +
        (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) / (L * (L - 1))) * Θ *
          (L : ℝ) ^ (2 * K - i - j)) := by
  have hΘc : ∀ μ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ 2 * Θ :=
    fun μ ν ↦ (abs_sub _ _).trans (by linarith [hΘ μ ν, hΘ ν μ])
  rw [levelFieldN_curvatureBackground hq hΘc hκπ hj]
  refine ⟨_, rfl, ?_⟩
  have hΘs : ∀ ν κ : ι, |(s • θ) (Pi.single ν 1) (Pi.single κ 1)| ≤ |s| * Θ := fun ν κ ↦ by
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hΘ ν κ) (abs_nonneg s)
  refine (abs_torusCurvatureField_towerTwist_le_of_mem_towerBlockPairLinks hL hΘs (s • c₀) 0
    hj hR hRn hl).trans (le_of_eq ?_)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

/-- **The twist of the average is linear**: `blockTwist L (r θ) (r c) = r blockTwist L θ c`
(`B_{rθ, rc} = r B_{θ,c}`, `Abelian.blockAverage_smul`). -/
theorem blockTwist_smul (L : ℕ) (r : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) :
    blockTwist L (r • θ) (r • c) = r • blockTwist L θ c := by
  funext μ
  have h : linearCurvatureField (r • θ) (r • c) = r • linearCurvatureField θ c := by
    funext l
    simp only [linearCurvatureField, AddMonoidHom.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [blockTwist, h, Abelian.blockAverage_smul, AddMonoidHom.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

omit [Fintype ι] [LinearOrder ι] in
/-- **The seam phase of the average is linear**:
`blockSeam L (r θ) (r κ) = r blockSeam L θ κ`. -/
theorem blockSeam_smul (L : ℕ) (r : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : (ι → ℤ) →+ ℝ) :
    blockSeam L (r • θ) (r • κ) = r • blockSeam L θ κ := by
  refine AddMonoidHom.ext fun v ↦ ?_
  simp only [blockSeam_apply, AddMonoidHom.smul_apply, smul_eq_mul]
  ring

/-- **The twists of the tower are linear**: `c^{(d)}(r θ, r c) = r c^{(d)}(θ, c)`
(`blockTwist_smul`). -/
theorem towerTwist_smul (L : ℕ) (r : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (d : ℕ) :
    towerTwist L (r • θ) (r • c) d = r • towerTwist L θ c d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [towerTwist, towerTwist, ih, smul_smul, mul_comm (((L : ℝ) ^ 2) ^ d) r, ← smul_smul,
      blockTwist_smul]

omit [Fintype ι] [LinearOrder ι] in
/-- **The seam phases of the tower are linear**: `κ^{(d)}(r θ, r κ) = r κ^{(d)}(θ, κ)`
(`blockSeam_smul`). -/
theorem towerSeam_smul (L : ℕ) (r : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : (ι → ℤ) →+ ℝ)
    (d : ℕ) : towerSeam L (r • θ) (r • κ) d = r • towerSeam L θ κ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [towerSeam, towerSeam, ih, smul_smul, mul_comm (((L : ℝ) ^ 2) ^ d) r, ← smul_smul,
      blockSeam_smul]

/-- **The averaged backgrounds are a line in `s`**: with the flux `s θ` quantized along `t₀` on
the finest torus and `|s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (c_L + 1))`, `Θ` a bound on the curvatures, the
averaged field of level `j ≤ K` of `U_s = exp (i T_{sθ, sc, 0} t₀)` is `exp (i s T_j t₀)`,
`T_j = T_{(L²)^{K-j} θ, c^{(K-j)}, κ^{(K-j)}}` the field of level `j` of the data at `s = 1`
(`κ = 0`; `towerTwist_smul`, `towerSeam_smul`, `torusCurvatureField_smul`): on every link its
generator is `s T_j(l) t₀`, linear in `s`. -/
theorem levelFieldN_curvatureBackground_eq_lineField_smul {A : Type*} [CStarAlgebra A]
    {L N K : ℕ} [NeZero L] [NeZero N] {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {c : ι → ℝ} {s Θ : ℝ} (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {j : ℕ} (hj : j ≤ K) :
    levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) j =
      lineField t₀ (s • torusCurvatureField (towerSize L N j) (((L : ℝ) ^ 2) ^ (K - j) • θ)
        (towerTwist L θ c (K - j)) (towerSeam L θ 0 (K - j))) := by
  rw [levelFieldN_curvatureBackground hq hΘ hκπ hj, ← torusCurvatureField_smul,
    ← towerTwist_smul, ← towerSeam_smul, smul_zero, smul_smul,
    mul_comm (((L : ℝ) ^ 2) ^ (K - j)) s, ← smul_smul]

/-- **Joint witness of the hypotheses of
`exists_levelFieldN_curvatureBackground_eq_of_mem_towerBlockPairLinks` at a nonflat background**:
for `a < b` there is `N₀` such that for every `N ≥ N₀`, every depth `K` and every row level
`i ≤ K`, at `t₀ = 1`, `θ = intPhase E_{ab}` (entries at most `1`) and `s = 2π / (L^K N)²`, the
flux is quantized, `|s| 2 ‖t₀‖ L^{2K} ≤ π / (2 (c_L + 1))`, the row `c = ⟨0, a⟩` has
`R = 2 < n_i` and lies in its own read region, and the background has a plaquette holonomy
`≠ 1` (`exists_nonflat_curvatureBackground`). -/
theorem exists_levelFieldN_curvatureBackground_readLink_joint {A : Type*} [CStarAlgebra A]
    [Nontrivial A] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (_ : NeZero N) (K i : ℕ), i ≤ K →
      IsFluxQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ) ^ 2) •
        MagneticKernel.intPhase (planeCurvature a b)) (1 : selfAdjoint A) ∧
      (∀ ν κ : ι,
        |MagneticKernel.intPhase (planeCurvature a b) (Pi.single ν 1) (Pi.single κ 1)| ≤ 1) ∧
      |2 * Real.pi / (towerSize L N K : ℝ) ^ 2| * (2 * 1) * ‖(1 : selfAdjoint A)‖ *
        ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)) ∧
      (∀ ν, ((⟨0, a⟩ : LatticeLink (ι → ZMod (towerSize L N i)) ι).site ν).val + 2 ≤ 2) ∧
      2 < towerSize L N i ∧
      (⟨0, a⟩ : LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈
        towerBlockPairLinks L N (⟨0, a⟩ : LatticeLink (ι → ZMod (towerSize L N i)) ι) i ∧
      ∀ c₀ : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
        (curvatureBackground L N K (1 : selfAdjoint A)
          (MagneticKernel.intPhase (planeCurvature a b)) c₀
          (2 * Real.pi / (towerSize L N K : ℝ) ^ 2)) ⟨0, a, b, hab⟩ ≠ 1 := by
  have hc := loopFluxConst_nonneg (ι := ι) L
  obtain ⟨N₀, H⟩ := exists_nonflat_curvatureBackground (A := A) L hab
    (κ₀ := Real.pi / (4 * (loopFluxConst ι L + 1))) (by positivity)
  refine ⟨max N₀ 3, fun N hN hNZ K i hi ↦ ?_⟩
  obtain ⟨-, hq, -, hκ, hnf⟩ := H N (le_of_max_le_left hN) hNZ K
  refine ⟨hq, fun ν κ ↦ ?_, ?_, fun ν ↦ ?_, ?_, mem_towerBlockPairLinks_self _, hnf⟩
  · rw [intPhase_single_single]
    simp only [planeCurvature]
    split_ifs <;> norm_num
  · calc |2 * Real.pi / (towerSize L N K : ℝ) ^ 2| * (2 * 1) * ‖(1 : selfAdjoint A)‖ *
          ((L : ℝ) ^ K) ^ 2 =
        2 * (|2 * Real.pi / (towerSize L N K : ℝ) ^ 2| * 1 * ‖(1 : selfAdjoint A)‖ *
          ((L : ℝ) ^ K) ^ 2) := by ring
      _ ≤ 2 * (Real.pi / (4 * (loopFluxConst ι L + 1))) := by linarith
      _ = Real.pi / (2 * (loopFluxConst ι L + 1)) := by
          field_simp
          ring
  · simp
  · have h3 : 3 ≤ N := le_of_max_le_right hN
    have h4 : N ≤ towerSize L N i := by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i)
    omega

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.val_lt_and_torusWrap_eq_zero_of_mem_towerBlockPairLinks' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.val_lt_and_torusWrap_eq_zero_of_mem_towerBlockPairLinks

/-- info:
'LatticeGauge.torusCurvatureField_of_torusWrap_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusCurvatureField_of_torusWrap_eq_zero

/-- info:
'LatticeGauge.abs_torusCurvatureField_towerTwist_le_of_mem_towerBlockPairLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_torusCurvatureField_towerTwist_le_of_mem_towerBlockPairLinks

/-- info:
'LatticeGauge.exists_levelFieldN_curvatureBackground_eq_of_mem_towerBlockPairLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_levelFieldN_curvatureBackground_eq_of_mem_towerBlockPairLinks

/-- info:
'LatticeGauge.exists_levelFieldN_curvatureBackground_readLink_joint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_levelFieldN_curvatureBackground_readLink_joint

/-- info:
'LatticeGauge.blockTwist_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockTwist_smul

/-- info:
'LatticeGauge.blockSeam_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockSeam_smul

/-- info:
'LatticeGauge.towerTwist_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerTwist_smul

/-- info:
'LatticeGauge.towerSeam_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerSeam_smul

/-- info:
'LatticeGauge.levelFieldN_curvatureBackground_eq_lineField_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelFieldN_curvatureBackground_eq_lineField_smul
