/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineUniformDecay

/-!
# The global base-point gauge and the physical photon background

On the coarse torus `(ℤ/N)^ι`, `d = |ι|`, a real field `A` of mean zero in each direction with
curvature `|curl A| ≤ p` is, after the base-point gauge (`basePointPotential`), bounded by a
polynomial in the torus side:

  `|A - ∇λ| ≤ (d + 4 (d + 1)² d²) N^(d + 3) p`

(`abs_sub_gradient_basePointPotential_le_pow`): off the seam the field is a closed path sum of
length at most `2 d N + 2` (`abs_sub_gradient_basePointPotential_le_of_inner`), on the seam the
holonomy of a coordinate line of a field of mean zero, at most `d N² p`
(`abs_sub_gradient_basePointPotential_le_of_seam`), and the curl mass of the whole torus is at
most `d² N^d p` (`curlMass_le_card_mul`). This is a global real gauge of the kind of [MB1]
(photon-seam-basepoint-bound), with a weaker power of `N` than its `2 N² p` (the closed path sums
are bounded by their curl mass, not by the strip identity).

The `k`-step straight-line minimiser `H_k` has kernel `|H_k δ| ≤ C L^{-k} e^{-γ d}` uniformly in
`k` and `N` (`exists_abs_lineLandauMinimizer_single_le`), so in the physical normalisation
`L^k H_k` it is bounded on the sup norm uniformly in `k` and `N`
(`exists_mul_abs_lineLandauMinimizer_le`), and `H_k` maps gradients to gradients
(`exists_lineLandauMinimizer_gradient_eq`). Hence ([TP1] proof of Proposition 5.1, the photon
background `𝒜⁰ = H_k^{ph} A^g`):

* `exists_physical_lineLandauMinimizer_gauge_le`: there is `C`, depending on `d` only, such that
  every coarse field of mean zero with `|curl A| ≤ p` has a real gauge `λ` with
  `H_k (A - ∇λ) = H_k A - ∇ψ` and `L^k |H_k (A - ∇λ)| ≤ C N^(d + 3) p`, for all odd `L`, all `k`
  and `N`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Proposition 5.1 (`prop:term-remainder`), the background
  `𝒜⁰ = H_k^{ph} A^g`.
* [MB1] *Maxwell block analysis* (`MBM1.tex`), proof of Proposition 5.1
  (`prop:photon-curvature-local-regularity`), the global base-point gauge.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The global base-point gauge -/

section Global

variable {N : ℕ} [NeZero N]

/-- The torus `(ℤ/N)^ι` has at most `d² N^d` plaquettes. -/
theorem card_latticePlaquette_le :
    (Fintype.card (LatticePlaquette (ι → ZMod N) ι) : ℝ) ≤
      (Fintype.card ι : ℝ) ^ 2 * (N : ℝ) ^ Fintype.card ι := by
  have h := sum_latticePlaquette_eq (ι := ι) (X := ι → ZMod N) (fun _ ↦ (1 : ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, ZMod.card,
    Nat.cast_pow] at h
  rw [h]
  have hpairs : (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have := Fintype.card_subtype_le (fun q : ι × ι ↦ q.1 < q.2)
    rw [Fintype.card_prod] at this
    rw [sq]
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hpairs (by positivity)

/-- **The curl mass of the whole torus**: `curlMass(x, r) ≤ d² N^d p` when `|curl A| ≤ p`. -/
theorem curlMass_le_card_mul (A : LatticeLink (ι → ZMod N) ι → ℝ) (x : ι → ZMod N) (r : ℝ)
    {p : ℝ} (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) :
    curlMass N A x r ≤ (Fintype.card ι : ℝ) ^ 2 * (N : ℝ) ^ Fintype.card ι * p := by
  unfold curlMass
  calc ∑ P ∈ univ.filter (fun P : LatticePlaquette (ι → ZMod N) ι ↦ torusDist P.site x ≤ r),
        |curl (Pi.single · 1) A P|
      ≤ ∑ _P : LatticePlaquette (ι → ZMod N) ι, p :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans
          (sum_le_sum fun P _ ↦ hp P)
    _ = (Fintype.card (LatticePlaquette (ι → ZMod N) ι) : ℝ) * p := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right card_latticePlaquette_le hp0

/-- **The global base-point gauge** ([MB1] proof of Proposition 5.1): a real field of mean zero in
each direction with `|curl A| ≤ p` has, in the base-point gauge at any `z₀`,
`|A - ∇λ| ≤ (d + 4 (d + 1)² d²) N^(d + 3) p` on every link of the torus `(ℤ/N)^ι`. -/
theorem abs_sub_gradient_basePointPotential_le_pow (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z₀ : ι → ZMod N) {p : ℝ} (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p)
    (hA : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0) (c : LatticeLink (ι → ZMod N) ι) :
    |A c - gradient (Pi.single · 1) (basePointPotential A z₀) c| ≤
      ((Fintype.card ι : ℝ) + 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (Fintype.card ι : ℝ) ^ 2) *
        (N : ℝ) ^ (Fintype.card ι + 3) * p := by
  obtain ⟨z, μ⟩ := c
  set d : ℝ := (Fintype.card ι : ℝ)
  set n : ℝ := (N : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hn : 1 ≤ n := Nat.one_le_cast.2 NeZero.one_le
  have hn0 : 0 ≤ n := by linarith
  set mass : ℝ := d ^ 2 * n ^ Fintype.card ι * p
  have hmass : 0 ≤ mass := by positivity
  have hmass_le : ∀ r, curlMass N A z₀ r ≤ mass := fun r ↦ curlMass_le_card_mul A z₀ r hp hp0
  have hlen : 2 * (d * n) + 2 ≤ 2 * (d + 1) * n := by nlinarith
  have hlen0 : 0 ≤ 2 * (d * n) + 2 := by positivity
  -- the common bound of both cases
  set B : ℝ := d * n ^ 2 * p + n * ((2 * (d * n) + 2) ^ 2 * mass)
  have hB : B ≤ (d + 4 * (d + 1) ^ 2 * d ^ 2) * n ^ (Fintype.card ι + 3) * p := by
    have h1 : d * n ^ 2 * p ≤ d * n ^ (Fintype.card ι + 3) * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn (by omega)) hd) hp0
    have h2 : n * ((2 * (d * n) + 2) ^ 2 * mass) ≤
        4 * (d + 1) ^ 2 * d ^ 2 * n ^ (Fintype.card ι + 3) * p := by
      calc n * ((2 * (d * n) + 2) ^ 2 * mass) ≤ n * ((2 * (d + 1) * n) ^ 2 * mass) := by gcongr
        _ = _ := by simp only [mass]; ring
    nlinarith
  refine le_trans ?_ hB
  by_cases h : 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N
  · -- off the seam
    have h1 := abs_sub_gradient_basePointPotential_le_of_inner A z₀ z μ h
    have hD : torusDist z z₀ ≤ d * n := torusDist_le_card_mul z z₀
    have hD0 := torusDist_nonneg' (ι := ι) z z₀
    refine h1.trans ?_
    calc (2 * torusDist z z₀ + 2) ^ 2 * curlMass N A z₀ (2 * torusDist z z₀ + 4)
        ≤ (2 * (d * n) + 2) ^ 2 * mass :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (hmass_le _)
            (curlMass_nonneg _ _ _) (by positivity)
      _ ≤ n * ((2 * (d * n) + 2) ^ 2 * mass) := le_mul_of_one_le_left (by positivity) hn
      _ ≤ B := le_add_of_nonneg_left (by positivity)
  · -- on the seam
    have h1 := abs_sub_gradient_basePointPotential_le_of_seam A z₀ z μ hp hp0 (hA μ) h
    refine h1.trans ?_
    have h2 : (2 * (Fintype.card ι * N) + 2) ^ 2 *
        curlMass N A z₀ (2 * (Fintype.card ι * N) + 4) ≤ (2 * (d * n) + 2) ^ 2 * mass := by
      refine mul_le_mul (le_of_eq ?_) (hmass_le _) (curlMass_nonneg _ _ _) (by positivity)
      rfl
    have h3 : (Fintype.card ι : ℝ) * (N : ℝ) ^ 2 * p = d * n ^ 2 * p := rfl
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 hn0
    linarith

end Global

/-! ### The physical photon background -/

section Physical

/-- A sup-distance exponential sum over the torus is bounded uniformly in its size. -/
theorem sum_exp_neg_mul_norm_valMinAbs_le {M : ℕ} [NeZero M] (x : ι → ZMod M) {γ : ℝ}
    (hγ : 0 < γ) :
    ∑ y : ι → ZMod M, Real.exp (-(γ * ‖fun σ ↦ (x σ - y σ).valMinAbs‖)) ≤
      (2 / (1 - Real.exp (-(γ / (Fintype.card ι + 1))))) ^ Fintype.card ι := by
  have hd : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  refine le_trans (sum_le_sum fun y _ ↦ ?_) (sum_exp_neg_mul_torusDist_le x (by positivity))
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 := torusDist_le_card_mul_norm x y
  have h2 : torusDist x y ≤ (Fintype.card ι + 1) * ‖fun σ ↦ (x σ - y σ).valMinAbs‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [norm_nonneg (fun σ ↦ (x σ - y σ).valMinAbs)]

variable (ι) in
/-- **The photon minimiser is bounded in the physical normalisation**: there is `C`, depending
only on `d`, with `L^k |H_k B| ≤ C ‖B‖_∞` for every coarse field `B`, all odd `L`, all `k` and
`N`. -/
theorem exists_mul_abs_lineLandauMinimizer_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N]
      (B : LatticeLink (ι → ZMod N) ι → ℝ) (b : ℝ), (∀ c, |B c| ≤ b) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C * b := by
  obtain ⟨C₀, γ, hγ, hker⟩ := exists_abs_lineLandauMinimizer_single_le (ι := ι)
  set T := (2 / (1 - Real.exp (-(γ / (Fintype.card ι + 1))))) ^ Fintype.card ι
  have hT : 0 ≤ T := by
    have hγd : 0 < γ / (Fintype.card ι + 1) := by positivity
    have : Real.exp (-(γ / (Fintype.card ι + 1))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(γ / (Fintype.card ι + 1))) := by linarith
    positivity
  refine ⟨max C₀ 0 * Fintype.card ι * T, by positivity, fun L _ hL k N _ B b hB l ↦ ?_⟩
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hb : 0 ≤ b := by
    obtain ⟨μ⟩ : Nonempty ι := ⟨l.dir⟩
    exact (abs_nonneg _).trans (hB ⟨0, μ⟩)
  obtain ⟨x, μ⟩ := l
  set xt : ι → ZMod (L ^ k * N) := fun τ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x τ)
  set z := torusBlockIndex (L ^ k) N xt
  rw [linearMap_apply_eq_sum, sum_latticeLink_eq]
  have hterm : ∀ ν (z' : ι → ZMod N),
      |B ⟨z', ν⟩ * lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩| ≤
        b * (max C₀ 0 * ((L : ℝ) ^ k)⁻¹ *
          Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))) := fun ν z' ↦ by
    rw [abs_mul]
    refine mul_le_mul (hB _) ((hker L hL k N z' ν x μ).trans ?_) (abs_nonneg _) hb
    gcongr
    exact le_max_left _ _
  calc (L : ℝ) ^ k * |∑ ν, ∑ z', B ⟨z', ν⟩ *
        lineLandauMinimizer L N k (Pi.single ⟨z', ν⟩ 1) ⟨x, μ⟩|
      ≤ (L : ℝ) ^ k * ∑ ν, ∑ z' : ι → ZMod N, b * (max C₀ 0 * ((L : ℝ) ^ k)⁻¹ *
          Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun ν _ ↦ (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun z' _ ↦ hterm ν z'))) hLk.le
    _ = b * max C₀ 0 * ∑ _ν : ι, ∑ z' : ι → ZMod N,
          Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by
        simp only [← mul_sum]
        field_simp
    _ ≤ b * max C₀ 0 * ∑ _ν : ι, T := by
        gcongr with ν
        exact sum_exp_neg_mul_norm_valMinAbs_le z hγ
    _ = max C₀ 0 * Fintype.card ι * T * b := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

variable (ι) in
/-- **The physical photon background** ([TP1] proof of Proposition 5.1, `𝒜⁰ = H_k^{ph} A^g`):
there is `C`, depending only on `d`, such that for all odd `L`, all `k` and `N`, every coarse field
`A` of mean zero in each direction with `|curl A| ≤ p` has a real gauge `λ` (the base-point gauge)
for which `H_k (A - ∇λ)` differs from `H_k A` by a fine gradient and
`L^k |H_k (A - ∇λ)| ≤ C N^(d + 3) p` on every fine link. -/
theorem exists_physical_lineLandauMinimizer_gauge_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N]
      (A : LatticeLink (ι → ZMod N) ι → ℝ) (p : ℝ), 0 ≤ p →
      (∀ P, |curl (Pi.single · 1) A P| ≤ p) → (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
      ∃ (lam : (ι → ZMod N) → ℝ) (ψ : (ι → ZMod (torusSize L N k)) → ℝ),
        lineLandauMinimizer L N k (A - gradient (Pi.single · 1) lam) =
          lineLandauMinimizer L N k A - gradient (Pi.single · 1) ψ ∧
        ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k (A - gradient (Pi.single · 1) lam) l| ≤
          C * (N : ℝ) ^ (Fintype.card ι + 3) * p := by
  obtain ⟨C, hC, hH⟩ := exists_mul_abs_lineLandauMinimizer_le ι
  set K : ℝ := (Fintype.card ι : ℝ) + 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 *
    (Fintype.card ι : ℝ) ^ 2
  refine ⟨C * K, by positivity, fun L _ hL k N _ A p hp0 hp hA ↦ ?_⟩
  set lam := basePointPotential A 0
  obtain ⟨ψ, hψ⟩ := exists_lineLandauMinimizer_gradient_eq (L := L) k lam
  refine ⟨lam, ψ, by rw [map_sub, hψ], fun l ↦ ?_⟩
  have h := hH L hL k N (A - gradient (Pi.single · 1) lam)
    (K * (N : ℝ) ^ (Fintype.card ι + 3) * p)
    (fun c ↦ abs_sub_gradient_basePointPotential_le_pow A 0 hp hp0 hA c) l
  calc (L : ℝ) ^ k * |lineLandauMinimizer L N k (A - gradient (Pi.single · 1) lam) l|
      ≤ C * (K * (N : ℝ) ^ (Fintype.card ι + 3) * p) := h
    _ = C * K * (N : ℝ) ^ (Fintype.card ι + 3) * p := by ring

end Physical

end LatticeGauge.Abelian
