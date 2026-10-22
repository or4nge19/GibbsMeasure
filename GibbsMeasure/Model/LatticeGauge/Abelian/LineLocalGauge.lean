/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineKernelDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceForm

/-!
# Curvature control of the straight-line minimiser in local gauges

For odd `n`, the one-step straight-line minimiser `H = lineLandauMinimizer n N 1` from the coarse
torus `(ℤ/N)^ι` to the fine torus `(ℤ/nN)^ι` is controlled by the coarse curvature in a local
gauge, uniformly in `n` and `N` (`exists_localGauge_lineLandauMinimizer`): on the fine sites whose
block is within sup distance `R` of a centre `z₀` (`torusBlockBall`, `2 (R + 1) ≤ N`), a gauge
transform `G = H A - ∇ν` has `|G|`, its fine differences `n (G(· + e_α) - G)` and their
`θ`-Hölder differences in a fine displacement `s` bounded by `C n⁻¹ p`, resp.
`C n⁻¹ (|s|₁ / n)^θ p`, whenever `|curl A| ≤ p`.

* **The base-point gauge** (`basePointPotential`): `λ(z)` is the path sum of `A` along the axial
  path from `z₀` with offsets `(z - z₀).valMinAbs` (`torusOffset`). For a field of mean zero in
  each direction, `|A - ∇λ| ≤ K e^{ε d(·, z₀)} p` for every `ε > 0`, uniformly in `N`
  (`exists_abs_sub_gradient_basePointPotential_le`). Off the seam `A - ∇λ` is a closed path sum
  (`abs_sub_gradient_basePointPotential_le_of_inner`); on the seam it is the holonomy of its
  coordinate line (`lineHolonomy`, at most `d N² p` for a field of mean zero,
  `abs_lineHolonomy_le_of_sum_eq_zero`) minus inner links, at distance `≥ (N - 1)/2` from `z₀`
  (`abs_sub_gradient_basePointPotential_le_of_seam`).
* **Gradients**: `H_k ∇χ = ∇ψ` (`exists_lineLandauMinimizer_gradient_eq`).
* **Constants**: `H (f ∘ dir) = n⁻¹ f ∘ dir` is the gradient of the linear potential
  `n⁻¹ ∑_σ f_σ (y - y₀)_σ` (`linearPotential`, `gradient_linearPotential`) on the ball, whose fine
  coordinates around the centre `y₀` of `z₀` do not reach the seam
  (`two_mul_valMinAbs_sub_torusBlockCenter_add_one_le`).
* **Kernel sums**: the growth `e^{ε d(·, z₀)}` is beaten by the exponential decay of the kernels of
  `H` and of its fine differences (`exists_abs_lineLandauMinimizer_one_single_le` and companions)
  when `2 (d + 1) ε ≤ γ` (`abs_sum_mul_le_of_exp`).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The base-point gauge on the torus -/

section BasePoint

variable {N : ℕ} [NeZero N]

/-- The integer offset `(z - z₀).valMinAbs` of `z` from `z₀`, with coordinates in
`(-N/2, N/2]`. -/
def torusOffset (z₀ z : ι → ZMod N) : ι → ℤ :=
  fun σ ↦ (z σ - z₀ σ).valMinAbs

/-- **The base-point potential**: the path sum of `A` along the axial path from `z₀` to `z` with
offset `torusOffset z₀ z`. -/
noncomputable def basePointPotential (A : LatticeLink (ι → ZMod N) ι → ℝ) (z₀ : ι → ZMod N)
    (z : ι → ZMod N) : ℝ :=
  pathSum (Pi.single · 1) A z₀ (axialWord (univ : Finset ι).toList (torusOffset z₀ z))

omit [LinearOrder ι] in
theorem pathEnd_axialWord_toList {X : Type*} [AddCommGroup X] {e : ι → X} (x : X)
    (m : ι → ℤ) : pathEnd e x (axialWord (univ : Finset ι).toList m) = x + ∑ μ, m μ • e μ :=
  pathEnd_axialWord_of_nodup (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) x m

omit [LinearOrder ι] [NeZero N] in
theorem pathEnd_axialWord_torusOffset [DecidableEq ι] (z₀ z : ι → ZMod N) :
    pathEnd (Pi.single · 1) z₀ (axialWord (univ : Finset ι).toList (torusOffset z₀ z)) = z := by
  rw [pathEnd_axialWord_toList, sum_zsmul_single_one]
  funext σ
  simp [torusOffset, ZMod.coe_valMinAbs]

omit [LinearOrder ι] in
theorem length_axialWord_toList (m : ι → ℤ) :
    (axialWord (univ : Finset ι).toList m).length = ∑ σ, (m σ).natAbs := by
  rw [length_axialWord, Finset.sum_map_toList]

omit [LinearOrder ι] [NeZero N] in
theorem length_axialWord_torusOffset (z₀ z : ι → ZMod N) :
    ((axialWord (univ : Finset ι).toList (torusOffset z₀ z)).length : ℝ) = torusDist z z₀ := by
  rw [length_axialWord_toList, torusDist]
  push_cast
  rfl

omit [LinearOrder ι] in
theorem torusDist_le_card_mul (x y : ι → ZMod N) : torusDist x y ≤ Fintype.card ι * N := by
  calc torusDist x y = ∑ σ, (((x σ - y σ).valMinAbs.natAbs : ℕ) : ℝ) := rfl
    _ ≤ ∑ _σ : ι, (N : ℝ) := sum_le_sum fun σ _ ↦ by
        exact_mod_cast (ZMod.natAbs_valMinAbs_le (x σ - y σ)).trans (Nat.div_le_self _ _)
    _ = Fintype.card ι * N := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [LinearOrder ι] [NeZero N] in
theorem natAbs_valMinAbs_le_torusDist (x y : ι → ZMod N) (σ : ι) :
    (((x σ - y σ).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist x y :=
  single_le_sum (f := fun σ ↦ (((x σ - y σ).valMinAbs.natAbs : ℕ) : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ σ)

omit [NeZero N] in
/-- **The base-point gauge as a closed path sum**: `A(z, μ) - ∇λ(z, μ)` is the path sum of `A`
along the loop from `z₀` to `z`, one step along `μ`, and back from `z + e_μ` to `z₀`. -/
theorem sub_gradient_basePointPotential_eq (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z₀ z : ι → ZMod N) (μ : ι) :
    A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩ =
      pathSum (Pi.single · 1) A z₀
        (axialWord (univ : Finset ι).toList (torusOffset z₀ z) ++ [(μ, true)] ++
          FreeGroup.invRev
            (axialWord (univ : Finset ι).toList (torusOffset z₀ (z + Pi.single μ 1)))) := by
  have h1 : pathEnd (Pi.single · 1) z₀
      (axialWord (univ : Finset ι).toList (torusOffset z₀ z) ++ [(μ, true)]) =
      pathEnd (Pi.single · 1) z₀
        (axialWord (univ : Finset ι).toList (torusOffset z₀ (z + Pi.single μ 1))) := by
    rw [pathEnd_append, pathEnd_axialWord_torusOffset, pathEnd_axialWord_torusOffset]
    simp [pathEnd_cons, stepTarget]
  rw [pathSum_append, h1, pathSum_invRev, pathSum_append, pathEnd_axialWord_torusOffset,
    gradient_apply]
  simp only [pathSum_cons, pathSum_nil, ↓reduceIte, add_zero, basePointPotential,
    LatticeLink.target]
  ring

omit [Fintype ι] in
/-- The offset of `z + e_μ` from `z₀` is that of `z` plus `e_μ` when the coordinate `μ` does not
cross the seam. -/
theorem torusOffset_add_single (z₀ z : ι → ZMod N) (μ : ι)
    (h : 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) :
    torusOffset z₀ (z + Pi.single μ 1) = torusOffset z₀ z + Pi.single μ 1 := by
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp only [torusOffset, Pi.add_apply, Pi.single_eq_same]
    rw [ZMod.valMinAbs_spec]
    refine ⟨by push_cast [ZMod.coe_valMinAbs]; ring, ?_⟩
    have := ZMod.valMinAbs_mem_Ioc (z σ - z₀ σ)
    simp only [Set.mem_Ioc] at this ⊢
    constructor <;> omega
  · simp [torusOffset, Pi.single_eq_of_ne hσ]

omit [LinearOrder ι] in
theorem pathEnd_intSingle_axialWord_toList [DecidableEq ι] (m : ι → ℤ) :
    pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (axialWord (univ : Finset ι).toList m) = m := by
  rw [pathEnd_axialWord_toList, sum_zsmul_single_one]
  funext σ
  simp

/-- **The inner base-point bound**: off the seam, `|A - ∇λ|` at `(z, μ)` is at most
`(2 d(z, z₀) + 2)²` curl masses of radius `2 d(z, z₀) + 4` around `z₀`. -/
theorem abs_sub_gradient_basePointPotential_le_of_inner (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z₀ z : ι → ZMod N) (μ : ι) (h : 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) :
    |A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩| ≤
      (2 * torusDist z z₀ + 2) ^ 2 * curlMass N A z₀ (2 * torusDist z z₀ + 4) := by
  set w := axialWord (univ : Finset ι).toList (torusOffset z₀ z) ++ [(μ, true)] ++
    FreeGroup.invRev (axialWord (univ : Finset ι).toList (torusOffset z₀ (z + Pi.single μ 1)))
  have hclosed : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 w = 0 := by
    have h1 : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0
        (axialWord (univ : Finset ι).toList (torusOffset z₀ z) ++ [(μ, true)]) =
        pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0
          (axialWord (univ : Finset ι).toList (torusOffset z₀ (z + Pi.single μ 1))) := by
      rw [pathEnd_append, pathEnd_intSingle_axialWord_toList, pathEnd_intSingle_axialWord_toList,
        torusOffset_add_single z₀ z μ h]
      simp [pathEnd_cons, stepTarget]
    rw [pathEnd_append, h1, pathEnd_invRev]
  have hlen : (w.length : ℝ) ≤ 2 * torusDist z z₀ + 2 := by
    have e1 : (w.length : ℝ) = torusDist z z₀ + 1 + torusDist (z + Pi.single μ 1) z₀ := by
      simp only [w, List.length_append, FreeGroup.invRev_length, List.length_singleton]
      push_cast
      rw [length_axialWord_torusOffset, length_axialWord_torusOffset]
    have e2 : torusDist (z + Pi.single μ 1) z₀ ≤ torusDist z z₀ + 1 := by
      have := torusDist_triangle (z + Pi.single μ 1) z z₀
      have h3 : torusDist (z + Pi.single μ 1) z ≤ 1 := by
        rw [torusDist_comm]; exact torusDist_add_single_le z μ
      linarith
    linarith
  have hD := torusDist_nonneg' (ι := ι) z z₀
  rw [sub_gradient_basePointPotential_eq]
  refine (abs_pathSum_le_of_pathEnd_eq_zero A z₀ hclosed).trans ?_
  have hc0 := curlMass_nonneg A z₀ ((w.length : ℝ) + 2)
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2)
    (curlMass_mono A (a := 0) (by rw [torusDist_self]) (by linarith)) hc0 (by positivity)

/-- **The curl mass is controlled by the curl bound**, with the radius in the exponent:
`curlMass(x, r) ≤ d² (∑ e^{-δ d}) e^{δ r} p` when `|curl A| ≤ p`. -/
theorem curlMass_le (A : LatticeLink (ι → ZMod N) ι → ℝ) (x : ι → ZMod N) (r : ℝ) {p δ : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (hδ : 0 < δ) :
    curlMass N A x r ≤
      (Fintype.card ι : ℝ) ^ 2 * torusExpSum (Fintype.card ι) δ * Real.exp (δ * r) * p := by
  have hpairs : (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have := Fintype.card_subtype_le (fun q : ι × ι ↦ q.1 < q.2)
    rw [Fintype.card_prod] at this
    rw [sq]
    exact_mod_cast this
  have hT : ∀ y : ι → ZMod N, ∑ x' : ι → ZMod N, Real.exp (-(δ * torusDist x' y)) ≤
      torusExpSum (Fintype.card ι) δ := fun y ↦ by
    simpa only [torusDist_comm, torusExpSum] using sum_exp_neg_mul_torusDist_le y hδ
  unfold curlMass
  calc ∑ P ∈ univ.filter (fun P : LatticePlaquette (ι → ZMod N) ι ↦ torusDist P.site x ≤ r),
        |curl (Pi.single · 1) A P|
      ≤ ∑ P ∈ univ.filter (fun P : LatticePlaquette (ι → ZMod N) ι ↦ torusDist P.site x ≤ r),
          p * Real.exp (δ * r) * Real.exp (-(δ * torusDist P.site x)) := by
        refine sum_le_sum fun P hP ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hP
        have h1 : 1 ≤ Real.exp (δ * r) * Real.exp (-(δ * torusDist P.site x)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc |curl (Pi.single · 1) A P| ≤ p := hp P
          _ ≤ p * (Real.exp (δ * r) * Real.exp (-(δ * torusDist P.site x))) :=
              le_mul_of_one_le_right hp0 h1
          _ = _ := by ring
    _ ≤ ∑ P : LatticePlaquette (ι → ZMod N) ι,
          p * Real.exp (δ * r) * Real.exp (-(δ * torusDist P.site x)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = p * Real.exp (δ * r) * ∑ _q : {q : ι × ι // q.1 < q.2},
          ∑ y : ι → ZMod N, Real.exp (-(δ * torusDist y x)) := by
        rw [← mul_sum, sum_latticePlaquette_eq]
    _ ≤ p * Real.exp (δ * r) * ∑ _q : {q : ι × ι // q.1 < q.2},
          torusExpSum (Fintype.card ι) δ := by
        gcongr with q
        exact hT x
    _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have := torusExpSum_nonneg (Fintype.card ι) hδ
        have : 0 ≤ p * Real.exp (δ * r) := by positivity
        calc p * Real.exp (δ * r) *
              ((Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) * torusExpSum (Fintype.card ι) δ)
            ≤ p * Real.exp (δ * r) *
              ((Fintype.card ι : ℝ) ^ 2 * torusExpSum (Fintype.card ι) δ) := by gcongr
          _ = _ := by ring

end BasePoint

/-! ### Holonomies of the coordinate lines -/

section Holonomy

variable {N : ℕ} [NeZero N]

/-- The sum of `A` along the closed coordinate line through `z` in the direction `μ`. -/
noncomputable def lineHolonomy (A : LatticeLink (ι → ZMod N) ι → ℝ) (μ : ι) (z : ι → ZMod N) :
    ℝ :=
  ∑ j ∈ range N, A ⟨z + j • Pi.single μ 1, μ⟩

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
theorem nsmul_single_one_self [DecidableEq ι] (μ : ι) :
    N • (Pi.single μ (1 : ZMod N) : ι → ZMod N) = 0 := by
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp
  · simp [Pi.single_eq_of_ne hσ]

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
/-- A sum of differences along a closed coordinate line telescopes to zero. -/
theorem sum_range_sub_line [DecidableEq ι] (f : (ι → ZMod N) → ℝ) (z : ι → ZMod N) (μ : ι) :
    ∑ j ∈ range N, (f (z + (j + 1) • Pi.single μ 1) - f (z + j • Pi.single μ 1)) = 0 := by
  have h := sum_range_sub (fun j : ℕ ↦ f (z + j • Pi.single μ (1 : ZMod N))) N
  rw [h, nsmul_single_one_self]
  simp

omit [Fintype ι] [NeZero N] in
/-- A gradient sums to zero along a closed coordinate line. -/
theorem sum_range_gradient_line (χ : (ι → ZMod N) → ℝ) (z : ι → ZMod N) (μ : ι) :
    ∑ j ∈ range N, gradient (Pi.single · 1) χ ⟨z + j • Pi.single μ 1, μ⟩ = 0 := by
  have h : ∀ j : ℕ, gradient (Pi.single · 1) χ ⟨z + j • Pi.single μ 1, μ⟩ =
      χ (z + (j + 1) • Pi.single μ 1) - χ (z + j • Pi.single μ 1) := fun j ↦ by
    rw [gradient_apply]
    simp only [LatticeLink.target]
    rw [succ_nsmul, add_assoc]
  rw [sum_congr rfl fun j _ ↦ h j]
  exact sum_range_sub_line χ z μ

omit [Fintype ι] [NeZero N] in
theorem lineHolonomy_add_single_sub (A : LatticeLink (ι → ZMod N) ι → ℝ) (μ ν : ι)
    (z : ι → ZMod N) :
    lineHolonomy A μ (z + Pi.single ν 1) - lineHolonomy A μ z =
      ∑ j ∈ range N, (A ⟨z + j • Pi.single μ 1 + Pi.single ν 1, μ⟩ -
        A ⟨z + j • Pi.single μ 1, μ⟩) := by
  rw [lineHolonomy, lineHolonomy, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [add_right_comm]

omit [Fintype ι] [NeZero N] in
/-- **Neighbouring coordinate lines have holonomies within `N p`**: the difference is a sum of
`N` plaquette curls, the transverse links telescoping around the line. -/
theorem abs_lineHolonomy_add_single_sub_le (A : LatticeLink (ι → ZMod N) ι → ℝ) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (μ ν : ι) (z : ι → ZMod N) :
    |lineHolonomy A μ (z + Pi.single ν 1) - lineHolonomy A μ z| ≤ N * p := by
  rw [lineHolonomy_add_single_sub]
  set g : ℕ → ℝ := fun j ↦ A ⟨z + j • Pi.single μ 1, ν⟩ with hg
  have htel : ∑ j ∈ range N, (g (j + 1) - g j) = 0 := by
    rw [hg]
    exact sum_range_sub_line (fun x ↦ A ⟨x, ν⟩) z μ
  have hcard : ∑ _j ∈ range N, p = N * p := by rw [sum_const, card_range, nsmul_eq_mul]
  rcases lt_trichotomy μ ν with h | rfl | h
  · have key : ∀ j : ℕ, A ⟨z + j • Pi.single μ 1 + Pi.single ν 1, μ⟩ -
        A ⟨z + j • Pi.single μ 1, μ⟩ =
        (g (j + 1) - g j) - curl (Pi.single · 1) A ⟨z + j • Pi.single μ 1, μ, ν, h⟩ := by
      intro j
      rw [curl_apply]
      dsimp only
      rw [hg]
      dsimp only
      rw [succ_nsmul, ← add_assoc]
      ring
    rw [sum_congr rfl fun j _ ↦ key j, sum_sub_distrib, htel, zero_sub, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hcard]
    exact sum_le_sum fun j _ ↦ hp _
  · have key : ∀ j : ℕ, A ⟨z + j • Pi.single μ 1 + Pi.single μ 1, μ⟩ -
        A ⟨z + j • Pi.single μ 1, μ⟩ =
        (fun x ↦ A ⟨x, μ⟩) (z + (j + 1) • Pi.single μ 1) -
          (fun x ↦ A ⟨x, μ⟩) (z + j • Pi.single μ 1) := by
      intro j
      rw [succ_nsmul, ← add_assoc]
    rw [sum_congr rfl fun j _ ↦ key j, sum_range_sub_line (fun x ↦ A ⟨x, μ⟩) z μ, abs_zero]
    positivity
  · have key : ∀ j : ℕ, A ⟨z + j • Pi.single μ 1 + Pi.single ν 1, μ⟩ -
        A ⟨z + j • Pi.single μ 1, μ⟩ =
        curl (Pi.single · 1) A ⟨z + j • Pi.single μ 1, ν, μ, h⟩ + (g (j + 1) - g j) := by
      intro j
      rw [curl_apply]
      dsimp only
      rw [hg]
      dsimp only
      rw [succ_nsmul, ← add_assoc]
      ring
    rw [sum_congr rfl fun j _ ↦ key j, sum_add_distrib, htel, add_zero]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hcard]
    exact sum_le_sum fun j _ ↦ hp _

omit [Fintype ι] [NeZero N] in
/-- The holonomy changes by at most `N p` per step of a path. -/
theorem abs_lineHolonomy_pathEnd_sub_le (A : LatticeLink (ι → ZMod N) ι → ℝ) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (μ : ι) (x : ι → ZMod N)
    (w : List (ι × Bool)) :
    |lineHolonomy A μ (pathEnd (Pi.single · 1) x w) - lineHolonomy A μ x| ≤ N * p * w.length := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathEnd_cons, List.length_cons]
    have hstep : |lineHolonomy A μ (stepTarget (Pi.single · 1) x s) - lineHolonomy A μ x| ≤
        N * p := by
      obtain ⟨ν, _ | _⟩ := s
      · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte]
        have := abs_lineHolonomy_add_single_sub_le A hp hp0 μ ν (x - Pi.single ν 1)
        rwa [sub_add_cancel, abs_sub_comm] at this
      · simp only [stepTarget, ↓reduceIte]
        exact abs_lineHolonomy_add_single_sub_le A hp hp0 μ ν x
    calc |lineHolonomy A μ (pathEnd (Pi.single · 1) (stepTarget (Pi.single · 1) x s) w) -
          lineHolonomy A μ x|
        ≤ |lineHolonomy A μ (pathEnd (Pi.single · 1) (stepTarget (Pi.single · 1) x s) w) -
            lineHolonomy A μ (stepTarget (Pi.single · 1) x s)| +
          |lineHolonomy A μ (stepTarget (Pi.single · 1) x s) - lineHolonomy A μ x| :=
          abs_sub_le _ _ _
      _ ≤ N * p * w.length + N * p := add_le_add (ih _) hstep
      _ = N * p * ((w.length + 1 : ℕ) : ℝ) := by push_cast; ring

omit [NeZero N] in
/-- **Holonomies of parallel lines differ by at most `N p` times their distance.** -/
theorem abs_lineHolonomy_sub_le (A : LatticeLink (ι → ZMod N) ι → ℝ) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (μ : ι) (z z' : ι → ZMod N) :
    |lineHolonomy A μ z - lineHolonomy A μ z'| ≤ N * p * torusDist z z' := by
  have h := abs_lineHolonomy_pathEnd_sub_le A hp hp0 μ z'
    (axialWord (univ : Finset ι).toList (torusOffset z' z))
  rwa [pathEnd_axialWord_torusOffset, length_axialWord_torusOffset] at h

theorem sum_lineHolonomy (A : LatticeLink (ι → ZMod N) ι → ℝ) (μ : ι) :
    ∑ z, lineHolonomy A μ z = N * ∑ z, A ⟨z, μ⟩ := by
  unfold lineHolonomy
  rw [sum_comm]
  have h : ∀ j : ℕ, ∑ z, A ⟨z + j • Pi.single μ 1, μ⟩ = ∑ z, A ⟨z, μ⟩ := fun j ↦
    Fintype.sum_equiv (Equiv.addRight (j • Pi.single μ 1)) _ _ fun _ ↦ rfl
  rw [sum_congr rfl fun j _ ↦ h j, sum_const, card_range, nsmul_eq_mul]

/-- **A field of mean zero has holonomies at most `d N² p`**: the holonomies average to zero and
vary by at most `N p` per transverse step. -/
theorem abs_lineHolonomy_le_of_sum_eq_zero (A : LatticeLink (ι → ZMod N) ι → ℝ) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (μ : ι)
    (hA : ∑ z, A ⟨z, μ⟩ = 0) (z : ι → ZMod N) :
    |lineHolonomy A μ z| ≤ Fintype.card ι * N ^ 2 * p := by
  have hc : (0 : ℝ) < Fintype.card (ι → ZMod N) := Nat.cast_pos.2 Fintype.card_pos
  have key : (Fintype.card (ι → ZMod N) : ℝ) * lineHolonomy A μ z =
      ∑ z', (lineHolonomy A μ z - lineHolonomy A μ z') := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_lineHolonomy, hA, mul_zero,
      sub_zero]
  have hb : ∀ z', |lineHolonomy A μ z - lineHolonomy A μ z'| ≤ N * p * (Fintype.card ι * N) :=
    fun z' ↦ (abs_lineHolonomy_sub_le A hp hp0 μ z z').trans
      (mul_le_mul_of_nonneg_left (torusDist_le_card_mul z z') (by positivity))
  have h2 : (Fintype.card (ι → ZMod N) : ℝ) * |lineHolonomy A μ z| ≤
      (Fintype.card (ι → ZMod N) : ℝ) * (N * p * (Fintype.card ι * N)) := by
    rw [← abs_of_pos hc, ← abs_mul, key, abs_of_pos hc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z', |lineHolonomy A μ z - lineHolonomy A μ z'|
        ≤ ∑ _z' : ι → ZMod N, (N : ℝ) * p * (Fintype.card ι * N) := sum_le_sum fun z' _ ↦ hb z'
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have := le_of_mul_le_mul_left h2 hc
  calc |lineHolonomy A μ z| ≤ N * p * (Fintype.card ι * N) := this
    _ = Fintype.card ι * N ^ 2 * p := by ring

end Holonomy

/-! ### The seam -/

section Seam

variable {N : ℕ} [NeZero N]

omit [Fintype ι] in
/-- **Each coordinate line crosses the seam once**: if the link `(z, μ)` crosses the seam, the
other links of its line do not. -/
theorem le_of_not_le_valMinAbs (z₀ z : ι → ZMod N) (μ : ι)
    (h : ¬ 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) {j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    2 * (((z + j • Pi.single μ 1 : ι → ZMod N) μ - z₀ μ).valMinAbs + 1) ≤ N := by
  by_contra h'
  set a := z μ - z₀ μ with ha
  have hb : (z + j • Pi.single μ 1 : ι → ZMod N) μ - z₀ μ = a + (j : ZMod N) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ha]
    ring
  rw [hb] at h'
  have h1 := ZMod.valMinAbs_mem_Ioc a
  have h2 := ZMod.valMinAbs_mem_Ioc (a + (j : ZMod N))
  simp only [Set.mem_Ioc] at h1 h2
  have heq : (a + (j : ZMod N)).valMinAbs = a.valMinAbs := by omega
  have hj : ((j : ℕ) : ZMod N) = 0 := by
    have := congrArg (fun t : ℤ ↦ (t : ZMod N)) heq
    simp only [ZMod.coe_valMinAbs] at this
    linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at hj
  exact Nat.not_dvd_of_pos_of_lt hj0 hjN hj

/-- **The seam base-point bound**: a link crossing the seam carries the holonomy of its line minus
the inner links of the line. -/
theorem abs_sub_gradient_basePointPotential_le_of_seam (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (z₀ z : ι → ZMod N) (μ : ι) {p : ℝ} (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p)
    (hp0 : 0 ≤ p) (hA : ∑ z, A ⟨z, μ⟩ = 0) (h : ¬ 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) :
    |A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩| ≤
      Fintype.card ι * N ^ 2 * p + N * ((2 * (Fintype.card ι * N) + 2) ^ 2 *
        curlMass N A z₀ (2 * (Fintype.card ι * N) + 4)) := by
  set χ := basePointPotential A z₀
  set B : LatticeLink (ι → ZMod N) ι → ℝ := fun c ↦ A c - gradient (Pi.single · 1) χ c with hB
  set K : ℝ := (2 * (Fintype.card ι * N) + 2) ^ 2 *
    curlMass N A z₀ (2 * (Fintype.card ι * N) + 4)
  have hsum : ∑ j ∈ range N, B ⟨z + j • Pi.single μ 1, μ⟩ = lineHolonomy A μ z := by
    simp only [hB, sum_sub_distrib, sum_range_gradient_line, sub_zero]
    rfl
  rw [← add_sum_erase _ _ (mem_range.2 (NeZero.pos N))] at hsum
  have h0 : B ⟨z + (0 : ℕ) • Pi.single μ 1, μ⟩ = B ⟨z, μ⟩ := by simp
  rw [h0] at hsum
  have hinner : ∀ j ∈ (range N).erase 0, |B ⟨z + j • Pi.single μ 1, μ⟩| ≤ K := by
    intro j hj
    obtain ⟨hj0, hjN⟩ := mem_erase.1 hj
    have hjN' := mem_range.1 hjN
    refine (abs_sub_gradient_basePointPotential_le_of_inner A z₀ _ μ
      (le_of_not_le_valMinAbs z₀ z μ h (Nat.pos_of_ne_zero hj0) hjN')).trans ?_
    have hD := torusDist_le_card_mul (z + j • Pi.single μ 1) z₀
    have hD0 := torusDist_nonneg' (ι := ι) (z + j • Pi.single μ 1) z₀
    have hc0 := curlMass_nonneg A z₀ (2 * torusDist (z + j • Pi.single μ 1) z₀ + 4)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (curlMass_mono A (a := 0) (by rw [torusDist_self]) (by linarith)) hc0 (by positivity)
  have hcard : (#((range N).erase 0) : ℝ) ≤ N := by
    rw [card_erase_of_mem (mem_range.2 (NeZero.pos N)), card_range]
    exact_mod_cast Nat.sub_le N 1
  have hK0 : 0 ≤ K := by
    have := curlMass_nonneg A z₀ (2 * (Fintype.card ι * N) + 4)
    positivity
  have heq : B ⟨z, μ⟩ = lineHolonomy A μ z -
      ∑ j ∈ (range N).erase 0, B ⟨z + j • Pi.single μ 1, μ⟩ := by linarith
  change |B ⟨z, μ⟩| ≤ _
  rw [heq]
  refine (abs_sub _ _).trans (add_le_add (abs_lineHolonomy_le_of_sum_eq_zero A hp hp0 μ hA z) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hinner).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hK0

omit [LinearOrder ι] [NeZero N] in
/-- A link crossing the seam is at distance at least `(N - 1)/2` from the base point. -/
theorem le_of_not_le_valMinAbs_torusDist (z₀ z : ι → ZMod N) (μ : ι)
    (h : ¬ 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N) : (N : ℝ) ≤ 2 * torusDist z z₀ + 1 := by
  have h1 := natAbs_valMinAbs_le_torusDist z z₀ μ
  have h2 : (N : ℤ) ≤ 2 * ((z μ - z₀ μ).valMinAbs.natAbs : ℤ) + 1 := by omega
  have h3 : (N : ℝ) ≤ 2 * (((z μ - z₀ μ).valMinAbs.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  linarith

end Seam

/-! ### The base-point bound -/

section BasePointBound

omit [Fintype ι] [LinearOrder ι] in
/-- `t³ ≤ 6 δ⁻³ e^{δ t}` for `t ≥ 0`. -/
theorem pow_three_le_mul_exp {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    t ^ 3 ≤ 6 / δ ^ 3 * Real.exp (δ * t) := by
  have h := Real.pow_div_factorial_le_exp (δ * t) (mul_nonneg hδ.le ht) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hδ 3]

variable (ι) in
/-- **The base-point gauge on the torus**: for every `ε > 0` there is `K` such that for every
torus `(ℤ/N)^ι`, every field `A` of mean zero in each direction with `|curl A| ≤ p` and every base
point `z₀`, `|A - ∇λ| ≤ K e^{ε d(c, z₀)} p` on every link `c`, `λ = basePointPotential A z₀`.
Off the seam this is the closed-loop bound; on the seam the holonomy of the line, of mean zero, is
at most `d N² p` and `N ≤ 2 d(c, z₀) + 1`. -/
theorem exists_abs_sub_gradient_basePointPotential_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ)
      (z₀ : ι → ZMod N) (p : ℝ), 0 ≤ p → (∀ P, |curl (Pi.single · 1) A P| ≤ p) →
      (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) → ∀ c : LatticeLink (ι → ZMod N) ι,
        |A c - gradient (Pi.single · 1) (basePointPotential A z₀) c| ≤
          K * Real.exp (ε * torusDist c.site z₀) * p := by
  set d : ℝ := (Fintype.card ι : ℝ) with hd_def
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set δ : ℝ := ε / (4 * d + 3) with hδ_def
  have hδ : 0 < δ := by positivity
  have hδε : (4 * d + 3) * δ = ε := by rw [hδ_def]; field_simp
  set T := torusExpSum (Fintype.card ι) δ
  have hT : 0 ≤ T := torusExpSum_nonneg _ hδ
  set K₁ : ℝ := 4 * d + 4 * d ^ 2 * T * Real.exp (2 * δ) +
    2 * (4 * d + 2) ^ 2 * d ^ 2 * T * Real.exp (4 * δ) with hK₁_def
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨6 / δ ^ 3 * K₁ * Real.exp ε, by positivity,
    fun N _ A z₀ p hp0 hp hA c ↦ ?_⟩
  obtain ⟨z, μ⟩ := c
  set D := torusDist z z₀ with hD_def
  have hD : 0 ≤ D := torusDist_nonneg' z z₀
  set u := D + 1 with hu_def
  have hu : 1 ≤ u := by linarith
  set E := Real.exp ((4 * d + 2) * δ * u) with hE_def
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hcm : ∀ r, curlMass N A z₀ r ≤ d ^ 2 * T * Real.exp (δ * r) * p := fun r ↦
    curlMass_le A z₀ r hp hp0 hδ
  have hu23 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by norm_num)
  have hpoly : |A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩| ≤
      K₁ * u ^ 3 * E * p := by
    by_cases h : 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N
    · refine (abs_sub_gradient_basePointPotential_le_of_inner A z₀ z μ h).trans ?_
      have h2 : Real.exp (δ * (2 * D + 4)) = Real.exp (2 * δ) * Real.exp (2 * δ * u) := by
        rw [← Real.exp_add, hu_def]
        ring_nf
      have h3 : Real.exp (2 * δ * u) ≤ E := by
        have : 0 ≤ d * δ * u := by positivity
        exact Real.exp_le_exp.2 (by nlinarith)
      have hk : 4 * d ^ 2 * T * Real.exp (2 * δ) ≤ K₁ := by
        have : 0 ≤ 4 * d + 2 * (4 * d + 2) ^ 2 * d ^ 2 * T * Real.exp (4 * δ) := by positivity
        rw [hK₁_def]
        linarith
      calc (2 * D + 2) ^ 2 * curlMass N A z₀ (2 * D + 4)
          ≤ (2 * D + 2) ^ 2 * (d ^ 2 * T * Real.exp (δ * (2 * D + 4)) * p) :=
            mul_le_mul_of_nonneg_left (hcm _) (by positivity)
        _ = (4 * d ^ 2 * T * Real.exp (2 * δ)) * u ^ 2 * Real.exp (2 * δ * u) * p := by
            rw [h2, hu_def]
            ring
        _ ≤ K₁ * u ^ 3 * E * p := by gcongr
    · have hs := abs_sub_gradient_basePointPotential_le_of_seam A z₀ z μ hp hp0 (hA μ) h
      have hN := le_of_not_le_valMinAbs_torusDist z₀ z μ h
      have hN2 : (N : ℝ) ≤ 2 * u := by linarith
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      refine hs.trans ?_
      have a1 : d * N ^ 2 * p ≤ 4 * d * u ^ 3 * E * p := by
        have : (N : ℝ) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ hN0 hN2 2
        calc d * N ^ 2 * p ≤ d * (2 * u) ^ 2 * p := by gcongr
          _ = 4 * d * u ^ 2 * 1 * p := by ring
          _ ≤ 4 * d * u ^ 3 * E * p := by gcongr
      have b1 : 2 * (d * N) + 2 ≤ (4 * d + 2) * u := by nlinarith
      have b2 : Real.exp (δ * (2 * (d * N) + 4)) ≤ Real.exp (4 * δ) * E := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith
      have hcm' : curlMass N A z₀ (2 * (d * N) + 4) ≤
          d ^ 2 * T * (Real.exp (4 * δ) * E) * p :=
        (hcm _).trans (by gcongr)
      have hcmN := curlMass_nonneg A z₀ (2 * (d * N) + 4)
      have b3 : (2 * (d * N) + 2) ^ 2 ≤ ((4 * d + 2) * u) ^ 2 :=
        pow_le_pow_left₀ (by positivity) b1 2
      have a2 : N * ((2 * (d * N) + 2) ^ 2 * curlMass N A z₀ (2 * (d * N) + 4)) ≤
          (2 * u) * (((4 * d + 2) * u) ^ 2 * (d ^ 2 * T * (Real.exp (4 * δ) * E) * p)) :=
        mul_le_mul hN2 (mul_le_mul b3 hcm' hcmN (by positivity)) (by positivity) (by positivity)
      have hk : 4 * d + 2 * (4 * d + 2) ^ 2 * d ^ 2 * T * Real.exp (4 * δ) ≤ K₁ := by
        have : 0 ≤ 4 * d ^ 2 * T * Real.exp (2 * δ) := by positivity
        rw [hK₁_def]
        linarith
      calc d * N ^ 2 * p + N * ((2 * (d * N) + 2) ^ 2 * curlMass N A z₀ (2 * (d * N) + 4))
          ≤ 4 * d * u ^ 3 * E * p +
              (2 * u) * (((4 * d + 2) * u) ^ 2 * (d ^ 2 * T * (Real.exp (4 * δ) * E) * p)) :=
            add_le_add a1 a2
        _ = (4 * d + 2 * (4 * d + 2) ^ 2 * d ^ 2 * T * Real.exp (4 * δ)) * u ^ 3 * E * p := by
            ring
        _ ≤ K₁ * u ^ 3 * E * p := by gcongr
  have hu3 := pow_three_le_mul_exp hδ (by linarith : (0 : ℝ) ≤ u)
  have hexp : Real.exp (δ * u) * E = Real.exp ε * Real.exp (ε * D) := by
    rw [hE_def, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination u * hδε + ε * hu_def
  calc |A ⟨z, μ⟩ - gradient (Pi.single · 1) (basePointPotential A z₀) ⟨z, μ⟩|
      ≤ K₁ * u ^ 3 * E * p := hpoly
    _ ≤ K₁ * (6 / δ ^ 3 * Real.exp (δ * u)) * E * p := by gcongr
    _ = 6 / δ ^ 3 * K₁ * (Real.exp (δ * u) * E) * p := by ring
    _ = 6 / δ ^ 3 * K₁ * Real.exp ε * Real.exp (ε * D) * p := by rw [hexp]; ring

end BasePointBound

/-! ### Kernel sums -/

section KernelSum

omit [Fintype ι] [LinearOrder ι] in
/-- A linear map on `ℝ^α` applied to `B` is the sum of `B` against its kernel. -/
theorem linearMap_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (T : (α → ℝ) →ₗ[ℝ] β → ℝ) (B : α → ℝ) (b : β) :
    T B b = ∑ a, B a * T (Pi.single a 1) b := by
  conv_lhs => rw [← Finset.univ_sum_single B]
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  have h : (Pi.single a (B a) : α → ℝ) = B a • Pi.single a 1 := by
    ext j
    by_cases hj : j = a
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- A scaled difference of a linear map is the sum of `B` against the scaled kernel
difference. -/
theorem mul_sub_linearMap_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (T : (α → ℝ) →ₗ[ℝ] β → ℝ) (B : α → ℝ) (a : ℝ) (b b' : β) :
    a * (T B b' - T B b) = ∑ c, B c * (a * (T (Pi.single c 1) b' - T (Pi.single c 1) b)) := by
  rw [linearMap_apply_eq_sum T B b', linearMap_apply_eq_sum T B b, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun c _ ↦ by ring

omit [Fintype ι] [LinearOrder ι] in
/-- A difference of scaled differences of a linear map is the sum of `B` against the same
difference of its kernel. -/
theorem mul_sub_sub_linearMap_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (T : (α → ℝ) →ₗ[ℝ] β → ℝ) (B : α → ℝ) (a : ℝ) (b₁ b₂ b₃ b₄ : β) :
    a * (T B b₁ - T B b₂) - a * (T B b₃ - T B b₄) =
      ∑ c, B c * (a * (T (Pi.single c 1) b₁ - T (Pi.single c 1) b₂) -
        a * (T (Pi.single c 1) b₃ - T (Pi.single c 1) b₄)) := by
  rw [mul_sub_linearMap_apply_eq_sum T B a b₂ b₁, mul_sub_linearMap_apply_eq_sum T B a b₄ b₃,
    ← sum_sub_distrib]
  exact sum_congr rfl fun c _ ↦ by ring

variable {N : ℕ} [NeZero N]

/-- **Exponential growth against exponential decay**: if `2 (d + 1) ε ≤ γ`, the sum over `z'` of
`e^{ε d(z', z₀)} e^{-γ |z - z'|}` is at most `e^{ε d(z, z₀)} ∑ e^{-ε d}`, `|·|` the sup
distance. -/
theorem sum_exp_mul_torusDist_mul_exp_neg_le {ε γ : ℝ} (hε : 0 < ε)
    (hγ : 2 * (Fintype.card ι + 1) * ε ≤ γ) (z z₀ : ι → ZMod N) :
    ∑ z' : ι → ZMod N, Real.exp (ε * torusDist z' z₀) *
        Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) ≤
      Real.exp (ε * torusDist z z₀) * torusExpSum (Fintype.card ι) ε := by
  have hT : ∑ z' : ι → ZMod N, Real.exp (-(ε * torusDist z z')) ≤
      torusExpSum (Fintype.card ι) ε := by
    simpa only [torusExpSum] using sum_exp_neg_mul_torusDist_le z hε
  calc ∑ z' : ι → ZMod N, Real.exp (ε * torusDist z' z₀) *
        Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖))
      ≤ ∑ z' : ι → ZMod N, Real.exp (ε * torusDist z z₀) *
          Real.exp (-(ε * torusDist z z')) := sum_le_sum fun z' _ ↦ by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 := torusDist_triangle z' z z₀
        have h2 := torusDist_le_card_mul_norm z z'
        have h3 : torusDist z' z = torusDist z z' := torusDist_comm _ _
        have hn : 0 ≤ ‖fun σ ↦ (z σ - z' σ).valMinAbs‖ := norm_nonneg _
        have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hγ hn, mul_le_mul_of_nonneg_left h2 hε.le,
          mul_le_mul_of_nonneg_left h1 hε.le, mul_nonneg hε.le hn,
          mul_nonneg (mul_nonneg hd hε.le) hn]
    _ = Real.exp (ε * torusDist z z₀) * ∑ z' : ι → ZMod N, Real.exp (-(ε * torusDist z z')) := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
/-- **A field growing like `e^{ε d(·, z₀)}` against a kernel decaying like `e^{-γ |z - ·|}`**:
if `|B c| ≤ K e^{ε d(c, z₀)} p`, `|k c| ≤ w e^{-γ |z - c|}` and `2 (d + 1) ε ≤ γ`, then
`|∑ B k| ≤ K w p d (∑ e^{-ε d}) e^{ε d(z, z₀)}`. -/
theorem abs_sum_mul_le_of_exp {B k : LatticeLink (ι → ZMod N) ι → ℝ} {K w p ε γ : ℝ}
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hp : 0 ≤ p) (hε : 0 < ε)
    (hγ : 2 * (Fintype.card ι + 1) * ε ≤ γ) (z z₀ : ι → ZMod N)
    (hB : ∀ c, |B c| ≤ K * Real.exp (ε * torusDist c.site z₀) * p)
    (hk : ∀ c, |k c| ≤ w * Real.exp (-(γ * ‖fun σ ↦ (z σ - c.site σ).valMinAbs‖))) :
    |∑ c, B c * k c| ≤
      K * w * p * (Fintype.card ι * torusExpSum (Fintype.card ι) ε) *
        Real.exp (ε * torusDist z z₀) := by
  have hS := sum_exp_mul_torusDist_mul_exp_neg_le hε hγ z z₀
  calc |∑ c, B c * k c| ≤ ∑ c, |B c * k c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : LatticeLink (ι → ZMod N) ι, K * w * p * (Real.exp (ε * torusDist c.site z₀) *
          Real.exp (-(γ * ‖fun σ ↦ (z σ - c.site σ).valMinAbs‖))) := sum_le_sum fun c _ ↦ by
        rw [abs_mul]
        calc |B c| * |k c| ≤ (K * Real.exp (ε * torusDist c.site z₀) * p) *
              (w * Real.exp (-(γ * ‖fun σ ↦ (z σ - c.site σ).valMinAbs‖))) :=
            mul_le_mul (hB c) (hk c) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = K * w * p * ∑ _μ : ι, ∑ z' : ι → ZMod N, Real.exp (ε * torusDist z' z₀) *
          Real.exp (-(γ * ‖fun σ ↦ (z σ - z' σ).valMinAbs‖)) := by
        rw [← mul_sum, sum_latticeLink_eq]
    _ ≤ K * w * p * ∑ _μ : ι, Real.exp (ε * torusDist z z₀) *
          torusExpSum (Fintype.card ι) ε := by
        gcongr with μ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end KernelSum

/-! ### Minimisers of gradients -/

section Gradient

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **`H_k` maps gradients to gradients**: `H_k ∇χ = ∇ψ` for some potential `ψ` on the fine
torus. -/
theorem exists_lineLandauMinimizer_gradient_eq (k : ℕ) (χ : (ι → ZMod N) → ℝ) :
    ∃ ψ : (ι → ZMod (torusSize L N k)) → ℝ,
      lineLandauMinimizer L N k (gradient (Pi.single · 1) χ) = gradient (Pi.single · 1) ψ := by
  obtain ⟨χ', hχ'⟩ := iterSiteAverage_surjective (ι := ι) (L := L) (N := N) k χ
  have hc : curl (Pi.single · 1) (lineLandauMinimizer L N k (gradient (Pi.single · 1) χ) -
      gradient (Pi.single · 1) χ') = 0 := by
    rw [map_sub, curl_lineLandauMinimizer_eq_zero k (curl_gradient _), curl_gradient,
      sub_zero]
  have hQ : iterLineAverage L N k (lineLandauMinimizer L N k (gradient (Pi.single · 1) χ) -
      gradient (Pi.single · 1) χ') = 0 := by
    rw [map_sub, iterLineAverage_lineLandauMinimizer, iterLineAverage_gradient, hχ', sub_self]
  obtain ⟨φ, -, hφ⟩ := exists_eq_gradient_of_curl_eq_zero_of_iterLineAverage_eq_zero k hc hQ
  exact ⟨φ + χ', by rw [map_add, ← hφ, sub_add_cancel]⟩

end Gradient

/-! ### The linear potential on a ball of blocks -/

section Linear

/-- The sites of the fine torus `(ℤ/nN)^ι` whose block is within sup distance `R` of `z₀`. -/
def torusBlockBall (n N : ℕ) (z₀ : ι → ZMod N) (R : ℝ) : Set (ι → ZMod (n * N)) :=
  {y | ‖fun σ ↦ (torusBlockIndex n N y σ - z₀ σ).valMinAbs‖ ≤ R}

/-- **The linear potential** `y ↦ ∑_σ f(σ) (y - y₀)_σ` around `y₀`, in the coordinates
`(y - y₀).valMinAbs`. -/
noncomputable def linearPotential {M : ℕ} (f : ι → ℝ) (y₀ y : ι → ZMod M) : ℝ :=
  ∑ σ, f σ * (torusOffset y₀ y σ : ℝ)

/-- **The linear potential has constant gradient off the seam**: `∇(∑ f_σ (y - y₀)_σ) = f_μ` on
`(y, μ)` when the coordinate `μ` of `y - y₀` does not cross the seam. -/
theorem gradient_linearPotential {M : ℕ} [NeZero M] (f : ι → ℝ) (y₀ y : ι → ZMod M) (μ : ι)
    (h : 2 * ((y μ - y₀ μ).valMinAbs + 1) ≤ M) :
    gradient (Pi.single · 1) (linearPotential f y₀) ⟨y, μ⟩ = f μ := by
  rw [gradient_apply]
  simp only [LatticeLink.target, linearPotential]
  rw [torusOffset_add_single y₀ y μ h, ← sum_sub_distrib,
    sum_eq_single μ (fun σ _ hσ ↦ by simp [Pi.single_eq_of_ne hσ]) (by simp),
    Pi.add_apply, Pi.single_eq_same]
  push_cast
  ring

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **The block chart of the fine coordinates**: if the block of `y` is within `(N - 1)/2` of
`z₀` in the coordinate `μ` and `n` is odd, the coordinate `μ` of `y` around the centre of `z₀` is
`n` times that of its block plus its offset in the block. -/
theorem valMinAbs_sub_torusBlockCenter (hn : Odd n) (y : ι → ZMod (n * N)) (z₀ : ι → ZMod N)
    (μ : ι) (h : 2 * |(torusBlockIndex n N y μ - z₀ μ).valMinAbs| + 1 ≤ N) :
    (y μ - torusBlockCenter n N z₀ μ).valMinAbs =
      n * (torusBlockIndex n N y μ - z₀ μ).valMinAbs + torusBlockOffset n N y μ := by
  set z := torusBlockIndex n N y with hz
  set v := (z μ - z₀ μ).valMinAbs with hv
  set r := torusBlockOffset n N y μ with hr_def
  have hr : |r| ≤ (n / 2 : ℕ) := abs_torusBlockOffset_le hn y μ
  obtain ⟨h', hh⟩ := hn
  have hn2 : n / 2 = h' := by omega
  have hnZ : (n : ℤ) = 2 * h' + 1 := by exact_mod_cast hh
  rw [hn2] at hr
  have hdiv : (N : ℤ) ∣ ((z μ).val : ℤ) - (z₀ μ).val - v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hv, ZMod.coe_valMinAbs, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := hdiv
  rw [ZMod.valMinAbs_spec]
  constructor
  · have e : (((n * (z μ).val + n / 2 : ℕ) : ℤ) + r - ((n * (z₀ μ).val + n / 2 : ℕ) : ℤ)) =
        (n * v + r) + ((n * N : ℕ) : ℤ) * k := by
      push_cast
      linear_combination (n : ℤ) * hk
    have e' := congrArg (fun t : ℤ ↦ (t : ZMod (n * N))) e
    rw [Int.cast_add (n * v + r), Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at e'
    have hy := congrFun (torusBlockCenter_torusBlockIndex_add_torusBlockOffset y) μ
    rw [← hy, ← e']
    simp only [Pi.add_apply, torusBlockCenter]
    push_cast
    ring
  · have h1 := abs_le.1 hr
    have h3 : (n : ℤ) * v ≤ n * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (by positivity)
    have h4 : (n : ℤ) * -|v| ≤ n * v :=
      mul_le_mul_of_nonneg_left (neg_abs_le v) (by positivity)
    have h6 : (n : ℤ) * (2 * |v|) ≤ n * (N - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simp only [Set.mem_Ioc]
    push_cast
    constructor <;> nlinarith

omit [LinearOrder ι] in
/-- **The fine chart is unwrapped on a ball of blocks**: if `2 (R + 1) ≤ N`, `n` is odd and the
block of `y` is within sup distance `R` of `z₀`, the coordinates of `y` around the centre of `z₀`
do not reach the seam. -/
theorem two_mul_valMinAbs_sub_torusBlockCenter_add_one_le (hn : Odd n) {z₀ : ι → ZMod N}
    {R : ℝ} (hR : 2 * (R + 1) ≤ N) {y : ι → ZMod (n * N)} (hy : y ∈ torusBlockBall n N z₀ R)
    (μ : ι) :
    2 * ((y μ - torusBlockCenter n N z₀ μ).valMinAbs + 1) ≤ ((n * N : ℕ) : ℤ) := by
  set v := (torusBlockIndex n N y μ - z₀ μ).valMinAbs with hv
  have hvR : |(v : ℝ)| ≤ R := by
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm (fun σ ↦ (torusBlockIndex n N y σ - z₀ σ).valMinAbs) μ).trans hy
  have hvN : 2 * |v| + 2 ≤ (N : ℤ) := by
    have : (2 * |(v : ℝ)| + 2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  rw [valMinAbs_sub_torusBlockCenter hn y z₀ μ (by linarith)]
  have hr := abs_torusBlockOffset_le hn y μ
  obtain ⟨h', hh⟩ := hn
  have hn2 : n / 2 = h' := by omega
  rw [hn2] at hr
  have hnZ : (n : ℤ) = 2 * h' + 1 := by exact_mod_cast hh
  have h1 := abs_le.1 hr
  have h3 : (n : ℤ) * v ≤ n * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (by positivity)
  have h6 : (n : ℤ) * (2 * |v|) ≤ n * (N - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  push_cast
  nlinarith

omit [LinearOrder ι] [NeZero n] [NeZero N] in
/-- The blocks of a ball of blocks are within `ℓ¹` distance `d R` of the centre. -/
theorem torusDist_torusBlockIndex_le {z₀ : ι → ZMod N} {R : ℝ} {y : ι → ZMod (n * N)}
    (hy : y ∈ torusBlockBall n N z₀ R) :
    torusDist (torusBlockIndex n N y) z₀ ≤ Fintype.card ι * R :=
  (torusDist_le_card_mul_norm _ _).trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))

omit [NeZero n] in
/-- Subtracting the directionwise mean leaves a field of mean zero in each direction. -/
theorem sum_sub_dirMean_eq_zero (A : LatticeLink (ι → ZMod N) ι → ℝ) (μ : ι) :
    ∑ z, (A ⟨z, μ⟩ - (Fintype.card (ι → ZMod N) : ℝ)⁻¹ * ∑ z', A ⟨z', μ⟩) = 0 := by
  have hc : (Fintype.card (ι → ZMod N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc, sub_self]

end Linear

/-! ### Curvature control in local gauges -/

section LocalGauge

variable (ι) in
/-- **Curvature control of the straight-line minimiser in local gauges**: for `0 ≤ θ < 1` and `R`
there is `C` such that for every odd `n`, every `N ≥ 2 (R + 1)`, every coarse field `A` with
`|curl A| ≤ p` and every centre `z₀`, there is a gauge transform `G = H A - ∇ν` of
`H A = lineLandauMinimizer n N 1 A` which, on the fine sites `y` whose block is within sup
distance `R` of `z₀` (`torusBlockBall`), satisfies
(i) `|G(y, μ)| ≤ C n⁻¹ p`;
(ii) `|n (G(y + e_α, μ) - G(y, μ))| ≤ C n⁻¹ p`;
(iii) for `|s|₁ ≤ n`, `|n (G(y + s + e_α, μ) - G(y + s, μ)) - n (G(y + e_α, μ) - G(y, μ))| ≤
C n⁻¹ (|s|₁ / n)^θ p`, all sites involved in the ball.
The gauge is `ν = n⁻¹ ∑_σ f_σ (y - y₀)_σ + ψ`: `f` the directionwise mean of `A`, `y₀` the centre
of `z₀`, and `H ∇λ = ∇ψ` for the base-point potential `λ` of `A - f`. On the ball `G = H B`,
`B = A - f - ∇λ`, `|B| ≤ K e^{ε d(·, z₀)} p`, against the exponential decay of the kernel. -/
theorem exists_localGauge_lineLandauMinimizer {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (R : ℝ) :
    ∃ C : ℝ, ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n → 2 * (R + 1) ≤ N →
      ∀ (A : LatticeLink (ι → ZMod N) ι → ℝ) (z₀ : ι → ZMod N) (p : ℝ), 0 ≤ p →
        (∀ P, |curl (Pi.single · 1) A P| ≤ p) →
        ∃ G : LatticeLink (ι → ZMod (n * N)) ι → ℝ,
          (∃ ν : (ι → ZMod (n * N)) → ℝ,
            ∀ l, G l = lineLandauMinimizer n N 1 A l - gradient (Pi.single · 1) ν l) ∧
          (∀ y ∈ torusBlockBall n N z₀ R, ∀ μ, |G ⟨y, μ⟩| ≤ C * (n : ℝ)⁻¹ * p) ∧
          (∀ y ∈ torusBlockBall n N z₀ R, ∀ α, y + Pi.single α 1 ∈ torusBlockBall n N z₀ R →
            ∀ μ, |(n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩)| ≤ C * (n : ℝ)⁻¹ * p) ∧
          ∀ (y : ι → ZMod (n * N)) (s : ι → ℤ) (α μ : ι), ∑ σ, |(s σ : ℝ)| ≤ n →
            y ∈ torusBlockBall n N z₀ R → y + Pi.single α 1 ∈ torusBlockBall n N z₀ R →
            y + (fun σ ↦ (s σ : ZMod (n * N))) ∈ torusBlockBall n N z₀ R →
            y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 ∈ torusBlockBall n N z₀ R →
            |(n : ℝ) * (G ⟨y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1, μ⟩ -
                G ⟨y + fun σ ↦ (s σ : ZMod (n * N)), μ⟩) -
              (n : ℝ) * (G ⟨y + Pi.single α 1, μ⟩ - G ⟨y, μ⟩)| ≤
              C * (n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ * p := by
  obtain ⟨C₁, γ₁, hγ₁, hk₁⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, hk₂⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₃, γ₃, hγ₃, hk₃⟩ :=
    exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le (ι := ι) hθ0 hθ1
  set d : ℝ := (Fintype.card ι : ℝ) with hd_def
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set γ := min γ₁ (min γ₂ γ₃) with hγ_def
  have hγ : 0 < γ := lt_min hγ₁ (lt_min hγ₂ hγ₃)
  set ε : ℝ := γ / (2 * (d + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hεγ : 2 * (d + 1) * ε = γ := by
    have hd1 : 2 * (d + 1) ≠ 0 := by positivity
    rw [hε_def, mul_div_assoc']
    exact mul_div_cancel_left₀ γ hd1
  obtain ⟨K, hK, hBK⟩ := exists_abs_sub_gradient_basePointPotential_le ι hε
  set T := torusExpSum (Fintype.card ι) ε with hT_def
  have hT : 0 ≤ T := torusExpSum_nonneg _ hε
  set C' := max C₁ 0 + max C₂ 0 + max C₃ 0 with hC'_def
  have hC1 : max C₁ 0 ≤ C' := by
    have := le_max_right C₂ 0; have := le_max_right C₃ 0; linarith
  have hC2 : max C₂ 0 ≤ C' := by
    have := le_max_right C₁ 0; have := le_max_right C₃ 0; linarith
  have hC3 : max C₃ 0 ≤ C' := by
    have := le_max_right C₁ 0; have := le_max_right C₂ 0; linarith
  refine ⟨K * C' * (d * T) * Real.exp (ε * (d * R)), fun n N _ _ hn hR A z₀ p hp0 hp ↦ ?_⟩
  set f : ι → ℝ := fun μ ↦ (Fintype.card (ι → ZMod N) : ℝ)⁻¹ * ∑ z, A ⟨z, μ⟩ with hf
  set A₀ : LatticeLink (ι → ZMod N) ι → ℝ := A - fun c ↦ f c.dir with hA₀
  set χ := basePointPotential A₀ z₀ with hχ
  set B : LatticeLink (ι → ZMod N) ι → ℝ := A₀ - gradient (Pi.single · 1) χ with hB_def
  have hA : A = (fun c ↦ f c.dir) + B + gradient (Pi.single · 1) χ := by
    rw [hB_def, hA₀]; abel
  have hcurl : ∀ P, |curl (Pi.single · 1) A₀ P| ≤ p := by
    rw [hA₀, map_sub, curl_dirConst, sub_zero]; exact hp
  have hmean : ∀ μ, ∑ z, A₀ ⟨z, μ⟩ = 0 := fun μ ↦ sum_sub_dirMean_eq_zero A μ
  have hB : ∀ c, |B c| ≤ K * Real.exp (ε * torusDist c.site z₀) * p :=
    hBK N A₀ z₀ p hp0 hcurl hmean
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ι → ZMod (n * N)) → ℝ,
      lineLandauMinimizer n N 1 (gradient (Pi.single · 1) χ) = gradient (Pi.single · 1) ψ :=
    exists_lineLandauMinimizer_gradient_eq (L := n) 1 χ
  have hHA : lineLandauMinimizer n N 1 A = lineLandauMinimizer n N 1 (fun c ↦ f c.dir) +
      lineLandauMinimizer n N 1 B + lineLandauMinimizer n N 1 (gradient (Pi.single · 1) χ) := by
    rw [← map_add, ← map_add, ← hA]
  set ν : (ι → ZMod (n * N)) → ℝ :=
    linearPotential (fun μ ↦ (n : ℝ)⁻¹ * f μ) (torusBlockCenter n N z₀) + ψ with hν
  set G : LatticeLink (ι → ZMod (n * N)) ι → ℝ :=
    fun l ↦ lineLandauMinimizer n N 1 A l - gradient (Pi.single · 1) ν l with hGdef
  have hGB : ∀ y ∈ torusBlockBall n N z₀ R, ∀ μ,
      G ⟨y, μ⟩ = (lineLandauMinimizer n N 1 B : LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩ := by
    intro y hy μ
    have hl := gradient_linearPotential (fun μ ↦ (n : ℝ)⁻¹ * f μ) (torusBlockCenter n N z₀) y μ
      (two_mul_valMinAbs_sub_torusBlockCenter_add_one_le hn hR hy μ)
    have e1 : lineLandauMinimizer n N 1 A (⟨y, μ⟩ : LatticeLink (ι → ZMod (n * N)) ι) =
        (n : ℝ)⁻¹ * f μ + lineLandauMinimizer n N 1 B ⟨y, μ⟩ +
          gradient (Pi.single · 1) ψ ⟨y, μ⟩ := by
      rw [hHA, hψ, lineLandauMinimizer_dirConst, pow_one]
      rfl
    rw [hGdef]
    dsimp only
    rw [e1, hν, map_add, Pi.add_apply, hl]
    ring
  have hdist : ∀ y ∈ torusBlockBall n N z₀ R, torusDist (torusBlockIndex n N y) z₀ ≤ d * R :=
    fun y hy ↦ torusDist_torusBlockIndex_le hy
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hfin : ∀ w x D : ℝ, 0 ≤ w → w ≤ C' → 0 ≤ x → D ≤ d * R →
      K * (w * x) * p * (d * T) * Real.exp (ε * D) ≤
        K * C' * (d * T) * Real.exp (ε * (d * R)) * x * p := by
    intro w x D hw hwC hx hD
    calc K * (w * x) * p * (d * T) * Real.exp (ε * D)
        ≤ K * (C' * x) * p * (d * T) * Real.exp (ε * (d * R)) := by gcongr
      _ = _ := by ring
  refine ⟨G, ⟨ν, fun l ↦ rfl⟩, fun y hy μ ↦ ?_, fun y hy α hy' μ ↦ ?_,
    fun y s α μ hs hy hyα hys hysα ↦ ?_⟩
  · rw [hGB y hy μ, linearMap_apply_eq_sum]
    refine (abs_sum_mul_le_of_exp hK (w := max C₁ 0 * (n : ℝ)⁻¹) (by positivity) hp0 hε
      (hεγ.le.trans (min_le_left _ _)) (torusBlockIndex n N y) z₀ hB
      fun c ↦ (hk₁ n N hn c.site c.dir y μ).trans ?_).trans
      (hfin _ _ _ (le_max_right _ _) hC1 hn0 (hdist y hy))
    gcongr
    exact le_max_left _ _
  · rw [hGB _ hy' μ, hGB y hy μ, mul_sub_linearMap_apply_eq_sum]
    refine (abs_sum_mul_le_of_exp hK (w := max C₂ 0 * (n : ℝ)⁻¹) (by positivity) hp0 hε
      (hεγ.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (torusBlockIndex n N y) z₀ hB
      fun c ↦ (hk₂ n N hn c.site c.dir y μ α).trans ?_).trans
      (hfin _ _ _ (le_max_right _ _) hC2 hn0 (hdist y hy))
    gcongr
    exact le_max_left _ _
  · rw [hGB _ hysα μ, hGB _ hys μ, hGB _ hyα μ, hGB y hy μ, mul_sub_sub_linearMap_apply_eq_sum]
    have hS : 0 ≤ ((∑ σ, |(s σ : ℝ)|) / n) ^ θ := by positivity
    refine (abs_sum_mul_le_of_exp hK
      (w := max C₃ 0 * (n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ) (by positivity) hp0 hε
      (hεγ.le.trans ((min_le_right _ _).trans (min_le_right _ _))) (torusBlockIndex n N y) z₀ hB
      fun c ↦ (hk₃ n N hn c.site c.dir y s hs μ α).trans ?_).trans ?_
    · gcongr
      exact le_max_left _ _
    · exact (le_of_eq (by ring)).trans ((hfin (max C₃ 0) ((n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ)
        _ (le_max_right _ _) hC3 (by positivity) (hdist y hy)).trans (le_of_eq (by ring)))

end LocalGauge

end LatticeGauge.Abelian
