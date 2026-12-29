/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.Basic
public import GibbsMeasure.Model.ChamberDirac
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-!
# The cluster decomposition of the chamber Dirac operator

Over a quotient `p : ℤ^(n+1) →+ X` the chamber sites are the pairs `(k, g)` of a photon site and
one of the `|O| = 2^(n+1) (n+1)!` signed permutations (`Model/ChamberDirac`); the chambers over a
photon site form its **cluster**. This file owns the cluster maps, the internal gap of a cluster
and the energy bounds of the chamber operator relative to the cluster decomposition, in every
dimension, for every `U(1)` link field `u` and real weights.

## Objects

* `clusterMean` (`J*`, the mean over a cluster, spin by spin), `clusterLift` (`J`),
  `clusterRemainder` (`Q = 1 - J J*`); the decomposition is orthogonal,
  `‖f‖² = |O| ‖J* f‖² + ‖Q f‖²` (`star_clusterLift_dotProduct_clusterRemainder`,
  `sum_norm_sq_eq_card_mul_add`).
* `clusterEnergy w v`: the internal energy `⟨v, 𝓛_int v⟩`, `𝓛_int = ∑_{i ≤ n} wᵢ (1 - Rᵢ)`,
  `Rᵢ v (g) = v (g sᵢ)`, of a function on one cluster.
* `internalGap w` (`λ_int`): the infimum of the internal energy on the unit vectors of cluster
  mean zero, the best constant in `λ_int ‖v‖² ≤ ⟨v, 𝓛_int v⟩` there (`internalGap_mul_le`). It is
  positive for positive internal weights (`internalGap_pos`: the internal reflections generate the
  signed permutations, `closure_range_wallReflection_castSucc_right`, so only constants have zero
  energy) and at most `2 ∑_{i ≤ n} wᵢ` (`internalGap_le`). FBM1 describes `λ_int` as the least
  positive eigenvalue of `𝓛_int`; only the variational property is used, and that identification
  is not proved here.
* `chamberEnergy p u w f`: `(f, 𝓛_A f) = ∑ᵢ (wᵢ/2) ‖(1 - Tᵢ) f‖²`, `𝓛_A = ∑ᵢ wᵢ (1 - Tᵢ)`;
  `re_star_dotProduct_chamberDirac_mulVec` (FBM1 (dirac-realpart)):
  `Re ⟨f, 𝒟 f⟩ = m ‖f‖² + (ρ/2) (f, 𝓛_A f)`, `m = M - (ρ/2) ∑ᵢ wᵢ`;
  `chamberEnergy_eq_sum_clusterEnergy_add` splits it into the internal energies of the clusters
  and the energy of the bonds of type `n + 1`.
* `bondLinkCoord`: the photon link under a bond of type `n + 1`; `sum_bondLinkCoord`: each link
  carries `2^(n+1) n!` sites (FBM1's two octets `𝒪_{±v}`, `8 + 8` in three dimensions);
  `sum_apply_right_zero_left`: each `(μ, σ)` is `g e₀ = σ e_μ` for `2^n n!` linear parts.
* `clusterLiftMatrix`, `clusterMeanMatrix`: `J` and `J*` as matrices, `J* J = 1`;
  `star_clusterLift_dotProduct`: `⟨J ζ, y⟩ = |O| ⟨ζ, J* y⟩`.
* `photonDiff p u ξ (k, μ) α = u(k, k + e_μ) ξ(k + e_μ, α) - ξ(k, α)` (FBM1 `∇_{A,μ} ξ`).

## Main results: FBM1 Proposition 2.1 (`prop:cluster-energy`)

* `internalGap_mul_sum_norm_clusterRemainder_le` (on a set `E` of photon sites) and
  `internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergy`: `λ_int ‖Q f‖² ≤ (f, 𝓛_A f)`.
* `mul_sum_norm_photonDiff_sq_le` (on `E`: energy of the bonds with both ends over `E`, photon
  differences along the links in `E`) and `mul_sum_norm_photonDiff_sq_le_chamberEnergy`:
  `c_* ‖∇_A J* f‖² ≤ |O|⁻¹ (f, 𝓛_A f)` with `c_* = min(w_{n+1}, λ_int) / (6 (n + 1))`, FBM1's
  `min(w₃, λ_int)/18`; the proof is FBM1's bond decomposition
  (`norm_photonDiff_bondLinkCoord_sq_le`).
* `sum_norm_clusterRemainder_chamberDirac_mulVec_clusterLift_sq_le` and
  `norm_clusterLift_dotProduct_chamberDirac_mulVec_clusterRemainder_sq_le` (FBM1
  (offdiagonal-bound)), for a Hermitian Clifford family and balanced weights:
  `‖Q 𝒟 J ξ‖ ≤ c_lh ‖∇_A ξ‖`, `|(ξ, J* 𝒟 Q f)| ≤ c_lh ‖∇_A ξ‖ ‖f‖`, with
  `c_lh² = ((|w_{n+1}|/2)(1 + |ρ|))² / (n + 1)`, FBM1's `c_lh = √3 (1 + ρ)` for `w₃ = 6`. The
  internal hops vanish on `J ξ` (`chamberDirac_mulVec_clusterLift`).
* `mul_sum_norm_sq_le_re_dotProduct_clusterRemainder`,
  `sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_sq` (FBM1 (heavy-inverse)): on `ran Q`,
  `‖Q (𝒟 + t) h‖ ≥ (m + g_h + t) ‖h‖`, `g_h = ρ λ_int / 2`, for `m + g_h + t ≥ 0`.
* `clusterEnergy_le`, `chamberEnergy_le` (FBM1 Prop 2.4, proof): the converse bounds
  `⟨v, 𝓛_int v⟩ ≤ 2 ∑_{i ≤ n} wᵢ ‖v‖²` and
  `(f, 𝓛 f) ≤ (2 ∑_{i ≤ n} wᵢ + 3 w_{n+1}) ‖Q f‖² + (3 w_{n+1}/2) 2^(n+1) n! ‖∇_A J* f‖²`.

## Units

The statements are in lattice units and counting measure. FBM1 works at mesh `a` with the
chamber measure `(a³/|O|) ∑`, `D_A = a⁻¹ 𝒟` for `M = (ρ/2) ∑ᵢ wᵢ` (`m = 0`, by
`chamberDirac_eq_smul_one_add_sum` for balanced weights) and `∇_A = a⁻¹ ×` the photon difference;
its inequalities are these ones multiplied by the corresponding powers of `a`.

## References

* FBM1: *Chamber fermion locality and local integration*, §2.1, Proposition 2.1
  (`prop:cluster-energy`).
-/

@[expose] public section

open Finset Function Matrix SemidirectProduct CubicalCell

namespace AffineSignedPerm

variable {n : ℕ}

/-! ### The internal reflections generate the linear parts -/

/-- **The internal wall reflections generate the signed permutations**: the reflections in the
walls `0, …, n` of the fundamental chamber (all but the wall `x₀ = 1/2`) are linear, and their
linear parts, the sign change of `x_n` and the adjacent transpositions, generate. -/
theorem closure_range_wallReflection_castSucc_right :
    Subgroup.closure (Set.range fun i : Fin (n + 1) ↦ (wallReflection i.castSucc).right) = ⊤ := by
  rw [eq_top_iff, ← SignedPerm.closure_inl_mulSingle_inr_swap_castSucc_succ n (Fin.last n),
    Subgroup.closure_le]
  rintro _ (rfl | ⟨c, rfl⟩)
  · exact Subgroup.subset_closure ⟨0, by simp⟩
  · refine Subgroup.subset_closure ⟨c.rev.succ, ?_⟩
    simp only [← Fin.succ_castSucc, wallReflection_succ_castSucc, Fin.rev_rev, right_inr]

/-- A function on the linear parts invariant under the internal reflections is constant. -/
theorem apply_eq_apply_of_mul_wallReflection_castSucc_right {α : Type*}
    {v : SignedPerm (Fin (n + 1)) → α}
    (hv : ∀ (i : Fin (n + 1)) g, v (g * (wallReflection i.castSucc).right) = v g)
    (g h : SignedPerm (Fin (n + 1))) : v g = v h := by
  have key : ∀ h, ∀ g, v (g * h) = v g := by
    intro h
    have hh : h ∈ Subgroup.closure
        (Set.range fun i : Fin (n + 1) ↦ (wallReflection i.castSucc).right) := by
      rw [closure_range_wallReflection_castSucc_right]
      exact Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hv i
    | one => exact fun g ↦ by rw [mul_one]
    | mul x y _ _ hx hy => exact fun g ↦ by rw [← mul_assoc, hy, hx]
    | inv x _ hx => exact fun g ↦ by rw [← hx (g * x⁻¹), inv_mul_cancel_right]
  rw [← one_mul g, key, ← one_mul h, key]

/-! ### The internal energy of a cluster and its gap -/

/-- The **internal energy** of a function `v` on one cluster (the chambers over a photon site,
labelled by their linear parts `g`): `∑_{i ≤ n} (wᵢ/2) ∑_g ‖v g - v (g sᵢ)‖²`, the quadratic form
`⟨v, 𝓛_int v⟩` of `𝓛_int = ∑_{i ≤ n} wᵢ (1 - Rᵢ)`, `Rᵢ v (g) = v (g sᵢ)`, in counting measure. -/
noncomputable def clusterEnergy (w : Fin (n + 2) → ℝ) (v : SignedPerm (Fin (n + 1)) → ℂ) : ℝ :=
  ∑ i : Fin (n + 1), w i.castSucc / 2 *
    ∑ g, ‖v g - v (g * (wallReflection i.castSucc).right)‖ ^ 2

variable {w : Fin (n + 2) → ℝ}

theorem clusterEnergy_nonneg (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc)
    (v : SignedPerm (Fin (n + 1)) → ℂ) : 0 ≤ clusterEnergy w v :=
  sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hw i]) (sum_nonneg fun _ _ ↦ by positivity)

theorem clusterEnergy_smul (c : ℂ) (v : SignedPerm (Fin (n + 1)) → ℂ) :
    clusterEnergy w (c • v) = ‖c‖ ^ 2 * clusterEnergy w v := by
  simp only [clusterEnergy, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun g _ ↦ by ring

theorem clusterEnergy_sub_const (c : ℂ) (v : SignedPerm (Fin (n + 1)) → ℂ) :
    clusterEnergy w (fun g ↦ v g - c) = clusterEnergy w v := by
  simp only [clusterEnergy, sub_sub_sub_cancel_right]

/-- The **internal gap** `λ_int`: the infimum of the internal energy over the unit vectors of
cluster mean zero, i.e. the best constant in `λ_int ‖v‖² ≤ ⟨v, 𝓛_int v⟩` for `∑_g v g = 0`
(`internalGap_mul_le`). It is positive for positive weights (`internalGap_pos`). -/
noncomputable def internalGap (w : Fin (n + 2) → ℝ) : ℝ :=
  ⨅ v : {v : SignedPerm (Fin (n + 1)) → ℂ // ∑ g, ‖v g‖ ^ 2 = 1 ∧ ∑ g, v g = 0},
    clusterEnergy w v

theorem bddBelow_range_clusterEnergy (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc) :
    BddBelow (Set.range fun v : {v : SignedPerm (Fin (n + 1)) → ℂ //
      ∑ g, ‖v g‖ ^ 2 = 1 ∧ ∑ g, v g = 0} ↦ clusterEnergy w v) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact clusterEnergy_nonneg hw v⟩

theorem internalGap_nonneg (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc) : 0 ≤ internalGap w :=
  Real.iInf_nonneg fun v ↦ clusterEnergy_nonneg hw v

/-- **The internal gap**: `λ_int ‖v‖² ≤ ⟨v, 𝓛_int v⟩` on the functions of cluster mean zero. -/
theorem internalGap_mul_le (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc)
    {v : SignedPerm (Fin (n + 1)) → ℂ} (hv : ∑ g, v g = 0) :
    internalGap w * ∑ g, ‖v g‖ ^ 2 ≤ clusterEnergy w v := by
  set S := ∑ g, ‖v g‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact clusterEnergy_nonneg hw v
  set c : ℝ := (√S)⁻¹
  have hc : c ^ 2 * S = 1 := by
    rw [inv_pow, Real.sq_sqrt hS0, inv_mul_cancel₀ hpos.ne']
  have hmem : ∑ g, ‖((c : ℂ) • v) g‖ ^ 2 = 1 ∧ ∑ g, ((c : ℂ) • v) g = 0 := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, ← mul_sum]
      exact hc
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hv, mul_zero]
  have h := ciInf_le (bddBelow_range_clusterEnergy hw) ⟨_, hmem⟩
  rw [clusterEnergy_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  change internalGap w ≤ c ^ 2 * clusterEnergy w v at h
  calc internalGap w * S ≤ c ^ 2 * clusterEnergy w v * S := by gcongr
    _ = clusterEnergy w v := by rw [mul_right_comm, hc, one_mul]

/-- `λ_int ‖v - v̄‖² ≤ ⟨v, 𝓛_int v⟩`, `v̄` the cluster mean. -/
theorem internalGap_mul_sum_norm_sub_le (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc)
    (v : SignedPerm (Fin (n + 1)) → ℂ) :
    internalGap w * ∑ g, ‖v g - (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ * ∑ h, v h‖ ^ 2 ≤
      clusterEnergy w v := by
  have hN : (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← clusterEnergy_sub_const ((Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ * ∑ h, v h) v]
  refine internalGap_mul_le hw ?_
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hN, sub_self]

/-- Two distinct linear parts: the identity and the reflection in wall `0`. -/
theorem wallReflection_zero_right_ne_one :
    (wallReflection (0 : Fin (n + 2))).right ≠ 1 := by
  intro h
  have := congrArg SignedPerm.sign h
  rw [map_one] at this
  have h' := sign_wallReflection_right (0 : Fin (n + 2))
  rw [this] at h'
  exact absurd h' (by decide)

/-- A unit vector of cluster mean zero: `(δ₁ - δ_{s₀})/√2`. -/
theorem exists_sum_norm_sq_eq_one_sum_eq_zero :
    ∃ v : SignedPerm (Fin (n + 1)) → ℂ, ∑ g, ‖v g‖ ^ 2 = 1 ∧ ∑ g, v g = 0 := by
  set s0 := (wallReflection (0 : Fin (n + 2))).right
  have hs0 : s0 ≠ 1 := wallReflection_zero_right_ne_one
  refine ⟨fun g ↦ (((√2)⁻¹ : ℝ) : ℂ) * ((Pi.single 1 1 : SignedPerm (Fin (n + 1)) → ℂ) g -
    (Pi.single s0 1 : SignedPerm (Fin (n + 1)) → ℂ) g), ?_, ?_⟩
  · rw [Fintype.sum_eq_add 1 s0 (Ne.symm hs0) fun g hg ↦ by
      simp [hg.1, hg.2]]
    simp only [Pi.single_eq_same, Pi.single_apply, Ne.symm hs0, hs0, ite_false, sub_zero,
      zero_sub, norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  · rw [← mul_sum, sum_sub_distrib]
    simp

/-- **The internal gap is positive** for positive internal weights: the unit sphere of cluster
mean zero is compact, and a minimizer of zero energy would be invariant under the internal
reflections, hence constant (`apply_eq_apply_of_mul_wallReflection_castSucc_right`), hence zero.
-/
theorem internalGap_pos (hw : ∀ i : Fin (n + 1), 0 < w i.castSucc) : 0 < internalGap w := by
  have hw0 : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc := fun i ↦ (hw i).le
  set K : Set (SignedPerm (Fin (n + 1)) → ℂ) := {v | ∑ g, ‖v g‖ ^ 2 = 1 ∧ ∑ g, v g = 0}
  have hcont : Continuous (clusterEnergy w) := by
    unfold clusterEnergy
    fun_prop
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun v hv ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro g
      have h1 : ‖v g‖ ^ 2 ≤ 1 := hv.1 ▸ single_le_sum (f := fun g ↦ ‖v g‖ ^ 2)
        (fun _ _ ↦ by positivity) (mem_univ g)
      nlinarith [norm_nonneg (v g)]
  obtain ⟨v₀, hv₀⟩ := exists_sum_norm_sq_eq_one_sum_eq_zero (n := n)
  obtain ⟨vm, hvm, hmin⟩ := hK.exists_isMinOn ⟨v₀, hv₀⟩ hcont.continuousOn
  have hne : Nonempty {v : SignedPerm (Fin (n + 1)) → ℂ //
      ∑ g, ‖v g‖ ^ 2 = 1 ∧ ∑ g, v g = 0} := ⟨⟨v₀, hv₀⟩⟩
  have hle : clusterEnergy w vm ≤ internalGap w := le_ciInf fun v ↦ hmin v.2
  refine lt_of_lt_of_le ?_ hle
  rcases (clusterEnergy_nonneg hw0 vm).eq_or_lt with h0 | h0
  · exfalso
    have hzero := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (by linarith [hw i])
      (sum_nonneg fun _ _ ↦ by positivity)).1 h0.symm
    have hinv : ∀ i g, vm (g * (wallReflection (Fin.castSucc i)).right) = vm g := by
      intro i g
      have hi := hzero i (mem_univ i)
      rcases mul_eq_zero.1 hi with h | h
      · linarith [hw i]
      · have := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).1 h g (mem_univ g)
        rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
        exact this.symm
    have hconst : ∀ g, vm g = vm 1 := fun g ↦
      apply_eq_apply_of_mul_wallReflection_castSucc_right hinv g 1
    have hsum := hvm.2
    simp only [hconst, sum_const, card_univ, nsmul_eq_mul, mul_eq_zero,
      Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at hsum
    have hn := hvm.1
    simp only [hconst, hsum, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero] at hn
    exact zero_ne_one hn
  · exact h0

/-- **The internal energy is at most `2 ∑_{i ≤ n} wᵢ ‖v‖²`**: each reflection has norm one. -/
theorem clusterEnergy_le (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc)
    (v : SignedPerm (Fin (n + 1)) → ℂ) :
    clusterEnergy w v ≤ 2 * (∑ i : Fin (n + 1), w i.castSucc) * ∑ g, ‖v g‖ ^ 2 := by
  rw [clusterEnergy, mul_comm 2, mul_assoc, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have hsum : ∑ g, ‖v g - v (g * (wallReflection i.castSucc).right)‖ ^ 2 ≤
      4 * ∑ g, ‖v g‖ ^ 2 := by
    calc _ ≤ ∑ g, (2 * ‖v g‖ ^ 2 + 2 * ‖v (g * (wallReflection i.castSucc).right)‖ ^ 2) :=
          sum_le_sum fun g _ ↦ norm_sub_sq_le_two_mul_add _ _
      _ = 4 * ∑ g, ‖v g‖ ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum,
          Fintype.sum_equiv (Equiv.mulRight (wallReflection i.castSucc).right)
            (fun g ↦ ‖v (g * (wallReflection i.castSucc).right)‖ ^ 2)
            (fun g ↦ ‖v g‖ ^ 2) fun _ ↦ rfl]
        ring
  have := hw i
  nlinarith

/-- `λ_int ≤ 2 ∑_{i ≤ n} wᵢ`. -/
theorem internalGap_le (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc) :
    internalGap w ≤ 2 * ∑ i : Fin (n + 1), w i.castSucc := by
  obtain ⟨v₀, hv₀⟩ := exists_sum_norm_sq_eq_one_sum_eq_zero (n := n)
  refine (ciInf_le (bddBelow_range_clusterEnergy hw) ⟨v₀, hv₀⟩).trans ?_
  have := clusterEnergy_le hw v₀
  rw [hv₀.1, mul_one] at this
  exact this

/-! ### The cluster maps on chamber vectors -/

section ClusterMaps

variable {X s : Type*}

/-- The **cluster mean** `J* f (k, α) = |O|⁻¹ ∑_g f ((k, g), α)` of a chamber vector, spin by
spin; `|O| = 2^(n+1) (n+1)!` is the number of chambers over a photon site. -/
noncomputable def clusterMean (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) : X × s → ℂ :=
  fun a ↦ (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ * ∑ g, f ((a.1, g), a.2)

/-- The **cluster injection** `J ξ ((k, g), α) = ξ (k, α)`. -/
def clusterLift (ξ : X × s → ℂ) : (X × SignedPerm (Fin (n + 1))) × s → ℂ :=
  fun a ↦ ξ (a.1.1, a.2)

/-- The **cluster remainder** `Q f = f - J J* f`. -/
noncomputable def clusterRemainder (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (X × SignedPerm (Fin (n + 1))) × s → ℂ :=
  f - clusterLift (clusterMean f)

theorem card_signedPerm_ne_zero : (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

@[simp]
theorem clusterMean_clusterLift (ξ : X × s → ℂ) : clusterMean (clusterLift (n := n) ξ) = ξ := by
  funext a
  simp only [clusterMean, clusterLift, sum_const, card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ card_signedPerm_ne_zero]

theorem clusterRemainder_apply (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    clusterRemainder f a = f a - clusterMean f (a.1.1, a.2) :=
  rfl

theorem clusterMean_add (f f' : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterMean (f + f') = clusterMean f + clusterMean f' := by
  funext a
  simp [clusterMean, sum_add_distrib, mul_add]

theorem clusterMean_sub (f f' : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterMean (f - f') = clusterMean f - clusterMean f' := by
  funext a
  simp [clusterMean, sum_sub_distrib, mul_sub]

theorem clusterMean_smul (c : ℂ) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterMean (c • f) = c • clusterMean f := by
  funext a
  simp only [clusterMean, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

theorem clusterLift_add (ξ ξ' : X × s → ℂ) :
    clusterLift (n := n) (ξ + ξ') = clusterLift ξ + clusterLift ξ' :=
  rfl

theorem clusterLift_smul (c : ℂ) (ξ : X × s → ℂ) :
    clusterLift (n := n) (c • ξ) = c • clusterLift ξ :=
  rfl

theorem clusterRemainder_add (f f' : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterRemainder (f + f') = clusterRemainder f + clusterRemainder f' := by
  rw [clusterRemainder, clusterRemainder, clusterRemainder, clusterMean_add, clusterLift_add]
  abel

theorem clusterRemainder_sub (f f' : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterRemainder (f - f') = clusterRemainder f - clusterRemainder f' := by
  rw [clusterRemainder, clusterRemainder, clusterRemainder, clusterMean_sub]
  funext a
  simp only [Pi.sub_apply, clusterLift]
  ring

theorem clusterRemainder_smul (c : ℂ) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterRemainder (c • f) = c • clusterRemainder f := by
  rw [clusterRemainder, clusterRemainder, clusterMean_smul, clusterLift_smul, smul_sub]

@[simp]
theorem clusterRemainder_clusterLift (ξ : X × s → ℂ) :
    clusterRemainder (clusterLift (n := n) ξ) = 0 := by
  rw [clusterRemainder, clusterMean_clusterLift, sub_self]

theorem sum_clusterRemainder_eq_zero (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (k : X)
    (α : s) : ∑ g, clusterRemainder f ((k, g), α) = 0 := by
  simp only [clusterRemainder_apply, clusterMean, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ card_signedPerm_ne_zero, sub_self]

@[simp]
theorem clusterMean_clusterRemainder (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterMean (clusterRemainder f) = 0 := by
  funext a
  rw [clusterMean, sum_clusterRemainder_eq_zero, mul_zero, Pi.zero_apply]

theorem clusterLift_zero : clusterLift (n := n) (0 : X × s → ℂ) = 0 :=
  rfl

theorem clusterRemainder_of_clusterMean_eq_zero {h : (X × SignedPerm (Fin (n + 1))) × s → ℂ}
    (hh : clusterMean h = 0) : clusterRemainder h = h := by
  rw [clusterRemainder, hh, clusterLift_zero, sub_zero]

variable [Fintype X] [Fintype s]

/-- Sums over the chamber sites, spin by spin, of a function of the photon site. -/
theorem sum_clusterLift_apply {M : Type*} [AddCommMonoid M] (F : X × s → M) :
    ∑ a : (X × SignedPerm (Fin (n + 1))) × s, F (a.1.1, a.2) =
      Fintype.card (SignedPerm (Fin (n + 1))) • ∑ b, F b := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [sum_const, card_univ]

/-- `‖J ξ‖² = |O| ‖ξ‖²` in counting measure. -/
theorem sum_norm_clusterLift_sq (ξ : X × s → ℂ) :
    ∑ a, ‖clusterLift (n := n) ξ a‖ ^ 2 =
      Fintype.card (SignedPerm (Fin (n + 1))) * ∑ b, ‖ξ b‖ ^ 2 := by
  rw [← nsmul_eq_mul]
  exact sum_clusterLift_apply (fun b ↦ ‖ξ b‖ ^ 2)

/-- **`J` and `Q` have orthogonal ranges.** -/
theorem star_clusterLift_dotProduct_clusterRemainder (ξ : X × s → ℂ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    star (clusterLift ξ) ⬝ᵥ clusterRemainder f = 0 := by
  simp only [dotProduct, Pi.star_apply, clusterLift, Fintype.sum_prod_type]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun α _ ↦ ?_
  rw [← mul_sum, sum_clusterRemainder_eq_zero, mul_zero]

/-- `⟨J ζ, y⟩ = |O| ⟨ζ, J* y⟩` in counting measure. -/
theorem star_clusterLift_dotProduct (ζ : X × s → ℂ) (y : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    star (clusterLift (n := n) ζ) ⬝ᵥ y =
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ) * (star ζ ⬝ᵥ clusterMean y) := by
  simp only [dotProduct, Pi.star_apply, clusterLift, clusterMean, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun α _ ↦ sum_congr rfl fun g _ ↦ ?_
  have := card_signedPerm_ne_zero (n := n)
  field_simp

/-- `⟨u, J z⟩ = |O| ⟨J* u, z⟩` in counting measure. -/
theorem star_dotProduct_clusterLift (u : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (z : X × s → ℂ) :
    star u ⬝ᵥ clusterLift z =
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ) * (star (clusterMean u) ⬝ᵥ z) := by
  rw [star_dotProduct, star_clusterLift_dotProduct, star_mul', star_dotProduct, star_star,
    star_natCast]

/-- **The cluster decomposition is orthogonal**: `‖f‖² = |O| ‖J* f‖² + ‖Q f‖²` in counting
measure (with the chamber measure `|O|⁻¹ ∑`, `‖f‖² = ‖ξ‖² + ‖h‖²`). -/
theorem sum_norm_sq_eq_card_mul_add (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖f a‖ ^ 2 = Fintype.card (SignedPerm (Fin (n + 1))) *
      ∑ b, ‖clusterMean f b‖ ^ 2 + ∑ a, ‖clusterRemainder f a‖ ^ 2 := by
  have hf : f = clusterLift (clusterMean f) + clusterRemainder f := by
    rw [clusterRemainder, add_sub_cancel]
  have h0 := star_clusterLift_dotProduct_clusterRemainder (n := n) (clusterMean f) f
  have h1 : star (clusterRemainder f) ⬝ᵥ clusterLift (clusterMean f) = 0 := by
    rw [star_dotProduct, h0, star_zero]
  rw [← sum_norm_clusterLift_sq, ← re_star_dotProduct_self, ← re_star_dotProduct_self,
    ← re_star_dotProduct_self]
  conv_lhs => rw [hf]
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, h0, h1, add_zero, zero_add,
    map_add]

theorem sum_norm_clusterRemainder_sq_le (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖clusterRemainder f a‖ ^ 2 ≤ ∑ a, ‖f a‖ ^ 2 := by
  rw [sum_norm_sq_eq_card_mul_add f]
  have : 0 ≤ (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) * ∑ b, ‖clusterMean f b‖ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ by positivity)
  linarith

omit [Fintype X] in
/-- **FBM1 Proposition 2.1, first bound, on a set `E` of photon sites**:
`λ_int ‖Q f‖²_E ≤ ∑_{k ∈ E} ⟨f(k, ·), 𝓛_int f(k, ·)⟩`, the internal energy over `E`. -/
theorem internalGap_mul_sum_norm_clusterRemainder_le {w : Fin (n + 2) → ℝ}
    (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc)
    (E : Finset X) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    internalGap w * ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 ≤
      ∑ k ∈ E, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α)) := by
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun α _ ↦ ?_
  exact internalGap_mul_sum_norm_sub_le hw (fun g ↦ f ((k, g), α))

end ClusterMaps

/-! ### The chamber energy -/

section Energy

variable {X s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

theorem bondTransport_mulVec_apply (i : Fin (n + 2))
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    (bondTransport p u i *ᵥ f) (x, α) = bondPhase p u x i * f (chamberNeighbor p x i, α) := by
  simp [bondTransport, mulVec, dotProduct, hoppingMatrix_apply, Fintype.sum_prod_type,
    Matrix.one_apply]

omit [DecidableEq X] [Fintype X] in
/-- An internal bond stays in the cluster: `x^{(i)} = (k, g sᵢ)` for `i ≤ n`. -/
theorem chamberNeighbor_castSucc (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 1)) :
    chamberNeighbor p x i.castSucc = (x.1, x.2 * (wallReflection i.castSucc).right) :=
  Prod.ext (chamberNeighbor_fst_of_ne p x (Fin.castSucc_lt_last i).ne) rfl

omit [DecidableEq X] [Fintype X] in
theorem bondPhase_castSucc (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 1)) :
    bondPhase p u x i.castSucc = 1 := by
  simp [bondPhase, (Fin.castSucc_lt_last i).ne]

theorem one_sub_bondTransport_castSucc_mulVec_apply (i : Fin (n + 1))
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    ((1 - bondTransport p u i.castSucc) *ᵥ f) (x, α) =
      f (x, α) - f ((x.1, x.2 * (wallReflection i.castSucc).right), α) := by
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, bondTransport_mulVec_apply, bondPhase_castSucc,
    chamberNeighbor_castSucc, Circle.coe_one, one_mul]

/-- The **chamber energy** `(f, 𝓛 f) = ∑ᵢ (wᵢ/2) ‖(1 - Tᵢ) f‖²` in counting measure,
`𝓛 = ∑ᵢ wᵢ (1 - Tᵢ)` the chamber Laplacian of the link field `u`, `Tᵢ` the bond transports. -/
noncomputable def chamberEnergy (w : Fin (n + 2) → ℝ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) : ℝ :=
  ∑ i, w i / 2 * ∑ a, ‖((1 - bondTransport p u i) *ᵥ f) a‖ ^ 2

/-- **The real part of the chamber Dirac form** ([Q] Proposition 2.2; FBM1 (dirac-realpart)):
for Hermitian spin matrices, `Re ⟨f, 𝒟 f⟩ = m ‖f‖² + (ρ/2) (f, 𝓛 f)`, `m = M - (ρ/2) ∑ᵢ wᵢ`. -/
theorem re_star_dotProduct_chamberDirac_mulVec {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (star f ⬝ᵥ (chamberDirac p γ w ρ M u *ᵥ f)).re =
      (M - ρ / 2 * ∑ i, w i) * ∑ a, ‖f a‖ ^ 2 + ρ / 2 * chamberEnergy p u w f := by
  have h := congrArg (fun A ↦ star f ⬝ᵥ (A *ᵥ f))
    (chamberDirac_add_conjTranspose_eq p u w ρ M hγ)
  have hstar : star f ⬝ᵥ ((chamberDirac p γ w ρ M u)ᴴ *ᵥ f) =
      star (star f ⬝ᵥ (chamberDirac p γ w ρ M u *ᵥ f)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  have hq : ∀ A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ,
      star f ⬝ᵥ ((Aᴴ * A) *ᵥ f) = ((∑ a, ‖(A *ᵥ f) a‖ ^ 2 : ℝ) : ℂ) := fun A ↦ by
    rw [← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, star_dotProduct_self_eq]
    rfl
  have hff : star f ⬝ᵥ f = ((∑ a, ‖f a‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_dotProduct_self_eq]
    rfl
  simp only [add_mulVec, dotProduct_add, hstar, smul_mulVec, one_mulVec, dotProduct_smul,
    sum_mulVec, dotProduct_sum, hq, hff, smul_eq_mul] at h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_sum,
    Complex.re_ofReal_mul, Complex.ofReal_re] at h'
  have key : ∑ i, ρ * w i / 2 * ∑ a, ‖((1 - bondTransport p u i) *ᵥ f) a‖ ^ 2 =
      2 * (ρ / 2 * chamberEnergy p u w f) := by
    rw [chamberEnergy, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **The internal and external parts of the chamber energy**:
`(f, 𝓛 f) = ∑_{k, α} ⟨f(k, ·, α), 𝓛_int f(k, ·, α)⟩ + (w_{n+1}/2) ‖(1 - T_{n+1}) f‖²`. -/
theorem chamberEnergy_eq_sum_clusterEnergy_add (w : Fin (n + 2) → ℝ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergy p u w f = ∑ k, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α)) +
      w (Fin.last (n + 1)) / 2 *
        ∑ a, ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2 := by
  rw [chamberEnergy, Fin.sum_univ_castSucc]
  congr 1
  simp only [clusterEnergy, one_sub_bondTransport_castSucc_mulVec_apply, mul_sum,
    Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ (sum_congr rfl fun i _ ↦ sum_comm).trans sum_comm

variable {w : Fin (n + 2) → ℝ}

/-- **FBM1 Proposition 2.1, first bound**: `λ_int ‖Q f‖² ≤ (f, 𝓛 f)` for nonnegative weights. -/
theorem internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergy (hw : ∀ i, 0 ≤ w i)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    internalGap w * ∑ a, ‖clusterRemainder f a‖ ^ 2 ≤ chamberEnergy p u w f := by
  have h := internalGap_mul_sum_norm_clusterRemainder_le (fun i ↦ hw i.castSucc) univ f
  rw [chamberEnergy_eq_sum_clusterEnergy_add]
  have h0 : 0 ≤ w (Fin.last (n + 1)) / 2 *
      ∑ a, ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2 :=
    mul_nonneg (by linarith [hw (Fin.last (n + 1))]) (sum_nonneg fun _ _ ↦ by positivity)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  linarith

end Energy

/-! ### Octets: the chamber bonds over a photon link -/

section Octet

/-- **Counting the linear parts by their first column**: each `μ` is `g.right 0` for
`2^(n+1) n!` signed permutations `g`. -/
theorem sum_apply_right_zero {M : Type*} [AddCommMonoid M] (F : Fin (n + 1) → M) :
    ∑ g : SignedPerm (Fin (n + 1)), F (g.right 0) = (2 ^ (n + 1) * n.factorial) • ∑ μ, F μ := by
  rw [← Fintype.sum_equiv SemidirectProduct.equivProd.symm
    (fun q : (Fin (n + 1) → ℤˣ) × Equiv.Perm (Fin (n + 1)) ↦ F (q.2 0)) _
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin,
    ← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm (fun q ↦ F q.1) _
      (fun q ↦ by rw [← Prod.mk.eta (p := q), Equiv.Perm.decomposeFin_symm_apply_zero]),
    Fintype.sum_prod_type]
  dsimp only
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← smul_sum, smul_smul]

/-- **Counting the linear parts by their first column with its sign**: each pair `(μ, σ)` is
`(g.right 0, g.left (g.right 0))` (i.e. `g e₀ = σ e_μ`) for `2^n n!` signed permutations `g`. -/
theorem sum_apply_right_zero_left {M : Type*} [AddCommMonoid M] (F : Fin (n + 1) → ℤˣ → M) :
    ∑ g : SignedPerm (Fin (n + 1)), F (g.right 0) (g.left (g.right 0)) =
      (2 ^ n * n.factorial) • ∑ μ, ∑ σ, F μ σ := by
  have ht : ∀ μ : Fin (n + 1), ∑ t : Fin (n + 1) → ℤˣ, F μ (t μ) = 2 ^ n • ∑ σ, F μ σ := by
    intro μ
    rw [← Fintype.sum_equiv (Equiv.funSplitAt μ ℤˣ).symm (fun q ↦ F μ q.1) _
      (fun q ↦ by simp [Equiv.funSplitAt, Equiv.piSplitAt]), Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_units_int]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
      Nat.add_sub_cancel, ← smul_sum]
  rw [← Fintype.sum_equiv SemidirectProduct.equivProd.symm
    (fun q : (Fin (n + 1) → ℤˣ) × Equiv.Perm (Fin (n + 1)) ↦ F (q.2 0) (q.1 (q.2 0))) _
    (fun _ ↦ rfl), Fintype.sum_prod_type, sum_comm]
  simp only [ht]
  rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
      (fun q ↦ 2 ^ n • ∑ σ, F q.1 σ) _
      (fun q ↦ by rw [← Prod.mk.eta (p := q), Equiv.Perm.decomposeFin_symm_apply_zero]),
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← smul_sum, smul_smul,
    mul_comm (2 ^ n)]

theorem card_signedPerm_eq : Fintype.card (SignedPerm (Fin (n + 1))) =
    (n + 1) * (2 ^ (n + 1) * n.factorial) := by
  have h := SignedPerm.card (ι := Fin (n + 1))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [h, Nat.factorial_succ]
  ring

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The **coordinates of the photon link under the bond of type `n + 1`** at a chamber site
`x = (k, g)`: with `μ = g.right 0`, the link `(k, μ)` from `k` to `k + e_μ` if `g e₀ = e_μ`, and the
link `(k - e_μ, μ)` if `g e₀ = -e_μ` (`chamberNeighbor_last_fst`); the cell itself is
`linkEquiv (bondLinkCoord p x) = bondLink p x` (`Model/ChamberDirac/Mirror`). Its `2^(n+1) n!`
sites over each link form the two octets of FBM1 §2.1 (`sum_bondLinkCoord`). -/
def bondLinkCoord (x : X × SignedPerm (Fin (n + 1))) : X × Fin (n + 1) :=
  if x.2.left (x.2.right 0) = 1 then (x.1, x.2.right 0)
  else (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)

theorem chamberNeighbor_last_fst_of_eq_one {x : X × SignedPerm (Fin (n + 1))}
    (h : x.2.left (x.2.right 0) = 1) :
    (chamberNeighbor p x (Fin.last (n + 1))).1 = x.1 + p (Pi.single (x.2.right 0) 1) := by
  rw [chamberNeighbor_last_fst, h, Units.val_one, one_smul]

theorem chamberNeighbor_last_fst_of_ne_one {x : X × SignedPerm (Fin (n + 1))}
    (h : x.2.left (x.2.right 0) ≠ 1) :
    (chamberNeighbor p x (Fin.last (n + 1))).1 = x.1 - p (Pi.single (x.2.right 0) 1) := by
  rw [chamberNeighbor_last_fst, (Int.units_eq_one_or _).resolve_left h, Units.val_neg,
    Units.val_one, neg_one_smul, sub_eq_add_neg]

/-- The two ends of a bond of type `n + 1` lie over the two ends of its photon link. -/
theorem bondLinkCoord_chamberNeighbor_last (x : X × SignedPerm (Fin (n + 1))) :
    bondLinkCoord p (chamberNeighbor p x (Fin.last (n + 1))) = bondLinkCoord p x := by
  have hr := right_mul_wallReflection_last_right x.2
  have hl := left_mul_wallReflection_last_right x.2
  rw [← chamberNeighbor_snd p x] at hr hl
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  by_cases h : x.2.left (x.2.right 0) = 1
  · simp only [bondLinkCoord, hr, hl, h, hn, ite_false, ite_true,
      chamberNeighbor_last_fst_of_eq_one p h, add_sub_cancel_right]
  · have h1 : x.2.left (x.2.right 0) = -1 := (Int.units_eq_one_or _).resolve_left h
    simp only [bondLinkCoord, hr, hl, h1, neg_neg, hn, ite_false, ite_true,
      chamberNeighbor_last_fst_of_ne_one p h]

/-- **A site lies over `E` together with its bond of type `n + 1`** iff the photon link under the
bond lies in `E`. -/
theorem mem_and_mem_iff_bondLinkCoord (E : Set X) (x : X × SignedPerm (Fin (n + 1))) :
    (x.1 ∈ E ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ E) ↔
      ((bondLinkCoord p x).1 ∈ E ∧
        (bondLinkCoord p x).1 + p (Pi.single (bondLinkCoord p x).2 1) ∈ E) := by
  by_cases h : x.2.left (x.2.right 0) = 1
  · simp only [bondLinkCoord, h, ite_true, chamberNeighbor_last_fst_of_eq_one p h]
  · simp only [bondLinkCoord, h, ite_false, chamberNeighbor_last_fst_of_ne_one p h, sub_add_cancel]
    exact and_comm

/-- **The octet count**: the sites over each photon link, `2^(n+1) n!` in all (`2^n n!` at each
end): `∑_x F (bondLinkCoord x) = 2^(n+1) n! ∑_l F l`. -/
theorem sum_bondLinkCoord [Fintype X] {M : Type*} [AddCommMonoid M] (F : X × Fin (n + 1) → M) :
    ∑ x : X × SignedPerm (Fin (n + 1)), F (bondLinkCoord p x) =
      (2 ^ (n + 1) * n.factorial) • ∑ l, F l := by
  have hsplit : ∀ k : X, ∑ g : SignedPerm (Fin (n + 1)), F (bondLinkCoord p (k, g)) =
      ∑ g : SignedPerm (Fin (n + 1)) with g.left (g.right 0) = 1, F (k, g.right 0) +
        ∑ g : SignedPerm (Fin (n + 1)) with ¬g.left (g.right 0) = 1,
          F (k - p (Pi.single (g.right 0) 1), g.right 0) := by
    intro k
    rw [← sum_ite]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [bondLinkCoord]
    exact apply_ite F _ _ _
  have hshift : ∑ k : X, ∑ g ∈ univ.filter fun g : SignedPerm (Fin (n + 1)) ↦
      ¬g.left (g.right 0) = 1, F (k - p (Pi.single (g.right 0) 1), g.right 0) =
      ∑ k : X, ∑ g ∈ univ.filter fun g : SignedPerm (Fin (n + 1)) ↦
        ¬g.left (g.right 0) = 1, F (k, g.right 0) := by
    rw [sum_comm, sum_comm (s := univ (α := X))]
    refine sum_congr rfl fun g _ ↦ ?_
    exact Fintype.sum_equiv (Equiv.subRight (p (Pi.single (g.right 0) 1))) _ _ fun _ ↦ rfl
  rw [Fintype.sum_prod_type]
  simp only [hsplit]
  rw [sum_add_distrib, hshift, ← sum_add_distrib]
  simp only [sum_filter_add_sum_filter_not]
  rw [Fintype.sum_prod_type, smul_sum]
  exact sum_congr rfl fun k _ ↦ sum_apply_right_zero (fun μ ↦ F (k, μ))

end Octet

/-! ### FBM1 Proposition 2.1: the photon differences of the cluster mean -/

section PhotonDifference

variable {X s : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
  (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- The **photon difference** `∇_A ξ (k, μ) = u(k, k + e_μ) ξ(k + e_μ) - ξ(k)` of a photon spinor
field along the link `l = (k, μ)` (FBM1 `∇_{A,μ}`, in lattice units). -/
noncomputable def photonDiff (ξ : X × s → ℂ) (l : X × Fin (n + 1)) (α : s) : ℂ :=
  CubicalCochain.covariantCoboundary (fun j ↦ p (Pi.single j 1)) u 0
    (fun c ↦ ξ (c.site, α)) (linkEquiv l)

theorem photonDiff_apply (ξ : X × s → ℂ) (l : X × Fin (n + 1)) (α : s) :
    photonDiff p u ξ l α =
      (u (linkEquiv l) : ℂ) * ξ (l.1 + p (Pi.single l.2 1), α) - ξ (l.1, α) := by
  exact CubicalCochain.covariantCoboundary_zero_apply _ _ _

/-- The photon difference along the link under a bond of type `n + 1` is the difference of the
cluster means across the bond, up to a phase. -/
theorem norm_photonDiff_bondLinkCoord (ξ : X × s → ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    ‖photonDiff p u ξ (bondLinkCoord p x) α‖ =
      ‖(bondPhase p u x (Fin.last (n + 1)) : ℂ) *
        ξ ((chamberNeighbor p x (Fin.last (n + 1))).1, α) - ξ (x.1, α)‖ := by
  by_cases h : x.2.left (x.2.right 0) = 1
  · simp only [photonDiff_apply, bondLinkCoord, h, ite_true, bondPhase,
      chamberNeighbor_last_fst_of_eq_one p h]
  · simp only [photonDiff_apply, bondLinkCoord, h, ite_false, bondPhase, ite_true,
      chamberNeighbor_last_fst_of_ne_one p h, sub_add_cancel]
    set c := u (linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0))
    have hc : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
    have hc0 : (c : ℂ) ≠ 0 := Circle.coe_ne_zero c
    have : (c : ℂ) * ξ (x.1, α) - ξ (x.1 - p (Pi.single (x.2.right 0) 1), α) =
        -((c : ℂ) * ((c : ℂ)⁻¹ * ξ (x.1 - p (Pi.single (x.2.right 0) 1), α) - ξ (x.1, α))) := by
      field_simp
      ring
    rw [this, norm_neg, norm_mul, hc, one_mul, Circle.coe_inv]

variable [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]

/-- **The bond decomposition of a photon difference** (FBM1 Prop 2.1, proof): across a bond of
type `n + 1` from `x` to `x'`, the difference of the cluster means is the bond difference plus the
two cluster remainders, so its square is at most three times the sum of their squares. -/
theorem norm_photonDiff_bondLinkCoord_sq_le (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    ‖photonDiff p u (clusterMean f) (bondLinkCoord p x) α‖ ^ 2 ≤
      3 * (‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) (x, α)‖ ^ 2 +
        ‖clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)‖ ^ 2 +
        ‖clusterRemainder f (x, α)‖ ^ 2) := by
  set U : ℂ := ((bondPhase p u x (Fin.last (n + 1)) : Circle) : ℂ)
  set x' := chamberNeighbor p x (Fin.last (n + 1))
  have hU : ‖U‖ = 1 := Circle.norm_coe _
  have hid : U * clusterMean f (x'.1, α) - clusterMean f (x.1, α) =
      -((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) (x, α) +
        -(U * clusterRemainder f (x', α)) + clusterRemainder f (x, α) := by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, bondTransport_mulVec_apply, clusterRemainder_apply,
      clusterRemainder_apply]
    ring
  rw [norm_photonDiff_bondLinkCoord, hid]
  refine (norm_add_add_sq_le _ _ _).trans ?_
  rw [norm_neg, norm_neg, norm_mul, hU, one_mul]

variable {w : Fin (n + 2) → ℝ}

/-- The **chamber energy over a set `E` of photon sites**: the internal energies of the clusters
over `E` and the energy of the bonds of type `n + 1` with both ends over `E`
(`(f, 𝓛 f)_E` of FBM1 Prop 2.1). -/
noncomputable def chamberEnergyOn (w : Fin (n + 2) → ℝ) (E : Finset X)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) : ℝ :=
  ∑ k ∈ E, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α)) +
    w (Fin.last (n + 1)) / 2 * ∑ a with a.1.1 ∈ E ∧
      (chamberNeighbor p a.1 (Fin.last (n + 1))).1 ∈ E,
        ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2

/-- **FBM1 Proposition 2.1, second bound, on a set `E` of photon sites**: with
`c_* = min(w_{n+1}, λ_int) / (6 (n + 1))` (`18 = 6 · 3` in three dimensions) and the chamber
measure `|O|⁻¹ ∑`,
`c_* ∑_{l ⊆ E} ‖∇_A J* f (l)‖² ≤ |O|⁻¹ (internal energy over E + energy of the bonds of type
n + 1 with both ends over E)`. -/
theorem mul_sum_norm_photonDiff_sq_le (hw : ∀ i : Fin (n + 1), 0 ≤ w i.castSucc)
    (hw' : 0 ≤ w (Fin.last (n + 1))) (E : Finset X)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)) *
        ∑ l with l.1 ∈ E ∧ l.1 + p (Pi.single l.2 1) ∈ E,
          ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2 ≤
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
        (∑ k ∈ E, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α)) +
          w (Fin.last (n + 1)) / 2 * ∑ a with a.1.1 ∈ E ∧
            (chamberNeighbor p a.1 (Fin.last (n + 1))).1 ∈ E,
              ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2) := by
  set c := min (w (Fin.last (n + 1))) (internalGap w)
  set L : X × Fin (n + 1) → Prop := fun l ↦ l.1 ∈ E ∧ l.1 + p (Pi.single l.2 1) ∈ E
  set S : X × SignedPerm (Fin (n + 1)) → Prop := fun x ↦ L (bondLinkCoord p x)
  set B := ∑ x, if S x then ∑ α, ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) (x, α)‖ ^ 2
    else 0 with hBdef
  set Q := ∑ x, if S x then ∑ α, ‖clusterRemainder f (x, α)‖ ^ 2 else 0 with hQdef
  set G := ∑ l with L l, ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2
  set Eint := ∑ k ∈ E, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α))
  have hc0 : 0 ≤ c := le_min hw' (internalGap_nonneg hw)
  -- the octet count
  have hG : ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * G =
      ∑ x, if S x then ∑ α, ‖photonDiff p u (clusterMean f) (bondLinkCoord p x) α‖ ^ 2 else 0 := by
    rw [sum_bondLinkCoord p (fun l ↦ if L l then ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2
      else 0), nsmul_eq_mul, sum_ite, sum_const_zero, add_zero]
  -- the bond decomposition, summed over the sites over `E`
  have hQ' : (∑ x, if S x then
      ∑ α, ‖clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)‖ ^ 2 else 0) = Q := by
    refine Fintype.sum_equiv (chamberNeighbor_involutive p (Fin.last (n + 1))).toPerm _ _
      fun x ↦ ?_
    simp only [Function.Involutive.coe_toPerm, S, bondLinkCoord_chamberNeighbor_last]
  have hdec : ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * G ≤ 3 * (B + 2 * Q) := by
    have hsum : (∑ x, if S x then
        ∑ α, ‖photonDiff p u (clusterMean f) (bondLinkCoord p x) α‖ ^ 2 else 0) ≤
        ∑ x, 3 * ((if S x then ∑ α,
          ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) (x, α)‖ ^ 2 else 0) +
          (if S x then ∑ α,
            ‖clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)‖ ^ 2 else 0) +
          (if S x then ∑ α, ‖clusterRemainder f (x, α)‖ ^ 2 else 0)) := by
      refine sum_le_sum fun x _ ↦ ?_
      split_ifs
      · rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
        exact sum_le_sum fun α _ ↦ norm_photonDiff_bondLinkCoord_sq_le p u f x α
      · simp
    rw [hG]
    refine hsum.trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, hQ']
    ring
  -- the remainders over `E` and the internal gap
  have hQE : Q ≤ ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 := by
    rw [hQdef, Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (· ∈ E)]
    have h2 : ∑ k ∈ univ.filter (· ∉ E), ∑ g : SignedPerm (Fin (n + 1)),
        (if S (k, g) then ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun k hk ↦ sum_eq_zero fun g _ ↦ ?_
      have hS : ¬S (k, g) := fun hS ↦
        (mem_filter.1 hk).2 ((mem_and_mem_iff_bondLinkCoord p E (k, g)).2 hS).1
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hS]
    rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun k _ ↦ sum_le_sum fun g _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun _ _ ↦ by positivity
  have hgap := internalGap_mul_sum_norm_clusterRemainder_le hw E f
  have hQ0 : 0 ≤ Q := sum_nonneg fun x _ ↦ by
    split_ifs
    · exact sum_nonneg fun _ _ ↦ by positivity
    · exact le_rfl
  have hB0 : 0 ≤ B := sum_nonneg fun x _ ↦ by
    split_ifs
    · exact sum_nonneg fun _ _ ↦ by positivity
    · exact le_rfl
  have hcQ : c * Q ≤ Eint := by
    calc c * Q ≤ internalGap w * ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 :=
          mul_le_mul (min_le_right _ _) hQE hQ0 (internalGap_nonneg hw)
      _ ≤ Eint := hgap
  have hBE : B = ∑ a : (X × SignedPerm (Fin (n + 1))) × s with
      a.1.1 ∈ E ∧ (chamberNeighbor p a.1 (Fin.last (n + 1))).1 ∈ E,
      ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2 := by
    rw [hBdef, sum_filter]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun (x : X × SignedPerm (Fin (n + 1))) _ ↦ ?_
    have hx := mem_and_mem_iff_bondLinkCoord p (E : Set X) x
    simp only [Finset.mem_coe] at hx
    by_cases hS : S x
    · rw [ite_eq_left hS]
      exact sum_congr rfl fun α _ ↦ (ite_eq_left (hx.2 hS)).symm
    · rw [ite_eq_right hS]
      exact (sum_eq_zero fun α _ ↦ ite_eq_right fun h ↦ hS (hx.1 h)).symm
  have hcB : c * B ≤ w (Fin.last (n + 1)) * B := mul_le_mul_of_nonneg_right (min_le_left _ _) hB0
  have hN : (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) =
      (n + 1) * ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) := by
    rw [card_signedPerm_eq]
    push_cast
    ring
  have hN0 : (0 : ℝ) < ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by positivity) (Nat.factorial_pos n)
  rw [← hBE, hN]
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have key : c * (((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * G) ≤
      6 * (Eint + w (Fin.last (n + 1)) / 2 * B) := by
    nlinarith [mul_le_mul_of_nonneg_left hdec hc0]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_inv, mul_assoc, mul_assoc]
  rw [show ((n : ℝ) + 1)⁻¹ * (((2 ^ (n + 1) * n.factorial : ℕ) : ℝ)⁻¹ *
      ((Eint + w (Fin.last (n + 1)) / 2 * B) * (6 * (n + 1)))) =
      6 * (Eint + w (Fin.last (n + 1)) / 2 * B) / ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) by
    field_simp]
  rw [le_div_iff₀ hN0]
  linarith

/-- **FBM1 Proposition 2.1, second bound**: `c_* ‖∇_A J* f‖² ≤ |O|⁻¹ (f, 𝓛 f)`,
`c_* = min(w_{n+1}, λ_int) / (6 (n + 1))`, for nonnegative weights. In FBM1's units (mesh `a`,
measure `a³/48`, `∇ = a⁻¹ ×` the difference) this is `a⁻² (f, 𝓛_A f) ≥ c_* ‖∇_A ξ‖²`. -/
theorem mul_sum_norm_photonDiff_sq_le_chamberEnergy (hw : ∀ i, 0 ≤ w i)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)) *
        ∑ l, ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2 ≤
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * chamberEnergy p u w f := by
  have h := mul_sum_norm_photonDiff_sq_le p u (fun i ↦ hw i.castSucc) (hw _) univ f
  simp only [mem_univ, and_self, filter_true] at h
  rw [chamberEnergy_eq_sum_clusterEnergy_add]
  exact h

theorem internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergyOn (hw : ∀ i, 0 ≤ w i)
    (E : Finset X) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    internalGap w * ∑ k ∈ E, ∑ g, ∑ α, ‖clusterRemainder f ((k, g), α)‖ ^ 2 ≤
      chamberEnergyOn p u w E f := by
  have h1 := internalGap_mul_sum_norm_clusterRemainder_le (fun i ↦ hw i.castSucc) E f
  have h2 : 0 ≤ w (Fin.last (n + 1)) / 2 * ∑ a with a.1.1 ∈ E ∧
      (chamberNeighbor p a.1 (Fin.last (n + 1))).1 ∈ E,
        ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2 :=
    mul_nonneg (by linarith [hw (Fin.last (n + 1))]) (sum_nonneg fun _ _ ↦ by positivity)
  rw [chamberEnergyOn]
  linarith

/-- **The upper bound of the chamber energy by the cluster decomposition** (FBM1 Prop 2.4,
proof): `(f, 𝓛 f) ≤ (2 ∑_{i ≤ n} wᵢ + 3 w_{n+1}) ‖Q f‖² + (3 w_{n+1}/2) 2^(n+1) n! ‖∇_A J* f‖²` in
counting measure; FBM1's `(30 + 24√2) ‖h‖² + 6 t(p) |v|²` per fibre in the chamber measure. -/
theorem chamberEnergy_le (hw : ∀ i, 0 ≤ w i) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergy p u w f ≤
      (2 * ∑ i : Fin (n + 1), w i.castSucc + 3 * w (Fin.last (n + 1))) *
          ∑ a, ‖clusterRemainder f a‖ ^ 2 +
        3 * w (Fin.last (n + 1)) / 2 * ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) *
          ∑ l, ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2 := by
  set Q := ∑ a, ‖clusterRemainder f a‖ ^ 2 with hQ
  set G := ∑ l, ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2
  have hint : ∑ k, ∑ α, clusterEnergy w (fun g ↦ f ((k, g), α)) ≤
      2 * (∑ i : Fin (n + 1), w i.castSucc) * Q := by
    have h : ∀ k α, clusterEnergy w (fun g ↦ f ((k, g), α)) =
        clusterEnergy w (fun g ↦ clusterRemainder f ((k, g), α)) := fun k α ↦
      (clusterEnergy_sub_const (clusterMean f (k, α)) _).symm
    simp only [h]
    calc _ ≤ ∑ k, ∑ α, 2 * (∑ i : Fin (n + 1), w i.castSucc) *
          ∑ g, ‖clusterRemainder f ((k, g), α)‖ ^ 2 :=
          sum_le_sum fun k _ ↦ sum_le_sum fun α _ ↦ clusterEnergy_le (fun i ↦ hw _) _
      _ = _ := by
        simp only [← mul_sum]
        congr 1
        rw [hQ, Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact sum_congr rfl fun k _ ↦ sum_comm
  have hpt : ∀ (x : X × SignedPerm (Fin (n + 1))) (α : s),
      ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) (x, α)‖ ^ 2 ≤
        3 * (‖photonDiff p u (clusterMean f) (bondLinkCoord p x) α‖ ^ 2 +
          ‖clusterRemainder f (x, α)‖ ^ 2 +
          ‖clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)‖ ^ 2) := by
    intro x α
    set U : ℂ := ((bondPhase p u x (Fin.last (n + 1)) : Circle) : ℂ)
    have hU : ‖U‖ = 1 := Circle.norm_coe _
    have hid : ((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) (x, α) =
        -(U * clusterMean f ((chamberNeighbor p x (Fin.last (n + 1))).1, α) -
          clusterMean f (x.1, α)) + clusterRemainder f (x, α) +
          -(U * clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)) := by
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, bondTransport_mulVec_apply,
        clusterRemainder_apply, clusterRemainder_apply]
      ring
    rw [hid, norm_photonDiff_bondLinkCoord]
    refine (norm_add_add_sq_le _ _ _).trans ?_
    rw [norm_neg, norm_neg, norm_mul, hU, one_mul]
  have hext : ∑ a, ‖((1 - bondTransport p u (Fin.last (n + 1))) *ᵥ f) a‖ ^ 2 ≤
      3 * (((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * G + 2 * Q) := by
    have hQ' : ∑ x : X × SignedPerm (Fin (n + 1)), ∑ α,
        ‖clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)‖ ^ 2 = Q := by
      refine (Fintype.sum_equiv (chamberNeighbor_involutive p (Fin.last (n + 1))).toPerm _
        (fun x ↦ ∑ α, ‖clusterRemainder f (x, α)‖ ^ 2) fun x ↦ rfl).trans ?_
      rw [hQ]
      exact (Fintype.sum_prod_type (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
        ‖clusterRemainder f a‖ ^ 2)).symm
    have hG : ∑ x : X × SignedPerm (Fin (n + 1)), ∑ α,
        ‖photonDiff p u (clusterMean f) (bondLinkCoord p x) α‖ ^ 2 =
          ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * G := by
      rw [sum_bondLinkCoord p (fun l ↦ ∑ α, ‖photonDiff p u (clusterMean f) l α‖ ^ 2),
        nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ x : X × SignedPerm (Fin (n + 1)), ∑ α,
          3 * (‖photonDiff p u (clusterMean f) (bondLinkCoord p x) α‖ ^ 2 +
            ‖clusterRemainder f (x, α)‖ ^ 2 +
            ‖clusterRemainder f (chamberNeighbor p x (Fin.last (n + 1)), α)‖ ^ 2) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun α _ ↦ hpt x α
      _ = 3 * (((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * G + 2 * Q) := by
        simp only [← mul_sum, sum_add_distrib, hG, hQ']
        rw [← Fintype.sum_prod_type (f := fun a ↦ ‖clusterRemainder f a‖ ^ 2)]
        ring
  rw [chamberEnergy_eq_sum_clusterEnergy_add]
  have hwl := hw (Fin.last (n + 1))
  nlinarith [mul_le_mul_of_nonneg_left hext (by positivity : 0 ≤ w (Fin.last (n + 1)) / 2)]

end PhotonDifference

/-! ### FBM1 Proposition 2.1: the off-diagonal blocks and the heavy block -/

section Blocks

open scoped Matrix.Norms.L2Operator

variable {X s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} (ρ M : ℝ)

/-- **The chamber Dirac operator on cluster-constant spinors** (FBM1 Prop 2.1, proof): for
balanced weights the internal hops vanish on `J ξ`, and
`(𝒟 J ξ)(x) = m ξ(k) + w(x, x') (ξ(k) - U(x, x') ξ(k'))`, `x' = x^{(n+1)}` over `k'`. -/
theorem chamberDirac_mulVec_clusterLift (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (ξ : X × s → ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    (chamberDirac p γ w ρ M u *ᵥ clusterLift ξ) (x, α) =
      ((M - ρ / 2 * ∑ i, w i : ℝ) : ℂ) * ξ (x.1, α) +
        (bondHopping γ w ρ x.2 (Fin.last (n + 1)) *ᵥ ((fun β ↦ ξ (x.1, β)) -
          ((bondPhase p u x (Fin.last (n + 1)) : Circle) : ℂ) •
            fun β ↦ ξ ((chamberNeighbor p x (Fin.last (n + 1))).1, β))) α := by
  rw [chamberDirac_eq_smul_one_add_sum p γ ρ M u hw, add_mulVec, smul_mulVec, one_mulVec,
    sum_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  simp only [sub_mulVec, Pi.sub_apply, hoppingMatrix_mulVec_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [id, clusterLift, bondPhase_castSucc, chamberNeighbor_castSucc, Circle.coe_one,
    one_smul, sub_self, sum_const_zero, zero_add]
  rw [mulVec_sub, mulVec_smul, smul_mulVec, Pi.sub_apply]

/-- The non-mass part of `𝒟 J ξ`: the hops of type `n + 1`. -/
noncomputable def clusterLiftHop (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (ξ : X × s → ℂ) : (X × SignedPerm (Fin (n + 1))) × s → ℂ := fun a ↦
  (bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) *ᵥ ((fun β ↦ ξ (a.1.1, β)) -
    ((bondPhase p u a.1 (Fin.last (n + 1)) : Circle) : ℂ) •
      fun β ↦ ξ ((chamberNeighbor p a.1 (Fin.last (n + 1))).1, β))) a.2

omit [DecidableEq X] [Fintype X] in
theorem clusterLiftHop_apply (ξ : X × s → ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    clusterLiftHop p u γ w ρ ξ (x, α) =
      (bondHopping γ w ρ x.2 (Fin.last (n + 1)) *ᵥ ((fun β ↦ ξ (x.1, β)) -
        ((bondPhase p u x (Fin.last (n + 1)) : Circle) : ℂ) •
          fun β ↦ ξ ((chamberNeighbor p x (Fin.last (n + 1))).1, β))) α :=
  rfl

theorem chamberDirac_mulVec_clusterLift_eq (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (ξ : X × s → ℂ) :
    chamberDirac p γ w ρ M u *ᵥ clusterLift ξ =
      ((M - ρ / 2 * ∑ i, w i : ℝ) : ℂ) • clusterLift ξ + clusterLiftHop p u γ w ρ ξ := by
  funext ⟨x, α⟩
  rw [chamberDirac_mulVec_clusterLift p u ρ M hw]
  rfl

omit [DecidableEq X] in
/-- `‖𝒟 J ξ - m J ξ‖² ≤ C² |O| / (n + 1) ‖∇_A ξ‖²`, `C = (|w_{n+1}|/2)(|ρ| + 1)`. -/
theorem sum_norm_clusterLiftHop_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (ξ : X × s → ℂ) :
    ∑ a, ‖clusterLiftHop p u γ w ρ ξ a‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 * ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) *
        ∑ l, ∑ α, ‖photonDiff p u ξ l α‖ ^ 2 := by
  set C := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1)
  have hC : 0 ≤ C := by positivity
  have hx : ∀ x : X × SignedPerm (Fin (n + 1)), ∑ α, ‖clusterLiftHop p u γ w ρ ξ (x, α)‖ ^ 2 ≤
      C ^ 2 * ∑ α, ‖photonDiff p u ξ (bondLinkCoord p x) α‖ ^ 2 := by
    intro x
    simp only [clusterLiftHop_apply]
    refine (sum_norm_mulVec_sq_le _ _).trans ?_
    have hW := l2_opNorm_bondHopping_le hγ hγγ w ρ x.2 (Fin.last (n + 1))
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW 2) (le_of_eq ?_)
      (sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)
    refine sum_congr rfl fun α _ ↦ ?_
    rw [norm_photonDiff_bondLinkCoord, norm_sub_rev, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ x : X × SignedPerm (Fin (n + 1)),
        C ^ 2 * ∑ α, ‖photonDiff p u ξ (bondLinkCoord p x) α‖ ^ 2 := sum_le_sum fun x _ ↦ hx x
    _ = _ := by
      rw [← mul_sum, sum_bondLinkCoord p (fun l ↦ ∑ α, ‖photonDiff p u ξ l α‖ ^ 2), nsmul_eq_mul,
        mul_assoc]

/-- **FBM1 (offdiagonal-bound), first half**: `‖Q 𝒟 J ξ‖ ≤ c_lh ‖∇_A ξ‖` in the chamber measure
`|O|⁻¹ ∑`, with `c_lh² = ((|w_{n+1}|/2)(1 + |ρ|))² / (n + 1)` (`c_lh = √3 (1 + ρ)` for
`w₃ = 6`, `n = 2`). -/
theorem sum_norm_clusterRemainder_chamberDirac_mulVec_clusterLift_sq_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (ξ : X × s → ℂ) :
    (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
        ∑ a, ‖clusterRemainder (chamberDirac p γ w ρ M u *ᵥ clusterLift ξ) a‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) *
        ∑ l, ∑ α, ‖photonDiff p u ξ l α‖ ^ 2 := by
  rw [chamberDirac_mulVec_clusterLift_eq p u ρ M hw, clusterRemainder_add,
    ← clusterLift_smul, clusterRemainder_clusterLift, zero_add]
  have h := (sum_norm_clusterRemainder_sq_le (clusterLiftHop p u γ w ρ ξ)).trans
    (sum_norm_clusterLiftHop_sq_le p u ρ hγ hγγ ξ)
  have hN : (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) =
      (n + 1) * ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) := by
    rw [card_signedPerm_eq]
    push_cast
    ring
  have hN0 : (0 : ℝ) < ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by positivity) (Nat.factorial_pos n)
  rw [hN, mul_inv, mul_assoc]
  calc _ ≤ ((n : ℝ) + 1)⁻¹ * (((2 ^ (n + 1) * n.factorial : ℕ) : ℝ)⁻¹ *
        ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 *
          ((2 ^ (n + 1) * n.factorial : ℕ) : ℝ) * ∑ l, ∑ α, ‖photonDiff p u ξ l α‖ ^ 2)) := by
        gcongr
    _ = _ := by
      field_simp

/-- **FBM1 (offdiagonal-bound), second half**:
`|(ξ, J* 𝒟 Q f)| ≤ c_lh ‖∇_A ξ‖ ‖f‖` in the chamber measure, squared. -/
theorem norm_clusterLift_dotProduct_chamberDirac_mulVec_clusterRemainder_sq_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (ξ : X × s → ℂ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ‖(Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ *
        (star (clusterLift ξ) ⬝ᵥ (chamberDirac p γ w ρ M u *ᵥ clusterRemainder f))‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) *
        (∑ l, ∑ α, ‖photonDiff p u ξ l α‖ ^ 2) *
          ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ 2) := by
  set N : ℝ := ((Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ)
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hγ' : ∀ μ, ((-γ) μ).IsHermitian := fun μ ↦ (hγ μ).neg
  have hγγ' : ∀ μ ν, (-γ) μ * (-γ) ν + (-γ) ν * (-γ) μ = if μ = ν then 2 else 0 := by
    intro μ ν
    simp only [Pi.neg_apply, neg_mul_neg]
    exact hγγ μ ν
  set z := chamberDirac p (-γ) w ρ M u *ᵥ clusterLift ξ
  have hdot : star (clusterLift ξ) ⬝ᵥ (chamberDirac p γ w ρ M u *ᵥ clusterRemainder f) =
      star (clusterRemainder z) ⬝ᵥ clusterRemainder f := by
    have hD : chamberDirac p γ w ρ M u = (chamberDirac p (-γ) w ρ M u)ᴴ := by
      rw [conjTranspose_chamberDirac p w ρ M u hγ', neg_neg]
    rw [hD, star_dotProduct_conjTranspose_mulVec]
    have hz : z = clusterLift (clusterMean z) + clusterRemainder z := by
      rw [clusterRemainder, add_sub_cancel]
    change star z ⬝ᵥ _ = _
    conv_lhs => rw [hz]
    rw [star_add, add_dotProduct, star_clusterLift_dotProduct_clusterRemainder, zero_add]
  have hCS := norm_star_dotProduct_le (clusterRemainder z) (clusterRemainder f)
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at hCS
  have hz := sum_norm_clusterRemainder_chamberDirac_mulVec_clusterLift_sq_le p u ρ M hγ' hγγ'
    hw ξ
  have hf := sum_norm_clusterRemainder_sq_le f
  set Z := ∑ a, ‖clusterRemainder z a‖ ^ 2
  set F := ∑ a, ‖clusterRemainder f a‖ ^ 2
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ ↦ by positivity
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ ↦ by positivity
  rw [hdot, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have hsq : ‖star (clusterRemainder z) ⬝ᵥ clusterRemainder f‖ ^ 2 ≤ Z * F := by
    have := pow_le_pow_left₀ (norm_nonneg _) hCS 2
    rwa [mul_pow, Real.sq_sqrt hZ0, Real.sq_sqrt hF0] at this
  calc N⁻¹ ^ 2 * ‖star (clusterRemainder z) ⬝ᵥ clusterRemainder f‖ ^ 2
      ≤ (N⁻¹ * Z) * (N⁻¹ * F) := by nlinarith [sq_nonneg N⁻¹]
    _ ≤ _ := by gcongr

/-- **FBM1 (heavy-inverse), the coercive bound**: for `J* h = 0` (so `Q h = h`), real `t`, Hermitian
spin matrices, `ρ ≥ 0` and nonnegative weights,
`(m + g_h + t) ‖h‖² ≤ Re ⟨h, Q (𝒟 + t) h⟩`, `m = M - (ρ/2) ∑ᵢ wᵢ`, `g_h = ρ λ_int / 2`. -/
theorem mul_sum_norm_sq_le_re_dotProduct_clusterRemainder (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) {h : (X × SignedPerm (Fin (n + 1))) × s → ℂ}
    (hh : clusterMean h = 0) :
    (M - ρ / 2 * ∑ i, w i + ρ * internalGap w / 2 + t) * ∑ a, ‖h a‖ ^ 2 ≤
      (star h ⬝ᵥ clusterRemainder ((chamberDirac p γ w ρ M u + (t : ℂ) • 1) *ᵥ h)).re := by
  have hQh := clusterRemainder_of_clusterMean_eq_zero hh
  have hdot : star h ⬝ᵥ clusterRemainder ((chamberDirac p γ w ρ M u + (t : ℂ) • 1) *ᵥ h) =
      star h ⬝ᵥ ((chamberDirac p γ w ρ M u + (t : ℂ) • 1) *ᵥ h) := by
    have h0 : star h ⬝ᵥ clusterLift
        (clusterMean ((chamberDirac p γ w ρ M u + (t : ℂ) • 1) *ᵥ h)) = 0 := by
      rw [star_dotProduct, ← hQh, star_clusterLift_dotProduct_clusterRemainder, star_zero]
    rw [clusterRemainder, dotProduct_sub, h0, sub_zero]
  have hff : star h ⬝ᵥ h = ((∑ a, ‖h a‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_dotProduct_self_eq]
    rfl
  rw [hdot, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hff, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
    re_star_dotProduct_chamberDirac_mulVec p u hγ]
  have hgap := internalGap_mul_sum_norm_clusterRemainder_le_chamberEnergy p u hw h
  rw [hQh] at hgap
  nlinarith

/-- **FBM1 (heavy-inverse)**: on `ran Q`, `‖Q (𝒟 + t) h‖ ≥ (m + g_h + t) ‖h‖` when
`m + g_h + t ≥ 0`, so `(Q 𝒟 Q + t)⁻¹` has norm at most `(m + g_h + t)⁻¹` on `ran Q`. -/
theorem sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_sq (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (t : ℝ)
    (ht : 0 ≤ M - ρ / 2 * ∑ i, w i + ρ * internalGap w / 2 + t)
    {h : (X × SignedPerm (Fin (n + 1))) × s → ℂ} (hh : clusterMean h = 0) :
    (M - ρ / 2 * ∑ i, w i + ρ * internalGap w / 2 + t) ^ 2 * ∑ a, ‖h a‖ ^ 2 ≤
      ∑ a, ‖clusterRemainder ((chamberDirac p γ w ρ M u + (t : ℂ) • 1) *ᵥ h) a‖ ^ 2 := by
  set c := M - ρ / 2 * ∑ i, w i + ρ * internalGap w / 2 + t
  set y := clusterRemainder ((chamberDirac p γ w ρ M u + (t : ℂ) • 1) *ᵥ h)
  have h1 := mul_sum_norm_sq_le_re_dotProduct_clusterRemainder p u ρ M hγ hρ hw t hh
  have h2 := (Complex.re_le_norm _).trans (norm_star_dotProduct_le h y)
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at h2
  set H := ∑ a, ‖h a‖ ^ 2
  set Y := ∑ a, ‖y a‖ ^ 2
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ ↦ by positivity
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ ↦ by positivity
  have hsH := Real.sq_sqrt hH0
  have hsY := Real.sq_sqrt hY0
  have key : c * √H ≤ √Y := by
    rcases (Real.sqrt_nonneg H).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact Real.sqrt_nonneg _
    · have : c * √H * √H ≤ √Y * √H := by
        rw [mul_assoc, Real.mul_self_sqrt hH0, mul_comm (√Y)]
        exact h1.trans h2
      exact le_of_mul_le_mul_right this hpos
  have := pow_le_pow_left₀ (mul_nonneg ht (Real.sqrt_nonneg _)) key 2
  rwa [mul_pow, hsH, hsY] at this

end Blocks

/-! ### The cluster maps as matrices -/

section ClusterMatrices

variable {X s : Type*} [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]

/-- The matrix of the cluster injection `J`. -/
def clusterLiftMatrix : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (X × s) ℂ :=
  of fun a b ↦ if (a.1.1, a.2) = b then 1 else 0

/-- The matrix of the cluster mean `J*`. -/
noncomputable def clusterMeanMatrix : Matrix (X × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ • (clusterLiftMatrix (n := n))ᵀ

theorem clusterLiftMatrix_mulVec (ξ : X × s → ℂ) :
    clusterLiftMatrix (n := n) *ᵥ ξ = clusterLift ξ := by
  funext a
  simp [clusterLiftMatrix, mulVec, dotProduct, clusterLift]

theorem clusterMeanMatrix_mulVec (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    clusterMeanMatrix *ᵥ f = clusterMean f := by
  funext b
  simp only [clusterMeanMatrix, smul_mulVec, Pi.smul_apply, smul_eq_mul, clusterMean]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply, clusterLiftMatrix, of_apply, ite_mul, one_mul,
    zero_mul, Fintype.sum_prod_type]
  rw [sum_eq_single b.1 fun k _ hk ↦ sum_eq_zero fun g _ ↦ sum_eq_zero fun α _ ↦ by
    simp [Prod.ext_iff, hk]]
  · refine sum_congr rfl fun g _ ↦ ?_
    rw [sum_eq_single b.2 fun α _ hα ↦ by simp [Prod.ext_iff, hα]]
    · simp
    · simp
  · simp

theorem clusterMeanMatrix_mul_clusterLiftMatrix :
    clusterMeanMatrix (X := X) (s := s) (n := n) * clusterLiftMatrix (n := n) =
      (1 : Matrix (X × s) (X × s) ℂ) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ξ ↦ ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, clusterLiftMatrix_mulVec,
    clusterMeanMatrix_mulVec, clusterMean_clusterLift, one_mulVec]

theorem one_sub_clusterLiftMatrix_mul_mulVec (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (1 - clusterLiftMatrix * clusterMeanMatrix) *ᵥ f = clusterRemainder f := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, clusterMeanMatrix_mulVec,
    clusterLiftMatrix_mulVec]
  rfl

end ClusterMatrices

end AffineSignedPerm
