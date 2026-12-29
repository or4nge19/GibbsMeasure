/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower

/-!
# The linearised block average near a flat background

At a background `W` of a torus whose plaquettes are within `a₀` of `1` and whose parallel
transports from the centre of a block along the prefixes of the paths of the double-contour
average are within `ε` of `1`, the one-step linearised average `q(W)` (`stepAverageDeriv`) on the
coarse link of the block is within `C (a₀ + ε) η` of W94's flat linear average `linearAverageC`
on fields bounded by `η`, with `C` and `ρ > a₀` depending on `d`, `L` and `A` only, not on the
torus (`exists_norm_stepAverageDeriv_sub_linearAverageC_le`):

* `norm_unitaryConj_pathHolonomyDeriv_sub_le`: the linearised transport
  `h_w(Y) = ∑ ± Ad(W(w|_k)) Y(l_k)` is within `2 |w| ε η` of the flat sum when the transports
  along the prefixes are within `ε` of `1`;
* `norm_linearisedBlockAverage_sub_one_le`: hence the parallel-transported abelian linearisation
  (`linearisedBlockAverage`) is within `2 (2 d + 3) L ε η` of the flat one, which is
  `linearAverageC` (`linearisedBlockAverage_one_eq_linearAverageC`);
* `pathHolonomyDeriv_comp_map`, `linearisedBlockAverage_comp_map`, `plaquetteHolonomy_comp_map`:
  pull-backs along morphisms of lattices, through which W94's
  `exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField` is applied once on `ℤ^ι`, so that
  its constants serve every torus.

**Gauge covariance** (`coe_stepAverageDeriv_gaugeTransform`, through `coe_stepCoord_gaugeTransform`
and `Unitary.coe_argSelfAdjoint_conj`): `q(u · W) Y (c) = Ad(u(y)) q(W) (Ad(u⁻¹) Y) (c)`. The prefix
hypothesis is not gauge invariant; with a local frame `u` in which `W` is near `1` around the block
it gives **the covariant one-step comparison** (I3,
`exists_norm_stepAverageDeriv_sub_frame_linearAverageC_le`):
`‖q(W) Y (c) - Ad(u(y)⁻¹) linearAverageC (Ad(u) Y) (c)‖ ≤ C (a₀ + ε_u) η`.
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

/-! ### Linearised transports near the flat field -/

section Transport

variable {X ι A : Type*} [CStarAlgebra A] [AddGroup X] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The linearised transport near the flat field**: if the transports `V W(w|_k)` along the
prefixes of `w`, preceded by `V`, are within `ε` of `1`, then `Ad(V) h_w(Y)` is within
`2 |w| ε η` of the flat sum `h_w^{(1)}(Y)` for `‖Y‖ ≤ η`. -/
theorem norm_unitaryConj_pathHolonomyDeriv_sub_le (Y : LatticeLink X ι → selfAdjoint A)
    {ε η : ℝ} (hY : ∀ l, ‖Y l‖ ≤ η) (w : List (ι × Bool)) :
    ∀ (x : X) (V : unitary A),
      (∀ k ≤ w.length, ‖((V * pathHolonomy e W x (w.take k) : unitary A) : A) - 1‖ ≤ ε) →
      ‖unitaryConj V (pathHolonomyDeriv W e Y x w) - pathHolonomyDeriv 1 e Y x w‖ ≤
        2 * w.length * ε * η := by
  induction w with
  | nil =>
    intro x V _
    simp [pathHolonomyDeriv]
  | cons s w ih =>
    intro x V hV
    have hc1 (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
    have h1 : stepTransport e (1 : LatticeLink X ι → unitary A) x s = 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
    have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨x, s.1⟩)
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hV 0 (Nat.zero_le _))
    -- the tail
    have htail := ih (stepTarget e x s) (V * stepTransport e W x s) fun k hk ↦ by
      have h := hV (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, pathHolonomy_cons, mul_assoc] using h
    -- the first step
    have hY' (l : LatticeLink X ι) : ‖((Y l : selfAdjoint A) : A)‖ ≤ η := hY l
    have hhead : ‖unitaryConj V (stepTransportDeriv W e Y x s) -
        stepTransportDeriv 1 e Y x s‖ ≤ 2 * ε * η := by
      obtain ⟨μ, _ | _⟩ := s
      · have hV1 := hV 1 (by simp)
        simp only [List.take_succ_cons, List.take_zero, pathHolonomy_cons, pathHolonomy_nil,
          mul_one, stepTransport, Bool.false_eq_true, ↓reduceIte] at hV1
        change ‖unitaryConj V (-unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (Y ⟨x - e μ, μ⟩ : A)) -
          -unitaryConj ((1 : LatticeLink X ι → unitary A) ⟨x - e μ, μ⟩)⁻¹
            (Y ⟨x - e μ, μ⟩ : A)‖ ≤ 2 * ε * η
        rw [map_neg, ← unitaryConj_mul_apply, Pi.one_apply, inv_one, hc1, neg_sub_neg,
          norm_sub_rev]
        refine (norm_unitaryConj_sub_le _ _).trans ?_
        have := mul_le_mul hV1 (hY' ⟨x - e μ, μ⟩) (norm_nonneg _) hε
        nlinarith
      · have hV0 := hV 0 (Nat.zero_le _)
        simp only [List.take_zero, pathHolonomy_nil, mul_one] at hV0
        change ‖unitaryConj V (Y ⟨x, μ⟩ : A) - (Y ⟨x, μ⟩ : A)‖ ≤ 2 * ε * η
        refine (norm_unitaryConj_sub_le _ _).trans ?_
        have := mul_le_mul hV0 (hY' ⟨x, μ⟩) (norm_nonneg _) hε
        nlinarith
    rw [pathHolonomyDeriv, pathHolonomyDeriv, h1, hc1, map_add, ← unitaryConj_mul_apply]
    calc ‖unitaryConj V (stepTransportDeriv W e Y x s) +
          unitaryConj (V * stepTransport e W x s) (pathHolonomyDeriv W e Y (stepTarget e x s) w) -
          (stepTransportDeriv 1 e Y x s + pathHolonomyDeriv 1 e Y (stepTarget e x s) w)‖
        ≤ ‖unitaryConj V (stepTransportDeriv W e Y x s) - stepTransportDeriv 1 e Y x s‖ +
          ‖unitaryConj (V * stepTransport e W x s)
            (pathHolonomyDeriv W e Y (stepTarget e x s) w) -
              pathHolonomyDeriv 1 e Y (stepTarget e x s) w‖ := by
          rw [add_sub_add_comm]
          exact norm_add_le _ _
      _ ≤ 2 * ε * η + 2 * w.length * ε * η := add_le_add hhead htail
      _ = 2 * (s :: w).length * ε * η := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

end Transport

/-! ### Pull-backs along morphisms of lattices -/

section Map

variable {X X' ι A : Type*} [CStarAlgebra A] [AddGroup X] [AddGroup X'] {e : ι → X}
  {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ)

include hπ in
/-- **Linearised transports of pulled-back fields** are those of the fields from the image. -/
theorem pathHolonomyDeriv_comp_map (W : LatticeLink X' ι → unitary A)
    (Y : LatticeLink X' ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    pathHolonomyDeriv (fun l ↦ W ⟨π l.site, l.dir⟩) e (fun l ↦ Y ⟨π l.site, l.dir⟩) x w =
      pathHolonomyDeriv W e' Y (π x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomyDeriv, pathHolonomyDeriv, ih]
    obtain ⟨μ, _ | _⟩ := s
    · simp [stepTransportDeriv, stepTransport, stepTarget, map_sub, hπ]
    · simp [stepTransportDeriv, stepTransport, stepTarget, map_add, hπ]

include hπ in
/-- **Plaquettes of pulled-back fields** are plaquettes of the fields from the image. -/
theorem plaquetteHolonomy_comp_map [LT ι] {G : Type*} [Group G] (U : LatticeLink X' ι → G)
    (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (fun l ↦ U ⟨π l.site, l.dir⟩) p =
      plaquetteHolonomy e' U ⟨π p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  simp only [plaquetteHolonomy, squareHolonomy, map_add, hπ]

end Map

section MapAverage

variable {X X' ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [AddCommGroup X'] {e : ι → X}
  {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) [Fintype ι] [LinearOrder ι]

include hπ in
/-- **The linearised double-contour average of pulled-back fields.** -/
theorem linearisedBlockAverage_comp_map (W : LatticeLink X' ι → unitary A) (L : ℕ) (y : X)
    (μ : ι) (Y : LatticeLink X' ι → selfAdjoint A) :
    linearisedBlockAverage e (fun l ↦ W ⟨π l.site, l.dir⟩) L y μ
        (fun l ↦ Y ⟨π l.site, l.dir⟩) =
      linearisedBlockAverage e' W L (π y) μ Y := by
  simp only [linearisedBlockAverage, pathHolonomyDeriv_comp_map π hπ]

end MapAverage

section Average

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype ι] [LinearOrder ι]
  (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The parallel-transported linearisation near the flat field**: if the transports from `y`
along the prefixes of the loops and of the straight path of the double-contour average are within
`ε` of `1`, `linearisedBlockAverage` at `W` is within `2 (2 d + 3) L ε η` of its value at the flat
field, for `‖Y‖ ≤ η`. -/
theorem norm_linearisedBlockAverage_sub_one_le {L : ℕ} (hL : 0 < L)
    (Y : LatticeLink X ι → selfAdjoint A) {ε η : ℝ} (hY : ∀ l, ‖Y l‖ ≤ η) (y : X) (μ : ι)
    (hpre : ∀ t ∈ loopIndex L, ∀ k ≤ (blockLoopWord L μ t.2.1 t.2.2).length,
      ‖((pathHolonomy e W y ((blockLoopWord L μ t.2.1 t.2.2).take k) : unitary A) : A) - 1‖ ≤ ε)
    (hstr : ∀ k ≤ L,
      ‖((pathHolonomy e W y ((List.replicate L (μ, true)).take k) : unitary A) : A) - 1‖ ≤ ε) :
    ‖linearisedBlockAverage e W L y μ Y - linearisedBlockAverage e 1 L y μ Y‖ ≤
      2 * ((2 * Fintype.card ι + 3) * L : ℕ) * ε * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨y, μ⟩)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hstr 0 (Nat.zero_le _))
  have hc1 (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
  have hcmp (w : List (ι × Bool))
      (hw : ∀ k ≤ w.length, ‖((pathHolonomy e W y (w.take k) : unitary A) : A) - 1‖ ≤ ε) :
      ‖pathHolonomyDeriv W e Y y w - pathHolonomyDeriv 1 e Y y w‖ ≤ 2 * w.length * ε * η := by
    have h := norm_unitaryConj_pathHolonomyDeriv_sub_le e W Y hY w y 1 fun k hk ↦ by
      rw [one_mul]
      exact hw k hk
    rwa [hc1] at h
  have hterm (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
      ‖loopWeight L t • (pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2) -
        pathHolonomyDeriv 1 e Y y (blockLoopWord L μ t.2.1 t.2.2))‖ ≤
          loopWeight L t * (2 * ((2 * (Fintype.card ι + 1)) * L : ℕ) * ε * η) := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
    refine mul_le_mul_of_nonneg_left ((hcmp _ (hpre t ht)).trans ?_) (loopWeight_pos hL t).le
    have h₁ := length_le_of_mem_contourFamily hn hΓ
    have h₂ := length_le_of_mem_contourFamily hn hΓ'
    have hlen : ((blockLoopWord L μ t.2.1 t.2.2).length : ℝ) ≤
        (((2 * (Fintype.card ι + 1)) * L : ℕ) : ℝ) := by
      rw [length_blockLoopWord]
      exact_mod_cast (by nlinarith :
        t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
    have := mul_le_mul_of_nonneg_right hlen (mul_nonneg hε hη)
    nlinarith
  have hsum : ‖∑ t ∈ loopIndex L, loopWeight L t •
      (pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2) -
        pathHolonomyDeriv 1 e Y y (blockLoopWord L μ t.2.1 t.2.2))‖ ≤
          2 * ((2 * (Fintype.card ι + 1)) * L : ℕ) * ε * η := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [← sum_mul, sum_loopWeight hL, one_mul]
  have hc := hcmp (List.replicate L (μ, true)) (by simpa using hstr)
  rw [List.length_replicate] at hc
  have e1 : linearisedBlockAverage e W L y μ Y - linearisedBlockAverage e 1 L y μ Y =
      ∑ t ∈ loopIndex L, loopWeight L t •
        (pathHolonomyDeriv W e Y y (blockLoopWord L μ t.2.1 t.2.2) -
          pathHolonomyDeriv 1 e Y y (blockLoopWord L μ t.2.1 t.2.2)) +
        (pathHolonomyDeriv W e Y y (List.replicate L (μ, true)) -
          pathHolonomyDeriv 1 e Y y (List.replicate L (μ, true))) := by
    simp only [linearisedBlockAverage, smul_sub, sum_sub_distrib]
    abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have e2 : (2 * (((2 * Fintype.card ι + 3) * L : ℕ) : ℝ)) * ε * η =
      2 * (((2 * (Fintype.card ι + 1)) * L : ℕ) : ℝ) * ε * η + 2 * L * ε * η := by
    push_cast
    ring
  rw [e2]
  exact add_le_add hsum hc

end Average

/-! ### The flat linear average -/

section Flat

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L M : ℕ}

/-- **The flat linearised double-contour average is `linearAverageC`.** -/
theorem linearisedBlockAverage_one_eq_linearAverageC
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    linearisedBlockAverage (Pi.single · 1) 1 L (torusBlockCenter L M c.site) c.dir Y =
      linearAverageC L M (fun l ↦ (Y l : A)) c := by
  rw [linearAverageC]
  simp only [sum_pathGens_eq_I_smul_pathHolonomyDeriv_one, linearisedBlockAverage]
  simp only [smul_add, smul_comm (loopWeight L _ : ℂ) I, ← Finset.smul_sum, smul_smul, I_mul_I,
    neg_smul, one_smul, Complex.coe_smul]
  rw [neg_add, neg_neg, neg_neg]

end Flat

/-! ### The one-step coordinate near a flat background -/

section Coord

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L]
  [NeZero M]

/-- **The derivative of the coordinate of one coarse link along a line**, read in `A`: where the
coordinate of `c` is differentiable at `0`, `d/dτ stepCoord W (τ Y) c |₀ = q(W) Y (c)`. Only the
coordinate of `c` is read. -/
theorem hasDerivAt_coe_stepCoord_smul (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) (hW : DifferentiableAt ℝ (fun Y ↦ stepCoord L M W Y c) 0)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    HasDerivAt (fun τ : ℝ ↦ ((stepCoord L M W (τ • Y) c : selfAdjoint A) : A))
      ((stepAverageDeriv L M W Y c : selfAdjoint A) : A) 0 := by
  have hs : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have hB : HasFDerivAt (fun Y ↦ stepCoord L M W Y c) (fderiv ℝ (fun Y ↦ stepCoord L M W Y c) 0)
      ((0 : ℝ) • Y) := by
    rw [zero_smul]
    exact hW.hasFDerivAt
  have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
    (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (E := selfAdjoint A) (0 : ℝ) hB hs
  exact ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hc

/-- **The coordinate of one coarse link is analytic at a background whose loops from the centre of
its block are near `1`**: only the loops of the double-contour average of `c` are read. -/
theorem analyticAt_stepCoord_apply {r : ℝ} (hr : 0 < r)
    (harg : ∀ {f : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) → unitary A}
      {p₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 := by
  refine AnalyticAt.of_coe_selfAdjoint ?_
  refine harg (f := fun Y ↦ torusBlockAverageMap L M (twistField W Y) c *
    (torusBlockAverageMap L M W c)⁻¹) ?_ ?_
  · simp only [Submonoid.coe_mul]
    refine AnalyticAt.mul ?_ analyticAt_const
    exact analyticAt_coe_blockAverage_of_arg (Pi.single · 1) harg L
      (fun l ↦ analyticAt_coe_twistField W l 0) _ _ (fun t ht ↦ by
        rw [twistField_zero]
        exact hloops t ht)
  · have h0 : twistField W 0 = W := twistField_zero W
    change ‖((torusBlockAverageMap L M (twistField W 0) c *
      (torusBlockAverageMap L M W c)⁻¹ : unitary A) : A) - 1‖ < r
    rw [h0, mul_inv_cancel]
    simpa using hr

/-- **The one-step coordinate is analytic at a background whose loops are near `1`.** -/
theorem analyticAt_stepCoord {r : ℝ} (hr : 0 < r)
    (harg : ∀ {f : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) → unitary A}
      {p₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (hloops : ∀ (z : ι → ZMod (L * M)) (ν : ι), ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W z (blockLoopWord L ν t.2.1 t.2.2) : unitary A) : A) -
        1‖ < r) :
    AnalyticAt ℝ (stepCoord L M W) 0 :=
  analyticAt_pi_iff.2 fun c ↦ analyticAt_stepCoord_apply hr harg W c fun t ht ↦ hloops _ _ t ht

omit [NeZero L] [NeZero M] in
/-- The loops of the double-contour average are within `r` of `1` when the plaquettes are within
`a₀ < r / (((d + 1) L)² + 1)`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_lt
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {a₀ r : ℝ} (ha₀ : 0 ≤ a₀)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hρ : a₀ < r / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1))
    (z : ι → ZMod (L * M)) (ν : ι) {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)}
    (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) W z (blockLoopWord L ν t.2.1 t.2.2) : unitary A) : A) - 1‖ <
      r := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  refine (norm_pathHolonomy_blockLoopWord_sub_one_le hW ha₀ hΓ hΓ' z).trans_lt ?_
  have hlen : ((t.2.1.length + L : ℕ) : ℝ) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
    have := length_le_of_mem_contourFamily hn hΓ
    exact_mod_cast (by nlinarith : t.2.1.length + L ≤ (Fintype.card ι + 1) * L)
  have hsq : ((t.2.1.length : ℝ) + L) ^ 2 ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (t.2.1.length : ℝ) + L := by positivity
    push_cast at hlen ⊢
    exact pow_le_pow_left₀ h0 hlen 2
  rw [lt_div_iff₀ (by positivity)] at hρ
  nlinarith

omit [NeZero L] [NeZero M] in
/-- The loops of the double-contour average are within `(2 (d + 1) L)² a₀` of `1` when the
plaquettes are within `a₀` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_sq
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (z : ι → ZMod (L * M)) (ν : ι) {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)}
    (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) W z (blockLoopWord L ν t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀ := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  refine (norm_pathHolonomy_blockLoopWord_sub_one_le hW ha₀ hΓ hΓ' z).trans ?_
  have hlen : ((t.2.1.length + L : ℕ) : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have := length_le_of_mem_contourFamily hn hΓ
    exact_mod_cast (by nlinarith : t.2.1.length + L ≤ 2 * (Fintype.card ι + 1) * L)
  have h0 : (0 : ℝ) ≤ (t.2.1.length : ℝ) + L := by positivity
  push_cast at hlen ⊢
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hlen 2) ha₀

end Coord

/-! ### The one-step linearised average near a flat background -/

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The one-step coordinates are differentiable near the flat field**: there is `ρ > 0`,
depending on `d`, `L` and `A` only, such that `stepCoord L M V` is differentiable at `0` whenever
the plaquettes of `V` are within `a₀ < ρ` of `1`. -/
theorem exists_differentiableAt_stepCoord (L : ℕ) [NeZero L] :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) [NeZero M] (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      {a₀ : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a₀) →
      DifferentiableAt ℝ (stepCoord L M V) 0 := by
  obtain ⟨r₀, hr₀, Harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r₀ / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1), div_pos hr₀ (by positivity),
    fun M _ V a₀ ha₀ ha₀r hV ↦ ?_⟩
  exact (analyticAt_stepCoord hr₀ (fun hf h₀ ↦ Harg hf h₀) V fun z ν t ht ↦
    norm_pathHolonomy_blockLoopWord_sub_one_lt ha₀ hV ha₀r z ν ht).differentiableAt

/-- **The one-step linearised average near a flat background, row by row** (the analytic core of
the covariant one-step majorant): there are `C ≥ 0` and `ρ > 0`, depending on `d`, `L` and `A`
only, such that on every torus `(ℤ/LM)^ι`, at every background `W`, on every coarse link `c`
whose loops of the double-contour average are within `(2 (d + 1) L)² a₀` of `1`, `a₀ < ρ`, the
coordinate of `c` is analytic at `0`, and if moreover the transports from the centre of its block
along the prefixes of the loops and of the straight path are within `ε` of `1`, for every field
`Y` with `‖Y(l)‖ ≤ η`: `‖q(W) Y (c) - linearAverageC Y (c)‖ ≤ C (a₀ + ε) η`. Nothing is assumed
on the field away from the block of `c`; a full-torus plaquette bound gives the loop bound
(`norm_pathHolonomy_blockLoopWord_sub_one_le_sq`). -/
theorem exists_norm_stepAverageDeriv_sub_linearAverageC_le (L : ℕ) [NeZero L] :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (M : ℕ) [NeZero M]
      (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      {a₀ : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) →
      AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 ∧ ∀ {ε : ℝ},
      (∀ t ∈ loopIndex L, ∀ k ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
          ((blockLoopWord L c.dir t.2.1 t.2.2).take k) : unitary A) : A) - 1‖ ≤ ε) →
      (∀ k ≤ L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
          ((List.replicate L (c.dir, true)).take k) : unitary A) : A) - 1‖ ≤ ε) →
      ∀ (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {η : ℝ}, (∀ l, ‖Y l‖ ≤ η) →
        ‖(stepAverageDeriv L M W Y c : A) - linearAverageC L M (fun l ↦ (Y l : A)) c‖ ≤
          C * (a₀ + ε) * η := by
  have hL : 0 < L := NeZero.pos L
  classical
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, H₁⟩ := exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField_of_loop
    (X := ι → ℤ) (ι := ι) (A := A) (Pi.single · 1) hL
  obtain ⟨r, hr, Harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set C₂ : ℝ := 2 * ((2 * Fintype.card ι + 3) * L : ℕ) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set m : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  refine ⟨(C₁ + C₂) * (m + 1), min ρ₁ r / (m + 1), by positivity,
    div_pos (lt_min hρ₁ hr) (by positivity), fun M _ W c a₀ ha₀ ha₀ρ hloop ↦ ?_⟩
  set b : ℝ := m * a₀ with hbdef
  have hb : 0 ≤ b := by positivity
  have hbρ : b < min ρ₁ r := by
    rw [lt_div_iff₀ (by positivity)] at ha₀ρ
    nlinarith
  have hS : AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 :=
    analyticAt_stepCoord_apply hr (fun hf h₀ ↦ Harg hf h₀) W c fun t ht ↦
      (hloop t ht).trans_lt (hbρ.trans_le (min_le_right _ _))
  refine ⟨hS, fun {ε} hpre hstr Y η hY ↦ ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨0, c.dir⟩)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hstr 0 (Nat.zero_le _))
  set y := torusBlockCenter L M c.site with hydef
  set π := ZMod.torusCast (ι := ι) (L * M) with hπdef
  have hπ : ∀ ν, π (Pi.single ν 1) = Pi.single ν 1 := fun ν ↦ ZMod.torusCast_single (L * M) ν
  set ŷ : ι → ℤ := fun ν ↦ ((L * (c.site ν).val + L / 2 : ℕ) : ℤ) with hŷdef
  have hŷ : π ŷ = y := by
    funext ν
    simp only [π, ŷ, y, ZMod.torusCast_apply, torusBlockCenter, Int.cast_natCast]
  set Ŵ : LatticeLink (ι → ℤ) ι → unitary A := fun l ↦ W ⟨π l.site, l.dir⟩ with hŴdef
  set Ŷ : LatticeLink (ι → ℤ) ι → selfAdjoint A := fun l ↦ Y ⟨π l.site, l.dir⟩ with hŶdef
  have hŴ : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) Ŵ ŷ (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) :
        A) - 1‖ ≤ b := fun t ht ↦ by
    rw [hŴdef, pathHolonomy_comp_map π hπ, hŷ]
    exact hloop t ht
  obtain ⟨q, hq, hqb⟩ := H₁ Ŵ hb (hbρ.trans_le (min_le_left _ _)) ŷ c.dir hŴ Ŷ
    (fun l ↦ hY _)
  -- the derivative on `ℤ^ι` is the derivative on the torus
  have hfun : (fun τ : ℝ ↦ (Unitary.argSelfAdjoint
      (blockAverage (Pi.single · 1) L (twistField Ŵ (τ • Ŷ)) ŷ c.dir *
        (blockAverage (Pi.single · 1) L Ŵ ŷ c.dir)⁻¹) : A)) = fun τ : ℝ ↦
      ((stepCoord L M W (τ • Y) c : selfAdjoint A) : A) := by
    funext τ
    have e₁ : twistField Ŵ (τ • Ŷ) = fun l ↦ twistField W (τ • Y) ⟨π l.site, l.dir⟩ := rfl
    rw [e₁, hŴdef, blockAverage_comp_map π hπ, blockAverage_comp_map π hπ, hŷ]
    rfl
  rw [hfun] at hq
  have hqe : ((stepAverageDeriv L M W Y c : selfAdjoint A) : A) = q := by
    exact (hasDerivAt_coe_stepCoord_smul W c hS.differentiableAt Y).unique hq
  -- the two comparisons
  rw [linearisedBlockAverage_comp_map π hπ, hŷ] at hqb
  have hcmp := norm_linearisedBlockAverage_sub_one_le (Pi.single · 1) W hL Y hY y c.dir hpre hstr
  rw [linearisedBlockAverage_one_eq_linearAverageC] at hcmp
  rw [hqe]
  have hbε : b + ε ≤ (m + 1) * (a₀ + ε) := by nlinarith
  calc ‖q - linearAverageC L M (fun l ↦ (Y l : A)) c‖
      ≤ ‖q - linearisedBlockAverage (Pi.single · 1) W L y c.dir Y‖ +
        ‖linearisedBlockAverage (Pi.single · 1) W L y c.dir Y -
          linearAverageC L M (fun l ↦ (Y l : A)) c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁ * b * η + C₂ * ε * η := add_le_add hqb hcmp
    _ ≤ (C₁ + C₂) * (b + ε) * η := by
        nlinarith [mul_nonneg hC₁ (mul_nonneg hε hη), mul_nonneg hC₂0 (mul_nonneg hb hη)]
    _ ≤ (C₁ + C₂) * ((m + 1) * (a₀ + ε)) * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbε (add_nonneg hC₁ hC₂0)) hη
    _ = (C₁ + C₂) * (m + 1) * (a₀ + ε) * η := by ring

variable (ι A) in
/-- **The constant of the one-step comparison** (I3), chosen in
`exists_norm_stepAverageDeriv_sub_linearAverageC_le`. -/
noncomputable def stepCompareConst (L : ℕ) [NeZero L] : ℝ :=
  (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose

variable (ι A) in
/-- **The radius of the one-step comparison** (I3) and of the differentiability of the one-step
coordinates (`exists_differentiableAt_stepCoord`). -/
noncomputable def stepCompareRadius (L : ℕ) [NeZero L] : ℝ :=
  min (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose_spec.choose
    (exists_differentiableAt_stepCoord (ι := ι) (A := A) L).choose

theorem stepCompareConst_nonneg (L : ℕ) [NeZero L] : 0 ≤ stepCompareConst ι A L :=
  (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose_spec.choose_spec.1

theorem stepCompareRadius_pos (L : ℕ) [NeZero L] : 0 < stepCompareRadius ι A L := by
  have h := (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose_spec
  exact lt_min h.choose_spec.2.1
    (exists_differentiableAt_stepCoord (ι := ι) (A := A) L).choose_spec.1

/-- **The one-step comparison** (I3) with the chosen constants: at a background whose plaquettes
are within `a₀ < stepCompareRadius` of `1` and whose block words are within `ε` of `1`,
`‖q(W) Y (c) - (Q Y)(c)‖ ≤ stepCompareConst (a₀ + ε) η`. -/
theorem norm_stepAverageDeriv_sub_linearAverageC_le {L M : ℕ} [NeZero L] [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {a₀ ε : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (c : LatticeLink (ι → ZMod M) ι)
    (hpre : ∀ t ∈ loopIndex L, ∀ k ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        ((blockLoopWord L c.dir t.2.1 t.2.2).take k) : unitary A) : A) - 1‖ ≤ ε)
    (hstr : ∀ k ≤ L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        ((List.replicate L (c.dir, true)).take k) : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {η : ℝ} (hY : ∀ l, ‖Y l‖ ≤ η) :
    ‖(stepAverageDeriv L M W Y c : A) - linearAverageC L M (fun l ↦ (Y l : A)) c‖ ≤
      stepCompareConst ι A L * (a₀ + ε) * η := by
  have h := (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose_spec
  exact (h.choose_spec.2.2 M W c ha₀ (ha₀ρ.trans_le (min_le_left _ _)) fun t ht ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_sq ha₀ hW _ _ ht).2 hpre hstr Y hY

/-- **The coordinate of one coarse link is analytic** at `0` at a background whose loops of the
double-contour average of `c` are within `(2 (d + 1) L)² a₀` of `1`, `a₀ < stepCompareRadius`.
Nothing is assumed on the field away from the block of `c`. -/
theorem analyticAt_stepCoord_apply_of_loop {L M : ℕ} [NeZero L] [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀) :
    AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 := by
  have h := (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose_spec
  exact (h.choose_spec.2.2 M W c ha₀ (ha₀ρ.trans_le (min_le_left _ _)) hloop).1

/-- **The one-step comparison on one coarse link** (I3) with the chosen constants, from the loops
of its double-contour average: at a background whose loops from the centre of the block of `c`
are within `(2 (d + 1) L)² a₀` of `1`, `a₀ < stepCompareRadius`, and whose block words of `c` are
within `ε` of `1`, `‖q(W) Y (c) - (Q Y)(c)‖ ≤ stepCompareConst (a₀ + ε) η`. Nothing is assumed on
the field away from the block of `c`. -/
theorem norm_stepAverageDeriv_sub_linearAverageC_le_of_loop {L M : ℕ} [NeZero L] [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    {a₀ ε : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀)
    (hpre : ∀ t ∈ loopIndex L, ∀ k ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        ((blockLoopWord L c.dir t.2.1 t.2.2).take k) : unitary A) : A) - 1‖ ≤ ε)
    (hstr : ∀ k ≤ L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        ((List.replicate L (c.dir, true)).take k) : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {η : ℝ} (hY : ∀ l, ‖Y l‖ ≤ η) :
    ‖(stepAverageDeriv L M W Y c : A) - linearAverageC L M (fun l ↦ (Y l : A)) c‖ ≤
      stepCompareConst ι A L * (a₀ + ε) * η := by
  have h := (exists_norm_stepAverageDeriv_sub_linearAverageC_le (ι := ι) (A := A) L).choose_spec
  exact (h.choose_spec.2.2 M W c ha₀ (ha₀ρ.trans_le (min_le_left _ _)) hloop).2 hpre hstr Y hY

/-- **The one-step coordinates are differentiable** at the backgrounds whose plaquettes are within
`a₀ < stepCompareRadius` of `1`. -/
theorem differentiableAt_stepCoord {L M : ℕ} [NeZero L] [NeZero M]
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a₀) :
    DifferentiableAt ℝ (stepCoord L M V) 0 :=
  (exists_differentiableAt_stepCoord (ι := ι) (A := A) L).choose_spec.2 M V ha₀
    (ha₀ρ.trans_le (min_le_right _ _)) hV

end Step

/-! ### Gauge covariance: the covariant one-step comparison -/

section Covariant

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L]
  [NeZero M]

/-- **The one-step coordinate of a gauge transform**:
`q`-coordinate of `u · W` at `Y` is `Ad(u(y))` of that of `W` at `Ad(u⁻¹) Y`, `y` the centre of
the block of the coarse link. -/
theorem coe_stepCoord_gaugeTransform (u : (ι → ZMod (L * M)) → unitary A)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    (stepCoord L M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Y
        c : A) =
      (u (torusBlockCenter L M c.site) : A) * (stepCoord L M W (frameConjInv u Y) c : A) *
        star (u (torusBlockCenter L M c.site) : A) := by
  simp only [stepCoord]
  rw [twistField_gaugeTransform, torusBlockAverageMap_gaugeTransform,
    torusBlockAverageMap_gaugeTransform, gaugeTransform_apply, gaugeTransform_apply]
  have e₁ : (u ∘ torusBlockCenter L M) c.site * torusBlockAverageMap L M
      (twistField W (frameConjInv u Y)) c *
        ((u ∘ torusBlockCenter L M) (c.target (Pi.single · 1)))⁻¹ *
        ((u ∘ torusBlockCenter L M) c.site * torusBlockAverageMap L M W c *
          ((u ∘ torusBlockCenter L M) (c.target (Pi.single · 1)))⁻¹)⁻¹ =
      u (torusBlockCenter L M c.site) * (torusBlockAverageMap L M
        (twistField W (frameConjInv u Y)) c * (torusBlockAverageMap L M W c)⁻¹) *
          (u (torusBlockCenter L M c.site))⁻¹ := by
    simp only [Function.comp_apply]
    group
  rw [e₁, Unitary.coe_argSelfAdjoint_conj]

/-- **Gauge covariance of the one-step linearised average**, row by row: if the coordinates of `c`
of `W` and of `u · W` are differentiable at `0`, then
`q(u · W) Y (c) = Ad(u(y_c)) q(W) (Ad(u⁻¹) Y) (c)`. Only the coordinates of `c` are read. -/
theorem coe_stepAverageDeriv_gaugeTransform (u : (ι → ZMod (L * M)) → unitary A)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hW : DifferentiableAt ℝ (fun Y ↦ stepCoord L M W Y c) 0)
    (hW' : DifferentiableAt ℝ (fun Y ↦ stepCoord L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Y c) 0)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    (stepAverageDeriv L M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        u W) Y c : A) =
      (u (torusBlockCenter L M c.site) : A) *
        (stepAverageDeriv L M W (frameConjInv u Y) c : A) *
          star (u (torusBlockCenter L M c.site) : A) := by
  have h₁ := hasDerivAt_coe_stepCoord_smul _ c hW' Y
  have h₂ := ((hasDerivAt_coe_stepCoord_smul W c hW (frameConjInv u Y)).const_mul
    (u (torusBlockCenter L M c.site) : A)).mul_const (star (u (torusBlockCenter L M c.site) : A))
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_))
  simp only
  rw [coe_stepCoord_gaugeTransform, map_smul]

end Covariant

section CovariantStep

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The covariant one-step comparison** (I3): there are `C ≥ 0` and `ρ > 0`, depending on
`d`, `L` and `A` only, such that on every torus, at every background `W` whose plaquettes are
within `a₀ < ρ` of `1`, for every gauge transformation `u` such that the transports of `u · W`
from the centre `y` of the block of the coarse link `c` along the prefixes of the paths of the
double-contour average are within `ε` of `1` (a local frame in which `W` is near `1` around the
block), and every field `Y` with `‖Y(l)‖ ≤ η`:
`‖q(W) Y (c) - Ad(u(y)⁻¹) linearAverageC (Ad(u) Y) (c)‖ ≤ C (a₀ + ε) η`,
`Ad(u) Y (l) = u(x) Y(l) u(x)⁻¹` at the initial site `x` of `l`. -/
theorem exists_norm_stepAverageDeriv_sub_frame_linearAverageC_le (L : ℕ) [NeZero L] :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (M : ℕ) [NeZero M]
      (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {a₀ ε : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀) →
      ∀ (u : (ι → ZMod (L * M)) → unitary A) (c : LatticeLink (ι → ZMod M) ι),
      (∀ t ∈ loopIndex L, ∀ k ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length,
        ‖((pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
          (torusBlockCenter L M c.site) ((blockLoopWord L c.dir t.2.1 t.2.2).take k) :
            unitary A) : A) - 1‖ ≤ ε) →
      (∀ k ≤ L, ‖((pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
          (torusBlockCenter L M c.site) ((List.replicate L (c.dir, true)).take k) :
            unitary A) : A) - 1‖ ≤ ε) →
      ∀ (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {η : ℝ}, (∀ l, ‖Y l‖ ≤ η) →
        ‖(stepAverageDeriv L M W Y c : A) - star (u (torusBlockCenter L M c.site) : A) *
          linearAverageC L M (fun l ↦ (frameConjInv (fun x ↦ (u x)⁻¹) Y l : A)) c *
            (u (torusBlockCenter L M c.site) : A)‖ ≤ C * (a₀ + ε) * η := by
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_norm_stepAverageDeriv_sub_linearAverageC_le
    (ι := ι) (A := A) L
  obtain ⟨r, hr, Harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set m : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hm
  refine ⟨C, min ρ₀ (r / (m + 1)), hC, lt_min hρ₀ (div_pos hr (by positivity)),
    fun M _ W a₀ ε ha₀ ha₀ρ hW u c hpre hstr Y η hY ↦ ?_⟩
  set y := torusBlockCenter L M c.site with hydef
  set W' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W with hW'def
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) Y with hY'def
  -- the transformed background and field
  have hW' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W' p : unitary A) : A) - 1‖ ≤ a₀ :=
    fun p ↦ by
      rw [hW'def, plaquetteHolonomy_gaugeTransform]
      have e₁ : (((u p.site * plaquetteHolonomy (Pi.single · 1) W p * (u p.site)⁻¹ :
          unitary A) : A) - 1) = unitaryConj (u p.site)
            (((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1) := by
        rw [unitaryConj_apply, ← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul,
          Unitary.coe_star, mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem (u p.site).2]
      rw [e₁, norm_unitaryConj_apply]
      exact hW p
  have hY' : ∀ l, ‖Y' l‖ ≤ η := fun l ↦ by
    have h : ‖((Y' l : selfAdjoint A) : A)‖ = ‖((Y l : selfAdjoint A) : A)‖ := by
      rw [hY'def, coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
    exact h.trans_le (hY l)
  have hYY : frameConjInv u Y' = Y := by
    funext l
    refine Subtype.ext ?_
    rw [coe_frameConjInv_apply, hY'def, coe_frameConjInv_apply, inv_inv]
    simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, ← mul_assoc,
      Unitary.star_mul_self_of_mem (u l.site).2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem (u l.site).2, mul_one]
  -- the comparison at `u · W`
  have hcmp := (H M W' c ha₀ (ha₀ρ.trans_le (min_le_left _ _)) fun t ht ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_sq ha₀ hW' _ _ ht).2 hpre hstr Y' hY'
  -- covariance
  have hdiff : DifferentiableAt ℝ (stepCoord L M W) 0 :=
    (analyticAt_stepCoord hr (fun hf h₀ ↦ Harg hf h₀) W fun z ν t ht ↦
      norm_pathHolonomy_blockLoopWord_sub_one_lt ha₀ hW (ha₀ρ.trans_le (min_le_right _ _)) z ν
        ht).differentiableAt
  have hdiff' : DifferentiableAt ℝ (stepCoord L M W') 0 :=
    (analyticAt_stepCoord hr (fun hf h₀ ↦ Harg hf h₀) W' fun z ν t ht ↦
      norm_pathHolonomy_blockLoopWord_sub_one_lt ha₀ hW' (ha₀ρ.trans_le (min_le_right _ _)) z ν
        ht).differentiableAt
  rw [coe_stepAverageDeriv_gaugeTransform u W c (differentiableAt_stepCoord_apply hdiff c)
    (differentiableAt_stepCoord_apply hdiff' c) Y', hYY] at hcmp
  -- conjugate back by `u(y)⋆`
  have hu : star (u y : A) * (u y : A) = 1 := Unitary.star_mul_self_of_mem (u y).2
  have e₂ : (stepAverageDeriv L M W Y c : A) - star (u y : A) *
      linearAverageC L M (fun l ↦ (Y' l : A)) c * (u y : A) =
      unitaryConj (u y)⁻¹ ((u y : A) * (stepAverageDeriv L M W Y c : A) * star (u y : A) -
        linearAverageC L M (fun l ↦ (Y' l : A)) c) := by
    rw [unitaryConj_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star, mul_sub, sub_mul]
    congr 1
    simp only [← mul_assoc, hu, one_mul]
    rw [mul_assoc, hu, mul_one]
  rw [e₂, norm_unitaryConj_apply]
  exact hcmp

end CovariantStep

end LatticeGauge
