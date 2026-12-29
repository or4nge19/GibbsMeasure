/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianLocalMixedHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixed

/-!
# The Schauder step with a Hölder source in the transported Hölder norm

The Hölder form of `MultiscaleGreenSchauderMixed`: for a site source `t` that is only Hölder with
exponent `β`, the second covariant differences of a Green function on `t` are Hölder at every
exponent `γ < β`, in the transported norm of CMP 99 (3.40), at the scale of the base point.

* `exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder_lift`: the local bound
  on every torus;
* `exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_two_le_layer`,
  `exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_holder`: its reading in the weighted
  spaces, for the words of length at most `ℓ(x)` from `x`;
* `exists_norm_pathHolonomy_torusDiffMatrix_covariantStep_sub_le_of_holder`: the Schauder step,
  `∇_μ ∇_ν G′ t` Hölder from the cell bounds of `G′` and `D G′`;
* `le_mul_mul_rpow_of_le`, `add_le_mul_mul_of_le_of_one_le`: the real algebra of the readings.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), (3.45), pp. 397–398.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- The reading of a local Hölder bound at the scale `ℓ / L` at the scale `ℓ`: if
`v ≤ C (L_p E S W) (r L_γ)` with `L_γ ≤ L`, `L_p L ≤ L_p'` and `E ≤ E'` (nonnegative data), then
`v ≤ (C + 2 C_V) (L_p' E' S W) r`. -/
theorem le_mul_mul_rpow_of_le {v C CV Lp Lp' Lγ L E E' S W r : ℝ} (hC : 0 ≤ C) (hCV : 0 ≤ CV)
    (hLγ : Lγ ≤ L) (hLp : Lp * L ≤ Lp') (hLp0 : 0 ≤ Lp) (hE : E ≤ E') (hE0 : 0 ≤ E)
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hr : 0 ≤ r) (hLγ0 : 0 ≤ Lγ)
    (h : v ≤ C * (Lp * E * S * W) * (r * Lγ)) : v ≤ (C + 2 * CV) * (Lp' * E' * S * W) * r := by
  have h1 : Lp * Lγ ≤ Lp' := (mul_le_mul_of_nonneg_left hLγ hLp0).trans hLp
  have h0 : 0 ≤ Lp * Lγ := mul_nonneg hLp0 hLγ0
  have h2 : Lp * Lγ * E * S * W ≤ Lp' * E' * S * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 hE hE0 (h0.trans h1)) hS) hW
  calc v ≤ _ := h
    _ = C * (Lp * Lγ * E * S * W) * r := by ring
    _ ≤ (C + 2 * CV) * (Lp' * E' * S * W) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h2
        (mul_nonneg (mul_nonneg (mul_nonneg h0 hE0) hS) hW) (by linarith)) hr

/-- The crude reading of a transported difference from the values at its two ends: if
`v₁ ≤ C_V (L_p E S W')`, `v₂ ≤ C_V (L_p E S W)`, `W' ≤ L_c E_c W` with `L_c, E_c ≥ 1`,
`1 ≤ L r`, `L_p L_c L ≤ L_p'` and `E E_c ≤ E'` (nonnegative data), then
`v₁ + v₂ ≤ (C + 2 C_V) (L_p' E' S W) r`. -/
theorem add_le_mul_mul_of_le_of_one_le {v₁ v₂ C CV Lp Lc Ec L E E' Lp' S W W' r : ℝ}
    (hC : 0 ≤ C) (hCV : 0 ≤ CV) (hLp0 : 0 ≤ Lp) (hE0 : 0 ≤ E) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hLc : 1 ≤ Lc) (hEc : 1 ≤ Ec)
    (hv₁ : v₁ ≤ CV * (Lp * E * S * W')) (hv₂ : v₂ ≤ CV * (Lp * E * S * W))
    (hW' : W' ≤ Lc * Ec * W) (hLr : 1 ≤ L * r) (hLp : Lp * Lc * L ≤ Lp') (hE : E * Ec ≤ E') :
    v₁ + v₂ ≤ (C + 2 * CV) * (Lp' * E' * S * W) * r := by
  have hLc0 : 0 ≤ Lc := by linarith
  have hEc0 : 0 ≤ Ec := by linarith
  have hP : 0 ≤ CV * (Lp * E * S) := mul_nonneg hCV (mul_nonneg (mul_nonneg hLp0 hE0) hS)
  have hWW : W ≤ Lc * Ec * W := le_mul_of_one_le_left hW (one_le_mul_of_one_le_of_one_le hLc hEc)
  have a1 : v₁ ≤ CV * (Lp * E * S) * (Lc * Ec * W) :=
    hv₁.trans ((by ring : CV * (Lp * E * S * W') = CV * (Lp * E * S) * W').trans_le
      (mul_le_mul_of_nonneg_left hW' hP))
  have a2 : v₂ ≤ CV * (Lp * E * S) * (Lc * Ec * W) :=
    hv₂.trans ((by ring : CV * (Lp * E * S * W) = CV * (Lp * E * S) * W).trans_le
      (mul_le_mul_of_nonneg_left hWW hP))
  have hY : 0 ≤ 2 * (CV * (Lp * E * S)) * (Lc * Ec * W) :=
    mul_nonneg (mul_nonneg zero_le_two hP) (mul_nonneg (mul_nonneg hLc0 hEc0) hW)
  have hLL : 0 ≤ Lp * Lc * L := mul_nonneg (mul_nonneg hLp0 hLc0) hL
  have hEE : 0 ≤ E * Ec := mul_nonneg hE0 hEc0
  have h4 : Lp * Lc * L * (E * Ec) * S * W ≤ Lp' * E' * S * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hLp hE hEE (hLL.trans hLp)) hS) hW
  have h5 : 0 ≤ Lp' * E' * S * W :=
    mul_nonneg (mul_nonneg (mul_nonneg (hLL.trans hLp) (hEE.trans hE)) hS) hW
  calc v₁ + v₂ ≤ 2 * (CV * (Lp * E * S)) * (Lc * Ec * W) := by linarith
    _ ≤ 2 * (CV * (Lp * E * S)) * (Lc * Ec * W) * (L * r) := le_mul_of_one_le_right hY hLr
    _ = 2 * CV * (Lp * Lc * L * (E * Ec) * S * W) * r := by ring
    _ ≤ 2 * CV * (Lp' * E' * S * W) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by linarith)) hr
    _ ≤ (C + 2 * CV) * (Lp' * E' * S * W) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h5) hr

section Holder

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

open Abelian in
/-- **The local transported Hölder bound with a Hölder site source, on every torus**: the bound of
`exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder` without its lower
bound on the side `n` of the torus, under the same premises. Proof: the periodic
cover `(ℤ/N)^ι → (ℤ/n)^ι` of `exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift`;
the transported difference is read at the image (`pathHolonomy_comp_map_apply_sub`). -/
theorem exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder_lift
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ α β : ℝ, 0 ≤ α → α < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν -
            (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (W T TH F : ℝ), 0 ≤ TH →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
        euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 →
        ‖euclideanField w y‖ ≤ W) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 →
        ‖euclideanField t y‖ ≤ T) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
        ‖f y‖ ≤ F) →
      (∀ y (q : List (ι × Bool)), torusDist x₀ y ≤ 4 * Fintype.card ι * m + 1 →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q) ≤
          4 * Fintype.card ι * m + 1 → (q.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤ TH * ((q.length : ℝ) / m) ^ β) →
      ∀ (μ : ι) (q : List (ι × Bool)), (q.length : ℝ) ≤ m →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x₀ q, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
          (x₀, μ)‖ ≤
        C * (W / m + T + TH + m * F) * ((q.length : ℝ) / m) ^ α := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder (κ := κ)
      (ι := ι)
  refine ⟨ε₀, hε₀, fun α β hα0 hαβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H₀ α β hα0 hαβ hβ1
  refine ⟨C, hC, fun n _ m hm x₀ U ε hε0 hε hU w t f ν W T TH F hTH heq hw ht hf hHt μ q hq ↦ ?_⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨N, hnN, hKN, hdvd⟩ : ∃ N : ℕ, n < N ∧
      2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 4 ≤ N ∧ n ∣ N := by
    generalize 2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 4 = K
    exact ⟨n * (K + 2), by nlinarith, by nlinarith, dvd_mul_right n _⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x₀', hx₀'⟩ := exists_torusReduce_eq hdvd x₀
  subst hx₀'
  have hd : ∀ y : ι → ZMod N,
      torusDist (torusReduce ι hdvd x₀') (torusReduce ι hdvd y) ≤ torusDist x₀' y :=
    fun y ↦ torusDist_torusReduce_le hdvd x₀' y
  have key : ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod N)
        (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) x₀' q : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True)
          (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) *ᵥ
            fun s ↦ w (torusReduce ι hdvd s.1, s.2))
          (pathEnd (Pi.single · 1 : ι → ι → ZMod N) x₀' q, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True)
          (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) *ᵥ
            fun s ↦ w (torusReduce ι hdvd s.1, s.2)) (x₀', μ)‖ =
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U (torusReduce ι hdvd x₀') q :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
          (pathEnd (Pi.single · 1 : ι → ι → ZMod n) (torusReduce ι hdvd x₀') q, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
          (torusReduce ι hdvd x₀', μ)‖ := by
    rw [euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
        (fun μ ↦ torusReduce_single hdvd μ) U w _ μ,
      euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
        (fun μ ↦ torusReduce_single hdvd μ) U w x₀' μ]
    exact congrArg norm (pathHolonomy_comp_map_apply_sub (e := (Pi.single · 1 : ι → ι → ZMod n))
      (e' := (Pi.single · 1 : ι → ι → ZMod N)) (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U
      (fun y ↦ euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
        (y, μ)) x₀' q)
  rw [← key]
  refine H N m hm hKN x₀' (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) ε hε0 hε ?_
    (fun s ↦ w (torusReduce ι hdvd s.1, s.2)) (fun s ↦ t (torusReduce ι hdvd s.1, s.2))
    (fun y ↦ f (torusReduce ι hdvd y)) ν W T TH F hTH ?_ ?_ ?_ ?_ ?_ μ q hq
  · intro p hp
    rw [plaquetteHolonomy_comp_map (torusReduce ι hdvd) (fun μ ↦ torusReduce_single hdvd μ) U p]
    refine hU _ ?_
    have hc := inCornerBox_torusReduce hdvd hp
    have e : torusReduce ι hdvd
        (fun ν ↦ x₀' ν - (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) :
          ZMod N)) =
        fun ν ↦ torusReduce ι hdvd x₀' ν -
          (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n) := by
      funext ν
      rw [torusReduce_apply, map_sub, map_natCast, ← torusReduce_apply]
    rwa [e] at hc
  · intro y hy
    rw [covariantLaplacian_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U w, euclideanField_comp (torusReduce ι hdvd) _ y,
      euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U t y ν]
    exact heq _ ((hd y).trans hy)
  · intro y hy
    change ‖euclideanField w (torusReduce ι hdvd y)‖ ≤ W
    exact hw _ ((hd y).trans hy)
  · intro y hy
    change ‖euclideanField t (torusReduce ι hdvd y)‖ ≤ T
    exact ht _ ((hd y).trans hy)
  · exact fun y hy ↦ hf _ ((hd y).trans hy)
  · intro y q hy hq hql
    have h1 : torusReduce ι hdvd (pathEnd (Pi.single · 1 : ι → ι → ZMod N) y q) =
        pathEnd (Pi.single · 1 : ι → ι → ZMod n) (torusReduce ι hdvd y) q := by
      rw [map_pathEnd, show (⇑(torusReduce ι hdvd) ∘ (Pi.single · 1 : ι → ι → ZMod N)) =
        (Pi.single · 1 : ι → ι → ZMod n) from funext fun μ ↦ torusReduce_single hdvd μ]
    have hq' : torusDist (torusReduce ι hdvd x₀')
        (pathEnd (Pi.single · 1 : ι → ι → ZMod n) (torusReduce ι hdvd y) q) ≤
          4 * Fintype.card ι * m + 1 := by
      rw [← h1]
      exact (hd _).trans hq
    exact (congrArg norm (pathHolonomy_comp_map_apply_sub (e := (Pi.single · 1 : ι → ι → ZMod n))
      (e' := (Pi.single · 1 : ι → ι → ZMod N)) (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U (euclideanField t) y q)).trans_le
      (hHt _ q ((hd y).trans hy) hq' hql)

/-- **The local transported Hölder bound in the weighted spaces, at layer at least `2`**: there are
`ε₀ > 0` and, for all `0 ≤ γ < β < 1`, a constant `C` (from `d`, `κ`, `γ`, `β`) such that under
the hypotheses of `exists_norm_covariantDiff_le_zpow_of_holder_of_two_le_layer` (with its `β` the
Hölder exponent of `t`), at every site `x` of layer at least `2` and for every word `q` from `x`
with `|q| L ≤ ℓ(x)`, `‖T_q (D w)(x_q, μ) - (D w)(x, μ)‖` is at most the bound of that theorem
times `(|q| L / ℓ(x))^γ`. Proof: the local bound on every torus at the scale `ℓ(x) / L`. -/
theorem exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_two_le_layer
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ γ β : ℝ, 0 ≤ γ → γ < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (L k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ), IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α : ℝ), 0 ≤ α → α ≤ ε₀ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι, pl.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale L k Ω pl.site ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (p : ℤ) (lam : ℝ)
        (c₀ : ι → ZMod n) (Aw A A₁ Af : ℝ), 0 ≤ lam → 0 ≤ Aw → 0 ≤ A → 0 ≤ A₁ → 0 ≤ Af →
      (∀ y, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, ‖euclideanField w y‖ ≤ Aw * layerScale L k Ω y ^ (p + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖f y‖ ≤ Af * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod n) (μ : ι), 2 ≤ layer k Ω x →
      ∀ q : List (ι × Bool), (q.length : ℝ) * L ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x q, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
          (x, μ)‖ ≤
        C * ((L : ℝ) ^ (p.natAbs + 2) * Real.exp (lam *
            ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
              L)) * (Aw + A + A₁ + Af) *
          (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)))) *
          ((q.length : ℝ) * L / layerScale L k Ω x) ^ γ := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder_lift
      (κ := κ) (ι := ι)
  refine ⟨ε₀, hε₀, fun γ β hγ0 hγβ hβ1 ↦ ?_⟩
  have hβ0 : 0 < β := lt_of_le_of_lt hγ0 hγβ
  obtain ⟨C, hC, H⟩ := H₀ γ β hγ0 hγβ hβ1
  refine ⟨C, hC, fun n _ L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU w t f ν p lam c₀ Aw A A₁ Af hlam
    hAw hA hA₁ hAf heq hw ht hf hH x μ hx q hq ↦ ?_⟩
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hr₀ : (0 : ℝ) ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) := by positivity
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = L ^ (layer k Ω x - 1) := ⟨_, rfl⟩
  have hm : 1 ≤ m := by
    rw [hm_def]
    exact Nat.one_le_pow _ _ hL1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmL : (m : ℝ) * L = layerScale L k Ω x := by
    rw [hm_def, layerScale, Nat.cast_pow, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ layer k Ω x)]
  have hℓ0 : 0 < layerScale L k Ω x := layerScale_pos hL1 x
  have hℓ1 : 1 ≤ layerScale L k Ω x := one_le_layerScale hL1 x
  have hmℓ : (m : ℝ) ≤ layerScale L k Ω x := by
    rw [← hmL]
    exact le_mul_of_one_le_right hm0.le hL1'
  have hball : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 →
      torusDist x y ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
          layerScale L k Ω x := by
    intro y hy
    have hd2 : (1 : ℝ) ≤ Fintype.card ι * Fintype.card ι := one_le_mul_of_one_le_of_one_le hd1 hd1
    have hd3 : (1 : ℝ) ≤ Fintype.card ι * (Fintype.card ι * Fintype.card ι) :=
      one_le_mul_of_one_le_of_one_le hd1 hd2
    have h1 := mul_le_mul_of_nonneg_left hmℓ
      (by positivity : (0 : ℝ) ≤ Fintype.card ι * (4 * Fintype.card ι + 3) + 1)
    have h2 : (Fintype.card ι : ℝ) * (4 * Fintype.card ι + 3) + 3 ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) := by
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hℓ0.le
    linarith
  have hK : (Fintype.card ι : ℝ) *
      (3 * (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ℝ) + 2) ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
        layerScale L k Ω x := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hmℓ (by positivity :
      (0 : ℝ) ≤ 3 * Fintype.card ι * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6))
    have h2 := mul_le_mul_of_nonneg_left hℓ1 (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
    linarith
  have hplaq : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      pl.InCornerBox (fun ν' ↦ x ν' -
          (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n))
        (2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        α / m ^ 2 := by
    intro pl hpl
    refine (norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer hL1 hgeom.nested
      hsep hr₀ hϱ hx hK hα0 hU hpl).trans_eq ?_
    rw [div_eq_div_iff (pow_pos hℓ0 2).ne' (pow_pos hm0 2).ne', ← hmL]
    ring
  have h4m : 4 * (Fintype.card ι : ℝ) * m + 1 ≤
      (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 := by
    have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
      (by linarith : (0 : ℝ) ≤ 4 * Fintype.card ι - 1)) hm0.le
    linarith
  have hmy : ∀ y, torusDist x y ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
        layerScale L k Ω x → (m : ℝ) ≤ layerScale L k Ω y := by
    intro y hy
    have h := (local_layers_radius hL1 hgeom.nested hsep hr₀ hϱ hy).1
    have h2 : layerScale L k Ω x ≤ L * layerScale L k Ω y :=
      layerScale_le_mul (x := y) (y := x) hL1 (by omega)
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < L)
    rw [hmL, mul_comm (layerScale L k Ω y)]
    exact h2
  have hwb := fun y
      (hy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1) ↦
    norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ (p + 1) hlam c₀ hAw hw
      (hball y (by linarith))
  have htb := fun y
      (hy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2) ↦
    norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ p hlam c₀ hA ht (hball y hy)
  have hfb := fun y
      (hy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m) ↦
    norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ (p - 1) hlam c₀ hAf hf
      (hball y (by linarith))
  have hHb := fun y (q : List (ι × Bool)) (hy : torusDist x y ≤ 4 * Fintype.card ι * m + 1)
      (_ : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q) ≤
        4 * Fintype.card ι * m + 1) (hq : (q.length : ℝ) ≤ m) ↦
    (hH y q (hq.trans (hmy y (hball y (hy.trans h4m))))).trans
      (mul_layerScale_zpow_mul_div_rpow_mul_exp_le_of_torusDist_le hgeom hsep hr₀ hϱ p hlam c₀
        x y (hball y (hy.trans h4m)) hA₁ (Nat.cast_nonneg _) hβ0.le hm0
        (hmy y (hball y (hy.trans h4m))))
  have hL0 : (0 : ℝ) < L := by linarith
  have hqm : (q.length : ℝ) ≤ m := le_of_mul_le_mul_right (hq.trans_eq hmL.symm) hL0
  have e : (q.length : ℝ) / m = (q.length : ℝ) * L / layerScale L k Ω x := by
    rw [← hmL, mul_div_mul_right _ _ hL0.ne']
  refine (H n m hm x U α hα0 hα hplaq w t f ν _ _ _ _ ?_ (fun y _ ↦ heq y) hwb htb hfb hHb
    μ q hqm).trans ?_
  · have := zpow_pos hℓ0 p
    positivity
  · rw [e]
    exact mul_le_mul_of_nonneg_right (localMixedBound_zpow_le hC hm0 hL1' hmL
      (Real.exp_pos _).le (Real.exp_pos _).le hAw hA hA₁ hAf p) (by positivity)

/-- **The local transported Hölder bound in the weighted spaces**: there are `ε₀ > 0` and, for all
`0 ≤ γ < β < 1`, a constant `C` (from `d`, `κ`, `γ`, `β`) such that under the hypotheses of
`exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder` (with its `β` the Hölder
exponent of `t`), at every site `x` and for every word `q` from `x` of length at most `ℓ(x)`,
`‖T_q (D w)(x_q, μ) - (D w)(x, μ)‖ ≤
C L^{2|p|+3} e^{λ (r₀ + 1) L} (A_w + A + A₁ + A_f) ℓ(x)^p e^{-λ D(x, c₀)} (|q| / ℓ(x))^γ`.
Proof: `exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_two_le_layer` when `x` has layer at
least `2` and `|q| L ≤ ℓ(x)` (`le_mul_mul_rpow_of_le`); otherwise `|q| / ℓ(x) ≥ 1 / L` and the
values at both ends (`exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder`, read at
`x` by `layerScale_zpow_mul_exp_le_of_torusDist_le`) give the bound
(`add_le_mul_mul_of_le_of_one_le`). -/
theorem exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_holder [Nonempty ι] :
    ∃ ε₀ > 0, ∀ γ β : ℝ, 0 ≤ γ → γ < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (L k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ), IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α : ℝ), 0 ≤ α → α ≤ ε₀ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι, pl.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale L k Ω pl.site ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (p : ℤ) (lam : ℝ)
        (c₀ : ι → ZMod n) (Aw A A₁ Af : ℝ), 0 ≤ lam → 0 ≤ Aw → 0 ≤ A → 0 ≤ A₁ → 0 ≤ Af →
      (∀ y, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, ‖euclideanField w y‖ ≤ Aw * layerScale L k Ω y ^ (p + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖f y‖ ≤ Af * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod n) (μ : ι) (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x q, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
          (x, μ)‖ ≤
        C * ((L : ℝ) ^ (2 * p.natAbs + 3) * Real.exp (lam *
            (((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) +
              1) * L)) * (Aw + A + A₁ + Af) *
          (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)))) *
          ((q.length : ℝ) / layerScale L k Ω x) ^ γ := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_two_le_layer (κ := κ) (ι := ι)
  obtain ⟨εV, hεV, HV₀⟩ :=
    exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder (κ := κ) (ι := ι)
  refine ⟨min ε₀ εV, lt_min hε₀ hεV, fun γ β hγ0 hγβ hβ1 ↦ ?_⟩
  have hβ0 : 0 < β := lt_of_le_of_lt hγ0 hγβ
  obtain ⟨C, hC, H⟩ := H₀ γ β hγ0 hγβ hβ1
  obtain ⟨CV, hCV, HV⟩ := HV₀ β hβ0 hβ1
  refine ⟨C + 2 * CV, by positivity, fun n _ L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU w t f ν p lam c₀
    Aw A A₁ Af hlam hAw hA hA₁ hAf heq hw ht hf hH x μ q hq ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have h0 : (0 : ℝ) ≤ Fintype.card ι * (4 * Fintype.card ι + 3) := by positivity
  have hr1 : (1 : ℝ) ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) :=
    one_le_mul_of_one_le_of_one_le hd1 (by linarith)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hℓ0 := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hS : 0 ≤ Aw + A + A₁ + Af := by positivity
  have hr0 : 0 ≤ ((q.length : ℝ) / layerScale L k Ω x) ^ γ := by positivity
  have hEle : Real.exp (lam *
      ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) * L)) ≤
      Real.exp (lam *
        (((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) +
          1) * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) hL0.le) hlam)
  by_cases hc : 2 ≤ layer k Ω x ∧ (q.length : ℝ) * L ≤ layerScale L k Ω x
  · have h := H n L k Ω ϱ hgeom hϱ hsep U α hα0 (hα.trans (min_le_left _ _)) hU w t f ν p lam c₀
      Aw A A₁ Af hlam hAw hA hA₁ hAf heq hw ht hf hH x μ hc.1 q hc.2
    have e : ((q.length : ℝ) * L / layerScale L k Ω x) ^ γ =
        ((q.length : ℝ) / layerScale L k Ω x) ^ γ * (L : ℝ) ^ γ := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) hL0.le]
    rw [e] at h
    exact le_mul_mul_rpow_of_le hC hCV
      ((Real.rpow_le_rpow_of_exponent_le hL1' (by linarith : γ ≤ 1)).trans_eq (Real.rpow_one _))
      ((pow_succ (L : ℝ) (p.natAbs + 2)).symm.trans_le (pow_le_pow_right₀ hL1' (by omega)))
      (by positivity) hEle (Real.exp_pos _).le hS (by positivity) hr0 (by positivity) h
  · rcases Nat.eq_zero_or_pos q.length with hq0 | hq0
    · obtain rfl : q = [] := List.eq_nil_of_length_eq_zero hq0
      rw [pathHolonomy_nil, pathEnd_nil, OneMemClass.coe_one, one_apply_eq_self, sub_self,
        norm_zero]
      positivity
    · have hqℓ : 1 / (L : ℝ) ≤ (q.length : ℝ) / layerScale L k Ω x := by
        rw [div_le_div_iff₀ hL0 hℓ0, one_mul]
        by_cases h2 : 2 ≤ layer k Ω x
        · exact (not_le.1 fun h ↦ hc ⟨h2, h⟩).le
        · have hℓL : layerScale L k Ω x ≤ L := by
            unfold layerScale
            exact (pow_le_pow_right₀ hL1' (by omega)).trans_eq (pow_one _)
          exact hℓL.trans (le_mul_of_one_le_left hL0.le (by exact_mod_cast hq0))
      have h1L : 1 / (L : ℝ) ≤ (1 / (L : ℝ)) ^ γ := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / L)
          (div_le_one_of_le₀ hL1' hL0.le) (by linarith : γ ≤ 1)
        rwa [Real.rpow_one] at h
      have hLr : 1 ≤ (L : ℝ) * ((q.length : ℝ) / layerScale L k Ω x) ^ γ := by
        have h := mul_le_mul_of_nonneg_left
          (h1L.trans (Real.rpow_le_rpow (by positivity) hqℓ hγ0)) hL0.le
        rwa [mul_one_div_cancel hL0.ne'] at h
      have hx' : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x q) ≤
          1 * layerScale L k Ω x := by
        rw [one_mul, torusDist_comm]
        exact (torusDist_pathEnd_le x q).trans hq
      have hϱ1 : 2 * 1 * (L : ℝ) ≤ ϱ :=
        (mul_le_mul_of_nonneg_right (by linarith) hL0.le).trans hϱ
      have hcmp := layerScale_zpow_mul_exp_le_of_torusDist_le hgeom hsep zero_le_one hϱ1 p hlam c₀
        x _ hx'
      have hE : Real.exp (lam *
          ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) * L)) *
          Real.exp (lam * (1 * L)) ≤ Real.exp (lam *
            (((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) +
              1) * L)) := by
        rw [← Real.exp_add]
        exact le_of_eq (congrArg Real.exp (by ring))
      have hv1 := HV n L k Ω ϱ hgeom hϱ hsep U α hα0 (hα.trans (min_le_right _ _)) hU w t f ν p
        lam c₀ Aw A A₁ Af hlam hAw hA hA₁ hAf heq hw ht hf hH
        (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x q) μ
      have hv2 := HV n L k Ω ϱ hgeom hϱ hsep U α hα0 (hα.trans (min_le_right _ _)) hU w t f ν p
        lam c₀ Aw A A₁ Af hlam hAw hA hA₁ hAf heq hw ht hf hH x μ
      refine ((norm_sub_le _ _).trans (add_le_add (Unitary.norm_map _ _).le le_rfl)).trans ?_
      exact add_le_mul_mul_of_le_of_one_le hC hCV (by positivity) (Real.exp_pos _).le hS
        (by positivity) hL0.le hr0 (one_le_pow₀ hL1') (Real.one_le_exp (by positivity)) hv1 hv2
        hcmp hLr (le_of_eq (by ring)) hE

/-- **The Schauder step for a Hölder source in the transported Hölder norm**: there are `ε₀ > 0`
and, for all `0 ≤ γ < β < 1`, a constant `C` such that under the hypotheses of
`exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder` (with its `β` the Hölder exponent
of `t`), the transported differences of `∇_μ ∇_ν G′ t` along the words `q` of length at most
`ℓ(x)` from `x` are at most its bound, with `L^{2|p|+3} e^{λ (r₀ + 1) L}` in place of
`L^{|p|+2} e^{λ r₀ L}`, times `(|q| / ℓ(x))^γ`. No norm of `∇ t` is read. Proof: as that theorem,
with `exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_holder`. -/
theorem exists_norm_pathHolonomy_torusDiffMatrix_covariantStep_sub_le_of_holder
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ γ β : ℝ, 0 ≤ γ → γ < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (L k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ), IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α : ℝ), 0 ≤ α → α ≤ ε₀ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ α / layerScale L k Ω l.site ^ 3) →
      ∀ (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (B₁ δ' : ℝ), 0 ≤ B₁ →
      (∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
        (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
        (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ x : ι → ZMod n,
        ‖euclideanField (G' *ᵥ g) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀) →
      (∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
        (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
        (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
        ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ g)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
      (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (t : (ι → ZMod n) × κ → ℂ) (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ (G' *ᵥ t) = t →
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι) (q : List (ι × Bool)),
      (q.length : ℝ) ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (euclideanField (torusDiffMatrix U *ᵥ
            (covariantStep (Pi.single · 1) U ν *ᵥ (G' *ᵥ t)))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x q, μ)) -
        euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ (G' *ᵥ t)))
          (x, μ)‖ ≤
        C * ((L : ℝ) ^ (2 * p.natAbs + 3) * Real.exp (lam *
            (((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) +
              1) * L)) *
          (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L b * A + A + A₁ +
            ((α + 2 * Fintype.card ι * α ^ 2 * (L : ℝ) ^ 4) *
                ((L : ℝ) ^ (p + 2).natAbs *
                  Real.exp ((p + 2).natAbs * (Real.log L / (ϱ - 1)) + lam)) *
                (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
                  layerSumConst (Fintype.card ι) L b * A) +
              Fintype.card ι * α * (L : ℝ) ^ 2 *
                ((L : ℝ) ^ (p + 1).natAbs *
                    Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam) +
                  ((L : ℝ) ^ (p + 1).natAbs *
                    Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam)) ^ 2) *
                (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
                  layerSumConst (Fintype.card ι) L b * A))) *
          (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)))) *
          ((q.length : ℝ) / layerScale L k Ω x) ^ γ := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_holder (κ := κ) (ι := ι)
  refine ⟨ε₀, hε₀, fun γ β hγ0 hγβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H₀ γ β hγ0 hγβ hβ1
  refine ⟨C, hC, fun n _ L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU hdiv G' B₁ δ' hB₁ hG hD p lam b
    hlam hb hrate hsum c₀ t A A₁ hA hA₁ ht hH hΔ ν x μ q hq ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hϱ1 : 1 < ϱ := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι * (4 * Fintype.card ι + 3) := by positivity
    have h1 : (1 : ℝ) ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) :=
      one_le_mul_of_one_le_of_one_le hd1 (by linarith)
    have h2 := mul_le_mul h1 hL1' zero_le_one (by linarith)
    linarith
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hbr : ∀ (v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) (μ' : ι),
      euclideanField (torusDiffMatrix U *ᵥ v) (y, μ') =
        euclideanField (covariantStep (Pi.single · 1) U μ' *ᵥ v) y := fun v y μ' ↦
    (euclideanField_torusDiffMatrix_mulVec U v y μ').trans
      (euclideanField_covariantStep_mulVec (Pi.single · 1) U μ' v y).symm
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀ := fun c hc g m₀ hgc hgm z ↦ by
    have h := hG c hc g m₀ hgc hgm z
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
          G'.mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m₀ := fun c hc g m₀ hgc hgm l ↦ by
    have h := hD c hc g m₀ hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hCA : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * A := by positivity
  have hv : ∀ y, ‖euclideanField (G' *ᵥ t) y‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ (p + 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)) := fun y ↦ by
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
      (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) (fun z ↦ z) hB₁ hTv p hlam hb
      hrate hsum c₀ t hA ht y
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hdv : ∀ y μ', ‖euclideanField (covariantStep (Pi.single · 1) U μ' *ᵥ (G' *ᵥ t)) y‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ (p + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)) := fun y μ' ↦ by
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
      (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        G'.mulVecLin) Prod.fst hB₁ hTd p hlam hb hrate hsum c₀ t hA ht (y, μ')
    rw [← hbr]
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hcomm := fun y ↦ norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette hgeom
    hϱ1 hsep hα0 hU hdiv p hlam c₀ _ hCA hCA hv hdv ν y
  refine H n L k Ω ϱ hgeom hϱ hsep U α hα0 hα (fun pl _ ↦ hU pl) _ t _ ν p lam c₀ _ A A₁ _ hlam
    hCA hA hA₁ ?_ (fun y ↦ euclideanField_covariantLaplacian_covariantStep_mulVec_eq U ν
      (G' *ᵥ t) t hΔ y) (fun y ↦ hdv y ν) ht hcomm hH x μ q hq
  positivity

end Holder

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_rpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_mul_rpow_of_le

/-- info:
'LatticeGauge.Multiscale.add_le_mul_mul_of_le_of_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_le_mul_mul_of_le_of_one_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_of_laplacian_eq_holder_lift

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_two_le_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_two_le_layer

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le_zpow_of_holder

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_torusDiffMatrix_covariantStep_sub_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_torusDiffMatrix_covariantStep_sub_le_of_holder
