/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockCoercive
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerFluctuationDecay

/-!
# The background curvature does not depend on the choice of block average

The carrier's `k`-step double-contour average `iterBlockAverage` (the linearisation at the flat
field of the averages of the carrier and of [CA]) and the straight-line average `iterLineAverage`
differ by a coarse gradient (`iterBlockAverage_eq_iterLineAverage_sub_gradient`). Both sets of
constraints admit the same curvatures: a gradient of a fine potential with prescribed values at the
iterated block centres, or with a prescribed site average, moves a field from one constraint set
to the other without changing its curl. Hence:

* `curl_eq_curl_lineLandauMinimizer_of_isMin` : **every minimiser of `‖curl x‖²` under the
  double-contour constraint `Q_W x = Q_W A₀` has the curvature of `H_k Q_k A₀`**, the
  straight-line minimiser of the straight-line average. Any gauge fixing of the double-contour
  minimiser is allowed: only its curvature enters.
* `exists_abs_curl_sub_le_of_isMin` : the local curvature bound
  (`exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le`) holds for the double-contour
  minimiser, with the same constants. It is the Abelian curvature input to [CA] Lemma 10.4
  `lem-coefficient-bounds` (II)–(iii) for the averages of the carrier, not the coefficient
  identity (iii) itself (see `GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerFluctuationDecay`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **A double-contour minimiser has the curvature of the straight-line minimiser**: if `y`
minimises `‖curl x‖²` on `{Q_W x = Q_W A₀}`, then `curl y = curl H_k Q_k A₀`. -/
theorem curl_eq_curl_lineLandauMinimizer_of_isMin (k : ℕ)
    (A₀ y : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ)
    (hy : iterBlockAverage L N k y = iterBlockAverage L N k A₀)
    (hmin : ∀ x, iterBlockAverage L N k x = iterBlockAverage L N k A₀ →
      ∑ p, curl (Pi.single · 1) y p ^ 2 ≤ ∑ p, curl (Pi.single · 1) x p ^ 2) :
    curl (Pi.single · 1) y =
      curl (Pi.single · 1) (lineLandauMinimizer L N k (iterLineAverage L N k A₀)) := by
  classical
  set z := lineLandauMinimizer L N k (iterLineAverage L N k A₀)
  set Φ := iterContourPotential (ι := ι) L N k
  have hz : iterLineAverage L N k z = iterLineAverage L N k A₀ :=
    iterLineAverage_lineLandauMinimizer k _
  -- `y` moved to the straight-line constraint
  obtain ⟨χ₁, hχ₁⟩ := iterSiteAverage_surjective (ι := ι) (L := L) (N := N) k (Φ A₀ - Φ y)
  set y' := y + gradient (Pi.single · 1) χ₁
  have hy' : iterLineAverage L N k y' = iterLineAverage L N k A₀ := by
    have e₁ := iterBlockAverage_eq_iterLineAverage_sub_gradient k y
    have e₂ := iterBlockAverage_eq_iterLineAverage_sub_gradient k A₀
    rw [map_add, iterLineAverage_gradient, hχ₁, map_sub]
    rw [hy, e₂] at e₁
    linear_combination e₁.symm
  have hcy' : curl (Pi.single · 1) y' = curl (Pi.single · 1) y := by
    rw [map_add, curl_gradient, add_zero]
  -- `z` moved to the double-contour constraint
  set g : (ι → ZMod N) → ℝ := Φ z - Φ A₀
  set χ₂ : (ι → ZMod (towerSize L N k)) → ℝ := extend (iterCentre L N k) g 0
  have hχ₂ : χ₂ ∘ iterCentre L N k = g := by
    funext c
    exact (iterCentre_injective k).extend_apply g 0 c
  have hz' : iterBlockAverage L N k (z + gradient (Pi.single · 1) χ₂) =
      iterBlockAverage L N k A₀ := by
    rw [map_add, iterBlockAverage_gradient, hχ₂, iterBlockAverage_eq_iterLineAverage_sub_gradient,
      iterBlockAverage_eq_iterLineAverage_sub_gradient, hz, map_sub]
    abel
  have hcz' : curl (Pi.single · 1) (z + gradient (Pi.single · 1) χ₂) = curl (Pi.single · 1) z := by
    rw [map_add, curl_gradient, add_zero]
  -- the two minimal energies agree
  have h₁ : ∑ p, curl (Pi.single · 1) z p ^ 2 ≤ ∑ p, curl (Pi.single · 1) y' p ^ 2 :=
    (isLeast_lineLandauMinimizer k _).2 ⟨y', hy', rfl⟩
  have h₂ := hmin _ hz'
  rw [hcz'] at h₂
  rw [hcy'] at h₁
  have hE : ∑ p, curl (Pi.single · 1) y' p ^ 2 = ∑ p, curl (Pi.single · 1) z p ^ 2 := by
    rw [hcy']
    exact le_antisymm h₂ h₁
  -- the midpoint
  have hmid : iterLineAverage L N k ((1 / 2 : ℝ) • (y' + z)) = iterLineAverage L N k A₀ := by
    rw [map_smul, map_add, hy', hz, ← two_smul ℝ (iterLineAverage L N k A₀), smul_smul]
    norm_num
  have hm := (isLeast_lineLandauMinimizer k (iterLineAverage L N k A₀)).2 ⟨_, hmid, rfl⟩
  dsimp only at hm
  have heq : curl (Pi.single · 1) y' = curl (Pi.single · 1) z := by
    refine Fintype.eq_of_sum_sq_le_sum_sq_midpoint hE (hm.trans_eq ?_)
    refine sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [← hcy', heq]

/-- **The local curvature of the double-contour background**: the bound of
`exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le` holds, with the same constants, for
every minimiser `y` of `‖curl x‖²` under the double-contour constraint `Q_W x = Q_W A₀`. -/
theorem exists_abs_curl_sub_le_of_isMin (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N]
      (A₀ y : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ), iterBlockAverage L N k y =
        iterBlockAverage L N k A₀ →
      (∀ x, iterBlockAverage L N k x = iterBlockAverage L N k A₀ →
        ∑ p, curl (Pi.single · 1) y p ^ 2 ≤ ∑ p, curl (Pi.single · 1) x p ^ 2) →
      ∀ (f : ι → ι → ℝ) (M D : ℝ) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι), 0 < D →
      (∀ q, torusDist q.site p.site < D → curl (Pi.single · 1) A₀ q = f q.dir1 q.dir2) →
      (∀ q, |curl (Pi.single · 1) A₀ q - f q.dir1 q.dir2| ≤ M) →
      |curl (Pi.single · 1) y p - f p.dir1 p.dir2| ≤
        M * ∑ m ∈ range k, K * Real.exp (-(β * D / (L : ℝ) ^ m)) := by
  obtain ⟨K, β, hK, hβ, h⟩ := exists_abs_curl_lineLandauMinimizer_iterLineAverage_sub_le
    (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ A₀ y hy hmin f M D p hD hloc hM ↦ ?_⟩
  rw [curl_eq_curl_lineLandauMinimizer_of_isMin k A₀ y hy hmin]
  exact h k N A₀ f M D p hD hloc hM

end LatticeGauge.Abelian
