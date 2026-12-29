/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartLocalBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCornerParametrix

/-!
# The remainder of the parametrix of `Q'G'²Q'*` at the cubes of the print: bounds

T. Bałaban, CMP 99 (1985), 389, (3.95)–(3.96), p. 411, at the family `𝒟` of p. 408 with the
corrected cutoffs `coverCutoff` and the corrected localisation `Ω_n ∩ B_n`
(`MultiscaleCornerParametrix`). The bounds are in the weight
`w_t(x, y) = s(y) / s(x) · e^{t ρ(x, y)}` on the corners, `s = ℓ^{(d+4)/2}` and `ρ` the layer
distance: it is submultiplicative, `K = Q'G'²Q'*` has entries `O(s(x) s(z) e^{-r ρ})` and
`C_□` has entries `O(s(z)⁻¹ s(y)⁻¹ e^{-b ρ})`, so that the three sums of (3.95) are operators of
order `0` in it.

* `pow_mul_le_layerDist_of_layer_le`: the layer distance between a site within `R₁` of `c` in every
  direction and a site at distance at least `R₂` from `c` in some direction is at least
  `L^{-J} (R₂ - 1 - R₁)` when every site within `R₂` of `c` has layer at most `J` (the
  lower-bound principle for a saturated distance to `c`);
* `IsDomainSequence.sub_one_div_le_layerDist_of_coverCutoff_ne_zero`: the cutoff of a cube
  `□ ∈ 𝒟_j` and the complement of `□̃ = c + [-2ML^j, 2ML^j)^ι` are at layer distance at least
  `(M - 1) / L` (CMP 99, p. 411: at least `M L^j η`, the layers being at most `j + 1` on `□̃`);
* `exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette`: the entries of `Q'G'²Q'*` with
  the gauge average kernels decay, `‖(Q'G'²Q'*)(i, j)‖ ≤ c s(i) s(j) e^{-r ρ(i, j)}`, uniformly
  under the plaquette class, for every union of cells `S`;
* `exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le`: **the separation sum of
  (3.95)** is at most `c e^{-r (M - 1) / L}` in the weight `w_t`, `0 ≤ t ≤ t₀`, under the
  hypotheses of Theorem 3.9 (the plaquette class in the place of (3.35));
* `exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le`: the same bound for the
  majorant `∑_□ |(1 - □̃) Q'G'²Q'* h_□ C_□ h_□|` (entrywise norms), read by a walk expansion;
* `exists_abs_coverCutoff_sub_le_mul_layerDist`: the cutoffs are `C₁ L² / M`-Lipschitz in the
  layer distance;
* `exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le`: **the commutator sum of (3.95)**,
  taken on the local coarse lattices, is at most `c L² / M` in the weight `w_t`, under the same
  hypotheses; `exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le`: the same
  bound for its majorant (entrywise norms);
* `exists_nonconstant_weightedRowNorm_sum_one_sub_and_lie_le`: both bounds at a depth-`1` witness
  with `Ω₁` proper, a non-constant field and a non-constant cutoff;
* `sqrt_sum_cell_norm_inv_mulVec_sq_le`: the `L²` norm on one cell of `G'` applied to a field
  supported in `F` decays in the distance from the cell to `F` (for the change of domain);
* `exists_ringInverse_mul_coverBump_sq_sub_eq`: one piece of the parametrix of `G'` at a cube under
  the bump `χ` of radius `6 M L^j`, `Δ⁻¹ χ² - χ Gₑ χ = Δ⁻¹ ⁅χ, Δ⁆ Gₑ χ` with the local inverse
  `Gₑ` of the localized sequence (the first step of the change of domain (3.97)).

The change-of-domain sum `∑ □̃ Q'(G'² - G'²_□)Q'* h_□ C_□ h_□` of (3.95) with the global `G'`
(which the print estimates through (3.97), CMP 99, p. 412) is
`exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le`, `‖R‖ < 1` with the series (3.96)
at the model is `exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`, and the terms of
(3.96) and the inverse in the weight `w_t` are `exists_weightedRowNorm_ringInverse_cornerGreenSq_le`
(`MultiscaleCornerParametrixSquare`). Not done here or there: the difference (3.97) of the
localized propagators `G'_{□,0}` and `G'_□`; the strength of (3.48) for the series (3.96) (the
weight `w_t` is weaker); the walk form (3.98)–(3.99) with localized factors (its weaker form over
all walks of cubes with the global `G'` is `exists_isUnit_and_hasSum_walkProd_cornerGreenSq`).
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

section Potential

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- **The layer distance across a box with bounded layers** (the lower-bound principle
`SimpleGraph.Reachable.sub_le_weightedDist` for `L^{-J} min (R₂ - 1 - R₁, (d_∞(·, c) - R₁)₊)`):
if every site within `R₂` of `c` in every direction has layer at most `J`, `y` is within `R₁` of
`c` in every direction and `x` is at distance at least `R₂` from `c` in some direction, then
`L^{-J} (R₂ - 1 - R₁) ≤ ρ(y, x)`. -/
theorem pow_mul_le_layerDist_of_layer_le {L : ℕ} (hL : 1 ≤ L) {k J : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {c y x : ι → ZMod n} {R₁ R₂ : ℕ}
    (hlay : ∀ v : ι → ZMod n, (∀ μ, circleDist (v μ - c μ) ≤ R₂) → layer k Ω v ≤ J)
    (hy : ∀ μ, circleDist (y μ - c μ) ≤ R₁) (hx : ∃ μ, R₂ ≤ circleDist (x μ - c μ)) :
    (L : ℝ)⁻¹ ^ J * ((R₂ - 1 - R₁ : ℕ) : ℝ) ≤
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        y x := by
  obtain ⟨sd, hsd⟩ : ∃ sd : (ι → ZMod n) → ℕ,
      sd = fun v ↦ univ.sup fun μ ↦ circleDist (v μ - c μ) := ⟨_, rfl⟩
  have hsd_le : ∀ v μ, circleDist (v μ - c μ) ≤ sd v := fun v μ ↦ by
    rw [hsd]
    exact Finset.le_sup (f := fun μ ↦ circleDist (v μ - c μ)) (mem_univ μ)
  have hsd_ge : ∀ v (R : ℕ), (∀ μ, circleDist (v μ - c μ) ≤ R) → sd v ≤ R := fun v R h ↦ by
    rw [hsd]
    exact Finset.sup_le fun μ _ ↦ h μ
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLi0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have hLi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLR
  have hadj : ∀ u v, (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).Adj u v →
      sd v ≤ sd u + 1 := fun u v huv ↦ by
    rw [addCayley_adj'] at huv
    obtain ⟨-, g, ⟨ν, rfl⟩, hg⟩ := huv
    refine hsd_ge v _ fun μ ↦ ?_
    have hstep : circleDist (v μ - u μ) ≤ 1 := by
      rcases hg with h | h
      · rw [← h, Pi.add_apply, add_sub_cancel_left]
        exact circleDist_single_apply_le ν μ
      · rw [h, Pi.add_apply, sub_add_cancel_left, circleDist_neg]
        exact circleDist_single_apply_le ν μ
    calc circleDist (v μ - c μ) ≤ circleDist (v μ - u μ) + circleDist (u μ - c μ) :=
          circleDist_sub_le _ _ _
      _ ≤ 1 + sd u := add_le_add hstep (hsd_le u μ)
      _ = sd u + 1 := add_comm _ _
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod n) → ℕ, g = fun v ↦ min (R₂ - 1 - R₁) (sd v - R₁) :=
    ⟨_, rfl⟩
  have hedge : ∀ u v, (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).Adj u v →
      (L : ℝ)⁻¹ ^ J * (g v : ℝ) - (L : ℝ)⁻¹ ^ J * (g u : ℝ) ≤ layerCost (L : ℝ) k Ω u v := by
    intro u v huv
    have h1 := hadj u v huv
    have hc0 : 0 ≤ layerCost (L : ℝ) k Ω u v := layerCost_nonneg (by linarith) u v
    have hp0 : 0 ≤ (L : ℝ)⁻¹ ^ J := pow_nonneg hLi0 J
    by_cases hgv : g v ≤ g u
    · have h2 : (g v : ℝ) ≤ g u := by exact_mod_cast hgv
      nlinarith
    push Not at hgv
    have hgv1 : g v ≤ g u + 1 := by simp only [hg] at hgv ⊢; omega
    have hsu : sd u + 1 < R₂ := by simp only [hg] at hgv; omega
    have hlu : layer k Ω u ≤ J := hlay u fun μ ↦ (hsd_le u μ).trans (by omega)
    have hlv : layer k Ω v ≤ J := hlay v fun μ ↦ (hsd_le v μ).trans (by omega)
    have hcost : (L : ℝ)⁻¹ ^ J ≤ layerCost (L : ℝ) k Ω u v :=
      pow_le_pow_of_le_one hLi0 hLi1 (max_le hlu hlv)
    have h3 : (g v : ℝ) ≤ g u + 1 := by exact_mod_cast hgv1
    calc (L : ℝ)⁻¹ ^ J * (g v : ℝ) - (L : ℝ)⁻¹ ^ J * (g u : ℝ)
        = (L : ℝ)⁻¹ ^ J * ((g v : ℝ) - g u) := by ring
      _ ≤ (L : ℝ)⁻¹ ^ J * 1 := mul_le_mul_of_nonneg_left (by linarith) hp0
      _ ≤ layerCost (L : ℝ) k Ω u v := by rw [mul_one]; exact hcost
  have hreach : (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).Reachable y x :=
    (torus_connected (ι := ι) (n := n)).preconnected y x
  have key := hreach.sub_le_weightedDist (F := fun v ↦ (L : ℝ)⁻¹ ^ J * (g v : ℝ)) hedge
  have hgy : g y = 0 := by
    have := hsd_ge y R₁ hy
    simp only [hg]
    omega
  have hgx : g x = R₂ - 1 - R₁ := by
    obtain ⟨μ, hμ⟩ := hx
    have := (hsd_le x μ)
    simp only [hg]
    omega
  simp only [hgy, hgx, Nat.cast_zero, mul_zero, sub_zero] at key
  exact key

end Potential

section Separation

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The cutoff of a cube of `𝒟` and the complement of `□̃` are far apart in the layer
distance** (CMP 99 (1985), 389, p. 411: the characteristic function `1 - □̃` and `h_□` restrict
a kernel to points separated at least by `M L^j η`): for a domain sequence with `Ω₀` the torus,
`13 |ι| M L < ϱ`, a cube `c ∈ 𝒟_j`, a site `z` where its cutoff is nonzero and a site `x`
outside `□̃ = c + [-2ML^j, 2ML^j)^ι`, `(M - 1) / L ≤ ρ(z, x)`: the layers are at most `j + 1`
within `2ML^j` of `c` (`IsDomainSequence.layer_le_add_one_of_mem_torusBox`). -/
theorem _root_.LatticeGauge.IsDomainSequence.sub_one_div_le_layerDist_of_coverCutoff_ne_zero
    [Nonempty ι] (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) (h0 : Ω 0 = univ) {j : ℕ} (hjk : j ≤ k)
    {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    {x z : ι → ZMod (towerSize L N k)}
    (hx : x ∉ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (2 * (M * L ^ j))))
    (hz : coverCutoff L N k M Ω j c z ≠ 0) :
    ((M : ℝ) - 1) / L ≤ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z x := by
  have hL := NeZero.pos L
  have hm0 : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hb : coverBump (M * L ^ j) c z ≠ 0 := fun hb ↦ hz (by rw [coverCutoff, hb, zero_div])
  have hzbox := mem_torusBox_of_coverBump_ne_zero hm0 hb
  have hy : ∀ μ, circleDist (z μ - c μ) ≤ M * L ^ j := fun μ ↦
    (circleDist_sub_le_of_mem_torusBox hzbox μ).1
  have hxμ : ∃ μ, 2 * (M * L ^ j) ≤ circleDist (x μ - c μ) := by
    by_contra hne
    push Not at hne
    refine hx ?_
    rw [mem_torusBox_iff_val]
    intro μ
    simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (hne μ)
  have hlay : ∀ v, (∀ μ, circleDist (v μ - c μ) ≤ 2 * (M * L ^ j)) →
      layer k Ω v ≤ j + 1 := fun v hv ↦ by
    have hvbox : v ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (4 * (M * L ^ j))) := by
      rw [mem_torusBox_iff_val]
      intro μ
      simpa only [Pi.sub_apply] using
        val_sub_sub_lt_of_circleDist_lt (lt_of_le_of_lt (hv μ) (by omega))
    exact hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hjk hc (by omega) hvbox (h0 ▸ mem_univ v)
      (by simp [torusNatDist])
  have key := pow_mul_le_layerDist_of_layer_le (L := L) hL (J := j + 1) hlay hy hxμ
  refine le_trans ?_ key
  have hsub : (2 * (M * L ^ j) - 1 - M * L ^ j : ℕ) = M * L ^ j - 1 := by omega
  rw [hsub, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hLR
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [inv_pow, pow_succ, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Separation

section CoarseDecay

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- **The entries of `Q'G'²Q'*` decay, uniformly under the plaquette class** (T. Bałaban, CMP 99
(1985), 389, (3.25) and Theorem 3.1, at the gauge average kernels of (3.19)): for `L ≥ 2` and
`a > 0` there are `c ≥ 0`, a rate `r > 0`, a separation `ϱ > 1` and `ε₀ > 0`, depending on `d`,
the number of colours, `L` and `a` only, such that for every multiscale geometry with the
separation `ϱ`, every contour choice, every field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₀`, and
every union of cells `S`:
`‖(Q'G'²Q'*)(i, j)‖ ≤ c ℓ(i)^{(d+4)/2} ℓ(j)^{(d+4)/2} e^{-r ρ(i, j)}`
(`norm_cornerGreenSq_apply_le` with the cell coercivity of
`exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map` and a rate with
`multiscaleError < 1`, at a fixed separation). -/
theorem exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ cK rK ϱK εK : ℝ, 0 ≤ cK ∧ 0 < rK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱK * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))) (i j : CornerIndex L k Ω S κ),
      ‖cornerGreenSq S L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
          i j‖ ≤
        cK * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(rK * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hmain⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
      (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at hmain
  delta _root_.id at hmain
  obtain ⟨ε, hε, -, herr⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  have hLR : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos hLR
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨ϱK, hϱKdef⟩ : ∃ ϱK : ℝ,
      ϱK = max ϱ₁ (2 + 16 * (Fintype.card ι + 1) * Real.log L / ε) := ⟨_, rfl⟩
  have hϱK2 : 2 + 16 * (Fintype.card ι + 1) * Real.log L / ε ≤ ϱK :=
    hϱKdef ▸ le_max_right _ _
  have hq0 : 0 < 16 * (Fintype.card ι + 1) * Real.log L / ε := by positivity
  have hϱK1 : 1 < ϱK := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.log L / (ϱK - 1) := ⟨_, rfl⟩
  have hϱKm : 16 * (Fintype.card ι + 1) * Real.log L / ε ≤ ϱK - 1 := by linarith
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd0 hlog.le
  have h1 : 16 * (Fintype.card ι + 1) * Real.log L ≤ (ϱK - 1) * ε := (div_le_iff₀ hε).1 hϱKm
  have hθ : θ ≤ ε / 2 := by
    rw [hθdef, div_le_iff₀ (by linarith)]
    nlinarith
  have hrate : 0 < ε - Real.log L / (ϱK - 1) := by rw [← hθdef]; linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱK - 1)) / 2 / 2 * (ϱK - 1) := by
    rw [← hθdef]
    have h4 : 0 ≤ (ε / 2 - θ) * (ϱK - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * Real.sqrt (Fintype.card κ) / γ) ^ 2 * (L : ℝ) ^ 2 *
      layerSumConst (Fintype.card ι) L ((ε - Real.log L / (ϱK - 1)) / 2),
    (ε - Real.log L / (ϱK - 1)) / 2, ϱK, ε₁, ?_, by linarith, hϱK1, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε' hε' hε'1 hU S i j ↦ ?_⟩
  · have := layerSumConst_nonneg (Fintype.card ι) L ((ε - Real.log L / (ϱK - 1)) / 2)
    positivity
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hϱKdef ▸ le_max_left _ _) (by positivity))
      (hsep j hj hjk x hx y hy)
  have hQ := (hmain N K k Ω hgeom hkK hsep₁ o ho ho' F hF U ε' hε' hε'1 hU).2
  have h := norm_cornerGreenSq_apply_le hgeom ha.le hγ hQ S hε.le herr hϱK1 hsep hrate hcond i j
  refine h.trans (le_of_eq ?_)
  ring

end CoarseDecay

section Constants

/-- **The condition on the separation for a sum over the corners** (the hypothesis
`2 d log L ≤ a / 2 · (ϱ - 1)` of `sum_cornerIndex_exp_le`): it holds for
`ϱ = 2 + 4 d log L / a + Y`, `a > 0`, `Y ≥ 0`. -/
theorem two_mul_mul_le_div_two_mul_sub_one {d l a Y S : ℝ} (ha : 0 < a) (hY : 0 ≤ Y)
    (hS : S = 2 + 4 * (d * l) / a + Y) : 2 * d * l ≤ a / 2 * (S - 1) := by
  subst hS
  have e : a / 2 * (2 + 4 * (d * l) / a + Y - 1) =
      a / 2 + 2 * d * l * (a / a) + a / 2 * Y := by ring
  rw [e, div_self ha.ne', mul_one]
  have h1 : 0 ≤ a / 2 * Y := mul_nonneg (half_pos ha).le hY
  linarith [half_pos ha]

end Constants

section SeparationSum

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- **The separation sum of (3.95) is small, majorant form** (T. Bałaban, CMP 99 (1985), 389,
p. 411). Weaker than the print: the plaquette class in the place of (3.35). The bound of
`exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le`, with the same constants and
hypotheses, for the majorant `∑_□ |(1 - □̃) Q'G'²Q'* h_□ C_□ h_□|` (entrywise norms), the form
read by the walk expansion of the series (3.96)
(`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`;
`Matrix.weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le`). -/
theorem exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ r₁ t₀ ϱ₁ ε₁ : ℝ, 0 ≤ c₁ ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, ((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) :
        ℝ) ≤
      c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) := by
  obtain ⟨cK, rK, ϱK, εK, hcK, hrK, hϱK, hεK, HK⟩ :=
    exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette ι κ hL ha
  obtain ⟨B, b, ϱB, εB, hB, hb, hεB, HB⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le ι κ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLR1
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ, ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (rK / 4) +
      4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) := ⟨_, rfl⟩
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = max (max ϱK ϱB) ϱS := ⟨_, rfl⟩
  have hS₁c := layerSumConst_nonneg (Fintype.card ι) L (rK / 4)
  have hS₂c := layerSumConst_nonneg (Fintype.card ι) L (b / 2)
  refine ⟨cK * B * ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (rK / 4)) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)), rK / 4, min rK b / 2,
    ϱ₁, min εK εB, by positivity, by positivity, half_pos (lt_min hrK hb), lt_min hεK hεB,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  subst hD
  intro Q Ql K' h e t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM : 0 < M := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ₁K : ϱK ≤ ϱ := le_trans (by rw [hϱ₁]; exact (le_max_left _ _).trans (le_max_left _ _)) hϱ
  have hϱ₁B : ϱB ≤ ϱ₁ := by rw [hϱ₁]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱ₁S : ϱS ≤ ϱ := le_trans (by rw [hϱ₁]; exact le_max_right _ _) hϱ
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hbox : ∀ β (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ8 (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)))
      (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  have hsepΩ : ∀ ϱ' : ℝ, ϱ' ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ' * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun ϱ' hϱ' j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hϱ' (by positivity)) (hΩ.separated_of_one_le j hj hjk x hx y hy)
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  -- the scales and the distance on the corners
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hreach : ∀ u v : ι → ZMod (towerSize L N k), (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Reachable u v := fun u v ↦
    (torus_connected (ι := ι) (n := towerSize L N k)).preconnected u v
  -- the decay of `Q'G'²Q'*`
  have HKg := HK N k k Ω hgeom le_rfl (hsepΩ ϱK hϱ₁K) o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU univ
  -- Theorem 3.2 for the localized sequences, read in the global scales on the cube
  have HC : ∀ β (z y : CornerIndex L k Ω univ κ), h β z ≠ 0 → h β y ≠ 0 →
      ‖chartInverse (π β) (K' β) z y‖ ≤
        B / (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) := by
    intro β z y hz hy
    have hloc := (HB N k M M₀ A ϱ Ω hΩ h0 (hϱ₁B.trans hϱ) (hϱ₁B.trans hA) (hϱ₁B.trans hM')
      hM₀N hM₀M hM₀A β.1.1 β.1.2 (mem_coverCentres.1 (hDm β).2).1 (hmarg _ (hDm β).1) F hF U
      ε hε (hεε.trans (min_le_right _ _)) hU (Ωl β) (funext (hΩl β))).2
    have hz2 := hcut β _ hz
    have hy2 := hcut β _ hy
    have hlz : layerCorner L k (Ωl β) z.1.1 = z.1.1 := by
      rw [layerCorner, (hbox β _ hz2).1]
      exact z.2.1
    have hly : layerCorner L k (Ωl β) y.1.1 = y.1.1 := by
      rw [layerCorner, (hbox β _ hy2).1]
      exact y.2.1
    have hpz : π β ⟨z.1, hlz, (hbox β _ hz2).2⟩ = some z := (hπ' β _ z).2 rfl
    have hpy : π β ⟨y.1, hly, (hbox β _ hy2).2⟩ = some y := (hπ' β _ y).2 rfl
    rw [chartInverse_apply_of_eq_some (π β) (K' β) hpz hpy]
    have h1 : ‖Ring.inverse (K' β) ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩‖ *
        (Real.sqrt (layerScale L k (Ωl β) z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k (Ωl β) y.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) := by
      have h2 := hloc ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩
      rw [Matrix.nonsing_inv_eq_ringInverse] at h2
      exact h2
    have hsz : layerScale L k (Ωl β) z.1.1 = layerScale L k Ω z.1.1 := by
      simp only [layerScale, (hbox β _ hz2).1]
    have hsy : layerScale L k (Ωl β) y.1.1 = layerScale L k Ω y.1.1 := by
      simp only [layerScale, (hbox β _ hy2).1]
    rw [hsz, hsy] at h1
    have hρ : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1 ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1 :=
      layerDist_le_layerDist_of_subset hLR1
        (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)
    have hexp : Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) ≤
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) :=
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left hρ hb.le; linarith)
    have hzy := mul_pos (hs z) (hs y)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzy]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hB)
  -- the overlap of the cover
  have hcount : ∀ z : CornerIndex L k Ω univ κ, #(univ.filter fun β ↦ h β z ≠ 0) ≤
      3 * 2 ^ Fintype.card ι := fun z ↦ by
    obtain ⟨s, hs, hzero⟩ := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ13 hML h0 z.1.1
    refine (card_le_card fun β hβ ↦ ?_).trans hs
    by_contra hβs
    exact (mem_filter.1 hβ).2 (hzero β hβs z.1.1 (Or.inl rfl))
  have hf : ∀ β z, |h β z| ≤ 1 := fun β z ↦
    (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 z.1.1).2 β
  have he : ∀ β x, 0 ≤ e β x ∧ e β x ≤ 1 := fun β x ↦ by
    simp only [e]
    split_ifs <;> norm_num
  have hsepβ : ∀ β x z, e β x ≠ 1 → h β z ≠ 0 → ((M : ℝ) - 1) / L ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1 := by
    intro β x z hx hz
    have hx' : x.1.1 ∉ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
      fun hmem ↦ hx (by simp only [e]; exact ite_eq_left_iff.2 fun h' ↦ absurd hmem h')
    rw [layerDist_comm (Nat.cast_nonneg L)]
    exact hΩ.sub_one_div_le_layerDist_of_coverCutoff_ne_zero hM hϱ13 h0 (hDm β).1 (hDm β).2 hx' hz
  -- the sums over the corners
  have hϱS1 : 1 < ϱS := by
    have hX : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (rK / 4) := by positivity
    have hY : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) := by positivity
    rw [hϱS]
    linarith only [hX, hY]
  have htrK : t ≤ rK := by linarith only [htt, min_le_left rK b, hrK]
  have htb : t ≤ b := by linarith only [htt, min_le_right rK b, hb]
  have hS₁ : ∀ x : CornerIndex L k Ω univ κ, ∑ z : CornerIndex L k Ω univ κ,
      Real.exp (-((rK - t) / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (rK / 4) := fun x ↦ by
    refine le_trans (Finset.sum_le_sum fun z _ ↦ Real.exp_le_exp.2 ?_)
      (sum_cornerIndex_exp_le hgeom (ϱ := ϱS) hϱS1 (hsepΩ ϱS hϱ₁S)
        (by positivity) ?_ univ x.1.1)
    · exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [htt, min_le_left rK b])
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))
    · exact two_mul_mul_le_div_two_mul_sub_one (by positivity) (by positivity) hϱS
  have hS₂ : ∀ z : CornerIndex L k Ω univ κ, ∑ y : CornerIndex L k Ω univ κ,
      Real.exp (-((b - t) * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2) := fun z ↦ by
    refine le_trans (Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.2 ?_)
      (sum_cornerIndex_exp_le hgeom (ϱ := ϱS) hϱS1 (hsepΩ ϱS hϱ₁S)
        (by positivity) ?_ univ z.1.1)
    · exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [htt, min_le_right rK b])
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))
    · exact two_mul_mul_le_div_two_mul_sub_one
        (Y := 4 * ((Fintype.card ι : ℝ) * Real.log L) / (rK / 4)) (by positivity) (by positivity)
        (by rw [hϱS]; ring)
  have key := weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le
    (ρ := fun x y : CornerIndex L k Ω univ κ ↦ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)
    (fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
    (s := fun x : CornerIndex L k Ω univ κ ↦
      Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4))) hs ht
    (fun x y ↦ (Real.coe_toNNReal _ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le)).le)
    (cornerGreenSq univ L k Ω U Q a) (fun β ↦ chartInverse (π β) (K' β)) h e hcK hB
    (by positivity) (by positivity) htrK HKg HC hf he hsepβ hcount hS₁ hS₂
  refine key.trans ?_
  have hD0 : 0 ≤ ((M : ℝ) - 1) / L := div_nonneg (sub_nonneg.2 hMR) (by positivity)
  have hexp : Real.exp (-((rK - t) / 2 * (((M : ℝ) - 1) / L))) ≤
      Real.exp (-(rK / 4 * (((M : ℝ) - 1) / L))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (by linarith only [htt, min_le_left rK b]) hD0))
  have hc0 : 0 ≤ cK * B * ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (rK / 4)) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)) := by positivity
  exact mul_le_mul_of_nonneg_left hexp hc0

variable (ι κ) in
/-- **The separation sum of (3.95) is small** (T. Bałaban, CMP 99 (1985), 389, p. 411: the first
sum `∑ (1 - □̃) Q'G'²Q'* h_□ C_□ h_□`, whose kernel is restricted to points at distance at least
`M L^j η`, is `O(e^{-δ M})`), under the hypotheses of Theorem 3.9 (the plaquette class in the place
of (3.35)): for `L ≥ 2` and `a > 0` there are `c ≥ 0`, `r > 0`, `t₀ > 0`, `ϱ₁` and `ε₁ > 0`,
depending on `d`, the number of colours, `L` and `a` only, such that for the data of
`exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` with `5 ≤ M`, `5 (|ι| L + 2) ≤ 2M`
and `13 |ι| M L < ϱ`, and `0 ≤ t ≤ t₀`, in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`:
`‖∑_□ (1 - □̃) Q'G'²Q'* h_□ C_□ h_□‖_{w_t} ≤ c e^{-r (M - 1) / L}`
(`Matrix.weightedRowNorm_sum_one_sub_cutoffDiagonal_mul_mul_le` with the decay of `Q'G'²Q'*`,
Theorem 3.2 for the localized sequences in the global scales on the cube, the separation
`IsDomainSequence.sub_one_div_le_layerDist_of_coverCutoff_ne_zero` and the overlap
`3 · 2^d` of the cover; here the majorant form
`exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`). -/
theorem exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ r₁ t₀ ϱ₁ ε₁ : ℝ, 0 ≤ c₁ ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) := by
  obtain ⟨c₁, r₁, t₀, ϱ₁, ε₁, hc₁, hr₁, ht₀, hε₁, H⟩ :=
    exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le ι κ hL ha
  refine ⟨c₁, r₁, t₀, ϱ₁, ε₁, hc₁, hr₁, ht₀, hε₁,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  intro Q Ql K' h e t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε hεε
      hU D hD Ωl hΩl π hπ t ht htt)

end SeparationSum

section CutoffLipschitz

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- **The cutoffs of `𝒟` are Lipschitz in the layer distance** (CMP 99 (1985), 389, (3.88)–(3.89):
`|∂h_□| = O(M⁻¹)` in the scale of the site, summed along a path by the lower-bound principle
`SimpleGraph.Reachable.sub_le_weightedDist`): there is `C₁ > 0` such that for every domain sequence
with `Ω₀` the torus, `13 |ι| M L < ϱ`, `5 ≤ M`, `M ∣ N`, `2M ≤ N`, every cube `c ∈ 𝒟_j` and all
sites, `|ĥ_c(x) - ĥ_c(y)| ≤ C₁ L² / M · ρ(x, y)` (the first differences of
`exists_abs_coverCutoff_sub_le`, the step of `exists_coverCutoff_cutoff_bounds`). -/
theorem exists_abs_coverCutoff_sub_le_mul_layerDist : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      M ∣ N → 2 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ → Ω 0 = univ →
      ∀ {j : ℕ} {c : ι → ZMod (towerSize L N k)}, j ≤ k → c ∈ coverCentres L N k M Ω j →
      ∀ x y : ι → ZMod (towerSize L N k),
      |coverCutoff L N k M Ω j c x - coverCutoff L N k M Ω j c y| ≤
        C₁ * (L : ℝ) ^ 2 / M * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x y := by
  obtain ⟨C₀, hC₀, h₁⟩ := exists_abs_coverCutoff_sub_le (ι := ι)
  refine ⟨C₀ + 1, by linarith, fun {L N k M} _ _ {ϱ Ω} hΩ hM hMN hN hϱ h0 {j c} hjk hc x y ↦ ?_⟩
  have hL := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hdR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ1 : 1 ≤ ϱ := by
    have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * M * L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hdR) hMR) hLR
    linarith
  have hsep := hΩ.separated_of_one_le
  have hmem : ∀ z : ι → ZMod (towerSize L N k), z ∈ Ω 0 := fun z ↦ h0 ▸ mem_univ z
  have hstep : ∀ z μ, |coverCutoff L N k M Ω j c (z + Pi.single μ 1) -
      coverCutoff L N k M Ω j c z| ≤ (C₀ + 1) * L / (M * (L : ℝ) ^ layer k Ω z) := fun z μ ↦
    (h₁ hΩ hM hMN hN hϱ hjk hc z μ (hmem _) (hmem _)).trans
      (div_le_div_of_nonneg_right (by gcongr; linarith) (by positivity))
  set K : ℝ := (C₀ + 1) * (L : ℝ) ^ 2 / M with hK
  have hK0 : 0 < K := by positivity
  have hedge : ∀ u v, (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Adj u v →
      coverCutoff L N k M Ω j c v / K - coverCutoff L N k M Ω j c u / K ≤
        layerCost (L : ℝ) k Ω u v := by
    intro u v huv
    rw [← sub_div, div_le_iff₀ hK0]
    have hone : ∀ (w : ι → ZMod (towerSize L N k)) (p q : ℕ),
        p ≤ layer k Ω w + 1 → q ≤ layer k Ω w + 1 →
        (C₀ + 1) * L / (M * (L : ℝ) ^ layer k Ω w) ≤ (L : ℝ)⁻¹ ^ max p q * K := by
      intro w p q hp hq
      have h1 : (L : ℝ)⁻¹ ^ (layer k Ω w + 1) ≤ (L : ℝ)⁻¹ ^ max p q :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hLR) (max_le hp hq)
      have he : (L : ℝ)⁻¹ ^ (layer k Ω w + 1) * K =
          (C₀ + 1) * L / (M * (L : ℝ) ^ layer k Ω w) := by
        rw [hK, inv_pow, pow_succ]
        field_simp
      rw [← he]
      exact mul_le_mul_of_nonneg_right h1 hK0.le
    obtain ⟨-, μ, h | h⟩ := cubeWallGraph_adj_iff.1 huv
    · subst h
      exact (le_abs_self _).trans ((hstep u μ).trans
        (hone u _ _ (Nat.le_succ _) (layer_add_single_le hgeom hsep hϱ1 u μ)))
    · subst h
      have h2 := hstep v μ
      rw [abs_sub_comm] at h2
      exact (le_abs_self _).trans (h2.trans
        (hone v _ _ (layer_add_single_le hgeom hsep hϱ1 v μ) (Nat.le_succ _)))
  have hρ : ∀ x' y' : ι → ZMod (towerSize L N k),
      coverCutoff L N k M Ω j c y' - coverCutoff L N k M Ω j c x' ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x' y' * K := by
    intro x' y'
    have h := (torus_connected.preconnected x' y').sub_le_weightedDist
      (F := fun z ↦ coverCutoff L N k M Ω j c z / K) (c := layerCost (L : ℝ) k Ω) hedge
    rw [← sub_div, div_le_iff₀ hK0] at h
    exact h
  have h1 := hρ y x
  have h2 := hρ x y
  rw [layerDist_comm (Nat.cast_nonneg L)] at h1
  rw [mul_comm K]
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

end CutoffLipschitz

section CommutatorSum

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- **The commutator sum of (3.95) is `O(M⁻¹)`, majorant form** (T. Bałaban, CMP 99 (1985), 389,
p. 412). Weaker than the print: the plaquette class in the place of (3.35). The bound of
`exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le`, with the same constants and
hypotheses, for the majorant `∑_□ |res (⁅□̃ K'_□, h_□⁆ C_□ h_□) ext|` (entrywise norms), the form
read by the walk expansion of the series (3.96)
(`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`;
`Matrix.weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite`). -/
theorem exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c₃ t₀ ϱ₁ ε₁ : ℝ, 0 ≤ c₃ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)).map (‖·‖)) : ℝ) ≤
      c₃ * (L : ℝ) ^ 2 / M := by
  obtain ⟨cK, rK, ϱK, εK, hcK, hrK, hϱK, hεK, HK⟩ :=
    exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette ι κ hL ha
  obtain ⟨B, b, ϱB, εB, hB, hb, hεB, HB⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le ι κ hL ha
  obtain ⟨C₁, hC₁, HL⟩ := exists_abs_coverCutoff_sub_le_mul_layerDist (ι := ι)
  have hL1 : 1 ≤ L := by omega
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLR1
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (rK / 2) b := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact lt_min (by positivity) hb
  have hqr : q ≤ rK / 2 := by rw [hq]; exact min_le_left _ _
  have hqb : q ≤ b := by rw [hq]; exact min_le_right _ _
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (q / 4) := ⟨_, rfl⟩
  have hϱS1 : 1 < ϱS := by
    have : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (q / 4) := by positivity
    rw [hϱS]
    linarith only [this]
  have hcondS : ∀ s : ℝ, q / 4 ≤ s → 2 * Fintype.card ι * Real.log L ≤ s / 2 * (ϱS - 1) := by
    intro s hs
    have h1 := two_mul_mul_le_div_two_mul_sub_one (d := (Fintype.card ι : ℝ)) (l := Real.log L)
      (S := ϱS) (by positivity : (0 : ℝ) < q / 4) le_rfl (by rw [hϱS, add_zero])
    have h2 : q / 4 / 2 * (ϱS - 1) ≤ s / 2 * (ϱS - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hs]) (by linarith only [hϱS1])
    linarith only [h1, h2]
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = max (max ϱK ϱB) ϱS := ⟨_, rfl⟩
  have hSl := layerSumConst_nonneg (Fintype.card ι) L (q / 2)
  have hSg := layerSumConst_nonneg (Fintype.card ι) L (q / 4)
  refine ⟨((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (cK * B * (2 / rK) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 2)) * C₁ *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 4))), q / 4, ϱ₁,
    min εK εB, by positivity, by positivity, lt_min hεK hεB,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  subst hD
  intro Ql K' h' e' t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM : 0 < M := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ₁K : ϱK ≤ ϱ₁ := by rw [hϱ₁]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁B : ϱB ≤ ϱ₁ := by rw [hϱ₁]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱ₁S : ϱS ≤ ϱ₁ := by rw [hϱ₁]; exact le_max_right _ _
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hbox : ∀ β (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ8 (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)))
      (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hreach : ∀ u v : ι → ZMod (towerSize L N k), (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Reachable u v := fun u v ↦
    (torus_connected (ι := ι) (n := towerSize L N k)).preconnected u v
  -- the localized sequences: domain sequences, separation, plaquettes, decay of `K'` and `C_□`
  have hDS : ∀ β, IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) (Ωl β) := fun β ↦ by
    rw [hΩl' β]
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDm β).2).1
      (hmarg _ (hDm β).1)
  have hmin : ϱ₁ ≤ min ϱ (min (2 * A) M) := le_min hϱ (le_min hA hM')
  have hsepl : ∀ β (ϱ' : ℝ), ϱ' ≤ ϱ₁ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ωl β j,
      ∀ y ∈ Ωl β (j + 1), ϱ' * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun β ϱ' hϱ' j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (hϱ'.trans hmin) (by positivity))
      ((hDS β).separated_of_one_le j hj hjk x hx y hy)
  have hUl : ∀ β (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε / layerScale L k (Ωl β) p.site ^ 2 := fun β p ↦ by
    rw [hΩl' β]
    exact (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR1
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have HKl : ∀ β (i j : CornerIndex L k (Ωl β) (Ωl β 0) κ), ‖K' β i j‖ ≤
      cK * (Real.sqrt (layerScale L k (Ωl β) i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k (Ωl β) j.1.1 ^ (Fintype.card ι + 4))) *
      Real.exp (-(rK * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) i.1.1 j.1.1)) :=
    fun β ↦ HK N k k (Ωl β) (hDS β).isMultiscaleGeometry le_rfl (hsepl β ϱK hϱ₁K) o ho ho' F hF
      U ε hε (hεε.trans (min_le_left _ _)) (hUl β) (Ωl β 0)
  have HBl : ∀ β (i j : CornerIndex L k (Ωl β) (Ωl β 0) κ), ‖Ring.inverse (K' β) i j‖ *
      (Real.sqrt (layerScale L k (Ωl β) i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k (Ωl β) j.1.1 ^ (Fintype.card ι + 4))) ≤
      B * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) i.1.1 j.1.1)) := by
    intro β i j
    have h2 := (HB N k M M₀ A ϱ Ω hΩ h0 (hϱ₁B.trans hϱ) (hϱ₁B.trans hA) (hϱ₁B.trans hM')
      hM₀N hM₀M hM₀A β.1.1 β.1.2 (mem_coverCentres.1 (hDm β).2).1 (hmarg _ (hDm β).1) F hF U
      ε hε (hεε.trans (min_le_right _ _)) hU (Ωl β) (funext (hΩl β))).2 i j
    rw [Matrix.nonsing_inv_eq_ringInverse] at h2
    exact h2
  have hSloc : ∀ β (x : CornerIndex L k (Ωl β) (Ωl β 0) κ),
      ∑ v : CornerIndex L k (Ωl β) (Ωl β 0) κ, Real.exp (-(q / 2 * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
          (L : ℝ) k (Ωl β) x.1.1 v.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 2) := fun β x ↦
    sum_cornerIndex_exp_le (hDS β).isMultiscaleGeometry hϱS1 (hsepl β ϱS hϱ₁S) (by positivity)
      (hcondS _ (by linarith)) (Ωl β 0) x.1.1
  -- the overlap of the cover
  have hcount : ∀ z : CornerIndex L k Ω univ κ, #(univ.filter fun (β :
      ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1))) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 z.1.1 ≠ 0) ≤ 3 * 2 ^ Fintype.card ι := fun z ↦ by
    obtain ⟨s, hs, hzero⟩ := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ13 hML h0 z.1.1
    refine (card_le_card fun β hβ ↦ ?_).trans hs
    by_contra hβs
    exact (mem_filter.1 hβ).2 (hzero β hβs z.1.1 (Or.inl rfl))
  -- the entries of the transported commutators
  set lam : ℝ := C₁ * (L : ℝ) ^ 2 / M with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set C₃ : ℝ := cK * B * (2 / rK) *
    ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 2)) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hsl : ∀ β (v : CornerIndex L k (Ωl β) (Ωl β 0) κ),
      0 < Real.sqrt (layerScale L k (Ωl β) v.1.1 ^ (Fintype.card ι + 4)) := fun β v ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hlocal : ∀ β (x' w' : CornerIndex L k (Ωl β) (Ωl β 0) κ),
      ‖(⁅cutoffDiagonal (e' β) * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) *
          cutoffDiagonal (h' β)) x' w'‖ ≤
        C₃ * lam * (Real.sqrt (layerScale L k (Ωl β) x'.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k (Ωl β) w'.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) x'.1.1 w'.1.1)) := by
    intro β x' w'
    have h := norm_lie_mul_ringInverse_mul_cutoffDiagonal_apply_le (K' β) (e' β) (h' β)
      (ρ := fun u v : CornerIndex L k (Ωl β) (Ωl β 0) κ ↦ layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) u.1.1 v.1.1)
      (fun _ _ _ ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
      (fun _ _ ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
      (s := fun u : CornerIndex L k (Ωl β) (Ωl β 0) κ ↦
        Real.sqrt (layerScale L k (Ωl β) u.1.1 ^ (Fintype.card ι + 4)))
      (hsl β) hcK hrK hB hlam0 hq0.le hqr hqb
      (fun u ↦ by simp only [e']; split_ifs <;> norm_num)
      (fun u ↦ (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 u.1.1).2 β)
      (fun u v ↦ (HL hΩ hM5 hMN hN hϱ13 h0 (hDm β).1 (hDm β).2 _ _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [layerDist_comm (Nat.cast_nonneg L)]
          exact layerDist_le_layerDist_of_subset hLR1
            (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)) hlam0))
      (HKl β) (HBl β) (hSloc β) x' w'
    refine h.trans (le_of_eq ?_)
    rw [hC₃]
    ring
  have hentry : ∀ β (x w : CornerIndex L k Ω univ κ),
      ‖(((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)) x w‖ ≤
      if coverCutoff L N k M Ω β.1.1 β.1.2 w.1.1 ≠ 0 then
        C₃ * lam * (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1))
      else 0 := by
    intro β x w
    by_cases hw : coverCutoff L N k M Ω β.1.1 β.1.2 w.1.1 = 0
    · simp only [ne_eq, hw, not_true_eq_false, ↓reduceIte, norm_le_zero_iff]
      rcases hsw : (π β).symm w with - | w'
      · exact toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right _ _ _ hsw
      rcases hsx : (π β).symm x with - | x'
      · exact toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ _ hsx _
      have hw' : π β w' = some w := (PEquiv.eq_some_iff _).1 hsw
      have hx' : π β x' = some x := (PEquiv.eq_some_iff _).1 hsx
      rw [toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some _ _ hx' hw', mul_cutoffDiagonal_apply]
      have hww : h' β w' = 0 := by
        simp only [h']
        rw [← (hπ' β w' w).1 hw']
        exact hw
      rw [hww, Complex.ofReal_zero, mul_zero]
    simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte]
    have hG0 : 0 ≤ C₃ * lam * (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1)) := by
      have := hs x
      have := hs w
      positivity
    have hw2 := hcut β _ hw
    have hlw : layerCorner L k (Ωl β) w.1.1 = w.1.1 := by
      rw [layerCorner, (hbox β _ hw2).1]
      exact w.2.1
    set w' : CornerIndex L k (Ωl β) (Ωl β 0) κ := ⟨w.1, hlw, (hbox β _ hw2).2⟩ with hw'def
    have hw' : π β w' = some w := (hπ' β _ w).2 rfl
    rcases hsx : (π β).symm x with - | x'
    · rw [toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ _ hsx, norm_zero]
      exact hG0
    have hx' : π β x' = some x := (PEquiv.eq_some_iff _).1 hsx
    have hxx : x.1 = x'.1 := (hπ' β x' x).1 hx'
    rw [toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some _ _ hx' hw']
    by_cases hex : e' β x' = 0
    · rw [mul_cutoffDiagonal_apply, Matrix.mul_apply]
      have hz : ∀ v, ⁅cutoffDiagonal (e' β) * K' β, cutoffDiagonal (h' β)⁆ x' v = 0 := fun v ↦ by
        rw [lie_cutoffDiagonal_mul_cutoffDiagonal_apply, hex, Complex.ofReal_zero, zero_mul,
          zero_mul]
      simp only [hz, zero_mul, Finset.sum_const_zero, norm_zero]
      exact hG0
    -- `x'` lies in `□̃`, where the local and global scales agree
    have hxbox : x'.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) := by
      by_contra hn
      exact hex (by simp only [e']; exact ite_eq_right_iff.2 fun h ↦ absurd h hn)
    have hsx' : Real.sqrt (layerScale L k (Ωl β) x'.1.1 ^ (Fintype.card ι + 4)) =
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := by
      rw [hxx]
      simp only [layerScale, (hbox β _ hxbox).1]
    have hsw' : Real.sqrt (layerScale L k (Ωl β) w'.1.1 ^ (Fintype.card ι + 4)) =
        Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4)) := by
      simp only [hw'def, layerScale, (hbox β _ hw2).1]
    have hρ₃ : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1 ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) x'.1.1 w'.1.1 := by
      rw [hxx]
      exact layerDist_le_layerDist_of_subset hLR1
        (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)
    have hexp : Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) x'.1.1 w'.1.1)) ≤
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hρ₃ (by positivity)))
    have hsxw : 0 ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4)) := by
      have := hs x
      have := hs w
      positivity
    refine (hlocal β x' w').trans ?_
    rw [hsx', hsw']
    exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hC₃0 hlam0) hsxw)
  -- the cubes summed in the columns
  have hG : ∀ x : CornerIndex L k Ω univ κ, ∑ w : CornerIndex L k Ω univ κ,
      ((Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1)).toNNReal :
        ℝ) * (C₃ * lam * (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1))) ≤
      C₃ * lam * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 4)) := by
    intro x
    have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ y ∉ Ω j, ∀ z ∈ Ω (j + 1),
        ϱS * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist y z :=
      fun j hj hjk y hy z hz ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        ((hϱ₁S.trans hϱ)) (by positivity)) (hΩ.separated_of_one_le j hj hjk y hy z hz)
    have hsum := sum_cornerIndex_exp_le (κ := κ) hgeom hϱS1 hsep₁ (by positivity : 0 < q / 4)
      (hcondS _ le_rfl) univ x.1.1
    refine le_trans (Finset.sum_le_sum fun w _ ↦ ?_) (le_of_eq_of_le (Finset.mul_sum _ _ _).symm
      (mul_le_mul_of_nonneg_left hsum (by positivity)))
    have hρ0 := layerDist_nonneg (G := addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (k := k) (Ω := Ω) (Nat.cast_nonneg L)
      x.1.1 w.1.1
    have hsx := hs x
    have hsw := hs w
    rw [Real.coe_toNNReal _ (by positivity)]
    set sx := Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4))
    set sw := Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))
    set ρ := layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1
    calc sw / sx * Real.exp (t * ρ) * (C₃ * lam * (sx / sw) * Real.exp (-(q / 2 * ρ)))
        = C₃ * lam * (Real.exp (t * ρ) * Real.exp (-(q / 2 * ρ))) * (sx * sx⁻¹) *
            (sw * sw⁻¹) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
      _ = C₃ * lam * Real.exp (t * ρ + -(q / 2 * ρ)) := by
          rw [mul_inv_cancel₀ hsx.ne', mul_inv_cancel₀ hsw.ne', mul_one, mul_one, Real.exp_add]
      _ ≤ C₃ * lam * Real.exp (-(q / 4 * ρ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
            linarith only [mul_le_mul_of_nonneg_right htt hρ0])) (mul_nonneg hC₃0 hlam0)
  have key := weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite (fun β ↦ ((π β).symm.toMatrix :
      Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β, cutoffDiagonal (h' β)⁆ *
        Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π β).toMatrix : Matrix _ _ ℂ))
    (fun β (w : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 w.1.1)
    (by positivity) (fun x w ↦ by
      have := hs x
      have := hs w
      positivity) hentry hcount hG
  refine key.trans (le_of_eq ?_)
  rw [hC₃, hlam]
  ring

variable (ι κ) in
/-- **The commutator sum of (3.95) is `O(M⁻¹)`** (T. Bałaban, CMP 99 (1985), 389, p. 412: the
terms of the third sum `∑ [□̃ Q'G'²_□Q'*, h_□] C_□ h_□` are localized and give small factors
`O(M⁻¹)`), under the hypotheses of Theorem 3.9 (the plaquette class in the place of (3.35)): for
`L ≥ 2` and `a > 0` there are `c ≥ 0`, `t₀ > 0`, `ϱ₁` and `ε₁ > 0`, depending on `d`, the number
of colours, `L` and `a` only, such that for the data of
`exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le` and `0 ≤ t ≤ t₀`, in the
weight `w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}`:
`‖∑_□ res (⁅□̃ K'_□, h_□⁆ C_□ h_□) ext‖_{w_t} ≤ c L² / M`, the commutator taken on the local
coarse lattice of the cube as in `cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`. Each entry
is a sum over the local corners of `K'_□ (h_□(v) - h_□(x)) C_□`, bounded by the decay of
`K'_□` (`exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette` at the localized
sequence), of `C_□` (`exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`) and the
Lipschitz bound of the cutoff (`exists_abs_coverCutoff_sub_le_mul_layerDist`); the cubes are
summed in the columns (`Matrix.weightedRowNorm_sum_le_of_norm_apply_le_ite`; here the majorant
form `exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`). -/
theorem exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c₃ t₀ ϱ₁ ε₁ : ℝ, 0 ≤ c₃ ∧ 0 < t₀ ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)) : ℝ) ≤
      c₃ * (L : ℝ) ^ 2 / M := by
  obtain ⟨c₃, t₀, ϱ₁, ε₁, hc₃, ht₀, hε₁, H⟩ :=
    exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le ι κ hL ha
  refine ⟨c₃, t₀, ϱ₁, ε₁, hc₃, ht₀, hε₁,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  intro Ql K' h' e' t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε hεε
      hU D hD Ωl hΩl π hπ t ht htt)

end CommutatorSum

section CellDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **Cell-wise `L²` decay of `G'` applied to a field supported in `F`** (the weighted bound
`norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le` tested against the field itself on one
cell): for a cell `c`, `D₀ ≤ ε infLayerDist(F, x)` on the cell,
`‖(G' f)|_c‖ ≤ (1 - err)⁻¹ e^{-D₀} ℓ(c) / √γ · ‖f‖_Γ`, `‖f‖_Γ² = ∑ ‖f x‖² ℓ(x)² / γ`. -/
theorem sqrt_sum_cell_norm_inv_mulVec_sq_le (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F)
    {c : ι → ZMod n} {D₀ : ℝ}
    (hD : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, layerCorner L k Ω x.1.1 = c →
      D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1) :
    Real.sqrt (∑ x ∈ univ.filter (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        layerCorner L k Ω x.1.1 = c), ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2) ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (layerScale L k Ω c / Real.sqrt γ) *
        Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) := by
  have hL0 : 0 < L := hgeom.one_le
  set u := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f
  set cell := univ.filter (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
    layerCorner L k Ω x.1.1 = c)
  set N2 := ∑ x ∈ cell, ‖u x‖ ^ 2
  have hN0 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ := fun x ↦ if x ∈ cell then u x else 0
  have hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1 := fun x hx ↦ by
    have hxc : x ∈ cell := by
      by_contra h
      exact hx (by simp [g, h])
    exact hD x (Finset.mem_filter.1 hxc).2
  have hdec := norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S hF hε hs
    hf hg
  have hpair : star g ⬝ᵥ u = (N2 : ℂ) := by
    simp only [g, dotProduct, Pi.star_apply, apply_ite star, star_zero, ite_mul, zero_mul, N2]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    rfl
  have hgnorm : ∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) =
      layerScale L k Ω c ^ 2 / γ * N2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ cell)]
    have h0 : ∑ x ∈ univ.filter (· ∉ cell), ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        simp [g, hx.2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxc := (Finset.mem_filter.1 hx).2
    have hlay : layerScale L k Ω x.1.1 = layerScale L k Ω c := by
      simp only [layerScale, ← hxc, layer_layerCorner hL0 hgeom.nested hgeom.block]
    simp only [g, hx, ↓reduceIte, hlay]
    field_simp
  rw [hpair, hgnorm, Complex.norm_real, Real.norm_of_nonneg hN0] at hdec
  have hℓc := layerScale_pos (k := k) (Ω := Ω) hL0 c
  set Ms := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹
  have hMs : 0 ≤ Ms := inv_nonneg.2 (by linarith)
  set Y := Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hsq : Real.sqrt (layerScale L k Ω c ^ 2 / γ * N2) =
      layerScale L k Ω c / Real.sqrt γ * Real.sqrt N2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ hγ.le, Real.sqrt_sq hℓc.le]
  rw [hsq] at hdec
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  rcases eq_or_lt_of_le (Real.sqrt_nonneg N2) with h0 | h0
  · rw [← h0]
    positivity
  · have key : Real.sqrt N2 * Real.sqrt N2 ≤
        (Ms * Real.exp (-D₀) * (layerScale L k Ω c / Real.sqrt γ) * Y) * Real.sqrt N2 := by
      rw [Real.mul_self_sqrt hN0]
      calc N2 ≤ Ms * Real.exp (-D₀) * (layerScale L k Ω c / Real.sqrt γ * Real.sqrt N2 * Y) :=
            hdec
        _ = _ := by ring
    exact le_of_mul_le_mul_right key h0

end CellDecay

section CubeParametrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- **One piece of the parametrix of `G'` at a cube of `𝒟`, for the change of domain** (T. Bałaban,
CMP 99 (1985), 389, (3.87) and (3.97)): under the plaquette class there are `ϱ₁` and `ε₁ > 0`,
depending on `d`, the number of colours, `L` and `a` only, such that for every domain sequence with
`Ω₀` the torus, every cube `c ∈ 𝒟_j` and its localized sequence `Ω_n ∩ B_n`: the global operator
`Δ = Ω₀ Δ'_a Ω₀` and the local one `Δ_□` (Dirichlet conditions outside `B₀`) are invertible, and
for the bump `χ` of radius `6 M L^j` of the cube (equal to `1` on `c + [-2.4ML^j, 2.4ML^j]^ι`,
supported in `c + (-3.6ML^j, 3.6ML^j)^ι`, inside the common box where the rows of `Δ` and `Δ_□`
agree), with `Gₑ = res Δ_□⁻¹ ext`:
`Δ⁻¹ χ² - χ Gₑ χ = Δ⁻¹ ⁅χ, Δ⁆ Gₑ χ` (`Matrix.ringInverse_mul_cutoffDiagonal_mul_self_sub_eq` with
the local right identity `χ Δ Gₑ χ = χ²`,
`Matrix.cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal`, and the row agreement
`multiscaleOperator_inter_patchBox_apply_eq`). -/
theorem exists_ringInverse_mul_coverBump_sq_sub_eq [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₁ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < M → 13 * Fintype.card ι * M * L < ϱ →
      ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Δ := multiscaleOperatorOn univ L k Ω U
      (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)) a
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc U
      (cellKernelMatrix L k Ωc (gaugeAverageKernel L N k F k Ωc U)) a
    let χ := fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ coverBump (6 * (M * L ^ j)) c x.1.1
    IsUnit Δ ∧ IsUnit Δl ∧
    Ring.inverse Δ * (cutoffDiagonal χ * cutoffDiagonal χ) -
        cutoffDiagonal χ * chartInverse σ Δl * cutoffDiagonal χ =
      Ring.inverse Δ * ⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ := by
  obtain ⟨γ, ε₁, ϱc, hγ, hε₁, hmain⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
      (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at hmain
  delta _root_.id at hmain
  refine ⟨ϱc, ε₁, hε₁, fun N k M M₀ A _ ϱ Ω hΩ h0 hM hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A F hF U ε hε
    hεε hU j hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  intro Δ Δl χ
  have hL0 : 0 < L := NeZero.pos L
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hgeom := hΩ.isMultiscaleGeometry
  have hΩc' : Ωc = fun n ↦ Ω n ∩ torusBox (c - fun _ ↦
      (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n) :=
    funext hΩc
  have hgrid := (mem_coverCentres.1 hc).1
  have hDS : IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) Ωc := by
    rw [hΩc']
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hgrid hmarg
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  -- the global operator
  have hsepg : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ω j', ∀ y ∈ Ω (j' + 1), ϱc * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y := fun j' hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ (by positivity))
      (hΩ.separated_of_one_le j' hj hjk x hx y hy)
  have hQ := (hmain N k k Ω hgeom le_rfl hsepg o ho ho' F hF U ε hε hεε hU).2
  have hΔ : IsUnit Δ := isUnit_multiscaleOperatorOn_of_isCellAverage hgeom ha.le hγ hQ univ
  -- the local operator
  have hsepl : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ωc j', ∀ y ∈ Ωc (j' + 1), ϱc * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y := fun j' hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_min hϱ (le_min hA hM')) (by positivity))
      (hDS.separated_of_one_le j' hj hjk x hx y hy)
  have hUl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε / layerScale L k Ωc p.site ^ 2 := fun p ↦ by
    rw [hΩc']
    exact (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR1
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hQl := (hmain N k k Ωc hDS.isMultiscaleGeometry le_rfl hsepl o ho ho' F hF U ε hε hεε
    hUl).2
  have hΔl : IsUnit Δl :=
    isUnit_multiscaleOperatorOn_of_isCellAverage hDS.isMultiscaleGeometry ha.le hγ hQl (Ωc 0)
  -- the bump lives in the common box, inside `B₀`, where the rows agree
  have hm0 : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL0 _)
  have hr₀ : 5 * (M * L ^ j) ≤ patchRadius L M A j 0 := by
    simp only [patchRadius, Nat.zero_le, ↓reduceIte]
    omega
  have hW : ∀ x : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}, χ x ≠ 0 →
      x.1.1 ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (4 * (M * L ^ j))) := fun x hx ↦ by
    rw [mem_torusBox_iff_val]
    intro μ
    have h5 : 5 * circleDist (x.1.1 μ - c μ) < 3 * (6 * (M * L ^ j)) := by
      by_contra h'
      exact hx (coverBump_eq_zero_of_le (by omega) (not_lt.1 h'))
    simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := x.1.1 μ) (c := c μ)
      (r := 4 * (M * L ^ j)) (by omega)
  have hlay : ∀ z ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j))), j + 2 ≤ k → z ∉ Ω (j + 2) := fun z hz hjk2 hz2 ↦ by
    have h1 := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ13 hjk hc (by omega) hz
      (h0 ▸ mem_univ z) (by simp [torusNatDist])
    have h2 : j + 2 ≤ layer k Ω z := Nat.le_findGreatest hjk2 hz2
    omega
  have hrow : ∀ x, χ x ≠ 0 → ∃ y, σ y = some x ∧
      ∀ w, Δl y w = (Δ * σ.symm.toMatrix : Matrix _ _ ℂ) x w := by
    intro x hx
    have hxW := hW x hx
    have hxB : x.1.1 ∈ Ωc 0 := by
      rw [hΩc 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hxW⟩
    refine ⟨⟨x.1, hxB⟩, ?_, fun w ↦ ?_⟩
    · rw [hσ]
      exact ofInjOn_val_trans_symm_eq_some_iff.2 rfl
    · have hw : σ w = some ⟨w.1, mem_univ _⟩ := by
        rw [hσ]
        exact ofInjOn_val_trans_symm_eq_some_iff.2 rfl
      rw [mul_toMatrix_symm_apply, hw]
      simp only [Δl, Δ, multiscaleOperatorOn, submatrix_apply]
      have key := multiscaleOperator_inter_patchBox_apply_eq hΩ hM₀N hM₀M hM₀A hgrid hmarg F U a
        hxW (hlay _ hxW) w.1
      rw [← hΩc'] at key
      exact key
  have hloc := cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal σ hΔl hrow
  exact ⟨hΔ, hΔl, ringInverse_mul_cutoffDiagonal_mul_self_sub_eq hΔ hloc⟩

end CubeParametrix

section BoundWitness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The separation and commutator bounds at a non-constant witness**
(`exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le`,
`exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le` at the depth-`1` data
`exists_nonconstant_isDomainSequence_one`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `ϱ`, a domain
sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and
proper), a field `U` that is not constant (the plaquette class at `ε₁` holds at the data
(`exists_nonconstant_isDomainSequence_one` at `ε₁` the least `ε` of the three theorems); the
witness's type does not record it), and a cube of `𝒟` whose cutoff is not constant, at which both
bounds hold for `0 ≤ t ≤ t₀`, `t₀ > 0`, and the one-piece parametrix of
`exists_ringInverse_mul_coverBump_sq_sub_eq` holds at every cube (with `A = M`, `M₀ = 1`, the gauge
average kernels of the contour family `contourFamily`). -/
theorem exists_nonconstant_weightedRowNorm_sum_one_sub_and_lie_le [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (c₁ r₁ c₃ t₀ : ℝ) (N M : ℕ) (_ : NeZero N) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      0 < t₀ ∧ IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
      (∀ (j : ℕ), j ≤ 1 → 2 * patchRadius L M M j 0 ≤ towerSize L N 1 →
        ∀ c ∈ coverCentres L N 1 M Ω j,
        let Ωc := fun n ↦ Ω n ∩ torusBox (c - fun _ ↦
          (patchRadius L M M j n : ZMod (towerSize L N 1))) (2 * patchRadius L M M j n)
        let σ := ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
          (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
            {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωc 0} ≃.
              {x : (ι → ZMod (towerSize L N 1)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
        let Δ := multiscaleOperatorOn univ L 1 Ω U
          (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)) a
        let Δl := multiscaleOperatorOn (Ωc 0) L 1 Ωc U
          (cellKernelMatrix L 1 Ωc (gaugeAverageKernel L N 1 contourFamily 1 Ωc U)) a
        let χ := fun x : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))} ↦
            coverBump (6 * (M * L ^ j)) c x.1.1
        IsUnit Δ ∧ IsUnit Δl ∧
        Ring.inverse Δ * (cutoffDiagonal χ * cutoffDiagonal χ) -
            cutoffDiagonal χ * chartInverse σ Δl * cutoffDiagonal χ =
          Ring.inverse Δ * ⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N 1 M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ κ ↦
        (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω U Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) ∧
    (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ κ ↦
        (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)) : ℝ) ≤
      c₃ * (L : ℝ) ^ 2 / M := by
  obtain ⟨c₁, r₁, t₁, ϱ₁, ε₁, -, -, ht₁, hε₁, H₁⟩ :=
    exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨c₃, t₃, ϱ₃, ε₃, -, ht₃, hε₃, H₃⟩ :=
    exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le ι κ hL ha
  obtain ⟨ϱ₂, ε₂, hε₂, H₂⟩ := exists_ringInverse_mul_coverBump_sq_sub_eq ι κ hL ha
  have hεpos : 0 < min (min ε₁ ε₃) ε₂ := lt_min (lt_min hε₁ hε₃) hε₂
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, -, hM5, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, -, hmarg, hU⟩ :=
    exists_nonconstant_isDomainSequence_one ι κ hL hμν (max (max ϱ₁ ϱ₃) ϱ₂) hεpos 0 0
  have h1 : ϱ₁ ≤ max (max ϱ₁ ϱ₃) ϱ₂ := (le_max_left _ _).trans (le_max_left _ _)
  have h3 : ϱ₃ ≤ max (max ϱ₁ ϱ₃) ϱ₂ := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : ϱ₂ ≤ max (max ϱ₁ ϱ₃) ϱ₂ := le_max_right _ _
  refine ⟨c₁, r₁, c₃, min t₁ t₃, N, M, inferInstance, ϱ, Ω, U, lt_min ht₁ ht₃, hΩ, h0, hne, hout,
    hUne, hβ, ?_, ?_⟩
  · intro j hj hmj c hc Ωc σ Δ Δl χ
    exact H₂ N 1 M 1 M ϱ Ω hΩ h0 (by omega) hϱ13 (h2.trans hϱ) (h2.trans hA) (h2.trans hϱM)
      (one_dvd _) (by rwa [one_mul]) (one_dvd _) contourFamily isContourChoice_contourFamily U
      (min (min ε₁ ε₃) ε₂) hεpos.le (min_le_right _ _) hU j hj hmj c hc Ωc (fun _ ↦ rfl) σ rfl
  · intro D Ωl π Qm Ql K' h e h' e' t ht htt
    exact ⟨H₁ N 1 M 1 M ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (h1.trans hϱ) (h1.trans hA) (h1.trans hϱM)
      (one_dvd _) (by rwa [one_mul]) (one_dvd _) hmarg contourFamily isContourChoice_contourFamily
      U (min (min ε₁ ε₃) ε₂) hεpos.le ((min_le_left _ _).trans (min_le_left _ _)) hU
      D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) t ht (htt.trans (min_le_left _ _)),
      H₃ N 1 M 1 M ϱ Ω hΩ h0 hM5 hMN hN hML hϱ13 (h3.trans hϱ) (h3.trans hA) (h3.trans hϱM)
      (one_dvd _) (by rwa [one_mul]) (one_dvd _) hmarg contourFamily isContourChoice_contourFamily
      U (min (min ε₁ ε₃) ε₂) hεpos.le ((min_le_left _ _).trans (min_le_right _ _)) hU
      D rfl Ωl (fun _ _ ↦ rfl) π (fun _ ↦ rfl) t ht (htt.trans (min_le_right _ _))⟩

end BoundWitness

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.pow_mul_le_layerDist_of_layer_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pow_mul_le_layerDist_of_layer_le

/-- info: 'LatticeGauge.IsDomainSequence.sub_one_div_le_layerDist_of_coverCutoff_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.sub_one_div_le_layerDist_of_coverCutoff_ne_zero

/-- info: 'LatticeGauge.Multiscale.exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette

/-- info: 'LatticeGauge.Multiscale.two_mul_mul_le_div_two_mul_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.two_mul_mul_le_div_two_mul_sub_one

/--
info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le

/-- info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le

/-- info: 'LatticeGauge.Multiscale.exists_abs_coverCutoff_sub_le_mul_layerDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_abs_coverCutoff_sub_le_mul_layerDist

/--
info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le

/--
info: 'LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le

/--
info: 'LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_sum_one_sub_and_lie_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_weightedRowNorm_sum_one_sub_and_lie_le

/-- info: 'LatticeGauge.Multiscale.sqrt_sum_cell_norm_inv_mulVec_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sqrt_sum_cell_norm_inv_mulVec_sq_le

/-- info: 'LatticeGauge.Multiscale.exists_ringInverse_mul_coverBump_sq_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_ringInverse_mul_coverBump_sq_sub_eq
