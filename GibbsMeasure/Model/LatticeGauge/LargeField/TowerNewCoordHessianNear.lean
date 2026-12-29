/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordHessianCorrection

/-!
# The correction `Ξ` from the plaquettes near the positive layers

The local bound and the symmetry of `Ξ p q = ∑_c ∑_i φm c i (b.repr (D²Q_c(0)[e_p, e_q]))_i`
(`TowerNewCoordHessianCorrection`) at a field whose plaquettes are small only within `rP ℓ(y)` of
the sites `y` of positive layer: the row of a bond of level `0` is the coordinate of its link near
`0`, so its second jet vanishes, and a row of positive level reads only the plaquettes near its
corner.

* `towerNewCoord_self_eventuallyEq`, `fderiv_fderiv_towerNewCoord_sub_eq_zero`: the finest rows;
* `exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond_of_near`: a row of positive
  level;
* `exists_rows_towerNewCoord_of_near`: every row is symmetric and bounded;
* `exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near`,
  `exists_isHermitian_towerNewCoordHessian_of_near`: the sup form and the symmetry of `Ξ`.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The finest coordinate is the identity near `0`**: `towerNewCoord F W K Y = Y` for
`‖Y‖ < π`. -/
theorem towerNewCoord_self_eventuallyEq (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ}
    [NeZero L] [NeZero N] (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    towerNewCoord F W K =ᶠ[𝓝 0] id := by
  filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K) Real.pi_pos] with Y hY
  funext c
  have hc : ‖Y c‖ < Real.pi := (norm_le_pi_norm Y c).trans_lt (mem_ball_zero_iff.1 hY)
  simp only [towerNewCoord, towerNewAverage_of_le F W _ le_rfl, levelFieldN_self, twistField,
    mul_inv_cancel_right, id_eq]
  exact argSelfAdjoint_expUnitary hc

/-- **The second jet of a row of level `0` vanishes**: the row is linear near `0`. -/
theorem fderiv_fderiv_towerNewCoord_sub_eq_zero (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L N K : ℕ} [NeZero L] [NeZero N] (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {j : ℕ} (hj : j = 0) (y : ι → ZMod (towerSize L N K)) (μ : ι) :
    fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
      towerNewCoord F W (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩)) 0 = 0 := by
  subst hj
  change fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
    towerNewCoord F W K Y ⟨towerIndex L N K K y, μ⟩)) 0 = 0
  have hev : (fun Y : FineField ι A L N K ↦ towerNewCoord F W K Y ⟨towerIndex L N K K y, μ⟩)
      =ᶠ[𝓝 0] fun Y ↦ Y ⟨towerIndex L N K K y, μ⟩ :=
    (towerNewCoord_self_eventuallyEq F W).mono fun Y hY ↦ congrFun hY _
  have hconst : fderiv ℝ (fun Y : FineField ι A L N K ↦ Y ⟨towerIndex L N K K y, μ⟩) =
      fun _ ↦ fderiv ℝ (fun Y : FineField ι A L N K ↦ Y ⟨towerIndex L N K K y, μ⟩) 0 := by
    funext Y
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (⟨towerIndex L N K K y, μ⟩ :
        LatticeLink (ι → ZMod (towerSize L N K)) ι) Y).fderiv,
      (hasFDerivAt_apply (𝕜 := ℝ) (⟨towerIndex L N K K y, μ⟩ :
        LatticeLink (ι → ZMod (towerSize L N K)) ι) 0).fderiv]
  have h2 := (hev.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  rw [h2, hconst, fderiv_const_apply]

/-- **The second jet of a row of positive level from the plaquettes near the positive layers**:
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond` at a bond of a level `j ≥ 1`,
for a field whose plaquettes are small only within `rP ℓ(y)` of the sites `y` of positive layer,
`rP ≥ d + 2` (`norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near`). -/
theorem exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond_of_near
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → (Fintype.card ι + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ {rP : ℝ}, (Fintype.card ι : ℝ) + 2 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ {j : ℕ}, 1 ≤ j → j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
        {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
      AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) 0 ∧
      ∀ u δ : FineField ι A L N K,
        ‖fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
            towerNewCoord contourFamily W (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩)) 0 u δ‖ ≤
          C * ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
            ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              if towerIndex L N K (K - j) l.site ∈
                  ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                    Finset _) ∧
                towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                  ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                    Finset _) then u l else 0‖ *
            blockPairSum (towerIndex L N K (K - j)) (fun b ↦ ‖δ b‖)
              ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨α₀, hα₀, C, hC, ν₁, H⟩ :=
    exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  refine ⟨α₀ / (L : ℝ) ^ 2, div_pos hα₀ (by positivity), C, hC, ν₁,
    fun N K _ hN k Ω ϱ hΩ hϱ hsep W α hα hαα rP hrP hU j hj1 hjK S y μ hb ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ α₀ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hcs : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j) (by rw [hKj]; exact hb.1)
  have hpl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist (towerCorner L N K (K - j) (towerIndex L N K (K - j) y)) p.site ≤
        (Fintype.card ι + 1) * (L : ℝ) ^ (K - (K - j)) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        (L : ℝ) ^ 2 * α / layerScale L j
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 := by
    intro p hp
    rw [hcs, hKj, torusDist_comm] at hp
    have h := norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near hΩ hsep (by omega)
      (R := (Fintype.card ι : ℝ) + 1) (by positivity) ((le_of_eq (by ring)).trans hϱ) hα
      ((le_of_eq (by ring)).trans hrP) hU hj1 hb p hp
    rw [layerScale, layer_const_univ]
    exact h
  have key := H N K hN j (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K))))
    (fun _ _ _ ↦ subset_rfl) (2 * (Fintype.card ι + 1) * L) le_rfl
    (fun _ _ _ x hx ↦ absurd (Finset.mem_univ x) hx) W ((L : ℝ) ^ 2 * α) (by positivity) hLα
    (K - j) (Nat.sub_le K j) ⟨towerIndex L N K (K - j) y, μ⟩
    (towerCorner L N K (K - j) (towerIndex L N K (K - j) y)) (Or.inl rfl)
    (le_of_eq (by rw [layer_const_univ, hKj])) hpl
  rw [hKj] at key
  exact key

/-- **Every row of the levels from the plaquettes near the positive layers**: the second jet at
`0` of the row of a bond `c` of the levels is symmetric and has the row bound of
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond`; at the level `0` it vanishes
(`fderiv_fderiv_towerNewCoord_sub_eq_zero`). -/
theorem exists_rows_towerNewCoord_of_near [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ}, k ≤ K → ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → (Fintype.card ι + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ {rP : ℝ}, (Fintype.card ι : ℝ) + 2 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      (∀ u δ : FineField ι A L N K,
        fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
            towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
              ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)) 0 u δ =
          fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
            towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
              ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)) 0 δ u) ∧
      ∀ u δ : FineField ι A L N K,
        ‖fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
            towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
              ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)) 0 u δ‖ ≤
          C * ((((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ))⁻¹ * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) *
            ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              if towerIndex L N K (K - (c.1.1.1 : ℕ)) l.site ∈
                  ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
                    towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} :
                    Finset _) ∧
                towerIndex L N K (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) ∈
                  ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
                    towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} :
                    Finset _) then u l else 0‖ *
            blockPairSum (towerIndex L N K (K - (c.1.1.1 : ℕ))) (fun b ↦ ‖δ b‖)
              ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ := by
  obtain ⟨α₀, hα₀, C, hC, ν₁, HB⟩ :=
    exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond_of_near (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, ν₁, fun N K _ hN k hkK Ω ϱ hΩ hϱ hsep W α hα hαα rP hrP hU c ↦ ?_⟩
  by_cases h0 : (c.1.1.1 : ℕ) = 0
  · have hz := fderiv_fderiv_towerNewCoord_sub_eq_zero contourFamily W h0 c.1.1.2 c.1.2
    refine ⟨fun u δ ↦ by simp only [hz, _root_.zero_apply], fun u δ ↦ ?_⟩
    simp only [hz, _root_.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (by positivity)) (norm_nonneg _))
      (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) _)
  · have h := HB N K hN hΩ hϱ hsep W α hα hαα hrP hU (Nat.one_le_iff_ne_zero.2 h0)
      ((Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK) c.2
    exact ⟨fun u δ ↦ h.1.contDiffAt.isSymmSndFDerivAt_of_omega u δ, h.2⟩

open scoped _root_.Matrix in
/-- **The sup form of `Ξ` from the plaquettes near the positive layers**: the bound of
`exists_norm_euclideanField_towerNewCoordHessian_mulVec_le` (the same constant) at a field whose
plaquettes are small only within `rP ℓ(y)` of the sites `y` of positive layer, `rP ≥ d + 2`. -/
theorem exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near {κ : Type*}
    [Fintype κ] [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ CΞ ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ}, k ≤ K → ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ {rP : ℝ}, (Fintype.card ι : ℝ) + 2 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ (φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ)
        (Bφ : ℝ), 0 ≤ Bφ →
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) →
      ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) *ᵥ v) x‖ ≤
          CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
            ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
                2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1},
              ‖euclideanField v b'.1‖ := by
  obtain ⟨α₀, hα₀, C, hC, ν₁, HR⟩ := exists_rows_towerNewCoord_of_near (ι := ι) (A := A) hL
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  obtain ⟨cb, hcb0, hcb⟩ : ∃ cb : ℝ, 0 ≤ cb ∧
      ∀ (w : selfAdjoint A) (i : κ), |b.repr w i| ≤ cb * ‖w‖ := by
    refine ⟨∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖,
      Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _, fun w i ↦ ?_⟩
    have h1 : |b.repr w i| ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖w‖ := by
      have := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm w
      rwa [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Real.norm_eq_abs]
        at this
    exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun i ↦ ‖LinearMap.toContinuousLinearMap (b.coord i)‖)
      (fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (Finset.mem_univ i)) (norm_nonneg _))
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hq : 0 < 1 - ((L : ℝ)⁻¹) ^ 2 :=
    sub_pos.2 (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hL1) (by norm_num))
  refine ⟨α₀, hα₀, Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) ^ 2) *
    (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      hcb0) hC) (sq_nonneg _))) (div_nonneg (by positivity) hq.le), ν₁,
    fun N K _ hN k hkK Ω ϱ hΩ hϱ hsep W α hα hαα rP hrP hU φm Bφ hBφ hφ v x ↦ ?_⟩
  have hϱ' : ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    linarith
  have hrows := HR N K hN hkK hΩ hϱ' hsep W α hα hαα hrP hU
  exact norm_euclideanField_rowHessian_mulVec_le_of_rows b hcb0 hcb hL hkK hΩ hϱ hsep
    (fun c ↦ fderiv ℝ (fun Yf : FineField ι A L N K ↦ fderiv ℝ (fun Y : FineField ι A L N K ↦
      towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf) 0)
    (fun c u δ ↦ (hrows c).1 u δ) hC (fun c u δ ↦ (hrows c).2 u δ) φm hBφ hφ v x

open scoped _root_.Matrix in
/-- **`Ξ` is Hermitian for a real multiplier, from the plaquettes near the positive layers**:
`exists_isHermitian_towerNewCoordHessian` at a field whose plaquettes are small only within
`rP ℓ(y)` of the sites `y` of positive layer, `rP ≥ d + 2`. -/
theorem exists_isHermitian_towerNewCoordHessian_of_near {κ : Type*} [Fintype κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ}, k ≤ K → ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ {rP : ℝ}, (Fintype.card ι : ℝ) + 2 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      (∀ c i, star (φm c i) = φm c i) →
        (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)).IsHermitian := by
  obtain ⟨α₀, hα₀, C, -, ν₁, HR⟩ := exists_rows_towerNewCoord_of_near (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ν₁, fun N K _ hN k hkK Ω ϱ hΩ hϱ hsep W α hα hαα rP hrP hU φm hreal ↦ ?_⟩
  have hrows := HR N K hN hkK hΩ hϱ hsep W α hα hαα hrP hU
  exact isHermitian_rowHessianMatrix_of_symm b
    (fun c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
      fderiv ℝ (fun Yf : FineField ι A L N K ↦ fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf) 0)
    (fun c u δ ↦ (hrows c).1 u δ) φm hreal

/-- info:
'LatticeGauge.towerNewCoord_self_eventuallyEq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.towerNewCoord_self_eventuallyEq

/-- info:
'LatticeGauge.fderiv_fderiv_towerNewCoord_sub_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.fderiv_fderiv_towerNewCoord_sub_eq_zero

/-- info:
'LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond_of_near

/-- info:
'LatticeGauge.exists_rows_towerNewCoord_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_rows_towerNewCoord_of_near

/-- info:
'LatticeGauge.exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near

/-- info:
'LatticeGauge.exists_isHermitian_towerNewCoordHessian_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_isHermitian_towerNewCoordHessian_of_near

end LatticeGauge
