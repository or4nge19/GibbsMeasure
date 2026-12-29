/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMajorant

/-!
# The majorant of the linearised contour gauges

The contour variable of depth `m` is the product of the steps of the levels `K - m + 1, …, K`
(`averageFrame`, `averageStep`), each the transport by the averaged field of its level along an
axial word of at most `d L` links. Its right-trivialised derivative, the linearised contour gauge
`σ_m(U) Y` (`contourSliceDeriv`), is therefore bounded by the **frame-product derivative bound**

  `‖σ_m(U) Y (x)‖ ≤ ∑_{j < m} |Γ_j| sup_c ‖Q_{K-j}(U) Y (c)‖ ≤ d L ∑_{j < m} sup ‖Q_{K-j}(U) Y‖`

(`exists_norm_contourSliceDeriv_le`), at every background whose loops of every level are near
`1`: the averaged field of level `i` of `exp (i Y) U` is `exp (i Q_i Y + o(Y))` times that of `U`
(`levelFieldN_twistField_eq`), a transport of a twisted field moves by at most the length of the
word times the twist (`norm_coe_pathHolonomy_twistField_sub_le`), and the derivative of the
argument at `1` is the identity (`exists_log_fderiv`).

With the tower majorant (M2) at the constant curvature backgrounds this gives the **Q′ majorant**
(`exists_curvatureBackground_contourSlice_bound`):
`‖σ_m(U_s) Y‖ ≤ d L / (L - 1) · exp ((C_S / L + C κ) / (L - 1)) · r L^{m-K}`, uniformly in `K`, `m`
and the volume.
-/

@[expose] public section

open Filter Topology Finset Complex

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### Transports of twisted fields -/

section Twist

variable {X : Type*} [AddGroup X] (e : ι → X)

omit [Fintype ι] [LinearOrder ι] in
/-- **A step of a twisted field moves by at most the twist**. -/
theorem norm_coe_stepTransport_twistField_sub_le (V : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → selfAdjoint A) {η : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ η) (x : X)
    (s : ι × Bool) :
    ‖((stepTransport e (twistField V Z) x s : unitary A) : A) -
        (stepTransport e V x s : unitary A)‖ ≤ η := by
  obtain ⟨μ, _ | _⟩ := s
  · set l : LatticeLink X ι := ⟨x - e μ, μ⟩
    have hs : ((stepTransport e (twistField V Z) x (μ, false) : unitary A) : A) =
        ((V l)⁻¹ : unitary A) * ((selfAdjoint.expUnitary (Z l))⁻¹ : unitary A) := by
      simp [stepTransport, twistField, mul_inv_rev, l]
    have hs0 : ((stepTransport e V x (μ, false) : unitary A) : A) = ((V l)⁻¹ : unitary A) := by
      simp [stepTransport, l]
    have hinv : (((selfAdjoint.expUnitary (Z l))⁻¹ : unitary A) : A) - 1 =
        star (((selfAdjoint.expUnitary (Z l) : unitary A) : A) - 1) := by
      rw [star_sub, star_one, ← Unitary.coe_star, Unitary.star_eq_inv]
    rw [hs, hs0, ← mul_sub_one, CStarRing.norm_coe_unitary_mul, hinv, norm_star]
    exact (Unitary.norm_expUnitary_sub_one_le _).trans (hZ _)
  · simp only [stepTransport, twistField, ↓reduceIte, Submonoid.coe_mul]
    rw [← sub_one_mul, CStarRing.norm_mul_coe_unitary]
    exact (Unitary.norm_expUnitary_sub_one_le _).trans (hZ _)

omit [Fintype ι] [LinearOrder ι] in
/-- **A transport of a twisted field moves by at most the length times the twist.** -/
theorem norm_coe_pathHolonomy_twistField_sub_le (V : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → selfAdjoint A) {η : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ η) (x : X)
    (w : List (ι × Bool)) :
    ‖((pathHolonomy e (twistField V Z) x w : unitary A) : A) -
        (pathHolonomy e V x w : unitary A)‖ ≤ w.length * η := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, pathHolonomy_cons]
    refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
    have h1 := norm_coe_stepTransport_twistField_sub_le e V Z hZ x s
    have h2 := ih (stepTarget e x s)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end Twist

/-! ### The averaged fields of a twisted field -/

section Level

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The averaged field of level `i` of `exp (i Y) U`** is the averaged field of `U` twisted by the
coordinate `levelCoord U i Y`, where the two are within `2` of each other. -/
theorem levelFieldN_twistField_eq (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (i : ℕ) (Y : FineField ι A L N K)
    (h2 : ∀ c, ‖((levelFieldN A L N K (twistField U Y) i c *
      (levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ < 2) :
    levelFieldN A L N K (twistField U Y) i =
      twistField (levelFieldN A L N K U i) (levelCoord U i Y) := by
  funext c
  change _ = selfAdjoint.expUnitary (Unitary.argSelfAdjoint
    (levelFieldN A L N K (twistField U Y) i c * (levelFieldN A L N K U i c)⁻¹)) * _
  rw [expUnitary_argSelfAdjoint (h2 c), inv_mul_cancel_right]

omit [NeZero N] in
/-- **The contour variable of `exp (i Y) U` moves by the frame-product bound**: if the coordinates
of the levels are at most `η`, the contour variable of depth `m` moves by at most
`d L ∑_{j < m} η (K - j)` (the step `j` reads the level `K - (j + 1) + 1 = K - j`). -/
theorem norm_coe_averageFrame_twistField_sub_le (o : List ι) (ho : o.Nodup)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {η : ℕ → ℝ} (hη : ∀ i ≤ K, ∀ c, ‖levelCoord U i Y c‖ ≤ η i) (hη0 : ∀ i, 0 ≤ η i)
    (h2 : ∀ i ≤ K, ∀ c, ‖((levelFieldN A L N K (twistField U Y) i c *
      (levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ < 2)
    {m : ℕ} (hm : m ≤ K) (x : ι → ZMod (towerSize L N K)) :
    ‖((averageFrame A L N K o (twistField U Y) m x : unitary A) : A) -
        (averageFrame A L N K o U m x : unitary A)‖ ≤
      ∑ j ∈ range m, (Fintype.card ι * L : ℕ) * η (K - (j + 1) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [averageFrame_succ, averageFrame_succ, sum_range_succ]
    refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
    have hstep : ‖((averageStep A L N K o (twistField U Y) (K - (m + 1)) x : unitary A) : A) -
        (averageStep A L N K o U (K - (m + 1)) x : unitary A)‖ ≤
          (Fintype.card ι * L : ℕ) * η (K - (m + 1) + 1) := by
      rw [averageStep, averageStep, levelFieldN_twistField_eq U _ Y (h2 _ (by omega))]
      refine (norm_coe_pathHolonomy_twistField_sub_le _ _ _ (fun c ↦ hη _ (by omega) c) _ _).trans
        ?_
      have hlen := length_axialWord_le ho (L := L) fun ν ↦
        natAbs_torusBlockOffset_le (L := L) (N := towerSize L N (K - (m + 1)))
          (towerIndex L N K (K - (m + 1) + 1) x) ν
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (hη0 _)
    have := ih (by omega)
    linarith

end Level

/-! ### The frame-product derivative bound -/

section Derivative

/-- **The frame-product derivative bound**: there is `r > 0` such that at every background whose
loops of every level are within `r` of `1`, for every depth `m ≤ K`, every ordering `o` of the
directions and every `Y`, if `‖Q_i(U) Y (c)‖ ≤ η i` at the levels `i ≤ K`, then
`‖σ_m(U) Y (x)‖ ≤ d L ∑_{j < m} η (K - j)`. -/
theorem exists_norm_contourSliceDeriv_le (L : ℕ) [NeZero L] :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ {m : ℕ}, m ≤ K → ∀ (Y : FineField ι A L N K) {η : ℕ → ℝ}, (∀ i, 0 ≤ η i) →
        (∀ i ≤ K, ∀ c, ‖(towerAverageDeriv U i Y c : A)‖ ≤ η i) →
        ∀ x, ‖(contourSliceDeriv o U m Y x : A)‖ ≤
          ∑ j ∈ range m, (Fintype.card ι * L : ℕ) * η (K - j) := by
  obtain ⟨r₁, hr₁, H₁⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨r₂, hr₂, H₂⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨ℓ, rℓ, Cℓ, hrℓ, hℓ, hid, hargℓ⟩ := exists_log_fderiv (A := A)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U hU o ho ho' m hm Y η hη0 hη x ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  -- the line through `Y`
  have hline : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  -- the derivative of the contour coordinate along the line
  have hσ : HasFDerivAt (contourCoord o U m) (contourSliceDeriv o U m) 0 :=
    (analyticAt_contourCoord o U hr₁ (fun hf h₀ ↦ H₁ hf h₀) hU₁ hm).differentiableAt.hasFDerivAt
  have hevx : HasDerivAt (fun t : ℝ ↦ ((contourCoord o U m (t • Y) x : selfAdjoint A) : A))
      ((contourSliceDeriv o U m Y x : selfAdjoint A) : A) 0 := by
    have hσ' : HasFDerivAt (contourCoord o U m) (contourSliceDeriv o U m) ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hσ
    have h := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
      (E := (ι → ZMod (towerSize L N K)) → selfAdjoint A) (0 : ℝ) hσ' hline
    exact (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι → ZMod (towerSize L N K) ↦
        selfAdjoint A) x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  -- the frame of the twisted field along the line
  set W := averageFrame A L N K o U m x
  set G : ℝ → unitary A := fun t ↦ W⁻¹ * averageFrame A L N K o (twistField U (t • Y)) m x
  have hF : ∀ l, AnalyticAt ℝ (fun t : ℝ ↦ (twistField U (t • Y) l : A)) 0 := fun l ↦
    (analyticAt_coe_twistField U l ((0 : ℝ) • Y)).comp_of_eq
      (f := fun t : ℝ ↦ t • Y) (analyticAt_id.smul analyticAt_const) rfl
  have hF0 : TowerLoopsNear A L N K r₂ (twistField U ((0 : ℝ) • Y)) := by
    rwa [zero_smul, twistField_zero]
  have hGan : AnalyticAt ℝ (fun t ↦ (G t : A)) 0 := by
    simp only [G, Submonoid.coe_mul]
    exact analyticAt_const.mul (analyticAt_coe_averageFrame_of_arg o (fun hf h₀ ↦ H₂ hf h₀) hF
      hF0 hm x)
  set G' := deriv (fun t ↦ (G t : A)) 0
  have hG : HasDerivAt (fun t ↦ (G t : A)) G' 0 := hGan.differentiableAt.hasDerivAt
  have hG0 : G 0 = 1 := by simp [G, W, twistField_zero]
  have harg := hasDerivAt_argSelfAdjoint_comp hℓ hargℓ hG (by rw [hG0]; simpa using hrℓ)
  rw [hG0, OneMemClass.coe_one, hid, ContinuousLinearMap.id_apply] at harg
  have hσG : ((contourSliceDeriv o U m Y x : selfAdjoint A) : A) = -(I • G') :=
    hevx.unique harg
  rw [hσG, norm_neg, norm_smul, Complex.norm_I, one_mul]
  -- the derivative of the frame by the frame-product bound
  set S : ℝ := ∑ j ∈ range m, ((Fintype.card ι * L : ℕ) : ℝ) * η (K - (j + 1) + 1)
  have hS : ∑ j ∈ range m, ((Fintype.card ι * L : ℕ) : ℝ) * η (K - j) = S :=
    sum_congr rfl fun j hj ↦ by
      have : K - (j + 1) + 1 = K - j := by have := mem_range.1 hj; omega
      rw [this]
  rw [hS]
  set D : ℝ := ∑ j ∈ range m, ((Fintype.card ι * L : ℕ) : ℝ)
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε' := ε / (D + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  -- the coordinates of the levels, eventually
  have hcoord : ∀ i ≤ K, ∀ c, ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖levelCoord U i (t • Y) c‖ ≤ (η i + ε') * ‖t‖ := by
    intro i hi c
    have hQ : HasFDerivAt (levelCoord U i) (towerAverageDeriv U i) 0 :=
      hasFDerivAt_levelCoord
        (analyticAt_levelCoord U hr₁ (fun hf h₀ ↦ H₁ hf h₀) hU₁ hi).differentiableAt
    have hQ' : HasFDerivAt (levelCoord U i) (towerAverageDeriv U i) ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hQ
    have h := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦ selfAdjoint A) c).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
          (F := FineField ι A L N K)
          (E := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) (0 : ℝ) hQ' hline)
    have h0 : levelCoord U i ((0 : ℝ) • Y) c = 0 := by
      simp only [zero_smul, levelCoord_zero, Pi.zero_apply]
    filter_upwards [h.isLittleO.bound hε'] with t ht
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, sub_zero] at ht
    rw [h0, sub_zero] at ht
    have h1 : ‖levelCoord U i (t • Y) c‖ ≤ ‖t • towerAverageDeriv U i Y c‖ + ε' * ‖t‖ := by
      have := norm_sub_norm_le (levelCoord U i (t • Y) c) (t • towerAverageDeriv U i Y c)
      linarith
    rw [norm_smul] at h1
    have h2 : ‖towerAverageDeriv U i Y c‖ ≤ η i := hη i hi c
    have h3 : ‖t‖ * ‖towerAverageDeriv U i Y c‖ ≤ ‖t‖ * η i :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    nlinarith [norm_nonneg t]
  have h2ev : ∀ i ≤ K, ∀ c, ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖((levelFieldN A L N K (twistField U (t • Y)) i c *
        (levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ < 2 := by
    intro i hi c
    have hc : ContinuousAt (fun t : ℝ ↦ ‖((levelFieldN A L N K (twistField U (t • Y)) i c *
        (levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖) 0 := by
      simp only [Submonoid.coe_mul]
      exact (((analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H₂ hf h₀) hF hF0 hi
        c).continuousAt.mul continuousAt_const).sub continuousAt_const).norm
    refine hc.eventually (gt_mem_nhds ?_)
    simp [twistField_zero]
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ range (K + 1), ∀ c,
      ‖levelCoord U i (t • Y) c‖ ≤ (η i + ε') * ‖t‖ ∧
      ‖((levelFieldN A L N K (twistField U (t • Y)) i c *
        (levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ < 2 := by
    refine (Filter.eventually_all_finset _).2 fun i hi ↦ Filter.eventually_all.2 fun c ↦ ?_
    have hiK : i ≤ K := Nat.lt_succ_iff.1 (mem_range.1 hi)
    exact (hcoord i hiK c).and (h2ev i hiK c)
  have hlip : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(G t : A) - G 0‖ ≤ (S + ε' * D) * ‖t - 0‖ := by
    filter_upwards [hall] with t ht
    rw [hG0, OneMemClass.coe_one, sub_zero]
    have hframe := norm_coe_averageFrame_twistField_sub_le o ho U (t • Y)
      (η := fun i ↦ (η i + ε') * ‖t‖)
      (fun i hi c ↦ (ht i (mem_range.2 (Nat.lt_succ_of_le hi)) c).1)
      (fun i ↦ mul_nonneg (by linarith [hη0 i]) (norm_nonneg t))
      (fun i hi c ↦ (ht i (mem_range.2 (Nat.lt_succ_of_le hi)) c).2) hm x
    have e : (G t : A) - 1 = (W⁻¹ : unitary A) *
        ((averageFrame A L N K o (twistField U (t • Y)) m x : A) - W) := by
      have hW1 : ((W⁻¹ : unitary A) : A) * (W : A) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
      simp only [G, Submonoid.coe_mul, mul_sub, hW1]
    rw [e, CStarRing.norm_coe_unitary_mul]
    refine hframe.trans (le_of_eq ?_)
    simp only [S, D, sum_mul, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hη0 _)
  have hle := hG.le_of_lip' (by positivity) hlip
  have hε'D : ε' * D ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end Derivative

/-! ### The Q′ majorant at the constant curvature backgrounds -/

section Background

variable [Nonempty ι]

/-- **The Q′ majorant at the constant curvature backgrounds**: with the constants of the tower
majorant (M2, `exists_curvatureBackground_tower_bounds`), for `κ = |s| Θ ‖t₀‖ L^{2K} ≤ κ₀` and a
fluctuation `Y` with `‖Y(l)‖ ≤ r L^{-K}` and `‖h^{U_s}_{∂p}(Y)‖ ≤ r L^{-2K}`, the linearised
contour gauge of depth `m ≤ K` is at most `d L / (L - 1) · exp ((C_S / L + C κ) / (L - 1)) ·
r L^{m-K}`, uniformly in `K`, `m` and the volume. -/
theorem exists_curvatureBackground_contourSlice_bound (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ (Y : FineField ι A L N K) {r : ℝ}, 0 ≤ r →
        (∀ l, ‖(Y l : A)‖ ≤ r * ((L : ℝ) ^ K)⁻¹) →
        (∀ p, ‖covariantCurlC (Pi.single · 1) (curvatureBackground L N K t₀ θ c s)
          (fun l ↦ (Y l : A)) p‖ ≤ r * (((L : ℝ) ^ K)⁻¹) ^ 2) →
        ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ {m : ℕ}, m ≤ K → ∀ x,
          ‖(contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y x : A)‖ ≤
            (Fintype.card ι * L : ℕ) / (L - 1) *
              Real.exp ((linkStokesConstant ι L / L + C * (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2)) *
                (1 / (L - 1))) * r * ((L : ℝ) ^ m * ((L : ℝ) ^ K)⁻¹) := by
  obtain ⟨C, κ₁, hC, hκ₁, H⟩ := exists_curvatureBackground_tower_bounds (ι := ι) (A := A) L hL
  obtain ⟨rσ, hrσ, Hσ⟩ := exists_norm_contourSliceDeriv_le (ι := ι) (A := A) L
  set m' : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  set Cl : ℝ := loopFluxConst ι L
  have hCl0 : 0 ≤ Cl := loopFluxConst_nonneg L
  refine ⟨C, min κ₁ (min (rσ / (m' + 1) / 2) (Real.pi / (2 * (Cl + 1)))), hC,
    lt_min hκ₁ (lt_min (half_pos (div_pos hrσ (by positivity))) (by positivity)),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ Y r hr hl hc o ho ho' m hm x ↦ ?_⟩
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  set κ := |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  set U := curvatureBackground L N K t₀ θ c s
  set E := Real.exp ((linkStokesConstant ι L / L + C * κ) * (1 / (L - 1)))
  -- the loops of every level are within `rσ`
  have hκr : κ < rσ / (m' + 1) := (hκ.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
    (half_lt_self (div_pos hrσ (by positivity)))
  have hκπ : κ ≤ Real.pi / (2 * (Cl + 1)) :=
    hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLpow : ∀ d ≤ K, ((L : ℝ) ^ 2) ^ d ≤ ((L : ℝ) ^ K) ^ 2 := fun d hd ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hL1.le (by omega)
  have hloops : TowerLoopsNear A L N K rσ U := towerLoopsNear_of_plaquettes U hκ0 hκr
    fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ hκπ hj
      p).trans (by
        have h1 := hLpow (K - j) (Nat.sub_le K j)
        have h3 : 0 ≤ |s| * Θ * ‖t₀‖ := by positivity
        rw [hκdef]
        nlinarith)
  -- the linearised averages of every level, by M2
  set η : ℕ → ℝ := fun i ↦ E * r * (((L : ℝ) ^ K)⁻¹ * L ^ (K - i))
  have hη0 : ∀ i, 0 ≤ η i := fun i ↦ by positivity
  have hη : ∀ i ≤ K, ∀ b, ‖(towerAverageDeriv U i Y b : A)‖ ≤ η i := fun i hi b ↦
    (H N K hN t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _)) Y hr hl hc hi).1 b
  refine (Hσ N K U hloops o ho ho' hm Y hη0 hη x).trans ?_
  -- the geometric sum
  have hsum : ∑ j ∈ range m, ((Fintype.card ι * L : ℕ) : ℝ) * η (K - j) =
      (Fintype.card ι * L : ℕ) * (E * r * ((L : ℝ) ^ K)⁻¹) * ∑ j ∈ range m, (L : ℝ) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have : K - (K - j) = j := by have := mem_range.1 hj; omega
    simp only [η, this]
    ring
  have hgeom : ∑ j ∈ range m, (L : ℝ) ^ j ≤ (L : ℝ) ^ m / (L - 1) := by
    rw [geom_sum_eq hL1.ne', div_le_div_iff_of_pos_right (by linarith)]
    linarith
  rw [hsum]
  have hA : (0 : ℝ) ≤ (Fintype.card ι * L : ℕ) * (E * r * ((L : ℝ) ^ K)⁻¹) := by positivity
  calc ((Fintype.card ι * L : ℕ) : ℝ) * (E * r * ((L : ℝ) ^ K)⁻¹) * ∑ j ∈ range m, (L : ℝ) ^ j
      ≤ ((Fintype.card ι * L : ℕ) : ℝ) * (E * r * ((L : ℝ) ^ K)⁻¹) * ((L : ℝ) ^ m / (L - 1)) :=
        mul_le_mul_of_nonneg_left hgeom hA
    _ = _ := by ring

end Background

end LatticeGauge

