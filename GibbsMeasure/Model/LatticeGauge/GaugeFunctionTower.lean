/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionGradient
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAnalytic
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing

/-!
# The tower of averages of gauge transformations

T. Bałaban, CMP 98 (1985), Section F, Proposition 10 for `u₁ = 1`: at a unitary background `U`
with small plaquettes, the `k`-step average of a (complexified) gauge transformation `v` near `1`
with small gauge gradient (`iterGaugeTransformAverage`, CMP 98 (79)–(80): each step is the
average `gaugeTransformAverage` at the averaged field of that level) has gauge gradient and values
bounded uniformly in `k` and the volume, stays within `O(S)` of `v` at the iterated block centres,
and is analytic in `v` (`exists_iterGaugeTransformAverage_le`). The gauge gradients and the values
are stated with `GaugeGradientLE` (CMP 98 (177), both forms) and `GaugeValueLE` (CMP 98 (176)).

**One step at a unitary background** (`exists_gaugeTowerStep`, CMP 98 Proposition 9 for
`v₁ = 1`): the coarse background of the block average is `E V(y, str)` with `E` unitary
(`toUnits_torusBlockAverageMap`), the two routes around a contour differ by a conjugate of a loop
of the double-contour average (`pathHolonomy_append_inv_mul_eq`), and the loops are small when
the plaquettes are (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`). In the scaled
quantities of the spacing `η`, gradient `η a`, values `s` and plaquettes `η² b`, one step gives
gradient `L η (a + κ η)`, values `s + κ_s η a`, drift `‖v(y)⁻¹ ṽ(z) - 1‖ ≤ κ_d η a` and relative
transports within `ρ_l / 2` of `1` (`gaugeTowerStep_drift_le`), `ρ_l` a radius on which the
logarithm is analytic (exported, with `s₀ ≤ ρ_l / 2`).

**The tower** (`iterGaugeTransformAverage_le_of_gaugeTowerStep`): with
`S = towerSpacingSum L k η` the sum of the spacings traversed, the `k`-step average has gradient
at most `L^k η (a + κ S)` at the coarsest averaged field, values at most `s + κ_s a₀ S`, drift
`‖v(c_k z)⁻¹ ũ^k(z) - 1‖ ≤ e^{κ_d a₀ S} - 1` at the iterated block centres
`c_k = levelEmbed L N k 0` (`levelEmbed_succ_zero_apply`), and is analytic in every analytic
family through `v` (`analyticAt_gaugeTransformAverage` at each level); the background plaquettes
follow CMP 98 Proposition 1 in the scaled form `η² b ↦ (L η)² b e^{κ_b η}`
(`exists_plaquetteTowerStep`, from
`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`). Since
`S ≤ L^k η / (L - 1)` (`towerSpacingSum_le`), the gradient is at most
`a L^k η + κ (L^k η)² / (L - 1)`, the form of CMP 98 (203).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### Arithmetic -/

section Arithmetic

/-- `(1 + x)^m ≤ 1 + m x + 4^m x²` for `0 ≤ x ≤ 1`. -/
theorem one_add_pow_le_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m ≤ 1 + m * x + 4 ^ m * x ^ 2 := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
    have hm : (m : ℝ) ≤ 4 ^ m := by
      have : m < 4 ^ m := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this.le
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
    have h₁ : 4 ^ m * x ^ 3 ≤ 4 ^ m * x ^ 2 := mul_le_mul_of_nonneg_left hx3 h4
    have h₂ : (m : ℝ) * x ^ 2 ≤ 4 ^ m * x ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg x)
    have h₃ : 0 ≤ 4 ^ m * x ^ 2 := by positivity
    push_cast
    calc (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ _ _
      _ ≤ (1 + m * x + 4 ^ m * x ^ 2) * (1 + x) := by gcongr
      _ = 1 + (m + 1) * x + (m * x ^ 2 + 4 ^ m * x ^ 2 + 4 ^ m * x ^ 3) := by ring
      _ ≤ 1 + (m + 1) * x + 4 ^ (m + 1) * x ^ 2 := by
          have e : (4 : ℝ) ^ (m + 1) * x ^ 2 = 4 * (4 ^ m * x ^ 2) := by ring
          rw [e]
          linarith

/-- `(1 + x)^m - 1 ≤ (m + 4^m) x` for `0 ≤ x ≤ 1`. -/
theorem one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m - 1 ≤ (m + 4 ^ m) * x := by
  have h := one_add_pow_le_add_sq hx0 hx1 m
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have : (4 : ℝ) ^ m * x ^ 2 ≤ 4 ^ m * x := mul_le_mul_of_nonneg_left hx2 (by positivity)
  nlinarith

end Arithmetic

/-! ### Unitary backgrounds -/

section Unitary

omit [Fintype ι] [LinearOrder ι] in
/-- A unitary field is contractive both ways as a field of units. -/
theorem norm_toUnits_le_one {X : Type*} (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖(((Unitary.toUnits ∘ U) l : Aˣ) : A)‖ ≤ 1 ∧ ‖((((Unitary.toUnits ∘ U) l)⁻¹ : Aˣ) : A)‖ ≤ 1 :=
  ⟨norm_coe_unitary_le_one (U l), norm_coe_unitary_le_one (U l)⁻¹⟩

end Unitary

/-! ### The background of one step -/

section Background

/-- **The two routes around a contour** differ by a conjugate of the loop of the double-contour
average: `V(y, str ++ Γ)⁻¹ V(y, Γ ++ str) = W⁻¹ V(y, Γ ++ str ++ Γ⁻¹ ++ str⁻¹) W`,
`W = V(y, str) V(y + L e_μ, Γ)`. -/
theorem pathHolonomy_append_inv_mul_eq {X G : Type*} [AddCommGroup X] [Group G] {e : ι → X}
    (V : LatticeLink X ι → G) (y : X) (L : ℕ) (μ : ι) {n : ι → ℤ} {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    (pathHolonomy e V y (List.replicate L (μ, true) ++ Γ))⁻¹ *
        pathHolonomy e V y (Γ ++ List.replicate L (μ, true)) =
      (pathHolonomy e V y (List.replicate L (μ, true)) *
          pathHolonomy e V (pathEnd e y (List.replicate L (μ, true))) Γ)⁻¹ *
        pathHolonomy e V y (blockLoopWord L μ Γ Γ) *
        (pathHolonomy e V y (List.replicate L (μ, true)) *
          pathHolonomy e V (pathEnd e y (List.replicate L (μ, true))) Γ) := by
  set str := List.replicate L (μ, true) with hstr
  have h₁ : pathEnd e y (Γ ++ str) = pathEnd e (pathEnd e y str) Γ := by
    rw [pathEnd_append, hstr, pathEnd_replicate, pathEnd_replicate,
      pathEnd_of_mem_contourFamily hΓ, pathEnd_of_mem_contourFamily hΓ]
    abel
  have h₂ : pathEnd e y (Γ ++ str ++ FreeGroup.invRev Γ) = pathEnd e y str := by
    rw [pathEnd_append, h₁, pathEnd_invRev]
  have hloop : pathHolonomy e V y (blockLoopWord L μ Γ Γ) =
      pathHolonomy e V y (Γ ++ str) * (pathHolonomy e V (pathEnd e y str) Γ)⁻¹ *
        (pathHolonomy e V y str)⁻¹ := by
    have hw : blockLoopWord L μ Γ Γ = Γ ++ str ++ FreeGroup.invRev Γ ++ FreeGroup.invRev str :=
      rfl
    rw [hw, pathHolonomy_append, h₂, pathHolonomy_invRev, pathHolonomy_append, h₁,
      pathHolonomy_invRev]
  rw [hloop]
  simp only [pathHolonomy_append]
  group

variable {M : ℕ} [NeZero M]

/-- **The two routes are close at small plaquettes**: on the torus `(ℤ/M)^ι`, if the plaquettes
within `2 (d + 1) L + 1` of `y` are within `δ` of `1`, then
`‖V(y, str ++ Γ)⁻¹ V(y, Γ ++ str) - 1‖ ≤ (2 (d + 1) L)² δ` for the unitary field `V`. -/
theorem norm_routeHolonomy_sub_one_le_of_near {U : LatticeLink (ι → ZMod M) ι → unitary A}
    {δ : ℝ} (hδ : 0 ≤ δ) (y : ι → ZMod M) {L : ℕ}
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      torusDist p.site y ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (μ : ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    ‖(((pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) y
        (List.replicate L (μ, true) ++ Γ))⁻¹ *
      pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) y
        (Γ ++ List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
  have ht : (⟨n, Γ, Γ⟩ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) ∈ loopIndex L :=
    mem_loopIndex.2 ⟨hn, hΓ, hΓ⟩
  have hloop := norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ y hRM hp μ ht
  simp only [← map_pathHolonomy, ← map_inv, ← map_mul]
  rw [pathHolonomy_append_inv_mul_eq U y L μ hΓ, Unitary.val_toUnits_apply,
    CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]
  exact hloop

/-- **The coarse background of one step** as a field of units: `E V(y, str)`, `E` the
exponential of the generator of the double-contour average. -/
theorem toUnits_torusBlockAverageMap {L N : ℕ} (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) :
    Unitary.toUnits (torusBlockAverageMap L N U c) =
      Unitary.toUnits (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
        (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir⟩) *
        pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)) := by
  rw [torusBlockAverageMap, blockAverage, map_mul, map_pathHolonomy]

/-- **The exponential factor of one step is small at small plaquettes**:
`‖E - 1‖ ≤ π / 2 (2 (d + 1) L)² δ`. -/
theorem norm_expUnitary_blockAverageGenerator_sub_one_le {L N : ℕ} [NeZero L] [NeZero N]
    {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A} (c : LatticeLink (ι → ZMod N) ι)
    {δ : ℝ} (hδ : 0 ≤ δ) (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((Unitary.toUnits (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
        (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir⟩) : Aˣ) : A) - 1‖ ≤
      π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hL : 0 < L := NeZero.pos L
  have hY := norm_blockAverageGenerator_le_of_loop (e := fun μ ↦ Pi.single μ (1 : ZMod (L * N)))
    (U := U) hL (torusBlockCenter L N c.site) c.dir
    (fun t ht ↦ norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ _ hRM hp c.dir ht)
  rw [Unitary.val_toUnits_apply]
  exact (Unitary.norm_expUnitary_sub_one_le _).trans hY

end Background

/-! ### One step at a unitary background -/

section Step

/-- `c / M ≤ t` from `c / t ≤ M`. -/
theorem mul_inv_le_of_div_le {c t M : ℝ} (ht : 0 < t) (hM0 : 0 < M) (hM : c / t ≤ M) :
    c * M⁻¹ ≤ t := by
  rw [← div_eq_mul_inv, div_le_iff₀ hM0]
  rw [div_le_iff₀ ht] at hM
  linarith

/-- The arithmetic of the gauge gradient in `exists_gaugeTowerStep`. -/
theorem gaugeTowerStep_arith {L : ℕ} {K C₁ R2 s₀ a₀ b₀ η a s b : ℝ} (hL : (1 : ℝ) ≤ L)
    (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hR2 : 0 ≤ R2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ a₀) (ha₀ : a₀ ≤ 1) (hs0 : 0 ≤ s) (hs : s ≤ s₀) (hb0 : 0 ≤ b) (hb : b ≤ b₀) :
    ((1 + η * a) ^ L - 1) + K * ((C₁ * (η * a)) ^ 2 + s * (R2 * (η ^ 2 * b)) +
        (s + C₁ * (η * a)) * (π / 2 * (R2 * (η ^ 2 * b)))) ≤
      L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a₀ ^ 2 +
        K * (s₀ * R2 + (s₀ + C₁ * a₀) * (π / 2 * R2)) * b₀) / L * η) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have ha₀0 : 0 ≤ a₀ := ha0.trans ha
  have hηa0 : 0 ≤ η * a := mul_nonneg hη0 ha0
  have hηa1 : η * a ≤ 1 := by
    have := mul_le_mul hη1 (ha.trans ha₀) ha0 zero_le_one
    linarith
  have hηa : η * a ≤ a₀ := by
    have := mul_le_mul hη1 ha ha0 zero_le_one
    linarith
  have h1 := one_add_pow_le_add_sq hηa0 hηa1 L
  have hsq : (η * a) ^ 2 ≤ η ^ 2 * a₀ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha 2) (sq_nonneg η)
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
  have hπ : 0 ≤ π / 2 := by positivity
  have e : L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a₀ ^ 2 +
        K * (s₀ * R2 + (s₀ + C₁ * a₀) * (π / 2 * R2)) * b₀) / L * η) =
      L * (η * a) + η ^ 2 * ((4 ^ L + K * C₁ ^ 2) * a₀ ^ 2 +
        K * (s₀ * R2 + (s₀ + C₁ * a₀) * (π / 2 * R2)) * b₀) := by
    field_simp
  rw [e]
  have t1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 ^ L)
  have t2 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ K * C₁ ^ 2)
  have hb' : η ^ 2 * b ≤ η ^ 2 * b₀ := mul_le_mul_of_nonneg_left hb hη2
  have h₃ : s * (R2 * (η ^ 2 * b)) ≤ s₀ * (R2 * (η ^ 2 * b₀)) :=
    mul_le_mul hs (mul_le_mul_of_nonneg_left hb' hR2) (by positivity) (hs0.trans hs)
  have t3 := mul_le_mul_of_nonneg_left h₃ hK
  have h₄ : s + C₁ * (η * a) ≤ s₀ + C₁ * a₀ := add_le_add hs (mul_le_mul_of_nonneg_left hηa hC₁)
  have h₅ : π / 2 * (R2 * (η ^ 2 * b)) ≤ π / 2 * (R2 * (η ^ 2 * b₀)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' hR2) hπ
  have h₆ := mul_le_mul h₄ h₅ (by positivity)
    (add_nonneg (hs0.trans hs) (mul_nonneg hC₁ ha₀0))
  have t4 := mul_le_mul_of_nonneg_left h₆ hK
  linear_combination h1 + t1 + t2 + t3 + t4

/-- The arithmetic of the values in `exists_gaugeTowerStep`. -/
theorem gaugeTowerStep_values_arith {Cv C₁ a₀ η a s x : ℝ} (hCv : 0 ≤ Cv) (hx0 : 0 ≤ x)
    (hx : x ≤ C₁ * (η * a)) (hη1 : η ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ a₀)
    (hC₁ : 0 ≤ C₁) (hv : Cv * C₁ * a₀ ≤ 1) (hs : s ≤ 1) :
    s + (1 + s) * (Real.exp (Cv * x) - 1) ≤ s + 4 * Cv * C₁ * η * a := by
  have hηa : η * a ≤ a₀ := by
    have := mul_le_mul hη1 ha ha0 zero_le_one
    linarith
  have hCx : Cv * x ≤ Cv * C₁ * (η * a) := by
    have := mul_le_mul_of_nonneg_left hx hCv
    linarith
  have hCx1 : Cv * x ≤ 1 := by
    have : Cv * C₁ * (η * a) ≤ Cv * C₁ * a₀ :=
      mul_le_mul_of_nonneg_left hηa (mul_nonneg hCv hC₁)
    linarith
  have hCx0 : 0 ≤ Cv * x := mul_nonneg hCv hx0
  have hexp := Real.add_one_le_exp (Cv * x)
  have he := Real.abs_exp_sub_one_le (x := Cv * x) (by rw [abs_of_nonneg hCx0]; exact hCx1)
  rw [abs_of_nonneg hCx0, abs_of_nonneg (by linarith)] at he
  have he0 : 0 ≤ Real.exp (Cv * x) - 1 := by linarith
  have h₁ : (1 + s) * (Real.exp (Cv * x) - 1) ≤ 2 * (2 * (Cv * x)) :=
    mul_le_mul (by linarith) he he0 (by norm_num)
  linear_combination h₁ + 4 * hCx

/-- **One step of the tower at given constants** (the bounds of `exists_gaugeTowerStep`). -/
theorem gaugeTowerStep_le {L : ℕ} [NeZero L] {ρg K ρl C₁ Cv R2 a₀ s₀ b₀ : ℝ}
    (hgrad : ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (L N : ℕ) [NeZero L] [NeZero N]
      (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (v : (ι → ZMod (L * N)) → Aˣ)
      (z : ι → ZMod N) (μ : ι) (E Vc : Aˣ) (g s εH εE δ : ℝ), 0 ≤ g →
      (∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1) →
      (∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusDist l.site (torusBlockCenter L N z) ≤ Fintype.card ι * L + L →
        ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ g ∧
        ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ g) →
      (∀ x, torusDist x (torusBlockCenter L N z) ≤ Fintype.card ι * L + L →
        ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s) →
      (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖(((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z)
            (List.replicate L (μ, true) ++ Γ))⁻¹ * pathHolonomy (Pi.single · 1) V
              (torusBlockCenter L N z) (Γ ++ List.replicate L (μ, true)) : Aˣ) : A) - 1‖ ≤ εH) →
      Vc = E * pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z)
        (List.replicate L (μ, true)) →
      ‖((E⁻¹ : Aˣ) : A)‖ ≤ 1 → ‖(E : A) - 1‖ ≤ εE →
      (1 + g) ^ (Fintype.card ι * L + L) - 1 ≤ δ → δ ≤ ρg → s ≤ ρg → εH ≤ ρg → εE ≤ ρg →
      ‖(((gaugeTransformAverage F L N V v z)⁻¹ * Vc *
          gaugeTransformAverage F L N V v (z + Pi.single μ 1) * Vc⁻¹ : Aˣ) : A) - 1‖ ≤
          ((1 + g) ^ L - 1) + K * (δ ^ 2 + s * εH + (s + δ) * εE) ∧
        ‖((Vc * (gaugeTransformAverage F L N V v (z + Pi.single μ 1))⁻¹ * Vc⁻¹ *
          gaugeTransformAverage F L N V v z : Aˣ) : A) - 1‖ ≤
          ((1 + g) ^ L - 1) + K * (δ ^ 2 + s * εH + (s + δ) * εE))
    (hlog : ∀ a : A, ‖a - 1‖ < ρl → ‖NormedSpace.localLog ℂ A a‖ ≤ 2 / ρl * ‖a - 1‖)
    (hK : 0 ≤ K) (hρl : 0 < ρl)
    (hC₁ : C₁ = ((Fintype.card ι * L + L : ℕ) : ℝ) + 4 ^ (Fintype.card ι * L + L))
    (hCv : Cv = 2 / ρl) (hR2 : R2 = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2)
    (hs₀g : s₀ ≤ ρg) (hs₀ : s₀ ≤ 1 / 2) (ha₀1 : a₀ ≤ 1) (ha₀g : C₁ * a₀ ≤ ρg)
    (ha₀l : C₁ * a₀ ≤ ρl / 2) (ha₀v : Cv * C₁ * a₀ ≤ 1) (hb₀H : R2 * b₀ ≤ ρg)
    (hb₀E : π / 2 * R2 * b₀ ≤ ρg)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {N : ℕ} [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (v : (ι → ZMod (L * N)) → Aˣ) {η a s b : ℝ}
    (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ a₀) (hs0 : 0 ≤ s) (hs : s ≤ s₀) (hb0 : 0 ≤ b) (hb : b ≤ b₀)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
          ‖(((v l.site)⁻¹ * Unitary.toUnits (U l) * v (l.target (Pi.single · 1)) *
            (Unitary.toUnits (U l))⁻¹ : Aˣ) : A) - 1‖ ≤ η * a ∧
          ‖((Unitary.toUnits (U l) * (v (l.target (Pi.single · 1)))⁻¹ *
            (Unitary.toUnits (U l))⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ η * a)
    (hv : ∀ x, ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s) :
        (∀ c : LatticeLink (ι → ZMod N) ι,
          ‖(((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v c.site)⁻¹ *
            Unitary.toUnits (torusBlockAverageMap L N U c) *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v (c.target (Pi.single · 1)) *
            (Unitary.toUnits (torusBlockAverageMap L N U c))⁻¹ : Aˣ) : A) - 1‖ ≤
              L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a₀ ^ 2 +
                K * (s₀ * R2 + (s₀ + C₁ * a₀) * (π / 2 * R2)) * b₀) / L * η) ∧
          ‖((Unitary.toUnits (torusBlockAverageMap L N U c) *
            (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v (c.target (Pi.single · 1)))⁻¹ *
            (Unitary.toUnits (torusBlockAverageMap L N U c))⁻¹ *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v c.site : Aˣ) : A) - 1‖ ≤
              L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a₀ ^ 2 +
                K * (s₀ * R2 + (s₀ + C₁ * a₀) * (π / 2 * R2)) * b₀) / L * η)) ∧
        ∀ z, ‖((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z : Aˣ) : A) - 1‖ ≤
            s + 4 * Cv * C₁ * η * a ∧
          ‖(((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z)⁻¹ : Aˣ) : A) - 1‖ ≤
            s + 4 * Cv * C₁ * η * a := by
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hR20 : 0 ≤ R2 := by rw [hR2]; positivity
  have hCv0 : 0 < Cv := by rw [hCv]; positivity
  have hηa0 : 0 ≤ η * a := mul_nonneg hη0 ha0
  have hηa : η * a ≤ a₀ := by
    have := mul_le_mul hη1 ha ha0 zero_le_one
    linarith
  have hηa1 : η * a ≤ 1 := hηa.trans ha₀1
  have hs1 : s ≤ 1 / 2 := hs.trans hs₀
  have hsg : s ≤ ρg := hs.trans hs₀g
  have hδ : (1 + η * a) ^ (Fintype.card ι * L + L) - 1 ≤ C₁ * (η * a) := by
    rw [hC₁]; exact one_add_pow_sub_one_le hηa0 hηa1 _
  have hδg : C₁ * (η * a) ≤ ρg := (mul_le_mul_of_nonneg_left hηa hC₁0.le).trans ha₀g
  have hβ : 0 ≤ η ^ 2 * b := by positivity
  have hβb : η ^ 2 * b ≤ b₀ := by
    have : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1
    have := mul_le_mul this hb hb0 zero_le_one
    linarith
  have hεH : R2 * (η ^ 2 * b) ≤ ρg :=
    (mul_le_mul_of_nonneg_left hβb hR20).trans hb₀H
  have hεE : π / 2 * (R2 * (η ^ 2 * b)) ≤ ρg := by
    have := mul_le_mul_of_nonneg_left hβb (by positivity : (0 : ℝ) ≤ π / 2 * R2)
    linarith
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := hN
  have hRM : (2 * (2 * (Fintype.card ι + 1) * L + 1) : ℕ) ≤ L * N := hN
  have hpnear (y : ι → ZMod (L * N)) : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site y ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b :=
    fun p _ ↦ hp p
  have hpow : (1 + η * a) ^ (Fintype.card ι * L) ≤ (1 + η * a) ^ (Fintype.card ι * L + L) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
  have hx : (1 + η * a) ^ (Fintype.card ι * L) - 1 ≤ C₁ * (η * a) := by linarith
  have hx0 : 0 ≤ (1 + η * a) ^ (Fintype.card ι * L) - 1 := by
    rw [sub_nonneg]; exact one_le_pow₀ (by linarith)
  have hxρ : (1 + η * a) ^ (Fintype.card ι * L) - 1 ≤ ρl / 2 :=
    hx.trans ((mul_le_mul_of_nonneg_left hηa hC₁0.le).trans ha₀l)
  constructor
  · intro c
    have hVc := toUnits_torusBlockAverageMap U c
    have hE := norm_expUnitary_blockAverageGenerator_sub_one_le c hβ hRM
      (hpnear (torusBlockCenter L N c.site))
    have hEinv : ‖(((Unitary.toUnits (selfAdjoint.expUnitary ⟨_,
        blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L U (torusBlockCenter L N c.site)
          c.dir⟩))⁻¹ : Aˣ) : A)‖ ≤ 1 := by
      rw [Unitary.val_inv_toUnits_apply]
      exact norm_coe_unitary_le_one _
    have hH : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖(((pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true) ++ Γ))⁻¹ * pathHolonomy (Pi.single · 1)
            (Unitary.toUnits ∘ U) (torusBlockCenter L N c.site)
              (Γ ++ List.replicate L (c.dir, true)) : Aˣ) : A) - 1‖ ≤ R2 * (η ^ 2 * b) :=
      fun n hn Γ hΓ ↦ by
        rw [hR2]
        exact norm_routeHolonomy_sub_one_le_of_near hβ _ hRM
          (hpnear (torusBlockCenter L N c.site)) c.dir hn ((hF n).2 hΓ)
    have hE' : ‖((Unitary.toUnits (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
        (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir⟩) : Aˣ) : A) - 1‖ ≤
        π / 2 * (R2 * (η ^ 2 * b)) := by
      rw [hR2]; exact hE
    obtain ⟨h₁, h₂⟩ := hgrad F hF L N (Unitary.toUnits ∘ U) v c.site c.dir _ _ (η * a) s
      (R2 * (η ^ 2 * b)) (π / 2 * (R2 * (η ^ 2 * b))) (C₁ * (η * a)) hηa0
      (norm_toUnits_le_one U) (fun l _ ↦ hW l) (fun x _ ↦ hv x) hH hVc hEinv hE' hδ hδg hsg
      hεH hεE
    have harith := gaugeTowerStep_arith (L := L) (K := K) (C₁ := C₁) (R2 := R2) (s₀ := s₀)
      (b₀ := b₀) (by exact_mod_cast NeZero.one_le) hK hC₁0.le hR20 hη0 hη1 ha0 ha ha₀1 hs0 hs
      hb0 hb
    exact ⟨h₁.trans harith, h₂.trans harith⟩
  · intro z
    have hvals := norm_gaugeTransformAverage_sub_one_le hF (fun a ha ↦ hCv ▸ hlog a ha)
      hCv0.le (Unitary.toUnits ∘ U) v z hηa0 hs0 (norm_toUnits_le_one U) (fun l _ ↦ hW l)
      (hxρ.trans_lt (by linarith)) (hv _)
    have harith := gaugeTowerStep_values_arith hCv0.le hx0 hx hη1 ha0 ha hC₁0.le
      ha₀v (hs1.trans (by norm_num))
    exact ⟨hvals.1.trans harith, hvals.2.trans harith⟩


/-- **The relative transports and the drift of one step** (CMP 98 (184)): if the gauge gradient
of `v` is at most `η a` at a background contractive both ways, the relative transports from the
block centres are within `C₁ η a` of `1`, `C₁ = (d L + L) + 4^{d L + L}`, and
`‖v(y)⁻¹ ṽ(z) - 1‖ ≤ 2 C_v C₁ η a`, `C_v = 2 / ρ_l` the Lipschitz constant of the logarithm. -/
theorem gaugeTowerStep_drift_le {L : ℕ} [NeZero L] {ρl C₁ Cv a₀ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < ρl → ‖NormedSpace.localLog ℂ A a‖ ≤ 2 / ρl * ‖a - 1‖)
    (hρl : 0 < ρl)
    (hC₁ : C₁ = ((Fintype.card ι * L + L : ℕ) : ℝ) + 4 ^ (Fintype.card ι * L + L))
    (hCv : Cv = 2 / ρl) (ha₀1 : a₀ ≤ 1) (ha₀l : C₁ * a₀ ≤ ρl / 2) (ha₀v : Cv * C₁ * a₀ ≤ 1)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {N : ℕ}
    (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (v : (ι → ZMod (L * N)) → Aˣ) {η a : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ a₀)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      ‖(((v l.site)⁻¹ * V l * v (l.target (Pi.single · 1)) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ η * a ∧
      ‖((V l * (v (l.target (Pi.single · 1)))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ η * a) :
    (∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((relTransport (Pi.single · 1) V v (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ ≤
        C₁ * (η * a)) ∧
    ∀ z, ‖(((v (torusBlockCenter L N z))⁻¹ * gaugeTransformAverage F L N V v z : Aˣ) : A) - 1‖ ≤
      2 * Cv * C₁ * η * a := by
  have hηa0 : 0 ≤ η * a := mul_nonneg hη0 ha0
  have hηa : η * a ≤ a₀ := by
    have := mul_le_mul hη1 ha ha0 zero_le_one
    linarith
  have hηa1 : η * a ≤ 1 := hηa.trans ha₀1
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hCv0 : 0 ≤ Cv := by rw [hCv]; positivity
  have hrel (z : ι → ZMod N) (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ F n) :
      ‖((relTransport (Pi.single · 1) V v (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ ≤
        C₁ * (η * a) := by
    refine (norm_relTransport_sub_one_le hV hηa0 v _ Γ fun l _ ↦ hW l).trans ?_
    have hlen : Γ.length ≤ Fintype.card ι * L + L :=
      (length_le_of_mem_contourFamily hn ((hF n).2 hΓ)).trans (Nat.le_add_right _ _)
    have h₁ : (1 + η * a) ^ Γ.length ≤ (1 + η * a) ^ (Fintype.card ι * L + L) :=
      pow_le_pow_right₀ (by linarith) hlen
    have h₂ := one_add_pow_sub_one_le hηa0 hηa1 (Fintype.card ι * L + L)
    rw [hC₁]
    linarith
  refine ⟨hrel, fun z ↦ ?_⟩
  set y := torusBlockCenter L N z
  have hm : ‖gaugeTransformAverageLog F L N V v z‖ ≤ Cv * (C₁ * (η * a)) :=
    norm_contourAverage_le hF fun n hn Γ hΓ ↦ by
      have h := hrel z n hn Γ hΓ
      have hlt : ‖((relTransport (Pi.single · 1) V v y Γ : Aˣ) : A) - 1‖ < ρl := by
        have : C₁ * (η * a) ≤ C₁ * a₀ := mul_le_mul_of_nonneg_left hηa hC₁0.le
        linarith
      refine (hlog _ hlt).trans ?_
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0
  have hm1 : ‖gaugeTransformAverageLog F L N V v z‖ ≤ 1 := by
    refine hm.trans ?_
    have : Cv * (C₁ * (η * a)) ≤ Cv * C₁ * a₀ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hηa (mul_nonneg hCv0 hC₁0.le)
    linarith
  have e : (((v y)⁻¹ * gaugeTransformAverage F L N V v z : Aˣ) : A) =
      NormedSpace.exp (gaugeTransformAverageLog F L N V v z) := by
    rw [gaugeTransformAverage, ← mul_assoc, inv_mul_cancel, one_mul, coe_expUnit]
  rw [e]
  refine (NormedSpace.norm_exp_sub_one_le_two_mul hm1).trans ?_
  nlinarith

variable (A) in
/-- **One step of the tower of averages of gauge transformations, uniformly** (CMP 98
Proposition 9 for `v₁ = 1`, at a unitary background): there are a radius `ρ_l > 0` on which the
logarithm is analytic and inverse to `exp` with `‖log a‖ ≤ (2 / ρ_l) ‖a - 1‖`, `a₀, b₀ > 0`,
`0 < s₀ ≤ ρ_l / 2`, `κ ≤ a₀ / 2`, `κ_s` with `κ_s a₀ ≤ s₀ / 4` and `κ_d`, depending on `d`, `L`
and the algebra only, such that for every choice of contours, every volume with
`2 (2 (d + 1) L + 1) ≤ L N` and every spacing `η ≤ 1`: if the plaquettes of `U` are within
`η² b` of `1` (`b ≤ b₀`), the gauge gradient of `v` is at most `η a` (`a ≤ a₀`) and
`‖v - 1‖, ‖v⁻¹ - 1‖ ≤ s` (`s ≤ s₀`), then the averaged gauge transformation `ṽ` has gauge
gradient at most `L η (a + κ η)` at the averaged field, `‖ṽ - 1‖, ‖ṽ⁻¹ - 1‖ ≤ s + κ_s η a`,
drift `‖v(y)⁻¹ ṽ(z) - 1‖ ≤ κ_d η a`, and its relative transports are within `ρ_l / 2` of `1`. -/
theorem exists_gaugeTowerStep (L : ℕ) [NeZero L] :
    ∃ ρl > 0, AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (Metric.ball 1 ρl) ∧
    (∀ a : A, ‖a - 1‖ < ρl → NormedSpace.exp (NormedSpace.localLog ℂ A a) = a ∧
      ‖NormedSpace.localLog ℂ A a‖ ≤ 2 / ρl * ‖a - 1‖) ∧
    ∃ a₀ > 0, ∃ s₀ > 0, s₀ ≤ ρl / 2 ∧ ∃ b₀ > 0, ∃ κ ≥ 0, κ ≤ a₀ / 2 ∧ ∃ κs ≥ 0,
      κs * a₀ ≤ s₀ / 4 ∧ ∃ κd ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v : (ι → ZMod (L * N)) → Aˣ) (η a s b : ℝ),
        2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N → 0 ≤ η → η ≤ 1 → 0 ≤ a → a ≤ a₀ →
        0 ≤ s → s ≤ s₀ → 0 ≤ b → b ≤ b₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ l : LatticeLink (ι → ZMod (L * N)) ι,
          ‖(((v l.site)⁻¹ * Unitary.toUnits (U l) * v (l.target (Pi.single · 1)) *
            (Unitary.toUnits (U l))⁻¹ : Aˣ) : A) - 1‖ ≤ η * a ∧
          ‖((Unitary.toUnits (U l) * (v (l.target (Pi.single · 1)))⁻¹ *
            (Unitary.toUnits (U l))⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ η * a) →
        (∀ x, ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s) →
        (∀ c : LatticeLink (ι → ZMod N) ι,
          ‖(((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v c.site)⁻¹ *
            Unitary.toUnits (torusBlockAverageMap L N U c) *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v (c.target (Pi.single · 1)) *
            (Unitary.toUnits (torusBlockAverageMap L N U c))⁻¹ : Aˣ) : A) - 1‖ ≤
              L * η * (a + κ * η) ∧
          ‖((Unitary.toUnits (torusBlockAverageMap L N U c) *
            (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v (c.target (Pi.single · 1)))⁻¹ *
            (Unitary.toUnits (torusBlockAverageMap L N U c))⁻¹ *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v c.site : Aˣ) : A) - 1‖ ≤
              L * η * (a + κ * η)) ∧
        (∀ z, ‖((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z : Aˣ) : A) - 1‖ ≤
            s + κs * η * a ∧
          ‖(((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z)⁻¹ : Aˣ) : A) - 1‖ ≤
            s + κs * η * a) ∧
        (∀ z, ‖(((v (torusBlockCenter L N z))⁻¹ *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z : Aˣ) : A) - 1‖ ≤ κd * η * a) ∧
        ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ ρl / 2 := by
  obtain ⟨ρg, hρg, K, hK, hgrad⟩ := exists_norm_gaugeTransformAverage_gradient_sub_one_le ι A
  obtain ⟨ρl, hρl, hlogan, hlog⟩ := NormedSpace.exists_ball_localLog A
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set m₁ : ℕ := Fintype.card ι * L + L with hm₁
  set C₁ : ℝ := (m₁ : ℝ) + 4 ^ m₁ with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set Cv : ℝ := 2 / ρl with hCv
  have hCv0 : 0 < Cv := by positivity
  set R2 : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hR2
  have hR20 : 0 ≤ R2 := by positivity
  -- the constants
  set s₀ : ℝ := min (min ρg (1 / 2)) (ρl / 2) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (lt_min hρg (by norm_num)) (by positivity)
  set Ma : ℝ := 1 + C₁ / ρg + 4 * (4 ^ L + K * C₁ ^ 2) / L + 2 * C₁ / ρl + Cv * C₁ +
    16 * (Cv * C₁) / s₀ with hMa
  have hMa0 : 0 < Ma := by positivity
  set a₀ : ℝ := Ma⁻¹ with ha₀
  have ha₀0 : 0 < a₀ := inv_pos.2 hMa0
  have hMa_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Ma) : c * a₀ ≤ t :=
    mul_inv_le_of_div_le ht hMa0 hc
  have hpos : 0 ≤ C₁ / ρg := by positivity
  have hpos₂ : 0 ≤ 4 * (4 ^ L + K * C₁ ^ 2) / L := by positivity
  have hpos₃ : 0 ≤ 2 * C₁ / ρl := by positivity
  have hpos₄ : 0 ≤ Cv * C₁ := by positivity
  have hpos₅ : 0 ≤ 16 * (Cv * C₁) / s₀ := by positivity
  have ha₀1 : a₀ ≤ 1 := by
    have := hMa_le (c := 1) one_pos (by rw [div_one]; linarith)
    linarith
  have ha₀g : C₁ * a₀ ≤ ρg := hMa_le hρg (by linarith)
  have ha₀κ : (4 ^ L + K * C₁ ^ 2) * a₀ ≤ L / 4 := hMa_le (by positivity) (by
    rw [div_div_eq_mul_div]
    have : (4 ^ L + K * C₁ ^ 2) * 4 / L = 4 * (4 ^ L + K * C₁ ^ 2) / L := by ring
    linarith)
  have ha₀l : C₁ * a₀ ≤ ρl / 2 := hMa_le (by positivity) (by
    rw [div_div_eq_mul_div]
    have : C₁ * 2 / ρl = 2 * C₁ / ρl := by ring
    linarith)
  have ha₀v : (Cv * C₁) * a₀ ≤ 1 := hMa_le one_pos (by rw [div_one]; linarith)
  have ha₀s : (4 * Cv * C₁) * a₀ ≤ s₀ / 4 := hMa_le (by positivity) (by
    rw [div_div_eq_mul_div]
    have : 4 * Cv * C₁ * 4 / s₀ = 16 * (Cv * C₁) / s₀ := by ring
    linarith)
  set Bc : ℝ := K * (s₀ * R2 + (s₀ + C₁ * a₀) * (π / 2 * R2)) with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  set Mb : ℝ := 1 + R2 / ρg + π / 2 * R2 / ρg + 4 * Bc / (L * a₀) with hMb
  have hMb0 : 0 < Mb := by positivity
  set b₀ : ℝ := Mb⁻¹ with hb₀
  have hb₀0 : 0 < b₀ := inv_pos.2 hMb0
  have hMb_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mb) : c * b₀ ≤ t :=
    mul_inv_le_of_div_le ht hMb0 hc
  have hb₀H : R2 * b₀ ≤ ρg := hMb_le hρg (by
    have : 0 ≤ π / 2 * R2 / ρg := by positivity
    have : 0 ≤ 4 * Bc / (L * a₀) := by positivity
    linarith)
  have hb₀E : π / 2 * R2 * b₀ ≤ ρg := hMb_le hρg (by
    have : 0 ≤ R2 / ρg := by positivity
    have : 0 ≤ 4 * Bc / (L * a₀) := by positivity
    linarith)
  have hb₀κ : Bc * b₀ ≤ L * a₀ / 4 := hMb_le (by positivity) (by
    rw [div_div_eq_mul_div]
    have : Bc * 4 / (L * a₀) = 4 * Bc / (L * a₀) := by ring
    have : 0 ≤ R2 / ρg := by positivity
    have : 0 ≤ π / 2 * R2 / ρg := by positivity
    linarith)
  set κ : ℝ := ((4 ^ L + K * C₁ ^ 2) * a₀ ^ 2 + Bc * b₀) / L with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκa : κ ≤ a₀ / 2 := by
    rw [hκ, div_le_iff₀ hL0]
    have h1 := mul_le_mul_of_nonneg_right ha₀κ ha₀0.le
    linear_combination h1 + hb₀κ
  refine ⟨ρl, hρl, hlogan, hlog, a₀, ha₀0, s₀, hs₀0, min_le_right _ _, b₀, hb₀0, κ, hκ0, hκa,
    4 * Cv * C₁, by positivity, ha₀s, 2 * Cv * C₁, by positivity, ?_⟩
  intro F hF N _ U v η a s b hN hη0 hη1 ha0 ha hs0 hs hb0 hb hp hW hv
  obtain ⟨hg, hval⟩ := gaugeTowerStep_le hgrad (fun a ha ↦ (hlog a ha).2) hK hρl rfl rfl rfl
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ha₀1 ha₀g ha₀l ha₀v hb₀H hb₀E hF U v hN hη0 hη1 ha0 ha hs0 hs hb0 hb hp hW hv
  obtain ⟨hrel, hdrift⟩ := gaugeTowerStep_drift_le (fun a ha ↦ (hlog a ha).2) hρl rfl rfl ha₀1 ha₀l
    ha₀v hF (Unitary.toUnits ∘ U) (norm_toUnits_le_one U) v hη0 hη1 ha0 ha hW
  refine ⟨hg, hval, fun z ↦ (hdrift z).trans (le_of_eq (by ring)), fun z n hn Γ hΓ ↦ ?_⟩
  have hηa : η * a ≤ a₀ := by
    have := mul_le_mul hη1 ha ha0 zero_le_one
    linarith
  exact (hrel z n hn Γ hΓ).trans ((mul_le_mul_of_nonneg_left hηa hC₁0.le).trans ha₀l)

end Step

/-! ### The plaquettes of the averaged fields -/

section Plaquette

variable (A) in
/-- **One step of CMP 98 Proposition 1 in the scaled plaquettes, uniformly**: there are `b₀ > 0`
and `κ_b` such that for every volume with `2 ((2 d + 3) L + 1) ≤ L N`, every `η ≤ 1` and
`b ≤ b₀`, if the plaquettes of `U` are within `η² b` of `1` then those of the averaged field are
within `(L η)² b e^{κ_b η}` of `1`
(`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`). -/
theorem exists_plaquetteTowerStep (L : ℕ) [NeZero L] :
    ∃ b₀ > 0, ∃ κb ≥ 0, ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
      (η b : ℝ), 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → η ≤ 1 → 0 ≤ b →
      b ≤ b₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
      ∀ P, ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) P : unitary A) :
        A) - 1‖ ≤ (L * η) ^ 2 * (b * Real.exp (κb * η)) := by
  set κ' : ℝ := π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set b₀ : ℝ := (42 * κ' * L ^ 2)⁻¹ with hb₀
  have hb₀0 : 0 < b₀ := by positivity
  set κb : ℝ := 432 * κ' ^ 2 * L ^ 2 * b₀ with hκb
  refine ⟨b₀, hb₀0, κb, by positivity, ?_⟩
  intro N _ U η b hN hη0 hη1 hb0 hb hp ⟨z, μ, ν, hμν⟩
  have hδ : 42 * κ' * (L ^ 2 * (η ^ 2 * b)) ≤ 1 := by
    have h₁ : η ^ 2 * b ≤ b₀ := by
      have : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1
      have := mul_le_mul this hb hb0 zero_le_one
      linarith
    have h₂ : 42 * κ' * L ^ 2 * b₀ = 1 := by rw [hb₀]; field_simp
    have := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 42 * κ' * L ^ 2)
    nlinarith
  have h := norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near U z hμν
    (fun p _ ↦ hp p) hN hδ
  refine h.trans ?_
  -- `L² δ + C₀ (L² δ)² ≤ (L η)² b e^{κ_b η}`, `δ = η² b`
  have hηb : η ^ 2 * b ≤ η * b₀ := by
    have : η ^ 2 ≤ η := by nlinarith
    have := mul_le_mul this hb hb0 hη0
    linarith
  have hexp := Real.add_one_le_exp (κb * η)
  have hb' : b * (1 + κb * η) ≤ b * Real.exp (κb * η) := by
    have := mul_le_mul_of_nonneg_left hexp hb0
    linarith
  have hκbη : 432 * κ' ^ 2 * (L ^ 2 * (η ^ 2 * b)) * b ≤ κb * η * b := by
    have := mul_le_mul_of_nonneg_left hηb (by positivity : (0 : ℝ) ≤ 432 * κ' ^ 2 * L ^ 2)
    have := mul_le_mul_of_nonneg_right this hb0
    rw [hκb]
    nlinarith
  have e : (L : ℝ) ^ 2 * (η ^ 2 * b) + 432 * κ' ^ 2 * (L ^ 2 * (η ^ 2 * b)) ^ 2 =
      (L * η) ^ 2 * (b + 432 * κ' ^ 2 * (L ^ 2 * (η ^ 2 * b)) * b) := by ring
  rw [e]
  have h₃ : b + 432 * κ' ^ 2 * (L ^ 2 * (η ^ 2 * b)) * b ≤ b * Real.exp (κb * η) := by
    nlinarith
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

end Plaquette

/-! ### The tower -/

section Tower

variable {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}

variable (A F L N) in
/-- **The `k`-step average of gauge transformations** (CMP 98 (79)–(80), `u₁ = 1`): on the tower
of tori `(ℤ/L^k N)^ι → ⋯ → (ℤ/N)^ι`, the average `gaugeTransformAverage` at the finest level at
the background `U`, then the `k - 1`-step average at the averaged field. -/
noncomputable def iterGaugeTransformAverage [NeZero L] [NeZero N] :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) →
      ((ι → ZMod (towerSize L N k)) → Aˣ) → (ι → ZMod N) → Aˣ
  | 0 => fun _ v ↦ v
  | k + 1 => fun U v ↦ iterGaugeTransformAverage k (torusBlockAverageMap L (towerSize L N k) U)
      (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v)

variable [NeZero L] [NeZero N]

@[simp]
theorem iterGaugeTransformAverage_zero (U : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N 0)) → Aˣ) : iterGaugeTransformAverage A F L N 0 U v = v :=
  rfl

theorem iterGaugeTransformAverage_succ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A)
    (v : (ι → ZMod (towerSize L N (k + 1))) → Aˣ) :
    iterGaugeTransformAverage A F L N (k + 1) U v =
      iterGaugeTransformAverage A F L N k (torusBlockAverageMap L (towerSize L N k) U)
        (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) :=
  rfl

omit [NeZero L] [NeZero N] in
/-- The coarsest averaged field of the tower is the `k - 1`-step one of the first average. -/
theorem levelField_zero_succ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) :
    levelField A L N (k + 1) U 0 =
      levelField A L N k (torusBlockAverageMap L (towerSize L N k) U) 0 :=
  levelField_succ_castSucc k U 0

/-- **The gauge gradient of `v` at the background `V` is at most `r`**, in both forms:
`‖v(x)⁻¹ V(l) v(x + e_μ) V(l)⁻¹ - 1‖ ≤ r` and `‖V(l) v(x + e_μ)⁻¹ V(l)⁻¹ v(x) - 1‖ ≤ r` on every
link `l = (x, μ)` (CMP 98 (177)). -/
def GaugeGradientLE {X : Type*} [AddCommGroup X] (e : ι → X) (V : LatticeLink X ι → Aˣ)
    (v : X → Aˣ) (r : ℝ) : Prop :=
  ∀ l : LatticeLink X ι,
    ‖(((v l.site)⁻¹ * V l * v (l.target e) * (V l)⁻¹ : Aˣ) : A) - 1‖ ≤ r ∧
    ‖((V l * (v (l.target e))⁻¹ * (V l)⁻¹ * v l.site : Aˣ) : A) - 1‖ ≤ r

/-- **The values of `v` are within `s` of `1`**, with their inverses (CMP 98 (176)). -/
def GaugeValueLE {X : Type*} (v : X → Aˣ) (s : ℝ) : Prop :=
  ∀ x, ‖((v x : Aˣ) : A) - 1‖ ≤ s ∧ ‖(((v x)⁻¹ : Aˣ) : A) - 1‖ ≤ s

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The coarsest sites in the torus of depth `0` are the sites themselves. -/
theorem levelEmbed_zero_zero_apply (z : ι → ZMod N) : levelEmbed L N 0 0 z = z := by
  show levelEmbed L N 0 (Fin.last 0) z = _
  simp only [levelEmbed, Fin.lastCases_last]
  rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The coarsest sites in the torus of depth `k + 1` are the block centres of those of depth
`k`. -/
theorem levelEmbed_succ_zero_apply (k : ℕ) (z : ι → ZMod N) :
    levelEmbed L N (k + 1) 0 z = torusBlockCenter L (towerSize L N k) (levelEmbed L N k 0 z) := by
  show levelEmbed L N (k + 1) (Fin.castSucc 0) z = _
  simp only [levelEmbed, Fin.lastCases_castSucc]
  rfl

/-- **The tower of averages of gauge transformations** (CMP 98 Proposition 10 for `u₁ = 1`, the
induction): if one step (`hstep`, as in `exists_gaugeTowerStep`) and the background
(`hbg`, as in `exists_plaquetteTowerStep`) hold with the constants `ρ_l, a₀, s₀, b₀, κ, κ_s, κ_b,
κ_d`, then along `k` steps from spacing `η` with `L^k η ≤ 1` and `S = towerSpacingSum L k η`, the
`k`-step average

* has gauge gradient at most `L^k η (a + κ S)` at the coarsest averaged field and values within
  `s + κ_s a₀ S` of `1` (CMP 98 (203)–(204));
* differs from `v` at the embedded coarsest site by `‖v(c_k z)⁻¹ ũ^k(z) - 1‖ ≤ e^{κ_d a₀ S} - 1`,
  `c_k = levelEmbed L N k 0` the iterated block centres (CMP 98 (184), iterated);
* is analytic in every analytic family `e ↦ w_e` with `w_{e₀} = v`, at `e₀` (CMP 98 (208)),

provided `a + κ S ≤ a₀`, `s + κ_s a₀ S ≤ s₀`, `b e^{κ_b S} ≤ b₀`. -/
theorem iterGaugeTransformAverage_le_of_gaugeTowerStep {ρl a₀ s₀ b₀ κ κs κb κd : ℝ}
    (hκ : 0 ≤ κ) (hκs : 0 ≤ κs) (hκb : 0 ≤ κb) (hκd : 0 ≤ κd) (hρl : 0 < ρl)
    (hlogan : AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (Metric.ball 1 ρl))
    (hstep : ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v : (ι → ZMod (L * N)) → Aˣ) (η a s b : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → η ≤ 1 → 0 ≤ a → a ≤ a₀ →
        0 ≤ s → s ≤ s₀ → 0 ≤ b → b ≤ b₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v (η * a) → GaugeValueLE v s →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ torusBlockAverageMap L N U)
          (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v) (L * η * (a + κ * η)) ∧
        GaugeValueLE (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v) (s + κs * η * a) ∧
        (∀ z, ‖(((v (torusBlockCenter L N z))⁻¹ *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z : Aˣ) : A) - 1‖ ≤ κd * η * a) ∧
        ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ ρl / 2)
    (hbg : ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (η b : ℝ),
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → η ≤ 1 → 0 ≤ b → b ≤ b₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
      ∀ P, ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) P : unitary A) :
        A) - 1‖ ≤ (L * η) ^ 2 * (b * Real.exp (κb * η)))
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (k : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
      (v : (ι → ZMod (towerSize L N k)) → Aˣ) (η a s b : ℝ),
      0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a → 0 ≤ s → 0 ≤ b →
      a + κ * towerSpacingSum L k η ≤ a₀ → s + κs * a₀ * towerSpacingSum L k η ≤ s₀ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
      GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v (η * a) → GaugeValueLE v s →
      GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N k U 0)
        (iterGaugeTransformAverage A F L N k U v)
        ((L : ℝ) ^ k * η * (a + κ * towerSpacingSum L k η)) ∧
      GaugeValueLE (iterGaugeTransformAverage A F L N k U v)
        (s + κs * a₀ * towerSpacingSum L k η) ∧
      (∀ z, ‖(((v (levelEmbed L N k 0 z))⁻¹ * iterGaugeTransformAverage A F L N k U v z :
        Aˣ) : A) - 1‖ ≤ Real.exp (κd * a₀ * towerSpacingSum L k η) - 1) ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
        (w : E → (ι → ZMod (towerSize L N k)) → Aˣ) (e₀ : E), w e₀ = v →
        (∀ x, AnalyticAt ℂ (fun e ↦ (w e x : A)) e₀) →
        ∀ z, AnalyticAt ℂ (fun e ↦ (iterGaugeTransformAverage A F L N k (U) (w e) z : A)) e₀ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  induction k with
  | zero =>
    intro U v η a s b _ _ _ _ _ _ _ _ _ hW hv
    simp only [pow_zero, one_mul, towerSpacingSum_zero, mul_zero, add_zero,
      iterGaugeTransformAverage_zero, Real.exp_zero, sub_self]
    have hU0 : levelField A L N 0 U 0 = U := levelField_last 0 U
    rw [hU0]
    refine ⟨hW, hv, fun z ↦ ?_, fun E _ _ w e₀ _ hwan z ↦ hwan z⟩
    erw [levelEmbed_zero_zero_apply]
    rw [inv_mul_cancel, Units.val_one, sub_self, norm_zero]
  | succ k ih =>
    intro U v η a s b hη0 hη1 ha0 hs0 hb0 ha hs hb hp hW hv
    have hS := towerSpacingSum_succ L k η
    have hS0 := towerSpacingSum_nonneg L k (η := L * η) (by positivity)
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
    have hη1' : η ≤ 1 := by nlinarith
    have hSk1 := towerSpacingSum_nonneg L (k + 1) hη0
    have haa : a ≤ a₀ := by nlinarith
    have hss : s ≤ s₀ := by
      have : 0 ≤ κs * a₀ * towerSpacingSum L (k + 1) η := by
        have ha₀ : 0 ≤ a₀ := ha0.trans haa
        positivity
      linarith
    have hbb : b ≤ b₀ := by
      have := Real.one_le_exp (mul_nonneg hκb hSk1)
      nlinarith
    have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N k :=
      hN.trans (Nat.mul_le_mul_left L (le_towerSize k))
    obtain ⟨hgrad, hval, hdrift, hrel⟩ := hstep (towerSize L N k) U v η a s b hN' hη0 hη1' ha0
      haa hs0 hss hb0 hbb hp hW hv
    have hp' := hbg (towerSize L N k) U η b hN' hη0 hη1' hb0 hbb hp
    have ha₀ : 0 ≤ a₀ := ha0.trans haa
    obtain ⟨hIHg, hIHv, hIHd, hIHa⟩ := ih (torusBlockAverageMap L (towerSize L N k) U)
      (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) (L * η)
      (a + κ * η) (s + κs * η * a) (b * Real.exp (κb * η)) (by positivity)
      (by rw [← mul_assoc, ← pow_succ]; exact hη1) (by positivity) (by positivity)
      (by positivity) (by rw [hS] at ha; linarith)
      (by
        rw [hS] at hs
        have : κs * η * a ≤ κs * a₀ * η := by
          have := mul_le_mul_of_nonneg_left haa (mul_nonneg hκs hη0)
          linarith
        linarith)
      (by
        rw [hS, mul_add, Real.exp_add] at hb
        rw [mul_assoc]
        exact hb) hp' hgrad hval
    rw [levelField_zero_succ]
    have e₁ : (L : ℝ) ^ k * (L * η) * (a + κ * η + κ * towerSpacingSum L k (L * η)) =
        (L : ℝ) ^ (k + 1) * η * (a + κ * towerSpacingSum L (k + 1) η) := by
      rw [hS]; ring
    have e₂ : s + κs * η * a + κs * a₀ * towerSpacingSum L k (L * η) ≤
        s + κs * a₀ * towerSpacingSum L (k + 1) η := by
      rw [hS]
      have := mul_le_mul_of_nonneg_left haa (mul_nonneg hκs hη0)
      nlinarith
    refine ⟨fun c ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun E _ _ w e₀ hw0 hwan z ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := hIHg c
      rw [e₁] at h₁ h₂
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := hIHv z
      exact ⟨h₁.trans e₂, h₂.trans e₂⟩
    · -- the drift
      set c := levelEmbed L N k 0 z
      set v' := gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v
      have e : (v (levelEmbed L N (k + 1) 0 z))⁻¹ *
          iterGaugeTransformAverage A F L N (k + 1) U v z =
          ((v (torusBlockCenter L (towerSize L N k) c))⁻¹ * v' c) *
            ((v' c)⁻¹ * iterGaugeTransformAverage A F L N k
              (torusBlockAverageMap L (towerSize L N k) U) v' z) := by
        erw [levelEmbed_succ_zero_apply]
        rw [iterGaugeTransformAverage_succ, mul_assoc, mul_inv_cancel_left]
      rw [e, Units.val_mul]
      refine (NormedSpace.norm_mul_sub_one_le _ _).trans ?_
      have h₁ := hdrift c
      have h₂ := hIHd z
      have hηa : κd * η * a ≤ κd * a₀ * η := by
        have := mul_le_mul_of_nonneg_left haa (mul_nonneg hκd hη0)
        linarith
      have hex : 1 + κd * a₀ * η ≤ Real.exp (κd * a₀ * η) := by
        have := Real.add_one_le_exp (κd * a₀ * η)
        linarith
      have h₃ : 1 + ‖((((v (torusBlockCenter L (towerSize L N k) c))⁻¹ * v' c : Aˣ)) : A) - 1‖ ≤
          Real.exp (κd * a₀ * η) := by linarith
      have h₄ : 1 + ‖((((v' c)⁻¹ * iterGaugeTransformAverage A F L N k
          (torusBlockAverageMap L (towerSize L N k) U) v' z : Aˣ)) : A) - 1‖ ≤
          Real.exp (κd * a₀ * towerSpacingSum L k (L * η)) := by linarith
      have h₅ := mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add, ← mul_add, ← hS] at h₅
      linarith
    · -- analyticity
      have hwan' (x) : AnalyticAt ℂ
          (fun e ↦ (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) (w e) x :
            A)) e₀ := by
        refine analyticAt_gaugeTransformAverage hlogan (Unitary.toUnits ∘ U) hwan x
          fun n hn Γ hΓ ↦ ?_
        rw [hw0]
        exact (hrel x n hn Γ hΓ).trans_lt (by linarith)
      exact hIHa E (fun e ↦ gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U)
        (w e)) e₀ (by rw [hw0]) hwan' z

variable (A) in
/-- **The tower of averages of gauge transformations, uniformly** (CMP 98 Proposition 10 for
`u₁ = 1`, (203)–(204), with the drift and the analyticity of (208)): there are `ρ_l, a₀, s₀,
b₀ > 0` and `κ, κ_s, κ_b, κ_d`, depending on `d`, `L` and the algebra only, with the logarithm
analytic on the ball of radius `ρ_l` about `1`, inverse to `exp` there with
`‖log a‖ ≤ (2 / ρ_l) ‖a - 1‖`, and `s₀ ≤ ρ_l / 2`, such that for every choice of
contours, every volume with `2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every fine spacing
`η` with `L^k η ≤ 1`: if the plaquettes of the unitary field `U` are within `η² b` of `1`
(`b ≤ b₀ e^{-κ_b}`), the gauge gradient of `v` is at most `η a` (`a ≤ a₀ / 2`) and
`‖v - 1‖, ‖v⁻¹ - 1‖ ≤ s` (`s ≤ s₀ / 2`), then the conclusions of
`iterGaugeTransformAverage_le_of_gaugeTowerStep` hold, `S = towerSpacingSum L k η ≤ 1`
(`towerSpacingSum_le`). The bounds are uniform in `k` and `N`. -/
theorem exists_iterGaugeTransformAverage_le (hL : 2 ≤ L) :
    ∃ ρl > 0, AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (Metric.ball 1 ρl) ∧
    (∀ a : A, ‖a - 1‖ < ρl → NormedSpace.exp (NormedSpace.localLog ℂ A a) = a ∧
      ‖NormedSpace.localLog ℂ A a‖ ≤ 2 / ρl * ‖a - 1‖) ∧
    ∃ a₀ > 0, ∃ s₀ > 0, s₀ ≤ ρl / 2 ∧ ∃ b₀ > 0, ∃ κ ≥ 0, ∃ κs ≥ 0, κs * a₀ ≤ s₀ / 4 ∧
      ∃ κb ≥ 0, ∃ κd ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (v : (ι → ZMod (towerSize L N k)) → Aˣ) (η a s b : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ a → a ≤ a₀ / 2 → 0 ≤ s → s ≤ s₀ / 2 → 0 ≤ b → b ≤ b₀ * Real.exp (-κb) →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v (η * a) → GaugeValueLE v s →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N k U 0)
          (iterGaugeTransformAverage A F L N k U v)
          ((L : ℝ) ^ k * η * (a + κ * towerSpacingSum L k η)) ∧
        GaugeValueLE (iterGaugeTransformAverage A F L N k U v)
          (s + κs * a₀ * towerSpacingSum L k η) ∧
        (∀ z, ‖(((v (levelEmbed L N k 0 z))⁻¹ * iterGaugeTransformAverage A F L N k U v z :
          Aˣ) : A) - 1‖ ≤ Real.exp (κd * a₀ * towerSpacingSum L k η) - 1) ∧
        ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
          (w : E → (ι → ZMod (towerSize L N k)) → Aˣ) (e₀ : E), w e₀ = v →
          (∀ x, AnalyticAt ℂ (fun e ↦ (w e x : A)) e₀) →
          ∀ z, AnalyticAt ℂ (fun e ↦ (iterGaugeTransformAverage A F L N k U (w e) z : A)) e₀ := by
  obtain ⟨ρl, hρl, hlogan, hlog, a₀, ha₀, s₀, hs₀, hs₀l, b₀, hb₀, κ, hκ, hκa, κs, hκs, hκss, κd,
    hκd, hstep⟩ := exists_gaugeTowerStep (ι := ι) A L
  obtain ⟨b₁, hb₁, κb, hκb, hbg⟩ := exists_plaquetteTowerStep (ι := ι) A L
  refine ⟨ρl, hρl, hlogan, hlog, a₀, ha₀, s₀, hs₀, hs₀l, min b₀ b₁, lt_min hb₀ hb₁, κ, hκ, κs,
    hκs, hκss, κb, hκb, κd, hκd, ?_⟩
  intro F hF N _ k U v η a s b hN hη0 hη1 ha0 ha hs0 hs hb0 hb hp hW hv
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS0 := towerSpacingSum_nonneg L k hη0
  have hS1 : towerSpacingSum L k η ≤ 1 := by
    refine (towerSpacingSum_le hL k hη0).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  have hNs (N' : ℕ) (h : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N') :
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N' := by
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine iterGaugeTransformAverage_le_of_gaugeTowerStep (b₀ := min b₀ b₁) hκ hκs hκb hκd hρl
    hlogan (fun N _ U v η a s b hN hη0 hη1 ha0 ha hs0 hs hb0 hb hp hW hv ↦
      hstep F hF N U v η a s b (hNs N hN) hη0 hη1 ha0 ha hs0 hs hb0
        (hb.trans (min_le_left _ _)) hp hW hv)
    (fun N _ U η b hN hη0 hη1 hb0 hb ↦ hbg N U η b hN hη0 hη1 hb0 (hb.trans (min_le_right _ _)))
    hN k U v η a s b hη0 hη1 ha0 hs0 hb0 ?_ ?_ ?_ hp hW hv
  · have := mul_le_mul_of_nonneg_left hS1 hκ
    linarith
  · have := mul_le_mul_of_nonneg_left hS1 (mul_nonneg hκs ha₀.le)
    linarith
  · have h₁ : Real.exp (κb * towerSpacingSum L k η) ≤ Real.exp κb := by
      gcongr
      exact mul_le_of_le_one_right hκb hS1
    have h₂ : Real.exp (-κb) * Real.exp κb = 1 := by rw [← Real.exp_add]; simp
    have h₃ := mul_le_mul hb h₁ (Real.exp_pos _).le (by positivity)
    calc b * Real.exp (κb * towerSpacingSum L k η) ≤ min b₀ b₁ * Real.exp (-κb) * Real.exp κb := h₃
      _ = min b₀ b₁ := by rw [mul_assoc, h₂, mul_one]

end Tower

end LatticeGauge
