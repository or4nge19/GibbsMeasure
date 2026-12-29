/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryNotCommute
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepChartAtPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OperatorNorm

/-!
# The one-step hypotheses for a member: a curved background, and the order of the constants

* `IsBlockAverage.exists_isStepChartAtPlaquette_curved`: the bundle of
  `IsBlockAverage.exists_isStepChartAtPlaquette` is read at a background with a plaquette `≠ 1`
  inside the double block, on every torus;
* `IsBlockAverage.ite_doubleBlockSmallSet`: a member cut to the fields with small plaquettes on
  the double block, the straight transport elsewhere, is a member, with the germ of the given one;
* `exists_not_isStepChartAtPlaquette_ite`: no constants `r`, `B`, `α₀`, `C₁′` serve all these
  members: the constants of the theorem come after the member, and its germ does not bound them.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

section SingleLink

variable {M : ℕ} [NeZero M] {μ ν : ι}

omit [NeZero L] [NeZero M] in
/-- The plaquettes of a field equal to `g` on one link and to `1` elsewhere are within `4 ‖g - 1‖`
of `1`. -/
theorem norm_plaquetteHolonomy_update_one_sub_one_le (l₀ : LatticeLink (ι → ZMod (L * M)) ι)
    (g : Matrix.specialUnitaryGroup n ℂ) (p : LatticePlaquette (ι → ZMod (L * M)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField (Function.update 1 l₀ g)) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 4 * ‖(g : Matrix n n ℂ) - 1‖ := by
  refine norm_plaquetteHolonomy_sub_one_le_four_mul _ _ (fun l ↦ ?_) p
  by_cases hl : l = l₀
  · rw [hl, toUnitaryField, Function.update_self]
    exact le_rfl
  · rw [toUnitaryField, Function.update_of_ne hl, Pi.one_apply, map_one]
    simp

omit [NeZero L] [NeZero M] in
/-- The plaquette at the corner `0` of the field equal to `g` on the link `⟨0, μ⟩` and to `1`
elsewhere is `g`. -/
theorem plaquetteHolonomy_update_one_zero (hLM : 2 ≤ L * M) (hμν : μ < ν)
    (g : Matrix.specialUnitaryGroup n ℂ) :
    plaquetteHolonomy (Pi.single · 1)
      (Function.update (1 : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        ⟨0, μ⟩ g) ⟨0, μ, ν, hμν⟩ = g := by
  have h1 : (1 : ZMod (L * M)) ≠ 0 := by
    have : Fact (1 < L * M) := ⟨by omega⟩
    exact one_ne_zero
  have hs : (Pi.single ν 1 : ι → ZMod (L * M)) ≠ 0 := fun h0 ↦ h1 (by simpa using congrFun h0 ν)
  simp only [plaquetteHolonomy, squareHolonomy, zero_add]
  rw [Function.update_self, Function.update_of_ne (by simp [hμν.ne']),
    Function.update_of_ne (by simp [hs]), Function.update_of_ne (by simp [hμν.ne'])]
  simp

omit [NeZero L] in
/-- The corners of the plaquette `⟨0, μ, ν⟩` lie in the block of `0`, for `L ≥ 2`. -/
theorem torusBlockIndex_eq_zero_of_mem_corners (hL : 2 ≤ L) (hμν : μ < ν)
    {x : ι → ZMod (L * M)} (hx : x ∈
      (⟨0, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (L * M)) ι).corners (Pi.single · 1)) :
    torusBlockIndex L M x = 0 := by
  have hLM : 2 ≤ L * M := hL.trans (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have hv1 : (1 : ZMod (L * M)).val = 1 := ZMod.val_one'' (by omega)
  have hv : ∀ κ, (x κ).val ≤ 1 := fun κ ↦ by
    rw [corners_eq] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_add] at hx
    have hs : ∀ a b : ι, ((Pi.single a 1 : ι → ZMod (L * M)) b).val ≤ 1 := fun a b ↦ by
      rcases eq_or_ne b a with rfl | h
      · rw [Pi.single_eq_same, hv1]
      · rw [Pi.single_eq_of_ne h, ZMod.val_zero]
        exact zero_le_one
    rcases hx with rfl | rfl | rfl | rfl
    · rw [Pi.zero_apply, ZMod.val_zero]
      exact zero_le_one
    · exact hs μ κ
    · exact hs ν κ
    · rw [Pi.add_apply]
      rcases eq_or_ne κ μ with rfl | h
      · rw [Pi.single_eq_of_ne hμν.ne, add_zero]
        exact hs κ κ
      · rw [Pi.single_eq_of_ne h, zero_add]
        exact hs ν κ
  funext κ
  change (((x κ).val / L : ℕ) : ZMod M) = 0
  rw [Nat.div_eq_of_lt ((hv κ).trans_lt (by omega)), Nat.cast_zero]

end SingleLink

/-- **The one-step hypotheses of a member, read at a curved background**, `SU(n)`, `n ≥ 2`,
`d ≥ 2`, `L ≥ 2`: with the constants of `IsBlockAverage.exists_isStepChartAtPlaquette`, bound
before the torus, every torus `M ≥ M₀` has a background whose plaquette `⟨0, μ, ν⟩`, inside the
double block of `⟨0, μ⟩`, is not `1`, where the step at the background is the member and the chart
of the step is bounded by `B` on the ball of radius `r`. Not shown: a background far from `1` in
every gauge. -/
theorem IsBlockAverage.exists_isStepChartAtPlaquette_curved [Nontrivial n] (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {μ ν : ι} (hμν : μ < ν) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B α₀ C₁' : ℝ),
      IsStepChartAtPlaquette L M₀ S r B α₀ C₁' ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∃ V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
          plaquetteHolonomy (Pi.single · 1) V₀ ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
          S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V₀) ⟨0, μ⟩ =
            Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (𝓐 M V₀ ⟨0, μ⟩)) ∧
          ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) r,
            ‖-(I • localLog ℂ (Matrix n n ℂ) ((S M (Unitary.toUnits ∘ toUnitaryField V₀)
              (expField z * (Unitary.toUnits ∘ toUnitaryField V₀)) ⟨0, μ⟩ *
              (S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V₀)
                ⟨0, μ⟩)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))‖ ≤ B := by
  obtain ⟨S, r, B, α₀, C₁', -, -, hS, hag⟩ := h𝓐.exists_isStepChartAtPlaquette
  obtain ⟨g, h, hg, hgh⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_lt_mul_ne (n := n)
    (show 0 < α₀ / 4 from div_pos hS.pos_α₀ (by norm_num))
  have hg1 : g ≠ 1 := fun h1 ↦ hgh (by rw [h1, one_mul, mul_one])
  refine ⟨S, r, B, α₀, C₁', hS, fun M _ hM ↦ ⟨Function.update 1 ⟨0, μ⟩ g, ?_, ?_, fun z hz ↦
    hS.norm_le M hM (toUnitaryField _) ⟨0, μ⟩ (fun p _ ↦
      (norm_plaquetteHolonomy_update_one_sub_one_le _ g p).trans (by linarith)) z hz⟩⟩
  · rw [plaquetteHolonomy_update_one_zero (hL.trans (Nat.le_mul_of_pos_right _ (NeZero.pos M)))]
    exact hg1
  · rw [hag M hM, relativeLogAverageUnits_self, relativeLogAverageUnits_self, neg_zero,
      expUnit_zero, one_mul, mul_one]

open scoped Classical in
/-- **A member cut to the fields with small plaquettes on the double block** (`doubleBlockSmallSet`
at `ω > 0`), the straight transport of the coarse link elsewhere, is a member of the class, on tori
of side at least `3`: near the flat field it is the given member. -/
theorem IsBlockAverage.ite_doubleBlockSmallSet
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {ω : ℝ} (hω : 0 < ω) :
    IsBlockAverage L (max M₀ 3) fun M
        (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) c ↦
      if U ∈ doubleBlockSmallSet n L M ω c then 𝓐 M U c else
        pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
          (List.replicate L (c.dir, true)) where
  map_one M _ := funext fun c ↦ by
    split_ifs
    · rw [h𝓐.map_one]
    · rw [pathHolonomy_one]
      rfl
  gaugeTransform M _ u U := funext fun c ↦ by
    have hS := gaugeTransform_mem_doubleBlockSmallSet_iff (ω := ω) (c := c) u U
    rw [LatticeGauge.gaugeTransform_apply]
    by_cases h : U ∈ doubleBlockSmallSet n L M ω c
    · rw [ite_eq_left (hS.2 h), ite_eq_left h, h𝓐.gaugeTransform,
        LatticeGauge.gaugeTransform_apply]
    · rw [ite_eq_right (mt hS.1 h), ite_eq_right h, pathHolonomy_gaugeTransform, pathEnd_replicate]
      simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
  congr M _ U U' c h := by
    have hS := mem_doubleBlockSmallSet_congr (ω := ω) (c := c) (U := U) (U' := U')
      fun l h₁ h₂ ↦ h l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩)
    have hp : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) U'
          (torusBlockCenter L M c.site) (List.replicate L (c.dir, true)) :=
      pathHolonomy_congr fun l hl ↦ h l (mem_doubleBlockLinks.2
        (torusBlockIndex_mem_of_mem_blockAverageReadLinks (Or.inl hl)))
    by_cases h' : U ∈ doubleBlockSmallSet n L M ω c
    · rw [ite_eq_left h', ite_eq_left (hS.1 h'), h𝓐.congr M U U' c h]
    · rw [ite_eq_right h', ite_eq_right (mt hS.2 h'), hp]
  pattern M M' _ _ hM hM' U U' c c' hdir h := by
    obtain ⟨z, μ⟩ := c
    obtain ⟨z', μ'⟩ := c'
    dsimp only at hdir h ⊢
    subst hdir
    have hS := mem_doubleBlockSmallSet_iff_of_pullback (ω := ω) ((le_max_right _ _).trans hM)
      ((le_max_right _ _).trans hM') μ h
    have hp : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
        (List.replicate L (μ, true)) = pathHolonomy (Pi.single · 1) U'
          (torusBlockCenter L M' z') (List.replicate L (μ, true)) := by
      simpa using pathHolonomy_eq_of_pullback h 0 (List.replicate L (μ, true))
    by_cases h' : U ∈ doubleBlockSmallSet n L M ω ⟨z, μ⟩
    · rw [ite_eq_left h', ite_eq_left (hS.1 h'), h𝓐.pattern M M' ((le_max_left _ _).trans hM)
        ((le_max_left _ _).trans hM') U U' ⟨z, μ⟩ ⟨z', μ⟩ rfl h]
    · rw [ite_eq_right h', ite_eq_right (mt hS.2 h'), hp]
  analytic M _ hM := by
    obtain ⟨G, h0, ha, hl, hsu⟩ := h𝓐.analytic M ((le_max_left _ _).trans hM)
    refine ⟨G, h0, ha, hl, ?_⟩
    have ht : Tendsto (fun Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) ↦
        (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) (𝓝 0) (𝓝 0) :=
      (tracelessFields n _).subtypeL.continuous.tendsto' 0 0 rfl
    filter_upwards [hsu, ht.eventually (eventually_specialUnitaryField_mem_doubleBlockSmallSet
      (N := M) hω)] with Z h₁ h₂ hZ c
    rw [ite_eq_left (h₂ hZ Z.2 c)]
    exact h₁ hZ c

omit [Fintype ι] [LinearOrder ι] in
/-- **The straight transport along links which are `1` except one** is the value on that link. -/
theorem pathHolonomy_replicate_eq_of_forall_ne {X G : Type*} [AddCommGroup X] [Group G] (e : ι → X)
    (W : LatticeLink X ι → G) (y : X) (μ : ι) {k a : ℕ} (ha : a < k)
    (h : ∀ i < k, i ≠ a → W ⟨y + i • e μ, μ⟩ = 1) :
    pathHolonomy e W y (List.replicate k (μ, true)) = W ⟨y + a • e μ, μ⟩ := by
  obtain ⟨b, rfl⟩ : ∃ b, k = a + (b + 1) := ⟨k - a - 1, by omega⟩
  have h1 : ∀ (y' : X) (m : ℕ), (∀ i < m, W ⟨y' + i • e μ, μ⟩ = 1) →
      pathHolonomy e W y' (List.replicate m (μ, true)) = 1 := fun y' m h' ↦
    (pathHolonomy_congr (V := 1) fun l hl ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_pathLinks_replicate_true.1 hl
      exact h' i hi).trans (pathHolonomy_one _ _ _)
  rw [List.replicate_add, pathHolonomy_append, h1 y a fun i hi ↦ h i (by omega) (by omega),
    one_mul, pathEnd_replicate, List.replicate_succ, pathHolonomy_cons, h1 _ b fun i hi ↦ ?_,
    mul_one]
  · simp [stepTransport]
  · have h2 := h (a + 1 + i) (by omega) (by omega)
    rw [add_nsmul, add_nsmul, one_nsmul, ← add_assoc, ← add_assoc] at h2
    simpa [stepTarget] using h2

section Crossing

variable {M : ℕ} [NeZero M]

omit [Fintype ι] in
/-- **The crossing link of a straight line** from the centre of the block of `0` along `μ`, `L ≥ 2`,
`M ≥ 2`: the step `a` of the line that leaves the block. -/
theorem exists_crossingLink (hL : 2 ≤ L) (hM : 2 ≤ M) (μ : ι) :
    ∃ (x₀ : ι → ZMod (L * M)) (a : ℕ), a < L ∧
      x₀ = torusBlockCenter L M 0 + a • (Pi.single μ 1 : ι → ZMod (L * M)) ∧
      (x₀ μ).val = L - 1 ∧ torusBlockIndex L M x₀ = 0 ∧
      torusBlockIndex L M (x₀ + Pi.single μ 1) = Pi.single μ 1 ∧
      (∀ i < L, torusBlockCenter L M 0 + i • (Pi.single μ 1 : ι → ZMod (L * M)) = x₀ → i = a) ∧
      ∀ κ ≠ μ, ∀ i : ℕ,
        ((torusBlockCenter L M 0 + i • Pi.single μ 1 : ι → ZMod (L * M)) κ).val = L / 2 := by
  have hLM : L * 2 ≤ L * M := Nat.mul_le_mul_left L hM
  have hL2 : 1 ≤ L / 2 := (Nat.one_le_div_iff two_pos).2 hL
  have hvμ : ∀ i < L, ((torusBlockCenter L M 0 + i • Pi.single μ 1 : ι → ZMod (L * M)) μ).val =
      L / 2 + i := fun i hi ↦ by
    have e : (torusBlockCenter L M 0 + i • Pi.single μ 1 : ι → ZMod (L * M)) μ =
        ((L / 2 + i : ℕ) : ZMod (L * M)) := by simp [torusBlockCenter]
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  have hvκ : ∀ κ ≠ μ, ∀ i : ℕ,
      ((torusBlockCenter L M 0 + i • Pi.single μ 1 : ι → ZMod (L * M)) κ).val = L / 2 :=
    fun κ hκ i ↦ by
    have e : (torusBlockCenter L M 0 + i • Pi.single μ 1 : ι → ZMod (L * M)) κ =
        ((L / 2 : ℕ) : ZMod (L * M)) := by simp [torusBlockCenter, Pi.single_eq_of_ne hκ]
    rw [e, ZMod.val_natCast_of_lt (by omega)]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ZMod (L * M), x₀ = torusBlockCenter L M 0 +
      (L - 1 - L / 2) • (Pi.single μ 1 : ι → ZMod (L * M)) := ⟨_, rfl⟩
  have hx₀μ : (x₀ μ).val = L - 1 := by
    rw [hx₀, hvμ _ (by omega)]
    omega
  have hi₀ : torusBlockIndex L M x₀ = 0 := funext fun κ ↦ by
    change (((x₀ κ).val / L : ℕ) : ZMod M) = 0
    rcases eq_or_ne κ μ with rfl | hκ
    · rw [hx₀μ, Nat.div_eq_of_lt (by omega), Nat.cast_zero]
    · rw [hx₀, hvκ κ hκ, Nat.div_eq_of_lt (by omega), Nat.cast_zero]
  refine ⟨x₀, L - 1 - L / 2, by omega, hx₀, hx₀μ, hi₀, ?_, fun i hi h ↦ ?_, hvκ⟩
  · rw [torusBlockIndex_add_single, hi₀, zero_add, hx₀μ, Nat.mod_eq_of_lt (by omega),
      ite_eq_left rfl]
  · have h1 := hvμ i hi
    rw [h, hx₀μ] at h1
    omega

/-- **The contours of a block do not read a link that leaves its block**: two fields which agree off
such a link have the relative contour average `0`. -/
theorem relativeLogAverageUnits_eq_zero_of_forall_ne {A : Type*} [CStarAlgebra A]
    {W W' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {l₀ : LatticeLink (ι → ZMod (L * M)) ι}
    (hl₀ : torusBlockIndex L M (l₀.site + Pi.single l₀.dir 1) ≠ torusBlockIndex L M l₀.site)
    (h : ∀ l ≠ l₀, W' l = W l) (z : ι → ZMod M) :
    relativeLogAverageUnits (Pi.single · 1) contourFamily L W W' (torusBlockCenter L M z) = 0 := by
  rw [← relativeLogAverageUnits_self (Pi.single · 1) contourFamily L W (torusBlockCenter L M z)]
  have hb : ∀ w : ι → ℤ, w ∈ (blockOffsets L : Finset (ι → ℤ)) →
      torusBlockIndex L M (torusBlockCenter L M z + ZMod.torusCast (L * M) w) = z := fun w hw ↦ by
    have h1 := torusBlockIndex_torusBlockCenter_add_sum z hw
    rw [sum_zsmul_single_one] at h1
    exact h1
  refine contourAverage_congr fun m hm Γ hΓ ↦ ?_
  rw [pathHolonomy_eq_of_mem_contourFamily (U := W') (U' := W) (y := torusBlockCenter L M z)
    (y' := torusBlockCenter L M z) (fun v κ hv hv' ↦ h _ fun h0 ↦ hl₀ ?_) hm hΓ]
  have h1 := hb _ hv'
  rw [map_add, ZMod.torusCast_single, ← add_assoc] at h1
  rw [← h0]
  exact h1.trans (hb v hv).symm

/-- **The bound (139)–(140) at a direction supported on one link**, `d ≥ 2`, `L ≥ 2`: at most
`(1/2 + |C| α) ‖H‖`. -/
theorem lineSum_add_doubleBlock_sum_single_le {E : Type*} [NormedAddCommGroup E] (hL : 2 ≤ L)
    (hd : 2 ≤ Fintype.card ι) (c : LatticeLink (ι → ZMod M) ι)
    (l₀ : LatticeLink (ι → ZMod (L * M)) ι) (H : E) {Z : LatticeLink (ι → ZMod (L * M)) ι → E}
    (hZ0 : Z l₀ = H) (hZ1 : ∀ l ≠ l₀, Z l = 0) (C : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖Z ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      C * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ doubleBlockLinks L M c, ‖Z l‖) ≤
      (1 / 2 + |C| * α) * ‖H‖ := by
  have hZn : ∀ l, ‖Z l‖ = if l = l₀ then ‖H‖ else 0 := fun l ↦ by
    split_ifs with hl
    · rw [hl, hZ0]
    · rw [hZ1 l hl, norm_zero]
  have hs1 : ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
      ∑ t ∈ range L, ‖Z ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ ≤ L * ‖H‖ := by
    rw [sum_comm]
    refine (sum_le_sum fun t _ ↦ (?_ : _ ≤ ‖H‖)).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul])
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _).trans ?_
    calc ∑ x : ι → ZMod (L * M), ‖Z ⟨x + t • Pi.single c.dir 1, c.dir⟩‖
        ≤ ∑ x : ι → ZMod (L * M), if x = l₀.site - t • Pi.single c.dir 1 then ‖H‖ else 0 :=
          sum_le_sum fun x _ ↦ by
            rw [hZn]
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd (eq_sub_of_add_eq (congrArg LatticeLink.site h1)) h2
            · exact norm_nonneg H
            · exact le_rfl
      _ = ‖H‖ := by rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]
  have hs2 : ∑ l ∈ doubleBlockLinks L M c, ‖Z l‖ ≤ ‖H‖ := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _).trans ?_
    simp only [hZn]
    rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLd : (L : ℝ) * 2 ≤ (L : ℝ) ^ Fintype.card ι :=
    calc (L : ℝ) * 2 ≤ L * L := by gcongr
      _ = (L : ℝ) ^ 2 := (sq _).symm
      _ ≤ (L : ℝ) ^ Fintype.card ι := pow_le_pow_right₀ (by linarith) hd
  have hd0 : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by linarith
  have h1 : ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * ‖H‖) ≤ 1 / 2 * ‖H‖ := by
    rw [inv_mul_le_iff₀ hd0]
    nlinarith [norm_nonneg H]
  have h3 : ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ doubleBlockLinks L M c, ‖Z l‖ ≤ ‖H‖ := by
    rw [inv_mul_le_iff₀ hd0]
    nlinarith [norm_nonneg H]
  have h4 : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ doubleBlockLinks L M c, ‖Z l‖ :=
    mul_nonneg (inv_nonneg.2 hd0.le) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h2 : C * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ doubleBlockLinks L M c, ‖Z l‖) ≤
      |C| * α * ‖H‖ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hα) h4).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.2 hd0.le)
  linarith

omit [NeZero L] [NeZero M] in
/-- **An `SU(n)` field moved on one link** by `e^{i t H}`, `H` Hermitian traceless. -/
theorem exists_specialUnitary_expField_single_mul {H : Matrix n n ℂ} (hHs : star H = H)
    (hHt : H.trace = 0) (l₀ : LatticeLink (ι → ZMod (L * M)) ι)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) :
    ∃ V : ℝ → LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ t, Unitary.toUnits ∘ toUnitaryField (V t) =
        expField (t • (Pi.single l₀ H : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) *
          (Unitary.toUnits ∘ toUnitaryField V₀)) ∧
      (∀ t, ∀ l ≠ l₀, V t l = V₀ l) ∧
      ∀ t, ((V t l₀ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        NormedSpace.exp (I • t • H) * (V₀ l₀ : Matrix n n ℂ) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ,
      Z = Pi.single l₀ H := ⟨_, rfl⟩
  have hZ0 : Z l₀ = H := by rw [hZ, Pi.single_eq_same]
  have hZ1 : ∀ l ≠ l₀, Z l = 0 := fun l hl ↦ by rw [hZ, Pi.single_eq_of_ne hl]
  have hZs : ∀ t : ℝ, fieldStar (t • Z) = t • Z := fun t ↦ by
    rw [map_smul]
    congr 1
    funext l
    rw [fieldStar_apply]
    rcases eq_or_ne l l₀ with rfl | hl
    · rw [hZ0, hHs]
    · rw [hZ1 l hl, star_zero]
  have hZt : ∀ t : ℝ, t • Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι) := fun t l ↦ by
    rw [Pi.smul_apply, Matrix.trace_smul]
    rcases eq_or_ne l l₀ with rfl | hl
    · rw [hZ0, hHt, smul_zero]
    · rw [hZ1 l hl, Matrix.trace_zero, smul_zero]
  rw [← hZ]
  refine ⟨fun t l ↦ specialUnitaryField (t • Z) (hZs t) (hZt t) l * V₀ l, fun t ↦
    funext fun l ↦ Units.ext ?_, fun t l hl ↦ ?_, fun t ↦ ?_⟩
  · change ((specialUnitaryField (t • Z) (hZs t) (hZt t) l * V₀ l :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        (expField (t • Z) l : Matrix n n ℂ) * (V₀ l : Matrix n n ℂ)
    rw [coe_expField]
    rfl
  · have h1 : specialUnitaryField (t • Z) (hZs t) (hZt t) l = 1 := Subtype.ext (by
      rw [coe_specialUnitaryField, Pi.smul_apply, hZ1 l hl, smul_zero, smul_zero,
        NormedSpace.exp_zero]
      rfl)
    change _ * V₀ l = V₀ l
    rw [h1, one_mul]
  · change NormedSpace.exp (I • (t • Z) l₀) * (V₀ l₀ : Matrix n n ℂ) = _
    rw [Pi.smul_apply, hZ0]

omit [NeZero L] in
/-- **A field equal to the one-link field `g` off the crossing links is outside the small set** of
`⟨0, μ⟩` at `ω = ‖g - 1‖ / √n`: the plaquette `⟨0, μ, ν⟩` is `g`. -/
theorem notMem_doubleBlockSmallSet_of_forall_eq [Nonempty n] (hL : 2 ≤ L) (hM : 2 ≤ M) {μ ν : ι}
    (hμν : μ < ν) {g : Matrix.specialUnitaryGroup n ℂ}
    {V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hV : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, ¬ (l.dir = μ ∧ torusBlockIndex L M l.site = 0 ∧
      torusBlockIndex L M (l.site + Pi.single μ 1) = Pi.single μ 1) →
        V l = (Function.update 1 ⟨0, μ⟩ g :
          LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) l) :
    V ∉ doubleBlockSmallSet n L M (‖(g : Matrix n n ℂ) - 1‖ / Real.sqrt (Fintype.card n))
      ⟨0, μ⟩ := fun hU ↦ by
  have hLM : 2 ≤ L * M := hL.trans (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have hsq : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hc := fun x hx ↦ torusBlockIndex_eq_zero_of_mem_corners (M := M) hL hμν (x := x) hx
  have h1 := doubleBlockSmallSet_subset_norm _ _ hU ⟨0, μ, ν, hμν⟩ fun x hx ↦ Or.inl (hc x hx)
  have h10 : (Pi.single μ 1 : ι → ZMod M) ≠ 0 := pi_single_ne_zero hM μ
  have hV' : ∀ (x : ι → ZMod (L * M)) (κ : ι), torusBlockIndex L M (x + Pi.single κ 1) = 0 →
      V ⟨x, κ⟩ = (Function.update 1 ⟨0, μ⟩ g :
        LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) ⟨x, κ⟩ :=
    fun x κ hx ↦ hV _ fun h0 ↦ by
      obtain ⟨hκ, -, h2⟩ := h0
      dsimp only at hκ h2
      rw [hκ] at hx
      exact h10 (h2.symm.trans hx)
  have h2 : plaquetteHolonomy (Pi.single · 1) V ⟨0, μ, ν, hμν⟩ = g := by
    rw [← plaquetteHolonomy_update_one_zero (L := L) (M := M) hLM hμν g]
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hV' 0 μ (hc _ (by rw [corners_eq]; simp)), hV' (0 + Pi.single μ 1) ν
      (hc _ (by rw [corners_eq]; simp)), hV' (0 + Pi.single ν 1) μ
      (hc _ (by rw [corners_eq, add_right_comm]; simp)), hV' 0 ν
      (hc _ (by rw [corners_eq]; simp))]
  dsimp only at h1
  rw [h2, mul_div_cancel₀ _ hsq.ne'] at h1
  exact lt_irrefl _ h1

/-- The straight line from the centre of the block of `0` along `μ` does not meet the link
`⟨0, μ⟩`, for `d ≥ 2`, `L ≥ 2`. -/
theorem update_one_apply_line (hL : 2 ≤ L) (hM : 2 ≤ M) {μ ν : ι} (hμν : ν ≠ μ)
    {G : Type*} [Group G] (g : G) (i : ℕ) :
    (Function.update 1 ⟨0, μ⟩ g : LatticeLink (ι → ZMod (L * M)) ι → G)
      ⟨torusBlockCenter L M 0 + i • Pi.single μ 1, μ⟩ = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hvκ⟩ := exists_crossingLink (ι := ι) hL hM μ
  have hL2 : 1 ≤ L / 2 := (Nat.one_le_div_iff two_pos).2 hL
  have hne : (⟨torusBlockCenter L M 0 + i • Pi.single μ 1, μ⟩ : LatticeLink (ι → ZMod (L * M)) ι) ≠
      ⟨0, μ⟩ := fun h0 ↦ by
    have h1 := hvκ ν hμν i
    rw [show (torusBlockCenter L M 0 + i • Pi.single μ 1 : ι → ZMod (L * M)) = 0 from
      congrArg LatticeLink.site h0, Pi.zero_apply, ZMod.val_zero] at h1
    omega
  rw [Function.update_of_ne hne, Pi.one_apply]

end Crossing

omit [DecidableEq n] in
/-- A Hermitian traceless matrix which is not `0`, `n ≥ 2`. -/
theorem exists_star_eq_self_trace_eq_zero_ne_zero [Nontrivial n] :
    ∃ H : Matrix n n ℂ, star H = H ∧ H.trace = 0 ∧ H ≠ 0 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  refine ⟨Matrix.diagonal (Pi.single i 1 - Pi.single j 1 : n → ℂ), ?_, ?_, fun h0 ↦ ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp only [Pi.star_apply, Pi.sub_apply, star_sub, Pi.single_apply]
    split_ifs <;> simp
  · simp [Matrix.trace_diagonal, Finset.sum_sub_distrib]
  · have h1 := congrFun (congrFun h0 i) i
    simp [hij] at h1

open scoped Classical in
/-- **A step which is the straight transport at a background**: let `S` satisfy
`IsStepChartAtPlaquette` and be, at the pairs of `SU(n)` fields, the normalised average of a rule
`𝓐` which is the straight transport of `⟨0, μ⟩` at a background `V₀`, all plaquettes within `α ≤ α₀`
of `1` and the straight line `1`, and at the fields moved from `V₀` on the crossing link. Then
`1/2 ≤ |C₁′| α`. -/
theorem IsStepChartAtPlaquette.one_half_le_of_straight [Nontrivial n] (hL : 2 ≤ L)
    (hd : 2 ≤ Fintype.card ι) {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι →
      (Matrix n n ℂ)ˣ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ} {r B α₀ C₁' : ℝ}
    (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') {M : ℕ} [NeZero M] (hM : M₀ ≤ M) (hM2 : 2 ≤ M)
    {μ : ι} {𝓐 : (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    {V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hag : ∀ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V) ⟨0, μ⟩ =
        expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L
            (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
            (torusBlockCenter L M 0)) *
          Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (𝓐 V ⟨0, μ⟩)) *
          expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L
            (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
            (torusBlockCenter L M ((⟨0, μ⟩ : LatticeLink (ι → ZMod M) ι).target (Pi.single · 1)))))
    {α : ℝ} (hα : 0 ≤ α) (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V₀) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ α)
    (hline : ∀ i < L, V₀ ⟨torusBlockCenter L M 0 + i • (Pi.single μ 1 : ι → ZMod (L * M)), μ⟩ = 1)
    (hstr : ∀ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι, ¬ (l.dir = μ ∧ torusBlockIndex L M l.site = 0 ∧
        torusBlockIndex L M (l.site + Pi.single μ 1) = Pi.single μ 1) → V l = V₀ l) →
      𝓐 V ⟨0, μ⟩ = pathHolonomy (Pi.single · 1) V (torusBlockCenter L M 0)
        (List.replicate L (μ, true))) : 1 / 2 ≤ |C₁'| * α := by
  obtain ⟨x₀, a, haL, hx₀, -, hi₀, hi₁, hia, -⟩ := exists_crossingLink (ι := ι) hL hM2 μ
  obtain ⟨H, hHs, hHt, hH0⟩ := exists_star_eq_self_trace_eq_zero_ne_zero (n := n)
  obtain ⟨V, hVu, hVl, hV0⟩ := exists_specialUnitary_expField_single_mul hHs hHt
    (⟨x₀, μ⟩ : LatticeLink (ι → ZMod (L * M)) ι) V₀
  have h10 : (Pi.single μ 1 : ι → ZMod M) ≠ 0 := pi_single_ne_zero hM2 μ
  have hx₀1 : V₀ ⟨x₀, μ⟩ = 1 := by
    rw [hx₀]
    exact hline a haL
  have hν0 := fun (t : ℝ) (z : ι → ZMod M) ↦ relativeLogAverageUnits_eq_zero_of_forall_ne
    (W := Unitary.toUnits ∘ toUnitaryField V₀) (W' := Unitary.toUnits ∘ toUnitaryField (V t))
    (l₀ := ⟨x₀, μ⟩) (by
      dsimp only
      rw [hi₀, hi₁]
      exact h10) (fun l hl ↦ by
        simp only [Function.comp_apply, toUnitaryField]
        rw [hVl t l hl]) z
  -- the average is the value on the crossing link
  have hval : ∀ t, ((𝓐 (V t) ⟨0, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      NormedSpace.exp (I • t • H) := fun t ↦ by
    rw [hstr (V t) fun l hl ↦ hVl t l fun h0 ↦ hl (by rw [h0]; exact ⟨rfl, hi₀, hi₁⟩),
      pathHolonomy_replicate_eq_of_forall_ne (Pi.single · 1) (V t) _ μ haL fun i hi hne ↦ ?_,
      ← hx₀, hV0 t, hx₀1, OneMemClass.coe_one, mul_one]
    rw [hVl t _ fun h0 ↦ hne (hia i hi (congrArg LatticeLink.site h0)), hline i hi]
  have hSt : ∀ t : ℝ, ((S M (Unitary.toUnits ∘ toUnitaryField V₀) (expField (t • (Pi.single
      ⟨x₀, μ⟩ H : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) *
        (Unitary.toUnits ∘ toUnitaryField V₀)) ⟨0, μ⟩ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          NormedSpace.exp (I • t • H) := fun t ↦ by
    rw [← hVu t, hag (V t), hν0 t, hν0 t, neg_zero, expUnit_zero, one_mul, mul_one, ← hval t]
    rfl
  have hS0 : S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V₀)
      ⟨0, μ⟩ = 1 := Units.ext (by
    have h1 := hSt 0
    rwa [zero_smul, zero_smul, smul_zero, NormedSpace.exp_zero, expField_zero, one_mul] at h1)
  have hdf := (hS.analyticOnNhd M hM (toUnitaryField V₀) ⟨0, μ⟩
    (fun p _ ↦ (hp p).trans hαα₀) 0 (mem_ball_self hS.flat.pos)).differentiableAt
  have hlogt : ∀ᶠ t in 𝓝 (0 : ℝ), localLog ℂ (Matrix n n ℂ) (NormedSpace.exp (I • t • H)) =
      I • t • H := by
    have hc : Continuous fun t : ℝ ↦ I • t • H := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).eventually (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.1
  have hder := fderiv_apply_eq_of_hasDerivAt_real_line
    (h := (Pi.single ⟨x₀, μ⟩ H : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) (v := H) hdf (by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • H) H 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const H
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hlogt] with t ht
      rw [zero_add, hS0, inv_one, mul_one, hSt t, ht, smul_smul, I_mul_I, neg_one_smul, neg_neg])
  have hbd := hS.norm_fderiv_le M hM (toUnitaryField V₀) ⟨0, μ⟩ α hα hαα₀ (fun p _ ↦ hp p)
    (Pi.single ⟨x₀, μ⟩ H)
  rw [hder] at hbd
  have h1 := hbd.trans (lineSum_add_doubleBlock_sum_single_le hL hd ⟨0, μ⟩ ⟨x₀, μ⟩ H
    (Pi.single_eq_same _ _) (fun l hl ↦ Pi.single_eq_of_ne hl _) C₁' hα)
  have hHn : 0 < ‖H‖ := norm_pos_iff.2 hH0
  have h2 : 1 * ‖H‖ ≤ (1 / 2 + |C₁'| * α) * ‖H‖ := by rwa [one_mul]
  linarith [le_of_mul_le_mul_right h2 hHn]

open scoped Classical in
/-- **No constants serve every member of the class**, although the members below have one germ
(`IsBlockAverage.ite_doubleBlockSmallSet`), `SU(n)`, `n ≥ 2`, `d ≥ 2`, `L ≥ 2`: for all `r`, `B`,
`α₀`, `C₁′` there is `ω > 0` such that no step with `IsStepChartAtPlaquette` at these constants is
the normalised average of the average (0.4) of CMP 109 cut at `ω`. At a background with one
plaquette `g`, `‖g - 1‖ = √n ω`, inside the double block, the cut average is the straight transport,
whose derivative in the crossing link of the straight line is an isometry, while the field
`norm_fderiv_le` of the bundle (CMP 98 (139)–(140)) allows `L^{1-d}` plus a multiple of `‖g - 1‖` at
one link. -/
theorem exists_not_isStepChartAtPlaquette_ite [Nontrivial n] (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν)
    (r B α₀ C₁' : ℝ) :
    ∃ ω > 0, ∀ S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ,
      IsStepChartAtPlaquette L 3 S r B α₀ C₁' →
      ¬ ∀ (V₀ V : LatticeLink (ι → ZMod (L * 3)) ι → Matrix.specialUnitaryGroup n ℂ)
          (c : LatticeLink (ι → ZMod 3) ι),
        S 3 (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V) c =
          expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L
              (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
              (torusBlockCenter L 3 c.site)) *
            Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
              (if V ∈ doubleBlockSmallSet n L 3 ω c then torusSpecialUnitaryBlockAverageMap L 3 V c
                else pathHolonomy (Pi.single · 1) V (torusBlockCenter L 3 c.site)
                  (List.replicate L (c.dir, true)))) *
            expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L
              (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
              (torusBlockCenter L 3 (c.target (Pi.single · 1)))) := by
  rcases le_or_gt α₀ 0 with hα₀ | hα₀
  · exact ⟨1, one_pos, fun S hS ↦ absurd hS.pos_α₀ hα₀.not_gt⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min α₀ (1 / (4 * (|C₁'| + 1))) := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ lt_min hα₀ (by positivity)
  have hCα : |C₁'| * α ≤ 1 / 4 := by
    have h1 : α * (4 * (|C₁'| + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hα ▸ min_le_right _ _)
    nlinarith
  obtain ⟨g, h, hg, hgh⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_lt_mul_ne (n := n)
    (show 0 < α / 4 by positivity)
  have hg0 : 0 < ‖(g : Matrix n n ℂ) - 1‖ := norm_pos_iff.2 fun h1 ↦ hgh (by
    rw [show g = 1 from Subtype.ext (sub_eq_zero.1 h1), one_mul, mul_one])
  have hsq : 0 < Real.sqrt (Fintype.card n) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  refine ⟨‖(g : Matrix n n ℂ) - 1‖ / Real.sqrt (Fintype.card n), div_pos hg0 hsq,
    fun S hS hag ↦ ?_⟩
  obtain ⟨𝓑, h𝓑⟩ : ∃ 𝓑 : (LatticeLink (ι → ZMod (L * 3)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod 3) ι → Matrix.specialUnitaryGroup n ℂ, ∀ V c, 𝓑 V c =
        if V ∈ doubleBlockSmallSet n L 3
            (‖(g : Matrix n n ℂ) - 1‖ / Real.sqrt (Fintype.card n)) c then
          torusSpecialUnitaryBlockAverageMap L 3 V c
        else pathHolonomy (Pi.single · 1) V (torusBlockCenter L 3 c.site)
          (List.replicate L (c.dir, true)) := ⟨_, fun _ _ ↦ rfl⟩
  simp only [← h𝓑] at hag
  have h1 := hS.one_half_le_of_straight (𝓐 := 𝓑) (V₀ := Function.update 1 ⟨0, μ⟩ g) (μ := μ) hL
    (Fintype.one_lt_card_iff.2 ⟨μ, ν, hμν.ne⟩) le_rfl (by norm_num) (fun V ↦ hag _ V ⟨0, μ⟩) hα0.le
    (hα ▸ min_le_left _ _) (fun p ↦
      (norm_plaquetteHolonomy_update_one_sub_one_le _ g p).trans (by linarith))
    (fun i _ ↦ update_one_apply_line hL (by norm_num) hμν.ne' g i) fun V hV ↦
      (h𝓑 V ⟨0, μ⟩).trans (ite_eq_right
        (notMem_doubleBlockSmallSet_of_forall_eq hL (by norm_num) hμν hV))
  linarith

end LatticeGauge
