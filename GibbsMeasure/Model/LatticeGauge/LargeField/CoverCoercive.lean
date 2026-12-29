/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryDistance
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainRegime

/-!
# Uniform comparison on mixed fibres

Control curvature on arbitrary families of blocks, even when the plaquettes
fold on a small torus. Relative axial gauge then puts any two fields with
small curvature profiles and close data within a common distance at every
level. Neither the number of plaquettes nor the depth enters the constants.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "SU" => Matrix.specialUnitaryGroup n ℂ

local notation "𝔸" => Matrix n n ℂ
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

/-- A finest bound at layer J propagates to any level i over the same sites.
Only fine plaquettes above the corners of the given plaquette are read.
Taking J = K gives the global spacing estimate. -/
theorem exists_norm_plaquetteHolonomy_finestAverage_le_of_cone_spacing (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] {K i J : ℕ}, i ≤ K → K - i ≤ J →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ a →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i x ∈ p.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : SU) : 𝔸) - 1‖ ≤ e * levelSpacing L J ^ 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) p : SU) : 𝔸) - 1‖ ≤
        2 * e * levelSpacing L (J - (K - i)) ^ 2 := by
  obtain ⟨C, w, hC, hw, H⟩ :=
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
      (L := L)).exists_norm_plaquetteHolonomy_finestAverage_le_of_cone hL
  obtain ⟨a, ha, hr⟩ := exists_pos_forall_le_regime_constants C w 0 hC hw le_rfl
  refine ⟨a, ha, ?_⟩
  intro N _ K i J hi hJ U e he hea p hp
  let t := e * levelSpacing L (J - (K - i)) ^ 2
  have ht : 0 ≤ t := mul_nonneg he (sq_nonneg _)
  have hte : t ≤ e := mul_le_of_le_one_right he (pow_le_one₀
    (levelSpacing_nonneg _ _) (by
      simpa [levelSpacing] using levelSpacing_anti (show 1 ≤ L by omega)
        (Nat.zero_le (J - (K - i)))))
  obtain ⟨hCt, hwt, -⟩ := hr t ht (hte.trans hea)
  have heq : e * levelSpacing L J ^ 2 = t / (L : ℝ) ^ (2 * (K - i)) := by
    unfold t levelSpacing
    rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, ← pow_mul, ← pow_mul,
      ← pow_add, show (J - (K - i)) * 2 + 2 * (K - i) = J * 2 by omega]
  have h := H N K i hi NeZero.one_le U t ht hCt hwt p fun q hq ↦ (hp q hq).trans_eq heq
  rw [mul_assoc]
  exact h.1.trans h.2

/-- Global curvature at the finest spacing controls every averaged plaquette at
its own spacing. The same threshold works even if the reduced plaquette folds. -/
theorem exists_norm_plaquetteHolonomy_finestAverage_le_spacing (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] {K : ℕ} (U : LevelField ι n L N K) (e : ℝ),
      0 ≤ e → e ≤ a →
      (∀ q, ‖((plaquetteHolonomy (Pi.single · 1) U q : SU) : Matrix n n ℂ) - 1‖ ≤
        e * levelSpacing L K ^ 2) →
      ∀ i ≤ K, ∀ p,
        ‖((plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) p : SU) : Matrix n n ℂ) - 1‖ ≤
          2 * e * levelSpacing L i ^ 2 := by
  obtain ⟨a, ha, H⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_le_of_cone_spacing (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N _ K U e he hea hU i hi p
  simpa only [Nat.sub_sub_self hi] using
    H hi (Nat.sub_le K i) U e he hea p (fun q _ ↦ hU q)

/-- Block curvature on any set of coarse sites whose blocks lie in a single
domain. This applies both to the chain domain and to each adjacent pair
in the axial estimate. The domain family need not be nested. -/
theorem exists_isPlaquetteBoundOver_finestAverage_of_subset (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] {K : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ a →
      (∀ q, ‖((plaquetteHolonomy (Pi.single · 1) U q : SU) : 𝔸) - 1‖ ≤
        e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∀ j < K, ∀ J, K - (j + 1) ≤ J → J ≤ K → ∀ S : Set (ι → ZMod (towerSize L N j)),
      (∀ x, towerIndex L N K j x ∈ S → x ∈ Ω J) →
      IsPlaquetteBoundOver L (towerSize L N j) S
        (2 * e * ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))))
        (toUnitaryLevelField (finestAverage L N (j + 1) U)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_le_of_cone_spacing (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N _ K Ω U e he hea hU j hj J hjJ hJ S hS p hp
  have hs : ((L : ℝ) ^ 2)⁻¹ ^ (J - (K - (j + 1))) =
      levelSpacing L (J - (K - (j + 1))) ^ 2 := by
    rw [levelSpacing, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hs]
  have eq := coe_plaquetteHolonomy_toUnitaryField (L := L) (N := towerSize L N j)
    (finestAverage L N (j + 1) U) p
  refine (congrArg (fun A : 𝔸 ↦ ‖A - 1‖) eq).trans_le ?_
  refine H (i := j + 1) (show j + 1 ≤ K from hj) hjJ U e he hea p fun q hq ↦ ?_
  have hmem : q.site ∈ Ω J := by
    apply hS
    rw [← torusBlockIndex_towerIndex_succ (show j + 1 ≤ K from hj)]
    apply hp
    exact (corners_eq p).subset
      (hq _ ⟨⟨q.site, q.dir1⟩, LatticePlaquette.mem_links.2 (Or.inl rfl), Or.inl rfl⟩)
  exact (hU q).trans (antitone_const_mul_levelSpacing_pow NeZero.one_le he 2
    (le_plaquetteLayer_of_mem _ hJ (Or.inl hmem)))

/-- Uniform comparison on the closed curvature profile. The gauge fixes the
lifted sites of every layer. It puts the second field on the relative axial
slice of the first and controls their separation simultaneously on all levels.
The gauge is unique on the root, which may be a proper domain. -/
theorem exists_isDomainRelativeAxial_norm_finestAverage_sub_le (hL : 2 ≤ L)
    {t : ℝ} (ht : 0 < t) :
    ∃ a C r : ℝ, 0 < a ∧ 0 < C ∧ 0 < r ∧ r ≤ t ∧
      ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ → ∀ e δ : ℝ, 0 ≤ e → e ≤ a → 0 ≤ δ →
      let P := fun W : LevelField ι n L N K ↦
        ∀ q, ‖((plaquetteHolonomy (Pi.single · 1) W q : SU) : 𝔸) - 1‖ ≤
          e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2
      ∀ U V, P U → P V →
      (∀ i b, ‖(mixedData Ω V i b : 𝔸) - mixedData Ω U i b‖ ≤ δ) →
      ∃ u : (ι → ZMod (towerSize L N K)) → SU,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        mixedData Ω (T u V) = mixedData Ω V ∧ IsDomainRelativeAxial r Ω U (T u V) ∧
        (∀ i ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
          (l.site ∈ domainCoarseSites Ω i ∨ l.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
          ‖(finestAverage L N i (T u V) l : 𝔸) - finestAverage L N i U l‖ ≤
            (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * δ + C * e) ∧
        ∀ v w : (ι → ZMod (towerSize L N K)) → SU,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, v (towerLift L N K i z) = 1) →
          (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, w (towerLift L N K i z) = 1) →
          IsDomainRelativeAxial r Ω U (T v V) → IsDomainRelativeAxial r Ω U (T w V) →
          ∀ x ∈ Ω 0, v x = w x := by
  obtain ⟨a, ha, H⟩ :=
    exists_isPlaquetteBoundOver_finestAverage_of_subset (ι := ι) (n := n) hL
  obtain ⟨ρ, hρ, Hρ⟩ := exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver
    n (ι := ι) (L := L)
  let r := min ρ (min t (1 / 4))
  have hr : 0 < r := lt_min hρ (lt_min ht (by norm_num))
  have hr' : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc, A⟩ := Hρ r hr
  let R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  obtain ⟨b, hb, B⟩ := exists_pos_forall_le_regime_constants 0 c (Fintype.card n * R)
    le_rfl hc (by unfold R; positivity)
  have hD : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (show 1 < L by omega)) two_ne_zero))
  let C := 256 * (Fintype.card ι + 1 : ℝ) ^ 3 * (L : ℝ) ^ 3 * (2 / (1 - ((L : ℝ) ^ 2)⁻¹))
  refine ⟨min a b, C, r, lt_min ha hb, by unfold C; positivity, hr,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ e δ he hea hδ P U V hU hV hd
  obtain ⟨-, hce, hn⟩ := B e he (le_min_iff.mp hea).2
  have H' (W) (hw : P W) := H (Ω := Ω) W e he (le_min_iff.mp hea).1 hw
  have chain (W) (hw : P W) (m) (hm : m < K) :
      IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) c
        (toUnitaryLevelField (finestAverage L N (m + 1) W)) := by
    have h := H' W hw m hm (K - (m + 1)) le_rfl (Nat.sub_le _ _)
      ↑(domainCoarseSites Ω m) fun x hx ↦ hΩ.antitone_le (by omega) (Nat.sub_le K m)
        ((hΩ.towerIndex_mem_image_iff hm.le le_rfl (Nat.sub_le _ _) x).1 hx)
    rw [Nat.sub_self, pow_zero, mul_one] at h
    exact fun p hp ↦ (h p hp).trans hce
  obtain ⟨⟨u, hu, heq, hax⟩, huniq⟩ := A N K M ϱ Ω hΩ U V (chain U hU) (chain V hV)
  have hw : P (T u V) := by
    intro q
    rw [← Matrix.specialUnitaryGroup.coe_toUnitary, ← plaquetteHolonomy_toUnitaryLevelField,
      toUnitaryLevelField_gaugeTransform, norm_plaquetteHolonomy_gaugeTransform_sub_one,
      plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact hV q
  have mono {W} (hw : IsDomainRelativeAxial r Ω U W) : IsDomainRelativeAxial ρ Ω U W :=
    fun m hm x hx hy ↦ (hw m hm x hx hy).mono (min_le_left _ _)
  refine ⟨u, hu, heq, hax, fun i hi l hl ↦ ?_, fun v w hv hw hv' hw' ↦
    huniq v w hv hw (mono hv') (mono hw')⟩
  rw [mul_assoc] at hn
  have key := norm_finestAverage_sub_le_of_isDomainRelativeAxial hL hΩ hϱ hr'
    (show 0 ≤ 2 * e by positivity) hδ hn hax
    (fun i b ↦ by simpa only [congrFun (congrFun heq i) b] using hd i b)
    (fun j hj z μ J hjJ hJ hz ↦
      ⟨H' U hU j hj J hjJ hJ _ hz, H' _ hw j hj J hjJ hJ _ hz⟩) hi l hl
  exact key.trans_eq (by unfold C; ring)

/-- Diameter of an exact fibre modulo rooted gauges, in the uniform norm.
The plaquette profile is closed. No link bound is needed. -/
theorem exists_gaugeTransform_norm_sub_le_of_mixedData_eq (hL : 2 ≤ L) :
    ∃ a C r : ℝ, 0 < a ∧ 0 < C ∧ 0 < r ∧
      ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ e : ℝ, 0 ≤ e → e ≤ a →
      let P := fun W : LevelField ι n L N K ↦
        ∀ q, ‖((plaquetteHolonomy (Pi.single · 1) W q : SU) : 𝔸) - 1‖ ≤
          e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2
      ∀ U V, P U → P V → mixedData Ω V = mixedData Ω U →
      (IsDomainRelativeAxial r Ω U V →
        (∃ v : (ι → ZMod (towerSize L N K)) → SU,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, v (towerLift L N K i z) = 1) ∧ U = T v V) →
        U = V) ∧
      ∃ u : (ι → ZMod (towerSize L N K)) → SU,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        mixedData Ω (T u V) = mixedData Ω U ∧ IsDomainRelativeAxial r Ω U (T u V) ∧
        ‖(fun l ↦ ((T u V l : SU) : 𝔸)) - fun l ↦ (U l : 𝔸)‖ ≤ C * e := by
  obtain ⟨a, C, r, ha, hC, hr, -, H⟩ := exists_isDomainRelativeAxial_norm_finestAverage_sub_le
    (ι := ι) (n := n) hL (t := 1 / 4) (by norm_num)
  refine ⟨a, C, r, ha, hC, hr, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hϱ e he hea P U V hU hV hd
  obtain ⟨u, hu, heq, hax, ht, huniq⟩ := H hΩ hϱ e 0 he hea le_rfl U V hU hV
    (fun i b ↦ by simp only [congrFun (congrFun hd i) b, sub_self, norm_zero, le_refl])
  constructor
  · rintro hv ⟨v, hv', he⟩
    have h1 : v = 1 := funext fun x ↦ huniq v 1 hv' (fun _ _ _ _ ↦ rfl)
      (by rw [← he]; exact isDomainRelativeAxial_self hr Ω U)
      (by rw [gaugeTransform_one]; exact hv) x (by simp [hroot])
    rwa [h1, gaugeTransform_one] at he
  refine ⟨u, hu, heq.trans hd, hax,
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le he)).2 fun l ↦ ?_⟩
  have hs : domainCoarseSites Ω K = univ := by
    simp [domainCoarseSites, hroot,
      show towerIndex (ι := ι) L N K K = id from funext towerIndex_self]
  simpa only [finestAverage_self_apply, mul_zero, zero_add, Pi.sub_apply] using
    ht K le_rfl l (Or.inl (by simp [hs]))

/-- The distance to the rooted orbit of a flat field is controlled by the finest
curvature in units of the coarsest spacing. Both constants precede the period and
depth. The datum is fixed exactly. -/
theorem exists_gaugeTransform_norm_sub_le_of_flat (hL : 2 ≤ L) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ U V : LevelField ι n L N K, (∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) →
      mixedData Ω V = mixedData Ω U → ∀ e : ℝ, 0 ≤ e → e ≤ a →
      (∀ q, ‖((plaquetteHolonomy (Pi.single · 1) V q : SU) : Matrix n n ℂ) - 1‖ ≤
        e * levelSpacing L K ^ 2) →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        ‖(fun l ↦ ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u V l : SU) : Matrix n n ℂ)) - fun l ↦ (U l : Matrix n n ℂ)‖ ≤ C * e := by
  obtain ⟨a, C, r, ha, hC, -, H⟩ :=
    exists_gaugeTransform_norm_sub_le_of_mixedData_eq (ι := ι) (n := n) hL
  refine ⟨a, C, ha, hC, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hϱ U V hU hd e he hea hV
  obtain ⟨-, u, hu, -, -, ht⟩ := H hΩ hroot hϱ e he hea U V
    (fun p ↦ by simp [hU p, mul_nonneg he (sq_nonneg _)])
    (fun p ↦ (hV p).trans (antitone_const_mul_levelSpacing_pow NeZero.one_le he 2
      (plaquetteLayer_le _ _ _ _))) hd
  exact ⟨u, hu, ht⟩

open Matrix.specialUnitaryGroup

/-- At one uniform radius, a rooted translate of every field on the same
closed fibre lies in the exponential chart of the reference field. Its
coordinate has norm at most a constant times the plaquette threshold. -/
theorem exists_expTracelessPart_mul_eq_gaugeTransform_of_mixedData_eq (hL : 2 ≤ L) :
    ∃ a C ρ : ℝ, 0 < a ∧ 0 < C ∧ 0 < ρ ∧
      ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ e : ℝ, 0 ≤ e → e ≤ a →
      let P := fun W : LevelField ι n L N K ↦
        ∀ q, ‖((plaquetteHolonomy (Pi.single · 1) W q : SU) : 𝔸) - 1‖ ≤
          e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2
      ∀ U V, P U → P V → mixedData Ω V = mixedData Ω U →
      let ψ := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix.tracelessSelfAdjoint n) l ↦
          expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      (IsDomainRelativeAxial ρ Ω U V →
        (∃ v : (ι → ZMod (towerSize L N K)) → SU,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, v (towerLift L N K i z) = 1) ∧ U = T v V) →
        U = V) ∧
      ∃ x, ‖x‖ ≤ C * e ∧ mixedData Ω (ψ x) = mixedData Ω U ∧
        IsDomainRelativeAxial ρ Ω U (ψ x) ∧
        ∃ u : (ι → ZMod (towerSize L N K)) → SU,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧ ψ x = T u V := by
  obtain ⟨a, C, ρ, ha, hC, hρ, H⟩ :=
    exists_gaugeTransform_norm_sub_le_of_mixedData_eq (ι := ι) (n := n) hL
  let r : ℝ := 4 / max 2 (Fintype.card n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min a (r / 2 / C), Real.pi / 2 * C, ρ, lt_min ha (by positivity),
    by positivity, hρ, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hϱ e he hea P U V hU hV hd ψ
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hea
  obtain ⟨huniq, u, hu, heq, hax, ht⟩ := H hΩ hroot hϱ e he h₁ U V hU hV hd
  have hlt : C * e < r := by
    rw [mul_comm]
    exact ((le_div_iff₀ hC).mp h₂).trans_lt (half_lt_self hr)
  have hb := (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le he)).1 ht
  choose x hx hw using fun l ↦
    exists_expTracelessPart_mul_eq_of_norm_sub_lt (U l) (T u V l) ((hb l).trans_lt hlt)
  have eq : ψ x = T u V := funext hw
  refine ⟨huniq, x, ?_, by rw [eq]; exact heq, by rw [eq]; exact hax, u, hu, eq⟩
  rw [mul_assoc]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦
    (hx l).trans (mul_le_mul_of_nonneg_left (hb l) (by positivity))

end LatticeGauge.LargeField
