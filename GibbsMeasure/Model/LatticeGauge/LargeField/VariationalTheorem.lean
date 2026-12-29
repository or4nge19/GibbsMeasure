/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularityChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitTorusConfigurationZero
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.RootedMixedData
public import GibbsMeasure.Model.LatticeGauge.LargeField.VariationalProblemTorus

/-!
# The variational problem with data of small curvature

T. Bałaban, CMP 102 (1985), 277, Theorem 1, p. 279, without the regularity (9)–(10), for `SU(n)`,
every `n`, and `L ≥ 2`: for data `Φ` with the curvature condition (7) the action has a minimal
configuration in the space (8), it is critical in every space (6), and the critical configurations
of (6) are in its orbit. The averages are the double-contour averages (0.4) of CMP 109.

* `LargeField.exists_mixedCurvatureSmall_mixedData_of_mem_domainRegularSet`: the averages of a field
  of the class (2) satisfy (7), with a constant independent of the depth;
* `LargeField.exists_minimal_and_unique_critical_of_root_of_le`, `…_of_root`: the first domain is
  the torus, for a large volume and for every volume;
* `LargeField.exists_minimal_and_unique_critical_of_mixedCurvatureSmall`: every volume and every
  first domain, the data extended by `1` off the first domain;
* `LargeField.exists_gaugeTransform_eq_of_isCriticalConfiguration`,
  `LargeField.exists_isDomainMinimiser_of_mixedCurvatureSmall`: its uniqueness clause with one
  constant, and its existence clause in the space (6).
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]

local notation "Σ[" N ", " K "]" => ι → ZMod (towerSize L N K)
local notation "𝒥[" N ", " K "]" => fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ)
local notation "ℛ[" N ", " K "](" a ", " b ", " k ", " Y ")" =>
  (Set.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
    (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ a) (fun _ ↦ a) b k Y))

/-- **A critical configuration of a class is critical in every larger class** (T. Bałaban, CMP 102
(1985), 277, Theorem 1, p. 279): the classes are open. -/
theorem isCriticalConfiguration_of_le {N K : ℕ} [NeZero N]
    {Ω Ω' : ℕ → Finset (Σ[N, K])} {k : ℕ} {Y : Set (Σ[N, K])} {Φ : MixedField ι n L N K Ω}
    {a b : ℝ} (hab : a ≤ b) {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction Y) (mixedData Ω) ℛ[N, K](a, Ω', k, Y)
      Φ U) :
    IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction Y) (mixedData Ω) ℛ[N, K](b, Ω', k, Y)
      Φ U := by
  have hc := continuous_plaquetteDivergence (A := Matrix n n ℂ)
    (fun μ ↦ (Pi.single μ 1 : Σ[N, K])) 1
  have ha : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ a) (fun _ ↦ a) Ω'
        k Y := hU.1
  have hb := domainRegularSet_mono (fun _ ↦ hab) (fun _ ↦ hab) _ ha
  exact (isCriticalConfiguration_iff_of_mem_domainRegularSet hc hb).2
    ((isCriticalConfiguration_iff_of_mem_domainRegularSet hc ha).1 hU)

/-- **A minimal configuration of a class is critical in every larger class.** -/
theorem isCriticalConfiguration_of_isMinimalConfiguration_of_le {N K : ℕ} [NeZero N]
    {Ω Ω' : ℕ → Finset (Σ[N, K])} {k : ℕ} {Y : Set (Σ[N, K])} {Φ : MixedField ι n L N K Ω}
    {a b : ℝ} (hab : a ≤ b) {U : LevelField ι n L N K}
    (hU : IsMinimalConfiguration (domainWilsonAction Y) (mixedData Ω) ℛ[N, K](a, Ω', k, Y) Φ U) :
    IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction Y) (mixedData Ω) ℛ[N, K](b, Ω', k, Y)
      Φ U := by
  obtain ⟨S, hSd, hS⟩ := exists_differentiable_domainWilsonAction (n := n) Y
  exact isCriticalConfiguration_of_le hab (hU.isCriticalConfiguration hS (hSd _))

/-- **The fine sites in the blocks of the corners of a plaquette of `Λ_j` are in `Ω_{j-1}`**,
`j = K - i`, for a sequence rooted at the torus with separation `ϱ ≥ 2 d L`. -/
theorem le_layer_of_isMixedPlaquette {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ) (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {i : Fin (K + 1)} {p : LatticePlaquette (Σ[N, i]) ι} (hp : IsMixedPlaquette Ω i p)
    {x : Σ[N, K]} (hx : towerIndex L N K i x ∈ p.corners (Pi.single · 1)) :
    K - i - 1 ≤ Multiscale.layer K Ω x := by
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hL := NeZero.pos L
  rcases Nat.eq_zero_or_pos (K - i - 1) with h | hpos
  · exact h ▸ Nat.zero_le _
  have hi1 : (i : ℕ) + 1 ≤ K := by omega
  refine (hΩ.mem_iff_le_layer (by omega) (h0 ▸ mem_univ x)).1 ?_
  by_contra hxΩ
  obtain ⟨c, hcc, hcΩ⟩ : ∃ c ∈ ({p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (Σ[N, i])), c ∈ (Ω (K - i)).image (towerIndex L N K i) := by
    rcases hp.1 with h | h | h | h <;> exact ⟨_, by simp, h⟩
  obtain ⟨t, ht⟩ : ∃ t, t = towerIndex L N K ((i : ℕ) + 1) x := ⟨_, rfl⟩
  have hs' : torusBlockIndex L (towerSize L N i) t = towerIndex L N K i x := by
    rw [← towerIndex_towerIndex (by omega : (i : ℕ) ≤ (i : ℕ) + 1) hi1, ← ht]
    exact ((towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl t).trans (towerIndex_self _)).symm
  have hy : towerCorner L N K ((i : ℕ) + 1) t ∉ Ω (K - i - 1) := fun hy ↦ hxΩ <| by
    refine hΩ.mem_of_blockCorner_eq hL (by omega) ?_ hy
    rw [show K - i - 1 = K - (i + 1) by omega]
    exact ((towerIndex_eq_iff_blockCorner_eq hi1 t x).1 ht.symm).symm
  obtain ⟨x₀, hx₀, hx₀c⟩ := mem_image.1 hcΩ
  have hx' : towerCorner L N K i c ∈ Ω (K - i - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hx₀
    rw [← towerIndex_eq_iff hiK, hx₀c, towerIndex_towerCorner hiK]
  have hsep := hΩ.separated (K - i - 1) (by omega) _ hy _ hx'
  obtain ⟨δ, hδ, hcδ⟩ := exists_eq_add_of_mem_corners_of_mem_corners p
    (show torusBlockIndex L (towerSize L N i) t ∈ _ by
      rw [hs']; simpa only [LatticeGauge.corners_eq] using hx) hcc
  have hdist := (Nat.cast_le (α := ℝ)).2 (dist_towerCorner_le hi1 hδ hcδ)
  push_cast at hdist
  have hpow : (L : ℝ) ^ (K - i) = L * (L : ℝ) ^ (K - i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := by positivity
  nlinarith

/-- **The averages of a field of the class (2) satisfy the curvature condition (7)** (T. Bałaban,
CMP 102 (1985), 277, p. 278), `L ≥ 2`, on a sequence rooted at the torus: the threshold of (7) is
`2 L² α` if that of (2) is `α`, at every depth. -/
theorem exists_mixedCurvatureSmall_mixedData_of_mem_domainRegularSet (hL : 2 ≤ L) :
    ∃ a > (0 : ℝ), ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])},
      3 ≤ N → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    ∀ α : ℝ, 0 < α → α ≤ a → ∀ U : LevelField ι n L N K, U ∈ ℛ[N, K](α, Ω, K, Set.univ) →
      MixedCurvatureSmall Ω (2 * ((L : ℝ) ^ 2 * α)) (mixedData Ω U) := by
  obtain ⟨C, ϖ, hC, hϖ, H⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_torusSpecialUnitaryBlockAverageMap_sub_one_le
      (ι := ι) (n := n) hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  refine ⟨min (1 / (3 * (C + 1))) (ϖ / 2) / (L : ℝ) ^ 2,
    div_pos (lt_min (by positivity) (by positivity)) (by positivity), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 α hα hαa U hU
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (L : ℝ) ^ 2 * α := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβa : β ≤ min (1 / (3 * (C + 1))) (ϖ / 2) := by
    rw [hβ, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 hαa
  rw [le_min_iff] at hβa
  have hCβ : C * β ≤ 1 / 3 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 3 * (C + 1))).1 hβa.1
    nlinarith
  rw [← hβ, mixedCurvatureSmall_mixedData_iff_of_isDomainSequence hΩ h0 hϱ]
  intro i p hp
  have h := H N K i i.is_le (hN.trans (le_towerSize i)) U β hβ0.le hCβ (by linarith [hβa.2]) p
    fun q hq ↦ by
      have h1 := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
        (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) (NeZero.pos L) hα.le (fun _ _ ↦ le_rfl) hU q
      rw [plaquetteHolonomy_toUnitaryLevelField] at h1
      refine h1.trans ?_
      have hs : 0 < Multiscale.layerScale L K Ω q.site := Multiscale.layerScale_pos (NeZero.pos L) _
      have h2 := le_layer_of_isMixedPlaquette hΩ h0 hϱ hp
        (hq q.site (by rw [LatticeGauge.corners_eq]; simp))
      have h3 : (L : ℝ) ^ (K - i) ≤ L * Multiscale.layerScale L K Ω q.site := by
        rw [Multiscale.layerScale, ← pow_succ']
        exact pow_le_pow_right₀ hL1 (by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity), hβ, mul_comm 2, pow_mul]
      calc α * ((L : ℝ) ^ (K - i)) ^ 2 ≤ α * (L * Multiscale.layerScale L K Ω q.site) ^ 2 := by
            gcongr
        _ = _ := by ring
  refine h.trans_lt ?_
  nlinarith

/-- **The variational problem on a large torus**, the first domain being the torus, `SU(n)`,
`L ≥ 2` (T. Bałaban, CMP 102 (1985), 277, Theorem 1, p. 279, without (9)–(10)). There are `ν`, `ϱ₀`,
`a₀, a₁ > 0` and `B₃ ≥ max(1, 4d)` with `B₃a₁ ≤ a₀`, bound before the volume `N ≥ ν`, the depth, the
domain sequence and the data, such that for data `Φ` of curvature less than `ε₁ ≤ a₁` the action has
a minimal configuration `U` in the class of threshold `B₃ε₁`, and for `B₃ε₁ ≤ e ≤ a₀` the critical
configurations of the class of threshold `e` are the transforms of `U` by the gauge transformations
equal to `1` at the lifts. The existence is the induction on the depth (11)–(14), p. 280, from
Propositions 7 and 8; the uniqueness is that of Proposition 7. -/
theorem exists_minimal_and_unique_critical_of_root_of_le [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ (ν : ℕ) (ϱ₀ a₀ a₁ B₃ : ℝ), 0 < a₀ ∧ 0 < a₁ ∧ 1 ≤ B₃ ∧ 4 * (Fintype.card ι : ℝ) ≤ B₃ ∧
      B₃ * a₁ ≤ a₀ ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])},
      ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K,
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ a₁ → ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ →
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
        (mixedData (truncatedDomains Ω k))
        ℛ[N, K](B₃ * ε₁, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ U ∧
      ∀ e : ℝ, B₃ * ε₁ ≤ e → e ≤ a₀ →
        let crit := IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
          (mixedData (truncatedDomains Ω k))
          ℛ[N, K](e, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ
        crit U ∧ ∀ U', crit U' ↔ ∃ u : Σ[N, K] → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨B₃, a₅, ϱ₅, ν₅, hB1, hB4, ha₅, H5⟩ :=
    exists_mem_domainRegularSet_max_of_isCriticalConfiguration (ι := ι) (n := n) hL
  have hB3 : 0 < B₃ := one_pos.trans_le hB1
  obtain ⟨ν₇, ϱ₇, B₅, a₇, hB₅, ha₇, H7⟩ :=
    exists_isDomainMinimiser_of_background_step (ι := ι) (n := n) hL hB3
  obtain ⟨αs, hαs, ϱs, νs, H3⟩ :=
    exists_isCriticalConfiguration_iff_gaugeTransform (ι := ι) (n := n) hL
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
    C = 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    exact le_add_of_nonneg_right (by positivity)
  have hB50 : 0 < B₅ := hB3.trans_le hB₅
  have hBC : 0 < B₅ * C := mul_pos hB50 (one_pos.trans_le hC1)
  refine ⟨max ν₅ (max ν₇ νs), max (max ϱ₅ ϱ₇) (max ϱs ((L : ℝ) * (Fintype.card ι + 4))),
    min a₅ αs, min (min a₇ (a₅ / (B₅ * C))) (min a₅ αs / B₃), B₃, lt_min ha₅ hαs,
    lt_min (lt_min ha₇ (div_pos ha₅ hBC)) (div_pos (lt_min ha₅ hαs) hB3), hB1, hB4,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hB3.le).trans_eq (mul_div_cancel₀ _ hB3.ne'), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 k hk ε₁ hε₁ hεa Φ hΦ
  simp only [max_le_iff] at hN hϱ
  obtain ⟨hN5, hN7, hNs⟩ := hN
  obtain ⟨⟨hϱ5, hϱ7⟩, hϱs, hϱL⟩ := hϱ
  have hεa7 : ε₁ ≤ a₇ := hεa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεa5 : ε₁ * (B₅ * C) ≤ a₅ :=
    (le_div_iff₀ hBC).1 (hεa.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨U, hU⟩ : ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
        (mixedData (truncatedDomains Ω k))
        ℛ[N, K](B₃ * ε₁, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ U := by
    cases k with
    | zero =>
      obtain ⟨U, hU, -⟩ :=
        exists_minimalOrbit_and_unique_criticalOrbit_zero hε₁ hB1 (by linarith) Φ hΦ
      exact ⟨U, hU⟩
    | succ k =>
      have hsize (e : ℝ) (he : e = (1 + 4 * (1 + Real.pi) *
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∨ e = ε₁) :
          0 < e ∧ e ≤ C * ε₁ := by
        rw [← hC] at he
        rcases he with rfl | rfl
        · exact ⟨mul_pos (one_pos.trans_le hC1) hε₁, le_rfl⟩
        · exact ⟨hε₁, le_mul_of_one_le_left hε₁.le hC1⟩
      refine exists_isMinimalConfiguration_of_step_of_separated_of_halving hΩ hϱL hε₁ hB1 hB4 hB₅
        (a₅ := a₅) (fun e C₁ he k hk Φ _ U₀ hU₀ h ↦
          H7 N hN7 K M ϱ hϱ7 Ω hΩ h0 ε₁ hε₁ hεa7 e C₁ he k hk Φ U₀ hU₀ h) (fun e he ↦ ?_)
        (fun e he k hk Φ hΦ ε₀ hε₀ U hU ↦ ?_) k hk Φ hΦ
      · refine (mul_le_mul_of_nonneg_left (hsize e he).2 hB50.le).trans ?_
        linarith
      · rw [← domainRegularSet_truncatedDomains_self] at hU ⊢
        exact (H5 hN5 hϱ5 hΩ h0 hk (hsize e he).1 hε₀ Φ U hΦ hU).1
  refine ⟨U, hU, fun e h₁ h₂ ↦ ?_⟩
  intro crit
  have hc : crit U := isCriticalConfiguration_of_isMinimalConfiguration_of_le h₁ hU
  exact ⟨hc, fun U' ↦ H3 hNs hϱs hΩ h0 k hk e (h₂.trans (min_le_right _ _)) Φ U U' hc⟩

/-- **The variational problem on a sequence rooted at the torus, every volume**: the statement of
`exists_minimal_and_unique_critical_of_root_of_le` for every `N`, by descent from a cover. -/
theorem exists_minimal_and_unique_critical_of_root [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ ϱ₀ a₀ a₁ B₃ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 1 ≤ B₃ ∧ 4 * (Fintype.card ι : ℝ) ≤ B₃ ∧
      B₃ * a₁ ≤ a₀ ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K,
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ a₁ → ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ →
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
        (mixedData (truncatedDomains Ω k))
        ℛ[N, K](B₃ * ε₁, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ U ∧
      ∀ e : ℝ, B₃ * ε₁ ≤ e → e ≤ a₀ →
        let crit := IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
          (mixedData (truncatedDomains Ω k))
          ℛ[N, K](e, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ
        crit U ∧ ∀ U', crit U' ↔ ∃ u : Σ[N, K] → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨ν, ϱ₁, b₀, b₁, B₃, hb₀, hb₁, hB1, hB4, -, H⟩ :=
    exists_minimal_and_unique_critical_of_root_of_le (ι := ι) (n := n) hL
  obtain ⟨e₀, he₀, Hl⟩ :=
    exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains (ι := ι) (n := n) hL
  have hB3 : 0 < B₃ := one_pos.trans_le hB1
  refine ⟨max ϱ₁ (2 * Fintype.card ι * L), min b₀ e₀, min b₁ (min b₀ e₀ / B₃), B₃, lt_min hb₀ he₀,
    lt_min hb₁ (div_pos (lt_min hb₀ he₀) hB3), hB1, hB4,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hB3.le).trans_eq (mul_div_cancel₀ _ hB3.ne'), ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ h0 k hk ε₁ hε₁ hεa Φ hΦ
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ1, hϱd⟩ := hϱ
  have hεb : B₃ * ε₁ ≤ min b₀ e₀ :=
    (mul_le_mul_of_nonneg_left (hεa.trans (min_le_right _ _)) hB3.le).trans_eq
      (mul_div_cancel₀ _ hB3.ne')
  have ht := isDomainSequence_truncatedDomains hΩ k
  have ht0 : truncatedDomains Ω k 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  -- the cover
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = N * (ν + 1) := ⟨_, rfl⟩
  have hNP : N ∣ P := ⟨_, hP⟩
  have hP0 : NeZero P := ⟨by rw [hP]; exact mul_ne_zero (NeZero.ne N) ν.succ_ne_zero⟩
  have hνP : ν ≤ P := by
    rw [hP]
    exact ν.le_succ.trans (Nat.le_mul_of_pos_left _ (NeZero.pos N))
  have hX := ht.filter_torusReduce hNP
  have hX0 : univ.filter (Abelian.torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈
      truncatedDomains Ω k 0) = univ := by
    rw [ht0]
    exact filter_true_of_mem fun _ _ ↦ mem_univ _
  have hXk : truncatedDomains (fun j ↦ univ.filter
      (Abelian.torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ truncatedDomains Ω k j)) k =
      fun j ↦ univ.filter
        (Abelian.torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ truncatedDomains Ω k j) := by
    funext j
    simp only [truncatedDomains]
    split_ifs
    · rfl
    · simp
  have hcov := H hνP hϱ1 hX hX0 k hk ε₁ hε₁ (hεa.trans (min_le_left _ _))
  rw [hXk, hX0, coe_univ] at hcov
  have hcov' := hcov (pullbackMixedField hNP ht Φ)
    ((mixedCurvatureSmall_pullbackMixedField_iff hNP ht ε₁ Φ).2 hΦ)
  rw [h0, coe_univ]
  obtain ⟨U, hU, hu⟩ := exists_minimal_critical_unique_of_torusReduce
    (Win := fun e ↦ B₃ * ε₁ ≤ e ∧ e ≤ min b₀ e₀) (e₁ := B₃ * ε₁) (e₀ := B₃ * ε₁) hNP ht ht0 hϱd k Φ
    ⟨le_rfl, hεb⟩
    (hcov'.imp fun U hU ↦ ⟨hU.1, fun e he ↦
      (hU.2 e he.1 (he.2.trans (min_le_left _ _))).imp_right fun h U' ↦ (h U').1⟩)
    fun e he U' hU' ↦ Hl hNP hΩ hϱd k hk Φ e (he.2.trans (min_le_right _ _)) U' hU'
  refine ⟨U, hU, fun e h₁ h₂ ↦ ?_⟩
  obtain ⟨hc, hu⟩ := hu e ⟨h₁, h₂⟩
  refine ⟨hc, fun U' ↦ ⟨hu U', ?_⟩⟩
  rintro ⟨u, hu1, rfl⟩
  exact (isCriticalConfiguration_gaugeTransform_iff_of_towerLift ht ht0 hϱd u hu1 U).2 hc

/-- **The data extended by `1` off the first domain keep the curvature condition (7).** -/
theorem MixedCurvatureSmall.ite_zero_univ {N K M : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (Σ[N, K])} (hΩ : IsDomainSequence L N K M ϱ Ω) {ε : ℝ} (hε : 0 < ε)
    {Φ : MixedField ι n L N K Ω} (hΦ : MixedCurvatureSmall Ω ε Φ) :
    MixedCurvatureSmall (fun j ↦ if j = 0 then univ else Ω j) ε
      (fun i b ↦ extendRetained Ω Φ i b.1) :=
  (mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap
    (Ω := fun j ↦ if j = 0 then univ else Ω j) ε (fun i b ↦ extendRetained Ω Φ i b.1)).mp
      (MixedCurvatureSmallOf.ite_zero_univ hΩ hε
        ((mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap ε Φ).mpr hΦ))

/-- **The variational problem with data of small curvature**, `SU(n)`, `L ≥ 2` (T. Bałaban, CMP 102
(1985), 277, Theorem 1, p. 279, without (9)–(10)). There are `ϱ₀`, `a₀, a₁, B₃ > 0` with
`B₃a₁ ≤ a₀`, bound before the volume, the depth `k`, the domain sequence and the data, such that for
data `Φ` with (7) at `ε₁ ≤ a₁` there is a minimal configuration `U` in the space (8), and for
`B₃ε₁ ≤ ε₀ ≤ a₀` it is critical in the space (6) and every critical configuration of (6) is, on the
links meeting `Ω₀`, the transform of `U` by a gauge transformation equal to `1` at the lifts.

AGAINST THE PRINT: the constants depend also on `n`, and they must: no `a₀` serves every `n`
(`eventually_not_unique_critical_pullbackMixedField`, `…LargeField.CoverFluxWitness`; in the form of
this theorem, `not_exists_forall_gaugeTransform_eq_of_isCriticalConfiguration`,
`…LargeField.VariationalTheoremWitness`). At a first domain smaller than the torus the data are
extended by `1` and (7) is that of the extended data, which is not gauge invariant off `Ω₀`. -/
theorem exists_minimal_and_unique_critical_of_mixedCurvatureSmall [Nonempty ι] [Nonempty n]
    (hL : 2 ≤ L) :
    ∃ ϱ₀ a₀ a₁ B₃ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 0 < B₃ ∧ B₃ * a₁ ≤ a₀ ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → ∀ k ≤ K,
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ a₁ → ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ →
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
        (mixedData (truncatedDomains Ω k))
        ℛ[N, K](B₃ * ε₁, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ U ∧
      ∀ ε₀ : ℝ, B₃ * ε₁ ≤ ε₀ → ε₀ ≤ a₀ →
        IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
          (mixedData (truncatedDomains Ω k))
          ℛ[N, K](ε₀, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ U ∧
        ∀ U' : LevelField ι n L N K,
          IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
            (mixedData (truncatedDomains Ω k))
            ℛ[N, K](ε₀, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ U' →
          ∃ u : Σ[N, K] → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
              u (towerLift L N K i z) = 1) ∧
            ∀ l : LatticeLink (Σ[N, K]) ι, l.Meets (Pi.single · 1) (Ω 0 : Set (Σ[N, K])) →
              U' l =
                gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l := by
  obtain ⟨ϱ₁, a₀, a₁, B₃, ha₀, ha₁, hB1, hB4, hBa, H⟩ :=
    exists_minimal_and_unique_critical_of_root (ι := ι) (n := n) hL
  have hB3 : 0 < B₃ := one_pos.trans_le hB1
  refine ⟨max ϱ₁ (max 4 (L : ℝ)), a₀, a₁, B₃, ha₀, ha₁, hB3, hBa, ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ k hk ε₁ hε₁ hεa Φ hΦ
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ1, hϱ4, hϱL⟩ := hϱ
  have ht := isDomainSequence_truncatedDomains hΩ k
  have hroot : truncatedDomains (fun j ↦ if j = 0 then univ else Ω j) k =
      fun j ↦ if j = 0 then univ else truncatedDomains Ω k j := by
    funext j
    simp only [truncatedDomains]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hT := H hϱ1 hΩ.ite_zero_univ rfl k hk ε₁ hε₁ hεa
  rw [hroot, ite_eq_left rfl, coe_univ] at hT
  obtain ⟨U₁, hU₁, hu₁⟩ := hT _ (MixedCurvatureSmall.ite_zero_univ ht hε₁ hΦ)
  have hw (e : ℝ) (he : B₃ * ε₁ ≤ e ∧ e ≤ a₀) :
      ε₁ ≤ e ∧ Fintype.card ι * (2 * ε₁) < e := by
    have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have h₁ := mul_le_mul_of_nonneg_right hB4 hε₁.le
    have h₂ := mul_le_mul_of_nonneg_right hc hε₁.le
    constructor <;> linarith only [h₁, h₂, hε₁, he.1]
  have hsmall : MixedCurvatureSmallOf (truncatedDomains Ω k) ε₁ Φ
      (fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :=
    (mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap ε₁ Φ).mpr hΦ
  have h := exists_minimal_critical_unique_of_rootUniv (Φ := Φ)
    (A := fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U)
    (Win := fun e ↦ B₃ * ε₁ ≤ e ∧ e ≤ a₀) ht hϱ4 hk
    (fun _ _ h ↦ LatticeGauge.mixedData_congr_of_meets ht hϱL h)
    (Ω' := fun j ↦ if j = 0 then univ else truncatedDomains Ω k j)
    (Ψ := fun i b ↦ extendRetained (truncatedDomains Ω k) Φ i b.1) rfl
    (fun i b ↦ by simp [extendRetained, b.2]) hε₁.le
    (MixedCurvatureSmallOf.ite_zero_univ ht hε₁ hsmall) (e₁ := B₃ * ε₁)
    ⟨le_rfl, (mul_le_mul_of_nonneg_left hεa hB3.le).trans hBa⟩ hw
    ⟨U₁, hU₁, fun e he ↦ (hu₁ e he.1 he.2).imp_right fun h U' ↦ (h U').1⟩
  rw [truncatedDomains_of_le (Nat.zero_le k)] at h
  obtain ⟨U, hm, hu⟩ := h
  exact ⟨U, hm, fun e h₁ h₂ ↦ hu e ⟨h₁, h₂⟩⟩

/-- **Uniqueness of the critical orbit** (T. Bałaban, CMP 102 (1985), 277, Theorem 1, p. 279), with
one constant `a`, bound before the volume, the depth and the domain sequence: for data with (7) at
`a`, two critical configurations of a space (6) with `ε₀ ≤ a` are, on the links meeting `Ω₀`,
transforms of each other by a gauge transformation equal to `1` at the lifts. No relation between
the curvature of the data and `ε₀` is asked. -/
theorem exists_gaugeTransform_eq_of_isCriticalConfiguration [Nonempty ι] [Nonempty n]
    (hL : 2 ≤ L) :
    ∃ ϱ₀ a : ℝ, 0 < a ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → ∀ k ≤ K,
    ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) a Φ → ∀ ε₀ ≤ a, ∀ U₁ U₂ : LevelField ι n L N K,
      let crit := IsCriticalConfiguration 𝒥[N, K] (domainWilsonAction (Ω 0 : Set (Σ[N, K])))
        (mixedData (truncatedDomains Ω k))
        ℛ[N, K](ε₀, truncatedDomains Ω k, k, (Ω 0 : Set (Σ[N, K]))) Φ
      crit U₁ → crit U₂ → ∃ u : Σ[N, K] → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i, u (towerLift L N K i z) = 1) ∧
        ∀ l : LatticeLink (Σ[N, K]) ι, l.Meets (Pi.single · 1) (Ω 0 : Set (Σ[N, K])) →
          U₂ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₁ l := by
  obtain ⟨ϱ₀, a₀, a₁, B₃, ha₀, ha₁, hB₃, hBa, H⟩ :=
    exists_minimal_and_unique_critical_of_mixedCurvatureSmall (ι := ι) (n := n) hL
  refine ⟨ϱ₀, min a₀ a₁, lt_min ha₀ ha₁, ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ k hk Φ hΦ ε₀ hε U₁ U₂ crit h₁ h₂
  obtain ⟨U, -, hU⟩ := H hϱ hΩ k hk _ (lt_min ha₀ ha₁) (min_le_right _ _) Φ hΦ
  have h := (hU a₀ ((mul_le_mul_of_nonneg_left (min_le_right _ _) hB₃.le).trans hBa) le_rfl).2
  have hle : ε₀ ≤ a₀ := hε.trans (min_le_left _ _)
  obtain ⟨g₁, hg₁, e₁⟩ := h U₁ (isCriticalConfiguration_of_le hle h₁)
  obtain ⟨g₂, hg₂, e₂⟩ := h U₂ (isCriticalConfiguration_of_le hle h₂)
  refine ⟨fun x ↦ g₂ x * (g₁ x)⁻¹, fun i hi z hz ↦ ?_, fun l hl ↦ ?_⟩
  · simp only [hg₁ i hi z hz, hg₂ i hi z hz, inv_one, mul_one]
  · rw [e₂ l hl]
    simp only [gaugeTransform_apply, e₁ l hl]
    group

/-- **Existence of a minimal configuration in the space (6)** (T. Bałaban, CMP 102 (1985), 277,
Theorem 1, p. 279): there are `ϱ₀` and `a₀, B₃ > 0`, bound before the volume, the depth and the
domain sequence, such that for `B₃ε₁ ≤ ε₀ ≤ a₀` data with (7) at `ε₁` have a minimal configuration
in the space (6) at `ε₀`. It is the theorem at the curvature `ε₀ / B₃`. -/
theorem exists_isDomainMinimiser_of_mixedCurvatureSmall [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ ϱ₀ a₀ B₃ : ℝ, 0 < a₀ ∧ 0 < B₃ ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (Σ[N, K])},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → ∀ k ≤ K,
    ∀ ε₁ ε₀ : ℝ, 0 < ε₀ → B₃ * ε₁ ≤ ε₀ → ε₀ ≤ a₀ →
    ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k (Ω 0 : Set (Σ[N, K])) Φ U := by
  obtain ⟨ϱ₀, a₀, a₁, B₃, ha₀, ha₁, hB₃, -, H⟩ :=
    exists_minimal_and_unique_critical_of_mixedCurvatureSmall (ι := ι) (n := n) hL
  refine ⟨ϱ₀, B₃ * a₁, B₃, mul_pos hB₃ ha₁, hB₃, ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ k hk ε₁ ε₀ hε₀ h₁ h₂ Φ hΦ
  have hε : ε₁ ≤ ε₀ / B₃ := (le_div_iff₀ hB₃).2 (by rwa [mul_comm])
  obtain ⟨U, hU, -⟩ := H hϱ hΩ k hk (ε₀ / B₃) (div_pos hε₀ hB₃)
    ((div_le_iff₀ hB₃).2 (by rwa [mul_comm])) Φ fun i p hp ↦ (hΦ i p hp).trans_le hε
  rw [mul_div_cancel₀ _ hB₃.ne'] at hU
  refine ⟨U, ?_⟩
  unfold IsDomainMinimiser
  rwa [truncatedDomains_of_le (Nat.zero_le k)]

end LatticeGauge.LargeField
