/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalConfigurationChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.SliceMinimumRegular

/-!
# The variational problem on a domain sequence rooted at the torus

T. Bałaban, CMP 102 (1985), 277, Proposition 7, p. 299, for `SU(n)`, every `n`, and `L ≥ 2`, on
every truncation of a domain sequence whose first domain is the torus, for volumes `N ≥ ν_*`. The
averages are the double-contour averages (0.4) of CMP 109. The constants depend on `d`, `L` and `n`.

* `LargeField.exists_isDomainMinimiser_of_background`, `…_step`: existence;
* `LargeField.exists_isCriticalConfiguration_iff_gaugeTransform`: at most one critical orbit;
* `LargeField.exists_minimal_and_unique_critical_of_background`: both clauses.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric Complex NormedSpace ScaledSup
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] {L : ℕ} [NeZero L]

local notation "𝔸" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ

omit [Nonempty n] [NeZero L] in
/-- The threshold of a nonempty class on the torus is positive. -/
theorem pos_of_mem_domainRegularSet_univ {N K k : ℕ}
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → 𝔸} {ε : ℕ → ℝ} {α : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸}
    (hW : W ∈ domainRegularSet (Pi.single · 1) S L ε (fun _ ↦ α) Ω k Set.univ) : 0 < α := by
  have h := (norm_nonneg _).trans_lt
    ((mem_domainRegularSet_univ.1 hW).2 ⟨0, Classical.arbitrary ι⟩)
  by_contra hα
  exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hα)
    (pow_nonneg (levelSpacing_nonneg L _) 3)))

/-- **Existence of a minimal configuration at a background with exactly the data**, `SU(n)`, `L ≥ 2`
(T. Bałaban, CMP 102 (1985), 277, Proposition 7, second clause, p. 299): for `U₀` in the class (2)
of threshold `α ≤ α_*` the action has a minimum on the fields of the class of threshold `E α` with
the averages of `U₀`. AGAINST THE PRINT: `Ω₀` is the torus; `U₀` has the averages exactly, as in
(13), not up to `C₁ε₁` as in (14); (7) is not assumed. -/
theorem exists_isDomainMinimiser_of_background (hL : 2 ≤ L) :
    ∃ E ≥ (1 : ℝ), ∃ αs > (0 : ℝ), ∃ ϱs : ℝ, ∃ νs : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    νs ≤ N → ϱs ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K, ∀ α ≤ αs,
    ∀ U₀ : LevelField ι n L N K,
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ α) (fun _ ↦ α) Ω k
          (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
        (fun _ ↦ E * α) (fun _ ↦ E * α) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K))) (mixedData (truncatedDomains Ω k) U₀) U := by
  obtain ⟨κ, _, _, b, hb⟩ := Matrix.exists_basis_tracelessSelfAdjoint_trace_mul (n := n)
  have h𝔤 : tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ 𝔸 := fun _ hx ↦ hx.1
  obtain ⟨hC0, hp, hpb, hσ, hU⟩ := Submodule.invariantColour_trace_coordinates b
    (tracePositiveLinearMap n ℂ ℂ) h𝔤 tracePositiveLinearMap_mul_comm hb
  obtain ⟨r₀, E, αs, ϱs, νs, hr₀, hE, hαs, H1⟩ :=
    exists_regular_minimum_landauSlice (ι := ι) b hb hL one_pos
  obtain ⟨B₅, hB₅, B, hBD, r, hr, ε, hε, -, ϱ₀, ν, H2⟩ :=
    exists_isDomainMinimiser_of_landauSlice (ι := ι) b le_rfl le_rfl _ hp hpb _ hC0 hσ hU hL
      one_pos one_pos (by linarith : 0 < E + 1)
  have hB : 0 < B := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r (r₀ / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hr (by positivity)
  have hsr₀ : s < r₀ := (hs.trans_le (min_le_right _ _)).trans_lt (half_lt_self hr₀)
  refine ⟨B₅, hB₅, min ε (min αs (s / (2 * B))), lt_min hε (lt_min hαs (by positivity)),
    max ϱs ϱ₀, max νs ν, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 k hk α hα U₀ hW
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hα
  obtain ⟨hαε, hα1, hαs⟩ := hα
  have hα0 : 0 < α := by
    rw [h0, Finset.coe_univ] at hW
    exact pos_of_mem_domainRegularSet_univ hW
  have hBe : B * α < s := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * B)).1 hαs
    nlinarith [mul_pos hB hα0]
  have hroot : truncatedDomains Ω k 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  have hΔ : toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ α)
        (fun _ ↦ α) (truncatedDomains Ω k) K Set.univ := by
    have hW' := hW
    rw [h0, Finset.coe_univ] at hW'
    rwa [domainRegularSet_truncatedDomains hk, domainRegularSet_truncatedDomains_self]
  obtain ⟨y, hyC, hdiv, hdata, hjet, -, hmin, -, hcurl, -⟩ := H1 N K M hN.1 ϱ
    (truncatedDomains Ω k) (isDomainSequence_truncatedDomains hΩ k) hroot hϱ.1 U₀ α hα0.le hα1 hΔ
  obtain ⟨-, -, H3⟩ := H2 hN.2 hϱ.2 hΩ h0 k hk α hα0 hαε U₀ (by simpa only [one_mul] using hW) s
    hBe (hs ▸ min_le_left _ _)
  have hle : E * α ≤ (E + 1) * α := by linarith
  have hj2 := hjet.trans hle
  obtain ⟨V, hV, -⟩ := (H3 y ⟨⟨hyC, hdiv⟩, hj2.trans ((mul_le_mul_of_nonneg_right hBD hα0.le).trans
    hBe.le), hdata⟩ (fun z hz ↦ (hmin z hz.1.1 hz.1.2 hz.2.2 (hz.2.1.trans_lt hsr₀)).1)
      hj2).2.2 fun l ↦ (hcurl l).trans (mul_le_mul_of_nonneg_right hle
        (pow_nonneg (levelSpacing_pos (NeZero.pos L) _).le 3))
  exact ⟨V, hV⟩

/-- **The step of the induction on the depth**, `SU(n)`, `L ≥ 2`: the same at the thresholds of
(12)–(13), p. 280. A field `U₀` with the averages `Φ` in the class of threshold `C₁B₃e` gives a
minimal configuration in the class of threshold `B₅e`. The pairs `(e, C₁)` are those of the prepared
tower: `(Cε₁, L³)` at the intermediate depths, `(ε₁, CL³)` at the last. -/
theorem exists_isDomainMinimiser_of_background_step (hL : 2 ≤ L) {B₃ : ℝ} (hB₃ : 0 < B₃) :
    ∃ (ν₇ : ℕ) (ϱ₇ B₅ a₇ : ℝ), B₃ ≤ B₅ ∧ 0 < a₇ ∧
    ∀ (N : ℕ) [NeZero N], ν₇ ≤ N → ∀ (K M : ℕ) (ϱ : ℝ), ϱ₇ ≤ ϱ →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ a₇ →
    ∀ e C₁ : ℝ,
      e = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∧
          C₁ = (L : ℝ) ^ 3 ∨
        e = ε₁ ∧ C₁ = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 →
    ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
    ∀ U₀ ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L
        (fun _ ↦ C₁ * (B₃ * e)) (fun _ ↦ C₁ * (B₃ * e)) Ω (k + 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField),
      mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
        (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e) (truncatedDomains Ω (k + 1)) (k + 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U := by
  obtain ⟨E, hE, αs, hαs, ϱs, νs, H⟩ :=
    exists_isDomainMinimiser_of_background (ι := ι) (n := n) hL
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
    C = 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    exact le_add_of_nonneg_right (by positivity)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos L))
  have hCL : 1 ≤ C * (L : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hC1 hL1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C * (L : ℝ) ^ 3 * B₃ := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ mul_pos (one_pos.trans_le hCL) hB₃
  have hB₃D : B₃ ≤ D := hD ▸ le_mul_of_one_le_left hB₃.le hCL
  refine ⟨νs, ϱs, E * D, αs / (D * C), hB₃D.trans (le_mul_of_one_le_left hD0.le hE),
    div_pos hαs (mul_pos hD0 (one_pos.trans_le hC1)), ?_⟩
  intro N _ hN K M ϱ hϱ Ω hΩ h0 ε₁ hε₁ hεa e C₁ he k hk Φ U₀ hU₀ hΦ
  rw [← hC] at he
  have h1 := (le_div_iff₀ (mul_pos hD0 (one_pos.trans_le hC1))).1 hεa
  have hee : e ≤ C * ε₁ ∧ 0 < e ∧ C₁ ≤ C * (L : ℝ) ^ 3 := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, mul_pos (one_pos.trans_le hC1) hε₁,
        le_mul_of_one_le_left (zero_le_one.trans hL1) hC1⟩
    · exact ⟨le_mul_of_one_le_left hε₁.le hC1, hε₁, le_rfl⟩
  have hle : C₁ * (B₃ * e) ≤ D * e := by
    rw [hD, mul_assoc _ B₃]
    exact mul_le_mul_of_nonneg_right hee.2.2 (mul_pos hB₃ hee.2.1).le
  have h2 := H hN hϱ hΩ h0 (k + 1) hk (D * e)
    ((mul_le_mul_of_nonneg_left hee.1 hD0.le).trans (by linarith)) U₀
      (domainRegularSet_mono (fun _ ↦ hle) (fun _ ↦ hle) _ hU₀)
  rwa [← mul_assoc, hΦ] at h2

/-- **At most one critical orbit**, `SU(n)`, `L ≥ 2` (T. Bałaban, CMP 102 (1985), 277, Proposition
7, first clause, p. 299): if `U` is critical on the class (2) of threshold `α ≤ α_*` with the
averages `Φ`, the critical configurations of this problem are exactly the transforms of `U` by the
gauge transformations equal to `1` at the lifts of the retained sites, the group (4), p. 278. `U` is
the background of the proof. AGAINST THE PRINT: `Ω₀` is the torus; `B₃ε₁ ≤ ε₀` and (7) are not
needed. -/
theorem exists_isCriticalConfiguration_iff_gaugeTransform (hL : 2 ≤ L) :
    ∃ αs > (0 : ℝ), ∃ ϱs : ℝ, ∃ νs : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    νs ≤ N → ϱs ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K, ∀ α ≤ αs,
    ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (U U' : LevelField ι n L N K),
    let crit := IsCriticalConfiguration (fun (V : LevelField ι n L N K) l ↦ (V l : 𝔸))
      (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
      (mixedData (truncatedDomains Ω k))
      ((domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) (truncatedDomains Ω k) k
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ
    crit U → (crit U' ↔ ∃ u : (ι → ZMod (towerSize L N K)) → SU,
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i, u (towerLift L N K i z) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  obtain ⟨κ, _, _, b, hb⟩ := Matrix.exists_basis_tracelessSelfAdjoint_trace_mul (n := n)
  have h𝔤 : tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ 𝔸 := fun _ hx ↦ hx.1
  obtain ⟨hC0, hp, hpb, hσ, hU⟩ := Submodule.invariantColour_trace_coordinates b
    (tracePositiveLinearMap n ℂ ℂ) h𝔤 tracePositiveLinearMap_mul_comm hb
  obtain ⟨r₀, E, α₁, ϱ₁, ν₁, hr₀, hE, hα₁, H1⟩ :=
    exists_regular_minimum_landauSlice (ι := ι) b hb hL one_pos
  obtain ⟨B, hB, γ, hγ, -, -, -, ϱ₂, ν₂, H2⟩ :=
    exists_landauGauge_and_variational_of_mixedData (ι := ι) b le_rfl le_rfl _ hp hpb _ hC0 hσ hU
      hL one_pos
  obtain ⟨ν₃, ϱ₃, ε, hε, τ, hτ, H3⟩ :=
    exists_isCriticalConfiguration_twistField_of_normaliser (ι := ι) (n := n) hL
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min r₀ τ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min hr₀ hτ
  refine ⟨min (min α₁ γ) (min ε (m / (2 * B))),
    lt_min (lt_min hα₁ hγ) (lt_min hε (by positivity)), max (max ϱ₁ ϱ₂)
      (max ϱ₃ (2 * Fintype.card ι * L)), max ν₁ (max ν₂ ν₃), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 k hk α hα Φ U U' crit hcU
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hα
  obtain ⟨⟨hα1, hαγ⟩, hαε, hαm⟩ := hα
  have hΩ' := isDomainSequence_truncatedDomains hΩ k
  have hroot : truncatedDomains Ω k 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  refine ⟨fun hcU' ↦ ?_, ?_⟩
  swap
  · rintro ⟨u, hu, rfl⟩
    exact (isCriticalConfiguration_gaugeTransform_iff_of_towerLift hΩ' hroot hϱ.2.2 u hu U).2 hcU
  simp only [crit, h0, Finset.coe_univ, ← domainRegularSet_truncatedDomains hk] at hcU hcU'
  have hα0 : 0 < α := pos_of_mem_domainRegularSet_univ (Set.mem_preimage.1 hcU.1)
  have hBα : B * α < m := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * B)).1 hαm
    nlinarith [mul_pos hB hα0]
  have hmr : m ≤ r₀ := hm ▸ min_le_left _ _
  have hmτ : m ≤ τ := hm ▸ min_le_right _ _
  -- the second configuration in the chart of the first
  obtain ⟨v, y, hyC, hdiv, hj, heq, hn, hd, -, -⟩ := H2 hN.2.1 hϱ.1.2 hΩ h0 k hk α 0 hα0.le le_rfl
    (by simpa using hα0) (by simpa using hαγ) U U' hcU.1 hcU'.1 (fun i l ↦ by
      have he : mixedData (truncatedDomains Ω k) U' i l = mixedData (truncatedDomains Ω k) U i l :=
        congrFun (congrFun (hcU'.2.1.trans hcU.2.1.symm) i) l
      rw [he, sub_self, norm_zero])
  rw [add_zero] at hj
  have hdata : (fun (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (truncatedDomains Ω k) i)) ↦
      towerNewCoord contourFamily (toUnitaryLevelField U) i y l.1) = 0 := by
    funext i l
    apply Subtype.ext
    apply norm_le_zero_iff.mp
    simpa only [mul_zero] using (hd i l).2
  have hyτ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      (L : ℝ) ^ linkLayer (Pi.single · 1) K (truncatedDomains Ω k) l * ‖(y l : 𝔸)‖ < τ :=
    (weight_mul_norm_le_covariantGradScaling (Pi.single · 1) (toUnitaryLevelField U)
      (w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (truncatedDomains Ω k) l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun z ↦ ((L : ℝ) ^ linkLayer (Pi.single · 1) K (truncatedDomains Ω k) z.1) ^ 2)
      (fun _ ↦ sq_nonneg _) (fun j ↦ (y j : 𝔸)) l).trans_lt
        (hj.trans_lt (hBα.trans_le hmτ))
  have hyc := H3 hN.2.2 hϱ.2.1 hΩ' hroot α hα0.le hαε U U' y v Φ hcU.1 hyC hyτ heq hn hcU'
  -- the first configuration is the field `0` of its own chart
  have hz0 : ∀ l, (((0 : FineField ι 𝔸 L N K) l : selfAdjoint 𝔸) : 𝔸) = 0 := fun _ ↦ rfl
  have hd0 : (fun (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (truncatedDomains Ω k) i)) ↦
      towerNewCoord contourFamily (toUnitaryLevelField U) i 0 l.1) = 0 := by
    funext i l
    exact congrFun (towerNewCoord_zero contourFamily (toUnitaryLevelField U) i) l.1
  have h0c := H3 hN.2.2 hϱ.2.1 hΩ' hroot α hα0.le hαε U U 0 1 Φ hcU.1
    (fun l ↦ Submodule.zero_mem _) (fun l ↦ by rwa [hz0, norm_zero, mul_zero])
    (by
      rw [twistField_zero, show Matrix.specialUnitaryGroup.toUnitary ∘
        (1 : (ι → ZMod (towerSize L N K)) → SU) = 1 from funext fun _ ↦ map_one _,
        gaugeTransform_one])
    (fun i _ z _ ↦ by
      rw [twistField_zero, towerNewNormalizer_self, Pi.one_apply, Pi.one_apply, map_one, one_mul])
    hcU
  obtain ⟨y₀, -, -, -, -, -, -, -, -, -, huniq⟩ := H1 N K M hN.1 ϱ (truncatedDomains Ω k) hΩ' hroot
    hϱ.1.1 U α hα0.le hα1 hcU.1
  have hy0 : y = 0 := by
    refine (huniq y hyC hdiv hdata (hj.trans_lt (hBα.trans_le hmr)) (hdata ▸ hyc)).trans
      (huniq 0 (fun _ ↦ Submodule.zero_mem _) ?_ hd0 ?_ (hd0 ▸ h0c)).symm
    · simp only [backgroundDivergence_apply, hz0, map_zero, sub_self, sum_const_zero, mul_zero,
        Matrix.trace_zero]
      exact Matrix.mulVec_zero _
    · exact lt_of_eq_of_lt norm_zero hr₀
  rw [hy0, twistField_zero] at heq hn
  exact ⟨v, eq_gaugeTransform_and_towerLift_eq_one_of_normaliser contourFamily U U' v heq hn⟩

/-- **Proposition 7 at a background with exactly the data**, `SU(n)`, `L ≥ 2` (T. Bałaban, CMP 102
(1985), 277, p. 299): for `U₀` in the class (2) of threshold `α`, `E α ≤ a₀`, there is a minimal
configuration `U` with the averages of `U₀` in the class of threshold `E α`, and at every threshold
`E α ≤ ε₀ ≤ a₀` the critical configurations with these averages are exactly the orbit of `U` under
the group (4). `E`, `a₀`, `ϱ_*`, `ν_*` are bound first.

It is not Theorem 1, p. 279: that starts from arbitrary data satisfying (7), and its bound is `B₃ε₁`
with the curvature `ε₁` of the data; here a background with the averages is given. AGAINST THE
PRINT: as in the two clauses. -/
theorem exists_minimal_and_unique_critical_of_background (hL : 2 ≤ L) :
    ∃ E ≥ (1 : ℝ), ∃ a₀ > (0 : ℝ), ∃ ϱs : ℝ, ∃ νs : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    νs ≤ N → ϱs ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K,
    let cls := fun ε : ℝ ↦ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε)
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage
          (toUnitaryLevelField (n := n))
    ∀ α : ℝ, E * α ≤ a₀ → ∀ U₀ ∈ cls α, ∃ U,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k)) (cls (E * α)) (mixedData (truncatedDomains Ω k) U₀) U ∧
      ∀ ε₀ : ℝ, E * α ≤ ε₀ → ε₀ ≤ a₀ → ∀ U' : LevelField ι n L N K,
        IsCriticalConfiguration (fun (V : LevelField ι n L N K) l ↦ (V l : 𝔸))
          (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
          (mixedData (truncatedDomains Ω k)) (cls ε₀) (mixedData (truncatedDomains Ω k) U₀) U' ↔
        ∃ u : (ι → ZMod (towerSize L N K)) → SU,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨E, hE, α₁, hα₁, ϱ₁, ν₁, H1⟩ :=
    exists_isDomainMinimiser_of_background (ι := ι) (n := n) hL
  obtain ⟨α₂, hα₂, ϱ₂, ν₂, H2⟩ :=
    exists_isCriticalConfiguration_iff_gaugeTransform (ι := ι) (n := n) hL
  refine ⟨E, hE, min α₁ α₂, lt_min hα₁ hα₂, max ϱ₁ ϱ₂, max ν₁ ν₂, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 k hk cls α hα U₀ hU₀
  simp only [max_le_iff] at hN hϱ
  have hα0 : 0 < α := by
    have h := hU₀
    simp only [cls, h0, Finset.coe_univ] at h
    exact pos_of_mem_domainRegularSet_univ (Set.mem_preimage.1 h)
  have hEα : α ≤ E * α := le_mul_of_one_le_left hα0.le hE
  obtain ⟨U, hU⟩ := H1 hN.1 hϱ.1 hΩ h0 k hk α (hEα.trans (hα.trans (min_le_left _ _))) U₀ (by
    have h := hU₀
    simp only [cls, h0, Finset.coe_univ, domainRegularSet_truncatedDomains_self] at h
    rwa [h0, Finset.coe_univ])
  have hΩt : truncatedDomains Ω k 0 = Ω 0 := truncatedDomains_of_le (Nat.zero_le k)
  rw [IsDomainMinimiser, hΩt] at hU
  refine ⟨U, hU, fun ε₀ hε₀ hε₀a U' ↦ ?_⟩
  refine H2 hN.2 hϱ.2 hΩ h0 k hk ε₀ (hε₀a.trans (min_le_right _ _)) _ U U' ?_
  obtain ⟨S, hSd, hS⟩ :=
    exists_differentiable_domainWilsonAction (n := n) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
  have hc := (isCriticalConfiguration_iff_of_mem_domainRegularSet
    (continuous_plaquetteDivergence (Pi.single · 1) 1) (Set.mem_preimage.1 hU.1)).1
      (hU.isCriticalConfiguration hS (hSd _))
  exact (isCriticalConfiguration_iff_of_mem_domainRegularSet
    (continuous_plaquetteDivergence (Pi.single · 1) 1)
      (domainRegularSet_mono (fun _ ↦ hε₀) (fun _ ↦ hε₀) _ (Set.mem_preimage.1 hU.1))).2 hc

end LatticeGauge.LargeField
