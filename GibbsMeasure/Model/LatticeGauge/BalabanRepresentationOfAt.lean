/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOf

/-!
# Bałaban's analyticity domains at a class constant fixed before `M` and the radii

The minimisers of the tower condition (iv) of CMP 109 p. 262 lie in a class `𝔘(Ω, ε)` of the
domain sequence (`LargeField.IsDomainAxialMinimiserOf ε`). CMP 109 p. 262 names no class: "we
construct the functions `U_n(V)` in the axial gauges, for regular `G^c`-valued configurations
`V`". The functions are those of CMP 102b Theorem 1 and Proposition 9, whose class constant obeys
"`ε₀ ≤ a₀`" with constants that "depend on `d` and `L` only" ([CA] I L1509–1511, Stage 5, before
`M`). `analyticityDomains(Of)` instantiate the class constant at `𝔭.ε₀`, the small-field
threshold of CMP 109 (1.2), chosen after and below the radii ([CA] Stage 7); that this is not the
print's class constant is INFERRED from CMP 102b Introduction L52–62 (its constants `a₀, a₁, B₃`
depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field `ε₀` is chosen small,
below the radii), the print stating neither. The objects here take the class constant `εᵥ` as a
binder, chosen in
the order of the constants after `R₁ = L^{r'₁}` and before `M = L^{m'}` and the radii:

* `EventuallyChosenAt`: `EventuallyChosen` with one letter `εᵥ` after `r'₁` and before `m'`;
  `eventuallyChosenAt_const` (a property not reading `εᵥ` is chosen far enough along one order iff
  along the other), `EventuallyChosenAt.mono`, `EventuallyChosenAt.and`,
  `EventuallyChosenAt.of_eventuallyChosen` (every `EventuallyChosen` fact transfers), and
  `EventuallyChosenAt.radii_lt` (far enough along the order, `c L (α₀ + α₁) < εᵥ`: the radii are
  small against the class constant, CMP 98 Proposition 6 (164), CMP 109 p. 275 (3.26));
* `BalabanParameters.analyticityDomainsOfAt`: `analyticityDomainsOf` with the class constant `εᵥ`
  (CMP 109 (1.10)–(1.16)), `analyticityDomainsOfAt_ε₀` (at `εᵥ = 𝔭.ε₀` it is
  `analyticityDomainsOf`, by `rfl`), `analyticityDomainsOfAt_subset_regularDomains`;
* `BalabanParameters.RegularPairsInDomainsOfAt`: CMP 109 p. 262 for these domains on [CA]'s levels
  `11 + m' + j ≤ p` (`add_le_of_volumeFloor_add_le`); from `RegularPairsInDomainsOf` at
  `εᵥ = 𝔭.ε₀` (`regularPairsInDomainsOfAt_ε₀_of_regularPairsInDomainsOf`; no `rfl` bridge, the
  guard is narrower);
* `IsBalabanRepresentationOfAt`: `IsBalabanRepresentationOf` with its three analyticity clauses on
  `analyticityDomainsOfAt εᵥ`, every step threshold `𝔭.ε₀` kept; `isBalabanRepresentationOfAt_ε₀`
  (at `εᵥ = 𝔭.ε₀` it is `IsBalabanRepresentationOf`, by `rfl`).

No tube and no layer threshold changes: the tube is `twistTube` (CMP 98 (158)), the layer
thresholds are those of CMP 99 (1.7). The small-field threshold `𝔭.ε₀` of the steps (CMP 109
(1.2)) is not touched.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **`P` holds far enough along the order of choice with the class constant of (iv)**: the
order of `EventuallyChosen` ([CA] Notation 2.3) with one more letter, the class constant `εᵥ > 0`
of the minimisers of the tower condition (iv), chosen small after the exponent `r'₁` of `R₁`
and before the exponent `m'` of `M` and the radii `α₁`, `α₀` ([CA] I L1509–1511: the constants
of CMP 102b are determined in Stage 5, before `M`; CMP 102b Theorem 1: "`ε₀ ≤ a₀`", the
constants "depend on `d` and `L` only"). The print states no inequality between the radii and
this constant, only the order; that the class constant of CMP 109 p. 262 is this one and not the
small-field threshold `𝔭.ε₀` is INFERRED from CMP 102b Introduction L52–62 (its constants
`a₀, a₁, B₃` depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field `ε₀` is
chosen small, below the radii). -/
def EventuallyChosenAt (P : ℕ → BalabanParameters → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ r in atTop, ∀ᶠ p₀ in atTop, ∀ᶠ q in atTop, ∀ᶠ κ₀ in atTop, ∀ᶠ L in atTop, Odd L →
    ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), ∀ᶠ c₂ in atTop, ∀ᶠ m₁ in atTop,
      ∀ᶠ r₁ in atTop, ∀ᶠ εᵥ in 𝓝[>] (0 : ℝ), ∀ᶠ m' in atTop, ∀ᶠ cS in atTop, ∀ᶠ cG in atTop,
        ∀ᶠ α₁ in 𝓝[>] (0 : ℝ), ∀ᶠ α₀ in 𝓝[>] (0 : ℝ), ∀ᶠ Cβ in atTop, ∀ᶠ C' in atTop,
          ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ),
            P L ⟨r, p₀, q, κ₀, rB, εB, c₂, m₁, r₁, m', cS, cG, α₁, α₀, Cβ, C', ε₀, ε₁⟩ εᵥ γ

/-- **A property not reading the class constant is chosen far enough along the order with
the class constant iff it is chosen far enough along the order** (`EventuallyChosen`): the
letter `εᵥ` ranges over a filter that is not trivial. -/
theorem eventuallyChosenAt_const {P : ℕ → BalabanParameters → ℝ → Prop} :
    EventuallyChosenAt (fun L 𝔭 _ γ ↦ P L 𝔭 γ) ↔ EventuallyChosen P := by
  simp only [EventuallyChosenAt, EventuallyChosen, Filter.eventually_const]

namespace EventuallyChosenAt

variable {P Q : ℕ → BalabanParameters → ℝ → ℝ → Prop}

theorem mono (hP : EventuallyChosenAt P) (h : ∀ L 𝔭 εᵥ γ, P L 𝔭 εᵥ γ → Q L 𝔭 εᵥ γ) :
    EventuallyChosenAt Q := by
  filter_upwards [hP] with r hP
  filter_upwards [hP] with p₀ hP
  filter_upwards [hP] with q hP
  filter_upwards [hP] with κ₀ hP
  filter_upwards [hP] with L hP hL
  filter_upwards [hP hL] with rB hP
  filter_upwards [hP] with εB hP
  filter_upwards [hP] with c₂ hP
  filter_upwards [hP] with m₁ hP
  filter_upwards [hP] with r₁ hP
  filter_upwards [hP] with εᵥ hP
  filter_upwards [hP] with m' hP
  filter_upwards [hP] with cS hP
  filter_upwards [hP] with cG hP
  filter_upwards [hP] with α₁ hP
  filter_upwards [hP] with α₀ hP
  filter_upwards [hP] with Cβ hP
  filter_upwards [hP] with C' hP
  filter_upwards [hP] with ε₀ hP
  filter_upwards [hP] with ε₁ hP
  filter_upwards [hP] with γ hP
  exact h _ _ _ _ hP

/-- Two properties chosen far enough along the order with the class constant hold together. -/
theorem and (hP : EventuallyChosenAt P) (hQ : EventuallyChosenAt Q) :
    EventuallyChosenAt fun L 𝔭 εᵥ γ ↦ P L 𝔭 εᵥ γ ∧ Q L 𝔭 εᵥ γ := by
  filter_upwards [hP, hQ] with r hP hQ
  filter_upwards [hP, hQ] with p₀ hP hQ
  filter_upwards [hP, hQ] with q hP hQ
  filter_upwards [hP, hQ] with κ₀ hP hQ
  filter_upwards [hP, hQ] with L hP hQ hL
  filter_upwards [hP hL, hQ hL] with rB hP hQ
  filter_upwards [hP, hQ] with εB hP hQ
  filter_upwards [hP, hQ] with c₂ hP hQ
  filter_upwards [hP, hQ] with m₁ hP hQ
  filter_upwards [hP, hQ] with r₁ hP hQ
  filter_upwards [hP, hQ] with εᵥ hP hQ
  filter_upwards [hP, hQ] with m' hP hQ
  filter_upwards [hP, hQ] with cS hP hQ
  filter_upwards [hP, hQ] with cG hP hQ
  filter_upwards [hP, hQ] with α₁ hP hQ
  filter_upwards [hP, hQ] with α₀ hP hQ
  filter_upwards [hP, hQ] with Cβ hP hQ
  filter_upwards [hP, hQ] with C' hP hQ
  filter_upwards [hP, hQ] with ε₀ hP hQ
  filter_upwards [hP, hQ] with ε₁ hP hQ
  filter_upwards [hP, hQ] with γ hP hQ
  exact ⟨hP, hQ⟩

/-- **Every property chosen far enough along the order is chosen far enough along the order
with the class constant** (`eventuallyChosenAt_const`): the facts `EventuallyChosen.basic`,
`EventuallyChosen.domainConstants`, … transfer, and combine with `EventuallyChosenAt.and`. -/
theorem of_eventuallyChosen {P : ℕ → BalabanParameters → ℝ → Prop} (hP : EventuallyChosen P) :
    EventuallyChosenAt fun L 𝔭 _ γ ↦ P L 𝔭 γ :=
  eventuallyChosenAt_const.2 hP

/-- **The radii are small against the class constant** (CMP 98 Proposition 6, (164): "we assume
that `α₀, α₁` are sufficiently small"; CMP 109 p. 275, (3.26): "`M α₀`, `M α₁` are still small"):
for every positive `c` depending on `L` only, far enough along the order, `0 < εᵥ` and
`c L (α₀ + α₁) < εᵥ` (the radii are chosen after `εᵥ`). -/
theorem radii_lt (c : ℕ → ℝ) (hc : ∀ L, 0 < c L) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 < εᵥ ∧ c L * (𝔭.α₀ + 𝔭.α₁) < εᵥ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun L _ ↦ ?_
  iterate 5 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [self_mem_nhdsWithin] with εᵥ hεᵥ
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  have hcL := hc L
  have hεᵥ' : (0 : ℝ) < εᵥ := hεᵥ
  have hδ : 0 < εᵥ / (2 * c L) := div_pos hεᵥ' (by linarith)
  have hδe : 2 * c L * (εᵥ / (2 * c L)) = εᵥ := by field_simp
  filter_upwards [Ioo_mem_nhdsGT hδ] with α₁ hα₁
  filter_upwards [Ioo_mem_nhdsGT hδ] with α₀ hα₀
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine ⟨hεᵥ', ?_⟩
  have h₀ := mul_lt_mul_of_pos_left hα₀.2 hcL
  have h₁ := mul_lt_mul_of_pos_left hα₁.2 hcL
  nlinarith

/-- **A choice exists in the order of record, every class constant below a ceiling** (the prefix
that keeps the order of the constants: a ceiling depending on the letters chosen before the class
constant, every `εᵥ` in `(0, ceiling]`, the later letters as functions of `εᵥ`; `∃ εᵥ > 0` would be
strictly weaker): the exponents `r`, `p₀`, `q`, `κ₀`, then
`L₀`, then for every odd `L ≥ L₀` the letters chosen before the class constant (`rBary`,
`εBary`, `c₂`, `m₁'`, `r₁'`), a ceiling `εMax > 0` depending on them, and for EVERY class constant
`εᵥ ∈ (0, εMax]` the later letters and `γ`, functions of `εᵥ`. The twin of
`EventuallyChosen.exists_stageZero_choice`; it reads the filter `∀ᶠ εᵥ in 𝓝[>] 0` as it is (a
form `∃ εᵥ > 0` is strictly weaker). -/
theorem exists_stageZero_choice (hP : EventuallyChosenAt P) :
    ∃ r p₀ q κ₀ L₀ : ℕ, ∀ L ≥ L₀, Odd L →
      ∃ (m₁ r₁ : ℕ) (rB εB c₂ εMax : ℝ), 0 < εMax ∧ ∀ εᵥ : ℝ, 0 < εᵥ → εᵥ ≤ εMax →
        ∃ (𝔭 : BalabanParameters) (γ : ℝ), 𝔭.r = r ∧ 𝔭.p₀ = p₀ ∧ 𝔭.q = q ∧ 𝔭.κ₀ = κ₀ ∧
          𝔭.rBary = rB ∧ 𝔭.εBary = εB ∧ 𝔭.c₂ = c₂ ∧ 𝔭.m₁' = m₁ ∧ 𝔭.r₁' = r₁ ∧ P L 𝔭 εᵥ γ := by
  obtain ⟨r, hr⟩ := hP.exists
  obtain ⟨p₀, hp₀⟩ := hr.exists
  obtain ⟨q, hq⟩ := hp₀.exists
  obtain ⟨κ₀, hκ₀⟩ := hq.exists
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hκ₀
  refine ⟨r, p₀, q, κ₀, L₀, fun L hL hodd ↦ ?_⟩
  obtain ⟨rB, h₁⟩ := (hL₀ L hL hodd).exists
  obtain ⟨εB, h₂⟩ := h₁.exists
  obtain ⟨c₂, h₃⟩ := h₂.exists
  obtain ⟨m₁, h₄⟩ := h₃.exists
  obtain ⟨r₁, h₅⟩ := h₄.exists
  obtain ⟨εMax, hεMax, h₆⟩ := exists_forall_Ioc_of_eventually_nhdsGT h₅
  refine ⟨m₁, r₁, rB, εB, c₂, εMax, hεMax, fun εᵥ hεᵥ hεᵥ' ↦ ?_⟩
  obtain ⟨m', h₇⟩ := (h₆ εᵥ hεᵥ hεᵥ').exists
  obtain ⟨cS, h₈⟩ := h₇.exists
  obtain ⟨cG, h₉⟩ := h₈.exists
  obtain ⟨α₁, h₁₀⟩ := h₉.exists
  obtain ⟨α₀, h₁₁⟩ := h₁₀.exists
  obtain ⟨Cβ, h₁₂⟩ := h₁₁.exists
  obtain ⟨C', h₁₃⟩ := h₁₂.exists
  obtain ⟨ε₀, h₁₄⟩ := h₁₃.exists
  obtain ⟨ε₁, h₁₅⟩ := h₁₄.exists
  obtain ⟨γ, h₁₆⟩ := h₁₅.exists
  exact ⟨⟨r, p₀, q, κ₀, rB, εB, c₂, m₁, r₁, m', cS, cG, α₁, α₀, Cβ, C', ε₀, ε₁⟩, γ, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, h₁₆⟩

/-- **A choice exists in the order of record** (the prefix that keeps the order of the constants):
`exists_stageZero_choice` without the uniformity of `κ₀` in `L`, the twin of
`EventuallyChosen.exists_choice`; every class constant `εᵥ ∈ (0, εMax]` is served. -/
theorem exists_choice (hP : EventuallyChosenAt P) :
    ∃ r p₀ q L₀ : ℕ, ∀ L ≥ L₀, Odd L →
      ∃ (κ₀ m₁ r₁ : ℕ) (rB εB c₂ εMax : ℝ), 0 < εMax ∧ ∀ εᵥ : ℝ, 0 < εᵥ → εᵥ ≤ εMax →
        ∃ (𝔭 : BalabanParameters) (γ : ℝ), 𝔭.r = r ∧ 𝔭.p₀ = p₀ ∧ 𝔭.q = q ∧ 𝔭.κ₀ = κ₀ ∧
          𝔭.rBary = rB ∧ 𝔭.εBary = εB ∧ 𝔭.c₂ = c₂ ∧ 𝔭.m₁' = m₁ ∧ 𝔭.r₁' = r₁ ∧ P L 𝔭 εᵥ γ := by
  obtain ⟨r, p₀, q, κ₀, L₀, h⟩ := hP.exists_stageZero_choice
  exact ⟨r, p₀, q, L₀, fun L hL hodd ↦ ⟨κ₀, h L hL hodd⟩⟩

end EventuallyChosenAt

namespace BalabanParameters

/-- **Bałaban's analyticity domains at the constants of `𝔭` and the class constant `εᵥ`, for the
one-step maps `T`** (CMP 109 (1.10)–(1.16), Theorem 3) on the torus `(ℤ/2L^p)⁴` with cubes of
side `M = L^{m'}`: `analyticityDomainsOf` with the class constant of the minimisers of the tower
condition (iv) a binder `εᵥ` in place of the small-field threshold `𝔭.ε₀`, every other constant
verbatim. Chosen along `EventuallyChosenAt`, `εᵥ` is fixed before `M` and the radii, as
the constants of CMP 102b Theorem 1 (the identification of the print's class is INFERRED from CMP
102b Introduction L52–62 (its constants `a₀, a₁, B₃` depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP
109 p. 263 (the small-field `ε₀` is chosen small, below the radii)). At `εᵥ = 𝔭.ε₀` it is
`analyticityDomainsOf` (`analyticityDomainsOfAt_ε₀`). -/
def analyticityDomainsOfAt (𝔭 : BalabanParameters) (εᵥ : ℝ) (N L p : ℕ) [NeZero L]
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)) :=
  fun j Xc ↦ LargeField.balabanSetOf L 2 p εᵥ ((L : ℝ) ^ 𝔭.r₁')
    (𝔭.cubeGauge * L * ((L ^ 𝔭.m' : ℕ) : ℝ) * 𝔭.α₀) (L ^ 𝔭.m₁')
    (fun i ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ i) (L ^ 𝔭.m') 𝔭.α₀ 𝔭.α₁ j Xc T

/-- `analyticityDomainsOfAt` at the small-field threshold `εᵥ = 𝔭.ε₀` is `analyticityDomainsOf`. -/
theorem analyticityDomainsOfAt_ε₀ (𝔭 : BalabanParameters) (N L p : ℕ) [NeZero L]
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    𝔭.analyticityDomainsOfAt 𝔭.ε₀ N L p T = 𝔭.analyticityDomainsOf N L p T :=
  rfl

/-- **Bałaban's domains at every class constant lie in the regularity domains** of the conditions
(i)–(iii), for every `T`. -/
theorem analyticityDomainsOfAt_subset_regularDomains (𝔭 : BalabanParameters) (εᵥ : ℝ)
    (N L p : ℕ) [NeZero L] (j : ℕ)
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    𝔭.analyticityDomainsOfAt εᵥ N L p T j Xc ⊆
      regularDomains (towerSize L 2 p) (L ^ 𝔭.m') L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) 𝔭.α₀ 𝔭.α₁
        (fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * 𝔭.α₀) j Xc := by
  unfold analyticityDomainsOfAt
  rw [Nat.cast_pow]
  exact LargeField.balabanSetOf_subset_regularDomains _ _ _ _ _ _ _ _ _ _ _

/-- **The guard of [CA]'s levels**: the representation reads the analyticity domains at the levels
`j` with `m_𝕋(x_j) + j ≤ p` (`IsBalabanRepresentationOf`), and `m_𝕋 = 11 + m' + log_L R`
(`volumeFloor`, [CA] I L664–671), so at those levels `11 + m' + j ≤ p`. -/
theorem add_le_of_volumeFloor_add_le (𝔭 : BalabanParameters) {L p j : ℕ} {y : ℝ}
    (h : 𝔭.volumeFloor L y + j ≤ p) : 11 + 𝔭.m' + j ≤ p := by
  unfold volumeFloor at h
  omega

/-- **CMP 109 p. 262 for Bałaban's domains at the class constant `εᵥ`, on [CA]'s levels**, on the
torus `(ℤ/2L^p)⁴`: there are radii `α₀′, α₁′ > 0` such that the pairs of the
conditions (i)–(iii) at `α₀′, α₁′` lie in `analyticityDomainsOfAt εᵥ … T` at every level `j` with
`11 + m' + j ≤ p` ([CA]'s floor `volumeFloor` without its coupling term, I L664–671; the levels
read by the representation, `add_le_of_volumeFloor_add_le`) and every localisation domain `X`.
The guard is narrower than the `j ≤ p` of `RegularPairsInDomainsOf` (which reads the step onto
`(ℤ/2)⁴`, outside [CA] Definition 1.5), so there is no `rfl` bridge: at `εᵥ = 𝔭.ε₀` it follows
from `RegularPairsInDomainsOf` (`regularPairsInDomainsOfAt_ε₀_of_regularPairsInDomainsOf`). -/
def RegularPairsInDomainsOfAt (𝔭 : BalabanParameters) (εᵥ : ℝ) (N L p : ℕ) [NeZero L]
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    Prop :=
  ∃ α₀' α₁' : ℝ, 0 < α₀' ∧ 0 < α₁' ∧ ∀ j, 11 + 𝔭.m' + j ≤ p → ∀ Xc,
    regularDomains (towerSize L 2 p) (L ^ 𝔭.m') L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀' α₁'
        (fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') j Xc ⊆
      𝔭.analyticityDomainsOfAt εᵥ N L p T j Xc

/-- **`RegularPairsInDomainsOf` gives `RegularPairsInDomainsOfAt` at `εᵥ = 𝔭.ε₀`**: the levels
`11 + m' + j ≤ p` are levels `j ≤ p`. -/
theorem regularPairsInDomainsOfAt_ε₀_of_regularPairsInDomainsOf {𝔭 : BalabanParameters}
    {N L p : ℕ} [NeZero L]
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (h : 𝔭.RegularPairsInDomainsOf N L p T) : 𝔭.RegularPairsInDomainsOfAt 𝔭.ε₀ N L p T := by
  obtain ⟨α₀', α₁', h₀, h₁, h⟩ := h
  exact ⟨α₀', α₁', h₀, h₁, fun j hj Xc ↦ h j (by omega) Xc⟩

end BalabanParameters

/-- **Bałaban's representation of the Wilson torus with the analyticity domains at the class
constant `εᵥ`**: `IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T` with its three
analyticity clauses (analyticity, `SL(N, ℂ)` gauge invariance, lattice symmetry of the terms of
the levels `1, …, k`) on `𝔭.analyticityDomainsOfAt εᵥ N L p T`, the domains whose minimisers of
(iv) lie in the class of constant `εᵥ`; every other clause verbatim, in particular every `𝔭.ε₀`
of the steps (`IsDomainStepCritical 𝔭.ε₀`, `domainStepCritical … 𝔭.ε₀`, `smallFieldSet … 𝔭.ε₀`,
`couplingKernelOnTorus 𝔭.ε₀`, and the small-field run `runEffectiveAction`): there it is the
small-field threshold of CMP 109 (1.2). Chosen along `EventuallyChosenAt`, `εᵥ` is fixed before
`M` and the radii (the identification of the print's class is INFERRED from CMP 102b Introduction
L52–62 (its constants `a₀, a₁, B₃` depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the
small-field `ε₀` is chosen small, below the radii)). At `εᵥ = 𝔭.ε₀` it is
`IsBalabanRepresentationOf` (`isBalabanRepresentationOfAt_ε₀`). -/
def IsBalabanRepresentationOfAt (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (εᵥ γ g₀ : ℝ)
    (x : ℕ → ℝ)
    (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    Prop :=
  x 0 = (g₀ ^ 2)⁻¹ ∧
  (∀ k, (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) → ∀ p, (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ p) →
    (∀ m < p, LargeField.IsDomainStepCritical 𝔭.ε₀
      (fun _ ↦ (Finset.univ : Finset (Fin 4 → ZMod (towerSize L 2 p)))) m
      (fun Φ ↦ LargeField.domainStepCritical L 2 (n := Fin N) 𝔭.ε₀
        (fun _ ↦ Finset.univ) m Φ T) T) ∧
    (∀ j ≤ k, 0 < x j ∧ (D p).coupling j = (√(x j))⁻¹) ∧
    (∀ j < k, ((D p).coupling j ^ 2)⁻¹ =
      ((D p).coupling (j + 1) ^ 2)⁻¹ + (D p).beta (j + 1) ((D p).coupling j)) ∧
    (∀ j, 1 ≤ j → j ≤ k →
      (D p).IsAnalyticAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
        (𝔭.analyticityDomainsOfAt εᵥ N L p T) γ j ∧
      (D p).IsGaugeInvariantAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
        (𝔭.analyticityDomainsOfAt εᵥ N L p T) γ j ∧
      (D p).IsSymmetricAt (Matrix.tracelessPartCLM (Fin N))
        (𝔭.analyticityDomainsOfAt εᵥ N L p T) γ j) ∧
    ∃ (c δ : ℝ) (Ã : LevelField (Fin 4) (Fin N) L 2 (p - k) → ℝ), 0 < δ ∧
      ContinuousOn Ã {V | levelWilsonAction V < δ} ∧
      (∀ᵐ V ∂(Measure.pi fun _ : LatticeLink (Fin 4 → ZMod (towerSize L 2 (p - k))) (Fin 4) ↦
          specialUnitaryHaar (Fin N)),
        (levelWilsonAction V < δ ∨ ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T) (((smallFieldSet (Pi.single · 1)
              (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀ (levelSpacing L (p - (p - k)))).preimage
              toUnitaryLevelField))
          V U) →
        runEffectiveAction N L 𝔭 x p (p - k) Dom T V = (Ã V : EReal)) ∧
      ∀ V (U : LevelField (Fin 4) (Fin N) L 2 (p - k + (p - (p - k)))),
        IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T)
          (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀ (levelSpacing L (p
              - (p - k)))).preimage toUnitaryLevelField)) V U →
        Ã V = ((D p).action (Matrix.tracelessPartCLM (Fin N)) (normalizedWilsonEnergy (Fin N)) k
            (toFinest (Nat.sub_le p k) U)).re + c ∧
          ((D p).action (Matrix.tracelessPartCLM (Fin N)) (normalizedWilsonEnergy (Fin N)) k
            (toFinest (Nat.sub_le p k) U)).im = 0) ∧
  ∀ k, (∀ i ≤ k, (γ ^ 2)⁻¹ ≤ x i) → ∃ P : (Fin 4 → ℤ) → ℝ,
    (∀ u, Tendsto (fun p ↦ couplingKernelOnTorus 𝔭.ε₀ (D p) (k + 1) u T) atTop (𝓝 (P u))) ∧
    HasSum (fun u ↦ P u * (u 0 : ℝ) * (u 1 : ℝ)) (x k - x (k + 1))

/-- `IsBalabanRepresentationOfAt` at the small-field threshold `εᵥ = 𝔭.ε₀` is
`IsBalabanRepresentationOf`. -/
theorem isBalabanRepresentationOfAt_ε₀ (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ)
    (x : ℕ → ℝ)
    (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    IsBalabanRepresentationOfAt N L 𝔭 𝔭.ε₀ γ g₀ x D Dom T =
      IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T :=
  rfl

end LatticeGauge
