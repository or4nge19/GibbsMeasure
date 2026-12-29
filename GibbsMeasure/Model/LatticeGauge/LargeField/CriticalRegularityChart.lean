/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalConfigurationChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularityTorus
public import GibbsMeasure.Model.LatticeGauge.LargeField.FibreCriticalEquation
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCriticalRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthComparison

/-!
# The regularity of critical configurations on a domain sequence rooted at the torus

T. Bałaban, CMP 102 (1985), 277, Sect. F, pp. 300–304, for `SU(n)`, every `n`, and `L ≥ 2`, on every
truncation of a domain sequence whose first domain is the torus.

* `LargeField.exists_landau_logarithm_of_isCriticalConfiguration`: the Landau logarithm of a
  critical configuration with averages near `1`, (152)–(156), and its equation;
* `LargeField.exists_flatChart_of_isCriticalConfiguration`: the same after the change of variables
  (47), (157)–(158);
* `LargeField.exists_mem_domainRegularSet_max_of_isCriticalConfiguration`: Proposition 8, p. 304,
  one step and its iteration. The bound does not depend on the depth.
-/

@[expose] public section

open Finset Filter Topology Matrix ScaledSup
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] {L : ℕ} [NeZero L]

local notation "𝔸" => Matrix n n ℂ

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **The Landau logarithm of a critical configuration with averages near `1`**, `SU(n)`, `L ≥ 2`
(T. Bałaban, CMP 102 (1985), 277, (152)–(156), pp. 301–302, and the critical equation). There are
`N₀`, `ϱ₀`, `B > 0`, `C` and `a > 0`, bound before the volume, the depth and the domain sequence.
Let `E` be critical for the action on the class (2) of threshold `ε ≤ a` with its own averages, all
within `ε` of `1`. Then `E = v · exp(i y)` with `y` traceless, `‖y‖ ≤ B ε` in the norm (43),
`R D⋆ y = 0` on every scalar row, the logarithmic averages of `y` equal to (154)–(155), and
`D⋆ D y + F` orthogonal to the traceless fields of zero linear averages, `‖F(l)‖ ≤ C ε² ℓ(l)⁻³`. -/
theorem exists_landau_logarithm_of_isCriticalConfiguration (hL : 2 ≤ L) :
    ∃ (N₀ : ℕ) (ϱ₀ B C a : ℝ), 0 < B ∧ 0 < a ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ ε : ℝ} {Ξ : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₀ ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ξ → Ξ 0 = univ →
      0 < ε → ε ≤ a → ∀ E : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ξ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L
          (fun _ ↦ ε) (fun _ ↦ ε) Ξ K Set.univ).preimage toUnitaryLevelField)
        (mixedData Ξ E) E →
      (∀ i b, ‖(mixedData Ξ E i b : 𝔸) - 1‖ ≤ ε) →
      ∃ (v : (ι → ZMod (towerSize L N K)) → unitary 𝔸) (y : FineField ι 𝔸 L N K)
        (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → 𝔸),
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸)
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ξ l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ξ
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      toUnitaryLevelField E = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (twistField 1 y) ∧ (∀ l, (y l : 𝔸) ∈ tracelessSelfAdjoint n) ∧
      ‖ScaledSup.ofFun S fun l ↦ (y l : 𝔸)‖ ≤ B * ε ∧
      (∀ (o : List ι) (φ : 𝔸 →ₗ[ℂ] ℂ), flatLandauCodiff Unit o L K Ξ *ᵥ
        (fun r : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit ↦
          φ (y ⟨r.1.1.1, r.1.1.2⟩ : 𝔸)) = 0) ∧
      structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸) (retainedBonds L N K Ξ)
          (fun l ↦ (y l : 𝔸)) = correctedDatum contourFamily 1 Ξ
            (fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)) ∧
      (∀ l, F l ∈ Submodule.span ℂ (tracelessSelfAdjoint n : Set 𝔸)) ∧
      (∀ l, ‖F l‖ ≤ C * ε ^ 2 * (layerScale L K Ξ l.site ^ 3)⁻¹) ∧
      ∀ d : LatticeLink (ι → ZMod (towerSize L N K)) ι → 𝔸,
        (∀ l, d l ∈ Submodule.span ℂ (tracelessSelfAdjoint n : Set 𝔸)) →
        (∀ (j : Fin (K + 1)) (i : retainedBonds L N K Ξ j),
          (towerBlockSumAverage contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸) j
              (fun l ↦ realPart (d l)) i.1 : 𝔸) +
            Complex.I • (towerBlockSumAverage contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸) j
              (fun l ↦ imaginaryPart (d l)) i.1 : 𝔸) = 0) →
        ∑ l, tracePositiveLinearMap n ℂ ℂ (d l * (curlAdjointCurl (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸) 1
            (fun l ↦ (y l : 𝔸)) l + F l)) = 0 := by
  obtain ⟨κ, _, _, b, hb⟩ := Matrix.exists_basis_tracelessSelfAdjoint_trace_mul (n := n)
  have h𝔤 : tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ 𝔸 := fun _ hx ↦ hx.1
  have hτ0 : ∀ x : selfAdjoint 𝔸, x ≠ 0 → 0 < Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : 𝔸 →L[ℂ] ℂ)) ((x : 𝔸) * x) := fun x hx ↦
    Matrix.re_map_mul_self_pos_of_tracial (tracePositiveLinearMap n ℂ ℂ)
      tracePositiveLinearMap_mul_comm (fun _ h ↦ by
        have h1 : (1 : 𝔸).trace = 0 := congrArg (fun f ↦ f (1 : 𝔸)) h
        rw [Matrix.trace_one] at h1
        exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h1) x hx
  obtain ⟨hC0, hp, hpb, hσ, hU⟩ := Submodule.invariantColour_trace_coordinates b
    (tracePositiveLinearMap n ℂ ℂ) h𝔤 tracePositiveLinearMap_mul_comm hb
  obtain ⟨B, hB, γ, hγ, -, -, -, ϱ₁, ν₁, H1⟩ :=
    exists_landauGauge_and_variational_of_mixedData (ι := ι) b le_rfl le_rfl _ hp hpb _ hC0 hσ hU
      hL one_pos
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, δ₂, hδ₂, τ₂, hτ₂, H2⟩ :=
    exists_towerNewCoord_eq_correctedDatum_of_regular (ι := ι) (n := n) hL
  obtain ⟨ν₃, ϱ₃, ε₃, hε₃, τ₃, hτ₃, H3⟩ :=
    exists_isCriticalConfiguration_twistField_of_normaliser (ι := ι) (n := n) hL
  obtain ⟨r₄, C₄, α₄, ϱ₄, ν₄, hr₄, hC₄, hα₄, H4⟩ :=
    exists_source_curlAdjointCurl_of_isCriticalConfiguration_subrepresentation (ι := ι)
      (𝔤 := tracelessSelfAdjoint n) (tracePositiveLinearMap n ℂ ℂ) tracePositiveLinearMap_mul_comm
        h𝔤 hτ0 hL
  obtain ⟨ν₅, ϱ₅, ε₅, hε₅, τ₅, hτ₅, _, _, H5⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) 𝔸 hL
  -- the constants
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min τ₂ τ₃) (min r₄ τ₅) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_min (lt_min hτ₂ hτ₃) (lt_min hr₄ hτ₅)
  refine ⟨max (max ν₁ ν₂) (max (max ν₃ ν₄) ν₅), max (max ϱ₁ ϱ₂) (max (max ϱ₃ ϱ₄) ϱ₅), 2 * B,
    C₄ * (1 + (2 * B) ^ 2),
    min (min (γ / 2) (min ε₂ (δ₂ / 2))) (min (min ε₃ (min 1 α₄)) (m / (4 * B))), by positivity,
    lt_min (lt_min (by positivity) (lt_min hε₂ (by positivity)))
      (lt_min (lt_min hε₃ (lt_min one_pos hα₄)) (by positivity)), ?_⟩
  intro N K M _ ϱ ε Ξ hN hϱ hΞ h0 hε hεa E hE hdata
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hεa
  obtain ⟨⟨hN1, hN2⟩, ⟨hN3, hN4⟩, hN5⟩ := hN
  obtain ⟨⟨hϱ1, hϱ2⟩, ⟨hϱ3, hϱ4⟩, hϱ5⟩ := hϱ
  obtain ⟨⟨haγ, ha2, haδ⟩, ⟨ha3, ha1, ha4⟩, ham⟩ := hεa
  have hBm : B * (ε + ε) < m := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * B)).1 ham
    linarith
  rw [hm, lt_min_iff, lt_min_iff, lt_min_iff] at hBm
  obtain ⟨⟨hm2, hm3⟩, hm4, hm5⟩ := hBm
  have hone (α : ℝ) (hα : 0 < α) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
      toUnitaryLevelField (1 : LevelField ι n L N K) ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ α) (fun _ ↦ α) Ω K
          Set.univ := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hα) (fun _ _ ↦ hα)
  have hdata1 (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (i : Fin (K + 1))
      (c : ↥(retainedBonds L N K Ω i)) :
      (mixedData Ω (1 : LevelField ι n L N K) i c : 𝔸) = 1 := by
    change (finestAverage L N i (1 : LevelField ι n L N K) c.1 : 𝔸) = 1
    rw [finestAverage_one_apply, OneMemClass.coe_one]
  -- the truncated sequence has the same layers
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = truncatedDomains Ξ K := ⟨_, rfl⟩
  have hlay : layer K Δ = layer K Ξ := funext fun x ↦ hΔ ▸ layer_truncatedDomains_self Ξ K x
  have hlink : linkLayer (Pi.single · 1) K Δ = linkLayer (Pi.single · 1) K Ξ := by
    funext l
    rw [linkLayer, linkLayer, hlay]
  have hsites (i) : levelSites L N K Δ i = levelSites L N K Ξ i := by
    rw [levelSites, levelSites, hlay, hΔ, truncatedDomains_of_le (Nat.zero_le K)]
  have hbonds : retainedBonds L N K Δ = retainedBonds L N K Ξ :=
    retainedBonds_congr fun _ hj ↦ hΔ ▸ truncatedDomains_of_le hj
  have hreg : toUnitaryLevelField E ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε) Δ K Set.univ := by
    rw [hΔ, domainRegularSet_truncatedDomains_self]
    exact hE.1
  -- the Landau gauge
  obtain ⟨v, y, hy𝔤, hdiv, hjet, heq, hn, -⟩ := H1 hN1 hϱ1 hΞ h0 K le_rfl ε ε hε.le hε.le
    (by linarith) (by linarith) 1 E (hone ε hε _) (hΔ ▸ hreg) fun i c ↦ by
      rw [hdata1]
      exact hdata i ⟨c.1, by rw [← hbonds, hΔ]; exact c.2⟩
  simp only [← hΔ, hsites, toUnitaryLevelField_one] at hdiv heq hn
  dsimp only at hjet
  rw [← hΔ, hlink, toUnitaryLevelField_one] at hjet
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = B * (ε + ε) := ⟨_, rfl⟩
  rw [← hr] at hjet hm2 hm3 hm4 hm5
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hjet
  have hval (l) : (L : ℝ) ^ linkLayer (Pi.single · 1) K Ξ l * ‖(y l : 𝔸)‖ ≤ r :=
    (weight_mul_norm_le_covariantGradScaling _ _ _ _ (fun l ↦ (y l : 𝔸)) l).trans hjet
  have hvals (l) : layerScale L K Ξ l.site * ‖(y l : 𝔸)‖ ≤ r :=
    (mul_le_mul_of_nonneg_right (layerScale_le_pow_linkLayer (NeZero.pos L) K Ξ l)
      (norm_nonneg _)).trans (hval l)
  -- the logarithmic averages are the corrected datum
  have hcoord := H2 hN2 hϱ2 hΞ h0 1 E (Matrix.specialUnitaryGroup.toUnitary ∘ v) y ε ε hε.le ha2
    hε.le (by linarith) _ (fun _ ↦ ε) (hone ε hε _) hE.1
    (fun i c ↦ by rw [hdata1]; exact hdata i c) (by rw [toUnitaryLevelField_one]; exact heq)
    (by rw [toUnitaryLevelField_one]; exact hn) fun l ↦ (hvals l).trans hm2.le
  rw [toUnitaryLevelField_one] at hcoord
  -- criticality in the chart
  have hcrit := H3 hN3 hϱ3 hΞ h0 ε hε.le ha3 1 E y v (mixedData Ξ E) (hone ε hε _) hy𝔤
    (fun l ↦ (hval l).trans_lt hm3) (by rw [toUnitaryLevelField_one]; exact heq)
    (by rw [toUnitaryLevelField_one]; exact hn) hE
  rw [toUnitaryLevelField_one] at hcrit
  have hε2 : ε ^ 2 ≤ α₄ := (pow_le_of_le_one hε.le ha1 two_ne_zero).trans ha4
  have h1reg := hone (ε ^ 2) (by positivity) Ξ
  rw [toUnitaryLevelField_one] at h1reg
  obtain ⟨F, hF𝔤, hFn, hFeq⟩ := H4 N K M hN4 ϱ Ξ hΞ hϱ4 1 (ε ^ 2) (sq_nonneg ε) hε2 h1reg y hy𝔤
    (hjet.trans_lt hm4) hcrit
  refine ⟨Matrix.specialUnitaryGroup.toUnitary ∘ v, y, F, heq, hy𝔤,
    hjet.trans_eq (by rw [hr]; ring), fun o φ ↦ ?_, funext fun i ↦ funext fun c ↦ ?_, hF𝔤,
    fun l ↦ ?_, hFeq⟩
  · rw [← flatLandauCodiff_congr o hlay]
    exact flatLandauCodiff_mulVec_eq_zero_of_backgroundDivergence b (tracePositiveLinearMap n ℂ ℂ)
      tracePositiveLinearMap_mul_comm hb h𝔤 o Δ y hy𝔤 hdiv φ
  · have h2 := (H5 hN5 hϱ5 hΞ 1 y r hr0 hm5.le (fun p ↦ by
      rw [show ((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸) p : unitary 𝔸) : 𝔸) - 1 = 0
          from by simp [plaquetteHolonomy, squareHolonomy], norm_zero]
      exact div_nonneg hε₅.le (sq_nonneg _)) hvals i c).2.1
    exact h2.trans (hcoord i c).1
  · refine (hFn l).trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2
      (pow_nonneg (layerScale_pos (NeZero.pos L) _).le 3)))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hjet 2
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hC₄).trans_eq ?_
    rw [hr]
    ring

/-- **The equations of a critical configuration with averages near `1`**, `SU(n)`, `L ≥ 2` (T.
Bałaban, CMP 102 (1985), 277, (152)–(158), pp. 301–302). There are `N₀`, `ϱ₀`, `D`, `F` and `a > 0`,
bound before the volume, the depth and the domain sequence. Let `E` be critical for the action on
the class (2) of threshold `ε ≤ a` with its own averages, which are within `ε` of `1`. Then `E` is
gauge equivalent to `exp(i Y₀)` with `Y₀ = Z - H D(Z)`, the change (47) at the background `1`, and
* `R D⋆ Z = 0`, in every colour;
* `D⋆ D Z + f = 0` against the variations `δ` with `Q δ = 0`, `‖f(l)‖ ≤ F ε² ℓ(l)⁻³`;
* `‖Z‖ ≤ D ε` in the norm of values and curls, and the linear averages of `Z` are the data
  (154)–(155) of `E`.

AGAINST THE PRINT: the domains are those of a sequence rooted at the torus, the averages are of `E`
and `δ` is in no gauge, as in (123); the gradient and second-order parts of (152) are not stated. -/
theorem exists_flatChart_of_isCriticalConfiguration (hL : 2 ≤ L) :
    ∃ (N₀ : ℕ) (ϱ₀ D F a : ℝ), 0 < a ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ ε : ℝ} {Ξ : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₀ ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ξ → Ξ 0 = univ →
      0 < ε → ε ≤ a → ∀ E : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ξ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L
          (fun _ ↦ ε) (fun _ ↦ ε) Ξ K Set.univ).preimage toUnitaryLevelField)
        (mixedData Ξ E) E →
      (∀ i b, ‖(mixedData Ξ E i b : 𝔸) - 1‖ ≤ ε) →
      ∃ (o : List ι) (Z : ScaledSup (layerCurlScaling 𝔸 L K N Ξ))
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → 𝔸)
        (v : (ι → ZMod (towerSize L N K)) → unitary 𝔸)
        (Y₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint 𝔸),
      let Y := ScaledSup.toFun Z
      let S := BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit
      let e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U' := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝔸)
      let Q := (levelLineSumMatrix univ o L K Ξ
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : S → _)
      (∀ φ : 𝔸 →ₗ[ℂ] ℂ, flatLandauCodiff Unit o L K Ξ *ᵥ
        (fun b : S ↦ φ (Y ⟨b.1.1.1, b.1.1.2⟩)) = 0) ∧
      (∀ δ, Q *ᵥ δ = 0 → ∑ b : S, star (δ b) •
        (curlAdjointCurl e' U' 1 Y ⟨b.1.1.1, b.1.1.2⟩ + f ⟨b.1.1.1, b.1.1.2⟩) = 0) ∧
      (∀ l, ‖f l‖ ≤ F * ε ^ 2 * (layerScale L K Ξ l.site ^ 3)⁻¹) ∧
      let w := fderiv ℂ (fun Z : ScaledSup (layerCurlScaling 𝔸 L K N Ξ) ↦
        structureNewCoordC contourFamily U' (retainedBonds L N K Ξ) (ScaledSup.toFun Z)) 0 Z
      o.Nodup ∧ (∀ μ, μ ∈ o) ∧ ‖Z‖ ≤ D * ε ∧
      w = correctedDatum contourFamily 1 Ξ
        (fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)) ∧
      (fun l ↦ (Y₀ l : 𝔸)) =
        ScaledSup.toFun (Z - towerFlatVariationalH 𝔸 L K N Ξ o
          (towerFlatLinearizingMap 𝔸 L K N Ξ o Z)) ∧
      gaugeTransform LatticeLink.site (LatticeLink.target e') v (toUnitaryLevelField E) =
        twistField 1 Y₀ := by
  obtain ⟨κ, _, _, b, hb⟩ := Matrix.exists_basis_tracelessSelfAdjoint_trace_mul (n := n)
  have h𝔤 : tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ 𝔸 := fun _ hx ↦ hx.1
  obtain ⟨N₁, ϱ₁, B, C, a, hB, ha, H1⟩ :=
    exists_landau_logarithm_of_isCriticalConfiguration (ι := ι) (n := n) hL
  obtain ⟨a₆, ha₆, _, -, _, -, ϱ₆, -, H6⟩ :=
    towerFlatLinearizingMap_spec_via_isLayeredChart (ι := ι) 𝔸 L hL
  obtain ⟨_, ϱ₇, -, H7⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) 𝔸 L hL
  obtain ⟨ϱ₈, H8⟩ := exists_posDef_multiscaleOneFormOperator_one ι (one_le_two.trans hL) one_pos
  refine ⟨max N₁ (2 * (coarsePlaquetteRadius ι L + 1)), max (max ϱ₁ ϱ₆) (max ϱ₇ ϱ₈), 36 * B, C,
    min a (a₆ / (36 * B)), lt_min ha (by positivity), ?_⟩
  intro N K M _ ϱ ε Ξ hN hϱ hΞ h0 hε hεa E hE hdata
  simp only [max_le_iff] at hN hϱ
  obtain ⟨⟨hϱ1, hϱ6⟩, hϱ7, hϱ8⟩ := hϱ
  have hB6 : 36 * (B * ε) ≤ a₆ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 36 * B)).1 (hεa.trans (min_le_right _ _))
    linarith
  obtain ⟨v, y, F, heq, hy𝔤, hjet, hLan, hdat, hF𝔤, hFn, hFeq⟩ :=
    H1 hN.1 hϱ1 hΞ h0 hε (hεa.trans (min_le_left _ _)) E hE hdata
  -- the flat lift
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, nodup_toList _, by simp⟩
  have hsize := hN.2.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  obtain ⟨hHr, hHL, -⟩ := H7 ϱ hϱ7 N K M Ξ hΞ o ho ho'
  have hT := H8 ϱ hϱ8 (towerSize L N K) K Ξ o hΞ.isMultiscaleGeometry ho ho'
    hΞ.separated_of_one_le Unit
  obtain ⟨-, hD, -, hcover⟩ := H6 ϱ hϱ6 N K M Ξ hΞ hsize o ho ho'
  -- the change of variables
  obtain ⟨Y, hY⟩ : ∃ Y : ScaledSup (layerCurlScaling 𝔸 L K N Ξ),
    Y = ScaledSup.ofFun _ fun l ↦ (y l : 𝔸) := ⟨_, rfl⟩
  have hYt : ScaledSup.toFun Y = fun l ↦ (y l : 𝔸) := by rw [hY, ScaledSup.toFun_ofFun]
  have hYn : ‖Y‖ < 9 * (B * ε) := by
    have h1 := norm_ofFun_layerCurlScaling_le_covariantGradScaling Ξ fun l ↦ (y l : 𝔸)
    rw [← hY] at h1
    have h2 : 0 < B * ε := mul_pos hB hε
    linarith
  obtain ⟨Z, hZn, hZY, -⟩ := hcover (B * ε) hB6 Y hYn
  have hZa : Z ∈ Metric.ball (0 : ScaledSup (layerCurlScaling 𝔸 L K N Ξ)) a₆ :=
    mem_ball_zero_iff.2 (hZn.trans_le hB6)
  obtain ⟨d, hd⟩ : ∃ d, d = towerFlatLinearizingMap 𝔸 L K N Ξ o Z := ⟨_, rfl⟩
  rw [← hd] at hZY
  have hZt : ScaledSup.toFun Z = (fun l ↦ (y l : 𝔸)) +
      ScaledSup.toFun (towerFlatVariationalH 𝔸 L K N Ξ o d) := by
    rw [← hYt, ← ScaledSup.toFun_add, ← hZY, sub_add_cancel]
  have h1 := (hD Z hZa).1
  rw [← hd, hZY, hYt, hdat] at h1
  refine ⟨o, Z, F, v⁻¹, y, fun φ ↦ ?_, fun δ hδ ↦ ?_, hFn, ho, ho', hZn.le.trans_eq (by ring),
    h1.symm, ?_, ?_⟩
  · rw [hZt]
    exact flatLandauCodiff_mulVec_add_towerFlatVariationalH d (hHL d) _ φ (hLan o φ)
  · rw [hZt]
    exact sum_star_smul_curlAdjointCurl_add_towerFlatVariationalH b (tracePositiveLinearMap n ℂ ℂ)
      tracePositiveLinearMap_mul_comm hb h𝔤 hΞ h0 ho ho' hT hHr d _ F
      (fun l ↦ Submodule.add_mem _ (curlAdjointCurl_mem_of_unitary_conj_mem _ _
        (fun u x hx ↦ Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hx)
          (fun l ↦ Submodule.subset_span (hy𝔤 l)) l) (hF𝔤 l)) hFeq δ hδ
  · rw [← hd, hZY, hYt]
  · rw [heq, gaugeTransform_inv_gaugeTransform]

/-- **Proposition 8: the regularity of critical configurations**, `SU(n)`, `L ≥ 2` (T. Bałaban,
CMP 102 (1985), 277, Proposition 8, p. 304). There are `B ≥ 1`, `a₅ > 0`, `ϱ₁` and `N₁`, bound
before the volume, the depth `k`, the domain sequence and the averages `Φ`, with the following
property. Let the averages `Φ` have curvature less than `ε₁`, the condition (7), and let `U` be
critical for the action with the averages `Φ` on the class (2) of threshold `ε₀ ≤ a₅`. Then `U` is
in the class of threshold `max(B ε₁, ε₀ / 2)`, the step (167)–(168), and in the class of threshold
`B ε₁`, the space (8).

AGAINST THE PRINT: `Ω₀` is the torus. -/
theorem exists_mem_domainRegularSet_max_of_isCriticalConfiguration (hL : 2 ≤ L) :
    ∃ B a₅ ϱ₁ : ℝ, ∃ N₁ : ℕ, 1 ≤ B ∧ 4 * Fintype.card ι ≤ B ∧ 0 < a₅ ∧
    ∀ {N K M k : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₁ ≤ N → ϱ₁ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      k ≤ K → 0 < ε₁ → ε₀ ≤ a₅ →
      let Δ := truncatedDomains Ω k
      let reg := fun ε : ℝ ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε) Δ k
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField
      ∀ (Φ : MixedField ι n L N K Δ) (U : LevelField ι n L N K),
      MixedCurvatureSmall Δ ε₁ Φ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K)))) (mixedData Δ) (reg ε₀) Φ U →
      U ∈ reg (max (B * ε₁) (ε₀ / 2)) ∧ U ∈ reg (B * ε₁) := by
  obtain ⟨N₀, ϱ₀, D, F, a, ha, H⟩ :=
    exists_flatChart_of_isCriticalConfiguration (ι := ι) (n := n) hL
  exact exists_torus_domainRegularSet_max_and_tight
    (fun hN hϱ _ hΞ h0 hε hεa E hE hdata ↦ H hN hϱ hΞ h0 hε hεa E hE hdata) hL ha

end LatticeGauge.LargeField
