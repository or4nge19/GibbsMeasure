/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitTorusConfigurationZero
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedDomainMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularity
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalWindowLocal
public import GibbsMeasure.Model.LatticeGauge.CubeClassPolicy
public import GibbsMeasure.Model.LatticeGauge.CubeGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityCore
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRestriction
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvatureEstimate
public import GibbsMeasure.Model.LatticeGauge.LargeField.NaturalRegularPair
public import GibbsMeasure.Model.LatticeGauge.RegularTwistJet
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceLocal
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceCurrent
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSplit
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitCounterexample

/-!
# The background of the next depth

T. Bałaban, CMP 102 (1985) 277–309, (12)–(14), p. 280: Theorem 1 is proved by induction on the
depth. The configuration `U₀` obtained at the previous depth, with the prepared data of that depth,
realizes the data of the next depth and lies in the class `𝔘_k({Ω_j}, C₁ B₃ e)` of the next depth:
the inductive background of Propositions 2–7. This file states that step at the carrier objects,
from the previous-depth realization: a hypothesis at every depth, proved at the depth one (where it
is Theorem 1 at the depth `0`).

* `mem_domainRegularSet_succ_of_prepared`: a field of `𝔘_r({Ω_j}, B₃ C ε₁)` with the prepared data
  `Ψ_r` lies in `𝔘_{r+1}({Ω_j}, C₁ B₃ e)` and has the data `Ψ_{r+1}`, for `(e, C₁) = (C ε₁, L³)`
  (an intermediate depth) and `(e, C₁) = (ε₁, C L³)` (the last depth, at the original `ε₁`).
* `mul_inv_pow_linkLayer_le_succ`: a bound `c (L^j η)^{-m}` of order `m` at the layer of a link
  after `r` steps is a bound `L^m c (L^{j'} η)^{-m}` at its layer after `r + 1` steps: the
  one-level loss of the regularity bounds (9)–(10) of the previous depth.
* `exists_background_mem_domainRegularSet_succ`: (12)–(14) at the prepared tower of
  `exists_preparedTower` with the inductive hypothesis (Theorem 1 after `k` steps at `C ε₁`) as a
  hypothesis: a minimal configuration of the previous depth with prepared data lies in
  `𝔘_{k+1}({Ω_j}, C L³ B₃ ε₁)` and has the data of the next depth.
* `exists_isDomainMinimiser_zero`: Theorem 1 at the depth `0` in that form (the inductive
  hypothesis for `k = 1`); `exists_background_mem_domainRegularSet_one`: the step at the depth one
  with its hypothesis proved; `exists_background_mem_domainRegularSet_succ_curved_witness`: the
  premises after `0` steps hold together at curved data on `(ℤ/4)^2`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section OneLevel

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] (e : ι → X)

/-- **The one-level loss of a bound of order `m`** (T. Bałaban, CMP 102 (1985) 277–309, Sect. A,
pp. 280–281: the background `U₀` of the depth `k` is the minimal configuration of the depth
`k - 1`, whose regularity (9)–(10), p. 279, bounds `|A|`, `|∇^η A|` and `|∂^{η⋆} ∂^η A|` by
`B₃ M ε₁ (L^j η)^{-m}`, `m = 1, 2, 3`, at the layers of the depth `k - 1`; by (13), p. 280, passing
to the layers of the depth `k` loses `L³` in the class (2)). For nested domains
`Ω_{r+1} ⊆ Ω_r`, `L ≥ 1`, `η > 0`, `c ≥ 0` and every order `m`, the threshold
`c (L^j η)^{-m}` at the layer `j` of a link after `r` steps is at most `L^m c (L^{j'} η)^{-m}` at
its layer `j'` after `r + 1` steps: a bound of order `m` read at the depth `r` is a bound of order
`m` at the depth `r + 1` with the loss `L^m` (`L`, `L²`, `L³` for the value, the difference and
the second-order bounds). -/
theorem mul_inv_pow_linkLayer_le_succ {Ω : ℕ → Finset X} {r : ℕ} (hΩ : Ω (r + 1) ⊆ Ω r) {L : ℕ}
    (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (l : LatticeLink X ι) :
    c * ((L : ℝ) ^ linkLayer e r Ω l * η)⁻¹ ^ m ≤
      (L : ℝ) ^ m * c * ((L : ℝ) ^ linkLayer e (r + 1) Ω l * η)⁻¹ ^ m := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL'
  have hle : linkLayer e (r + 1) Ω l ≤ linkLayer e r Ω l + 1 := by
    rcases linkLayer_succ_eq_or e hΩ l with h | ⟨h, h'⟩ <;> omega
  generalize linkLayer e r Ω l = j at hle ⊢
  generalize linkLayer e (r + 1) Ω l = j' at hle ⊢
  have ht : ((L : ℝ) ^ (j + 1) * η)⁻¹ = (L : ℝ)⁻¹ * ((L : ℝ) ^ j * η)⁻¹ := by
    rw [pow_succ', mul_assoc, mul_inv]
  have hmono : ((L : ℝ) ^ (j + 1) * η)⁻¹ ≤ ((L : ℝ) ^ j' * η)⁻¹ :=
    inv_anti₀ (mul_pos (pow_pos hLpos _) hη)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL' hle) hη.le)
  have h1 : (L : ℝ) ^ m * ((L : ℝ)⁻¹) ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow]
  have key : (L : ℝ) ^ m * c * ((L : ℝ) ^ (j + 1) * η)⁻¹ ^ m = c * ((L : ℝ) ^ j * η)⁻¹ ^ m := by
    rw [ht, mul_pow]
    calc (L : ℝ) ^ m * c * ((L : ℝ)⁻¹ ^ m * ((L : ℝ) ^ j * η)⁻¹ ^ m)
        = ((L : ℝ) ^ m * (L : ℝ)⁻¹ ^ m) * (c * ((L : ℝ) ^ j * η)⁻¹ ^ m) := by ring
      _ = c * ((L : ℝ) ^ j * η)⁻¹ ^ m := by rw [h1, one_mul]
  rw [← key]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.2 (mul_pos (pow_pos hLpos _) hη).le) hmono m)
    (mul_nonneg (pow_nonneg hLpos.le m) hc)

end OneLevel

section LocalGauge

variable {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] (e : ι → X)

/-- **A bound of order `m ≤ 3` loses at most `L³` over one level**: for `L ≥ 1`, `0 ≤ a`,
`j' ≤ j + 1` and `m ≤ 3`, `a L^{-m j} ≤ L³ a L^{-m j'}` (the layer of an observation grows by at
most one when one more domain is read, T. Bałaban, CMP 102 (1985) 277, (13), p. 280). -/
theorem mul_levelSpacing_pow_le_of_le_succ {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a)
    {j j' m : ℕ} (hj : j' ≤ j + 1) (hm : m ≤ 3) :
    a * levelSpacing L j ^ m ≤ (L : ℝ) ^ 3 * a * levelSpacing L j' ^ m := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL'
  have hinv : ((L : ℝ) ^ (j + 1))⁻¹ ≤ ((L : ℝ) ^ j')⁻¹ :=
    inv_anti₀ (pow_pos hL0 j') (pow_le_pow_right₀ hL' hj)
  have heq : ((L : ℝ) ^ (j + 1))⁻¹ * L = ((L : ℝ) ^ j)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
  have h1 : levelSpacing L j ≤ L * levelSpacing L j' := by
    unfold levelSpacing
    calc ((L : ℝ) ^ j)⁻¹ = ((L : ℝ) ^ (j + 1))⁻¹ * L := heq.symm
      _ ≤ ((L : ℝ) ^ j')⁻¹ * L := mul_le_mul_of_nonneg_right hinv hL0.le
      _ = L * ((L : ℝ) ^ j')⁻¹ := mul_comm _ _
  have h2 : levelSpacing L j ^ m ≤ (L : ℝ) ^ 3 * levelSpacing L j' ^ m := by
    calc levelSpacing L j ^ m ≤ (L * levelSpacing L j') ^ m :=
          pow_le_pow_left₀ (levelSpacing_nonneg L j) h1 m
      _ = (L : ℝ) ^ m * levelSpacing L j' ^ m := mul_pow _ _ _
      _ ≤ (L : ℝ) ^ 3 * levelSpacing L j' ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL' hm)
            (pow_nonneg (levelSpacing_nonneg L j') m)
  calc a * levelSpacing L j ^ m ≤ a * ((L : ℝ) ^ 3 * levelSpacing L j' ^ m) :=
        mul_le_mul_of_nonneg_left h2 ha
    _ = (L : ℝ) ^ 3 * a * levelSpacing L j' ^ m := by ring

/-- A per-observation consequence of cube regularity for use in the last step of
CMP 102, Proposition 8. Each link has a representative on its plaquette star with a
potential bounded on the full difference stencil. Each plaquette has a representative
on its four links. Their amplitudes use the maximum endpoint or corner layer. Passing
from a shared cube gauge to these separate witnesses can cost a factor `L^d` for order
`d` at a layer boundary (`cubeGaugeRegularSet_subset_localGaugeRegularSet`). -/
def localGaugeRegularSet (L : ℕ) (a : ℝ) (Ω : ℕ → Finset X) (k : ℕ) (Y : Set X) :
    Set (LatticeLink X ι → unitary A) :=
  {U | (∀ l : LatticeLink X ι, l.Meets e Y →
      ∃ (u : X → unitary A) (Yl : LatticeLink X ι → selfAdjoint A) (Ξ : Set X),
        (∀ p : LatticePlaquette X ι, l ∈ p.links e → ∀ l' ∈ p.links e,
          gaugeTransform LatticeLink.site (LatticeLink.target e) u U l' =
            twistField 1 Yl l') ∧
        (∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
          l.site + e l.dir - e ν ∈ Ξ) ∧
        (∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
          ‖(Yl l' : A)‖ ≤ a * levelSpacing L (linkLayer e k Ω l)) ∧
        (∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
          ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yl l : A)) ν l'‖ ≤
            a * levelSpacing L (linkLayer e k Ω l) ^ 2) ∧
        ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) 1 (fun l ↦ (Yl l : A)) l‖ ≤
          a * levelSpacing L (linkLayer e k Ω l) ^ 3) ∧
    ∀ p : LatticePlaquette X ι, p.Meets e Y →
      ∃ (u : X → unitary A) (Yp : LatticeLink X ι → selfAdjoint A),
        (∀ l' ∈ p.links e, gaugeTransform LatticeLink.site (LatticeLink.target e) u U l' =
          twistField 1 Yp l') ∧
        (∀ l' ∈ p.links e, ‖(Yp l' : A)‖ ≤ a * levelSpacing L (plaquetteLayer e k Ω p)) ∧
        ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yp l : A)) p.dir1
          ⟨p.site, p.dir2⟩‖ ≤ a * levelSpacing L (plaquetteLayer e k Ω p) ^ 2 ∧
        ‖covariantGrad e 1 (1 : LatticeLink X ι → unitary A) (fun l ↦ (Yp l : A)) p.dir2
          ⟨p.site, p.dir1⟩‖ ≤ a * levelSpacing L (plaquetteLayer e k Ω p) ^ 2}

/-- The per-observation estimates persist under amplitude enlargement. -/
theorem localGaugeRegularSet_mono {L : ℕ} {a a' : ℝ} (h : a ≤ a') (Ω : ℕ → Finset X) (k : ℕ)
    (Y : Set X) :
    localGaugeRegularSet (A := A) e L a Ω k Y ⊆ localGaugeRegularSet e L a' Ω k Y := by
  intro U hU
  have hs (j m : ℕ) : a * levelSpacing L j ^ m ≤ a' * levelSpacing L j ^ m :=
    mul_le_mul_of_nonneg_right h (pow_nonneg (levelSpacing_nonneg L j) m)
  refine ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨u, Yl, Ξ, h1, h2, h3, h4, h5⟩ := hU.1 l hl
    have h1' := hs (linkLayer e k Ω l) 1
    rw [pow_one] at h1'
    exact ⟨u, Yl, Ξ, h1, h2, fun l' hl' ↦ (h3 l' hl').trans h1',
      fun ν l' hl' ↦ (h4 ν l' hl').trans (hs _ 2), h5.trans (hs _ 3)⟩
  · obtain ⟨u, Yp, h1, h2, h3, h4⟩ := hU.2 p hp
    have h1' := hs (plaquetteLayer e k Ω p) 1
    rw [pow_one] at h1'
    exact ⟨u, Yp, h1, fun l' hl' ↦ (h2 l' hl').trans h1', h3.trans (hs _ 2), h4.trans (hs _ 2)⟩

/-- The flat field satisfies the per-observation estimates with zero potential.
Exercises: (i) premise satisfiability only. -/
theorem one_mem_localGaugeRegularSet (L : ℕ) {a : ℝ} (ha : 0 ≤ a) (Ω : ℕ → Finset X) (k : ℕ)
    (Y : Set X) : (1 : LatticeLink X ι → unitary A) ∈ localGaugeRegularSet e L a Ω k Y := by
  refine localGaugeRegularSet_mono e ha Ω k Y ?_
  have hY0 : (fun l : LatticeLink X ι ↦ ((0 : LatticeLink X ι → selfAdjoint A) l : A)) = 0 := by
    funext l
    simp
  have hc (l : LatticeLink X ι) :
      curlAdjointCurl e (1 : LatticeLink X ι → unitary A) 1
        (fun l ↦ ((0 : LatticeLink X ι → selfAdjoint A) l : A)) l = 0 := by
    rw [hY0, curlAdjointCurl_eq]
    simp [covariantSquareCurl_apply]
  refine ⟨fun l _ ↦ ⟨1, 0, Set.univ, fun _ _ l' _ ↦ by simp [gaugeTransform_apply],
      fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp [covariantGrad_apply], ?_⟩,
    fun p _ ↦ ⟨1, 0, fun l' _ ↦ by simp [gaugeTransform_apply], fun _ _ ↦ by simp,
      by simp [covariantGrad_apply], by simp [covariantGrad_apply]⟩⟩
  rw [hc, norm_zero, zero_mul]

/-- The per-observation consequence survives the addition of one nested domain.
Endpoint and corner layers rise by at most one, costing at most `L³` at fixed stencils. -/
theorem localGaugeRegularSet_subset_succ {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a)
    {Ω : ℕ → Finset X} {r : ℕ} (hΩ : Ω (r + 1) ⊆ Ω r) (Y : Set X) :
    localGaugeRegularSet (A := A) e L a Ω r Y ⊆
      localGaugeRegularSet e L ((L : ℝ) ^ 3 * a) Ω (r + 1) Y := by
  intro U hU
  refine ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨u, Yl, Ξ, h1, h2, h3, h4, h5⟩ := hU.1 l hl
    have hle : linkLayer e (r + 1) Ω l ≤ linkLayer e r Ω l + 1 := by
      rcases linkLayer_succ_eq_or e hΩ l with h | ⟨h, h'⟩ <;> omega
    have k1 := mul_levelSpacing_pow_le_of_le_succ hL ha hle (m := 1) (by norm_num)
    rw [pow_one, pow_one] at k1
    exact ⟨u, Yl, Ξ, h1, h2, fun l' hl' ↦ (h3 l' hl').trans k1,
      fun ν l' hl' ↦ (h4 ν l' hl').trans (mul_levelSpacing_pow_le_of_le_succ hL ha hle
        (by norm_num)),
      h5.trans (mul_levelSpacing_pow_le_of_le_succ hL ha hle le_rfl)⟩
  · obtain ⟨u, Yp, h1, h2, h3, h4⟩ := hU.2 p hp
    have hle : plaquetteLayer e (r + 1) Ω p ≤ plaquetteLayer e r Ω p + 1 := by
      rcases plaquetteLayer_succ_eq_or e hΩ p with h | ⟨h, h'⟩ <;> omega
    have k1 := mul_levelSpacing_pow_le_of_le_succ hL ha hle (m := 1) (by norm_num)
    rw [pow_one, pow_one] at k1
    exact ⟨u, Yp, h1, fun l' hl' ↦ (h2 l' hl').trans k1,
      h3.trans (mul_levelSpacing_pow_le_of_le_succ hL ha hle (by norm_num)),
      h4.trans (mul_levelSpacing_pow_le_of_le_succ hL ha hle (by norm_num))⟩

/-- The per-observation estimates imply space (2) with the strict polynomial
margins from the plaquette expansion and the divergence estimate in (168). -/
theorem localGaugeRegularSet_subset_domainRegularSet {L k : ℕ} (hL : 0 < L)
    {Ω : ℕ → Finset X} {Y : Set X} {a β : ℝ} (ha : a ≤ 1)
    (hlink : a + 86 * Fintype.card ι * a ^ 2 < β) (hplaq : 2 * a + 8 * a ^ 2 < β) :
    localGaugeRegularSet (A := A) e L a Ω k Y ⊆
      domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ β) (fun _ ↦ β) Ω k Y :=
  fun _ hU ↦ mem_domainRegularSet_of_flatRepresentatives e hL ha hlink hplaq hU.1 hU.2

end LocalGauge

section LayerScale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {n : ℕ}

/-- **The plaquette condition of the space (2) at the scale of the base site** (T. Bałaban,
CMP 102 (1985) 277, (2), p. 278): if `W` lies in `𝔘_k({Ω_j})` on the whole torus with plaquette
thresholds `ε_j ≤ c`, `0 ≤ c`, `L ≥ 1`, for any link observable, then every plaquette has
`‖W(∂p) - 1‖ ≤ c ℓ(p)⁻²`, `ℓ(p) = L^{j(x)}` the scale of the layer of its base site `x`
(`Multiscale.layerScale`; the plaquette's own layer, the largest of its corners, is at least
that of `x`). -/
theorem norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    {S : (LatticeLink (ι → ZMod n) ι → unitary A) → LatticeLink (ι → ZMod n) ι → A}
    {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ε εl : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hε : ∀ j ≤ k, ε j ≤ c) {W : LatticeLink (ι → ZMod n) ι → unitary A}
    (hW : W ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω k Set.univ)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      c / Multiscale.layerScale L k Ω p.site ^ 2 := by
  have hlayer : Multiscale.layer k Ω p.site ≤ plaquetteLayer (Pi.single · 1) k Ω p :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h1 := (hW.1 p (Or.inl (Set.mem_univ _))).le
  have h2 : ε (plaquetteLayer (Pi.single · 1) k Ω p) *
      levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω p) ^ 2 ≤
      c * levelSpacing L (Multiscale.layer k Ω p.site) ^ 2 :=
    (mul_le_mul_of_nonneg_right (hε _ (plaquetteLayer_le _ _ _ _)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L _)
        (levelSpacing_anti hL hlayer) 2) hc)
  have h3 : c * levelSpacing L (Multiscale.layer k Ω p.site) ^ 2 =
      c / Multiscale.layerScale L k Ω p.site ^ 2 := by
    unfold levelSpacing Multiscale.layerScale
    rw [inv_pow, div_eq_mul_inv]
  exact (h1.trans h2).trans_eq h3

/-- **The link condition of the space (2) at the scale of the base site** (T. Bałaban, CMP 102
(1985) 277, (2), p. 278, the second condition; CMP 109 (1987) 249, (1.8), for the current): if
`W` lies in `𝔘_k({Ω_j})` on the whole torus with link thresholds `εl_j ≤ c`, `0 ≤ c`, `L ≥ 1`,
then the link observable has `‖S(W)(l)‖ ≤ c ℓ(l)⁻³` on every link, `ℓ(l) = L^{j(x)}` the scale of
the layer of its base site `x` (the link's own layer, the larger of its end points, is at least
that of `x`). -/
theorem norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
    {S : (LatticeLink (ι → ZMod n) ι → unitary A) → LatticeLink (ι → ZMod n) ι → A}
    {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ε εl : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hεl : ∀ j ≤ k, εl j ≤ c) {W : LatticeLink (ι → ZMod n) ι → unitary A}
    (hW : W ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω k Set.univ)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖S W l‖ ≤ c / Multiscale.layerScale L k Ω l.site ^ 3 := by
  have hlayer : Multiscale.layer k Ω l.site ≤ linkLayer (Pi.single · 1) k Ω l := le_max_left _ _
  have h1 := (hW.2 l (Or.inl (Set.mem_univ _))).le
  have h2 : εl (linkLayer (Pi.single · 1) k Ω l) *
      levelSpacing L (linkLayer (Pi.single · 1) k Ω l) ^ 3 ≤
      c * levelSpacing L (Multiscale.layer k Ω l.site) ^ 3 :=
    (mul_le_mul_of_nonneg_right (hεl _ (linkLayer_le _ _ _ _))
      (pow_nonneg (levelSpacing_nonneg L _) 3)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_nonneg L _)
        (levelSpacing_anti hL hlayer) 3) hc)
  have h3 : c * levelSpacing L (Multiscale.layer k Ω l.site) ^ 3 =
      c / Multiscale.layerScale L k Ω l.site ^ 3 := by
    unfold levelSpacing Multiscale.layerScale
    rw [inv_pow, div_eq_mul_inv]
  exact (h1.trans h2).trans_eq h3

end LayerScale

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]
/-- **The background of the next depth and its one-level loss** (T. Bałaban, CMP 102 (1985)
277–309, (12)–(14), p. 280: the configuration realizing the prepared data of the previous depth
realizes the data of the next depth and lies in `𝔘_k({Ω_j}, C₁ B₃ e)`; the factor `L³` of one level
comes from the thresholds `ε₀ L^{-2j}` and `ε₀ L^{-3j}` of (2) when the deepest layer changes). For
a domain sequence, `r < K`, constants `0 ≤ B₃`, `0 ≤ C`, `0 ≤ ε₁`, data `Ψ`, `Ψ'` of the domains
truncated after `r` and `r + 1` steps such that every field with the data `Ψ` has the data `Ψ'` (a
step of a prepared data tower), and a field `U₀` of `𝔘_r({Ω_j}, B₃ C ε₁)` on `Ω₀` with the data `Ψ`:
for `(e, C₁) = (C ε₁, L³)` (an intermediate depth) and for `(e, C₁) = (ε₁, C L³)` (the last
depth, at the original `ε₁`), `U₀` lies in `𝔘_{r+1}({Ω_j}, C₁ B₃ e)` on `Ω₀` and has the data `Ψ'`.
The preparation loss `C` enters once, through the class of the previous depth; no factor is
multiplied at every depth. -/
theorem mem_domainRegularSet_succ_of_prepared {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω) {r : ℕ}
    (hr : r < K) {B₃ C ε₁ : ℝ} (hB₃ : 0 ≤ B₃) (hC : 0 ≤ C) (hε₁ : 0 ≤ ε₁)
    {Ψ : MixedField ι n L N K (truncatedDomains Ω r)}
    {Ψ' : MixedField ι n L N K (truncatedDomains Ω (r + 1))}
    (hfib : ∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω r) U = Ψ →
      mixedData (truncatedDomains Ω (r + 1)) U = Ψ')
    {U₀ : LevelField ι n L N K}
    (hU₀ : U₀ ∈ ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ B₃ * (C * ε₁))
      (fun _ ↦ B₃ * (C * ε₁)) Ω r (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage
        toUnitaryLevelField))
    (hd : mixedData (truncatedDomains Ω r) U₀ = Ψ) :
    ∀ e C₁ : ℝ, e = C * ε₁ ∧ C₁ = (L : ℝ) ^ 3 ∨ e = ε₁ ∧ C₁ = C * (L : ℝ) ^ 3 →
      U₀ ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ C₁ * (B₃ * e))
        (fun _ ↦ C₁ * (B₃ * e)) Ω (r + 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage
          toUnitaryLevelField) ∧
      mixedData (truncatedDomains Ω (r + 1)) U₀ = Ψ' := by
  have h := Set.preimage_mono (domainRegularSet_const_subset_succ NeZero.one_le
    (mul_nonneg hB₃ (mul_nonneg hC hε₁)) (hΩ.antitone r hr) _) hU₀
  rintro e C₁ (⟨rfl, rfl⟩ | ⟨he, hC₁⟩)
  · exact ⟨h, hfib U₀ hd⟩
  · rw [he, hC₁]
    have hc : (fun _ : ℕ ↦ (L : ℝ) ^ 3 * (B₃ * (C * ε₁))) =
        fun _ ↦ C * (L : ℝ) ^ 3 * (B₃ * ε₁) := funext fun _ ↦ by ring
    rw [hc] at h
    exact ⟨h, hfib U₀ hd⟩

/-- **The background of the next depth from the inductive hypothesis** (T. Bałaban, CMP 102 (1985)
277–309, (12)–(14), p. 280, with the preparation (11), p. 279, replaced by the prepared tower of the
fixed loss `C = 1 + 4 (1 + π) (2 (d + 1) L)²` of `exists_preparedTower`; (11) at the same `ε₁`
fails on some domain sequences, `not_forall_exists_mixedCurvatureSmall_preparation`). For a domain
sequence with the
separation `L (d + 4) ≤ ϱ`, `0 < ε₁`, `0 ≤ B₃`, `k < K` and data `Φ` of the domains truncated
after `k + 1` steps with (7) at `ε₁`: if the existence clause of Theorem 1 holds after `k` steps at
`C ε₁` (`hIH`, the inductive hypothesis: data after `k` steps with (7) at `C ε₁` have a minimal
configuration of the action on `Ω₀` in `𝔘_k({Ω_j}, B₃ C ε₁)`, the space (8)), then there are
prepared data `Φ'` after `k` steps with (7) at `C ε₁`, every field with the data `Φ'` having the
data `Φ`, and a minimal configuration `U₀` with the data `Φ'` (12) which lies in
`𝔘_{k+1}({Ω_j}, C L³ B₃ ε₁)` and has the data `Φ` (13): the background (14) at `C₁ = C L³` and the
original `ε₁` (`mem_domainRegularSet_succ_of_prepared`). -/
theorem exists_background_mem_domainRegularSet_succ {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₃ : 0 ≤ B₃)
    {k : ℕ} (hk : k < K) (Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ)
    (hIH : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k)
        ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U) :
    ∃ (Φ' : MixedField ι n L N K (truncatedDomains Ω k)) (U₀ : LevelField ι n L N K),
      MixedCurvatureSmall (truncatedDomains Ω k)
        ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' ∧
      (∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω k) U = Φ' →
        mixedData (truncatedDomains Ω (k + 1)) U = Φ) ∧
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U₀ ∧
      U₀ ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 * (B₃ * ε₁))
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 * (B₃ * ε₁)) Ω (k + 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) ∧
      mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ := by
  obtain ⟨Ψ, hΨk, hΨ, hfib⟩ := exists_preparedTower hΩ hϱ (k + 1) hk Φ hΦ
  obtain ⟨U₀, hU₀⟩ := hIH (Ψ k) (hΨ k (Nat.le_succ k))
  have hU₀' := hU₀
  unfold IsDomainMinimiser at hU₀'
  have hmem := hU₀'.1
  rw [domainRegularSet_truncatedDomains_self] at hmem
  have hC : (0 : ℝ) ≤ 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by
    positivity
  obtain ⟨h1, h2⟩ := mem_domainRegularSet_succ_of_prepared hΩ hk hB₃ hC hε₁.le
    (hfib k (Nat.lt_succ_self k)) hmem hU₀'.2.1 ε₁ _ (Or.inr ⟨rfl, rfl⟩)
  exact ⟨Ψ k, U₀, hΨ k (Nat.le_succ k),
    fun U hU ↦ (hfib k (Nat.lt_succ_self k) U hU).trans hΨk, hU₀, h1, h2.trans hΨk⟩

/-- **Theorem 1 at the depth `0` as a minimiser on the truncated domains** (T. Bałaban, CMP 102
(1985) 277–309, Theorem 1, p. 279, at `k = 0`, `exists_minimalOrbit_and_unique_criticalOrbit_zero`):
for `0 < e`, `1 ≤ B₃` and `2 (|ι| - 1) ≤ B₃`, data after `0` steps with (7) at `e` have a minimal
configuration of the action on `Ω₀` in `𝔘_0({Ω_j}, B₃ e)` (the space (8)) with these data: the
inductive hypothesis of (12) for `k = 1`. -/
theorem exists_isDomainMinimiser_zero {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {e B₃ : ℝ}
    (he : 0 < e) (hB₁ : 1 ≤ B₃) (hB : 2 * ((Fintype.card ι : ℝ) - 1) ≤ B₃)
    (Φ : MixedField ι n L N K (truncatedDomains Ω 0))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω 0) e Φ) :
    ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ B₃ * e) (fun _ ↦ B₃ * e) (truncatedDomains Ω 0) 0
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U := by
  obtain ⟨U, hU, -⟩ := exists_minimalOrbit_and_unique_criticalOrbit_zero he hB₁ hB Φ hΦ
  refine ⟨U, ?_⟩
  unfold IsDomainMinimiser
  rw [truncatedDomains_of_le (Nat.zero_le _)]
  exact hU

/-- **The background of the depth one** (T. Bałaban, CMP 102 (1985) 277–309, (12)–(14), p. 280, for
`k = 1`): `exists_background_mem_domainRegularSet_succ` after `0` steps with its inductive
hypothesis proved (`exists_isDomainMinimiser_zero`), for every `B₃` with `1 ≤ B₃` and
`2 (|ι| - 1) ≤ B₃`. For a domain sequence with the separation `L (d + 4) ≤ ϱ`, `0 < K`, `0 < ε₁`
and data `Φ` after one step with (7) at `ε₁`, there are prepared data `Φ'` after `0` steps with (7)
at `C ε₁` (`C = 1 + 4 (1 + π) (2 (d + 1) L)²`), every field with the data `Φ'` having the data `Φ`,
and a minimal configuration `U₀` of the action on `Ω₀` in `𝔘_0({Ω_j}, B₃ C ε₁)` with the data `Φ'`
which lies in `𝔘_1({Ω_j}, C L³ B₃ ε₁)` and has the data `Φ`. -/
theorem exists_background_mem_domainRegularSet_one {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) (hK : 0 < K) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁)
    (hB₁ : 1 ≤ B₃) (hB : 2 * ((Fintype.card ι : ℝ) - 1) ≤ B₃)
    (Φ : MixedField ι n L N K (truncatedDomains Ω 1))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω 1) ε₁ Φ) :
    ∃ (Φ' : MixedField ι n L N K (truncatedDomains Ω 0)) (U₀ : LevelField ι n L N K),
      MixedCurvatureSmall (truncatedDomains Ω 0)
        ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' ∧
      (∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω 0) U = Φ' →
        mixedData (truncatedDomains Ω 1) U = Φ) ∧
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          ε₁))
        (truncatedDomains Ω 0) 0 (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U₀ ∧
      U₀ ∈ ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 * (B₃ * ε₁))
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 * (B₃ * ε₁)) Ω 1
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) ∧
      mixedData (truncatedDomains Ω 1) U₀ = Φ := by
  have hC : (0 : ℝ) < 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by
    positivity
  exact exists_background_mem_domainRegularSet_succ hΩ hϱ hε₁ (by linarith) hK Φ hΦ
    fun Φ' hΦ' ↦ exists_isDomainMinimiser_zero (mul_pos hC hε₁) hB₁ hB Φ' hΦ'

open Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint in
/-- **A curved joint witness of `exists_background_mem_domainRegularSet_succ` after `0` steps**
(T. Bałaban, CMP 102 (1985) 277–309, (12)–(14), p. 280, for `k = 1`). Exercises: (iii)
non-degeneracy. On the torus `(ℤ/4)^2` (`L = N = 2`, `K = 1`, the domains the whole torus,
`M = 1`, `ϱ = 12 = L (d + 4)`), at `ε₁ = 1` and `B₃ = 2`, for the data `Φ` after one step of the
`SU(2)` field of the coarse torus `(ℤ/2)^2` equal to `exp (i diag(1/2, -1/2))` on the link
`⟨0, e₀⟩` and to `1` elsewhere: the premises of the theorem (the domain sequence, the separation,
`0 < ε₁`, `0 ≤ B₃`, `0 < K`, (7) at `ε₁` for `Φ`, and the inductive hypothesis after `0` steps,
here Theorem 1 at the depth `0`) hold together, and the mixed holonomy of `Φ` on the plaquette
`⟨0, e₀, e₁⟩` of the coarse level is not `1` (curved data). -/
theorem exists_background_mem_domainRegularSet_succ_curved_witness :
    ∃ (ϱ ε₁ B₃ : ℝ)
      (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 1)),
      IsDomainSequence 2 2 1 1 ϱ
        (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) ∧
      ((2 : ℕ) : ℝ) * (Fintype.card (Fin 2) + 4) ≤ ϱ ∧ 0 < ε₁ ∧ 0 ≤ B₃ ∧
      MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 1) ε₁ Φ ∧
      (∀ Φ' : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0),
        MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 0)
          ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁)
          Φ' →
        ∃ U, IsDomainMinimiser
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1)
          (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁))
          (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁))
          (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
          ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
            Set (Fin 2 → ZMod (towerSize 2 2 1))) Φ' U) ∧
      mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) 1) Φ 0
        ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  have hN : 2 ≤ towerSize 2 2 0 := by decide
  have ht : 0 < |(1 / 2 : ℝ)| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  have htπ : |(1 / 2 : ℝ)| < Real.pi := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.pi_gt_three]
  have ht1 : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  obtain ⟨V, hVdef⟩ : ∃ V : LevelField (Fin 2) (Fin 2) 2 2 0,
      V = Pi.mulSingle ⟨0, 0⟩ (expI (diagonalSub (0 : Fin 2) 1 (1 / 2))) := ⟨_, rfl⟩
  have hV : plaquetteHolonomy (Pi.single · 1) V ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
    rw [hVdef, plaquetteHolonomy_mulSingle_base (Pi.single · 1) Fin.zero_lt_one
      (pi_single_ne_zero hN 1)]
    exact expI_diagonalSub_ne_one (by decide) ht htπ
  have hΦ : MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 1) 1
      (levelMixedField (K := 1) 2 2 0 V) :=
    (mixedCurvatureSmall_levelMixedField_iff (K := 1) (Nat.zero_le 1) 1 V).2 fun p ↦ by
      rw [hVdef]
      exact (norm_plaquetteHolonomy_single_diagonalSub_sub_one_le hN 0 1 0 (1 / 2) p).trans_lt ht1
  have hΦc : mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) 1)
      (levelMixedField (K := 1) 2 2 0 V) 0 ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 :=
    fun hc ↦ hV ((mixedHolonomy_levelMixedField (K := 1) (Nat.zero_le 1) V
      ⟨0, 0, 1, Fin.zero_lt_one⟩).symm.trans hc)
  have hC : (0 : ℝ) < 1 + 4 * (1 + Real.pi) *
      ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 := by
    positivity
  exact ⟨12, 1, 2, levelMixedField (K := 1) 2 2 0 V, isDomainSequence_univ 1 1 12, by norm_num,
    one_pos, by norm_num, hΦ,
    fun Φ' hΦ' ↦ exists_isDomainMinimiser_zero (mul_pos hC one_pos) (by norm_num) (by norm_num)
      Φ' hΦ', hΦc⟩


omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The scales of a sequence truncated after `k ≤ K` steps** are those of the layers after `k`
steps: `ℓ(x) = L^{j(x)}` at the layer count `K` of the truncated domains is `L^{j(x)}` at the
layer count `k` of the domains (`layer_truncatedDomains`, `layer_truncatedDomains_self`). -/
theorem layerScale_truncatedDomains {k : ℕ} (hk : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layerScale L K (truncatedDomains Ω k) x = Multiscale.layerScale L k Ω x := by
  unfold Multiscale.layerScale
  rw [layer_truncatedDomains hk, layer_truncatedDomains_self]

omit [NeZero L] in
/-- Read plaquette, divergence and projected-current bounds from the per-observation
consequence on the full torus. The amplitude includes any cost of restricting cube gauges.
The scales in the conclusions are taken at the observation base sites. -/
theorem localBackgroundBounds_of_localGauge {A : Type*} [CStarAlgebra A] {m k : ℕ} (hL : 0 < L)
    {Ω : ℕ → Finset (ι → ZMod m)} {a β : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (hlink : a + 86 * Fintype.card ι * a ^ 2 < β) (hplaq : 2 * a + 8 * a ^ 2 < β)
    {W : LatticeLink (ι → ZMod m) ι → unitary A}
    (hW : W ∈ localGaugeRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) L a Ω k Set.univ)
    (proj : A →L[ℂ] A) {C : ℝ} (hC : ‖proj‖ ≤ C) (hC₀ : 0 < C) :
    (∀ p : LatticePlaquette (ι → ZMod m) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        β / Multiscale.layerScale L k Ω p.site ^ 2) ∧
    (∀ l : LatticeLink (ι → ZMod m) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ β / Multiscale.layerScale L k Ω l.site ^ 3) ∧
    ∀ l : LatticeLink (ι → ZMod m) ι,
      ‖current (Pi.single · 1) proj 1 W l‖ ≤
        C * (β * (1 + Fintype.card ι * β)) / Multiscale.layerScale L k Ω l.site ^ 3 := by
  have hβ : 0 ≤ β := by nlinarith
  have hD := localGaugeRegularSet_subset_domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod m))
    hL ha hlink hplaq hW
  have : NeZero L := ⟨hL.ne'⟩
  have hJ := domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) hβ proj hC hC₀ hD
  have hJ₀ : 0 ≤ C * (β * (1 + Fintype.card ι * β)) :=
    mul_nonneg hC₀.le (mul_nonneg hβ (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hβ)))
  exact ⟨fun p ↦ norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (Nat.succ_le_of_lt hL) hβ (fun _ _ ↦ le_rfl) hD p,
    fun l ↦ norm_le_div_layerScale_pow_three_of_mem_domainRegularSet (Nat.succ_le_of_lt hL) hβ
      (fun _ _ ↦ le_rfl) hD l,
    fun l ↦ norm_le_div_layerScale_pow_three_of_mem_domainRegularSet (Nat.succ_le_of_lt hL) hJ₀
      (fun _ _ ↦ le_rfl) hJ l⟩

/-- **Joint witness of `localBackgroundBounds_of_localGauge`**: its premises hold together at the
flat field (`a = 0`, `β = 1`, `π = id`, `C = 1`) on every torus and for all domains. Exercises:
(i) premise satisfiability only. -/
theorem localBackgroundBounds_of_localGauge_witness {A : Type*} [CStarAlgebra A] {m k : ℕ}
    (Ω : ℕ → Finset (ι → ZMod m)) :
    0 < L ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) + 86 * Fintype.card ι * 0 ^ 2 < 1 ∧
      2 * (0 : ℝ) + 8 * 0 ^ 2 < 1 ∧
      (1 : LatticeLink (ι → ZMod m) ι → unitary A) ∈
        localGaugeRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod m)) L 0 Ω k Set.univ ∧
      ‖ContinuousLinearMap.id ℂ A‖ ≤ 1 ∧ (0 : ℝ) < 1 :=
  ⟨NeZero.pos L, le_rfl, zero_le_one, by norm_num, by norm_num,
    one_mem_localGaugeRegularSet _ L le_rfl Ω k Set.univ, ContinuousLinearMap.norm_id_le,
    zero_lt_one⟩

/-- Transport a per-observation consequence at the prepared minimum. Here `hReg`
already supplies the observation-layer estimates, including any spatial restriction cost.
For the induction with a shared representative over each indexed cube, see
`exists_cubeGauge_background_bounds_of_pointwiseRegularity`. -/
theorem exists_localGauge_background_bounds_of_pointwiseRegularity {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₃ : 0 ≤ B₃)
    {k : ℕ} (hk : k < K) (Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ)
    (hIH : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U)
    {a : ℝ} (ha : 0 ≤ a)
    (hReg : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∀ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U →
      toUnitaryLevelField U ∈ localGaugeRegularSet (A := Matrix n n ℂ) (Pi.single · 1) L a Ω k
        (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    ∃ (Φ' : MixedField ι n L N K (truncatedDomains Ω k)) (U₀ : LevelField ι n L N K),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' ∧
      (∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω k) U = Φ' →
        mixedData (truncatedDomains Ω (k + 1)) U = Φ) ∧
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U₀ ∧
      U₀ ∈ ((domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single ·
          1) 1) L
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^
            3 * (B₃ * ε₁))
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^
            3 * (B₃ * ε₁)) Ω (k + 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage
            toUnitaryLevelField) ∧
      mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ ∧
      toUnitaryLevelField U₀ ∈ localGaugeRegularSet (A := Matrix n n ℂ) (Pi.single · 1) L
        ((L : ℝ) ^ 3 * a) Ω (k + 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
  obtain ⟨Φ', U₀, h1, h2, h3, h4, h5⟩ :=
    exists_background_mem_domainRegularSet_succ hΩ hϱ hε₁ hB₃ hk Φ hΦ hIH
  exact ⟨Φ', U₀, h1, h2, h3, h4, h5, localGaugeRegularSet_subset_succ (Pi.single · 1)
    NeZero.one_le ha (hΩ.antitone k hk) _ (hReg Φ' h1 U₀ h3)⟩

/-- **The background bounds that the next step reads, at the actual background** (T. Bałaban,
CMP 102 (1985) 277, (12)–(14), p. 280, and (2), p. 278; CMP 109 (1987) 249, (1.8) for the
current). REDUCTION on `hIH` only (the existence clause of Theorem 1 after `k` steps at `C ε₁`,
as in `exists_background_mem_domainRegularSet_succ`); no regularity of the previous depth
beyond the class (8) is used. On the torus-rooted domains (`Ω₀` the whole torus), the background
`U₀` of `exists_background_mem_domainRegularSet_succ` (a minimal configuration of the previous
depth with prepared data and the data `Φ` after `k + 1` steps) has, with `α = C L³ B₃ ε₁`
(`C = 1 + 4 (1 + π) (2 (d + 1) L)²`, depending on `d` and `L` only) and the scales
`ℓ(x) = L^{j(x)}` of the layers after `k + 1` steps: `‖U₀(∂p) - 1‖ ≤ α ℓ(p)⁻²` on every plaquette
(stated at the truncated sequence `truncatedDomains Ω (k + 1)` and the layer count `K`, whose
scales are these, `layerScale_truncatedDomains`), `‖D⋆ ∂U₀(l)‖ ≤ α ℓ(l)⁻³` and
`‖π J(U₀)(l)‖ ≤ C' α (1 + d α) ℓ(l)⁻³` on every link, for every `C' ≥ ‖π‖`, `C' > 0`. The
constants do not depend on `N`, `K`, `k` or the domains. Joint witness:
`exists_background_layerScale_bounds_succ_curved_witness`. -/
theorem exists_background_layerScale_bounds_succ {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₃ : 0 ≤ B₃)
    {k : ℕ} (hk : k < K) (Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ)
    (hIH : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U)
    (hΩ0 : Ω 0 = Finset.univ) (proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) {C' : ℝ}
    (hC : ‖proj‖ ≤ C') (hC₀ : 0 < C') :
    ∃ (Φ' : MixedField ι n L N K (truncatedDomains Ω k)) (U₀ : LevelField ι n L N K),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' ∧
      (∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω k) U = Φ' →
        mixedData (truncatedDomains Ω (k + 1)) U = Φ) ∧
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U₀ ∧
      mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U₀) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^ 3 * (B₃
              * ε₁) / Multiscale.layerScale L K (truncatedDomains Ω (k + 1)) p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (toUnitaryLevelField U₀) l‖ ≤
          (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^ 3 * (B₃
              * ε₁) / Multiscale.layerScale L (k + 1) Ω l.site ^ 3) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (Pi.single · 1) proj 1 (toUnitaryLevelField U₀) l‖ ≤
          C' * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^ 3
              * (B₃ * ε₁) * (1 + Fintype.card ι * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
              1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^ 3 * (B₃ * ε₁)))) /
            Multiscale.layerScale L (k + 1) Ω l.site ^ 3 := by
  obtain ⟨Φ', U₀, h1, h2, h3, h4, h5⟩ :=
    exists_background_mem_domainRegularSet_succ hΩ hϱ hε₁ hB₃ hk Φ hΦ hIH
  have hU : toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (A :=
      Matrix n n ℂ) (Pi.single · 1) 1) L
      (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^ 3
          * (B₃ * ε₁))
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^
            3 * (B₃ * ε₁)) Ω (k + 1) Set.univ := by
    have h4' := h4
    rw [hΩ0, Finset.coe_univ] at h4'
    exact h4'
  have hCp : (0 : ℝ) ≤ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) := by
      positivity
  have hα : (0 : ℝ) ≤ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L :
      ℝ) ^ 3 * (B₃ * ε₁) :=
    mul_nonneg (mul_nonneg hCp (pow_nonneg (Nat.cast_nonneg L) 3)) (mul_nonneg hB₃ hε₁.le)
  have hJ := domainRegularSet_plaquetteDivergence_subset_current (Pi.single · 1) hα proj hC hC₀ hU
  have hJ₀ : 0 ≤ C' * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L :
      ℝ) ^ 3 * (B₃ * ε₁) * (1 + Fintype.card ι * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
      1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^ 3 * (B₃ * ε₁)))) :=
    mul_nonneg hC₀.le (mul_nonneg hα (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hα)))
  refine ⟨Φ', U₀, h1, h2, h3, h5, fun p ↦ ?_,
    fun l ↦ norm_le_div_layerScale_pow_three_of_mem_domainRegularSet NeZero.one_le hα
      (fun _ _ ↦ le_rfl) hU l,
    fun l ↦ norm_le_div_layerScale_pow_three_of_mem_domainRegularSet NeZero.one_le hJ₀
      (fun _ _ ↦ le_rfl) hJ l⟩
  rw [layerScale_truncatedDomains (Nat.succ_le_of_lt hk)]
  exact norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le hα
    (fun _ _ ↦ le_rfl) hU p

/-- **A curved joint witness of `exists_background_layerScale_bounds_succ` after `0` steps**
(T. Bałaban, CMP 102 (1985) 277, (12)–(14), p. 280, for `k = 1`). Exercises: (iii)
non-degeneracy. At the data of `exists_background_mem_domainRegularSet_succ_curved_witness` (the
torus `(ℤ/4)^2`, `L = N = 2`, `K = 1`, the domains the whole torus, `ε₁ = 1`, `B₃ = 2`, the data of
an `SU(2)` field with one link `exp (i diag(1/2, -1/2))`): the premises of the theorem hold
together (those of `exists_background_mem_domainRegularSet_succ`, `Ω₀` the whole torus, and
`π = id` with `C' = 1`), and the mixed holonomy of the data on the plaquette `⟨0, e₀, e₁⟩` of the
coarse level is not `1` (curved data). -/
theorem exists_background_layerScale_bounds_succ_curved_witness :
    ∃ (ϱ ε₁ B₃ : ℝ)
      (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 1)),
      IsDomainSequence 2 2 1 1 ϱ
        (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) ∧
      ((2 : ℕ) : ℝ) * (Fintype.card (Fin 2) + 4) ≤ ϱ ∧ 0 < ε₁ ∧ 0 ≤ B₃ ∧
      MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 1) ε₁ Φ ∧
      (∀ Φ' : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0),
        MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 0)
          ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁)
          Φ' →
        ∃ U, IsDomainMinimiser
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1)
          (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁))
          (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁))
          (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
          ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
            Set (Fin 2 → ZMod (towerSize 2 2 1))) Φ' U) ∧
      (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) 0 = Finset.univ ∧
      ‖ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 ∧ (0 : ℝ) < 1 ∧
      mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) 1) Φ 0
        ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  obtain ⟨ϱ, ε₁, B₃, Φ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_background_mem_domainRegularSet_succ_curved_witness
  exact ⟨ϱ, ε₁, B₃, Φ, h1, h2, h3, h4, h5, h6, rfl, ContinuousLinearMap.norm_id_le, zero_lt_one,
    h7⟩
end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mem_domainRegularSet_succ_of_prepared'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_domainRegularSet_succ_of_prepared

/-- info:
'LatticeGauge.mul_inv_pow_linkLayer_le_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mul_inv_pow_linkLayer_le_succ

/-- info:
'LatticeGauge.LargeField.exists_background_mem_domainRegularSet_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_mem_domainRegularSet_succ

/-- info:
'LatticeGauge.LargeField.exists_isDomainMinimiser_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_isDomainMinimiser_zero

/-- info:
'LatticeGauge.LargeField.exists_background_mem_domainRegularSet_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_mem_domainRegularSet_one

/-- info:
'LatticeGauge.LargeField.exists_background_mem_domainRegularSet_succ_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_mem_domainRegularSet_succ_curved_witness

/-- info:
'LatticeGauge.mul_levelSpacing_pow_le_of_le_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mul_levelSpacing_pow_le_of_le_succ

/-- info:
'LatticeGauge.localGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.localGaugeRegularSet

/-- info:
'LatticeGauge.localGaugeRegularSet_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.localGaugeRegularSet_mono

/-- info:
'LatticeGauge.one_mem_localGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.one_mem_localGaugeRegularSet

/-- info:
'LatticeGauge.localGaugeRegularSet_subset_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.localGaugeRegularSet_subset_succ

/-- info:
'LatticeGauge.localGaugeRegularSet_subset_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.localGaugeRegularSet_subset_domainRegularSet

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet

/-- info:
'LatticeGauge.norm_le_div_layerScale_pow_three_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_le_div_layerScale_pow_three_of_mem_domainRegularSet

/-- info:
'LatticeGauge.LargeField.layerScale_truncatedDomains'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.layerScale_truncatedDomains

/-- info:
'LatticeGauge.LargeField.localBackgroundBounds_of_localGauge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.localBackgroundBounds_of_localGauge

/-- info:
'LatticeGauge.LargeField.localBackgroundBounds_of_localGauge_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.localBackgroundBounds_of_localGauge_witness

/-- info:
'LatticeGauge.LargeField.exists_localGauge_background_bounds_of_pointwiseRegularity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_localGauge_background_bounds_of_pointwiseRegularity

/-- info:
'LatticeGauge.LargeField.exists_background_layerScale_bounds_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_layerScale_bounds_succ

/-- info:
'LatticeGauge.LargeField.exists_background_layerScale_bounds_succ_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_layerScale_bounds_succ_curved_witness

namespace LatticeGauge

section GaugeCubes

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {T : ℕ} [NeZero T]
  {L B m r k j : ℕ} {Ω : ℕ → Finset (ι → ZMod T)} {c : ι → ZMod T}
  {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {a : ℝ}

local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod T))
local notation "boxAt(" z ", " R ")" => torusBox (z - (fun _ : ι ↦ ((R : ℕ) : ZMod _))) (2 * R)

/-- An indexed cube with a concentric neighbourhood (CMP 102, p. 279). In blocks of side
`B L^j` its half-side is `m` and the padding on each face is `r`. Take `B = R₁ M₁`, `r = 2`,
`M = m B` there. The lowest layer of the enlarged cube determines the index, even if the
inner cube misses that layer. Zero padding gives the two-layer test of CMP 99, p. 396. -/
def IsGaugeCube (L B m r : ℕ) (Ω : ℕ → Finset (ι → ZMod T)) (k j : ℕ) (c : ι → ZMod T) :
    Prop :=
  j ≤ k ∧ (∀ μ, B * L ^ j ∣ (c μ).val) ∧
    (∀ x ∈ boxAt(c, (m + r) * (B * L ^ j)), x ∈ Ω 0 ∧
      j ≤ Multiscale.layer k Ω x ∧ Multiscale.layer k Ω x ≤ j + 1) ∧
    ∃ x ∈ boxAt(c, (m + r) * (B * L ^ j)), Multiscale.layer k Ω x = j

/-- Two indices for the same neighbourhood must coincide. -/
theorem IsGaugeCube.index_unique (h : IsGaugeCube L B m r Ω k j c)
    {m' r' j' : ℕ} {c' : ι → ZMod T} (h' : IsGaugeCube L B m' r' Ω k j' c')
    (he : boxAt(c, (m + r) * (B * L ^ j)) = boxAt(c', (m' + r') * (B * L ^ j'))) :
    j = j' := by
  obtain ⟨x, hx, ex⟩ := h.2.2.2
  obtain ⟨y, hy, ey⟩ := h'.2.2.2
  rw [he] at hx
  rw [← he] at hy
  exact le_antisymm ((h.2.2.1 y hy).2.1.trans_eq ey) ((h'.2.2.1 x hx).2.1.trans_eq ex)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The three pointwise estimates of CMP 99 (3.35)–(3.36) on each indexed cube.
As in `HasCubeGauge`, one subgroup gauge represents all links meeting the cube and one
Lie-algebra potential supplies every gradient cell. The gauge is extended to the torus,
so in particular it is defined throughout the neighbourhood. In bare units `Y = η A`,
`a = c M e`, the three weights are `L⁻ʲ`, `L⁻²ʲ`, `L⁻³ʲ` at the index of the cube. -/
def cubeGaugeRegularSet (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (L B m r : ℕ) (a : ℝ) (Ω : ℕ → Finset (ι → ZMod T)) (k : ℕ) :
    Set (LatticeLink (ι → ZMod T) ι → unitary A) :=
  {U | ∀ j c, IsGaugeCube L B m r Ω k j c →
    let S : Set (ι → ZMod T) := ↑(boxAt(c, m * (B * L ^ j)))
    ∃ (u : (ι → ZMod T) → unitary A) (Y : LatticeLink (ι → ZMod T) ι → selfAdjoint A),
      (∀ x, u x ∈ G) ∧
      (∀ l : LatticeLink (ι → ZMod T) ι, l.Meets δ S →
        gaugeTransform LatticeLink.site (LatticeLink.target δ) u U l = twistField 1 Y l ∧
        Complex.I • (Y l : A) ∈ Unitary.lieAlgebra G hG ∧
        ‖(Y l : A)‖ ≤ a * levelSpacing L j ∧
        ‖curlAdjointCurl δ (1 : LatticeLink (ι → ZMod T) ι → unitary A) 1
          (fun b ↦ (Y b : A)) l‖ ≤ a * levelSpacing L j ^ 3) ∧
      ∀ l ν, GradCellOn δ S l ν →
        ‖latticeGrad δ 1 (fun b ↦ (Y b : A)) ν l‖ ≤ a * levelSpacing L j ^ 2}

/-- Exact change of an order-`d` bound from cube index `j` to observation index `q`. -/
theorem mul_levelSpacing_pow_index_gap [NeZero L] {q : ℕ} (hj : j ≤ q) (a : ℝ) (d : ℕ) :
    a * levelSpacing L j ^ d =
      (L : ℝ) ^ ((q - j) * d) * a * levelSpacing L q ^ d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, levelSpacing, levelSpacing, pow_add, pow_mul]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [mul_inv, mul_pow, inv_pow, inv_pow]
  field_simp

/-- Uniform enlargement of the amplitude preserves the very same cube representatives. -/
theorem cubeGaugeRegularSet_mono {a' : ℝ} (h : a ≤ a') :
    cubeGaugeRegularSet G hG L B m r a Ω k ⊆ cubeGaugeRegularSet G hG L B m r a' Ω k := by
  intro U hU j c hbox
  obtain ⟨u, Y, hu, hY, hg⟩ := hU j c hbox
  refine ⟨u, Y, hu, fun l hl ↦ ?_, fun l ν hl ↦ (hg l ν hl).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩
  obtain ⟨he, ht, hv, hc⟩ := hY l hl
  exact ⟨he, ht, hv.trans (mul_le_mul_of_nonneg_right h (levelSpacing_nonneg _ _)),
    hc.trans (mul_le_mul_of_nonneg_right h (pow_nonneg (levelSpacing_nonneg _ _) _))⟩

/-- A deepest cube has the same core at the preceding depth after counting its blocks
in the finer grid. The old collar lies inside the new one. -/
theorem IsGaugeCube.pred_of_top [NeZero L] (hΩ : Ω (k + 1) ⊆ Ω k)
    (hc : IsGaugeCube L B m r Ω (k + 1) (k + 1) c) :
    IsGaugeCube L B (m * L) r Ω k k c := by
  obtain ⟨-, hal, hbox, x, hx, -⟩ := hc
  have hL : 1 ≤ L := NeZero.one_le
  have hrad : (m * L + r) * (B * L ^ k) ≤ (m + r) * (B * L ^ (k + 1)) := by
    calc (m * L + r) * (B * L ^ k) ≤ (m * L + r * L) * (B * L ^ k) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right r hL) _)
      _ = (m + r) * (B * L ^ (k + 1)) := by rw [pow_succ]; ring
  have hsub (y) (hy : y ∈ boxAt(c, (m * L + r) * (B * L ^ k))) :
      y ∈ boxAt(c, (m + r) * (B * L ^ (k + 1))) := by
    by_contra hn
    have hd := sub_lt_dist_of_notMem_torusBox hrad hn hy
    simp at hd
  have htop : ∀ y ∈ boxAt(c, (m * L + r) * (B * L ^ k)),
      y ∈ Ω 0 ∧ Multiscale.layer k Ω y = k := by
    intro y hy
    obtain ⟨h0, h1, -⟩ := hbox y (hsub y hy)
    refine ⟨h0, ?_⟩
    have := Multiscale.layer_le k Ω y
    rcases layer_succ_eq_or hΩ y with h | ⟨h, h'⟩ <;> omega
  refine ⟨le_rfl, fun μ ↦ ?_,
    fun y hy ↦ ⟨(htop y hy).1, by rw [(htop y hy).2]; omega⟩, c, ?_⟩
  · exact dvd_trans (Nat.mul_dvd_mul_left B (pow_dvd_pow L (Nat.le_succ k))) (hal μ)
  · have hmem : c ∈ boxAt(c, (m * L + r) * (B * L ^ k)) := by
      refine mem_torusBox_iff_val.mpr fun μ ↦ ?_
      have hx' := mem_torusBox_iff_val.mp hx μ
      have h : 0 < (m + r) * (B * L ^ (k + 1)) := by omega
      have h1 := Nat.pos_of_mul_pos_right h
      have h2 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h)
      have h3 : 0 < m * L + r := by have := Nat.le_mul_of_pos_right m hL; omega
      have hpos := Nat.mul_pos h3 (Nat.mul_pos h2 (pow_pos hL k))
      rw [Pi.sub_apply, sub_sub_cancel, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    exact ⟨hmem, (htop c hmem).2⟩

/-- One step at fixed block radius `m` needs the old radii `m` and `m L`. At the new deepest
layer the latter gives exactly the desired inner box, with a smaller old collar. At all
other indices the old neighbourhood is unchanged. The amplitude here already covers both
sizes. Only the change in the powers of the spacing costs `L³`. -/
theorem cubeGaugeRegularSet_subset_succ [NeZero L] (hΩ : Ω (k + 1) ⊆ Ω k) (ha : 0 ≤ a) :
    cubeGaugeRegularSet G hG L B m r a Ω k ∩ cubeGaugeRegularSet G hG L B (m * L) r a Ω k ⊆
      cubeGaugeRegularSet G hG L B m r ((L : ℝ) ^ 3 * a) Ω (k + 1) := by
  intro U hU j c hc
  have hL : 1 ≤ L := NeZero.one_le
  obtain ⟨i, t, hi, ht, he, hb⟩ : ∃ i t, j ≤ i + 1 ∧
      U ∈ cubeGaugeRegularSet G hG L B t r a Ω k ∧
      t * (B * L ^ i) = m * (B * L ^ j) ∧ IsGaugeCube L B t r Ω k i c := by
    obtain ⟨hj, hal, hbox, x, hx, hxj⟩ := hc
    by_cases hjk : j ≤ k
    · refine ⟨j, m, Nat.le_succ _, hU.1, rfl, hjk, hal, fun y hy ↦ ?_, x, hx, ?_⟩
      · obtain ⟨hy0, h1, h2⟩ := hbox y hy
        refine ⟨hy0, ?_⟩
        rcases layer_succ_eq_or hΩ y with h | ⟨h, h'⟩ <;> omega
      · rcases layer_succ_eq_or hΩ x with h | ⟨h, h'⟩ <;> omega
    · have hje : j = k + 1 := by omega
      subst hje
      exact ⟨k, m * L, le_rfl, hU.2, by rw [pow_succ]; ring,
        IsGaugeCube.pred_of_top hΩ ⟨hj, hal, hbox, x, hx, hxj⟩⟩
  obtain ⟨u, Y, hu, hY, hg⟩ := ht i c hb
  rw [he] at hY hg
  have hscale := fun {m : ℕ} ↦ mul_levelSpacing_pow_le_of_le_succ hL ha hi (m := m)
  have h1 := hscale (m := 1) (by decide)
  rw [pow_one, pow_one] at h1
  refine ⟨u, Y, hu, fun l hl ↦ ?_, fun l ν hl ↦ (hg l ν hl).trans (hscale (by decide))⟩
  obtain ⟨h, hLie, hv, hd⟩ := hY l hl
  exact ⟨h, hLie, hv.trans h1, hd.trans (hscale le_rfl)⟩

end GaugeCubes

end LatticeGauge

/-- info:
'LatticeGauge.IsGaugeCube'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsGaugeCube

/-- info:
'LatticeGauge.IsGaugeCube.index_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsGaugeCube.index_unique

/-- info:
'LatticeGauge.cubeGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet

/-- info:
'LatticeGauge.mul_levelSpacing_pow_index_gap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mul_levelSpacing_pow_index_gap

/-- info:
'LatticeGauge.cubeGaugeRegularSet_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_mono

/-- info:
'LatticeGauge.cubeGaugeRegularSet_subset_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_subset_succ

namespace LatticeGauge

section Policy

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K B m : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {a α : ℝ}

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))

/-- Projection to the carrier's (3.35) at the even side `2 m`, on a torus tiled by
blocks and large enough for that side. The unpadded box is itself tested for incidence.
The strict margin converts closed estimates to the open bounds of `HasCubeGaugeOn`.
The carrier potential at spacing `ξ` is `ξ⁻¹ Y` for the bare twist `Y`. -/
theorem isCubeClassBackground_of_mem_cubeGaugeRegularSet (hBN : B ∣ N) (hN : 2 * m * B ≤ N)
    (ha : a < ((2 * m : ℕ) : ℝ) * B * α) {U : LatticeLink 𝕋 ι → unitary A}
    (hU : U ∈ cubeGaugeRegularSet G hG L B m 0 a Ω K) :
    IsCubeClassBackground G hG L N K B (2 * m) Ω α U := by
  intro j hj x n _ _
  let P := B * L ^ j
  let R := m * P
  let c : 𝕋 := x + fun _ ↦ (R : ZMod (towerSize L N K))
  by_cases h : ∃ l, cubeClassPolicy L N K B (2 * m) Ω j x n l
  · obtain ⟨l, hn, hal, hlayers, hmeet, -⟩ := h
    have hP : P ∣ towerSize L N K := by
      rw [towerSize_eq, mul_comm]
      exact Nat.mul_dvd_mul hBN (pow_dvd_pow L hj)
    have hsize : n < towerSize L N K := by
      rw [towerSize_eq, mul_comm]
      change n + 1 ≤ N * L ^ K
      rw [hn, ← mul_assoc]
      exact Nat.mul_le_mul hN (Nat.pow_le_pow_right (NeZero.pos L) hj)
    have he : (↑(torusBox (c - fun _ ↦ (R : ZMod (towerSize L N K))) (2 * R)) : Set 𝕋) =
        latticeBox δ x n := by
      have hside : 2 * R = n + 1 := by unfold R P; rw [hn, mul_assoc]
      have hbase : c - (fun _ ↦ (R : ZMod (towerSize L N K))) = x := add_sub_cancel_right _ _
      rw [hbase, hside]
      ext y
      simp only [Finset.mem_coe, mem_torusBox_iff_val, LargeField.mem_latticeBox_iff_val hsize,
        Nat.lt_succ_iff]
    have hc : IsGaugeCube L B m 0 Ω K j c := by
      refine ⟨hj, fun μ ↦ ?_, ?_, ?_⟩
      · exact Multiscale.dvd_val_add hP (hal μ)
          (Multiscale.dvd_val_natCast hP (dvd_mul_left P m))
      · rw [Nat.add_zero]
        intro y hy
        obtain ⟨h0, hy'⟩ := hlayers y (he ▸ (show y ∈ (↑(torusBox
          (c - fun _ ↦ (R : ZMod (towerSize L N K))) (2 * R)) : Set 𝕋) from hy))
        exact ⟨h0, by omega⟩
      · obtain ⟨y, hy, hy'⟩ := hmeet
        rw [Nat.add_zero]
        rw [← he] at hy
        exact ⟨y, hy, hy'⟩
    obtain ⟨u, Y, hu, hY, hg⟩ := hU j c hc
    let ξ := levelSpacing L j
    have hξ : 0 < ξ := levelSpacing_pos (NeZero.pos L) _
    have hb (b) (h : cubeClassPolicy L N K B (2 * m) Ω j x n b) :
        b.Meets δ (↑(torusBox (c - fun _ ↦ (R : ZMod (towerSize L N K))) (2 * R))) := by
      rw [he]
      exact h.2.2.2.2.meets
    refine ⟨u, fun b ↦ ξ⁻¹ • Y b, hu, fun b h ↦ ?_, fun b ν h ↦ ?_⟩
    · obtain ⟨heq, ht, hv, -⟩ := hY b (hb b h)
      refine ⟨?_, ?_, ?_⟩
      · change _ = selfAdjoint.expUnitary (ξ • ξ⁻¹ • Y b)
        rw [heq, smul_inv_smul₀ hξ.ne']
        simp [twistField]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le), inv_mul_lt_iff₀ hξ]
        exact hv.trans_lt (by rw [mul_comm ξ]; exact mul_lt_mul_of_pos_right ha hξ)
      · rw [selfAdjoint.val_smul, smul_comm]
        exact (Unitary.lieAlgebra G hG).smul_mem ξ⁻¹ ht
    · have hgrad := hg b ν ⟨hb b h.1, hb _ h.2.1, hb _ h.2.2⟩
      rw [latticeGrad_apply, inv_one, one_smul] at hgrad
      change ‖latticeGrad δ ξ (fun l ↦ ((ξ⁻¹ • Y l : selfAdjoint A) : A)) ν b‖ < _
      rw [latticeGrad_apply, selfAdjoint.val_smul, selfAdjoint.val_smul, ← smul_sub,
        norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le),
        inv_mul_lt_iff₀ hξ, inv_mul_lt_iff₀ hξ]
      refine hgrad.trans_lt ((mul_lt_mul_of_pos_right ha (pow_pos hξ 2)).trans_eq ?_)
      ring
  · exact ⟨1, 0, fun _ ↦ G.one_mem, fun b hb ↦ (h ⟨b, hb⟩).elim,
      fun b _ hb ↦ (h ⟨b, hb.1⟩).elim⟩

end Policy

end LatticeGauge

/-- info:
'LatticeGauge.isCubeClassBackground_of_mem_cubeGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isCubeClassBackground_of_mem_cubeGaugeRegularSet

namespace LatticeGauge

section Stencil

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M B m r k : ℕ} [NeZero L] [NeZero N]
  {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))
local notation "boxAt(" z ", " R ")" => torusBox (z - (fun _ : ι ↦ ((R : ℕ) : ZMod _))) (2 * R)

/-- An aligned block centre with a prescribed stencil margin. Rounding down costs less
than one block in the sup distance. The assertion also holds across the periodic seam. -/
theorem exists_aligned_torusBox_of_margin {T P : ℕ} [NeZero T] (x : ι → ZMod T) (hP : 0 < P) :
    ∃ c : ι → ZMod T, (∀ μ, P ∣ (c μ).val) ∧ ∀ R d : ℕ, P + d ≤ R →
      ∀ y, ZMod.torusSupDist y x ≤ d → y ∈ boxAt(c, R) := by
  let c : ι → ZMod T := fun μ ↦ ↑(P * ((x μ).val / P))
  refine ⟨c, fun μ ↦ ?_, fun R d hR y hy ↦ mem_torusBox_iff_val.mpr fun μ ↦ ?_⟩
  · have hlt := (Nat.mul_div_le (x μ).val P).trans_lt (ZMod.val_lt (x μ))
    simp only [c, ZMod.val_natCast_of_lt hlt, dvd_mul_right]
  · have hd := ZMod.torusSupDist_le_iff.mp hy μ
    have hr := Nat.mod_lt (x μ).val hP
    let a : ℤ := (y μ - x μ).valMinAbs + ((x μ).val % P : ℕ) + R
    have ha : 0 ≤ a := by unfold a; omega
    have hb : a < 2 * (R : ℤ) := by unfold a; omega
    have hx : x μ = c μ + ↑((x μ).val % P) := by
      unfold c
      rw [← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
    have he : y μ - (c μ - (R : ZMod T)) = (a.toNat : ZMod T) := by
      rw [← Int.cast_natCast a.toNat, Int.toNat_of_nonneg ha]
      unfold a
      simp only [Int.cast_add, Int.cast_natCast, ZMod.coe_valMinAbs]
      linear_combination hx
    rw [Pi.sub_apply, he, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by omega)

/-- Select the index on a prescribed aligned neighbourhood containing a site of layer
`q`. When the minimum drops by one, count the very same neighbourhood in smaller blocks.
The core can only grow, since the padding occupies fewer bare sites. -/
theorem IsDomainSequence.exists_gaugeCube_of_mem_torusBox
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) (hk : k ≤ K)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ)
    {q : ℕ} {x c : 𝕋} (hc : ∀ μ, B * L ^ q ∣ (c μ).val)
    (hx : x ∈ boxAt(c, (m + r) * (B * L ^ q))) (heq : Multiscale.layer k Ω x = q) :
    ∃ j t, (t = m ∨ t = (m + r) * L - r) ∧ IsGaugeCube L B t r Ω k j c ∧
      (t + r) * (B * L ^ j) = (m + r) * (B * L ^ q) ∧
      m * (B * L ^ q) ≤ t * (B * L ^ j) := by
  let P := B * L ^ q
  let R := (m + r) * P
  have hL : 1 ≤ L := NeZero.one_le
  let W := boxAt(c, R)
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image W (Multiscale.layer k Ω) ⟨x, hx⟩
  let j := Multiscale.layer k Ω z
  have hj : j ≤ q := (hmin x hx).trans_eq heq
  have hq : q ≤ k := heq.symm.trans_le (Multiscale.layer_le _ _ _)
  have hgap (i : ℕ) (hi : q ≤ i + 1) (hi' : i < k) (hji : j < i)
      (y : 𝕋) (hy : y ∈ W) : Multiscale.layer k Ω y ≤ i := by
    by_contra! hiy
    have hzy := hΩ.separated i (by omega) z
      (Multiscale.not_mem_of_layer_lt (show Multiscale.layer k Ω z < i from by omega)
        (by omega)) y
      (Multiscale.mem_of_le_layer (k := k) (fun u _ hu ↦ hΩ.antitone u (by omega))
        (Nat.succ_pos i) hiy)
    have hdist := dist_le_of_mem_torusBox hz hy
    have hD : ((Fintype.card ι * (2 * R) : ℕ) : ℝ) ≤ ϱ * (L : ℝ) ^ i := by
      unfold R P
      push_cast
      have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
      calc _ = (Fintype.card ι : ℝ) * (2 * (m + (r : ℝ)) * B) * (L : ℝ) ^ q := by ring
        _ ≤ (Fintype.card ι : ℝ) * (2 * (m + (r : ℝ)) * B) * (L : ℝ) ^ (i + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hi) (by positivity)
        _ ≤ ϱ * (L : ℝ) ^ i := by
          push_cast at hsep
          rw [pow_succ', ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsep (by positivity)
    exact (not_lt_of_ge ((Nat.cast_le.mpr hdist).trans hD)) hzy
  have hjq : q ≤ j + 1 := by
    by_contra! h
    have := hgap (q - 1) (by omega) (by omega) (by omega) x hx
    rw [heq] at this
    omega
  have hhigh (y : 𝕋) (hy : y ∈ W) : Multiscale.layer k Ω y ≤ j + 1 := by
    by_cases h : j + 1 < k
    · exact hgap (j + 1) (by omega) h (by omega) y hy
    · exact (Multiscale.layer_le _ _ _).trans (by omega)
  obtain ⟨t, ht, he, hcore⟩ : ∃ t, (t = m ∨ t = (m + r) * L - r) ∧
      (t + r) * (B * L ^ j) = R ∧ m * P ≤ t * (B * L ^ j) := by
    rcases Nat.eq_or_lt_of_le hj with he | he
    · exact ⟨m, Or.inl rfl, by rw [he], by rw [he]⟩
    · have hqj : q = j + 1 := by omega
      have hr := Nat.le_mul_of_pos_right r hL
      have ht : m * L ≤ (m + r) * L - r := by rw [add_mul]; omega
      refine ⟨_, Or.inr rfl, ?_, ?_⟩
      · rw [Nat.sub_add_cancel (by rw [add_mul]; omega)]
        unfold R P
        rw [hqj, pow_succ]
        ring
      · refine le_trans (b := m * L * (B * L ^ j)) ?_ (Nat.mul_le_mul_right _ ht)
        unfold P
        rw [hqj, pow_succ]
        ring_nf
        exact le_rfl
  refine ⟨j, t, ht, ⟨hj.trans hq, fun μ ↦ dvd_trans
      (Nat.mul_dvd_mul_left B (pow_dvd_pow L hj)) (hc μ), ?_, ?_⟩, he, hcore⟩
  · rw [he]
    exact fun y hy ↦ ⟨by simp [h0], hmin y hy, hhigh y hy⟩
  · rw [he]
    exact ⟨z, hz, rfl⟩

/-- On a torus-rooted sequence, cover the ball of radius `d` about any bare site. The
separation dominates the diameter of the enlarged cube measured one level down. Choose
the minimum layer on that neighbourhood. If it is one below the central layer, the same
neighbourhood has half-side `(m + r) L` in its own blocks. Keeping the padding fixed then
only enlarges the core. In particular every site of the stencil has index gap zero or one. -/
theorem IsDomainSequence.exists_gaugeCube_of_torusSupDist
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) (hk : k ≤ K)
    (hB : 0 < B) {d : ℕ} (hm : B + d ≤ m * B)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ) (x : 𝕋) :
    ∃ j t c, (t = m ∨ t = (m + r) * L - r) ∧ IsGaugeCube L B t r Ω k j c ∧
      ∀ y, ZMod.torusSupDist y x ≤ d →
        y ∈ boxAt(c, t * (B * L ^ j)) ∧ j ≤ Multiscale.layer k Ω y ∧
          Multiscale.layer k Ω y ≤ j + 1 := by
  let q := Multiscale.layer k Ω x
  let P := B * L ^ q
  let R := (m + r) * P
  have hL : 1 ≤ L := NeZero.one_le
  have hpow : 1 ≤ L ^ q := Nat.one_le_pow _ _ hL
  have hmargin : P + d ≤ m * P := by
    have h := Nat.mul_le_mul_right (L ^ q) hm
    rw [add_mul, mul_assoc m] at h
    exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right d hpow) _).trans h
  obtain ⟨c, hc, hball⟩ := exists_aligned_torusBox_of_margin x (Nat.mul_pos hB hpow)
  let W := boxAt(c, R)
  have hW : ∀ y, ZMod.torusSupDist y x ≤ d → y ∈ W :=
    hball R d (hmargin.trans (Nat.mul_le_mul_right P (Nat.le_add_right _ _)))
  have hx : x ∈ W := hW x (by simp)
  obtain ⟨j, t, ht, hbox, he, hcore⟩ :=
    hΩ.exists_gaugeCube_of_mem_torusBox h0 hk hsep hc hx rfl
  refine ⟨j, t, c, ht, hbox, fun y hy ↦ ⟨hball _ _ (hmargin.trans hcore) y hy, ?_⟩⟩
  have hy' : y ∈ boxAt(c, (t + r) * (B * L ^ j)) := by
    rw [he]
    exact hW y hy
  exact (hbox.2.2.1 y hy').2

/-- At fixed separation, padded representatives give the unpadded two-layer invariant
on every aligned cube. This also covers the case where a layer below the cube appears
only in the padding. -/
theorem cubeGaugeRegularSet_subset_unpadded {A : Type*} [CStarAlgebra A]
    {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {a : ℝ}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) (hk : k ≤ K)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ) (ha : 0 ≤ a) :
    cubeGaugeRegularSet G hG L B m r a Ω k ∩
        cubeGaugeRegularSet G hG L B ((m + r) * L - r) r a Ω k ⊆
      cubeGaugeRegularSet G hG L B m 0 ((L : ℝ) ^ 3 * a) Ω k := by
  intro U hU q c hc
  obtain ⟨x, hx, heq⟩ := hc.2.2.2
  rw [Nat.add_zero] at hx
  have hx' : x ∈ boxAt(c, (m + r) * (B * L ^ q)) := by
    by_contra hn
    have := sub_lt_dist_of_notMem_torusBox
      (Nat.mul_le_mul_right _ (Nat.le_add_right m r)) hn hx
    simp at this
  obtain ⟨j, t, ht, hb, he, hr⟩ :=
    hΩ.exists_gaugeCube_of_mem_torusBox h0 hk hsep hc.2.1 hx' heq
  have hmem : U ∈ cubeGaugeRegularSet G hG L B t r a Ω k := by
    rcases ht with rfl | rfl
    · exact hU.1
    · exact hU.2
  have hsub : (↑(boxAt(c, m * (B * L ^ q))) : Set 𝕋) ⊆ ↑(boxAt(c, t * (B * L ^ j))) := by
    intro y hy
    by_contra hn
    have := sub_lt_dist_of_notMem_torusBox hr hn hy
    simp at this
  rw [← he] at hx'
  have hj : q ≤ j + 1 := heq.symm.trans_le (hb.2.2.1 x hx').2.2
  obtain ⟨u, Y, hu, hY, hg⟩ := hmem j c hb
  have hscale := fun {m : ℕ} ↦
    mul_levelSpacing_pow_le_of_le_succ (L := L) NeZero.one_le ha hj (m := m)
  have h1 := hscale (m := 1) (by decide)
  rw [pow_one, pow_one] at h1
  refine ⟨u, Y, hu, fun l hl ↦ ?_, fun l ν hl ↦
    (hg l ν (GradCellOn.mono hsub hl)).trans (hscale (by decide))⟩
  obtain ⟨heq', hLie, hv, hd⟩ := hY l (LatticeLink.Meets.mono hsub hl)
  exact ⟨heq', hLie, hv.trans h1, hd.trans (hscale le_rfl)⟩

end Stencil

end LatticeGauge

/-- info:
'LatticeGauge.exists_aligned_torusBox_of_margin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_aligned_torusBox_of_margin

/-- info:
'LatticeGauge.IsDomainSequence.exists_gaugeCube_of_torusSupDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.exists_gaugeCube_of_torusSupDist

namespace LatticeGauge

section Restrict

open LargeField

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K M B m r k : ℕ} [NeZero L] [NeZero N] {ϱ a β : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))}

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))
local notation "boxAt(" z ", " R ")" => torusBox (z - (fun _ : ι ↦ ((R : ℕ) : ZMod _))) (2 * R)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- One representative on a whole observation ball, including all its gradient cells.
Every maximum over a nonempty set of sites in the ball lies between `j` and `j + 1`.
At the observation index `q` the three factors are exactly `L^(q-j)`, `L^(2(q-j))`
and `L^(3(q-j))`. The same gauge works for all these readings. -/
theorem exists_gauge_on_torusSupDist_of_mem_cubeGaugeRegularSet
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) (hk : k ≤ K)
    (hB : 0 < B) {d : ℕ} (hm : B + d ≤ m * B)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ)
    {U : LatticeLink 𝕋 ι → unitary A}
    (hU : U ∈ cubeGaugeRegularSet G hG L B m r a Ω k ∩
      cubeGaugeRegularSet G hG L B ((m + r) * L - r) r a Ω k) (x : 𝕋) :
    let S := {y : 𝕋 | ZMod.torusSupDist y x ≤ d}
    ∃ (j : ℕ) (u : 𝕋 → unitary A) (Y : LatticeLink 𝕋 ι → selfAdjoint A),
      (∀ y ∈ S, j ≤ Multiscale.layer k Ω y ∧ Multiscale.layer k Ω y ≤ j + 1) ∧
      (∀ y, u y ∈ G) ∧ ∀ q : ℕ, j ≤ q →
      let b := fun i : ℕ ↦ (L : ℝ) ^ ((q - j) * i) * a * levelSpacing L q ^ i
      (∀ l : LatticeLink 𝕋 ι, l.Meets δ S →
        gaugeTransform LatticeLink.site (LatticeLink.target δ) u U l = twistField 1 Y l ∧
        Complex.I • (Y l : A) ∈ Unitary.lieAlgebra G hG ∧ ‖(Y l : A)‖ ≤ b 1 ∧
        ‖curlAdjointCurl δ (1 : LatticeLink 𝕋 ι → unitary A) 1
          (fun l' ↦ (Y l' : A)) l‖ ≤ b 3) ∧
      ∀ l ν, GradCellOn δ S l ν → ‖latticeGrad δ 1 (fun l' ↦ (Y l' : A)) ν l‖ ≤ b 2 := by
  obtain ⟨j, t, c, ht, hc, hcov⟩ :=
    hΩ.exists_gaugeCube_of_torusSupDist h0 hk hB hm hsep x
  have ht' : U ∈ cubeGaugeRegularSet G hG L B t r a Ω k := by
    rcases ht with rfl | rfl
    · exact hU.1
    · exact hU.2
  obtain ⟨u, Y, hu, hY, hg⟩ := ht' j c hc
  have hsub : {y : 𝕋 | ZMod.torusSupDist y x ≤ d} ⊆
      (↑(boxAt(c, t * (B * L ^ j))) : Set 𝕋) := fun y hy ↦ (hcov y hy).1
  refine ⟨j, u, Y, fun y hy ↦ (hcov y hy).2, hu, fun q hq ↦ ⟨fun l hl ↦ ?_, fun l ν hl ↦ ?_⟩⟩
  · obtain ⟨he, ht, hv, hc⟩ := hY l (LatticeLink.Meets.mono hsub hl)
    refine ⟨he, ht, ?_, ?_⟩
    · have h1 := mul_levelSpacing_pow_index_gap (L := L) hq a 1
      rw [pow_one] at h1
      exact hv.trans_eq h1
    · exact hc.trans_eq (mul_levelSpacing_pow_index_gap hq a 3)
  · exact (hg l ν (GradCellOn.mono hsub hl)).trans_eq (mul_levelSpacing_pow_index_gap hq a 2)

/-- Restrict shared representatives to observations. The two radii account for the two
possible indices of the covering box. A link needs its entire plaquette star and the
gradient cells based at the five stencil sites in every direction. A sup ball of radius
three contains all their bases. The loss is `L^d` for order `d` across a seam
(`mul_levelSpacing_pow_index_gap`), hence at most `L³` for the common amplitude. -/
theorem cubeGaugeRegularSet_subset_localGaugeRegularSet
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) (hk : k ≤ K)
    (hB : 0 < B) (hm : B + 3 ≤ m * B)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ) (ha : 0 ≤ a) :
    cubeGaugeRegularSet G hG L B m r a Ω k ∩
        cubeGaugeRegularSet G hG L B ((m + r) * L - r) r a Ω k ⊆
      localGaugeRegularSet δ L ((L : ℝ) ^ 3 * a) Ω k Set.univ := by
  intro U hU
  have hrep := exists_gauge_on_torusSupDist_of_mem_cubeGaugeRegularSet hΩ h0 hk hB hm hsep hU
  have hbound {j q i : ℕ} (hj : j ≤ q) (hq : q ≤ j + 1) (hi : i ≤ 3) :
      (L : ℝ) ^ ((q - j) * i) * a * levelSpacing L q ^ i ≤
        (L : ℝ) ^ 3 * a * levelSpacing L q ^ i := by
    rw [← mul_levelSpacing_pow_index_gap hj]
    exact mul_levelSpacing_pow_le_of_le_succ NeZero.one_le ha hq hi
  have hadd (x : 𝕋) (μ : ι) : ZMod.torusSupDist (x + δ μ) x ≤ 1 := by
    simpa only [Nat.cast_one] using torusSupDist_add_single_natCast_le x μ 1
  have hsub (x : 𝕋) (μ : ι) : ZMod.torusSupDist (x - δ μ) x ≤ 1 := by
    rw [ZMod.torusSupDist_comm]
    simpa using hadd (x - δ μ) μ
  have hself (x : 𝕋) : ZMod.torusSupDist x x ≤ 3 := by simp
  constructor
  · intro l _
    obtain ⟨j, u, Y, hcov, -, hread⟩ := hrep l.site
    let S := {x : 𝕋 | ZMod.torusSupDist x l.site ≤ 3}
    let Ξ := {x : 𝕋 | ZMod.torusSupDist x l.site ≤ 2}
    have hin (x : 𝕋) (hx : x ∈ Ξ) : x ∈ S :=
      le_trans (show ZMod.torusSupDist x l.site ≤ 2 from hx) (by decide : 2 ≤ 3)
    have hgap : linkLayer δ k Ω l ≤ j + 1 :=
      max_le (hcov _ (hself _)).2 (hcov _ ((hadd _ _).trans (by decide))).2
    have hlo : j ≤ linkLayer δ k Ω l := le_max_of_le_left (hcov _ (hself _)).1
    obtain ⟨hY, hg⟩ := hread _ hlo
    have hscale := fun {m : ℕ} ↦ hbound (i := m) hlo hgap
    have h1 := hscale (m := 1) (by decide)
    refine ⟨u, Y, Ξ, fun p hp b hb ↦ ?_, fun ν ↦ ?_, fun b hb ↦ ?_, fun ν b hb ↦ ?_,
      (hY l (Or.inl (hself _))).2.2.2.trans (hscale le_rfl)⟩
    · exact (hY b (Or.inl (hin _ (torusSupDist_le_two_of_mem_corners
        (mem_corners_of_mem_links hb).1 (mem_corners_of_mem_links hp).1)))).1
    · exact ⟨by simp [Ξ], (hadd _ _).trans (by decide), (hadd _ _).trans (by decide),
        (hsub _ _).trans (by decide),
        (ZMod.torusSupDist_triangle _ (l.site + δ l.dir) _).trans
          (add_le_add (hsub _ _) (hadd _ _))⟩
    · simpa only [pow_one] using (hY b (Or.inl (hin _ hb))).2.2.1.trans h1
    · have hshift : ZMod.torusSupDist (b.site + δ ν) l.site ≤ 3 :=
        (ZMod.torusSupDist_triangle _ b.site _).trans (add_le_add (hadd _ _) hb)
      rw [covariantGrad_one]
      exact (hg b ν ⟨Or.inl (hin _ hb), Or.inl hshift,
        Or.inl (hin _ hb)⟩).trans (hscale (by decide))
  · intro p _
    obtain ⟨j, u, Y, hcov, -, hread⟩ := hrep p.site
    let S := {x : 𝕋 | ZMod.torusSupDist x p.site ≤ 3}
    have hcorner (x : 𝕋) (hx : x ∈ p.corners δ) : x ∈ S ∧ Multiscale.layer k Ω x ≤ j + 1 := by
      have h : x ∈ S := (torusSupDist_le_one_of_mem_corners hx).trans (by decide)
      exact ⟨h, (hcov x h).2⟩
    have hgap : plaquetteLayer δ k Ω p ≤ j + 1 := by
      rw [plaquetteLayer]
      exact max_le (max_le (hcorner _ (by rw [corners_eq]; exact Or.inl rfl)).2
        (hcorner _ (by rw [corners_eq]; exact Or.inr (Or.inl rfl))).2)
        (max_le (hcorner _ (by rw [corners_eq]; exact Or.inr (Or.inr (Or.inl rfl)))).2
          (hcorner _ (by rw [corners_eq]; exact Or.inr (Or.inr (Or.inr rfl)))).2)
    have hlo : j ≤ plaquetteLayer δ k Ω p :=
      le_max_of_le_left (le_max_of_le_left (hcov _ (hself _)).1)
    obtain ⟨hY, hg⟩ := hread _ hlo
    have hscale := fun {m : ℕ} ↦ hbound (i := m) hlo hgap
    have h1 := hscale (m := 1) (by decide)
    have hb (b) (h : b ∈ p.links δ) : LatticeLink.Meets δ S b :=
      Or.inl (hcorner _ (mem_corners_of_mem_links h).1).1
    have hsite : p.site ∈ S := hself _
    have hgrad (μ ν : ι) : GradCellOn δ S ⟨p.site, μ⟩ ν :=
      ⟨Or.inl hsite, Or.inl ((hadd p.site ν).trans (by decide)), Or.inl hsite⟩
    refine ⟨u, Y, fun b h ↦ (hY b (hb b h)).1,
      fun b h ↦ by simpa only [pow_one] using (hY b (hb b h)).2.2.1.trans h1, ?_, ?_⟩
    · rw [covariantGrad_one]
      exact (hg _ _ (hgrad _ _)).trans (hscale (by decide))
    · rw [covariantGrad_one]
      exact (hg _ _ (hgrad _ _)).trans (hscale (by decide))

/-- The two covering sizes suffice for space (2) with the strict polynomial margins
evaluated at the observation amplitude. -/
theorem cubeGaugeRegularSet_subset_domainRegularSet
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) (hk : k ≤ K)
    (hB : 0 < B) (hm : B + 3 ≤ m * B)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ) (ha : 0 ≤ a)
    (hsmall : (L : ℝ) ^ 3 * a ≤ 1)
    (hl : (L : ℝ) ^ 3 * a + 86 * Fintype.card ι * ((L : ℝ) ^ 3 * a) ^ 2 < β)
    (hp : 2 * ((L : ℝ) ^ 3 * a) + 8 * ((L : ℝ) ^ 3 * a) ^ 2 < β) :
    cubeGaugeRegularSet G hG L B m r a Ω k ∩
        cubeGaugeRegularSet G hG L B ((m + r) * L - r) r a Ω k ⊆
      domainRegularSet δ (plaquetteDivergence δ 1) L (fun _ ↦ β) (fun _ ↦ β) Ω k Set.univ :=
  Set.Subset.trans (cubeGaugeRegularSet_subset_localGaugeRegularSet hΩ h0 hk hB hm hsep ha)
    (localGaugeRegularSet_subset_domainRegularSet δ (NeZero.pos L) hsmall hl hp)

end Restrict

end LatticeGauge

/-- info:
'LatticeGauge.exists_gauge_on_torusSupDist_of_mem_cubeGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_gauge_on_torusSupDist_of_mem_cubeGaugeRegularSet

/-- info:
'LatticeGauge.cubeGaugeRegularSet_subset_localGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_subset_localGaugeRegularSet

/-- info:
'LatticeGauge.cubeGaugeRegularSet_subset_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_subset_domainRegularSet

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- At the prepared minimum, transport the previous-depth pointwise invariant to every
indexed cube of half-side `m B` in layer units, simultaneously for any family of radii.
For each requested radius, `hReg` supplies the two fixed sizes used by
the one-level change at the prepared smallness `C ε₁`. The bound pays for the larger size
`m L B` once and then for at most three powers of the spacing. The simultaneous data and
space (2) conclusions are those of (12)–(14). -/
theorem exists_cubeGauge_background_bounds_of_pointwiseRegularity {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₃ : 0 ≤ B₃)
    {k : ℕ} (hk : k < K) (Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ)
    (hIH : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U)
    {B r : ℕ} {sizes : Set ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hReg : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∀ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U →
      ∀ m ∈ sizes, ∀ t : ℕ, t = m ∨ t = m * L →
        toUnitaryLevelField U ∈ cubeGaugeRegularSet (specialUnitarySubgroup n)
          (isClosed_specialUnitarySubgroup n) L B t r
          (c * (t * B : ℕ) * (B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))) Ω k) :
    ∃ (Φ' : MixedField ι n L N K (truncatedDomains Ω k)) (U₀ : LevelField ι n L N K),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' ∧
      (∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω k) U = Φ' →
        mixedData (truncatedDomains Ω (k + 1)) U = Φ) ∧
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U₀ ∧
      U₀ ∈ ((domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single ·
          1) 1) L
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^
            3 * (B₃ * ε₁))
        (fun _ ↦ (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * (L : ℝ) ^
            3 * (B₃ * ε₁)) Ω (k + 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage
            toUnitaryLevelField) ∧
      mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ ∧
      ∀ m ∈ sizes, toUnitaryLevelField U₀ ∈ cubeGaugeRegularSet (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) L B m r
        ((L : ℝ) ^ 3 * (c * (m * L * B : ℕ) * (B₃ * ((1 + 4 * (1 + Real.pi) *
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁)))) Ω (k + 1) := by
  obtain ⟨Φ', U₀, h1, h2, h3, h4, h5⟩ :=
    exists_background_mem_domainRegularSet_succ hΩ hϱ hε₁ hB₃ hk Φ hΦ hIH
  refine ⟨Φ', U₀, h1, h2, h3, h4, h5, fun m hmem ↦ ?_⟩
  have h := hReg Φ' h1 U₀ h3 m hmem
  have hm : m * B ≤ m * L * B := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (NeZero.pos L))
  refine cubeGaugeRegularSet_subset_succ (hΩ.antitone k hk) (by positivity)
      ⟨cubeGaugeRegularSet_mono ?_ (h m (Or.inl rfl)), h _ (Or.inr rfl)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hc)
    (by positivity)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_cubeGauge_background_bounds_of_pointwiseRegularity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_cubeGauge_background_bounds_of_pointwiseRegularity

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the prepared background itself, the represented divergence decays as `ℓ⁻³`.
Only the existence part of the induction enters. The current projection must preserve
the trace pairing with commutators, as in the adjoint estimate. -/
theorem exists_background_adjointColour_bounds_succ {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₃ : 0 ≤ B₃)
    {k : ℕ} (hk : k < K) (Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ)
    (hIH : ∀ Φ' : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U)
    (hΩ0 : Ω 0 = Finset.univ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : Matrix n n ℂ) * b j) = if i = j then 1 else 0)
    (proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (hproj : ∀ x y w : Matrix n n ℂ, τ (⁅x, y⁆ * proj w) = τ (⁅x, y⁆ * w))
    {C' : ℝ} (hC : ‖proj‖ ≤ C') (hC₀ : 0 < C') :
    ∃ (Φ' : MixedField ι n L N K (truncatedDomains Ω k)) (U₀ : LevelField ι n L N K),
      MixedCurvatureSmall (truncatedDomains Ω k) ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι +
          1) * L : ℕ) : ℝ) ^ 2) * ε₁) Φ' ∧
      (∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω k) U = Φ' →
        mixedData (truncatedDomains Ω (k + 1)) U = Φ) ∧
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁))
        (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ' U₀ ∧
      mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ ∧
      let α := (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
        (L : ℝ) ^ 3 * (B₃ * ε₁)
      let εJ := C' * (α * (1 + Fintype.card ι * α))
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (Pi.single · 1) 1 (fun l' ↦ (selfAdjoint.adjointColour b τ hτ hb
            (toUnitaryLevelField U₀ l') : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
          l‖ ≤
          (∑ i, ∑ j, ‖τ‖ * ‖(b i : Matrix n n ℂ)‖ * ‖(b j : Matrix n n ℂ)‖) *
            (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * α ^ 2) /
              Multiscale.layerScale L (k + 1) Ω l.site ^ 3 := by
  obtain ⟨Φ', U₀, h1, h2, h3, h4, hW, -, hJ⟩ :=
    exists_background_layerScale_bounds_succ hΩ hϱ hε₁ hB₃ hk Φ hΦ hIH hΩ0 proj hC hC₀
  have hsep : 2 * (L : ℝ) ≤ ϱ := by
    nlinarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  refine ⟨Φ', U₀, h1, h2, h3, h4, ?_⟩
  dsimp only
  intro l
  refine norm_plaquetteDivergence_adjointColour_le_of_current b hτ hb proj hproj NeZero.one_le
    (fun j _ hj ↦ hΩ.antitone j (by omega)) (fun j _ hj ↦ hΩ.separated j (by omega))
    hsep (toUnitaryLevelField U₀) (by positivity) ?_ hJ l
  intro p
  rw [← layerScale_truncatedDomains (Nat.succ_le_of_lt hk)]
  exact hW p

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_background_adjointColour_bounds_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_adjointColour_bounds_succ

namespace LatticeGauge

section CubeWitness

open LargeField Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint

local notation "𝕏" => (Fin 2 → ZMod (towerSize 2 16 1))
local notation "𝔸" => (Matrix (Fin 2) (Fin 2) ℂ)
local notation "δ" => (fun μ : Fin 2 ↦ (Pi.single μ 1 : 𝕏))
local notation "SU" => (specialUnitarySubgroup (Fin 2))
local notation "closedSU" => (isClosed_specialUnitarySubgroup (Fin 2))

/-- A single traceless diagonal twist at the origin of a two-layer torus. The layer-one
strip is two sites wide. A cube of index zero contains the curved plaquette of layer one.
Exercises: (iii) non-trivial instance of the depth change, stencil cover, restriction,
projection to (3.35), and inclusion in (2), with both required sizes and strict margins. -/
theorem cubeGaugeRegularSet_curved_witness :
    ∃ (Ω : ℕ → Finset 𝕏) (U : LatticeLink 𝕏 (Fin 2) → unitary 𝔸),
      IsDomainSequence 2 16 1 1 56 Ω ∧ Ω 0 = Finset.univ ∧
      IsGaugeCube 2 1 5 2 Ω 1 0 0 ∧
      plaquetteLayer δ 1 Ω ⟨0, 0, 1, Fin.zero_lt_one⟩ = 1 ∧
      plaquetteHolonomy δ U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      (∀ m r, U ∈ cubeGaugeRegularSet SU closedSU 2 1 m r (1 / 65536) Ω 0) ∧
      (∀ m r, U ∈ cubeGaugeRegularSet SU closedSU 2 1 m r (1 / 8192) Ω 1) ∧
      IsCubeClassBackground SU closedSU 2 16 1 1 10 Ω (1 / 1024) U ∧
      U ∈ localGaugeRegularSet δ 2 (1 / 1024) Ω 1 Set.univ ∧
      U ∈ domainRegularSet δ (plaquetteDivergence δ 1) 2 (fun _ ↦ 1 / 100)
        (fun _ ↦ 1 / 100) Ω 1 Set.univ := by
  let Ω : ℕ → Finset 𝕏 := fun i ↦ if i = 0 then Finset.univ else
    Finset.univ.filter fun x ↦ (x 0).val / 2 = 0
  have h0 : Ω 0 = Finset.univ := rfl
  have hΩ : IsDomainSequence 2 16 1 1 56 Ω := by
    refine ⟨fun i hi ↦ ?_, fun i hi x y hxy hx ↦ ?_, fun i hi x hx ↦ ?_⟩
    · have : i = 0 := by omega
      simp [this, h0]
    · interval_cases i
      · simp [h0]
      · have h := hxy 0
        norm_num [Ω] at h hx ⊢
        omega
    · have : i = 0 := by omega
      simp [this, h0] at hx
  have hc : IsGaugeCube 2 1 5 2 Ω 1 0 0 := by
    refine ⟨by decide, fun μ ↦ by simp, fun x _ ↦ ⟨by simp [h0], Nat.zero_le _,
      Multiscale.layer_le _ _ _⟩, (fun _ ↦ 2), ?_, ?_⟩
    · refine (mem_torusBox_iff_val (x := (fun _ ↦ 2 : 𝕏))
        (a := (0 : 𝕏) - fun _ ↦ ((7 : ℕ) : ZMod (towerSize 2 16 1))) (s := 14)).mpr
          fun μ ↦ ?_
      change ((2 : ZMod 32) - (0 - (7 : ZMod 32))).val < 14
      have he : (2 : ZMod 32) - (0 - 7) = ((9 : ℕ) : ZMod 32) := by norm_num
      rw [he, ZMod.val_natCast_of_lt (by decide)]
      decide
    · have h : (fun _ ↦ 2 : 𝕏) ∉ Ω 1 := by
        simp only [Ω, one_ne_zero, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        decide
      simp [Multiscale.layer, h]
  have hp : plaquetteLayer δ 1 Ω ⟨0, 0, 1, Fin.zero_lt_one⟩ = 1 := by
    have hz : (0 : 𝕏) ∈ Ω 1 := by simp [Ω]
    refine le_antisymm (plaquetteLayer_le _ _ _ _) ?_
    exact le_plaquetteLayer_of_mem δ (k := 1) (j := 1) (Ω := Ω)
      (p := ⟨0, 0, 1, Fin.zero_lt_one⟩) le_rfl (Or.inl hz)
  let t : ℝ := 1 / 1048576
  let X : LatticeLink 𝕏 (Fin 2) → Matrix.tracelessSelfAdjoint (Fin 2) :=
    Pi.single ⟨0, 0⟩ (diagonalSub 0 1 t)
  let Y := fun l ↦ Matrix.tracelessToSelfAdjoint (Fin 2) (X l)
  let U := twistField (1 : LatticeLink 𝕏 (Fin 2) → unitary 𝔸) Y
  have ht : 0 < t := by norm_num [t]
  have hnorm (l) : ‖(Y l : 𝔸)‖ ≤ t := by
    change ‖X l‖ ≤ t
    by_cases h : l = ⟨0, 0⟩
    · rw [h]
      simpa only [X, Pi.single_eq_same, abs_of_pos ht] using norm_diagonalSub_le (0 : Fin 2) 1 t
    · simp [X, h, ht.le]
  have hdiff (ν) (l : LatticeLink 𝕏 (Fin 2)) :
      ‖(Y ⟨l.site + δ ν, l.dir⟩ : 𝔸) - Y l‖ ≤ 2 * t :=
    (norm_sub_le _ _).trans ((add_le_add (hnorm _) (hnorm l)).trans_eq (two_mul _).symm)
  have hcurved : plaquetteHolonomy δ U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
    let V : LevelField (Fin 2) (Fin 2) 2 16 1 := fun l ↦ expI (X l)
    have hV : V = Pi.mulSingle ⟨0, 0⟩ (expI (diagonalSub 0 1 t)) :=
      expI_single_diagonalSub 0 1 0 t
    have he : U = toUnitaryLevelField V := by
      funext l
      simp only [U, twistField, Pi.one_apply, mul_one]
      apply Subtype.ext
      rw [selfAdjoint.expUnitary_coe]
      rfl
    rw [he, plaquetteHolonomy_toUnitaryLevelField, hV,
      plaquetteHolonomy_mulSingle_base δ Fin.zero_lt_one (pi_single_ne_zero (by decide) 1)]
    intro h
    apply expI_diagonalSub_ne_one (show (0 : Fin 2) ≠ 1 by decide)
      (abs_pos.mpr ht.ne') (show |t| < Real.pi by
        rw [abs_of_pos ht]; exact lt_trans (by norm_num [t]) Real.pi_gt_three)
    exact Subtype.ext (congrArg (fun u : unitary 𝔸 ↦ (u : 𝔸)) h)
  have hbase (m r) : U ∈ cubeGaugeRegularSet SU closedSU 2 1 m r (1 / 65536) Ω 0 := by
    intro j c hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj.1
    subst j
    refine ⟨1, Y, fun _ ↦ (specialUnitarySubgroup (Fin 2)).one_mem, fun l _ ↦
      ⟨by simp [gaugeTransform_apply, U],
      (smul_I_mem_lieAlgebra_specialUnitarySubgroup_iff _).mpr (X l).2.2, ?_, ?_⟩,
      fun l ν _ ↦ ?_⟩
    · exact (hnorm l).trans (by norm_num [t, levelSpacing])
    · have h := norm_covariantCurlAdjoint_one_le δ (S := Set.univ) (h := fun b ↦ (Y b : 𝔸))
        (fun ν b _ _ ↦ hdiff ν b) l (fun _ ↦ by simp)
      rw [curlAdjointCurl, one_pow, inv_one, one_smul]
      exact h.trans (by norm_num [t, levelSpacing])
    · rw [latticeGrad_apply, inv_one, one_smul]
      exact (hdiff ν l).trans (by norm_num [t, levelSpacing])
  have hs (m r) : U ∈ cubeGaugeRegularSet SU closedSU 2 1 m r (1 / 8192) Ω 1 := by
    rw [show (1 : ℝ) / 8192 = (2 : ℝ) ^ 3 * (1 / 65536) by norm_num]
    exact cubeGaugeRegularSet_subset_succ (hΩ.antitone 0 (by decide)) (by norm_num)
      ⟨hbase m r, hbase _ r⟩
  have hun : U ∈ cubeGaugeRegularSet SU closedSU 2 1 5 0 (1 / 1024) Ω 1 := by
    rw [show (1 : ℝ) / 1024 = (2 : ℝ) ^ 3 * (1 / 8192) by norm_num]
    exact cubeGaugeRegularSet_subset_unpadded hΩ h0 le_rfl (m := 5) (r := 2)
      (B := 1) (a := 1 / 8192) (by norm_num) (by norm_num) ⟨hs 5 2, hs _ 2⟩
  refine ⟨Ω, U, hΩ, h0, hc, hp, hcurved, hbase, hs,
    isCubeClassBackground_of_mem_cubeGaugeRegularSet (m := 5) (by decide) (by decide)
      (by norm_num) hun, ?_, ?_⟩
  · rw [show (1 : ℝ) / 1024 = (2 : ℝ) ^ 3 * (1 / 8192) by norm_num]
    exact cubeGaugeRegularSet_subset_localGaugeRegularSet hΩ h0 le_rfl
      (B := 1) (m := 5) (r := 2) (a := 1 / 8192) (by decide) (by decide) (by norm_num)
      (by norm_num) ⟨hs 5 2, hs _ 2⟩
  · exact cubeGaugeRegularSet_subset_domainRegularSet hΩ h0 le_rfl (m := 5) (r := 2)
      (B := 1) (a := 1 / 8192) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨hs 5 2, hs _ 2⟩

end CubeWitness

end LatticeGauge

/-- info:
'LatticeGauge.cubeGaugeRegularSet_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_curved_witness

namespace LatticeGauge.LargeField

section Joint

local notation "𝕏" => (Fin 2 → ZMod (towerSize 2 64 1))
local notation "𝔸" => (Matrix (Fin 1) (Fin 1) ℂ)
local notation "δ" => (fun μ : Fin 2 ↦ (Pi.single μ 1 : 𝕏))
local notation "Ωflat" => (fun _ : ℕ ↦ (Finset.univ : Finset 𝕏))
local notation "Cprep" =>
  (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2)

/-- The hypotheses of the cube background step, including the universal `hReg` for both
old sizes per radius at `k = 0`, `L = 2`, `B = 1`, `m ∈ {5, 12}`, `r = 2`, `c = ε₁ = 1`, `B₃ = 2`.
Exercises: (i) premise satisfiability. Rank one forces every special unitary link to be
the identity. This also supplies the earlier per-observation hypothesis at amplitude zero. -/
theorem exists_cubeGauge_background_bounds_joint_witness :
    ∃ Φ : MixedField (Fin 2) (Fin 1) 2 64 1 (truncatedDomains Ωflat 1),
      IsDomainSequence 2 64 1 1 56 Ωflat ∧
      ((2 : ℕ) : ℝ) * (Fintype.card (Fin 2) + 4) ≤ 56 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℕ) < 1 ∧
      MixedCurvatureSmall (truncatedDomains Ωflat 1) 1 Φ ∧ (0 : ℝ) ≤ 1 ∧
      (∀ Φ' : MixedField (Fin 2) (Fin 1) 2 64 1 (truncatedDomains Ωflat 0),
        MixedCurvatureSmall (truncatedDomains Ωflat 0) (Cprep * 1) Φ' →
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := 𝔸) δ 1)
          (fun _ ↦ 2 * (Cprep * 1)) (fun _ ↦ 2 * (Cprep * 1))
          (truncatedDomains Ωflat 0) 0 (Ωflat 0 : Set 𝕏) Φ' U) ∧
      (∀ U : LevelField (Fin 2) (Fin 1) 2 64 1,
        toUnitaryLevelField U ∈ localGaugeRegularSet δ 2 0 Ωflat 0 (Ωflat 0 : Set 𝕏)) ∧
      ∀ Φ' : MixedField (Fin 2) (Fin 1) 2 64 1 (truncatedDomains Ωflat 0),
        MixedCurvatureSmall (truncatedDomains Ωflat 0) (Cprep * 1) Φ' →
        ∀ U, IsDomainMinimiser (plaquetteDivergence (A := 𝔸) δ 1)
          (fun _ ↦ 2 * (Cprep * 1)) (fun _ ↦ 2 * (Cprep * 1))
          (truncatedDomains Ωflat 0) 0 (Ωflat 0 : Set 𝕏) Φ' U →
        ∀ m ∈ ({5, 12} : Set ℕ), ∀ t : ℕ, t = m ∨ t = m * 2 →
          toUnitaryLevelField U ∈ cubeGaugeRegularSet (specialUnitarySubgroup (Fin 1))
            (isClosed_specialUnitarySubgroup (Fin 1)) 2 1 t 2
            (1 * (t * 1 : ℕ) * (2 * (Cprep * 1))) Ωflat 0 := by
  have he (U : LevelField (Fin 2) (Fin 1) 2 64 1) : U = 1 := by
    funext l
    have hu := (Matrix.mem_specialUnitaryGroup_iff.mp (U l).2).2
    rw [Matrix.det_fin_one] at hu
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa using hu
  refine ⟨mixedData (truncatedDomains Ωflat 1) 1, isDomainSequence_univ 1 1 56, by norm_num,
    one_pos, by norm_num, by decide, mixedCurvatureSmall_mixedData_one _ one_pos, zero_le_one,
    fun Φ' h ↦ exists_isDomainMinimiser_zero (by positivity) (by norm_num) (by norm_num) Φ' h,
    fun U ↦ ?_, fun _ _ U _ _ _ t _ ↦ ?_⟩
  · rw [he U, toUnitaryLevelField_one]
    exact one_mem_localGaugeRegularSet _ 2 le_rfl _ _ _
  rw [he U, toUnitaryLevelField_one]
  refine cubeGaugeRegularSet_mono (a := 0) (by positivity) ?_
  intro j c _
  refine ⟨1, 0, fun _ ↦ (specialUnitarySubgroup (Fin 1)).one_mem, fun l _ ↦
    ⟨by simp [gaugeTransform_apply], by simp, by simp, ?_⟩, fun _ _ _ ↦
      by simp [latticeGrad_apply]⟩
  simp [curlAdjointCurl_eq, covariantSquareCurl_apply]

end Joint

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_cubeGauge_background_bounds_joint_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_cubeGauge_background_bounds_joint_witness

namespace LatticeGauge.LargeField

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Curved prepared-step data with the trace-orthonormal Hermitian basis and identity
projection. The projection preserves every commutator pairing.
Exercises: (iii) non-trivial instance of the B3 premises. Curvature is witnessed in the
coarse data, without asserting a nonzero divergence. -/
theorem exists_background_adjointColour_bounds_succ_curved_witness :
    ∃ (ϱ ε₁ B₃ : ℝ)
      (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 1)),
      IsDomainSequence 2 2 1 1 ϱ
        (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) ∧
      ((2 : ℕ) : ℝ) * (Fintype.card (Fin 2) + 4) ≤ ϱ ∧ 0 < ε₁ ∧ 0 ≤ B₃ ∧
      MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 1) ε₁ Φ ∧
      (∀ Φ' : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0),
        MixedCurvatureSmall (truncatedDomains (fun _ ↦ Finset.univ) 0)
          ((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁)
          Φ' →
        ∃ U, IsDomainMinimiser
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1)
          (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁))
          (fun _ ↦ B₃ * ((1 + 4 * (1 + Real.pi) *
            ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2) * ε₁))
          (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
          ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1))) :
            Set (Fin 2 → ZMod (towerSize 2 2 1))) Φ' U) ∧
      (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) 0 = Finset.univ ∧
      ‖ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 ∧ (0 : ℝ) < 1 ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
        reTrace (Fin 2) (x * y) = reTrace (Fin 2) (y * x)) ∧
      (∀ i j : Fin 2 × Fin 2, reTrace (Fin 2)
        ((Matrix.hermitianBasis i : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.hermitianBasis j) =
          if i = j then 1 else 0) ∧
      (∀ x y w : Matrix (Fin 2) (Fin 2) ℂ, reTrace (Fin 2)
        (⁅x, y⁆ * ContinuousLinearMap.id ℂ _ w) = reTrace (Fin 2) (⁅x, y⁆ * w)) ∧
      mixedHolonomy (truncatedDomains (fun _ ↦ Finset.univ) 1) Φ 0
        ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  obtain ⟨ϱ, ε₁, B₃, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_background_layerScale_bounds_succ_curved_witness
  exact ⟨ϱ, ε₁, B₃, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, reTrace_mul_comm,
    reTrace_hermitianBasis_mul (Fin 2), fun _ _ _ ↦ rfl, h10⟩

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_background_adjointColour_bounds_succ_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_background_adjointColour_bounds_succ_curved_witness

/-- info:
'LatticeGauge.IsGaugeCube.pred_of_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsGaugeCube.pred_of_top

/-- info:
'LatticeGauge.IsDomainSequence.exists_gaugeCube_of_mem_torusBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.exists_gaugeCube_of_mem_torusBox

/-- info:
'LatticeGauge.cubeGaugeRegularSet_subset_unpadded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_subset_unpadded

namespace LatticeGauge

section Stencil

open LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))

/-- The layer collar of a square and of every divergence row reading it. All corners,
including both ends of each link, are at most one layer below the plaquette index
and within one layer of the row index. This holds also across a proper outer boundary. -/
theorem IsDomainSequence.layer_mem_Icc_of_mem_corners
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 ≤ ϱ) {k : ℕ} (hk : k ≤ K)
    {p : LatticePlaquette 𝕋 ι} {y : 𝕋} (hy : y ∈ p.corners δ) :
    Multiscale.layer k Ω y ∈ Set.Icc (plaquetteLayer δ k Ω p - 1) (plaquetteLayer δ k Ω p) ∧
      ∀ b ∈ p.links δ, Multiscale.layer k Ω y ∈
        Set.Icc (linkLayer δ k Ω b - 1) (linkLayer δ k Ω b + 1) := by
  have hpair (x : 𝕋) (hx : x ∈ p.corners δ) (z : 𝕋) (hz : z ∈ p.corners δ) :
      Multiscale.layer k Ω z ≤ Multiscale.layer k Ω x + 1 := by
    refine Multiscale.layer_le_add_one_of_torusDist_le
      (fun j _ hj ↦ hΩ.antitone j (hj.trans_le hk))
      (fun j _ hj ↦ hΩ.separated j (hj.trans_le hk)) ?_
    rw [Multiscale.torusDist_eq_dist]
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    exact (Nat.cast_le.mpr (dist_le_two_of_mem_corners hx hz)).trans
      ((by norm_num : ((2 : ℕ) : ℝ) ≤ 2).trans (hϱ.trans
        (le_mul_of_one_le_right (zero_le_two.trans hϱ) (one_le_pow₀ hL))))
  have hmax : plaquetteLayer δ k Ω p ≤ Multiscale.layer k Ω y + 1 := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact hpair y hy _ (by rw [corners_eq]; simp)
  have hlo : Multiscale.layer k Ω y ≤ plaquetteLayer δ k Ω p := by
    rw [corners_eq] at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  refine ⟨⟨by omega, hlo⟩, fun b hb ↦ ?_⟩
  have h := mem_corners_of_mem_links hb
  have h1 := hpair y hy _ h.1
  have h2 := hpair y hy _ h.2
  have h3 := hpair _ h.1 y hy
  rw [Set.mem_Icc, linkLayer]
  omega

end Stencil

end LatticeGauge

/-- info:
'LatticeGauge.IsDomainSequence.layer_mem_Icc_of_mem_corners'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.layer_mem_Icc_of_mem_corners

namespace LatticeGauge

/-- Uniform transfer of a size-limited family of representatives to the next depth.
Take `D = B₃ / 2` for the half-margin in (169) and `ε` at the prepared datum.
The cutoff works simultaneously for every positive half-side up to `m`, for both
incidence tests, and at any prescribed strict amplitude ceiling `α`. The two losses
are the change of depth and the possible lower layer in the padding. -/
theorem exists_cubeGaugeRegularSet_succ_of_size_bound {ι A : Type*}
    [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L B m : ℕ} [NeZero L]
    (hB : 0 < B) (hm : 0 < m) (r : ℕ) {D a₁ α : ℝ} (hD : 0 < D)
    (ha₁ : 0 < a₁) (hα : 0 < α) :
    ∃ a > 0, ∃ C > 0, C * a < α ∧ ∀ ε : ℝ, 0 < ε → ε ≤ a →
      ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = Finset.univ →
      (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ →
      ∀ {k : ℕ}, k < K → ∀ {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))}
        {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A},
      (∀ t : ℕ, 0 < t → t * ε ≤ a₁ →
        U ∈ cubeGaugeRegularSet G hG L B t r (D * (t * B : ℕ) * ε) Ω k) →
      ∀ s : ℕ, 0 < s → s ≤ m →
        U ∈ cubeGaugeRegularSet G hG L B s r (C * ε) Ω (k + 1) ∩
          cubeGaugeRegularSet G hG L B s 0 (C * ε) Ω (k + 1) := by
  let R := (m + r) * L - r
  let T := R * L
  have hmR : m ≤ R := by
    have := Nat.le_mul_of_pos_right (m + r) (NeZero.pos L)
    unfold R
    omega
  have hR := hm.trans_le hmR
  have hT : 0 < T := Nat.mul_pos hR (NeZero.pos L)
  let W : ℝ := D * (T * B : ℕ)
  let C := (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * W)
  have hW : 0 < W := by unfold W; positivity
  have hL3 : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  have hC : 0 < C := mul_pos hL3 (mul_pos hL3 hW)
  let a := min (a₁ / T) (α / 2 / C)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hCa : C * a < α :=
    ((le_div_iff₀' hC).mp (min_le_right _ _)).trans_lt (half_lt_self hα)
  refine ⟨a, ha, C, hC, hCa, ?_⟩
  intro ε hε he N K M _ ϱ Ω hΩ h0 hsep k hk G hG U hU
  have hTε : (T : ℝ) * ε ≤ a₁ :=
    (le_div_iff₀' (by exact_mod_cast hT : (0 : ℝ) < T)).mp (he.trans (min_le_left _ _))
  have hold (t : ℕ) (ht : 0 < t) (htT : t ≤ T) :
      U ∈ cubeGaugeRegularSet G hG L B t r (W * ε) Ω k := by
    have he' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htT) hε.le).trans hTε
    exact cubeGaugeRegularSet_mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right B htT)) hD.le)
      hε.le) (hU t ht he')
  have hnext (s : ℕ) (hs : 0 < s) (hsR : s ≤ R) :
      U ∈ cubeGaugeRegularSet G hG L B s r ((L : ℝ) ^ 3 * (W * ε)) Ω (k + 1) :=
    cubeGaugeRegularSet_subset_succ (hΩ.antitone k hk) (mul_pos hW hε).le
      ⟨hold s hs (hsR.trans (Nat.le_mul_of_pos_right R (NeZero.pos L))),
        hold _ (Nat.mul_pos hs (NeZero.pos L)) (Nat.mul_le_mul_right L hsR)⟩
  intro s hs hsm
  have h1 := hnext s hs (hsm.trans hmR)
  have hs' : s ≤ (s + r) * L - r := by
    have := Nat.le_mul_of_pos_right (s + r) (NeZero.pos L)
    omega
  have h2 := hnext _ (hs.trans_le hs')
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right L (Nat.add_le_add_right hsm r)) r)
  have hsep' : (Fintype.card ι : ℝ) * (2 * ((s + r : ℕ) : ℝ) * B) * L ≤ ϱ := by
    apply le_trans _ hsep
    gcongr
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hpos : 0 ≤ (L : ℝ) ^ 3 * (W * ε) := by positivity
  have heq : C * ε = (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * (W * ε)) := by
    simp only [C, mul_assoc]
  rw [heq]
  exact ⟨cubeGaugeRegularSet_mono (le_mul_of_one_le_left hpos (one_le_pow₀ hL)) h1,
    cubeGaugeRegularSet_subset_unpadded hΩ h0 hk hsep' hpos ⟨h1, h2⟩⟩

end LatticeGauge

/-- info:
'LatticeGauge.exists_cubeGaugeRegularSet_succ_of_size_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_cubeGaugeRegularSet_succ_of_size_bound

namespace LatticeGauge

section SizeWitness

local notation "𝕏" => (Fin 2 → ZMod (towerSize 2 16 1))
local notation "δ" => (fun μ : Fin 2 ↦ (Pi.single μ 1 : 𝕏))
local notation "SU" => (specialUnitarySubgroup (Fin 2))
local notation "hSU" => (isClosed_specialUnitarySubgroup (Fin 2))

/-- The two-layer diagonal twist at the cutoff for five blocks of half-side,
two blocks of padding and unit amplitude coefficient. The largest old radius is 24.
Exercises: (iii) nonzero curvature in a layer-one square in an index-zero cube,
with the size range, both incidence tests and the corner collar on that square. -/
theorem cubeGaugeRegularSet_succ_of_size_bound_curved_witness :
    let ε : ℝ := 1 / 65536
    let a₁ := 24 * ε
    let C : ℝ := 2 ^ 3 * (2 ^ 3 * 24)
    let a := min (a₁ / 24) (1 / 2 / C)
    let p : LatticePlaquette 𝕏 (Fin 2) := ⟨0, 0, 1, Fin.zero_lt_one⟩
    ∃ (Ω : ℕ → Finset 𝕏) (U : LatticeLink 𝕏 (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      IsDomainSequence 2 16 1 1 56 Ω ∧ Ω 0 = Finset.univ ∧
      (Fintype.card (Fin 2) : ℝ) * (2 * (5 + 2) * 1) * 2 ≤ 56 ∧
      0 < ε ∧ ε = a ∧ 0 < C ∧ C * a < 1 ∧
      IsGaugeCube 2 1 5 2 Ω 1 0 0 ∧ plaquetteLayer δ 1 Ω p = 1 ∧
      plaquetteHolonomy δ U p ≠ 1 ∧
      (∀ y ∈ p.corners δ, ∀ b ∈ p.links δ, Multiscale.layer 1 Ω y ∈
        Set.Icc (linkLayer δ 1 Ω b - 1) (linkLayer δ 1 Ω b + 1)) ∧
      (∀ t : ℕ, 0 < t → t * ε ≤ a₁ →
        U ∈ cubeGaugeRegularSet SU hSU 2 1 t 2 (1 * (t * 1 : ℕ) * ε) Ω 0) ∧
      ∀ s : ℕ, 0 < s → s ≤ 5 →
        U ∈ cubeGaugeRegularSet SU hSU 2 1 s 2 (C * ε) Ω 1 ∩
          cubeGaugeRegularSet SU hSU 2 1 s 0 (C * ε) Ω 1 := by
  intro ε a₁ C a p
  obtain ⟨Ω, U, hΩ, h0, hc, hp, hcurv, hold, hnew, -⟩ := cubeGaugeRegularSet_curved_witness
  refine ⟨Ω, U, hΩ, h0, by norm_num, by norm_num [ε], by norm_num [a, a₁, C, ε],
    by norm_num [C], by norm_num [a, a₁, C, ε], hc, hp, hcurv, fun y hy ↦
      (hΩ.layer_mem_Icc_of_mem_corners (by norm_num) le_rfl (p := p) hy).2, ?_, ?_⟩
  · intro t ht _
    refine cubeGaugeRegularSet_mono ?_ (hold t 2)
    rw [Nat.mul_one, one_mul]
    exact le_mul_of_one_le_left (by norm_num) (by exact_mod_cast ht : (1 : ℝ) ≤ t)
  · intro s _ _
    have h : (1 / 8192 : ℝ) ≤ C * ε := by norm_num [C, ε]
    exact ⟨cubeGaugeRegularSet_mono h (hnew s 2), cubeGaugeRegularSet_mono h (hnew s 0)⟩

end SizeWitness

end LatticeGauge

/-- info:
'LatticeGauge.cubeGaugeRegularSet_succ_of_size_bound_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.cubeGaugeRegularSet_succ_of_size_bound_curved_witness

namespace LatticeGauge.LargeField

section OpenFibre

open Topology

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "𝔸" => (Matrix n n ℂ)
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))

/-- The strict plaquette and link bounds impose no extra tangent condition at an
interior field. This holds for any fibre map, even one whose continuity is only
known on a small set. Coordinates are the actual link matrices. -/
theorem isCriticalConfiguration_iff_of_mem_domainRegularSet {D : Type*}
    {S : (LatticeLink 𝕋 ι → unitary 𝔸) → LatticeLink 𝕋 ι → 𝔸}
    (hS : ∀ l, Continuous fun U ↦ S U l) {ε εl : ℕ → ℝ} {Ω : ℕ → Finset 𝕋}
    {k : ℕ} {Y : Set 𝕋} {U : LevelField ι n L N K}
    (hU : toUnitaryLevelField U ∈ domainRegularSet δ S L ε εl Ω k Y)
    {F : LevelField ι n L N K → ℝ} {M : LevelField ι n L N K → D} {V : D} :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸)) F M
      ((domainRegularSet δ S L ε εl Ω k Y).preimage toUnitaryLevelField) V U ↔
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸)) F M Set.univ V U := by
  have hind : IsInducing (Pi.map fun (_ : LatticeLink 𝕋 ι)
      (u : Matrix.specialUnitaryGroup n ℂ) ↦ (u : 𝔸)) :=
    IsInducing.piMap fun _ ↦ IsInducing.subtypeVal
  have hopen : IsOpen ((domainRegularSet δ S L ε εl Ω k Y).preimage
      (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))) :=
    (isOpen_domainRegularSet δ hS L ε εl Ω k Y).preimage (continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l))
  obtain ⟨O, ho, he⟩ := hind.isOpen_iff.1 hopen
  refine ⟨fun h ↦ h.of_subset_of_mem_nhds (Set.subset_univ _) (ho.mem_nhds ?_) ?_,
    fun h ↦ h.mono (Set.subset_univ _) hU⟩
  · have hmem := h.1
    rw [← he] at hmem
    exact hmem
  · intro W hW _ _
    rw [← he]
    exact hW

end OpenFibre

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_iff_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_iff_of_mem_domainRegularSet

namespace LatticeGauge.LargeField

/-- Uniform radii for the translation in (103)–(104) and the uniqueness ball in
(122). The common regularity threshold covers both the competitor and the background.
Both the resulting radius and the displayed choice on p. 296 obey the same upper
bound. The lower bound for the solution radius uses `B₁`, so also works for `B₀ ≤ B₁`.
The translation estimate applies in particular in the weighted first-difference norm. -/
theorem exists_chartRadii {B₁ B₃ C₁ c₁ a₄ : ℝ} (hB₁ : 0 < B₁) (hB₃ : 1 ≤ B₃)
    (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁) (ha₄ : 0 < a₄) :
    ∃ a₀ > 0, ∃ a₁ > 0, B₃ * a₁ = a₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ a₁ → ∀ ε₀ : ℝ, B₃ * ε₁ ≤ ε₀ → ε₀ ≤ a₀ →
      let α₀ := max ε₀ (C₁ * (B₃ * ε₁))
      let ε₂ := B₁ * (α₀ + C₁ * ε₁)
      let ε₃ := 4 * ε₂
      let ε₄ := 2 * ε₃
      α₀ + C₁ * ε₁ ≤ c₁ ∧ B₁ * (ε₀ + C₁ * ε₁) ≤ ε₂ ∧
      0 < ε₂ ∧ 2 * B₁ * C₁ * B₃ * ε₁ ≤ ε₄ ∧
      ε₄ ≤ 16 * B₁ * C₁ * ε₀ ∧
      8 * (B₁ * ε₀ + B₁ * C₁ * B₃ * ε₁) ≤ 16 * B₁ * C₁ * ε₀ ∧
      16 * B₁ * C₁ * ε₀ ≤ a₄ ∧
      ∀ {X : Type*} [NormedAddCommGroup X] (A H : X),
        ‖A‖ < ε₃ → ‖H‖ ≤ B₁ * C₁ * ε₁ → ‖A - H‖ < ε₄ := by
  have hB := zero_lt_one.trans_le hB₃
  have hC := zero_lt_one.trans_le hC₁
  let a₀ := min (c₁ / (2 * C₁)) (a₄ / (16 * B₁ * C₁))
  have ha : 0 < a₀ := lt_min (by positivity) (by positivity)
  refine ⟨a₀, ha, a₀ / B₃, div_pos ha hB, mul_div_cancel₀ _ hB.ne', ?_⟩
  intro ε₁ he _ ε₀ hmin hmax α₀ ε₂ ε₃ ε₄
  have hle : ε₁ ≤ ε₀ := (le_mul_of_one_le_left he.le hB₃).trans hmin
  have h0 := he.trans_le hle
  have hl : ε₀ ≤ α₀ := le_max_left _ _
  have hr : C₁ * (B₃ * ε₁) ≤ α₀ := le_max_right _ _
  have hu : ε₀ ≤ C₁ * ε₀ := le_mul_of_one_le_left h0.le hC₁
  have hv := mul_le_mul_of_nonneg_left hmin hC.le
  have hsum : α₀ + C₁ * ε₁ ≤ 2 * C₁ * ε₀ := by
    rw [mul_assoc, two_mul]
    exact add_le_add (max_le hu hv) (mul_le_mul_of_nonneg_left hle hC.le)
  have he₂ : 0 < ε₂ := mul_pos hB₁ (add_pos (h0.trans_le hl) (mul_pos hC he))
  have hsmall : 2 * C₁ * ε₀ ≤ c₁ :=
    (le_div_iff₀' (by positivity : 0 < 2 * C₁)).mp (hmax.trans (min_le_left _ _))
  have hlarge : 16 * B₁ * C₁ * ε₀ ≤ a₄ :=
    (le_div_iff₀' (by positivity : 0 < 16 * B₁ * C₁)).mp (hmax.trans (min_le_right _ _))
  have hshift : B₁ * C₁ * ε₁ ≤ ε₂ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h0.trans_le hl).le) hB₁.le
  have hlower : B₁ * C₁ * B₃ * ε₁ ≤ ε₂ := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr.trans (le_add_of_nonneg_right (mul_pos hC he).le))
      hB₁.le
  refine ⟨hsum.trans hsmall, mul_le_mul_of_nonneg_left (add_le_add_left hl _) hB₁.le,
    he₂, ?_, ?_, ?_, hlarge, ?_⟩
  · unfold ε₄ ε₃
    linarith only [hlower, he₂]
  · unfold ε₄ ε₃ ε₂
    linarith only [mul_le_mul_of_nonneg_left hsum hB₁.le]
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hv) hB₁.le]
  · intro X _ A H hA hH
    refine (norm_sub_le A H).trans_lt ?_
    unfold ε₄ ε₃
    unfold ε₃ at hA
    linarith only [hA, hH, hshift, he₂]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_chartRadii'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_chartRadii

namespace LatticeGauge.LargeField

/-- At the tight endpoint with `B₁ = 5`, `B₃ = 2` and `C₁ = 3`, the common
regularity threshold requires more room than the radius `B₁ ε₀ + B₁ C₁ B₃ ε₁`.
Exercises: (iii) nonzero translation at the upper cutoff with an active background
maximum, both radii within the solution cap, and a strict gap between them. -/
theorem exists_chartRadii_witness :
    ∃ ε₁ > 0, ∃ ε₀ : ℝ, 2 * ε₁ = ε₀ ∧
      let α₀ := max ε₀ (3 * (2 * ε₁))
      let ε₂ := 5 * (α₀ + 3 * ε₁)
      let H := 5 * 3 * ε₁
      ε₀ < α₀ ∧ α₀ + 3 * ε₁ ≤ 1 ∧ 5 * ε₀ + 5 * 3 * 2 * ε₁ < ε₂ ∧
        8 * ε₂ ≤ 1 ∧ 8 * (5 * ε₀ + 5 * 3 * 2 * ε₁) ≤ 1 ∧
        H ≠ 0 ∧ ‖-ε₂‖ < 4 * ε₂ ∧ ‖H‖ ≤ 5 * 3 * ε₁ ∧ ‖-ε₂ - H‖ < 2 * (4 * ε₂) := by
  obtain ⟨a₀, _, a₁, ha, he, h⟩ := exists_chartRadii.{0} (B₁ := 5) (B₃ := 2) (C₁ := 3)
    (c₁ := 1) (a₄ := 1) (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
  refine ⟨a₁, ha, a₀, he, ?_⟩
  intro α₀ ε₂ H
  have hr := h a₁ ha le_rfl a₀ he.le le_rfl
  have hm : 3 * (2 * a₁) ≤ α₀ := le_max_right _ _
  have hp : 0 < ε₂ := hr.2.2.1
  have hA : ‖-ε₂‖ < 4 * ε₂ := by rw [norm_neg, Real.norm_of_nonneg hp.le]; linarith
  have hH : 0 < H := by unfold H; positivity
  have hn : ‖H‖ ≤ 5 * 3 * a₁ := (Real.norm_of_nonneg hH.le).le
  have hball := hr.2.2.2.2
  refine ⟨by linarith, hr.1, ?_, ?_, hball.2.1.trans hball.2.2.1, hH.ne', hA, hn,
    hball.2.2.2 (-ε₂) H hA hn⟩
  · unfold ε₂
    linarith
  · have hh : 2 * (4 * ε₂) ≤ 1 := hball.1.trans hball.2.2.1
    linarith

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_chartRadii_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_chartRadii_witness

namespace LatticeGauge.LargeField

section TightWindow

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "𝔸" => (Matrix n n ℂ)
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))

/-- A constrained minimum of the Wilson action under strict regularity bounds is
stationary on the entire data fibre. The action and observation regions may differ. -/
theorem isCriticalConfiguration_univ_of_minimum {D : Type*}
    {S : (LatticeLink 𝕋 ι → unitary 𝔸) → LatticeLink 𝕋 ι → 𝔸}
    (hS : ∀ l, Continuous fun U ↦ S U l) {ε εl : ℕ → ℝ} {Ω : ℕ → Finset 𝕋}
    {k : ℕ} {X Y : Set 𝕋} {U : LevelField ι n L N K}
    {M : LevelField ι n L N K → D} {V : D}
    (hmin : IsMinimalConfiguration (domainWilsonAction (n := n) X) M
      ((domainRegularSet δ S L ε εl Ω k Y).preimage toUnitaryLevelField) V U) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
      (domainWilsonAction X) M Set.univ V U := by
  refine (isCriticalConfiguration_iff_of_mem_domainRegularSet (U := U)
    (ε := ε) (εl := εl) (Ω := Ω) (k := k) (Y := Y) hS hmin.1).mp ?_
  refine (exists_differentiable_domainWilsonAction (n := n) (L := L)
    (N := N) (m := K) X).elim fun A hA ↦ ?_
  exact hmin.isCriticalConfiguration (S' := A) hA.2 hA.1.differentiableAt

end TightWindow

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_univ_of_minimum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_univ_of_minimum

namespace LatticeGauge.LargeField

section LargerWindows

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

local notation "𝕋" => (ι → ZMod (towerSize L N K))
local notation "𝔸" => (Matrix n n ℂ)
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))
local notation "divP" => (plaquetteDivergence (A := 𝔸) δ 1)

/-- A minimum of the domain Wilson action in the tight class of (8) is critical
at the same data in every larger class of (6), including the tight endpoint.
The fibre may use any family of block averages. There is no upper cutoff for
this implication of Theorem 1. -/
theorem isCriticalConfiguration_of_mem_tightWindow {D : Type*}
    {M : LevelField ι n L N K → D} {V : D} {U : LevelField ι n L N K}
    {X Y : Set 𝕋} {Ω : ℕ → Finset 𝕋} {k : ℕ} {e : ℝ}
    (hmin : IsMinimalConfiguration (domainWilsonAction (n := n) X) M
      ((domainRegularSet δ divP L (fun _ ↦ e) (fun _ ↦ e) Ω k Y).preimage
        toUnitaryLevelField) V U) :
    ∀ ε₀ : ℝ, e ≤ ε₀ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸))
        (domainWilsonAction X) M
        ((domainRegularSet δ divP L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k Y).preimage
          toUnitaryLevelField) V U := by
  intro ε₀ hε
  refine (isCriticalConfiguration_univ_of_minimum (S := divP)
    (continuous_plaquetteDivergence δ 1) hmin).mono (Set.subset_univ _) ?_
  have hU : toUnitaryLevelField U ∈ domainRegularSet δ divP L
      (fun _ ↦ e) (fun _ ↦ e) Ω k Y := hmin.1
  exact domainRegularSet_mono (ε' := fun _ ↦ ε₀) (εl' := fun _ ↦ ε₀)
    (fun _ ↦ hε) (fun _ ↦ hε) Y hU

end LargerWindows

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_of_mem_tightWindow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_of_mem_tightWindow

namespace LatticeGauge.LargeField

section WindowWitness

open Filter Topology

local notation "𝕏" => (Fin 2 → ZMod (towerSize 2 2 1))
local notation "𝔸" => (Matrix (Fin 2) (Fin 2) ℂ)
local notation "δ" => (fun μ : Fin 2 ↦ (Pi.single μ 1 : 𝕏))
local notation "divP" => (plaquetteDivergence (A := 𝔸) δ 1)
local notation "𝕌" => (LevelField (Fin 2) (Fin 2) 2 2 1)

/-- The one-step diagonal background on the four-by-four torus with extended
block averages. The retained datum satisfies the curvature bound at one eighth
of the tight threshold.
Exercises: (iii) nonidentity coarse and fine holonomies at the same minimum,
stationarity on the entire fibre and in every window including the endpoint. -/
theorem isCriticalConfiguration_of_mem_tightWindow_curved_witness :
    ∃ r > 0, ∃ b > 0, ∃ e > 0,
      let T : (j : ℕ) → LevelField (Fin 2) (Fin 2) 2 2 (j + 1) →
          LevelField (Fin 2) (Fin 2) 2 2 j :=
        fun j W ↦ torusSpecialUnitaryExtendedBlockAverageMap r b 1 2 (towerSize 2 2 j) W
      let Ω : ℕ → Finset 𝕏 := truncatedDomains (fun _ ↦ Finset.univ) 1
      let X := (Ω 0 : Set 𝕏)
      let M := fun (W : 𝕌) i l ↦ mixedData Ω W i l T
      let j := fun (W : 𝕌) l ↦ (W l : 𝔸)
      ∃ (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 Ω) (U : 𝕌),
        MixedCurvatureSmall Ω (e / 8) Φ ∧
        mixedHolonomy Ω Φ 0 ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        (∃ p, plaquetteHolonomy δ U p ≠ 1) ∧
        IsDomainMinimiser divP (fun _ ↦ e) (fun _ ↦ e) Ω 1 X Φ U T ∧
        IsCriticalConfiguration j (domainWilsonAction X) M Set.univ Φ U ∧
        ∀ ε₀ : ℝ, e ≤ ε₀ →
          IsCriticalConfiguration j (domainWilsonAction X) M
            ((domainRegularSet δ divP 2 (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω 1 X).preimage
              toUnitaryLevelField) Φ U := by
  have h := eventually_isDomainMinimiser_singleLinkBackground
    (ι := Fin 2) (n := Fin 2) (L := 2) (N := 2)
    (List.nodup_finRange 2) (fun μ ↦ List.mem_finRange μ)
    (i := 0) (j := 1) (by decide) (μ := 0) (ν := 1) (by decide) le_rfl
  obtain ⟨r, hr, hr₀⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hb₀⟩ := (hr.and self_mem_nhdsWithin).exists
  change 0 < b at hb₀
  let e := min (b / 16) (1 / 100)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ b / 16 := min_le_left _ _
  have he₂ : e ≤ 1 / 100 := min_le_right _ _
  have hsmall := hb 1 e (e / 8) 0 he (div_pos he (by norm_num))
    (by norm_num [levelSpacing]; linarith only [he₂])
    (by norm_num [levelSpacing]; linarith only [he₁, hb₀])
    (by norm_num [levelSpacing]; linarith only [he₂])
  refine ⟨r, hr₀, b, hb₀, e, he, ?_⟩
  intro T Ω X M j
  refine hsmall.elim fun a ha ↦ ?_
  have ht := half_pos ha.1
  have hw := ha.2 (a / 2) (by rwa [abs_of_pos ht])
    (by rw [abs_of_pos ht]; exact half_lt_self ha.1)
  refine ⟨_, _, hw.2.1, hw.2.2.1, hw.2.2.2.2.2, hw.1, ?_, ?_⟩
  · exact isCriticalConfiguration_univ_of_minimum (S := divP)
      (continuous_plaquetteDivergence δ 1) hw.1
  · exact isCriticalConfiguration_of_mem_tightWindow hw.1

end WindowWitness

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_of_mem_tightWindow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_of_mem_tightWindow_curved_witness

namespace LatticeGauge

section PhysicalGauge

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {T : ℕ} [NeZero T]
  {L B m r k j : ℕ} [NeZero L]

local notation "𝕋" => (ι → ZMod T)
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : 𝕋))

/-- The strict physical estimates (3.35) and (3.36) on an indexed cube with a
common gauge and potential, at arbitrary fine spacing. The amplitude includes
the size of the cube. The carrier normalizes the curl transpose on the input
`η • F`, so its output is the second difference of `F` at spacing `η`. -/
theorem exists_physicalGauge_of_mem_cubeGaugeRegularSet
    {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))}
    {Ω : ℕ → Finset 𝕋} {U : LatticeLink 𝕋 ι → unitary A} {a α η : ℝ} (hη : 0 < η)
    (ha : a < α) (hU : U ∈ cubeGaugeRegularSet G hG L B m r a Ω k)
    {c : 𝕋} (hc : IsGaugeCube L B m r Ω k j c) :
    let R := m * (B * L ^ j)
    let S : Set 𝕋 := ↑(torusBox (c - fun _ ↦ (R : ZMod T)) (2 * R))
    let s := (L : ℝ) ^ j * η
    ∃ (u : 𝕋 → unitary A) (F : LatticeLink 𝕋 ι → selfAdjoint A),
      (∀ x, u x ∈ G) ∧
      (∀ l : LatticeLink 𝕋 ι, l.Meets δ S →
        gaugeTransform LatticeLink.site (LatticeLink.target δ) u U l =
          selfAdjoint.expUnitary (η • F l) ∧
        Complex.I • (F l : A) ∈ Unitary.lieAlgebra G hG ∧
        ‖(F l : A)‖ < α * s⁻¹ ∧
        ‖curlAdjointCurl δ (1 : LatticeLink 𝕋 ι → unitary A) η
          (η • (fun b ↦ (F b : A))) l‖ < α * s⁻¹ ^ 3) ∧
      ∀ l ν, GradCellOn δ S l ν →
        ‖latticeGrad δ η (fun b ↦ (F b : A)) ν l‖ < α * s⁻¹ ^ 2 := by
  intro R S s
  obtain ⟨u, Y, hu, hY, hg⟩ := hU j c hc
  have hscale (d : ℕ) {y : ℝ} (hy : y ≤ a * levelSpacing L j ^ d) :
      (η ^ d)⁻¹ * y < α * s⁻¹ ^ d := by
    have hξ := levelSpacing_pos (NeZero.pos L) j
    have h := hy.trans_lt (mul_lt_mul_of_pos_right ha (pow_pos hξ d))
    refine (mul_lt_mul_of_pos_left h (inv_pos.mpr (pow_pos hη d))).trans_eq ?_
    simp only [s, levelSpacing, mul_inv, mul_pow, inv_pow]
    ring
  refine ⟨u, fun l ↦ η⁻¹ • Y l, hu, fun l hl ↦ ?_, fun l ν hl ↦ ?_⟩
  · obtain ⟨he, ht, hv, hd⟩ := hY l hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [he, smul_inv_smul₀ hη.ne']
      simp [twistField]
    · rw [selfAdjoint.val_smul, smul_comm]
      exact (Unitary.lieAlgebra G hG).smul_mem η⁻¹ ht
    · rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
      simpa only [pow_one] using hscale 1 (by rwa [pow_one] : ‖(Y l : A)‖ ≤ _)
    · have hbare : η • (fun b ↦ ((η⁻¹ • Y b : selfAdjoint A) : A)) =
          (fun b ↦ (Y b : A)) := by
        funext b
        rw [Pi.smul_apply, selfAdjoint.val_smul, smul_inv_smul₀ hη.ne']
      rw [hbare, curlAdjointCurl, norm_smul, Real.norm_of_nonneg (by positivity)]
      simp only [curlAdjointCurl, one_pow, inv_one, one_smul] at hd
      exact hscale 3 hd
  · have h := hg l ν hl
    rw [latticeGrad_apply, inv_one, one_smul] at h
    rw [latticeGrad_apply, selfAdjoint.val_smul, selfAdjoint.val_smul, ← smul_sub,
      smul_smul, ← sq, inv_pow, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact hscale 2 h

end PhysicalGauge

end LatticeGauge

/-- info:
'LatticeGauge.exists_physicalGauge_of_mem_cubeGaugeRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_physicalGauge_of_mem_cubeGaugeRegularSet

namespace LatticeGauge

section PhysicalGaugeWitness

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝕏" => (Fin 2 → ZMod (towerSize 2 16 1))
local notation "𝔸" => (Matrix (Fin 2) (Fin 2) ℂ)
local notation "δ" => (fun μ : Fin 2 ↦ (Pi.single μ 1 : 𝕏))
local notation "SU" => (specialUnitarySubgroup (Fin 2))
local notation "hSU" => (isClosed_specialUnitarySubgroup (Fin 2))
local notation "𝔹" => (LatticeLink 𝕏 (Fin 2))

/-- The diagonal twist in a cube of side ten at half spacing.
Exercises: (iii) nonidentity plaquette holonomy, strict common margin and all
three physical estimates for one representative on the padded test cube. -/
theorem exists_physicalGauge_cube_curved_witness :
    let η : ℝ := 1 / 2
    let α : ℝ := 10 * (1 / 1024)
    let S : Set 𝕏 := ↑(torusBox ((0 : 𝕏) - fun _ ↦ ((5 : ℕ) : ZMod _)) 10)
    ∃ (Ω : ℕ → Finset 𝕏) (U : 𝔹 → unitary 𝔸)
        (u : 𝕏 → unitary 𝔸) (F : 𝔹 → selfAdjoint 𝔸),
      0 < η ∧ 1 / 8192 < α ∧ IsGaugeCube 2 1 5 2 Ω 1 0 0 ∧
      U ∈ cubeGaugeRegularSet SU hSU 2 1 5 2 (1 / 8192) Ω 1 ∧
      plaquetteHolonomy δ U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧ (∀ x, u x ∈ SU) ∧
      (∀ l : 𝔹, l.Meets δ S →
        gaugeTransform LatticeLink.site (LatticeLink.target δ) u U l =
          selfAdjoint.expUnitary (η • F l) ∧
        Complex.I • (F l : 𝔸) ∈ Unitary.lieAlgebra SU hSU ∧
        ‖(F l : 𝔸)‖ < α * η⁻¹ ∧
        ‖curlAdjointCurl δ (1 : 𝔹 → unitary 𝔸) η
          (η • (fun b ↦ (F b : 𝔸))) l‖ < α * η⁻¹ ^ 3) ∧
      ∀ l ν, GradCellOn δ S l ν →
        ‖latticeGrad δ η (fun b ↦ (F b : 𝔸)) ν l‖ < α * η⁻¹ ^ 2 := by
  intro η α S
  obtain ⟨Ω, U, -, -, hc, -, hp, -, hU, -⟩ := cubeGaugeRegularSet_curved_witness
  have hη : 0 < η := by norm_num [η]
  have ha : 1 / 8192 < α := by norm_num [α]
  obtain ⟨u, F, hu, hF, hg⟩ :=
    exists_physicalGauge_of_mem_cubeGaugeRegularSet hη ha (hU 5 2) hc
  simp only [pow_zero, one_mul] at hF hg
  exact ⟨Ω, U, u, F, hη, ha, hc, hU 5 2, hp, hu, hF, hg⟩

end PhysicalGaugeWitness

end LatticeGauge

/-- info:
'LatticeGauge.exists_physicalGauge_cube_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_physicalGauge_cube_curved_witness
