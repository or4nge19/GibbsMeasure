/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Measure
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TransverseRange
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.VertexIndicator
public import GibbsMeasure.Mathlib.MeasureTheory.Group.FundamentalDomain
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unfolding the zero-flux sector of an abelian lattice gauge field

Let `r > 0` be the period of the potential (`r = 2π/q` for a charge `q`). The configuration
integral of an abelian lattice gauge field (`AbelianGauge.Measure`) is a sum over the closed
integer fluxes `z` of integrals over the box `[0, r)^{cells}`. This file unfolds the sum over
the exact fluxes, which on the product torus `∏ᵢ ℤ/nᵢ` are the fluxes of zero period, into an
integral over the twists and the transverse cochains ([RR1, §3.3]).

**Gauge unfolding** (any finite lattice, any degree `k`). The shifts `r C^k(ℤ)`
(`AbelianGauge.shiftLattice`) have the box as a fundamental domain
(`AbelianGauge.isAddFundamentalDomain_shiftLattice`). The closed shifts `r Z^k(ℤ)`
(`AbelianGauge.closedShiftLattice`) are the kernel of `r m ↦ d m`; one representative `r k_z`,
`d k_z = z`, for each exact integer `(k + 1)`-cochain `z` (`AbelianGauge.exactFluxRep`) makes
`𝒟₁ = ⋃_z ([0, r)^{cells} + r k_z)` a fundamental domain of `r Z^k(ℤ)`
(`AbelianGauge.isAddFundamentalDomain_iUnion_exactFluxRep`). If `Ξ u A` is invariant under
`A ↦ A + r m`, `m` integer, then `A ↦ Ξ (d A) A` is `r Z^k(ℤ)`-invariant, and for every
fundamental domain `𝒟` of `r Z^k(ℤ)` on which it is integrable
`∑_{z exact} ∫_{[0, r)^{cells}} Ξ (d A + r z) A dA = ∫_𝒟 Ξ (d A) A dA`
(`AbelianGauge.tsum_setIntegral_box_eq_setIntegral`). The measure theory is
`MeasureTheory.IsAddFundamentalDomain.setIntegral_eq_tsum_of_existsUnique_sub_mem`.

**The second fundamental domain** (product torus, degree `1`). The twist connection
`H_θ = ∑_μ θ_μ r / (2π n_μ) 1_μ` (`AbelianGauge.twistConnection`, [RR1] eq:external-twist) and
the cochains `r d 1_x`, `x ≠ 0`, form a basis `AbelianGauge.zeroFluxFrame` of the closed
cochains `V_g ⊕ V_h` (`AbelianGauge.eq_zero_of_sum_smul_zeroFluxFrame_eq_zero`,
`AbelianGauge.exists_sum_smul_zeroFluxFrame_eq`); with an injective parametrization of the
transverse cochains `V_t = range d*` it gives the linear equivalence
`AbelianGauge.zeroFluxCoord`, `C¹ = V_g ⊕ V_h ⊕ V_t`. The set `𝒟₂ = ℱ_g + ℱ_h + V_t`
(`AbelianGauge.zeroFluxDomain`), `ℱ_g = {r ∑_{x ≠ 0} t_x d 1_x : t ∈ [0, 1)^{x ≠ 0}}`,
`ℱ_h = {H_θ : θ ∈ [-π, π)^ι}`, is a fundamental domain of `r Z¹(ℤ)`
(`AbelianGauge.isAddFundamentalDomain_zeroFluxDomain`): the harmonic coordinates of `r m` are
`2π` times the periods of `m` (`AbelianGauge.exists_zeroFluxMap_eq_intCast`), and the gauge
coordinates of `r d l` are `l x - l 0` (`AbelianGauge.zeroFluxMap_coboundary_intCast`).

**Volumes.** The Gram determinant of the frame factors over `V_g ⊕ V_h`
(`AbelianGauge.det_gram_zeroFluxFrame`): `det ⟨r d 1_x, r d 1_y⟩ = r^{2(V-1)} det′Δ₀ / V`
(`AbelianGauge.det_gram_gauge`, from `CubicalCochain.card_mul_det_gram_coboundary_vertexIndicator`;
its square root `AbelianGauge.sqrt_det_gram_gauge` is the factor of [RR1]
eq:external-gauge-volume) and `det ⟨H_{e_μ}, H_{e_ν}⟩ = ∏_μ (r / (2π n_μ))² V`
(`AbelianGauge.det_gram_twist`, `AbelianGauge.sqrt_det_gram_twist`: the factor of [RR1]
eq:external-twist-Jacobian in the variable `θ`). Lebesgue measure of `ℝ^{links}` is `√(det Gram)`
times the image of Lebesgue measure on `ℝ^{frame} × F` under `(s, y) ↦ ∑ sᵢ vᵢ + f y`, for every
linear isometry `f` from a Euclidean space `F` onto the orthogonal complement of the frame
(`MeasureTheory.volume_eq_sqrt_det_gram_smul_map`): Fubini over the orthogonal decomposition.
For `|ι| = 3`, `√(det Gram) = r^{V+2} (det′Δ₀)^{1/2} / (2π)³`
(`AbelianGauge.sqrt_det_gram_zeroFluxFrame_of_card_eq_three`).

**The unfolding identity** ([RR1] eq:external-zero-unfolding, eq:external-zero-normalization).
Let `Ξ u A` be invariant under `A ↦ A + r m` (`m` integer) and `A ↦ A + d χ` (`χ` real), with
`A ↦ Ξ (d A) A` integrable on `𝒟₂`. For `|ι| = 3`, `V` sites and every linear isometry `f` from
a Euclidean space `F` onto `V_t`,
`∑_{z ∈ Z²(ℤ), w(z) = 0} ∫_{[0, r)^{links}} Ξ (d A + r z) A dA
  = r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³ ∫_F Ξ (d f y) (f y + H_θ) dy`
(`AbelianGauge.integral_zeroFlux_eq_harmonicAverage`; any number of directions:
`AbelianGauge.tsum_setIntegral_box_eq_harmonicAverage`). Integrability on `𝒟₂` is integrability
of the unfolded integrand on the coordinate box times `F`
(`AbelianGauge.integrableOn_zeroFluxDomain_iff`). For the photon weight
`Ξ u A = Φ(u) e^{-‖u‖²/2} W(A)` with `Φ` Borel, `‖Φ u‖ ≤ C e^{C ‖u‖}` (Euclidean norm) and `W`
Borel, bounded and invariant under real exact and `r`-integer shifts, the integrability follows
from `e^{C t - t²/2} ≤ e^{C²} e^{-t²/4}` and the transverse Gaussian
(`AbelianGauge.integrable_exp_neg_sum_coboundary_sq_div_four`), and the identity of [RR1] holds
with no further hypothesis (`AbelianGauge.integral_zeroFlux_eq_harmonicAverage_of_norm_le`). The
absolute convergence of the left side as a series of absolute box integrals is not stated
separately here.

## References

* [RR1] *Reference response* of the QED₃ paper host (`QED3/Reference response (RR1)/RRM1.tex`),
  §3.2 (cochains) and §3.3 (unfolding the zero-flux sector).

## Searches

The generic inputs are staged at their Mathlib paths with their searches:
`Mathlib/MeasureTheory/Group/FundamentalDomain.lean` (fundamental domains of a subgroup from coset
representatives), `Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean` (the Gram
determinant of a frame as a volume factor) and
`Mathlib/AlgebraicTopology/CubicalCochain/VertexIndicator.lean` (exact cochains from vertex
indicators).
The carrier's Hodge decomposition (`CubicalCochain.cocycles_eq_coboundaries_sup_harmonic`,
`CubicalCochain.isCompl_cocycles_range_codiff`, `CubicalCochain.mem_range_codiff_iff`), periods
(`CubicalCochain.periods_seam`, `CubicalCochain.mem_coboundaries_iff_periods_eq_zero`) and reduced
determinant (`CubicalCochain.scalarReducedDet`) are consumed.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace AbelianGauge

open CubicalCochain CubicalCell Real

/-! ### Gauge unfolding -/

section Unfolding

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

variable (X ι r k) in
/-- The lattice `r C^k(ℤ)` of the shifts of a real `k`-cochain by `r` times an integer
`k`-cochain. -/
def shiftLattice : AddSubgroup (CubicalCell X ι k → ℝ) :=
  AddMonoidHom.range
    ({ toFun := fun m b ↦ r * (m b : ℝ)
       map_zero' := by ext; simp
       map_add' := fun m m' ↦ by ext; simp [mul_add] } : (CubicalCell X ι k → ℤ) →+ _)

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
/-- Membership in `r C^k(ℤ)`. -/
theorem mem_shiftLattice {A : CubicalCell X ι k → ℝ} :
    A ∈ shiftLattice X ι r k ↔ ∃ m : CubicalCell X ι k → ℤ, (fun b ↦ r * (m b : ℝ)) = A :=
  AddMonoidHom.mem_range

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
instance instCountableShiftLattice [Finite X] [Finite ι] : Countable (shiftLattice X ι r k) :=
  Function.Surjective.countable (f := fun m : CubicalCell X ι k → ℤ ↦
    (⟨fun b ↦ r * (m b : ℝ), m, rfl⟩ : shiftLattice X ι r k)) fun ⟨_, m, hm⟩ ↦
      ⟨m, Subtype.ext hm⟩

variable (e r k) in
/-- The closed integer shifts `r Z^k(ℤ)`: the shifts `r m` with `d m = 0`. -/
def closedShiftLattice : AddSubgroup (shiftLattice X ι r k) :=
  (cocycles ℝ e k).toAddSubgroup.comap (shiftLattice X ι r k).subtype

omit [Fintype X] in
/-- Membership in `r Z^k(ℤ)`. -/
theorem mem_closedShiftLattice {g : shiftLattice X ι r k} :
    g ∈ closedShiftLattice e r k ↔ coboundary e k (g : CubicalCell X ι k → ℝ) = 0 :=
  Iff.rfl

omit [AddCommGroup X] [LinearOrder ι] in
/-- **The box `[0, r)^{k-cells}` is a fundamental domain of the integer shifts.** -/
theorem isAddFundamentalDomain_shiftLattice (hr : 0 < r) :
    IsAddFundamentalDomain (shiftLattice X ι r k)
      (univ.pi fun _ : CubicalCell X ι k ↦ Ico 0 r) := by
  refine .mk' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet fun A ↦ ?_
  obtain ⟨m, hm, hu⟩ := AbelianGauge.existsUnique_add_mul_mem_Ico hr A
  refine ⟨⟨fun b ↦ r * (m b : ℝ), m, rfl⟩, fun b _ ↦ ?_, ?_⟩
  · change r * (m b : ℝ) + A b ∈ Ico 0 r
    rw [add_comm]
    exact hm b
  · rintro ⟨_, m', rfl⟩ hg
    have hm' : m' = m := hu m' fun b ↦ by
      have := hg b (mem_univ b)
      change r * (m' b : ℝ) + A b ∈ Ico 0 r at this
      rwa [add_comm] at this
    subst hm'
    rfl

omit [Fintype X] in
/-- An exact integer cochain has an integer primitive. -/
theorem exists_coboundary_eq (z : coboundaries ℤ e (k + 1)) :
    ∃ m : CubicalCell X ι k → ℤ, coboundary e k m = (z : CubicalCell X ι (k + 1) → ℤ) :=
  LinearMap.mem_range.1 z.2

variable (e r k) in
/-- A representative `r m` of the integer shifts with `d m = z`, for an exact integer
`(k + 1)`-cochain `z`. -/
noncomputable def exactFluxRep (z : coboundaries ℤ e (k + 1)) : shiftLattice X ι r k :=
  ⟨fun b ↦ r * ((exists_coboundary_eq z).choose b : ℝ), _, rfl⟩

omit [Fintype X] in
/-- `d (r k_z) = r z`. -/
theorem coboundary_exactFluxRep (z : coboundaries ℤ e (k + 1)) :
    coboundary e k (exactFluxRep e r k z : CubicalCell X ι k → ℝ) =
      fun σ ↦ r * ((z : CubicalCell X ι (k + 1) → ℤ) σ : ℝ) := by
  change coboundary e k (fun b ↦ r * ((exists_coboundary_eq z).choose b : ℝ)) = _
  rw [coboundary_mul_intCast, (exists_coboundary_eq z).choose_spec]

omit [Fintype X] in
/-- `r m` is congruent to `r k_z` modulo `r Z^k(ℤ)` exactly when `d m = z`. -/
theorem sub_exactFluxRep_mem_iff (hr : r ≠ 0) (m : CubicalCell X ι k → ℤ)
    (z : coboundaries ℤ e (k + 1)) :
    (⟨fun b ↦ r * (m b : ℝ), m, rfl⟩ - exactFluxRep e r k z : shiftLattice X ι r k) ∈
      closedShiftLattice e r k ↔ coboundary e k m = z := by
  rw [mem_closedShiftLattice, AddSubgroup.coe_sub, map_sub, coboundary_exactFluxRep, sub_eq_zero]
  change coboundary e k (fun b ↦ r * (m b : ℝ)) = _ ↔ _
  rw [coboundary_mul_intCast]
  constructor
  · intro h
    funext σ
    have := congrFun h σ
    exact_mod_cast mul_left_cancel₀ hr this
  · intro h
    rw [h]

omit [Fintype X] in
/-- Every integer shift is congruent to exactly one representative `r k_z`. -/
theorem existsUnique_sub_exactFluxRep_mem (hr : r ≠ 0) (g : shiftLattice X ι r k) :
    ∃! z : coboundaries ℤ e (k + 1), g - exactFluxRep e r k z ∈ closedShiftLattice e r k := by
  obtain ⟨_, m, rfl⟩ := g
  refine ⟨⟨coboundary e k m, LinearMap.mem_range_self _ m⟩,
    (sub_exactFluxRep_mem_iff hr m _).2 rfl, fun z hz ↦ ?_⟩
  exact Subtype.ext ((sub_exactFluxRep_mem_iff hr m z).1 hz).symm

/-- **The unfolded fundamental domain** `𝒟₁ = ⋃_z ([0, r)^{k-cells} + r k_z)`: one box for each
exact integer `(k + 1)`-cochain `z = d k_z` is a fundamental domain of the closed integer
shifts. -/
theorem isAddFundamentalDomain_iUnion_exactFluxRep (hr : 0 < r) :
    IsAddFundamentalDomain (closedShiftLattice e r k)
      (⋃ z, exactFluxRep e r k z +ᵥ univ.pi fun _ : CubicalCell X ι k ↦ Ico 0 r) :=
  (isAddFundamentalDomain_shiftLattice hr).iUnion_vadd_of_existsUnique_sub_mem
    (existsUnique_sub_exactFluxRep_mem hr.ne')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- `A ↦ Ξ (d A) A` is invariant under the closed integer shifts. -/
theorem apply_vadd_closedShiftLattice
    {Ξ : (CubicalCell X ι (k + 1) → ℝ) → (CubicalCell X ι k → ℝ) → E}
    (hΞ : ∀ u A (m : CubicalCell X ι k → ℤ), Ξ u (A + fun b ↦ r * (m b : ℝ)) = Ξ u A)
    (h : closedShiftLattice e r k) (A : CubicalCell X ι k → ℝ) :
    Ξ (coboundary e k (h +ᵥ A)) (h +ᵥ A) = Ξ (coboundary e k A) A := by
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := h
  have hm' : coboundary e k (fun b ↦ r * (m b : ℝ)) = 0 := hm
  change Ξ (coboundary e k ((fun b ↦ r * (m b : ℝ)) + A)) ((fun b ↦ r * (m b : ℝ)) + A) = _
  rw [map_add, hm', zero_add, add_comm (fun b ↦ r * (m b : ℝ)) A, hΞ]

omit [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Shifting by the representative `r k_z` turns `Ξ (d A) A` into `Ξ (d A + r z) A`. -/
theorem apply_exactFluxRep_vadd
    {Ξ : (CubicalCell X ι (k + 1) → ℝ) → (CubicalCell X ι k → ℝ) → E}
    (hΞ : ∀ u A (m : CubicalCell X ι k → ℤ), Ξ u (A + fun b ↦ r * (m b : ℝ)) = Ξ u A)
    (z : coboundaries ℤ e (k + 1)) (A : CubicalCell X ι k → ℝ) :
    Ξ (coboundary e k (exactFluxRep e r k z +ᵥ A)) (exactFluxRep e r k z +ᵥ A) =
      Ξ (coboundary e k A + fun σ ↦ r * ((z : CubicalCell X ι (k + 1) → ℤ) σ : ℝ)) A := by
  change Ξ (coboundary e k ((exactFluxRep e r k z : CubicalCell X ι k → ℝ) + A))
    ((exactFluxRep e r k z : CubicalCell X ι k → ℝ) + A) = _
  rw [map_add, coboundary_exactFluxRep, add_comm _ (coboundary e k A), add_comm _ A]
  exact hΞ _ A _

/-- **Gauge unfolding** ([RR1, §3.3]): the sum over the exact integer fluxes `z` of the box
integrals of `Ξ (d A + r z) A` is the integral of `Ξ (d A) A` over any fundamental domain of the
closed integer shifts on which it is integrable, when `Ξ u A` is invariant under `A ↦ A + r m`. -/
theorem tsum_setIntegral_box_eq_setIntegral (hr : 0 < r)
    {Ξ : (CubicalCell X ι (k + 1) → ℝ) → (CubicalCell X ι k → ℝ) → E}
    (hΞ : ∀ u A (m : CubicalCell X ι k → ℤ), Ξ u (A + fun b ↦ r * (m b : ℝ)) = Ξ u A)
    {t : Set (CubicalCell X ι k → ℝ)} (ht : IsAddFundamentalDomain (closedShiftLattice e r k) t)
    (hint : IntegrableOn (fun A ↦ Ξ (coboundary e k A) A) t) :
    ∑' z : coboundaries ℤ e (k + 1), ∫ A in univ.pi fun _ ↦ Ico 0 r,
        Ξ (coboundary e k A + fun σ ↦ r * ((z : CubicalCell X ι (k + 1) → ℤ) σ : ℝ)) A =
      ∫ A in t, Ξ (coboundary e k A) A := by
  rw [(isAddFundamentalDomain_shiftLattice hr).setIntegral_eq_tsum_of_existsUnique_sub_mem ht
    (existsUnique_sub_exactFluxRep_mem hr.ne') (fun h A ↦ apply_vadd_closedShiftLattice hΞ h A)
    hint]
  exact tsum_congr fun z ↦
    integral_congr_ae (ae_of_all _ fun A ↦ (apply_exactFluxRep_vadd hΞ z A).symm)

end Unfolding

section Torus

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}

/-! ### The twist connection and the frame of the closed cochains -/

variable (n r) in
/-- **The twist connection** `H_θ = ∑_μ θ_μ r / (2π n_μ) 1_μ`, the constant `1`-cochain with
value `θ_μ r / (2π n_μ)` on the links of direction `μ` ([RR1] eq:external-twist, `r = 2π/q`). -/
noncomputable def twistConnection : (ι → ℝ) →ₗ[ℝ] CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ where
  toFun θ b := ∑ μ ∈ (b.dirs : Finset ι), θ μ * r / (2 * π * n μ)
  map_add' θ θ' := by
    ext b
    simp only [Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]
  map_smul' c θ := by
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [LinearOrder ι] [Fintype ι] [∀ i, NeZero (n i)] in
/-- The twist connection on a link of direction `μ` is `θ_μ r / (2π n_μ)`. -/
theorem twistConnection_apply (θ : ι → ℝ) (b : CubicalCell (∀ i, ZMod (n i)) ι 1) :
    twistConnection n r θ b = ∑ μ ∈ (b.dirs : Finset ι), θ μ * r / (2 * π * n μ) :=
  rfl

omit [LinearOrder ι] [Fintype ι] [∀ i, NeZero (n i)] in
/-- The twist connection is a constant cochain. -/
theorem twistConnection_eq_funLeft (θ : ι → ℝ) :
    twistConnection n r θ = LinearMap.funLeft ℝ ℝ CubicalCell.dirs
      (fun I : Set.powersetCard ι 1 ↦ ∑ μ ∈ (I : Finset ι), θ μ * r / (2 * π * n μ)) :=
  rfl

omit [LinearOrder ι] [Fintype ι] [∀ i, NeZero (n i)] in
/-- The value of the twist connection on the link `(x, μ)`. -/
theorem twistConnection_linkEquiv (θ : ι → ℝ) (x : ∀ i, ZMod (n i)) (μ : ι) :
    twistConnection n r θ (linkEquiv (x, μ)) = θ μ * r / (2 * π * n μ) := by
  simp only [twistConnection_apply, linkEquiv_apply, Set.powersetCard.val_ofCard,
    Finset.sum_singleton]

omit [∀ i, NeZero (n i)] in
/-- The twist connection is closed. -/
theorem coboundary_twistConnection (θ : ι → ℝ) :
    coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (twistConnection n r θ) = 0 := by
  rw [twistConnection_eq_funLeft]
  exact coboundary_funLeft_dirs _

/-- The twist connection is orthogonal to the exact cochains. -/
theorem coboundary_dotProduct_twistConnection (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ)
    (θ : ι → ℝ) :
    coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ ⬝ᵥ
      twistConnection n r θ = 0 := by
  rw [twistConnection_eq_funLeft, dotProduct]
  simp only [LinearMap.funLeft_apply]
  exact sum_coboundary_mul_funLeft_dirs χ
    (fun I : Set.powersetCard ι 1 ↦ ∑ μ ∈ (I : Finset ι), θ μ * r / (2 * π * n μ))

/-- `⟨H_θ, H_θ'⟩ = V ∑_μ θ_μ θ'_μ (r / (2π n_μ))²`: each direction has `V` links. -/
theorem twistConnection_dotProduct_twistConnection (θ θ' : ι → ℝ) :
    twistConnection n r θ ⬝ᵥ twistConnection n r θ' =
      Fintype.card (∀ i, ZMod (n i)) * ∑ μ, θ μ * θ' μ * (r / (2 * π * n μ)) ^ 2 := by
  rw [dotProduct, ← Equiv.sum_comp linkEquiv, Fintype.sum_prod_type]
  simp only [twistConnection_linkEquiv]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- The periods of the twist connection: `r θ_μ / (2π)` through the coordinate circles. -/
theorem periods_twistConnection (θ : ι → ℝ) (μ : ι) :
    periods 0 (twistConnection n r θ) (Set.powersetCard.ofSingleton μ) = r * θ μ / (2 * π) := by
  rw [twistConnection_eq_funLeft, periods_funLeft_dirs]
  have h1 : ((Set.powersetCard.ofSingleton μ : Set.powersetCard ι 1) : Finset ι) = {μ} := rfl
  have hn : (n μ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  simp only [h1, Finset.prod_singleton, Finset.sum_singleton]
  field_simp

variable (n r) in
/-- **The frame of the closed `1`-cochains**: `r d 1_x` for the vertices `x ≠ 0`, a basis of the
exact cochains `V_g`, and `H_{e_μ} = r / (2π n_μ) 1_μ`, a basis of the harmonic ones `V_h`. -/
noncomputable def zeroFluxFrame :
    ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ :=
  Sum.elim (fun x ↦ r • coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
      (vertexIndicator ℝ (x : ∀ i, ZMod (n i))))
    fun μ ↦ twistConnection n r (Pi.single μ 1)

/-- A combination of the frame: a gauge part and a twist connection. -/
theorem sum_smul_zeroFluxFrame (s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) :
    ∑ i, s i • zeroFluxFrame n r i =
      ∑ x, s (.inl x) • r • coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
        (vertexIndicator ℝ (x : ∀ i, ZMod (n i))) +
        twistConnection n r (fun μ ↦ s (.inr μ)) := by
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl ?_
  have h : (fun μ ↦ s (.inr μ)) = ∑ μ, s (.inr μ) • (Pi.single μ 1 : ι → ℝ) := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  simp only [map_smul]
  rfl

/-- The gauge part of a combination of the frame is exact. -/
theorem sum_smul_gauge_eq_coboundary (s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) → ℝ) :
    ∑ x, s x • r • coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
        (vertexIndicator ℝ (x : ∀ i, ZMod (n i))) =
      coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
        (∑ x, (s x * r) • vertexIndicator ℝ (x : ∀ i, ZMod (n i))) := by
  simp only [map_sum, coboundary_smul, smul_smul]

/-- The frame consists of closed cochains. -/
theorem zeroFluxFrame_mem_cocycles (i : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι) :
    zeroFluxFrame n r i ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 := by
  rw [mem_cocycles_iff]
  rcases i with x | μ
  · simp [zeroFluxFrame]
  · exact coboundary_twistConnection _

/-- A combination of the frame is closed. -/
theorem sum_smul_zeroFluxFrame_mem_cocycles (s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) :
    ∑ i, s i • zeroFluxFrame n r i ∈
      cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (zeroFluxFrame_mem_cocycles i)

/-- **The frame is linearly independent.** -/
theorem eq_zero_of_sum_smul_zeroFluxFrame_eq_zero (hr : r ≠ 0)
    {s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ} (hs : ∑ i, s i • zeroFluxFrame n r i = 0) :
    s = 0 := by
  rw [sum_smul_zeroFluxFrame, sum_smul_gauge_eq_coboundary] at hs
  set χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ :=
    ∑ x : ({0}ᶜ : Finset (∀ i, ZMod (n i))),
      (s (.inl x) * r) • vertexIndicator ℝ (x : ∀ i, ZMod (n i))
    with hχ
  have htw : twistConnection n r (fun μ ↦ s (.inr μ)) = 0 := by
    have hd := disjoint_coboundaries_harmonic (K := ℝ) (n := n) (k := 1)
    rw [Submodule.disjoint_def] at hd
    have hh : twistConnection n r (fun μ ↦ s (.inr μ)) ∈ LinearMap.range
        (LinearMap.funLeft ℝ ℝ (CubicalCell.dirs (X := ∀ i, ZMod (n i)) (ι := ι) (k := 1))) := by
      rw [twistConnection_eq_funLeft]
      exact LinearMap.mem_range_self _ _
    have hc : twistConnection n r (fun μ ↦ s (.inr μ)) ∈
        coboundaries ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 := by
      rw [eq_neg_of_add_eq_zero_right hs]
      exact neg_mem (LinearMap.mem_range_self _ χ)
    exact hd _ hc hh
  have hθ : ∀ μ, s (.inr μ) = 0 := fun μ ↦ by
    have h := congrFun htw (linkEquiv (0, μ))
    rw [twistConnection_linkEquiv, Pi.zero_apply] at h
    have hn : (n μ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have h2 : (2 * π * n μ : ℝ) ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left h2, mul_eq_zero, or_iff_left hr] at h
    exact h
  rw [htw, add_zero] at hs
  obtain ⟨c, hc⟩ := (mem_cocycles_zero_iff (closure_range_single_zmod n)).1
    (show χ ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 from hs)
  have hc0 : c = 0 := by
    have h := sum_smul_vertexIndicator_apply_zero (ι := ι) (R := ℝ) fun x ↦ s (.inl x) * r
    rw [← hχ, hc] at h
    exact h
  funext i
  rcases i with x | μ
  · have h := sum_smul_vertexIndicator_apply (ι := ι) (R := ℝ) (fun x ↦ s (.inl x) * r) x
    rw [← hχ, hc, hc0] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hr
  · exact hθ μ

/-- **The frame spans the closed cochains**: a closed real `1`-cochain is `d χ` plus a constant
cochain (`CubicalCochain.cocycles_eq_coboundaries_sup_harmonic`), and `d χ` is a combination of
the `d 1_x`, `x ≠ 0`. -/
theorem exists_sum_smul_zeroFluxFrame_eq (hr : r ≠ 0) {a : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ}
    (ha : a ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1) :
    ∃ s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ, ∑ i, s i • zeroFluxFrame n r i = a := by
  rw [cocycles_eq_coboundaries_sup_harmonic] at ha
  obtain ⟨a₁, ha₁, a₂, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨χ, rfl⟩ := LinearMap.mem_range.1 ha₁
  refine ⟨Sum.elim (fun x ↦ (χ (vertexEquiv (x : ∀ i, ZMod (n i))) - χ (vertexEquiv 0)) / r)
    fun μ ↦ c (Set.powersetCard.ofSingleton μ) * (2 * π * n μ) / r, ?_⟩
  rw [sum_smul_zeroFluxFrame, coboundaryₗ_apply, coboundary_zero_eq_sum_vertexIndicator _ χ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_) ?_
  · rw [Sum.elim_inl, smul_smul, div_mul_cancel₀ _ hr]
  · ext b
    obtain ⟨μ, hμ⟩ := Set.powersetCard.ofSingleton.surjective b.dirs
    rw [twistConnection_apply, LinearMap.funLeft_apply, ← hμ]
    have h1 : ((Set.powersetCard.ofSingleton μ : Set.powersetCard ι 1) : Finset ι) = {μ} := rfl
    have hn : (n μ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    rw [h1, Finset.sum_singleton, Sum.elim_inr]
    field_simp

/-! ### The parametrization `(s, y) ↦ ∑ᵢ sᵢ vᵢ + g y` -/

section Map

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

variable (n r) in
/-- The parametrization `(s, y) ↦ ∑ᵢ sᵢ vᵢ + g y` of the `1`-cochains by the coordinates in the
frame of the closed cochains and a parametrization `g` of the transverse ones. -/
noncomputable def zeroFluxMap (g : F →ₗ[ℝ] CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) :
    ((({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F) →ₗ[ℝ]
      CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ where
  toFun p := ∑ i, p.1 i • zeroFluxFrame n r i + g p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul,
      RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul]

/-- The parametrization in coordinates. -/
theorem zeroFluxMap_apply (g : F →ₗ[ℝ] CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ)
    (p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F) :
    zeroFluxMap n r g p = ∑ i, p.1 i • zeroFluxFrame n r i + g p.2 :=
  rfl

variable {g : F →ₗ[ℝ] CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ}

/-- The parametrization is injective: `V_g`, `V_h` and `V_t` are independent. -/
theorem injective_zeroFluxMap (hr : r ≠ 0)
    (hg : LinearMap.range g =
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1))
    (hginj : Function.Injective g) : Function.Injective (zeroFluxMap n r g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨s, y⟩ h
  change ∑ i, s i • zeroFluxFrame n r i + g y = 0 at h
  have hdisj := (isCompl_cocycles_range_codiff (K := ℝ)
    (e := fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k := 1)).disjoint
  rw [Submodule.disjoint_def] at hdisj
  have hb : g y ∈ LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1) :=
    hg ▸ LinearMap.mem_range_self g y
  have hb0 : g y = 0 := by
    refine hdisj _ ?_ hb
    rw [eq_neg_of_add_eq_zero_right h]
    exact neg_mem (sum_smul_zeroFluxFrame_mem_cocycles s)
  have hy : y = 0 := hginj (by rw [hb0, map_zero])
  rw [hb0, add_zero] at h
  rw [eq_zero_of_sum_smul_zeroFluxFrame_eq_zero hr h, hy]
  rfl

/-- The parametrization is surjective: `C¹ = ker d ⊕ range d*`. -/
theorem surjective_zeroFluxMap (hr : r ≠ 0)
    (hg : LinearMap.range g =
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1)) :
    Function.Surjective (zeroFluxMap n r g) := by
  intro A
  have htop := (isCompl_cocycles_range_codiff (K := ℝ)
    (e := fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k := 1)).sup_eq_top
  have hA : A ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 ⊔
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hA
  rw [← hg] at hb
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨s, rfl⟩ := exists_sum_smul_zeroFluxFrame_eq hr ha
  exact ⟨(s, y), rfl⟩

variable (n r) in
/-- The parametrization `(s, y) ↦ ∑ᵢ sᵢ vᵢ + g y` as a linear equivalence, for an injective `g`
onto the transverse cochains `V_t = range d*`: `C¹ = V_g ⊕ V_h ⊕ V_t`. -/
noncomputable def zeroFluxCoord (hr : r ≠ 0) (g : F →ₗ[ℝ] CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ)
    (hg : LinearMap.range g =
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1))
    (hginj : Function.Injective g) :
    ((({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F) ≃ₗ[ℝ]
      CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ :=
  LinearEquiv.ofBijective (zeroFluxMap n r g)
    ⟨injective_zeroFluxMap hr hg hginj, surjective_zeroFluxMap hr hg⟩

/-- The parametrization of a closed cochain. -/
theorem zeroFluxMap_zero_snd (s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) :
    zeroFluxMap n r g (s, 0) = ∑ i, s i • zeroFluxFrame n r i := by
  rw [zeroFluxMap_apply, map_zero, add_zero]

/-- **The coordinates of a closed integer cochain**: `r m` has harmonic coordinates
`2π w_μ(m)`, `w_μ(m)` the period of `m` along the direction `μ`. -/
theorem exists_zeroFluxMap_eq_intCast (hr : r ≠ 0) {m : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℤ}
    (hm : coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 m = 0) :
    ∃ σ : ({0}ᶜ : Finset (∀ i, ZMod (n i))) → ℝ,
      zeroFluxMap n r g (Sum.elim σ fun μ ↦
        2 * π * ((periods 0 m (Set.powersetCard.ofSingleton μ) : ℤ) : ℝ), 0) =
        fun b ↦ r * (m b : ℝ) := by
  have ha : (fun b ↦ r * (m b : ℝ)) - twistConnection n r
      (fun μ ↦ 2 * π * ((periods 0 m (Set.powersetCard.ofSingleton μ) : ℤ) : ℝ)) ∈
      cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 := by
    rw [mem_cocycles_iff, map_sub, coboundary_mul_intCast, hm, coboundary_twistConnection,
      sub_zero]
    ext
    simp
  have hper : periods 0 ((fun b ↦ r * (m b : ℝ)) - twistConnection n r
      (fun μ ↦ 2 * π * ((periods 0 m (Set.powersetCard.ofSingleton μ) : ℤ) : ℝ))) = 0 := by
    ext I
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [map_sub, Pi.sub_apply, periods_twistConnection, Pi.zero_apply, sub_eq_zero,
      periods_apply, periods_apply]
    push_cast
    rw [← Finset.mul_sum]
    field_simp
  obtain ⟨χ, hχ⟩ := LinearMap.mem_range.1 ((mem_coboundaries_iff_periods_eq_zero ha).2 hper)
  refine ⟨fun x ↦ (χ (vertexEquiv (x : ∀ i, ZMod (n i))) - χ (vertexEquiv 0)) / r, ?_⟩
  rw [zeroFluxMap_zero_snd, sum_smul_zeroFluxFrame]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h : ∑ x : ({0}ᶜ : Finset (∀ i, ZMod (n i))),
      ((χ (vertexEquiv (x : ∀ i, ZMod (n i))) - χ (vertexEquiv 0)) / r) • r •
        coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
          (vertexIndicator ℝ (x : ∀ i, ZMod (n i))) =
      (fun b ↦ r * (m b : ℝ)) - twistConnection n r
        (fun μ ↦ 2 * π * ((periods 0 m (Set.powersetCard.ofSingleton μ) : ℤ) : ℝ)) := by
    rw [← hχ, coboundaryₗ_apply, coboundary_zero_eq_sum_vertexIndicator _ χ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul, div_mul_cancel₀ _ hr]
  rw [h, sub_add_cancel]

/-- **The coordinates of an exact integer cochain** `d l` are `l x - l 0`. -/
theorem zeroFluxMap_coboundary_intCast (l : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℤ) :
    zeroFluxMap n r g (Sum.elim (fun x ↦
        ((l (vertexEquiv (x : ∀ i, ZMod (n i))) - l (vertexEquiv 0) : ℤ) : ℝ)) 0, 0) =
      fun b ↦ r * ((coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 l b : ℤ) : ℝ) := by
  rw [zeroFluxMap_zero_snd, sum_smul_zeroFluxFrame, ← coboundary_mul_intCast,
    coboundary_zero_eq_sum_vertexIndicator _ (fun c ↦ r * (l c : ℝ))]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  rw [show (fun _ : ι ↦ (0 : ℝ)) = 0 from rfl, (twistConnection n r).map_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

end Map

/-! ### The zero-flux fundamental domain -/

variable (n r) in
/-- The gauge cell `ℱ_g = {r ∑_{x ≠ 0} t_x d 1_x : 0 ≤ t_x < 1}`. -/
def gaugeCell : Set (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) :=
  (fun s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) → ℝ ↦ ∑ x, s x • r •
    coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
      (vertexIndicator ℝ (x : ∀ i, ZMod (n i)))) '' univ.pi fun _ ↦ Ico 0 1

variable (n r) in
/-- The harmonic cell `ℱ_h = {H_θ : θ ∈ [-π, π)^ι}`. -/
noncomputable def twistCell : Set (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) :=
  twistConnection n r '' univ.pi fun _ ↦ Ico (-π) π

variable (n r) in
/-- **The zero-flux domain** `𝒟₂ = ℱ_g + ℱ_h + V_t` of [RR1, §3.3], `V_t = range d*` the
transverse cochains. -/
noncomputable def zeroFluxDomain : Set (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) :=
  gaugeCell n r + twistCell n r +
    (LinearMap.range (codiffₗ ℝ (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1) :
      Set (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ))

variable (n) in
/-- The coordinate box `[0, 1)^{x ≠ 0} × [-π, π)^ι` of the zero-flux domain. -/
noncomputable def zeroFluxBox : Set (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) :=
  univ.pi (Sum.elim (fun _ ↦ Ico 0 1) fun _ ↦ Ico (-π) π)

section Domain

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
  {g : F →ₗ[ℝ] CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ}

/-- A point of the parametrization lies in `𝒟₂` exactly when its frame coordinates lie in the
coordinate box. -/
theorem zeroFluxMap_mem_zeroFluxDomain_iff (hr : r ≠ 0)
    (hg : LinearMap.range g =
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1))
    (hginj : Function.Injective g) (p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F) :
    zeroFluxMap n r g p ∈ zeroFluxDomain n r ↔ p.1 ∈ zeroFluxBox n := by
  constructor
  · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, _, ⟨θ, hθ, rfl⟩, rfl⟩, c, hc, hp⟩
    rw [SetLike.mem_coe, ← hg] at hc
    obtain ⟨y, rfl⟩ := hc
    have hq : zeroFluxMap n r g (Sum.elim s θ, y) = zeroFluxMap n r g p := by
      rw [zeroFluxMap_apply, sum_smul_zeroFluxFrame]
      exact hp
    rw [← injective_zeroFluxMap hr hg hginj hq]
    rintro (x | μ) -
    · exact hs x (mem_univ x)
    · exact hθ μ (mem_univ μ)
  · intro hp
    refine ⟨_, ⟨_, ⟨fun x ↦ p.1 (.inl x), fun x _ ↦ hp (.inl x) (mem_univ _), rfl⟩, _,
      ⟨fun μ ↦ p.1 (.inr μ), fun μ _ ↦ hp (.inr μ) (mem_univ _), rfl⟩, rfl⟩, g p.2, ?_, ?_⟩
    · rw [SetLike.mem_coe, ← hg]
      exact LinearMap.mem_range_self g p.2
    · rw [zeroFluxMap_apply, sum_smul_zeroFluxFrame]

end Domain

/-- **The zero-flux domain is a fundamental domain** of the closed integer shifts `r Z¹(ℤ)`
([RR1, §3.3]): every `1`-cochain has exactly one closed integer shift into
`ℱ_g + ℱ_h + V_t`. -/
theorem isAddFundamentalDomain_zeroFluxDomain (hr : 0 < r) :
    IsAddFundamentalDomain
      (closedShiftLattice (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1)
      (zeroFluxDomain n r) := by
  set g := (LinearMap.range
    (codiffₗ ℝ (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1)).subtype
  have hg : LinearMap.range g =
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1) :=
    Submodule.range_subtype _
  have hginj : Function.Injective g := Subtype.val_injective
  set L := zeroFluxCoord n r hr.ne' g hg hginj
  have hL : ∀ p, L p = zeroFluxMap n r g p := fun _ ↦ rfl
  have hmem : ∀ p, L p ∈ zeroFluxDomain n r ↔ p.1 ∈ zeroFluxBox n := fun p ↦
    zeroFluxMap_mem_zeroFluxDomain_iff hr.ne' hg hginj p
  have hdom : zeroFluxDomain n r = (fun A ↦ (L.symm A).1) ⁻¹' zeroFluxBox n := by
    ext A
    rw [mem_preimage, ← hmem, L.apply_symm_apply]
  have hint : ∀ m : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℤ,
      (⟨fun b ↦ r * (m b : ℝ), m, rfl⟩ : shiftLattice (∀ i, ZMod (n i)) ι r 1) ∈
        closedShiftLattice (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 ↔
        coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 m = 0 := fun m ↦ by
    rw [mem_closedShiftLattice]
    change coboundary _ 1 (fun b ↦ r * (m b : ℝ)) = 0 ↔ _
    rw [coboundary_mul_intCast]
    constructor
    · intro h
      funext σ
      have := congrFun h σ
      simp only [Pi.zero_apply, mul_eq_zero, hr.ne', false_or, Int.cast_eq_zero] at this
      exact this
    · intro h
      rw [h]
      funext σ
      simp
  have hpi : -π + 2 * π = π := by ring
  -- uniqueness: a closed integer shift keeping a point of the domain in the domain is zero
  have hU : ∀ p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × _, p.1 ∈ zeroFluxBox n →
      ∀ h : closedShiftLattice (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1,
        h +ᵥ L p ∈ zeroFluxDomain n r → h = 0 := by
    rintro ⟨s, y⟩ hs ⟨⟨_, m, rfl⟩, hm⟩ hmem'
    have hm' := (hint m).1 hm
    obtain ⟨σ, hσ⟩ := exists_zeroFluxMap_eq_intCast (g := g) hr.ne' hm'
    change (fun b ↦ r * (m b : ℝ)) + L (s, y) ∈ zeroFluxDomain n r at hmem'
    rw [← show L (Sum.elim σ fun μ ↦
      2 * π * ((periods 0 m (Set.powersetCard.ofSingleton μ) : ℤ) : ℝ), 0) = _ from hσ,
      ← map_add, hmem] at hmem'
    have hper : ∀ μ, periods 0 m (Set.powersetCard.ofSingleton μ) = 0 := fun μ ↦ by
      have h₀ := hs (.inr μ) (mem_univ _)
      have h₁ := hmem' (.inr μ) (mem_univ _)
      simp only [Prod.fst_add, Pi.add_apply, Sum.elim_inr] at h₀ h₁
      refine (existsUnique_add_zsmul_mem_Ico two_pi_pos (s (.inr μ)) (-π)).unique ?_ ?_
      · rw [hpi, zsmul_eq_mul]
        convert h₁ using 1
        ring
      · rw [hpi, zero_smul, add_zero]
        exact h₀
    have hper' : periods 0 m = 0 := by
      ext I
      obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
      exact hper μ
    obtain ⟨l, rfl⟩ := LinearMap.mem_range.1 ((mem_coboundaries_iff_periods_eq_zero hm').2 hper')
    have hl := zeroFluxMap_coboundary_intCast (r := r) (g := g) l
    have hmem'' : zeroFluxMap n r g ((Sum.elim (fun x : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ↦
        ((l (vertexEquiv (x : ∀ i, ZMod (n i))) - l (vertexEquiv 0) : ℤ) : ℝ)) (0 : ι → ℝ), 0) +
        (s, y)) ∈ zeroFluxDomain n r := by
      rw [map_add, hl]
      have := hmem'
      rwa [← hmem, map_add, coboundaryₗ_apply, show L (Sum.elim σ fun μ ↦
        2 * π * ((periods 0 (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 l)
          (Set.powersetCard.ofSingleton μ) : ℤ) : ℝ), 0) = _ from hσ] at this
    rw [← hL, hmem] at hmem''
    have hl0 : ∀ x : ({0}ᶜ : Finset (∀ i, ZMod (n i))),
        l (vertexEquiv (x : ∀ i, ZMod (n i))) - l (vertexEquiv 0) = 0 := fun x ↦ by
      have h₀ := hs (.inl x) (mem_univ _)
      have h₁ := hmem'' (.inl x) (mem_univ _)
      simp only [Prod.fst_add, Pi.add_apply, Sum.elim_inl] at h₁
      refine (existsUnique_add_zsmul_mem_Ico one_pos (s (.inl x)) 0).unique ?_ ?_
      · rw [zero_add, zsmul_eq_mul, mul_one]
        convert h₁ using 1
        ring
      · rw [zero_add, zero_smul, add_zero]
        exact h₀
    have hzero : (fun b ↦ r * ((coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 l b
        : ℤ) : ℝ)) = 0 := by
      rw [← hl]
      simp only [hl0, Int.cast_zero]
      rw [show (Sum.elim (fun _ ↦ (0 : ℝ)) 0 : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ)) = 0
        from funext fun i ↦ by rcases i <;> rfl, Prod.mk_zero_zero, map_zero]
    exact Subtype.ext (Subtype.ext hzero)
  refine .mk' ?_ fun A ↦ ?_
  · have hbox : MeasurableSet (zeroFluxBox n) :=
      MeasurableSet.univ_pi fun i ↦ by rcases i with _ | _ <;> exact measurableSet_Ico
    have hmeas : Measurable fun A ↦ (L.symm A).1 :=
      ((LinearMap.fst ℝ _ _) ∘ₗ L.symm.toLinearMap).continuous_of_finiteDimensional.measurable
    rw [hdom]
    exact (hbox.preimage hmeas).nullMeasurableSet
  obtain ⟨⟨s, y⟩, rfl⟩ := L.surjective A
  -- the harmonic coordinates: a seam cochain
  choose j hj using fun μ ↦ (existsUnique_add_zsmul_mem_Ico two_pi_pos (s (.inr μ)) (-π)).exists
  set m₁ : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℤ :=
    seam (fun I : Set.powersetCard ι 1 ↦ ∑ μ ∈ (I : Finset ι), j μ) with hm₁def
  have hm₁ : coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 m₁ = 0 :=
    coboundary_seam _
  have hp₁ : ∀ μ, periods 0 m₁ (Set.powersetCard.ofSingleton μ) = j μ := fun μ ↦ by
    rw [hm₁def, periods_seam]
    exact Finset.sum_singleton _ _
  obtain ⟨σ₁, hσ₁⟩ := exists_zeroFluxMap_eq_intCast (g := g) hr.ne' hm₁
  simp only [hp₁] at hσ₁
  -- the gauge coordinates: a coboundary
  choose l hl using fun x : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ↦
    (existsUnique_add_zsmul_mem_Ico one_pos (s (.inl x) + σ₁ x) 0).exists
  set l₀ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℤ :=
    ∑ x : ({0}ᶜ : Finset (∀ i, ZMod (n i))), l x • vertexIndicator ℤ (x : ∀ i, ZMod (n i))
    with hl₀def
  set m₂ := coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 l₀
  have hm₂ : coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 m₂ = 0 :=
    coboundary_coboundary _
  have hσ₂ := zeroFluxMap_coboundary_intCast (r := r) (g := g) l₀
  have hl₀ : ∀ x : ({0}ᶜ : Finset (∀ i, ZMod (n i))),
      l₀ (vertexEquiv (x : ∀ i, ZMod (n i))) - l₀ (vertexEquiv 0) = l x := fun x ↦ by
    rw [hl₀def, sum_smul_vertexIndicator_apply, sum_smul_vertexIndicator_apply_zero, sub_zero]
  simp only [hl₀] at hσ₂
  have hm : coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (m₁ + m₂) = 0 := by
    rw [map_add, hm₁, hm₂, add_zero]
  set h₀ : closedShiftLattice (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r 1 :=
    ⟨⟨fun b ↦ r * ((m₁ + m₂) b : ℝ), m₁ + m₂, rfl⟩, (hint _).2 hm⟩
  have hsum : h₀ +ᵥ L (s, y) = L ((Sum.elim σ₁ fun μ ↦ 2 * π * (j μ : ℝ), 0) +
      (Sum.elim (fun x ↦ (l x : ℝ)) 0, 0) + (s, y)) := by
    rw [map_add, map_add, show L (Sum.elim σ₁ fun μ ↦ 2 * π * (j μ : ℝ), 0) = _ from hσ₁,
      show L (Sum.elim (fun x ↦ (l x : ℝ)) 0, 0) = _ from hσ₂]
    change (fun b ↦ r * ((m₁ + m₂) b : ℝ)) + L (s, y) = _
    ext b
    change r * ((m₁ b + m₂ b : ℤ) : ℝ) + _ = r * (m₁ b : ℝ) + r * (m₂ b : ℝ) + _
    push_cast
    ring
  have hmem₀ : h₀ +ᵥ L (s, y) ∈ zeroFluxDomain n r := by
    rw [hsum, hmem]
    rintro (x | μ) -
    · have := hl x
      simp only [zero_add, zsmul_eq_mul, mul_one] at this
      simp only [Prod.fst_add, Pi.add_apply, Sum.elim_inl]
      convert this using 1
      ring
    · have := hj μ
      rw [hpi, zsmul_eq_mul] at this
      simp only [Prod.fst_add, Pi.add_apply, Sum.elim_inr, Pi.zero_apply, add_zero]
      convert this using 1
      ring
  refine ⟨h₀, hmem₀, fun h' hh' ↦ ?_⟩
  have hp' : (L.symm (h₀ +ᵥ L (s, y))).1 ∈ zeroFluxBox n := by
    rw [← hmem, L.apply_symm_apply]
    exact hmem₀
  have hzero := hU _ hp' (h' - h₀) (by
    rw [L.apply_symm_apply, vadd_vadd, sub_add_cancel]
    exact hh')
  exact sub_eq_zero.1 hzero

/-! ### The Gram determinant of the frame -/

/-- **The Gram determinant of the gauge directions**: `det ⟨r d 1_x, r d 1_y⟩_{x, y ≠ 0} =
r^{2(V-1)} det′Δ₀ / V`, the squared volume `vol(ℱ_g)²` of [RR1] eq:external-gauge-volume. -/
theorem det_gram_gauge :
    (Matrix.of fun x y : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ↦
        zeroFluxFrame n r (.inl x) ⬝ᵥ zeroFluxFrame n r (.inl y)).det =
      (r ^ 2) ^ (Fintype.card (∀ i, ZMod (n i)) - 1) *
        (scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) /
          Fintype.card (∀ i, ZMod (n i))) := by
  set V := Fintype.card (∀ i, ZMod (n i))
  have hV : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hG : (Matrix.of fun x y : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ↦
      zeroFluxFrame n r (.inl x) ⬝ᵥ zeroFluxFrame n r (.inl y)) = (r ^ 2) •
      (Matrix.of fun x y : (∀ i, ZMod (n i)) ↦
        ∑ b, coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
          (vertexIndicator ℝ x) b *
        coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
          (vertexIndicator ℝ y) b).submatrix
        (Subtype.val : ({0}ᶜ : Finset (∀ i, ZMod (n i))) → _) Subtype.val := by
    ext x y
    simp only [Matrix.of_apply, zeroFluxFrame, Sum.elim_inl, Matrix.smul_apply,
      Matrix.submatrix_apply, smul_eq_mul, dotProduct, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcard : Fintype.card ({0}ᶜ : Finset (∀ i, ZMod (n i))) = V - 1 := by
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton]
  have hdet := card_mul_det_gram_coboundary_vertexIndicator
    (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0
  rw [hG, Matrix.det_smul, hcard]
  congr 1
  rw [eq_div_iff hV, mul_comm]
  exact hdet

/-- **The Gram determinant of the harmonic directions**:
`det ⟨H_{e_μ}, H_{e_ν}⟩ = ∏_μ (r / (2π n_μ))² V`, the squared Jacobian of `θ ↦ H_θ` of [RR1]
eq:external-twist-Jacobian. -/
theorem det_gram_twist :
    (Matrix.of fun μ ν : ι ↦ zeroFluxFrame n r (.inr μ) ⬝ᵥ zeroFluxFrame n r (.inr ν)).det =
      ∏ μ, ((r / (2 * π * n μ)) ^ 2 * Fintype.card (∀ i, ZMod (n i))) := by
  have hG : (Matrix.of fun μ ν : ι ↦ zeroFluxFrame n r (.inr μ) ⬝ᵥ zeroFluxFrame n r (.inr ν)) =
      Matrix.diagonal fun μ ↦ (r / (2 * π * n μ)) ^ 2 * Fintype.card (∀ i, ZMod (n i)) := by
    ext μ ν
    simp only [Matrix.of_apply, zeroFluxFrame, Sum.elim_inr,
      twistConnection_dotProduct_twistConnection]
    rw [Finset.sum_eq_single μ (fun κ _ hκ ↦ by rw [Pi.single_eq_of_ne hκ, zero_mul, zero_mul])
      (by simp), Pi.single_eq_same]
    by_cases h : μ = ν
    · subst h
      rw [Pi.single_eq_same, Matrix.diagonal_apply_eq]
      ring
    · rw [Pi.single_eq_of_ne h, Matrix.diagonal_apply_ne _ h]
      ring
  rw [hG, Matrix.det_diagonal]

/-- **The gauge factor** ([RR1] eq:external-gauge-volume): the square root of the Gram
determinant of the `r d 1_x`, `x ≠ 0`, is `r^{V-1} (det′Δ₀ / V)^{1/2}`; it is the `V_g` factor
of the normalization `√(det Gram)` of the unfolding (`AbelianGauge.det_gram_zeroFluxFrame`). -/
theorem sqrt_det_gram_gauge (hr : 0 < r) :
    √(Matrix.of fun x y : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ↦
        zeroFluxFrame n r (.inl x) ⬝ᵥ zeroFluxFrame n r (.inl y)).det =
      r ^ (Fintype.card (∀ i, ZMod (n i)) - 1) *
        √(scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) /
          Fintype.card (∀ i, ZMod (n i))) := by
  rw [det_gram_gauge, Real.sqrt_mul (by positivity), ← pow_mul, pow_mul',
    Real.sqrt_sq (by positivity)]

/-- **The twist factor** ([RR1] eq:external-twist-Jacobian, in the variable `θ`): the square
root of the Gram determinant of the `H_{e_μ}` is `∏_μ r V^{1/2} / (2π n_μ)`; it is the `V_h`
factor of the normalization `√(det Gram)` of the unfolding
(`AbelianGauge.det_gram_zeroFluxFrame`). -/
theorem sqrt_det_gram_twist (hr : 0 < r) :
    √(Matrix.of fun μ ν : ι ↦ zeroFluxFrame n r (.inr μ) ⬝ᵥ zeroFluxFrame n r (.inr ν)).det =
      ∏ μ, (r * √(Fintype.card (∀ i, ZMod (n i))) / (2 * π * n μ)) := by
  rw [det_gram_twist, Real.sqrt_prod _ fun μ _ ↦ by positivity]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  have hn : (0 : ℝ) < n μ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- **The Gram determinant of the frame** factors over `V_g ⊕ V_h`. -/
theorem det_gram_zeroFluxFrame :
    (Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det =
      (r ^ 2) ^ (Fintype.card (∀ i, ZMod (n i)) - 1) *
        (scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) /
          Fintype.card (∀ i, ZMod (n i))) *
        ∏ μ, ((r / (2 * π * n μ)) ^ 2 * Fintype.card (∀ i, ZMod (n i))) := by
  have hG : (Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j) =
      Matrix.fromBlocks
        (Matrix.of fun x y : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ↦
          zeroFluxFrame n r (.inl x) ⬝ᵥ zeroFluxFrame n r (.inl y)) 0 0
        (Matrix.of fun μ ν : ι ↦ zeroFluxFrame n r (.inr μ) ⬝ᵥ zeroFluxFrame n r (.inr ν)) := by
    ext (x | μ) (y | ν)
    · rfl
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zeroFluxFrame,
        Sum.elim_inl, Sum.elim_inr, smul_dotProduct, coboundary_dotProduct_twistConnection,
        smul_zero]
    · rw [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, dotProduct_comm]
      simp only [zeroFluxFrame, Sum.elim_inl, Sum.elim_inr, smul_dotProduct,
        coboundary_dotProduct_twistConnection, smul_zero]
    · rfl
  rw [hG, Matrix.det_fromBlocks_zero₂₁, det_gram_gauge, det_gram_twist]

/-- The Gram determinant of the frame is positive. -/
theorem det_gram_zeroFluxFrame_pos (hr : r ≠ 0) :
    0 < (Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det := by
  rw [det_gram_zeroFluxFrame]
  have hD := scalarReducedDet_pos (closure_range_single_zmod n)
  have hV : (0 : ℝ) < Fintype.card (∀ i, ZMod (n i)) := Nat.cast_pos.2 Fintype.card_pos
  refine mul_pos (mul_pos (pow_pos (by positivity) _) (div_pos hD hV))
    (Finset.prod_pos fun μ _ ↦ mul_pos ?_ hV)
  have hn : (n μ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  positivity

/-! ### Unfolding the zero-flux sector -/

/-- The torus `∏ᵢ ℤ/nᵢ` has `∏ᵢ nᵢ` sites. -/
theorem card_pi_zmod_eq_prod : (Fintype.card (∀ i, ZMod (n i)) : ℝ) = ∏ μ, (n μ : ℝ) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [ZMod.card]

/-- **Volume of the zero-flux cell in three dimensions**: for `|ι| = 3` the square root of the
Gram determinant of the frame is `r^{V+2} (det′Δ₀)^{1/2} / (2π)³`. -/
theorem sqrt_det_gram_zeroFluxFrame_of_card_eq_three (hι : Fintype.card ι = 3) (hr : 0 < r) :
    √(Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det =
      r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
        √(scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i)))) / (2 * π) ^ 3 := by
  rw [det_gram_zeroFluxFrame]
  have hD := (scalarReducedDet_pos (closure_range_single_zmod n)).le
  have hVpos : 0 < Fintype.card (∀ i, ZMod (n i)) := Fintype.card_pos
  have hVn := card_pi_zmod_eq_prod (n := n)
  have hprod : ∏ μ, ((r / (2 * π * n μ)) ^ 2 * (Fintype.card (∀ i, ZMod (n i)) : ℝ)) =
      r ^ 6 * Fintype.card (∀ i, ZMod (n i)) / (2 * π) ^ 6 := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, ← hVn]
    simp only [Finset.prod_const, Finset.card_univ, hι]
    have hV : (Fintype.card (∀ i, ZMod (n i)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hVpos.ne'
    field_simp
  rw [hprod]
  obtain ⟨V', hV'⟩ : ∃ V', Fintype.card (∀ i, ZMod (n i)) = V' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hVpos).symm⟩
  rw [hV', Nat.add_sub_cancel]
  rw [show (r ^ 2) ^ V' * (scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) /
      ((V' + 1 : ℕ) : ℝ)) * (r ^ 6 * ((V' + 1 : ℕ) : ℝ) / (2 * π) ^ 6) =
      (r ^ (V' + 1 + 2) * √(scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i)))) /
        (2 * π) ^ 3) ^ 2 by
    rw [div_pow, mul_pow (r ^ (V' + 1 + 2)), Real.sq_sqrt hD]
    have : ((V' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring]
  exact Real.sqrt_sq (by positivity)

/-- The integrand at a point `∑ᵢ sᵢ vᵢ + A₀`: only `A₀` and the harmonic coordinates enter. -/
theorem apply_sum_smul_zeroFluxFrame_add {E : Type*}
    {Ξ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) → E}
    (hΞ : ∀ u A (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      Ξ u (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) = Ξ u A)
    (s : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) (A₀ : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) :
    Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1
        (∑ i, s i • zeroFluxFrame n r i + A₀)) (∑ i, s i • zeroFluxFrame n r i + A₀) =
      Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A₀)
        (A₀ + twistConnection n r (fun μ ↦ s (.inr μ))) := by
  rw [sum_smul_zeroFluxFrame, sum_smul_gauge_eq_coboundary]
  set χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ := ∑ x : ({0}ᶜ : Finset (∀ i, ZMod (n i))),
    (s (.inl x) * r) • vertexIndicator ℝ (x : ∀ i, ZMod (n i))
  set θ : ι → ℝ := fun μ ↦ s (.inr μ)
  have h1 : coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1
      (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ + twistConnection n r θ +
        A₀) = coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A₀ := by
    rw [map_add, map_add, coboundary_coboundary, coboundary_twistConnection, zero_add, zero_add]
  rw [h1, show coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ +
    twistConnection n r θ + A₀ = A₀ + twistConnection n r θ +
      coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ by abel, hΞ]

section Integral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
/-- A linear isometry onto the orthogonal complement of the closed cochains parametrizes the
transverse cochains `range d*`. -/
theorem range_ofLp_comp_eq_range_codiff
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0) :
    LinearMap.range ((WithLp.linearEquiv 2 ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ)).toLinearMap
      ∘ₗ f.toLinearMap) =
      LinearMap.range (codiffₗ ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1) := by
  ext A
  rw [mem_range_codiff_iff (e := fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i)))]
  constructor
  · rintro ⟨y, rfl⟩
    exact (hf (f y)).1 ⟨y, rfl⟩
  · intro hA
    obtain ⟨y, hy⟩ := (hf (WithLp.toLp 2 A)).2 hA
    exact ⟨y, by simp [hy]⟩

/-- An integral over the coordinate box of a function of the harmonic coordinates: the gauge
coordinates range over a set of unit volume. -/
theorem setIntegral_zeroFluxBox (G : (ι → ℝ) → E) :
    ∫ s in zeroFluxBox n, G (fun μ ↦ s (.inr μ)) = ∫ θ in univ.pi fun _ : ι ↦ Ico (-π) π, G θ := by
  set eqv := MeasurableEquiv.sumPiEquivProdPi
    (fun _ : ({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι ↦ ℝ)
  have hmp : MeasurePreserving eqv volume volume :=
    volume_measurePreserving_sumPiEquivProdPi _
  have hpre : eqv ⁻¹' ((univ.pi fun _ ↦ Ico (0 : ℝ) 1) ×ˢ univ.pi fun _ ↦ Ico (-π) π) =
      zeroFluxBox n := by
    ext s
    simp only [mem_preimage, mem_prod, mem_univ_pi, zeroFluxBox, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]
    rfl
  have h := hmp.setIntegral_preimage_emb eqv.measurableEmbedding (fun q ↦ G q.2)
    ((univ.pi fun _ ↦ Ico (0 : ℝ) 1) ×ˢ univ.pi fun _ ↦ Ico (-π) π)
  rw [← hpre]
  refine h.trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_snd, measureReal_def,
    Measure.restrict_apply_univ, Real.volume_pi_Ico]
  simp

/-- **Fubini over `C¹ = V_g ⊕ V_h ⊕ V_t`**: for a linear isometry `f` from a Euclidean space onto
`V_t`, the parametrization `L (s, y) = ∑ᵢ sᵢ vᵢ + f y` carries `√(det Gram)` times Lebesgue
measure to Lebesgue measure, and pulls the zero-flux domain back to the coordinate box. -/
theorem exists_measurePreserving_zeroFluxDomain (hr : 0 < r)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0) :
    ∃ L : ((({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F) →
        CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ,
      MeasurePreserving L (ENNReal.ofReal
        √(Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det •
          volume.prod volume) volume ∧
      MeasurableEmbedding L ∧ L ⁻¹' zeroFluxDomain n r = zeroFluxBox n ×ˢ univ ∧
      ∀ p, L p = ∑ i, p.1 i • zeroFluxFrame n r i + (f p.2).ofLp := by
  classical
  set g := (WithLp.linearEquiv 2 ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ)).toLinearMap ∘ₗ
    f.toLinearMap
  have hg := range_ofLp_comp_eq_range_codiff f hf
  have hginj : Function.Injective g := (WithLp.linearEquiv 2 ℝ _).injective.comp f.injective
  set L := zeroFluxCoord n r hr.ne' g hg hginj
  have hL : ∀ p, L p = ∑ i, p.1 i • zeroFluxFrame n r i + (f p.2).ofLp := fun _ ↦ rfl
  have hvf : ∀ i y, zeroFluxFrame n r i ⬝ᵥ (f y).ofLp = 0 := fun i y ↦
    (hf (f y)).1 ⟨y, rfl⟩ _ (zeroFluxFrame_mem_cocycles i)
  refine ⟨L, measurePreserving_sqrt_det_gram_smul_prod (zeroFluxFrame n r) f L hL hvf,
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding, ?_, hL⟩
  ext p
  simp only [mem_preimage, mem_prod, mem_univ, and_true]
  exact zeroFluxMap_mem_zeroFluxDomain_iff hr.ne' hg hginj p

/-- The normalization of the parametrization is a nonzero measure scalar. -/
theorem ofReal_sqrt_det_gram_zeroFluxFrame_ne_zero (hr : r ≠ 0) :
    ENNReal.ofReal √(Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.sqrt_pos.2 (det_gram_zeroFluxFrame_pos hr)

omit [NormedSpace ℝ E] in
/-- **Integrability on the zero-flux domain** is integrability of the unfolded integrand on the
coordinate box times `V_t`. -/
theorem integrableOn_zeroFluxDomain_iff (hr : 0 < r)
    {Ξ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) → E}
    (hΞ : ∀ u A (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      Ξ u (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) = Ξ u A)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0) :
    IntegrableOn
        (fun A ↦ Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A) A)
        (zeroFluxDomain n r) ↔
      IntegrableOn (fun p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F ↦
        Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f p.2).ofLp)
          ((f p.2).ofLp + twistConnection n r (fun μ ↦ p.1 (.inr μ))))
        (zeroFluxBox n ×ˢ univ) (volume.prod volume) := by
  obtain ⟨L, hmp, hemb, hpre, hL⟩ := exists_measurePreserving_zeroFluxDomain hr f hf
  rw [← hmp.integrableOn_comp_preimage hemb, hpre, IntegrableOn, IntegrableOn,
    Measure.restrict_smul, integrable_smul_measure
      (ofReal_sqrt_det_gram_zeroFluxFrame_ne_zero hr.ne') ENNReal.ofReal_ne_top]
  refine integrable_congr (ae_of_all _ fun p ↦ ?_)
  simp only [Function.comp_apply, hL]
  exact apply_sum_smul_zeroFluxFrame_add hΞ _ _

/-- **The zero-flux domain integral** ([RR1, §3.3]): by Fubini over `C¹ = V_g ⊕ V_h ⊕ V_t` the
integral of `Ξ (d A) A` over `ℱ_g + ℱ_h + V_t` is `√(det Gram)` times the integral over the
twists `θ ∈ [-π, π)^ι` of the transverse integral; the integrand does not depend on the gauge
coordinates, and `ℱ_g` has unit volume in its coordinates. -/
theorem setIntegral_zeroFluxDomain (hr : 0 < r)
    {Ξ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) → E}
    (hΞ : ∀ u A (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      Ξ u (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) = Ξ u A)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0)
    (hint : IntegrableOn
      (fun A ↦ Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A) A)
      (zeroFluxDomain n r)) :
    ∫ A in zeroFluxDomain n r,
        Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A) A =
      √(Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det •
        ∫ θ in univ.pi fun _ : ι ↦ Ico (-π) π, ∫ y,
          Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp)
            ((f y).ofLp + twistConnection n r θ) := by
  have hint' := (integrableOn_zeroFluxDomain_iff hr hΞ f hf).1 hint
  obtain ⟨L, hmp, hemb, hpre, hL⟩ := exists_measurePreserving_zeroFluxDomain hr f hf
  rw [← hmp.setIntegral_preimage_emb hemb
    (fun A ↦ Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A) A)
    (zeroFluxDomain n r), hpre, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  congr 1
  rw [integral_congr_ae (ae_of_all _ fun p ↦ by
      simp only [hL]
      exact apply_sum_smul_zeroFluxFrame_add hΞ p.1 (f p.2).ofLp),
    setIntegral_prod _ hint', Measure.restrict_univ]
  exact setIntegral_zeroFluxBox (fun θ ↦ ∫ y,
    Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp)
      ((f y).ofLp + twistConnection n r θ))

/-- **Unfolding the zero-flux sector** ([RR1, §3.3]), for any number of directions: the sum
over the closed integer `2`-cochains of zero period of the box integrals of `Ξ (d A + r z) A` is
`√(det Gram)` (`AbelianGauge.det_gram_zeroFluxFrame`) times the integral over the twists
`θ ∈ [-π, π]^ι` of the transverse integral of `Ξ (d A) (A + H_θ)`. -/
theorem tsum_setIntegral_box_eq_harmonicAverage (hr : 0 < r)
    {Ξ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) → E}
    (hΞr : ∀ u A (m : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℤ),
      Ξ u (A + fun b ↦ r * (m b : ℝ)) = Ξ u A)
    (hΞd : ∀ u A (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      Ξ u (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) = Ξ u A)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0)
    (hint : IntegrableOn
      (fun A ↦ Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A) A)
      (zeroFluxDomain n r)) :
    ∑' z : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 2 //
        periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) = 0},
      ∫ A in univ.pi fun _ ↦ Ico 0 r,
        Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A +
          fun σ ↦ r * ((z.1 : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) σ : ℝ)) A =
      √(Matrix.of fun i j ↦ zeroFluxFrame n r i ⬝ᵥ zeroFluxFrame n r j).det •
        ∫ θ in univ.pi fun _ : ι ↦ Icc (-π) π, ∫ y,
          Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp)
            ((f y).ofLp + twistConnection n r θ) := by
  let eqv : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 2 //
      periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) = 0} ≃
      coboundaries ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (1 + 1) :=
    { toFun := fun z ↦ ⟨z.1, (mem_coboundaries_iff_periods_eq_zero z.1.2).2 z.2⟩
      invFun := fun z ↦ ⟨⟨z, coboundaries_le_cocycles z.2⟩,
        periods_eq_zero_of_mem_coboundaries 0 z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (eqv.tsum_eq (fun z ↦ ∫ A in univ.pi fun _ ↦ Ico 0 r,
    Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A +
      fun σ ↦ r * ((z : CubicalCell (∀ i, ZMod (n i)) ι (1 + 1) → ℤ) σ : ℝ)) A)).trans ?_
  rw [tsum_setIntegral_box_eq_setIntegral (k := 1) hr hΞr
    (isAddFundamentalDomain_zeroFluxDomain hr) hint, setIntegral_zeroFluxDomain hr hΞd f hf hint]
  congr 1
  exact setIntegral_congr_set Measure.pi_Ico_ae_eq_pi_Icc

/-- **Unfolding the zero-flux sector in three dimensions** ([RR1, §3.3],
eq:external-zero-unfolding and eq:external-zero-normalization): for `Ξ u A` invariant under the
`r`-integer and the real exact shifts of `A` and `A ↦ Ξ (d A) A` integrable on `𝒟₂`,
`∑_{z, w(z) = 0} ∫_{[0, r)^{links}} Ξ (d A + r z) A dA
  = r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³ ∫_F Ξ (d f y) (f y + H_θ) dy`
for every linear isometry `f` from a Euclidean space `F` onto `V_t`. -/
theorem integral_zeroFlux_eq_harmonicAverage (hι : Fintype.card ι = 3) (hr : 0 < r)
    {Ξ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) → E}
    (hΞr : ∀ u A (m : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℤ),
      Ξ u (A + fun b ↦ r * (m b : ℝ)) = Ξ u A)
    (hΞd : ∀ u A (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      Ξ u (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) = Ξ u A)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0)
    (hint : IntegrableOn
      (fun A ↦ Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A) A)
      (zeroFluxDomain n r)) :
    ∑' z : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 2 //
        periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) = 0},
      ∫ A in univ.pi fun _ ↦ Ico 0 r,
        Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A +
          fun σ ↦ r * ((z.1 : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) σ : ℝ)) A =
      (r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
          √(scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))))) •
        ∫ θ in univ.pi fun _ : ι ↦ Icc (-π) π, ((2 * π) ^ 3)⁻¹ • ∫ y,
          Ξ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp)
            ((f y).ofLp + twistConnection n r θ) := by
  rw [tsum_setIntegral_box_eq_harmonicAverage hr hΞr hΞd f hf hint,
    sqrt_det_gram_zeroFluxFrame_of_card_eq_three hι hr, integral_smul, smul_smul, div_eq_mul_inv]

omit [MeasurableSpace F] [BorelSpace F] in
/-- **The transverse Gaussian is integrable**, with any width: `y ↦ exp (-‖d (f y)‖² / 4)` is
integrable on a Euclidean parametrization `f` of `V_t`, since `exp (-‖d (f y)‖² / 2)` has the
positive integral `CubicalCochain.integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal`. -/
theorem integrable_exp_neg_sum_coboundary_sq_div_four [MeasurableSpace F] [BorelSpace F]
    [Nonempty ι] (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0) :
    Integrable fun y : F ↦ Real.exp (-(∑ p,
      coboundary (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) /
        4) := by
  have h2 := integral_exp_neg_sum_coboundary_sq_div_two_of_orthogonal
    (closure_range_single_zmod n) f hf
  have hD := scalarReducedDet_pos (closure_range_single_zmod n)
  have hint2 : Integrable fun y : F ↦ Real.exp (-(∑ p,
      coboundary (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) /
        2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h2]
    exact (Real.sqrt_pos.2 (div_pos (by positivity) (pow_pos hD _))).ne'
  have hs : (√2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)
  refine (hint2.comp_smul hs).congr (ae_of_all _ fun y ↦ ?_)
  simp only [map_smul, coboundary_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, inv_pow, Real.sq_sqrt zero_le_two]
  congr 1
  ring

/-- **Unfolding the zero-flux sector for the photon weight**
([RR1] eq:external-zero-unfolding, eq:external-zero-normalization): for a Borel `Φ` with
`‖Φ u‖ ≤ C e^{C ‖u‖}` (`‖u‖` the Euclidean norm of the counting pairing) and a bounded Borel
`W` invariant under real exact cochains and under `r` times integer cochains, the sum over the
closed integer fluxes `z` of zero period of the box integrals of the photon weight unfolds:
`∑_{z, w(z) = 0} ∫_{[0, r)^{links}} Φ(dA + r z) e^{-‖dA + r z‖²/2} W(A) dA
  = r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³ ∫_{V_t} Φ(dA) e^{-‖dA‖²/2} W(A + H_θ) dσ(A)`,
`σ` the Euclidean measure of `V_t`, through any linear isometry `f` from `F` onto `V_t`. -/
theorem integral_zeroFlux_eq_harmonicAverage_of_norm_le (hι : Fintype.card ι = 3) (hr : 0 < r)
    {Φ : (CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ p, u p ^ 2)))
    {W : (CubicalCell (∀ i, ZMod (n i)) ι 1 → ℝ) → ℂ} (hWm : Measurable W) {M : ℝ}
    (hW : ∀ A, ‖W A‖ ≤ M)
    (hWr : ∀ A (m : CubicalCell (∀ i, ZMod (n i)) ι 1 → ℤ), W (A + fun b ↦ r * (m b : ℝ)) = W A)
    (hWd : ∀ A (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      W (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) = W A)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (n i)) ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1,
      ∑ c, u c * x.ofLp c = 0) :
    ∑' z : {z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 2 //
        periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) = 0},
      ∫ A in univ.pi fun _ ↦ Ico 0 r,
        Φ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A +
            fun σ ↦ r * ((z.1 : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) σ : ℝ)) *
          (Real.exp (-(∑ p, (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 A +
            fun σ ↦ r * ((z.1 : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℤ) σ : ℝ)) p ^ 2) / 2) : ℂ) *
          W A =
      (r ^ (Fintype.card (∀ i, ZMod (n i)) + 2) *
          √(scalarReducedDet (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))))) •
        ∫ θ in univ.pi fun _ : ι ↦ Icc (-π) π, ((2 * π) ^ 3)⁻¹ • ∫ y,
          Φ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp) *
            (Real.exp (-(∑ p,
              coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f y).ofLp p ^ 2) /
                2) : ℂ) *
            W ((f y).ofLp + twistConnection n r θ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hΞd : ∀ (u : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) A
      (χ : CubicalCell (∀ i, ZMod (n i)) ι 0 → ℝ),
      Φ u * (Real.exp (-(∑ p, u p ^ 2) / 2) : ℂ) *
          W (A + coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 0 χ) =
        Φ u * (Real.exp (-(∑ p, u p ^ 2) / 2) : ℂ) * W A := fun u A χ ↦ by rw [hWd]
  refine integral_zeroFlux_eq_harmonicAverage
    (Ξ := fun u A ↦ Φ u * (Real.exp (-(∑ p, u p ^ 2) / 2) : ℂ) * W A) hι hr
    (fun u A m ↦ by simp only [hWr]) hΞd f hf ?_
  refine (integrableOn_zeroFluxDomain_iff
    (Ξ := fun u A ↦ Φ u * (Real.exp (-(∑ p, u p ^ 2) / 2) : ℂ) * W A) hr hΞd f hf).2 ?_
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hΦ 0)
    by_contra hc
    push Not at hc
    nlinarith [Real.exp_pos (C * √(∑ p, (0 : CubicalCell (∀ i, ZMod (n i)) ι 2 → ℝ) p ^ 2))]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hW 0)
  have hbox : volume (zeroFluxBox n) ≠ ⊤ := by
    have h : zeroFluxBox n = univ.pi fun i ↦
        Ico (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ -π) i)
          (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ π) i) := by
      ext s
      simp only [zeroFluxBox, mem_univ_pi]
      exact forall_congr' fun i ↦ by rcases i <;> rfl
    rw [h, Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hdom := (integrableOn_const (C := C * Real.exp (C ^ 2) * M) hbox).mul_prod
    (integrable_exp_neg_sum_coboundary_sq_div_four f hf)
  have hmf : Measurable fun p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F ↦ (f p.2).ofLp :=
    ((PiLp.continuous_ofLp 2 _).comp (f.continuous.comp continuous_snd)).measurable
  have hd : Measurable fun p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F ↦
      coboundary (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f p.2).ofLp :=
    (coboundaryₗ ℝ (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1
      ).continuous_of_finiteDimensional.measurable.comp hmf
  have hθ : Continuous fun p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F ↦
      fun μ ↦ p.1 (.inr μ) :=
    continuous_pi fun μ ↦ (continuous_apply (Sum.inr μ)).comp continuous_fst
  have hH : Measurable fun p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F ↦
      twistConnection n r (fun μ ↦ p.1 (.inr μ)) :=
    (twistConnection n r).continuous_of_finiteDimensional.measurable.comp hθ.measurable
  have hexp : Measurable fun p : (({0}ᶜ : Finset (∀ i, ZMod (n i))) ⊕ ι → ℝ) × F ↦
      (Real.exp (-(∑ q,
        coboundary (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f p.2).ofLp q ^ 2) /
          2) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _ fun q _ ↦
      ((measurable_pi_apply q).comp hd).pow_const 2).neg.div_const 2))
  refine hdom.mono' ((((hΦm.comp hd).mul hexp).mul (hWm.comp (hmf.add hH))).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  set S := ∑ q, coboundary (R := ℝ) (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1
    (f p.2).ofLp q ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖Φ (coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) 1 (f p.2).ofLp)‖ *
        Real.exp (-S / 2) * ‖W ((f p.2).ofLp + twistConnection n r (fun μ ↦ p.1 (.inr μ)))‖
      ≤ C * Real.exp (C * √S) * Real.exp (-S / 2) * M := by
        gcongr
        · exact hΦ _
        · exact hW _
    _ = C * M * Real.exp (C * √S - S / 2) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_div]
        ring
    _ ≤ C * M * Real.exp (C ^ 2 - S / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (√S / 2 - C)]))
          (mul_nonneg hC hM)
    _ = C * Real.exp (C ^ 2) * M * Real.exp (-S / 4) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_div]
        ring

end Integral

end Torus

end AbelianGauge
