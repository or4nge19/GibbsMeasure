/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberChainTrace
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.PlaneCylinder
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import GibbsMeasure.Specification.RandomField.CompatibleTori

/-!
# The chamber functional of a torus as a trace along a mirror family

For a torus `ℤ³ / Γ`, a normal `m` with `m ⬝ m ∣ 2` (a coordinate family `xᵢ = const` or a
diagonal family `xᵢ ± xⱼ = const`), a cross-section `S = Γ ∩ {m ⬝ v = 0}` and a closing vector
`g ∈ Γ` whose height divides the heights of all periods, the cylinder `ℤ³ / S`
(`CubicalCochain.PlaneCylinder`) satisfies every geometric hypothesis of the chain trace formula.
For a chain of levels on it closing by `g` (`s_last - s_0 = [g]`), more than `2` apart, with
offsets of classes closing on the first one:

* `integral_photonFermionWeight_eq_integral_trace_plane`: for an integrand `G` of the field
  strength factoring over the slabs, `Z_Γ[G] = ∫ tr (G_{r-1}(D_{r-1}) ⋯ G₀(D₀))`;
* `integral_photonFermionWeight_eq_tsum_inner_plane`: for insertions dominated by a slab
  Gaussian, `Z_Γ[G] = ∑ᵢ ⟪b i, 𝔖[G_{r-1}] ⋯ 𝔖[G₀] b i⟫` in every countable Hilbert basis of the
  collar space;
* `integral_photonFermionWeight_eq_tsum_inner_plane_one`: the partition function `Z_Γ[1]`, the
  symmetric collar split and the constant insertions.

Two tori with the same cross-section along `m` (a torus and its straightened torus, [LP1]
`eq:slab-straight-vector`) have the same cylinder, the same chains away from the closing point and
the same slab integrands there; the instances of the straightenings of
[LP1] `eq:slab-three-untwistings` and `eq:slab-chessboard-coordinate` are
`isSection_cubicTorus_diagMinus`, `isSection_diagTorus_diagMinus` (`C(n) → D'(n/2, n, n)` along
`ℓ₋`), `isSection_diagTorus_axis` (`D(a, 2a, c) → C(a, 4a, c)` along `x₁`), with the closing
vectors `closing_*`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2–4.3,
  `eq:slab-trace`, `eq:slab-straight-vector`, `eq:slab-three-untwistings`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm
open scoped InnerProductSpace

namespace AbelianGauge

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)] {m : Fin 3 → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) (hS : ∀ v, v ∈ S ↔ v ∈ Γ ∧ m ⬝ᵥ v = 0) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  {L : ℕ} {s : Fin (L + 2 + 1) → PlaneCylinder S} {O : Type*} [DecidableEq O] [Fintype O]
  (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight (dotProduct_eq_zero_of_isSection hS)) m (Fin 2 ⊕ Fin 2) k)]
  [∀ j, Fintype (chainBlockSite (planeHeight (dotProduct_eq_zero_of_isSection hS)) m
    (Fin 2 ⊕ Fin 2) (ofs (q j.castSucc))
    (chainHeight (h := planeHeight (dotProduct_eq_zero_of_isSection hS)) s j + ofs (q j.succ)))]
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)

/-- **The chamber functional of a torus is the integral of the trace of the slab integrands along
a mirror family** ([LP1] `eq:slab-trace`): for the cylinder of a cross-section of `Γ` along `m`,
a chain closing by a closing vector `g`, any collar split `θ`, and an integrand `G` of the field
strength factoring over the slabs, `G(F(x)) = ∏_l Y_l(D_l)`. -/
theorem integral_photonFermionWeight_eq_integral_trace_plane {g : Fin 3 → ℤ} (hg : g ∈ Γ)
    (hgΓ : ∀ γ ∈ Γ, m ⬝ᵥ g ∣ m ⬝ᵥ γ) (hs : s (Fin.last (L + 2)) - s 0 = planeCylinderHom S g)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      planeHeight (dotProduct_eq_zero_of_isSection hS) (s j.castSucc) + ofs (q j.castSucc) +
        2 * 1 < planeHeight (dotProduct_eq_zero_of_isSection hS) (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (Y : (l : Fin (L + 2)) → ChainSlabVar (planeCylinderHom S) ofs
      (finite_planeHeight_preimage hm hS) 1 s q l → ℝ)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l, Y l (chainSlab (planeCylinderHom S) (planeProj (le_of_isSection hS)) s
        (fun j ↦ ofs (q j)) (finite_planeHeight_preimage hm hS) 1 l x)) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∫ x, trace (List.ofFn fun l : Fin (L + 2) ↦ chainSlabIntegrand
          (planeHeight (dotProduct_eq_zero_of_isSection hS)) m (planeCylinderHom S)
          (planeProj (le_of_isSection hS)) (finite_planeHeight_preimage hm hS) 1 r ofs
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ hq (chainGap_two ofs le_rfl hgap)
          θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev
          (readSlab (planeProj (le_of_isSection hS)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            (finite_planeHeight_preimage hm hS) 1 (s l.rev.castSucc) (ofs (q l.rev.castSucc))
            (planeHeight (dotProduct_eq_zero_of_isSection hS) (s l.rev.succ - s l.rev.castSucc) +
              ofs (q l.rev.succ)) x)).prod
        ∂((Measure.pi fun _ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
  classical
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact integral_photonFermionWeight_eq_integral_trace (planeCylinderHom S)
    (planeProj (le_of_isSection hS)) (finite_planeHeight_preimage hm hS) 1 r ofs pauli w ρ M τ hm
    (fun v ↦ planeHeight_planeCylinderHom _ v) le_rfl
    (sum_abs_planeHeightHom_single_le hm) (surjective_planeProj _)
    (fun x hx ↦ by
      obtain ⟨k, hk⟩ := exists_eq_zsmul_of_planeProj_eq_zero hS hg hgΓ x hx
      exact ⟨k, by rw [hs, hk]⟩)
    (by rw [hs]; exact planeProj_planeCylinderHom_of_mem _ hg) hq hgap isHermitian_pauli θ Y hG
    hYG

/-- **The chamber functional of a torus is the trace of the product of the slab operators along a
mirror family** ([LP1] `eq:slab-trace` with insertions): with the hypotheses of
`integral_photonFermionWeight_eq_integral_trace_plane`, measurable insertions dominated on each
slab by a slab Gaussian, `|Y_l| w_θ ≤ C_Y e^{-κ F²}`, and in every countable Hilbert basis `b` of
the collar space, `Z_Γ[G] = ∑ᵢ ⟪b i, 𝔖[G_{r-1}] ⋯ 𝔖[G₀] b i⟫`. -/
theorem integral_photonFermionWeight_eq_tsum_inner_plane (hr : 0 < r) {g : Fin 3 → ℤ}
    (hg : g ∈ Γ) (hgΓ : ∀ γ ∈ Γ, m ⬝ᵥ g ∣ m ⬝ᵥ γ)
    (hs : s (Fin.last (L + 2)) - s 0 = planeCylinderHom S g) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      planeHeight (dotProduct_eq_zero_of_isSection hS) (s j.castSucc) + ofs (q j.castSucc) +
        2 * 1 < planeHeight (dotProduct_eq_zero_of_isSection hS) (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    {Y : (l : Fin (L + 2)) → ChainSlabVar (planeCylinderHom S) ofs
      (finite_planeHeight_preimage hm hS) 1 s q l → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1))
      (finite_planeHeight_preimage hm hS) 1 r θ (s l.succ - s l.castSucc)
      (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l, Y l (chainSlab (planeCylinderHom S) (planeProj (le_of_isSection hS)) s
        (fun j ↦ ofs (q j)) (finite_planeHeight_preimage hm hS) 1 l x))
    [MeasurableSpace (Σ c : O, Finset (chainMode (planeHeight (dotProduct_eq_zero_of_isSection hS))
      m (Fin 2 ⊕ Fin 2) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode
      (planeHeight (dotProduct_eq_zero_of_isSection hS)) m (Fin 2 ⊕ Fin 2) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) (finite_planeHeight_preimage hm hS) 1 1 ofs
      (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode
          (planeHeight (dotProduct_eq_zero_of_isSection hS)) m (Fin 2 ⊕ Fin 2)
          (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc))
          (planeHeight (dotProduct_eq_zero_of_isSection hS) (s l.rev.succ - s l.rev.castSucc) +
            ofs (q l.rev.succ)))
        (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 (s l.rev.succ - s l.rev.castSucc)
          (q l.rev.castSucc) (q (finRotate (L + 2) l.rev).castSucc)
          (chainSlabIntegrand (planeHeight (dotProduct_eq_zero_of_isSection hS)) m
            (planeCylinderHom S) (planeProj (le_of_isSection hS))
            (finite_planeHeight_preimage hm hS) 1 r ofs
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ hq
            (chainGap_two ofs le_rfl hgap) θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
            l.rev))).prod (b i)⟫_ℂ := by
  classical
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact integral_photonFermionWeight_eq_tsum_inner (planeCylinderHom S)
    (planeProj (le_of_isSection hS)) (finite_planeHeight_preimage hm hS) 1 r ofs pauli w ρ M τ hr
    hm (fun v ↦ planeHeight_planeCylinderHom _ v) le_rfl
    (sum_abs_planeHeightHom_single_le hm) (surjective_planeProj _)
    (fun x hx ↦ by
      obtain ⟨k, hk⟩ := exists_eq_zsmul_of_planeProj_eq_zero hS hg hgΓ x hx
      exact ⟨k, by rw [hs, hk]⟩)
    (by rw [hs]; exact planeProj_planeCylinderHom_of_mem _ hg) hq hgap isHermitian_pauli θ hYm
    hκ hCY hY hG hYG b

/-- **The partition function of a torus is the trace of the product of the slab operators along a
mirror family** ([LP1] `eq:slab-trace` at the constant integrand, the input of
`eq:slab-partition-chain`): with the symmetric collar split and the constant insertions,
`Z_Γ[1] = ∑ᵢ ⟪b i, 𝔖[1]_{r-1} ⋯ 𝔖[1]_0 b i⟫`. -/
theorem integral_photonFermionWeight_eq_tsum_inner_plane_one (hr : 0 < r) {g : Fin 3 → ℤ}
    (hg : g ∈ Γ) (hgΓ : ∀ γ ∈ Γ, m ⬝ᵥ g ∣ m ⬝ᵥ γ)
    (hs : s (Fin.last (L + 2)) - s 0 = planeCylinderHom S g) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      planeHeight (dotProduct_eq_zero_of_isSection hS) (s j.castSucc) + ofs (q j.castSucc) +
        2 * 1 < planeHeight (dotProduct_eq_zero_of_isSection hS) (s j.succ) + ofs (q j.succ))
    [MeasurableSpace (Σ c : O, Finset (chainMode (planeHeight (dotProduct_eq_zero_of_isSection hS))
      m (Fin 2 ⊕ Fin 2) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode
      (planeHeight (dotProduct_eq_zero_of_isSection hS)) m (Fin 2 ⊕ Fin 2) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) (finite_planeHeight_preimage hm hS) 1 1 ofs
      (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode
          (planeHeight (dotProduct_eq_zero_of_isSection hS)) m (Fin 2 ⊕ Fin 2)
          (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc))
          (planeHeight (dotProduct_eq_zero_of_isSection hS) (s l.rev.succ - s l.rev.castSucc) +
            ofs (q l.rev.succ)))
        (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1))
          (finite_planeHeight_preimage hm hS) 1 (s l.rev.succ - s l.rev.castSucc)
          (q l.rev.castSucc) (q (finRotate (L + 2) l.rev).castSucc)
          (chainSlabIntegrand (planeHeight (dotProduct_eq_zero_of_isSection hS)) m
            (planeCylinderHom S) (planeProj (le_of_isSection hS))
            (finite_planeHeight_preimage hm hS) 1 r ofs
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ hq
            (chainGap_two ofs le_rfl hgap) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) l.rev))).prod
        (b i)⟫_ℂ := by
  have h := integral_photonFermionWeight_eq_tsum_inner_plane hm hS r w ρ M ofs τ hr hg hgΓ hs hq
    hgap (fun _ ↦ 1 / 4) (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (κ := 1 / 4) (CY := 1)
    (by norm_num) zero_le_one (fun _ D ↦ abs_one_mul_slabWeight_le _ _ _ _ _ _ D)
    (G := fun _ ↦ 1) measurable_const (fun _ ↦ (Finset.prod_const_one).symm) b
  simpa only [mul_one, Complex.ofReal_one, map_one] using h

/-! ### The straightenings of the diagonal and coordinate tori -/

section Instances

/-- The normal `e₁ - e₂` of the mirror family `ℓ₋` (`x₁ - x₂ = const`). -/
def diagMinusNormal : Fin 3 → ℤ := ![1, -1, 0]

/-- The normal `e₁ + e₂` of the mirror family `ℓ₊` (`x₁ + x₂ = const`). -/
def diagPlusNormal : Fin 3 → ℤ := ![1, 1, 0]

/-- The normal `e₁` of the coordinate mirror family `x₁ = const`. -/
def axisNormal : Fin 3 → ℤ := ![1, 0, 0]

theorem diagMinusNormal_dotProduct (v : Fin 3 → ℤ) : diagMinusNormal ⬝ᵥ v = v 0 - v 1 := by
  simp [diagMinusNormal, dotProduct, Fin.sum_univ_three]
  ring

theorem diagPlusNormal_dotProduct (v : Fin 3 → ℤ) : diagPlusNormal ⬝ᵥ v = v 0 + v 1 := by
  simp [diagPlusNormal, dotProduct, Fin.sum_univ_three]

theorem axisNormal_dotProduct (v : Fin 3 → ℤ) : axisNormal ⬝ᵥ v = v 0 := by
  simp [axisNormal, dotProduct, Fin.sum_univ_three]

theorem diagMinusNormal_dvd_two : diagMinusNormal ⬝ᵥ diagMinusNormal ∣ 2 := by
  rw [diagMinusNormal_dotProduct]
  decide

theorem diagPlusNormal_dvd_two : diagPlusNormal ⬝ᵥ diagPlusNormal ∣ 2 := by
  rw [diagPlusNormal_dotProduct]
  decide

theorem axisNormal_dvd_two : axisNormal ⬝ᵥ axisNormal ∣ 2 := by
  rw [axisNormal_dotProduct]
  decide

theorem mem_cubicTorus_iff {n : ℤ} {v : Fin 3 → ℤ} :
    v ∈ cubicTorus n ↔ n ∣ v 0 ∧ n ∣ v 1 ∧ n ∣ v 2 := by
  simp only [cubicTorus, mem_frameLattice, Fin.forall_fin_succ, dotInt_coordFrame,
    IsEmpty.forall_iff]
  simp

theorem mem_coordTorus_iff {a b c : ℤ} {v : Fin 3 → ℤ} :
    v ∈ frameLattice coordFrame ![a, b, c] ↔ a ∣ v 0 ∧ b ∣ v 1 ∧ c ∣ v 2 := by
  simp only [mem_frameLattice, Fin.forall_fin_succ, dotInt_coordFrame, IsEmpty.forall_iff]
  simp

/-- **`C(2k)` and `D(k, 2k, 2k)` have the same cross-section along `ℓ₋`** (the first straightening
of [LP1] `eq:slab-three-untwistings`): the periods `2k e₊` and `2k e₃`. -/
theorem isSection_diagTorus_diagMinus (k : ℤ) (v : Fin 3 → ℤ) :
    v ∈ planeSection (cubicTorus (2 * k)) diagMinusNormal ↔
      v ∈ diagTorus k (2 * k) (2 * k) ∧ diagMinusNormal ⬝ᵥ v = 0 := by
  rw [mem_planeSection, mem_cubicTorus_iff, mem_diagTorus, diagMinusNormal_dotProduct]
  constructor
  · rintro ⟨⟨h0, -, h2⟩, he⟩
    have he' : v 1 = v 0 := by omega
    refine ⟨⟨by rw [he', sub_self]; exact dvd_zero _, ?_, h2⟩, he⟩
    rw [he', ← two_mul]
    exact mul_dvd_mul_left 2 h0
  · rintro ⟨⟨-, h1, h2⟩, he⟩
    have he' : v 1 = v 0 := by omega
    rw [he', ← two_mul] at h1
    have h0 : 2 * k ∣ v 0 := (mul_dvd_mul_iff_left two_ne_zero).1 h1
    exact ⟨⟨h0, he' ▸ h0, h2⟩, he⟩

/-- The cross-section of `C(2k)` along `ℓ₋`. -/
theorem isSection_cubicTorus_diagMinus (k : ℤ) (v : Fin 3 → ℤ) :
    v ∈ planeSection (cubicTorus (2 * k)) diagMinusNormal ↔
      v ∈ cubicTorus (2 * k) ∧ diagMinusNormal ⬝ᵥ v = 0 :=
  mem_planeSection

/-- **The closing vector `2k e₁` of `C(2k)` along `ℓ₋`**: its height `2k` divides the heights of
all periods. -/
theorem closing_cubicTorus_diagMinus (k : ℤ) :
    ![2 * k, 0, 0] ∈ cubicTorus (2 * k) ∧ ∀ γ ∈ cubicTorus (2 * k),
      diagMinusNormal ⬝ᵥ ![2 * k, 0, 0] ∣ diagMinusNormal ⬝ᵥ γ := by
  refine ⟨mem_cubicTorus_iff.2 ⟨by simp, by simp, by simp⟩, fun γ hγ ↦ ?_⟩
  obtain ⟨h0, h1, -⟩ := mem_cubicTorus_iff.1 hγ
  rw [diagMinusNormal_dotProduct, diagMinusNormal_dotProduct]
  simpa using dvd_sub h0 h1

/-- **The straight closing vector `k e₋` of `D(k, 2k, 2k)` along `ℓ₋`**, of the same height `2k`. -/
theorem closing_diagTorus_diagMinus (k : ℤ) :
    ![k, -k, 0] ∈ diagTorus k (2 * k) (2 * k) ∧ ∀ γ ∈ diagTorus k (2 * k) (2 * k),
      diagMinusNormal ⬝ᵥ ![k, -k, 0] ∣ diagMinusNormal ⬝ᵥ γ := by
  refine ⟨mem_diagTorus.2 ⟨⟨1, by simp; ring⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, fun γ hγ ↦ ?_⟩
  rw [diagMinusNormal_dotProduct, diagMinusNormal_dotProduct]
  simpa [two_mul, sub_neg_eq_add] using (mem_diagTorus.1 hγ).1

/-- **The closing vector `b e₊` of `D(a, b, c)` along `ℓ₊`**, already normal to the mirrors (at
`D(k, 2k, 2k)` the second straightening of [LP1] `eq:slab-three-untwistings`, which changes only
the character): its height `2b` divides the heights of all periods. -/
theorem closing_diagTorus_diagPlus (a b c : ℤ) :
    ![b, b, 0] ∈ diagTorus a b c ∧ ∀ γ ∈ diagTorus a b c,
      diagPlusNormal ⬝ᵥ ![b, b, 0] ∣ diagPlusNormal ⬝ᵥ γ := by
  refine ⟨mem_diagTorus.2 ⟨⟨0, by simp⟩, ⟨1, by simp; ring⟩, ⟨0, by simp⟩⟩, fun γ hγ ↦ ?_⟩
  rw [diagPlusNormal_dotProduct, diagPlusNormal_dotProduct]
  simpa [← two_mul] using (mem_diagTorus.1 hγ).2.1

/-- **`D(a, 2a, c)` and `C(a, 4a, c)` have the same cross-section along `x₁`** (the straightening of
[LP1] `eq:slab-chessboard-coordinate`): the periods `4a e₂` and `c e₃`. -/
theorem isSection_diagTorus_axis (a c : ℤ) (v : Fin 3 → ℤ) :
    v ∈ planeSection (diagTorus a (2 * a) c) axisNormal ↔
      v ∈ frameLattice coordFrame ![a, 4 * a, c] ∧ axisNormal ⬝ᵥ v = 0 := by
  rw [mem_planeSection, mem_diagTorus, mem_coordTorus_iff, axisNormal_dotProduct]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, he⟩
    rw [he, zero_add, ← mul_assoc, show (2 : ℤ) * 2 = 4 by norm_num] at h1
    exact ⟨⟨by rw [he]; exact dvd_zero _, h1, h2⟩, he⟩
  · rintro ⟨⟨-, h1, h2⟩, he⟩
    refine ⟨⟨?_, ?_, h2⟩, he⟩
    · rw [he, zero_sub, dvd_neg]
      exact (Dvd.intro_left 2 (by ring)).trans h1
    · rw [he, zero_add, ← mul_assoc]
      norm_num
      exact h1

/-- **The closing vector `a e₋` of `D(a, 2a, c)` along `x₁`**: its height `a` divides the heights
of all periods. -/
theorem closing_diagTorus_axis (a c : ℤ) :
    ![a, -a, 0] ∈ diagTorus a (2 * a) c ∧ ∀ γ ∈ diagTorus a (2 * a) c,
      axisNormal ⬝ᵥ ![a, -a, 0] ∣ axisNormal ⬝ᵥ γ := by
  refine ⟨mem_diagTorus.2 ⟨⟨1, by simp; ring⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, fun γ hγ ↦ ?_⟩
  obtain ⟨h0, h1, -⟩ := mem_diagTorus.1 hγ
  rw [axisNormal_dotProduct, axisNormal_dotProduct]
  have h2 : 2 * a ∣ γ 0 + γ 1 := (Dvd.intro_left 2 (by ring)).trans h1
  have h3 : 2 * a ∣ 2 * γ 0 := by
    have := dvd_add h0 h2
    rwa [show γ 0 - γ 1 + (γ 0 + γ 1) = 2 * γ 0 by ring] at this
  simpa using (mul_dvd_mul_iff_left two_ne_zero).1 h3

/-- **The straight closing vector `a e₁` of `C(a, 4a, c)` along `x₁`**, of the same height `a`. -/
theorem closing_coordTorus_axis (a c : ℤ) :
    ![a, 0, 0] ∈ frameLattice coordFrame ![a, 4 * a, c] ∧
      ∀ γ ∈ frameLattice coordFrame ![a, 4 * a, c],
        axisNormal ⬝ᵥ ![a, 0, 0] ∣ axisNormal ⬝ᵥ γ := by
  refine ⟨mem_coordTorus_iff.2 ⟨by simp, by simp, by simp⟩, fun γ hγ ↦ ?_⟩
  rw [axisNormal_dotProduct, axisNormal_dotProduct]
  simpa using (mem_coordTorus_iff.1 hγ).1

end Instances

end AbelianGauge
