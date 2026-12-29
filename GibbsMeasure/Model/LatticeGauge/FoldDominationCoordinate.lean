/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MirrorFoldLaw

/-!
# Fold domination at the coordinate mirrors

YM4/LP Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110, upstream
`58f1e2e`) at the coordinate mirrors `2x_i = m` (site mirrors for even `m`, bond mirrors for odd
`m`), assembled from the lifted folded law of the cubic tori (`MirrorFoldLaw`).

* `finite_quotient_ker_cubicProjHom`, `finiteIndex_mirrorFoldPeriods_single`: the cubic tori are
  finite and the folded periods `Q_f = P_∥ ⊕ ℤ 2h e_μ` of a coordinate normal have finite index.
* `exists_mem_GP_add_smul_foldPotential_single`, `exists_mem_GP_foldPotential_single`: the limit
  at fixed `t` along the cubic tori `2Nₖℤᵈ`, `Nₖ = (k + R + 1) h`, with the cubes `Λ(Nₖ − 1)` and
  the `O(1/(k + R + 1))` error of the lower side, and the limit `t → 0` (L1089–1105).
* `exists_shift_mem_singleSlab`: the shift `B = τ_b A`, `b = 2a e_μ ∈ 2ℤᵈ`, into the closed slab
  `m₀ ≤ 2x_μ ≤ m₀ + 4h₀` (L995–1000).
* `exists_foldDomination_single_one`: **`lp:lem-fold-domination` at the mirrors `2x_i = m`**
  (normal `e_i`, every height `m`), with the period upgrade `Q_f → 2ℤ^{d+1}` by link symmetry
  (L1106–1108); `exists_foldDomination_single`: every coordinate normal `u e_i`, `u = ±1`, by a
  sign change (`exists_foldDomination_of_conj`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain Potential
open Filter Topology

namespace LatticeGauge

/-! ### Finiteness -/

section Finite

variable {d : ℕ}

/-- **The cubic torus `ℤᵈ ⧸ Pℤᵈ`, `P > 0`, is finite.** -/
theorem finite_quotient_ker_cubicProjHom {P : ℕ} (hP : 0 < P) :
    Finite ((Fin d → ℤ) ⧸ (cubicProjHom fun _ : Fin d ↦ P).ker) := by
  have : NeZero P := ⟨hP.ne'⟩
  exact Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)

/-- **The folded periods of a coordinate normal have finite index**: they contain the cubic torus
`2hℤᵈ` (`ker_cubicProjHom_le_mirrorFoldPeriods_single` at `M = 1`). -/
theorem finiteIndex_mirrorFoldPeriods_single (μ : Fin d) {h : ℕ} (hh : 0 < h) :
    (mirrorFoldPeriods (Pi.single μ 1) (2 * h)).FiniteIndex := by
  have : Finite ((Fin d → ℤ) ⧸ (cubicProjHom fun _ : Fin d ↦ 2 * (1 * h)).ker) :=
    finite_quotient_ker_cubicProjHom (by omega)
  have : (cubicProjHom fun _ : Fin d ↦ 2 * (1 * h)).ker.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  exact AddSubgroup.finiteIndex_of_le
    (ker_cubicProjHom_le_mirrorFoldPeriods_single (N := 1 * h) (M := 1) (h := h) rfl rfl μ)

end Finite

/-! ### The limits along the cubic tori -/

section FoldLimit

variable {d : ℕ} {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [TopologicalSpace G] [PolishSpace G] [BorelSpace G] [CompactSpace G]
  [TopologicalSpace.PseudoMetrizableSpace G] [IsTopologicalGroup G] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The fixed-`t` limit along the cubic tori** (YM4/LP L1089–1097 at a coordinate normal): for
a `2ℤᵈ`-invariant Wilson Gibbs measure `ξ` at `β > 0` with a left- and inversion-invariant
probability prior, a bounded Borel test `B` of a nonempty finite set of bonds in the closed slab
`m₀ ≤ 2x_μ ≤ m₀ + 2h` (`h > 0` even) and `t > 0`, some Gibbs measure `ρ'` of the Wilson potential
plus `t` times the folded interaction `Ψ_f` of `B` (a weak limit point of the lifted folded laws of
the cubic tori `2Nₖℤᵈ`, `Nₖ = (k + R + 1) h`) is invariant under the translations of `Q_f` and the
reflection `θ` in the mirror `2x_μ = m₀`, reflection positive at `θ` on the closed positive half,
and `ξ(B) ≤ ρ'(B)`. -/
theorem exists_mem_GP_add_smul_foldPotential_single [Inhabited (Fin d)] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (ρ : G →* unitaryGroup κ ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j)
    {β : ℝ} (hβ : 0 < β) (μ : Fin d) (m₀ : ℤ) {h : ℕ} (hh : 0 < h) (h2 : 2 ∣ h)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      m₀ ≤ 2 * y μ ∧ 2 * y μ ≤ m₀ + 2 * h) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ)))]
    [IsPotential (foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
      (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)]
    [IsAbsolutelySummable (foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
      (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)]
    {ξ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hξ : ξ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) ν β))
    (hξP : ∀ v ∈ Potential.piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (ξ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ξ)
    {t : ℝ} (ht : 0 < t) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
          t • foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
            (latticeIsometry (R := ℤ) (G := G)
              (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB) ν β),
      (∀ v : mirrorFoldPeriods (Pi.single μ 1) (2 * h), MeasurePreserving
        (linkShift (v : Fin d → ℤ)) (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ') ∧
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)).toFun
        (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ' ∧
      RandomField.IsReflectionPositive (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))
        (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)).toFun
        (mirrorHalfLinks (Pi.single μ 1) m₀) ∧
      ∫ ω, B ω ∂(ξ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ≤
        ∫ ω, B ω ∂(ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) := by
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℕ, 1 ≤ R ∧ ∀ l ∈ ΛB, ∀ i, |l.site i| ≤ R := by
    obtain ⟨N, hN⟩ := (ΛB.image fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
      Finset.univ.sup fun i ↦ (l.site i).natAbs).exists_le
    refine ⟨N + 1, by omega, fun l hl i ↦ ?_⟩
    have h1 : (l.site i).natAbs ≤ Finset.univ.sup fun i ↦ (l.site i).natAbs :=
      Finset.le_sup (f := fun i ↦ (l.site i).natAbs) (Finset.mem_univ i)
    have h2 := hN _ (Finset.mem_image_of_mem _ hl)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (h1.trans h2).trans (Nat.le_succ N)
  have hpos : ∀ k : ℕ, 0 < (k + R + 1) * h := fun k ↦ by positivity
  have hge : ∀ k : ℕ, k + R + 1 ≤ (k + R + 1) * h := fun k ↦ Nat.le_mul_of_pos_right _ hh
  have hmR : ∀ k : ℕ, (k + R + 1) * h - (R + 1) + R + 1 = (k + R + 1) * h := fun k ↦ by
    have := hge k
    omega
  have : ∀ k : ℕ, NeZero ((k + R + 1) * h) := fun k ↦ ⟨(hpos k).ne'⟩
  have : ∀ k : ℕ, Fintype ((Fin d → ℤ) ⧸ (cubicProjHom fun _ : Fin d ↦
      2 * ((k + R + 1) * h)).ker) := fun k ↦
    @Fintype.ofFinite _ (finite_quotient_ker_cubicProjHom (by have := hpos k; omega))
  have hs : ∀ k : ℕ, ∀ γ ∈ (cubicProjHom fun _ : Fin d ↦ 2 * ((k + R + 1) * h)).ker,
      γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈
        (cubicProjHom fun _ : Fin d ↦ 2 * ((k + R + 1) * h)).ker := fun k ↦
    smul_single_mem_of_ker_cubicProjHom rfl μ
  have hΓQ : ∀ k : ℕ, (cubicProjHom fun _ : Fin d ↦ 2 * ((k + R + 1) * h)).ker ≤
      mirrorFoldPeriods (Pi.single μ 1) (2 * h) := fun k ↦
    ker_cubicProjHom_le_mirrorFoldPeriods_single (N := (k + R + 1) * h) (M := k + R + 1)
      (h := h) rfl rfl μ
  have hπ : ∀ k : ℕ, IsTorusReduction
      (((cubicProjHom fun _ : Fin d ↦ 2 * ((k + R + 1) * h)).ker).addSubgroupOf
        (mirrorFoldPeriods (Pi.single μ 1) (2 * h)))
      (bondsOver (Potential.latticeBox d ((k + R + 1) * h - (R + 1) + R)))
      (bondReduction (Potential.latticeTorus d ((k + R + 1) * h - (R + 1) + R))) := fun k ↦
    (isTorusReduction_bondReduction (isTorusReduction_latticeTorus_of_ker_cubicProjHom
      (N := (k + R + 1) * h) (m := (k + R + 1) * h - (R + 1)) (R := R) rfl (hmR k))).addSubgroupOf
        _ (hΓQ k)
  have ha := (isEquivariantAnchor_linkLexAnchor (d := d) (ι := Fin d)).addSubgroup
    (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
  have hΦ : ∀ g : mirrorFoldPeriods (Pi.single μ (1 : ℤ)) (2 * h), Potential.map (actionShift G g)
      (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
          t • foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
            (latticeIsometry (R := ℤ) (G := G)
              (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB) =
      plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
          t • foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
            (latticeIsometry (R := ℤ) (G := G)
              (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB :=
    fun g ↦ map_add_smul_eq (map_actionShift_plaquettePotential _ _ (g : Fin d → ℤ))
      (map_actionShift_foldPotential B g) t
  have hΔ : Tendsto (fun k : ℕ ↦
      bondsOver (Potential.latticeBox d ((k + R + 1) * h - (R + 1) + R))) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun T ↦ ?_
    obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.1 (Potential.tendsto_latticeBox_atTop (d := d))
      (T.image LatticeLink.site)
    refine ⟨n₀, fun k hk l hl ↦ mem_bondsOver.2 (hn₀ _ ?_ (Finset.mem_image_of_mem _ hl))⟩
    have := hge k
    omega
  refine Potential.exists_mem_GP_of_periodicLaws ν β hπ ha hΦ hΔ
    (fun k ↦ ⟨mirrorFoldLaw ((cubicProjHom fun _ : Fin d ↦ 2 * ((k + R + 1) * h)).ker)
      (Pi.single μ 1) (faceReflection μ (hs k) m₀) (faceReflection μ (hs k) (m₀ + 2 * h))
        (k + R + 1) ρ ν β (β * t) B,
      isProbabilityMeasure_mirrorFoldLaw (coe_faceReflection (hsplit := hs k) m₀)
        (coe_faceReflection (hsplit := hs k) (m₀ + 2 * h)) _ ρ hρ ν β (β * t) hB hBC⟩)
    (fun k η A hA ↦ ?_)
    (T := fun v : mirrorFoldPeriods (Pi.single μ 1) (2 * h) ↦ linkShift (v : Fin d → ℤ))
    (fun v ↦ continuous_pi fun l ↦ continuous_apply _)
    (fun k v ↦ measurePreserving_linkShift_mirrorFoldLaw (coe_faceReflection (hsplit := hs k) m₀)
      (coe_faceReflection (hsplit := hs k) (m₀ + 2 * h))
      (mul_two_mul_smul_single_mem_of_ker_cubicProjHom (N := (k + R + 1) * h) (M := k + R + 1)
        (h := h) rfl rfl μ) ρ hρ ν β (β * t) hB v.2)
    (continuous_toFun_latticeIsometry _)
    (fun k ↦ measurePreserving_faceReflection_mirrorFoldLaw (N := (k + R + 1) * h)
      (M := k + R + 1) (h := h) rfl rfl m₀ ρ hρ β (β * t) hB)
    (fun Λ hΛ ↦ ?_) hBm hBC
    (ε := fun k : ℕ ↦ (2 * C * d * R * 2 ^ (d - 1) + 4 * (∑ i : Fin d, ((plaquettePotential
          (fun i : Fin d ↦ Pi.single i (1 : ℤ)) fun g ↦ Fintype.card κ -
            RCLike.re (trace (ρ g : Matrix κ κ ℂ))).normAt ⟨0, i⟩).toReal) * d ^ 2 * R *
              2 ^ (d - 1) / t) / ((k + R + 1 : ℕ) : ℝ))
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat (R + 1)))
    (Eventually.of_forall fun k ↦ integral_sub_le_integral_map_tilted_faceFoldSum_latticeBox
      (N := (k + R + 1) * h) (M := k + R + 1) (h := h) rfl rfl h2 m₀ ρ hρ hβ hBm hslab hBC hR1 hR
      (hmR k) hξ hξP ht)
  · have := isPotential_periodicModification_of_map_actionShift (hπ k) ha hΦ
    have := isAbsolutelySummable_periodicModification_of_map_actionShift (hπ k) ha hΦ
    exact gibbsSpecification_apply_eq_mirrorFoldLaw_latticeBox (N := (k + R + 1) * h)
      (M := k + R + 1) (h := h) rfl rfl hh m₀ (hmR k) ν ρ hρ β t hB hBC hΛ η hA
  · obtain ⟨Nb, hNb⟩ := (Λ.image fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
      max (2 * l.site μ - m₀) (2 * (l.site + Pi.single l.dir 1 : Fin d → ℤ) μ - m₀)).exists_le
    refine eventually_atTop.2 ⟨Nb.toNat, fun k hk ↦
      isReflectionPositiveOn_faceReflection_mirrorFoldLaw (N := (k + R + 1) * h)
        (M := k + R + 1) (h := h) rfl rfl m₀ ρ hρ hβ.le (β * t) hBm hslab hBC hΛ
          fun l hl y hy ↦ ?_⟩
    have hNl := hNb _ (Finset.mem_image_of_mem _ hl)
    have hy' : 2 * y μ - m₀ ≤ Nb := by
      rcases hy with rfl | rfl
      · exact (le_max_left _ _).trans hNl
      · exact (le_max_right _ _).trans hNl
    have hkN : (k : ℤ) ≤ (((k + R + 1) * h : ℕ) : ℤ) := by
      have := hge k
      exact_mod_cast (show k ≤ (k + R + 1) * h by omega)
    have : (Nb.toNat : ℤ) ≤ k := by exact_mod_cast hk
    omega

/-- **The `t → 0` limit along the cubic tori** (YM4/LP L1099–1105 at a coordinate normal): under
the hypotheses of `exists_mem_GP_add_smul_foldPotential_single`, some Wilson Gibbs measure `ρ'`
(a weak limit point of the perturbed limits at `t = 1/(i + 1)`) is invariant under the
translations of `Q_f` and the reflection `θ` in the mirror `2x_μ = m₀`, reflection positive at `θ`
on the closed positive half, and `ξ(B) ≤ ρ'(B)`. -/
theorem exists_mem_GP_foldPotential_single [Inhabited (Fin d)] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (ρ : G →* unitaryGroup κ ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j)
    {β : ℝ} (hβ : 0 < β) (μ : Fin d) (m₀ : ℤ) {h : ℕ} (hh : 0 < h) (h2 : 2 ∣ h)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      m₀ ≤ 2 * y μ ∧ 2 * y μ ≤ m₀ + 2 * h) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ)))]
    [IsPotential (foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
      (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)]
    [IsAbsolutelySummable (foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h))
      (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)]
    {ξ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hξ : ξ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) ν β))
    (hξP : ∀ v ∈ Potential.piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (ξ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ξ) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) ν β),
      (∀ v : mirrorFoldPeriods (Pi.single μ 1) (2 * h), MeasurePreserving
        (linkShift (v : Fin d → ℤ)) (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ') ∧
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)).toFun
        (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ' ∧
      RandomField.IsReflectionPositive (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))
        (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)).toFun
        (mirrorHalfLinks (Pi.single μ 1) m₀) ∧
      ∫ ω, B ω ∂(ξ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ≤
        ∫ ω, B ω ∂(ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) := by
  have key := fun i : ℕ ↦ exists_mem_GP_add_smul_foldPotential_single ν ρ hρ hβ μ m₀ hh h2 hΛ hBm
    hslab hBC hξ hξP (t := 1 / ((i : ℝ) + 1)) (by positivity)
  choose ρs hρs hT hθ hRP hb using key
  exact Potential.exists_mem_GP_of_add_smul ν β tendsto_one_div_add_atTop_nhds_zero_nat ρs hρs
    (T := fun v : mirrorFoldPeriods (Pi.single μ 1) (2 * h) ↦ linkShift (v : Fin d → ℤ))
    (fun v ↦ continuous_pi fun l ↦ continuous_apply _) hT (continuous_toFun_latticeIsometry _) hθ
    hRP hBm hBC hb

end FoldLimit

/-! ### The shift into the slab -/

section Shift

variable {d : ℕ}

/-- **A finite set of bonds is shifted by `2a e_μ` into a slab `m₀ ≤ 2x_μ ≤ m₀ + 4h₀`** above any
height `m₀` (YM4/LP L995–1000: "choose `b ∈ P` so that `B = τ_b A` depends only on bonds above the
mirror … choose an even `h` large enough", here `h = 2h₀`). -/
theorem exists_shift_mem_singleSlab (Λ : Finset (LatticeLink (Fin d → ℤ) (Fin d))) (μ : Fin d)
    (m₀ : ℤ) :
    ∃ a : ℤ, ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ l ∈ Λ,
      ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
        m₀ ≤ 2 * (y μ + 2 * a) ∧ 2 * (y μ + 2 * a) ≤ m₀ + 2 * ((2 * h₀ : ℕ) : ℤ) := by
  obtain ⟨N, hN⟩ := (Λ.image fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
    max |l.site μ| |(l.site + Pi.single l.dir 1 : Fin d → ℤ) μ|).exists_le
  refine ⟨N.natAbs + m₀.natAbs, 2 * N.natAbs + 2 * m₀.natAbs + 1, by omega, fun l hl y hy ↦ ?_⟩
  have hNl := hN _ (Finset.mem_image_of_mem _ hl)
  have hy' : |y μ| ≤ N := by
    rcases hy with rfl | rfl
    · exact (le_max_left _ _).trans hNl
    · exact (le_max_right _ _).trans hNl
  have h := abs_le.1 hy'
  have h1 := le_abs_self N
  have h2 := le_abs_self m₀
  have h3 := neg_abs_le m₀
  have h4 := abs_nonneg (y μ)
  constructor <;> push_cast <;> omega

end Shift

/-! ### Fold domination at the coordinate mirrors -/

section FoldDomination

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace.PseudoMetrizableSpace G]
  [PolishSpace G] {κ : Type} [Fintype κ] [DecidableEq κ]

open scoped ComplexConjugate ComplexOrder BoundedContinuousFunction

/-- **YM4/LP Lemma `lp:lem-fold-domination` at the coordinate mirrors `2x_i = m`**
(`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110; normal `e_i`, every height `m`: site mirrors for
even `m`, bond mirrors for odd `m`): for `β > 0`, a compact metrizable group `G` with a faithful
continuous unitary representation `ρ` and its Haar probability, every bounded real Borel function
`A` of finitely many bonds of `ℤ^{d+1}` and every Wilson DLR state `μ` invariant under
`P = 2ℤ^{d+1}`, there is a Wilson DLR state `ρ'` invariant under `P` with `μ(A) ≤ ρ'(A)`,
invariant under the reflection `θ` in the mirror `2x_i = m` and reflection positive at `θ` on the
continuous local functions of the bonds of the closed positive half. Proof (LP's): shift `A` by
`2a e_i ∈ P` into the closed slab `m ≤ 2x_i ≤ m + 4h₀` (`exists_shift_mem_singleSlab`), take the
limits along the cubic tori and `t → 0` (`exists_mem_GP_foldPotential_single`), upgrade the period
`Q_f` (finite index, `finiteIndex_mirrorFoldPeriods_single`) to `P` by link symmetry
(`measurePreserving_mirrorReflection_and_linkShift_of_mem_GP`), and shift back. -/
theorem exists_foldDomination_single_one (ρ : G →ₜ* unitaryGroup κ ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β) (i : Fin (d + 1)) (m : ℤ)
    (A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ)
    (hA : ∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
      Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A)
    (hAb : ∃ C, ∀ F, |A F| ≤ C)
    (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single i 1) (dotProduct_single_self_dvd_two i) m)).toFun
        (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
      (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        (Λ : Set _) ⊆ mirrorHalfLinks (Pi.single i 1) m →
        ∀ g : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict ((latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single i 1) (dotProduct_single_self_dvd_two i) m)).toFun F))) *
            g (Λ.restrict F)
          ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
      ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
        ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
  classical
  obtain ⟨ΛA, hAm⟩ := hA
  obtain ⟨C, hC⟩ := hAb
  have hAm' : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) ((insert (⟨0, i⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA : Finset _) :
        Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A :=
    hAm.mono (cylinderEvents_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))) le_rfl
  have hAmeas : Measurable A := hAm.mono cylinderEvents_le_pi le_rfl
  obtain ⟨a, h₀, hh₀, hslabA⟩ := exists_shift_mem_singleSlab
    (insert (⟨0, i⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA) i m
  set v : Fin (d + 1) → ℤ := Pi.single i (2 * a) with hvdef
  have hv : v ∈ piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ) := mem_piPeriods.2 fun k ↦ by
    rw [Int.mem_zmultiples_iff, hvdef]
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same]
      exact dvd_mul_right 2 a
    · rw [Pi.single_eq_of_ne hk]
      exact dvd_zero 2
  set ΛB := (insert (⟨0, i⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA).image
    fun l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      (⟨l.site + v, l.dir⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) with hΛBdef
  have hshift : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))
      ↦ G) (ΛB : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))),
      cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G)
        ((insert (⟨0, i⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA : Finset _) :
          Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] (linkShift (G := G) v) :=
    measurable_cylinderEvents_iff.2 fun l hl ↦ measurable_cylinderEvent_apply
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hl)))
  have hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) (ΛB : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] fun ω ↦ A (linkShift v ω) :=
    hAm'.comp hshift
  have hvi : v i = 2 * a := by rw [hvdef, Pi.single_eq_same]
  have hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin (d + 1) → ℤ)),
      m ≤ 2 * y i ∧ 2 * y i ≤ m + 2 * ((2 * h₀ : ℕ) : ℤ) := by
    intro l hl y hy
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
    rcases hy with rfl | rfl
    · have h := hslabA l' hl' l'.site (Set.mem_insert _ _)
      simp only [Pi.add_apply, hvi]
      constructor <;> linarith [h.1, h.2]
    · have h := hslabA l' hl' (l'.site + Pi.single l'.dir 1) (Set.mem_insert_of_mem _ rfl)
      simp only [Pi.add_apply, hvi] at h ⊢
      constructor <;> linarith [h.1, h.2]
  have hBC : ∀ F, |A (linkShift v F)| ≤ C := fun F ↦ hC _
  have hΛB : ΛB.Nonempty := (Finset.insert_nonempty _ _).image _
  have hρm : ∀ p q, Measurable fun x ↦ ((ρ : G →* unitaryGroup κ ℂ) x : Matrix κ κ ℂ) p q :=
    fun p q ↦ ((continuous_subtype_val.comp ρ.continuous).matrix_elem p q).measurable
  have hf : Measurable fun g : G ↦ (Fintype.card κ : ℝ) -
      RCLike.re (trace ((ρ : G →* unitaryGroup κ ℂ) g : Matrix κ κ ℂ)) :=
    measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun p _ ↦ hρm p p))
  have hcf : ∀ g : G, |(Fintype.card κ : ℝ) -
      RCLike.re (trace ((ρ : G →* unitaryGroup κ ℂ) g : Matrix κ κ ℂ))| ≤
        2 * Fintype.card κ := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card ((ρ : G →* unitaryGroup κ ℂ) g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have := isPotential_plaquettePotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) hf
  have := isAbsolutelySummable_plaquettePotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) hcf
  have := isPotential_foldPotential (B := fun ω ↦ A (linkShift v ω))
    (Q := mirrorFoldPeriods (Pi.single i 1) (2 * ((2 * h₀ : ℕ) : ℤ)))
    (θ := latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single i 1) (dotProduct_single_self_dvd_two i) m))
    (hAmeas.comp (measurable_linkShift v)) hBm.dependsOn_of_cylinderEvents hΛB
  have := isAbsolutelySummable_foldPotential (B := fun ω ↦ A (linkShift v ω))
    (Q := mirrorFoldPeriods (Pi.single i 1) (2 * ((2 * h₀ : ℕ) : ℤ)))
    (θ := latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single i 1) (dotProduct_single_self_dvd_two i) m)) (ΛB := ΛB) hBC
  obtain ⟨ρ', hρ'GP, hρ'Q, hρ'θ, hρ'RP, hρ'B⟩ := exists_mem_GP_foldPotential_single ν
    (ρ : G →* unitaryGroup κ ℂ) hρm hβ i m (h := 2 * h₀) (by omega) (dvd_mul_right 2 h₀) hΛB hBm
    hslab hBC hμ.1 fun w hw ↦ hμ.2 ⟨w, hw⟩
  have hper : IsLatticePeriodic (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
    ⟨mirrorFoldPeriods (Pi.single i 1) (2 * ((2 * h₀ : ℕ) : ℤ)),
      finiteIndex_mirrorFoldPeriods_single i (by omega), fun w hw ↦ (hρ'Q ⟨w, hw⟩).map_eq⟩
  have h2 := (measurePreserving_mirrorReflection_and_linkShift_of_mem_GP ρ hρ ν hβ hρ'GP hper).2
  have eA : ∀ ν' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G),
      MeasurePreserving (linkShift v) ν' ν' → ∫ F, A F ∂ν' = ∫ F, A (linkShift v F) ∂ν' :=
    fun ν' hν' ↦ by
      conv_lhs => rw [← hν'.map_eq]
      exact integral_map hν'.measurable.aemeasurable hAmeas.aestronglyMeasurable
  refine ⟨ρ', ⟨hρ'GP, fun w ↦ h2 w w.2⟩, hρ'θ, fun Λ hΛ g ↦ hρ'RP Λ hΛ _ ?_
    ⟨‖g‖, fun F ↦ g.norm_coe_le_norm _⟩, ?_⟩
  · refine (g.continuous.measurable.comp (Finset.measurable_restrict Λ)).cylinderEvents_of_dependsOn
      fun F F' hFF' ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    funext l
    exact hFF' l l.2
  · rw [eA _ (hμ.2 ⟨v, hv⟩), eA _ (h2 v hv)]
    exact hρ'B

/-- **YM4/LP Lemma `lp:lem-fold-domination` at every coordinate mirror** (`YM4/LP/YM4_LP.tex`
L982–990; the coordinate mirrors `x_i ∈ ½ℤ`, L1118–1120): for `β > 0`, a compact metrizable group
`G` with a faithful continuous unitary representation `ρ` and its Haar probability, the normal
`n = u e_i` (`u = ±1`) and every height `m`, every bounded real Borel function `A` of finitely
many bonds of `ℤ^{d+1}` and every Wilson DLR state `μ` invariant under `P = 2ℤ^{d+1}`: there is
a Wilson DLR state `ρ'` invariant under `P` with `μ(A) ≤ ρ'(A)`, invariant under the reflection
`θ` in `mirror n m` and reflection positive at `θ` on the continuous local functions of the bonds
of the closed positive half. Proof: the sign change `x ↦ (u x_i, x_k)` maps the mirror `2x_i = m`
(`exists_foldDomination_single_one`) onto `mirror n m`, and fold domination is transported
(`exists_foldDomination_of_conj`). -/
theorem exists_foldDomination_single (ρ : G →ₜ* unitaryGroup κ ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β) (i : Fin (d + 1)) (u : ℤˣ) {n : Fin (d + 1) → ℤ}
    (hnu : n = Pi.single i (u : ℤ)) (hn : n ⬝ᵥ n ∣ 2) (m : ℤ)
    (A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ)
    (hA : ∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
      Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A)
    (hAb : ∃ C, ∀ F, |A F| ≤ C)
    (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection n hn m)).toFun
        (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
      (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        (Λ : Set _) ⊆ mirrorHalfLinks n m →
        ∀ g : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict ((latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection n hn m)).toFun F))) * g (Λ.restrict F)
          ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
      ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
        ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
  have hs : (SemidirectProduct.inl fun k ↦ if k = i then u else 1 : SignedPerm (Fin (d + 1))) •
      (Pi.single i 1 : Fin (d + 1) → ℤ) = n := by
    rw [hnu, SignedPerm.inl_smul]
    funext k
    rcases eq_or_ne k i with rfl | hki
    · simp [Units.smul_def]
    · simp [hki]
  refine exists_foldDomination_of_conj ρ ν β
    (SemidirectProduct.inr (SemidirectProduct.inl fun k ↦ if k = i then u else 1))
    (dotProduct_single_self_dvd_two i) m (fun A' hA' hAb' μ' hμ' ↦
      exists_foldDomination_single_one ρ hρ ν hβ i m A' hA' hAb' μ' hμ') hn hs ?_ A hA hAb μ hμ
  simp

end FoldDomination

end LatticeGauge
