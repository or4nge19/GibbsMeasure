/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleCellArray

/-!
# Admissible observables in small coordinate cells

An open coordinate cell of width at most one contains neither a positive-dimensional
lattice cell nor a closed fermion support cube. Its full admissible space is the span
of the constant observable `1`, including at half-integer offsets.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

namespace CubicalCochain

/-- An open coordinate cell of width at most one contains no lattice cell of positive
dimension. The offsets are doubled, so odd offsets give link walls. -/
theorem cellsIn_realCell_coordFrame_eq_empty {ι : Type*} [Fintype ι] [LinearOrder ι]
    (O κ : ι → ℤ) {W : ℤ} (hW : W ≤ 2) {k : ℕ} (hk : 0 < k) :
    cellsIn (realCell coordFrame O W κ) k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro c hc
  obtain ⟨μ, hμ⟩ := Finset.card_pos.1 (show 0 < (c.dirs : Finset ι).card by
    simpa only [Set.powersetCard.card_eq] using hk)
  have h0 := hc (show intVec c.site ∈ cellSet c from fun i ↦
    ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩) μ
  have h1 := hc (show (fun i ↦ (c.site i : ℝ) +
      if i ∈ (c.dirs : Finset ι) then 1 else 0) ∈ cellSet c from fun i ↦
    ⟨fun hi ↦ by simp [hi], fun hi ↦ by simp [hi]⟩) μ
  rw [realDot_coordFrame] at h0 h1
  simp only [intVec, hμ, ite_true] at h0 h1
  have hW' : (W : ℝ) ≤ 2 := by exact_mod_cast hW
  push_cast at h0 h1
  linarith [h0.1, h1.2]

end CubicalCochain

namespace AbelianGauge

/-- An open coordinate cell of width at most one contains no closed fermion support cube. -/
theorem boxSites_realCell_coordFrame_eq_empty {n : ℕ} {s : Type*}
    (O κ : Fin (n + 1) → ℤ) {W : ℤ} (hW : W ≤ 2) :
    boxSites (s := s) (realCell coordFrame O W κ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  have h0 := hx (show (fun i ↦ (x.1.1 i : ℝ) - 1 / 2) ∈
      cube (intVec x.1.1) (1 / 2) from fun i ↦ by simp [intVec]) (0 : Fin (n + 1))
  have h1 := hx (show (fun i ↦ (x.1.1 i : ℝ) + 1 / 2) ∈
      cube (intVec x.1.1) (1 / 2) from fun i ↦ by simp [intVec]) (0 : Fin (n + 1))
  rw [realDot_coordFrame] at h0 h1
  have hW' : (W : ℝ) ≤ 2 := by exact_mod_cast hW
  push_cast at h0 h1
  linarith [h0.1, h1.2]

variable {n : ℕ} {s : Type*}
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- If a region has no lattice cells of positive dimension and no fermion support cubes,
its admissible observables are exactly the constant scalars. -/
theorem admissible_eq_span_one_of_no_cells {r : ℝ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} (hU : ∀ k, 0 < k → cellsIn U k = ∅)
    (hX : boxSites (s := s) U = ∅) :
    admissible s r Γ U = Submodule.span ℂ {1} := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro F ⟨k, y, ρ, G, Φ, P, hB, -, hG, hP, hΦ, -, -, rfl⟩
    have hP0 : P = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun σ hσ ↦ by
      have h := hP σ hσ
      change σ ∈ cellsIn U 2 at h
      simp only [hU 2 (by decide), Set.mem_empty_iff_false] at h
    have hGc (j : Fin k) : ∃ z : ℂ, G j = z • 1 := by
      have hGj := (Submodule.mem_inf.1 (hG j)).1
      have hconst (A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
          G j A = G j 0 := hGj.1 A 0 fun b hb ↦ by
        have h : b ∈ cellsIn U 1 := Set.Subset.trans hb (hB j)
        simp only [hU 1 (by decide), Set.mem_empty_iff_false] at h
      refine ⟨coverCoeff ∅ (G j 0), funext fun A ↦ (hconst A).trans ?_⟩
      apply ext_coverCoeff
      intro Ψ
      simp only [Pi.smul_apply, Pi.one_apply, map_smul, coverCoeff_one]
      by_cases hΨ : Ψ = ∅
      · subst hΨ
        simp
      · have hzero : coverCoeff Ψ (G j 0) = 0 := by
          obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hΨ
          apply hGj.2.1 0 Ψ ⟨g, hg, ?_⟩
          intro hx
          have h : (ofLex g).1 ∈ boxSites U := Set.Subset.trans hx (hB j)
          simp only [hX, Set.mem_empty_iff_false] at h
        simp [hzero, Ne.symm hΨ]
    choose z hz using hGc
    apply Submodule.mem_span_singleton.2
    refine ⟨Φ 0 * ∏ j, z j, funext fun A ↦ ?_⟩
    have hΦ0 := hΦ (coboundary (fun i ↦ Pi.single i 1) 1 A) 0
      (by simp only [hP0, Finset.notMem_empty, IsEmpty.forall_iff, implies_true])
    simp only [Pi.smul_apply, Pi.one_apply, hz, hΦ0]
    have hp : (List.ofFn fun j ↦ (z j • 1 : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))).prod =
        (∏ j, z j) • 1 := by
      simpa only [List.map_ofFn, Function.comp_def, id_eq, List.prod_ofFn,
        List.ofFn_const, List.prod_replicate, one_pow] using
        list_prod_map_smul (List.ofFn (id : Fin k → Fin k)) z
          (fun _ ↦ (1 : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)))
    rw [hp, mul_smul]
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (one_mem_admissible r Γ U)

/-- The full admissible space of an open coordinate cell of width at most one is the
span of `1`, at every doubled offset and every period group. -/
theorem admissible_realCell_coordFrame_eq_span_one {r : ℝ}
    (Γ : AddSubgroup (Fin (n + 1) → ℤ)) (O κ : Fin (n + 1) → ℤ) {W : ℤ} (hW : W ≤ 2) :
    admissible s r Γ (realCell coordFrame O W κ) = Submodule.span ℂ {1} :=
  admissible_eq_span_one_of_no_cells
    (fun _ hk ↦ cellsIn_realCell_coordFrame_eq_empty O κ hW hk)
    (boxSites_realCell_coordFrame_eq_empty O κ hW)

end AbelianGauge
