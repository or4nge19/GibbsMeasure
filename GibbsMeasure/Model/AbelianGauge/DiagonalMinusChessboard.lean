/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSeam

/-!
# The diagonal chessboard estimate on the cubic torus

The two insertions in the fold Hölder inequality are constructed from admissible cell
observables. The placements and the seam gauge identify their folds with products of the
carrier's wall copies. Both diagonal wall kinds, every admissible offset, and every source width
are covered by `norm_chamberFunctional_cubicTorus_le_prod_wallCopy_of_admissible_offset`, a
REDUCTION of [QED3, eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072) on `C(n, n, n)`,
NOT the source statement: both sides read the cover observables by the unsigned quotient map
`quotRead` on translated periodic backgrounds. The source evaluates them in `Gr_𝕋`, with
`ψ(x + γ) = χ(γ) ψ(x)` (L776–797, L1506–1507), and folds them with its copies (L2025–2040). The
identification of the two (covering trivialization, local evaluation on the cells, intertwining
of the copies) is proved in `DiagonalMinusSource`, whose
`norm_chamberFunctional_cubicTorus_source_le_prod_fold_of_offset` is the source statement on
`C(n, n, n)` (RV37 F1; Divergences LP1-GRASSMANN-SLAB).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

open MeasureTheory.GibbsMeasure (cellMove)

namespace AbelianGauge

open Matrix (fromBlocks pauli)

open Classical in
/-- The two-slab fold bound on the cubic torus for the full admissible cell class, at doubled
offset `O₀ = 2`. Both slab insertions, their growth bounds and their placements are constructed
from the cell observables. The seam gauge is moved into the backgrounds on both tori.

This is the cell instance of the fold Hölder reduction used by
`norm_chamberFunctional_cubicTorus_le_prod_wallCopy_of_admissible_offset`. -/
theorem norm_chamberFunctional_cubicTorus_sq_le_diagMinus_folds {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) {O : Fin 3 → ℤ} (hO : O 0 = 2)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (Y : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
        (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hY : ∀ κ c, (Y κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) ![-1, 1, 0]))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ ^ 2 ≤
      ∏ l : Fin 2, ‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ![-1, 1, 0]))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r (fun q ↦
            (((∏ x : Fin (k + 1) × (∀ i : Fin 2,
              Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
                Y (Fin.insertNth 0 (halfLayer l x.1) x.2)) *
              diagReflectAutAt (m := m) (by decide)
                (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
                (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r)
                isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
                ((m : ℤ) + 1) (∏ x : Fin (k + 1) × (∀ i : Fin 2,
                  Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
                    Y (Fin.insertNth 0 (halfLayer l x.1) x.2))) q : _))‖ := by
  classical
  have hr : 0 < r := Fact.out
  let S := planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
    diagMinusNormal
  have hSec : ∀ v, v ∈ S ↔ v ∈
      diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 :=
    fun _ ↦ mem_planeSection
  let hS := dotProduct_eq_zero_of_isSection hSec
  let hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (o H' : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) o H') :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin o H'
    Fintype.ofFinite _
  let b : ℤ := (m : ℤ) / 2
  let ε : ℤ := (m : ℤ) % 2
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hε : 0 ≤ ε := Int.emod_nonneg _ (by decide)
  have hε1 : ε ≤ 1 := by dsimp [ε]; omega
  have hmb : (m : ℤ) = 2 * b + ε := by dsimp [b, ε]; omega
  have hN₀ : 2 * b + ε = ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) * (H : ℤ) := by
    rw [← hmb, hm]
    push_cast
    rfl
  have hN₁ : (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 1 + 2) * (H : ℤ) ≤
      2 * ((2 * m : ℕ) : ℤ) := by
    change (2 * ((2 * k + 1 : ℕ) : ℤ) + 2) * (H : ℤ) ≤ _
    rw [hm]
    push_cast
    ring_nf
    rfl
  have hN₂ : (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 2 + 2) * (H : ℤ) ≤
      ((2 * m : ℕ) : ℤ) := by
    change (2 * (k : ℤ) + 2) * (H : ℤ) ≤ _
    rw [hm]
    push_cast
    ring_nf
    rfl
  have hx₀ : O 0 = 2 * planeHeight hS (planeCylinderHom S (Pi.single 0 1)) := by
    rw [planeHeight_single_diagMinus hS 0, hO]
    norm_num [diagMinusNormal]
  obtain ⟨F₀, F₁, hs₀, hs₁, hF₀m, hF₁m, ⟨κ, CF, hκ, hCF, hF₀, hF₁⟩, hp₀, hp₁⟩ :=
    exists_slabLayers_diagMinus hS hfin (H₀ := 2 * b + ε) (H₁ := 2 * b + 2 * ε)
      (le_of_isSection hSec) hH rfl rfl
      hN₀ hN₁ hN₂ (planeCylinderHom S (Pi.single 0 1)) hx₀ hF
  let G₀ := ∏ x : Fin (k + 1) × (∀ i : Fin 2,
      Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
    G (Fin.insertNth 0 (halfLayer 0 x.1) x.2)
  let G₁ := ∏ x : Fin (k + 1) × (∀ i : Fin 2,
      Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
    G (Fin.insertNth 0 (halfLayer 1 x.1) x.2)
  let Y₀ := ∏ x : Fin (k + 1) × (∀ i : Fin 2,
      Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
    Y (Fin.insertNth 0 (halfLayer 0 x.1) x.2)
  let Y₁ := ∏ x : Fin (k + 1) × (∀ i : Fin 2,
      Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
    Y (Fin.insertNth 0 (halfLayer 1 x.1) x.2)
  let Θ := diagReflectAutAt (m := m) (by decide)
    (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
    (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r)
    isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
    (2 * b + 1 + ε)
  have hoH : twoClassOfs ε 0 + (2 * b + 2 * ε) = 2 * (b + ε) := by
    change 0 + (2 * b + 2 * ε) = _
    ring
  have hHo : (2 * b + ε) + twoClassOfs ε 1 = 2 * (b + ε) := by
    change (2 * b + ε) + ε = _
    ring
  have hSecC : ∀ v, v ∈ S ↔ v ∈ cubicTorus ((2 * m : ℕ) : ℤ) ∧
      diagMinusNormal ⬝ᵥ v = 0 := fun v ↦ by
    have hc := isSection_diagTorus_diagMinus (m : ℤ) v
    rw [mem_planeSection] at hc
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hSec v).trans hc.symm
  have hinjC := injOn_chamberProj_cubicTorus_diagMinus_slabs hSecC hS hb hε hmb hoH hHo rfl
  have hinjD := injOn_chamberProj_diagTorus_diagMinus_slabs hSec hS hb hε hmb hoH hHo
  have hpC₀ := hp₀ (planeProj (le_of_isSection hSecC))
    (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
    (planeProj_planeCylinderHom _) (injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2)
      _ _ hinjC.1)
  have hpC₁ := hp₁ (planeProj (le_of_isSection hSecC))
    (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
    (planeProj_planeCylinderHom _) (injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2)
      _ _ hinjC.2)
  have hpD₀ := hp₀ (planeProj (le_of_isSection hSec))
    (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
    (planeProj_planeCylinderHom _) (injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2)
      _ _ hinjD.1)
  have hpD₁ := hp₁ (planeProj (le_of_isSection hSec))
    (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
    (planeProj_planeCylinderHom _) (injective_chamberProj_of_injOn (s := Fin 2 ⊕ Fin 2)
      _ _ hinjD.2)
  have hpGC₀ := fun A z ↦ (hpC₀ A z).symm
  have hpGC₁ := fun A z ↦ (hpC₁ A z).symm
  have hpYD₀ := fun A z ↦ (hpD₀ A z).symm
  have hpYD₁ := fun A z ↦ (hpD₁ A z).symm
  simp only [← hG] at hpGC₀ hpGC₁
  simp only [← hY] at hpYD₀ hpYD₁
  let Φ := gaugeAut (Fin 2 ⊕ Fin 2)
    (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r
    (diagLevelGauge (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m))
      fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) (G₀ * G₁)
  let Ψ₀ := gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
    (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r
    (diagLevelGauge (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m))
      fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) (Y₀ * Θ Y₀)
  let Ψ₁ := gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
    (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r
    (diagLevelGauge (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m))
      fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) (Θ Y₁ * Y₁)
  have key := norm_chamberFunctional_cubicTorus_diagMinus_sq_le_pauli hSec hS hfin r w ρ M
    (by rw [planeHeight_zsmul_diagMinusNormal]; rfl)
    (show twoClassOfs ε 0 < 2 * b + ε from by change 0 < _; omega)
    (by rw [planeHeight_zsmul_diagMinusNormal]; change _ = _ + 0; ring)
    (show twoClassOfs ε 1 < 2 * b + 2 * ε from by change ε < _; omega)
    hoH hHo (le_of_isSection hSecC) rfl hb hε hε1 hmb hr hw hρ hF₀m hF₁m hκ hCF
    (fun D K ↦ (mul_le_mul_of_nonneg_right (norm_repr_le_weightedCoeffNorm _ _)
      (slabWeight_nonneg _ D)).trans (hF₀ D))
    (fun D K ↦ (mul_le_mul_of_nonneg_right (norm_repr_le_weightedCoeffNorm _ _)
      (slabWeight_nonneg _ D)).trans (hF₁ D))
    (Φ := fun q ↦ (Φ q : ExteriorAlgebra ℂ _))
    (fun A z ↦ coe_gaugeAut_mul_apply_cubicTorus_diagMinus hSecC hS hfin r hb hε hmb
      hoH hHo rfl hs₀
      (fun A z ↦ by
        refine Eq.trans ?_ (hpGC₀ A z)
        simp only [G₀, Finset.prod_apply, Subtype.coe_eta]
        congr 1)
      (fun A z ↦ by
        refine Eq.trans ?_ (hpGC₁ A z)
        simp only [G₁, Finset.prod_apply, Subtype.coe_eta]
        congr 1) A z)
    (Ψ₀ := fun q ↦ (Ψ₀ q : ExteriorAlgebra ℂ _))
    (fun A z ↦ coe_gaugeAut_mul_diagReflectAutAt_apply_diagMinus hSec hS hfin r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
      hb hε hmb hoH hHo hs₀
      (fun A z ↦ by
        refine Eq.trans ?_ (hpYD₀ A z)
        simp only [Y₀, Finset.prod_apply, Subtype.coe_eta]
        congr 1) A z)
    (Ψ₁ := fun q ↦ (Ψ₁ q : ExteriorAlgebra ℂ _))
    (fun A z ↦ coe_gaugeAut_diagReflectAutAt_mul_apply_diagMinus hSec hS hfin r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
      hb hε hmb hoH hHo hs₁
      (fun A z ↦ by
        refine Eq.trans ?_ (hpYD₁ A z)
        simp only [Y₁, Finset.prod_apply, Subtype.coe_eta]
        congr 1) A z)
  dsimp only [Φ, Ψ₀, Ψ₁] at key
  rw [chamberFunctional_cubicDiagBackground_gaugeAut_diagSeam rfl (by omega),
    chamberFunctional_diagTorusBackground_prime_gaugeAut_diagSeam m (2 * m) (2 * m) (by omega),
    chamberFunctional_diagTorusBackground_prime_gaugeAut_diagSeam m (2 * m) (2 * m) (by omega)]
    at key
  rw [mul_comm (Θ Y₁) Y₁] at key
  rw [Fin.prod_univ_two]
  have hprod : ∏ κ, G κ = G₀ * G₁ :=
    (prod_eq_prod_halfLayer 0 G).trans (Fin.prod_univ_two _)
  rw [hprod]
  have hmirror : 2 * b + 1 + ε = (m : ℤ) + 1 := by omega
  simpa only [Θ, hmirror, Y₀, Y₁] using key

open Classical in
/-- The two-slab cubic fold bound at both adjacent seam positions. The level-one sign
 gauge fixes the admissible arrays and their folds, so both diagonal wall kinds are covered. -/
theorem norm_chamberFunctional_cubicTorus_sq_le_diagMinus_folds_of_wallKind {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) {O : Fin 3 → ℤ} (hO : O 0 = 2) (oddMinus : Bool)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (Y : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
        (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hY : ∀ κ c, (Y κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) ![bif oddMinus then 0 else -1, 1,
            0]))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ ^ 2 ≤
      ∏ l : Fin 2, ‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ![bif oddMinus then 0 else -1,
            1, 0]))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r (fun q ↦
            (((∏ x : Fin (k + 1) × (∀ i : Fin 2,
              Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
                Y (Fin.insertNth 0 (halfLayer l x.1) x.2)) *
              diagReflectAutAt (m := m) (by decide)
                (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
                (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r)
                isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
                ((m : ℤ) + 1) (∏ x : Fin (k + 1) × (∀ i : Fin 2,
                  Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
                    Y (Fin.insertNth 0 (halfLayer l x.1) x.2))) q : _))‖ := by
  classical
  have hs := norm_chamberFunctional_cubicTorus_sq_le_diagMinus_folds hH hm hm4 r hw hρ M
    hO hF G hG Y hY
  cases oddMinus
  · exact hs
  · let G' := fun κ q ↦ (⟨quotRead (QuotientAddGroup.mk'
      (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) q,
      quotRead_mem_even (hF κ) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    let Y' := fun κ q ↦ (⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) q,
      quotRead_mem_even (hF κ) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    have hGG : G = G' := funext fun κ ↦ funext fun q ↦ Subtype.ext (hG κ q)
    have hYY : Y = Y' := funext fun κ ↦ funext fun q ↦ Subtype.ext (hY κ q)
    rw [hGG, hYY] at hs ⊢
    have hN : (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 2) * H = 2 * m := by
      simp only [Matrix.cons_val_zero]
      rw [hm]
      ring
    have hwall : 2 * ((m : ℤ) + 1) =
        O 0 + 2 * (H : ℤ) * ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) := by
      rw [hO, hm]
      push_cast
      ring
    have hc := chamberFunctional_diagMinus_seam_shift_eq
      (Γ := cubicTorus ((2 * m : ℕ) : ℤ)) (s := Fin 2 ⊕ Fin 2) (r := r)
      (by omega : 2 ≤ m) hN (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))
      (u := ![0, 1, 0]) (v := ![-1, 1, 0]) rfl rfl
      (by rw [pullbackLinkField_translate_axisCoordSeam_of_eq_zero _ rfl,
        pullbackLinkField_translate_axisCoordSeam_of_eq_zero _ rfl]) hO hF
    simp only [G', Finset.prod_apply] at hs ⊢
    rw [hc] at hs
    have hd (l : Fin 2) := chamberFunctional_diagTorusPrime_fold_seam_shift_eq
      (by omega : 2 ≤ m) r (Fact.out : 0 < r) isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) w ρ M hN hO hwall hF
      (fun l ↦ ∏ x : Fin (k + 1) × (∀ i : Fin 2,
        Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
        Y' (Fin.insertNth 0 (halfLayer l x.1) x.2)) (fun _ ↦ rfl) l
    simp_rw [hd] at hs
    exact hs

open Classical in
open scoped ComplexOrder in
/-- The cubic chessboard estimate at the four normalized diagonal offsets. The two wall
kinds have doubled offsets `(2, 2, O₂)` and `(2, 0, O₂)`, with `O₂ = 0` or `-1`. The translations
are pinned respectively to `u = e₀ - e₁` and `u = -e₁`; every source width is allowed. -/
theorem norm_chamberFunctional_cubicTorus_le_prod_wallCopy_at_normalized_offset {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (site oddMinus : Bool)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![2, bif oddMinus then 0 else 2, bif site then 0 else -1] (2 * (H : ℤ))
        fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) ![bif oddMinus then 0 else -1, 1,
            0]))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-((bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 - Pi.single 1 1 : Fin 3 →
                ℤ) + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-((bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 -
                Pi.single 1 1 : Fin 3 → ℤ) +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-((bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 -
                  Pi.single 1 1 : Fin 3 → ℤ) +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  classical
  have hr : 0 < r := Fact.out
  have : Countable (PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal)) := Quotient.countable
  let _ : Encodable ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let u : Fin 3 → ℤ := (bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 - Pi.single 1 1 : Fin
    3 → ℤ)
  have hu : -u = (![bif oddMinus then 0 else -1, 1, 0] : Fin 3 → ℤ) := by
    cases oddMinus <;> funext i <;> fin_cases i <;> simp [u]
  have hO : ∀ i, (![2, bif oddMinus then 0 else 2, bif site then 0 else -1] : Fin 3 → ℤ) i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i) u
        := by
    intro i
    cases oddMinus <;> fin_cases i <;> simp [u, dotInt_diagFrame_zero, dotInt_diagFrame_one,
      dotInt_diagFrame_two]
  let Y := fun κ q ↦ (⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
    ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) q,
      quotRead_mem_even (hF _) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _))
  let B := fun κ ↦ chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-((bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 - Pi.single 1 1 : Fin 3 →
                ℤ) + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-((bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 -
                Pi.single 1 1 : Fin 3 → ℤ) +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-((bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 -
                  Pi.single 1 1 : Fin 3 → ℤ) +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩) κ') q : _))
  let A := fun l : Fin 2 ↦ ∏ x : Fin (k + 1) × (∀ i : Fin 2,
    Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
      B (Fin.insertNth 0 (halfLayer l x.1) x.2) ^
        (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ))
  have h₀ := norm_chamberFunctional_diagTorusPrime_mul_diagReflectAutAt_le (site := site)
    (oddMinus := oddMinus) hH hm (by omega) r hw hρ M u hO rfl hF
  have h₁ := norm_chamberFunctional_diagTorusPrime_diagReflectAutAt_mul_le (site := site)
    (oddMinus := oddMinus) hH hm (by omega) r hw hρ M u hO rfl hF
  have hs := norm_chamberFunctional_cubicTorus_sq_le_diagMinus_folds_of_wallKind hH hm hm4 r hw hρ M
    rfl oddMinus hF G hG Y (fun _ _ ↦ rfl)
  let Θ := diagReflectAutAt (m := m) (by decide)
    (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
    (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r)
    isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
    ((m : ℤ) + 1)
  let Yl := fun l : Fin 2 ↦ ∏ x : Fin (k + 1) × (∀ i : Fin 2,
    Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
      Y (Fin.insertNth 0 (halfLayer l x.1) x.2)
  let Z := fun l : Fin 2 ↦ chamberFunctional (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ![bif oddMinus then 0 else -1,
            1, 0]))
      (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
      (fun q ↦ ((Yl l * Θ (Yl l)) q : _))
  let Zr := fun l : Fin 2 ↦ chamberFunctional (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ![bif oddMinus then 0 else -1,
            1, 0]))
      (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
      (fun q ↦ ((Θ (Yl l) * Yl l) q : _))
  rw [hu] at h₀ h₁
  change ((‖Z 0‖ : ℝ) : ℂ) ≤ A 0 ^ 2 at h₀
  change ((‖Zr 1‖ : ℝ) : ℂ) ≤ A 1 ^ 2 at h₁
  have hZr : Zr 1 = Z 1 := by
    dsimp only [Zr, Z]
    congr 1
    funext q
    exact congrArg Subtype.val (congrFun (mul_comm (Θ (Yl 1)) (Yl 1)) q)
  rw [hZr] at h₁
  change _ ≤ ∏ l : Fin 2, ‖Z l‖ at hs
  rw [Fin.prod_univ_two] at hs
  let N := fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1
  let _ (i : Fin 3) : NeZero (N i) := ⟨by dsimp [N]; omega⟩
  have ha : m = N 0 * H := hm
  have hb : 2 * m = N 1 * H := by dsimp [N]; rw [hm]; ring
  have hc : m = N 2 * H := hm
  have hOD : ∀ i, (![2, bif oddMinus then 0 else 2, bif site then 0 else -1] : Fin 3 → ℤ) i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3
          → ℤ)) := by
    intro i
    cases oddMinus <;> fin_cases i <;> simp [u, dotInt_diagFrame_zero, dotInt_diagFrame_one,
      dotInt_diagFrame_two]
  have hnn : ∀ κ, 0 ≤ B κ :=
    (chamberFunctional_diagTorus_translate_chessboard_of_admissible m (2 * m) m N r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
      (site := site) (oddMinus := oddMinus) ha hb hc hw hρ M hr (u + (bif oddMinus then Pi.single
        0 1 else Pi.single 1 1 : Fin 3 → ℤ)) hOD hF Y
      (fun _ _ ↦ rfl)).2
  have hroot : ∀ κ, 0 ≤ B κ ^
      (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
    intro κ
    rw [Complex.eq_re_of_ofReal_le (hnn κ), ← Complex.ofReal_natCast,
      ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (Complex.nonneg_iff.1 (hnn κ)).1]
    exact Complex.zero_le_real.2 (Real.rpow_nonneg (Complex.nonneg_iff.1 (hnn κ)).1 _)
  have hA : ∀ l, 0 ≤ A l := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hroot _
  have hAeq : ∀ l, A l = ((A l).re : ℂ) := fun l ↦ Complex.eq_re_of_ofReal_le (hA l)
  rw [hAeq 0, ← Complex.ofReal_pow] at h₀
  rw [hAeq 1, ← Complex.ofReal_pow] at h₁
  have h₀r := Complex.real_le_real.1 h₀
  have h₁r := Complex.real_le_real.1 h₁
  have hs' := hs.trans (mul_le_mul h₀r h₁r (norm_nonneg _) (sq_nonneg _))
  rw [show (A 0).re ^ 2 * (A 1).re ^ 2 = ((A 0).re * (A 1).re) ^ 2 by ring] at hs'
  have hle := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (Complex.nonneg_iff.1 (hA 0)).1 (Complex.nonneg_iff.1 (hA 1)).1)).1 hs'
  have hprod : (∏ κ, B κ ^
      (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ))) =
      A 0 * A 1 :=
    (prod_eq_prod_halfLayer 0 _).trans (Fin.prod_univ_two _)
  change _ ≤ ∏ κ, B κ ^
    (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ))
  rw [hprod, hAeq 0, hAeq 1, ← Complex.ofReal_mul]
  exact Complex.real_le_real.2 hle

open Classical in
open scoped ComplexOrder in
/-- The cubic chessboard estimate at doubled offsets `(2, 2, 0)` and `(2, 2, -1)`, for every
source width and admissible observable. The cell folds use the source's copies, their
nonnegative partition functions and exponent `1/N`. This is the `oddMinus = false` instance of
`norm_chamberFunctional_cubicTorus_le_prod_wallCopy_at_normalized_offset`. -/
theorem norm_chamberFunctional_cubicTorus_le_prod_wallCopy_at_two {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (site : Bool)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![2, 2, bif site then 0 else -1] (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) ![-1, 1, 0]))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-((Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) + (Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-((Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) +
                  (Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site false c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site false
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-((Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) +
                    (Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  exact norm_chamberFunctional_cubicTorus_le_prod_wallCopy_at_normalized_offset
    hH hm hm4 r hw hρ M site false hF G hG

open Classical in
open scoped ComplexOrder in
/-- The cubic diagonal chessboard estimate on the translated source cells. Both wall kinds
and both site/link positions in the third direction are included, with the source copies
conjugated by the same translation that moves the background. -/
theorem norm_chamberFunctional_cubicTorus_translate_le_prod_wallCopy {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (site oddMinus : Bool) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ))
        fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u)))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  classical
  have hr : 0 < r := Fact.out
  let d : Fin 3 → ℤ :=
    bif oddMinus then -Pi.single 1 1 else Pi.single 0 1 - Pi.single 1 1
  let a := d - u
  have hd : -d = (![bif oddMinus then 0 else -1, 1, 0] : Fin 3 → ℤ) := by
    cases oddMinus <;> funext i <;> fin_cases i <;> simp [d]
  have hA (i : Fin 3) :
      (![2, bif oddMinus then 0 else 2, bif site then 0 else -1] : Fin 3 → ℤ) i =
        O i + 2 * dotInt (diagFrame i) a := by
    rw [hO i]
    cases oddMinus <;> fin_cases i <;>
      simp [a, d, dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] <;> ring
  have hF' (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
      obsTranslate a (F κ) ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
        (realCell diagFrame ![2, bif oddMinus then 0 else 2, bif site then 0 else -1]
          (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) := by
    have h := obsTranslate_mem_admissible (hF κ) a
    rwa [image_add_realCell_offset diagFrame _ _ hA] at h
  have hG' (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) q :
      (shiftAut (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) a) (G κ) q :
        ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk'
          (cubicTorus ((2 * m : ℕ) : ℤ))) r (obsTranslate a (F κ)) q := by
    rw [quotRead_obsTranslate hr.ne' (hF κ)
      (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) a q, ← hG κ]
    rfl
  have key := norm_chamberFunctional_cubicTorus_le_prod_wallCopy_at_normalized_offset
    hH hm hm4 r hw hρ M site oddMinus hF'
    (fun κ ↦ shiftAut (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) a) (G κ)) hG'
  have hC : QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) a +
      QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-d) =
        QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u) := by
    rw [← map_add]
    exact congrArg _ (by dsimp [a]; abel)
  have hPG : ∏ κ, shiftAut (QuotientAddGroup.mk'
      (cubicTorus ((2 * m : ℕ) : ℤ)) a) (G κ) =
      shiftAut (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) a) (∏ κ, G κ) :=
    (map_prod _ _ _).symm
  rw [← hd, hPG, chamberFunctional_translate_shiftAut_eq hr _ w ρ M _ hC] at key
  let Y := fun κ q ↦ (⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
    ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) q,
    quotRead_mem_even (hF κ) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _))
  let Y' := fun κ q ↦ (⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
    ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (obsTranslate a (F κ)) q,
    quotRead_mem_even (hF' κ) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _))
  have hY (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
      shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) a) (Y κ) = Y' κ := by
    funext q
    apply Subtype.ext
    dsimp only [Y', Y]
    rw [quotRead_obsTranslate hr.ne' (hF κ) (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) a q]
    rfl
  have hD : QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) a + QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-(d + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) =
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))) := by
    rw [← map_add]
    exact congrArg _ (by dsimp [a]; abel)
  have hD' := (add_comm _ _).trans hD
  refine key.trans_eq (Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ _)
    (chamberFunctional_translate_prod_cellMove_conj hr _ w ρ M _
      (fun c j i y ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
        (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
          ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
        ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) y) hD hD' κ (hY κ)))

open Classical in
open scoped ComplexOrder in
/-- Reduction of [QED3, eq:slab-chessboard-diagonal] (QED3.tex 31a47c5 L2068–2072) on `C(n, n, n)`,
NOT the source statement: the carrier inequality at every admissible diagonal offset, for every
source width and every admissible observable. Here `n = 2m ≥ 8`, `m = (k + 1)H`, and the number
of cells is `N = (2k + 2)(4k + 4)(2k + 2)`; the exponent is `1/N` with no additional constant.
The two wall kinds and the lattice translation `u` are obtained from the doubled offsets; `O₂` is
any integer. Both sides read `F κ` by the unsigned `quotRead` on the translated backgrounds
`τ_{-u}^*(R₋R₃)` and `τ_{-u-e}^* τ_D` and fold through the carrier's wall copies conjugated by
that translation. Their identification with the source's character-twisted evaluation
(L776–797, L1506–1507) and `Fold_D` (L2025–2040) is `chamberFunctional_cubicTorus_coverTwist_eq`
and `chamberFunctional_diagTorus_coverTwist_fold_eq` (DiagonalMinusSource); the source statement
is `norm_chamberFunctional_cubicTorus_source_le_prod_fold_of_offset`. -/
theorem norm_chamberFunctional_cubicTorus_le_prod_wallCopy_of_admissible_offset {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) {O : Fin 3 → ℤ}
    (hO₀ : Even (O 0)) (hO₁ : Even (O 1))
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ))
        fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ),
      (∀ i, O i = ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u) ∧
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u)))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  obtain ⟨site, oddMinus, u, hO⟩ := exists_diagFrame_prime_offset_eq hO₀ hO₁
  exact ⟨site, oddMinus, u, hO,
    norm_chamberFunctional_cubicTorus_translate_le_prod_wallCopy
      hH hm hm4 r hw hρ M site oddMinus u hO hF G hG⟩

end AbelianGauge
