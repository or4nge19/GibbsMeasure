/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalArrayAxisFold
public import GibbsMeasure.Model.AbelianGauge.FoldChainCopyCell

/-!
# The three folds of the array of the any-side chessboard at every size

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4496–4523 on the arrays of L4534–4555): the three folds of the array of `hchess`, at every
even width `h ≥ 4`, every `a = (k + 1) h` and every side `n ≥ 2a` (the regular slabs of height
`h` and the exceptional slab of height `h + s = n - (2k + 1) h` in each direction), with the cells
`e^{t O(τ_{v(κ)+e₀+e₂}^* F̃)}`, `κ ∈ 𝒦^reg`, of every real character expression `O` in the base
cell, each level applied to the fold observables of the previous one.

* `AbelianGauge.abs_integral_photonFermionWeight_cubicTorus_exp_anySide_pow_le_prod_fold`: the
  first fold of the array at every size;
* `AbelianGauge.abs_integral_photonFermionWeight_diagTorus_exp_anySide_pow_le_prod_fold`: the
  second fold of each fold observable of the first (the array over `(l₁, κ)`, `κ₀ = j₁`);
* `AbelianGauge.abs_integral_photonFermionWeight_diagTorus_exp_anySide_axis_pow_le_prod_fold`: the
  third fold of each fold observable of the second (the array over `(l₂, (l₁, κ))`, `κ₀ = j₁`,
  `κ₁ = j₂`), onto `D_m = D(a, 2a, 2a)`.

The three statements are the levels of L4534–4555 at the sizes of `hchess`; their composition
with the `2kₐ`-th roots, the identification of the final factors with `Z_{D_m}[e^{t O^fold}]` and
the ceilings are the remaining steps to `hchess` (lane C10 chain, r115).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The first fold of the array of `hchess` at every size** ([LP1] `prop:fold-any-side`,
L4496–4503 on the array of L4534–4536): for even `h ≥ 4`, `a = (k + 1) h` and `2a ≤ n`
(`b = h/2`; the exceptional slab of height `h + s = n - (2k + 1) h`, `b' = ⌊(h + s)/2⌋`,
`ε = (h + s) mod 2`), the cells `e^{t O(τ_{v(κ)+e₀+e₂}^* F̃)}`, `κ ∈ 𝒦^reg`, of every real
character expression `O` in the base cell, read on `C(n)`, satisfy the first fold with the copies
`foldChainCopy ℓ₋ e₀ (h/2) (h/2) j l`, onto `D'(a, n, n)` and `D'((k + 1)(h + s), n, n)`: this
is `abs_integral_photonFermionWeight_cubicTorus_exp_array_pow_le_prod_fold` at these data
(`cellEquiv_translation_anySide_mem_frameCell`). -/
theorem abs_integral_photonFermionWeight_cubicTorus_exp_anySide_pow_le_prod_fold {h k a n : ℕ}
    [NeZero n] [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) (r : ℝ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) c *
          ∏ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
            Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
              diagFrameStep (h / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                (periodicExtension (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) 2
                  (fieldStrength _ r 1 c))))| ^ (2 * (k + 1)) ≤
      (∏ j : Fin (2 * k + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground a n n 1 0 1) c *
            ∏ l : Fin (2 * k + 2), ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 *
                (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) ↦
                (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j),
              Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
                (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j l *
                  translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                    (Pi.single 0 1 + Pi.single 2 1))) 2
                    (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
                      (n : ℤ))) 2 (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus
          (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus
            (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground ((k + 1) * (n - (2 * k + 1) * h)) n n 1 0 1) c := by
  obtain ⟨q, hq⟩ := hh
  have hh2 : h / 2 = q := by omega
  have hmul : (2 * k + 2) * h = (2 * k + 1) * h + h := by ring
  have ha2 : 2 * a = (2 * k + 2) * h := by
    rw [ha]
    ring
  have hle : (2 * k + 1) * h + h ≤ n := by omega
  have hSec : ∀ v, v ∈ planeSection (cubicTorus (n : ℤ)) diagMinusNormal ↔
      v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  have e01 : twoClassOfs (0 : ℤ) 1 = 0 := rfl
  have e00 : twoClassOfs (0 : ℤ) 0 = 0 := rfl
  have eε1 : ∀ ε : ℤ, twoClassOfs ε 1 = ε := fun _ ↦ rfl
  have eε0 : ∀ ε : ℤ, twoClassOfs ε 0 = 0 := fun _ ↦ rfl
  have h2 : 2 * ((h / 2 : ℕ) : ℤ) = h := by omega
  have hs2 : 2 * (((n - (2 * k + 1) * h) / 2 : ℕ) : ℤ) + (((n - (2 * k + 1) * h) % 2 : ℕ) : ℤ) =
      ((n - (2 * k + 1) * h : ℕ) : ℤ) := by omega
  have hP : (2 * (k : ℤ) + 1) * h = (((2 * k + 1) * h : ℕ) : ℤ) := by
    push_cast
    ring
  refine abs_integral_photonFermionWeight_cubicTorus_exp_array_pow_le_prod_fold hSec hS hfin a
    ((k + 1) * (n - (2 * k + 1) * h)) (planeSection_cubicTorus_diagMinus_le_diagTorus a n) r w ρ M
    (K := k) (b := ((h / 2 : ℕ) : ℤ)) (b' := (((n - (2 * k + 1) * h) / 2 : ℕ) : ℤ))
    (ε := (((n - (2 * k + 1) * h) % 2 : ℕ) : ℤ)) (by omega) (by omega) (by omega) (by omega)
    ?hn ?ha ?ha' hr hw hρ
    (fun l : Fin (2 * k + 2) ↦
      if (l : ℕ) = 2 * k + 1 then ((n - (2 * k + 1) * h : ℕ) : ℤ) else (h : ℤ))
    ?hH₀ ?hg₀ ?hH₁ ?hg₁ (H₁ := (h : ℤ)) ?hH₁f ?hg₁f ?hoH ?hHo
    (ι' := ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1))
    (fun κ ↦ (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1))) (A' := ![2, 2, 1]) rfl
    (fun κ μ ↦ ((κ μ : ℕ) : ℤ)) (fun _ ↦ rfl)
    (fun κ ↦ translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
      (Pi.single 0 1 + Pi.single 2 1))) hO
    (fun κ β hβ c hc ↦ cellEquiv_translation_anySide_mem_frameCell ⟨q, hq⟩ κ (hsupp β hβ c hc)) t
  case hn =>
    rw [h2, hP, hs2]
    omega
  case ha =>
    rw [add_zero, h2, ha]
    push_cast
    ring
  case ha' =>
    rw [hs2]
    push_cast
    ring
  case hH₀ =>
    intro j
    have hj : ¬((j.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hj, planeHeight_zsmul_diagMinusNormal hS, e01, add_zero, h2]
  case hg₀ =>
    intro j
    have hj : ¬((j.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hj, e00]
    omega
  case hH₁ =>
    rw [ite_eq_left (by simp), planeHeight_zsmul_diagMinusNormal hS, eε1, hs2]
  case hg₁ =>
    rw [ite_eq_left (by simp), eε0]
    omega
  case hH₁f =>
    rw [planeHeight_zsmul_diagMinusNormal hS, e00, add_zero, add_zero, h2]
  case hg₁f =>
    rw [e01]
    omega
  case hoH =>
    rw [e00, zero_add, add_zero, h2]
  case hHo =>
    intro j
    have hj : ¬((j.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hj, e01, add_zero, add_zero, h2]


/-- **The second fold of the first fold's array at every size** ([LP1] `prop:fold-any-side`,
L4505–4515 on the arrays of L4534–4555): for even `h ≥ 4`, `a = (k + 1) h`, `2a ≤ n` and every
slab `j₁` of the first fold, the fold observable of the first fold — the array over `x = (l₁, κ)`,
`κ₀ = j₁`, of the cells `e^{t O((c_{j₁,l₁} τ_{v(κ)+e₀+e₂})^* F̃)}` on `D'(a, n, n)` — satisfies the
second fold along `ℓ₊` (`j = h/2`, `j' = n - (4k + 3) h/2`) onto `D(a, 2a, n)` and
`D(a, (4k + 4) j', n)` with the copies `foldChainCopy ℓ₊ e₀ (h/2) (h/2) i l` — the instance of
`abs_integral_photonFermionWeight_diagTorus_exp_array_pow_le_prod_fold`
(`cellEquiv_foldChainCopy_diagMinus_mem_frameCell`). -/
theorem abs_integral_photonFermionWeight_diagTorus_exp_anySide_pow_le_prod_fold {h k a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) (r : ℝ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) (j₁ : Fin (2 * k + 1)) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
          ∏ x : Fin (2 * k + 2) × {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
              (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁},
            Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
              (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ x.1 *
                translation (∑ μ, ((x.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                  (Pi.single 0 1 + Pi.single 2 1))) 2 (periodicExtension (QuotientAddGroup.mk'
                    (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2 (fieldStrength _ r 1 c))))| ^
          (2 * (2 * k + 1 + 1)) ≤
      (∏ i : Fin (2 * (2 * k + 1) + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            (n : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) n 1 1 1) c *
            ∏ l : Fin (2 * (2 * k + 1) + 2), ∏ x ∈ Finset.univ.filter (fun x : Fin (2 * k + 2) ×
                {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                  (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} ↦
                (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = i),
              Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
                (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) i l *
                  (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                    ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ x.1 *
                    translation (∑ μ, ((x.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                      (Pi.single 0 1 + Pi.single 2 1)))) 2 (periodicExtension
                        (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) 2
                          (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ)))
            (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ)
                (n : ℤ))) pauli w ρ M (diagTorusBackground a
                  ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2))) n 1 1 1) c := by
  obtain ⟨q, hq⟩ := hh
  have hh2 : h / 2 = q := by omega
  have hq2 : 2 * a = (2 * (2 * k + 1) + 2) * q := by
    rw [ha, hq]
    ring
  have hmul : (2 * (2 * k + 1) + 2) * q = (2 * (2 * k + 1) + 1) * q + q := by ring
  have hle : (2 * (2 * k + 1) + 1) * (h / 2) + h / 2 ≤ n := by
    rw [hh2]
    omega
  have hSec : ∀ v, v ∈ planeSection (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) diagPlusNormal ↔
      v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagPlusNormal_dvd_two hSec
  have edo : diagOfs () = 0 := rfl
  have hP1 : (2 * ((2 * k + 1 : ℕ) : ℤ) + 1) * ((h / 2 : ℕ) : ℤ) =
      (((2 * (2 * k + 1) + 1) * (h / 2) : ℕ) : ℤ) := by
    push_cast
    ring
  have hP2 : (2 * ((2 * k + 1 : ℕ) : ℤ) + 2) * ((h / 2 : ℕ) : ℤ) = ((2 * a : ℕ) : ℤ) := by
    rw [hq2, hh2]
    push_cast
    ring
  have e3 : ∀ (g₁ g₂ : AffineSignedPerm (Fin 3)) (c : CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      cellEquiv (g₁ * g₂) 2 c = cellEquiv g₁ 2 (cellEquiv g₂ 2 c) := fun g₁ g₂ c ↦
    cellEquiv_mul g₁ g₂ 2 c
  refine abs_integral_photonFermionWeight_diagTorus_exp_array_pow_le_prod_fold hSec hS hfin
    (2 * a) ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)))
    (fun v hv ↦ ((isSection_diagTorus_diagPlus_anySide (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ) (n : ℤ)
      v).1 hv).1) r w ρ M (K := 2 * k + 1) (j := ((h / 2 : ℕ) : ℤ))
    (j' := ((n - (2 * (2 * k + 1) + 1) * (h / 2) : ℕ) : ℤ)) (by omega) (by omega) ?hn hP2.symm
    ?hb' hr hw hρ
    (fun l : Fin (2 * (2 * k + 1) + 2) ↦ if (l : ℕ) = 2 * (2 * k + 1) + 1 then
      2 * ((n - (2 * (2 * k + 1) + 1) * (h / 2) : ℕ) : ℤ) else 2 * ((h / 2 : ℕ) : ℤ))
    ?hH₀ ?hg₀ ?hH₁ ?hg₁ ?hoH ?hHo
    (ι' := Fin (2 * k + 2) × {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
      (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁})
    (fun x ↦ (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1))) (A' := ![2, 2, 1]) rfl
    (fun x ↦ Function.update (fun μ ↦ ((x.2.1 μ : ℕ) : ℤ)) 0 ((x.1 : ℕ) : ℤ))
    (fun x ↦ Function.update_of_ne (by decide) _ _)
    (fun x ↦ foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
      ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ x.1 * translation (∑ μ, ((x.2.1 μ : ℕ) : ℤ) •
        diagFrameStep (h / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) hO ?hsupp t
  case hn =>
    rw [hP1]
    omega
  case hb' =>
    push_cast
    ring
  case hH₀ =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * (2 * k + 1) + 2)) : ℕ) = 2 * (2 * k + 1) + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi, planeHeight_zsmul_diagPlusNormal hS, edo, add_zero]
  case hg₀ =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * (2 * k + 1) + 2)) : ℕ) = 2 * (2 * k + 1) + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi, edo]
    omega
  case hH₁ =>
    rw [ite_eq_left (by simp), planeHeight_zsmul_diagPlusNormal hS, edo, add_zero]
  case hg₁ =>
    rw [ite_eq_left (by simp), edo]
    omega
  case hoH =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * (2 * k + 1) + 2)) : ℕ) = 2 * (2 * k + 1) + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi, edo, zero_add]
  case hHo =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * (2 * k + 1) + 2)) : ℕ) = 2 * (2 * k + 1) + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi, edo, add_zero]
  case hsupp =>
    intro x β hβ c hc
    have hx : (fun μ ↦ ((x.2.1 μ : ℕ) : ℤ)) 0 = ((j₁ : ℕ) : ℤ) :=
      congrArg (fun i : Fin (2 * k + 1) ↦ ((i : ℕ) : ℤ)) x.2.2
    rw [e3]
    exact cellEquiv_foldChainCopy_diagMinus_mem_frameCell rfl (add_zero _) j₁ x.1 hx
      (cellEquiv_translation_anySide_mem_frameCell ⟨q, hq⟩ x.2.1 (hsupp β hβ c hc))

/-- **The third fold of the second fold's array at every size** ([LP1] `prop:fold-any-side`,
L4517–4523 on the arrays of L4534–4555): for even `h ≥ 4`, `a = (k + 1) h`, `2a ≤ n`, every slab
`j₁` of the first fold and `j₂` of the second, the fold observable of the second fold — the array
over `y = (l₂, (l₁, κ))`, `κ₀ = j₁`, `κ₁ = j₂`, of the cells
`e^{t O((c'_{j₂,l₂} c_{j₁,l₁} τ_{v(κ)+e₀+e₂})^* F̃)}` on `D(a, 2a, n)` — satisfies the third fold
along `x₃` (`t = h`, `t' = n - (2k + 1) h`) onto `D_m = D(a, 2a, 2a)` and
`D(a, 2a, (2k + 2) t')` with the copies `ρ foldChainCopy e₁ 0 h (h + 1) i l ρ⁻¹` — the instance of
`abs_integral_photonFermionWeight_diagTorus_exp_array_axis_pow_le_prod_fold`
(`cellEquiv_foldChainCopy_diagPlus_mem_frameCell`). -/
theorem abs_integral_photonFermionWeight_diagTorus_exp_anySide_axis_pow_le_prod_fold
    {h k a n : ℕ} [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) (r : ℝ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) (j₁ : Fin (2 * k + 1))
    (j₂ : Fin (2 * (2 * k + 1) + 1)) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) pauli w ρ M
          (diagTorusBackground a (2 * a) n 1 1 1) c *
          ∏ y : Fin (2 * (2 * k + 1) + 2) × {x : Fin (2 * k + 2) ×
              {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
              (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂},
            Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
              (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
                (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                  ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
                  translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                    (Pi.single 0 1 + Pi.single 2 1)))) 2 (periodicExtension
                      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) 2
                        (fieldStrength _ r 1 c))))| ^ (2 * (k + 1)) ≤
      (∏ i : Fin (2 * k + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
            ∏ l : Fin (2 * k + 2), ∏ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) ×
                {x : Fin (2 * k + 2) ×
                  {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                    (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
                  (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
                (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = i),
              Real.exp (t * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
                foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) i l *
                  ofIsometry (finRotate 3) 1 0 *
                  (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
                    ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
                    (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                      ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
                      translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                        (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                          (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                            ((2 * a : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) pauli w ρ M
            (diagTorusBackground a (2 * a) ((2 * k + 2) * (n - (2 * k + 1) * h)) 1 1 1) c := by
  obtain ⟨q, hq⟩ := hh
  have hmul : (2 * k + 2) * h = (2 * k + 1) * h + h := by ring
  have ha2 : 2 * a = (2 * k + 2) * h := by
    rw [ha]
    ring
  have hle : (2 * k + 1) * h + h ≤ n := by omega
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorusRot a (2 * a) n) :=
    Finite.of_equiv _ (diagTorusRotIsometry a (2 * a) n).toEquiv.symm
  have hSec : ∀ v, v ∈ planeSection (diagTorusRot a (2 * a) n) axisNormal ↔
      v ∈ diagTorusRot a (2 * a) n ∧ axisNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  have hP : (2 * (k : ℤ) + 1) * h = (((2 * k + 1) * h : ℕ) : ℤ) := by
    push_cast
    ring
  have hW : 4 * ((h / 2 : ℕ) : ℤ) = 2 * (h : ℤ) := by omega
  have e3 : ∀ (g₁ g₂ g₃ : AffineSignedPerm (Fin 3)) (c : CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      cellEquiv (g₁ * (g₂ * g₃)) 2 c = cellEquiv g₁ 2 (cellEquiv g₂ 2 (cellEquiv g₃ 2 c)) :=
    fun g₁ g₂ g₃ c ↦ by rw [cellEquiv_mul, cellEquiv_mul]
  refine abs_integral_photonFermionWeight_diagTorus_exp_array_axis_pow_le_prod_fold hSec hS hfin
    (2 * a) ((2 * k + 2) * (n - (2 * k + 1) * h)) (planeSection_diagTorusRot_le (c' := 2 * a))
    r w ρ M 1 1 (K := k) (t := (h : ℤ)) (t' := ((n - (2 * k + 1) * h : ℕ) : ℤ)) (by omega)
    (by omega) ?hn ?hc ?hc' hr hw hρ
    (fun l : Fin (2 * k + 2) ↦ if (l : ℕ) = 2 * k + 1 then
      2 * ((n - (2 * k + 1) * h : ℕ) : ℤ) + 1 else 2 * (h : ℤ) + 1)
    ?hH₀ ?hg₀ ?hH₁ ?hg₁ ?hoH ?hHo
    (ι' := Fin (2 * (2 * k + 1) + 2) × {x : Fin (2 * k + 2) ×
      {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
        (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
      (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂})
    (fun y ↦ (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1))) (A' := ![2, 2, 1]) rfl
    (fun y ↦ Function.update (Function.update (fun μ ↦ ((y.2.1.2.1 μ : ℕ) : ℤ)) 0
      ((y.2.1.1 : ℕ) : ℤ)) 1 ((y.1 : ℕ) : ℤ))
    (fun y ↦ (Function.update_of_ne (by decide) _ _).trans (Function.update_of_ne (by decide) _ _))
    (fun y ↦ foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
      ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
        (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
          ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
          translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
            (Pi.single 0 1 + Pi.single 2 1)))) hO ?hsupp t
  case hn =>
    rw [hP]
    omega
  case hc =>
    rw [ha]
    push_cast
    ring
  case hc' =>
    push_cast
    ring
  case hH₀ =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi, planeHeight_axisStep]
  case hg₀ =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi]
    change (1 : ℤ) < 2 * (h : ℤ) + 1
    omega
  case hH₁ =>
    rw [ite_eq_left (by simp), planeHeight_axisStep]
  case hg₁ =>
    rw [ite_eq_left (by simp)]
    change (1 : ℤ) < 2 * ((n - (2 * k + 1) * h : ℕ) : ℤ) + 1
    omega
  case hoH =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi]
    ring
  case hHo =>
    intro i
    have hi : ¬((i.castSucc : Fin (2 * k + 2)) : ℕ) = 2 * k + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [ite_eq_right hi]
    ring
  case hsupp =>
    intro y β hβ c hc
    have hx0 : (fun μ ↦ ((y.2.1.2.1 μ : ℕ) : ℤ)) 0 = ((j₁ : ℕ) : ℤ) :=
      congrArg (fun i : Fin (2 * k + 1) ↦ ((i : ℕ) : ℤ)) y.2.1.2.2
    have hx1 : Function.update (fun μ ↦ ((y.2.1.2.1 μ : ℕ) : ℤ)) 0 ((y.2.1.1 : ℕ) : ℤ) 1 =
        ((j₂ : ℕ) : ℤ) := (Function.update_of_ne (by decide) _ _).trans
      (congrArg (fun i : Fin (2 * (2 * k + 1) + 1) ↦ ((i : ℕ) : ℤ)) y.2.2)
    have h3 := cellEquiv_foldChainCopy_diagPlus_mem_frameCell rfl rfl j₂ y.1 hx1
      (cellEquiv_foldChainCopy_diagMinus_mem_frameCell rfl (add_zero _) j₁ y.2.1.1 hx0
        (cellEquiv_translation_anySide_mem_frameCell ⟨q, hq⟩ y.2.1.2.1 (hsupp β hβ c hc)))
    rw [hW] at h3
    rw [e3]
    exact h3

end AbelianGauge
