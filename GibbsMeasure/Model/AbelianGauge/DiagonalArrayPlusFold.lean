/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalArrayMinusFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusOneStepFold

/-!
# The second fold of the any-side chessboard on an array of cell observables

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, the
second fold (L4505–4515) applied to the arrays of L4534–4555: for a real character expression
`O` and affine signed permutations `g κ` carrying its exponents into the open cells of the frame
`(diagFrame, A', 4j)`, `A'₁ = 2` (the walls `1 + 2jℤ` of the chain along `ℓ₊` from `e₀`), the cell
array `∏_κ e^{t O(g_κ^* F̃)}` on `D'(a, n, n)` satisfies the second fold with the fold observables

`G''_i = ∏_{l < 2k₂} ∏_{L κ = i} e^{t O((c_{i,l} g_κ)^* F̃)}` on `D(a, b, n)`,

`c_{i,l} = foldChainCopy ℓ₊ e₀ j j i l` (the arrays `𝔑₂^{i,2k₂}`, L4366–4373, as cell arrays of
the same form). The first fold's output (`abs_integral_photonFermionWeight_cubicTorus_exp_array_
pow_le_prod_fold`) has this shape: its copies of the first family keep the `ℓ₊` heights.

* `AbelianGauge.abs_integral_photonFermionWeight_diagTorus_exp_array_pow_le_prod_fold`: the second
  fold of a cell array (`abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold`
  with the insertions `slabLocalIns_cylinder_*`).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The second fold of a cell array, as printed in power form** ([LP1] `prop:fold-any-side`,
second fold L4505–4515 on the arrays of L4534–4555, the copies L4366–4373): under the data of
`abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold` (`b = (2K + 2) j`,
`b' = (2K + 2) j'`, `n = (2K + 1) j + j'`), let `O` be a real character expression and `g κ`
affine signed permutations carrying every cell of its exponents into the open cell `κf κ` of the
frame `(diagFrame, A', 4j)`, `A'₁ = 2`, `κf κ 1 = L κ`. Then
`|Z_{D'(a,n,n)}[∏_κ e^{t O(g_κ^* F̃)}]|^{2(K+1)} ≤`
`∏_i Z_{D(a,b,n)}[∏_l ∏_{L κ = i} e^{t O((c_{i,l} g_κ)^* F̃)}] · Z_{D(a,b',n)}[1]`,
`c_{i,l} = foldChainCopy ℓ₊ e₀ j j i l` (`slabLocalIns_cylinder_readSlab` on the even slabs,
`slabLocalIns_cylinder_mirror` and `cylinder_mirror_readSlab` on the odd ones,
`prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder` for `hYG`). -/
theorem abs_integral_photonFermionWeight_diagTorus_exp_array_pow_le_prod_fold {a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (b b' : ℕ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))]
    (hSD : S ≤ diagTorus (a : ℤ) (b : ℤ) (n : ℤ)) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {K : ℕ} {j j' : ℤ} (hj : 1 < j) (hj' : 1 < j') (hn : (n : ℤ) = (2 * K + 1) * j + j')
    (hb : (b : ℤ) = (2 * K + 2) * j) (hb' : (b' : ℤ) = (2 * K + 2) * j')
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ i : Fin (2 * K + 1),
      H i.castSucc = planeHeight hS (j • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg₀ : ∀ i : Fin (2 * K + 1), diagOfs () < H i.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) =
      planeHeight hS (j' • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg₁ : diagOfs () < H (Fin.last (2 * K + 1)))
    (hoH : ∀ i : Fin (2 * K + 1), diagOfs () + H i.castSucc = 2 * j)
    (hHo : ∀ i : Fin (2 * K + 1), H i.castSucc + diagOfs () = 2 * j)
    {ι' : Type*} [Fintype ι'] (L : ι' → Fin (2 * K + 1)) {A' : Fin 3 → ℤ} (hA : A' 1 = 2)
    (κf : ι' → Fin 3 → ℤ) (hκ : ∀ κ, κf κ 1 = (L κ : ℕ)) (g : ι' → AffineSignedPerm (Fin 3))
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ κ, ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      cellEquiv (g κ) 2 c ∈ frameCell diagFrame A' (4 * j) (κf κ) 2) (t : ℝ) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
          ∏ κ, Real.exp (t * O (fieldPull (g κ) 2 (periodicExtension
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2
              (fieldStrength _ r 1 c))))| ^ (2 * (K + 1)) ≤
      (∏ i : Fin (2 * K + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground a b n 1 1 1) c *
            ∏ l : Fin (2 * K + 2), ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = i),
              Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
                (Pi.single 0 1) j j i l * g κ) 2 (periodicExtension (QuotientAddGroup.mk'
                  (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) 2 (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b' : ℤ) (n : ℤ)))
          (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b' : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a b' n 1 1 1) c := by
  classical
  have hm : diagFrame 1 = diagPlusNormal := by
    funext i
    fin_cases i <;> rfl
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  have hObd : ∀ F, |O F| ≤ ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ := fun F ↦ by
    have h' := (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).norm_coe_le_norm F
    rwa [hO, Complex.norm_real, Real.norm_eq_abs] at h'
  have hHj : ∀ i : Fin (2 * K + 1), H i.castSucc = 2 * j := fun i ↦ by
    rw [hH₀ i, planeHeight_zsmul_diagPlusNormal hS j, show diagOfs () = 0 from rfl, add_zero]
  -- the positions of the slabs
  have hQ2 : ∀ i : Fin (2 * K + 1), planeCylinderHom S (Pi.single 0 1) +
      ((i.castSucc : Fin (2 * K + 2)) : ℕ) • (j • planeCylinderHom S diagPlusNormal) =
        planeCylinderHom S (Pi.single 0 1 + (((i : ℕ) : ℤ) * j) • diagPlusNormal) := fun i ↦ by
    rw [map_add, map_zsmul, Fin.val_castSucc, ← natCast_zsmul, smul_smul]
  have hQ3 : ∀ l : Fin (2 * K + 2), planeCylinderHom S (Pi.single 0 1) +
      (l : ℕ) • (j • planeCylinderHom S diagPlusNormal) =
        planeCylinderHom S (Pi.single 0 1 + (((l : ℕ) : ℤ) * j) • diagPlusNormal) := fun l ↦ by
    rw [map_add, map_zsmul, ← natCast_zsmul, smul_smul]
  have hQ1 : ∀ (i : Fin (2 * K + 1)) (l : Fin (2 * K + 2)), planeCylinderHom S (Pi.single 0 1) +
      (l : ℕ) • (j • planeCylinderHom S diagPlusNormal) =
        (planeCylinderHom S (Pi.single 0 1) +
          ((i.castSucc : Fin (2 * K + 2)) : ℕ) • (j • planeCylinderHom S diagPlusNormal)) +
          planeCylinderHom S (((((l : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * j) • diagPlusNormal) :=
    fun i l ↦ by
      rw [hQ3, hQ2, ← map_add]
      congr 1
      rw [add_assoc, ← add_smul]
      congr 2
      ring
  -- the insertions of the cells of a slab
  let place : Fin (2 * K + 2) → CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →
      CubicalCell (PlaneCylinder S) (Fin 3) 2 := fun l c ↦
    cellTranslate (-(planeCylinderHom S (Pi.single 0 1) +
      (l : ℕ) • (j • planeCylinderHom S diagPlusNormal))) (cellProj (planeCylinderHom S) c)
  let Ψ : Fin (2 * K + 2) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ := fun l G ↦
    ∏ κ ∈ Finset.univ.filter (fun κ ↦ (L κ).castSucc = l),
      Real.exp (t * O (fieldPull (g κ) 2 G))
  let U : Fin (2 * K + 2) → Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2) := fun l ↦
    {c | ∃ κ, (L κ).castSucc = l ∧ ∃ β ∈ cO.coeff.support, ∃ c₀ ∈ β.support,
      c = cellEquiv (g κ) 2 c₀}
  have hΨ : ∀ l (G G' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ), (∀ c ∈ U l, G c = G' c) →
      Ψ l G = Ψ l G' := fun l G G' hG ↦
    Finset.prod_congr rfl fun κ hκ ↦ congrArg (fun z ↦ Real.exp (t * z))
      (eq_of_lift_charMonoidHom hO fun β hβ c₀ hc₀ ↦ by
        rw [fieldPull_apply, fieldPull_apply,
          hG _ ⟨κ, (Finset.mem_filter.1 hκ).2, β, hβ, c₀, hc₀, rfl⟩])
  have hmem : ∀ l, ∀ c ∈ U l, place l c ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 (2 * j) 2 := by
    rintro l c ⟨κ, hl, β, hβ, c₀, hc₀, rfl⟩
    subst hl
    exact cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell hS hfin 1 hm
      diagPlusNormal_dotProduct_self rfl hA rfl ((L κ).castSucc : ℕ) zero_le_one (by omega)
      (by rw [Fin.val_castSucc]; exact hκ κ) (hsupp κ β hβ c₀ hc₀)
  have hΨm : ∀ l, Measurable (Ψ l) := fun l ↦ (continuous_finsetProd _ fun κ _ ↦
    Real.continuous_exp.comp
      (continuous_const.mul (hOc.comp (continuous_fieldPull _ 2)))).measurable
  refine abs_integral_photonFermionWeight_diagTorus_diagPlus_pow_le_prod_fold hSec hS hfin b b'
    hSD r w ρ M hj hj' hn hb hb' hr hw hρ H hH₀ hg₀ hH₁ hg₁ hoH hHo
    (Y := fun l ↦ slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (o := diagOfs ()) (H := H l) (place l) (Ψ l))
    (fun l ↦ measurable_slabLocalIns _ hfin 0 r (place l) (hΨm l))
    (C := Real.exp (|t| * ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ * Fintype.card ι'))
    (Real.exp_pos _).le (fun l D ↦ abs_prod_exp_mul_le _ (norm_nonneg _) t fun κ ↦ hObd _) ?hY1
    (G := fun F ↦ ∏ κ, Real.exp (t * O (fieldPull (g κ) 2
      (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2 F)))) ?hYG
    (G' := fun i F ↦ ∏ l : Fin (2 * K + 2), ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = i),
      Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
        (Pi.single 0 1) j j i l * g κ) 2
          (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) 2 F))))
    ?hYG'
  case hY1 =>
    intro D
    exact Finset.prod_eq_one fun κ hκ ↦
      absurd (Finset.mem_filter.1 hκ).2 (Fin.castSucc_lt_last _).ne
  case hYG =>
    intro x
    exact prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder hS hfin (le_of_isSection hSec) r 1 hm
      diagPlusNormal_dotProduct_self rfl hA rfl _ (show diagOfs () ≤ 1 from zero_le_one) H
      (fun l ↦ by rw [hHj l]; omega) L κf hκ g hO hsupp t x
  case hYG' =>
    intro i x
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hf : Finset.univ.filter (fun κ ↦ (L κ).castSucc = i.castSucc) =
        Finset.univ.filter (fun κ ↦ L κ = i) := Finset.filter_congr fun κ _ ↦ Fin.castSucc_inj
    have e0 : ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = i), Real.exp (t * O (fieldPull
        (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1) j j i l *
          g κ) 2 (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) 2
            (torusField r (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S)) (Pi.single i 1))
              x)))) =
        Ψ i.castSucc (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
          (Pi.single 0 1) j j i l) 2 (periodicExtension (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) (n : ℤ))) 2 (torusField r
              (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S)) (Pi.single i 1)) x))) := by
      simp only [Ψ, hf, fieldPull_mul]
    refine e0.trans ?_
    by_cases he : Even (l : ℕ)
    · rw [foldChainCopy, ite_eq_left he, slabFoldIns_of_even _ _ _ he]
      exact (slabLocalIns_cylinder_readSlab hS hfin hSD r (hΨ i.castSucc) _ _ _ (hQ1 i l)
        (o := diagOfs ()) (H := H i.castSucc)
        (fun c hc ↦ by rw [hHj i]; exact hmem _ c hc) x).symm
    · rw [foldChainCopy, ite_eq_right he, slabFoldIns_of_not_even _ _ _ he]
      exact (cylinder_mirror_readSlab hS hfin hSD r
        (planeSlabRefl diagPlusNormal_dvd_two hS j)
        (planeCylinderHom_mirrorReflection_smul diagPlusNormal_dvd_two hS j) rfl
        (hΨ i.castSucc) _ _ _ _ (hQ2 i) (hQ3 l) (o := diagOfs ()) (H := H i.castSucc)
        (fun c hc ↦ by
          rw [hHj i]
          exact cellMap_mem_slabWindowCells _
            (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (by ring) (by ring)
            (hmem _ c hc)) x).symm.trans
        (slabLocalIns_cylinder_mirror hS hfin r (planeSlabRefl diagPlusNormal_dvd_two hS j)
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (hoH i) (hHo i)
          (hΨ i.castSucc) _ (fun c hc ↦ by rw [hHj i]; exact hmem _ c hc) _).symm

/-- **The second fold of a cell array at the printed scale and an odd side** (`h = 18`,
`m = 72`, `n = 73`: `K = 3`, `j = 9`, `j' = 10`, seven regular slabs of height `18` along `ℓ₊`
and the exceptional slab of height `20 = h + 2s`; the replacement tori `D(36, 72, 73)` and
`D(36, 80, 73)`): for every real character expression `O` in the base cell, the cells
`e^{t O(τ_{v(κ)+e₀+e₂}^* F̃)}` of the array of `hchess` at `k = 1` (`κ ∈ [0,2] × [0,6] × [0,2]`,
their `ℓ₊` indices `κ₁ ∈ [0, 6]` the slabs of the fold), read on `D'(36, 73, 73)`, satisfy the
second fold with the copies `foldChainCopy ℓ₊ e₀ 9 9 i l` — the instance of
`abs_integral_photonFermionWeight_diagTorus_exp_array_pow_le_prod_fold`
(`cellEquiv_translation_anySide_mem_frameCell`). -/
theorem abs_integral_photonFermionWeight_diagTorus_seventyThree_exp_anySide_pow_le_prod_fold
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (t : ℝ) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ)
        ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli w ρ M
            (diagTorusBackground 36 73 73 1 0 1) c *
          ∏ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
            Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
              diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                (periodicExtension (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                  ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))| ^ (2 * (3 + 1)) ≤
      (∏ i : Fin (2 * 3 + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
            ((73 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 72 73 1 1 1) c *
            ∏ l : Fin (2 * 3 + 2), ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 *
                (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) ↦
                (⟨κ 1, (κ 1).isLt⟩ : Fin (2 * 3 + 1)) = i),
              Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
                (Pi.single 0 1) 9 9 i l * translation (∑ μ, ((κ μ : ℕ) : ℤ) •
                  diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                    (periodicExtension (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                      ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli
            w ρ M (diagTorusBackground 36 80 73 1 1 1) c := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))
      diagPlusNormal ↔ v ∈ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ∧
        diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagPlusNormal_dvd_two hSec
  have h9 := planeHeight_zsmul_diagPlusNormal hS 9
  have h10 := planeHeight_zsmul_diagPlusNormal hS 10
  have hreg : ∀ i : Fin (2 * 3 + 1),
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc = 18 := by
    intro i
    have := i.isLt
    dsimp only
    rw [Fin.val_castSucc, ite_eq_right (show (i : ℕ) ≠ 7 by omega)]
  have hH₀ : ∀ i : Fin (2 * 3 + 1),
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc =
        planeHeight hS ((9 : ℤ) • planeCylinderHom _ diagPlusNormal) + diagOfs () := fun i ↦ by
    rw [hreg i, h9]
    rfl
  have hg₀ : ∀ i : Fin (2 * 3 + 1), diagOfs () <
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc := fun i ↦ by
    rw [hreg i]
    decide
  have hoH : ∀ i : Fin (2 * 3 + 1), diagOfs () +
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc = 2 * 9 :=
    fun i ↦ by
      rw [hreg i]
      rfl
  have hHo : ∀ i : Fin (2 * 3 + 1),
      (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) i.castSucc + diagOfs () =
        2 * 9 := fun i ↦ by
    rw [hreg i]
    rfl
  have hH₁ : (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18)
      (Fin.last (2 * 3 + 1)) =
        planeHeight hS ((10 : ℤ) • planeCylinderHom _ diagPlusNormal) + diagOfs () := by
    rw [h10]
    rfl
  exact abs_integral_photonFermionWeight_diagTorus_exp_array_pow_le_prod_fold hSec hS hfin 72 80
    (fun v hv ↦ ((isSection_diagTorus_diagPlus_anySide ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
      ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ) v).1 hv).1) r w ρ M (K := 3) (j := 9) (j' := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hw hρ
    (fun l : Fin (2 * 3 + 2) ↦ if (l : ℕ) = 7 then (20 : ℤ) else 18) hH₀ hg₀ hH₁ (by decide) hoH
    hHo (ι' := ∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1))
    (fun κ ↦ (⟨κ 1, (κ 1).isLt⟩ : Fin (2 * 3 + 1))) (A' := ![2, 2, 1]) rfl
    (fun κ μ ↦ ((κ μ : ℕ) : ℤ)) (fun _ ↦ rfl)
    (fun κ ↦ translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ +
      (Pi.single 0 1 + Pi.single 2 1))) hO
    (fun κ β hβ c hc ↦ cellEquiv_translation_anySide_mem_frameCell ⟨9, rfl⟩ κ (hsupp β hβ c hc)) t

end AbelianGauge
