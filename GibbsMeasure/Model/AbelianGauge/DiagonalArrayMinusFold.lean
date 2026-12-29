/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CylinderCellInsertion
public import GibbsMeasure.Model.AbelianGauge.CubicTorusDiagMinusFold

/-!
# The first fold of the any-side chessboard on an array of cell observables

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, the
first fold (L4496–4503) applied to the array of L4534–4536: for a real character expression `O`
and affine signed permutations `g κ` carrying its exponents into the open cells of the frame
`(diagFrame, A', 4b)`, `A'₀ = 2` (the walls `1 + 2bℤ` of the chain from `e₀`), the cell array
`∏_κ e^{t O(g_κ^* F̃)}` on `C(n)` satisfies the first fold with the fold observables

`G'_j = ∏_{l < 2k₁} ∏_{L κ = j} e^{t O((c_{j,l} g_κ)^* F̃)}` on `D'(m/2, n, n)`,

`c_{j,l} = foldChainCopy …` the translation of the slab `j` onto the slab `l` (even `l`) or its
reflection in the mirror of the fold (odd `l`) — the arrays `𝔑₁^{j,2k₁}` of L4366–4373 made
explicit as cell arrays of the same form, the input of the second fold:

* `AbelianGauge.planeCylinderHom_mirrorReflection_smul`: the slab reflection of a plane cylinder
  is covered by the mirror reflection `x ↦ k m + r_m x` of the lattice;
* `AbelianGauge.foldChainCopy`: the copy maps of a one-step fold;
* `AbelianGauge.abs_integral_photonFermionWeight_cubicTorus_exp_array_pow_le_prod_fold`: the first
  fold of a cell array (`abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_prod_fold`
  with the insertions `slabLocalIns_cylinder_*`).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The slab reflection of a plane cylinder is covered by a mirror reflection of the lattice**:
`[R_k v] = θ_k [v]`, `R_k = mirrorReflection m k` (`x ↦ k m + r_m x`), `θ_k = planeSlabRefl k`
(`x ↦ θ₀ x + k m`); the two have the same linear part (`signedPerm_planeSlabRefl`). -/
theorem planeCylinderHom_mirrorReflection_smul {d : ℕ} {S : AddSubgroup (Fin (d + 1) → ℤ)}
    {m : Fin (d + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2) (hS : ∀ v ∈ S, m ⬝ᵥ v = 0) (k : ℤ)
    (v : Fin (d + 1) → ℤ) :
    planeCylinderHom S (mirrorReflection m hm k • v) =
      (planeSlabRefl hm hS k).toFun (planeCylinderHom S v) := by
  rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_planeCylinderHom, ← map_zsmul,
    ← map_add]
  refine congrArg (planeCylinderHom S) ?_
  funext i
  rw [AffineSignedPerm.smul_apply, Pi.add_apply]
  exact add_comm _ _

/-- **The copy maps of a one-step fold** ([LP1] `lem:one-step` L4366–4373 and
`prop:fold-any-side` L4534–4555: in the fold of the slab `j` the even slabs carry the slab moved,
the odd slabs the slab mirrored): the affine map of `ℤᵈ` carrying the slab `j` of the chain
`x₀ + i b m` onto the slab `l` of the folded chain — the translation by `(l - j) b m` for even
`l`, and for odd `l` the reflection `x ↦ x₀ + l b m + R_k (x - x₀ - j b m)`,
`R_k = mirrorReflection m k`. A support object: the print names the copies only in words. -/
noncomputable def foldChainCopy {d : ℕ} (m : Fin d → ℤ) (hm : m ⬝ᵥ m ∣ 2) (x₀ : Fin d → ℤ)
    (b k : ℤ) (j l : ℕ) : AffineSignedPerm (Fin d) :=
  if Even l then translation ((((l : ℤ) - j) * b) • m)
  else translation (x₀ + ((l : ℤ) * b) • m) * mirrorReflection m hm k *
    translation (-(x₀ + ((j : ℤ) * b) • m))

/-- **The first fold of a cell array, as printed in power form** ([LP1] `prop:fold-any-side`,
first fold L4496–4503 on the array of L4534–4536, the copies L4366–4373): under the data of
`abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_prod_fold` (`a = m/2 = (K + 1) 2b`,
`a' = (K + 1)(2b' + ε)`, the regular heights `2b`), let `O` be a real character expression and
`g κ` affine signed permutations carrying every cell of its exponents into the open cell `κf κ`
of the frame `(diagFrame, A', 4b)`, `A'₀ = 2`, `κf κ 0 = L κ`. Then
`|Z_{C(n)}[∏_κ e^{t O(g_κ^* F̃)}]|^{2(K+1)} ≤`
`∏_j Z_{D'(a,n,n)}[∏_l ∏_{L κ = j} e^{t O((c_{j,l} g_κ)^* F̃)}] · Z_{D'(a',n,n)}[1]`,
`c_{j,l} = foldChainCopy ℓ₋ e₀ b b j l` (`slabLocalIns_cylinder_readSlab` on the even slabs,
`cylinder_mirror_readSlab` with `planeCylinderHom_mirrorReflection_smul` on the odd ones,
`prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder` for `hYG`). -/
theorem abs_integral_photonFermionWeight_cubicTorus_exp_array_pow_le_prod_fold {n : ℕ}
    [NeZero n] [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (a a' : ℕ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a' : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a' : ℤ) (n : ℤ) (n : ℤ))]
    (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {K : ℕ} {b b' ε : ℤ} (hb : 2 ≤ b) (hb' : 2 ≤ b') (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hn : (n : ℤ) = (2 * K + 1) * (2 * b) + (2 * b' + ε))
    (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + 0)) (ha' : (a' : ℤ) = ((K : ℤ) + 1) * (2 * b' + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ j : Fin (2 * K + 1),
      H j.castSucc = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 1)
    (hg₀ : ∀ j : Fin (2 * K + 1), twoClassOfs 0 0 < H j.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) =
      planeHeight hS (b' • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₁ : twoClassOfs ε 0 < H (Fin.last (2 * K + 1))) {H₁ : ℤ}
    (hH₁f : H₁ = planeHeight hS ((b + 0) • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 0)
    (hg₁f : twoClassOfs 0 1 < H₁) (hoH : twoClassOfs 0 0 + H₁ = 2 * (b + 0))
    (hHo : ∀ j : Fin (2 * K + 1), H j.castSucc + twoClassOfs 0 1 = 2 * (b + 0))
    {ι' : Type*} [Fintype ι'] (L : ι' → Fin (2 * K + 1)) {A' : Fin 3 → ℤ} (hA : A' 0 = 2)
    (κf : ι' → Fin 3 → ℤ) (hκ : ∀ κ, κf κ 0 = (L κ : ℕ)) (g : ι' → AffineSignedPerm (Fin 3))
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ κ, ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      cellEquiv (g κ) 2 c ∈ frameCell diagFrame A' (4 * b) (κf κ) 2) (t : ℝ) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) c *
          ∏ κ, Real.exp (t * O (fieldPull (g κ) 2 (periodicExtension
            (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) 2 (fieldStrength _ r 1 c))))| ^
          (2 * (K + 1)) ≤
      (∏ j : Fin (2 * K + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground a n n 1 0 1) c *
            ∏ l : Fin (2 * K + 2), ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = j),
              Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
                (Pi.single 0 1) b (b + 0) j l * g κ) 2 (periodicExtension (QuotientAddGroup.mk'
                  (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2 (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a' : ℤ) (n : ℤ) (n : ℤ)))
          (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a' : ℤ)
            (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a' n n 1 0 1) c := by
  classical
  have hm : diagFrame 0 = diagMinusNormal := by
    funext i
    fin_cases i <;> rfl
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  have hObd : ∀ F, |O F| ≤ ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ := fun F ↦ by
    have h' := (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).norm_coe_le_norm F
    rwa [hO, Complex.norm_real, Real.norm_eq_abs] at h'
  have hHj : ∀ j : Fin (2 * K + 1), H j.castSucc = 2 * b := fun j ↦ by
    rw [hH₀ j, planeHeight_zsmul_diagMinusNormal hS b, show twoClassOfs 0 1 = 0 from rfl,
      add_zero]
  have hH₁' : H₁ = 2 * b := by
    have h := hoH
    rw [add_zero] at h
    exact (zero_add H₁).symm.trans h
  have hite : ∀ (j : Fin (2 * K + 1)) (l : Fin (2 * K + 2)),
      (if Even (l : ℕ) then H j.castSucc else H₁) = 2 * b := fun j l ↦ by
    split_ifs
    exacts [hHj j, hH₁']
  have htc : ∀ c : Fin 2, twoClassOfs 0 c = 0 := fun c ↦ by
    fin_cases c <;> rfl
  -- the positions of the slabs
  have hoff : ∀ l : ℕ, foldChainOffset b 0 l = (l : ℤ) * b := fun l ↦ by
    have hc : 2 * ((l / 2 : ℕ) : ℤ) + ((l % 2 : ℕ) : ℤ) = (l : ℤ) := by
      exact_mod_cast Nat.div_add_mod l 2
    rw [foldChainOffset]
    linear_combination b * hc
  have hP3 : ∀ l : Fin (2 * K + 2),
      diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b 0 K l.castSucc =
        planeCylinderHom S (Pi.single 0 1 + (((l : ℕ) : ℤ) * b) • diagMinusNormal) := fun l ↦ by
    rw [diagMinusFoldChain_castSucc, hoff, map_add, map_zsmul]
  have hP2 : ∀ j : Fin (2 * K + 1), planeCylinderHom S (Pi.single 0 1) +
      ((j.castSucc : Fin (2 * K + 2)) : ℕ) • (b • planeCylinderHom S diagMinusNormal) =
        planeCylinderHom S (Pi.single 0 1 + (((j : ℕ) : ℤ) * b) • diagMinusNormal) := fun j ↦ by
    rw [map_add, map_zsmul, Fin.val_castSucc, ← natCast_zsmul, smul_smul]
  have hP1 : ∀ (j : Fin (2 * K + 1)) (l : Fin (2 * K + 2)),
      diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b 0 K l.castSucc =
        (planeCylinderHom S (Pi.single 0 1) +
          ((j.castSucc : Fin (2 * K + 2)) : ℕ) • (b • planeCylinderHom S diagMinusNormal)) +
          planeCylinderHom S (((((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * b) • diagMinusNormal) :=
    fun j l ↦ by
      rw [hP3, hP2, ← map_add]
      congr 1
      rw [add_assoc, ← add_smul]
      congr 2
      ring
  -- the insertions of the cells of a slab
  let place : Fin (2 * K + 2) → CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →
      CubicalCell (PlaneCylinder S) (Fin 3) 2 := fun l c ↦
    cellTranslate (-(planeCylinderHom S (Pi.single 0 1) +
      (l : ℕ) • (b • planeCylinderHom S diagMinusNormal))) (cellProj (planeCylinderHom S) c)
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
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 (2 * b) 2 := by
    rintro l c ⟨κ, hl, β, hβ, c₀, hc₀, rfl⟩
    subst hl
    exact cellTranslate_cellProj_mem_slabWindowCells_of_mem_frameCell hS hfin 0 hm
      diagMinusNormal_dotProduct_self rfl hA rfl ((L κ).castSucc : ℕ) zero_le_one (by omega)
      (by rw [Fin.val_castSucc]; exact hκ κ) (hsupp κ β hβ c₀ hc₀)
  have hΨm : ∀ l, Measurable (Ψ l) := fun l ↦ (continuous_finsetProd _ fun κ _ ↦
    Real.continuous_exp.comp
      (continuous_const.mul (hOc.comp (continuous_fieldPull _ 2)))).measurable
  refine abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_prod_fold hSec hS hfin a a'
    hSD r w ρ M hb hb' hε hε1 hn ha ha' hr hw hρ H hH₀ hg₀ hH₁ hg₁ hH₁f hg₁f hoH hHo
    (Y := fun l ↦ slabLocalIns (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (o := twoClassOfs ε 0) (H := H l) (place l) (Ψ l))
    (fun l ↦ measurable_slabLocalIns _ hfin 0 r (place l) (hΨm l))
    (C := Real.exp (|t| * ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO‖ * Fintype.card ι'))
    (Real.exp_pos _).le (fun l D ↦ abs_prod_exp_mul_le _ (norm_nonneg _) t fun κ ↦ hObd _)
    (fun j c H' D ↦ Ψ j.castSucc fun c' ↦ if c = 0 then
      slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r D (place j.castSucc c')
      else (cellSign (planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)) (place j.castSucc c') : ℝ) *
        slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r D
          ((planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)).cellMap (place j.castSucc c')))
    (fun j D ↦ congrArg (Ψ j.castSucc) (funext fun c' ↦ (ite_eq_left rfl).symm)) ?hF1 ?hY1
    (G := fun F ↦ ∏ κ, Real.exp (t * O (fieldPull (g κ) 2
      (periodicExtension (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) 2 F)))) ?hYG
    (G' := fun j F ↦ ∏ l : Fin (2 * K + 2), ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = j),
      Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
        (Pi.single 0 1) b (b + 0) j l * g κ) 2
          (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2 F))))
    ?hYG'
  case hF1 =>
    intro j D
    refine hΨ j.castSucc _ _ fun c hc ↦ ?_
    rw [ite_eq_right (show ¬ ((1 : Fin 2) = 0) by decide),
      ite_eq_left (show (0 : Fin 2) = 0 from rfl)]
    exact (slabField_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)) hoH (hHo j) D
      (by rw [hHj j]; exact hmem _ c hc)).symm
  case hY1 =>
    intro D
    exact Finset.prod_eq_one fun κ hκ ↦
      absurd (Finset.mem_filter.1 hκ).2 (Fin.castSucc_lt_last _).ne
  case hYG =>
    intro x
    exact prod_exp_fieldPull_eq_prod_slabLocalIns_cylinder hS hfin (le_of_isSection hSec) r 0 hm
      diagMinusNormal_dotProduct_self rfl hA rfl _ (show twoClassOfs ε 0 ≤ 1 from zero_le_one) H
      (fun l ↦ by rw [hHj l]; omega) L κf hκ g hO hsupp t x
  case hYG' =>
    intro j x
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hf : Finset.univ.filter (fun κ ↦ (L κ).castSucc = j.castSucc) =
        Finset.univ.filter (fun κ ↦ L κ = j) := Finset.filter_congr fun κ _ ↦ Fin.castSucc_inj
    have e0 : ∏ κ ∈ Finset.univ.filter (fun κ ↦ L κ = j), Real.exp (t * O (fieldPull
        (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1) b (b + 0) j l *
          g κ) 2 (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2
            (torusField r (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S)) (Pi.single i 1))
              x)))) =
        Ψ j.castSucc (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
          (Pi.single 0 1) b (b + 0) j l) 2 (periodicExtension (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) 2 (torusField r
              (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S)) (Pi.single i 1)) x))) := by
      simp only [Ψ, hf, fieldPull_mul]
    refine e0.trans ?_
    by_cases he : Even (l : ℕ)
    · have hcls : foldChainClass K l.castSucc = 0 := by
        rw [foldChainClass, Fin.val_castSucc, ite_eq_left he]
      rw [foldChainCopy, ite_eq_left he]
      refine (slabLocalIns_cylinder_readSlab hS hfin hSD r (hΨ j.castSucc) _ _ _ (hP1 j l)
        (o := twoClassOfs 0 (foldChainClass K l.castSucc))
        (H := if Even (l : ℕ) then H j.castSucc else H₁) (fun c hc ↦ ?_) x).symm.trans ?_
      · rw [htc, hite j l]
        exact hmem _ c hc
      · exact hΨ j.castSucc _ _ fun c hc ↦ (ite_eq_left hcls).symm
    · have hcls : foldChainClass K l.castSucc = 1 := by
        rw [foldChainClass, Fin.val_castSucc, ite_eq_right he]
      rw [foldChainCopy, ite_eq_right he]
      refine (cylinder_mirror_readSlab hS hfin hSD r
        (planeSlabRefl diagMinusNormal_dvd_two hS (b + 0))
        (planeCylinderHom_mirrorReflection_smul diagMinusNormal_dvd_two hS (b + 0)) rfl
        (hΨ j.castSucc) _ _ _ _ (hP2 j) (hP3 l)
        (o := twoClassOfs 0 (foldChainClass K l.castSucc))
        (H := if Even (l : ℕ) then H j.castSucc else H₁) (fun c hc ↦ ?_) x).symm.trans ?_
      · rw [htc, hite j l]
        exact cellMap_mem_slabWindowCells _
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)) (by ring) (by ring)
          (hmem _ c hc)
      · exact hΨ j.castSucc _ _ fun c hc ↦
          (ite_eq_right (show ¬ (foldChainClass K l.castSucc = 0) by rw [hcls]; decide)).symm

/-! ### The array of `hchess` -/

/-- **The cells of the array of `hchess`, translated by `e₀ + e₂`, are open cells of the frame
`(2, 2, 1)`** ([LP1] `prop:fold-any-side`, L4421–4424 and L4462–4470, the offsets `(1, 1, ½)` of
the ROUTE NOTE of r113): a cell of the base cell `frameCell diagFrame (0, 0, -1) (2h) 0` (`h` even)
moved by `v(κ) + e₀ + e₂`, `v(κ) = ∑_μ κ_μ diagFrameStep (h/2) μ`, lies in the open cell `κ` of
`(diagFrame, (2, 2, 1), 4 (h/2))` (`mem_frameCell_translate_of_dotInt`,
`dotInt_diagFrame_anySideShift`). -/
theorem cellEquiv_translation_anySide_mem_frameCell {h k : ℕ} (hh : Even h)
    (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1))
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) 2}
    (hc : c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) :
    cellEquiv (translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
      (Pi.single 0 1 + Pi.single 2 1))) 2 c ∈
        frameCell diagFrame ![2, 2, 1] (4 * ((h / 2 : ℕ) : ℤ)) (fun μ ↦ ((κ μ : ℕ) : ℤ)) 2 := by
  have h2 : 2 * ((h / 2 : ℕ) : ℤ) = h := by exact_mod_cast Nat.two_mul_div_two_of_even hh
  rw [show (4 * ((h / 2 : ℕ) : ℤ)) = 2 * (h : ℤ) by rw [← h2]; ring,
    cellEquiv_translation_apply]
  refine mem_frameCell_translate_of_dotInt (A := ![0, 0, -1]) (fun a ↦ ?_) hc
  rw [dotInt_diagFrame_anySideShift, ← h2]
  fin_cases a <;> simp <;> ring

/-- **The first fold of the array of `hchess` at the printed scale and an odd side** (`h = 18`,
`k = 1`, `m = 72`, `n = 73`: `b = b' = 9`, `ε = 1`, three regular slabs of height `18` and the
exceptional slab of height `19 = h + s`, the replacement tori `D'(36, 73, 73)` and
`D'(38, 73, 73)`): for every real character expression `O` in the base cell, the cells
`e^{t O(τ_{v(κ)+e₀+e₂}^* F̃)}`, `κ ∈ 𝒦^reg = [0, 2] × [0, 6] × [0, 2]`, satisfy the first fold
with the copies `foldChainCopy ℓ₋ e₀ 9 9 j l` — the instance of
`abs_integral_photonFermionWeight_cubicTorus_exp_array_pow_le_prod_fold`
(`cellEquiv_translation_anySide_mem_frameCell`). -/
theorem abs_integral_photonFermionWeight_cubicTorus_seventyThree_exp_anySide_pow_le_prod_fold
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((38 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((38 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (t : ℝ) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ)))
          pauli w ρ M (axisCoordSeam 0 (cubicTorus_dvd 73 0) *
            axisCoordSeam 1 (cubicTorus_dvd 73 1) * axisCoordSeam 2 (cubicTorus_dvd 73 2)) c *
          ∏ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
            Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
              diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                (periodicExtension (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ))) 2
                  (fieldStrength _ r 1 c))))| ^ (2 * (1 + 1)) ≤
      (∏ j : Fin (2 * 1 + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ)
            ((73 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 73 73 1 0 1) c *
            ∏ l : Fin (2 * 1 + 2), ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 *
                (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) ↦
                (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * 1 + 1)) = j),
              Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
                (Pi.single 0 1) 9 (9 + 0) j l * translation (∑ μ, ((κ μ : ℕ) : ℤ) •
                  diagFrameStep (18 / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2
                    (periodicExtension (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                      ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((38 : ℕ) : ℤ)
          ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((38 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli
            w ρ M (diagTorusBackground 38 73 73 1 0 1) c := by
  have hSec : ∀ v, v ∈ planeSection (cubicTorus ((73 : ℕ) : ℤ)) diagMinusNormal ↔
      v ∈ cubicTorus ((73 : ℕ) : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  have h9 := planeHeight_zsmul_diagMinusNormal hS 9
  have h90 := planeHeight_zsmul_diagMinusNormal hS (9 + 0)
  have hH₀ : ∀ j : Fin (2 * 1 + 1),
      (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) j.castSucc =
        planeHeight hS ((9 : ℤ) • planeCylinderHom _ diagMinusNormal) + twoClassOfs 0 1 :=
    fun j ↦ by
      have := j.isLt
      dsimp only
      rw [h9, Fin.val_castSucc, ite_eq_right (show (j : ℕ) ≠ 3 by omega)]
      rfl
  have hHo : ∀ j : Fin (2 * 1 + 1),
      (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) j.castSucc +
        twoClassOfs 0 1 = 2 * (9 + 0) := fun j ↦ by
    have := j.isLt
    dsimp only
    rw [Fin.val_castSucc, ite_eq_right (show (j : ℕ) ≠ 3 by omega)]
    rfl
  have hg₀ : ∀ j : Fin (2 * 1 + 1), twoClassOfs 0 0 <
      (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) j.castSucc := fun j ↦ by
    have := j.isLt
    dsimp only
    rw [Fin.val_castSucc, ite_eq_right (show (j : ℕ) ≠ 3 by omega)]
    decide
  have hH₁ : (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18)
      (Fin.last (2 * 1 + 1)) =
        planeHeight hS ((9 : ℤ) • planeCylinderHom _ diagMinusNormal) + twoClassOfs 1 1 := by
    rw [h9]
    rfl
  have hH₁f : (18 : ℤ) = planeHeight hS (((9 : ℤ) + 0) • planeCylinderHom _ diagMinusNormal) +
      twoClassOfs 0 0 := by
    rw [h90]
    rfl
  exact abs_integral_photonFermionWeight_cubicTorus_exp_array_pow_le_prod_fold hSec hS hfin 36 38
    (planeSection_cubicTorus_diagMinus_le_diagTorus 36 73) r w ρ M (K := 1) (b := 9) (b' := 9)
    (ε := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) hr hw hρ (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) hH₀
    hg₀ hH₁ (by decide) hH₁f (by decide) (by decide) hHo
    (ι' := ∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1))
    (fun κ ↦ (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * 1 + 1))) (A' := ![2, 2, 1]) rfl
    (fun κ μ ↦ ((κ μ : ℕ) : ℤ)) (fun _ ↦ rfl)
    (fun κ ↦ translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ +
      (Pi.single 0 1 + Pi.single 2 1))) hO
    (fun κ β hβ c hc ↦ cellEquiv_translation_anySide_mem_frameCell ⟨9, rfl⟩ κ (hsupp β hβ c hc)) t

end AbelianGauge
