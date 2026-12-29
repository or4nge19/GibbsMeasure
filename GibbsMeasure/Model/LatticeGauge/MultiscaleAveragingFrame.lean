/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Uniformly averaging frame families

The block-spin family of T. Bałaban, CMP 99 (1985), 389, §3, reads the kernel of the average of
gauge transformations (CMP 98 (1985), 17, (78)–(80); CMP 99 (3.19)) through two properties: the
kernel on the cell of `c` is a frame `Φ j x` read at the layer `j` of the cell (so two geometries
giving a cell the same layer give it the same row), and the funnel's conclusion - on every periodic
volume, for every small field, the kernel is an averaging kernel and an averaging of the cells
with uniform constants. `IsUniformAveragingFrame` names the second property for a frame family
`Φ`; the first is built into the kernel `fun c x ↦ Φ N K F U (layer k Ω c) x`.

* `exists_isUniformAveragingFrame_contourFrame`: the frames `contourFrame` of the tower
  `levelFieldN` of the field (the kernel `gaugeAverageKernel`) are uniformly averaging, from
  `Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map`;
* `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`: for every uniformly
  averaging frame family, the coarse-inverse entry decay on every union of cells (the abstract
  form of `Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map`,
  by the same proof with the family's error constant `C₀` in place of `Cρ gaugeAverageConst d L²`).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **A uniformly averaging frame family** (the funnel's conclusion, abstracted from the kernel
of a tower). `Φ` gives, for every torus side `N`, depth `K`, contour choice `F` and field `U` (with
values in a group `G`, read in `unitary B` through `φ`), an operator `Φ N K F U j x` for every
layer `j` and site `x`; its kernel on a multiscale geometry `Ω` is
`fun c x ↦ Φ N K F U (layer k Ω c) x`. The family is uniformly averaging at
`(M₀, a, γ, ε₁, ϱ, C₀)` if on every torus with `M₀ ≤ L N`, for every depth, multiscale geometry
separated by `ϱ`, axial order `o`, contour choice and field whose plaquettes `p` are within
`ε ℓ(p)^{-2}` of `1` (read through `φ`), `0 ≤ ε ≤ ε₁`, the kernel is an averaging kernel within
`C₀ ε` of the axial cell sum and an averaging of the cells with lower bound `γ`, both for the
represented field `ρ ∘ φ ∘ U`. -/
def IsUniformAveragingFrame (L : ℕ) [NeZero L] (M₀ : ℕ) (φ : G →* unitary B)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a γ ε₁ ϱ C₀ : ℝ)
    (Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) : Prop :=
  ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
    IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2) →
    IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
        (C₀ * ε) ∧
      IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a γ

/-- **The frames of the tower of the field are uniformly averaging** (the (0.4) instance): for a
unitary representation `ρ` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, `L ≥ 2` and `a > 0` there are
`γ, ε₁ > 0` and `ϱ` such that the frames `contourFrame` of `levelFieldN` (the kernel
`gaugeAverageKernel … ρ`) are uniformly averaging at `(0, a, γ, ε₁, ϱ, Cρ gaugeAverageConst d L²)`;
`Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map`. -/
theorem exists_isUniformAveragingFrame_contourFrame
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      IsUniformAveragingFrame (ι := ι) L 0 (MonoidHom.id (unitary B)) ρ a γ ε₁ ϱ
        (Cρ * gaugeAverageConst (Fintype.card ι) * L ^ 2)
        (fun N K F U j x ↦ contourFrame _ L N K F U j x ρ) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ ρ hCρ hρ
      hL ha
  refine ⟨γ, ε₁, ϱ, hγ, hε₁, fun N K _ k Ω hgeom hkK _ hsep o ho ho' F hF U ε hε hε₁' hU ↦ ?_⟩
  have h := H N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU
  rw [mul_assoc _ ((L : ℝ) ^ 2) ε]
  exact h

open scoped ComplexOrder in
open Matrix in
/-- **Coarse-inverse entry decay for every uniformly averaging frame family** (the abstract form of
`Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map`): if `Φ`
is uniformly averaging at `(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `B₀ ≥ 0`, `β > 0`, `ϱ₀` and
`ε₂ > 0` such that on every torus with `M₀ ≤ L N`, for every geometry separated by `ϱ₀`, small
field (`ε ≤ ε₂`) and union `S` of cells, the coarse operator `cornerGreenSq` of the kernel of `Φ`
is invertible with
`‖(cornerGreenSq …)⁻¹ i j‖ √(ℓ(i)^{d+4}) √(ℓ(j)^{d+4}) ≤ B₀ e^{-β ρ_L(i, j)}`. The carrier's proof,
with the family's error `C₀ ε` in place of `Cρ gaugeAverageConst d L² ε`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ β ϱ₀ ε₂ : ℝ, 0 ≤ B₀ ∧ 0 < β ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l))) Q a) ∧
      ∀ i j : CornerIndex L k Ω S κ,
      ‖(cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  classical
  cases isEmpty_or_nonempty κ
  · refine ⟨0, 1, 0, 1, le_rfl, zero_lt_one, zero_lt_one,
      fun N K _ k Ω _ _ _ _ o _ _ F _ U ε _ _ _ S _ ↦ ?_⟩
    have : IsEmpty (CornerIndex L k Ω S κ) := inferInstance
    exact ⟨(isUnit_iff_isUnit_det _).2 (by simp), fun i ↦ isEmptyElim i.1.2⟩
  obtain ⟨B₀, β, ϱ₂, hB, hβ, hinv⟩ :=
    exists_norm_inv_cornerGreenSq_apply_le_of_lower (ι := ι) (κ := κ) (L := L)
      (by omega) ha hγ (4 + a)
  let d := Fintype.card ι
  let C := C₀
  let D := Cρ * (L : ℝ) ^ 2
  have hC : 0 ≤ C := hC₀
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let ϱ₀ := max (max ϱ ϱ₂) (2 * d * L)
  refine ⟨B₀, β, ϱ₀, min ε₁ (min (1 / (16 * (C + 1))) (1 / (D + 1))), hB, hβ,
    by positivity, fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₀ hU S hS ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  obtain ⟨hM, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε
    (hε₀.trans (min_le_left _ _)) hU
  let δ := C₀ * ε
  have hδ : δ ≤ 1 / 16 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (C + 1))).1
      (hε₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp only [δ, C] at *
    nlinarith only [hh, hε]
  have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hsmall : D * ε ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).1
      (hε₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh, hε]
  have hcorner : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          1 / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he]
    have hd : torusDist c p.site ≤ (d : ℝ) * layerScale L k Ω c := by
      rw [torusDist_comm]
      simpa only [d, layerScale, Nat.cast_pow] using torusDist_site_le_of_inCornerBox hp
    have hh := div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested
      (hsep' (le_max_right _ _)) (by dsimp only [d]; positivity) le_rfl hd hε
    calc
      _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * ((L : ℝ) ^ 2 * ε / layerScale L k Ω c ^ 2) :=
          mul_le_mul_of_nonneg_left ((hU p).trans hh) hCρ
      _ = D * ε / layerScale L k Ω c ^ 2 := by dsimp only [D]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hsmall (sq_nonneg _)
  have hcoef : cornerLowerConst d (4 + a) a ≤ (1 - 4 * δ - δ ^ 2) *
      cornerLowerConst d 1 a := by
    have h₁ := cornerLowerConst_add_le_half (d := d) Fintype.card_pos ha.le
    have h₂ : 1 / 2 ≤ 1 - 4 * δ - δ ^ 2 := by nlinarith only [hδ, hδ₀]
    have hc : 0 ≤ cornerLowerConst d 1 a := by unfold cornerLowerConst; positivity
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ hc]
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho'
    (by norm_num : (0 : ℝ) ≤ 1) hcorner hM hδ₀ (by nlinarith only [hδ, hδ₀]) ha hγ hQ S hS
  let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
  let T := averageOn S L k Ω Q
  let Gr := (multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹
  have hfactor : 0 < 1 - 4 * δ - δ ^ 2 := by nlinarith only [hδ, hδ₀]
  have hCG : IsUnit (cornerGreen S L k Ω (fun l ↦ ρ (φ (U l))) Q a) := by
    apply isUnit_of_sum_mul_norm_sq_le (Γ := fun b ↦
      (1 - 4 * δ - δ ^ 2) / (36 ^ d * (4 * d * (6 + d ^ 2) + a)) *
        layerScale L k Ω b.1.1 ^ (d + 2))
    · intro b
      have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos (α := ι)
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1
      positivity
    · intro v
      convert hlow v using 1
      apply sum_congr rfl
      intro i _
      dsimp only [d, δ]
      ring
  have hX : Function.Injective (Gr * Tᴴ).mulVec := by
    intro v w he
    apply (mulVec_injective_iff_isUnit.2 hCG)
    change (T * Gr * Tᴴ) *ᵥ v = (T * Gr * Tᴴ) *ᵥ w
    simpa only [← mulVec_mulVec] using congrArg T.mulVec he
  have hG : Grᴴ = Gr := ((isHermitian_multiscaleOperator (L := L) (k := k) (Ω := Ω)
    (U := fun l ↦ ρ (φ (U l))) (Q := Q) (a := a)).submatrix Subtype.val).inv.eq
  have hgram : (Gr * Tᴴ)ᴴ * (Gr * Tᴴ) = cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l))) Q a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hG]
    simp only [cornerGreenSq, T, Gr, Matrix.mul_assoc]
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [← hgram]
    exact (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self _ hX).det_pos.ne'.isUnit
  refine hinv (towerSize L N K) k Ω (fun l ↦ ρ (φ (U l))) _ hgeom hQ
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) S (fun v ↦ ?_) i j
  refine (sum_le_sum fun b _ ↦ ?_).trans (hlow v)
  calc
    _ ≤ ((1 - 4 * δ - δ ^ 2) * cornerLowerConst d 1 a) *
        layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2) * ‖v b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (layerScale_pos hgeom.one_le _).le _)) (sq_nonneg _)
    _ = _ := by dsimp only [d, δ, cornerLowerConst]; ring

end LatticeGauge

/-- info:
'LatticeGauge.exists_isUniformAveragingFrame_contourFrame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_isUniformAveragingFrame_contourFrame

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq
