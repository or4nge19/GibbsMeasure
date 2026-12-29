/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve

/-!
# The coarse operators at the print's average of gauge transformations

The coarse operators `Q' G' Q'*` and `Q' G'² Q'*` (T. Bałaban, CMP 99 (1985), 389, (3.25)) at the
print's average `Q'_j(U)` of (3.18)–(3.19), p. 393, in a unitary representation `ρ` with
`‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖` (the cell matrix of `gaugeAverageKernel`), and at every averaging of
the cells with a lower bound. AGAINST THE PRINT'S SETTING, FIRST: the Dirichlet set `S` is any
union of cells (the print's is `Ω₀`); the hypothesis on the background is the plaquettes only,
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, weaker than (3.35); every contour family is allowed; the bounds are in
`L²`, without the separation of the supports.

* `exists_isCellAverage_and_sum_mul_norm_sq_le_re_cornerGreen_gaugeAverage_of_plaquette_map`:
  `Q' G' Q'* ≥ c₀ ℓ^{d+2}` at the print's average, `c₀ = cornerLowerConst d (4 + a) a`, with the
  constants chosen before the volume, the depth, the domains, the field and `S`;
* `isUnit_cornerGreenSq_of_isUnit_cornerGreen`: `Q' G'² Q'*` is invertible when `Q' G' Q'*` is;
* `exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le_of_lower`: the weighted bound of
  `(Q' G'² Q'*)⁻¹` for every averaging of the cells with a lower bound (a reduction to the lower
  bound);
* `exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map`: the weighted
  bound at the print's average, constants first.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

section Coarse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

open scoped ComplexOrder in
/-- **`Q' G'² Q'*` is invertible whenever `Q' G' Q'*` is** (the coarse operators of T. Bałaban,
CMP 99 (1985), 389, (3.25)), for every averaging `Q`, field `U`, coupling `a` and Dirichlet set
`S`: `Q' G'² Q'* = Xᴴ X` with `X = G' Q'*` (`G'` is Hermitian), and `X` is injective because
`Q' G' Q'* = Q' X` is. -/
theorem isUnit_cornerGreenSq_of_isUnit_cornerGreen {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (h : IsUnit (cornerGreen S L k Ω U Q a)) : IsUnit (cornerGreenSq S L k Ω U Q a) := by
  let T := averageOn S L k Ω Q
  let G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  have hX : Function.Injective (G * Tᴴ).mulVec := by
    intro v w he
    apply (mulVec_injective_iff_isUnit.2 h)
    change (T * G * Tᴴ) *ᵥ v = (T * G * Tᴴ) *ᵥ w
    simpa only [← mulVec_mulVec] using congrArg T.mulVec he
  have hG : Gᴴ = G := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) (L := L)
    (k := k) (Ω := Ω) S).inv.eq
  have hgram : (G * Tᴴ)ᴴ * (G * Tᴴ) = cornerGreenSq S L k Ω U Q a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hG]
    simp only [cornerGreenSq, T, G, Matrix.mul_assoc]
  rw [← hgram]
  exact (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self _ hX).det_pos.ne'.isUnit

/-- A REDUCTION, said first: its premise is the lower bound `Q' G' Q'* ≥ c₀ ℓ^{d+2}`,
`c₀ = cornerLowerConst d ε₀ a`, on `S` (at the print's average it is
`exists_isCellAverage_and_sum_mul_norm_sq_le_re_cornerGreen_gaugeAverage_of_plaquette_map`).

**`(Q' G'² Q'*)⁻¹` between norms weighted by the scale, for every averaging of the cells with a
lower bound** (Theorem 3.2 of T. Bałaban, CMP 99 (1985), 389, in `L²`, without a separation of
the supports): for `L ≥ 1`, `a, γ > 0` and `ε₀` there are `C_K ≥ 0` and a separation `ϱ > 1`,
chosen before the volume, the depth, the domains, the field, the averaging and `S`, such that for
every averaging of the cells `Q` at `(a, γ)` and every `S` with the premise, `Q' G'² Q'*` is
invertible and `∑ ℓ^{d+4} ‖(Q' G'² Q'*)⁻¹ f‖² ≤ C_K ∑ ‖f‖² / ℓ^{d+4}`. -/
theorem exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le_of_lower [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 1 ≤ L) {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (ε₀ : ℝ) :
    ∃ CK ϱ : ℝ, 0 ≤ CK ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n),
      (∀ v : CornerIndex L k Ω S κ → ℂ,
        ∑ i, cornerLowerConst (Fintype.card ι) ε₀ a *
            layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
          RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ v))) →
      IsUnit (cornerGreenSq S L k Ω U Q a) ∧
      ∀ f : CornerIndex L k Ω S κ → ℂ,
        ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
            ‖((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
          CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  obtain ⟨ε, ϱ, ε', η, ε'', η'', -, -, hw⟩ :=
    exists_isCornerWindow (Fintype.card ι) (Fintype.card κ) L ε₀ ha.le hγ
  set Y := cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η
  set E := cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η ε'' η''
  have hY : 0 < Y := cornerSqLowerInv_pos Fintype.card_pos hL ha hw.invError_lt hw.rate₂
  have hE : E < 1 := hw.sqInvError_lt
  have hC : 0 ≤ (1 - E)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨((1 - E)⁻¹ * Y) ^ 2, ϱ, by positivity, hw.one_lt,
    fun n _ k Ω U Q hgeom hQ hsep S hlow ↦ ?_⟩
  have hL0 : 0 < L := hgeom.one_le
  have hc₀ : 0 < cornerLowerConst (Fintype.card ι) ε₀ a := by
    unfold cornerLowerConst
    positivity
  refine ⟨isUnit_cornerGreenSq_of_isUnit_cornerGreen S (Matrix.isUnit_of_sum_mul_norm_sq_le
    (Γ := fun i : CornerIndex L k Ω S κ ↦
      cornerLowerConst (Fintype.card ι) ε₀ a * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))
    (fun i ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity) hlow),
    fun f ↦ ?_⟩
  set w : CornerIndex L k Ω S κ → ℝ := fun i ↦
    Y⁻¹ * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2
  have hsq : ∀ i : CornerIndex L k Ω S κ, Real.sqrt (layerScale L k Ω i.1.1 ^
      (Fintype.card ι + 4)) ^ 2 = layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := fun i ↦
    Real.sq_sqrt (by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)
  have hw0 : ∀ i, 0 < w i := fun i ↦ by
    simp only [w, hsq]
    have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
    positivity
  have hpair : ∀ f g : CornerIndex L k Ω S κ → ℂ,
      ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f)‖ ≤
        (1 - E)⁻¹ * (Real.sqrt (∑ i, ‖g i‖ ^ 2 / w i) * Real.sqrt (∑ i, ‖f i‖ ^ 2 / w i)) :=
    fun f g ↦ by
      have h1 := norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower hgeom ha hγ hQ hc₀ S
        hlow hw.rate_nonneg hw.error_lt hw.one_lt hsep hw.rate'_nonneg hw.η_pos hw.rate₁
        hw.cond₁ hw.invError_lt hw.rate₂ hw.cond₂ hw.rate₃ hw.cond₃ hw.rate''_nonneg
        hw.η''_pos hw.rate₄ hw.cond₄ hw.sqInvError_lt univ_nonempty (f := f) (g := g)
        (fun i _ ↦ mem_univ _) (D₀ := 0)
        (fun i _ ↦ mul_nonneg hw.rate''_nonneg (infLayerDist_nonneg _ _))
      rw [neg_zero, Real.exp_zero, mul_one] at h1
      exact h1
  have h2 := Matrix.sum_mul_norm_mulVec_sq_le_of_pairing hw0 hpair f
  simp only [w, hsq] at h2
  have e1 : ∑ i, Y⁻¹ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
      ‖((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f) i‖ ^ 2 =
      Y⁻¹ * ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
        ‖((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f) i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, ‖f i‖ ^ 2 / (Y⁻¹ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) =
      Y * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
    field_simp
  rw [e1, e2] at h2
  have hYi : 0 < Y⁻¹ := inv_pos.2 hY
  rw [← mul_le_mul_iff_of_pos_left hYi]
  calc Y⁻¹ * ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
        ‖((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f) i‖ ^ 2
      ≤ (1 - E)⁻¹ ^ 2 * (Y * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) :=
        h2
    _ = _ := by field_simp

end Coarse

section Print

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- NO PRINTED COUNTERPART as a display: the lower bound of the coarse operator that feeds the
weighted bound of `(Q' G'² Q'*)⁻¹` (Theorem 3.2 of T. Bałaban, CMP 99 (1985), 389, in `L²`), at
the print's average `Q'_j(U)` of (3.18)–(3.19), p. 393, in a representation `ρ`; the Dirichlet set
`S` is any union of cells; the plaquettes only, weaker than (3.35).

**`Q' G' Q'*` at the print's average is bounded below by `c₀ ℓ^{d+2}`, constants first**: for
`L ≥ 2` and `a > 0` there are `γ > 0`, a separation `ϱ₀` and `ε₁ > 0`, chosen before the volume,
the depth, the domains, the contour family, the field and `S`, such that at every `U` with
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₁`, the print's kernel is an averaging kernel within
`C_ρ gaugeAverageConst d L² ε` of the axial cell sum of `ρ ∘ U`, its cell matrix `Q` is an
averaging of the cells at `(a, γ)`, and on every union `S` of cells
`∑ c₀ ℓ^{d+2} ‖v‖² ≤ Re ⟨v, Q' G' Q'* v⟩`, `c₀ = cornerLowerConst d (4 + a) a`. -/
theorem exists_isCellAverage_and_sum_mul_norm_sq_le_re_cornerGreen_gaugeAverage_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ϱ₀ ε₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * (L ^ 2 * ε)) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ ∧
        ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
        ∀ v : CornerIndex L k Ω S κ → ℂ,
          ∑ i, cornerLowerConst (Fintype.card ι) (4 + a) a *
              layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
            RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω (ρ ∘ U) (cellKernelMatrix L k Ω
              (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a *ᵥ v)) := by
  classical
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hmain⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map
      ι κ ρ hCρ hρ hL ha
  let d := Fintype.card ι
  let C := Cρ * gaugeAverageConst d * (L : ℝ) ^ 2
  let D := Cρ * (L : ℝ) ^ 2
  have hCd : 0 ≤ gaugeAverageConst d := by unfold gaugeAverageConst; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let ϱ₀ := max ϱ₁ (2 * d * L)
  refine ⟨γ, ϱ₀, min ε₁ (min (1 / (16 * (C + 1))) (1 / (D + 1))), hγ, by positivity,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₀ hU ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  obtain ⟨hM, hQ⟩ := hmain N K k Ω hgeom hkK (hsep' (le_max_left _ _)) o ho ho' F hF U ε hε
    (hε₀.trans (min_le_left _ _)) hU
  refine ⟨hM, hQ, fun S hS v ↦ ?_⟩
  let δ := Cρ * gaugeAverageConst d * (L ^ 2 * ε)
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
      ‖((plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          1 / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    have he : plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p =
        ρ (plaquetteHolonomy (Pi.single · 1) U p) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
        map_pathHolonomy]
    rw [he]
    have hd : torusDist c p.site ≤ (d : ℝ) * layerScale L k Ω c := by
      rw [torusDist_comm]
      simpa only [d, layerScale, Nat.cast_pow] using torusDist_site_le_of_inCornerBox hp
    have hh := div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested
      (hsep' (le_max_right _ _)) (by dsimp only [d]; positivity) le_rfl hd hε
    calc
      _ ≤ Cρ * ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ := hρ _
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
  refine (sum_le_sum fun b _ ↦ ?_).trans (hlow v)
  calc
    _ ≤ ((1 - 4 * δ - δ ^ 2) * cornerLowerConst d 1 a) *
        layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2) * ‖v b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (layerScale_pos hgeom.one_le _).le _)) (sq_nonneg _)
    _ = _ := by dsimp only [d, δ, cornerLowerConst]; ring

/-- The plaquettes only, weaker than CMP 99 (3.35); the Dirichlet set `S` is any union of cells;
every contour family.

**`(Q' G'² Q'*)⁻¹` between norms weighted by the scale at the print's average, constants first**
(Theorem 3.2 of T. Bałaban, CMP 99 (1985), 389, in `L²`, at the average `Q'_j(U)` of
(3.18)–(3.19), p. 393, in a representation `ρ`): for `L ≥ 2` and `a > 0` there are `γ > 0`,
`C_K ≥ 0`, a separation `ϱ₀` and `ε₁ > 0`, chosen before the volume, the depth, the domains, the
contour family, the field and `S`, such that at every `U` with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`ε ≤ ε₁`: the print's kernel is an averaging kernel within `C_ρ gaugeAverageConst d L² ε` of the
axial cell sum, its cell matrix is an averaging of the cells at `(a, γ)`, and on every union `S`
of cells `Q' G'² Q'*` is invertible with `∑ ℓ^{d+4} ‖(Q' G'² Q'*)⁻¹ f‖² ≤ C_K ∑ ‖f‖² / ℓ^{d+4}`. -/
theorem exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ CK ϱ₀ ε₁ : ℝ, 0 < γ ∧ 0 ≤ CK ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * (L ^ 2 * ε)) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ ∧
        ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
        IsUnit (cornerGreenSq S L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a) ∧
        ∀ f : CornerIndex L k Ω S κ → ℂ,
          ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
              ‖((cornerGreenSq S L k Ω (ρ ∘ U) (cellKernelMatrix L k Ω
                (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  obtain ⟨γ, ϱ₁, ε₁, hγ, hε₁, H1⟩ :=
    exists_isCellAverage_and_sum_mul_norm_sq_le_re_cornerGreen_gaugeAverage_of_plaquette_map
      (ι := ι) ρ hCρ hρ hL ha
  obtain ⟨CK, ϱ₂, hCK, -, H2⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le_of_lower (ι := ι) (κ := κ)
      (by omega : 1 ≤ L) ha hγ (4 + a)
  refine ⟨γ, CK, max ϱ₁ ϱ₂, ε₁, hγ, hCK, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hεε hU ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max ϱ₁ ϱ₂) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  obtain ⟨hM, hQ, hlow⟩ := H1 N K k Ω hgeom hkK (hsep' (le_max_left _ _)) o ho ho' F hF U ε hε
    hεε hU
  exact ⟨hM, hQ, fun S hS ↦ H2 (towerSize L N K) k Ω (ρ ∘ U) _ hgeom hQ
    (hsep' (le_max_right _ _)) S (hlow S hS)⟩

end Print

end LatticeGauge.Multiscale
