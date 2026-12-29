/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedClass

/-!
# The transported Hölder bound of `G′ D*` and `R G′ D*` in weighted sup norms

The transported Hölder bound of `G′ D*` on one cell, summed over the cells (CMP 96 (1984),
Lemma 2.1): `G′ D*` and `R G′ D*` send a bond field of size `ℓ^q e^{-λ D(·, c₀)}` to a site field
`u` with `‖T_w u(x_w) - u(x)‖ ≤ C ℓ(x)^{q+1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` along the words `w`
of length at most `ℓ(x)`, `R` the Landau projection.

* `Multiscale.norm_apply_le_of_forall_bondCell_zpow`: local to global for bond sources.
* `Multiscale.norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells`: one geometry.
* `IsUniformAveragingFrame.exists_norm_inv_conjTranspose_zpow_le`,
  `IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le`: the values and
  the transported differences of `G′ D*` at every uniformly averaging frame family.
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le`: the
  transported differences of `R G′ D*`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- On the whole torus the inverse of the principal submatrix, extended by `0`, is the inverse:
`ext (M_univ⁻¹ (D_univ)ᴴ J) = M⁻¹ Dᴴ J`. -/
theorem extend_val_inv_submatrix_univ_mulVec {X κ β : Type*} [Fintype X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] [Fintype β] (M : Matrix (X × κ) (X × κ) ℂ)
    (D : Matrix β (X × κ) ℂ) (J : β → ℂ) :
    Function.extend (Subtype.val : {x : X × κ // x.1 ∈ (univ : Finset X)} → X × κ)
      ((M.submatrix Subtype.val Subtype.val : Matrix {x : X × κ // x.1 ∈ (univ : Finset X)}
          {x : X × κ // x.1 ∈ (univ : Finset X)} ℂ)⁻¹ *ᵥ
        ((D.submatrix id Subtype.val)ᴴ *ᵥ J)) 0 = M⁻¹ *ᵥ (Dᴴ *ᵥ J) := by
  let e : {x : X × κ // x.1 ∈ (univ : Finset X)} ≃ X × κ :=
    Equiv.subtypeUnivEquiv fun x ↦ mem_univ x.1
  have h1 : (D.submatrix id Subtype.val)ᴴ *ᵥ J = (Dᴴ *ᵥ J) ∘ e := funext fun _ ↦ rfl
  have h2 : (M.submatrix Subtype.val Subtype.val : Matrix {x : X × κ // x.1 ∈ (univ : Finset X)}
      {x : X × κ // x.1 ∈ (univ : Finset X)} ℂ)⁻¹ = M⁻¹.submatrix e e :=
    inv_submatrix_equiv M e e
  rw [h1, h2, submatrix_mulVec_equiv]
  funext z
  exact Subtype.val_injective.extend_apply (_ : {x : X × κ // x.1 ∈ (univ : Finset X)} → ℂ)
    (0 : X × κ → ℂ) ⟨z, mem_univ z.1⟩

/-- `R s = s - (1 - R) s` site by site, for a matrix `R` on the fields over `univ`. -/
theorem euclideanField_mulVec_univ_eq_sub {X κ : Type*} [Fintype X] [DecidableEq X] [Fintype κ]
    [DecidableEq κ]
    (R : Matrix {x : X × κ // x.1 ∈ (univ : Finset X)} {x : X × κ // x.1 ∈ (univ : Finset X)} ℂ)
    (s : X × κ → ℂ) (z : X) :
    euclideanField (fun p ↦ (R *ᵥ fun y ↦ s y.1) ⟨p, mem_univ _⟩) z =
      euclideanField s z -
        euclideanField (fun p ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨p, mem_univ _⟩) z := by
  ext i
  simp [euclideanField, sub_mulVec, one_mulVec]

/-- The separation of the weighted cell sums at the rate `δ / 4`: for `δ > 0` some `ϱ₀ > 1` above
`r₁, r₂` has `|q| log L ≤ (δ₁ - λ - δ / 4)(ϱ₀ - 1)` for every `δ₁ ≥ δ` and `λ ≤ δ / 4`, and
`2 d log L ≤ (δ / 8)(ϱ₀ - 1)`. -/
theorem exists_separation_le_of_quarter_rate (d L : ℕ) {δ : ℝ} (hδ : 0 < δ) (q : ℤ)
    (r₁ r₂ : ℝ) :
    ∃ ϱ₀ : ℝ, r₁ ≤ ϱ₀ ∧ r₂ ≤ ϱ₀ ∧ 1 < ϱ₀ ∧
      (∀ δ₁ lam : ℝ, δ ≤ δ₁ → lam ≤ δ / 4 →
        (q.natAbs : ℝ) * Real.log L ≤ (δ₁ - lam - δ / 4) * (ϱ₀ - 1)) ∧
      2 * d * Real.log L ≤ δ / 4 / 2 * (ϱ₀ - 1) := by
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hpl : 0 ≤ (q.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (d : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hY : 0 ≤ (2 * q.natAbs + 16 * d) * Real.log L / δ :=
    div_nonneg (mul_nonneg (by positivity) hlog) hδ.le
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ r : ℝ,
      r = max r₁ (max r₂ (2 + (2 * q.natAbs + 16 * d) * Real.log L / δ)) := ⟨_, rfl⟩
  have hr : 2 + (2 * q.natAbs + 16 * d) * Real.log L / δ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX : (2 * q.natAbs + 16 * d) * Real.log L ≤ (ϱ₀ - 1) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  refine ⟨ϱ₀, by rw [hϱ₀]; exact le_max_left _ _,
    by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_right _ _), by linarith,
    fun δ₁ lam hδ₁ hlam ↦ ?_, by nlinarith only [hX, hpl]⟩
  have h1 : (q.natAbs : ℝ) * Real.log L ≤ δ / 2 * (ϱ₀ - 1) := by nlinarith only [hX, hdl]
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- The constant of the weighted cell sums at a larger cell constant and rate: for
`0 ≤ B ≤ B'`, `0 ≤ e ≤ e'` and nonnegative factors, `B P e S (s A) X ≤ B' P e' S s A X`. -/
theorem cellSumBound_le {B B' P e e' S s A X : ℝ} (hB : 0 ≤ B) (hBB : B ≤ B') (hP : 0 ≤ P)
    (he : 0 ≤ e) (hee : e ≤ e') (hS : 0 ≤ S) (hs : 0 ≤ s) (hA : 0 ≤ A) (hX : 0 ≤ X) :
    B * P * e * S * (s * A) * X ≤ B' * P * e' * S * s * A * X := by
  have h1 : B * P * e * S ≤ B' * P * e' * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hBB hP) hee he
      (mul_nonneg (hB.trans hBB) hP)) hS
  calc B * P * e * S * (s * A) * X = B * P * e * S * (s * A * X) := by ring
    _ ≤ B' * P * e' * S * (s * A * X) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hs hA) hX)
    _ = B' * P * e' * S * s * A * X := by ring

/-- The constant of the transported Hölder bound of `R G′ D*`: for `X ≤ X'` and nonnegative data,
`(C_h A + C₇ (C_v A) X) ℓ r E ≤ (C_h + C₇ C_v X') A ℓ r E`. -/
theorem divergenceHolderBound_le {Ch C₇ Cv A X X' ℓ r E : ℝ} (hCh : 0 ≤ Ch) (hC₇ : 0 ≤ C₇)
    (hCv : 0 ≤ Cv) (hA : 0 ≤ A) (hX : X ≤ X') (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) (hE : 0 ≤ E) :
    (Ch * A + C₇ * (Cv * A) * X) * ℓ * r * E ≤ (Ch + C₇ * Cv * X') * A * ℓ * r * E := by
  have h0 := mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg hC₇ hCv) hA)
  have h1 : Ch * A + C₇ * (Cv * A) * X ≤ (Ch + C₇ * Cv * X') * A := by
    have hCA := mul_nonneg hCh hA
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hℓ) hr) hE

section Weighted

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Local to global for bond sources** (`norm_apply_le_of_forall_cell_zpow` with the bonds
leaving a site read as the colours `ι × κ`): if a linear map `T` sends every bond field read only
on the bonds leaving the cell of a corner `c`, with colour vectors of norm at most `m₀`, to
`‖(T J)(z)‖ ≤ B ℓ(x)^s e^{-δ ρ_c(x)} m₀` (`x` the site of `z`), it sends a bond field of size
`A ℓ(y)^q e^{-λ D(y, c₀)}` to one of size
`B L^{|q|} e^{(2λ + b) d} S(d, L, b) √d A ℓ(x)^{q+s} e^{-λ D(x, c₀)}`. -/
theorem norm_apply_le_of_forall_bondCell_zpow {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hϱ1 : 1 < ϱ) (T : ((((ι → ZMod n) × ι) × κ) → ℂ) →ₗ[ℂ] (Z → E))
    (posZ : Z → ι → ZMod n) {s : ℤ} {B δ : ℝ} (hB : 0 ≤ B)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) → ∀ z,
        ‖T J z‖ ≤ B * layerScale L k Ω (posZ z) ^ s *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * m₀)
    (q : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (q.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ l : (ι → ZMod n) × ι, ‖euclideanField J l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : Z) :
    ‖T J z‖ ≤ B * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * (√(Fintype.card ι) * A) *
        layerScale L k Ω (posZ z) ^ (q + s) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) := by
  have hle : ∀ (g : (ι → ZMod n) × (ι × κ) → ℂ) (l : (ι → ZMod n) × ι),
      ‖euclideanField (fun m : ((ι → ZMod n) × ι) × κ ↦ g (m.1.1, (m.1.2, m.2))) l‖ ≤
        ‖euclideanField g l.1‖ := fun g l ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [euclideanField, PiLp.toLp_apply]
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun ν ↦ ∑ i : κ, ‖g (l.1, (ν, i))‖ ^ 2)
      (fun ν _ ↦ sum_nonneg fun i _ ↦ sq_nonneg _) (mem_univ l.2)
  have hf : ∀ y, ‖euclideanField (fun p : (ι → ZMod n) × (ι × κ) ↦ J ((p.1, p.2.1), p.2.2)) y‖ ≤
      √(Fintype.card ι) * A * layerScale L k Ω y ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = A * layerScale L k Ω y ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact mul_nonneg (mul_nonneg hA (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω)
        hgeom.one_le y).le q)) (Real.exp_pos _).le
    have hJy : ∀ ν : ι, ‖euclideanField J (y, ν)‖ ≤ X := fun ν ↦ by
      rw [hX]
      exact hJ (y, ν)
    have e1 : √(Fintype.card ι) * A * layerScale L k Ω y ^ q *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) = √(Fintype.card ι * X ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hX0, hX]
      ring
    rw [e1, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [euclideanField, PiLp.toLp_apply]
    rw [Fintype.sum_prod_type]
    calc ∑ ν : ι, ∑ i : κ, ‖J ((y, ν), i)‖ ^ 2 = ∑ ν : ι, ‖euclideanField J (y, ν)‖ ^ 2 := by
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          rfl
      _ ≤ ∑ _ν : ι, X ^ 2 := sum_le_sum fun ν _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hJy ν) 2
      _ = Fintype.card ι * X ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hB' : 0 ≤ √(Fintype.card ι) * A := mul_nonneg (Real.sqrt_nonneg _) hA
  exact norm_apply_le_of_forall_cell_zpow (κ := ι × κ) hgeom hsep hϱ1
    (T ∘ₗ LinearMap.funLeft ℂ ℂ (fun m : ((ι → ZMod n) × ι) × κ ↦ (m.1.1, (m.1.2, m.2)))) posZ hB
    (fun c hc g m₀ hgc hgm z ↦ hT c hc (fun m ↦ g (m.1.1, (m.1.2, m.2))) m₀
      (fun l hl ↦ hgc _ hl) (fun l ↦ (hle g l).trans (hgm l.1)) z)
    q hlam hb hrate hsum c₀ (fun p : (ι → ZMod n) × (ι × κ) ↦ J ((p.1, p.2.1), p.2.2)) hB' hf z

/-- **The transported Hölder bound of `G′ D*` on `X_q`, at one geometry**: if, at a site `x` and a
word `w` from `x`, the transported difference along `w` of `G′ D* J` is at most
`B₁ ℓ(x) (|w| / ℓ(x))^β e^{-δ ρ_c(x)} m₀` for every bond field `J` read only on the bonds leaving
the cell of a corner `c`, with colour vectors of norm at most `m₀`, then for a bond field of size
`A ℓ(y)^q e^{-λ D(y, c₀)}` it is at most
`B₁ L^{|q|} e^{(2λ + b) d} S(d, L, b) √d A ℓ(x)^{q+1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}`. -/
theorem norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Dm : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (x : ι → ZMod n)
    (w : List (ι × Bool)) {B₁ δ β : ℝ} (hB₁ : 0 ≤ B₁)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (J : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J l‖ ≤ m₀) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤
        B₁ * layerScale L k Ω x * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (q : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (q.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ l : (ι → ZMod n) × ι, ‖euclideanField J l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
      euclideanField (G' *ᵥ (Dmᴴ *ᵥ J)) x‖ ≤
      B₁ * (L : ℝ) ^ q.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * (√(Fintype.card ι) * A) *
          layerScale L k Ω x ^ (q + 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hr : 0 ≤ ((w.length : ℝ) / layerScale L k Ω x) ^ β :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _)
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le) β
  obtain ⟨T, hT⟩ : ∃ T : ((((ι → ZMod n) × ι) × κ) → ℂ) →ₗ[ℂ] (Unit → EuclideanSpace ℂ κ),
      ∀ J' z, T J' z = ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (G' *ᵥ (Dmᴴ *ᵥ J')) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField (G' *ᵥ (Dmᴴ *ᵥ J')) x :=
    ⟨(LinearMap.pi fun _ : Unit ↦
        (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
              EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ) ∘ₗ
          LinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod n ↦ EuclideanSpace ℂ κ)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) -
          LinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod n ↦ EuclideanSpace ℂ κ) x) ∘ₗ
      euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin ∘ₗ Dmᴴ.mulVecLin,
      fun _ _ ↦ rfl⟩
  have h := norm_apply_le_of_forall_bondCell_zpow hgeom hsep hϱ T (fun _ ↦ x) (s := 1)
    (δ := δ) (mul_nonneg hB₁ hr) (fun c hc J' m₀ hJc hJm z ↦ by
      rw [hT, _root_.zpow_one]
      exact (hD c hc J' m₀ hJc hJm).trans_eq (by ring)) q hlam hb hrate hsum c₀ J hA hJ ()
  rw [hT] at h
  exact h.trans_eq (by ring)

end Weighted

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **`G′ D* : X_q → Y_{q+1}` at every uniformly averaging frame family**: if `Φ` is uniformly
averaging at `(M₀, a, γ, ε₁, ϱ, C₀)` with `a, γ > 0`, then for every integer `q` there are `C ≥ 0`,
`λ₀ > 0` and `ϱ₀` such that, for every geometry separated by `ϱ₀`, field with plaquettes within
`ε ℓ⁻²` of `1` (read through `φ`), `ε ≤ ε₁`, rate `0 ≤ λ ≤ λ₀` and bond field `J` with
`‖J(y, ν)‖ ≤ A ℓ(y)^q e^{-λ D(y, c₀)}`, `‖(G′ D* J)(x)‖ ≤ C A ℓ(x)^{q+1} e^{-λ D(x, c₀)}`, `G′` the
inverse of the multiscale operator of the represented field and the kernel of `Φ`. -/
theorem IsUniformAveragingFrame.exists_norm_inv_conjTranspose_zpow_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) [Nonempty ι] (ha : 0 < a)
    (q : ℤ) :
    ∃ C lam₀ ϱ₀ : ℝ, 0 ≤ C ∧ 0 < lam₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField J l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J)) x‖ ≤
        C * A * layerScale L k Ω x ^ (q + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨Bc, δ, ϱe, hBc, hδ, HE⟩ :=
    hΦ.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell ha.le hγ (le_refl a)
  obtain ⟨ϱ₀, hϱe, hϱϱ₀, hϱ₀1, hrate, hsum⟩ :=
    exists_separation_le_of_quarter_rate (Fintype.card ι) L hδ q ϱe ϱ
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  refine ⟨Bc * (L : ℝ) ^ q.natAbs * Real.exp ((2 * (δ / 4) + δ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι), δ / 4, ϱ₀, by positivity,
    by positivity, fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hεε hU lam hlam hlamle
      c₀ J A hJ x ↦ ?_⟩
  have hD : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (J' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J' l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J' l‖ ≤ m₀) →
      ∀ x', ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J')) x'‖ ≤
        Bc * layerScale L k Ω x' * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x')) * m₀ := fun c hc J' m₀ hJc hJm x' ↦ by
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hJm (c, Classical.arbitrary ι))
    have h := HE N K k Ω hgeom hkK hM₀ ϱ₀ hϱe hϱϱ₀ hsep o ho ho' F hF U ε hε hεε hU
      (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) univ c (cellSites_nonempty hc) J'
      m₀ hm0 hJc hJm x'
    rw [extend_val_inv_submatrix_univ_mulVec (multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) (cellWeight L k Ω a))
      (torusDiffMatrix (fun l ↦ ρ (φ (U l)))) J'] at h
    exact h
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hJ (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1
      (mul_pos (zpow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x) q) (Real.exp_pos _))
  have h := Multiscale.norm_euclideanField_inv_conjTranspose_mulVec_le_of_cells hgeom hϱ₀1 hsep
    (torusDiffMatrix (fun l ↦ ρ (φ (U l)))) ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hBc hD q hlam
    (b := δ / 4) (by positivity) (hrate δ lam le_rfl hlamle) hsum c₀ J hA hJ x
  have hexp : Real.exp ((2 * lam + δ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * (δ / 4) + δ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right (cellSumBound_le hBc le_rfl (by positivity)
    (Real.exp_pos _).le hexp hS (Real.sqrt_nonneg _) hA
    (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le _)) (Real.exp_pos _).le)

/-- **The transported Hölder bound of `G′ D*` on `X_q` at every uniformly averaging frame family**
(the first entry of T. Bałaban, CMP 99 (1985), 389, (3.43), read at a bond field spread over all
cells): under the hypotheses of `IsUniformAveragingFrame.exists_norm_inv_conjTranspose_zpow_le`,
with `ε₁ > 0`, `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` and `β₀ < 1`, there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀` and
`ε₂ > 0` such that `u = G′ D* J` has
`‖T_w u(x_w) - u(x)‖ ≤ C A ℓ(x)^{q+1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` for every word `w` from `x`
of length at most `ℓ(x)` and every `0 ≤ β ≤ β₀`. Proof: the cell bound
`IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le` at the Dirichlet
set `univ` (`extend_val_inv_submatrix_univ_mulVec`), summed over the cells by
`norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (ha : 0 < a) (q : ℤ) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField J l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ ρ (φ (U l)))
            x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
        euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J)) x‖ ≤
        C * A * layerScale L k Ω x ^ (q + 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨εF, hεF, BH, δ, ϱF, hBH, hδ, HH⟩ :=
    hΦ.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le ha.le hγ hε₁ hCρ hρ (le_refl a)
      hβ₀
  obtain ⟨ϱ₀, hϱF, hϱϱ₀, hϱ₀1, hrate, hsum⟩ :=
    exists_separation_le_of_quarter_rate (Fintype.card ι) L hδ q ϱF ϱ
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  refine ⟨BH * (L : ℝ) ^ q.natAbs * Real.exp ((2 * (δ / 4) + δ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ / 4) * √(Fintype.card ι), δ / 4, ϱ₀, εF, by positivity,
    by positivity, hεF, fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hεε hU lam hlam
      hlamle c₀ J A hJ x w hw β hβ hββ₀ ↦ ?_⟩
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hr : 0 ≤ ((w.length : ℝ) / layerScale L k Ω x) ^ β :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hℓ.le) β
  have e : ∀ E m : ℝ, BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β * E * m =
      BH * layerScale L k Ω x * ((w.length : ℝ) / layerScale L k Ω x) ^ β * E * m := fun E m ↦ by
    rw [Real.div_rpow (Nat.cast_nonneg _) hℓ.le, Real.rpow_sub hℓ, Real.rpow_one]
    ring
  have hD : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (J' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ l, J' l ≠ 0 → layerCorner L k Ω l.1.1 = c) → (∀ l, ‖euclideanField J' l‖ ≤ m₀) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ ρ (φ (U l)))
            x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J'))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
        euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J')) x‖ ≤
        BH * layerScale L k Ω x * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := fun c hc J' m₀ hJc hJm ↦ by
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hJm (c, Classical.arbitrary ι))
    have h := HH N K k Ω hgeom hkK hM₀ ϱ₀ hϱF hϱϱ₀ hsep o ho ho' F hF U ε hε hεε hU
      (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) univ (subset_univ _) c
      (cellSites_nonempty hc) J' m₀ hm0 hJc hJm x w hw β hβ hββ₀
    rw [extend_val_inv_submatrix_univ_mulVec (multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) (cellWeight L k Ω a))
      (torusDiffMatrix (fun l ↦ ρ (φ (U l)))) J'] at h
    exact h.trans_eq (e _ _)
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hJ (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos hℓ q) (Real.exp_pos _))
  have h := norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells hgeom hϱ₀1 hsep
    (fun l ↦ ρ (φ (U l))) (torusDiffMatrix (fun l ↦ ρ (φ (U l))))
    ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) x w hBH hD q hlam
    (b := δ / 4) (by positivity) (hrate δ lam le_rfl hlamle) hsum c₀ J hA hJ
  have hexp : Real.exp ((2 * lam + δ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * (δ / 4) + δ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (cellSumBound_le hBH le_rfl (by positivity) (Real.exp_pos _).le hexp hS
      (Real.sqrt_nonneg _) hA (zpow_nonneg hℓ.le _)) hr) (Real.exp_pos _).le)

/-- **The transported Hölder bound of `R G′ D*` on `X_q` at every uniformly averaging frame
family**: under the hypotheses of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le`, with `C₀ ≥ 0` and
`L ≥ 2`, there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that on every torus with
`ν₀ ≤ N` the field `u = R G′ D* J` (`R` the Landau projection on the whole torus) has
`‖T_w u(x_w) - u(x)‖ ≤ C A ℓ(x)^{q+1} (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` for every word `w` from `x`
of length at most `ℓ(x)` and every `0 ≤ β ≤ β₀`. Proof: `R g = g - (1 - R) g`, `g = G′ D* J`;
the bound of `g` (`IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le`),
`g ∈ Y_{q+1}` (`IsUniformAveragingFrame.exists_norm_inv_conjTranspose_zpow_le`) and
`D (1 - R) : Y_{q+1} → X_q`
(`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`) in
`Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (q : ℤ) {β₀ : ℝ}
    (hβ₀ : β₀ < 1) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField J l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ ρ (φ (U l)))
            x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J)) y.1) ⟨z, mem_univ _⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
        euclideanField (fun z : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J)) y.1) ⟨z, mem_univ _⟩) x‖ ≤
        C * A * layerScale L k Ω x ^ (q + 1) * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨Cv, lamv, ϱv, hCv, hlamv, Hv⟩ := hΦ.exists_norm_inv_conjTranspose_zpow_le hγ ha q
  obtain ⟨Ch, lamh, ϱh, εh, hCh, hlamh, hεh, Hh⟩ :=
    hΦ.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le hγ hε₁ hCρ hρ ha q hβ₀
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (q + 1)
  obtain ⟨lam₀, hlam₀⟩ : ∃ r : ℝ, r = min (min lamv lamh) lam₇ := ⟨_, rfl⟩
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ r : ℝ, r = max (max ϱv ϱh) (max ϱ₇ (2 * L)) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ r : ℝ, r = min (min ε₁ εh) ε₇ := ⟨_, rfl⟩
  have hlam₀0 : 0 < lam₀ := by rw [hlam₀]; exact lt_min (lt_min hlamv hlamh) hlam₇
  refine ⟨Ch + C₇ * Cv * ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (1 * L))), lam₀, ϱ₀, ε₂, ν₇,
    by positivity, hlam₀0, by rw [hε₂]; exact lt_min (lt_min hε₁ hεh) hε₇,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU lam hlam hlamle c₀ J A hJ x w
      hw β hβ hββ₀ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hϱv : ϱv ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱh : ϱh ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱ₇ : ϱ₇ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱL : 2 * (L : ℝ) ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hεv : ε ≤ ε₁ := hεε.trans (by rw [hε₂]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hεh' : ε ≤ εh := hεε.trans (by rw [hε₂]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hε₇' : ε ≤ ε₇ := hεε.trans (by rw [hε₂]; exact min_le_right _ _)
  have hlv : lam ≤ lamv :=
    hlamle.trans (by rw [hlam₀]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hlh : lam ≤ lamh :=
    hlamle.trans (by rw [hlam₀]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hl₇ : lam ≤ lam₇ := hlamle.trans (by rw [hlam₀]; exact min_le_right _ _)
  have hgv := Hv N K k Ω hgeom hkK hM₀ (hsep' hϱv) o ho ho' F hF U ε hε hεv hU lam hlam hlv c₀ J A
    hJ
  have hgh := fun y (w' : List (ι × Bool)) (hw' : (w'.length : ℝ) ≤ layerScale L k Ω y) ↦
    Hh N K k Ω hgeom hkK hM₀ (hsep' hϱh) o ho ho' F hF U ε hε hεh' hU lam hlam hlh c₀ J A hJ y w'
      hw' β hβ hββ₀
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hJ (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1
      (mul_pos (zpow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x) q) (Real.exp_pos _))
  have h7 := fun z μ ↦ (H7 N K k Ω hgeom hkK hM₀ hν (hsep' hϱ₇) o ho ho' F hF U ε hε hε₇' hU lam
    hlam hl₇ c₀ _ (Cv * A) hgv z).2 μ
  have h := norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub hgeom hsep hϱL (fun l ↦ ρ (φ (U l))) _
    _ _ (euclideanField_mulVec_univ_eq_sub (multiscaleLandauProjection univ L k Ω
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
      ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          ((torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ *ᵥ J)))
    (q + 1) hlam (by positivity : 0 ≤ C₇ * (Cv * A)) (hββ₀.trans hβ₀.le) c₀ hgh h7 x w hw
  have hX : (L : ℝ) ^ (q + 1 - 1).natAbs * Real.exp (lam * (1 * L)) ≤
      (L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (1 * L)) := by
    rw [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle
      (by positivity))) (by positivity)
  exact h.trans (divergenceHolderBound_le hCh hC₇ hCv hA hX
    (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _)
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le) β)
    (Real.exp_pos _).le)

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.extend_val_inv_submatrix_univ_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_val_inv_submatrix_univ_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_mulVec_univ_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_mulVec_univ_eq_sub

/-- info:
'LatticeGauge.Multiscale.exists_separation_le_of_quarter_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_separation_le_of_quarter_rate

/-- info:
'LatticeGauge.Multiscale.cellSumBound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.cellSumBound_le

/-- info:
'LatticeGauge.Multiscale.divergenceHolderBound_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.divergenceHolderBound_le

/-- info:
'LatticeGauge.Multiscale.norm_apply_le_of_forall_bondCell_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_le_of_forall_bondCell_zpow

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_inv_conjTranspose_mulVec_sub_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_conjTranspose_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_conjTranspose_sub_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le
