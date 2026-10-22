/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen

/-!
# The coarse operators `Q' G' Q'*` and `Q' G'² Q'*`

On the torus with nested domains of blocks, `G' = (Ω₀ (Δ_U + Q'* a Q') Ω₀)⁻¹` is the multiscale
Green function with Dirichlet conditions outside `S = Ω₀` (`multiscaleOperatorOn`) and `Q'` an
averaging of the cells (`IsCellAverage`). The coarse operators live on the corners of the cells
inside `S`, with a colour (`CornerIndex`): `Q' G' Q'*` (`cornerGreen`) and `Q' G'² Q'*`
(`cornerGreenSq`), the operators of T. Bałaban, CMP 99 (1985), 389, (3.25) and Theorem 3.2.

**Scales.** Under the separation of the domains, the scales of two sites differ by at most
`L exp (log L d / (ϱ - 1))`, `d` their layer distance (`layerScale_le_mul_exp_layerDist`).

**Entries.** From the weighted decay of `G'`, the entries of `Q' G' Q'*` between the corners `c`,
`c'` are at most `(1 - s)⁻¹ e^{4 d ε} m γ⁻¹ ℓ(c)^{1 + d/2} ℓ(c')^{1 + d/2} e^{-ε d(c, c')}`
(`norm_cornerGreen_apply_le`), `m` the number of colours.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Scales of nearby sites -/

section Scales

variable {L : ℕ}

omit [NeZero n] in
/-- **Scales of sites at layer distance `d`**: under the separation of the domains with `ϱ > 1`,
`ℓ(y) ≤ L ℓ(x) exp (log L d(x, y) / (ϱ - 1))`. -/
theorem layerScale_le_mul_exp_layerDist (hL : 1 ≤ L) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (x y : ι → ZMod n) :
    layerScale L k Ω y ≤ L * layerScale L k Ω x *
      Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hcross := mul_sub_one_le_layerDist (G := 𝕋) (torus_connected) hL' hϱ.le hΩ hsep x y
  set m := Nat.dist (layer k Ω x) (layer k Ω y)
  have hjy : layer k Ω y ≤ layer k Ω x + 1 + (m - 1) := by
    simp only [m, Nat.dist]
    omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL'
  have hm : ((m - 1 : ℕ) : ℝ) * Real.log L ≤
      Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  calc layerScale L k Ω y = (L : ℝ) ^ layer k Ω y := rfl
    _ ≤ (L : ℝ) ^ (layer k Ω x + 1 + (m - 1)) := pow_le_pow_right₀ hL' hjy
    _ = L * layerScale L k Ω x * (L : ℝ) ^ (m - 1) := by
        rw [pow_add, pow_add, pow_one, layerScale]
        ring
    _ ≤ L * layerScale L k Ω x *
          Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
        refine mul_le_mul_of_nonneg_left ?_ (by
          have := layerScale_pos (k := k) (Ω := Ω) (Nat.cast_pos.1 hL0) x
          positivity)
        rw [← Real.exp_log hL0, ← Real.exp_nat_mul, Real.exp_log hL0]
        exact Real.exp_le_exp.2 hm

end Scales

/-! ### The coarse operators -/

section Coarse

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The corners of the cells in `S`, with a colour: the index set of the coarse fields. -/
abbrev CornerIndex (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (S : Finset (ι → ZMod n))
    (κ : Type*) : Type _ :=
  {b : (ι → ZMod n) × κ // layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S}

/-- The averaging `Q'` restricted to `S`: the rows of the corners in `S` and the columns of the
sites of `S`. -/
noncomputable def averageOn (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
    Matrix (CornerIndex L k Ω S κ) {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
  Q.submatrix Subtype.val Subtype.val

/-- **The coarse operator `Q' G' Q'*`** with Dirichlet conditions outside `S`. -/
noncomputable def cornerGreen (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ :=
  averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ

/-- An entry of `A G Aᴴ` is the pairing of two columns of `Aᴴ` through `G`. -/
theorem mul_mul_conjTranspose_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) (G : Matrix β β ℂ) (i j : α) :
    (A * G * Aᴴ) i j =
      star (Aᴴ *ᵥ Pi.single i 1) ⬝ᵥ (G *ᵥ (Aᴴ *ᵥ Pi.single j 1)) := by
  rw [mulVec_single_one, mulVec_single_one]
  simp only [mul_apply, dotProduct, mulVec, col_apply, Pi.star_apply, conjTranspose_apply,
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- The column of a corner is supported on its cell, with entries at most `1`. -/
theorem sum_norm_averageOn_col_sq_div_le (hgeom : IsMultiscaleGeometry L k Ω) {γ : ℝ}
    (hγ : 0 < γ) (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hent : ∀ b y, ‖Q b y‖ ≤ 1) (S : Finset (ι → ZMod n)) (i : CornerIndex L k Ω S κ) :
    ∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) ≤
      Fintype.card κ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) / γ := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  set c := i.1.1
  have hc : layerCorner L k Ω c = c := i.2.1
  set ℓ := layerScale L k Ω c
  have hℓ : 0 < ℓ := layerScale_pos hL0 c
  set h : (ι → ZMod n) × κ → ℝ := fun y ↦ if layerCorner L k Ω y.1 = c then ℓ ^ 2 / γ else 0
  have hterm : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) ≤
        h x.1 := fun x ↦ by
    rw [mulVec_single_one, col_apply, conjTranspose_apply, norm_star]
    simp only [averageOn, submatrix_apply]
    by_cases hx : Q i.1 x.1 = 0
    · rw [hx, norm_zero]
      simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      split_ifs
      · positivity
      · exact le_rfl
    · have hxc : layerCorner L k Ω x.1.1 = c := hsupp _ _ hx
      have hlay : layerScale L k Ω x.1.1 = ℓ := by
        simp only [layerScale, ℓ, ← hxc, layer_layerCorner hL0 hΩ hblock]
      simp only [h, hxc, ite_true, hlay]
      rw [div_div_eq_mul_div]
      have h1 : ‖Q i.1 x.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hent _ _)
      have : 0 < ℓ ^ 2 := by positivity
      rw [div_le_div_iff_of_pos_right hγ]
      nlinarith
  calc ∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)
      ≤ ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, h x.1 := Finset.sum_le_sum fun x _ ↦ hterm x
    _ ≤ ∑ y, h y := by
        rw [← Finset.sum_subtype (univ.filter fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S)
          (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S) (fun x ↦ by simp) h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ ↦ by simp only [h]; split_ifs <;> positivity
    _ = Fintype.card κ * ℓ ^ (Fintype.card ι + 2) / γ := by
        have hcell : (∑ x : ι → ZMod n, if layerCorner L k Ω x = c then ℓ ^ 2 / γ else 0) =
            ℓ ^ Fintype.card ι * (ℓ ^ 2 / γ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_layerCorner_eq hL0 hLn hΩ hblock hc]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [h, hcell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [pow_add]
        ring

/-- From a site of the cell of `c`, the cell of `c'` is at layer distance at least
`d(c, c') - 4 d`. -/
theorem sub_le_infLayerDist (hgeom : IsMultiscaleGeometry L k Ω) {c c' x : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (hc' : layerCorner L k Ω c' = c')
    (hx : layerCorner L k Ω x = c) (hF : (univ.filter fun z ↦ layerCorner L k Ω z = c').Nonempty) :
    layerDist 𝕋 (L : ℝ) k Ω c c' - 4 * Fintype.card ι ≤
      infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c') hF x := by
  obtain ⟨hL, -, hΩ, hblock⟩ := hgeom
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine le_inf' hF _ fun z hz ↦ ?_
  rw [mem_filter] at hz
  have h1 := layerDist_le_of_layerCorner_eq hL hΩ hblock (hc.trans hx.symm)
  have h2 := layerDist_le_of_layerCorner_eq hL hΩ hblock (hz.2.trans hc'.symm)
  have h3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 c x c'
  have h4 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x z c'
  have h5 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 x z
  linarith

/-- **The entries of `Q' G' Q'*` decay**: between the corners `c`, `c'` they are at most
`(1 - s)⁻¹ e^{4 d ε} m γ⁻¹ ℓ(c)^{1 + d/2} ℓ(c')^{1 + d/2} e^{-ε d(c, c')}`, for every averaging of
the cells with lower bound `γ`, `s = multiscaleError < 1`. -/
theorem norm_cornerGreen_apply_le (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖cornerGreen S L k Ω U Q a i j‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ) *
        Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
  set A := averageOn S L k Ω Q
  set g := Aᴴ *ᵥ Pi.single i 1
  set f := Aᴴ *ᵥ Pi.single j 1
  set F := univ.filter fun z ↦ layerCorner L k Ω z = j.1.1
  have hF : F.Nonempty := ⟨j.1.1, mem_filter.2 ⟨mem_univ _, j.2.1⟩⟩
  have hcol : ∀ (b : CornerIndex L k Ω S κ) (x : {x : (ι → ZMod n) × κ // x.1 ∈ S}),
      (Aᴴ *ᵥ Pi.single b 1) x ≠ 0 → layerCorner L k Ω x.1.1 = b.1.1 := fun b x hx ↦ by
    rw [mulVec_single_one, col_apply, conjTranspose_apply] at hx
    simp only [A, averageOn, submatrix_apply, ne_eq, star_eq_zero] at hx
    exact hQ.supp _ _ hx
  have hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F := fun x hx ↦ mem_filter.2 ⟨mem_univ _, hcol j x hx⟩
  have hg : ∀ x, g x ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF x.1.1 := fun x hx ↦
    mul_le_mul_of_nonneg_left (sub_le_infLayerDist hgeom i.2.1 j.2.1 (hcol i x hx) hF) hε
  rw [cornerGreen, mul_mul_conjTranspose_apply]
  refine (norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S hF hε hs hf
    hg).trans ?_
  have hsq : ∀ b : CornerIndex L k Ω S κ,
      Real.sqrt (∑ x, ‖(Aᴴ *ᵥ Pi.single b 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) ≤
        Real.sqrt (Fintype.card κ / γ) *
          Real.sqrt (layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2)) := fun b ↦ by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((sum_norm_averageOn_col_sq_div_le hgeom hγ hQ.supp
      hQ.norm_apply_le S b).trans (le_of_eq ?_))
    ring
  have hs1 : 0 ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ :=
    inv_nonneg.2 (by linarith)
  have hm : Real.sqrt (Fintype.card κ / γ) * Real.sqrt (Fintype.card κ / γ) =
      Fintype.card κ / γ := Real.mul_self_sqrt (by positivity)
  calc (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (-(ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι))) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)))
      ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (-(ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι))) *
        ((Real.sqrt (Fintype.card κ / γ) *
            Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))) *
          (Real.sqrt (Fintype.card κ / γ) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)))) := by
        gcongr
        · exact hsq i
        · exact hsq j
    _ = _ := by
        rw [show -(ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι)) =
          4 * Fintype.card ι * ε + -(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1) by ring,
          Real.exp_add, show ∀ p q r : ℝ, (p * q) * (p * r) = (p * p) * (q * r) from
            fun _ _ _ ↦ by ring, hm]
        ring

end Coarse

end LatticeGauge.Multiscale
