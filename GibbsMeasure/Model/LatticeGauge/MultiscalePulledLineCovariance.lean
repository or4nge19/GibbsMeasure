/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectPointwise

/-!
# The coarse kernel of the pulled form of the `1`-forms: the kernel transfer

T. Bałaban, CMP 99 (1985), 389, (3.132), p. 422, bounds the coarse kernel `(Q G Q*)⁻¹` of the
Green operator `G` of the `1`-forms. For the pulled form `T_π` of a Ward identity with a defect
`𝒲`, the effective form on the range of `Q*` is `(Q T_π⁻¹ Q*)⁻¹ = (Q T⁻¹ Q*)⁻¹ + Hᴴ 𝒲 N 𝒲ᴴ H`
(`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect`). This file transfers the decay of
the columns `𝒲ᴴ H e_c` (site fields) to the entries of the correction.

* `sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le`: the two-centre site sum
  `∑_z ℓ(z)^p e^{-λ D(z, a)} e^{-λ D(z, a')} ≤ e^{2 d λ} L^{|p + d|} κ_{λ/2} ℓ(a)^{p + d}
  e^{-(λ/2) D(a, a')}` on a separated multiscale geometry.
* `norm_conjTranspose_mul_mul_apply_le_of_columns`: the entries of `Yᴴ M Y` from the decay of the
  columns `Y e_c` and `M Y e_c` at the sites `a_c` (the pairing, per-site Cauchy–Schwarz and the
  two-centre sum).
* `norm_conjTranspose_mul_mul_apply_le_of_eq_add`: the same for `Yᴴ N Y`, `(R - Θ) N = R`, from the
  a priori bound of the solutions of `u = s + Θ u` (`R N Y e_c` is one; no bound on `N` is used).
* `IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`: the
  columns `𝒲ᴴ H m g` at every uniformly averaging frame family of the adjoint representation, a
  class of rows and a Hermitian part in the sup form (the density kernel `H m` read by `𝒲ᴴ`);
  `exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_contourFrame_const_univ`: its
  joint witness.
* `gaugeDefect_sub_eq_submatrix_mulVec`: the defect `Θ` of the solution operator, written through
  the subtypes of the sites and of the bonds of the torus, is the matrix
  `Pᴴ (Δ P) - (Δ P)ᴴ G̃ (Δ P)` reindexed to the sites;
  `gaugeDefect_conjTranspose_eq_submatrix_mulVec`: the same for `𝒲ᴴ = R G′⁻¹ (Δ D)ᴴ` and `(Δ P)ᴴ`;
  `Matrix.constrainedMinimizer_submatrix_equiv_left`,
  `Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv`: `H` and `(1 - H Q) G` under a
  reindexing of the ambient indices; `multiscaleOneFormOperator_add_submatrix_eq`: the operator of
  the class of rows at the Hermitian part `Δ - ½ Cᴴ C` is `Δ + D R Dᴴ + Qᴴ W Q` on the torus.
* `norm_mul_mul_coarseCorrection_apply_le_of_gaugeDefect`: the entries of the correction
  `Hᴴ (Δ P) N (Δ P)ᴴ H` from the a priori bound of the solution operator and the decay of the
  columns, both in the functional form of the class theorems, at one geometry.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section TwoCentres

/-- **The two-centre site sum with a scale weight** (the counting of T. Bałaban, CMP 96 (1984),
223, Lemma 2.1, (2.61), at two centres): on a multiscale geometry separated at `ϱ > 1`, for every
integer `p`, a rate `λ > 0` with `|p + d| θ ≤ λ / 2`, `θ = log L / (ϱ - 1)`, the counting
condition at `λ / 2`, and every two sites `a`, `a'`,
`∑_z ℓ(z)^p e^{-λ D(z, a)} e^{-λ D(z, a')} ≤ e^{2 d λ} L^{|p + d|} κ_{λ/2} ℓ(a)^{p + d}
e^{-(λ/2) D(a, a')}`, `κ = layerSumConst`, `d = |ι|`, uniformly in the volume, the depth and the
domains. Proof: each site is replaced by its cell corner (`exp_layerDist_layerCorner_le_mul`, the
factor `e^{2 d λ}`), the sites of a cell are counted by its volume `ℓ^d`
(`sum_div_layerScale_pow_eq_sum_corners`), the scale of a corner is compared with `ℓ(a)`
(`layerScale_zpow_le_mul_exp_layerDist`, paid by half the rate at `a`), and the corners are
summed against the two decays (`Finset.sum_exp_neg_mul_exp_neg_le_sub`,
`sum_exp_neg_layerDist_corner_le`). -/
theorem sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (p : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hθ : ((p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1)) (a a' : ι → ZMod n) :
    ∑ z, layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a)) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a')) ≤
      Real.exp (2 * Fintype.card ι * lam) * (L : ℝ) ^ (p + Fintype.card ι).natAbs *
        layerSumConst (Fintype.card ι) L (lam / 2) * layerScale L k Ω a ^ (p + Fintype.card ι) *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω a a')) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : 1 ≤ L := hgeom.one_le
  obtain ⟨f, hf⟩ : ∃ f : (ι → ZMod n) → ℝ, ∀ c, f c =
      layerScale L k Ω c ^ (p + Fintype.card ι) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c a)) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c a')) := ⟨_, fun _ ↦ rfl⟩
  have hcorner : ∀ z, layerScale L k Ω z ^ p *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a)) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a')) ≤
      Real.exp (2 * Fintype.card ι * lam) *
        (f (layerCorner L k Ω z) / layerScale L k Ω z ^ Fintype.card ι) := by
    intro z
    have hz := layerScale_pos (k := k) (Ω := Ω) hL1 z
    have hfz : f (layerCorner L k Ω z) / layerScale L k Ω z ^ Fintype.card ι =
        layerScale L k Ω z ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) a)) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) a')) := by
      rw [hf, layerScale_layerCorner hgeom, zpow_add₀ hz.ne', zpow_natCast,
        div_eq_iff (pow_pos hz _).ne']
      ring
    have e1 : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a)) ≤
        Real.exp (lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) a)) := by
      have h := (exp_layerDist_layerCorner_le_mul hgeom (-lam) a z).2
      simpa only [neg_mul, abs_neg, abs_of_pos hlam] using h
    have e2 : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a')) ≤
        Real.exp (lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) a')) := by
      have h := (exp_layerDist_layerCorner_le_mul hgeom (-lam) a' z).2
      simpa only [neg_mul, abs_neg, abs_of_pos hlam] using h
    have hp : 0 ≤ layerScale L k Ω z ^ p := (zpow_pos hz p).le
    have h2 : Real.exp (2 * Fintype.card ι * lam) =
        Real.exp (lam * Fintype.card ι) * Real.exp (lam * Fintype.card ι) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfz]
    calc _ ≤ layerScale L k Ω z ^ p *
          (Real.exp (lam * Fintype.card ι) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) a))) *
          (Real.exp (lam * Fintype.card ι) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) a'))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 hp) e2 (Real.exp_pos _).le
            (mul_nonneg hp (by positivity))
      _ = _ := by
          rw [h2]
          ring
  have hsum1 : ∑ z, layerScale L k Ω z ^ p *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a)) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z a')) ≤
      Real.exp (2 * Fintype.card ι * lam) *
        ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), f c := by
    rw [← sum_div_layerScale_pow_eq_sum_corners hgeom f, mul_sum]
    exact sum_le_sum fun z _ ↦ hcorner z
  have hterm : ∀ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), f c ≤
      (L : ℝ) ^ (p + Fintype.card ι).natAbs * layerScale L k Ω a ^ (p + Fintype.card ι) *
        (Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω a' c)) *
          Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω c a))) := by
    intro c _
    have h1 := layerScale_zpow_le_mul_exp_layerDist hgeom hϱ hsep (p + Fintype.card ι) a c
    have hθ' : ((p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) *
        layerDist 𝕋 (L : ℝ) k Ω c a ≤ lam / 2 * layerDist 𝕋 (L : ℝ) k Ω c a :=
      mul_le_mul_of_nonneg_right hθ (layerDist_nonneg hL0 c a)
    have hE : Real.exp (((p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) *
          layerDist 𝕋 (L : ℝ) k Ω a c) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c a)) ≤
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω c a)) := by
      rw [← Real.exp_add, Real.exp_le_exp, layerDist_comm hL0 a c]
      linarith only [hθ']
    have hnn : 0 ≤ (L : ℝ) ^ (p + Fintype.card ι).natAbs *
        layerScale L k Ω a ^ (p + Fintype.card ι) :=
      mul_nonneg (pow_nonneg hL0 _) (zpow_pos (layerScale_pos hL1 a) _).le
    calc f c = layerScale L k Ω c ^ (p + Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c a)) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω a' c)) := by
          rw [hf, layerDist_comm hL0 c a']
      _ ≤ (L : ℝ) ^ (p + Fintype.card ι).natAbs * layerScale L k Ω a ^ (p + Fintype.card ι) *
          Real.exp (((p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) *
            layerDist 𝕋 (L : ℝ) k Ω a c) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c a)) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω a' c)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (L : ℝ) ^ (p + Fintype.card ι).natAbs * layerScale L k Ω a ^ (p + Fintype.card ι) *
          (Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω a' c)) *
            (Real.exp (((p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) *
              layerDist 𝕋 (L : ℝ) k Ω a c) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c a)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le) hnn
  have hK : ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
      Real.exp (-((lam - lam / 2) * layerDist 𝕋 (L : ℝ) k Ω a' c)) ≤
        layerSumConst (Fintype.card ι) L (lam / 2) :=
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hlam) (by linarith only [hlam])
      hcond a'
  have hD := Finset.sum_exp_neg_mul_exp_neg_le_sub
    (univ.filter (fun c ↦ layerCorner L k Ω c = c)) (D := layerDist 𝕋 (L : ℝ) k Ω)
    (fun x y z ↦ layerDist_triangle torus_connected hL0 x y z) (half_pos hlam).le a' a hK
  have hnn : 0 ≤ (L : ℝ) ^ (p + Fintype.card ι).natAbs *
      layerScale L k Ω a ^ (p + Fintype.card ι) :=
    mul_nonneg (pow_nonneg hL0 _) (zpow_pos (layerScale_pos hL1 a) _).le
  calc _ ≤ Real.exp (2 * Fintype.card ι * lam) *
        ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), f c := hsum1
    _ ≤ Real.exp (2 * Fintype.card ι * lam) *
        ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          (L : ℝ) ^ (p + Fintype.card ι).natAbs * layerScale L k Ω a ^ (p + Fintype.card ι) *
            (Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω a' c)) *
              Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω c a))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (Real.exp_pos _).le
    _ = Real.exp (2 * Fintype.card ι * lam) *
        ((L : ℝ) ^ (p + Fintype.card ι).natAbs * layerScale L k Ω a ^ (p + Fintype.card ι) *
          ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω a' c)) *
              Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω c a))) := by
        rw [← mul_sum]
    _ ≤ Real.exp (2 * Fintype.card ι * lam) *
        ((L : ℝ) ^ (p + Fintype.card ι).natAbs * layerScale L k Ω a ^ (p + Fintype.card ι) *
          (layerSumConst (Fintype.card ι) L (lam / 2) *
            Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω a' a)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hnn) (Real.exp_pos _).le
    _ = _ := by
        rw [layerDist_comm hL0 a' a]
        ring

end TwoCentres

section Entries

/-- **The entries of `Yᴴ M Y` from the decay of the columns** (the pairing of the kernel transfer
for the correction `Hᴴ 𝒲 N 𝒲ᴴ H` of the coarse kernel of T. Bałaban, CMP 99 (1985), 389, (3.132),
at one geometry): on a multiscale geometry separated at `ϱ > 1`, for a matrix `Y` from a coarse
index `C` to the colour fields on the sites and a matrix `M` on those fields, if every column has
`‖(Y e_c)(z)‖ ≤ B_c ℓ(z)^p e^{-λ D(z, a_c)}` and `‖(M Y e_c)(z)‖ ≤ B'_c ℓ(z)^p e^{-λ D(z, a_c)}` at
every site `z` (colour-vector norms; `a_c` any site attached to `c`), with `|2p + d| θ ≤ λ / 2`,
`θ = log L / (ϱ - 1)`, and the counting condition at `λ / 2`, then
`‖(Yᴴ M Y)(c, c')‖ ≤ B_c B'_{c'} e^{2 d λ} L^{|2p + d|} κ_{λ/2} ℓ(a_c)^{2p + d}
e^{-(λ/2) D(a_c, a_{c'})}`. No sign is assumed on `B`, `B'` (it follows from the column bounds).
Proof: the entry is the pairing `⟨Y e_c, M Y e_{c'}⟩` (`mul_mul_conjTranspose_apply`), bounded
site by site (`norm_star_dotProduct_le_sum_norm_euclideanField`) and summed by
`sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le` at the exponent `2p`. -/
theorem norm_conjTranspose_mul_mul_apply_le_of_columns {C κ : Type*} [Fintype C] [DecidableEq C]
    [Fintype κ] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (p : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hθ : ((2 * p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1))
    (Y : Matrix ((ι → ZMod n) × κ) C ℂ) (M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (anc : C → ι → ZMod n) (B B' : C → ℝ)
    (hY : ∀ c z, ‖euclideanField (Y *ᵥ Pi.single c 1) z‖ ≤
      B c * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c))))
    (hMY : ∀ c z, ‖euclideanField (M *ᵥ (Y *ᵥ Pi.single c 1)) z‖ ≤
      B' c * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c))))
    (c c' : C) :
    ‖(Yᴴ * M * Y) c c'‖ ≤ B c * B' c' *
      (Real.exp (2 * Fintype.card ι * lam) * (L : ℝ) ^ (2 * p + Fintype.card ι).natAbs *
        layerSumConst (Fintype.card ι) L (lam / 2) *
        layerScale L k Ω (anc c) ^ (2 * p + Fintype.card ι) *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (anc c) (anc c')))) := by
  have hpos : ∀ (c₀ : C) (z : ι → ZMod n), 0 < layerScale L k Ω z ^ p *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c₀))) := fun c₀ z ↦
    mul_pos (zpow_pos (layerScale_pos hgeom.one_le z) p) (Real.exp_pos _)
  have hBc : 0 ≤ B c := by
    have h := (norm_nonneg _).trans (hY c 0)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (hpos c 0)
  have hBc' : 0 ≤ B' c' := by
    have h := (norm_nonneg _).trans (hMY c' 0)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (hpos c' 0)
  have hent : (Yᴴ * M * Y) c c' =
      star (Y *ᵥ Pi.single c 1) ⬝ᵥ (M *ᵥ (Y *ᵥ Pi.single c' 1)) := by
    have h := mul_mul_conjTranspose_apply Yᴴ M c c'
    rwa [conjTranspose_conjTranspose] at h
  have hterm : ∀ z, ‖euclideanField (Y *ᵥ Pi.single c 1) z‖ *
      ‖euclideanField (M *ᵥ (Y *ᵥ Pi.single c' 1)) z‖ ≤
      B c * B' c' * (layerScale L k Ω z ^ (2 * p) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c))) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c')))) := by
    intro z
    have h1 := hY c z
    have h2 := hMY c' z
    have hz := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
    have h2p : layerScale L k Ω z ^ (2 * p) =
        layerScale L k Ω z ^ p * layerScale L k Ω z ^ p := by
      rw [two_mul, zpow_add₀ hz.ne']
    calc _ ≤ (B c * layerScale L k Ω z ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c)))) *
          (B' c' * layerScale L k Ω z ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c')))) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by
          rw [h2p]
          ring
  have hS := sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le hgeom hϱ hsep (2 * p) hlam
    hθ hcond (anc c) (anc c')
  rw [hent]
  calc _ ≤ ∑ z, ‖euclideanField (Y *ᵥ Pi.single c 1) z‖ *
        ‖euclideanField (M *ᵥ (Y *ᵥ Pi.single c' 1)) z‖ :=
        norm_star_dotProduct_le_sum_norm_euclideanField _ _
    _ ≤ ∑ z, B c * B' c' * (layerScale L k Ω z ^ (2 * p) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c))) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c')))) :=
        sum_le_sum fun z _ ↦ hterm z
    _ = B c * B' c' * ∑ z, layerScale L k Ω z ^ (2 * p) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c))) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c'))) := by
        rw [← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (mul_nonneg hBc hBc')

/-- **The entries of `Yᴴ N Y` for the solution operator of a contraction on the range of a
projection** (the kernel transfer for the correction `Hᴴ 𝒲 N 𝒲ᴴ H` of the coarse kernel of
T. Bałaban, CMP 99 (1985), 389, (3.132), at one geometry): let `Rᴴ = R`, `Θ R = Θ`,
`(R - Θ) N = R`, let the columns of `Y` lie in the range of `R` (`R Y = Y`) with
`‖(Y e_c)(z)‖ ≤ B_c ℓ(z)^p e^{-λ D(z, a_c)}`, and let every solution of `u = s + Θ u` obey the a
priori bound `‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-λ D(z, c₀)}` whenever `‖s(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`
(every `A` and centre `c₀`). Then, with `|2p + d| θ ≤ λ / 2`, `θ = log L / (ϱ - 1)`, and the
counting condition at `λ / 2`, `‖(Yᴴ N Y)(c, c')‖ ≤ 2 B_c B_{c'} e^{2 d λ} L^{|2p + d|} κ_{λ/2}
ℓ(a_c)^{2p + d} e^{-(λ/2) D(a_c, a_{c'})}`. No bound on `N` itself is used: `R N Y e_c` solves
`u = Y e_c + Θ u`, and `Yᴴ N Y = Yᴴ (R N) Y`. Proof:
`norm_conjTranspose_mul_mul_apply_le_of_columns` at `M = R N`, `B' = 2 B`. -/
theorem norm_conjTranspose_mul_mul_apply_le_of_eq_add {C κ : Type*} [Fintype C] [DecidableEq C]
    [Fintype κ] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (p : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hθ : ((2 * p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1))
    (Y : Matrix ((ι → ZMod n) × κ) C ℂ)
    (R Θ N : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (hR : Rᴴ = R) (hRY : R * Y = Y)
    (hΘ : Θ * R = Θ) (hN : (R - Θ) * N = R) (anc : C → ι → ZMod n) (B : C → ℝ)
    (hY : ∀ c z, ‖euclideanField (Y *ᵥ Pi.single c 1) z‖ ≤
      B c * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c))))
    (hapr : ∀ (u s : (ι → ZMod n) × κ → ℂ) (A : ℝ) (c₀ : ι → ZMod n), u = s + Θ *ᵥ u →
      (∀ z, ‖euclideanField s z‖ ≤
        A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀))) →
      ∀ z, ‖euclideanField u z‖ ≤
        2 * A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)))
    (c c' : C) :
    ‖(Yᴴ * N * Y) c c'‖ ≤ B c * (2 * B c') *
      (Real.exp (2 * Fintype.card ι * lam) * (L : ℝ) ^ (2 * p + Fintype.card ι).natAbs *
        layerSumConst (Fintype.card ι) L (lam / 2) *
        layerScale L k Ω (anc c) ^ (2 * p + Fintype.card ι) *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (anc c) (anc c')))) := by
  have hYR : Yᴴ * R = Yᴴ :=
    calc Yᴴ * R = Yᴴ * Rᴴ := by rw [hR]
      _ = (R * Y)ᴴ := (conjTranspose_mul R Y).symm
      _ = Yᴴ := by rw [hRY]
  have heq : Yᴴ * N * Y = Yᴴ * (R * N) * Y := by
    rw [← Matrix.mul_assoc Yᴴ R N, hYR]
  have hMY : ∀ c₁ z, ‖euclideanField ((R * N) *ᵥ (Y *ᵥ Pi.single c₁ 1)) z‖ ≤
      2 * B c₁ * layerScale L k Ω z ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c₁))) := by
    intro c₁
    have hRv : R *ᵥ (Y *ᵥ Pi.single c₁ 1) = Y *ᵥ Pi.single c₁ 1 := by
      rw [mulVec_mulVec, hRY]
    have h1 : R *ᵥ (N *ᵥ (Y *ᵥ Pi.single c₁ 1)) - Θ *ᵥ (N *ᵥ (Y *ᵥ Pi.single c₁ 1)) =
        Y *ᵥ Pi.single c₁ 1 := by
      rw [← sub_mulVec, mulVec_mulVec, hN, hRv]
    have h2 : Θ *ᵥ ((R * N) *ᵥ (Y *ᵥ Pi.single c₁ 1)) =
        Θ *ᵥ (N *ᵥ (Y *ᵥ Pi.single c₁ 1)) := by
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, hΘ]
    have hfix : (R * N) *ᵥ (Y *ᵥ Pi.single c₁ 1) =
        Y *ᵥ Pi.single c₁ 1 + Θ *ᵥ ((R * N) *ᵥ (Y *ᵥ Pi.single c₁ 1)) := by
      rw [h2, ← mulVec_mulVec]
      exact sub_eq_iff_eq_add.1 h1
    exact hapr _ _ (B c₁) (anc c₁) hfix (hY c₁)
  rw [heq]
  exact norm_conjTranspose_mul_mul_apply_le_of_columns hgeom hϱ hsep p hlam hθ hcond Y (R * N) anc
    B (fun c₁ ↦ 2 * B c₁) hY hMY c c'

end Entries

section Bridge

/-- **The functional form of the defect `Θ` of the solution operator is the matrix
`Pᴴ (Δ P) - (Δ P)ᴴ G̃ (Δ P)`, `P = D G′⁻¹ R`, read on the sites** (the identification of the two
forms of `Θ` used for the coarse covariance of the pulled form of T. Bałaban, CMP 99 (1985), 389,
pp. 418–420, on the whole torus): for a Hermitian `R` on the colour fields of the sites of the
torus, a Hermitian `G′` and `Δ`, the covariant differences `D` and any `G̃` on the `1`-form
coordinates of the torus, the map
`u ↦ R G′⁻¹ (Δ D)ᴴ D G′⁻¹ R u - R G′⁻¹ (Δ D)ᴴ G̃ (Δ D) G′⁻¹ R u`, written through the subtypes of
the sites and of the bonds of `univ`, is the matrix `Pᴴ (Δ P) - (Δ P)ᴴ G̃ (Δ P)` with
`P = D_univ (G′_univ)⁻¹ R` (`D_univ`, `G′_univ` the restrictions to the sites of `univ`),
reindexed to the sites. Proof: each reading through the subtypes is a reindexing by an
equivalence (`Matrix.submatrix_mulVec_equiv`), `(G′_univ)⁻¹` is the restriction of `G′⁻¹`
(`Matrix.inv_submatrix_equiv`), and the products are compared after `Rᴴ = R`, `G′⁻¹ᴴ = G′⁻¹`,
`Δᴴ = Δ`. -/
theorem gaugeDefect_sub_eq_submatrix_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Rl Gon : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (hR : Rlᴴ = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs) (hDs : Ds = D.submatrix id Subtype.val)
    (hGon : Gon = G'.submatrix Subtype.val Subtype.val) (hP : P = Ds * Gon⁻¹ * Rl)
    (u : (ι → ZMod n) × κ → ℂ) :
    (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) =
      (Pᴴ * (Hs * P) - (Hs * P)ᴴ *
          Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
            (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) * (Hs * P)).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ u := by
  have hb : Function.Bijective (Subtype.val : {x : (ι → ZMod n) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ) :=
    (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).bijective
  have hinv : Gon⁻¹ = G'⁻¹.submatrix Subtype.val Subtype.val := by
    rw [hGon]
    exact inv_submatrix_equiv G' (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hPe : P = (D * G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)).submatrix id Subtype.val := by
    rw [hP, hDs, hinv, submatrix_mul _ _ id Subtype.val Subtype.val hb,
      submatrix_mul _ _ id Subtype.val Subtype.val hb]
    rfl
  have hRle : (Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩))ᴴ =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) := by
    rw [conjTranspose_submatrix, hR]
  have hGi : (G'⁻¹)ᴴ = G'⁻¹ := by
    rw [conjTranspose_nonsing_inv, hG]
  have hc1 : ∀ v : (ι → ZMod n) × κ → ℂ,
      (fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ v y.1) ⟨q, mem_univ _⟩) =
        Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ v := fun v ↦
    (submatrix_mulVec_equiv Rl v (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm).symm
  have hc2 : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      (fun l' : ((ι → ZMod n) × ι) × κ ↦
        (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v j.1) ⟨l', Or.inl (mem_univ _)⟩) =
        Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
          (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) *ᵥ v := fun v ↦
    (submatrix_mulVec_equiv Gt v (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm).symm
  have key : ∀ X₀ : (ι → ZMod n) × κ → ℂ,
      (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ X₀)))) y.1) ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ X₀)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ
          (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ X₀)))) -
        Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ
          (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
            (Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
              (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) *ᵥ
                ((Hs * D) *ᵥ (G'⁻¹ *ᵥ X₀))))) := by
    intro X₀
    funext w
    exact congrArg₂ (· - ·) (congrFun (hc1 (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ X₀))))) w)
      (congrFun ((hc1 (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun l' : ((ι → ZMod n) × ι) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ X₀)) j.1) ⟨l', Or.inl (mem_univ _)⟩))).trans
        (congrArg (fun Z ↦ Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ Z)))
          (hc2 ((Hs * D) *ᵥ (G'⁻¹ *ᵥ X₀))))) w)
  have hΘ : (Pᴴ * (Hs * P) - (Hs * P)ᴴ *
        Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
          (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) * (Hs * P)).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *
        (G'⁻¹ * ((Hs * D)ᴴ * (D * (G'⁻¹ * Rl.submatrix
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩))))) -
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *
        (G'⁻¹ * ((Hs * D)ᴴ *
          (Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
            (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) *
            (Hs * D * (G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
              (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)))))) := by
    rw [hPe]
    refine Eq.trans (b := (D * G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩))ᴴ *
        (Hs * (D * G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩))) -
      (Hs * (D * G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)))ᴴ *
        Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
          (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) *
        (Hs * (D * G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)))) ?_ ?_
    · ext i j
      rfl
    · simp only [conjTranspose_mul, hRle, hGi, hH, Matrix.mul_assoc]
  rw [hc1 u]
  refine (key _).trans ?_
  rw [hΘ, sub_mulVec]
  simp only [mulVec_mulVec]

/-- **The constrained minimiser of a reindexed operator with reindexed constraints**:
`H(G.submatrix e e, Q.submatrix id e) = H(G, Q).submatrix e id`, `H = G Qᴴ (Q G Qᴴ)⁻¹`, for an
equivalence `e` of the ambient indices (the constraint indices are kept;
`Matrix.constrainedMinimizer_submatrix_equiv` reindexes those). -/
theorem _root_.Matrix.constrainedMinimizer_submatrix_equiv_left {m m' c R : Type*} [Fintype m]
    [Fintype m'] [Fintype c] [DecidableEq c] [CommRing R] [StarRing R] (G : Matrix m m R)
    (Q : Matrix c m R) (e : m' ≃ m) :
    constrainedMinimizer (G.submatrix e e) (Q.submatrix id e) =
      (constrainedMinimizer G Q).submatrix e id := by
  unfold constrainedMinimizer
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id]
  rfl

/-- **The constrained Green operator of a reindexed operator with reindexed constraints**:
`(1 - H' Q') A' = ((1 - H Q) A).submatrix e e` for `A' = A.submatrix e e`,
`Q' = Q.submatrix id e`, `H' = H(A', Q')`, `H = H(A, Q)` (the operator `G̃ = (1 - H Q) G` of
T. Bałaban, CMP 99 (1985), 389, (3.143), at `A = G`), for an equivalence `e` of the ambient
indices. -/
theorem _root_.Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv {m m' c R : Type*}
    [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m'] [Fintype c] [DecidableEq c]
    [CommRing R] [StarRing R] (A : Matrix m m R) (Q : Matrix c m R) (e : m' ≃ m) :
    (1 - constrainedMinimizer (A.submatrix e e) (Q.submatrix id e) * Q.submatrix id e) *
        A.submatrix e e =
      ((1 - constrainedMinimizer A Q * Q) * A).submatrix e e := by
  rw [Matrix.constrainedMinimizer_submatrix_equiv_left]
  have h1 : (constrainedMinimizer A Q).submatrix e id * Q.submatrix id e =
      (constrainedMinimizer A Q * Q).submatrix e e := rfl
  have h2 : (1 : Matrix m' m' R) - (constrainedMinimizer A Q * Q).submatrix e e =
      (1 - constrainedMinimizer A Q * Q).submatrix e e := by
    rw [← submatrix_one_equiv (α := R) e]
    rfl
  rw [h1, h2, submatrix_mul_equiv]

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The operator of the class of rows at the Hermitian part `Δ - ½ Cᴴ C`**: on the `1`-form
coordinates of the torus, `S (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) S + S (Δ - ½ Cᴴ C) S` is
`S (Δ + D R Dᴴ + Qᴴ W Q) S` (`S` the restriction to `BondOn univ`): with the Hermitian part
`E = Δ - ½ Cᴴ C` (at the Hessian `Δ`, the matrix `hessianCurlDefect`, T. Bałaban, CMP 99 (1985),
389, (3.10)) the operator of the class is the print's `Δ_a` of (3.111) with the averages `Q`. -/
theorem multiscaleOneFormOperator_add_submatrix_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) (Hs : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    multiscaleOneFormOperator univ L k Ω U Q' Q a +
        (Hs - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val =
      (Hs + (torusDiffMatrix U).submatrix id Subtype.val *
          multiscaleLandauProjection univ L k Ω U Q' a *
          ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
        Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
        Subtype.val Subtype.val := by
  ext i j
  simp only [multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply,
    Matrix.submatrix_apply]
  abel

/-- **The functional form of the adjoint defect `𝒲ᴴ = R G′⁻¹ (Δ D)ᴴ` is the matrix `(Δ P)ᴴ`, read
on the sites** (the identification of the two forms of the columns `𝒲ᴴ H e_c` used for the coarse
covariance of the pulled form of T. Bałaban, CMP 99 (1985), 389, pp. 418–420, on the whole
torus): with `R`, `G′`, `Δ`, `D`, `P = D_univ (G′_univ)⁻¹ R` as in
`gaugeDefect_sub_eq_submatrix_mulVec`, `w ↦ (R G′⁻¹ (Δ D)ᴴ v)(w)` read through the subtype of the
sites of `univ` is `(Δ P)ᴴ v` reindexed to the sites. -/
theorem gaugeDefect_conjTranspose_eq_submatrix_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Rl Gon : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (hR : Rlᴴ = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs) (hDs : Ds = D.submatrix id Subtype.val)
    (hGon : Gon = G'.submatrix Subtype.val Subtype.val) (hP : P = Ds * Gon⁻¹ * Rl)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ v)) y.1) ⟨w, mem_univ _⟩) =
      (Hs * P)ᴴ.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id *ᵥ v := by
  have hb : Function.Bijective (Subtype.val : {x : (ι → ZMod n) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ) :=
    (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).bijective
  have hinv : Gon⁻¹ = G'⁻¹.submatrix Subtype.val Subtype.val := by
    rw [hGon]
    exact inv_submatrix_equiv G' (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hPe : P = (D * G'⁻¹ * Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)).submatrix id Subtype.val := by
    rw [hP, hDs, hinv, submatrix_mul _ _ id Subtype.val Subtype.val hb,
      submatrix_mul _ _ id Subtype.val Subtype.val hb]
    rfl
  have hRle : (Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩))ᴴ =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) := by
    rw [conjTranspose_submatrix, hR]
  have hGi : (G'⁻¹)ᴴ = G'⁻¹ := by
    rw [conjTranspose_nonsing_inv, hG]
  have hc1 : (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ v)) y.1) ⟨w, mem_univ _⟩) =
        Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ v)) :=
    (submatrix_mulVec_equiv Rl (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ v))
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm).symm
  have hW : (Hs * P)ᴴ.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) * (G'⁻¹ * (Hs * D)ᴴ) := by
    rw [hPe]
    refine Eq.trans (b := (Hs * (D * G'⁻¹ * Rl.submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)))ᴴ) ?_ ?_
    · ext i j
      rfl
    · simp only [conjTranspose_mul, hRle, hGi, hH, Matrix.mul_assoc]
  rw [hc1, hW]
  simp only [mulVec_mulVec]

/-- **The entries of the correction `Hᴴ (Δ P) N (Δ P)ᴴ H` of the coarse kernel from the a priori
bound of the solution operator and the decay of the columns** (the kernel transfer (7.1)–(7.3) for
the correction of the coarse kernel of the pulled form, T. Bałaban, CMP 99 (1985), 389, (3.132), at
one geometry, on the whole torus): with `R`, `G′`, `Δ`, `D`, `P = D_univ (G′_univ)⁻¹ R` as in
`gaugeDefect_sub_eq_submatrix_mulVec` and `R² = R`, a `G̃` read on the bonds of the torus as
`(1 - H Q) T⁻¹`, `H = H(T⁻¹, Q)`, a kernel `H_m` read on the bonds as `H diag(m)`, and `N` with
`(R - Θ) N = R`, `Θ = Pᴴ (Δ P) - (Δ P)ᴴ (1 - H Q) T⁻¹ (Δ P)`: if every solution of `u = s + Θ u`
(functional form) obeys `‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-λ D(z, c₀)}` whenever
`‖s(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`, and every column `𝒲ᴴ H_m e_c` (functional form) obeys
`‖(𝒲ᴴ H_m e_c)(z)‖ ≤ B_c ℓ(z)^p e^{-λ D(z, a_c)}`, then, with `|2p + d| θ ≤ λ / 2`,
`θ = log L / (ϱ - 1)`, and the counting condition at `λ / 2`,
`|m_c| |m_{c'}| ‖(Hᴴ (Δ P) N (Δ P)ᴴ H)(c, c')‖ ≤ 2 B_c B_{c'} e^{2 d λ} L^{|2p + d|} κ_{λ/2}
ℓ(a_c)^{2p + d} e^{-(λ/2) D(a_c, a_{c'})}`. Proof: `gaugeDefect_sub_eq_submatrix_mulVec` and
`gaugeDefect_conjTranspose_eq_submatrix_mulVec` read the two functional bounds as bounds for the
matrices `Θ` and `Y = (Δ P)ᴴ H diag(m)` reindexed to the sites;
`norm_conjTranspose_mul_mul_apply_le_of_eq_add` at `R`, `Θ`, `N` reindexed (`R Y = Y` from
`R² = R`, `Θ R = Θ` from `P R = P`); the middle index of `Yᴴ N Y` is reindexed back and the
diagonal is read off. -/
theorem norm_mul_mul_coarseCorrection_apply_le_of_gaugeDefect {κ C : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype C] [DecidableEq C] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (p : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hθ : ((2 * p + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1))
    (Rl Gon N₁ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Qb : Matrix C (((ι → ZMod n) × ι) × κ) ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (Hm : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) C ℂ) (m : C → ℝ)
    (hR : Rlᴴ = Rl) (hRR : Rl * Rl = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (hGt : Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
        (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)
    (hHm : Hm.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id =
      constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))
    (hN : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
      (Hs * P))) * N₁ = Rl)
    (anc : C → ι → ZMod n) (B : C → ℝ)
    (hapr : ∀ c₀ : ι → ZMod n, ∀ (u s : (ι → ZMod n) × κ → ℂ) (A : ℝ),
      u = s + (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤
        A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ z, ‖euclideanField u z‖ ≤
        2 * A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)))
    (hcol : ∀ (c₁ : C) (z : ι → ZMod n), ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun b' ↦
        (Hm *ᵥ Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
      B c₁ * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c₁))))
    (c c' : C) :
    |m c| * |m c'| * ‖((constrainedMinimizer T⁻¹ Qb)ᴴ * (Hs * P) * N₁ * (Hs * P)ᴴ *
        constrainedMinimizer T⁻¹ Qb) c c'‖ ≤ B c * (2 * B c') *
      (Real.exp (2 * Fintype.card ι * lam) * (L : ℝ) ^ (2 * p + Fintype.card ι).natAbs *
        layerSumConst (Fintype.card ι) L (lam / 2) *
        layerScale L k Ω (anc c) ^ (2 * p + Fintype.card ι) *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (anc c) (anc c')))) := by
  have hbe : Function.Bijective (fun w : (ι → ZMod n) × κ ↦
      (⟨w, mem_univ _⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))})) :=
    (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm.bijective
  have hapr' : ∀ (u s : (ι → ZMod n) × κ → ℂ) (A : ℝ) (c₀ : ι → ZMod n),
      u = s + (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
        (Hs * P)).submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ u →
      (∀ z, ‖euclideanField s z‖ ≤
        A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀))) →
      ∀ z, ‖euclideanField u z‖ ≤
        2 * A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
    intro u s A c₀ hu hs
    have h := gaugeDefect_sub_eq_submatrix_mulVec Rl Gon G' Hs D Ds P Gt hR hG hH hDs hGon hP u
    rw [hGt] at h
    exact hapr c₀ u s A (hu.trans (congrArg (s + ·) h.symm)) hs
  have hY : ∀ (c₁ : C) (z : ι → ZMod n), ‖euclideanField (((Hs * P)ᴴ *
      (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id *ᵥ Pi.single c₁ 1) z‖ ≤
      B c₁ * layerScale L k Ω z ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z (anc c₁))) := by
    intro c₁ z
    have h5 := gaugeDefect_conjTranspose_eq_submatrix_mulVec Rl Gon G' Hs D Ds P hR hG hH hDs hGon
      hP (fun b' ↦ (Hm *ᵥ Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)
    have hv : (fun b' : ((ι → ZMod n) × ι) × κ ↦ (Hm *ᵥ Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩) =
        Hm.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id *ᵥ
          Pi.single c₁ 1 := rfl
    have hYe : ((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb *
        diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id *ᵥ Pi.single c₁ 1 =
        (Hs * P)ᴴ.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id *ᵥ
          ((constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ
            Pi.single c₁ 1) :=
      (mulVec_mulVec (Pi.single c₁ 1)
        ((Hs * P)ᴴ.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id)
        (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).symm
    rw [hYe, ← hHm, ← hv, ← h5]
    exact hcol c₁ z
  have hRP : Rl * (Hs * P)ᴴ = (Hs * P)ᴴ := by
    rw [hP]
    simp only [conjTranspose_mul, hR, ← Matrix.mul_assoc, hRR]
  have hPR : P * Rl = P := by
    rw [hP, Matrix.mul_assoc (Ds * Gon⁻¹) Rl Rl, hRR]
  have hR' : (Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩))ᴴ =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) := by
    rw [conjTranspose_submatrix, hR]
  have hRY : Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) * ((Hs * P)ᴴ *
        (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id =
      ((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id := by
    rw [← submatrix_mul _ _ _ _ _ hbe, ← Matrix.mul_assoc Rl, hRP]
  have hΘR : (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
      (Hs * P)).submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) =
      (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
        (Hs * P)).submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) := by
    rw [← submatrix_mul _ _ _ _ _ hbe, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hPR]
  have hN' : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
        (Hs * P))).submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *
      N₁.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) =
      Rl.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) := by
    rw [← submatrix_mul _ _ _ _ _ hbe, hN]
  have key := norm_conjTranspose_mul_mul_apply_le_of_eq_add hgeom hϱ hsep p hlam hθ hcond
    (((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id) _ _ _ hR' hRY hΘR hN' anc B hY hapr' c c'
  have hmat : (((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb *
      diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id)ᴴ *
      N₁.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *
      ((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id =
      diagonal (star fun c ↦ ((m c : ℝ) : ℂ)) *
        ((constrainedMinimizer T⁻¹ Qb)ᴴ * (Hs * P) * N₁ * (Hs * P)ᴴ *
          constrainedMinimizer T⁻¹ Qb) * diagonal (fun c ↦ ((m c : ℝ) : ℂ)) := by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ id _ _ hbe, ← submatrix_mul _ _ id _ id hbe,
      submatrix_id_id]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      Matrix.mul_assoc]
  have hent : ((((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb *
      diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id)ᴴ *
      N₁.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *
      ((Hs * P)ᴴ * (constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))).submatrix
        (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id) c c' =
      star ((m c : ℝ) : ℂ) * ((constrainedMinimizer T⁻¹ Qb)ᴴ * (Hs * P) * N₁ * (Hs * P)ᴴ *
        constrainedMinimizer T⁻¹ Qb) c c' * ((m c' : ℝ) : ℂ) := by
    rw [hmat]
    simp only [mul_diagonal, diagonal_mul, Pi.star_apply]
  rw [hent, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc |m c| * |m c'| * ‖((constrainedMinimizer T⁻¹ Qb)ᴴ * (Hs * P) * N₁ * (Hs * P)ᴴ *
        constrainedMinimizer T⁻¹ Qb) c c'‖ =
      |m c| * ‖((constrainedMinimizer T⁻¹ Qb)ᴴ * (Hs * P) * N₁ * (Hs * P)ᴴ *
        constrainedMinimizer T⁻¹ Qb) c c'‖ * |m c'| := by ring
    _ ≤ _ := key

end Bridge

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-! ### The columns of the correction at every frame of the class -/

section ClassColumns

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The columns of the adjoint gauge defect on the density kernel of the constrained minimiser,
at every uniformly averaging frame family of the adjoint representation, a class of rows and a
Hermitian part in the sup form** (REDUCTION, to the hypotheses of
`IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows` and of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le` and to `r / 32 ≤ λ_W`, of
the column bound read by the kernel transfer for the correction `Hᴴ 𝒲 N 𝒲ᴴ H` of the coarse kernel
of T. Bałaban, CMP 99 (1985), 389, (3.132); AGAINST THE PRINT, FIRST: the torus in the place of the
domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; the plaquettes only): for every `g` living on one
coarse bond `u` and every site `z`,
`‖(𝒲ᴴ H m g)(z)‖ ≤ C_W ε_J K_H e^{(r/4) d} m_u^{-d} ‖g‖ ℓ(z)⁻¹ e^{-(r/32) D(z, a_u)}`,
`𝒲ᴴ = R G′ (H D)ᴴ`, where `K_H` and `r / 4` are the constant and the rate of the value bound of
the density kernel `H m` of the first theorem (`r = min (μ/8) (t_C/2)`), `C_W` and `λ_W` the
constant and the largest rate of `𝒲ᴴ : X_0 → Y_{-1}` of the second, `m_u = L^{j(u)}` and `a_u` the
anchor of `u`. VALUE norms only. Proof: the value bound of `H m g`, its corner replaced by the site
(`Multiscale.exp_layerDist_layerCorner_le_mul`, the factor `e^{(r/4) d}`) and its rate lowered to
`r / 32`, read by the bound of `𝒲ᴴ` at `q = 0`. -/
theorem IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖) [Nonempty ι]
    (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ,
    ∃ K₀' c_g' c_K' lam' lamK' ϱK' εK' : ℝ, ∃ CW lamW ϱW εW : ℝ, ∃ νW : ℕ,
    0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < K₀' ∧ 0 ≤ c_g' ∧ 0 ≤ c_K' ∧
    0 < lam' ∧ 0 < lamK' ∧ 1 < ϱK' ∧ 0 < εK' ∧ 0 ≤ CW ∧ 0 < lamW ∧ 0 < εW ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → ϱK' ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      ε ≤ εK' →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      4 * ν ≤ lam' → 4 * ν ≤ lamK' →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ q₂ → 0 ≤ KQ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀')⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ cC y₀ a₀ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 2 / 2 * (ϱ - 1) →
      νW ≤ N → ϱW ≤ ϱ → ε ≤ εW →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) / 32 ≤ lamW →
      let T := multiscaleOneFormOperator univ L k Ω
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let rH : ℝ := min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2)
      let KH : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * (((R : ℝ) + 1) * L + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (rH / 2))
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    fun b' ↦ ((constrainedMinimizer T⁻¹
                      (Q.submatrix id (Subtype.val :
                        BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                      diagonal (fun r :
                        LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                      ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        CW * εJ * (KH * Real.exp (rH / 4 * Fintype.card ι) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) *
          layerScale L k Ω z ^ (-1 : ℤ) *
          Real.exp (-(rH / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam', hlamK', hϱK', hεK',
    H1⟩ := hΦ.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨CW, lamW, ϱW, εW, νW, hCW, hlamW, hεW, H2⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha 0
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    CW, lamW, ϱW, εW, νW, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK, hεK, hK₀', hcg', hcK', hlam',
    hlamK', hϱK', hεK', hCW, hlamW, hεW,
    fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε
      hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b E e
      he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂
      hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH hνW hϱW hεW' εJ hεJ hJ
      hrW ↦ ?_⟩
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1) (by linarith)
  have hr0 : 0 ≤ min (μ / 8) (min (ν' / 2) (Real.exp 1 * ν' / (4 * cC * (y₀ ^ 2 * a₀))) / 2) :=
    le_trans (mul_nonneg (by norm_num) hθ0) hθH
  have hsepW : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱW * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱW (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have h1 := (H1 N K k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ h12 hϱ' hϱA hϱA₂ hϱA₃ hsep F hF U ε
    hε hεε hεε' hU R hR σ hσ hcond ν hν hνl hνK hθ hνl' hνK' hcondν Q q₂ KQ hq₂ hKQ hB1 hB2a hB2b
    E e he hH hE1 hβe hβe' t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁
    δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' cC y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH).2
  intro T F₀ rH KH u g hg z
  have hrH0 : 0 ≤ rH := hr0
  have hcorner : ∀ x a₁ : ι → ZMod (towerSize L N K),
      Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) a₁)) ≤
        Real.exp (rH / 4 * Fintype.card ι) *
          Real.exp (-(rH / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x a₁)) := by
    intro x a₁
    have hc₁ := (exp_layerDist_layerCorner_le_mul hgeom (-(rH / 4)) a₁ x).1
    have hc₂ : Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) a₁)) ≤
        Real.exp (rH / 4 * Fintype.card ι) *
          Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x a₁)) := by
      simpa only [neg_mul, abs_neg, abs_of_nonneg (div_nonneg hrH0 (by norm_num : (0 : ℝ) ≤ 4))]
        using hc₁
    have hD0 : 0 ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x a₁ :=
      layerDist_nonneg (Nat.cast_nonneg L) x a₁
    refine hc₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hrH0]) hD0)
  have hA : ∀ l : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (fun b' ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id (Subtype.val :
            BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) l‖ ≤
        KH * Real.exp (rH / 4 * Fintype.card ι) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2) *
          layerScale L k Ω l.1 ^ (0 : ℤ) *
          Real.exp (-(rH / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
    intro l
    have hv : ‖euclideanField (fun b' ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id (Subtype.val :
            BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) l‖ ≤
        KH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω l.1)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := (h1 u g hg l.1 l.2).1
    have hc₃ := hcorner l.1 (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))
    have hv' := hv.trans_eq (show _ = KH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        √(∑ r, ‖g r‖ ^ 2) *
          Real.exp (-(rH / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω l.1)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) by ring)
    have hK0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv') (Real.exp_pos _)
    rw [zpow_zero, mul_one]
    exact (hv'.trans (mul_le_mul_of_nonneg_left hc₃ hK0)).trans_eq (by ring)
  have h2 := H2 N K k Ω hgeom hkK hM' hνW hsepW o ho ho' F hF U ε hε hεW' hU εJ hεJ hJ (rH / 32)
    (div_nonneg hrH0 (by norm_num)) hrW _ _ _ hA z
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at h2
  exact h2

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le`,
jointly**: at the contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, `ε = 0`; current `0`: every `ε_J ≥ 0` is admissible), the line-sum rows at
`R = d + 1`, `q₂ = 0`, `K_Q = 1`, `E = 0`, `e = 0`, `δ₁ = δ₂ = 0`, `σ = ν`, `ν' = t/2`,
`μ = min t (min (δ/8) (256 λ_W))` (so that `r / 32 ≤ μ / 256 ≤ λ_W` for
`r = min (μ/8) (t_C/2)`) and a separation `ϱ` above every threshold (among them `ϱ_W`,
`1 + 32 d log L / μ`, `1 + (|1 - d/2| + 1) log L / (t_C/2)` and `1 + 8 (d + 1) log L / r`), all
the hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the
conclusion is stated: `‖(𝒲ᴴ H m g)(z)‖ ≤ C_W ε_J K m_u^{-d} ‖g‖ ℓ(z)⁻¹ e^{-r₀ D(z, a_u)}` for every
`g` living on one coarse bond `u`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `q₂`, `e`, `ε`, `ε_J`, `t`, `μ` and `r`, the rate
condition `r / 32 ≤ λ_W`, the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι),
      o.Nodup → (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      let T := multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x
            (selfAdjoint.adjointColour b τ hτ hb)))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val
      ∃ CW KW r₀ : ℝ, 0 ≤ CW ∧ 0 < r₀ ∧ ∀ εJ : ℝ, 0 ≤ εJ →
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k (fun _ ↦ univ))
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k (fun _ ↦ univ) × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ z : ι → ZMod (towerSize L N k),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                    (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                    ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                    fun b' ↦ ((constrainedMinimizer T⁻¹
                      (Matrix.submatrix (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))
                        id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _)) *
                      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
                          (fun _ ↦ univ) × κ ↦
                          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                      ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
        CW * εJ * (KW * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) *
          layerScale L k (fun _ ↦ univ) z ^ (-1 : ℤ) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z
            (if layer k (fun _ ↦ univ) u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N k))))) := by
  by_contra hne₀
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    CW, lamW, ϱW, εW, νW, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK, hK₀', -, hcK', hlam', hlamK',
    -, hεK', hCW, hlamW, hεW, H⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b hτ hτs hb proj hproj hγ hε₀
      hC hCρ hρ hL ha
  apply hne₀
  refine ⟨max ν₀ νW, fun N _ hN₀₁ h12N k o ho ho' F hF ↦ ?_⟩
  intro T
  by_contra hne
  have hN : ν₀ ≤ N := (le_max_left _ _).trans hN₀₁
  have hNW : νW ≤ N := (le_max_right _ _).trans hN₀₁
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4 : 4 ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) h12N
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min (min lam lam') (min lamK lamK') :=
    lt_min (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨ν, hν, hνl₀, hνK₀, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1'
    (lt_min hlam hlam') (lt_min hlamK hlamK')
    (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK')) le_rfl
  have hνl : 4 * ν ≤ lam := hνl₀.trans (min_le_left _ _)
  have hνl' : 4 * ν ≤ lam' := hνl₀.trans (min_le_right _ _)
  have hνK : 4 * ν ≤ lamK := hνK₀.trans (min_le_left _ _)
  have hνK' : 4 * ν ≤ lamK' := hνK₀.trans (min_le_right _ _)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hK4' : (0 : ℝ) < (4 * K₀')⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  obtain ⟨m₁', hm₁'⟩ : ∃ m₁' : ℝ, m₁' = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K' * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hm₁0' : 0 ≤ m₁' := by
    rw [hm₁']
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  have hC1' : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) (min ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) ((4 * K₀')⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν))
      (lt_min (div_pos hK4 (by positivity)) (div_pos hK4' (by positivity)))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htB' : t ≤ (4 * K₀')⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁' + (4 * K₀')⁻¹))) := by
    rw [ht_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have he₀' : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀')⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4'.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  have hbud' := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀' ht.le (ht1.trans (by norm_num)) hC1' htB'
  rw [hc₁, hm₁] at hbud
  rw [hc₁, hm₁'] at hbud'
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (256 * lamW)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (lt_min (by positivity) (by positivity))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ ≤ 256 * lamW := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith only [hδ]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = min (μ / 8) (tC / 2) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀_def]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱW (max ϱK (max ϱK' (max (1 + 16 * Fintype.card ι *
      Real.log L /
      min (min lam lam') (min lamK lamK')) (max (1 + 32 * Fintype.card ι * Real.log L / μ)
        (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
          (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
            (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
              (max (4 * Fintype.card ι * (L : ℝ))
                (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
                  (max (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2))
                    (1 + 8 * (Fintype.card ι + 1) * Real.log L / r₀))))))))))) := ⟨_, rfl⟩
  have hall : ϱW ≤ ϱ ∧ ϱK ≤ ϱ ∧ ϱK' ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / min (min lam lam') (min lamK lamK') ≤ ϱ ∧
      1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ ∧
      1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ ∧
      2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
      2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ ∧ 4 * Fintype.card ι * (L : ℝ) ≤ ϱ ∧
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
      1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ ∧
      1 + 8 * (Fintype.card ι + 1) * Real.log L / r₀ ≤ ϱ := by
    rw [hϱ_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨hϱWϱ, hϱK1, hϱK3, hϱ₂, hϱμ32, hϱμ, hϱR, hϱ5, hϱA₂, hϱA₃, hϱθ, hϱr⟩ := hall
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱ5]
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min (min lam lam') (min lamK lamK') :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith only [hϱ₂1]) (by linarith only [hϱ₂])).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith only [hϱ₂]) (by positivity))
  have hdl : 0 ≤ Fintype.card ι * Real.log L / μ :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) hμ.le
  have hϱμ16 : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    have e16 : 16 * (Fintype.card ι : ℝ) * Real.log L / μ =
        16 * (Fintype.card ι * Real.log L / μ) := by ring
    have e32 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ =
        32 * (Fintype.card ι * Real.log L / μ) := by ring
    rw [e16]
    rw [e32] at hϱμ32
    linarith only [hϱμ32, hdl]
  have hcond8 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have h1 : 32 * (Fintype.card ι : ℝ) * Real.log L / μ ≤ ϱ - 1 := by linarith only [hϱμ32]
    have h2 : 32 * (Fintype.card ι : ℝ) * Real.log L ≤ (ϱ - 1) * μ := (div_le_iff₀ hμ).1 h1
    linarith only [h2]
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ16
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hϱ1 : 0 < ϱ - 1 := by linarith only [hϱ₂, hϱ₂1]
  have hθC : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ tC / 2 := by
    have hs : 0 < tC / 2 := half_pos htCpos
    have h1 : (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L ≤ tC / 2 * (ϱ - 1) := by
      have h2 := (div_le_iff₀ hs).1 (show (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L /
        (tC / 2) ≤ ϱ - 1 by linarith only [hϱθ])
      linarith only [h2]
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlog.le).trans h1
  have hr8 : 8 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * r₀ :=
    (div_le_iff₀ hr₀).1 (by linarith only [hϱr])
  have hdlog : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog.le
  have hθH : 8 * (Real.log L / (ϱ - 1)) ≤ r₀ := by
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    linarith only [hr8, hdlog]
  have hcondH : 2 * Fintype.card ι * Real.log L ≤ r₀ / 2 / 2 * (ϱ - 1) := by
    linarith only [hr8, hlog]
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC hr₀_def
  rw [hr₀_def] at hθH hcondH
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ εJ : ℝ, 0 ≤ εJ → ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        εJ / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun εJ hεJ l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg hεJ (pow_nonneg (layerScale_pos hL1 _).le 3)
  have hrl : min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 ≤ lamW := by
    have h := min_le_left (μ / 8)
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
    linarith only [h, hμl]
  have hr32 : 0 < min (μ / 8) (min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) / 2)
      / 32 := by
    rw [← hr₀_def]
    exact div_pos hr₀ (by norm_num)
  exact hne ⟨CW, _, _, hCW, hr32, fun εJ hεJ u g hg z ↦ H N k k (fun _ ↦ univ) o hgeom le_rfl
    (Nat.zero_le _) h4L hN ho ho' ϱ hϱK1 hn hϱK3 hϱA
    hϱA₂ hϱA₃ hsep F hF 1 0 le_rfl hεK.le hεK'.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1) hϱR ν hν hcondν
    ν hν hνl hνK hθ hνl' hνK' hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    le_rfl zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) (by simpa using hK4'.le) t ht.le ht1 htν hbud hbud' μ hμ hμt
    (by linarith only [hμ8]) (by linarith only [hμt, htν]) hθμ hcondμ (by norm_num) hcond8 δ₁ δ₂
    hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith only []) hcond' c y₀ a₀ hc hy₀ ha₀ hθC hθH hcondH
    hNW hϱWϱ hεW.le εJ hεJ (hJ εJ hεJ) hrl u g hg z⟩


end ClassColumns

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le

/-- info:
'LatticeGauge.Multiscale.norm_conjTranspose_mul_mul_apply_le_of_columns'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_conjTranspose_mul_mul_apply_le_of_columns

/-- info:
'LatticeGauge.Multiscale.norm_conjTranspose_mul_mul_apply_le_of_eq_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_conjTranspose_mul_mul_apply_le_of_eq_add

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le

/-- info:
'LatticeGauge.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.gaugeDefect_sub_eq_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.gaugeDefect_sub_eq_submatrix_mulVec

/-- info:
'Matrix.constrainedMinimizer_submatrix_equiv_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.constrainedMinimizer_submatrix_equiv_left

/-- info:
'Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_add_submatrix_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOneFormOperator_add_submatrix_eq

/-- info:
'LatticeGauge.Multiscale.gaugeDefect_conjTranspose_eq_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.gaugeDefect_conjTranspose_eq_submatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_mul_mul_coarseCorrection_apply_le_of_gaugeDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_mul_mul_coarseCorrection_apply_le_of_gaugeDefect
