/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellOperator
public import GibbsMeasure.Model.ChamberDirac.CubePoincare
public import GibbsMeasure.Model.ChamberDirac.Gauge
public import GibbsMeasure.Model.ChamberDirac.Bloch
public import GibbsMeasure.Model.ChamberDirac.BlockedDecay
public import GibbsMeasure.Model.ChamberDirac.BlockedSupBound

/-!
# The uniform inverse of the unit-cell operator

[TP1] §4, proof of Proposition 4.2, the uniform inverse `C_iv`: at a real quasi-momentum the
unit-cell operator `𝒯(p) = N 𝒟 + μ + b Π(p)` (`AffineSignedPerm.cellOperator`) is invertible with
`‖𝒯(p)⁻¹‖ ≤ C_iv`, `C_iv` depending only on the spin matrices, the weights, `ρ`, `b₋` and `b₊`,
not on the number `N` of fine sites per side, the momentum or the mass `μ ≥ 0`.

[TP1]'s proof decomposes the cell into the fine Bloch modes, with the block projection kernel
`u(p_j) u(p_{j'}) P`. Here the same bound comes from the chamber Poincaré inequality, which is the
statement that the cell mean controls the zero mode:

* **Gauge covariance of the chamber energy** (`chamberEnergyOn_mul_gaugeLinkField`):
  `(g⁻¹ f, 𝓛_{u · dg} g⁻¹ f)_E = (f, 𝓛_u f)_E`.
* **The cell Poincaré inequality** (`sum_norm_sub_blockMean_cellPhase_sq_le`): on the fine torus
  `(ℤ/N)^(n+1)` with the constant link field `e^{i p/N}`, the gauge `e^{-i p · x/N}` makes the link
  field trivial on the bonds of the box (`gaugeLinkField_cellGauge_box`), so the chamber Poincaré
  inequality on the cube of side `N`
  (`sum_norm_sub_mean_sq_le_mul_sq_mul_chamberEnergyOn_photonCube`) gives
  `‖f - Π(p) f‖² ≤ C_P N² (f, 𝓛 f)`.
* With the coercivity `c_b (f, 𝓛 f) ≤ ‖𝒟 f‖²` on the torus
  (`exists_pos_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq`), `‖f - Π f‖ ≤ K ‖N 𝒟 f‖`,
  and with `Re ⟨f, 𝒯 f⟩ ≥ μ ‖f‖² + b ‖Π f‖²` this gives `‖f‖ ≤ C_iv ‖𝒯 f‖`
  (`exists_cellOperator_inverse_bound`, through the real inequality
  `le_mul_of_cellInverse_pieces`), hence `𝒯(p)` is invertible with `‖𝒯(p)⁻¹‖ ≤ C_iv`
  (`exists_isUnit_cellOperator_and_l2_opNorm_inv_le`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, proof of Proposition 4.2 (the uniform inverse `C_iv`).
* FBM1: *Chamber fermion locality and local integration*, §2.3, Proposition 2.4.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell

namespace AffineSignedPerm

variable {n : ℕ}

/-! ### Gauge covariance of the chamber energy -/

section Gauge

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s]
  [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The chamber energy is gauge covariant**: for a gauge transformation `g` of the photon
sites, `(g⁻¹ f, 𝓛_{u · dg} g⁻¹ f)_E = (f, 𝓛_u f)_E`. -/
theorem chamberEnergyOn_mul_gaugeLinkField (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (w : Fin (n + 2) → ℝ) (E : Finset X)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergyOn p (u * gaugeLinkField p g) w E (fun a ↦ ((g a.1.1)⁻¹ : Circle) * f a) =
      chamberEnergyOn p u w E f := by
  rw [chamberEnergyOn, chamberEnergyOn]
  congr 1
  · refine sum_congr rfl fun k _ ↦ sum_congr rfl fun α _ ↦ ?_
    simp only [clusterEnergy]
    refine sum_congr rfl fun i _ ↦ congrArg _ (sum_congr rfl fun h _ ↦ ?_)
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  · congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    obtain ⟨x, α⟩ := a
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, bondTransport_mulVec_apply,
      bondPhase_mul_gaugeLinkField]
    have h : ((g x.1)⁻¹ : Circle) * f (x, α) -
        (((g x.1)⁻¹ * bondPhase p u x (Fin.last (n + 1)) *
          g (chamberNeighbor p x (Fin.last (n + 1))).1 : Circle) : ℂ) *
          (((g (chamberNeighbor p x (Fin.last (n + 1))).1)⁻¹ : Circle) *
            f (chamberNeighbor p x (Fin.last (n + 1)), α)) =
        ((g x.1)⁻¹ : Circle) * (f (x, α) - bondPhase p u x (Fin.last (n + 1)) *
          f (chamberNeighbor p x (Fin.last (n + 1)), α)) := by
      simp only [Circle.coe_mul, Circle.coe_inv]
      have hg : (g (chamberNeighbor p x (Fin.last (n + 1))).1 : ℂ) ≠ 0 :=
        Circle.coe_ne_zero _
      field_simp
    rw [h, norm_mul, Circle.norm_coe, one_mul]

end Gauge

/-! ### The cell Poincaré inequality -/

section CellPoincare

variable {N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

omit [NeZero N] in
/-- The **box of the fine torus**: the cube of side `N` at `0` is `x ↦ (x_μ mod N)`. -/
theorem photonCubeSite_zero_cell (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1)
    (x : Fin (n + 1) → Fin N) : photonCubeSite pN 0 N x = fun μ ↦ ((x μ : ℕ) : ZMod N) := by
  rw [photonCubeSite, zero_add, apply_eq_intCast_of_single hp]
  funext μ
  simp

omit [NeZero N] in
theorem injective_photonCubeSite_cell (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) :
    Injective (photonCubeSite pN 0 N) := by
  intro x y h
  rw [photonCubeSite_zero_cell hp, photonCubeSite_zero_cell hp] at h
  funext μ
  have h' := congrArg (fun z ↦ (z μ).val) h
  simp only [ZMod.val_natCast_of_lt (x μ).2, ZMod.val_natCast_of_lt (y μ).2] at h'
  exact Fin.ext h'

/-- **The cube of side `N` is the whole fine torus.** -/
theorem photonCube_cell (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) :
    photonCube pN 0 N = univ := by
  refine eq_univ_of_forall fun k ↦ mem_image.2 ⟨fun μ ↦ ⟨(k μ).val, ZMod.val_lt (k μ)⟩,
    mem_univ _, ?_⟩
  rw [photonCubeSite_zero_cell hp]
  funext μ
  simp

/-- The **cell gauge** `e^{-i p · x / N}`, `x` the box coordinates: it makes the constant link
field `e^{i p / N}` trivial on the bonds of the box (`gaugeLinkField_cellGauge_box`). -/
def cellGauge (N : ℕ) (p : Fin (n + 1) → ℝ) : (Fin (n + 1) → ZMod N) → Circle :=
  fun k ↦ Circle.exp (-((∑ μ, p μ * ((k μ).val : ℝ)) / N))

omit [DecidableEq s] [Fintype s] [NeZero N] in
theorem gaugeLinkField_cellGauge_box (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1)
    (p : Fin (n + 1) → ℝ) (x : Fin (n + 1) → Fin N) (μ : Fin (n + 1)) (hx : (x μ : ℕ) + 1 < N) :
    ((constantLink (fun ν ↦ p ν / N) * gaugeLinkField pN (cellGauge N p) :
      CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
      (linkEquiv (photonCubeSite pN 0 N x, μ))) = 1 := by
  rw [Pi.mul_apply, constantLink_linkEquiv, gaugeLinkField_linkEquiv, hp,
    photonCubeSite_zero_cell hp]
  have hval : ∀ ν, ((((fun ν ↦ ((x ν : ℕ) : ZMod N)) + Pi.single μ 1 :
      Fin (n + 1) → ZMod N) ν).val : ℝ) = (x ν : ℕ) + if ν = μ then 1 else 0 := fun ν ↦ by
    by_cases hν : ν = μ
    · subst hν
      rw [Pi.add_apply, Pi.single_eq_same, ite_eq_left rfl, ← Nat.cast_one (R := ZMod N),
        ← Nat.cast_add, ZMod.val_natCast_of_lt hx]
      push_cast
      ring
    · rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, ite_eq_right hν, add_zero,
        ZMod.val_natCast_of_lt (x ν).2]
  have h0 : ∀ ν, ((((fun ν ↦ ((x ν : ℕ) : ZMod N)) : Fin (n + 1) → ZMod N) ν).val : ℝ) =
      (x ν : ℕ) := fun ν ↦ by
    simp [ZMod.val_natCast_of_lt (x ν).2]
  have hsum : ∑ ν, p ν * ((((fun ν ↦ ((x ν : ℕ) : ZMod N)) + Pi.single μ 1 :
      Fin (n + 1) → ZMod N) ν).val : ℝ) = ∑ ν, p ν * ((x ν : ℕ) : ℝ) + p μ := by
    simp only [hval, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true]
  have hsum0 : ∑ ν, p ν * ((((fun ν ↦ ((x ν : ℕ) : ZMod N)) : Fin (n + 1) → ZMod N) ν).val :
      ℝ) = ∑ ν, p ν * ((x ν : ℕ) : ℝ) := by
    simp only [h0]
  simp only [cellGauge]
  rw [← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_zero]
  congr 1
  rw [hsum, hsum0]
  ring

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem coe_cellPhaseCircle_eq_inv_cellGauge (p : Fin (n + 1) → ℝ)
    (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) :
    cellPhaseCircle N p v = (cellGauge N p v.1)⁻¹ := by
  rw [cellPhaseCircle, cellGauge, ← Circle.exp_neg, neg_neg]

/-- **The cell mean in the cell gauge**: `(Π f)(k, g, α) = e^{-i p·k/N} ⟨e^{i p·x/N} f⟩(α)`, the
mean over the cell and the chamber labels of the gauge transformed field. -/
theorem blockMean_cellPhase_mulVec (p : Fin (n + 1) → ℝ)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (blockMean (s := s) (fun _ ↦ ()) (cellPhaseCircle N p) *ᵥ f) a =
      (cellGauge N p a.1.1 : ℂ) * ((Fintype.card (Fin (n + 1) → ZMod N) : ℂ)⁻¹ *
        ∑ k', clusterMean (fun b ↦ ((cellGauge N p b.1.1)⁻¹ : Circle) * f b) (k', a.2)) := by
  simp only [mulVec, dotProduct, blockMean_apply, true_and, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [clusterMean, coe_cellPhaseCircle_eq_inv_cellGauge, Circle.coe_inv_eq_conj,
    Complex.conj_conj, mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun h _ ↦ ?_
  rw [filter_true_of_mem fun _ _ ↦ trivial, card_univ, Fintype.card_prod, Nat.cast_mul, mul_inv]
  ring

/-- **The cell Poincaré inequality** ([TP1] proof of Prop. 4.2, the zero mode): on the fine torus
`(ℤ/N)^(n+1)` with the constant link field `e^{i p/N}`, the cell mean `Π(p)` with the phases
`e^{i p · x/N}` has `‖f - Π(p) f‖² ≤ C_P N² (f, 𝓛 f)`, `C_P = 1/(8 c_*) + 1/λ_int`. -/
theorem sum_norm_sub_blockMean_cellPhase_sq_le {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 < w i)
    (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) (p : Fin (n + 1) → ℝ)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ a, ‖f a - (blockMean (s := s) (fun _ ↦ ()) (cellPhaseCircle N p) *ᵥ f) a‖ ^ 2 ≤
      (1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
        (internalGap w)⁻¹) * N ^ 2 * chamberEnergy pN (constantLink fun ν ↦ p ν / N) w f := by
  set u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle :=
    constantLink fun ν ↦ p ν / N
  set g := cellGauge N p
  set f' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ :=
    fun a ↦ ((g a.1.1)⁻¹ : Circle) * f a
  have h := sum_norm_sub_mean_sq_le_mul_sq_mul_chamberEnergyOn_photonCube pN hw0
    (u * gaugeLinkField pN g) 0 (injective_photonCubeSite_cell hp)
    (gaugeLinkField_cellGauge_box hp p) f'
  rw [photonCube_cell hp, chamberEnergyOn_mul_gaugeLinkField] at h
  have hE : chamberEnergyOn pN u w univ f ≤ chamberEnergy pN u w f := by
    have h1 := sum_chamberEnergyOn_fiber_le pN u (hw0 _).le (fun _ : Fin (n + 1) → ZMod N ↦ ())
      f
    have h2 : (univ.image fun _ : Fin (n + 1) → ZMod N ↦ ()) = {()} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_image.2 ⟨0, mem_univ _, rfl⟩, fun _ _ ↦ rfl⟩
    rw [h2, sum_singleton, filter_true_of_mem (fun _ _ ↦ rfl)] at h1
    exact h1
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  have hC : 0 ≤ (1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
      (internalGap w)⁻¹) * (N : ℝ) ^ 2 := by
    have := lt_min (hw0 (Fin.last (n + 1))) hlam
    positivity
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left hE hC))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, card_univ]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun h' _ ↦ sum_congr rfl fun α _ ↦ ?_
  rw [blockMean_cellPhase_mulVec]
  have hg : f' ((k, h'), α) - ((Fintype.card (Fin (n + 1) → ZMod N) : ℂ))⁻¹ *
      ∑ k', clusterMean f' (k', α) = ((g k)⁻¹ : Circle) * (f ((k, h'), α) - (g k : ℂ) *
        ((Fintype.card (Fin (n + 1) → ZMod N) : ℂ)⁻¹ * ∑ k', clusterMean f' (k', α))) := by
    simp only [f', Circle.coe_inv]
    have hg0 : (g k : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp
  rw [hg, norm_mul, Circle.norm_coe, one_mul]

end CellPoincare

/-! ### The uniform inverse -/

/-- **The inverse estimate from its pieces**: for `x, t, y, q, d ≥ 0` with `x² = y² + q²` (the
cell mean and its complement), `μ x² + b y² ≤ x t` (the real part), `q ≤ K₁ d` (Poincaré and
coercivity), `d ≤ t + μ x + b y` (the Dirac part) and `0 < b₋ ≤ b ≤ b₊`, `μ ≥ 0`:
`x ≤ (4 K₁ + 4 (1 + K₁ b₊)² / b₋) t`. -/
theorem le_mul_of_cellInverse_pieces {x t y q d K₁ μ b bl bu : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hy : 0 ≤ y) (hq : 0 ≤ q) (hK₁ : 0 ≤ K₁) (hμ : 0 ≤ μ) (hbl : 0 < bl) (hb : bl ≤ b)
    (hbu : b ≤ bu) (h1 : x ^ 2 = y ^ 2 + q ^ 2) (h2 : μ * x ^ 2 + b * y ^ 2 ≤ x * t)
    (h3 : q ≤ K₁ * d) (h4 : d ≤ t + μ * x + b * y) :
    x ≤ (4 * K₁ + 4 * (1 + K₁ * bu) ^ 2 / bl) * t := by
  have hb0 : 0 < b := hbl.trans_le hb
  have hy2 : bl * y ^ 2 ≤ x * t := by nlinarith [sq_nonneg y]
  have hμx : μ * x ≤ t := by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact ht
    · have : μ * x ^ 2 ≤ x * t := by nlinarith [sq_nonneg y]
      nlinarith
  have hxyq : x ≤ y + q := by nlinarith [sq_nonneg (y + q - x)]
  have hd : d ≤ 2 * t + bu * y := by nlinarith
  have hbu : 0 < bu := by linarith
  set α := 1 + K₁ * bu with hα
  have hα0 : 0 ≤ α := by positivity
  have hxα : x ≤ α * y + 2 * K₁ * t := by nlinarith [mul_le_mul_of_nonneg_left hd hK₁]
  have hC0 : 0 ≤ 4 * α ^ 2 / bl := by positivity
  by_cases hcase : x ≤ 4 * K₁ * t
  · nlinarith [mul_nonneg hC0 ht]
  · rw [not_le] at hcase
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hcase
    have h5 : x / 2 ≤ α * y := by nlinarith
    have h6 : x ^ 2 / 4 ≤ α ^ 2 * (x * t / bl) := by
      have : y ^ 2 ≤ x * t / bl := by rw [le_div_iff₀ hbl]; linarith
      nlinarith [mul_le_mul h5 h5 (by positivity) (by positivity), sq_nonneg α]
    have h7 : x ≤ 4 * α ^ 2 / bl * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbl]
      have : x * (x * bl) ≤ x * (4 * α ^ 2 * t) := by
        have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4 * bl)
        field_simp at this
        nlinarith
      nlinarith
    nlinarith [mul_nonneg hK₁ ht]

section Inverse

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **[TP1] proof of Prop. 4.2, the uniform inverse `C_iv`**: for a Hermitian Clifford family,
balanced positive weights and `ρ > 0`, and penalties `0 < b₋ ≤ b ≤ b₊`, there is `K` such that
at every real quasi-momentum the unit-cell operator satisfies `‖f‖ ≤ K ‖𝒯(p) f‖`, for every number
`N` of fine sites per side and every mass `μ ≥ 0`. -/
theorem exists_cellOperator_inverse_bound {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ K > 0, ∀ (N : ℕ) [NeZero N] (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ →
      bl ≤ b → b ≤ bu → ∀ f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ,
        Real.sqrt (∑ a, ‖f a‖ ^ 2) ≤ K * Real.sqrt (∑ a,
          ‖(cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ)) *ᵥ f) a‖ ^ 2) := by
  obtain ⟨cb, hcb, hcoer⟩ :=
    exists_pos_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq hγ hγγ hw hρ hw0
  have hlam : 0 < internalGap w := internalGap_pos fun i ↦ hw0 _
  set CP := 1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
    (internalGap w)⁻¹ with hCP
  have hCP0 : 0 ≤ CP := by
    have := lt_min (hw0 (Fin.last (n + 1))) hlam
    positivity
  set K₁ := Real.sqrt (CP / cb) with hK₁
  have hK₁0 : 0 ≤ K₁ := Real.sqrt_nonneg _
  refine ⟨4 * K₁ + 4 * (1 + K₁ * bu) ^ 2 / bl + 1, by positivity, ?_⟩
  intro N _ pN hp p μ b hμ hb hb' f
  set Pm := blockMean (s := s) (fun _ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ ())
    (cellPhaseCircle N p)
  set D := chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i) (constantLink fun ν ↦ p ν / N)
  have hT := cellOperator_ofReal pN γ w ρ μ b p
  set T := cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ))
  set E := chamberEnergy pN (constantLink fun ν ↦ p ν / N) w f
  have hPh : Pm.IsHermitian := isHermitian_blockMean _ _
  have hPP : Pm * Pm = Pm := blockMean_mul_self _ _
  -- Euclidean norms
  have hkey : ∀ v : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖ = Real.sqrt (RCLike.re (star v ⬝ᵥ v)) := fun v ↦ by
    rw [EuclideanSpace.norm_eq, re_star_dotProduct_self]
  have hsq : ∀ v : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) := fun v ↦ by
    rw [hkey, Real.sq_sqrt (re_star_dotProduct_nonneg v)]
  have hCS : ∀ u v : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ,
      ‖star u ⬝ᵥ v‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℂ _)‖ *
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖ := fun u v ↦ by
    rw [hkey, hkey]
    exact norm_star_dotProduct_le u v
  set x := ‖(WithLp.toLp 2 f : EuclideanSpace ℂ _)‖
  set t := ‖(WithLp.toLp 2 (T *ᵥ f) : EuclideanSpace ℂ _)‖
  set y := ‖(WithLp.toLp 2 (Pm *ᵥ f) : EuclideanSpace ℂ _)‖
  set q := ‖(WithLp.toLp 2 (f - Pm *ᵥ f) : EuclideanSpace ℂ _)‖
  set d := ‖(WithLp.toLp 2 (((N : ℂ) • D) *ᵥ f) : EuclideanSpace ℂ _)‖
  -- `‖f‖² = ‖Π f‖² + ‖f - Π f‖²`
  have horth : star (Pm *ᵥ f) ⬝ᵥ (f - Pm *ᵥ f) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_sub, mulVec_mulVec, hPh.eq, hPP, sub_self,
      dotProduct_zero]
  have horth' : star (f - Pm *ᵥ f) ⬝ᵥ (Pm *ᵥ f) = 0 := by
    rw [star_dotProduct, horth, star_zero]
  have h1 : x ^ 2 = y ^ 2 + q ^ 2 := by
    rw [hsq, hsq, hsq]
    have hf : f = Pm *ᵥ f + (f - Pm *ᵥ f) := by abel
    conv_lhs => rw [hf]
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth', add_zero,
      zero_add, map_add]
  -- `⟨f, Π f⟩ = ‖Π f‖²`
  have hfP : star f ⬝ᵥ (Pm *ᵥ f) = star (Pm *ᵥ f) ⬝ᵥ (Pm *ᵥ f) := by
    rw [star_mulVec, ← dotProduct_mulVec, hPh.eq, mulVec_mulVec, hPP]
  -- the real part
  have hre : RCLike.re (star f ⬝ᵥ (T *ᵥ f)) = (N : ℝ) * (ρ / 2 * E) + μ * x ^ 2 + b * y ^ 2 := by
    rw [hT, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, hfP,
      map_add, map_add, hsq, hsq]
    have hD := re_star_dotProduct_chamberDirac_mulVec pN (constantLink fun ν ↦ p ν / N) hγ w ρ
      (ρ / 2 * ∑ i, w i) f
    rw [sub_self, zero_mul, zero_add] at hD
    simp only [smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← Complex.ofReal_natCast] at hD ⊢
    rw [hD]
  have hE0 : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hw0 i])
    (sum_nonneg fun _ _ ↦ by positivity)
  have h2 : μ * x ^ 2 + b * y ^ 2 ≤ x * t := by
    have hle : RCLike.re (star f ⬝ᵥ (T *ᵥ f)) ≤ x * t :=
      (RCLike.re_le_norm _).trans (hCS f (T *ᵥ f))
    rw [hre] at hle
    have : 0 ≤ (N : ℝ) * (ρ / 2 * E) := by positivity
    linarith
  -- Poincaré and coercivity
  have h3 : q ≤ K₁ * d := by
    have hPoinc := sum_norm_sub_blockMean_cellPhase_sq_le (s := s) hw0 hp p f
    have hco := hcoer 0 le_rfl N pN hp (fun ν ↦ p ν / N) f
    rw [zero_add] at hco
    have hq2 : q ^ 2 = ∑ a, ‖(f - Pm *ᵥ f) a‖ ^ 2 := by
      rw [hsq, re_star_dotProduct_self]
    have hd2 : d ^ 2 = (N : ℝ) ^ 2 * ∑ a, ‖(D *ᵥ f) a‖ ^ 2 := by
      rw [hsq, re_star_dotProduct_self, smul_mulVec, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow]
    have hq2' : q ^ 2 ≤ (CP / cb) * d ^ 2 := by
      rw [hq2, hd2]
      simp only [Pi.sub_apply] at hPoinc ⊢
      calc ∑ a, ‖f a - (Pm *ᵥ f) a‖ ^ 2 ≤ CP * N ^ 2 * E := hPoinc
        _ ≤ CP * N ^ 2 * ((∑ a, ‖(D *ᵥ f) a‖ ^ 2) / cb) := by
            gcongr
            rw [le_div_iff₀ hcb, mul_comm]
            exact hco
        _ = CP / cb * (N ^ 2 * ∑ a, ‖(D *ᵥ f) a‖ ^ 2) := by ring
    have hd0 : 0 ≤ d := norm_nonneg _
    calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (CP / cb * d ^ 2) := Real.sqrt_le_sqrt hq2'
      _ = K₁ * d := by rw [Real.sqrt_mul (div_nonneg hCP0 hcb.le), Real.sqrt_sq hd0]
  -- the Dirac part
  have h4 : d ≤ t + μ * x + b * y := by
    have hNDf : ((N : ℂ) • D) *ᵥ f = T *ᵥ f - (μ : ℂ) • f - (b : ℂ) • (Pm *ᵥ f) := by
      rw [hT, add_mulVec, add_mulVec, smul_mulVec (μ : ℂ), one_mulVec, smul_mulVec (b : ℂ)]
      abel
    have hb0 : 0 ≤ b := (hbl.le.trans hb)
    calc d = ‖(WithLp.toLp 2 (T *ᵥ f) : EuclideanSpace ℂ _) - (μ : ℂ) • WithLp.toLp 2 f -
          (b : ℂ) • WithLp.toLp 2 (Pm *ᵥ f)‖ := by
          simp only [d, hNDf, WithLp.toLp_sub, WithLp.toLp_smul]
      _ ≤ t + ‖(μ : ℂ) • (WithLp.toLp 2 f : EuclideanSpace ℂ _)‖ +
          ‖(b : ℂ) • (WithLp.toLp 2 (Pm *ᵥ f) : EuclideanSpace ℂ _)‖ := by
          have h5 := norm_sub_le (WithLp.toLp 2 (T *ᵥ f) : EuclideanSpace ℂ _)
            ((μ : ℂ) • (WithLp.toLp 2 f : EuclideanSpace ℂ _))
          exact (norm_sub_le _ _).trans (by linarith)
      _ = t + μ * x + b * y := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hμ,
            Real.norm_of_nonneg hb0]
  have hmain := le_mul_of_cellInverse_pieces (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hK₁0 hμ hbl hb hb' h1 h2 h3 h4
  have heu : ∀ v : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ,
      Real.sqrt (∑ a, ‖v a‖ ^ 2) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq]
  rw [heu, heu]
  calc x ≤ (4 * K₁ + 4 * (1 + K₁ * bu) ^ 2 / bl) * t := hmain
    _ ≤ (4 * K₁ + 4 * (1 + K₁ * bu) ^ 2 / bl + 1) * t := by
        have : 0 ≤ t := norm_nonneg _
        nlinarith

open scoped Matrix.Norms.L2Operator in
/-- **[TP1] proof of Prop. 4.2, `‖𝒯(p)⁻¹‖ ≤ C_iv`**: in the setting of
`exists_cellOperator_inverse_bound`, the unit-cell operator at a real quasi-momentum is invertible
with `‖𝒯(p)⁻¹‖ ≤ C_iv` in the `L²` operator norm, uniformly in `N`, `p`, `μ ≥ 0` and
`b ∈ [b₋, b₊]`. -/
theorem exists_isUnit_cellOperator_and_l2_opNorm_inv_le {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ K > 0, ∀ (N : ℕ) [NeZero N] (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ →
      bl ≤ b → b ≤ bu → IsUnit (cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ))) ∧
        ‖(cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ)))⁻¹‖ ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_cellOperator_inverse_bound (s := s) (bu := bu) hγ hγγ hw hρ hw0
    hbl
  refine ⟨K, hK, fun N _ pN hp p μ b hμ hb hb' ↦ ?_⟩
  set T := cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ))
  have hsq : ∀ f, ∑ a, ‖f a‖ ^ 2 ≤ K ^ 2 * ∑ a, ‖(T *ᵥ f) a‖ ^ 2 := fun f ↦ by
    have h := hbound N pN hp p μ b hμ hb hb' f
    have h0 : 0 ≤ ∑ a, ‖f a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    have h1 : 0 ≤ ∑ a, ‖(T *ᵥ f) a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt h1] at h2
  have hinj : Function.Injective T.mulVec := by
    intro f g hfg
    have h := hsq (f - g)
    rw [mulVec_sub, hfg, sub_self] at h
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero, mul_zero] at h
    have h' : ∀ a ∈ univ, ‖(f - g) a‖ ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).1 (le_antisymm h
        (sum_nonneg fun _ _ ↦ by positivity))
    funext a
    have := h' a (mem_univ _)
    rw [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hT : IsUnit T := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hT, l2_opNorm_le_of_sum_norm_mulVec_sq_le hK.le fun v ↦ ?_⟩
  have h := hsq (T⁻¹ *ᵥ v)
  rwa [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det T).1 hT), one_mulVec] at h

end Inverse

end AffineSignedPerm
