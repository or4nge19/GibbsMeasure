/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.MagneticCube
import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowBlockFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTwistSplitStop
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The magnetic phase of a fluctuation over a chamber cube -/

@[expose] public section

noncomputable section

open Finset Function CubicalCell Matrix AffineSignedPerm LatticeGauge LatticeGauge.Abelian

namespace AffineSignedPerm

/-- A local octet count with both endpoints included. A photon link touched from either end
contributes at most the full number of chamber sites above that link. -/
theorem sum_bondLinkCoord_on_le {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (E : Finset X) (F : X × Fin (n + 1) → ℝ) (hF : ∀ l, 0 ≤ F l) :
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin (n + 1))))
    let B := univ.filter fun l : X × Fin (n + 1) ↦ l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
    ∑ x ∈ S, F (bondLinkCoord p x) ≤ (2 ^ (n + 1) * n.factorial : ℕ) * ∑ l ∈ B, F l := by
  intro S B
  let G := fun l ↦ if l ∈ B then F l else 0
  have hmem (x) (hx : x ∈ S) : bondLinkCoord p x ∈ B := by
    have hk := (mem_product.mp hx).1
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    unfold bondLinkCoord
    split
    · exact Or.inl hk
    · right
      simpa only [sub_add_cancel] using hk
  calc
    _ = ∑ x ∈ S, G (bondLinkCoord p x) := sum_congr rfl fun x hx ↦ (ite_eq_left (hmem x hx)).symm
    _ ≤ ∑ x, G (bondLinkCoord p x) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦
      by dsimp only [G]; split <;> simp_all
    _ = _ := by
      rw [sum_bondLinkCoord, nsmul_eq_mul, ← sum_filter]
      simp

/-- Counting links touching arbitrary photon sites counts at most two ends per direction. -/
theorem card_incident_photonLinks_le {d : ℕ} {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] (p : (Fin d → ℤ) →+ X) (E : Finset X) :
    (univ.filter fun l : X × Fin d ↦ l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E).card ≤
      2 * d * E.card := by
  let S := E ×ˢ (univ : Finset (Fin d))
  let T := univ.filter fun l : X × Fin d ↦ l.1 + p (Pi.single l.2 1) ∈ E
  have hT : T.card ≤ S.card := by
    apply card_le_card_of_injOn (fun l : X × Fin d ↦ (l.1 + p (Pi.single l.2 1), l.2))
    · exact fun l hl ↦ mem_product.mpr ⟨(mem_filter.mp hl).2, mem_univ _⟩
    · rintro ⟨a, i⟩ _ ⟨b, j⟩ _ h
      obtain rfl : i = j := congrArg Prod.snd h
      exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) rfl
  have heq : (univ.filter fun l : X × Fin d ↦ l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E) =
      S ∪ T := by ext; simp [S, T]
  rw [heq]
  calc
    _ ≤ S.card + T.card := card_union_le ..
    _ ≤ S.card + S.card := Nat.add_le_add_left hT _
    _ = _ := by simp [S]; ring

end AffineSignedPerm

namespace Real

/-- The cutoff ceiling is exactly what bounds the first term of the large-scale tail. -/
theorem mul_inv_sqrt_pow_natCeil_le_one {L v p : ℝ} (hL : 1 < L) (hv : 0 < v) :
    v ^ p * (Real.sqrt L)⁻¹ ^ ⌈2 * p * Real.logb L v⌉₊ ≤ 1 := by
  have hL0 := zero_lt_one.trans hL
  have hs : 1 ≤ Real.sqrt L := (Real.one_le_sqrt).2 hL.le
  have hpow : (Real.sqrt L) ^ (2 * p * Real.logb L v) = v ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le, show 1 / 2 * (2 * p * Real.logb L v) =
      Real.logb L v * p by ring, Real.rpow_mul hL0.le, Real.rpow_logb hL0 hL.ne' hv]
  rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos (Real.sqrt_pos.2 hL0) _), ← hpow,
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hs (Nat.le_ceil _)

end Real

namespace Finset

/-- A geometrically decaying estimate multiplied by a cutoff costs at most two after the
cutoff scale. The finite index set includes only the levels of the actual tower. -/
theorem sum_abs_layers_tail_le {k : ℕ} (J : ℕ) {r κ V : ℝ}
    (hr : 0 ≤ r) (hrh : r ≤ 1 / 2) (hκ : 0 ≤ κ) (hcut : V * r ^ J ≤ 1)
    (a : Fin k → ℝ) (ha : ∀ i : Fin k, J ≤ (i : ℕ) → |a i| ≤ κ * V * r ^ (i : ℕ)) :
    ∑ i ∈ univ.filter (fun i : Fin k ↦ J ≤ (i : ℕ)), |a i| ≤ 2 * κ := by
  let S := univ.filter fun i : Fin k ↦ J ≤ (i : ℕ)
  have hi (i : Fin k) (hi : i ∈ S) : |a i| ≤ (1 / 2 : ℝ) ^ ((i : ℕ) - J) * κ := by
    have hJ := (mem_filter.mp hi).2
    calc
      |a i| ≤ κ * V * r ^ (i : ℕ) := ha i hJ
      _ = (κ * (V * r ^ J)) * r ^ ((i : ℕ) - J) := by
        rw [← mul_assoc, mul_assoc (κ * V), ← pow_add, Nat.add_sub_of_le hJ]
      _ ≤ _ := by
        calc
          _ ≤ (κ * 1) * (1 / 2 : ℝ) ^ ((i : ℕ) - J) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcut hκ) (pow_le_pow_left₀ hr hrh _)
              (pow_nonneg hr _) (by positivity)
          _ = _ := by ring
  have hgeom : ∑ i ∈ S, (1 / 2 : ℝ) ^ ((i : ℕ) - J) ≤ 2 := by
    calc
      _ = ∑ m ∈ S.image (fun i : Fin k ↦ (i : ℕ) - J), (1 / 2 : ℝ) ^ m :=
        (sum_image fun i hi j hj he ↦ Fin.ext (by
          have := (mem_filter.mp hi).2
          have := (mem_filter.mp hj).2
          omega)).symm
      _ ≤ ∑ m ∈ range k, (1 / 2 : ℝ) ^ m := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro m hm
        obtain ⟨i, _, rfl⟩ := mem_image.mp hm
        exact mem_range.mpr ((Nat.sub_le ..).trans_lt i.isLt)
      _ ≤ _ := sum_geometric_two_le k
  calc
    _ ≤ ∑ i ∈ S, (1 / 2 : ℝ) ^ ((i : ℕ) - J) * κ := sum_le_sum hi
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hgeom hκ

/-- On a set of at most six incident links per photon site, the low-layer good event and the
uniform tail bound imply the local square bound. The triangle inequality in the finite
Euclidean space of links sums the low layers with a convergent geometric series. -/
theorem sum_sq_layers_le_of_good {β : Type*} (B : Finset β) (n k : ℕ)
    (layers : Fin k → β → ℝ) (lo : Finset (Fin k)) (L κ : ℝ)
    (hL : 4 ≤ L) (hκ : 0 ≤ κ) (hB : B.card ≤ 6 * n)
    (hgood : ∀ j ∈ lo, ∑ x ∈ B, layers j x ^ 2 ≤ 16 * L⁻¹ ^ (j : ℕ) * κ ^ 2 * n)
    (htail : ∀ x ∈ B, |∑ j ∈ univ \ lo, layers j x| ≤ 2 * κ) :
    ∑ x ∈ B, (∑ j, layers j x) ^ 2 ≤ 200 * κ ^ 2 * n := by
  let V := fun j : Fin k ↦ WithLp.toLp 2 (fun x : B ↦ layers j x)
  let c := 4 * κ * Real.sqrt n
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsq : c ^ 2 = 16 * κ ^ 2 * n := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hj (j : Fin k) (hj : j ∈ lo) : ‖V j‖ ≤ (1 / 2 : ℝ) ^ (j : ℕ) * c := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hc)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, hsq]
    have h1 : L⁻¹ ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith only [hL]
    have h2 := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 (j : ℕ)
    calc
      _ = ∑ x ∈ B, layers j x ^ 2 := sum_coe_sort B _
      _ ≤ _ := hgood j hj
      _ ≤ _ := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        nlinarith only [mul_le_mul_of_nonneg_right h2
          (mul_nonneg (sq_nonneg κ) (Nat.cast_nonneg n))]
  have hgeom : ∑ j ∈ lo, (1 / 2 : ℝ) ^ (j : ℕ) ≤ 2 := calc
    _ ≤ ∑ j : Fin k, (1 / 2 : ℝ) ^ (j : ℕ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
    _ ≤ 2 := by rw [Fin.sum_univ_eq_sum_range]; exact sum_geometric_two_le k
  have hlow : ‖∑ j ∈ lo, V j‖ ≤ 2 * c := calc
    _ ≤ ∑ j ∈ lo, ‖V j‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ lo, (1 / 2 : ℝ) ^ (j : ℕ) * c := sum_le_sum hj
    _ ≤ 2 * c := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hgeom hc
  have hlowSq : ∑ x ∈ B, (∑ j ∈ lo, layers j x) ^ 2 ≤ 64 * κ ^ 2 * n := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hlow 2
    rw [mul_pow, hsq, EuclideanSpace.real_norm_sq_eq] at h
    rw [← sum_coe_sort B]
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, V, WithLp.ofLp_toLp] using
      h.trans_eq (show (2 : ℝ) ^ 2 * (16 * κ ^ 2 * n) = 64 * κ ^ 2 * n by ring)
  have htailSq : ∑ x ∈ B, (∑ j ∈ univ \ lo, layers j x) ^ 2 ≤ 24 * κ ^ 2 * n := calc
    _ ≤ ∑ _ ∈ B, (2 * κ) ^ 2 := sum_le_sum fun x hx ↦
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (htail x hx) 2)
    _ = B.card * (2 * κ) ^ 2 := by simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show (B.card : ℝ) ≤ 6 * n by exact_mod_cast hB)
        (sq_nonneg (2 * κ))
      nlinarith only [h]
  calc
    _ ≤ ∑ x ∈ B, (2 * (∑ j ∈ lo, layers j x) ^ 2 + 2 * (∑ j ∈ univ \ lo, layers j x) ^ 2) := by
      apply sum_le_sum
      intro x _
      rw [← sum_sdiff (f := fun j ↦ layers j x) (subset_univ lo)]
      nlinarith only [sq_nonneg ((∑ j ∈ univ \ lo, layers j x) - ∑ j ∈ lo, layers j x)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      nlinarith only [hlowSq, htailSq, mul_nonneg (sq_nonneg κ) (Nat.cast_nonneg n)]

end Finset

namespace AffineSignedPerm

/-- In three dimensions the sixteen labels per unoriented photon link, out of forty-eight
chambers per photon site, give the coefficient 200/3 and hence the bound 67. -/
theorem sum_sq_phase_sub_one_le_of_link_energy {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] (p : (Fin 3 → ℤ) →+ X) (E : Finset X) (A : X × Fin 3 → ℝ) (q κ : ℝ) :
    let B := univ.filter fun l : X × Fin 3 ↦ l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin 3)))
    let τ := fun x ↦ ‖Complex.exp (Complex.I * ((q * A (bondLinkCoord p x) : ℝ) : ℂ)) - 1‖ ^ 2
    (∑ l ∈ B, A l ^ 2) ≤ 200 * κ ^ 2 * E.card →
      (∑ x ∈ S, τ x) ≤ 67 * κ ^ 2 * q ^ 2 * S.card := by
  intro B S τ hA
  have hphase (x) : τ x ≤ q ^ 2 * A (bondLinkCoord p x) ^ 2 := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := q * A (bondLinkCoord p x))
    calc
      τ x ≤ ‖q * A (bondLinkCoord p x)‖ ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by rw [Real.norm_eq_abs, sq_abs, mul_pow]
  have hcount := sum_bondLinkCoord_on_le (n := 2) p E (fun l ↦ A l ^ 2) (fun l ↦ sq_nonneg _)
  change (∑ x ∈ S, A (bondLinkCoord p x) ^ 2) ≤ (16 : ℝ) * ∑ l ∈ B, A l ^ 2 at hcount
  have hc : (S.card : ℝ) = E.card * 48 := by
    simp only [S, card_product, card_univ, card_signedPerm_eq, Nat.cast_mul]
    norm_num
  calc
    _ ≤ ∑ x ∈ S, q ^ 2 * A (bondLinkCoord p x) ^ 2 := sum_le_sum fun x _ ↦ hphase x
    _ = q ^ 2 * ∑ x ∈ S, A (bondLinkCoord p x) ^ 2 := (mul_sum ..).symm
    _ ≤ q ^ 2 * (16 * (200 * κ ^ 2 * E.card)) := by
      exact mul_le_mul_of_nonneg_left (hcount.trans (mul_le_mul_of_nonneg_left hA (by norm_num)))
        (sq_nonneg _)
    _ ≤ _ := by
      rw [hc]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg κ) (sq_nonneg q)) (Nat.cast_nonneg E.card)]

/-- A phase of minus one on the first photon direction and one on the others costs exactly
64 per photon site, or 4/3 per chamber site, on the whole three-dimensional torus. -/
example {X : Type*} [AddCommGroup X] [Fintype X] (p : (Fin 3 → ℤ) →+ X) :
    let phase := fun l : X × Fin 3 ↦ Complex.exp (Complex.I * ((if l.2 = 0 then Real.pi else 0 : ℝ)
      : ℂ))
    ∑ x, ‖phase (bondLinkCoord p x) - 1‖ ^ 2 = 64 * (Fintype.card X : ℝ) := by
  intro phase
  have h (l : X × Fin 3) : ‖phase l - 1‖ ^ 2 = if l.2 = 0 then (4 : ℝ) else 0 := by
    by_cases hl : l.2 = 0
    · norm_num [phase, hl, mul_comm Complex.I, Complex.exp_pi_mul_I]
    · simp [phase, hl]
  have H := sum_bondLinkCoord (n := 2) p (fun l ↦ ‖phase l - 1‖ ^ 2)
  rw [H]
  simp [h, Fintype.sum_prod_type, nsmul_eq_mul]
  ring

end AffineSignedPerm

namespace LatticeGauge.Abelian

/-- The physical fluctuation is the sum of the separate tower levels; the level of scale
zero is the last index in the recursive basis coordinates. -/
theorem towerField_zero_eq_sum_single_rev {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] (ζ : TowerFluct ι L N k) :
    towerField ι L k N 0 ζ = ∑ j : Fin k, towerField ι L k N 0 (Pi.single j.rev (ζ j.rev)) := by
  classical
  let T : TowerFluct ι L N k →+ (LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :=
    { toFun := towerField ι L k N 0
      map_zero' := towerField_zero k N
      map_add' := fun x y ↦ by simpa only [zero_add] using
        (towerField_add k N (0 : LatticeLink (ι → ZMod N) ι → ℝ) 0 x y) }
  change T ζ = ∑ j : Fin k, T (Pi.single j.rev (ζ j.rev))
  rw [← map_sum]
  congr 1
  rw [show (∑ j : Fin k, Pi.single j.rev (ζ j.rev)) = ∑ i, Pi.single i (ζ i) from
    Equiv.sum_comp Fin.revPerm (fun i ↦ Pi.single i (ζ i))]
  funext i
  simp [Finset.sum_apply]

/-- One physical scale of the fine photon fluctuation, as a linear map of all Gaussian
coordinates of the actual tower. Its coordinate matrix uses the block reflection basis. -/
def towerBasisLayer {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (k N : ℕ) [NeZero N] (j : Fin k) :
    (TowerBasisIndex ι L κ N k → ℝ) →ₗ[ℝ] (LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) where
  toFun z := towerField ι L k N 0
    (Pi.single j.rev (fun l ↦ towerFluctOfBasis ι L b k N z ⟨j.rev, l⟩))
  map_add' z z' := by
    let T := towerFluctOfBasisₗ ι L b k N
    change towerField ι L k N 0 (Pi.single j.rev (fun l ↦ T (z + z') ⟨j.rev, l⟩)) = _
    rw [map_add]
    change towerField ι L k N 0 (Pi.single j.rev
      ((fun l ↦ T z ⟨j.rev, l⟩) + (fun l ↦ T z' ⟨j.rev, l⟩))) = _
    rw [Pi.single_add, ← towerField_add, zero_add]
    rfl
  map_smul' a z := by
    let T := towerFluctOfBasisₗ ι L b k N
    change towerField ι L k N 0 (Pi.single j.rev (fun l ↦ T (a • z) ⟨j.rev, l⟩)) = _
    rw [map_smul]
    change towerField ι L k N 0 (Pi.single j.rev (a • (fun l ↦ T z ⟨j.rev, l⟩))) = _
    rw [Pi.single_smul, ← towerField_smul, smul_zero]
    rfl

/-- For any family of blocks the simultaneous low-layer conditions form a closed event
in the actual Gaussian coordinate space. In particular this event is Borel for the tilted law. -/
theorem isClosed_towerBasisLayer_good {ι I : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (k N : ℕ) [NeZero N] (J : ℕ) (Q : I → Finset (LatticeLink (ι → ZMod (towerSize L N k)) ι))
    (c : I → ℝ) :
    IsClosed {z | ∀ i, ∀ j : Fin k, (j : ℕ) < J →
      ∑ l ∈ Q i, (towerBasisLayer L b k N j z l) ^ 2 ≤ (L : ℝ)⁻¹ ^ (j : ℕ) * c i} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  apply isClosed_le _ continuous_const
  apply continuous_finsetSum
  intro l _
  exact ((continuous_apply l).comp
    (towerBasisLayer L b k N j).continuous_of_finiteDimensional).pow 2

open Classical in
/-- Each row sum of the actual layer matrix bounds its action on the Gaussian box. -/
theorem abs_towerBasisLayer_le_mul_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (k N : ℕ) [NeZero N] (j : Fin k) (qb : Fin k → ℝ)
    {z : TowerBasisIndex ι L κ N k → ℝ} (hz : z ∈ towerBox ι L k N qb)
    (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) {V : ℝ} (hV : ∀ i, qb i ≤ V) :
    let K := towerBasisLayer L b k N j
    |K z l| ≤ (∑ i, |K.toMatrix' l i|) * V := by
  intro K
  rw [← K.toMatrix'_mulVec z]
  change |∑ i, K.toMatrix' l i * z i| ≤ _
  calc
    _ ≤ ∑ i, |K.toMatrix' l i * z i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, |K.toMatrix' l i| * V := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_le.mpr (hz i (Set.mem_univ i))).trans (hV i.1))
        (abs_nonneg _)
    _ = _ := (sum_mul ..).symm

open Classical in
/-- On each fixed tower the decay-normalized row sums have a finite common bound.
A bound uniform over lattice sizes requires a separate estimate of the layer matrices. -/
theorem exists_bound_towerBasisLayer_row {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (k N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin k) (l : LatticeLink (ι → ZMod (towerSize L N k)) ι),
      ∑ i, |(towerBasisLayer L b k N j).toMatrix' l i| ≤ C * (Real.sqrt L)⁻¹ ^ (j : ℕ) := by
  let R := fun (j : Fin k) l ↦ (Real.sqrt L) ^ (j : ℕ) *
    ∑ i, |(towerBasisLayer L b k N j).toMatrix' l i|
  have hR (j l) : 0 ≤ R j l := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨∑ j, ∑ l, R j l, sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hR _ _, fun j l ↦ ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.sqrt_pos.2
    (Nat.cast_pos.2 (NeZero.pos L))) _), mul_comm]
  calc
    R j l ≤ ∑ x, R j x := single_le_sum (fun x _ ↦ hR j x) (mem_univ l)
    _ ≤ ∑ i, ∑ x, R i x := single_le_sum (fun i _ ↦ sum_nonneg fun x _ ↦ hR i x) (mem_univ j)

end LatticeGauge.Abelian

namespace AbelianGauge

/-- At the source cutoff the actual tower fluctuation has small mean squared phase on
every good cube. The per-level sup bound on the realized fluctuation is used only above
the cutoff. The low levels are controlled by the good event's local square inequalities. -/
theorem towerField_phase_mean_le_of_good_cube (L : ℕ) [NeZero L] (hL : 4 ≤ L) (k N : ℕ)
    [NeZero N] (ζ : TowerFluct (Fin 3) L N k) (q κ v₀ p₀ : ℝ) (hκ : 0 ≤ κ) (hv : 0 < v₀)
    (E : Finset (Fin 3 → ZMod (towerSize L N k))) :
    let p := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let B := univ.filter fun l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 ↦
      l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin 3)))
    let J := ⌈2 * p₀ * Real.logb L v₀⌉₊
    let a := fun (j : Fin k) (l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3) ↦
      towerField (Fin 3) L k N 0 (Pi.single j.rev (ζ j.rev)) ⟨l.1, l.2⟩
    let A := fun l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 ↦
      towerField (Fin 3) L k N 0 ζ ⟨l.1, l.2⟩
    let τ := fun x ↦ ‖Complex.exp (Complex.I * ((q * A (bondLinkCoord p x) : ℝ) : ℂ)) - 1‖ ^ 2
    (∀ j : Fin k, (j : ℕ) < J → ∑ l ∈ B, a j l ^ 2 ≤ 16 * (L : ℝ)⁻¹ ^ (j : ℕ) * κ ^ 2 * E.card) →
    (∀ j : Fin k, J ≤ (j : ℕ) → ∀ l ∈ B,
      |a j l| ≤ κ * v₀ ^ p₀ * (Real.sqrt L)⁻¹ ^ (j : ℕ)) →
    (∑ l ∈ B, A l ^ 2 ≤ 200 * κ ^ 2 * E.card) ∧
      (∑ x ∈ S, τ x) ≤ 67 * κ ^ 2 * q ^ 2 * S.card := by
  intro p B S J a A τ hg ht
  let lo := univ.filter fun j : Fin k ↦ (j : ℕ) < J
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) < L := by linarith only [hLr]
  have hroot : 2 ≤ Real.sqrt (L : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by linarith only [hLr])
  have hsmall : (Real.sqrt (L : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hroot
  have hsets : univ \ lo = univ.filter (fun i : Fin k ↦ J ≤ (i : ℕ)) := by
    ext i
    simp [lo]
  have htail (l) (hl : l ∈ B) : |∑ j ∈ univ \ lo, a j l| ≤ 2 * κ := by
    rw [hsets]
    exact (Finset.abs_sum_le_sum_abs ..).trans
      (sum_abs_layers_tail_le J (inv_nonneg.2 (Real.sqrt_nonneg _)) hsmall hκ
        (Real.mul_inv_sqrt_pow_natCeil_le_one hL1 hv) _
        (fun i hi ↦ ht i hi l hl))
  have hsplit (l) : A l = ∑ j, a j l := by
    have h := congrFun (towerField_zero_eq_sum_single_rev L k N ζ) ⟨l.1, l.2⟩
    simpa only [Finset.sum_apply] using h
  have h200 : ∑ l ∈ B, A l ^ 2 ≤ 200 * κ ^ 2 * E.card := by
    simp only [hsplit]
    apply sum_sq_layers_le_of_good B E.card k a lo L κ hLr hκ (card_incident_photonLinks_le p E)
    · exact fun i hi ↦ hg i (mem_filter.mp hi).2
    · exact htail
  exact ⟨h200, sum_sq_phase_sub_one_le_of_link_energy p E A q κ h200⟩

open Classical in
/-- The multiplier estimate on a good embedded cube for the realised basis-coordinate tower.
The row hypothesis is on its coordinate matrix, independently of the particular box sample.
The link field in the magnetic energy is arbitrary, so it can be the fine field of that sample. -/
theorem towerBasis_phase_and_cube_multiplier_le_of_good {κb σ : Type*} [Fintype κb] [Fintype σ]
    [DecidableEq σ] (L : ℕ) [NeZero L] (hL : 4 ≤ L)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κb N k → ℝ} (hz : z ∈ towerBox (Fin 3) L k N qb)
    (q κ v₀ p₀ : ℝ) (hκ : 0 ≤ κ) (hv : 0 < v₀) (hq : ∀ i, qb i ≤ v₀ ^ p₀)
    (k₀ : Fin 3 → ZMod (towerSize L N k)) (ℓ : ℕ) [NeZero ℓ]
    (hℓ : ℓ ≤ towerSize L N k)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (f : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × σ → ℂ)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    let p := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let E := photonCube p k₀ ℓ
    let B := univ.filter fun l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 ↦
      l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
    let S := E ×ˢ (univ : Finset (SignedPerm (Fin 3)))
    let J := ⌈2 * p₀ * Real.logb L v₀⌉₊
    let K := towerBasisLayer L b k N
    let A := fun l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 ↦
      towerField (Fin 3) L k N 0 (fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩) ⟨l.1, l.2⟩
    let τ := fun x ↦ ‖Complex.exp (Complex.I * ((q * A (bondLinkCoord p x) : ℝ) : ℂ)) - 1‖ ^ 2
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) + (internalGap w)⁻¹
    (∀ j : Fin k, (j : ℕ) < J →
      ∑ l ∈ B, (K j z ⟨l.1, l.2⟩) ^ 2 ≤ 16 * (L : ℝ)⁻¹ ^ (j : ℕ) * κ ^ 2 * E.card) →
    (∀ j : Fin k, ∀ l ∈ B,
      ∑ t, |(K j).toMatrix' ⟨l.1, l.2⟩ t| ≤ κ * (Real.sqrt L)⁻¹ ^ (j : ℕ)) →
    (∑ l ∈ B, A l ^ 2 ≤ 200 * κ ^ 2 * E.card) ∧
    (∑ x ∈ S, τ x ≤ 67 * κ ^ 2 * q ^ 2 * S.card) ∧
    (∑ x ∈ S, τ x * (∑ a, ‖f (x, a)‖ ^ 2)) ≤
      134 * κ ^ 2 * q ^ 2 * (∑ x ∈ S, ∑ a, ‖f (x, a)‖ ^ 2) +
        2 * (2 * κ * v₀ ^ p₀ * |q|) ^ 2 * (C * ℓ ^ 2 * chamberEnergyOn p u w E f) := by
  intro p E B S J K A τ C hgood hrow
  let ζ : TowerFluct (Fin 3) L N k := fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩
  have hV := Real.rpow_nonneg hv.le p₀
  have hpoint (j : Fin k) (l) (hl : l ∈ B) :
      |K j z ⟨l.1, l.2⟩| ≤ κ * v₀ ^ p₀ * (Real.sqrt L)⁻¹ ^ (j : ℕ) := by
    calc
      _ ≤ _ := abs_towerBasisLayer_le_mul_sum L b k N j qb hz ⟨l.1, l.2⟩ hq
      _ ≤ (κ * (Real.sqrt L)⁻¹ ^ (j : ℕ)) * v₀ ^ p₀ :=
        mul_le_mul_of_nonneg_right (hrow j l hl) hV
      _ = _ := by ring
  obtain ⟨h200, h67⟩ := towerField_phase_mean_le_of_good_cube L hL k N ζ q κ v₀ p₀ hκ hv E hgood
    (fun j _ l hl ↦ hpoint j l hl)
  refine ⟨h200, h67, ?_⟩
  have hT (x) (hx : x ∈ S) : τ x ≤ (2 * κ * v₀ ^ p₀ * |q|) ^ 2 := by
    let l := bondLinkCoord p x
    have hl : l ∈ B := by
      have hk := (mem_product.mp hx).1
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp only [l, bondLinkCoord]
      split
      · exact Or.inl hk
      · exact Or.inr (by simpa only [sub_add_cancel] using hk)
    have hsqrt : 2 ≤ Real.sqrt (L : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2
      (by norm_num; exact_mod_cast hL)
    have hr : (Real.sqrt (L : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hsqrt
    have htail := sum_abs_layers_tail_le (k := k) 0 (inv_nonneg.2 (Real.sqrt_nonneg _)) hr
      (mul_nonneg hκ hV) (V := 1) (by simp) (fun j ↦ K j z ⟨l.1, l.2⟩)
      (fun j _ ↦ by simpa only [mul_one] using hpoint j l hl)
    simp only [Nat.zero_le, filter_true] at htail
    have hA : |A l| ≤ 2 * (κ * v₀ ^ p₀) := by
      have he := congrFun (towerField_zero_eq_sum_single_rev L k N ζ) ⟨l.1, l.2⟩
      change A l = _ at he
      rw [he, Finset.sum_apply]
      exact (abs_sum_le_sum_abs ..).trans htail
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := q * A l)
    rw [Real.norm_eq_abs, abs_mul] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans
      ((mul_le_mul_of_nonneg_left hA (abs_nonneg q)).trans_eq (by ring))) 2
  have hinj : Injective (photonCubeSite p k₀ ℓ) := by
    intro x y h
    have h' := add_left_cancel (show k₀ + p (fun i ↦ (x i : ℤ)) = k₀ + p (fun i ↦ (y i : ℤ))
      from h)
    funext i
    have he := congrArg (fun z ↦ (z i).val) h'
    simp only [p, ZMod.torusCast_apply, Int.cast_natCast] at he
    rwa [ZMod.val_natCast_of_lt ((x i).isLt.trans_le hℓ),
      ZMod.val_natCast_of_lt ((y i).isLt.trans_le hℓ), ← Fin.ext_iff] at he
  have P := sum_mul_sq_norm_le_chamberEnergyOn_photonCube p u hw k₀ hinj f τ _
    (fun _ _ ↦ sq_nonneg _) hT
  have hS : S.Nonempty :=
    ⟨(photonCubeSite p k₀ ℓ 0, 1), mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_univ _⟩⟩
  have hm := (div_le_iff₀ (Nat.cast_pos.2 hS.card_pos)).2 h67
  change (∑ x ∈ S, τ x) / S.card ≤ 67 * κ ^ 2 * q ^ 2 at hm
  have hm' : 2 * ((∑ x ∈ S, τ x) / S.card) ≤ 134 * κ ^ 2 * q ^ 2 := by linarith only [hm]
  have hcoef : (↑(2 : ℕ) + 1 : ℝ) = 3 := by norm_num
  simp only [hcoef] at P
  exact P.trans (add_le_add_left (mul_le_mul_of_nonneg_right hm'
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) _)

/-- The tuned flow condition gives the block-factor range used above, and the source
depth condition ensures that cubes of its prescribed side fit and divide the fine torus. -/
example (L k N : ℕ) [NeZero L] [NeZero N] (v₀ p₀ : ℝ)
    (hfl : 61 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    (hk : 2 * ⌈2 * p₀ * Real.logb L v₀⌉₊ ≤ k) :
    let ℓ := L ^ (2 * ⌈2 * p₀ * Real.logb L v₀⌉₊)
    4 ≤ L ∧ ℓ ∣ towerSize L N k ∧ ℓ ≤ towerSize L N k := by
  intro ℓ
  have hL := (four_pow_le_and_le_rpow_of_flowParameter hfl).1
  have hd : ℓ ∣ towerSize L N k := by
    rw [towerSize_eq]
    exact (pow_dvd_pow L hk).trans (dvd_mul_right _ _)
  exact ⟨by omega, hd, Nat.le_of_dvd (NeZero.pos _) hd⟩

end AbelianGauge

/-- info: 'AffineSignedPerm.sum_bondLinkCoord_on_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_bondLinkCoord_on_le

/-- info: 'AffineSignedPerm.card_incident_photonLinks_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.card_incident_photonLinks_le

/-- info: 'Real.mul_inv_sqrt_pow_natCeil_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.mul_inv_sqrt_pow_natCeil_le_one

/-- info: 'Finset.sum_abs_layers_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.sum_abs_layers_tail_le

/-- info: 'Finset.sum_sq_layers_le_of_good' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.sum_sq_layers_le_of_good

/-- info: 'AffineSignedPerm.sum_sq_phase_sub_one_le_of_link_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_sq_phase_sub_one_le_of_link_energy

/-- info: 'LatticeGauge.Abelian.towerField_zero_eq_sum_single_rev' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerField_zero_eq_sum_single_rev

/-- info: 'LatticeGauge.Abelian.towerBasisLayer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerBasisLayer

/-- info: 'LatticeGauge.Abelian.abs_towerBasisLayer_le_mul_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.abs_towerBasisLayer_le_mul_sum

/-- info: 'LatticeGauge.Abelian.exists_bound_towerBasisLayer_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_bound_towerBasisLayer_row

/-- info: 'AbelianGauge.towerField_phase_mean_le_of_good_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerField_phase_mean_le_of_good_cube

/-- info: 'AbelianGauge.towerBasis_phase_and_cube_multiplier_le_of_good' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerBasis_phase_and_cube_multiplier_le_of_good

/-- info: 'LatticeGauge.Abelian.isClosed_towerBasisLayer_good' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.isClosed_towerBasisLayer_good
