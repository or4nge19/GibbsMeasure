/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlock

/-!
# Coercivity of the curvature on the averaged axial slice

On the torus `(ℤ/L N)^ι` (`d = #ι`) blocked to `(ℤ/N)^ι`, the fluctuation slice of one block step
is `{Z | Q Z = 0, τ Z = 0}`: zero straight-line average (`torusLineAverage`) and zero averaged
axial gauge functional (`torusAxialAverage`). On it the curvature is coercive, with constants
depending on `d` and `L` only:

  `‖Z‖² ≤ sliceCurlConstant L d · ‖curl Z‖²` (`sum_sq_le_of_slice`),
  `|Z l| ≤ sliceSupConstant L d · curlMass Z l (sliceRadius L d + d L)` (`abs_le_of_slice`),

and so `‖Z‖_∞ ≤ sliceSupConstant L d · d² V · ‖curl Z‖_∞` (`abs_le_of_slice_of_abs_curl_le`).
With the contraction of the plaquette averages, the coarse form `Δ_k = (curl H_k)ᵀ curl H_k` is
coercive on the slice: `L ^ (d k) ‖Z‖² ≤ sliceCurlConstant L d · L ^ (4 k) ⟨Z, Δ_k Z⟩`
(`pow_mul_sum_sq_le_of_slice`), uniformly in `k` and the torus size.

The proof reduces to the fixed-order axial gauge of `LatticeGauge.Abelian.AxialCoercive`. With
`τ Z = 0` the fixed-order axial potential `φ` is a mean of differences of path sums along permuted
axial words, hence local in the curl (`abs_axialPotential_le`). `Z' = Z - ∇ φ` vanishes on the
axial trees, has the same curl and the same double-contour block average `Q_B Z' = Q_B Z`; the
straight-line average of `Z'` is `-∇ (Q φ)`, and it differs from `Q_B Z'` by the straight-line
average of `Z' - faceField (Q_B Z')`, which is local in the curl (`abs_sub_faceField_le`). So
`Q_B Z` is local in the curl (`abs_torusBlockAverage_le_of_slice`), and the coercivity of the
fixed-order axial gauge (`sum_sq_le_of_axial`) together with the summation of local curl masses
(`sum_sq_le_of_abs_le_curlMass`) give the bounds.

The constants are explicit but not sharp; in `d = 3` the slice bounds `‖Z‖_∞ ≤ (3/2) L² ‖dZ‖_∞`,
`‖Z‖² ≤ 9 L⁷ ‖dZ‖²` of the Maxwell block analysis have the same form with smaller constants.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- The volume bound `e^r (2 / (1 - e^{-1}))^d` of the balls of radius `r` of the torus. -/
noncomputable def torusBallVolume (d : ℕ) (r : ℝ) : ℝ := Real.exp r * (2 / (1 - Real.exp (-1))) ^ d

theorem torusBallVolume_nonneg (d : ℕ) (r : ℝ) : 0 ≤ torusBallVolume d r := by
  have : (0 : ℝ) < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  unfold torusBallVolume
  positivity

/-- **Squares of local curl masses**: if `|f x| ≤ K curlMass A (s x) r` and every site is `s x`
for at most `m` points `x`, then `∑ f² ≤ K² m d² V² ∑ curl²`, `V = torusBallVolume d r`. -/
theorem sum_sq_le_of_abs_le_curlMass {X : Type*} [Fintype X]
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) (s : X → ι → ZMod (L * N)) {m K r : ℝ}
    (hm : ∀ y, (#(univ.filter fun x ↦ s x = y) : ℝ) ≤ m) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ K * curlMass (L * N) A (s x) r) :
    ∑ x, f x ^ 2 ≤ K ^ 2 * m * ((Fintype.card ι : ℝ) ^ 2 * torusBallVolume (Fintype.card ι) r) *
      torusBallVolume (Fintype.card ι) r * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
  classical
  set d := Fintype.card ι
  set V := torusBallVolume d r
  have hV := torusBallVolume_nonneg d r
  set P : (ι → ZMod (L * N)) → Finset (LatticePlaquette (ι → ZMod (L * N)) ι) :=
    fun y ↦ univ.filter fun p ↦ torusDist p.site y ≤ r
  set g : (ι → ZMod (L * N)) → ℝ := fun y ↦ ∑ p ∈ P y, curl (Pi.single · 1) A p ^ 2
  have hg : ∀ y, 0 ≤ g y := fun y ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans (hm 0)
  -- pointwise
  have hpt : ∀ x, f x ^ 2 ≤ K ^ 2 * ((d : ℝ) ^ 2 * V) * g (s x) := fun x ↦ by
    have hcs : curlMass (L * N) A (s x) r ^ 2 ≤ #(P (s x)) * g (s x) := by
      have := sq_sum_le_card_mul_sum_sq (s := P (s x))
        (f := fun p ↦ |curl (Pi.single · 1) A p|)
      simp only [sq_abs] at this
      exact this
    have hP : (#(P (s x)) : ℝ) ≤ (d : ℝ) ^ 2 * V := card_filter_torusDist_plaquette_le (s x) r
    have hm' := curlMass_nonneg (M := L * N) A (s x) r
    calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ (K * curlMass (L * N) A (s x) r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      _ = K ^ 2 * curlMass (L * N) A (s x) r ^ 2 := by ring
      _ ≤ K ^ 2 * (#(P (s x)) * g (s x)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ K ^ 2 * ((d : ℝ) ^ 2 * V * g (s x)) := by
          gcongr
      _ = _ := by ring
  -- fibres
  have hfib : ∑ x, g (s x) ≤ m * ∑ y, g y := by
    rw [← Finset.sum_fiberwise univ s (fun x ↦ g (s x)), mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm y) (hg y)
  -- plaquettes
  have hsum : ∑ y, g y ≤ V * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
    calc ∑ y, g y = ∑ p, curl (Pi.single · 1) A p ^ 2 *
          #(univ.filter fun y : ι → ZMod (L * N) ↦ torusDist p.site y ≤ r) := by
          simp only [g, P, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← sum_boole, mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
      _ ≤ ∑ p, curl (Pi.single · 1) A p ^ 2 * V :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (card_filter_torusDist_le p.site r)
            (sq_nonneg _)
      _ = V * ∑ p, curl (Pi.single · 1) A p ^ 2 := by rw [← sum_mul, mul_comm]
  calc ∑ x, f x ^ 2 ≤ ∑ x, K ^ 2 * ((d : ℝ) ^ 2 * V) * g (s x) := sum_le_sum fun x _ ↦ hpt x
    _ = K ^ 2 * ((d : ℝ) ^ 2 * V) * ∑ x, g (s x) := by rw [mul_sum]
    _ ≤ K ^ 2 * ((d : ℝ) ^ 2 * V) * (m * (V * ∑ p, curl (Pi.single · 1) A p ^ 2)) := by
        gcongr
        exact hfib.trans (mul_le_mul_of_nonneg_left hsum hm0)
    _ = _ := by ring

omit [NeZero L] [NeZero N] in
theorem torusDist_add_nsmul_single_le {M : ℕ} [NeZero M] (c : ι → ZMod M) (k : ℕ) (ν : ι) :
    torusDist (c + k • (Pi.single ν 1 : ι → ZMod M)) c ≤ k := by
  have h := torusDist_add_intCast_le c ((k : ℤ) • Pi.single ν 1)
  have e : (fun μ ↦ ((((k : ℤ) • Pi.single ν 1 : ι → ℤ) μ : ℤ) : ZMod M)) =
      k • (Pi.single ν 1 : ι → ZMod M) := by
    ext μ
    by_cases hμ : μ = ν
    · subst hμ; simp
    · simp [Pi.single_eq_of_ne hμ]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_eq_single ν fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]]
  simp

omit [LinearOrder ι] in
theorem torusDist_torusBlockCenter_le (x : ι → ZMod (L * N)) :
    torusDist x (torusBlockCenter L N (torusBlockIndex L N x)) ≤ Fintype.card ι * L := by
  have h := torusDist_add_intCast_le (torusBlockCenter L N (torusBlockIndex L N x))
    (torusBlockOffset L N x)
  rw [torusBlockCenter_torusBlockIndex_add_torusBlockOffset] at h
  refine h.trans ?_
  calc ∑ ν, ((torusBlockOffset L N x ν).natAbs : ℝ) ≤ ∑ _ν : ι, (L : ℝ) :=
        sum_le_sum fun ν _ ↦ by exact_mod_cast natAbs_le_of_mem_box (torusBlockOffset_mem_box x) ν
    _ = Fintype.card ι * L := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### The averaged axial gauge controls the fixed-order axial potential -/

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem perm_axialWord_map (π : Equiv.Perm ι) (n : ι → ℤ) :
    (axialWord (univ : Finset ι).toList n).Perm
      (axialWord ((univ : Finset ι).toList.map π) n) := by
  refine List.Perm.flatMap_right _ ?_
  exact (List.perm_ext_iff_of_nodup (nodup_toList _) (nodup_map_toList π)).2 fun μ ↦ by
    simp [mem_map_toList π μ]

/-- **The axial potential in the averaged axial gauge**: if `τ Z = 0`, the fixed-order axial
potential is a mean of differences of path sums along permuted words, so
`|φ x| ≤ (d L)² curlMass Z c (d L + 2)` at the centre `c` of the block of `x`. -/
theorem abs_axialPotential_le {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hτ : torusAxialAverage L N Z = 0) (x : ι → ZMod (L * N)) :
    |axialPotential (univ : Finset ι).toList Z x| ≤
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z
        (torusBlockCenter L N (torusBlockIndex L N x)) ((Fintype.card ι * L : ℕ) + 2) := by
  set c := torusBlockCenter L N (torusBlockIndex L N x)
  set n := torusBlockOffset L N x
  set o := (univ : Finset ι).toList
  set S := ((Fintype.card (Equiv.Perm ι) : ℝ))⁻¹
  set w := axialWord o n
  have hn : n ∈ blockOffsets L := mem_blockOffsets.2 (torusBlockOffset_mem_box x)
  have h0 := congrFun hτ (torusBlockIndex L N x, ⟨n, hn⟩)
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
  have hφ : axialPotential o Z x = ∑ π : Equiv.Perm ι, S *
      (pathSum (Pi.single · 1) Z c w -
        pathSum (Pi.single · 1) Z c (axialWord (o.map π) n)) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [h0, sub_zero, sum_inv_card_perm_mul]
    rfl
  have hlen : w.length ≤ Fintype.card ι * L :=
    length_axialWord_le (nodup_toList _) (natAbs_le_of_mem_box (torusBlockOffset_mem_box x))
  have hS : 0 ≤ S := by positivity
  rw [hφ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ π : Equiv.Perm ι, |S * (pathSum (Pi.single · 1) Z c w -
        pathSum (Pi.single · 1) Z c (axialWord (o.map π) n))|
      ≤ ∑ _π : Equiv.Perm ι, S * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 *
          curlMass (L * N) Z c ((Fintype.card ι * L : ℕ) + 2)) := by
        refine sum_le_sum fun π _ ↦ ?_
        rw [abs_mul, abs_of_nonneg hS]
        refine mul_le_mul_of_nonneg_left ?_ hS
        refine (abs_pathSum_sub_le_of_perm Z (perm_axialWord_map π n) c).trans ?_
        have hl : (w.length : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := by exact_mod_cast hlen
        have hm := curlMass_mono (M := L * N) Z (x := c) (x' := c) (r := w.length + 2)
          (r' := ((Fintype.card ι * L : ℕ) : ℝ) + 2) (a := 0) (by rw [torusDist_self])
          (by linarith)
        have hm0 := curlMass_nonneg (M := L * N) Z c (w.length + 2)
        have hl0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
        calc (w.length : ℝ) ^ 2 * curlMass (L * N) Z c (w.length + 2)
            ≤ ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z c (w.length + 2) := by
              gcongr
          _ ≤ _ := by gcongr
    _ = _ := sum_inv_card_perm_mul _

/-- The scalar block average of the axial potential is small:
`|Q φ (z)| ≤ (d L)² curlMass Z (c z) (d L + 2)`. -/
theorem abs_torusSiteAverage_axialPotential_le {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hτ : torusAxialAverage L N Z = 0) (z : ι → ZMod N) :
    |torusSiteAverage L N (axialPotential (univ : Finset ι).toList Z) z| ≤
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 *
        curlMass (L * N) Z (torusBlockCenter L N z) ((Fintype.card ι * L : ℕ) + 2) := by
  rw [torusSiteAverage_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun n hn ↦ ?_).trans (le_of_eq (sum_blockOffsets_inv_pow _))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := abs_axialPotential_le hτ (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1)
  rw [sum_zsmul_single_one,
    (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hn)).1] at h
  rwa [sum_zsmul_single_one]

/-! ### The fixed-order axial representative -/

section Representative

variable (Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ)

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem curl_sub_gradient (χ : (ι → ZMod (L * N)) → ℝ) :
    curl (Pi.single · 1) (Z - gradient (Pi.single · 1) χ) = curl (Pi.single · 1) Z := by
  rw [map_sub, curl_gradient, sub_zero]

theorem curlMass_sub_gradient (χ : (ι → ZMod (L * N)) → ℝ) (x : ι → ZMod (L * N)) (r : ℝ) :
    curlMass (L * N) (Z - gradient (Pi.single · 1) χ) x r = curlMass (L * N) Z x r := by
  simp only [curlMass, curl_sub_gradient]

theorem sub_gradient_axialPotential_eq_zero {x : ι → ZMod (L * N)}
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusAxialLink (univ : Finset ι).toList x = some l) :
    (Z - gradient (Pi.single · 1) (axialPotential (univ : Finset ι).toList Z)) l = 0 := by
  rw [Pi.sub_apply, gradient_axialPotential_of_torusAxialLink (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) Z hl, sub_self]

theorem torusBlockAverage_sub_gradient_axialPotential :
    torusBlockAverage L N
        (Z - gradient (Pi.single · 1) (axialPotential (univ : Finset ι).toList Z)) =
      torusBlockAverage L N Z := by
  have h : axialPotential (univ : Finset ι).toList Z ∘ torusBlockCenter L N = 0 :=
    funext (axialPotential_torusBlockCenter _ Z)
  rw [map_sub, torusBlockAverage_gradient, h, map_zero, sub_zero]

end Representative

/-! ### The block average on the slice -/

section Slice

variable (L) in
/-- The radius of the slice estimates: `axialRadius L d + d L + L`. -/
noncomputable def sliceRadius (d : ℕ) : ℝ := axialRadius L d + d * L + L

variable (L) in
/-- The constant of the block average on the slice: `2 (d L)² + 2 L R²`, `R = 2 d L + 2 L + 2`. -/
noncomputable def sliceBlockConstant (d : ℕ) : ℝ :=
  2 * ((d * L : ℕ) : ℝ) ^ 2 + L * (2 * (2 * d * L + 2 * L + 2 : ℝ) ^ 2)

/-- **The straight-line average of a locally controlled field**: if `|W l| ≤ K curlMass Z l r`,
then `|Q W c| ≤ L K curlMass Z (c z) (r + d L + L)`. -/
theorem abs_torusLineAverage_le_of_abs_le (Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    {W : LatticeLink (ι → ZMod (L * N)) ι → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hW : ∀ l, |W l| ≤ K * curlMass (L * N) Z l.site r) (c : LatticeLink (ι → ZMod N) ι) :
    |torusLineAverage L N W c| ≤
      L * K * curlMass (L * N) Z (torusBlockCenter L N c.site) (r + Fintype.card ι * L + L) := by
  set CM := curlMass (L * N) Z (torusBlockCenter L N c.site) (r + Fintype.card ι * L + L)
  rw [torusLineAverage_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun n hn ↦ ?_).trans (le_of_eq (sum_blockOffsets_inv_pow _))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pathSum_replicate]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn' := mem_blockOffsets.1 hn
  have hy : torusDist (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1)
      (torusBlockCenter L N c.site) ≤ Fintype.card ι * L := by
    rw [sum_zsmul_single_one]
    refine (torusDist_add_intCast_le _ n).trans ?_
    calc ∑ ν, ((n ν).natAbs : ℝ) ≤ ∑ _ν : ι, (L : ℝ) :=
          sum_le_sum fun ν _ ↦ by exact_mod_cast natAbs_le_of_mem_box hn' ν
      _ = Fintype.card ι * L := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc ∑ j ∈ range L, |W ⟨torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1 +
        j • Pi.single c.dir 1, c.dir⟩| ≤ ∑ _j ∈ range L, K * CM := by
        refine sum_le_sum fun j hj ↦ (hW _).trans (mul_le_mul_of_nonneg_left ?_ hK)
        refine curlMass_mono Z (a := Fintype.card ι * L + L) ?_ (by linarith)
        have hj' : (j : ℝ) ≤ L := by exact_mod_cast (mem_range.1 hj).le
        have := torusDist_add_nsmul_single_le
          (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1) j c.dir
        linarith [torusDist_triangle (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1 +
          j • (Pi.single c.dir 1 : ι → ZMod (L * N)))
          (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1) (torusBlockCenter L N c.site)]
    _ = L * K * CM := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- **The block average on the slice is local in the curl**: if `Q Z = 0` and `τ Z = 0`, then
`|Q_B Z c| ≤ sliceBlockConstant L d · curlMass Z (c z) (sliceRadius L d)` for the double-contour
block average `Q_B = torusBlockAverage`. -/
theorem abs_torusBlockAverage_le_of_slice {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hQ : torusLineAverage L N Z = 0) (hτ : torusAxialAverage L N Z = 0)
    (c : LatticeLink (ι → ZMod N) ι) :
    |torusBlockAverage L N Z c| ≤ sliceBlockConstant L (Fintype.card ι) *
      curlMass (L * N) Z (torusBlockCenter L N c.site) (sliceRadius L (Fintype.card ι)) := by
  obtain ⟨z, ν⟩ := c
  set d := Fintype.card ι
  set o := (univ : Finset ι).toList
  set φ := axialPotential o Z
  set Z' := Z - gradient (Pi.single · 1) φ
  set B := torusBlockAverage L N Z'
  set W := Z' - faceField L N B
  set R : ℝ := 2 * d * L + 2 * L + 2
  set ρ := sliceRadius L d
  have hR : 0 ≤ 2 * R ^ 2 := by positivity
  have hB : B = torusBlockAverage L N Z := torusBlockAverage_sub_gradient_axialPotential Z
  have hW : ∀ l, |W l| ≤ 2 * R ^ 2 * curlMass (L * N) Z l.site (axialRadius L d) := fun l ↦ by
    have h := abs_sub_faceField_le (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
      (fun _ _ hl ↦ sub_gradient_axialPotential_eq_zero Z hl) l
    rwa [curlMass_sub_gradient] at h
  have hsplit : torusLineAverage L N Z' = B + torusLineAverage L N W := by
    rw [show Z' = faceField L N B + W by simp only [W]; abel, map_add, torusLineAverage_faceField]
  have hZ' : torusLineAverage L N Z' = -gradient (Pi.single · 1) (torusSiteAverage L N φ) := by
    rw [map_sub, hQ, torusLineAverage_gradient, zero_sub]
  have hBc : B ⟨z, ν⟩ = -(torusSiteAverage L N φ (z + Pi.single ν 1) -
      torusSiteAverage L N φ z) - torusLineAverage L N W ⟨z, ν⟩ := by
    have := congrFun (hZ'.symm.trans hsplit) ⟨z, ν⟩
    simp only [Pi.neg_apply, gradient_apply, LatticeLink.target_mk, Pi.add_apply] at this
    linarith
  have hφ₁ := abs_torusSiteAverage_axialPotential_le hτ (z + Pi.single ν 1)
  have hφ₀ := abs_torusSiteAverage_axialPotential_le hτ z
  have hWc := abs_torusLineAverage_le_of_abs_le Z hR hW ⟨z, ν⟩
  have hdL : (0 : ℝ) ≤ d * L := by positivity
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hr : axialRadius L d = R + 2 + d * L := rfl
  have hm₁ : curlMass (L * N) Z (torusBlockCenter L N (z + Pi.single ν 1)) ((d * L : ℕ) + 2) ≤
      curlMass (L * N) Z (torusBlockCenter L N z) ρ := by
    refine curlMass_mono Z (a := L) ?_ ?_
    · rw [torusBlockCenter_add_single]
      exact torusDist_add_nsmul_single_le _ _ _
    · simp only [ρ, sliceRadius, hr]
      push_cast
      nlinarith
  have hm₀ : curlMass (L * N) Z (torusBlockCenter L N z) ((d * L : ℕ) + 2) ≤
      curlMass (L * N) Z (torusBlockCenter L N z) ρ := by
    refine curlMass_mono Z (a := 0) (by rw [torusDist_self]) ?_
    simp only [ρ, sliceRadius, hr]
    push_cast
    nlinarith
  have hmW : curlMass (L * N) Z (torusBlockCenter L N z) (axialRadius L d + d * L + L) =
      curlMass (L * N) Z (torusBlockCenter L N z) ρ := rfl
  rw [← hB, hBc]
  have hsq : (0 : ℝ) ≤ ((d * L : ℕ) : ℝ) ^ 2 := sq_nonneg _
  calc |-(torusSiteAverage L N φ (z + Pi.single ν 1) - torusSiteAverage L N φ z) -
        torusLineAverage L N W ⟨z, ν⟩|
      ≤ |torusSiteAverage L N φ (z + Pi.single ν 1)| + |torusSiteAverage L N φ z| +
          |torusLineAverage L N W ⟨z, ν⟩| := by
        have h1 := abs_sub (-(torusSiteAverage L N φ (z + Pi.single ν 1) -
          torusSiteAverage L N φ z)) (torusLineAverage L N W ⟨z, ν⟩)
        have h2 := abs_sub (torusSiteAverage L N φ (z + Pi.single ν 1))
          (torusSiteAverage L N φ z)
        rw [abs_neg] at h1
        linarith
    _ ≤ ((d * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z (torusBlockCenter L N z) ρ +
          ((d * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z (torusBlockCenter L N z) ρ +
          L * (2 * R ^ 2) * curlMass (L * N) Z (torusBlockCenter L N z) ρ := by
        gcongr
        · exact hφ₁.trans (mul_le_mul_of_nonneg_left hm₁ hsq)
        · exact hφ₀.trans (mul_le_mul_of_nonneg_left hm₀ hsq)
        · exact hWc
    _ = sliceBlockConstant L d * curlMass (L * N) Z (torusBlockCenter L N z) ρ := by
        simp only [sliceBlockConstant, R]
        ring

end Slice

/-! ### Coercivity on the slice -/

section Coercive

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem card_filter_site_eq_le {X : Type*} [Fintype X] [DecidableEq X] (y : X) :
    (#(univ.filter fun l : LatticeLink X ι ↦ l.site = y) : ℝ) ≤ Fintype.card ι := by
  have h := card_le_card_of_injOn (s := univ.filter fun l : LatticeLink X ι ↦ l.site = y)
    (t := (univ : Finset ι)) (fun l ↦ l.dir) (fun _ _ ↦ mem_coe.2 (mem_univ _))
    fun l hl l' hl' h ↦ by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hl hl'
      obtain ⟨x, μ⟩ := l
      obtain ⟨x', μ'⟩ := l'
      simp only at hl hl' h
      subst hl hl' h
      rfl
  rw [card_univ] at h
  exact_mod_cast h

theorem card_filter_torusBlockCenter_eq_le (y : ι → ZMod (L * N)) :
    (#(univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site = y) : ℝ) ≤
      Fintype.card ι := by
  have h := card_le_card_of_injOn
    (s := univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site = y)
    (t := (univ : Finset ι)) (fun c ↦ c.dir) (fun _ _ ↦ mem_coe.2 (mem_univ _))
    fun c hc c' hc' h ↦ by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
      obtain ⟨z, μ⟩ := c
      obtain ⟨z', μ'⟩ := c'
      simp only at hc hc' h
      have hz : z = z' := torusBlockCenter_injective (hc.trans hc'.symm)
      subst hz h
      rfl
  rw [card_univ] at h
  exact_mod_cast h

/-- The gradient of the axial potential is local in the curl:
`|∇ φ l| ≤ 2 (d L)² curlMass Z l (sliceRadius L d)`. -/
theorem abs_gradient_axialPotential_le {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hτ : torusAxialAverage L N Z = 0) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |gradient (Pi.single · 1) (axialPotential (univ : Finset ι).toList Z) l| ≤
      2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 *
        curlMass (L * N) Z l.site (sliceRadius L (Fintype.card ι)) := by
  set d := Fintype.card ι
  set φ := axialPotential (univ : Finset ι).toList Z
  set ρ := sliceRadius L d
  have hρ : ((d * L : ℕ) : ℝ) + 2 + (d * L + 1) ≤ ρ := by
    simp only [ρ, sliceRadius, axialRadius]
    push_cast
    have : (0 : ℝ) ≤ d * L := by positivity
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith
  have hpt : ∀ y, torusDist y l.site ≤ 1 →
      |φ y| ≤ ((d * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z l.site ρ := fun y hy ↦ by
    refine (abs_axialPotential_le hτ y).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine curlMass_mono Z (a := d * L + 1) ?_ hρ
    have := torusDist_torusBlockCenter_le (L := L) (N := N) y
    rw [torusDist_comm] at this
    linarith [torusDist_triangle (torusBlockCenter L N (torusBlockIndex L N y)) y l.site]
  have ht : torusDist (l.target (Pi.single · 1)) l.site ≤ 1 := by
    have := torusDist_add_nsmul_single_le l.site 1 l.dir
    simpa [LatticeLink.target] using this
  rw [gradient_apply]
  calc |φ (l.target (Pi.single · 1)) - φ l.site| ≤ |φ (l.target (Pi.single · 1))| + |φ l.site| :=
        abs_sub _ _
    _ ≤ ((d * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z l.site ρ +
        ((d * L : ℕ) : ℝ) ^ 2 * curlMass (L * N) Z l.site ρ :=
        add_le_add (hpt _ ht) (hpt _ (by rw [torusDist_self]; norm_num))
    _ = _ := by ring

variable (L) in
/-- **The constant of the slice coercivity**:
`2 C₁ + (4 L^d K² + 2 (2 (d L)²)²) d · d² V · V`, with `C₁ = axialCurlConstant L d`,
`K = sliceBlockConstant L d`, `V = torusBallVolume d (sliceRadius L d)`. -/
noncomputable def sliceCurlConstant (d : ℕ) : ℝ :=
  2 * axialCurlConstant L d +
    (4 * (L : ℝ) ^ d * sliceBlockConstant L d ^ 2 + 2 * (2 * ((d * L : ℕ) : ℝ) ^ 2) ^ 2) * d *
      ((d : ℝ) ^ 2 * torusBallVolume d (sliceRadius L d)) * torusBallVolume d (sliceRadius L d)

/-- **Coercivity on the axial slice, uniformly in the torus size**: a field `Z` with zero
straight-line average and `τ Z = 0` has `‖Z‖² ≤ C ‖curl Z‖²`, `C = sliceCurlConstant L d`. -/
theorem sum_sq_le_of_slice {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hQ : torusLineAverage L N Z = 0) (hτ : torusAxialAverage L N Z = 0) :
    ∑ l, Z l ^ 2 ≤ sliceCurlConstant L (Fintype.card ι) * ∑ p, curl (Pi.single · 1) Z p ^ 2 := by
  set d := Fintype.card ι
  set o := (univ : Finset ι).toList
  set φ := axialPotential o Z
  set Z' := Z - gradient (Pi.single · 1) φ
  set ρ := sliceRadius L d
  set V := torusBallVolume d ρ
  set S := ∑ p, curl (Pi.single · 1) Z p ^ 2
  have hV := torusBallVolume_nonneg d ρ
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hax := sum_sq_le_of_axial (L := L) (N := N) (A := Z') (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) (fun _ _ hl ↦ sub_gradient_axialPotential_eq_zero Z hl)
  rw [curl_sub_gradient, torusBlockAverage_sub_gradient_axialPotential] at hax
  have hQB := sum_sq_le_of_abs_le_curlMass (X := LatticeLink (ι → ZMod N) ι) Z
    (fun c ↦ torusBlockCenter L N c.site) (m := d) (K := sliceBlockConstant L d) (r := ρ)
    (f := torusBlockAverage L N Z) (fun y ↦ card_filter_torusBlockCenter_eq_le y)
    (fun c ↦ abs_torusBlockAverage_le_of_slice hQ hτ c)
  have hgrad := abs_gradient_axialPotential_le (L := L) (N := N) hτ
  have hG := sum_sq_le_of_abs_le_curlMass (X := LatticeLink (ι → ZMod (L * N)) ι) Z
    (fun l ↦ l.site) (m := d) (K := 2 * ((d * L : ℕ) : ℝ) ^ 2) (r := ρ)
    (f := gradient (Pi.single · 1) φ) (fun y ↦ card_filter_site_eq_le y) hgrad
  have hZ : ∀ l, Z l ^ 2 ≤ 2 * Z' l ^ 2 + 2 * gradient (Pi.single · 1) φ l ^ 2 := fun l ↦ by
    have e : Z l = Z' l + gradient (Pi.single · 1) φ l := by simp [Z']
    rw [e]
    nlinarith [sq_nonneg (Z' l - gradient (Pi.single · 1) φ l)]
  calc ∑ l, Z l ^ 2 ≤ ∑ l, (2 * Z' l ^ 2 + 2 * gradient (Pi.single · 1) φ l ^ 2) :=
        sum_le_sum fun l _ ↦ hZ l
    _ = 2 * ∑ l, Z' l ^ 2 + 2 * ∑ l, gradient (Pi.single · 1) φ l ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (axialCurlConstant L d * S + 2 * (L : ℝ) ^ d *
          (sliceBlockConstant L d ^ 2 * d * ((d : ℝ) ^ 2 * V) * V * S)) +
        2 * ((2 * ((d * L : ℕ) : ℝ) ^ 2) ^ 2 * d * ((d : ℝ) ^ 2 * V) * V * S) := by
        gcongr
        exact hax.trans (by gcongr)
    _ = sliceCurlConstant L d * S := by
        simp only [sliceCurlConstant, V, ρ]
        ring

variable (L) in
/-- The constant of the pointwise slice bound: `K + 2 R² + 2 (d L)²`,
`K = sliceBlockConstant L d`, `R = 2 d L + 2 L + 2`. -/
noncomputable def sliceSupConstant (d : ℕ) : ℝ :=
  sliceBlockConstant L d + 2 * (2 * d * L + 2 * L + 2 : ℝ) ^ 2 + 2 * ((d * L : ℕ) : ℝ) ^ 2

/-- **The slice is local in the curl**: a field `Z` with zero straight-line average and
`τ Z = 0` has `|Z l| ≤ sliceSupConstant L d · curlMass Z l (sliceRadius L d + d L)`. -/
theorem abs_le_of_slice {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hQ : torusLineAverage L N Z = 0) (hτ : torusAxialAverage L N Z = 0)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |Z l| ≤ sliceSupConstant L (Fintype.card ι) *
      curlMass (L * N) Z l.site (sliceRadius L (Fintype.card ι) + Fintype.card ι * L) := by
  set d := Fintype.card ι
  set φ := axialPotential (univ : Finset ι).toList Z
  set Z' := Z - gradient (Pi.single · 1) φ
  set B := torusBlockAverage L N Z
  set R : ℝ := 2 * d * L + 2 * L + 2
  set ρ := sliceRadius L d
  set CM := curlMass (L * N) Z l.site (ρ + d * L)
  have hdL : (0 : ℝ) ≤ d * L := by positivity
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hW : |Z' l - faceField L N B l| ≤ 2 * R ^ 2 * CM := by
    have h := abs_sub_faceField_le (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
      (fun _ _ hl ↦ sub_gradient_axialPotential_eq_zero Z hl) l
    rw [curlMass_sub_gradient, torusBlockAverage_sub_gradient_axialPotential] at h
    refine h.trans (mul_le_mul_of_nonneg_left (curlMass_mono Z (a := 0)
      (by rw [torusDist_self]) ?_) (by positivity))
    simp only [ρ, sliceRadius, axialRadius]
    linarith
  have hF : |faceField L N B l| ≤ sliceBlockConstant L d * CM := by
    have hK : 0 ≤ sliceBlockConstant L d := by unfold sliceBlockConstant; positivity
    have h := abs_torusBlockAverage_le_of_slice hQ hτ ⟨torusBlockIndex L N l.site, l.dir⟩
    have hm : curlMass (L * N) Z (torusBlockCenter L N (torusBlockIndex L N l.site)) ρ ≤ CM :=
      curlMass_mono Z (a := d * L) (by
        rw [torusDist_comm]; exact torusDist_torusBlockCenter_le l.site) le_rfl
    rw [faceField_apply]
    split_ifs
    · exact h.trans (mul_le_mul_of_nonneg_left hm hK)
    · rw [abs_zero]
      exact mul_nonneg hK (curlMass_nonneg _ _ _)
  have hG : |gradient (Pi.single · 1) φ l| ≤ 2 * ((d * L : ℕ) : ℝ) ^ 2 * CM :=
    (abs_gradient_axialPotential_le hτ l).trans (mul_le_mul_of_nonneg_left
      (curlMass_mono Z (a := 0) (by rw [torusDist_self]) (by linarith)) (by positivity))
  have e : Z l = (Z' l - faceField L N B l) + faceField L N B l +
      gradient (Pi.single · 1) φ l := by simp [Z']
  rw [e]
  calc |(Z' l - faceField L N B l) + faceField L N B l + gradient (Pi.single · 1) φ l|
      ≤ |Z' l - faceField L N B l| + |faceField L N B l| + |gradient (Pi.single · 1) φ l| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans (le_of_eq (by ring))
    _ ≤ 2 * R ^ 2 * CM + sliceBlockConstant L d * CM + 2 * ((d * L : ℕ) : ℝ) ^ 2 * CM := by
        gcongr
    _ = sliceSupConstant L d * CM := by
        simp only [sliceSupConstant, R]
        ring

/-- **The sup bound on the slice, uniformly in the torus size**: if `|curl Z| ≤ M`, then
`|Z l| ≤ sliceSupConstant L d · d² V · M`, `V = torusBallVolume d (sliceRadius L d + d L)`. -/
theorem abs_le_of_slice_of_abs_curl_le {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hQ : torusLineAverage L N Z = 0) (hτ : torusAxialAverage L N Z = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |curl (Pi.single · 1) Z p| ≤ M) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |Z l| ≤ sliceSupConstant L (Fintype.card ι) * ((Fintype.card ι : ℝ) ^ 2 *
      torusBallVolume (Fintype.card ι) (sliceRadius L (Fintype.card ι) + Fintype.card ι * L)) *
        M := by
  set r := sliceRadius L (Fintype.card ι) + Fintype.card ι * L
  have hK : 0 ≤ sliceSupConstant L (Fintype.card ι) := by
    unfold sliceSupConstant sliceBlockConstant
    positivity
  have hcm : curlMass (L * N) Z l.site r ≤
      ((Fintype.card ι : ℝ) ^ 2 * torusBallVolume (Fintype.card ι) r) * M := by
    calc curlMass (L * N) Z l.site r ≤
          ∑ _p ∈ univ.filter (fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦
            torusDist p.site l.site ≤ r), M := sum_le_sum fun p _ ↦ hM p
      _ = #(univ.filter (fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦
            torusDist p.site l.site ≤ r)) * M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_filter_torusDist_plaquette_le l.site r) hM0
  calc |Z l| ≤ sliceSupConstant L (Fintype.card ι) * curlMass (L * N) Z l.site r :=
        abs_le_of_slice hQ hτ l
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcm hK

end Coercive

/-! ### The coarse form on the slice -/

section CoarseForm

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sliceCurlConstant_nonneg (d : ℕ) : 0 ≤ sliceCurlConstant L d := by
  have h1 := axialCurlConstant_nonneg (L := L) d
  have h2 := torusBallVolume_nonneg d (sliceRadius L d)
  have h3 : 0 ≤ sliceBlockConstant L d := by unfold sliceBlockConstant; positivity
  unfold sliceCurlConstant
  positivity

/-- **The coarse form is coercive on the slice, uniformly in the torus size** (lattice units):
a unit field `Z` with zero straight-line average and `τ Z = 0` has
`L ^ (d k) ‖Z‖² ≤ C · L ^ (4 k) ⟨Z, Δ_k Z⟩`, `⟨Z, Δ_k Z⟩ = ‖curl H_k Z‖²`,
`C = sliceCurlConstant L d`. -/
theorem pow_mul_sum_sq_le_of_slice (k : ℕ) {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hQ : torusLineAverage L N Z = 0) (hτ : torusAxialAverage L N Z = 0) :
    (L : ℝ) ^ (Fintype.card ι * k) * ∑ l, Z l ^ 2 ≤ sliceCurlConstant L (Fintype.card ι) *
      ((L : ℝ) ^ (4 * k) *
        ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k Z) p ^ 2) := by
  have h1 := sum_sq_le_of_slice hQ hτ
  have hcurl : curl (Pi.single · 1) Z = iterPlaquetteAverage L (L * N) k
      (curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k Z)) := by
    rw [← curl_iterLineAverage, iterLineAverage_lineLandauMinimizer]
  have h2 := pow_mul_sum_sq_iterPlaquetteAverage_le (L := L) (N := L * N) k
    (curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k Z))
  rw [← hcurl] at h2
  have hC := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have hLd : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * k) := by positivity
  calc (L : ℝ) ^ (Fintype.card ι * k) * ∑ l, Z l ^ 2
      ≤ (L : ℝ) ^ (Fintype.card ι * k) *
          (sliceCurlConstant L (Fintype.card ι) * ∑ p, curl (Pi.single · 1) Z p ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hLd
    _ = sliceCurlConstant L (Fintype.card ι) *
          ((L : ℝ) ^ (Fintype.card ι * k) * ∑ p, curl (Pi.single · 1) Z p ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC

end CoarseForm

end LatticeGauge.Abelian
