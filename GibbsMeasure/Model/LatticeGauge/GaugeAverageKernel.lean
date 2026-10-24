/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.CellPathAverage
public import GibbsMeasure.Model.LatticeGauge.AxialEstimate
public import GibbsMeasure.Model.LatticeGauge.LargeField.Anchor

/-!
# The average of gauge transformations as an averaging kernel

The linear part at the background `U` of the `j`-step average of gauge transformations
(T. Bałaban, CMP 98 (1985), 17, (78)–(80); CMP 99 (1985), 389, (3.19)) is printed as
`(Q'_j(U) λ)(y) = ∑_{x ∈ B^j(y)} L^{-jd} R(U(Γ^{(j)}_{y,x})) λ(x)`, with the contour variable
`U(Γ^{(j)}_{y,x}) = Ū^{j-1}(Γ_{y, x_{j-1}}) ⋯ Ū(Γ_{x_2, x_1}) U(Γ_{x_1, x})` (CMP 98 (52)–(53)):
the transports along the axial contours from the centre of each block to the next finer block
containing `x`, by the averaged field of that level (`levelFieldN`). On the finest torus
`(ℤ/L^K N)^ι` of the tower:

* `averageStep o U i x`: the transport by the averaged field of level `i + 1` from the centre of
  the block of level `i` of `x` to the site of level `i + 1` of `x`, along the axial word of the
  order `o` (`pathEnd_averageStep`; covariance `averageStep_gaugeTransform`); its links stay in
  every block of `x` (`towerIndex_of_mem_pathLinks_averageStep`), so it is within `d L η` of `1`
  if those links are within `η` (`norm_averageStep_sub_one_le`);
* `averageFrame o U m x`: the contour variable of depth `m`, the product of the steps from level
  `K - m` to the finest level (covariance `averageFrame_gaugeTransform`: it transforms by the
  restricted gauge transformation at the site of level `K - m` of `x` and by `u(x)`), within
  `2 d² L^j a L^m + 8 π d (d + 1)² L^{2m} a` of `1` near a small block
  (`norm_averageFrame_sub_one_le_of_near`);
* `Multiscale.gaugeAverageKernel`: on the cell of layer `j` of a multiscale geometry on the
  finest torus, the contour variable of depth `j`; **an averaging kernel within
  `2 d (d + 4 π (d + 1)²) ε₀` of the axial cell sum** (`isAveragingKernel_gaugeAverageKernel`,
  `exists_norm_gaugeAverageKernel_sub_le`) when `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`,
  `C₀ ε₀ ≤ 1/3` and the plaquettes within `4 (d + 1) L ℓ(c)` of each corner `c` are within
  `ε₀ ℓ(c)^{-2}` of `1`; hence an averaging of the cells (`isCellAverage_gaugeAverageKernel`).
  The constant does not depend on `L`, `K` or the layer.
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}


/-! ### The steps and the frames of the average -/

section Frame

variable [NeZero L] [NeZero N] (o : List ι)

variable (A L N K) in
/-- **One step of the contour variable**: the transport by the averaged field of level `i + 1`
from the centre of the block of level `i` of `x` to the site of level `i + 1` of `x`, along the
axial word of the order `o` (CMP 98 (52)–(53): `Ū^{K-i-1}(Γ_{x_{i}, x_{i+1}})`). -/
noncomputable def averageStep (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (i : ℕ) (x : ι → ZMod (towerSize L N K)) : unitary A :=
  pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
    (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))

omit [Fintype ι] in
/-- **The step ends at the site of level `i + 1`.** -/
theorem pathEnd_averageStep [Finite ι] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {i : ℕ}
    (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K)) :
    pathEnd (Pi.single · (1 : ZMod (towerSize L N (i + 1))))
        (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
        (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))) =
      towerIndex L N K (i + 1) x := by
  have := Fintype.ofFinite ι
  have h := pathEnd_axialWord_of_nodup (e := fun μ ↦ Pi.single μ (1 : ZMod (L * towerSize L N i)))
    ho ho' (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))
  rw [sum_zsmul_single_one] at h
  refine h.trans ?_
  rw [← torusBlockIndex_towerIndex_succ hi x]
  exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := towerSize L N i)
    (towerIndex L N K (i + 1) x)

/-- **Covariance of one step**: under a gauge transformation `u` of the finest field, the step
from level `i` transforms by the restricted gauge transformations at the sites of levels `i` and
`i + 1` of `x`. -/
theorem averageStep_gaugeTransform (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    averageStep A L N K o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i x =
      levelGaugeN A L N K u i (towerIndex L N K i x) * averageStep A L N K o U i x *
        (levelGaugeN A L N K u (i + 1) (towerIndex L N K (i + 1) x))⁻¹ := by
  have h := pathHolonomy_gaugeTransform
    (e := fun μ ↦ Pi.single μ (1 : ZMod (towerSize L N (i + 1))))
    (U := levelFieldN A L N K U (i + 1)) (levelGaugeN A L N K u (i + 1))
    (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))
  rw [pathEnd_averageStep o ho ho' hi x] at h
  rw [averageStep, levelFieldN_gaugeTransform u U hi, h, averageStep,
    levelGaugeN_succ u (by omega) (towerIndex L N K i x)]

variable (A L N K) in
/-- **The contour variable of depth `m`** (CMP 98 (52)–(53), CMP 99 (3.19)):
`U(Γ^{(m)}_{y, x}) = Ū^{m-1}(Γ_{y, x_{K-m+1}}) ⋯ U(Γ_{x_{K-1}, x})`, the product of the steps from
level `K - m` down to the finest level `K`. -/
noncomputable def averageFrame (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    ℕ → (ι → ZMod (towerSize L N K)) → unitary A
  | 0 => fun _ ↦ 1
  | m + 1 => fun x ↦ averageStep A L N K o U (K - (m + 1)) x * averageFrame U m x

omit [NeZero L] [NeZero N] in
@[simp]
theorem averageFrame_zero (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (x : ι → ZMod (towerSize L N K)) : averageFrame A L N K o U 0 x = 1 :=
  rfl

omit [NeZero L] [NeZero N] in
theorem averageFrame_succ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) :
    averageFrame A L N K o U (m + 1) x =
      averageStep A L N K o U (K - (m + 1)) x * averageFrame A L N K o U m x :=
  rfl

/-- **Covariance of the contour variable**: under a gauge transformation `u` of the finest field,
the contour variable of depth `m ≤ K` transforms by the restricted gauge transformation at the
site of level `K - m` of `x` and by `u(x)`. -/
theorem averageFrame_gaugeTransform (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {m : ℕ} (hm : m ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    averageFrame A L N K o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) m x =
      levelGaugeN A L N K u (K - m) (towerIndex L N K (K - m) x) *
        averageFrame A L N K o U m x * (u x)⁻¹ := by
  induction m with
  | zero =>
    change (1 : unitary A) = levelGaugeN A L N K u K (towerIndex L N K K x) * 1 * (u x)⁻¹
    rw [towerIndex_self, levelGaugeN_self, mul_one, mul_inv_cancel]
  | succ m ih =>
    rw [averageFrame_succ, averageFrame_succ, ih (by omega),
      averageStep_gaugeTransform o ho ho' u U (by omega)]
    have e : K - (m + 1) + 1 = K - m := by omega
    rw [e]
    group

end Frame

/-! ### The steps inside the blocks -/

section Inside

variable [NeZero L] [NeZero N] {o : List ι}

omit [Fintype ι] in
/-- **The steps run inside the block**: both ends of every link of the step from level `i ≥ t`
of `x` lie in the block of level `t` of `x`. -/
theorem towerIndex_of_mem_pathLinks_averageStep [Finite ι] (ho : o.Nodup) {t i : ℕ}
    (hti : t ≤ i) (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K))
    {l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι}
    (hl : l ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
      (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))) :
    towerIndex L N (i + 1) t l.site = towerIndex L N K t x ∧
      towerIndex L N (i + 1) t (l.site + Pi.single l.dir 1) = towerIndex L N K t x := by
  have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho (towerIndex L N K i x)
    (fun ν ↦ torusBlockOffset_mem_box (towerIndex L N K (i + 1) x) ν) hl
  have hx : towerIndex L N i t (towerIndex L N K i x) = towerIndex L N K t x :=
    LargeField.towerIndex_towerIndex hti (by omega) x
  exact ⟨(towerIndex_succ_eq_towerIndex_torusBlockIndex hti _).trans
      ((congrArg (towerIndex L N i t) hb.1).trans hx),
    (towerIndex_succ_eq_towerIndex_torusBlockIndex hti _).trans
      ((congrArg (towerIndex L N i t) hb.2).trans hx)⟩

/-- **A step along small links is small**: if the links of level `i + 1` with both ends in the
block of level `t ≤ i` of `x` are within `η` of `1`, the step from level `i` of `x` is within
`d L η` of `1`. -/
theorem norm_averageStep_sub_one_le (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t i : ℕ} (hti : t ≤ i)
    (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      towerIndex L N (i + 1) t l.site = towerIndex L N K t x →
      towerIndex L N (i + 1) t (l.site + Pi.single l.dir 1) = towerIndex L N K t x →
      ‖((levelFieldN A L N K U (i + 1) l : unitary A) : A) - 1‖ ≤ η) :
    ‖((averageStep A L N K o U i x : unitary A) : A) - 1‖ ≤ Fintype.card ι * L * η := by
  rw [averageStep]
  refine (norm_pathHolonomy_sub_one_le (η := η) fun l hl ↦ ?_).trans ?_
  · obtain ⟨h1, h2⟩ := towerIndex_of_mem_pathLinks_averageStep ho hti hi x hl
    exact h l h1 h2
  · have hlen := length_axialWord_le ho ho' (L := L)
      (fun ν ↦ natAbs_torusBlockOffset_le (towerIndex L N K (i + 1) x) ν)
    have h' : ((axialWord o (torusBlockOffset L (towerSize L N i)
        (towerIndex L N K (i + 1) x))).length : ℝ) ≤ Fintype.card ι * L := by
      exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right h' hη

/-- **The contour variable near a small block** (the composite bound of CMP 98 (1985), 17,
(124)–(125), localised): under the hypotheses of `norm_levelFieldN_sub_one_le_of_near`, for
`x` in the block of level `K - j` of `c` and `m ≤ j`, the contour variable of depth `m` is
within `2 d² L^j a L^m + 8 π d (d + 1)² L^{2m} a` of `1`. -/
theorem norm_averageFrame_sub_one_le_of_near (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {ε₀ a : ℝ} (ha : 0 ≤ a) (hLa : (L : ℝ) ^ (2 * j) * a = ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a)
    (hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖((V l : unitary A) : A) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * a)
    (x : ι → ZMod (towerSize L N K))
    (hx : towerIndex L N K (K - j) x = towerIndex L N K (K - j) c) {m : ℕ} (hm : m ≤ j) :
    ‖((averageFrame A L N K o V m x : unitary A) : A) - 1‖ ≤
      2 * Fintype.card ι ^ 2 * ((L : ℝ) ^ j * a) * (L : ℝ) ^ m +
        2 * Fintype.card ι * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ (2 * m) * a) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  induction m with
  | zero =>
    rw [averageFrame_zero, OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  | succ m ih =>
    rw [averageFrame_succ]
    have h := CStarRing.norm_coe_unitary_mul_mul_sub_one_le
      (averageStep A L N K o V (K - (m + 1)) x) (averageFrame A L N K o V m x) 1
    rw [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h
    refine h.trans ?_
    have hstep := norm_averageStep_sub_one_le ho ho' V (t := K - j) (i := K - (m + 1))
      (by omega) (by omega) x (by positivity) fun l h1 h2 ↦
        norm_levelFieldN_sub_one_le_of_near hL hN V c hjK ha hLa hC hp hfine (by omega)
          (by omega) l (h1.trans hx) (h2.trans hx)
    rw [show K - (K - (m + 1) + 1) = m by omega] at hstep
    have h2 := ih (by omega)
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hX0 : 0 ≤ (L : ℝ) ^ (2 * m) * a := by positivity
    have hY0 : 0 ≤ (L : ℝ) ^ j * a := by positivity
    have hC₁ : (0 : ℝ) ≤ 4 * π * (Fintype.card ι + 1) ^ 2 := by positivity
    have f1 : 2 * (L : ℝ) ^ m ≤ (L : ℝ) ^ m * L := by
      have := pow_nonneg hL0 m
      nlinarith
    have f2 : 1 + (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have g1 := mul_le_mul_of_nonneg_left f1
      (by positivity : (0 : ℝ) ≤ Fintype.card ι ^ 2 * ((L : ℝ) ^ j * a))
    have g2 := mul_le_mul_of_nonneg_left f2
      (by positivity : (0 : ℝ) ≤ Fintype.card ι * (4 * π * (Fintype.card ι + 1) ^ 2) *
        ((L : ℝ) ^ (2 * m) * a))
    rw [pow_succ (L : ℝ) m, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add (L : ℝ) (2 * m) 2]
    nlinarith

end Inside

/-! ### The kernel of the average of gauge transformations -/

namespace Multiscale

omit [LinearOrder ι] in
/-- The plaquettes of a box of side `ℓ` lie within `d ℓ` of its corner. -/
theorem torusDist_site_le_of_inCornerBox [LT ι] {n : ℕ} [NeZero n]
    {p : LatticePlaquette (ι → ZMod n) ι} {c : ι → ZMod n} {ℓ : ℕ} (hp : p.InCornerBox c ℓ) :
    torusDist p.site c ≤ Fintype.card ι * ℓ := by
  classical
  obtain ⟨i, hi, -, -⟩ := hp
  have h := Abelian.torusDist_add_intCast_le c (fun ν ↦ ((i ν : ℕ) : ℤ))
  have e : (c + fun ν ↦ ((((i ν : ℕ) : ℤ)) : ZMod n)) = p.site := by
    rw [← hi]
    funext ν
    simp [cornerBoxSite]
  rw [e] at h
  refine h.trans ?_
  calc ∑ ν, ((((i ν : ℕ) : ℤ)).natAbs : ℝ) ≤ ∑ _ν : ι, (ℓ : ℝ) :=
        sum_le_sum fun ν _ ↦ by
          rw [Int.natAbs_natCast]
          exact_mod_cast (i ν).2.le
    _ = Fintype.card ι * ℓ := by simp

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

omit [DecidableEq κ] in
variable (L N K) in
/-- **The kernel of the average of gauge transformations** (T. Bałaban, CMP 98 (1985), 17,
(78)–(80); CMP 99 (1985), 389, (3.19), in the normalisation of the cell sum): on the cell of `c`,
of layer `j`, the contour variable `U(Γ^{(j)}_{y, x})` of depth `j` (`averageFrame`) from the
centre `y` of the block of level `K - j` to `x`. -/
noncomputable def gaugeAverageKernel [NeZero L] [NeZero N] (o : List ι) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c x : ι → ZMod (towerSize L N K)) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  averageFrame _ L N K o U (layer k Ω c) x

omit [DecidableEq κ] in
/-- **The kernel of the average of gauge transformations is the axial transport up to one unitary
and `C ε₀`**, `C = 2 d (d + 4 π (d + 1)²)`. On the tower of tori of sides `L^K N`, `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `k ≤ K`, with `C₀ ε₀ ≤ 1/3` (`C₀ = 432 κ²`,
`κ = π (d + 1) (2 d + 3)`, the constant of Proposition 1), if the plaquettes within
`4 (d + 1) L ℓ(c)` of the corner `c` of a cell are within `ε₀ ℓ(c)^{-2}` of `1`, there is one
unitary `W` with `‖M c x - W T(x)‖ ≤ C ε₀` on the cell, `M` the kernel and `T` the axial
transport from the corner.

Proof. In the axial gauge `u` of the box of the cell (`exists_cornerBoxAxialGauge`) the links of
the box are within `d ε₀ ℓ⁻¹` of `1` (`norm_sub_one_le_of_cornerBoxTransport_eq_one`), so the
contour variable in that gauge is within `C ε₀` of `1` (`norm_averageFrame_sub_one_le_of_near`).
By covariance (`averageFrame_gaugeTransform`) the kernel is `G⁻¹ M_u(c, x) u(x)` and the axial
transport is `u(x)`, `G` the restricted gauge transformation at the block of the cell; `W = G⁻¹`.
-/
theorem exists_norm_gaugeAverageKernel_sub_le [NeZero L] [NeZero N] {o : List ι}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) :
    ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ), ∀ x, layerCorner L k Ω x = c →
      ‖gaugeAverageKernel L N K o k Ω U c x -
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
            ((layerTransport o L k Ω U x : unitary _) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ ≤
        2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀ := by
  obtain ⟨hL1, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := by omega
  have hjK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hscale : layerScale L k Ω c = (L : ℝ) ^ layer k Ω c := rfl
  have hℓR : (0 : ℝ) < (L : ℝ) ^ layer k Ω c := pow_pos (by exact_mod_cast hL0) _
  have hN2 : 2 ≤ N := by
    have h1 : L * 1 < L * N := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hℓn : L ^ layer k Ω c < towerSize L N K := by
    refine lt_of_lt_of_eq ?_ (towerSize_eq L N K).symm
    calc L ^ layer k Ω c ≤ L ^ K := Nat.pow_le_pow_right hL0 hjK
      _ < L ^ K * N := by
          have := pow_pos hL0 K
          nlinarith
  -- the cell is the block of level `K - j`
  have hcell : ∀ x, layerCorner L k Ω x = c ↔
      towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c := by
    intro x
    rw [layerCorner_eq_iff hL0 hΩ hblock hc, towerIndex_eq_iff (by omega),
      show K - (K - layer k Ω c) = layer k Ω c by omega]
  -- the axial gauge of the box of the cell
  obtain ⟨u, hu₁, hu⟩ := exists_cornerBoxAxialGauge ho ho' hℓn.le c U
  have hT : ∀ x, layerCorner L k Ω x = c → layerTransport o L k Ω U x = u x := fun x hx ↦ by
    have hTu : ∀ i : ι → Fin (L ^ layer k Ω c),
        cornerBoxTransport o U c i = u (cornerBoxSite c i) := fun i ↦ by
      have h := hu i
      rw [cornerBoxTransport_gaugeTransform ho ho', hu₁, one_mul, mul_inv_eq_one] at h
      exact h
    have hx' := cornerBoxSite_cellOffset hL0 hΩ hblock hc hx
    rw [← hx', layerTransport_cornerBoxSite U hL0 hLn hΩ hblock hc, hTu]
  have hVp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p :
            unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ := fun p ↦
    norm_plaquetteHolonomy_gaugeTransform_sub_one u U p
  have hbox : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p :
            unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2 := fun p hp ↦ by
    rw [hVp]
    refine hU p ((torusDist_site_le_of_inCornerBox hp).trans ?_)
    rw [hscale]
    push_cast
    have : (0 : ℝ) ≤ Fintype.card ι * (L : ℝ) ^ layer k Ω c := by positivity
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  -- the fine links inside the cell in the axial gauge
  have hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - layer k Ω c) l.site = towerIndex L N K (K - layer k Ω c) c →
      towerIndex L N K (K - layer k Ω c) (l.site + Pi.single l.dir 1) =
        towerIndex L N K (K - layer k Ω c) c →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Fintype.card ι * (L : ℝ) ^ layer k Ω c * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) := by
    intro l h1 h2
    have hs1 := cornerBoxSite_cellOffset hL0 hΩ hblock hc ((hcell l.site).2 h1)
    have hs2 := cornerBoxSite_cellOffset hL0 hΩ hblock hc ((hcell _).2 h2)
    have hlt : (cellOffset hL0 k Ω c l.site l.dir : ℕ) + 1 < L ^ layer k Ω c := by
      have e := congrFun hs2 l.dir
      have e1 := congrFun hs1 l.dir
      simp only [cornerBoxSite, Pi.add_apply, Pi.single_eq_same] at e e1
      have e' : (((cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir : ℕ)) :
          ZMod (towerSize L N K)) =
          (((cellOffset hL0 k Ω c l.site l.dir : ℕ) + 1 : ℕ) : ZMod (towerSize L N K)) := by
        push_cast
        linear_combination e - e1
      have h2lt : (cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir : ℕ) <
          towerSize L N K := (cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir).2.trans hℓn
      have h1lt : (cellOffset hL0 k Ω c l.site l.dir : ℕ) + 1 < towerSize L N K :=
        lt_of_le_of_lt (cellOffset hL0 k Ω c l.site l.dir).2 hℓn
      have e'' := congrArg ZMod.val e'
      rw [ZMod.val_natCast_of_lt h2lt, ZMod.val_natCast_of_lt h1lt] at e''
      have h3 := (cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir).2
      omega
    have hl : l = ⟨cornerBoxSite c (cellOffset hL0 k Ω c l.site), l.dir⟩ := by rw [hs1]
    rw [hl]
    have hδ : 0 ≤ ε₀ / layerScale L k Ω c ^ 2 := by rw [hscale]; positivity
    have h := norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hbox hδ hu _ hlt
    rw [hscale] at h
    exact_mod_cast h
  -- the contour variable in the axial gauge, and covariance
  have hLa : (L : ℝ) ^ (2 * layer k Ω c) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) = ε₀ := by
    rw [pow_mul']
    field_simp
  refine ⟨(levelGaugeN _ L N K u (K - layer k Ω c)
    (towerIndex L N K (K - layer k Ω c) c))⁻¹, fun x hx ↦ ?_⟩
  have hxt := (hcell x).1 hx
  have hframe := norm_averageFrame_sub_one_le_of_near ho ho' hL hN
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c hjK
    (by positivity) hLa hC (fun p hp ↦ by
      rw [hVp]
      have h := hU p (by rw [hscale]; exact hp)
      rwa [hscale] at h) hfine x hxt le_rfl
  have hcov := averageFrame_gaugeTransform o ho ho' u U hjK x
  rw [hxt] at hcov
  have hF : averageFrame _ L N K o U (layer k Ω c) x =
      (levelGaugeN _ L N K u (K - layer k Ω c) (towerIndex L N K (K - layer k Ω c) c))⁻¹ *
        averageFrame _ L N K o
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          (layer k Ω c) x * u x := by
    rw [hcov]
    group
  rw [gaugeAverageKernel, hT x hx, hF]
  have e : ((((levelGaugeN _ L N K u (K - layer k Ω c)
      (towerIndex L N K (K - layer k Ω c) c))⁻¹ *
        averageFrame _ L N K o
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          (layer k Ω c) x * u x : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) -
      (((levelGaugeN _ L N K u (K - layer k Ω c)
        (towerIndex L N K (K - layer k Ω c) c))⁻¹ : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
        ((u x : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
      (((levelGaugeN _ L N K u (K - layer k Ω c)
        (towerIndex L N K (K - layer k Ω c) c))⁻¹ : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
        (((averageFrame _ L N K o
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          (layer k Ω c) x : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1) *
        ((u x : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_sub, mul_one, sub_mul]
  rw [e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  refine hframe.trans (le_of_eq ?_)
  have hℓ0 : ((L : ℝ) ^ layer k Ω c) ≠ 0 := hℓR.ne'
  rw [pow_mul']
  field_simp

omit [DecidableEq κ] in
/-- **The average of gauge transformations is an averaging kernel** (T. Bałaban,
CMP 98 (1985), 17, (78)–(80), (124)–(125); CMP 99 (1985), 389, (3.19)) within
`2 d (d + 4 π (d + 1)²) ε₀` of the axial cell sum, under the hypotheses of
`exists_norm_gaugeAverageKernel_sub_le` on every cell. -/
theorem isAveragingKernel_gaugeAverageKernel [NeZero L] [NeZero N] {o : List ι}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) :
    IsAveragingKernel o L k Ω U (gaugeAverageKernel L N K o k Ω U)
      (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) where
  norm_le _ _ := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [gaugeAverageKernel, Unitary.norm_map, one_mul]
  near c hc := exists_norm_gaugeAverageKernel_sub_le hgeom hkK hL hN ho ho' hε₀ hC hc (hU c hc)

/-- **The average of gauge transformations is an averaging of the cells** with lower bound
`cellBound d θ a ε₀ / 2 - a (C ε₀)²`, `C = 2 d (d + 4 π (d + 1)²)`, under the hypotheses of
`isAveragingKernel_gaugeAverageKernel` (`IsAveragingKernel.isCellAverage`). -/
theorem isCellAverage_gaugeAverageKernel [NeZero L] [NeZero N] {o : List ι}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) :
    IsCellAverage L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K o k Ω U)) a
      (cellBound (Fintype.card ι) θ a ε₀ / 2 - a *
        (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) ^ 2) := by
  refine (isAveragingKernel_gaugeAverageKernel hgeom hkK hL hN ho ho' hε₀ hC hU).isCellAverage
    hgeom ho ho' hε₀ (fun c hc p hp ↦ hU c hc p ?_) hθ hθ1 ha
  refine (torusDist_site_le_of_inCornerBox hp).trans ?_
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ layer k Ω c := by positivity
  have hd : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by nlinarith
  rw [layerScale]
  push_cast
  exact mul_le_mul_of_nonneg_right hd hP

end Multiscale

end LatticeGauge
