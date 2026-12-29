/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FlatPath
public import GibbsMeasure.Model.LatticeGauge.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.AxialGauge

/-!
# Abelian gauge fields: path sums, curl and the linear block average

A real field `A : LatticeLink X ι → ℝ` on the links of a lattice with unit steps `e` is an
abelian gauge field (a field with values in the Lie algebra `ℝ` of `U(1)`); `ofAdd ∘ A` is the
corresponding `Multiplicative ℝ`-valued field of `GibbsMeasure.Model.LatticeGauge.Basic`, and
every statement below is the additive reading of a statement about transports.

* `pathSum e A x w`: the sum of `A` along the path with word `w` from `x`
  (`pathSum_eq_toAdd_pathHolonomy`), for a field `A` with values in any additive commutative
  group `M` (`pathSumₗ R e x w`: the `R`-linear map, `M` an `R`-module; the path-sum section and
  `pathSum_replicate` hold at every `M`, the statements below them at `M = ℝ`); `gradient e` and
  `curl e` are the cubical coboundaries in degrees `0` and `1` (`gradient_apply_eq_coboundary`,
  `curl_apply_eq_coboundary`), with `pathSum_gradient` (telescoping) and `curl_gradient`.
* **Closed fields** (`curl e A = 0`) have zero sum along every word closing in `ℤ^ι`
  (`pathSum_eq_zero_of_curl_eq_zero`, from `pathHolonomy_eq_one_of_flat`), hence equal sums along
  paths with the same ends in `ℤ^ι` and in `X` (`pathSum_eq_of_pathEnd_eq_of_curl_eq_zero`); on a
  torus this needs no condition on the topology.
* `blockAverage e L A y μ`: the flat linearisation of the double-contour block average of
  `GibbsMeasure.Model.LatticeGauge.BlockAverage` (CMP 109 (0.4)): the weighted sums of `A` around
  the loops `blockLoopWord L μ Γ Γ'` plus the sum along the straight path from `y` to `y + L e μ`.
  It is gauge covariant, `Q (∇λ) = λ (y + L e μ) - λ y` (`blockAverage_gradient`), and for a closed
  field it is the straight sum (`blockAverage_of_curl_eq_zero`).

On the torus `(ℤ/LN)^ι`, blocked to `(ℤ/N)^ι`:

* `torusBlockAverage L N` is the linear block-averaging map, `Q (∇λ) = ∇(λ ∘ centres)`
  (`torusBlockAverage_gradient`), and it maps closed fields to closed fields
  (`curl_torusBlockAverage_of_curl_eq_zero`).
* `faceField L N B` is `B (z, μ)` on the links crossing the face of the block `z` in the
  direction `μ` and `0` elsewhere; it vanishes on the axial trees and is a right inverse of the
  block average, `Q (faceField B) = B` (`torusBlockAverage_faceField`): every straight path of `L`
  steps crosses one face, every contour stays inside its block.
* `axialPotential o A` is the sum of `A` along the axial contours; `A - ∇(axialPotential o A)`
  vanishes on the axial trees and has the same block average (`exists_axialGauge`).
* **A closed field in axial gauge is the face field of its block average**
  (`eq_faceField_of_curl_eq_zero`): on a link inside a block, compare with the contour to its
  end; across a face, with the straight path between the centres. Hence the **nondegeneracy** of
  the axial gauge, `curl A = 0`, `A = 0` on the trees and `Q A = 0` force `A = 0`
  (`eq_zero_of_curl_eq_zero`), and a closed field with `Q A = 0` is the gradient of a potential
  vanishing at the block centres (`exists_eq_gradient_of_curl_eq_zero`).

T. Bałaban, CMP 95 (1984), (1.10)–(1.14) uses the last three items for the axial gauge of its
single-contour average without proof (the Gaussian identity is "easily seen"). Everything here
is stated for the double-contour average of the carrier; only linearity, gauge covariance, the
face field and the absence of flux through loops are used, which the single-contour average
shares.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {X ι : Type*}

/-! ### Path sums -/

section PathSum

variable [AddGroup X] (e : ι → X) {M : Type*} [AddCommGroup M]

/-- The sum of a field with values in an additive commutative group `M` on the links along the
path with word `w` from `x`: `A` along the links traversed forward and `-A` along those traversed
backward. At `M = ℝ` it is the real abelian path sum; at `M = 𝔤ᶜ` (a complex matrix algebra) it
is the oriented sum `a(Γ)` of a Lie-algebra-valued field along a path. -/
def pathSum (A : LatticeLink X ι → M) : X → List (ι × Bool) → M
  | _, [] => 0
  | x, s :: w => (if s.2 then A ⟨x, s.1⟩ else -A ⟨x - e s.1, s.1⟩) +
      pathSum A (stepTarget e x s) w

variable {e}

@[simp]
theorem pathSum_nil (A : LatticeLink X ι → M) (x : X) : pathSum e A x [] = 0 :=
  rfl

theorem pathSum_cons (A : LatticeLink X ι → M) (x : X) (s : ι × Bool) (w : List (ι × Bool)) :
    pathSum e A x (s :: w) = (if s.2 then A ⟨x, s.1⟩ else -A ⟨x - e s.1, s.1⟩) +
      pathSum e A (stepTarget e x s) w :=
  rfl

/-- A bound on the traversed links bounds the path sum by the number of steps. -/
theorem norm_pathSum_le {E : Type*} [SeminormedAddCommGroup E] {A : LatticeLink X ι → E} {x : X}
    {w : List (ι × Bool)} {ε : ℝ} (hA : ∀ l ∈ pathLinks e x w, ‖A l‖ ≤ ε) :
    ‖pathSum e A x w‖ ≤ w.length * ε := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at hA
    rw [pathSum_cons]
    have hs : ‖if s.2 then A ⟨x, s.1⟩ else -A ⟨x - e s.1, s.1⟩‖ ≤ ε := by
      simpa only [stepLink, apply_ite, norm_neg] using hA.1
    have := (norm_add_le _ _).trans (add_le_add hs (ih hA.2))
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm] using this

/-- The path sum is the additive form of the transport of the field `ofAdd ∘ A`. -/
theorem pathSum_eq_toAdd_pathHolonomy (A : LatticeLink X ι → M) (x : X) (w : List (ι × Bool)) :
    pathSum e A x w =
      Multiplicative.toAdd (pathHolonomy e (fun l ↦ Multiplicative.ofAdd (A l)) x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathSum_cons, ih, pathHolonomy_cons, toAdd_mul]
    rfl

theorem pathSum_add (A B : LatticeLink X ι → M) (x : X) (w : List (ι × Bool)) :
    pathSum e (A + B) x w = pathSum e A x w + pathSum e B x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathSum_cons, ih, Pi.add_apply]
    split_ifs <;> abel

theorem pathSum_smul {R : Type*} [Monoid R] [DistribMulAction R M] (c : R)
    (A : LatticeLink X ι → M) (x : X) (w : List (ι × Bool)) :
    pathSum e (c • A) x w = c • pathSum e A x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathSum_cons, ih, Pi.smul_apply, smul_add]
    split_ifs <;> simp [smul_neg]

@[simp]
theorem pathSum_zero (x : X) (w : List (ι × Bool)) :
    pathSum e (0 : LatticeLink X ι → M) x w = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => simp [pathSum_cons, ih]

/-- The path sum as an `R`-linear map of the field, for an `R`-module `M`. -/
def pathSumₗ (R : Type*) [Semiring R] [Module R M] (e : ι → X) (x : X) (w : List (ι × Bool)) :
    (LatticeLink X ι → M) →ₗ[R] M where
  toFun A := pathSum e A x w
  map_add' A B := pathSum_add A B x w
  map_smul' c A := pathSum_smul c A x w

@[simp]
theorem pathSumₗ_apply (R : Type*) [Semiring R] [Module R M] (e : ι → X) (x : X)
    (w : List (ι × Bool)) (A : LatticeLink X ι → M) : pathSumₗ R e x w A = pathSum e A x w :=
  rfl

theorem pathSum_append (A : LatticeLink X ι → M) (x : X) (w₁ w₂ : List (ι × Bool)) :
    pathSum e A x (w₁ ++ w₂) = pathSum e A x w₁ + pathSum e A (pathEnd e x w₁) w₂ := by
  simp only [pathSum_eq_toAdd_pathHolonomy, pathHolonomy_append, toAdd_mul]

theorem pathSum_invRev (A : LatticeLink X ι → M) (x : X) (w : List (ι × Bool)) :
    pathSum e A (pathEnd e x w) (FreeGroup.invRev w) = -pathSum e A x w := by
  simp only [pathSum_eq_toAdd_pathHolonomy, pathHolonomy_invRev, toAdd_inv]

/-- The links traversed, with signs: a path sum depends on the field only on `pathLinks`. -/
theorem pathSum_congr {A B : LatticeLink X ι → M} {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, A l = B l) : pathSum e A x w = pathSum e B x w := by
  simp only [pathSum_eq_toAdd_pathHolonomy]
  rw [pathHolonomy_congr (V := fun l ↦ Multiplicative.ofAdd (B l)) fun l hl ↦ by rw [h l hl]]

end PathSum

/-! ### Gradients and curls -/

section Cochains

variable [AddCommGroup X] {e : ι → X}

variable (e) in
/-- The lattice gradient of a function on the sites: `(∇λ)(x → x + e μ) = λ (x + e μ) - λ x`. -/
def gradient : (X → ℝ) →ₗ[ℝ] LatticeLink X ι → ℝ where
  toFun χ l := fwdDiff (e l.dir) χ l.site
  map_add' χ ψ := by ext l; simp [fwdDiff, add_sub_add_comm]
  map_smul' c χ := by ext l; simp [fwdDiff, mul_sub]

theorem gradient_apply (χ : X → ℝ) (l : LatticeLink X ι) :
    gradient e χ l = χ (l.target e) - χ l.site :=
  rfl

/-- **The path sum of a gradient telescopes**: `∑_w ∇λ = λ (end) - λ (start)`. -/
theorem pathSum_gradient (χ : X → ℝ) (x : X) (w : List (ι × Bool)) :
    pathSum e (gradient e χ) x w = χ (pathEnd e x w) - χ x := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathSum_cons, ih, pathEnd_cons]
    obtain ⟨μ, _ | _⟩ := s <;>
      simp [gradient_apply, LatticeLink.target, stepTarget, sub_add_cancel]

/-- The sum along the straight path of `k` steps along `μ` from `y`. -/
theorem pathSum_replicate {M : Type*} [AddCommGroup M] (A : LatticeLink X ι → M) (y : X) (μ : ι)
    (k : ℕ) :
    pathSum e A y (List.replicate k (μ, true)) = ∑ j ∈ range k, A ⟨y + j • e μ, μ⟩ := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have h (j : ℕ) : y + e μ + j • e μ = y + (j + 1) • e μ := by rw [succ_nsmul]; abel
    rw [List.replicate_succ, pathSum_cons, ih, Finset.sum_range_succ']
    simp only [stepTarget, ite_true, h, zero_smul, add_zero]
    exact add_comm _ _

variable [LinearOrder ι]

variable (e) in
/-- The lattice curl of a field on the links, on the plaquettes:
`(curl A)(x; μ < ν) = A(x, μ) + A(x + e μ, ν) - A(x + e ν, μ) - A(x, ν)`. -/
noncomputable def curl : (LatticeLink X ι → ℝ) →ₗ[ℝ] LatticePlaquette X ι → ℝ :=
  LatticeGauge.curlₗ ℝ e

theorem curl_apply (A : LatticeLink X ι → ℝ) (p : LatticePlaquette X ι) :
    curl e A p = A ⟨p.site, p.dir1⟩ + A ⟨p.site + e p.dir1, p.dir2⟩ -
      A ⟨p.site + e p.dir2, p.dir1⟩ - A ⟨p.site, p.dir2⟩ :=
  LatticeGauge.curl_apply e A p

/-- The curl is the additive form of the plaquette holonomy of `ofAdd ∘ A`. -/
theorem curl_eq_toAdd_plaquetteHolonomy (A : LatticeLink X ι → ℝ) (p : LatticePlaquette X ι) :
    curl e A p =
      Multiplicative.toAdd (plaquetteHolonomy e (fun l ↦ Multiplicative.ofAdd (A l)) p) := by
  simp only [curl_apply, plaquetteHolonomy, squareHolonomy, toAdd_mul, toAdd_inv, toAdd_ofAdd]
  ring

/-- The gradient is the cubical coboundary in degree `0`. -/
theorem gradient_apply_eq_coboundary [Fintype ι] (χ : X → ℝ) (l : LatticeLink X ι) :
    gradient e χ l = CubicalCochain.coboundary e 0 (χ ∘ CubicalCell.vertexEquiv.symm)
      (LatticeLink.equivCubicalCell l) := by
  have h (x : X) : CubicalCell.vertexEquiv.symm (CubicalCell.vertexEquiv (ι := ι) x) = x :=
    Equiv.symm_apply_apply _ x
  rw [LatticeLink.equivCubicalCell_apply, CubicalCochain.coboundary_zero_apply, gradient_apply]
  simp only [Function.comp_apply, h, LatticeLink.target]

/-- The curl is the cubical coboundary in degree `1`. -/
theorem curl_apply_eq_coboundary [Fintype ι] (A : LatticeLink X ι → ℝ)
    (p : LatticePlaquette X ι) :
    curl e A p = CubicalCochain.coboundary e 1 (A ∘ LatticeLink.equivCubicalCell.symm)
      (LatticePlaquette.equivCubicalCell p) := by
  have h (x : X) (μ : ι) :
      LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (x, μ)) = ⟨x, μ⟩ := by
    rw [Equiv.symm_apply_eq, LatticeLink.equivCubicalCell_apply]
  rw [LatticePlaquette.equivCubicalCell_apply, CubicalCochain.coboundary_one_apply, curl_apply]
  simp only [Function.comp_apply, h]

/-- **The curl of a gradient vanishes** (gauge invariance of the curl). -/
@[simp]
theorem curl_gradient (χ : X → ℝ) : curl e (gradient e χ) = 0 := by
  ext p
  simp only [curl_apply, gradient_apply, LatticeLink.target, Pi.zero_apply]
  rw [add_right_comm p.site (e p.dir1) (e p.dir2)]
  ring

/-- **A closed field has zero sum along every word that closes in `ℤ^ι`.** -/
theorem pathSum_eq_zero_of_curl_eq_zero {A : LatticeLink X ι → ℝ}
    (hA : curl e A = 0) {w : List (ι × Bool)}
    (hw : pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w = 0) (x : X) : pathSum e A x w = 0 := by
  rw [pathSum_eq_toAdd_pathHolonomy, pathHolonomy_eq_one_of_flat (fun p ↦ ?_) hw, toAdd_one]
  have := congrFun hA p
  rw [curl_eq_toAdd_plaquetteHolonomy, Pi.zero_apply] at this
  exact Multiplicative.toAdd.injective (by rw [this, toAdd_one])

/-- **A closed field has equal sums along paths with the same ends in `ℤ^ι` and in `X`.** -/
theorem pathSum_eq_of_pathEnd_eq_of_curl_eq_zero {A : LatticeLink X ι → ℝ} (hA : curl e A = 0)
    {w w' : List (ι × Bool)}
    (h : pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w =
      pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w') {x : X}
    (hx : pathEnd e x w = pathEnd e x w') : pathSum e A x w = pathSum e A x w' := by
  have hc : pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 (w ++ FreeGroup.invRev w') = 0 := by
    rw [pathEnd_append, h, pathEnd_invRev]
  have h0 := pathSum_eq_zero_of_curl_eq_zero hA hc x
  rw [pathSum_append, hx, pathSum_invRev] at h0
  linarith

/-- **A closed field has equal sums along rearranged paths.** -/
theorem pathSum_eq_of_perm_of_curl_eq_zero {A : LatticeLink X ι → ℝ} (hA : curl e A = 0)
    {w w' : List (ι × Bool)} (h : w.Perm w') (x : X) : pathSum e A x w = pathSum e A x w' := by
  simp only [pathSum_eq_toAdd_pathHolonomy]
  rw [pathHolonomy_eq_of_perm_of_flat (fun p ↦ ?_) h]
  have := congrFun hA p
  rw [curl_eq_toAdd_plaquetteHolonomy, Pi.zero_apply] at this
  exact Multiplicative.toAdd.injective (by rw [this, toAdd_one])

end Cochains

/-! ### The linear block average -/

section BlockAverage

variable [AddCommGroup X] [Fintype ι] [DecidableEq ι]

variable (e : ι → X) in
/-- **The abelian block average**: on the coarse link from the block centre `y` along `μ`, the
average over the sites `y + n` of the block and over pairs of contours `Γ, Γ' ∈ 𝐆(n)` of the sum
of `A` around the loop `blockLoopWord L μ Γ Γ'`, plus the sum along the straight path from `y`
to `y + L e μ`. It is the flat linearisation of the double-contour average `blockAverage`
(the logarithm of a transport replaced by the path sum). -/
noncomputable def blockAverage (L : ℕ) (A : LatticeLink X ι → ℝ) (y : X) (μ : ι) : ℝ :=
  ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
      ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        pathSum e A y (blockLoopWord L μ Γ Γ') +
  pathSum e A y (List.replicate L (μ, true))

variable {e : ι → X}

theorem card_contourFamily_pos (n : ι → ℤ) :
    0 < #(contourFamily n : Finset (List (ι × Bool))) := by
  obtain ⟨o, ho⟩ : ∃ o : List ι, o ∈ (Finset.univ : Finset ι).toList.permutations :=
    ⟨_, List.mem_permutations.2 (List.Perm.refl _)⟩
  exact Finset.card_pos.2 ⟨axialWord o n, Finset.mem_image.2 ⟨o, List.mem_toFinset.2 ho, rfl⟩⟩

/-- The averaging weights sum to one: `∑ₙ L^{-d} ∑_Γ |𝐆|⁻¹ ∑_{Γ'} |𝐆|⁻¹ = 1`. -/
theorem sum_blockAverage_weights {L : ℕ} (hL : 0 < L) :
    ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ _ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ _ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ * (1 : ℝ) = 1 := by
  have hc : ∀ n : ι → ℤ, ∑ _ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
      ∑ _ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ * (1 : ℝ) = 1 := fun n ↦ by
    have hpos : (0 : ℝ) < #(contourFamily n) := by exact_mod_cast card_contourFamily_pos n
    simp only [mul_one, sum_const, nsmul_eq_mul]
    field_simp
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by positivity
  rw [Finset.sum_congr rfl fun n _ ↦ by rw [hc n, mul_one], sum_const, card_blockOffsets,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem blockAverage_add (L : ℕ) (A B : LatticeLink X ι → ℝ) (y : X) (μ : ι) :
    blockAverage e L (A + B) y μ = blockAverage e L A y μ + blockAverage e L B y μ := by
  simp only [blockAverage, pathSum_add, mul_add, sum_add_distrib]
  ring

theorem blockAverage_smul (L : ℕ) (c : ℝ) (A : LatticeLink X ι → ℝ) (y : X) (μ : ι) :
    blockAverage e L (c • A) y μ = c * blockAverage e L A y μ := by
  simp only [blockAverage, pathSum_smul, smul_eq_mul, mul_add, mul_sum, mul_left_comm c]

/-- The sum around the loop of the double-contour average: along `Γ` to `y + n`, straight along
`μ`, back along `Γ'` from `y + L e μ`, and back along the coarse link. -/
theorem pathSum_blockLoopWord {L : ℕ} {μ : ι} {n : ι → ℤ} {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (A : LatticeLink X ι → ℝ) (y : X) :
    pathSum e A y (blockLoopWord L μ Γ Γ') = pathSum e A y Γ +
      pathSum e A (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)) -
      pathSum e A (y + L • e μ) Γ' - pathSum e A y (List.replicate L (μ, true)) := by
  have h₁ : pathEnd e y (Γ ++ List.replicate L (μ, true)) = pathEnd e (y + L • e μ) Γ' := by
    rw [pathEnd_append, pathEnd_of_mem_contourFamily hΓ, pathEnd_replicate,
      pathEnd_of_mem_contourFamily hΓ']
    abel
  have h₂ : pathEnd e y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') =
      pathEnd e y (List.replicate L (μ, true)) := by
    rw [pathEnd_append, h₁, pathEnd_invRev, pathEnd_replicate]
  rw [blockLoopWord, pathSum_append, h₂, pathSum_invRev, pathSum_append, h₁, pathSum_invRev,
    pathSum_append, pathEnd_of_mem_contourFamily hΓ]
  ring

/-- **Gauge covariance of the abelian block average**: the block average of a gradient is the
coarse difference of the potential at the block centres, `λ (y + L e μ) - λ y`. -/
theorem blockAverage_gradient (L : ℕ) (χ : X → ℝ) (y : X) (μ : ι) :
    blockAverage e L (gradient e χ) y μ = χ (y + L • e μ) - χ y := by
  have hloop : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily n,
      ∀ Γ' ∈ contourFamily n, pathSum e (gradient e χ) y (blockLoopWord L μ Γ Γ') = 0 :=
    fun n _ Γ hΓ Γ' hΓ' ↦ by rw [pathSum_gradient, pathEnd_blockLoopWord hΓ hΓ', sub_self]
  rw [blockAverage, pathSum_gradient, pathEnd_replicate]
  rw [Finset.sum_eq_zero fun n hn ↦ by
    rw [Finset.sum_eq_zero fun Γ hΓ ↦ by
      rw [Finset.sum_eq_zero fun Γ' hΓ' ↦ by rw [hloop n hn Γ hΓ Γ' hΓ', mul_zero], mul_zero],
      mul_zero]]
  rw [zero_add]

end BlockAverage

section Closed

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] {e : ι → X}

/-- **The block average of a closed field is its sum along the coarse link**: every loop of the
double-contour average closes in `ℤ^ι`, so it carries no flux. -/
theorem blockAverage_of_curl_eq_zero {A : LatticeLink X ι → ℝ} (hA : curl e A = 0) (L : ℕ)
    (y : X) (μ : ι) : blockAverage e L A y μ = pathSum e A y (List.replicate L (μ, true)) := by
  have hloop : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily n,
      ∀ Γ' ∈ contourFamily n, pathSum e A y (blockLoopWord L μ Γ Γ') = 0 :=
    fun n _ Γ hΓ Γ' hΓ' ↦ pathSum_eq_zero_of_curl_eq_zero hA (pathEnd_blockLoopWord hΓ hΓ' 0) y
  rw [blockAverage]
  rw [Finset.sum_eq_zero fun n hn ↦ by
    rw [Finset.sum_eq_zero fun Γ hΓ ↦ by
      rw [Finset.sum_eq_zero fun Γ' hΓ' ↦ by rw [hloop n hn Γ hΓ Γ' hΓ', mul_zero], mul_zero],
      mul_zero]]
  rw [zero_add]

end Closed

/-! ### The block average of the torus -/

section Torus

variable {L N : ℕ}

variable (L N) in
/-- **The face field** of a coarse field `B`: `B (z, μ)` on the links leaving the block `z`
across its face in the direction `μ`, i.e. from its last layer
`torusBlockOffset = L - ⌊L/2⌋ - 1` along `μ`, and `0` on all other links. -/
noncomputable def faceField :
    (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (L * N)) ι → ℝ where
  toFun B l := if torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1 then
    B ⟨torusBlockIndex L N l.site, l.dir⟩ else 0
  map_add' B B' := by ext l; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r B := by
    ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem faceField_apply (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    faceField L N B l = if torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1 then
      B ⟨torusBlockIndex L N l.site, l.dir⟩ else 0 :=
  rfl

/-- The face field vanishes on the links inside the blocks. -/
theorem faceField_eq_zero (B : LatticeLink (ι → ZMod N) ι → ℝ)
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusBlockOffset L N l.site l.dir + 1 < (L : ℤ) - (L / 2 : ℕ)) :
    faceField L N B l = 0 := by
  rw [faceField_apply, ite_eq_right (by omega)]

variable [Fintype ι] [DecidableEq ι]

variable (L N) in
/-- **The abelian block-averaging map of the torus** `(ℤ/LN)^ι → (ℤ/N)^ι`: the block average of
the fine field on every coarse link, read from the centre of its initial block. It is the flat
linearisation of `torusBlockAverageMap`. -/
noncomputable def torusBlockAverage :
    (LatticeLink (ι → ZMod (L * N)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod N) ι → ℝ where
  toFun A c := blockAverage (Pi.single · 1) L A (torusBlockCenter L N c.site) c.dir
  map_add' A B := by ext c; exact blockAverage_add L A B _ _
  map_smul' r A := by ext c; exact blockAverage_smul L r A _ _

theorem torusBlockAverage_apply (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockAverage L N A c =
      blockAverage (Pi.single · 1) L A (torusBlockCenter L N c.site) c.dir :=
  rfl

omit [Fintype ι] in
/-- Moving a site of the torus by `k` steps along `μ` adds `k` to the `μ`-coordinate of its
offset from the block centre. -/
theorem torusBlockCenter_add_intCast_add_single (z : ι → ZMod N) (m : ι → ℤ) (k : ℤ) (μ : ι) :
    torusBlockCenter L N z + (fun ν ↦ ((m + k • Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N))) =
      torusBlockCenter L N z + (fun ν ↦ (m ν : ZMod (L * N))) +
        (k : ZMod (L * N)) • (Pi.single μ 1 : ι → ZMod (L * N)) := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [add_assoc]
  · simp [Pi.single_eq_of_ne h]

variable [NeZero L] [NeZero N]

/-- **Gauge covariance of the block-averaging map**: the block average of the gradient of `λ` is
the gradient of the restriction of `λ` to the block centres. -/
theorem torusBlockAverage_gradient (χ : (ι → ZMod (L * N)) → ℝ) :
    torusBlockAverage L N (gradient (Pi.single · 1) χ) =
      gradient (Pi.single · 1) (χ ∘ torusBlockCenter L N) := by
  ext c
  rw [torusBlockAverage_apply, blockAverage_gradient, gradient_apply]
  simp only [LatticeLink.target, comp_apply, torusBlockCenter_add_single]

omit [Fintype ι] in
/-- **The links of the axial trees lie inside the blocks**: a tree link is not a face link. -/
theorem torusBlockOffset_site_add_one_lt {o : List ι} {x : ι → ZMod (L * N)}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : torusAxialLink o x = some l) :
    torusBlockOffset L N l.site l.dir + 1 < (L : ℤ) - (L / 2 : ℕ) := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hl
  have hs' : torusAxialLastStep o x = some s := hs
  have hpar := (torusBlockIndex_torusBlockOffset_torusAxialParent hs').2
  have hp : torusAxialParent o x = stepTarget (Pi.single · 1) x (s.1, !s.2) := by
    simp only [torusAxialParent, hs', Option.elim_some]
  obtain ⟨μ, _ | _⟩ := s
  · -- backward: the link is `(x, μ)` and the parent is `x + e μ`
    have h := (torusBlockOffset_mem_box (L := L) (N := N) (torusAxialParent o x) μ).2
    rw [hpar] at h
    simp only [stepVec, Pi.sub_apply, Pi.single_eq_same, Bool.false_eq_true, ite_false] at h
    simp only [Bool.false_eq_true, ite_false]
    omega
  · -- forward: the link is `(x - e μ, μ)`, from the parent
    have h := (torusBlockOffset_mem_box (L := L) (N := N) x μ).2
    have hpx : torusAxialParent o x = x - Pi.single μ 1 := by
      rw [hp]; simp [stepTarget]
    have hq := congrFun hpar μ
    rw [hpx] at hq
    simp only [stepVec, Pi.sub_apply, Pi.single_eq_same, ite_true] at hq
    simp only [ite_true]
    omega

omit [Fintype ι] in
/-- **A field vanishing on the axial tree has zero sum along the axial contours.** -/
theorem pathSum_torusAxial_eq_zero [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hA : ∀ x l, torusAxialLink o x = some l → A l = 0) (x : ι → ZMod (L * N)) :
    pathSum (Pi.single · 1) A (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 0 := by
  rw [pathSum_eq_toAdd_pathHolonomy, pathHolonomy_torusAxial_eq_one ho ho'
    (fun x l hl ↦ by rw [hA x l hl, ofAdd_zero]) x, toAdd_one]

/-- The face field has zero sum along every contour inside a block. -/
theorem pathSum_faceField_of_mem_contourFamily (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    pathSum (Pi.single · 1) (faceField L N B) (torusBlockCenter L N z) Γ = 0 := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
  obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
    (mem_blockOffsets.1 hn)
  have := pathSum_torusAxial_eq_zero ho ho' (A := faceField L N B)
    (fun _ _ hl ↦ faceField_eq_zero B (torusBlockOffset_site_add_one_lt hl))
    (torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N)))
  rwa [h₁, h₂] at this

/-- The face field has sum `B (z, μ)` along the straight path of `L` steps along `μ` from every
site of the block `z`: the path crosses the face of the block exactly once. -/
theorem pathSum_faceField_replicate (B : LatticeLink (ι → ZMod N) ι → ℝ) (z : ι → ZMod N)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) (μ : ι) :
    pathSum (Pi.single · 1) (faceField L N B)
      (torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N))) (List.replicate L (μ, true)) =
      B ⟨z, μ⟩ := by
  have hn' := mem_blockOffsets.1 hn
  set F : ℤ := (L : ℤ) - (L / 2 : ℕ) - 1
  set j₀ : ℕ := (F - n μ).toNat
  have hj₀ : j₀ ∈ range L := by
    have := hn' μ
    simp only [mem_range, j₀, F]
    omega
  have hterm : ∀ j ∈ range L, faceField L N B
      ⟨torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) + j • Pi.single μ 1, μ⟩ =
        if j = j₀ then B ⟨z, μ⟩ else 0 := by
    intro j hj
    rw [mem_range] at hj
    have hsite : torusBlockCenter L N z +
        (fun ν ↦ ((n + (j : ℤ) • Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N))) =
        torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) +
          j • (Pi.single μ 1 : ι → ZMod (L * N)) := by
      rw [torusBlockCenter_add_intCast_add_single, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
    rw [faceField_apply]
    by_cases hlt : n μ + j < (L : ℤ) - (L / 2 : ℕ)
    · -- the site lies in the block `z`
      have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (n + (j : ℤ) • Pi.single μ 1 : ι → ℤ) ν ∧
          (n + (j : ℤ) • Pi.single μ 1 : ι → ℤ) ν < L - (L / 2 : ℕ) := fun ν ↦ by
        by_cases h : ν = μ
        · subst h; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]; have := hn' ν; omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
          exact hn' ν
      obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z hbox
      rw [hsite] at h₁ h₂
      rw [h₁, h₂]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      by_cases hj : j = j₀
      · rw [ite_eq_left (by simp only [j₀, F] at hj; have := hn' μ; omega), ite_eq_left hj]
      · rw [ite_eq_right (by simp only [j₀, F] at hj; have := hn' μ; omega), ite_eq_right hj]
    · -- the site lies in the next block `z + e μ`, below its face
      have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (n + ((j : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν ∧
          (n + ((j : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν < L - (L / 2 : ℕ) := fun ν ↦ by
        by_cases h : ν = μ
        · subst h; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]; have := hn' ν; omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
          exact hn' ν
      obtain ⟨-, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
        (z + Pi.single μ 1) hbox
      have hsite' : torusBlockCenter L N (z + Pi.single μ 1) +
          (fun ν ↦ ((n + ((j : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N))) =
          torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) +
            j • (Pi.single μ 1 : ι → ZMod (L * N)) := by
        rw [torusBlockCenter_add_intCast_add_single, torusBlockCenter_add_single]
        ext ν
        by_cases h : ν = μ
        · subst h; simp; ring
        · simp [Pi.single_eq_of_ne h]
      rw [hsite'] at h₂
      rw [h₂, ite_eq_right, ite_eq_right]
      · intro hj; simp only [j₀, F] at hj; have := hn' μ; omega
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        have := hn' μ
        omega
  rw [pathSum_replicate, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj₀]

/-- **The face field is a right inverse of the block average**: `Q (faceField B) = B`. -/
theorem torusBlockAverage_faceField (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    torusBlockAverage L N (faceField L N B) = B := by
  ext ⟨z, μ⟩
  have h0 : (0 : ι → ℤ) ∈ blockOffsets L := mem_blockOffsets.2 fun ν ↦ by
    simp only [Pi.zero_apply]
    have : (L / 2 : ℕ) < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
    omega
  have hc : torusBlockCenter L N z =
      torusBlockCenter L N z + fun ν ↦ (((0 : ι → ℤ) ν : ℤ) : ZMod (L * N)) := by
    ext ν; simp
  have hloop : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily n,
      ∀ Γ' ∈ contourFamily n, pathSum (Pi.single · 1) (faceField L N B) (torusBlockCenter L N z)
        (blockLoopWord L μ Γ Γ') = 0 := fun n hn Γ hΓ Γ' hΓ' ↦ by
    rw [pathSum_blockLoopWord hΓ hΓ', sum_zsmul_single_one,
      pathSum_faceField_of_mem_contourFamily B z hn hΓ, pathSum_faceField_replicate B z hn,
      ← torusBlockCenter_add_single, pathSum_faceField_of_mem_contourFamily B _ hn hΓ', hc,
      pathSum_faceField_replicate B z h0]
    ring
  rw [torusBlockAverage_apply, blockAverage]
  rw [Finset.sum_eq_zero fun n hn ↦ by
    rw [Finset.sum_eq_zero fun Γ hΓ ↦ by
      rw [Finset.sum_eq_zero fun Γ' hΓ' ↦ by rw [hloop n hn Γ hΓ Γ' hΓ', mul_zero], mul_zero],
      mul_zero]]
  rw [zero_add, hc, pathSum_faceField_replicate B z h0]

end Torus

/-! ### The axial gauge and closed fields on the torus -/

section AxialGauge

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

variable (o : List ι) in
/-- **The axial potential** of a field: its sum along the axial contour, in the order `o`, from
the centre of the block of `x` to `x`. -/
noncomputable def axialPotential (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (x : ι → ZMod (L * N)) : ℝ :=
  pathSum (Pi.single · 1) A (torusBlockCenter L N (torusBlockIndex L N x))
    (axialWord o (torusBlockOffset L N x))

variable [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- The axial potential vanishes at the block centres. -/
theorem axialPotential_torusBlockCenter (o : List ι) (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (z : ι → ZMod N) : axialPotential o A (torusBlockCenter L N z) = 0 := by
  simp [axialPotential, torusBlockOffset_torusBlockCenter]

omit [Fintype ι] in
/-- The axial potential at a site that is not a centre is the potential at its parent plus the
field on the tree link between them. -/
theorem axialPotential_eq_add [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) {x : ι → ZMod (L * N)} {s : ι × Bool}
    (hs : torusAxialLastStep o x = some s) :
    axialPotential o A x = axialPotential o A (torusAxialParent o x) +
      if s.2 then A ⟨x - Pi.single s.1 1, s.1⟩ else -A ⟨x, s.1⟩ := by
  have := Fintype.ofFinite ι
  have hpar := torusBlockIndex_torusBlockOffset_torusAxialParent hs
  have hsplit := (List.dropLast_append_getLast? s hs).symm
  have hend : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have h₂ : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)).dropLast = torusAxialParent o x := by
    have h := hend
    rw [hsplit, pathEnd_append, pathEnd_cons, pathEnd_nil] at h
    simp only [torusAxialParent, hs, Option.elim_some]
    conv_rhs => rw [← h]
    rw [stepTarget_stepTarget_not]
  unfold axialPotential
  conv_lhs => rw [hsplit]
  rw [pathSum_append, h₂, ← axialWord_torusAxialParent ho hs, ← hpar.1]
  congr 1
  simp only [torusAxialParent, hs, Option.elim_some]
  obtain ⟨μ, _ | _⟩ := s <;> simp [pathSum_cons, stepTarget]

omit [Fintype ι] in
/-- **The gradient of the axial potential agrees with the field on the axial trees.** -/
theorem gradient_axialPotential_of_torusAxialLink [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) {x : ι → ZMod (L * N)}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : torusAxialLink o x = some l) :
    gradient (Pi.single · 1) (axialPotential o A) l = A l := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hl
  have hs' : torusAxialLastStep o x = some s := hs
  have h := axialPotential_eq_add ho ho' A hs'
  have hp : torusAxialParent o x = stepTarget (Pi.single · 1) x (s.1, !s.2) := by
    simp only [torusAxialParent, hs', Option.elim_some]
  rw [hp] at h
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTarget, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h ⊢
    rw [gradient_apply]
    simp only [LatticeLink.target]
    linarith
  · simp only [stepTarget, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h ⊢
    rw [gradient_apply]
    simp only [LatticeLink.target, sub_add_cancel]
    linarith

omit [Fintype ι] in
/-- **The axial gauge**: every field is gauge equivalent, by the gradient of a potential
vanishing at the block centres, to a field vanishing on the axial trees. -/
theorem exists_axialGauge [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∃ φ : (ι → ZMod (L * N)) → ℝ, (∀ z, φ (torusBlockCenter L N z) = 0) ∧
      ∀ x l, torusAxialLink o x = some l → (A - gradient (Pi.single · 1) φ) l = 0 :=
  ⟨axialPotential o A, axialPotential_torusBlockCenter o A, fun _ _ hl ↦ by
    rw [Pi.sub_apply, gradient_axialPotential_of_torusAxialLink ho ho' A hl, sub_self]⟩

omit [Fintype ι] in
/-- **A potential with zero gradient vanishing at the block centres is zero**: it is constant
along the axial contours. -/
theorem eq_zero_of_gradient_eq_zero [Finite ι] {χ : (ι → ZMod (L * N)) → ℝ}
    (hχ : gradient (Pi.single · 1) χ = 0) (hc : ∀ z, χ (torusBlockCenter L N z) = 0) :
    χ = 0 := by
  have := Fintype.ofFinite ι
  funext x
  set o := (Finset.univ : Finset ι).toList
  have ho : o.Nodup := Finset.nodup_toList _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)
  have h := pathSum_gradient (e := (Pi.single · 1)) χ
    (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x))
  rw [hχ, pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset, hc, sub_zero, pathSum_zero] at h
  exact h.symm

end AxialGauge

section TorusClosed

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The block average of a closed field is closed.** -/
theorem curl_torusBlockAverage_of_curl_eq_zero {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hA : curl (Pi.single · 1) A = 0) :
    curl (Pi.single · 1) (torusBlockAverage L N A) = 0 := by
  ext p
  have hperm := List.perm_append_comm (l₁ := List.replicate L (p.dir1, true))
    (l₂ := List.replicate L (p.dir2, true))
  have h := pathSum_eq_of_pathEnd_eq_of_curl_eq_zero hA
    (pathEnd_eq_of_perm (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ)) hperm 0)
    (pathEnd_eq_of_perm hperm (torusBlockCenter L N p.site))
  rw [pathSum_append, pathSum_append, pathEnd_replicate, pathEnd_replicate] at h
  rw [curl_apply, Pi.zero_apply]
  simp only [torusBlockAverage_apply, blockAverage_of_curl_eq_zero hA,
    torusBlockCenter_add_single]
  linarith

/-- **A closed field in axial gauge is the face field of its block average.** If `A` is closed
and vanishes on the axial trees of an ordering `o` of the directions, then on a link inside a
block it is `0` and on a link across the face of the block `z` in the direction `μ` it is the
block average `(Q A)(z, μ)`. -/
theorem eq_faceField_of_curl_eq_zero {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hA : curl (Pi.single · 1) A = 0)
    (hτ : ∀ x l, torusAxialLink o x = some l → A l = 0) :
    A = faceField L N (torusBlockAverage L N A) := by
  ext ⟨y, μ⟩
  set z := torusBlockIndex L N y
  set n := torusBlockOffset L N y
  have hy : torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) = y :=
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset y
  have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n ν ∧ n ν < L - (L / 2 : ℕ) :=
    torusBlockOffset_mem_box y
  have hax : pathSum (Pi.single · 1) A (torusBlockCenter L N z) (axialWord o n) = 0 :=
    pathSum_torusAxial_eq_zero ho ho' hτ y
  have hendℤ (m : ι → ℤ) :
      pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (axialWord o m) = m := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one, zero_add]
    rfl
  have hw₁ : pathSum (Pi.single · 1) A (torusBlockCenter L N z) (axialWord o n ++ [(μ, true)]) =
      A ⟨y, μ⟩ := by
    rw [pathSum_append, hax, zero_add, pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
      hy, pathSum_cons]
    simp
  have hw₁ℤ : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (axialWord o n ++ [(μ, true)]) =
      n + Pi.single μ 1 := by
    rw [pathEnd_append, hendℤ]
    simp [stepTarget]
  rw [faceField_apply]
  by_cases hF : n μ = (L : ℤ) - (L / 2 : ℕ) - 1
  · -- a link across the face of the block: compare with the straight path between the centres
    rw [ite_eq_left hF, torusBlockAverage_apply, blockAverage_of_curl_eq_zero hA]
    set n' : ι → ℤ := n + (1 - (L : ℤ)) • Pi.single μ 1
    have hbox' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n' ν ∧ n' ν < L - (L / 2 : ℕ) := fun ν ↦ by
      by_cases h : ν = μ
      · subst h; simp only [n', Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]; have := hbox ν; omega
      · simp only [n', Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
        exact hbox ν
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
      (z + Pi.single μ 1) hbox'
    have hsite : torusBlockCenter L N (z + Pi.single μ 1) + (fun ν ↦ (n' ν : ZMod (L * N))) =
        y + Pi.single μ 1 := by
      rw [← hy, torusBlockCenter_add_single]
      ext ν
      by_cases h : ν = μ
      · subst h; simp [n']; ring
      · simp [n', Pi.single_eq_of_ne h]
    rw [hsite] at h₁ h₂
    have hax' : pathSum (Pi.single · 1) A (torusBlockCenter L N (z + Pi.single μ 1))
        (axialWord o n') = 0 := by
      have := pathSum_torusAxial_eq_zero ho ho' hτ (y + Pi.single μ 1)
      rwa [h₁, h₂] at this
    have hw₂ℤ : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0
        (List.replicate L (μ, true) ++ axialWord o n') = n + Pi.single μ 1 := by
      rw [pathEnd_append, pathEnd_replicate, pathEnd_axialWord_of_nodup ho ho',
        sum_zsmul_single_one]
      ext ν
      by_cases h : ν = μ
      · subst h; simp [n']; ring
      · simp [n', Pi.single_eq_of_ne h]
    have hℤ := hw₁ℤ.trans hw₂ℤ.symm
    have := pathSum_eq_of_pathEnd_eq_of_curl_eq_zero hA hℤ
      (pathEnd_single_eq_of_pathEnd_eq hℤ (torusBlockCenter L N z))
    rw [hw₁, pathSum_append, pathEnd_replicate, ← torusBlockCenter_add_single, hax',
      add_zero] at this
    exact this
  · -- a link inside the block: compare with the axial contour to its end
    rw [ite_eq_right hF]
    have hlt : n μ + 1 < (L : ℤ) - (L / 2 : ℕ) := by have := hbox μ; omega
    set n' : ι → ℤ := n + Pi.single μ 1
    have hbox' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n' ν ∧ n' ν < L - (L / 2 : ℕ) := fun ν ↦ by
      by_cases h : ν = μ
      · subst h; simp only [n', Pi.add_apply, Pi.single_eq_same]; have := hbox ν; omega
      · simp only [n', Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
        exact hbox ν
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z hbox'
    have hsite : torusBlockCenter L N z + (fun ν ↦ (n' ν : ZMod (L * N))) =
        y + Pi.single μ 1 := by
      rw [← hy]
      ext ν
      by_cases h : ν = μ
      · subst h; simp [n', add_assoc]
      · simp [n', Pi.single_eq_of_ne h]
    rw [hsite] at h₁ h₂
    have hax' : pathSum (Pi.single · 1) A (torusBlockCenter L N z) (axialWord o n') = 0 := by
      have := pathSum_torusAxial_eq_zero ho ho' hτ (y + Pi.single μ 1)
      rwa [h₁, h₂] at this
    have hℤ := hw₁ℤ.trans (hendℤ n').symm
    have := pathSum_eq_of_pathEnd_eq_of_curl_eq_zero hA hℤ
      (pathEnd_single_eq_of_pathEnd_eq hℤ (torusBlockCenter L N z))
    rw [hw₁, hax'] at this
    exact this

/-- **Nondegeneracy of the axial gauge**: a closed field vanishing on the axial trees and with
zero block average is zero. -/
theorem eq_zero_of_curl_eq_zero {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hA : curl (Pi.single · 1) A = 0)
    (hτ : ∀ x l, torusAxialLink o x = some l → A l = 0) (hQ : torusBlockAverage L N A = 0) :
    A = 0 := by
  rw [eq_faceField_of_curl_eq_zero ho ho' hA hτ, hQ, map_zero]

/-- **A closed field with zero block average is a pure gauge**: the gradient of a potential
vanishing at the block centres. -/
theorem exists_eq_gradient_of_curl_eq_zero {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hA : curl (Pi.single · 1) A = 0) (hQ : torusBlockAverage L N A = 0) :
    ∃ φ : (ι → ZMod (L * N)) → ℝ, (∀ z, φ (torusBlockCenter L N z) = 0) ∧
      A = gradient (Pi.single · 1) φ := by
  set o := (Finset.univ : Finset ι).toList
  have ho : o.Nodup := Finset.nodup_toList _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)
  obtain ⟨φ, hφ, hτ⟩ := exists_axialGauge (L := L) (N := N) ho ho' A
  refine ⟨φ, hφ, sub_eq_zero.1 (eq_zero_of_curl_eq_zero ho ho' ?_ hτ ?_)⟩
  · rw [map_sub, hA, curl_gradient, sub_self]
  · have h0 : φ ∘ torusBlockCenter L N = 0 := funext hφ
    rw [map_sub, hQ, torusBlockAverage_gradient, h0, map_zero, sub_self]

end TorusClosed

end LatticeGauge.Abelian
