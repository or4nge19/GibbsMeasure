/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroSubvolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverPolymerImage

/-!
# The level-zero rows of the supported-rows lemma on the cover

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13124), proof l.13172–13174: "At zero the
diagonal mean field has kernel `48 δ_{x,x'}` times the common parameter product; the same argument
uses the full chamber covariance and resolvent, without an `M_0` family". At level zero the
families are `H_0(s)` (`levelZeroDiagonal`, `(H_0(s) u)(c, g) = (∏_{□ ∈ Cub(c)} s_□) u(c, g)`)
and `Γ_0(s, A) = S_0^{sy}(s, A)` (`levelZeroCovariance`), eq:local-level-zero-families
l.7756–7766. The carrier's matrices are taken against the counting measure and the print's kernels
against the chamber measure `η_0^3/48 = 1/48` (l.12938–12939), so the printed kernel
`48 δ_{x,x'} ∏ s_□` is the matrix entry `δ_{x,x'} ∏ s_□`.

* `AbelianGauge.OddCover.levelZeroDiagonal_apply_eq_singleCopy_of_rowSupport`: the top rows of
  `H_0`, with their value;
* `AbelianGauge.OddCover.periodize_levelZeroDiagonal_apply_of_rowSupport`: the signed image of a
  top row of `H_0`: the printed value;
* `AbelianGauge.OddCover.levelZeroCovariance_apply_eq_singleCopy_of_rowSupport`: the top rows of
  `Γ_0`;
* `AffineSignedPerm.ne_zero_of_levelZeroCovariance_apply_ne_zero`: a non-zero column of `Γ_0(t)`
  lies in an active cube;
* `AbelianGauge.OddCover.periodize_levelZeroCovariance_apply_eq_singleCopy_of_rowSupport`,
  `AbelianGauge.OddCover.periodize_levelZeroCovariance_apply_eq_zero_of_rowSupport`: the signed
  image of a top row of `Γ_0`.

NOT HERE: the level-zero polymer propagators `S_{0,y}(X, A)` (`levelZeroPolymerKernel`).
-/

@[expose] public section

open Finset Function CubicalCell LatticeGauge AffineSignedPerm

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*} [DecidableEq B]
  (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  {sc : ℕ} (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **A non-zero column of the level-zero covariance lies in an active cube** (FBM1
`prop:weakened-polymer-propagators`, "the corresponding assertion holds for columns", at `k = 0`;
QED3.tex 31a47c5 l.7548–7553): if the entry `(x, x')` of `Γ_0(t)` is non-zero, the parameter of
the cube of the site of `x'` is non-zero (the cube lies in `□_k^{~1}` of every corner `k` whose
cutoff is non-zero at `x'`). -/
theorem ne_zero_of_levelZeroCovariance_apply_ne_zero (hn : sc * K = N) (hsc : 0 < sc)
    {t : (Fin (n + 1) → ZMod K) → ℂ}
    {x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t x x' ≠ 0) :
    t (cubeIndex sc K x'.1.1) ≠ 0 := fun ht ↦
  h (levelZeroCovariance_apply_eq_zero_of_col γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t x x'
    fun _ hk ↦ ⟨_, cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk, ht⟩)

end AffineSignedPerm

namespace AbelianGauge.OddCover

section Diagonal

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] {sc K L : ℕ} [NeZero K]

/-- **prop:rgcov-supported-rows at level zero for `H_0`: the top rows at the pulled-back
parameters, with their value** (QED3.tex 31a47c5 l.13114–13121, proof l.13155–13158 and
l.13172–13173; `H_0` of eq:local-level-zero-families l.7760–7763). WHAT OF THE PRINT IT IS
(first): the step "their top rows coincide" for `H_0`, together with the printed value "At zero the
diagonal mean field has kernel `48 δ_{x,x'}` times the common parameter product" as the matrix entry
`δ_{x,x'} ∏_{□ ∈ Cub(x)} t₁(□)` (the factor `48` is the chamber measure `1/48` of the print's
kernels, l.12938–12939). The product runs over `Cub(x)`, the cubes meeting `K_x` (l.7757–7759), at
the single-copy parameters `t₁`: the common values on the cubes of the copy of `Ỹ`, zero off it.
NOT STATED here: that this product is the product over the cubes of the smaller torus meeting
`K_{p x}` (l.13050–13051).
THE PRINT'S HYPOTHESES: those of `weakenedMeanField_apply_eq_singleCopy_of_rowSupport` without the
operator (`H_0` reads no connection). CONCLUSION: the entry `(x, x')` of `H_0(p^* t)` on the top
torus is `δ_{x,x'} ∏_{□ ∈ Cub(x)} t₁(□)`, the product itself on the diagonal. -/
theorem levelZeroDiagonal_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N) (hsc : 0 < sc)
    {K₁ N₁ : ℕ} (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c) = t₁ c)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K x.1.1)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroDiagonal sc K L (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c))
        x x' = if x = x' then ∏ a ∈ levelZeroCubes sc K L x.1.1, t₁ a else 0 := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  rw [levelZeroDiagonal_apply_congr hn
    (t := fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) (t' := t₁)
    (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c')
    (fun c' hc' c'' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj hact)⟩)
    (fun c' hc' ↦ torusReduce_eq_of_mem_enlargedCopy hK hadm' hzero₀ hzero hcom
      (Finset.mem_filter.1 hc').2)
    ⟨cubeIndex sc K x.1.1, Finset.mem_inter.2 ⟨cubeIndex_mem_levelZeroCubes sc K L _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hrow⟩⟩⟩ x']
  simp only [levelZeroDiagonal, Matrix.diagonal_apply]

/-- **prop:rgcov-supported-rows at level zero for `H_0`: the signed image of a top row, with the
printed value** (QED3.tex 31a47c5 l.13114–13121, proof l.13158–13161 and l.13172–13173; the
projected kernel eq:rgcov-signed-image-kernel l.12963–12966 as `Matrix.periodize`). WHAT OF THE
PRINT IT IS (first): "At zero the diagonal mean field has kernel `48 δ_{x,x'}` times the common
parameter product" for the signed image of a supported row, as the matrix entry (the factor `48` is
the chamber measure `1/48` of the print's kernels), at any row lift `σ`, column projection `πc`
and weight `wt`; at the site projection and `wt = 1` the only column is the image of the row's own
site, "with sign one". NOT STATED here: the product over the cubes of the smaller torus
(l.13050–13051). THE PRINT'S HYPOTHESES: those of
`levelZeroDiagonal_apply_eq_singleCopy_of_rowSupport` at the row `σ i`. CONCLUSION: the entry at
`(i, f)` is `wt (σ i) ∏_{□ ∈ Cub(σ i)} t₁(□)` if `πc (σ i) = f`, and zero otherwise. -/
theorem periodize_levelZeroDiagonal_apply_of_rowSupport [Fintype s] (hn : sc * K = N)
    (hsc : 0 < sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁)
    {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c) = t₁ c)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ κ : Type*} [DecidableEq κ]
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (πc : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → κ)
    (wt : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1) (f : κ) :
    Matrix.periodize σ πc wt (levelZeroDiagonal sc K L
        (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c))) i f =
      if πc (σ i) = f then wt (σ i) * ∏ a ∈ levelZeroCubes sc K L (σ i).1.1, t₁ a else 0 := by
  have H := levelZeroDiagonal_apply_eq_singleCopy_of_rowSupport hn hsc hK hN₁ hadm hzero₀ hzero
    hcom hj hrow
  rw [Matrix.periodize_apply]
  by_cases hf : πc (σ i) = f
  · rw [ite_eq_left hf, Finset.sum_eq_single_of_mem (σ i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩) fun e _ he ↦ by
        rw [H e, ite_eq_right (Ne.symm he), mul_zero], H (σ i), ite_eq_left rfl]
  · rw [ite_eq_right hf]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [H e, ite_eq_right fun h ↦ hf (by rw [h]; exact (Finset.mem_filter.1 he).2), mul_zero]

end Diagonal

section Covariance

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*} [DecidableEq B]
  (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  {sc : ℕ} (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {L : ℕ}

/-- **prop:rgcov-supported-rows at level zero for `Γ_0`: the top rows at the pulled-back
parameters are the single-copy rows** (QED3.tex 31a47c5 l.13114–13121, proof l.13155–13158 and
l.13173–13174, "the same argument uses the full chamber covariance"). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no entry of either side is shown non-zero. The step "their top rows
coincide" for `Γ_0(t) = S_0^{sy}(t)` (eq:local-level-zero-families l.7764) on the top torus, at one
connection. HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: the sup range `R`, `2 R ≤ sc`, of the
level-zero operator `F_0` (`hA`). THE PRINT'S HYPOTHESES: those of
`weakenedMeanField_apply_eq_singleCopy_of_rowSupport`. CONCLUSION: the row `x` of `Γ_0(p^* t)` is
the row `x` of `Γ_0(t₁)` at every column. -/
theorem levelZeroCovariance_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N) (hsc : 0 < sc)
    {R : ℕ}
    (hA : ∀ d e, levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0 d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c) = t₁ c)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K x.1.1)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours
        (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) x x' =
      levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t₁ x x' := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  refine levelZeroCovariance_apply_congr γ w ρ p β ℓ M Γ bL sc u φL hn hsc hA hR
    (t := fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) (t' := t₁)
    (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c') (fun c' hc' c'' hadj hact ↦ ?_) (fun c' hc' ↦ ?_) (fun k hk ↦ ?_) x'
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj hact)⟩
  · exact torusReduce_eq_of_mem_enlargedCopy hK hadm' hzero₀ hzero hcom
      (Finset.mem_filter.1 hc').2
  · exact ⟨cubeIndex sc K x.1.1, Finset.mem_inter.2
      ⟨cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hrow⟩⟩⟩

/-- **The signed image of a top row of `Γ_0`: only the original column, with its weight**
(QED3.tex 31a47c5 prop:rgcov-supported-rows l.13114–13121, proof l.13158–13161 and l.13173–13174;
the projected kernel eq:rgcov-signed-image-kernel l.12963–12966 as `Matrix.periodize`). WHAT OF
THE PRINT IT IS (first): NOT WITNESSED, no entry of either side is shown non-zero. The sentence "In
eq:rgcov-signed-image-kernel any surviving column image must belong to the same copy; separation
leaves only the original column, with sign one" for the rows of `Γ_0`, at one connection and a
general column weight `wt`; the columns are chamber sites with a spin, projected by
`((x, g), σ) ↦ ((p x, g), σ)`. HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: `hA`, `hR` as in
`levelZeroCovariance_apply_eq_singleCopy_of_rowSupport`. THE PRINT'S HYPOTHESES: those of that
statement at the row `σ i`; the cube of the column `e` is in the copy of `Ỹ^{~j}` (every non-zero
column of the single-copy row lies in the copy of `Ỹ`:
`ne_zero_of_levelZeroCovariance_apply_ne_zero`). CONCLUSION: the entry of the signed image of
`Γ_0(p^* t)` at `(i, ((p e.1.1, e.1.2), e.2))` is `wt e Γ_0(t₁)(σ i, e)`. -/
theorem periodize_levelZeroCovariance_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0 d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} [NeZero N₁] (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) (hdvd : N₁ ∣ N) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c) = t₁ c)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ : Type*}
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1)
    (wt : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    {e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (he : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K e.1.1) :
    Matrix.periodize σ (fun e' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd e'.1.1, e'.1.2), e'.2)) wt
        (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours
          (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c))) i
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd e.1.1, e.1.2), e.2) =
      wt e * levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t₁ (σ i) e := by
  refine Matrix.periodize_apply_eq_of_injOn σ _ wt
    (levelZeroCovariance_apply_eq_singleCopy_of_rowSupport γ w ρ p β ℓ M Γ bL u φL hn hsc hA hR
      hK hN₁ hadm hzero₀ hzero hcom hj hrow)
    (S := {e' | ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K e'.1.1}) (fun e' h ↦ ?_)
    (injOn_siteColumn_of_mem_enlargedCopy hn hN₁ hK hdvd
      (add_two_mul_add_le_of_admissible hsc hN₁ hj hadm)) he
  obtain ⟨y₀, hy₀, hy⟩ := Finset.mem_image.1
    (hzero _ (ne_zero_of_levelZeroCovariance_apply_ne_zero γ w ρ p β ℓ M Γ bL u φL hn hsc h))
  exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, hy⟩

/-- **The signed image of a top row of `Γ_0` vanishes at the other columns** (QED3.tex 31a47c5
l.13158–13160 and l.13173–13174, "any surviving column image must belong to the same copy"). WHAT
OF THE PRINT IT IS (first): NOT WITNESSED (no entry is shown non-zero); the first clause of that
sentence for the rows of `Γ_0` at one connection and a general weight. Under the hypotheses of
`levelZeroCovariance_apply_eq_singleCopy_of_rowSupport` at the row `σ i`, the entry of the signed
image of `Γ_0(p^* t)` at a column `f` that is not the image of a column whose cube is in the copy
of `Ỹ` is zero. -/
theorem periodize_levelZeroCovariance_apply_eq_zero_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0 d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c) = t₁ c)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ κ : Type*} [DecidableEq κ]
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1)
    (πc : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → κ)
    (wt : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) {f : κ}
    (hf : ∀ e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cubeIndex sc K e.1.1 ∈ Yt.image (latticeProj K) → πc e ≠ f) :
    Matrix.periodize σ πc wt (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours
      (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c))) i f = 0 := by
  rw [Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [levelZeroCovariance_apply_eq_singleCopy_of_rowSupport γ w ρ p β ℓ M Γ bL u φL hn hsc hA hR
    hK hN₁ hadm hzero₀ hzero hcom hj hrow e]
  by_cases h : levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t₁ (σ i) e = 0
  · rw [h, mul_zero]
  exfalso
  exact hf e (hzero _ (ne_zero_of_levelZeroCovariance_apply_ne_zero γ w ρ p β ℓ M Γ bL u φL hn hsc
    h)) (Finset.mem_filter.1 he).2

end Covariance

end AbelianGauge.OddCover
