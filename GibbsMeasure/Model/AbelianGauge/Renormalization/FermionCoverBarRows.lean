/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverRowConnection

/-!
# The barred rows of the supported-rows lemma on the cover

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13124), proof l.13171: "The barred row follows
at `-A` by conjugation with `𝖢`". The barred field map is `H̄_k(s, A) = 𝖢⁻¹ H_k(s, -A) 𝖢`
(l.7886–7887; `barWeakenedMeanField` with `𝖢 = V`, `𝖢⁻¹ = V'`, the data of `-A` being the
inverted link field and phases). The left factor `1 ⊗ V'` is diagonal in the chamber sites and
the right factor `1 ⊗ V` is diagonal in the unit blocks, so a row of `H̄_k` at a site reads only
the rows of `H_k(-A)` at that site, and the cover statements for `H_k` pass to `H̄_k` at the
inverted data, for any matrices `V`, `V'`. No entry of either side is shown non-zero here: every
identity below may be `0 = 0`.

* `AbelianGauge.OddCover.barWeakenedMeanField_apply_eq_singleCopy_of_rowSupport`: the top rows;
* `AbelianGauge.OddCover.exists_mem_enlargedCopy_of_barWeakenedMeanField_apply_ne_zero`: their
  columns;
* `AbelianGauge.OddCover.periodize_barWeakenedMeanField_apply_eq_singleCopy_of_cubeSites`: the
  signed image at two connections;
* `AbelianGauge.OddCover.periodize_barWeakenedMeanField_apply_eq_zero_of_rowSupport`: the other
  columns of the signed image.
-/

@[expose] public section

open Finset Function CubicalCell LatticeGauge AffineSignedPerm

namespace AbelianGauge.OddCover

section Bar

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (V V' : Matrix s s ℂ)

/-- **prop:rgcov-supported-rows for `H̄_k`: the top rows at the pulled-back parameters are the
single-copy rows** (QED3.tex 31a47c5 l.13114–13121, proof l.13155–13158 and l.13171). WHAT OF THE
PRINT IT IS (first): NOT WITNESSED, no entry of either side is shown non-zero. The step "their top
rows coincide" for the barred field map `H̄_k(t) = 𝖢⁻¹ H_k(t, -A) 𝖢` (l.7886–7887) on the top
torus, at one connection, for any matrices `V = 𝖢`, `V' = 𝖢⁻¹`. HYPOTHESES OF THE CARRIER, NOT OF
THE PRINT: the sup range `R`, `2 R ≤ sc`, of the penalized operator at the data of `-A` (`hA`).
THE PRINT'S HYPOTHESES: those of `weakenedMeanField_apply_eq_singleCopy_of_rowSupport`.
CONCLUSION: the row `x` of `H̄(p^* t)` is the row `x` of `H̄(t₁)` at every column. -/
theorem barWeakenedMeanField_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL⁻¹ z⁻¹ ψ⁻¹ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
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
      latticeProj K y = cubeIndex sc K x.1.1) (e : B₁ × s) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V'
        (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) x e =
      barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V' t₁ x e := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  refine congrFun (barWeakenedMeanField_row_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b z ψ V V' hn hsc
    hA hR (univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c')
    (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) t₁
    (fun c' hc' c'' hadj hact ↦ ?_) (fun c' hc' ↦ ?_) x (fun k hk ↦ ?_)) e
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj hact)⟩
  · exact torusReduce_eq_of_mem_enlargedCopy hK hadm' hzero₀ hzero hcom
      (Finset.mem_filter.1 hc').2
  · obtain ⟨y, hy, hyx⟩ := hrow
    exact ⟨cubeIndex sc K x.1.1, Finset.mem_inter.2
      ⟨cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hyx⟩⟩⟩

/-- **prop:rgcov-supported-rows for `H̄_k`: the columns of the top row at the pulled-back
parameters** (QED3.tex 31a47c5 l.13117–13118, l.13127–13145 and l.13171). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no datum with a non-zero entry is compiled. The column range of a row of
`H̄(p^* t)` on the top torus, in a SMALLER set than the print's `Ỹ^{~(j+2L)}`: under the hypotheses
of `barWeakenedMeanField_apply_eq_singleCopy_of_rowSupport` for `p^* t` alone, a non-zero entry
`(x, e)` has a chamber site `d` of the unit block of `e` whose cube is in the copy of `Ỹ^{~j}`
(the factor `1 ⊗ V'` acts at the site of the row, the factor `1 ⊗ V` at the block of the column). -/
theorem exists_mem_enlargedCopy_of_barWeakenedMeanField_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL⁻¹ z⁻¹ ψ⁻¹ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K x.1.1) {e : B₁ × s}
    (h : barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V'
      (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) x e ≠ 0) :
    ∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d := by
  classical
  rw [barWeakenedMeanField, Matrix.mul_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hye : y.1 = e.1 := by
    by_contra hne
    refine right_ne_zero_of_mul hy ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne, zero_mul]
  have hy' := left_ne_zero_of_mul hy
  rw [Matrix.mul_apply] at hy'
  obtain ⟨x', -, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy'
  have hxx' : x.1 = x'.1 := by
    by_contra hne
    refine left_ne_zero_of_mul hx' ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne, zero_mul]
  obtain ⟨d, hd, hdY⟩ := exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero γ w ρ p
    L ℓ₁ β₁ M Γ π ψL⁻¹ a b z⁻¹ ψ⁻¹ hn hsc hA hR hK hN₁ hadm hzero₀ hj (x := x')
    (by rwa [← hxx']) (right_ne_zero_of_mul hx')
  refine ⟨d.1.1, ?_, hdY⟩
  by_contra hne
  exact hd (by rw [blockLiftUnits_apply, ite_eq_right_of_eq_false _ _
    (eq_false fun h' ↦ hne (h'.1.trans hye))])

/-- **The signed image of a top row of `H̄_k` at two connections** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13114–13121, proof l.13154–13161 and l.13171). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no entry of either side is shown non-zero. For the barred field map
`H̄_k(t) = 𝖢⁻¹ H_k(t, -A) 𝖢` at any `V = 𝖢`, `V' = 𝖢⁻¹`: the clauses "depends on the connections
only on bonds in `Ỹ^{~(j+d)}`. At corresponding connections it is the same covering row" with the
SMALLER set of bonds of `periodize_weakenedMeanField_apply_eq_singleCopy_of_cubeSites`, and "any
surviving column image must belong to the same copy; separation leaves only the original column,
with sign one" (l.13158–13161) as the factor `wt e` at the original column (one at `wt = 1`).
HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: the sup range `R`, `2 R ≤ sc`, of `F_∞` at the data
of `-A` of both connections (`hA₁`, `hA₂`); the coarse blocks lie in the cubes (`hblk`); the window
`L ℓ₁ ∣ sc`, `sc / (L ℓ₁)` odd; the aligned unit blocks `β₁`, `β₁'` with the block map `bp`. THE
PRINT'S HYPOTHESES: those of `barWeakenedMeanField_apply_eq_singleCopy_of_rowSupport` at the
cover's data `(z₁, ψ₁, ψ_{L,1})` and the row `σ i`; the single-copy data `(z₂, ψ₂, ψ_{L,2})` agree
with them on the bonds read (`hz`, `hψ`, `hψL`, hence so do the data of `-A`); the column `e` has a
site of its unit block in a cube of the copy of `Ỹ^{~j}` (every non-zero column of the row is one:
`exists_mem_enlargedCopy_of_barWeakenedMeanField_apply_ne_zero`). CONCLUSION: the entry of the
signed image of `H̄(p^* t)` at the cover's data at `(i, (bp e.1, e.2))` is `wt e H̄(t₁)(σ i, e)` at
the single-copy data. -/
theorem periodize_barWeakenedMeanField_apply_eq_singleCopy_of_cubeSites (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (a b : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁⁻¹ z₁⁻¹ ψ₁⁻¹
      (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂⁻¹ z₂⁻¹ ψ₂⁻¹
      (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {K₁ N₁ : ℕ} [NeZero N₁] (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) (hdvdN : N₁ ∣ N) (hℓ : ℓ₁ ∣ sc) (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    {B₁' : Type*} [DecidableEq B₁'] {β₁' : (Fin (n + 1) → ZMod N₁) → B₁'}
    (hβ₁' : IsTorusBlocks ℓ₁ β₁') {bp : B₁ → B₁'}
    (hbp : ∀ x, β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvdN x) = bp (β₁ x))
    {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c', t₁ c' ≠ 0 → c' ∈ Yt.image (latticeProj K))
    (hcom : ∀ c' ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c') = t₁ c')
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    (hz : ∀ x μ, ((∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ ν, |y ν - y' ν| ≤ j) ∧
        latticeProj K y = cubeIndex sc K x) ∨ ∃ y : Fin (n + 1) → ℤ,
        (∃ y' ∈ Yt, ∀ ν, |y ν - y' ν| ≤ j) ∧
          latticeProj K y = cubeIndex sc K (x + p (Pi.single μ 1))) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), (∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v.1) →
        ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → (∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K x) →
        ψL₁ e = ψL₂ e)
    {ι₁ : Type*} (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1) (wt : B₁ × s → ℂ) {e : B₁ × s}
    (he : ∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ V V'
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i (bp e.1, e.2) =
      wt e * barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ V V' t₁
        (σ i) e := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  have hrow' := fun e' ↦ barWeakenedMeanField_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁
    M Γ π ψL₁ a b z₁ ψ₁ V V' hn hsc hA₁ hR hK hN₁ hadm hzero₀ hzero hcom hj hrow e'
  have hone : Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
      (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ V V'
        (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i (bp e.1, e.2) =
      wt e * barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ V V' t₁
        (σ i) e := by
    refine Matrix.periodize_apply_eq_of_injOn σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt hrow'
      (S := {e' | ∃ d, β₁ d = e'.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
        latticeProj K y = cubeIndex sc K d}) (fun e' h ↦ ?_)
      (injOn_blockColumn_of_mem_enlargedCopy hn hN₁ hK hdvdN hℓ hβ₁ hβ₁' hbp
        (add_two_mul_add_le_of_admissible hsc hN₁ hj hadm)) he
    rw [← hrow' e'] at h
    exact exists_mem_enlargedCopy_of_barWeakenedMeanField_apply_ne_zero γ w ρ p L ℓ₁ β₁ M Γ π
      ψL₁ a b z₁ ψ₁ V V' hn hsc hA₁ hR hK hN₁ hadm hzero₀ hj hrow h
  rw [hone, barWeakenedMeanField_apply_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π V V' hn hsc hR a
    b hA₁ hA₂ (t := t₁) (x := σ i) (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c')
    (fun c' hc' c'' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj (Or.inr hact))⟩) hblk
    (fun x μ hx ↦ hz x μ (by
      rcases hx with hx | hx
      exacts [Or.inl (Finset.mem_filter.1 hx).2, Or.inr (Finset.mem_filter.1 hx).2]))
    (fun v hv ↦ hψ v (Finset.mem_filter.1 hv).2)
    (fun e' x he' hx ↦ hψL e' x he' (Finset.mem_filter.1 hx).2) hdvd hodd
    (fun k hk ↦ ⟨cubeIndex sc K (σ i).1.1, Finset.mem_inter.2
      ⟨cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hrow⟩⟩⟩) e]

/-- **The signed image of a top row of `H̄_k` vanishes at the other columns** (QED3.tex 31a47c5
l.13158–13160 and l.13171, "any surviving column image must belong to the same copy"). WHAT OF
THE PRINT IT IS (first): NOT WITNESSED (no entry is shown non-zero); the first clause of that
sentence for the rows of `H̄_k` at one connection and a general weight. Under the hypotheses of
`exists_mem_enlargedCopy_of_barWeakenedMeanField_apply_ne_zero` at the row `σ i`, the entry of the
signed image of `H̄(p^* t)` at a column `f` of the smaller torus that is not the image
`(bp e.1, e.2)` of a column `e` with a site of its unit block in a cube of the copy of `Ỹ^{~j}` is
zero. No block hypothesis enters. -/
theorem periodize_barWeakenedMeanField_apply_eq_zero_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL⁻¹ z⁻¹ ψ⁻¹ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ : Type*}
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1) {B₁' : Type*} [DecidableEq B₁']
    (bp : B₁ → B₁') (wt : B₁ × s → ℂ) {f : B₁' × s}
    (hf : ∀ e : B₁ × s, (∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K d) →
        (bp e.1, e.2) ≠ f) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V'
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i f = 0 := by
  rw [Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  by_cases h : barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V'
      (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c')) (σ i) e' = 0
  · rw [h, mul_zero]
  exfalso
  exact hf e' (exists_mem_enlargedCopy_of_barWeakenedMeanField_apply_ne_zero γ w ρ p L ℓ₁ β₁ M Γ π
    ψL a b z ψ V V' hn hsc hA hR hK hN₁ hadm hzero₀ hj hrow h) (Finset.mem_filter.1 he').2

end Bar

end AbelianGauge.OddCover
