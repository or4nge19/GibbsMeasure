/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverSignedImage

/-!
# The fermion rows of the supported-rows lemma at two connections

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13121): a row of `H_k` or `Γ_k` with support
in `Ỹ^{~j}` "depends on the connections only on bonds in `Ỹ^{~(j+d)}`. At corresponding connections
it is the same covering row" (proof l.13154–13161, "as do the connections on which these rows
depend"). The connection data of the carrier are the complex link field `z`, the phases `ψ` of the
chamber sites and the coarse phases `ψ_L`. Here: the signed image of the top row at the cover's
data is the single-copy row at any data that agree with them over the cubes of the copy of
`Ỹ^{~j}`, a smaller set of bonds than the print's `Ỹ^{~(j+d)}`.

* `AbelianGauge.OddCover.periodize_weakenedMeanField_apply_eq_singleCopy_of_cubeSites`: `H_k`;
* `AbelianGauge.OddCover.periodize_weakenedCovariance_apply_eq_singleCopy_of_cubeSites`: `Γ_k`.
-/

@[expose] public section

open Finset Function CubicalCell LatticeGauge AffineSignedPerm

namespace AbelianGauge.OddCover

section Connection

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)

/-- **The signed image of a top row of `H_k` at two connections** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13114–13121, proof l.13154–13161). WHAT OF THE PRINT IT IS (first):
NOT WITNESSED, no entry of either side is shown non-zero. The clauses "depends on the connections
only on bonds in `Ỹ^{~(j+d)}`. At corresponding connections it is the same covering row" for the
rows of `H_k`, with a SMALLER set of bonds (the links with an end in a cube of the copy of `Ỹ^{~j}`,
the phases over those cubes, the coarse phases of the coarse blocks with a site in them), at the
original column of the signed image with the factor `wt e` ("with sign one" at `wt = 1`).
HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: the sup range `R`, `2 R ≤ sc`, of `F_∞` at both
data (`hA₁`, `hA₂`); the coarse blocks lie in the cubes (`hblk`); the window `L ℓ₁ ∣ sc`,
`sc / (L ℓ₁)` odd (`hdvd`, `hodd`); the blocks and the block map of
`periodize_weakenedMeanField_apply_eq_singleCopy_of_rowSupport`. THE PRINT'S HYPOTHESES: those of
`periodize_weakenedMeanField_apply_eq_singleCopy_of_rowSupport` at the cover's data
`(z₁, ψ₁, ψ_{L,1})`; the single-copy data `(z₂, ψ₂, ψ_{L,2})` agree with them on the bonds read
(`hz`, `hψ`, `hψL`). CONCLUSION: the entry of the signed image of `H(p^* t)` at the cover's data at
`(i, (bp e.1, e.2))` is `wt e H(t₁)(σ i, e)` at the single-copy data. -/
theorem periodize_weakenedMeanField_apply_eq_singleCopy_of_cubeSites (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (a b : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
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
        (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i (bp e.1, e.2) =
      wt e * weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ t₁ (σ i)
        e := by
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  rw [periodize_weakenedMeanField_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁ M Γ π ψL₁ a b
    z₁ ψ₁ hn hsc hA₁ hR hK hN₁ hdvdN hℓ hβ₁ hβ₁' hbp hadm hzero₀ hzero hcom hj σ hrow wt he]
  classical
  rw [weakenedMeanField_apply_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b hA₁ hA₂
    (t := t₁) (x := σ i) (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ,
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

/-- **The signed image of a top row of `Γ_k` at two connections** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13114–13121, proof l.13154–13161). WHAT OF THE PRINT IT IS (first):
NOT WITNESSED, no entry of either side is shown non-zero. The two connection clauses of
l.13118–13121 for the rows of `Γ_k`, with the smaller set of bonds of
`periodize_weakenedMeanField_apply_eq_singleCopy_of_cubeSites`, at the original column with the
factor `wt e`. HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: the sup range of `F_0` at both data;
`hblk`; the window `hdvd`, `hodd`; every unit block has a site (`hs`); the blocks and the block
map. THE PRINT'S HYPOTHESES: those of
`periodize_weakenedCovariance_apply_eq_singleCopy_of_rowSupport` at the cover's data; the
single-copy data agree with them on the bonds read. CONCLUSION: the entry of the signed image of
`Γ(p^* t)` at the cover's data at `(i, (bp e.1, e.2))` is `wt e Γ(t₁)(σ i, e)` at the single-copy
data. -/
theorem periodize_weakenedCovariance_apply_eq_singleCopy_of_cubeSites (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (a b c : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v') (hs : Surjective β₁)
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
    {ι₁ : Type*} (σ : ι₁ → B₁ × s) {i : ι₁}
    (hrow : ∃ v : Fin (n + 1) → ZMod N, π (β₁ v) = π (σ i).1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v)
    (wt : B₁ × s → ℂ) {e : B₁ × s}
    (he : ∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b c z₁ ψ₁
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i (bp e.1, e.2) =
      wt e * weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b c z₂ ψ₂ t₁ (σ i)
        e := by
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  rw [periodize_weakenedCovariance_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁ M Γ π ψL₁ a
    b c z₁ ψ₁ hn hsc hA₁ hR hblk hs hK hN₁ hdvdN hℓ hβ₁ hβ₁' hbp hadm hzero₀ hzero hcom hj σ hrow
    wt he]
  congr 1
  classical
  obtain ⟨v, hv, hvY⟩ := hrow
  exact weakenedCovariance_apply_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b c hA₁
    hA₂ (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c')
    (fun c' hc' c'' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj (Or.inr hact))⟩) hblk
    (fun x μ hx ↦ hz x μ (by
      rcases hx with hx | hx
      exacts [Or.inl (Finset.mem_filter.1 hx).2, Or.inr (Finset.mem_filter.1 hx).2]))
    (fun v' hv' ↦ hψ v' (Finset.mem_filter.1 hv').2)
    (fun e' x he' hx ↦ hψL e' x he' (Finset.mem_filter.1 hx).2) hdvd hodd
    ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvY⟩⟩ e

end Connection

end AbelianGauge.OddCover
