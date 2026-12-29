/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverPolymerImage

/-!
# The polymer rows of the supported-rows lemma at two connections

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13121–13124): "`M_k(X̃, ·)`, `k ≥ 1`, and
`S_{k,y}(X̃, ·)` agree for connected `X̃ ⊆ Ỹ` and connections agreeing on bonds meeting `X̃`";
proof l.13169–13171: "Local connection dependence permits replacement of the global pullback by an
admissible connection agreeing on the bonds on which this kernel depends." The connection data of
the carrier are the complex link field `z`, the phases `ψ` of the chamber sites and the coarse
phases `ψ_L`; the bonds meeting the copy of `X̃` are the links with an end in a cube of the copy.

* `AffineSignedPerm.perturbedPolymerKernel_penalizedOperatorC_congr_of_cubeSites`: the right walk
  kernel `S(Z)` of the penalized operator reads the data only over `Z`;
* `AbelianGauge.OddCover.periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_cubeSites`:
  `M_k`;
* `AbelianGauge.OddCover.periodize_sum_perturbedPolymerKernel_apply_eq_singleCopy_of_cubeSites`:
  `S_{k,y}` at the penalized operator.
-/

@[expose] public section

open Finset Function CubicalCell LatticeGauge AffineSignedPerm

namespace AffineSignedPerm

section Penalized

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)

/-- **The right walk kernel of the penalized operator at `Z` reads the connection only over `Z`**
(NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11676–11677, for the unprimed kernels): at
any coefficients `cf` of the penalty and the chart side `J = 3 (sc / (L ℓ₁)) / 2`, two data
`(z, ψ, ψ_L)` whose penalized operators have sup range `R`, `2 R ≤ sc`, and that agree on the links
with an end in a cube of `Z`, on the phases over `Z` and on the coarse phases of the coarse blocks
meeting `Z` (the coarse blocks lie in the cubes) give the same polymer kernel `S(Z)`
(`perturbedPolymerKernel_congr_of_rows` with `penalizedOperatorC_row_congr_of_cubeSites` and
`chartPenalizedOperatorC_congr`). -/
theorem perturbedPolymerKernel_penalizedOperatorC_congr_of_cubeSites (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (cf : Bool × Bool → ℂ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ cf d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Z ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Z) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Z →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Z → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) :
    perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf) cubeNeighbours Z =
      perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂ cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ cf) cubeNeighbours Z :=
  perturbedPolymerKernel_congr_of_rows L ℓ₁ hA₁ hA₂ cubeNeighbours Z
    (fun _ hk y₁ ⟨_, hy', hyy'⟩ y₂ ↦ penalizedOperatorC_row_congr_of_cubeSites γ w ρ p β₁ M Γ π
      cf hblk hz hψ hψL y₁
      (hk (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc hR hy' hyy')) y₂)
    fun k hk ↦ chartPenalizedOperatorC_congr γ w ρ L ℓ₁ β₁ M Γ cf π hn hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2 k
      (fun x μ hx ↦ hz x μ (Or.inl (hk hx))) (fun v hv ↦ hψ v (hk hv))
      fun x hx ↦ hψL _ x rfl (hk hx)

end Penalized

end AffineSignedPerm

namespace AbelianGauge.OddCover

section Connection

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)

/-- **prop:rgcov-supported-rows for `M_k(X̃, ·)` at two connections** (QED3.tex 31a47c5
l.13121–13124, proof l.13167–13171). WHAT OF THE PRINT IT IS (first): NOT WITNESSED, no entry of
either side is shown non-zero (at a single-cube `X̃` both sides are zero). The clause "agree for
connected `X̃ ⊆ Ỹ` and connections agreeing on bonds meeting `X̃`" and the sentence "Local
connection dependence permits replacement of the global pullback by an admissible connection
agreeing on the bonds on which this kernel depends" for `M_k` (`weakenedDiracPrimitive`), at the
original column of the column image with the factor `wt e`. The bonds are those of the print (the
links with an end in a cube of the copy of `X̃`); the phases `ψ` over the copy and the coarse
phases `ψ_L` of the coarse blocks meeting it are separate data on the carrier (at the source data
they are functions of the connection: `weakenedDiracPrimitive_congr_of_bonds`); admissibility of
the second connection is not used. HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: the sup range `R`,
`2 R ≤ sc`, of `F_∞` at both data (`hA₁`, `hA₂`); the coarse blocks lie in the cubes (`hblk`); the
window `L ℓ₁ ∣ sc`, `sc / (L ℓ₁)` odd (`hdvd`, `hodd`); the blocks and the block map of
`periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport`. THE PRINT'S
HYPOTHESES: those of `periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport` at
the cover's data `(z₁, ψ₁, ψ_{L,1})`; the data `(z₂, ψ₂, ψ_{L,2})` agree with them over the copy
(`hz`, `hψ`, `hψL`). NOT USED: that `X̃` is connected. CONCLUSION: the entry of the column image
of the polymer sum of `M(X')` at the cover's data at `(i, (bp e.1, e.2))` is `wt e M(copy of
X̃)(σ i, e)` at the data `(z₂, ψ₂, ψ_{L,2})`. -/
theorem periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_cubeSites (hn : sc * K = N)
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
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt)
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Xt.image (latticeProj K) ∨
        cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Xt.image (latticeProj K)) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      cubeIndex sc K v.1 ∈ Xt.image (latticeProj K) → ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Xt.image (latticeProj K) →
      ψL₁ e = ψL₂ e)
    {ι₁ : Type*} (σ : ι₁ → B₁ × s) {i : ι₁}
    (hrow : ∀ v, β₁ v = (σ i).1 → cubeIndex sc K v ∈ Xt.image (latticeProj K))
    (wt : B₁ × s → ℂ) {e : B₁ × s}
    (he : ∃ d, β₁ d = e.1 ∧ cubeIndex sc K d ∈ Xt.image (latticeProj K)) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (∑ X' : Finset (Fin (n + 1) → ZMod K) with
          X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) =
            Xt.image (latticeProj K₁),
          weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ X') i
        (bp e.1, e.2) =
      wt e * weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂
        (Xt.image (latticeProj K)) (σ i) e := by
  rw [periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁ M Γ π
    ψL₁ a b z₁ ψ₁ hn hsc hA₁ hR hK hN₁ hdvdN hℓ hβ₁ hβ₁' hbp hadm hXt σ hrow wt he,
    weakenedDiracPrimitive_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b hA₁ hA₂ hblk hz
      hψ hψL hdvd hodd]

/-- **prop:rgcov-supported-rows for `S_{k,y}(X̃, ·)` at two connections, at the penalized
operator** (QED3.tex 31a47c5 l.13121–13124, proof l.13167–13171). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no entry of either side is shown non-zero (at a single-cube `X̃` both
sides are zero). The clause "agree for connected `X̃ ⊆ Ỹ` and connections agreeing on bonds
meeting `X̃`" and the sentence l.13169–13171 for the right walk kernels of the penalized operator
`penalizedOperatorC` at any coefficients `cf` and its local operators at the chart side
`J = 3 (sc / (L ℓ₁)) / 2`, at the original column of the column image with the factor `wt e`; the
columns are chamber sites with a spin, projected by `((x, g), σ) ↦ ((p x, g), σ)`. The bonds are
those of the print (the links with an end in a cube of the copy of `X̃`); the phases `ψ` over the
copy and the coarse phases `ψ_L` of the coarse blocks meeting it are separate data on the carrier;
admissibility of the second connection is not used. HYPOTHESES OF THE CARRIER, NOT OF THE PRINT:
the sup range `R`, `2 R ≤ sc`, of the penalized operator at both data; `hblk`; the window `hdvd`,
`hodd`. THE PRINT'S HYPOTHESES: `X̃ ⊆ Ỹ` with `Ỹ` admissible (l.13060–13067); the cube of the
lifted row `σ i` and the cube of the column `e` are in the copy of `X̃`; the two data agree over
the copy (`hz`, `hψ`, `hψL`). NOT USED: that `X̃` is connected. CONCLUSION: the entry of the column
image of the polymer sum of `S(X')` at the cover's data at the image of `e` is
`wt e S(copy of X̃)(σ i, e)` at the data `(z₂, ψ₂, ψ_{L,2})`. -/
theorem periodize_sum_perturbedPolymerKernel_apply_eq_singleCopy_of_cubeSites (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (cf : Bool × Bool → ℂ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ cf d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {K₁ N₁ : ℕ} [NeZero N₁] (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) (hdvdN : N₁ ∣ N) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt)
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Xt.image (latticeProj K) ∨
        cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Xt.image (latticeProj K)) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      cubeIndex sc K v.1 ∈ Xt.image (latticeProj K) → ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Xt.image (latticeProj K) →
      ψL₁ e = ψL₂ e)
    {ι₁ : Type*} (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : cubeIndex sc K (σ i).1.1 ∈ Xt.image (latticeProj K))
    (wt : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    {e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (he : cubeIndex sc K e.1.1 ∈ Xt.image (latticeProj K)) :
    Matrix.periodize σ (fun e' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvdN e'.1.1, e'.1.2), e'.2)) wt
        (∑ X' : Finset (Fin (n + 1) → ZMod K) with
          X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) =
            Xt.image (latticeProj K₁),
          perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
              cf)
            (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf) cubeNeighbours X') i
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvdN e.1.1, e.1.2), e.2) =
      wt e * perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂ cf)
          (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ cf) cubeNeighbours
          (Xt.image (latticeProj K)) (σ i) e := by
  rw [periodize_sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport L ℓ₁
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁ cf)
    (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf) hn hsc hA₁ hR hK hN₁ hdvdN hadm hXt σ hrow
    wt he, perturbedPolymerKernel_penalizedOperatorC_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn
    hsc hR cf hA₁ hA₂ hblk hz hψ hψL hdvd hodd]

end Connection

end AbelianGauge.OddCover
