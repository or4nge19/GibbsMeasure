/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceChargeConjugation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry
public import GibbsMeasure.Model.ChamberDirac.CoarseTransport
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain

/-!
# Gauge covariance of the weakened coarse families

NLM1 §7, the row covariances in the proof of the gauge identity of `E_k^#`
(`eq:rgnl-gauge-symmetry`, QED3.tex:12320–12354 at 31a47c5), at the carrier's complex families
`H_k(s'', B)`, `Γ_k(s'', B)` and `M_k(X, B)` (`weakenedMeanField`, `weakenedCovariance`,
`weakenedDiracPrimitive`). A real gauge acts on the data by `z ↦ z · dh` on the link field
(`h` the fine gauge, `d` the link field of a gauge), on the fine phases by
`ψ ↦ ψ · h · (κ ∘ β₁)⁻¹`, `κ` any phase on the unit blocks, and on the coarse phases by
`ψ_L ↦ ψ_L · κ · (χ ∘ π)⁻¹`, `χ` a phase on the blocks of `π`. Then, with `D = diag(h)` and
`D_u = diag(κ)` on the unit blocks,
* `H(z · dh, ψ', ψ_L') = D* H(z, ψ, ψ_L) D_u` (`weakenedMeanField_gauge`; the printed ordinary row
  `H_k(s'', B¹)(x, ·) = e^{ieΛ(c)} H_k(s'', B)(x, ·) e^{-ieΛ^u}`, QED3.tex:12333–12340);
* `Γ(z · dh, ψ', ψ_L') = D_u⁻¹ Γ(z, ψ, ψ_L) D_u` (`weakenedCovariance_gauge`; "the row of `Γ_k`
  has the corresponding two-sided gauge covariance", 12344–12345);
* `M(Z; z · dh, ψ', ψ_L') = D_u⁻¹ M(Z; z, ψ, ψ_L) D_u` (`weakenedDiracPrimitive_gauge`; the gauge
  invariance of the bilinear with kernel `M_k`, 12348–12349).

The left and symmetrized polymer propagators (`perturbedPolymerKernelLeft_gauge`,
`perturbedPolymerKernelSym_gauge`) follow from the right ones
(`perturbedPolymerKernel_gauge`) through the transpose, which turns the gauge `h` into `h⁻¹`
(`transpose_conj_gaugeDiag`). The coarse mean of `ψ_L'` is `P_L' = D_u⁻¹ P_L D_u`: the source's
`P_L(B)` depends on the connection and need not commute with `D_u`
(`blockMeanUnits_mul_mul_comp_inv`); its penalty inverse is conjugated
(`coarsePenaltyInverse_conj_of_mul_eq_one`). The barred mean field has the inverse phases,
`H̄(z · dh, ψ', ψ_L') = D H̄(z, ψ, ψ_L) D_u⁻¹` (`barWeakenedMeanField_gauge`, 12340–12341).

The phases of a real gauge `Λ` are those of the gauge data (QED3.tex:12328–12331):
`e^{iq(B - ∇Λ)} = e^{iqB} · d(e^{-iqΛ})` (`expLinkC_sub_gradient`),
`e^{iqτ_k(B - ∇Λ)}(v) = e^{iqτ_k B}(v) e^{-iqΛ(v)} e^{iqΛ(c(v))}`, `c(v)` the block centre
(`expPhaseC_nestedPhaseMap_sub_gradient`, on the torus `…_torusLift_sub_gradient`), and the
coarse transports `e^{iqτ(B - ∇Λ)(z', z)} = e^{iqτB(z', z)} e^{-iqΛ(c_k z)} e^{iqΛ(c_{k+1} z)}`
(`expPhaseC_coarseTransportMap_sub_gradient`). At the source data of `H_k` (QED3.tex:7618–7657:
`z = e^{iqB}`, `ψ = e^{iqτ_k B}`, `ψ_L = e^{iqτB(z', z)}` (`coarseTransportMap`), the block maps
of sides `L^k` and `L`) the rows at `B - ∇Λ` follow with `D = diag(e^{-iqΛ})` and
`D_u = diag(e^{-iqΛ^u})`, `Λ^u(e) = Λ(c_k e)` the value of `Λ` at the centre of the unit block
`e`, "the restriction to unit sites" (QED3.tex:9271), the phase of the reconstruction rows
(`reconstructionInC_expLinkC_sub_gradient`): `weakenedMeanField_expLinkC_sub_gradient`,
`weakenedCovariance_expLinkC_sub_gradient`, `weakenedDiracPrimitive_expLinkC_sub_gradient`,
`barWeakenedMeanField_expLinkC_sub_gradient`. The transported frame `τ_{k+1}`, `ψ_L = 1` of the
norm chain has the next centre `c_{k+1}` instead (rs104 §4; Divergences DEF-CHAMBER-HK-PHASE).

A pure coarse frame change (`h = 1`, `κ = ψ_L⁻¹`, `χ = 1`, `coarsePhase_gauge_data`) moves the
coarse phases into the fine ones (rs104 (20)): with `R = diag(ψ_L)` on the unit labels and `Ĥ`
the family at the fine phases `ψ · (ψ_L ∘ β₁)` and coarse phases `1`, `H = Ĥ R`, `H̄ = Ĥ̄ R⁻¹`,
`Γ = R⁻¹ Γ̂ R`, `M = R⁻¹ M̂ R` and `H Γ = Ĥ Γ̂ R` (`weakenedMeanField_coarsePhase`,
`barWeakenedMeanField_coarsePhase`, `weakenedCovariance_coarsePhase`,
`weakenedDiracPrimitive_coarsePhase`, `weakenedMeanField_mul_weakenedCovariance_coarsePhase`).

These are reductions, NOT the source statement: the E_k^# gauge identity
(`eq:rgnl-gauge-symmetry`) is owed (Divergences NLM1-8.1-M′).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace Parametrix

/-- **Weakened sums of conjugated kernels**: if `S' Z = U S Z U'` for every `Z`, then
`∑_Z t^Z S'(Z) = U (∑_Z t^Z S(Z)) U'` (`weakenedSum_mul_mul`). -/
theorem weakenedSum_eq_mul_mul_of_eq {κ m : Type*} [Fintype κ] [Fintype m]
    {U U' : Matrix m m ℂ} {S S' : Finset κ → Matrix m m ℂ} (hS : ∀ Z, S' Z = U * S Z * U')
    (t : κ → ℂ) : weakenedSum S' t = U * weakenedSum S t * U' := by
  rw [← weakenedSum_mul_mul]
  exact congrArg (weakenedSum · t) (funext hS)

end Parametrix

namespace AffineSignedPerm

/-! ### The transpose of a gauge conjugation -/

section Transpose

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

omit [AddCommGroup X] in
/-- **The transpose of a gauge conjugation** is the conjugation by the inverse gauge:
`(D(h)* A D(h))ᵀ = D(h⁻¹)* Aᵀ D(h⁻¹)`. -/
theorem transpose_conj_gaugeDiag (h : X → Circle)
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h)ᵀ =
      (gaugeDiag (n := n) (s := s) h⁻¹)ᴴ * Aᵀ * gaugeDiag (n := n) (s := s) h⁻¹ := by
  have h1 : (gaugeDiag (n := n) (s := s) h)ᵀ = (gaugeDiag (n := n) (s := s) h⁻¹)ᴴ := by
    rw [diagonal_transpose, diagonal_conjTranspose]
    congr 1
    funext a
    rw [Pi.star_apply, Pi.inv_apply, Circle.coe_inv_eq_conj, RCLike.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h2 : ((gaugeDiag (n := n) (s := s) h)ᴴ)ᵀ = gaugeDiag (n := n) (s := s) h⁻¹ := by
    rw [diagonal_conjTranspose, diagonal_transpose]
    congr 1
    funext a
    rw [Pi.star_apply, Pi.inv_apply, Circle.coe_inv_eq_conj, RCLike.star_def]
  rw [transpose_mul, transpose_mul, h1, h2, Matrix.mul_assoc]

end Transpose

/-! ### The left and symmetrized polymer propagators -/

section Kernel

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ) (h : (Fin (n + 1) → ZMod N) → Circle)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (R R' : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')

/-- **The left polymer propagators of a perturbation are gauge covariant**: if the auxiliary
operators are conjugated by the folded gauge of `h`, the gauge transform of `F'` conjugates
`S'_L(Z)` by `diag(h)` (from `perturbedPolymerKernel_gauge` at `h⁻¹` through the transpose). -/
theorem perturbedPolymerKernelLeft_gauge
    (hR : ∀ k, R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    perturbedPolymerKernelLeft L ℓ₁ J sc R'
        ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) X' Z =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z *
        gaugeDiag (n := n) (s := s) h := by
  refine transpose_injective ?_
  rw [transpose_perturbedPolymerKernelLeft, transpose_conj_gaugeDiag, transpose_conj_gaugeDiag,
    transpose_perturbedPolymerKernelLeft]
  refine perturbedPolymerKernel_gauge (L := L) (ℓ₁ := ℓ₁) (J := J) (sc := sc) (h := h⁻¹)
    (F' := F'ᵀ) (R := fun k ↦ (R k)ᵀ) (R' := fun k ↦ (R' k)ᵀ) (X' := X') (Z := Z) fun k ↦ ?_
  rw [hR k, transpose_conj_gaugeDiag]
  rfl

/-- **The symmetrized polymer propagators of a perturbation are gauge covariant.** -/
theorem perturbedPolymerKernelSym_gauge
    (hR : ∀ k, R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    perturbedPolymerKernelSym L ℓ₁ J sc R'
        ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) X' Z =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedPolymerKernelSym L ℓ₁ J sc R F' X' Z *
        gaugeDiag (n := n) (s := s) h := by
  rw [perturbedPolymerKernelSym, perturbedPolymerKernelSym,
    perturbedPolymerKernelLeft_gauge L ℓ₁ J sc h F' R R' X' Z hR,
    perturbedPolymerKernel_gauge (L := L) (ℓ₁ := ℓ₁) (J := J) (sc := sc) (h := h) (F' := F')
      (R := R) (R' := R') (X' := X') (Z := Z) hR,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

end Kernel

/-! ### The penalized operators and the block maps -/

section Families

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  (h : (Fin (n + 1) → ZMod N) → Circle) (κ : B₁ → ℂˣ) (χ : Bc → ℂˣ)

omit [DecidableEq Bc] in
/-- **The block maps under a real gauge**: the fine phases `ψ h (κ ∘ β₁)⁻¹` give
`Q♯' = D* Q♯ D_u`, `D = diag(h)`, `D_u = diag(κ)` (`blockLiftUnits_gauge`). -/
theorem blockLiftUnits_gaugeDiag :
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) := by
  have hQ := blockLiftUnits_gauge (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
    (fun x ↦ Circle.toUnits (h x)) κ
  beta_reduce at hQ
  rw [hQ]
  congr 2
  rw [diagonal_conjTranspose]
  congr 1
  funext a
  rw [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, Pi.star_apply,
    RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

omit [DecidableEq Bc] in
/-- **The block average under a real gauge**: `Q' = D_u⁻¹ Q D` (`blockAverageUnits_gauge`). -/
theorem blockAverageUnits_gaugeDiag :
    blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) =
      diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) * blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        gaugeDiag (n := n) (s := s) h := by
  have hQ := blockAverageUnits_gauge (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
    (fun x ↦ Circle.toUnits (h x)) κ
  beta_reduce at hQ
  rw [hQ]
  congr 1

/-- **The coarse mean of gauged coarse phases**: for `ψ_L' = ψ_L κ (χ ∘ π)⁻¹`,
`P_L' = D_u⁻¹ P_L D_u`, `D_u = diag(κ)`; the phase `χ ∘ π`, constant on the blocks of `π`,
drops out (`blockMeanUnits_mul_comp`, `blockMeanUnits_mul_right`). -/
theorem blockMeanUnits_mul_mul_comp_inv :
    blockMeanUnits (s := s) π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹) =
      diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) * blockMeanUnits (s := s) π ψL *
        diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) := by
  have h1 := blockMeanUnits_mul_comp (s := s) π (fun e ↦ ψL e * κ e) χ⁻¹
  simp only [Pi.inv_apply] at h1
  rw [h1, blockMeanUnits_mul_right]

omit [DecidableEq Bc] in
/-- **The means under a real gauge**: `Π₁' = D* Π₁ D`. -/
theorem blockLiftUnits_mul_blockAverageUnits_gaugeDiag :
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) *
      blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) *
        gaugeDiag (n := n) (s := s) h := by
  rw [blockLiftUnits_gaugeDiag, blockAverageUnits_gaugeDiag]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal fun e : B₁ × s ↦ (κ e.1 : ℂ)),
    diagonal_mul_diagonal_inv (s := s) κ, Matrix.one_mul]

/-- **The coarse means under a real gauge**: `Π_L' = D* Π_L D` at the gauged coarse phases
`ψ_L κ (χ ∘ π)⁻¹`. -/
theorem blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_gaugeDiag :
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) *
      blockMeanUnits (s := s) π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹) *
      blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        blockMeanUnits (s := s) π ψL * blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) *
        gaugeDiag (n := n) (s := s) h := by
  have hD := diagonal_mul_diagonal_inv (s := s) κ
  have hP : ∀ Y : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) *
        (diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) * (blockMeanUnits (s := s) π ψL *
          (diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) *
            (diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) * Y)))) =
      blockMeanUnits (s := s) π ψL * Y := fun Y ↦ by
    rw [← Matrix.mul_assoc (diagonal fun e : B₁ × s ↦ (κ e.1 : ℂ)), hD, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal fun e : B₁ × s ↦ (κ e.1 : ℂ)), hD, Matrix.one_mul]
  rw [blockLiftUnits_gaugeDiag, blockAverageUnits_gaugeDiag, blockMeanUnits_mul_mul_comp_inv]
  simp only [Matrix.mul_assoc, hP]

/-- **Gauge covariance of the penalized operator** (FBM1 eq:intro-penalized-operator at complex
data): the link field `z · dh`, the fine phases `ψ h (κ ∘ β₁)⁻¹` and the coarse phases
`ψ_L κ (χ ∘ π)⁻¹` conjugate `D_z + M + ∑ c E Π` by `diag(h)`
(`blockedChamberDiracC_mul_gaugeLinkField`). -/
theorem penalizedOperatorC_gauge (cf : Bool × Bool → ℂ) :
    penalizedOperatorC γ w ρ p β₁ M Γ π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)
        (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) cf =
      (gaugeDiag (n := n) (s := s) h)ᴴ * penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf *
        gaugeDiag (n := n) (s := s) h := by
  unfold penalizedOperatorC
  rw [blockLiftUnits_mul_blockAverageUnits_gaugeDiag,
    blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_gaugeDiag,
    blockedChamberDiracC_mul_gaugeLinkField]

omit [NeZero K] in
/-- **Gauge covariance of the local operators of the penalized operator**: for `p` with unit
steps, the gauge data conjugate `F_y(A^W)` at the corner `k` by the folded gauge
(`chartBlockedChamberDiracC_gauge`). -/
theorem chartPenalizedOperatorC_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (cf : Bool × Bool → ℂ) (k : Fin (n + 1) → ZMod K) :
    chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)
        (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) cf k =
      (gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ *
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k *
        gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) := by
  have hd : gaugeLinkField p h = gaugeLinkField (ZMod.torusCast N) h := by
    funext l
    simp only [gaugeLinkField, hp, ZMod.torusCast_single]
  unfold chartPenalizedOperatorC
  rw [hd, blockLiftUnits_mul_blockAverageUnits_gaugeDiag,
    blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_gaugeDiag,
    chartBlockedChamberDiracC_gauge]

omit [Fintype κ'] in
/-- **The polymer propagators of the penalized operator under a real gauge**: `S'(Z)` at the
gauge data is `D* S'(Z) D`. -/
theorem perturbedPolymerKernel_penalizedOperatorC_gauge
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (cf : Bool × Bool → ℂ) (Z : Finset κ') :
    perturbedPolymerKernel L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)
          (z * fun l ↦ (gaugeLinkField p h l : ℂ))
          (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)
          (z * fun l ↦ (gaugeLinkField p h l : ℂ))
          (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) cf) X' Z =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedPolymerKernel L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf) X' Z * gaugeDiag (n := n) (s := s) h := by
  rw [penalizedOperatorC_gauge]
  refine perturbedPolymerKernel_gauge (L := L) (ℓ₁ := ℓ₁) (J := J) (sc := sc) (h := h)
    (F' := penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf)
    (R := chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf) (R' := _) (X' := X')
    (Z := Z) (hR := fun k ↦ ?_)
  exact chartPenalizedOperatorC_gauge γ w ρ p L ℓ₁ β₁ M J sc Γ π ψL z ψ h κ χ hp cf k

omit [Fintype κ'] in
/-- **The symmetrized polymer propagators of the penalized operator under a real gauge.** -/
theorem perturbedPolymerKernelSym_penalizedOperatorC_gauge
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (cf : Bool × Bool → ℂ) (Z : Finset κ') :
    perturbedPolymerKernelSym L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)
          (z * fun l ↦ (gaugeLinkField p h l : ℂ))
          (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)
          (z * fun l ↦ (gaugeLinkField p h l : ℂ))
          (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) cf) X' Z =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedPolymerKernelSym L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf) X' Z * gaugeDiag (n := n) (s := s) h := by
  rw [penalizedOperatorC_gauge]
  refine perturbedPolymerKernelSym_gauge L ℓ₁ J sc h
    (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf)
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf) _ X' Z fun k ↦ ?_
  exact chartPenalizedOperatorC_gauge γ w ρ p L ℓ₁ β₁ M J sc Γ π ψL z ψ h κ χ hp cf k

/-! ### The weakened families -/

/-- **Gauge covariance of the weakened mean field** (reduction of the printed ordinary row
`H_k(s'', B¹)(x, ·) = e^{ieΛ(c)} H_k(s'', B)(x, ·) e^{-ieΛ^u}`, QED3.tex:12333–12340, to the
phases of the gauge data): `H(t; z · dh, ψ h (κ ∘ β₁)⁻¹, ψ_L κ (χ ∘ π)⁻¹) = D* H(t; z, ψ, ψ_L) D_u`,
`D_u = diag(κ)`. -/
theorem weakenedMeanField_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (t : κ' → ℂ) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹) a b
        (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) t =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t *
        diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) := by
  have h2 : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      gaugeDiag (n := n) (s := s) h * ((gaugeDiag (n := n) (s := s) h)ᴴ * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, gaugeDiag_mul_conjTranspose, Matrix.one_mul]
  unfold weakenedMeanField
  rw [Parametrix.weakenedSum_eq_mul_mul_of_eq (fun Z ↦
      perturbedPolymerKernel_penalizedOperatorC_gauge γ w ρ p L ℓ₁ β₁ M _ sc Γ X' π ψL z ψ h κ χ
        hp _ Z), blockLiftUnits_gaugeDiag]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h2]

/-- **The coarse penalty inverse under a conjugation**: `𝓑(U S U', U P U') = U 𝓑(S, P) U'` for
mutually inverse `U`, `U'` (`penaltyPiece_conj_of_mul_eq_one`). -/
theorem coarsePenaltyInverse_conj_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U U' : Matrix ι ι ℂ} (hU : U * U' = 1) (hU' : U' * U = 1) (S P : Matrix ι ι ℂ)
    (b c y : ℝ) :
    coarsePenaltyInverse (U * S * U') (U * P * U') b c y =
      U * coarsePenaltyInverse S P b c y * U' := by
  have h1 : U * 1 * U' = 1 := by rw [Matrix.mul_one, hU]
  unfold coarsePenaltyInverse
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := penaltyPiece_conj_of_mul_eq_one hU hU' S 1 P x
  rw [h1] at hx
  rw [hx, Matrix.mul_smul, Matrix.smul_mul]

/-- **Gauge covariance of the weakened coarse covariance** (reduction of "the row of `Γ_k` has the
corresponding two-sided gauge covariance", QED3.tex:12344–12345, to the phases of the gauge data):
`Γ(t; z · dh, ψ h (κ ∘ β₁)⁻¹, ψ_L κ (χ ∘ π)⁻¹) = D_u⁻¹ Γ(t; z, ψ, ψ_L) D_u`; the coarse penalty
inverse of `P_L' = D_u⁻¹ P_L D_u` is conjugated (`coarsePenaltyInverse_conj_of_mul_eq_one`). -/
theorem weakenedCovariance_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (t : κ' → ℂ) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹) a b c
        (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) t =
      diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t *
        diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) := by
  have hD := diagonal_mul_diagonal_inv (s := s) κ
  have hD' := diagonal_mul_diagonal_inv (s := s) κ⁻¹
  have hS := diagonal_mul_kronecker_one_mul_diagonal_inv κ⁻¹ Γ
  simp only [Pi.inv_apply, inv_inv] at hD' hS
  have hB : coarsePenaltyInverse (1 ⊗ₖ Γ)
      (blockMeanUnits (s := s) π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)) b c 0 =
      diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) *
        coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) := by
    rw [blockMeanUnits_mul_mul_comp_inv, ← coarsePenaltyInverse_conj_of_mul_eq_one hD' hD, hS]
  have h1 : ∀ Y : Matrix (B₁ × s) (B₁ × s) ℂ, diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) *
      (diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  have h2 : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      gaugeDiag (n := n) (s := s) h * ((gaugeDiag (n := n) (s := s) h)ᴴ * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, gaugeDiag_mul_conjTranspose, Matrix.one_mul]
  unfold weakenedCovariance
  rw [Parametrix.weakenedSum_eq_mul_mul_of_eq (fun Z ↦
      perturbedPolymerKernelSym_penalizedOperatorC_gauge γ w ρ p L ℓ₁ β₁ M _ sc Γ X' π ψL z ψ h
        κ χ hp _ Z), blockLiftUnits_gaugeDiag, blockAverageUnits_gaugeDiag, hB]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    h1, h2]

omit [Fintype κ'] in
/-- **Gauge covariance of the local Dirac primitives** (reduction of the gauge invariance of the
bilinear with kernel `M_k`, QED3.tex:12348–12349, to the phases of the gauge data):
`M(Z; z · dh, ψ h (κ ∘ β₁)⁻¹, ψ_L κ (χ ∘ π)⁻¹) = D_u⁻¹ M(Z; z, ψ, ψ_L) D_u`. -/
theorem weakenedDiracPrimitive_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (Z : Finset κ') :
    weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹) a b
        (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) Z =
      diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z *
        diagonal (fun e : B₁ × s ↦ (κ e.1 : ℂ)) := by
  have h2 : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      gaugeDiag (n := n) (s := s) h * ((gaugeDiag (n := n) (s := s) h)ᴴ * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, gaugeDiag_mul_conjTranspose, Matrix.one_mul]
  unfold weakenedDiracPrimitive
  rw [perturbedPolymerKernelSym_penalizedOperatorC_gauge γ w ρ p L ℓ₁ β₁ M _ sc Γ X' π ψL z ψ h κ
      χ hp _ Z, blockLiftUnits_gaugeDiag, blockAverageUnits_gaugeDiag]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h2]

/-- **Gauge covariance of the barred weakened mean field** (reduction of "the barred row has the
inverse phases", QED3.tex:12340–12341, to the phases of the gauge data):
`H̄(t; z · dh, ψ h (κ ∘ β₁)⁻¹, ψ_L κ (χ ∘ π)⁻¹) = D H̄(t; z, ψ, ψ_L) D_u⁻¹`, `H̄` reading the
inverse data, at which the gauge is `h⁻¹`, `κ⁻¹`, `χ⁻¹` (`weakenedMeanField_gauge`); `D` and
`D_u` commute with the spin matrices. -/
theorem barWeakenedMeanField_gauge (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (V V' : Matrix s s ℂ) (t : κ' → ℂ) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π (fun e ↦ ψL e * κ e * (χ (π e))⁻¹) a b
        (z * fun l ↦ (gaugeLinkField p h l : ℂ))
        (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹) V V' t =
      gaugeDiag (n := n) (s := s) h *
        barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ V V' t *
        diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) := by
  have hz : (z * fun l ↦ (gaugeLinkField p h l : ℂ))⁻¹ =
      z⁻¹ * fun l ↦ (gaugeLinkField p h⁻¹ l : ℂ) := by
    funext l
    have hl : gaugeLinkField p h⁻¹ l = (gaugeLinkField p h l)⁻¹ := by
      simp only [gaugeLinkField, Pi.inv_apply, _root_.mul_inv_rev, inv_inv]
      exact mul_comm _ _
    simp only [Pi.inv_apply, Pi.mul_apply, hl, Circle.coe_inv, mul_inv]
  have hψ : (fun v ↦ ψ v * Circle.toUnits (h v.1) * (κ (β₁ v.1))⁻¹)⁻¹ =
      fun v ↦ ψ⁻¹ v * Circle.toUnits (h⁻¹ v.1) * (κ⁻¹ (β₁ v.1))⁻¹ := by
    funext v
    simp only [Pi.inv_apply, mul_inv, map_inv]
  have hψL : (fun e ↦ ψL e * κ e * (χ (π e))⁻¹)⁻¹ =
      fun e ↦ ψL⁻¹ e * κ⁻¹ e * (χ⁻¹ (π e))⁻¹ := by
    funext e
    simp only [Pi.inv_apply, mul_inv]
  have hD : (gaugeDiag (n := n) (s := s) h⁻¹)ᴴ = gaugeDiag (n := n) (s := s) h := by
    rw [diagonal_conjTranspose]
    refine congrArg diagonal (funext fun a ↦ ?_)
    rw [Pi.star_apply, Pi.inv_apply, Circle.coe_inv_eq_conj, starRingEnd_apply, star_star]
  have hV' : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        (gaugeDiag (n := n) (s := s) h * Y) = gaugeDiag (n := n) (s := s) h *
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') * Y) := fun Y ↦ by
    conv_rhs => rw [← conj_diagonal_one_kronecker (n := n) (s := s) h V']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gaugeDiag (n := n) (s := s) h), gaugeDiag_mul_conjTranspose,
      Matrix.one_mul]
  have hV : diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * diagonal (fun e : B₁ × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) := by
    have h1 := diagonal_mul_kronecker_one_mul_diagonal_inv κ⁻¹ V
    have h2 := diagonal_mul_diagonal_inv (s := s) κ⁻¹⁻¹
    simp only [Pi.inv_apply, inv_inv] at h1 h2
    conv_rhs => rw [← h1]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  unfold barWeakenedMeanField
  rw [hz, hψ, hψL, weakenedMeanField_gauge γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ h⁻¹ κ⁻¹
    χ⁻¹ hp t, hD]
  simp only [Pi.inv_apply, Matrix.mul_assoc, hV, hV']

end Families

/-! ### The weakened families in a coarse frame -/

section Frame

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

omit [DecidableEq Bc] [Fintype s] [NeZero N] [DecidableEq B₁] [Fintype B₁] in
/-- **The gauge data of a pure coarse frame change**: at `h = 1`, `κ = ψ_L⁻¹`, `χ = 1` the
coarse phases become `1`, the link field is unchanged, the fine phases become `ψ · (ψ_L ∘ β₁)`
and the fine gauge diagonal is `1`. -/
theorem coarsePhase_gauge_data :
    ((fun e ↦ ψL e * ψL⁻¹ e * ((1 : Bc → ℂˣ) (π e))⁻¹) = 1) ∧
      ((z * fun l ↦ (gaugeLinkField p (1 : (Fin (n + 1) → ZMod N) → Circle) l : ℂ)) = z) ∧
      ((fun v ↦ ψ v * Circle.toUnits ((1 : (Fin (n + 1) → ZMod N) → Circle) v.1) *
          (ψL⁻¹ (β₁ v.1))⁻¹) = fun v ↦ ψ v * ψL (β₁ v.1)) ∧
      (gaugeDiag (n := n) (s := s) (1 : (Fin (n + 1) → ZMod N) → Circle))ᴴ = 1 := by
  refine ⟨funext fun e ↦ by simp, ?_, funext fun v ↦ by simp, ?_⟩
  · rw [gaugeLinkField_one]
    funext l
    simp
  · simp [gaugeDiag]

/-- **The mean field in the source frame** (rs104 (20), `Ĥ = H R⁻¹`): the weakened mean field at
the coarse phases `ψ_L` is the one at the fine phases `ψ · (ψ_L ∘ β₁)` and coarse phases `1`,
times `R = diag(ψ_L)` on the unit labels (`weakenedMeanField_gauge` at `h = 1`, `κ = ψ_L⁻¹`). -/
theorem weakenedMeanField_coarsePhase (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (t : κ' → ℂ) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (fun v ↦ ψ v * ψL (β₁ v.1)) t *
        diagonal (fun e : B₁ × s ↦ (ψL e.1 : ℂ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := coarsePhase_gauge_data (s := s) p β₁ π ψL z ψ
  have hg := weakenedMeanField_gauge γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ 1 ψL⁻¹ 1 hp t
  rw [h1, h2, h3, h4, Matrix.one_mul] at hg
  have hD := diagonal_mul_diagonal_inv (s := s) ψL⁻¹
  simp only [Pi.inv_apply, inv_inv] at hg hD
  rw [hg, Matrix.mul_assoc, hD, Matrix.mul_one]

/-- **The barred mean field in the source frame** (rs104 (20), `Ĥ̄ = H̄ R`):
`H̄(ψ_L) = H̄(1; ψ · (ψ_L ∘ β₁)) R⁻¹` (`barWeakenedMeanField_gauge` at `h = 1`, `κ = ψ_L⁻¹`). -/
theorem barWeakenedMeanField_coarsePhase (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (V V' : Matrix s s ℂ) (t : κ' → ℂ) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ V V' t =
      barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (fun v ↦ ψ v * ψL (β₁ v.1))
        V V' t * diagonal (fun e : B₁ × s ↦ (((ψL e.1)⁻¹ : ℂˣ) : ℂ)) := by
  obtain ⟨h1, h2, h3, -⟩ := coarsePhase_gauge_data (s := s) p β₁ π ψL z ψ
  have h4 : gaugeDiag (n := n) (s := s) (1 : (Fin (n + 1) → ZMod N) → Circle) = 1 := by
    simp [gaugeDiag]
  have hg := barWeakenedMeanField_gauge γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ 1 ψL⁻¹ 1 hp V V' t
  rw [h1, h2, h3, h4, Matrix.one_mul] at hg
  have hD := diagonal_mul_diagonal_inv (s := s) ψL
  simp only [Pi.inv_apply, inv_inv] at hg
  rw [hg, Matrix.mul_assoc, hD, Matrix.mul_one]

/-- **The coarse covariance in the source frame** (rs104 (20), `Γ̂ = R Γ R⁻¹`):
`Γ(ψ_L) = R⁻¹ Γ(1; ψ · (ψ_L ∘ β₁)) R` (`weakenedCovariance_gauge` at `h = 1`, `κ = ψ_L⁻¹`). -/
theorem weakenedCovariance_coarsePhase (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (t : κ' → ℂ) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t =
      diagonal (fun e : B₁ × s ↦ (((ψL e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b c z (fun v ↦ ψ v * ψL (β₁ v.1)) t *
        diagonal (fun e : B₁ × s ↦ (ψL e.1 : ℂ)) := by
  obtain ⟨h1, h2, h3, -⟩ := coarsePhase_gauge_data (s := s) p β₁ π ψL z ψ
  have hg := weakenedCovariance_gauge γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ 1 ψL⁻¹ 1 hp t
  rw [h1, h2, h3] at hg
  simp only [Pi.inv_apply, inv_inv] at hg
  have hD' := diagonal_mul_diagonal_inv (s := s) ψL⁻¹
  simp only [Pi.inv_apply, inv_inv] at hD'
  rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD', Matrix.one_mul, Matrix.mul_assoc, hD',
    Matrix.mul_one]

omit [Fintype κ'] in
/-- **The Dirac primitives in the source frame** (rs104 (20), `M̂ = R M R⁻¹`):
`M(Z; ψ_L) = R⁻¹ M(Z; 1, ψ · (ψ_L ∘ β₁)) R` (`weakenedDiracPrimitive_gauge` at `h = 1`,
`κ = ψ_L⁻¹`). -/
theorem weakenedDiracPrimitive_coarsePhase (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (Z : Finset κ') :
    weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z =
      diagonal (fun e : B₁ × s ↦ (((ψL e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (fun v ↦ ψ v * ψL (β₁ v.1)) Z *
        diagonal (fun e : B₁ × s ↦ (ψL e.1 : ℂ)) := by
  obtain ⟨h1, h2, h3, -⟩ := coarsePhase_gauge_data (s := s) p β₁ π ψL z ψ
  have hg := weakenedDiracPrimitive_gauge γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ 1 ψL⁻¹ 1 hp Z
  rw [h1, h2, h3] at hg
  simp only [Pi.inv_apply, inv_inv] at hg
  have hD' := diagonal_mul_diagonal_inv (s := s) ψL⁻¹
  simp only [Pi.inv_apply, inv_inv] at hD'
  rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD', Matrix.one_mul, Matrix.mul_assoc, hD',
    Matrix.mul_one]

/-- **The fluctuation columns in the source frame** (rs104 (20)–(31), `Ĥ Γ̂ = H Γ R⁻¹`):
`H(ψ_L) Γ(ψ_L) = Ĥ Γ̂ R`, the factors `R R⁻¹` between the two families cancelling. -/
theorem weakenedMeanField_mul_weakenedCovariance_coarsePhase
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (t t' : κ' → ℂ) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t' =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (fun v ↦ ψ v * ψL (β₁ v.1)) t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b c z (fun v ↦ ψ v * ψL (β₁ v.1)) t' *
        diagonal (fun e : B₁ × s ↦ (ψL e.1 : ℂ)) := by
  rw [weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hp t,
    weakenedCovariance_coarsePhase γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ hp t']
  have hD := diagonal_mul_diagonal_inv (s := s) ψL
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal fun e : B₁ × s ↦ (ψL e.1 : ℂ)), hD, Matrix.one_mul]

end Frame

/-! ### The phases of a real gauge -/

section Phases

open LatticeGauge.Abelian

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The link field of a real gauge** in the cubical form of the chamber data:
`e^{iq(B - ∇Λ)} = e^{iqB} · d(e^{-iqΛ})` (`linkPhaseC_sub_gradient`). -/
theorem expLinkC_sub_gradient (q : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) (Λ : X → ℝ) :
    expLinkC q (fun c ↦ (B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) Λ l : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) *
        fun l ↦ (gaugeLinkField p (fun x ↦ Circle.exp (-(q * Λ x))) l : ℂ) :=
  linkPhaseC_sub_gradient p q B Λ

/-- **The nested phases of a real gauge** (the telescoped gradient along the contours,
QED3.tex:12328–12331): `e^{iqτ_k(B - ∇Λ)(v)} = e^{iqτ_k B(v)} e^{-iqΛ(v)} e^{iqΛ(c(v))}`, `c(v)`
the image of the centre of the block of side `L^k` of `lift v` (`nestedPhaseMap_gradient`). -/
theorem expPhaseC_nestedPhaseMap_sub_gradient (L k : ℕ) {lift : X → Fin (n + 1) → ℤ}
    (hlift : ∀ x, p (lift x) = x) (q : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) (Λ : X → ℝ) :
    expPhaseC q (nestedPhaseMap p L k lift)
        (fun c ↦ (B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm c)) =
      fun v ↦ expPhaseC q (nestedPhaseMap p L k lift)
          (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) v *
        Circle.toUnits (Circle.exp (-(q * Λ v.1))) *
        (Circle.toUnits (Circle.exp
          (-(q * Λ (p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift v.1))))))))⁻¹ := by
  have hg : (fun c ↦ (B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) Λ l : ℂ))
      (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) - fun l ↦
        ((Λ ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
          Λ (linkEquiv.symm l).1 : ℝ) : ℂ) := by
    funext c
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
    simp only [Pi.sub_apply, LatticeLink.equivCubicalCell, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, LatticeLink.equivProd_symm_apply, gradient_apply,
      LatticeLink.target]
  funext v
  refine Units.ext ?_
  rw [hg, coe_expPhaseC, map_sub, Pi.sub_apply, nestedPhaseMap_gradient p L k hlift,
    Units.val_mul, Units.val_mul, coe_expPhaseC, Units.val_inv_eq_inv_val, Circle.toUnits_apply,
    Units.val_mk0, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The nested phases of a real gauge on the torus** at the source level `k`: on
`(ℤ/L^k L N')^{n+1}` the centre `c_k(v)` of the block of side `L^k` of `torusLift v` is that of the
unit block `torusBlockIndex (L^k) (L N') v` (`blockIndex_torusLift_eq_torusLift_torusCoarse`), so
the gauge data have the fine phases `ψ h (κ ∘ β₁)⁻¹` of `weakenedMeanField_gauge`, `h = e^{-iqΛ}`,
`β₁` the unit blocks and `κ(e) = e^{-iqΛ(c_k e)}` at the centre of the unit block `e`. -/
theorem expPhaseC_nestedPhaseMap_torusLift_sub_gradient {L N' : ℕ} (k : ℕ)
    [NeZero (L ^ k * (L * N'))] (q : ℝ)
    (B : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) → ℂ)
    (Λ : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) → ℝ) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (fun c ↦ (B - fun l ↦
          (gradient (fun ν ↦ ZMod.torusCast _ (Pi.single ν 1)) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm c)) =
      fun v ↦ expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) v *
        Circle.toUnits (Circle.exp (-(q * Λ v.1))) *
        (Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k)
          (ZMod.torusLift (torusBlockIndex (L ^ k) (L * N') v.1))))))))⁻¹ := by
  rw [expPhaseC_nestedPhaseMap_sub_gradient (ZMod.torusCast (L ^ k * (L * N'))) L k
    (ZMod.torusCast_torusLift (L ^ k * (L * N'))) q B Λ]
  funext v
  rw [blockIndex_torusLift_eq_torusLift_torusCoarse]
  rfl

/-- **The coarse transports of a real gauge** (FBM1's `U_{B - dΛ}(z', z)`, telescoped along the
contour from the centre `c_{k+1}(z)` of the block of side `L^{k+1}` to the centre `c_k(z)` of the
unit block `z`, `coarseTransportMap_gradient`):
`e^{iqτ(B - ∇Λ)(z', z)} = e^{iqτB(z', z)} e^{-iqΛ(c_k z)} e^{iqΛ(c_{k+1} z)}`. -/
theorem expPhaseC_coarseTransportMap_sub_gradient (L k N₁ : ℕ) [NeZero N₁] (q : ℝ)
    (B : LatticeLink X (Fin (n + 1)) → ℂ) (Λ : X → ℝ) :
    expPhaseC q (coarseTransportMap p L k N₁)
        (fun c ↦ (B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm c)) =
      fun z ↦ expPhaseC q (coarseTransportMap p L k N₁)
          (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) z *
        Circle.toUnits (Circle.exp (-(q * Λ (p (blockCenter (L ^ k) (ZMod.torusLift z)))))) *
        (Circle.toUnits (Circle.exp (-(q * Λ (p (blockCenter (L ^ (k + 1))
          (blockIndex L (ZMod.torusLift z))))))))⁻¹ := by
  have hg : (fun c ↦ (B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) Λ l : ℂ))
      (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) - fun l ↦
        ((Λ ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
          Λ (linkEquiv.symm l).1 : ℝ) : ℂ) := by
    funext c
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
    simp only [Pi.sub_apply, LatticeLink.equivCubicalCell, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, LatticeLink.equivProd_symm_apply, gradient_apply,
      LatticeLink.target]
  funext z
  refine Units.ext ?_
  rw [hg, coe_expPhaseC, map_sub, Pi.sub_apply, coarseTransportMap_gradient p L k N₁ Λ z,
    Units.val_mul, Units.val_mul, coe_expPhaseC, Units.val_inv_eq_inv_val, Circle.toUnits_apply,
    Units.val_mk0, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end Phases

/-! ### The chamber rows at a real gauge -/

section Chamber

open LatticeGauge.Abelian

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L N' K : ℕ} (k : ℕ)
  [NeZero L] [NeZero (L ^ k * (L * N'))] [NeZero (L * N')] [NeZero K] (ℓ₁ : ℕ) [NeZero ℓ₁]
  (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (a b c q : ℝ)
  (B : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) → ℂ)
  (Λ : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) → ℝ)

omit [NeZero L] in
/-- **The chamber link field and phases at a real gauge** at the source data
(QED3.tex:7618–7657, 12328–12331): `e^{iq(B - ∇Λ)}`, `e^{iqτ_k(B - ∇Λ)}` and the coarse
transports `e^{iqτ(B - ∇Λ)(z', z)}` are the gauge data of `weakenedMeanField_gauge` at
`h = e^{-iqΛ}`, `κ(e) = e^{-iqΛ(c_k e)}` at the centre `c_k e` of the unit block `e`, and
`χ(c) = e^{-iqΛ(c_{k+1} c)}` at the centre of the block of side `L^{k+1}` over the `L`-block `c`
(`expLinkC_sub_gradient`, `expPhaseC_nestedPhaseMap_torusLift_sub_gradient`,
`expPhaseC_coarseTransportMap_sub_gradient`; `∇` along the unit steps). -/
theorem expLinkC_expPhaseC_sub_gradient :
    (expLinkC q fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
        (LatticeLink.equivCubicalCell.symm y)) =
        (expLinkC q fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) * (fun l ↦
          (gaugeLinkField (ZMod.torusCast _) (fun x ↦ Circle.exp (-(q * Λ x))) l : ℂ)) ∧
      expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) =
        (fun v ↦ expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) v *
          Circle.toUnits (Circle.exp (-(q * Λ v.1))) *
          (Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k)
            (ZMod.torusLift (torusBlockIndex (L ^ k) (L * N') v.1))))))))⁻¹) ∧
      expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
          (fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) =
        fun e ↦ expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
            (fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) e *
          Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k)
            (ZMod.torusLift e)))))) *
          (Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ (k + 1))
            (ZMod.torusLift (torusBlockIndex L N' e))))))))⁻¹ := by
  have hz := expLinkC_sub_gradient (ZMod.torusCast (L ^ k * (L * N'))) q B Λ
  have hψ := expPhaseC_nestedPhaseMap_torusLift_sub_gradient (n := n) (L := L) (N' := N') k q B Λ
  have hU := expPhaseC_coarseTransportMap_sub_gradient (ZMod.torusCast (L ^ k * (L * N'))) L k
    (L * N') q B Λ
  simp only [ZMod.torusCast_single] at hz hψ hU
  refine ⟨hz, hψ, hU.trans (funext fun e ↦ ?_)⟩
  rw [blockIndex_torusLift_eq_torusLift_torusCoarse]
  rfl

/-- **The chamber mean field at a real gauge** at the source data (the printed ordinary row
`H_k(s'', B - dΛ)(x, ·) = e^{ieΛ(c)} H_k(s'', B)(x, ·) e^{-ieΛ^u}`, QED3.tex:12333–12340, at
`z = e^{iqB}`, `ψ = e^{iqτ_k B}`, `ψ_L = e^{iqτB(z', z)}`, QED3.tex:7618–7657):
`H(B - ∇Λ) = D* H(B) D_u`, `D = diag(e^{-iqΛ})`, `D_u = diag(e^{-iqΛ^u})`,
`Λ^u(e) = Λ(c_k e)` the value at the centre of the unit block `e` (QED3.tex:9271). -/
theorem weakenedMeanField_expLinkC_sub_gradient (t : κ' → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ X'
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
          fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) a b
        (expLinkC q fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) t =
      (gaugeDiag (n := n) (s := s) fun x ↦ Circle.exp (-(q * Λ x)))ᴴ *
        weakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc
          Γ X' (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) a b
          (expLinkC q fun y ↦ B (LatticeLink.equivCubicalCell.symm y))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) t *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) := by
  obtain ⟨hz, hψ, hU⟩ := expLinkC_expPhaseC_sub_gradient k q B Λ
  rw [hz, hψ, hU]
  refine (weakenedMeanField_gauge γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b _ _
    (fun x ↦ Circle.exp (-(q * Λ x))) (fun e ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e)))))))
    (fun c ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ (k + 1)) (ZMod.torusLift c)))))))
    (ZMod.torusCast_single _) t).trans ?_
  simp only [Circle.toUnits_apply, Units.val_mk0]

/-- **The chamber coarse covariance at a real gauge** at the source data ("the row of `Γ_k` has
the corresponding two-sided gauge covariance", QED3.tex:12344–12345):
`Γ(B - ∇Λ) = D_u⁻¹ Γ(B) D_u`, `D_u = diag(e^{-iqΛ^u})`, `Λ^u(e) = Λ(c_k e)`. -/
theorem weakenedCovariance_expLinkC_sub_gradient (t : κ' → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        X' (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
          fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) a b c
        (expLinkC q fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) t =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ)) *
        weakenedCovariance γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc
          Γ X' (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) a b c
          (expLinkC q fun y ↦ B (LatticeLink.equivCubicalCell.symm y))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) t *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) := by
  obtain ⟨hz, hψ, hU⟩ := expLinkC_expPhaseC_sub_gradient k q B Λ
  rw [hz, hψ, hU]
  refine (weakenedCovariance_gauge γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b c _ _
    (fun x ↦ Circle.exp (-(q * Λ x))) (fun e ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e)))))))
    (fun c ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ (k + 1)) (ZMod.torusLift c)))))))
    (ZMod.torusCast_single _) t).trans ?_
  simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_inv,
    ← Circle.exp_neg, neg_neg]

omit [Fintype κ'] in
/-- **The chamber Dirac primitives at a real gauge** at the source data (the gauge invariance of
the bilinear with kernel `M_k`, QED3.tex:12348–12349): `M(Z; B - ∇Λ) = D_u⁻¹ M(Z; B) D_u`. -/
theorem weakenedDiracPrimitive_expLinkC_sub_gradient (Z : Finset κ') :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc
        Γ X' (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k
          (L * N')) fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) a b
        (expLinkC q fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) Z =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ)) *
        weakenedDiracPrimitive γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M
          sc Γ X' (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) a b
          (expLinkC q fun y ↦ B (LatticeLink.equivCubicalCell.symm y))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) Z *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) := by
  obtain ⟨hz, hψ, hU⟩ := expLinkC_expPhaseC_sub_gradient k q B Λ
  rw [hz, hψ, hU]
  refine (weakenedDiracPrimitive_gauge γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b _ _
    (fun x ↦ Circle.exp (-(q * Λ x))) (fun e ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e)))))))
    (fun c ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ (k + 1)) (ZMod.torusLift c)))))))
    (ZMod.torusCast_single _) Z).trans ?_
  simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_inv,
    ← Circle.exp_neg, neg_neg]

/-- **The chamber barred mean field at a real gauge** at the source data ("the barred row has the
inverse phases", QED3.tex:12340–12341): `H̄(B - ∇Λ) = D H̄(B) D_u⁻¹`, `D = diag(e^{-iqΛ})`,
`D_u⁻¹ = diag(e^{iqΛ^u})`. -/
theorem barWeakenedMeanField_expLinkC_sub_gradient (V V' : Matrix s s ℂ) (t : κ' → ℂ) :
    barWeakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc
        Γ X' (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k
          (L * N')) fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) a b
        (expLinkC q fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm y))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          fun y ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (LatticeLink.equivCubicalCell.symm y)) V V' t =
      gaugeDiag (n := n) (s := s) (fun x ↦ Circle.exp (-(q * Λ x))) *
        barWeakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M
          sc Γ X' (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) a b
          (expLinkC q fun y ↦ B (LatticeLink.equivCubicalCell.symm y))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            fun y ↦ B (LatticeLink.equivCubicalCell.symm y)) V V' t *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ)) := by
  obtain ⟨hz, hψ, hU⟩ := expLinkC_expPhaseC_sub_gradient k q B Λ
  rw [hz, hψ, hU]
  refine (barWeakenedMeanField_gauge γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b _ _
    (fun x ↦ Circle.exp (-(q * Λ x))) (fun e ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e)))))))
    (fun c ↦ Circle.toUnits (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ (k + 1)) (ZMod.torusLift c)))))))
    (ZMod.torusCast_single _) V V' t).trans ?_
  simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, ← Circle.coe_inv,
    ← Circle.exp_neg, neg_neg]

end Chamber

end AffineSignedPerm
