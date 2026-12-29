/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInput
public import GibbsMeasure.Model.LatticeGauge.BlockMajorant
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened

/-!
# Weighted terminal inverses on torus blocks

The native torus block chart supplies the fine cubes and the distance-compression estimate
required by the chamber inverse theorem. Summing its exponential block decay gives a weighted
majorant bound. Multiplication by the mesh cancels the inverse's block-side factor.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function LatticeGauge CubicalCell
open scoped Kronecker

namespace AffineSignedPerm

variable {n ℓ J : ℕ} [NeZero ℓ] [NeZero J]
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))}

omit [NeZero ℓ] in
/-- A photon cube based at a torus block corner is exactly the native block chart. -/
theorem photonCubeSite_torusBlockCorner
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (y : Fin (n + 1) → ZMod J) (i : Fin (n + 1) → Fin ℓ) :
    photonCubeSite p (fun μ ↦ ((ℓ * (y μ).val : ℕ) : ZMod (ℓ * J))) ℓ i =
      torusBlockSite ℓ J y i := by
  rw [photonCubeSite, apply_eq_intCast_of_single hp]
  funext μ
  simp [torusBlockSite]

/-- The fibres of the actual torus block index are injectively parametrized photon cubes. -/
theorem exists_photonCube_torusBlockIndex
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (x : Fin (n + 1) → ZMod (ℓ * J)) :
    ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | torusBlockIndex ℓ J x' = torusBlockIndex ℓ J x} : Finset _) =
        photonCube p k₀ ℓ := by
  refine ⟨fun μ ↦ ((ℓ * (torusBlockIndex ℓ J x μ).val : ℕ) : ZMod (ℓ * J)), ?_, ?_⟩
  · intro i j hij
    simp only [photonCubeSite_torusBlockCorner hp] at hij
    have h := congrArg (torusBlockPos ℓ J) hij
    simpa only [torusBlockPos_torusBlockSite] using h
  · ext v
    simp only [mem_filter, mem_univ, true_and, photonCube, mem_image,
      photonCubeSite_torusBlockCorner hp]
    constructor
    · intro hv
      exact ⟨torusBlockPos ℓ J v, by rw [← hv, torusBlockSite_torusBlockIndex_torusBlockPos]⟩
    · rintro ⟨i, rfl⟩
      exact torusBlockIndex_torusBlockSite _ _

/-- **The blocks of `torusBlockIndex` are the aligned blocks** of side `ℓ` of `(ℤ/ℓJ)^ι`. -/
theorem isTorusBlocks_torusBlockIndex {ι : Type*} (ℓ J : ℕ) [NeZero ℓ] [NeZero J] :
    IsTorusBlocks ℓ (torusBlockIndex (ι := ι) ℓ J) := by
  refine ⟨dvd_mul_right ℓ J, fun x x' ↦ ?_⟩
  simp only [torusBlockIndex, funext_iff]
  refine forall_congr' fun μ ↦ ?_
  have h1 : (x μ).val / ℓ < J := Nat.div_lt_of_lt_mul (ZMod.val_lt (x μ))
  have h2 : (x' μ).val / ℓ < J := Nat.div_lt_of_lt_mul (ZMod.val_lt (x' μ))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

end AffineSignedPerm

namespace ChamberDirac

open AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- On actual torus blocks, the real reference inverse has a mesh-normalized exponential
block-majorant bound with one choice of constants for every coarse torus size `J` and block
index type. The cube and distance hypotheses for the fine blocks are discharged. -/
theorem exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {J : ℕ} [NeZero J] {B : Type*} [DecidableEq B] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ₁ * J))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod (ℓ₁ * J)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (φ₁ : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ b' : ℝ, κ / ℓ₁ ≤ b' → b' ≤ b / ℓ₁ →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = ℓ₁ * J → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ ℓ₁ * J → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (ℓ₁ * J)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod J) → Circle,
        ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)), v.1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 * c₁ (torusBlockIndex ℓ₁ J v.1) : Circle)‖ ≤
            ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (terminalFineMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
        (blockAverage (s := s) (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁')
        (blockLift (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁') b').det ∧
      (ℓ₁ : ℝ)⁻¹ * blockMajorantNorm (expWeight (ϑ / 2) torusDist)
        (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
        (terminalPropagatorMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u)
          (blockAverage (s := s) (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁')
          (blockLift (fun v ↦ torusBlockIndex ℓ₁ J v.1) φ₁') b') ≤
        2 ^ (n + 3) * C * Real.exp (ϑ * (n + 1)) *
          (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, href⟩ :=
    exists_blockMajorant_terminalPropagatorMaps_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {J} _ {B} _ ℓ₁ _ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ b'
    hb'κ hb'b m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  have hℓ : (0 : ℝ) < ℓ₁ := by exact_mod_cast NeZero.pos ℓ₁
  obtain ⟨hF, hS, -⟩ := href (ℓ₁ * J) p hp ℓ₁ β hβt (torusBlockIndex ℓ₁ J)
    (isTorusBlocks_torusBlockIndex ℓ₁ J) φ₁ hL₁ Γ hΓ hΓΓ
    b' hb'κ hb'b m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
    torusDist ((n + 1) * (ℓ₁ - 1)) (fun x y ↦ by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        Abelian.mul_torusDist_torusBlockIndex_le x y)
  refine ⟨hF, ?_⟩
  have hexp : Real.exp (ϑ / ℓ₁ * ((n + 1) * (ℓ₁ - 1))) ≤
      Real.exp (ϑ * (n + 1)) := by
    apply Real.exp_le_exp.mpr
    have heq : ϑ / ℓ₁ * ((n + 1) * (ℓ₁ - 1)) =
        ϑ * (n + 1) - ϑ * (n + 1) / ℓ₁ := by field_simp
    rw [heq]
    exact sub_le_self _ (by positivity)
  have hdecay (y y') := (hS y y').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ (2 : ℝ) ^ (n + 3) * (C * ℓ₁))) (Real.exp_nonneg _))
  have hnorm := blockMajorantNorm_expWeight_torusDist_le
    (b := ϑ / 2) (by linarith : ϑ / 2 < ϑ)
    (by positivity : 0 ≤ (2 : ℝ) ^ (n + 3) * (C * ℓ₁) * Real.exp (ϑ * (n + 1))) hdecay
  have hhalf : ϑ - ϑ / 2 = ϑ / 2 := by ring
  simp only [hhalf, Fintype.card_fin] at hnorm
  calc
    _ ≤ (ℓ₁ : ℝ)⁻¹ * (2 ^ (n + 3) * (C * ℓ₁) * Real.exp (ϑ * (n + 1)) *
        (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hℓ.le)
    _ = _ := by field_simp

/-- At a pure gauge, actual torus blocks give a reference inverse with no auxiliary partition
or covering hypotheses. Its normalized bound is uniform in both torus sizes and the gauge. -/
theorem exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_gauge_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ K ≥ 1, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (g : (Fin (n + 1) → ZMod (ℓ * J)) → Circle) (b' : ℝ), κ / ℓ ≤ b' → b' ≤ b / ℓ →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ →
      IsUnit (terminalFineMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (gaugeLinkField p g))
        (blockAverage (s := s) (fun v ↦ torusBlockIndex ℓ J v.1) (fun v ↦ g v.1))
        (blockLift (fun v ↦ torusBlockIndex ℓ J v.1) (fun v ↦ g v.1)) b').det ∧
      (ℓ : ℝ)⁻¹ * blockMajorantNorm (expWeight (ϑ / 2) torusDist)
        (fun a : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusBlockIndex ℓ J a.1.1) (fun a ↦ torusBlockIndex ℓ J a.1.1)
        (terminalPropagatorMaps (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (gaugeLinkField p g))
          (blockAverage (s := s) (fun v ↦ torusBlockIndex ℓ J v.1) (fun v ↦ g v.1))
          (blockLift (fun v ↦ torusBlockIndex ℓ J v.1) (fun v ↦ g v.1)) b') ≤ K := by
  obtain ⟨ϑ, hϑ, C, hC, hrow⟩ :=
    exists_weightedRowNorm_blockedChamberDirac_inv_le γ w ρ hn hγ hγγ hw hρ hw0 1 hb hκ
  obtain ⟨cb, -, hunit⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  let K := C * Real.exp (ϑ * (n + 1)) *
    (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)
  refine ⟨ϑ, hϑ, max 1 K, le_max_left _ _, ?_⟩
  intro ℓ J _ _ p hp g b' hb'κ hb'b m hm0 hm1
  let β := torusBlockIndex ℓ J (ι := Fin (n + 1))
  have hcube := fun x ↦ exists_photonCube_torusBlockIndex hp x
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hb' : 0 ≤ b' := (div_nonneg hκ.le hℓ.le).trans hb'κ
  have hc : ∀ a : Bool × Bool, ‖(b' : ℂ)‖ ^ 2 ≤ b / ℓ * (b' : ℂ).re := fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re, sq]
    exact mul_le_mul_of_nonneg_right hb'b hb'
  have hPP := blockMean_mul_self (s := s)
    (fun v : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1
  have hΓ : (1 : Matrix s s ℂ).IsHermitian := isHermitian_one
  obtain ⟨-, hF, -⟩ := hunit (ℓ * J) p hp β ℓ hcube 1 hΓ (one_mul 1)
    (blockMean (s := s) (fun v ↦ β v.1) 1) (isHermitian_blockMean _ _) hPP hPP
    (kronecker_one_mul_blockMean _ _ 1) (fun _ ↦ (b' : ℂ)) (b / ℓ) (κ / ℓ)
    (by positivity) (by positivity) hc (fun _ ↦ by simpa using hb')
    (fun _ ↦ by simpa using hb'κ) m hm0
  have hN := hrow (ℓ * J) p hp ℓ β (by rw [Nat.one_mul]; exact hcube) β hcube
    (fun _ _ h ↦ h) 1 hPP 1 hΓ (one_mul 1) (fun _ ↦ (b' : ℂ)) hc
    (fun _ ↦ by simpa using hb') (fun _ ↦ by simpa using hb'κ) m hm0 hm1
  have hg := blockedChamberDirac_mul_gaugeLinkField p γ w ρ
    (fun v ↦ β v.1) (fun v ↦ β v.1) (m + ρ / 2 * ∑ i, w i) 1 g 1 1 1
    (fun _ ↦ (b' : ℂ))
  simp only [Pi.one_apply, one_mul] at hg
  let Fg := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (gaugeLinkField p g)
    (1 ⊗ₖ (1 : Matrix s s ℂ)) (blockMean (fun v ↦ β v.1) (fun v ↦ g v.1))
    (blockMean (fun v ↦ β v.1) (fun v ↦ g v.1)) (fun _ ↦ (b' : ℂ))
  let φg : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)) → Circle :=
    fun v ↦ g v.1
  have hF : IsUnit Fg := by
    dsimp only [Fg]
    rw [hg]
    exact (isUnit_conj_diagonal_iff (s := s) φg _).mpr hF
  have hN : (weightedRowNorm (expWeight (ϑ / ℓ)
      (fun a a' : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist a.1.1 a'.1.1)) Fg⁻¹ : ℝ) ≤ C * ℓ := by
    dsimp only [Fg]
    rw [hg, inv_conj_diagonal (s := s) φg,
      weightedRowNorm_conj_diagonal (fun _ ↦ Circle.norm_coe _)]
    exact hN
  dsimp only [Fg] at hF hN
  rw [blockedChamberDirac_const_eq_terminalFineMaps] at hF hN
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp hF, ?_⟩
  rw [Matrix.nonsing_inv_eq_ringInverse] at hN
  have hdecay (y y') := blockMajorant_le_of_weightedRowNorm_expWeight_le
    (p := fun a : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦
      β a.1.1) (q := fun a ↦ β a.1.1) (div_nonneg hϑ.le hℓ.le)
    (ℓ := (ℓ : ℝ)) (D := (n + 1) * (ℓ - 1)) (dY := torusDist)
    (fun a a' ↦ by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      Abelian.mul_torusDist_torusBlockIndex_le a.1.1 a'.1.1) hN y y'
  have hα : ϑ / ℓ * ℓ = ϑ := div_mul_cancel₀ _ hℓ.ne'
  have hexp : Real.exp (ϑ / ℓ * ((n + 1) * (ℓ - 1))) ≤ Real.exp (ϑ * (n + 1)) := by
    apply Real.exp_le_exp.mpr
    have heq : ϑ / ℓ * ((n + 1) * (ℓ - 1)) =
        ϑ * (n + 1) - ϑ * (n + 1) / ℓ := by field_simp
    rw [heq]
    exact sub_le_self _ (by positivity)
  simp only [hα] at hdecay
  have hnorm := blockMajorantNorm_expWeight_torusDist_le
    (b := ϑ / 2) (by linarith : ϑ / 2 < ϑ)
    (by positivity : 0 ≤ C * ℓ * Real.exp (ϑ * (n + 1)))
    (fun y y' ↦ (hdecay y y').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.exp_nonneg _)))
  have hhalf : ϑ - ϑ / 2 = ϑ / 2 := by ring
  simp only [hhalf, Fintype.card_fin] at hnorm
  change (ℓ : ℝ)⁻¹ * blockMajorantNorm _ _ _ (_⁻¹) ≤ max 1 K
  rw [Matrix.nonsing_inv_eq_ringInverse]
  calc
    _ ≤ (ℓ : ℝ)⁻¹ * (C * ℓ * Real.exp (ϑ * (n + 1)) *
        (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hℓ.le)
    _ = K := by dsimp [K]; field_simp
    _ ≤ max 1 K := le_max_right _ _

end ChamberDirac
