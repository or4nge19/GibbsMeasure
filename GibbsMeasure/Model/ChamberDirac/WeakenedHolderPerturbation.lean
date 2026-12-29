/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedWalkHolder
public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbation
public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex

/-!
# The Hölder bound of the weakened walk expansion of a perturbation

A reduction (NOT the source statement: the carrier's `ℓ¹`-weighted pair-row norm and existential
constants, uncalibrated to `N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13)) of FBM1
Proposition 4.1, the Hölder bound of the weakened family `N_γ(δ_{α,A} S_y(s, A))`, off the real
connections: for an operator `F'` within `v` of the real blocked operator `F` (as in
`exists_perturbedPolymerKernel_spec`), the weakened walk expansion `S'(s) = ∑_Z s^Z S'(Z)` of its
local operators `F'_k` (`perturbedPolymerKernel`) has Hölder quotients bounded like those of `F`.

Only the first factor `h res F'_k⁻¹ ext h` of a walk meets the quotient. The local operator
`F'_k` on the auxiliary torus (rows of `F'` over the cutoff, of the auxiliary operator `R k`
elsewhere) is within `v` of the real one `A'_k`, so by the resolvent identity
`F'_k⁻¹ = A'_k⁻¹ Y₀`, `Y₀ = 1 - (F'_k - A'_k) F'_k⁻¹`, `‖Y₀‖ ≤ 1 + v · 4 C ℓ₁ ≤ 2`. Since
`ext h = ext h res ext` (`PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm_mul_toMatrix`),
`h res F'_k⁻¹ ext h = h res (A'_k⁻¹ Y) ext` with `Y = Y₀ (ext h res)`, `‖Y‖ ≤ 2`, and the Hölder
parametrix of the real local inverses bounds `δ_U h res (A'_k⁻¹ Y) ext` by
`(2 + 2 θ + 3 π) C ℓ₁ ‖Y‖` for every `Y` on the auxiliary torus
(`exists_holderParametrix_blockedChamberDirac`).

## Main results

* `exists_weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le`:
  `N(δ_U S'(s)) ≤ 32 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁` for `|s_□| ≤ r`, under the smallness conditions
  of `exists_perturbedPolymerKernel_spec`, at the constants of the Hölder parametrix. This is
  the bound of the short pairs of NLM1's `H_k^♯(s'', B)` at complex connections.
* `exists_weakenedFamiliesC_holder_spec`: the conclusions of `exists_weakenedFamiliesC_spec` and
  the Hölder rows of the weakened mean field `H(t)` at ONE set of constants, those of
  `exists_holderParametrix_blockedChamberDirac` (through the constant-explicit forms
  `weakenedFamiliesC_spec_of_local` and
  `weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le_of_local`).

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1, Proposition 4.1.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

section Walk

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The Hölder bound of the weakened family of a perturbation from local data**
(constant-explicit form of
`exists_weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le`): at any constants
at which the real local operators `A'_k` are invertible with `‖A'_k⁻¹‖ ≤ 2 C ℓ₁`, the commutators
are at most `C_C / s` and the first factors obey `N(δ_U h_k res (A'_k⁻¹ Y) ext) ≤
(2 + 2θ + 3π) C ℓ₁ ‖Y‖` (the local conclusions of `exists_holderParametrix_blockedChamberDirac`),
for auxiliary operators `R k` within `v` of `A'_k`. -/
theorem weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le_of_local
    (L : ℕ) [NeZero L] {α ϑ C CC : ℝ}
    (hϑ : 0 < ϑ) (hC : 0 ≤ C) (hCC : 0 ≤ CC) {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {N : ℕ}
    [NeZero N] {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {ℓ₁ : ℕ} [NeZero ℓ₁]
    {β : (Fin 3 → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin 3 → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁) (Γ : Matrix s s ℂ)
    (c : Bool × Bool → ℂ) (m : ℝ) {J sc K : ℕ} [NeZero K] (hNK : sc * K = N) (hK : 2 ≤ K)
    (hsc : 4 * (L * ℓ₁) < sc) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hNR : 3 * sc + 4 * (L * ℓ₁) + 4 * (L * ℓ₁ * (J + 1)) ≤ 4 * N)
    (hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * J)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin 3 → ZMod K) → Finset κ') {Kc : ℕ} (hX' : ∀ k, #(X' k) ≤ Kc) {r : ℝ}
    (hr : 1 ≤ r) (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
    (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
    (hloc : ∀ k : Fin 3 → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u
            Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁))
    (hcomm : ∀ k : Fin 3 → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          CC / sc)
    (F' : Matrix (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ℂ) {v : ℝ}
    (hV : (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v)
    (R : (Fin 3 → ZMod K) →
      Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s) ℂ)
    (hR : ∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s ↦
          torusDist x.1.1 x'.1.1))
        (R k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) :
          ℝ) ≤ v)
    (hsupp : ∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hvG : v * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2)
    {Q : Type*} [Fintype Q] {fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)}
    (hshort : ∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) (U : Q → ℂ) (θ : ℝ≥0)
    (hfirstY : ∀ (k : Fin 3 → ZMod K) (Y : Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) ×
          SignedPerm (Fin 3)) × s)
          (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s) ℂ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
        (holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
          (cutoffMatrix sc k * ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix *
            (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ
              φ₁' φL c) * Y) * (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix))) :
          ℝ) ≤
        (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1)) Y)
    (t : κ' → ℂ) (ht : ∀ a, ‖t a‖ ≤ r) :
    (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1))
      (holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
        weakenedSum (perturbedPolymerKernel L ℓ₁ J sc R F' X') t) : ℝ) ≤
      32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) := by
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by omega
  have hR4 : 4 * ((L * ℓ₁ : ℕ) : ℝ) ≤ sc := by exact_mod_cast hsc.le
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc4 : 4 * (ℓ₁ : ℝ) ≤ sc := by
    have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L)
    exact_mod_cast (by omega : 4 * ℓ₁ ≤ sc)
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (a : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst a.1).1 x'.1.1) with hω'def
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set f : (Fin 3 → ZMod K) → ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  set A' := fun k : Fin 3 → ZMod K ↦
    chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c with hA'def
  set π := fun k : Fin 3 → ZMod K ↦ cornerChart (s := s) (N := N) (L * ℓ₁) J sc k with hπdef
  set Sa := fun k : Fin 3 → ZMod K ↦ chartRows s N (L * ℓ₁) J sc k with hSadef
  set ωa := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωadef
  have hωa0 : ∀ i j, ωa i j ≠ 0 := expWeight_ne_zero _ _
  have hωam : ∀ i j k, ωa i k ≤ ωa i j * ωa j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωad : ∀ i, ωa i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωadef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  have hSk : ∀ k a, f k a ≠ 0 → ∃ x ∈ Sa k, π k x = some a := fun k a ha ↦
    exists_mem_chartRows_cornerChart_eq_some hNK hE (R := 0) (by omega) ha
  have hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ωa x y :=
    fun k x y a b hx hy ↦ expWeight_le_of_cornerChart hϑℓ hx hy
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hV
  have hVF : weightedRowNorm ω (F' - F) ≤ v.toNNReal := by
    rw [Real.le_toNNReal_iff_coe_le hv0]
    exact hV
  set Xk := fun k : Fin 3 → ZMod K ↦
    localOfRef (Sa k) ((π k).toMatrix * F' * (π k).symm.toMatrix) (R k) with hXkdef
  have hVk : ∀ k, weightedRowNorm ωa (Xk k - A' k) ≤ v.toNNReal := fun k ↦
    weightedRowNorm_localOfRef_sub_le ((weightedRowNorm_rowRestrict_cornerChart_sub_le γ w ρ hp
      hβt hβ₁t Mm hNK hE hNR hwin u Γ φ₁' φL c hϑℓ F'
        hsupp).trans hVF)
      ((Real.le_toNNReal_iff_coe_le hv0).2 (hR k))
  have hCℓ : 0 ≤ C * ℓ₁ := mul_nonneg hC (Nat.cast_nonneg _)
  have hRG : ∀ k, weightedRowNorm ωa (Ring.inverse (A' k)) ≤ (2 * (C * ℓ₁)).toNNReal := fun k ↦
    (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hloc k).2
  have hvG' : v.toNNReal * (2 * (C * ℓ₁)).toNNReal ≤ 1 / 2 := by
    rw [← Real.toNNReal_mul hv0, ← Real.toNNReal_one, ← Real.toNNReal_ofNat 2,
      ← Real.toNNReal_div zero_le_one]
    exact Real.toNNReal_le_toNNReal hvG
  -- the commutators
  have hlieV : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F' - F⁆ ≤ v.toNNReal := fun k ↦ by
    refine (weightedRowNorm_lie_diagonal_le (fun _ x ↦ mul_comm _ x) (ε := 1) fun a b _ ↦ ?_).trans
      ?_
    · rw [← NNReal.coe_le_coe, coe_nnnorm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, NNReal.coe_one, abs_le]
      have h0a := cosCubePartition_nonneg sc k a.1.1
      have h1a := cosCubePartition_le_one sc k a.1.1
      have h0b := cosCubePartition_nonneg sc k b.1.1
      have h1b := cosCubePartition_le_one sc k b.1.1
      simp only [hfdef]
      constructor <;> linarith
    · rw [one_mul]
      exact hVF
  have hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F'⁆ ≤ (CC / sc + v).toNNReal :=
    fun k ↦ by
      have hsplit : ⁅cutoffDiagonal (f k), F'⁆ = ⁅cutoffDiagonal (f k), F⁆ +
          ⁅cutoffDiagonal (f k), F' - F⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul]
        abel
      rw [hsplit]
      refine weightedRowNorm_add_le.trans ?_
      have h1 : weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal :=
        (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hcomm k)
      refine (add_le_add h1 (hlieV k)).trans (le_of_eq ?_)
      rw [← Real.toNNReal_add (by positivity) hv0]
  -- finite overlap
  have hcount : ∀ a : Fin 3 → ZMod N, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧
      ∀ k ∉ S, ∀ y, ZMod.torusSupDist a y ≤ L * ℓ₁ → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hy μ
  have hNP : ∀ a, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧
      ∀ k ∉ S, f k a = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a.1.1
    exact ⟨S, hS, fun k hk ↦ hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)⟩
  have hNT : ∀ a, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧
      ∀ k ∉ S, ∀ e, ⁅cutoffDiagonal (f k), F'⁆ a e = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a.1.1
    refine ⟨S, hS, fun k hk e ↦ ?_⟩
    rw [cutoffDiagonal, lie_diagonal_apply]
    by_cases hae : F' a e = 0
    · simp [hae]
    · have h1 : f k a = 0 := hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
      have h2 : f k e = 0 := hS0 k hk e.1.1 (hsupp a e hae)
      simp [h1, h2]
  obtain ⟨hlocU, -, hPm, hTm⟩ := parametrix_of_localOfRef_chart hωm hωd hωa0 hωam f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVk hvG' hc hNP hNT
  -- the first factors: `F'_k⁻¹ = A'_k⁻¹ Y₀`, `Y₀ = 1 - (F'_k - A'_k) F'_k⁻¹` (`‖Y₀‖ ≤ 2`), and
  -- `res F'_k⁻¹ ext h = res (A'_k⁻¹ Y₀ (ext h res)) ext` with `‖ext h res‖ ≤ 1`
  set Y₀ := fun k : Fin 3 → ZMod K ↦ 1 - (Xk k - A' k) * Ring.inverse (Xk k) with hY₀def
  have hXinv : ∀ k, Ring.inverse (Xk k) = Ring.inverse (A' k) * Y₀ k := fun k ↦ by
    have h2 : Y₀ k = A' k * Ring.inverse (Xk k) := by
      rw [hY₀def]
      simp only
      rw [Matrix.sub_mul, Ring.mul_inverse_cancel _ (hlocU k).1]
      abel
    rw [h2, Ring.inverse_mul_cancel_left _ _ (hloc k).1]
  have hY₀ : ∀ k, (weightedRowNorm ωa (Y₀ k) : ℝ) ≤ 2 := fun k ↦ by
    have hvG2 : 1 + v.toNNReal * (2 * (2 * (C * ℓ₁)).toNNReal) ≤ 2 := by
      calc 1 + v.toNNReal * (2 * (2 * (C * ℓ₁)).toNNReal) =
            1 + 2 * (v.toNNReal * (2 * (C * ℓ₁)).toNNReal) := by ring
        _ ≤ 1 + 2 * (1 / 2) := by gcongr
        _ = 2 := by norm_num
    exact_mod_cast (weightedRowNorm_sub_le.trans (add_le_add (weightedRowNorm_one_le hωad)
      ((weightedRowNorm_mul_le hωam _ _).trans (mul_le_mul' (hVk k) (hlocU k).2)))).trans hvG2
  have hQhP : ∀ k, weightedRowNorm ωa ((π k).toMatrix * cutoffMatrix (s := s) (N := N) sc k *
      (π k).symm.toMatrix) ≤ 1 := fun k ↦ by
    rw [cutoffMatrix, PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm]
    refine weightedRowNorm_diagonal_le_one (fun x ↦ ?_) hωad
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    rcases hx : π k x with - | a
    · simp [PEquiv.toMatrix_apply, hx]
    · rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [PEquiv.toMatrix_apply, hx, Ne.symm hb])
        (by simp)]
      simp only [PEquiv.toMatrix_apply, hx, Option.mem_def, ↓reduceIte, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (cosCubePartition_nonneg _ _ _)]
      exact cosCubePartition_le_one _ _ _
  have hεk : ∀ k, weightedRowNorm ω' (holderQuotient (s := s) fst snd
      (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
        perturbedParametrixPiece L ℓ₁ J sc R F' k) ≤
      (2 * ((2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁))).toNNReal := fun k ↦ by
    rw [Real.le_toNNReal_iff_coe_le (by positivity)]
    have hQh := PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm_mul_toMatrix (π k)
      (fun a ↦ ((cosCubePartition sc k a.1.1 : ℝ) : ℂ))
    have e : perturbedParametrixPiece L ℓ₁ J sc R F' k =
        cutoffMatrix sc k * ((π k).symm.toMatrix * (Ring.inverse (A' k) *
          (Y₀ k * ((π k).toMatrix * cutoffMatrix (s := s) (N := N) sc k *
            (π k).symm.toMatrix))) * (π k).toMatrix) := by
      change cutoffMatrix sc k * ((π k).symm.toMatrix * Ring.inverse (Xk k) * (π k).toMatrix) *
          cutoffMatrix sc k = _
      rw [hXinv, cutoffMatrix]
      simp only [Matrix.mul_assoc]
      rw [hQh]
    rw [e]
    have hY : weightedRowNorm ωa (Y₀ k * ((π k).toMatrix * cutoffMatrix (s := s) (N := N) sc k *
        (π k).symm.toMatrix)) ≤ weightedRowNorm ωa (Y₀ k) := by
      refine (weightedRowNorm_mul_le hωam _ _).trans ?_
      calc _ ≤ weightedRowNorm ωa (Y₀ k) * 1 := mul_le_mul' le_rfl (hQhP k)
        _ = _ := mul_one _
    exact (hfirstY k _).trans ((mul_le_mul_of_nonneg_left ((NNReal.coe_le_coe.2 hY).trans
      (hY₀ k)) (by positivity)).trans_eq (by ring))
  -- at most `2³` first factors meet a row
  have hrowzeroP : ∀ (k : Fin 3 → ZMod K) (a b : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      cosCubePartition sc k a.1.1 = 0 →
        perturbedParametrixPiece L ℓ₁ J sc R F' k a b = 0 :=
    fun k a b ha ↦ by
      rw [perturbedParametrixPiece, Matrix.mul_assoc, cutoffMatrix, diagonal_mul, ha,
        Complex.ofReal_zero, zero_mul]
  have hcard : ∀ i : Q × s, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧ ∀ k ∉ S,
      ∀ j, (holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
          perturbedParametrixPiece L ℓ₁ J sc R F' k) i j = 0 :=
    fun i ↦ by
      obtain ⟨S, hS, hzero⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK (fst i.1).1
        hsc4
      refine ⟨S, by simpa using hS, fun k hk j ↦ ?_⟩
      have h1 := hzero k hk (fst i.1).1 fun μ ↦ by simp [circleDist, ZMod.valMinAbs_zero]
      have h2 := hzero k hk (snd i.1).1 fun μ ↦ by
        exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist (fst i.1).1 (snd i.1).1 μ).trans
          (hshort i.1)
      rw [holderQuotient_mul_apply, hrowzeroP k (snd i.1, i.2) j h2,
        hrowzeroP k (fst i.1, i.2) j h1]
      simp
  have hD16 : 0 ≤ 16 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁)) := by positivity
  have hD' := (weightedRowNorm_sum_map_norm_le_of_card_le hcard hεk).trans (le_of_eq (by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ hD16]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    ring) : _ ≤ (16 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁))).toNNReal)
  -- the walk sum
  set qq : ℝ := 2 ^ (2 + 1) * ((CC / sc + v) * (2 * (2 * (C * ℓ₁)))) with hqqdef
  have hcv : 0 ≤ CC / sc + v := by positivity
  have hqq0 : 0 ≤ qq := by positivity
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  have hρq : r ^ Kc * qq ≤ 1 / 2 := by
    calc r ^ Kc * qq = 2 ^ 5 * r ^ Kc * (CC / sc + v) * (C * ℓ₁) := by rw [hqqdef]; ring
      _ ≤ 1 / 2 := hrq
  have hqq : qq ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hqq0 hrK) hρq
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hP' : weightedRowNorm ω (∑ k, ((1 : Matrix (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ℂ) *
        perturbedParametrixPiece L ℓ₁ J sc R F' k).map (‖·‖)) ≤
      ((2 ^ (2 + 1) : ℕ) : ℝ≥0) * (2 * (2 * (C * ℓ₁)).toNNReal) := by
    simp only [Matrix.one_mul]
    exact hPm
  have hT' : weightedRowNorm ω (∑ k, (perturbedParametrixDefect L ℓ₁ J sc R F' k).map (‖·‖)) ≤
      qq.toNNReal := by
    refine hTm.trans (le_of_eq ?_)
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ hqq0, hqqdef]
    push_cast
    rw [Real.coe_toNNReal _ hcv, Real.coe_toNNReal _ (by positivity)]
    norm_num
  have hsuppω : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hr' : 1 ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hr
  have hpq : r.toNNReal ^ Kc * qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  unfold perturbedPolymerKernel
  rw [mul_weakenedSum]
  have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω'0 hω'm hsuppω _ _ _ hD' hT' hr'
    hpq (s := t) fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith)]
      exact ht a
  refine le_trans (le_of_eq (congrArg (fun A ↦ (weightedRowNorm ω' (weakenedSum A t) : ℝ))
    (funext fun Z ↦ (mul_polymerKernel hω0 hωm _ 1 _ _ hP' hT' hqq1 _ Z).trans
      (congrArg (fun D ↦ polymerKernel _ D _ _ Z) (Matrix.mul_one _)))))
    ((NNReal.coe_le_coe.2 hN).trans ?_)
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpq.le, NNReal.coe_pow, NNReal.coe_mul,
    NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hD16,
    Real.coe_toNNReal _ hqq0, NNReal.coe_one, div_le_iff₀ (by linarith only [hρq])]
  calc r ^ Kc * (16 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁))) =
        32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * (1 - r ^ Kc * qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hρq]) (by positivity)


/-- **Reduction of FBM1 Proposition 4.1, the Hölder bound of the weakened family of a perturbation**
(NOT the source statement: the carrier's `ℓ¹`-weighted pair-row norm and existential constants,
uncalibrated to `N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13); three dimensions): at
the constants of `exists_holderParametrix_blockedChamberDirac`, let `F'` be within `v` of the real
blocked operator `F` in the weighted row norm, of sup range `L ℓ₁`, and let the auxiliary operators
`R k` be within `v` of the real ones `chartBlockedChamberDirac`, with `2 v C ℓ₁ ≤ 1/2` and
`2⁵ r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`. For every family `Q` of short pairs (sup distance at most
`ℓ₁`, `d_X = max(d_∞, 1)/ℓ₁`: FBM1's `0 < d_X < 1` and in addition `d_X = 1`) and phases `U` whose
gauged values `U g_k(fst) ḡ_k(snd)` are within `θ d_X^α` of one on each enlarged cube, and
parameters `|s_□| ≤ r`, the Hölder quotient of the weakened walk expansion `S'(s) = ∑_Z s^Z S'(Z)`
of `F'` with the auxiliary operators `R` has `N(δ_U S'(s)) ≤ 32 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁`. -/
theorem exists_weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (F' : Matrix (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ℂ) (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v →
      ∀ (R : (Fin 3 → ZMod K) →
        Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s)
          (((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin 3)) × s) ℂ),
      (∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (R k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) /
            2)
              sc k u Γ φ₁' φL c) :
            ℝ) ≤ v) →
      (∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
        (holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
          weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X') t) : ℝ) ≤
        32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, -, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_holderParametrix_blockedChamberDirac γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s)
      hα0 hα1 1 one_pos
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ
    hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ
      hδ hu hφ₁
    hφL hsmall F' v hV R hR hsupp hvG hrq Q _ fst snd hshort U θ hU t ht ↦ ?_⟩
  obtain ⟨-, -, -, -, hloc, hcomm, hfirstY⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    c hdisk hfine hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q
      fst snd
    hshort U θ hU
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) := by
    have := window_three_mul_div_two hdvd hodd (R := 0)
      (by have := Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁)); omega)
    omega
  exact weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le_of_local γ w ρ L
    hϑ hC hCC hp hβt hβ₁t Γ c m hNK hK hsc ((two_mul_mul_three_mul_div_two_add_one hdvd
      hodd).trans_le hN3)
    (by have := two_mul_mul_three_mul_div_two_add_one hdvd hodd; omega) hwin X' hX' hr u φ₁' φL
    (fun k ↦ ⟨(hloc k).1, (hloc k).2.1⟩) hcomm F' hV R hR hsupp hvG hrq
    hshort U θ hfirstY t ht

end Walk

section HolderSpec

open ChamberDirac

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1 Propositions 4.2, 4.3 and the Hölder rows at a complex connection, at one
set of constants** (three dimensions; NOT the source statements: the carrier's `ℓ¹`-weighted
pair-row norm and existential constants, uncalibrated to `N_γ` and the printed `a'`, Divergences
DEF-W111-SCALE (13)): the conclusions of `exists_weakenedFamiliesC_spec`, together with the Hölder
rows of the weakened mean field, `∑_e |δ_U H(t)|(q, e) ≤ |a b'| c₁ 32 r^{K_c} (2 + 2θ + 3π) C ℓ₁`
for short pairs and phases as in `exists_holderParametrix_blockedChamberDirac`, at the constants of
the Hölder parametrix. NLM1's `H_k^♯(s'', B)` (ordinary and short-pair rows), `Γ_k` and `M_k` are
then bounded with one `(ϑ, C, C_V, C_C)`, the rate below any prescribed `ϑ₁ > 0` (as in
`exists_holderParametrix_blockedChamberDirac`). -/
theorem exists_weakenedFamiliesC_holder_spec
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (ϑ₁ : ℝ) (hϑ₁ : 0 < ϑ₁) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑ₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Y : Type*) [Fintype Y] (fst snd : Y → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Y → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ),
      let P := blockMeanUnits (s := s) π ψL
      ∀ (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)
        (ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ) (e ε₁ h v₁ v₂ : ℝ),
      0 ≤ ε₁ → 0 ≤ h → (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin 3)) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last 3) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              ψ * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
                SignedPerm (Fin 3) ↦ β₁ v.1) ψ)
            (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              ψ * P * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
                SignedPerm (Fin 3) ↦ β₁ v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → ‖((a * b' : ℝ) : ℂ)‖ ≤ e →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
            ψ * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
              SignedPerm (Fin 3) ↦ β₁ v.1) ψ)
          (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
            ψ * P * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
              SignedPerm (Fin 3) ↦ β₁ v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      let H := weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b' z ψ
      let G := weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b' c' z
        ψ
      let Mk := weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b' z
        ψ
      let F := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Rk := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL
        z ψ fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ
      let Fy := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        (blockPenaltyCoeffs a b' c' 0)
      let Ry := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ (blockPenaltyCoeffs a b' c' 0)
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e, ‖H t x e‖ ≤
        |a * b'| * (c₁ * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁)))) ∧
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y', blockMajorant Prod.fst Prod.fst (G t) y y' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY y y'))) ∧
      (∀ Z y y', blockMajorant Prod.fst Prod.fst (Mk Z) y y' ≤
        |a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY y y'))) ∧
      IsUnit F ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖)) : ℝ)
            ≤
        2 ^ (2 + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤ 2 ^ (2 + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (2 + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖))
            :
              ℝ) ≤ 2 ^ (2 + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      H 1 = ((a * b' : ℝ) : ℂ) • (F⁻¹ * Q') ∧
      ∑ Z, Mk Z = ((a * b' ^ 2 : ℝ) : ℂ) • (Q * F⁻¹ * Q') ∧
      IsUnit ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z) ∧
      G 1 = ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z)⁻¹ ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (2 + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (2 + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (2 + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (2 + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ q, ∑ e, ‖(holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U * H t) q e‖ ≤
        |a * b'| * (c₁ * (32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)))
:= by
  obtain ⟨ϑ, hϑ, hϑ₁, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_holderParametrix_blockedChamberDirac γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s) hα0 hα1
      ϑ₁ hϑ₁
  refine ⟨ϑ, hϑ, hϑ₁, C, hC, CV, hCV, CC, hCC, ?_⟩
  intro B B₁ Bc _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu
      hφ₁ hφL
    hsmall Y _ fst snd hshort U θ hU π ψL P z ψ e ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hey hei hPs
    hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D hd htri cL₀ cL₁ hcL₀ hcL₁ hψL₀ hψL₁ R hπ H G Mk F Rk Q Q'
    Fy Ry
  obtain ⟨-, -, -, -, hlocy, hcommy, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    (blockPenaltyCoeffs a b' c' 0) hdy hfy hcy m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ
      hδ hu hφ₁
    hφL hsmall Y fst snd hshort U θ hU
  obtain ⟨-, -, -, -, hloci, hcommi, hfirstY⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ
    hΓΓ (fun _ ↦ ((a * b' : ℝ) : ℂ)) (fun _ ↦ by rw [Complex.ofReal_re]; exact hdi)
    (fun _ ↦ by rw [Complex.ofReal_re]; exact hfi) (fun _ ↦ by rw [Complex.ofReal_re]; exact hci)
    m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Y fst snd hshort U θ hU
  have hspec := weakenedFamiliesC_spec_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ
    hΓΓ a hb' hc' m hNK hdvd hodd hN3 hsc X' hX' hr u φ₁' φL (fun k ↦ ⟨(hlocy k).1, (hlocy k).2.1⟩)
      hcommy
    (fun k ↦ ⟨(hloci k).1, (hloci k).2.1⟩) hcommi π ψL z ψ e ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂
    hey hei hPs hvG hrq c₀ c₁ hc₀ hc₁
    hψ₀ hψ₁ dY D hd htri cL₀ cL₁ hcL₀ hcL₁ hψL₀ hψL₁ R hπ
  dsimp only at hspec
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := hspec
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    fun t ht q ↦ ?_⟩
  -- the Hölder rows of the weakened mean field
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le (Nat.cast_nonneg _)
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hv₁0 : 0 ≤ v₁ := le_trans (by positivity) hv₁
  have he0 : 0 ≤ e := (norm_nonneg _).trans hei
  have hv₂0 : 0 ≤ v₂ := (NNReal.coe_nonneg _).trans (hV₂ (true, true))
  have hV₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
      (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z -
        chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁ := by
    rcases isEmpty_or_nonempty s with hs | hs
    · exact coe_weightedRowNorm_le hv₁0 fun a ↦ (IsEmpty.false a.2).elim
    rw [← chamberDiracC_coe]
    exact (coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ _ hp hϑℓ hε₁
      (fun x ↦ norm_bondPhaseC_sub_le p hε₁ hzu x _) hhop).trans hv₁
  have hCℓ : 0 ≤ C * ℓ₁ := mul_nonneg hC (Nat.cast_nonneg _)
  have hvG' : (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 := by
    nlinarith [mul_nonneg (add_nonneg hv₁0 (mul_nonneg (mul_nonneg zero_le_four he0) hv₂0)) hCℓ]
  have hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) := by
    have := window_three_mul_div_two hdvd hodd (R := 0)
      (by have := Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁)); omega)
    omega
  have hS := weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le_of_local γ w
    ρ L hϑ hC hCC hp hβt hβ₁t Γ (fun _ ↦ ((a * b' : ℝ) : ℂ)) m hNK hK hsc
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (by have := two_mul_mul_three_mul_div_two_add_one hdvd hodd; omega) hwin X' hX'
        hr u φ₁' φL
    (fun k ↦ ⟨(hloci k).1, (hloci k).2.1⟩) hcommi F
    (weightedRowNorm_blockedChamberDiracC_sub_le γ w ρ p _ z u hV₁ hV₂ (fun _ ↦ hei)) Rk
    (fun k ↦ (weightedRowNorm_chartBlockedChamberDiracC_sub_le γ w ρ hβt hβ₁t
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3) _ hϑℓ hε₁
      hh hzu hhop Γ φ₁' φL hV₂ (fun _ ↦ hei)).trans (by linarith))
    (fun x e' h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ _ hp hLℓ hPs h) hvG'
    hrq hshort U θ hfirstY t ht
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hw1 : ∀ i j, 1 ≤ expWeight (ϑ / ℓ₁)
      (fun a x' ↦ torusDist (fst (a : Y × s).1).1 (x' : ((Fin 3 → ZMod N) ×
        SignedPerm (Fin 3)) × s).1.1) i j := fun i j ↦
    one_le_expWeight (div_nonneg hϑ.le hℓ₁0.le) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  set HQ := holderQuotient (s := s) fst snd
    (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U with hHQ
  set S := weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F X') t
    with hSdef
  have hH : HQ * H t = ((a * b' : ℝ) : ℂ) • (HQ * S * Q') := by
    simp only [H, weakenedMeanField, hSdef, Matrix.mul_smul, Matrix.mul_assoc]
    rfl
  have hrow : ∑ e, ‖(HQ * S * Q') q e‖ ≤
      c₁ * (32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)) := by
    refine (sum_norm_mul_blockLiftUnits_apply_le (s := s)
      (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ hψ₁ _ q).trans
      (mul_le_mul_of_nonneg_left ?_ hc₁)
    have h := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := HQ * S) hw1 q)
    push_cast at h
    exact h.trans hS
  rw [hH]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.mul_sum, ← abs_mul]
  exact mul_le_mul_of_nonneg_left hrow (abs_nonneg _)

end HolderSpec

end AffineSignedPerm
