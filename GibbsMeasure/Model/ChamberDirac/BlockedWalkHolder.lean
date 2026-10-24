/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedParametrix
public import GibbsMeasure.Model.ChamberDirac.BlockedSmallHolder
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# The Hölder bound of the walk expansion

FBM1 Proposition 3.3 (`prop:walk-propagator-bounds`), the Hölder bound
`N_γ(δ_{α,A} S_y(A)) ≤ 304 a'`, through the local inverses, and its weakened form in FBM1
Proposition 4.1, `N_γ(δ_{α,A} S_y(s, A)) ≤ 304 a' M^{27 α₀}`.

* `weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le` (FBM1
  (local-inverse-bounds), the Hölder bound): the localized operator of data within `δ` of a pure
  gauge `g` on `W` is the gauge conjugate of an operator of data within `δ` of the zero field, and
  the Hölder quotient transforms covariantly (`Matrix.holderQuotient_mul_diagonal_mul`): a bound
  for the small-field Hölder quotients with gauged phases `U g(fst) ḡ(snd)` within `θ D` of one
  bounds the Hölder quotient of the local inverse.

* `exists_holderParametrix_blockedChamberDirac` (three dimensions): in the setting of the walk
  expansion, for every family of short pairs and phases whose gauged values `U g_k(fst) ḡ_k(snd)`
  are within `θ d_X^α` of one on each enlarged cube, the first factors of the parametrix have
  `N(∑ |δ_U h F_k⁻¹ h|) ≤ 8 (2 + 2 θ + π) C ℓ₁`: on a first factor the phases may be replaced by
  those of the cube (the rows meeting the cutoff have both points in `W_k`), the cutoff varies by
  at most `π ℓ₁/s · d_X^α` along a short pair
  (`Matrix.weightedRowNorm_holderQuotient_mul_diagonal_mul_le`), and a row meets at most `2³`
  cutoffs.

* `exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk` (FBM1
  Proposition 3.3, the Hölder bound): `N(δ_U F⁻¹) ≤ 16 (2 + 2 θ + π) C ℓ₁`. Only the first factor
  of a walk meets the quotient (`Matrix.hasSum_mul_walkProd_and_weightedRowNorm_le`).

* `exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le` (FBM1
  Proposition 4.1, the Hölder bound of the weakened family): for polymer supports of at most
  `K_c` cubes per corner, `r ≥ 1` with `2⁵ C_C C ℓ₁ r^{K_c} ≤ s` and `|s_□| ≤ r`,
  `N(δ_U S(s)) ≤ 16 r^{K_c} (2 + 2 θ + π) C ℓ₁` (`Matrix.mul_weakenedSum`,
  `Matrix.mul_polymerKernel`, `Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`).

The pair phases enter through the bound on their gauged values; FBM1's covariant path phases
`U_A` satisfy it, which is not formalized here.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3, Proposition 3.3 and the local
  inverses (local-inverse-bounds); §4.1, Proposition 4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Row norms under diagonal phases -/

section Phases

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Diagonal phases preserve the weighted row norms** of rectangular matrices. -/
theorem weightedRowNorm_diagonal_mul_mul_diagonal {c : m → ℂ} {d : n → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (hd : ∀ j, ‖d j‖ = 1) (ω : m → n → ℝ≥0) (A : Matrix m n ℂ) :
    weightedRowNorm ω (diagonal c * (A * diagonal d)) = weightedRowNorm ω A := by
  simp only [weightedRowNorm]
  congr 1
  funext i
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 : ‖c i‖₊ = 1 := by rw [← NNReal.coe_inj, coe_nnnorm, hc, NNReal.coe_one]
  have h2 : ‖d j‖₊ = 1 := by rw [← NNReal.coe_inj, coe_nnnorm, hd, NNReal.coe_one]
  simp only [diagonal_mul, mul_diagonal, nnnorm_mul, h1, h2, one_mul, mul_one]

end Phases

/-! ### The local inverses -/

section Local

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) [DecidableEq X]
  [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 (local-inverse-bounds), the Hölder bound**: if the Hölder quotients, with any phases
`U'` within `θ D` of one, of the blocked inverses of all data within `δ` of the zero field are
bounded by `D_H`, then so is the Hölder quotient of the local inverse of data within `δ` of the
pure gauge `g` on `W`, for phases `U` whose gauged values `U g(fst) ḡ(snd)` are within `θ D` of
one. -/
theorem weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le {B B₁ : Type*}
    [DecidableEq B] [DecidableEq B₁] (β : X × SignedPerm (Fin (n + 1)) → B)
    (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ) (Γ : Matrix s s ℂ)
    (φ₁ : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) {Q : Type*} [Fintype Q]
    (fst snd : Q → X × SignedPerm (Fin (n + 1))) (D : Q → ℝ)
    (ω' : Q × s → (X × SignedPerm (Fin (n + 1))) × s → ℝ≥0) {DH δ : ℝ} {θ : ℝ≥0}
    (hsmall : ∀ (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
      (ψ₁ ψL : X × SignedPerm (Fin (n + 1)) → Circle), (∀ e, ‖(v e : ℂ) - 1‖ ≤ δ) →
      (∀ x, ‖(ψ₁ x : ℂ) - φ₁ x‖ ≤ δ) → (∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δ) →
      ∀ U' : Q → ℂ, (∀ q, ‖U' q - 1‖ ≤ θ * D q) →
      (weightedRowNorm ω' (holderQuotient (s := s) fst snd D U' *
        (blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c)⁻¹) : ℝ) ≤
          DH)
    (hδ : 0 ≤ δ) (W : X → Prop) [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle)
    (hu : ∀ x μ, W x → ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p g (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∀ v, W v.1 → ‖(φ₁' v : ℂ) - (φ₁ v * g v.1 : Circle)‖ ≤ δ)
    (hφL : ∀ v, W v.1 → ‖(φL v : ℂ) - g v.1‖ ≤ δ) (U : Q → ℂ)
    (hU : ∀ q, ‖U q * (g (fst q).1 : ℂ) * starRingEnd ℂ (g (snd q).1) - 1‖ ≤ θ * D q) :
    (weightedRowNorm ω' (holderQuotient (s := s) fst snd D U *
      (localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c)⁻¹) : ℝ) ≤ DH := by
  classical
  set v : CubicalCell X (Fin (n + 1)) 1 → Circle := fun b ↦ if W (linkEquiv.symm b).1 then
    u b * (gaugeLinkField p g b)⁻¹ else 1 with hvdef
  set ψ₁ : X × SignedPerm (Fin (n + 1)) → Circle := fun x ↦ if W x.1 then φ₁' x * (g x.1)⁻¹
    else φ₁ x with hψ₁def
  set ψL : X × SignedPerm (Fin (n + 1)) → Circle := fun x ↦ if W x.1 then φL x * (g x.1)⁻¹
    else 1 with hψLdef
  have hloc : localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
    rw [localBlockedChamberDirac, localLinkField_eq_mul, localPhase_eq_mul, localPhase_eq_mul,
      ← blockedChamberDirac_mul_gaugeLinkField]
    rfl
  have hv : ∀ e, ‖(v e : ℂ) - 1‖ ≤ δ := fun e ↦ by
    rw [hvdef]
    beta_reduce
    split_ifs with he
    · rw [← Circle.coe_one, norm_coe_mul_inv_sub, one_mul]
      have h := hu (linkEquiv.symm e).1 (linkEquiv.symm e).2 he
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
    · simpa using hδ
  have hψ₁ : ∀ x, ‖(ψ₁ x : ℂ) - φ₁ x‖ ≤ δ := fun x ↦ by
    rw [hψ₁def]
    beta_reduce
    split_ifs with hx
    · rw [norm_coe_mul_inv_sub]
      exact hφ₁ x hx
    · simpa using hδ
  have hψL : ∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δ := fun x ↦ by
    rw [hψLdef]
    beta_reduce
    split_ifs with hx
    · rw [← Circle.coe_one, norm_coe_mul_inv_sub, one_mul]
      exact hφL x hx
    · simpa using hδ
  set F := blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c
  -- the gauge conjugation
  have hne : ∀ x : X × SignedPerm (Fin (n + 1)), (((g x.1)⁻¹ : Circle) : ℂ) ≠ 0 := fun x ↦
    Circle.coe_ne_zero _
  rw [hloc, inv_conj_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1),
    diagonal_conjTranspose, Matrix.mul_assoc]
  have hstar : (star fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ)) =
      fun a ↦ (((g a.1.1)⁻¹ : Circle) : ℂ) := funext fun a ↦ by
    rw [Pi.star_apply, Circle.coe_inv_eq_conj]
    rfl
  rw [hstar, holderQuotient_mul_diagonal_mul fst snd D U
    (c := fun x : X × SignedPerm (Fin (n + 1)) ↦ (((g x.1)⁻¹ : Circle) : ℂ)) hne,
    ← Matrix.mul_assoc (holderQuotient (s := s) fst snd D _) _ (diagonal _),
    weightedRowNorm_diagonal_mul_mul_diagonal (fun _ ↦ Circle.norm_coe _)
      (fun _ ↦ Circle.norm_coe _)]
  refine hsmall v ψ₁ ψL hv hψ₁ hψL _ fun q ↦ ?_
  have e : U q * (((g (snd q).1)⁻¹ : Circle) : ℂ) / (((g (fst q).1)⁻¹ : Circle) : ℂ) =
      U q * (g (fst q).1 : ℂ) * starRingEnd ℂ (g (snd q).1) := by
    rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, div_eq_mul_inv, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
    ring
  rw [e]
  exact hU q

end Local

/-! ### The walk expansion -/

section Walk

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The Hölder parametrix of the blocked inverse** (FBM1 Proposition 3.3, the local part of the
Hölder bound, three dimensions): in the setting of the walk expansion, the parametrix
`F ∑ h F_k⁻¹ h = 1 - ∑ ⁅h, F⁆ F_k⁻¹ h` of `exists_parametrix_blockedChamberDirac` has, in the
common weight, `N(∑ |h F_k⁻¹ h|) ≤ 2³ · 2 C ℓ₁` and `N(∑ |⁅h, F⁆ F_k⁻¹ h|) ≤ 2³ C_C/s · 2 C ℓ₁`,
and for every family `Q` of short pairs and phases `U` whose gauged values `U g_k(fst) ḡ_k(snd)`
are within `θ d_X^α` of one on the pairs of each enlarged cube `W_k`, the Hölder quotients of the
first factors have `N(∑ |δ_U h F_k⁻¹ h|) ≤ 8 (2 + 2 θ + π) C ℓ₁`: on a first factor the phases may
be replaced by those of the cube (the rows meeting the cutoff have both points in `W_k`), the
cutoff varies by at most `π ℓ₁/s · d_X^α` along a short pair
(`Matrix.weightedRowNorm_holderQuotient_mul_diagonal_mul_le`), and a row meets at most `2³`
cutoffs. -/
theorem exists_holderParametrix_blockedChamberDirac
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((2 + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin 3 → ZMod N) × SignedPerm (Fin 3)), nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin 3 → ZMod N) × SignedPerm (Fin 3)), nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, torusDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, nbhdCube sc k (fst q).1 → nbhdCube sc k (snd q).1 →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
        (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c)
      let wt := expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)
      let wt' := expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)
      let HQ := holderQuotient (s := s) fst snd
        (fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) U
      F * ∑ k, cutoffMatrix sc k * G k * cutoffMatrix sc k =
          1 - ∑ k, ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k ∧
        (weightedRowNorm wt (∑ k, (cutoffMatrix sc k * G k * cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
          2 ^ (2 + 1) * (2 * (C * ℓ₁)) ∧
        (weightedRowNorm wt (∑ k, (⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k *
          cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤ 2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) ∧
        (weightedRowNorm wt' (∑ k, (HQ * (cutoffMatrix sc k * G k *
          cutoffMatrix sc k)).map (‖·‖)) : ℝ) ≤ 8 * ((2 + 2 * θ + Real.pi) * (C * ℓ₁)) := by
  obtain ⟨ϑP, hϑP, CP, hCP, CVP, hCVP, CC, hCC, hcore⟩ :=
    exists_parametrix_blockedChamberDirac γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
      (B := B) (B₁ := B₁)
  obtain ⟨ϑH, hϑH, CH, hCH, CVH, hCVH, hH⟩ :=
    exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small γ w ρ hγ hγγ hw
      hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁) hα0 hα1
  have hEH : 1 ≤ Real.exp ϑH := Real.one_le_exp hϑH.le
  refine ⟨min ϑP ϑH, lt_min hϑP hϑH, max CP (Real.exp ϑH * CH), le_max_of_le_left hCP,
    max CVP CVH, le_max_of_le_left hCVP, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ
      hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q
      _ fst snd hshort U θ hU ↦ ?_⟩
  intro F₀ G₀ wt₀ wt₀' HQ₀
  set ϑ := min ϑP ϑH with hϑdef
  set C := max CP (Real.exp ϑH * CH) with hCdef
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hCPC : CP ≤ C := le_max_left _ _
  have hCHC : CH ≤ C := (le_mul_of_one_le_left hCH hEH).trans (le_max_right _ _)
  have hCHC' : Real.exp ϑH * CH ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := hCP.trans hCPC
  have hsmallP : CVP * δ * (CP * ℓ₁) ≤ 1 / 2 := le_trans (by gcongr; exact le_max_left _ _) hsmall
  have hsmallH : CVH * δ * (CH * ℓ₁) ≤ 1 / 2 := le_trans (by gcongr; exact le_max_right _ _)
    hsmall
  obtain ⟨hloc, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmallP
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (2 + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hsc4 : 4 * (ℓ₁ : ℝ) ≤ sc := by
    have h1 : 4 * ℓ₁ ≤ 4 * ((2 + 1) * (L * ℓ₁)) := by
      have : ℓ₁ ≤ (2 + 1) * (L * ℓ₁) := by
        have := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
        nlinarith
      omega
    exact_mod_cast h1.trans hsc
  have hscℓ : 2 * (ℓ₁ : ℝ) ≤ sc := by linarith
  have hdist0 : ∀ x y : Fin 3 → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- the weights
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg (lt_min hϑP hϑH).le hℓ₁0.le
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero,
      NNReal.coe_one]
  have hmonoP : ∀ {R : Type} [SeminormedAddCommGroup R]
      (A : Matrix (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) R), weightedRowNorm ω A ≤
        weightedRowNorm (expWeight (ϑP / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)) A :=
    fun A ↦ weightedRowNorm_expWeight_le_of_le
      (div_le_div_of_nonneg_right (min_le_left _ _) hℓ₁0.le) (fun _ _ ↦ hdist0 _ _) A
  -- the notation of the walk expansion
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set G := fun k : Fin 3 → ZMod K ↦ Ring.inverse (localBlockedChamberDirac p γ w ρ
    (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c)
    with hGdef
  set Dq := fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / (ℓ₁ : ℝ)) ^ α with hDqdef
  have hDq : ∀ q, 0 < Dq q := fun q ↦ Real.rpow_pos_of_pos (max_torusDist_one_div_pos ℓ₁ _ _) α
  -- the walk bounds in the common weight
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (CP * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hP' : weightedRowNorm ω (∑ k, (cutoffMatrix sc k * G k * cutoffMatrix sc k).map (‖·‖)) ≤
      (2 ^ (2 + 1) * (2 * (CP * ℓ₁))).toNNReal :=
    (Real.le_toNNReal_iff_coe_le (by positivity)).2 ((NNReal.coe_le_coe.2 (hmonoP _)).trans hP)
  have hT' : weightedRowNorm ω (∑ k, (⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k *
      cutoffMatrix sc k).map (‖·‖)) ≤ qq.toNNReal :=
    (Real.le_toNNReal_iff_coe_le hqq0).2 ((NNReal.coe_le_coe.2 (hmonoP _)).trans hT)
  -- the cutoffs near a short pair
  have hW : ∀ (k : Fin 3 → ZMod K) (x y : Fin 3 → ZMod N), cosCubePartition sc k x ≠ 0 →
      torusDist x y ≤ ℓ₁ → nbhdCube sc k y := fun k x y hx hxy ν ↦
    lt_circleDist_of_cosCubePartition_ne_zero (by exact_mod_cast hsc0) hx (R := ℓ₁) hsc4 hxy ν
  have hWself : ∀ (k : Fin 3 → ZMod K) (x : Fin 3 → ZMod N), cosCubePartition sc k x ≠ 0 →
      nbhdCube sc k x := fun k x hx ↦ hW k x x hx (by rw [torusDist_self]; linarith)
  have hrowzero : ∀ (k : Fin 3 → ZMod K) (a b : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      cosCubePartition sc k a.1.1 = 0 → (cutoffMatrix (s := s) (N := N) sc k * G k *
        cutoffMatrix (s := s) (N := N) sc k) a b = 0 :=
    fun k a b ha ↦ by
      rw [Matrix.mul_assoc, cutoffMatrix, diagonal_mul, ha, Complex.ofReal_zero, zero_mul]
  -- the first factors
  set θh : ℝ≥0 := (Real.pi * ℓ₁ / sc).toNNReal with hθhdef
  have hθh : (θh : ℝ) = Real.pi * ℓ₁ / sc := Real.coe_toNNReal _ (by positivity)
  set DH : ℝ := (2 + 2 * θ * Real.exp ϑH) * (CH * ℓ₁) with hDHdef
  have hfirst : ∀ k, (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * G k * cutoffMatrix sc k)) : ℝ) ≤ DH + θh * (2 * (CP * ℓ₁)) := by
    intro k
    -- the phases of the cube
    set Uk : Q → ℂ := fun q ↦ if nbhdCube sc k (fst q).1 ∧ nbhdCube sc k (snd q).1 then U q else
      starRingEnd ℂ (g k (fst q).1) * (g k (snd q).1 : ℂ) with hUkdef
    have hUk : holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix sc k * G k * cutoffMatrix sc k) = holderQuotient (s := s) fst snd Dq Uk *
          (cutoffMatrix sc k * G k * cutoffMatrix sc k) := by
      ext r b
      rw [holderQuotient_mul_apply, holderQuotient_mul_apply]
      by_cases hin : nbhdCube sc k (fst r.1).1 ∧ nbhdCube sc k (snd r.1).1
      · simp only [hUkdef, hin, and_self, ite_true]
      · have h1 : cosCubePartition sc k (fst r.1).1 = 0 := by
          by_contra h
          exact hin ⟨hWself k _ h, hW k _ _ h (hshort r.1)⟩
        have h2 : cosCubePartition sc k (snd r.1).1 = 0 := by
          by_contra h
          exact hin ⟨hW k _ _ h (by rw [torusDist_comm]; exact hshort r.1), hWself k _ h⟩
        rw [hrowzero k (snd r.1, r.2) b h2, hrowzero k (fst r.1, r.2) b h1, mul_zero, mul_zero]
    rw [hUk, Matrix.mul_assoc]
    -- the variation of the cutoff
    have hθ' : ∀ q, ‖((cosCubePartition sc k (snd q).1 : ℝ) : ℂ) -
        ((cosCubePartition sc k (fst q).1 : ℝ) : ℂ)‖ ≤ θh * Dq q := fun q ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hθh]
      refine (abs_cosCubePartition_sub_le sc k _ _).trans ?_
      have hd : ∑ μ, (circleDist ((snd q).1 μ - (fst q).1 μ) : ℝ) = torusDist (fst q).1 (snd q).1 :=
        by rw [← torusDist_eq_sum_circleDist, torusDist_comm]
      rw [hd]
      set d := torusDist (fst q).1 (snd q).1
      have hx0 : 0 < max d 1 / ℓ₁ := max_torusDist_one_div_pos ℓ₁ _ _
      have hx1 : max d 1 / ℓ₁ ≤ 1 := by
        rw [div_le_one hℓ₁0]
        exact max_le (hshort q) hℓ₁1
      have hxα : max d 1 / ℓ₁ ≤ (max d 1 / ℓ₁) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hα1.le
      calc Real.pi / sc * d = Real.pi * ℓ₁ / sc * (d / ℓ₁) := by field_simp
        _ ≤ Real.pi * ℓ₁ / sc * (max d 1 / ℓ₁) := by
            gcongr
            exact le_max_left _ _
        _ ≤ Real.pi * ℓ₁ / sc * (max d 1 / ℓ₁) ^ α := by gcongr
    have hcut := weightedRowNorm_holderQuotient_mul_diagonal_mul_le (w := ω) (w' := ω') hDq Uk
      (c := fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ ((cosCubePartition sc k v.1 : ℝ) : ℂ))
      (fun v ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (cosCubePartition_nonneg _ _ _)]
        exact cosCubePartition_le_one _ _ _) hθ' (fun q b ↦ le_rfl) (G k * cutoffMatrix sc k)
    have hcutoff1 : weightedRowNorm ω (cutoffMatrix (s := s) (N := N) sc k) ≤ 1 :=
      weightedRowNorm_diagonal_le_one (fun a ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real,
          Real.norm_of_nonneg (cosCubePartition_nonneg _ _ _)]
        exact cosCubePartition_le_one _ _ _) hωd
    have hGk : (weightedRowNorm ω (G k * cutoffMatrix sc k) : ℝ) ≤ 2 * (CP * ℓ₁) := by
      have h1 := weightedRowNorm_mul_le hωm (G k) (cutoffMatrix (s := s) (N := N) sc k)
      have h2 := (hloc k).2
      calc (weightedRowNorm ω (G k * cutoffMatrix sc k) : ℝ) ≤ weightedRowNorm ω (G k) * 1 := by
            exact_mod_cast h1.trans (mul_le_mul_of_nonneg_left hcutoff1 zero_le)
        _ ≤ 2 * (CP * ℓ₁) := by
            rw [mul_one]
            exact (NNReal.coe_le_coe.2 (hmonoP _)).trans h2
    have hδG : (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq Uk * G k) : ℝ) ≤ DH := by
      refine weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) Γ φ₁ c fst snd Dq ω'
        (θ := θ) (fun v ψ₁ ψL hv hψ₁ hψL U' hU' ↦ ?_) hδ (nbhdCube sc k) u φ₁' φL (g k)
        (fun x μ hx ↦ hu k x μ hx) (fun v hv ↦ hφ₁ k v hv) (fun v hv ↦ hφL k v hv) Uk
        (fun q ↦ ?_) |>.trans_eq' ?_
      · obtain ⟨-, hN⟩ := hH N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
          hm0 hm1 v ψ₁ ψL δ hδ hv hψ₁ hψL hsmallH Q fst snd hshort U' θ hU'
        exact (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
          (div_le_div_of_nonneg_right (min_le_right _ _) hℓ₁0.le) (fun _ _ ↦ hdist0 _ _) _)).trans
          hN
      · by_cases hin : nbhdCube sc k (fst q).1 ∧ nbhdCube sc k (snd q).1
        · simp only [hUkdef, hin, and_self, ite_true]
          exact hU k q hin.1 hin.2
        · simp only [hUkdef, hin, ite_false]
          have hc : ∀ z : Circle, starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := fun z ↦ by
            rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
          have e : starRingEnd ℂ (g k (fst q).1) * (g k (snd q).1 : ℂ) * (g k (fst q).1 : ℂ) *
              starRingEnd ℂ (g k (snd q).1) = 1 := by
            calc starRingEnd ℂ (g k (fst q).1) * (g k (snd q).1 : ℂ) * (g k (fst q).1 : ℂ) *
                  starRingEnd ℂ (g k (snd q).1) =
                  (starRingEnd ℂ (g k (fst q).1) * (g k (fst q).1 : ℂ)) *
                    (starRingEnd ℂ (g k (snd q).1) * (g k (snd q).1 : ℂ)) := by ring
              _ = 1 := by rw [hc, hc, one_mul]
          rw [e, sub_self, norm_zero]
          exact mul_nonneg (NNReal.coe_nonneg _) (hDq q).le
      · simp only [hGdef, nonsing_inv_eq_ringInverse]
    calc (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq Uk *
          (cutoffMatrix sc k * (G k * cutoffMatrix sc k))) : ℝ)
        ≤ weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq Uk * (G k * cutoffMatrix sc k)) +
            θh * weightedRowNorm ω (G k * cutoffMatrix sc k) := by exact_mod_cast hcut
      _ ≤ DH + θh * (2 * (CP * ℓ₁)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hGk (NNReal.coe_nonneg _))
          rw [← Matrix.mul_assoc]
          calc (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq Uk * G k *
                cutoffMatrix sc k) : ℝ)
              ≤ weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq Uk * G k) * 1 := by
                exact_mod_cast (weightedRowNorm_mul_le hω'm _ _).trans
                  (mul_le_mul_of_nonneg_left hcutoff1 zero_le)
            _ ≤ DH := by rw [mul_one]; exact hδG
  -- at most `2³` first factors meet a row
  have hcard : ∀ i : Q × s, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧ ∀ k ∉ S,
      ∀ j, (holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix (s := s) (N := N) sc k * G k * cutoffMatrix (s := s) (N := N) sc k)) i j =
          0 := fun i ↦ by
    obtain ⟨S, hS, hzero⟩ := exists_card_le_cosCubePartition_eq_zero hNK (by exact_mod_cast hsc0)
      hK (fst i.1).1 hsc4
    refine ⟨S, by simpa using hS, fun k hk j ↦ ?_⟩
    have h1 := hzero k hk (fst i.1).1 fun μ ↦ by simp [circleDist, ZMod.valMinAbs_zero]
    have h2 := hzero k hk (snd i.1).1 fun μ ↦ by
      have := single_le_sum (f := fun ν ↦ (circleDist ((fst i.1).1 ν - (snd i.1).1 ν) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ μ)
      exact this.trans (hshort i.1)
    rw [holderQuotient_mul_apply, hrowzero k (snd i.1, i.2) j h2,
      hrowzero k (fst i.1, i.2) j h1]
    simp
  have hε0 : 0 ≤ DH + θh * (2 * (CP * ℓ₁)) := by rw [hDHdef]; positivity
  have hεk : ∀ k, weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * G k * cutoffMatrix sc k)) ≤ (DH + θh * (2 * (CP * ℓ₁))).toNNReal :=
    fun k ↦ (Real.le_toNNReal_iff_coe_le hε0).2 (hfirst k)
  have hD := weightedRowNorm_sum_map_norm_le_of_card_le hcard hεk
  have hθh1 : (θh : ℝ) * (2 * (CP * ℓ₁)) ≤ Real.pi * (C * ℓ₁) := by
    rw [hθh]
    calc Real.pi * ℓ₁ / sc * (2 * (CP * ℓ₁)) = Real.pi * (2 * ℓ₁ / sc) * (CP * ℓ₁) := by ring
      _ ≤ Real.pi * 1 * (C * ℓ₁) := by
          have h21 : 2 * (ℓ₁ : ℝ) / sc ≤ 1 := by rw [div_le_one hsc0]; exact hscℓ
          exact mul_le_mul (mul_le_mul_of_nonneg_left h21 Real.pi_pos.le)
            (mul_le_mul_of_nonneg_right hCPC hℓ₁0.le) (by positivity) (by positivity)
      _ = Real.pi * (C * ℓ₁) := by ring
  have hDH : DH ≤ (2 + 2 * θ) * (C * ℓ₁) := by
    rw [hDHdef]
    have h0 : 2 * CH ≤ 2 * (Real.exp ϑH * CH) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hCH hEH) zero_le_two
    have h1 : (2 + 2 * θ * Real.exp ϑH) * CH ≤ (2 + 2 * θ) * (Real.exp ϑH * CH) := by
      calc (2 + 2 * θ * Real.exp ϑH) * CH = 2 * CH + 2 * θ * (Real.exp ϑH * CH) := by ring
        _ ≤ 2 * (Real.exp ϑH * CH) + 2 * θ * (Real.exp ϑH * CH) := add_le_add h0 le_rfl
        _ = (2 + 2 * θ) * (Real.exp ϑH * CH) := by ring
    calc (2 + 2 * θ * Real.exp ϑH) * (CH * ℓ₁) = ((2 + 2 * θ * Real.exp ϑH) * CH) * ℓ₁ := by ring
      _ ≤ ((2 + 2 * θ) * (Real.exp ϑH * CH)) * ℓ₁ := mul_le_mul_of_nonneg_right h1 hℓ₁0.le
      _ ≤ ((2 + 2 * θ) * C) * ℓ₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCHC' (by positivity)) hℓ₁0.le
      _ = (2 + 2 * θ) * (C * ℓ₁) := by ring
  refine ⟨hAS, (NNReal.coe_le_coe.2 (hmonoP _)).trans (hP.trans (by
      gcongr : (2 : ℝ) ^ (2 + 1) * (2 * (CP * ℓ₁)) ≤ 2 ^ (2 + 1) * (2 * (C * ℓ₁)))),
    (NNReal.coe_le_coe.2 (hmonoP _)).trans (hT.trans (by
      gcongr : (2 : ℝ) ^ (2 + 1) * (CC / sc * (2 * (CP * ℓ₁))) ≤
        2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))))), ?_⟩
  refine (NNReal.coe_le_coe.2 hD).trans ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hε0]
  push_cast
  calc _ ≤ (8 : ℝ) * ((2 + 2 * θ) * (C * ℓ₁) + Real.pi * (C * ℓ₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDH hθh1) (by norm_num)
    _ = 8 * ((2 + 2 * θ + Real.pi) * (C * ℓ₁)) := by ring

/-- **FBM1 Proposition 3.3, the Hölder bound** (`N_γ(δ_{α,A} S_y(A)) ≤ 304 a'`): in the setting
of the walk expansion `exists_isUnit_and_hasSum_walkProd_blockedChamberDirac` (three dimensions),
for every family `Q` of short pairs (torus distance at most `ℓ₁`) and phases `U` whose gauged
values `U g_k(fst) ḡ_k(snd)` are within `θ d_X^α` of one on the pairs of each enlarged cube `W_k`,
the Hölder quotient of the blocked inverse has row norm at most `16 (2 + 2 θ + π) C ℓ₁`: only the
first factor `h_k F_k⁻¹ h_k` of a walk meets the quotient
(`Matrix.hasSum_mul_walkProd_and_weightedRowNorm_le`), and the first factors are bounded by the
Hölder parametrix (`exists_holderParametrix_blockedChamberDirac`). -/
theorem exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((2 + 1) * (L * ℓ₁)) ≤ sc →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin 3 → ZMod N) × SignedPerm (Fin 3)), nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin 3 → ZMod N) × SignedPerm (Fin 3)), nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, torusDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, nbhdCube sc k (fst q).1 → nbhdCube sc k (snd q).1 →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (holderQuotient (s := s) fst snd
            (fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        16 * (2 + 2 * θ + Real.pi) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_holderParametrix_blockedChamberDirac γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s)
      (B := B) (B₁ := B₁) hα0 hα1
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q _ fst
    snd hshort U θ hU ↦ ?_⟩
  obtain ⟨hAS, hP, hT, hD⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U θ hU
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (2 + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (a : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst a.1).1 x'.1.1) with hω'def
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hqq : qq ≤ 1 / 2 := by
    rw [hqqdef, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hsc0]
    calc (2 : ℝ) ^ (2 + 1) * (CC * (2 * (C * ℓ₁))) = 1 / 2 * (2 ^ (2 + 3) * CC * (C * ℓ₁)) := by
          ring
      _ ≤ 1 / 2 * (sc : ℝ) := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hD0 : 0 ≤ 8 * ((2 + 2 * (θ : ℝ) + Real.pi) * (C * ℓ₁)) := by positivity
  obtain ⟨-, hN⟩ := hasSum_mul_walkProd_and_weightedRowNorm_le hω0 hωm hAS
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hP) ((Real.le_toNNReal_iff_coe_le hqq0).2 hT)
    hqq1 hω'0 hω'm _ ((Real.le_toNNReal_iff_coe_le hD0).2 hD)
  rw [← nonsing_inv_eq_ringInverse] at hN
  refine (NNReal.coe_le_coe.2 hN).trans ?_
  rw [NNReal.coe_div, NNReal.coe_sub hqq1.le, Real.coe_toNNReal _ hqq0, Real.coe_toNNReal _ hD0,
    NNReal.coe_one, div_le_iff₀ (by linarith only [hqq])]
  calc 8 * ((2 + 2 * (θ : ℝ) + Real.pi) * (C * ℓ₁)) =
        16 * (2 + 2 * θ + Real.pi) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 16 * (2 + 2 * θ + Real.pi) * (C * ℓ₁) * (1 - qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hqq]) (by positivity)

/-- **FBM1 Proposition 4.1, the Hölder bound of the weakened family** (`N_γ(δ_{α,A} S_y(s, A)) ≤
304 a' M^{27 α₀}`, three dimensions): in the setting of the walk expansion with polymer supports
`X_ω = X'_{ω₀} ∪ walkSupport X' ω` of at most `K_c` cubes per corner, for `r ≥ 1` with
`2⁵ C_C C ℓ₁ r^{K_c} ≤ s`, every family `Q` of short pairs and phases `U` as in
`exists_holderParametrix_blockedChamberDirac`, and parameters `|s_□| ≤ r`, the Hölder quotient of
the weakened family `S(s) = ∑_Z s^Z S(Z)` has row norm at most `16 r^{K_c} (2 + 2 θ + π) C ℓ₁`:
`δ_U S(s) = ∑_Z s^Z ∑_{X_ω = Z} δ_U G_ω` (`Matrix.mul_weakenedSum`, `Matrix.mul_polymerKernel`)
and only the first factor of a walk meets the quotient
(`Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`). -/
theorem exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((2 + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin 3 → ZMod N) × SignedPerm (Fin 3)), nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin 3 → ZMod N) × SignedPerm (Fin 3)), nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, torusDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, nbhdCube sc k (fst q).1 → nbhdCube sc k (snd q).1 →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
        (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c)
      let wt' := expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)
      let HQ := holderQuotient (s := s) fst snd
        (fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) U
      (weightedRowNorm wt' (HQ * weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
          1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k)) t) : ℝ) ≤
        16 * r ^ Kc * (2 + 2 * θ + Real.pi) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_holderParametrix_blockedChamberDirac γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s)
      (B := B) (B₁ := B₁) hα0 hα1
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁
    hφL hsmall Q _ fst snd hshort U θ hU t ht ↦ ?_⟩
  intro F G wt' HQ
  obtain ⟨hAS, hP, hT, hD⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U θ hU
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (2 + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, wt' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, wt' q c ≤ wt' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hρq : r ^ Kc * qq ≤ 1 / 2 := by
    rw [hqqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * ((2 : ℝ) ^ (2 + 1) * (CC * (2 * (C * ℓ₁)))) =
          1 / 2 * (2 ^ (2 + 3) * CC * (C * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * (sc : ℝ) := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hqq : qq ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hqq0 hrK) hρq
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hP1 := (show (weightedRowNorm ω (∑ k, ((1 : Matrix _ _ ℂ) * (cutoffMatrix sc k * G k *
      cutoffMatrix sc k)).map (‖·‖)) : ℝ) ≤ 2 ^ (2 + 1) * (2 * (C * ℓ₁)) by
    simpa only [Matrix.one_mul] using hP)
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP1
  have hT' := (Real.le_toNNReal_iff_coe_le hqq0).2 hT
  have hD0 : 0 ≤ 8 * ((2 + 2 * (θ : ℝ) + Real.pi) * (C * ℓ₁)) := by positivity
  have hD' := (Real.le_toNNReal_iff_coe_le hD0).2 hD
  have hsupp : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)),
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
  rw [mul_weakenedSum]
  have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω'0 hω'm hsupp HQ _ _ hD' hT' hr'
    hpq (s := t) fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith)]
      exact ht a
  refine le_trans (le_of_eq (congrArg (fun A ↦ (weightedRowNorm wt' (weakenedSum A t) : ℝ))
    (funext fun Z ↦ (mul_polymerKernel hω0 hωm _ 1 _ _ hP' hT' hqq1 HQ Z).trans
      (congrArg (fun D ↦ polymerKernel _ D _ _ Z) (Matrix.mul_one HQ)))))
    ((NNReal.coe_le_coe.2 hN).trans ?_)
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpq.le, NNReal.coe_pow, NNReal.coe_mul,
    NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hD0,
    Real.coe_toNNReal _ hqq0, NNReal.coe_one, div_le_iff₀ (by linarith only [hρq])]
  calc r ^ Kc * (8 * ((2 + 2 * (θ : ℝ) + Real.pi) * (C * ℓ₁))) =
        16 * r ^ Kc * (2 + 2 * θ + Real.pi) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 16 * r ^ Kc * (2 + 2 * θ + Real.pi) * (C * ℓ₁) * (1 - r ^ Kc * qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hρq]) (by positivity)

end Walk

end AffineSignedPerm
