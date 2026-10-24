/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedGauge
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Weakening

/-!
# The walk expansion of the blocked chamber inverse

FBM1 Proposition 3.3 (`prop:walk-propagator-bounds`, the first bound) and the parametrix of
§3.3, in lattice units at mesh `1/ℓ₁` on the torus `(ℤ/N)^(n+1)`, `N = s K`, cut into the cubes of
side `s` of the corners `k ∈ (ℤ/K)^(n+1)`.

**The data.** A link field `u` and block phases `φ₁', φ_L` that are, on the enlarged cube `W_k`
of each corner (`nbhdCube`: the sites within `s` of the corner in every direction), within `δ` of
a pure gauge `g_k`: `|u - dg_k| ≤ δ` on the links based in `W_k`, `|φ₁' - φ₁ g_k| ≤ δ`,
`|φ_L - g_k| ≤ δ`. The local gauges `g_k` are arbitrary and chosen independently (FBM1's domain
`𝒢̃_k`: `A₀ = B₀ + dλ` on each enlarged cube).

**The local inverses.** On each cube the localized operator `F_k` keeps the data on `W_k` and
continues them by the pure gauge `g_k` outside (`localLinkField`, `localPhase`,
`localBlockedChamberDirac`). It is the gauge transform of an operator with data within `δ` of the
zero field (`blockedChamberDirac_mul_gaugeLinkField`), so Proposition 3.2
(`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`) gives `N(F_k⁻¹) ≤ 2 C ℓ₁`
(`isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le`); its rows agree with those of `F`
over the support of the cutoff `h_k` (`localBlockedChamberDirac_row_eq`), so
`h_k F F_k⁻¹ h_k = h_k²`. This replaces FBM1's fold of `W_□` onto a torus of side `6M`: the
continuation by a pure gauge needs no second torus.

**The parametrix.** With the quadratic partition of unity `h_k` (`cosCubePartition`, acting by
`cutoffMatrix`), the commutators `⁅h_k, F⁆` have norm at most `C_C / s`
(`coe_weightedRowNorm_lie_blockedChamberDirac_le`: the hop varies `h_k` by `π/s`, the penalties by
`π (n+1) L ℓ₁ / s` with coefficients `b/ℓ₁`), and every row meets at most `2^(n+1)` cutoffs
(`exists_card_le_cosCubePartition_eq_zero`, `torusDist_le_of_blockedChamberDirac_ne_zero`). This
gives the parametrix identity and the majorant bounds (`exists_parametrix_blockedChamberDirac`).
For `2^(n+3) C_C C ℓ₁ ≤ s` the series converges: `F` is invertible, `F⁻¹` is the absolutely
convergent sum over all walks of cubes of `(h F_k⁻¹ h)_{ω₀} (⁅h, F⁆ F_k⁻¹ h)_{ω₁} ⋯`, and
`N(F⁻¹) ≤ 2^(n+3) C ℓ₁` (`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac`); in three
dimensions this is FBM1's `N_γ(S_y(A)) ≤ 32 a′`.

**The weakened walks** (FBM1 Proposition 4.1). Weighting each walk by the product of parameters
`|s_a| ≤ r` over the cubes `X'_{ω₀} ∪ ⋯ ∪ X'_{ω_j}` it meets (`Parametrix.walkSupport` and the
first cube), the series converges for `2^(n+3) C_C C ℓ₁ r^{K_c} ≤ s`, `K_c` the number of cubes per
corner, with `N ≤ 2^(n+3) r^{K_c} C ℓ₁`, and is `F⁻¹` at `s = 1`
(`exists_summable_and_weightedRowNorm_tsum_weakened_blockedChamberDirac_le`).

The norms are the row norms weighted by `exp ((ϑ/ℓ₁) d(x, x'))`, `d` the `ℓ¹` distance of the
torus, of `Model/ChamberDirac/BlockedRowNorm`. The phases of the means are abstract `U(1)`-valued
functions as in `Model/ChamberDirac/BlockedSmallField`; FBM1's covariant phases are not formalized.
The Hölder bound of Proposition 3.3 is not proved here.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3, (local-small-gauge)–(walk-row-bound)
  and Proposition 3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The localized data -/

section Local

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The localized link field**: `u` on the links based in `W`, the pure gauge `dg` on the
others. -/
def localLinkField (W : X → Prop) [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) : CubicalCell X (Fin (n + 1)) 1 → Circle :=
  fun b ↦ if W (linkEquiv.symm b).1 then u b else gaugeLinkField p g b

theorem localLinkField_eq_mul (W : X → Prop) [DecidablePred W]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle) :
    localLinkField p W u g = (fun b ↦ if W (linkEquiv.symm b).1 then
      u b * (gaugeLinkField p g b)⁻¹ else 1) * gaugeLinkField p g := by
  funext b
  simp only [localLinkField, Pi.mul_apply]
  split_ifs <;> simp

omit [AddCommGroup X] in
/-- **The localized phases**: `φ` over `W`, the reference phases `φ₀` times the gauge `g` over
the other sites. -/
def localPhase (W : X → Prop) [DecidablePred W] (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle)
    (g : X → Circle) : X × SignedPerm (Fin (n + 1)) → Circle :=
  fun v ↦ if W v.1 then φ v else φ₀ v * g v.1

omit [AddCommGroup X] in
theorem localPhase_eq_mul (W : X → Prop) [DecidablePred W]
    (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle) :
    localPhase W φ φ₀ g = fun v ↦ (if W v.1 then φ v * (g v.1)⁻¹ else φ₀ v) * g v.1 := by
  funext v
  simp only [localPhase]
  split_ifs <;> simp

variable [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The localized blocked operator** of the enlarged cube `W` with local gauge `g`: the blocked
chamber operator of the localized link field and phases (FBM1's local inverse is its inverse). -/
def localBlockedChamberDirac {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    (β : X × SignedPerm (Fin (n + 1)) → B) (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ)
    (W : X → Prop) [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle)
    (Γ : Matrix s s ℂ) (φ₁' φ₁ φL : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockedChamberDirac γ w ρ p M (localLinkField p W u g) (1 ⊗ₖ Γ)
    (blockMean β₁ (localPhase W φ₁' φ₁ g)) (blockMean β (localPhase W φL 1 g)) c

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- **The cutoff operator** of the corner `k`: multiplication by the cutoff
`h_k = cosCubePartition s k` of the photon site. -/
def cutoffMatrix {N K : ℕ} (sc : ℕ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  diagonal fun a ↦ ((cosCubePartition sc k a.1.1 : ℝ) : ℂ)

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- **The enlarged cube** of the corner `k`: the sites within `s` of the corner `s k` in every
direction. -/
def nbhdCube {N K : ℕ} (sc : ℕ) (k : Fin (n + 1) → ZMod K) (x : Fin (n + 1) → ZMod N) : Prop :=
  ∀ ν, circleDist (x ν - cubeCorner sc N (k ν)) < sc

instance {N K : ℕ} (sc : ℕ) (k : Fin (n + 1) → ZMod K) :
    DecidablePred (nbhdCube (N := N) sc k) := fun x ↦ by
  unfold nbhdCube
  infer_instance

theorem norm_coe_mul_inv_sub (a b c : Circle) :
    ‖((a * b⁻¹ : Circle) : ℂ) - c‖ = ‖(a : ℂ) - (c * b : Circle)‖ := by
  have e : ((a * b⁻¹ : Circle) : ℂ) - c = ((a : ℂ) - (c * b : Circle)) * ((b⁻¹ : Circle) : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_mul, sub_mul, mul_assoc (c : ℂ), ← Circle.coe_mul (b : Circle),
      mul_inv_cancel, Circle.coe_one, mul_one]
  rw [e, norm_mul, Circle.norm_coe, mul_one]

/-- **The gauge reduction of the local inverses** (FBM1 §3.3, (local-inverse-bounds)): if the
blocked operators of all data within `δ` of the zero field are invertible with
`N(F⁻¹) ≤ D` (Proposition 3.2), then so is the localized operator of data within `δ` of the pure
gauge `g` on `W`: it is the conjugate of such an operator by `diag(g ∘ π)`. -/
theorem isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] (β : X × SignedPerm (Fin (n + 1)) → B)
    (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ) (Γ : Matrix s s ℂ)
    (φ₁ : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    (ω : (X × SignedPerm (Fin (n + 1))) × s → (X × SignedPerm (Fin (n + 1))) × s → ℝ≥0) {D δ : ℝ}
    (hsmall : ∀ (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
      (ψ₁ ψL : X × SignedPerm (Fin (n + 1)) → Circle), (∀ e, ‖(v e : ℂ) - 1‖ ≤ δ) →
      (∀ x, ‖(ψ₁ x : ℂ) - φ₁ x‖ ≤ δ) → (∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δ) →
      IsUnit (blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c) ∧
        (weightedRowNorm ω (blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁)
          (blockMean β ψL) c)⁻¹ : ℝ) ≤ D)
    (hδ : 0 ≤ δ) (W : X → Prop) [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle)
    (hu : ∀ x μ, W x → ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p g (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∀ v, W v.1 → ‖(φ₁' v : ℂ) - (φ₁ v * g v.1 : Circle)‖ ≤ δ)
    (hφL : ∀ v, W v.1 → ‖(φL v : ℂ) - g v.1‖ ≤ δ) :
    IsUnit (localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c) ∧
      (weightedRowNorm ω (localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c)⁻¹ : ℝ) ≤
        D := by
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
  obtain ⟨hU, hN⟩ := hsmall v ψ₁ ψL hv hψ₁ hψL
  rw [hloc]
  refine ⟨(isUnit_conj_diagonal_iff (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1) _).2 hU, ?_⟩
  rw [inv_conj_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1),
    weightedRowNorm_conj_diagonal (fun a ↦ Circle.norm_coe _)]
  exact hN

/-- **The localized operator has the rows of the original one** where the data agree: at a spinor
over `x` with `x`, `x - e_μ` and the `L`-block of `x` in `W`. -/
theorem localBlockedChamberDirac_row_eq {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    {β : X × SignedPerm (Fin (n + 1)) → B} {β₁ : X × SignedPerm (Fin (n + 1)) → B₁}
    (hnest : ∀ v v', β₁ v = β₁ v' → β v = β v') (M : ℝ) (Γ : Matrix s s ℂ)
    (φ₁' φ₁ φL : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) (W : X → Prop)
    [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle)
    (a : (X × SignedPerm (Fin (n + 1))) × s) (hWx : W a.1.1)
    (hWe : ∀ μ, W (a.1.1 - p (Pi.single μ 1))) (hWβ : ∀ v, β v = β a.1 → W v.1)
    (b : (X × SignedPerm (Fin (n + 1))) × s) :
    blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean β₁ φ₁') (blockMean β φL) c a b =
      localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c a b := by
  refine blockedChamberDirac_row_congr p γ w ρ M Γ c a (fun i ↦ bondPhase_congr p a.1
    (fun μ ↦ ⟨?_, ?_⟩) i) (fun σ e ↦ blockMean_row_congr β₁ (a.1, σ) (fun v hv ↦ ?_) e)
    (fun σ e ↦ blockMean_row_congr β (a.1, σ) (fun v hv ↦ ?_) e) b
  · simp only [localLinkField, Equiv.symm_apply_apply, hWx, ↓reduceIte]
  · simp only [localLinkField, Equiv.symm_apply_apply, hWe μ, ↓reduceIte]
  · simp [localPhase, hWβ v (hnest _ _ hv)]
  · simp [localPhase, hWβ v hv]

end Local

/-! ### Norm bounds -/

section Norms

/-- **The block means have weighted row norm at most `K`** if the weight is at most `K` on each
block. -/
theorem coe_weightedRowNorm_blockMean_le {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] [Fintype s] (β : V → B) (φ : V → Circle) (ω : V × s → V × s → ℝ≥0) {K : ℝ}
    (hK : 0 ≤ K) (hω : ∀ a b : V × s, β a.1 = β b.1 → (ω a b : ℝ) ≤ K) :
    (weightedRowNorm ω (blockMean (s := s) β φ) : ℝ) ≤ K := by
  refine coe_weightedRowNorm_le hK fun a ↦ ?_
  set Na := (#({v | β v = β a.1} : Finset V) : ℝ) with hNadef
  have hNa : 0 < Na := by
    rw [hNadef]
    exact_mod_cast card_filter_pos β a.1
  calc ∑ b, (ω a b : ℝ) * ‖blockMean (s := s) β φ a b‖
      ≤ ∑ b ∈ ({b : V × s | β b.1 = β a.1 ∧ b.2 = a.2} : Finset _), K * Na⁻¹ := by
        rw [← sum_filter_add_sum_filter_not univ (fun b : V × s ↦ β b.1 = β a.1 ∧ b.2 = a.2)]
        have h2 : ∑ b ∈ ({b : V × s | ¬ (β b.1 = β a.1 ∧ b.2 = a.2)} : Finset _),
            (ω a b : ℝ) * ‖blockMean (s := s) β φ a b‖ = 0 :=
          sum_eq_zero fun b hb ↦ by
            simp only [mem_filter, mem_univ, true_and] at hb
            rw [blockMean_apply, ite_eq_right fun h ↦ hb ⟨h.1.symm, h.2.symm⟩, norm_zero,
              mul_zero]
        rw [h2, add_zero]
        refine sum_le_sum fun b hb ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hb
        refine mul_le_mul (hω a b hb.1.symm) (le_of_eq ?_) (norm_nonneg _) hK
        rw [blockMean_apply, ite_eq_left ⟨hb.1.symm, hb.2.symm⟩, norm_mul, norm_mul,
          Complex.norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, norm_inv,
          Complex.norm_natCast]
    _ = K := by
        rw [sum_const, card_filter_fst, nsmul_eq_mul, ← hNadef]
        field_simp

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

open scoped Matrix.Norms.L2Operator in
/-- **The entries of the commutator of a site cutoff with the chamber Dirac matrix** live on the
external bonds: if `f` changes by at most `λ` across one unit of torus distance,
`|⁅f, 𝒟⁆(a, b)| ≤ λ ‖w(a, a^{(n+1)})‖` there, and it vanishes elsewhere. -/
theorem norm_lie_diagonal_chamberDirac_apply_le {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (f : (Fin (n + 1) → ZMod N) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ x y, torusDist x y ≤ 1 → |f x - f y| ≤ lam)
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    ‖⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ (f a.1.1 : ℂ),
        chamberDirac p γ w ρ M u⁆ a b‖ ≤
      if chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1 then
        lam * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖ else 0 := by
  rw [lie_diagonal_apply, mul_comm (f a.1.1 : ℂ), ← mul_sub, ← Complex.ofReal_sub]
  by_cases hab : b.1.1 = a.1.1
  · rw [hab, sub_self, Complex.ofReal_zero, mul_zero, norm_zero]
    split_ifs <;> positivity
  have hD : chamberDirac p γ w ρ M u a b = -(if chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1 then
      (bondPhase p u a.1 (Fin.last (n + 1)) : ℂ) *
        bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2
      else 0) := by
    rw [chamberDirac_apply, ite_eq_right fun h ↦ hab (by rw [h]), zero_sub,
      sum_eq_single (Fin.last (n + 1))]
    · intro i _ hi
      rw [ite_eq_right]
      intro h
      apply hab
      rw [← h, chamberNeighbor_fst_of_ne p a.1 hi]
    · simp
  rw [hD, norm_mul, norm_neg]
  split_ifs with h
  · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have hd : torusDist a.1.1 b.1.1 ≤ 1 := by
      rw [← h]
      exact torusDist_chamberNeighbor_last_le hp a.1
    exact mul_le_mul (hf _ _ hd) (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _) hlam
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **The commutator of a site cutoff with the chamber Dirac matrix**: if `f` changes by at most
`λ` across one unit of torus distance, `‖⁅f, 𝒟⁆‖_w ≤ e^α λ |s| |w_{n+1}|/2 (|ρ| + 1)`. -/
theorem coe_weightedRowNorm_lie_diagonal_chamberDirac_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (f : (Fin (n + 1) → ZMod N) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ x y, torusDist x y ≤ 1 → |f x - f y| ≤ lam) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (f a.1.1 : ℂ), chamberDirac p γ w ρ M u⁆ : ℝ) ≤
      Real.exp α * lam * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) := by
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  rw [Fintype.sum_prod_type, sum_eq_single (chamberNeighbor p a.1 (Fin.last (n + 1)))]
  · have hw : ∀ β, (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a (chamberNeighbor p a.1 (Fin.last (n + 1)), β) : ℝ) ≤
        Real.exp α := fun β ↦ by
      rw [coe_expWeight, Real.exp_le_exp]
      exact mul_le_of_le_one_right hα (torusDist_chamberNeighbor_last_le hp a.1)
    calc ∑ β, (expWeight α _ a (chamberNeighbor p a.1 (Fin.last (n + 1)), β) : ℝ) *
          ‖⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (f a.1.1 : ℂ), chamberDirac p γ w ρ M u⁆ a
              (chamberNeighbor p a.1 (Fin.last (n + 1)), β)‖
        ≤ ∑ β : s, Real.exp α * (lam * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖) :=
          sum_le_sum fun β _ ↦ by
            have h := norm_lie_diagonal_chamberDirac_apply_le hp γ w ρ M u f hlam hf a
              (chamberNeighbor p a.1 (Fin.last (n + 1)), β)
            rw [ite_eq_left rfl] at h
            exact mul_le_mul (hw β) h (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp α * lam * (Fintype.card s * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          gcongr
          exact l2_opNorm_bondHopping_le hγ hγγ w ρ _ _
  · intro b _ hb
    refine sum_eq_zero fun β _ ↦ ?_
    have h := norm_lie_diagonal_chamberDirac_apply_le hp γ w ρ M u f hlam hf a (b, β)
    rw [ite_eq_right (Ne.symm hb)] at h
    rw [norm_le_zero_iff.1 h, norm_zero, mul_zero]
  · simp

omit [NeZero N] in
/-- **The penalty lives on the `L`-blocks**: a nonzero entry of a penalty piece of the block means
joins two spinors over one `L`-block. -/
theorem eq_of_penaltyPiece_blockMean_ne_zero {V B B₁ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq B] [DecidableEq B₁] {β : V → B} {β₁ : V → B₁}
    (hnest : ∀ v v', β₁ v = β₁ v' → β v = β v') (Γ : Matrix s s ℂ) (φ₁ φL : V → Circle)
    (k : Bool × Bool) {a b : V × s}
    (h : penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) (blockMean β₁ φ₁) (blockMean β φL) k a b ≠ 0) :
    β a.1 = β b.1 := by
  rw [penaltyPiece, Matrix.mul_apply] at h
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hE : a.1 = e.1 := by
    by_contra hne
    apply he
    have h0 : ((1 / 2 : ℂ) • (1 + (if k.1 then (1 : ℂ) else -1) •
        ((1 : Matrix V V ℂ) ⊗ₖ Γ))) a e = 0 := by
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
      change (1 / 2 : ℂ) • ((1 : Matrix (V × s) (V × s) ℂ) (a.1, a.2) (e.1, e.2) +
        (if k.1 then (1 : ℂ) else -1) • ((1 : Matrix V V ℂ) ⊗ₖ Γ) (a.1, a.2) (e.1, e.2)) = 0
      rw [kronecker_apply, one_apply_ne hne, one_apply_ne fun h ↦ hne (Prod.ext_iff.1 h).1]
      simp
    rw [h0, zero_mul]
  have hY := right_ne_zero_of_mul he
  rw [hE]
  split_ifs at hY
  · rw [blockMean_apply] at hY
    by_contra hne
    exact hY (ite_eq_right fun h ↦ hne h.1)
  · rw [Matrix.sub_apply] at hY
    by_contra hne
    apply hY
    rw [blockMean_apply, blockMean_apply, ite_eq_right fun h ↦ hne (hnest _ _ h.1),
      ite_eq_right fun h ↦ hne h.1, sub_zero]

/-- **The commutator of a site cutoff with a penalty piece**: if `f` changes by at most `λ_R`
across an `L`-block and the weight is at most `K` on the `L`-blocks,
`‖⁅f, E_σ Y⁆‖_w ≤ λ_R (1 + |s|)/2 · 2K`. -/
theorem coe_weightedRowNorm_lie_diagonal_penaltyPiece_le {α : ℝ} (hα : 0 ≤ α) {B B₁ : Type*}
    [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x')
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (f : (Fin (n + 1) → ZMod N) → ℝ) {lamR K : ℝ} (hlamR : 0 ≤ lamR) (hK : 0 ≤ K)
    (hfR : ∀ x y, β x = β y → |f x - f y| ≤ lamR)
    (hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ K) (k : Bool × Bool) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (f a.1.1 : ℂ), penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
            (blockMean (fun v ↦ β v.1) φL) k⁆ : ℝ) ≤
      lamR * ((1 + Fintype.card s) / 2 * (2 * K)) := by
  have hωm := expWeight_le_mul hα
    (fun x y z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist_triangle x.1.1 y.1.1 z.1.1)
  have hP₁ := coe_weightedRowNorm_blockMean_le (s := s) (fun v ↦ β₁ v.1) φ₁ _ hK
    fun a a' h ↦ hωK a a' (hnest _ _ h)
  have hPL := coe_weightedRowNorm_blockMean_le (s := s) (fun v ↦ β v.1) φL _ hK
    fun a a' h ↦ hωK a a' h
  have hlie := weightedRowNorm_lie_diagonal_le
    (w := expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
    (d := fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ (f a.1.1 : ℂ))
    (A := penaltyPiece (1 ⊗ₖ Γ) (blockMean (s := s) (fun v ↦ β₁ v.1) φ₁)
      (blockMean (fun v ↦ β v.1) φL) k) (ε := lamR.toNNReal) (fun i x ↦ mul_comm _ _)
    fun i j hij ↦ by
      have hβ := eq_of_penaltyPiece_blockMean_ne_zero
        (V := (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) (β := fun v ↦ β v.1)
        (β₁ := fun v ↦ β₁ v.1) (fun v v' h ↦ hnest _ _ h) Γ φ₁ φL k hij
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hlamR, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact hfR _ _ hβ
  have hY : (weightedRowNorm (expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1)) (if k.2 then blockMean (s := s) (fun v ↦ β v.1) φL else
          blockMean (fun v ↦ β₁ v.1) φ₁ - blockMean (fun v ↦ β v.1) φL) : ℝ) ≤ 2 * K := by
    split_ifs
    · linarith
    · exact (NNReal.coe_le_coe.2 weightedRowNorm_sub_le).trans (by push_cast; linarith)
  have hσ : ‖(if k.1 then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> simp
  have hpk := (NNReal.coe_le_coe.2 (weightedRowNorm_mul_le hωm
    ((1 / 2 : ℂ) • (1 + (if k.1 then (1 : ℂ) else -1) •
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)))
    (if k.2 then blockMean (s := s) (fun v ↦ β v.1) φL else
      blockMean (fun v ↦ β₁ v.1) φ₁ - blockMean (fun v ↦ β v.1) φL))).trans
    (by
      push_cast
      exact mul_le_mul (coe_weightedRowNorm_spinProjection_le hΓ hΓΓ _ hσ) hY
        (NNReal.coe_nonneg _) (by positivity))
  refine (NNReal.coe_le_coe.2 hlie).trans ?_
  push_cast
  rw [Real.coe_toNNReal _ hlamR]
  exact mul_le_mul_of_nonneg_left hpk hlamR

/-- **The commutator of a site cutoff with the blocked chamber operator** (FBM1
(cutoff-commutator-bound)): if `f` changes by at most `λ₁` across one unit of torus distance and
by at most `λ_R` across an `L`-block, and the weight is at most `K` on the `L`-blocks, then
`‖⁅f, F⁆‖_w ≤ e^α λ₁ |s| c_w + ∑_a |c_a| λ_R (1 + |s|)/2 · 2K`. -/
theorem coe_weightedRowNorm_lie_blockedChamberDirac_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {α : ℝ} (hα : 0 ≤ α) {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian)
    (hΓΓ : Γ * Γ = 1) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    (f : (Fin (n + 1) → ZMod N) → ℝ) {lam₁ lamR K : ℝ} (hlam₁ : 0 ≤ lam₁) (hlamR : 0 ≤ lamR)
    (hK : 0 ≤ K) (hf₁ : ∀ x y, torusDist x y ≤ 1 → |f x - f y| ≤ lam₁)
    (hfR : ∀ x y, β x = β y → |f x - f y| ≤ lamR)
    (hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ K) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (f a.1.1 : ℂ), blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
      Real.exp α * lam₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        ∑ a, ‖c a‖ * (lamR * ((1 + Fintype.card s) / 2 * (2 * K))) := by
  have hsplit : ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (f a.1.1 : ℂ), blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) φL) c⁆ =
      ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (f a.1.1 : ℂ), chamberDirac p γ w ρ M u⁆ +
      ∑ k, c k • ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (f a.1.1 : ℂ), penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
          (blockMean (fun v ↦ β v.1) φL) k⁆ := by
    simp only [blockedChamberDirac, Ring.lie_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, sum_sub_distrib]
    abel
  rw [hsplit]
  refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
  push_cast
  exact add_le_add
    (coe_weightedRowNorm_lie_diagonal_chamberDirac_le hp hγ hγγ w ρ M hα u f hlam₁ hf₁)
    ((coe_weightedRowNorm_sum_smul_le _ c _).trans (sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (coe_weightedRowNorm_lie_diagonal_penaltyPiece_le hα hnest hΓ
        hΓΓ φ₁ φL f hlamR hK hfR hωK k) (norm_nonneg _)))

end Norms

/-! ### Geometry of the cubes -/

section Geometry

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

omit [NeZero N] in
/-- The torus distance is the sum of the circle distances. -/
theorem torusDist_eq_sum_circleDist {ι : Type*} [Fintype ι] (x y : ι → ZMod N) :
    torusDist x y = ∑ ν, (circleDist (x ν - y ν) : ℝ) :=
  rfl

/-- **Two sites of one block are close**: within `(n + 1) ℓ` for blocks of side `ℓ`. -/
theorem torusDist_le_of_block_eq {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) {x y : Fin (n + 1) → ZMod N}
    (h : β x = β y) : torusDist x y ≤ (n + 1) * ℓ := by
  obtain ⟨k₀, -, hk⟩ := hβ x
  have h1 : x ∈ photonCube p k₀ ℓ := by rw [← hk]; simp
  have h2 : y ∈ photonCube p k₀ ℓ := by rw [← hk]; simp [h]
  exact torusDist_le_of_mem_photonCube hp h1 h2

/-- **The blocked chamber operator has range `(n + 1) ℓ`**: its nonzero entries join spinors
over sites at torus distance at most `(n + 1) ℓ`, `ℓ ≥ 1` the side of the `L`-blocks. -/
theorem torusDist_le_of_blockedChamberDirac_ne_zero
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ)
    (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (Γ : Matrix s s ℂ)
    (φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {a e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
      (blockMean (fun v ↦ β v.1) φL) c a e ≠ 0) :
    torusDist a.1.1 e.1.1 ≤ (n + 1) * ℓ := by
  have hR : (1 : ℝ) ≤ (n + 1) * ℓ := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    nlinarith
  rw [blockedChamberDirac, Matrix.add_apply] at h
  by_cases hD : chamberDirac p γ w ρ M u a e = 0
  · rw [hD, zero_add, Matrix.sum_apply] at h
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at hk
    exact torusDist_le_of_block_eq hp hβ (eq_of_penaltyPiece_blockMean_ne_zero
      (V := (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) (β := fun v ↦ β v.1)
      (β₁ := fun v ↦ β₁ v.1) (fun v v' h ↦ hnest _ _ h) Γ φ₁ φL k (right_ne_zero_of_mul hk))
  · refine le_trans ?_ hR
    rw [chamberDirac_apply] at hD
    by_cases hae : a = e
    · rw [hae, torusDist_self]
      exact zero_le_one
    rw [ite_eq_right hae, zero_sub] at hD
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 hD)
    have hnb : chamberNeighbor p a.1 i = e.1 := by
      by_contra hne
      exact hi (ite_eq_right hne)
    rw [← hnb]
    by_cases hil : i = Fin.last (n + 1)
    · rw [hil]
      exact torusDist_chamberNeighbor_last_le hp a.1
    · rw [chamberNeighbor_fst_of_ne p a.1 hil, torusDist_self]
      exact zero_le_one

/-- `|x - e_μ - c| ≤ |x - c| + 1` on the circle. -/
theorem circleDist_sub_single_sub_le (x c : Fin (n + 1) → ZMod N) (μ ν : Fin (n + 1)) :
    circleDist ((x - Pi.single μ (1 : ZMod N) : Fin (n + 1) → ZMod N) ν - c ν) ≤
      circleDist (x ν - c ν) + 1 := by
  have h := circleDist_sub_le ((x - Pi.single μ (1 : ZMod N) : Fin (n + 1) → ZMod N) ν) (x ν) (c ν)
  have h1 : circleDist ((x - Pi.single μ (1 : ZMod N) : Fin (n + 1) → ZMod N) ν - x ν) ≤ 1 := by
    rw [Pi.sub_apply, sub_sub_cancel_left, circleDist_neg, circleDist]
    refine natAbs_valMinAbs_le_of_intCast_eq (k := if ν = μ then 1 else 0) ?_ |>.trans ?_
    · by_cases h : ν = μ
      · subst h
        simp
      · simp [h]
    · split_ifs <;> simp
  omega

omit [NeZero N] in
/-- **The cutoffs are local**: if `h_k(x) ≠ 0` and `4 R ≤ s`, then `x`, `x - e_μ` and the sites
within `R` of `x` lie in the enlarged cube `W_k`. -/
theorem lt_circleDist_of_cosCubePartition_ne_zero {K sc : ℕ} (hsc : 0 < sc)
    {k : Fin (n + 1) → ZMod K}
    {x y : Fin (n + 1) → ZMod N} (hx : cosCubePartition sc k x ≠ 0) {R : ℝ} (hR : 4 * R ≤ sc)
    (hxy : torusDist x y ≤ R) (ν : Fin (n + 1)) :
    circleDist (y ν - cubeCorner sc N (k ν)) < sc := by
  have h1 := lt_of_cosCubePartition_ne_zero sc hsc k hx ν
  have h2 := circleDist_sub_le (y ν) (x ν) (cubeCorner sc N (k ν))
  have h3 : (circleDist (y ν - x ν) : ℝ) ≤ R := by
    refine le_trans ?_ hxy
    rw [torusDist_comm, torusDist_eq_sum_circleDist]
    exact single_le_sum (f := fun ν ↦ (circleDist (y ν - x ν) : ℝ)) (fun _ _ ↦ by positivity)
      (mem_univ ν)
  have h2' : (circleDist (y ν - cubeCorner sc N (k ν)) : ℝ) ≤
      circleDist (y ν - x ν) + circleDist (x ν - cubeCorner sc N (k ν)) := by exact_mod_cast h2
  have : (circleDist (y ν - cubeCorner sc N (k ν)) : ℝ) < sc := by linarith
  exact_mod_cast this

end Geometry

/-! ### The walk expansion -/

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- The arithmetic of the commutator bound. -/
theorem lie_bound_arith {ϑ ℓ sc b E X lam₁ R K : ℝ} (hℓ : 1 ≤ ℓ) (hsc : 0 < sc) (hX : 0 ≤ X)
    (hK : 0 ≤ K) (hR : 0 ≤ R) {c : Bool × Bool → ℂ} (hc : ∀ a, ‖c a‖ ≤ b / ℓ)
    (hlam₁ : lam₁ = Real.pi / sc) (hE : E ≤ Real.exp ϑ) :
    E * lam₁ * X + ∑ a, ‖c a‖ * (Real.pi / sc * (R * ℓ) * K) ≤
      Real.pi * (Real.exp ϑ * X + 4 * (b * (R * K))) / sc := by
  subst hlam₁
  have hℓ0 : 0 < ℓ := by linarith
  have hsum : ∑ a, ‖c a‖ * (Real.pi / sc * (R * ℓ) * K) ≤
      ∑ _a : Bool × Bool, b / ℓ * (Real.pi / sc * (R * ℓ) * K) :=
    sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hc a) (by positivity)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at hsum
  have e : ((2 * 2 : ℕ) : ℝ) * (b / ℓ * (Real.pi / sc * (R * ℓ) * K)) =
      Real.pi * (4 * (b * (R * K))) / sc := by
    field_simp
    push_cast
    ring
  rw [e] at hsum
  have h1 : E * (Real.pi / sc) * X ≤ Real.pi * (Real.exp ϑ * X) / sc := by
    have hEX : E * X ≤ Real.exp ϑ * X := mul_le_mul_of_nonneg_right hE hX
    calc E * (Real.pi / sc) * X = Real.pi * (E * X) / sc := by ring
      _ ≤ Real.pi * (Real.exp ϑ * X) / sc := by gcongr
  calc _ ≤ Real.pi * (Real.exp ϑ * X) / sc + Real.pi * (4 * (b * (R * K))) / sc :=
        add_le_add h1 hsum
    _ = _ := by ring

/-- **The weighted row norm of a multiple**: `‖c A‖_w ≤ |c| ‖A‖_w`. -/
theorem coe_weightedRowNorm_smul_le {m : Type*} [Fintype m] (ω : m → m → ℝ≥0) (c : ℂ)
    (A : Matrix m m ℂ) : (weightedRowNorm ω (c • A) : ℝ) ≤ ‖c‖ * weightedRowNorm ω A := by
  simpa using coe_weightedRowNorm_sum_smul_le ω (fun _ : Unit ↦ c) fun _ ↦ A

/-- **The parametrix of the blocked inverse** (FBM1 §3.3, (local-inverse-bounds),
(cutoff-commutator-bound), (parametrix-right)). In the setting of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`, cut the torus `(ℤ/N)^(n+1)`,
`N = s K`, `K ≥ 2`, into the cubes of side `s ≥ 4 (n + 1) L ℓ₁` of the corners
`k ∈ (ℤ/K)^(n+1)`, with the cutoffs `h_k = cosCubePartition s k` and the enlarged cubes
`W_k = {x : |x_ν - s k_ν| < s ∀ ν}`. Let the link field `u` and the phases `φ₁', φ_L` be within
`δ` of the pure gauge of some `g_k` on each `W_k` (on the links based in `W_k`), with
`C_V δ C ℓ₁ ≤ 1/2`. Then the local operators `F_k = localBlockedChamberDirac` are invertible with
`N(F_k⁻¹) ≤ 2 C ℓ₁`, the commutators satisfy `N(⁅h_k, F⁆) ≤ C_C / s`, the parametrix
`∑_k h_k F_k⁻¹ h_k` satisfies `F ∑_k P_k = 1 - ∑_k T_k` with `T_k = ⁅h_k, F⁆ F_k⁻¹ h_k`, and the
majorants satisfy `N(∑ |P_k|) ≤ 2^(n+1) 2 C ℓ₁`, `N(∑ |T_k|) ≤ 2^(n+1) (C_C / s) 2 C ℓ₁`. The
constants depend only on the dimension, the spin matrices, the weights, `ρ`, `L`, `b`, `κ`. -/
theorem exists_parametrix_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      (∀ k : Fin (n + 1) → ZMod K, IsUnit (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
          (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
            (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c)) : ℝ) ≤ 2 * (C * ℓ₁)) ∧
      (∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          CC / sc) ∧
      (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) *
          ∑ k, cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
            (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
              φ₁ φL c) * cutoffMatrix sc k =
        1 - ∑ k, ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
          Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
            (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
            (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
              φ₁ φL c) *
            cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤ 2 ^ (n + 1) * (2 * (C * ℓ₁)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
              (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
            cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, hsf⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small
    γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K' := (1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (ϑ * (n + 1) * L)) with hK'def
  have hcw : 0 ≤ cw := by positivity
  have hK' : 0 ≤ K' := by positivity
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, Real.pi * (Real.exp ϑ * (Fintype.card s * cw) +
    4 * (b * (((n : ℝ) + 1) * L * K'))), by positivity, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁
    hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL
    hsmall ↦ ?_⟩
  set CC := Real.pi * (Real.exp ϑ * (Fintype.card s * cw) + 4 * (b * (((n : ℝ) + 1) * L * K')))
    with hCCdef
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
    omega
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc0
  set R : ℝ := ((n : ℝ) + 1) * ((L * ℓ₁ : ℕ) : ℝ) with hRdef
  have hR4 : 4 * R ≤ sc := by
    rw [hRdef]
    exact_mod_cast hsc
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hRdef]
    have : (1 : ℝ) ≤ ((L * ℓ₁ : ℕ) : ℝ) := by exact_mod_cast hLℓ
    nlinarith
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set Fk := fun k : Fin (n + 1) → ZMod K ↦ localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
    (fun v ↦ β₁ v.1) Mm (nbhdCube sc k) u (g k) Γ
    φ₁' φ₁ φL c with hFkdef
  set h := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix (s := s) (N := N) sc k with hhdef
  -- the local inverses
  have hloc : ∀ k, IsUnit (Fk k) ∧ (weightedRowNorm ω (Fk k)⁻¹ : ℝ) ≤ 2 * (C * ℓ₁) := fun k ↦
    isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le p γ w ρ (fun v ↦ β v.1)
      (fun v ↦ β₁ v.1) Mm Γ φ₁ c ω (fun v ψ₁ ψL hv hψ₁ hψL ↦ (hsf N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁
        hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 v ψ₁ ψL δ hδ hv hψ₁ hψL hsmall).imp_right
          And.left) hδ _ u φ₁'
      φL (g k) (fun x μ hx ↦ hu k x μ hx) (fun v hv ↦ hφ₁ k v hv) (fun v hv ↦ hφL k v hv)
  have hG : ∀ k, (weightedRowNorm ω (Ring.inverse (Fk k)) : ℝ) ≤ 2 * (C * ℓ₁) := fun k ↦ by
    rw [← nonsing_inv_eq_ringInverse]
    exact (hloc k).2
  -- the commutators
  have hcK : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      (hdisk a).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    by_cases h0 : ‖c a‖ = 0
    · rw [h0]
      exact hb'
    · exact le_of_mul_le_mul_right (by rwa [sq] at h')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ Real.exp (ϑ * (n + 1) * L) := by
    intro a a' hβa
    have hd := torusDist_le_of_block_eq hp hβ hβa
    rw [hωdef, coe_expWeight, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hcomm : ∀ k, (weightedRowNorm ω ⁅h k, F⁆ : ℝ) ≤ CC / sc := fun k ↦ by
    have hf₁ : ∀ x y : Fin (n + 1) → ZMod N, torusDist x y ≤ 1 →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤ Real.pi / sc := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        calc Real.pi / sc * torusDist x y ≤ Real.pi / sc * 1 :=
              mul_le_mul_of_nonneg_left hxy (by positivity)
          _ = _ := mul_one _)
    have hfR : ∀ x y : Fin (n + 1) → ZMod N, β x = β y →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤
          Real.pi / sc * (((n : ℝ) + 1) * L * ℓ₁) := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        refine mul_le_mul_of_nonneg_left ((torusDist_le_of_block_eq hp hβ hxy).trans
          (le_of_eq ?_)) (by positivity)
        push_cast
        ring)
    refine (coe_weightedRowNorm_lie_blockedChamberDirac_le hp hγ hγγ w ρ Mm hϑℓ hnest hΓ hΓΓ u
      φ₁' φL c (cosCubePartition sc k) (by positivity) (by positivity) (Real.exp_pos _).le hf₁
      hfR hωK).trans ?_
    exact lie_bound_arith (E := Real.exp (ϑ / ℓ₁)) (X := Fintype.card s * cw)
      (lam₁ := Real.pi / sc) (R := ((n : ℝ) + 1) * L) (K := K') hℓ₁1 hscR (by positivity) hK'
      (by positivity) hcK rfl (Real.exp_le_exp.2 (div_le_self hϑ.le hℓ₁1))
  -- the partition of unity
  have hpart : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, one_apply]
    simp only [hhdef, cutoffMatrix, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← sum_cosCubePartition_sq_eq_one hNK hsc0 hK b.1.1]
      push_cast
      simp [sq]
    · simp [hab]
  -- the local identities
  have hrow : ∀ k a b, cosCubePartition sc k a.1.1 ≠ 0 → F a b = Fk k a b := fun k a b ha ↦
    localBlockedChamberDirac_row_eq p γ w ρ (fun v v' h ↦ hnest _ _ h) Mm Γ φ₁' φ₁ φL c _ u (g k) a
      (lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4
        (by rw [torusDist_self]; linarith))
      (fun μ ↦ lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4 (by
        rw [hp, torusDist_comm]
        have h1 := torusDist_add_single_le (a.1.1 - Pi.single μ 1) μ
        rw [sub_add_cancel] at h1
        linarith))
      (fun v hv ↦ lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4
        (torusDist_le_of_block_eq hp hβ hv.symm)) b
  have hhF : ∀ k, h k * F = h k * Fk k := fun k ↦ by
    ext a b
    simp only [hhdef, cutoffMatrix, diagonal_mul]
    by_cases ha : cosCubePartition sc k a.1.1 = 0
    · simp [ha]
    · rw [hrow k a b ha]
  have hlocid : ∀ k, h k * F * Ring.inverse (Fk k) * h k = h k * h k := fun k ↦ by
    rw [hhF k, Ring.mul_inverse_cancel_right _ _ (hloc k).1]
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        torusDist a.1.1 y ≤ R → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    rw [torusDist_eq_sum_circleDist] at hy
    exact (single_le_sum (f := fun ν ↦ (circleDist (a.1.1 ν - y ν) : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ μ)).trans hy
  have hNₚ : ∀ x, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
      (h k * Ring.inverse (Fk k) * h k) x y = 0 := fun x ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount x
    refine ⟨S, hS, fun k hk y ↦ ?_⟩
    have h0 := hS0 k hk x.1.1 (by rw [torusDist_self]; linarith)
    simp [hhdef, cutoffMatrix, mul_diagonal, diagonal_mul, h0]
  have hsupp : ∀ x e, F x e ≠ 0 → torusDist x.1.1 e.1.1 ≤ R := fun x e hxe ↦ by
    have := torusDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ Mm u hLℓ hβ hnest Γ φ₁' φL c hxe
    rw [hRdef]
    push_cast at this ⊢
    exact this
  have hNₜ : ∀ x, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
      (⁅h k, F⁆ * Ring.inverse (Fk k) * h k) x y = 0 := fun x ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount x
    refine ⟨S, hS, fun k hk y ↦ ?_⟩
    have hz : ∀ e, ⁅h k, F⁆ x e = 0 := fun e ↦ by
      simp only [hhdef, cutoffMatrix]
      rw [lie_diagonal_apply]
      by_cases hxe : F x e = 0
      · simp [hxe]
      · rw [hS0 k hk x.1.1 (by rw [torusDist_self]; linarith),
          hS0 k hk e.1.1 (hsupp x e hxe)]
        simp
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_eq_zero fun e _ ↦ by rw [hz e, zero_mul]
  -- the norms
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cosCubePartition_nonneg _ _ _)]
      exact cosCubePartition_le_one _ _ _) hωd
  have hsand : ∀ (k : Fin (n + 1) → ZMod K) (X : Matrix
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ),
      weightedRowNorm ω (X * Ring.inverse (Fk k) * h k) ≤
        weightedRowNorm ω X * weightedRowNorm ω (Ring.inverse (Fk k)) := fun k X ↦
    (weightedRowNorm_mul_le hωm _ _).trans ((mul_le_mul_of_nonneg_left (hh1 k) zero_le).trans
      (by rw [mul_one]; exact weightedRowNorm_mul_le hωm _ _))
  have hc : ∀ k, weightedRowNorm ω (h k * Ring.inverse (Fk k) * h k) ≤
      (2 * (C * ℓ₁)).toNNReal := fun k ↦ by
    refine (hsand k (h k)).trans ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), NNReal.coe_mul]
    exact (mul_le_of_le_one_left (NNReal.coe_nonneg _) (hh1 k)).trans (hG k)
  have hε : ∀ k, weightedRowNorm ω (⁅h k, F⁆ * Ring.inverse (Fk k) * h k) ≤
      (CC / sc * (2 * (C * ℓ₁))).toNNReal := fun k ↦ by
    refine (hsand k ⁅h k, F⁆).trans ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), NNReal.coe_mul]
    exact mul_le_mul (hcomm k) (hG k) (NNReal.coe_nonneg _) (by positivity)
  refine ⟨fun k ↦ ⟨(hloc k).1, hG k⟩, hcomm, mul_sum_eq_one_sub hpart hlocid, ?_, ?_⟩
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hc)).trans
      (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_sum_map_norm_le_of_card_le hNₜ hε)).trans
      (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl

/-- **FBM1 Proposition 3.3, the walk expansion of the blocked inverse**
(`prop:walk-propagator-bounds`, (global-parametrix-inverse), (global-propagator-bounds), the
first bound). In the setting of `exists_parametrix_blockedChamberDirac`, if moreover
`2^(n+3) C_C C ℓ₁ ≤ s`, then `F` is invertible, `F⁻¹` is the absolutely convergent sum over all
walks of cubes of `(h F_k⁻¹ h)_{ω₀} (⁅h, F⁆ F_k⁻¹ h)_{ω₁} ⋯ (⁅h, F⁆ F_k⁻¹ h)_{ω_j}`, and
`N(F⁻¹) ≤ 2^(n+3) C ℓ₁`; in three dimensions FBM1's `N_γ(S_y(A)) ≤ 32 a′`. -/
theorem exists_isUnit_and_hasSum_walkProd_blockedChamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        walkProd (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
            (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
              φ₁ φL c) * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
            (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k) ω.2)
        (Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨-, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hq2 : (2 : ℝ) ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hsc0]
    calc (2 : ℝ) ^ (n + 1) * (CC * (2 * (C * ℓ₁))) = 1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁)) := by
          ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  obtain ⟨hU, hsum, hN⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm
    (w := expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1)) (expWeight_ne_zero _ _)
    (expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1) hAS
    (C := (2 ^ (n + 1) * (2 * (C * ℓ₁))).toNNReal)
    (q := (2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁)))).toNNReal)
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hP)
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hT)
    (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
      linarith)
  refine ⟨hU, hsum, (NNReal.coe_le_coe.2 hN).trans ?_⟩
  rw [NNReal.coe_div, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
      linarith), Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    NNReal.coe_one, div_le_iff₀ (by linarith)]
  calc (2 : ℝ) ^ (n + 1) * (2 * (C * ℓ₁)) = 2 ^ (n + 3) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 2 ^ (n + 3) * (C * ℓ₁) * (1 - 2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **FBM1 Proposition 4.1, the weakened walk expansion** (`prop:weakened-polymer-propagators`,
(weakened-propagator-bound) and (polymer-propagator-sum)). In the setting of
`exists_parametrix_blockedChamberDirac`, attach parameters `s_a`, `|s_a| ≤ r`, `r ≥ 1`, to a
finite set of cubes, and to each corner `k` a set `X'_k` of at most `K_c` of them (FBM1: the
`3^(n+1)` cubes of `□^{~1}`). Weight each walk by `s_ω = ∏_{a ∈ X_ω} s_a`,
`X_ω = X'_{ω₀} ∪ ⋯ ∪ X'_{ω_j}`. If `2^(n+3) C_C C ℓ₁ r^{K_c} ≤ s`, the weakened series
`∑_ω s_ω (h F_k⁻¹ h)_{ω₀} (⁅h, F⁆ F_k⁻¹ h)_{ω₁} ⋯` converges absolutely with
`N ≤ 2^(n+3) r^{K_c} C ℓ₁`, and at `s = 1` it is `F⁻¹`. With `r = M^{α₀}`, `K_c = 27`,
`α₀ = 1/54` in three dimensions this is FBM1's `N_γ(S_y(s, A)) ≤ 32 a′ M^{27 α₀}` under
(weakened-walk-contraction). -/
theorem exists_summable_and_weightedRowNorm_tsum_weakened_blockedChamberDirac_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      (∀ sv : κ' → ℂ, (∀ a, ‖sv a‖ ≤ r) →
        Summable (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
          (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a) •
            walkProd (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
              (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
              cutoffMatrix sc k) ω.2) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑' ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
            (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a) •
            walkProd (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
              (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
              cutoffMatrix sc k) ω.2) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁)) ∧
      ∑' ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
          (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, (1 : κ' → ℂ) a) •
            walkProd (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
              (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
              cutoffMatrix sc k) ω.2 =
        Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu
    hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨-, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set q : ℝ := 2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hρq : r ^ Kc * q ≤ 1 / 2 := by
    rw [hqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * (2 ^ (n + 1) * (CC * (2 * (C * ℓ₁)))) =
          1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM' (by norm_num)
  have hq : q ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hq0 hrK) hρq
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP
  have hT' := (Real.le_toNNReal_iff_coe_le hq0).2 hT
  obtain ⟨-, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hP' hT'
    (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith)
  refine ⟨fun sv hsv ↦ ?_, by simpa using hsum.tsum_eq⟩
  set Pk := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix sc k * Ring.inverse
    (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i)
      (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k with hPk
  set Tk := fun k : Fin (n + 1) → ZMod K ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
    blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
      (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
    Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
      (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k with hTk
  -- the weights, normalized by the factor of the first cube
  set σ : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) → ℂ := fun ω ↦
    ((r ^ Kc : ℝ) : ℂ)⁻¹ * ∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a with hσdef
  have hσ : ∀ ω, ‖σ ω‖₊ ≤ (r ^ Kc).toNNReal ^ ω.1 := fun ω ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, Real.coe_toNNReal _ (by positivity),
      hσdef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), ← pow_succ', ← pow_mul]
    rw [norm_prod]
    calc ∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, ‖sv a‖ ≤
          ∏ _a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, r :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hsv a
      _ = r ^ #(X' (ω.2 0) ∪ walkSupport X' ω.2) := prod_const r
      _ ≤ r ^ (Kc * (ω.1 + 1)) := by
          refine pow_le_pow_right₀ hr ((card_union_le _ _).trans ?_)
          have := card_walkSupport_le hX' ω.2
          have := hX' (ω.2 0)
          nlinarith
  obtain ⟨hs, hN⟩ := summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le hω0 hωm 1 _ _
    (by simpa only [Matrix.one_mul] using hP') hT'
    (ρ := (r ^ Kc).toNNReal) (by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith) hσ
  have hfun : (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      (∏ a ∈ X' (ω.2 0) ∪ walkSupport X' ω.2, sv a) • walkProd Pk Tk ω.2) =
      fun ω ↦ ((r ^ Kc : ℝ) : ℂ) • (σ ω • (1 * walkProd Pk Tk ω.2)) := by
    funext ω
    rw [Matrix.one_mul, smul_smul, hσdef, ← mul_assoc, mul_inv_cancel₀ (by
      exact_mod_cast (by positivity : (0 : ℝ) < r ^ Kc).ne'), one_mul]
  rw [hfun]
  refine ⟨hs.const_smul _, ?_⟩
  rw [hs.tsum_const_smul]
  refine (coe_weightedRowNorm_smul_le ω _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hN' := NNReal.coe_le_coe.2 hN
  rw [NNReal.coe_div, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ hq0, NNReal.coe_one]
      linarith), NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hq0, NNReal.coe_one] at hN'
  have hden : (1 : ℝ) / 2 ≤ 1 - r ^ Kc * q := by linarith
  calc r ^ Kc * (weightedRowNorm ω (∑' ω, σ ω • (1 * walkProd Pk Tk ω.2)) : ℝ)
      ≤ r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 - r ^ Kc * q)) :=
        mul_le_mul_of_nonneg_left hN' (by positivity)
    _ ≤ r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 / 2)) := by
        gcongr
    _ = 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by ring

end Walk

end AffineSignedPerm
