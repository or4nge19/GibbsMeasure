/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedGauge
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Weakening
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The localized blocked operator and the cutoff commutators

The ingredients of FBM1 §3.3 (the parametrix of the blocked inverse) and Proposition 3.3 that do
not involve the auxiliary torus: in lattice units at mesh `1/ℓ₁` on a torus, cut into the cubes
`s k + [0, s)^(n+1)`, `k ∈ (ℤ/K)^(n+1)`, with the quadratic partition of unity
`h_k = cosCubePartition s k` centred at `z_k = s k + ⌊s/2⌋` (`cutoffMatrix`) and FBM1's enlarged
cubes `W_k`: the sites `cubeSites s K □_k^{~1}` of the neighbouring cubes (`cubeNeighbours`).

**The data.** A link field `u` and block phases `φ₁', φ_L` that are, on the enlarged cube `W_k`
of each cube, close to a pure gauge `g_k`: `|u - dg_k| ≤ δ` on the links based in `W_k`,
`|φ₁' - φ₁ g_k c₁| ≤ ℓ₁ δ`, `|φ_L - g_k c_L| ≤ ℓ₁ δ` with block-constant corrections `c₁, c_L`. The
local gauges `g_k` are arbitrary and chosen independently (FBM1's domain `𝒢̃_k`).

**The localized operator** (`localLinkField`, `localPhase`, `localBlockedChamberDirac`) keeps the
data on a set `W` and continues them by a pure gauge `g` outside. It is the gauge transform of an
operator with data close to the zero field (`blockedChamberDirac_mul_gaugeLinkField`), so
Proposition 3.2 gives `N(F_W⁻¹) ≤ 2 C ℓ₁`
(`isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le`), and its rows at the sites whose
neighbours and blocks lie in `W` are those of `F` (`localBlockedChamberDirac_row_eq`). FBM1's local
inverse `S_□ = res F_aux⁻¹ ext` is built from it on the auxiliary torus of a corner, whose side
does not depend on the volume (`Model/ChamberDirac/BlockedLocalInverse`).

**The commutators.** `⁅h_k, F⁆` has norm at most `C_C / s`
(`coe_weightedRowNorm_lie_blockedChamberDirac_le`: the hop varies `h_k` by `π/s`, the penalties by
`π (n+1) L ℓ₁ / s` with coefficients `b/ℓ₁`), and every row meets at most `2^(n+1)` cutoffs
(`exists_card_le_cosCubePartition_eq_zero`, `torusDist_le_of_blockedChamberDirac_ne_zero`). The
parametrix, the walk expansion of FBM1 Proposition 3.3 and the weakened walks of Proposition 4.1
are in `Model/ChamberDirac/BlockedLocalInverse`.

The norms are the row norms weighted by `exp ((ϑ/ℓ₁) d(x, x'))`, `d` the `ℓ¹` distance of the
torus, of `Model/ChamberDirac/BlockedRowNorm`. The Hölder bound of Proposition 3.3 is
`exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le`
(`Model/ChamberDirac/BlockedWalkHolder`).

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

variable [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [AddCommGroup X] [DecidableEq X] in
/-- **The localized phases**: `φ` on the blocks of `β` inside `W`, the reference phases `φ₀`
times the gauge `g` on the other blocks. Whole blocks are localized, so a block-constant change
of `φ` or `φ₀` does not change the block means (`blockMean_mul_comp`). -/
def localPhase {B : Type*} [DecidableEq B] (β : X × SignedPerm (Fin (n + 1)) → B) (W : X → Prop)
    [DecidablePred W] (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle) :
    X × SignedPerm (Fin (n + 1)) → Circle :=
  fun v ↦ if ∀ v', β v' = β v → W v'.1 then φ v else φ₀ v * g v.1

omit [AddCommGroup X] [DecidableEq X] in
theorem localPhase_eq_mul {B : Type*} [DecidableEq B] (β : X × SignedPerm (Fin (n + 1)) → B)
    (W : X → Prop) [DecidablePred W] (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle)
    (g : X → Circle) :
    localPhase β W φ φ₀ g = fun v ↦
      (if ∀ v', β v' = β v → W v'.1 then φ v * (g v.1)⁻¹ else φ₀ v) * g v.1 := by
  funext v
  simp only [localPhase]
  split_ifs <;> simp

omit [AddCommGroup X] [DecidableEq X] in
/-- The localized phases read `φ` only over `W`. -/
theorem localPhase_congr {B : Type*} [DecidableEq B] (β : X × SignedPerm (Fin (n + 1)) → B)
    (W : X → Prop) [DecidablePred W] {φ ψ : X × SignedPerm (Fin (n + 1)) → Circle}
    (φ₀ : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle) (h : ∀ v, W v.1 → φ v = ψ v) :
    localPhase β W φ φ₀ g = localPhase β W ψ φ₀ g :=
  funext fun v ↦ by
    unfold localPhase
    split_ifs with hv
    · exact h v (hv v rfl)
    · rfl

omit [AddCommGroup X] [DecidableEq X] in
/-- **Gauge covariance of the localized phases**: gauging the phases and the local gauge by `h`
gauges the localized phases. -/
theorem localPhase_mul_gauge {B : Type*} [DecidableEq B] (β : X × SignedPerm (Fin (n + 1)) → B)
    (W : X → Prop) [DecidablePred W] (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle)
    (g h : X → Circle) :
    localPhase β W (fun v ↦ φ v * h v.1) φ₀ (g * h) = fun v ↦ localPhase β W φ φ₀ g v * h v.1 :=
  funext fun v ↦ by
    simp only [localPhase, Pi.mul_apply]
    split_ifs
    · rfl
    · rw [mul_assoc]

theorem norm_coe_mul_inv_sub (a b c : Circle) :
    ‖((a * b⁻¹ : Circle) : ℂ) - c‖ = ‖(a : ℂ) - (c * b : Circle)‖ := by
  have e : ((a * b⁻¹ : Circle) : ℂ) - c = ((a : ℂ) - (c * b : Circle)) * ((b⁻¹ : Circle) : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_mul, sub_mul, mul_assoc (c : ℂ), ← Circle.coe_mul (b : Circle),
      mul_inv_cancel, Circle.coe_one, mul_one]
  rw [e, norm_mul, Circle.norm_coe, mul_one]

omit [AddCommGroup X] [DecidableEq X] in
/-- **The localized phases of a block-constant correction**: if `φ` is within `δ` of
`φ₀ · g · (c ∘ β)` on `W`, then the localized phases are `ψ · (c' ∘ β) · g` with `ψ` within `δ`
of `φ₀` everywhere and `c'` constant on the blocks (`c` on the blocks inside `W`, `1` on the
others). -/
theorem exists_localPhase_eq_mul_comp {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (W : X → Prop) [DecidablePred W]
    (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle) (c : B → Circle) {δ : ℝ}
    (hδ : 0 ≤ δ) (hφ : ∀ v, W v.1 → ‖(φ v : ℂ) - (φ₀ v * g v.1 * c (β v) : Circle)‖ ≤ δ) :
    ∃ (ψ : X × SignedPerm (Fin (n + 1)) → Circle) (c' : B → Circle),
      (∀ v, ‖(ψ v : ℂ) - φ₀ v‖ ≤ δ) ∧
        localPhase β W φ φ₀ g = fun v ↦ ψ v * c' (β v) * g v.1 := by
  refine ⟨fun v ↦ if ∀ v', β v' = β v → W v'.1 then φ v * (g v.1)⁻¹ * (c (β v))⁻¹ else φ₀ v,
    fun e ↦ if ∀ v', β v' = e → W v'.1 then c e else 1, fun v ↦ ?_, funext fun v ↦ ?_⟩
  · beta_reduce
    split_ifs with hv
    · rw [mul_assoc, ← _root_.mul_inv_rev, norm_coe_mul_inv_sub, mul_comm (c (β v)), ← mul_assoc]
      exact hφ v (hv v rfl)
    · simpa using hδ
  · simp only [localPhase]
    split_ifs <;> group

/-- **The trivial block correction** `c ≡ 1`: a bound `‖φ - ψ‖ ≤ δ` on `P` is the
block-corrected bound with `c = 1` (the hypotheses with one global reference phase are the case
`c ≡ 1` of the per-cube hypotheses). -/
theorem exists_norm_sub_mul_comp_le_of_norm_sub_le {V B : Type*} (β : V → B) {P : V → Prop}
    {φ ψ : V → Circle} {δ : ℝ} (h : ∀ v, P v → ‖(φ v : ℂ) - ψ v‖ ≤ δ) :
    ∃ c : B → Circle, ∀ v, P v → ‖(φ v : ℂ) - (ψ v * c (β v) : Circle)‖ ≤ δ :=
  ⟨1, fun v hv ↦ by simpa using h v hv⟩

/-- **The localized blocked operator** of the enlarged cube `W` with local gauge `g`: the blocked
chamber operator of the localized link field and phases. With `W` everything on the auxiliary
torus of a corner it is FBM1's local operator `F_y(A^W)` of §3.3, whose inverse gives the local
inverse (`chartBlockedChamberDirac_eq_localBlockedChamberDirac`). -/
def localBlockedChamberDirac {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    (β : X × SignedPerm (Fin (n + 1)) → B) (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ)
    (W : X → Prop) [DecidablePred W] (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle)
    (Γ : Matrix s s ℂ) (φ₁' φ₁ φL : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockedChamberDirac γ w ρ p M (localLinkField p W u g) (1 ⊗ₖ Γ)
    (blockMean β₁ (localPhase β₁ W φ₁' φ₁ g)) (blockMean β (localPhase β W φL 1 g)) c

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- **The cutoff operator** of the cube `k`: multiplication by the cutoff
`h_k = cosCubePartition s k` of the photon site. -/
def cutoffMatrix {N K : ℕ} (sc : ℕ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  diagonal fun a ↦ ((cosCubePartition sc k a.1.1 : ℝ) : ℂ)

/-- **The gauge reduction of the local inverses** (FBM1 §3.3, (local-inverse-bounds)): if the
blocked operators of all data with links within `δ` and phases within `δφ` of the zero field are
invertible with `N(F⁻¹) ≤ D` (Proposition 3.2), then so is the localized operator of data with
links within `δ` and phases within `δφ` of the pure gauge `g` on `W`, up to block-constant phases
`c₁ ∘ β₁`, `c_L ∘ β`: it is the conjugate of such an operator by `diag(g ∘ π)`, the
block-constant phases dropping out of the block means. -/
theorem isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] (β : X × SignedPerm (Fin (n + 1)) → B)
    (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ) (Γ : Matrix s s ℂ)
    (φ₁ : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    (ω : (X × SignedPerm (Fin (n + 1))) × s → (X × SignedPerm (Fin (n + 1))) × s → ℝ≥0)
    {D δ δφ : ℝ}
    (hsmall : ∀ (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
      (ψ₁ ψL : X × SignedPerm (Fin (n + 1)) → Circle), (∀ e, ‖(v e : ℂ) - 1‖ ≤ δ) →
      (∀ x, ‖(ψ₁ x : ℂ) - φ₁ x‖ ≤ δφ) → (∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δφ) →
      IsUnit (blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c) ∧
        (weightedRowNorm ω (blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁)
          (blockMean β ψL) c)⁻¹ : ℝ) ≤ D)
    (hδ : 0 ≤ δ) (hδφ : 0 ≤ δφ) (W : X → Prop) [DecidablePred W]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle)
    (hu : ∀ x μ, W x → ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p g (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∃ c₁ : B₁ → Circle, ∀ v, W v.1 →
      ‖(φ₁' v : ℂ) - (φ₁ v * g v.1 * c₁ (β₁ v) : Circle)‖ ≤ δφ)
    (hφL : ∃ cL : B → Circle, ∀ v, W v.1 → ‖(φL v : ℂ) - (g v.1 * cL (β v) : Circle)‖ ≤ δφ) :
    IsUnit (localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c) ∧
      (weightedRowNorm ω (localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c)⁻¹ : ℝ) ≤
        D := by
  obtain ⟨c₁, hφ₁⟩ := hφ₁
  obtain ⟨cL, hφL⟩ := hφL
  obtain ⟨ψ₁, c₁', hψ₁, he₁⟩ := exists_localPhase_eq_mul_comp β₁ W φ₁' φ₁ g c₁ hδφ hφ₁
  obtain ⟨ψL, cL', hψL, heL⟩ := exists_localPhase_eq_mul_comp β W φL 1 g cL hδφ
    fun v hv ↦ by simpa using hφL v hv
  set v : CubicalCell X (Fin (n + 1)) 1 → Circle := fun b ↦ if W (linkEquiv.symm b).1 then
    u b * (gaugeLinkField p g b)⁻¹ else 1 with hvdef
  have hloc : localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
    rw [localBlockedChamberDirac, localLinkField_eq_mul, he₁, heL,
      ← blockMean_mul_comp β₁ ψ₁ c₁', ← blockMean_mul_comp β ψL cL',
      ← blockedChamberDirac_mul_gaugeLinkField]
  have hv : ∀ e, ‖(v e : ℂ) - 1‖ ≤ δ := fun e ↦ by
    rw [hvdef]
    beta_reduce
    split_ifs with he
    · rw [← Circle.coe_one, norm_coe_mul_inv_sub, one_mul]
      have h := hu (linkEquiv.symm e).1 (linkEquiv.symm e).2 he
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
    · simpa using hδ
  obtain ⟨hU, hN⟩ := hsmall v ψ₁ ψL hv hψ₁ (by simpa using hψL)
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
  · simp only [localPhase]
    split_ifs with h
    · rfl
    · exact (h fun v' hv' ↦ hWβ v' (hnest _ _ (hv'.trans hv))).elim
  · simp only [localPhase]
    split_ifs with h
    · rfl
    · exact (h fun v' hv' ↦ hWβ v' (hv'.trans hv)).elim

end Local

/-! ### Norm bounds -/

section Norms

/-- **The block means with complex phases have weighted row norm at most `c K`** if the phase
ratios `φ(v)⁻¹ φ(v')` are at most `c` and the weight at most `K` on each block (`U(1)` phases,
`c = 1`: `coe_weightedRowNorm_blockMean_le`). -/
theorem coe_weightedRowNorm_blockMeanUnits_le {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] [Fintype s] (β : V → B) (φ : V → ℂˣ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ v v', β v = β v' → ‖(((φ v)⁻¹ : ℂˣ) : ℂ) * φ v'‖ ≤ c)
    (ω : V × s → V × s → ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (hω : ∀ a b : V × s, β a.1 = β b.1 → (ω a b : ℝ) ≤ K) :
    (weightedRowNorm ω (blockMeanUnits (s := s) β φ) : ℝ) ≤ c * K := by
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  set Na := (#({v | β v = β a.1} : Finset V) : ℝ) with hNadef
  have hNa : 0 < Na := by
    rw [hNadef]
    exact_mod_cast card_filter_pos β a.1
  calc ∑ b, (ω a b : ℝ) * ‖blockMeanUnits (s := s) β φ a b‖
      ≤ ∑ b ∈ ({b : V × s | β b.1 = β a.1 ∧ b.2 = a.2} : Finset _), K * (c * Na⁻¹) := by
        rw [← sum_filter_add_sum_filter_not univ (fun b : V × s ↦ β b.1 = β a.1 ∧ b.2 = a.2)]
        have h2 : ∑ b ∈ ({b : V × s | ¬ (β b.1 = β a.1 ∧ b.2 = a.2)} : Finset _),
            (ω a b : ℝ) * ‖blockMeanUnits (s := s) β φ a b‖ = 0 :=
          sum_eq_zero fun b hb ↦ by
            simp only [mem_filter, mem_univ, true_and] at hb
            rw [blockMeanUnits_apply, ite_eq_right fun h ↦ hb ⟨h.1.symm, h.2.symm⟩, norm_zero,
              mul_zero]
        rw [h2, add_zero]
        refine sum_le_sum fun b hb ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hb
        refine mul_le_mul (hω a b hb.1.symm) ?_ (norm_nonneg _) hK
        rw [blockMeanUnits_apply, ite_eq_left ⟨hb.1.symm, hb.2.symm⟩, norm_mul, norm_inv,
          Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hc _ _ hb.1.symm) (by positivity)
    _ = c * K := by
        rw [sum_const, card_filter_fst, nsmul_eq_mul, ← hNadef]
        have h1 : Na * Na⁻¹ = 1 := mul_inv_cancel₀ hNa.ne'
        linear_combination (c * K) * h1

/-- **The block means have weighted row norm at most `K`** if the weight is at most `K` on each
block (the `U(1)` case of `coe_weightedRowNorm_blockMeanUnits_le`, phase ratios of modulus one). -/
theorem coe_weightedRowNorm_blockMean_le {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] [Fintype s] (β : V → B) (φ : V → Circle) (ω : V × s → V × s → ℝ≥0) {K : ℝ}
    (hK : 0 ≤ K) (hω : ∀ a b : V × s, β a.1 = β b.1 → (ω a b : ℝ) ≤ K) :
    (weightedRowNorm ω (blockMean (s := s) β φ) : ℝ) ≤ K :=
  (coe_weightedRowNorm_blockMeanUnits_le β (fun v ↦ Circle.toUnits (φ v)) zero_le_one
    (fun v v' _ ↦ by simp) ω hK hω).trans_eq (one_mul K)

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

open scoped Matrix.Norms.L2Operator in
/-- **The entries of the commutator of a site cutoff with the complex chamber Dirac matrix** live
on the external bonds: if `f` changes by at most `λ` across one unit of torus distance and the
external bond phase at `a` is at most `c`, `|⁅f, 𝒟_z⁆(a, b)| ≤ λ c ‖w(a, a^{(n+1)})‖` there, and
it vanishes elsewhere (the complex form of `norm_lie_diagonal_chamberDirac_apply_le`). -/
theorem norm_lie_diagonal_chamberDiracC_apply_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (f : (Fin (n + 1) → ZMod N) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ x y, torusDist x y ≤ 1 → |f x - f y| ≤ lam) {c : ℝ}
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hc : ‖bondPhaseC p z a.1 (Fin.last (n + 1))‖ ≤ c) :
    ‖⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ (f a.1.1 : ℂ),
        chamberDiracC p γ w ρ M z⁆ a b‖ ≤
      if chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1 then
        lam * c * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖ else 0 := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  rw [lie_diagonal_apply, mul_comm (f a.1.1 : ℂ), ← mul_sub, ← Complex.ofReal_sub]
  by_cases hab : b.1.1 = a.1.1
  · rw [hab, sub_self, Complex.ofReal_zero, mul_zero, norm_zero]
    split_ifs <;> positivity
  have hD : chamberDiracC p γ w ρ M z a b =
      -(if chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1 then
        bondPhaseC p z a.1 (Fin.last (n + 1)) *
          bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) := by
    rw [chamberDiracC_apply, ite_eq_right fun h ↦ hab (by rw [h]), zero_sub,
      sum_eq_single (Fin.last (n + 1))]
    · intro i _ hi
      rw [ite_eq_right]
      intro h
      apply hab
      rw [← h, chamberNeighbor_fst_of_ne p a.1 hi]
    · simp
  rw [hD, norm_mul, norm_neg]
  split_ifs with h
  · have hd : torusDist a.1.1 b.1.1 ≤ 1 := by
      rw [← h]
      exact torusDist_chamberNeighbor_last_le hp a.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖bondPhaseC p z a.1 (Fin.last (n + 1))‖ *
          ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2‖ * |f a.1.1 - f b.1.1|
        ≤ c * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖ * lam :=
          mul_le_mul (mul_le_mul hc (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _) hc0)
            (hf _ _ hd) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **The commutator of a site cutoff with the complex chamber Dirac matrix**: if `f` changes by
at most `λ` across one unit of torus distance and the external bond phases are at most `c`,
`‖⁅f, 𝒟_z⁆‖_w ≤ e^α λ c |s| |w_{n+1}|/2 (|ρ| + 1)` (the complex form of
`coe_weightedRowNorm_lie_diagonal_chamberDirac_le`). -/
theorem coe_weightedRowNorm_lie_diagonal_chamberDiracC_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) {c : ℝ}
    (hc : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ c)
    (f : (Fin (n + 1) → ZMod N) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ x y, torusDist x y ≤ 1 → |f x - f y| ≤ lam) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        ⁅diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (f a.1.1 : ℂ), chamberDiracC p γ w ρ M z⁆ : ℝ) ≤
      Real.exp α * lam * c * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc (0, 1))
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
            (f a.1.1 : ℂ), chamberDiracC p γ w ρ M z⁆ a
              (chamberNeighbor p a.1 (Fin.last (n + 1)), β)‖
        ≤ ∑ β : s, Real.exp α * (lam * c * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖) :=
          sum_le_sum fun β _ ↦ by
            have h := norm_lie_diagonal_chamberDiracC_apply_le hp γ w ρ M z f hlam hf a
              (chamberNeighbor p a.1 (Fin.last (n + 1)), β) (hc a.1)
            rw [ite_eq_left rfl] at h
            exact mul_le_mul (hw β) h (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp α * lam * c *
            (Fintype.card s * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          gcongr
          exact l2_opNorm_bondHopping_le hγ hγγ w ρ _ _
  · intro b _ hb
    refine sum_eq_zero fun β _ ↦ ?_
    have h := norm_lie_diagonal_chamberDiracC_apply_le hp γ w ρ M z f hlam hf a (b, β) (hc a.1)
    rw [ite_eq_right (Ne.symm hb)] at h
    rw [norm_le_zero_iff.1 h, norm_zero, mul_zero]
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **The entries of the commutator of a site cutoff with the chamber Dirac matrix** live on the
external bonds: if `f` changes by at most `λ` across one unit of torus distance,
`|⁅f, 𝒟⁆(a, b)| ≤ λ ‖w(a, a^{(n+1)})‖` there, and it vanishes elsewhere (the `U(1)` case of
`norm_lie_diagonal_chamberDiracC_apply_le`, bond phases of modulus one). -/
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
  have h := norm_lie_diagonal_chamberDiracC_apply_le (c := 1) hp γ w ρ M (fun l ↦ (u l : ℂ)) f
    hlam hf a b (le_of_eq (by rw [bondPhaseC_coe, Circle.norm_coe]))
  rwa [chamberDiracC_coe, mul_one] at h

open scoped Matrix.Norms.L2Operator in
/-- **The commutator of a site cutoff with the chamber Dirac matrix**: if `f` changes by at most
`λ` across one unit of torus distance, `‖⁅f, 𝒟⁆‖_w ≤ e^α λ |s| |w_{n+1}|/2 (|ρ| + 1)` (the `U(1)`
case of `coe_weightedRowNorm_lie_diagonal_chamberDiracC_le`, bond phases of modulus one). -/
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
  have h := coe_weightedRowNorm_lie_diagonal_chamberDiracC_le (c := 1) hp hγ hγγ w ρ M hα
    (fun l ↦ (u l : ℂ)) (fun x ↦ le_of_eq (by rw [bondPhaseC_coe, Circle.norm_coe])) f hlam hf
  rwa [chamberDiracC_coe, mul_one] at h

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

/-- **Two sites of one block are close in every coordinate**: within `ℓ - 1` for blocks of side
`ℓ`. -/
theorem circleDist_lt_of_block_eq {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) {x y : Fin (n + 1) → ZMod N}
    (h : β x = β y) (ν : Fin (n + 1)) : circleDist (x ν - y ν) < ℓ := by
  obtain ⟨k₀, -, hk⟩ := hβ x
  have h1 : x ∈ photonCube p k₀ ℓ := by rw [← hk]; simp
  have h2 : y ∈ photonCube p k₀ ℓ := by rw [← hk]; simp [h]
  obtain ⟨i, -, rfl⟩ := mem_image.1 h1
  obtain ⟨j, -, rfl⟩ := mem_image.1 h2
  have e : ((((i ν : ℕ) : ℤ) - ((j ν : ℕ) : ℤ) : ℤ) : ZMod N) =
      photonCubeSite p k₀ ℓ i ν - photonCubeSite p k₀ ℓ j ν := by
    simp only [photonCubeSite, Pi.add_apply, apply_eq_intCast_of_single hp]
    push_cast
    ring
  refine (natAbs_valMinAbs_le_of_intCast_eq e).trans_lt ?_
  have hi := (i ν).2
  have hj := (j ν).2
  omega

/-- **The blocked chamber operator has sup range `ℓ`**: its nonzero entries join spinors over
sites within `ℓ` in every coordinate, `ℓ ≥ 1` the side of the `L`-blocks (FBM1 §3.3, before
(cutoff-commutator-bound): "the penalty has range at most `L`", in units of `ℓ₁`). -/
theorem circleDist_le_of_blockedChamberDirac_ne_zero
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
      (blockMean (fun v ↦ β v.1) φL) c a e ≠ 0) (ν : Fin (n + 1)) :
    circleDist (a.1.1 ν - e.1.1 ν) ≤ ℓ := by
  rw [blockedChamberDirac, Matrix.add_apply] at h
  by_cases hD : chamberDirac p γ w ρ M u a e = 0
  · rw [hD, zero_add, Matrix.sum_apply] at h
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at hk
    exact (circleDist_lt_of_block_eq hp hβ (eq_of_penaltyPiece_blockMean_ne_zero
      (V := (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) (β := fun v ↦ β v.1)
      (β₁ := fun v ↦ β₁ v.1) (fun v v' h ↦ hnest _ _ h) Γ φ₁ φL k (right_ne_zero_of_mul hk))
      ν).le
  · refine le_trans ?_ hℓ
    have h1 : torusDist a.1.1 e.1.1 ≤ 1 := by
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
    rw [torusDist_eq_sum_circleDist] at h1
    have h2 : (circleDist (a.1.1 ν - e.1.1 ν) : ℝ) ≤ 1 :=
      (single_le_sum (f := fun ν ↦ (circleDist (a.1.1 ν - e.1.1 ν) : ℝ))
        (fun _ _ ↦ by positivity) (mem_univ ν)).trans h1
    exact_mod_cast h2

/-- **The blocked chamber operator has range `(n + 1) ℓ`**: its nonzero entries join spinors
over sites at torus distance at most `(n + 1) ℓ`, `ℓ ≥ 1` the side of the `L`-blocks: the sum over
the coordinates of the sup range `circleDist_le_of_blockedChamberDirac_ne_zero`. -/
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
  rw [torusDist_eq_sum_circleDist]
  calc ∑ ν, (circleDist (a.1.1 ν - e.1.1 ν) : ℝ) ≤ ∑ _ν : Fin (n + 1), (ℓ : ℝ) :=
        sum_le_sum fun ν _ ↦ by
          exact_mod_cast circleDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u hℓ hβ hnest Γ
            φ₁ φL c h ν
    _ = (n + 1) * ℓ := by simp

/-- **The blocked chamber operator has sup range `ℓ`** in the sup-norm torus distance
(`circleDist_le_of_blockedChamberDirac_ne_zero`): FBM1's "the penalty has range at most `L`". -/
theorem torusSupDist_le_of_blockedChamberDirac_ne_zero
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
    ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ :=
  ZMod.torusSupDist_le_iff.2
    (circleDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u hℓ hβ hnest Γ φ₁ φL c h)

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
/-- **The cutoffs are local**: if `h_k(x) ≠ 0` and `4 R ≤ s`, then the sites within sup
distance `R` of `x` lie within `s` of the centre of the cube `k` in every coordinate (FBM1 §3.3:
the cutoff support `< 3M/4` plus the range lies in `W_□⁻`). -/
theorem lt_circleDist_of_cosCubePartition_ne_zero {K sc : ℕ} (hsc : 0 < sc)
    {k : Fin (n + 1) → ZMod K}
    {x y : Fin (n + 1) → ZMod N} (hx : cosCubePartition sc k x ≠ 0) {R : ℕ} (hR : 4 * R ≤ sc)
    (hxy : ZMod.torusSupDist x y ≤ R) (ν : Fin (n + 1)) :
    circleDist (y ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < sc := by
  set z := cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N)
  have h1 := lt_of_cosCubePartition_ne_zero sc hsc k hx ν
  have h2 := circleDist_sub_le (y ν) (x ν) z
  have h3 : (circleDist (y ν - x ν) : ℝ) ≤ R := by
    rw [ZMod.torusSupDist_comm] at hxy
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hxy ν
  have hR' : 4 * (R : ℝ) ≤ sc := by exact_mod_cast hR
  have h2' : (circleDist (y ν - z) : ℝ) ≤ circleDist (y ν - x ν) + circleDist (x ν - z) := by
    exact_mod_cast h2
  have : (circleDist (y ν - z) : ℝ) < sc := by linarith
  exact_mod_cast this

/-- **The sites near the support of a cutoff lie in its enlarged cube**: on the torus of side
`N = s K`, if `h_k(x) ≠ 0`, `4 R ≤ 3 s` and `|x - y|_∞ ≤ R`, then `y` lies over the neighbouring
cubes `□_k^{~1}` (FBM1's `W_□`, the sites within `3s/2` of the centre): the cutoff support
`< 3s/4` plus `R`. -/
theorem mem_cubeSites_of_cosCubePartition_ne_zero {K sc : ℕ} (hNK : sc * K = N) (hsc : 0 < sc)
    {k : Fin (n + 1) → ZMod K} {x y : Fin (n + 1) → ZMod N} (hx : cosCubePartition sc k x ≠ 0)
    {R : ℕ} (hR : 4 * R ≤ 3 * sc) (hxy : ZMod.torusSupDist x y ≤ R) :
    y ∈ cubeSites sc K (cubeNeighbours k) :=
  mem_cubeSites_cubeNeighbours_of_circleDist_lt hNK fun ν ↦ by
    set z := cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N)
    have h1 := lt_of_cosCubePartition_ne_zero sc hsc k hx ν
    have h2 : (circleDist (y ν - z) : ℝ) ≤ circleDist (y ν - x ν) + circleDist (x ν - z) := by
      exact_mod_cast circleDist_sub_le (y ν) (x ν) z
    have h3 : (circleDist (y ν - x ν) : ℝ) ≤ R := by
      rw [ZMod.torusSupDist_comm] at hxy
      exact_mod_cast ZMod.torusSupDist_le_iff.1 hxy ν
    have hR' : 4 * (R : ℝ) ≤ 3 * sc := by exact_mod_cast hR
    have : ((2 * circleDist (y ν - z) : ℕ) : ℝ) < ((3 * sc : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

/-- A unit step has sup length at most `1`. -/
theorem torusSupDist_sub_single_le (x : Fin (n + 1) → ZMod N) (μ : Fin (n + 1)) :
    ZMod.torusSupDist x (x - Pi.single μ 1) ≤ 1 := by
  rw [ZMod.torusSupDist_comm]
  refine ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_
  have h := circleDist_sub_single_sub_le x x μ ν
  rw [sub_self] at h
  simp only [circleDist, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add] at h
  exact h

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
  simp

end Walk

end AffineSignedPerm
