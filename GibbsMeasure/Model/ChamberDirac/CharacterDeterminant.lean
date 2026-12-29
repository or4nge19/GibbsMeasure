/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantExpansion
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter
public import GibbsMeasure.Model.ChamberDirac.CentredTransport
public import GibbsMeasure.Model.ChamberDirac.ZeroRowBounds
public import GibbsMeasure.Model.ChamberDirac.CharacterRowBounds
public import GibbsMeasure.Model.ChamberDirac.ZeroRowPrinted

/-!
# The local determinant terms at a boundary character

QED3 runs FBM1's chamber analysis on the torus with any unitary character
`f(c + R e_μ, g) = -e^{iθ_μ} f(c, g)` (`QED3/QED3.tex` 31a47c5 l.6428–6431). On the torus the
character is the flat seam connection `A_χ = seam α` (`CubicalCochain.seam`, real `α`,
`χ_ν = e^{i q α {ν}}`, `α {ν} = (θ_ν + π) / q`): the twisted operator at `A` is the carrier's
operator at `A + A_χ` (`chamberDiracC_expLinkC_add_seam_mulVec`). At fixed character FBM1's
terms are `Ẽ_θ(X, A) = Ẽ(X, A + A_χ)`. FBM1's symmetrisation at fixed character
(eq:local-determinant-definition l.8268–8271) with its quotient (eq:local-determinant-quotient
l.8291–8292, proof l.8380–8398) needs `δZ_θ` even in `A`, which is FALSE at a general unitary
character (Codex rs97, confirmed by RV9/RV9b, Divergences QED3-CHAR-EVENNESS: exact certificates
at `χ = (-i, 1, 1)` on one site and at `θ = (π/2, π, π)` on admissible tori; not formalized here).
This file states the CORRECTED theorem on the carrier's cornered convention: the carrier's
total-connection `symmetrizedTerm` (one object) at `A + A_χ`, normalized at `A_χ`,
`δZ(A + A_χ) / δZ(A_χ) = exp (∑_X (E^d(X, A + A_χ) - E^d(X, A_χ)))`. It is the source's quotient
only after the centred-block and averaging correspondence (DEF-W111-CHAR (a)). At level zero the
objects are transported (`ChamberDirac/CentredTransport`: FBM1's centred `F₀`, cutoffs, charts,
propagators and `Ẽ₀` are the carrier's conjugated by `x ↦ x + ⌊M/2⌋`); the restatement of this
result on the centred objects at every level is
`AffineSignedPerm.exists_chargeCeiling_centred_expansion_add_seam_forall_level`
(`ChamberDirac/CentredDepth`).

## Main results

* `two_mul_half_add_five_mul_add_one_le`: QED3's torus size (l.7208–7209, `ℓ / (L M)` odd and at
  least `13`) gives `2 (⌊M / 2⌋ + 5 M + 1) ≤ ℓ` for `M ≥ 2`;
  `IsLocallyGaugeBounded.add_seam_of_thirteen_le`: hence `A ∈ G̃_k ⇒ A + A_χ ∈ G̃_k`.
* `blockIndex_add_half_pow_eq_iff`: one translation by `(L^J - 1) / 2` carries FBM1's centred
  blocks of every side `L^j`, `j ≤ J`, to the carrier's cornered blocks (DEF-W111-CHAR (a), the
  block geometry only).
* `div_eq_exp_sum_sub_of_div_eq_exp`: two quotients over one denominator give the quotient of the
  numerators.
* `exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`: **reduction of FBM1
  Proposition 6.1 at every level and every boundary character, assembled, with the corrected
  quotient** on the cornered convention (one tuple `(γd, a', ē₀)` for all characters, `γd`, `a'`
  FBM1's printed `γ`, `a'` at exported constants of eq:zero-blocked-holder and
  eq:level-zero-kernel, witnessing eq:zero-row-bounds, threshold `M ≥ M_F` of eq:constants-M).
* `symmetrizedTerm_comp_add`, `expLinkC_add_seam_add_seam`, `coarseTransportMap_seam_eq_zero`,
  `symmetrizedTerm_localDeterminantZero_add_seam`, `symmetrizedTerm_localDeterminantC_add_seam`:
  at a real character (`χ_ν = ±1`) FBM1's fixed-character `E^d_θ(X, A)` (the average of
  `B ↦ Ẽ(X, B + A_χ)` over `A ↦ -A`, `A ↦ Ā`) is the carrier's `symmetrizedTerm Ẽ (A + A_χ)`:
  the printed form, restricted to real characters (a correction after a counterexample, WEAKER
  than the printed arbitrary-character extension).
* `expLinkC_seam`, `levelZeroDiracAt_seam_connection`, `blockedChamberDiracC_seam_connection`:
  the cornered operators of FBM1 Propositions 6.1–6.2 at the seam connection `A_χ` are the
  zero-field operators of `IsZeroRowConstant` at `t = 0` and the character `q • α` (the
  identification of the zero-row conjunct at every unitary character).
* `exists_seam_linkEquiv_add_eq_add_gradient`,
  `symmetrizedTerm_localDeterminantZero_add_seam_translate`,
  `symmetrizedTerm_localDeterminantC_add_seam_translate`: moving the seam is a real step gauge,
  and `E^d₀`, `E^d_{k₀}` do not see where the seam is put.

Proved downstream (DEF-W111-CHAR (a)): the restatement on FBM1's centred objects
(`ChamberDirac/CentredTransport`, `ChamberDirac/CentredCharacter`, `ChamberDirac/CentredDepth`)
and FBM1 Proposition 6.2 at the character
(`exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level` in
`ChamberDirac/CharacterSmallFieldGain`; on the centred objects
`exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level` in
`ChamberDirac/CentredSmallFieldGain`).

Home (later): `two_mul_half_add_five_mul_add_one_le`,
`IsLocallyGaugeBounded.add_seam_of_thirteen_le` next to `IsLocallyGaugeBounded.add_seam`
(`ChamberDirac/BoundaryCharacter`); `symmetrizedTerm_comp_add`,
`div_eq_exp_sum_sub_of_div_eq_exp` in `ChamberDirac/SymmetrizedDeterminant`;
`blockIndex_add_half_pow_eq_iff` next to `blockIndex` (`LatticeGauge/Block`);
`expLinkC_add_seam_add_seam` next to `expLinkC` (`ChamberDirac/ConnectionMap`);
`coarseTransportMap_seam_eq_zero` next to `coarseTransportMap` (`ChamberDirac/CoarseTransport`);
`exists_seam_linkEquiv_add_eq_add_gradient` next to `seam_torusCast_eq_gradient`
(`ChamberDirac/BoundaryCharacter`); `symmetrizedTerm_localDeterminantZero_add_seam_translate` in
`ChamberDirac/LevelZeroGauge`; `symmetrizedTerm_localDeterminantC_add_seam_translate` in
`ChamberDirac/LocalDeterminantDomain`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod Complex SimpleGraph AbelianGauge.Extraction
open scoped Kronecker

namespace LatticeGauge.Abelian

/-- **QED3's torus size keeps the enlarged cubes from wrapping**: if `L M ∣ ℓ` and
`ℓ / (L M) ≥ 13` (QED3.tex 31a47c5 l.7208–7209: `ℓ / (L M)` odd and at least `13`) and `M ≥ 2`,
then `2 (⌊M / 2⌋ + 5 M + 1) ≤ ℓ`, the condition of `IsLocallyGaugeBounded.add_seam` at the radius
`5 M` of the `11 M` enlargements. -/
theorem two_mul_half_add_five_mul_add_one_le {L M ℓ : ℕ} (hM : 2 ≤ M) (hdvd : L * M ∣ ℓ)
    (h13 : 13 ≤ ℓ / (L * M)) :
    2 * (((M / 2 : ℕ) : ℝ) + ((5 * M : ℕ) : ℝ) + 1) ≤ (ℓ : ℝ) := by
  obtain ⟨t, rfl⟩ := hdvd
  have hLM : 0 < L * M := by
    rcases Nat.eq_zero_or_pos (L * M) with h | h
    · rw [h, Nat.div_zero] at h13
      omega
    · exact h
  rw [Nat.mul_div_cancel_left t hLM] at h13
  have hL : 1 ≤ L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLM
  have h1 : 13 * M ≤ L * M * t := by
    calc 13 * M ≤ t * M := Nat.mul_le_mul_right M h13
      _ = 1 * (M * t) := by ring
      _ ≤ L * (M * t) := Nat.mul_le_mul_right _ hL
      _ = L * M * t := by ring
  have h2 : 2 * (M / 2 + 5 * M + 1) ≤ L * M * t := by omega
  exact_mod_cast h2

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The character stays in `G̃_k` at QED3's torus size** (QED3.tex 31a47c5 l.7208–7209): if
`L M ∣ ℓ`, `ℓ / (L M) ≥ 13` and `M ≥ 2`, then `A ∈ G̃` implies `A + A_χ ∈ G̃` for every real seam
connection `A_χ = seam α` (`IsLocallyGaugeBounded.add_seam`,
`two_mul_half_add_five_mul_add_one_le`). -/
theorem IsLocallyGaugeBounded.add_seam_of_thirteen_le {n L ℓ M : ℕ} [NeZero n] [NeZero ℓ]
    {t : ℝ} {B : LatticeLink (ι → ZMod (n * ℓ)) ι → ℂ}
    (h : IsLocallyGaugeBounded n ℓ M ((5 * M : ℕ) : ℝ) t B) (hM : 2 ≤ M) (hdvd : L * M ∣ ℓ)
    (h13 : 13 ≤ ℓ / (L * M)) (α : Set.powersetCard ι 1 → ℝ) :
    IsLocallyGaugeBounded n ℓ M ((5 * M : ℕ) : ℝ) t (B + fun l ↦
      ((seam (n := fun _ ↦ n * ℓ) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) :=
  h.add_seam (two_mul_half_add_five_mul_add_one_le hM hdvd h13) α

end LatticeGauge.Abelian

namespace LatticeGauge

/-! ### FBM1's centred blocks -/

/-- **One translation carries the centred blocks of every side to the carrier's blocks**: for odd
`L` and `j ≤ J`, a site `x` lies in FBM1's centred block of side `L^j` around `L^j z`
(`|x - L^j z|_∞ ≤ (L^j - 1) / 2`; QED3.tex 31a47c5 l.6884–6887: `Δ_z = {c : |c - z|_∞ < 1/2}` and
`E_{z'} = {c : |c - z'|_∞ < L/2}`, and the `M`-cubes `{c : |c - z_□|_∞ < M/2}` of l.7210–7211, in
units of the finest lattice) iff its translate by `(L^J - 1) / 2` in every direction lies in the
cornered block `z + (L^{J-j} - 1) / 2` of side `L^j` (`blockIndex`). The same translation serves
every side `L^j`, `j ≤ J`. -/
theorem blockIndex_add_half_pow_eq_iff {ι : Type*} {L : ℕ} (hL : Odd L) {j J : ℕ} (hj : j ≤ J)
    (x z : ι → ℤ) :
    blockIndex (L ^ j) (x + fun _ ↦ (((L ^ J - 1) / 2 : ℕ) : ℤ)) =
        z + (fun _ ↦ (((L ^ (J - j) - 1) / 2 : ℕ) : ℤ)) ↔
      ∀ μ, |x μ - ((L ^ j : ℕ) : ℤ) * z μ| ≤ (((L ^ j - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨h, hh⟩ := hL.pow (n := j)
  obtain ⟨m, hm⟩ := hL.pow (n := J - j)
  have hJ : L ^ J = L ^ j * L ^ (J - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have key : L ^ J = 2 * (h + L ^ j * m) + 1 := by
    rw [hJ, hm, hh]
    ring
  have ht : (L ^ J - 1) / 2 = h + L ^ j * m := by omega
  have hhalf : (L ^ j - 1) / 2 = h := by omega
  have hm' : (L ^ (J - j) - 1) / 2 = m := by omega
  rw [ht, hhalf, hm', funext_iff]
  refine forall_congr' fun μ ↦ ?_
  simp only [blockIndex, Pi.add_apply]
  have hB : ((L ^ j : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hh
  have hB0 : (0 : ℤ) < ((L ^ j : ℕ) : ℤ) := by rw [hB]; positivity
  rw [show x μ + (((h + L ^ j * m : ℕ)) : ℤ) = (x μ + h) + (m : ℤ) * ((L ^ j : ℕ) : ℤ) by
      push_cast; ring, Int.add_mul_ediv_right _ _ hB0.ne', add_left_inj, abs_le]
  constructor
  · intro hq
    have h1 := Int.ediv_mul_le (x μ + h) hB0.ne'
    have h2 := Int.lt_ediv_add_one_mul_self (x μ + h) hB0
    rw [hq] at h1 h2
    constructor <;> linarith
  · intro hab
    exact ((Int.ediv_emod_unique hB0).2 ⟨(by ring : (x μ + h - ((L ^ j : ℕ) : ℤ) * z μ) +
      ((L ^ j : ℕ) : ℤ) * z μ = x μ + h), by linarith [hab.1], by linarith [hab.2]⟩).1

end LatticeGauge

namespace AffineSignedPerm

/-! ### Real characters -/

/-- **Two quotients over one denominator**: if `a / c = exp (∑ (f - h))` and
`b / c = exp (∑ (g - h))`, then `a / b = exp (∑ (f - g))` (the first forces `c ≠ 0`). -/
theorem div_eq_exp_sum_sub_of_div_eq_exp {ι : Type*} (s : Finset ι) {a b c : ℂ}
    {f g h : ι → ℂ} (ha : a / c = Complex.exp (∑ Z ∈ s, (f Z - h Z)))
    (hb : b / c = Complex.exp (∑ Z ∈ s, (g Z - h Z))) :
    a / b = Complex.exp (∑ Z ∈ s, (f Z - g Z)) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [div_zero] at ha
    exact Complex.exp_ne_zero _ ha.symm
  rw [div_eq_iff hc] at ha hb
  rw [ha, hb, mul_div_mul_right _ _ hc, ← Complex.exp_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun Z _ ↦ by ring

/-- **The symmetrisation at a fixed real background**: if `S` is real (`S̄ = S`) and `Ẽ` does not
see `2 S` (`Ẽ(C + S + S) = Ẽ(C)`), then the average of `B ↦ Ẽ(B + S)` over `A ↦ -A`, `A ↦ Ā`
(FBM1's `E^d` at fixed `S`) is the symmetrisation of `Ẽ` at `A + S`. -/
theorem symmetrizedTerm_comp_add {E : Type*} {e : (E → ℂ) → ℂ} {S : E → ℂ} (hS : star S = S)
    (he : ∀ C, e (C + S + S) = e C) (A : E → ℂ) :
    symmetrizedTerm (fun B ↦ e (B + S)) A = symmetrizedTerm e (A + S) := by
  have h₂ : e (-A + S) = e (-(A + S)) := by
    rw [← he (-(A + S))]
    congr 1
    abel
  have h₄ : e (-star A + S) = e (-(star A + S)) := by
    rw [← he (-(star A + S))]
    congr 1
    abel
  change fourTermMean (e (A + S)) (e (-A + S)) (e (star A + S)) (e (-star A + S)) =
    fourTermMean (e (A + S)) (e (-(A + S))) (e (star (A + S))) (e (-star (A + S)))
  rw [h₂, h₄, star_add, hS]

variable {n K : ℕ}

/-- **A real character is invisible to the link field of `2 A_χ`**: if `e^{2 i q α I} = 1` for
every direction `I` (`χ = ±1`), then `e^{i q (C + A_χ + A_χ)} = e^{i q C}`. -/
theorem expLinkC_add_seam_add_seam (q : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hχ : ∀ I, Complex.exp (Complex.I * q * α I) ^ 2 = 1)
    (C : CubicalCell (Fin (n + 1) → ZMod K) (Fin (n + 1)) 1 → ℂ) :
    expLinkC q (C + (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) +
      fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) = expLinkC q C := by
  funext b
  simp only [expLinkC, Pi.add_apply, seam_apply]
  split_ifs
  · rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add, mul_assoc, ← sq, hχ, mul_one]
  · simp

/-- **The coarse transports do not see the character** (FBM1's `U_A(z', z) = e^{i q τ A(z', z)}`,
`coarseTransportMap`, on the torus `(ℤ/L^k L N')^(n+1)`): both ends of the contour of a coarse site
`z`, the centres of its block of side `L^k` and of its block of side `L^{k+1}`, lie in
`[0, L^k L N')^(n+1)`, where the potential of the seam connection vanishes
(`seam_torusCast_eq_gradient`); so `τ (A + A_χ) = τ A`. -/
theorem coarseTransportMap_seam_eq_zero {L N' : ℕ} [NeZero L] [NeZero N'] (k : ℕ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')
      (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)) = 0 := by
  funext z
  have hΩ0 : ∀ y : Fin (n + 1) → ℤ, (∀ μ, 0 ≤ y μ) →
      (∀ μ, y μ < ((L ^ k * (L * N') : ℕ) : ℤ)) →
      (∑ μ, α (Set.powersetCard.ofSingleton μ) *
        ((y μ / ((L ^ k * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) = 0 := fun y h0 h1 ↦
    Finset.sum_eq_zero fun μ _ ↦ by
      rw [Int.ediv_eq_zero_of_lt (h0 μ) (h1 μ), Int.cast_zero, mul_zero]
  have hg : (fun l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1)) ↦
      seam (n := fun _ ↦ L ^ k * (L * N')) α
        (linkEquiv (torusCast (L ^ k * (L * N')) l.site, l.dir))) =
      gradient (Pi.single · 1) (fun y ↦ ∑ μ, α (Set.powersetCard.ofSingleton μ) *
        ((y μ / ((L ^ k * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) :=
    funext (seam_torusCast_eq_gradient α)
  have hsum : ∀ (x m : Fin (n + 1) → ℤ),
      x + ∑ ν, m ν • (Pi.single ν 1 : Fin (n + 1) → ℤ) = x + m := fun x m ↦ by
    congr 1
    funext μ
    simp [Finset.sum_apply, Pi.single_apply]
  have hv : ∀ μ, (z μ).val < L * N' := fun μ ↦ (z μ).val_lt
  have h2 : ∀ j, L ^ j / 2 < L ^ j := fun j ↦ Nat.div_lt_self (pow_pos (NeZero.pos L) j) one_lt_two
  have h0c : ∀ μ, 0 ≤ blockCenter (L ^ k) (torusLift z) μ := fun μ ↦ by
    simp only [blockCenter, torusLift_apply]
    positivity
  have h1c : ∀ μ, blockCenter (L ^ k) (torusLift z) μ < ((L ^ k * (L * N') : ℕ) : ℤ) :=
    fun μ ↦ by
      have h1 : L ^ k * ((z μ).val + 1) ≤ L ^ k * (L * N') := Nat.mul_le_mul_left _ (hv μ)
      have h3 := h2 k
      rw [mul_add, mul_one] at h1
      have : L ^ k * (z μ).val + L ^ k / 2 < L ^ k * (L * N') := by omega
      simp only [blockCenter, torusLift_apply]
      exact_mod_cast this
  have h0c' : ∀ μ, 0 ≤ blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z)) μ := fun μ ↦ by
    simp only [blockCenter, blockIndex, torusLift_apply]
    have : (0 : ℤ) ≤ ((z μ).val : ℤ) / (L : ℤ) := Int.ediv_nonneg (by positivity) (by positivity)
    positivity
  have h1c' : ∀ μ, blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z)) μ <
      ((L ^ k * (L * N') : ℕ) : ℤ) := fun μ ↦ by
    have hq : (z μ).val / L < N' :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos L)).2 (lt_of_lt_of_eq (hv μ) (Nat.mul_comm L N'))
    have h1 : L ^ (k + 1) * ((z μ).val / L + 1) ≤ L ^ (k + 1) * N' := Nat.mul_le_mul_left _ hq
    have h3 := h2 (k + 1)
    have hK : L ^ (k + 1) * N' = L ^ k * (L * N') := by rw [pow_succ, mul_assoc]
    rw [mul_add, mul_one, hK] at h1
    have : L ^ (k + 1) * ((z μ).val / L) + L ^ (k + 1) / 2 < L ^ k * (L * N') := by omega
    simp only [blockCenter, blockIndex, torusLift_apply]
    exact_mod_cast this
  rw [coarseTransportMap_apply, Pi.zero_apply,
    show latticeLinkField (fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)) =
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α (linkEquiv (l.site, l.dir)) : ℝ) : ℂ)
      from rfl, LinearMap.complexExtend_ofReal, Complex.ofReal_eq_zero, contourSumₗ_comp]
  rw [hg, contourSumₗ_gradient, hsum, add_sub_cancel, hΩ0 _ h0c h1c, hΩ0 _ h0c' h1c',
    sub_zero]

/-! ### The cornered operators of FBM1 Propositions 6.1–6.2 at the seam connection -/

section SeamConnection

/-- **The link field of the seam connection is the seam link field**: `e^{i q A_χ}` with
`A_χ = seam α` is `e^{i seam (q α)}`, the flat link field of the character `χ_μ = e^{i q α_μ}`. -/
theorem expLinkC_seam [NeZero K] (q : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    expLinkC q (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) =
      fun b ↦ (Circle.exp (seam (n := fun _ ↦ K) (q • α) b) : ℂ) := by
  funext b
  rw [expLinkC, _root_.map_smul, Pi.smul_apply, smul_eq_mul, Circle.coe_exp]
  push_cast
  ring_nf

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype s] in
/-- **The cornered level-zero operator at the seam connection is the zero-field operator of
`IsZeroRowConstant` at `t = 0`** (QED3.tex 31a47c5 eq:blocked-zero-operator l.6903–6908 at
`k = 0`, the characters of l.6427–6430): `F_y(A) = levelZeroDiracAt …` on the carrier's cornered
`L`-blocks `torusCoarse L N' ∘ torusCoarse (L^0) (L N')` with the phases `e^{i q τ₁ A}` — the
operator of the level-zero propagator `levelZeroPolymerKernel` and, by the definition of
`levelZeroDiracAt`, the `F₀(A) + i y γ₅` of the cornered FBM1 Propositions 6.1–6.2
(`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`) — is at the seam
connection `A = A_χ` of the character `χ_μ = e^{i q α_μ}` the operator of `IsZeroRowConstant` at
`t = fun _ ↦ 0` and the character `q • α`: the link field is the seam link field
(`expLinkC_seam`) and the phases are one, since the nested contours of the cornered blocks do not
cross the seam (`nestedPhaseMap_seam_eq_zero`). At `α = 0` this is the zero connection. -/
theorem levelZeroDiracAt_seam_connection (L N' : ℕ) [NeZero L] [NeZero N'] (M q : ℝ)
    (Γ : Matrix s s ℂ) (bL y : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    levelZeroDiracAt (torusCast (L ^ 0 * (L * N'))) γ w ρ M
        (expLinkC q fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) Γ
        (blockMeanUnits
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) bL y =
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M
          (fun b ↦ (Circle.exp (seam (n := fun _ ↦ L ^ 0 * (L * N')) (q • α)
            ⟨b.site + fun _ ↦ (((0 + L ^ 0 * 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))),
              b.dirs⟩) : ℂ)) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
                (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) +
              fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * I) • (1 ⊗ₖ Γ) := by
  have hdvd : L ^ 1 ∣ L ^ 0 * (L * N') := by
    rw [pow_one, pow_zero, one_mul]
    exact dvd_mul_right L N'
  rw [levelZeroDiracAt, expLinkC_seam, expPhaseC_eq_one_of_eq_zero q
    (nestedPhaseMap_seam_eq_zero (K := L ^ 0 * (L * N')) (k := 1) (NeZero.pos L) hdvd α)]
  simp only [mul_zero, add_zero, Nat.cast_zero, Int.cast_zero, ← Pi.zero_def]

/-- **The cornered blocked operator at the seam connection is the zero-field operator of
`IsZeroRowConstant` at `t = 0`** (QED3.tex 31a47c5 eq:blocked-zero-operator l.6903–6908,
`k ≥ 1`, the characters of l.6427–6430): at every depth `k` and penalty coefficients `c`, the
blocked operator of the link field `e^{i q A}` with the carrier's cornered block maps `𝒬(A)`,
`𝒬♯(A)` (blocks `torusCoarse (L^k) (L N')`, phases `e^{i q τ_k A}`) and coarse mean `P_L(A)`
(blocks `torusCoarse L N'`, transports `e^{i q τ A}`) — the explicit `F_∞(A)` (`c` constant) of the
cornered FBM1 Propositions 6.1–6.2 and, at `c = blockPenaltyCoeffs ℓ₁⁻¹ b_k b_L y`, the operator of
the propagator `blockedPropagatorAtC` in `localDeterminantC` — is at the seam connection
`A = A_χ` the operator `F` of `IsZeroRowConstant` at `t = fun _ ↦ 0` and the character `q • α`:
the link field is the seam link field (`expLinkC_seam`), the phases and the transports are one
(`nestedPhaseMap_seam_eq_zero`, `coarseTransportMap_seam_eq_zero`). At `α = 0` this is the zero
connection. -/
theorem blockedChamberDiracC_seam_connection (L N' k : ℕ) [NeZero L] [NeZero N'] (M q : ℝ)
    (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    let Aχ : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ :=
      fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * N')) α b : ℝ) : ℂ)
    let β₁ : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) →
        Fin (n + 1) → ZMod (L * N') := fun v ↦ torusCoarse (L ^ k) (L * N')
      (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))))
    blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M (expLinkC q Aχ) (1 ⊗ₖ Γ)
        (blockLiftUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) Aχ) *
          blockAverageUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) Aχ))
        (blockLiftUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) Aχ) *
          blockMeanUnits (torusCoarse L N')
            (expPhaseC q (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) Aχ) *
          blockAverageUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) Aχ)) c =
      blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M
        (fun b ↦ (Circle.exp (seam (n := fun _ ↦ L ^ k * (L * N')) (q • α)
          ⟨b.site + fun _ ↦ (((0 + L ^ k * 0 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))), b.dirs⟩) : ℂ))
        (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) β₁ 1 * blockAverageUnits β₁ 1)
        (blockLiftUnits (s := s) β₁ 1 * blockMeanUnits (fun z : Fin (n + 1) → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
          blockAverageUnits β₁ 1) c := by
  intro Aχ β₁
  have hdvd : L ^ k ∣ L ^ k * (L * N') := dvd_mul_right _ _
  have hτ := expPhaseC_eq_one_of_eq_zero q
    (nestedPhaseMap_seam_eq_zero (K := L ^ k * (L * N')) (k := k) (NeZero.pos L) hdvd α)
  have hP := expPhaseC_eq_one_of_eq_zero q (coarseTransportMap_seam_eq_zero (L := L) (N' := N') k α)
  simp only [Aχ, β₁, hτ, hP, expLinkC_seam, mul_zero, add_zero, Nat.cast_zero, Int.cast_zero,
    ← Pi.zero_def]

end SeamConnection

/-! ### FBM1 Proposition 6.1 at a boundary character -/

section AllLevels

variable (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 6.1 at every level and every boundary character, assembled, with
the corrected quotient, on the carrier's cornered convention** (QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8280–8296 at the characters of l.6428–6431, FBM1's data; NOT
the source statement: the carrier's cornered blocks, `M`-cubes and phases in place of FBM1's
centred ones (the centred statement:
`exists_chargeCeiling_centred_expansion_add_seam_forall_level`), and a CORRECTED theorem after a
counterexample, in which at a non-real character the local term `E^d`, its parity variable and the
quotient change together, see below). For every real `α`
(the character `χ_ν = e^{i e α {ν}}`, `α {ν} = (θ_ν + π) / e`) and the seam connection
`A_χ = seam α`, at QED3's torus size (l.7208–7209: `L M ∣ ℓ` and `ℓ / (L M)` odd and at least `13`,
with `ℓ = L N'` unit sites, `M = sc` at level zero and `M = sc / L^{k₀}` at depth `k₀`), for every
Hölder exponent `0 < α_h < 1` there are one rate `γd > 0` and one constant `a' ≥ 0` that satisfy
FBM1's eq:zero-row-bounds (l.7146–7161, `N_γ` at the rate `γd` in the Euclidean spinor norm of
l.7783, both bounds, at level zero and at every depth, `y ∈ ℝ` and `y = ∞`, at `k = 0` also in
`N_γ^ker` of l.7158–7161 of the kernel `48 F⁻¹` of the chamber measure, l.6450–6452,
over every translate `t` of the blocks and at every unitary character
(l.6427–6430, l.6956), FBM1's centred blocks `t j = ⌊L^j/2⌋` among them: `IsZeroRowConstant`,
`exists_isZeroRowConstant`; at `t = 0` and the character `e • α` its zero-field operators are this
statement's operators at `A = 0` (the total connection `A_χ`), the explicit ones and the
propagators': `levelZeroDiracAt_seam_connection`, `blockedChamberDiracC_seam_connection`), and
`γd`, `a'` are FBM1's PRINTED `γ = ½ min(γ_5', a_z)`, `a' = max(C_5, C_00) ∑_{n ∈ ℤ³} e^{-γ|n|_∞}`
(l.7150–7154) at exported constants `γ_5' > 0, C_5 ≥ 1` of eq:zero-blocked-holder and
`a_z > 0, C_00 ≥ 1` of eq:level-zero-kernel at every translate (`IsZeroBlockedHolderConstant`,
`IsLevelZeroKernelConstant`; l.7150 enlarges `C_5`, `C_00`): for SOME such constants, not for every
admissible quadruple (that needs the carrier's Hölder-chain constant below the printed `a'`,
Divergences DEF-W111-SCALE (13)), and for every
`κ ≥ 0`, `κ_w ≥ κ + 2` a charge ceiling `ē₀` such that, for every `M` with
`M ≥ M_F(a', C_V, κ_w)` (`fermionThreshold`, l.20907–20910, with FBM1's printed
`C_V = 2 e (42 + 6 b)` at `b = 1`, l.7167; FBM1's `κ' = κ_w + κ₀ ≥ κ_w`, so FBM1's
`M ≥ M_F(a', C_V, κ')` of eq:constants-M implies it) and for `A ∈ G̃_k`, every conjunct of
`exists_chargeCeiling_localDeterminantExpansion_forall_level` holds at the total connection
`T = A + A_χ` (absolute convergence, the first identity `δZ(T) = e^{c n + ∑_X Ẽ(X, T)}`, the bounds
and analyticity of `Ẽ_θ(X, A) = Ẽ(X, T)` and of `E^d(X, T)`, the propagator bounds; locality, parity
and reality in the total connection, gauge invariance and step covariance of the functions
`E^d(X, ·)`), and the quotient holds in the corrected form normalized at `A_χ` (Codex rs97 (4.7)):
`δZ(A + A_χ) / δZ(A_χ) = exp (∑_X (E^d(X, A + A_χ) - E^d(X, A_χ)))`. The printed fixed-character
quotient (`E^d_θ` the average of `Ẽ_θ` over `A ↦ -A`, `A ↦ Ā` at the fixed character, normalized
at `0`) is false at a general unitary character (Codex rs97, RV9; Divergences QED3-CHAR-EVENNESS).
The local terms differ as well (RV21 F2): `E^d_θ(X, A)` is even in `A` by its definition
(l.8294–8295, true), while `E^d(X, A + A_χ)` is even in the total connection `A + A_χ`, which
relates `(χ, A)` to `(χ⁻¹, -A)`; the two agree at the real characters
(`symmetrizedTerm_localDeterminantZero_add_seam`, `symmetrizedTerm_localDeterminantC_add_seam`).
At the real characters this is the source's quotient only after the
centred-block and averaging correspondence (DEF-W111-CHAR (a): the restatement on the centred
objects at every level is `exists_chargeCeiling_centred_expansion_add_seam_forall_level`). Proof:
`G̃_k` contains `0` (`smul` by `0`) and, at this torus size, is stable under `+ A_χ`
(`IsLocallyGaugeBounded.add_seam_of_thirteen_le`); the periodic statement at `A + A_χ` and at `A_χ`,
and `div_eq_exp_sum_sub_of_div_eq_exp`; the printed `a'` is at least the periodic statement's
constant and `M₀ / (108 π C_V)` for its threshold constant `M₀`
(`mul_exp_le_of_fermionThreshold_le`), and the printed `γ` at most its rate
(`exists_printed_isZeroRowConstant_le`: `γ_5'` lowered to `2 γd`, `C_5` enlarged). The parity of
`ℓ / (L M)` is not
used. -/
theorem exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level (hρ : 0 < ρ) (hρ1 : ρ
    ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γ₅ > 0, ∃ C₅ ≥ 1, ∃ az > 0, ∃ C₀₀ ≥ 1, (∀ t : ℕ → ℕ,
      IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t ∧ IsLevelZeroKernelConstant ρ L az C₀₀ t) ∧
      ∃ γd : ℝ, γd = min γ₅ az / 2 ∧
      ∃ a' : ℝ, a' = max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(γd * ‖n‖)) ∧ 0 < γd ∧ 0 ≤ a' ∧
      (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * κw) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ (sc : ℝ) →
        L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
          (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let Aχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
        let T : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ := A + Aχ
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantZero (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B))
            (1 ⊗ₖ fromBlocks 0 1 1 0)
            (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)
              (fun k ↦ cubeNeighbours k) Z)
        let δZ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
          (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)).det
        let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
        (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
            ((chamberDiracC (torusCast (L ^ 0 * (L * N')))
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (expLinkC e T) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)) *
            levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e T)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)
              (fun k ↦ cubeNeighbours k) Z y).trace) (Set.Ioi 1) ∧
          IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
              ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
              ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
                (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
            levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e T)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)
              (fun k ↦ cubeNeighbours k) Z y).trace) MeasureTheory.volume 0 1) ∧
        δZ T = Complex.exp (∑ Z ∈ Pk, Et Z T) ∧
        δZ T / δZ Aχ =
          Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) T - symmetrizedTerm (Et Z) Aχ)) ∧
        (∀ X : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
          ‖Et X T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          ‖symmetrizedTerm (Et X) T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          AnalyticAt ℂ (Et X) T ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) T ∧
          (γw ≤ γd → ∀ (y : ℝ)
            (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
            ∑ j : Fin 2 ⊕ Fin 2, ‖levelZeroPolymerKernel
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
                (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
                (L : ℝ)⁻¹ sc (expLinkC e T)
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)
                (fun k ↦ cubeNeighbours k) X y v (v', j)‖ ≤
              32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
              Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
                κw * AbelianGauge.Polymer.size K X))) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
          Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
            starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
            torusCast (L ^ 0 * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
          symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z)
            (pullback ((blockSymm sc r t).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 B) =
            symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc →
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        L * (sc / L ^ k₀) ∣ L * N' → Odd ((L * N') / (L * (sc / L ^ k₀))) →
        13 ≤ (L * N') / (L * (sc / L ^ k₀)) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
          (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let Aχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
        let T : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ := A + Aχ
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) Z B
        let δZ : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
          coarseDetC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
              Fin 4 → ℝ) i) (torusCoarse (L ^ k₀) (L * N')) (fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift B
        let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
        (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn
          (localDeterminantIntegrandC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) T))
            (fun k ↦ cubeNeighbours k) Z T) (Set.Ioi 0)) ∧
        IsUnit (blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e T) (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T))
            (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T) *
                blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) T) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T))
            (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))).det ∧
        δZ T = Complex.exp (((4 * ((1 - ((L : ℝ) ^ 3)⁻¹) * Real.log (blockPenaltyCoeff L k₀) +
            ((L : ℝ) ^ 3)⁻¹ * Real.log (blockPenaltyCoeff L k₀ + (L : ℝ)⁻¹)) *
              ((L * N' : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) + ∑ Z ∈ Pk, Et Z T) ∧
        δZ T / δZ Aχ =
          Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) T - symmetrizedTerm (Et Z) Aχ)) ∧
        (∀ X : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
          ‖Et X T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          ‖symmetrizedTerm (Et X) T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          AnalyticAt ℂ (Et X) T ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) T ∧
          (γw ≤ γd → ∀ (y : ℝ)
            (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (z' : Fin 3 → ZMod (L * N')),
            ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
                (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                  (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
              ‖blockedPropagatorAtC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
                (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
                (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift
                (blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) T))
                (fun k ↦ cubeNeighbours k) X T y x x'‖ ≤
              32 * a' * Real.exp (27 * κw) *
              Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
                κw * AbelianGauge.Polymer.size K X))) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
          Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
            starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ)
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
            torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
          symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z)
            (pullback ((blockSymm sc r t).toLatticeIsometry
                (torusCast_single (L ^ k₀ * (L * N')))).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 B) =
            symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B) := by
  obtain ⟨γd, hγd, a', ha', M₀, H⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_forall_level ρ hρ hρ1 L hL hL1 hε
  have hCV : (0 : ℝ) < 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  obtain ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, hγp, ha'p, hZ⟩ :=
    exists_printed_isZeroRowConstant_le ρ hρ L hL1 hαh0 hαh1
      (a₀ := max a' (M₀ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1))))) hγd
  set a'' := max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) with ha''def
  have h0 : a' ≤ a'' := (le_max_left _ _).trans ha'p
  have h3 : M₀ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1))) ≤ a'' :=
    (le_max_right _ _).trans ha'p
  have ha'' : 0 ≤ a'' := ha'.trans h0
  refine ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, fun t ↦ ⟨(hZ t).1, (hZ t).2.1⟩, _, rfl, a'',
    rfl, half_pos (lt_min hγ₅ haz), ha'', fun t ↦ (hZ t).2.2, fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ κw hκw
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF ↦ ⟨fun N' _ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc
    hM hLM _ h13 e he he₀ A hA α ↦ ?_, fun N' k₀ _ hk₀ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM
    hLM _ h13 e he he₀ A hA α ↦ ?_⟩⟩
  all_goals replace hCF : 32 * a' * Real.exp (27 * κw) ≤ CF :=
    le_trans (by gcongr) hCF
  all_goals replace hM := mul_exp_le_of_fermionThreshold_le hCV ha'' h3 le_rfl hM
  · have h0 := hA.smul (c := 0) le_rfl zero_le_one
    rw [zero_smul] at h0
    have hχ := h0.add_seam_of_thirteen_le (by omega) hLM h13 α
    rw [zero_add] at hχ
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := (H CF CPph γw hγw hCF).1 N' m hm0 hm1 sc K hNK hdvd
      hodd hN3 hsc hM e he he₀ (A + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
      (hA.add_seam_of_thirteen_le (by omega) hLM h13 α)
    have d₃ := ((H CF CPph γw hγw hCF).1 N' m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀
      (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) hχ).2.2.1
    intro Aχ Et δZ Pk
    refine ⟨c₁, c₂, div_eq_exp_sum_sub_of_div_eq_exp _ c₃ d₃, fun X hX ↦ ?_, c₅, c₆, c₇, c₈⟩
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := c₄ X hX
    exact ⟨b₁, b₂, b₃, b₄, fun hγ y v v' ↦ (b₅ (hγ.trans hγp) y v v').trans
      (by gcongr)⟩
  · have hM2 : 2 ≤ sc / L ^ k₀ := by
      have hP := Nat.le_mul_of_pos_left (L ^ k₀) (NeZero.pos L)
      exact (Nat.le_div_iff_mul_le (pow_pos (NeZero.pos L) k₀)).2 (by omega)
    have h0 := hA.smul (c := 0) le_rfl zero_le_one
    rw [zero_smul] at h0
    have hχ := h0.add_seam_of_thirteen_le hM2 hLM h13 α
    rw [zero_add] at hχ
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := (H CF CPph γw hγw hCF).2 N' k₀ hk₀ m hm0 hm1 sc K
      hNK hdvd hodd hN3 hsc hM e he he₀
      (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))
      (hA.add_seam_of_thirteen_le hM2 hLM h13 α)
    have d₄ := ((H CF CPph γw hγw hCF).2 N' k₀ hk₀ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he
      he₀ (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) hχ).2.2.2.1
    intro Aχ Et δZ Pk
    refine ⟨c₁, c₂, c₃, div_eq_exp_sum_sub_of_div_eq_exp _ c₄ d₄, fun X hX ↦ ?_, c₆, c₇, c₈, c₉⟩
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := c₅ X hX
    exact ⟨b₁, b₂, b₃, b₄, fun hγ y x z' ↦ (b₅ (hγ.trans hγp) y x z').trans
      (by gcongr)⟩

end AllLevels

section RealCharacter

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (ρ : ℝ)

/-- **At a real character the fixed-character `E^d₀` is the carrier's symmetrisation at
`A + A_χ`** (level zero, FBM1's data; a correction after a counterexample, Divergences
QED3-CHAR-EVENNESS: the printed arbitrary-character extension is false, and this real-character
restriction is WEAKER than it): if `χ_ν = e^{i e α {ν}} = ±1`
(`e^{2 i e α {ν}} = 1`, the antiperiodic and periodic boundary conditions), then
`E^d_θ(X, A) = symmetrizedTerm (fun B ↦ Ẽ₀(X, B + A_χ)) A` (QED3.tex 31a47c5 l.8268–8271 at fixed
`θ`) is `symmetrizedTerm Ẽ₀(X, ·) (A + A_χ)`: `Ẽ₀` reads the connection only through the link
field `e^{i e A}` and the phases `e^{i e τ A}`, which do not see `2 A_χ`
(`expLinkC_add_seam_add_seam`, `nestedPhaseMap_seam_eq_zero`; `symmetrizedTerm_comp_add`). -/
theorem symmetrizedTerm_localDeterminantZero_add_seam
    (L N' : ℕ) [NeZero L] [NeZero N'] (Γ : Matrix s s ℂ) (m : ℝ) (sc K : ℕ) [NeZero K]
    (e : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ I, Complex.exp (Complex.I * e * α I) ^ 2 = 1) (X : Finset (Fin 3 → ZMod K))
    (A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e (B + fun b ↦
                  ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) (B + fun b ↦ ((seam (n :=
                  fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)))) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                (B + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) (B + fun b ↦ ((seam (n :=
                  fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) (fun k ↦ cubeNeighbours
                  k)
              X)) A =
      symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours
                  k)
              X)) (A + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) := by
  have h2 : ∀ C : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
        (C + (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) =
        expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) C := fun C ↦ by
    have hτ : nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift
        (C + (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) =
        nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift C := by
      rw [map_add, map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) (by simp) α, add_zero,
        add_zero]
    funext v
    exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
  rw [← symmetrizedTerm_comp_add
    (S := fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
    (funext fun b ↦ Complex.conj_ofReal _) ?_ A]
  exact fun C ↦ by simp only [expLinkC_add_seam_add_seam e α hχ C, h2 C]

/-- **At a real character the fixed-character `E^d_{k₀}` is the carrier's symmetrisation at
`A + A_χ`** (depth `k₀`, FBM1's data; a correction after a counterexample, Divergences
QED3-CHAR-EVENNESS, WEAKER than the printed arbitrary-character extension): if
`χ_ν = e^{i e α {ν}} = ±1`, then
`E^d_θ(X, A) = symmetrizedTerm (fun B ↦ Ẽ_{k₀}(X, B + A_χ)) A` (QED3.tex 31a47c5 l.8268–8271 at
fixed `θ`) is `symmetrizedTerm Ẽ_{k₀}(X, ·) (A + A_χ)`: `Ẽ_{k₀}` reads the connection only
through the link field, the phases `e^{i e τ_{k₀} A}` and the transports `e^{i e τ A(z', z)}`,
which do not see `2 A_χ` (`expLinkC_add_seam_add_seam`, `nestedPhaseMap_seam_eq_zero`,
`coarseTransportMap_seam_eq_zero`; `symmetrizedTerm_comp_add`). -/
theorem symmetrizedTerm_localDeterminantC_add_seam
    (L N' k₀ : ℕ) [NeZero L] [NeZero N'] (Γ : Matrix s s ℂ) (m : ℝ) (sc K : ℕ) [NeZero K]
    (e : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ I, Complex.exp (Complex.I * e * α I) ^ 2 = 1) (X : Finset (Fin 3 → ZMod K))
    (A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀
            * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
                Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) (B + fun b ↦
                  ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))))
            (fun k ↦ cubeNeighbours k) X (B + fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b :
                ℝ) : ℂ))) A =
      symmetrizedTerm (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀
            * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
                Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) X B) (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
                b : ℝ) : ℂ)) := by
  have h2 : ∀ C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
        (C + (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) =
        expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) C :=
    fun C ↦ by
      have hτ : nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift
          (C + (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) +
            fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) =
          nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift C := by
        rw [map_add, map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) (dvd_mul_right _ _) α,
          add_zero, add_zero]
      funext v
      exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
  have h3 : ∀ C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      expPhaseC e (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N'))
        (C + (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) =
        expPhaseC e (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) C :=
    fun C ↦ by
      have hτ : coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')
          (C + (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) +
            fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) =
          coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N') C := by
        rw [map_add, map_add, coarseTransportMap_seam_eq_zero, add_zero, add_zero]
      funext v
      exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
  rw [← symmetrizedTerm_comp_add
    (S := fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))
    (funext fun b ↦ Complex.conj_ofReal _) ?_ A]
  exact fun C ↦ by simp only [localDeterminantC, expLinkC_add_seam_add_seam e α hχ C, h2 C, h3 C]

end RealCharacter

/-! ### Moving the seam -/

section SeamPosition

/-- **Moving the seam is a real gauge transformation**: on the torus `(ℤ/K)^(n+1)` the seam
connection translated by `t` is `seam α` plus the gradient of a real potential, the step
`λ(x) = Ω(x̃ + t̃) - Ω(x̃)`, `Ω(y) = ∑_μ α {μ} ⌊y_μ / K⌋`, `x̃ = torusLift x`, `t̃ = torusLift t`
(`seam_torusCast_eq_gradient`; `λ` is well defined on the torus since `Ω(y + K w) - Ω(y)` does not
depend on `y`). -/
theorem exists_seam_linkEquiv_add_eq_add_gradient {n K : ℕ} [NeZero K]
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (t : Fin (n + 1) → ZMod K) :
    ∃ lam : (Fin (n + 1) → ZMod K) → ℝ, ∀ x μ,
      seam (n := fun _ ↦ K) α (linkEquiv (x + t, μ)) =
        seam (n := fun _ ↦ K) α (linkEquiv (x, μ)) +
          (lam (x + torusCast K (Pi.single μ 1)) - lam x) := by
  have hK : (K : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hper : ∀ y y' : Fin (n + 1) → ℤ, torusCast K y = torusCast K y' →
      (∑ μ, α (Set.powersetCard.ofSingleton μ) *
          (((y μ + torusLift t μ) / (K : ℤ) : ℤ) : ℝ)) -
        ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((y μ / (K : ℤ) : ℤ) : ℝ) =
      (∑ μ, α (Set.powersetCard.ofSingleton μ) *
          (((y' μ + torusLift t μ) / (K : ℤ) : ℤ) : ℝ)) -
        ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((y' μ / (K : ℤ) : ℤ) : ℝ) := by
    intro y y' h
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hν := congrFun h ν
    rw [torusCast_apply, torusCast_apply] at hν
    obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hν
    have e1 : y' ν + torusLift t ν = (y ν + torusLift t ν) + w * K := by linarith
    have e2 : y' ν = y ν + w * K := by linarith
    rw [e1, e2, Int.add_mul_ediv_right _ _ hK, Int.add_mul_ediv_right _ _ hK]
    push_cast
    ring
  refine ⟨fun x ↦ (∑ μ, α (Set.powersetCard.ofSingleton μ) *
      (((torusLift x μ + torusLift t μ) / (K : ℤ) : ℤ) : ℝ)) -
    ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((torusLift x μ / (K : ℤ) : ℤ) : ℝ), fun x μ ↦ ?_⟩
  have hg : ∀ y : Fin (n + 1) → ℤ, seam (n := fun _ ↦ K) α (linkEquiv (torusCast K y, μ)) =
      (∑ ν, α (Set.powersetCard.ofSingleton ν) *
        ((((y + Pi.single μ 1 : Fin (n + 1) → ℤ) ν) / (K : ℤ) : ℤ) : ℝ)) -
      ∑ ν, α (Set.powersetCard.ofSingleton ν) * ((y ν / (K : ℤ) : ℤ) : ℝ) := fun y ↦
    seam_torusCast_eq_gradient α ⟨y, μ⟩
  have h1 := hg (torusLift x + torusLift t)
  have h2 := hg (torusLift x)
  rw [map_add, torusCast_torusLift, torusCast_torusLift] at h1
  rw [torusCast_torusLift] at h2
  have h3 := hper (torusLift (x + torusCast K (Pi.single μ 1))) (torusLift x + Pi.single μ 1)
    (by rw [torusCast_torusLift, map_add, torusCast_torusLift])
  dsimp only
  rw [h1, h2, h3]
  simp only [Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [add_right_comm (torusLift x ν) (torusLift t ν)]
  ring

end SeamPosition

section SeamGauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
  {ℓ : ℕ} [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {sc : ℕ}

/-- **`E^d₀` does not see where the seam is put** (DEF-W111-CHAR (a), the seam half of the
centred chart): at the total connection `A + A_χ`, replacing the seam connection `seam α` by its
translate by `t` (the boundary of the fundamental domain moved by `t`) leaves the symmetrized
level-zero term `E^d₀(Z, ·)` unchanged. The two differ by the real step gauge of
`exists_seam_linkEquiv_add_eq_add_gradient`, and `E^d₀` is gauge invariant
(`symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near` on all links). -/
theorem symmetrizedTerm_localDeterminantZero_add_seam_translate [NeZero K]
    (hNK : sc * K = N) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N)
    (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    (hL : Odd ℓ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ}
    (hlift : ∀ x, ZMod.torusCast N (lift x) = x)
    (hβk₁ : ∀ x x', β x = β x' → blockIndex ℓ (lift x) = blockIndex ℓ (lift x'))
    (hβk : ∀ z x, blockIndex ℓ z = blockIndex ℓ (lift x) → β (ZMod.torusCast N z) = β x)
    (q : ℝ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (t : Fin (n + 1) → ZMod N)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q B)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B) X' Z))
      (A + fun l ↦ ((seam (n := fun _ ↦ N) α
        (linkEquiv ((linkEquiv.symm l).1 + t, (linkEquiv.symm l).2)) : ℝ) : ℂ)) =
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q B)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B) X' Z))
      (A + fun l ↦ ((seam (n := fun _ ↦ N) α l : ℝ) : ℂ)) := by
  obtain ⟨lam, hlam⟩ := exists_seam_linkEquiv_add_eq_add_gradient α t
  refine symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near γ w ρ M Γ bL hNK hdvd hodd
    hN3 hsc hβ hL hlift hβk₁ hβk q X' Z Set.univ (fun _ _ _ _ _ ↦ Set.mem_univ _)
    (fun x ↦ -lam x) (fun l _ ↦ ?_)
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
  simp only [Pi.add_apply, Equiv.symm_apply_apply, hlam x μ]
  push_cast
  ring

end SeamGauge

section SeamGaugeC

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **`E^d_{k₀}` does not see where the seam is put** (DEF-W111-CHAR (a), the seam half of the
centred chart, depth `k₀`): at the total connection `A + A_χ`, replacing `seam α` by its translate
by `t` leaves the symmetrized term `E^d_{k₀}(Z, ·)` with FBM1's transported coarse mean unchanged:
the two differ by the real step gauge of `exists_seam_linkEquiv_add_eq_add_gradient`
(`symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge`). -/
theorem symmetrizedTerm_localDeterminantC_add_seam_translate (L : ℕ) [NeZero L]
    (N' k₀ : ℕ) [NeZero N'] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) {K : ℕ} [NeZero K]
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (t : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')))
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
        X' Z B)
      (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
        (linkEquiv ((linkEquiv.symm l).1 + t, (linkEquiv.symm l).2)) : ℝ) : ℂ)) =
    symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
        X' Z B)
      (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α l : ℝ) : ℂ)) := by
  obtain ⟨lam, hlam⟩ := exists_seam_linkEquiv_add_eq_add_gradient α t
  refine symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge γ w ρ L N' k₀ M sc Γ b bL q
    X' Z (fun x ↦ -lam x) fun l ↦ ?_
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
  simp only [Pi.add_apply, Equiv.symm_apply_apply, hlam x μ]
  push_cast
  ring

end SeamGaugeC

end AffineSignedPerm
