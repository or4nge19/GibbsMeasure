/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.QuasiPeriodic
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.LatticeGauge.Abelian.LoopCurvature
public import GibbsMeasure.Model.ChamberDirac.NestedPhase

/-!
# Boundary characters of the chamber propagators: the seam connection in the domain

QED3 runs the chamber propagator analysis of FBM1 on the torus with any unitary character
`f(c + R e_μ, g) = -e^{iθ_μ} f(c, g)` (`QED3/QED3.tex` 31a47c5 l.6428–6431). On the torus the
character is the flat seam connection `A_χ = seam α` (`CubicalCochain.seam`, `α {μ}` on the links
crossing the seam `x_μ = -1 → 0`): the twisted cover operator is the torus operator with the link
factor `e^{i q A_χ}` (`AbelianGauge.chamberDiracC_mul_seam_mulVec`,
`AbelianGauge.exp_seam_linkEquiv`, `α {μ} = (θ_μ + π) / q`). This file proves that `A + A_χ`
stays in the connection domain `G̃_k` (`IsLocallyGaugeBounded`) when the enlarged cubes do not
wrap around the torus: there `A_χ` is a real gradient.

## Main results

* `IsLocallyGaugeBounded.add_of_forall_exists_gradient`: adding a real field that is a real
  gradient on every enlarged cube keeps a field in the domain, with the same bound.
* `exists_gradient_eq_seam`: the seam connection of real coefficients is a real gradient on every
  set of sites missing one value of each coordinate.
* `exists_forall_mem_enlargedCube_ne`: if `2 (⌊M / 2⌋ + R + 1) ≤ N`, every enlarged cube misses
  one value of each fine coordinate (the condition of `torusBlockBall` charts,
  `two_mul_valMinAbs_sub_torusBlockCenter_add_one_le`, at the radius of the enlarged cube).
* `IsLocallyGaugeBounded.add_seam`: under that condition, `A ∈ G̃` implies `A + A_χ ∈ G̃` for every
  real seam connection `A_χ`. QED3's domain assumes `ℓ / (L M)` odd and at least `13`
  (l.7208–7209): at `R = 5 M` (enlarged cubes of side `11 M`) and `N = K M` blocks, `K ≥ 13`
  gives `2 (⌊M / 2⌋ + 5 M + 1) ≤ 12 M ≤ N` (arithmetic, not stated here).

The character on the averaging phases and on the Dirac matrix (`AffineSignedPerm`):

* `seam_torusCast_eq_gradient`, `nestedContourSumₗ_seam_eq_zero`, `nestedPhaseMap_seam_eq_zero`:
  pulled back to the cover, `A_χ` is the gradient of `Ω(y) = ∑_μ α {μ} ⌊y_μ / K⌋`; the nested
  contours of a site of `[0, K)^(n+1)` run between centres in `[0, K)^(n+1)` when `L^k ∣ K`, so
  FBM1's phase map vanishes on `A_χ`: `τ_k (A + A_χ) = τ_k A` (blocks aligned with the
  fundamental domain, the carrier's cornered convention).
* `chamberDiracC_expLinkC_add_seam_mulVec`: the chamber Dirac matrix at `e^{i q (A + A_χ)}` on the
  restriction of a `χ`-quasi-periodic cover field is the cover operator at `e^{i q A}`.

Proved downstream (DEF-W111-CHAR): the translation from the source's centred blocks `Δ_z` and
`M`-cubes to the carrier's cornered ones (`ChamberDirac/CentredTransport`,
`ChamberDirac/CentredCharacter`, `ChamberDirac/CentredDepth`), FBM1 Proposition 6.1 at the
character (`ChamberDirac/CharacterDeterminant`, centred `ChamberDirac/CentredDepth`) and
Proposition 6.2 at the character (`ChamberDirac/CharacterSmallFieldGain`, centred
`ChamberDirac/CentredSmallFieldGain`). The symmetrisation: QED3's `E^d` averages over `A ↦ -A`,
`A ↦ Ā` at fixed character, while charge conjugation maps the character `θ` to `-θ`
(`A + A_χ ↦ -A - A_χ`); the two agree for the real characters `χ = ±1`
(`e^{2 i q α {ν}} = 1`), and at a general character the carrier symmetrises in the total
connection (a correction after a counterexample, Divergences QED3-CHAR-EVENNESS).

Home (later): the first three next to `IsLocallyGaugeBounded` (`LatticeGauge/Abelian/LineDomain`);
`seam_torusCast_eq_gradient` next to `CubicalCochain.seam` (`CubicalCochain/Torus`).
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain CubicalCell

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Adding a real field that is a real gradient on every enlarged cube keeps a field in the
domain**, with the same bound. -/
theorem IsLocallyGaugeBounded.add_of_forall_exists_gradient {n N M : ℕ} {R t : ℝ}
    {B S : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeBounded n N M R t B)
    (hS : ∀ l, (S l).im = 0)
    (hloc : ∀ z₀ : ι → ZMod N, ∃ ω : (ι → ZMod (n * N)) → ℝ, ∀ y ∈ enlargedCube n N M z₀ R,
      ∀ μ, y + Pi.single μ 1 ∈ enlargedCube n N M z₀ R →
        S ⟨y, μ⟩ = (gradient (Pi.single · 1) ω ⟨y, μ⟩ : ℂ)) :
    IsLocallyGaugeBounded n N M R t (B + S) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀ + S, B₁, by rw [hB]; abel, fun l ↦ by simp [hre l, hS l], hB₁, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  obtain ⟨ω, hω⟩ := hloc z₀
  refine ⟨ν + ω, fun y hy μ hyμ ↦ ?_⟩
  have e : (B₀ + S) ⟨y, μ⟩ - (gradient (Pi.single · 1) (ν + ω) ⟨y, μ⟩ : ℂ) =
      B₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) ν ⟨y, μ⟩ : ℂ) := by
    rw [Pi.add_apply, hω y hy μ hyμ, map_add, Pi.add_apply]
    push_cast
    ring
  rw [e]
  exact hν y hy μ hyμ

/-- **The seam connection is a real gradient off one value of each coordinate**: on a set `W` of
sites of `(ℤ/K)^ι` missing a value `a_μ` of each coordinate `μ`, the seam connection of real
coefficients `α` is the gradient of `ω(y) = ∑_μ α {μ} [y_μ lies after the seam, counting from
a_μ + 1]`, on the links with both ends in `W`. -/
theorem exists_gradient_eq_seam {K : ℕ} [NeZero K] (α : Set.powersetCard ι 1 → ℝ)
    {W : Set (ι → ZMod K)} (hW : ∀ μ, ∃ a : ZMod K, ∀ y ∈ W, y μ ≠ a) :
    ∃ ω : (ι → ZMod K) → ℝ, ∀ y ∈ W, ∀ μ, y + Pi.single μ 1 ∈ W →
      seam (n := fun _ ↦ K) α (linkEquiv (y, μ)) = gradient (Pi.single · 1) ω ⟨y, μ⟩ := by
  choose a ha using hW
  let ω : (ι → ZMod K) → ℝ := fun y ↦ ∑ ν,
    if (-1 - a ν - 1 : ZMod K).val < (y ν - a ν - 1).val then α (Set.powersetCard.ofSingleton ν)
    else 0
  refine ⟨ω, fun y hy μ hyμ ↦ ?_⟩
  have key : ω (y + Pi.single μ 1) - ω y =
      if y μ = -1 then α (Set.powersetCard.ofSingleton μ) else 0 := by
    simp only [ω]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
    · have hy1 : y μ - a μ - 1 ≠ -1 := fun h ↦ ha μ y hy (by linear_combination h)
      have hval := ZMod.val_add_one_add_ite (y μ - a μ - 1)
      rw [ite_eq_right hy1, add_zero] at hval
      have hstep : ((y + Pi.single μ 1 : ι → ZMod K) μ - a μ - 1).val =
          (y μ - a μ - 1).val + 1 := by
        have e : ((y + Pi.single μ 1 : ι → ZMod K) μ - a μ - 1) = y μ - a μ - 1 + 1 := by
          rw [Pi.add_apply, Pi.single_eq_same]
          ring
        rw [e]
        exact_mod_cast hval
      rw [hstep]
      have hseam : y μ = -1 ↔ (y μ - a μ - 1 : ZMod K).val = (-1 - a μ - 1 : ZMod K).val := by
        rw [(ZMod.val_injective K).eq_iff]
        constructor
        · intro h
          rw [h]
        · intro h
          linear_combination h
      by_cases hs : y μ = -1
      · rw [ite_eq_left hs, hseam.1 hs, ite_eq_left (Nat.lt_add_one _),
          ite_eq_right (lt_irrefl _), sub_zero]
      · rw [ite_eq_right hs]
        have hne := mt hseam.2 hs
        by_cases hlt : (-1 - a μ - 1 : ZMod K).val < (y μ - a μ - 1).val
        · rw [ite_eq_left (hlt.trans (Nat.lt_add_one _)), ite_eq_left hlt, sub_self]
        · have hlt' : ¬ (-1 - a μ - 1 : ZMod K).val < (y μ - a μ - 1).val + 1 := by omega
          rw [ite_eq_right hlt', ite_eq_right hlt, sub_self]
    · intro ν _ hν
      simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, sub_self]
    · simp
  rw [CubicalCochain.seam_linkEquiv, gradient_apply]
  exact key.symm

omit [LinearOrder ι] in
/-- **An enlarged cube misses one value of each fine coordinate** if `2 (⌊M / 2⌋ + R + 1) ≤ N`: the
fine sites over the block `c + ⌊N / 2⌋`, `c` the centre of the cube, at sup distance `⌊N / 2⌋`
from it. -/
theorem exists_forall_mem_enlargedCube_ne {n N M : ℕ} [NeZero n] [NeZero N] {R : ℝ}
    (hR : 2 * (((M / 2 : ℕ) : ℝ) + R + 1) ≤ N) (z₀ : ι → ZMod N) (σ : ι) :
    ∃ a : ZMod (n * N), ∀ y ∈ enlargedCube n N M z₀ R, y σ ≠ a := by
  set b : ZMod N := cubeCentre M z₀ σ + ((N / 2 : ℕ) : ZMod N) with hbdef
  refine ⟨((n * b.val : ℕ) : ZMod (n * N)), fun y hy hya ↦ ?_⟩
  have hlt : n * b.val < n * N := Nat.mul_lt_mul_of_pos_left b.val_lt (NeZero.pos n)
  have hb : torusBlockIndex n N y σ = b := by
    apply ZMod.val_injective N
    rw [val_torusBlockIndex, hya, ZMod.val_natCast_of_lt hlt,
      Nat.mul_div_cancel_left _ (NeZero.pos n)]
  have hv : |((torusBlockIndex n N y σ - cubeCentre M z₀ σ).valMinAbs : ℝ)| ≤
      ((M / 2 : ℕ) : ℝ) + R := by
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm
      (fun σ ↦ (torusBlockIndex n N y σ - cubeCentre M z₀ σ).valMinAbs) σ).trans hy
  rw [hb, hbdef, add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half le_rfl,
    Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hv
  have h2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
  linarith

/-- **The seam connection stays in the domain**: if `2 (⌊M / 2⌋ + R + 1) ≤ N` (the enlarged cubes
do not wrap around the torus), adding the flat seam connection `A_χ = seam α` of real
coefficients keeps a field in `G̃`, with the same bound. -/
theorem IsLocallyGaugeBounded.add_seam {n N M : ℕ} [NeZero n] [NeZero N] {R t : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeBounded n N M R t B)
    (hR : 2 * (((M / 2 : ℕ) : ℝ) + R + 1) ≤ N) (α : Set.powersetCard ι 1 → ℝ) :
    IsLocallyGaugeBounded n N M R t (B + fun l ↦
      ((seam (n := fun _ ↦ n * N) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
  refine h.add_of_forall_exists_gradient (fun l ↦ Complex.ofReal_im _) fun z₀ ↦ ?_
  obtain ⟨ω, hω⟩ := exists_gradient_eq_seam (K := n * N) α fun σ ↦
    exists_forall_mem_enlargedCube_ne hR z₀ σ
  exact ⟨ω, fun y hy μ hyμ ↦ congrArg Complex.ofReal (hω y hy μ hyμ)⟩

end LatticeGauge.Abelian

namespace AffineSignedPerm

open LatticeGauge LatticeGauge.Abelian ZMod Matrix

variable {n K : ℕ} [NeZero K]

/-- **The seam connection pulled back to the cover is a gradient**: on `ℤ^(n+1)`,
`A_χ(x mod K, μ) = Ω(x + e_μ) - Ω(x)` for `Ω(y) = ∑_μ α {μ} ⌊y_μ / K⌋`. -/
theorem seam_torusCast_eq_gradient (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1))) :
    seam (n := fun _ ↦ K) α (linkEquiv (torusCast K l.site, l.dir)) =
      gradient (Pi.single · 1)
        (fun y ↦ ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((y μ / (K : ℤ) : ℤ) : ℝ)) l := by
  have hK : (0 : ℤ) < K := by exact_mod_cast NeZero.pos K
  have key : ∀ a : ℤ, (a + 1) / (K : ℤ) - a / K = if (a : ZMod K) = -1 then 1 else 0 := by
    intro a
    have hr := Int.emod_add_mul_ediv a K
    have hr0 := Int.emod_nonneg a hK.ne'
    have hrK := Int.emod_lt_of_pos a hK
    have hiff : (a : ZMod K) = -1 ↔ (K : ℤ) ∣ a + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one, add_eq_zero_iff_eq_neg]
    rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hrK) with h | h
    · have hd : (a + 1) / K = a / K + 1 := by
        refine ((Int.ediv_emod_unique hK).2 ⟨?_, le_rfl, hK⟩).1
        linarith
      rw [hd, ite_eq_left (hiff.2 ⟨a / K + 1, by linarith⟩)]
      ring
    · have hd : (a + 1) / K = a / K := by
        refine ((Int.ediv_emod_unique hK).2 ⟨(by linarith : a % K + 1 + K * (a / K) = a + 1),
          by linarith, by linarith⟩).1
      have hnd : ¬ (K : ℤ) ∣ a + 1 := by
        rintro ⟨c, hc⟩
        have := ((Int.ediv_emod_unique hK).2 ⟨(by linarith : a % K + 1 + K * (a / K) = a + 1),
          by linarith, by linarith⟩).2
        rw [hc, Int.mul_emod_right] at this
        linarith
      rw [hd, ite_eq_right (mt hiff.1 hnd), sub_self]
  rw [CubicalCochain.seam_linkEquiv, gradient_apply]
  simp only [LatticeLink.target]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l.dir]
  · rw [← mul_sub, Pi.add_apply, Pi.single_eq_same, ← Int.cast_sub, key, torusCast_apply]
    split_ifs <;> simp
  · intro ν _ hν
    rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, sub_self]
  · simp

/-- **The nested contour sums do not see the seam** when the blocks are aligned with the
fundamental domain: for `x ∈ [0, K)^(n+1)` and `L^k ∣ K`, every nested centre of `x` lies in
`[0, K)^(n+1)`, where the potential of the seam connection vanishes. -/
theorem nestedContourSumₗ_seam_eq_zero {L k : ℕ} (hL : 0 < L) (hLK : L ^ k ∣ K)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) {x : Fin (n + 1) → ℤ} (hx₀ : ∀ μ, 0 ≤ x μ)
    (hx : ∀ μ, x μ < K) :
    nestedContourSumₗ (torusCast K) L k x
      (fun l ↦ seam (n := fun _ ↦ K) α (linkEquiv (l.site, l.dir))) = 0 := by
  set Ω : (Fin (n + 1) → ℤ) → ℝ :=
    fun y ↦ ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((y μ / (K : ℤ) : ℤ) : ℝ) with hΩ
  have hg : (fun l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1)) ↦
      seam (n := fun _ ↦ K) α (linkEquiv (torusCast K l.site, l.dir))) =
      gradient (Pi.single · 1) Ω := funext (seam_torusCast_eq_gradient α)
  have hK : (0 : ℤ) < K := by exact_mod_cast NeZero.pos K
  have hc : ∀ j ≤ k, Ω (blockCenter (L ^ j) (blockIndex (L ^ j) x)) = 0 := by
    intro j hj
    obtain ⟨c, hcK⟩ := (pow_dvd_pow L hj).trans hLK
    have hb : (0 : ℤ) < ((L ^ j : ℕ) : ℤ) := by exact_mod_cast pow_pos hL j
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hq0 : 0 ≤ x μ / ((L ^ j : ℕ) : ℤ) := Int.ediv_nonneg (hx₀ μ) hb.le
    have hqc : x μ / ((L ^ j : ℕ) : ℤ) < c := by
      rw [Int.ediv_lt_iff_lt_mul hb]
      have : (K : ℤ) = ((L ^ j : ℕ) : ℤ) * c := by exact_mod_cast hcK
      linarith [hx μ]
    have hhalf : (((L ^ j / 2 : ℕ) : ℕ) : ℤ) < ((L ^ j : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_lt_self (pow_pos hL j) one_lt_two
    have hle : ((L ^ j : ℕ) : ℤ) * (x μ / ((L ^ j : ℕ) : ℤ)) ≤ ((L ^ j : ℕ) : ℤ) * (c - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    have hKc : (K : ℤ) = ((L ^ j : ℕ) : ℤ) * c := by exact_mod_cast hcK
    have h0 : blockCenter (L ^ j) (blockIndex (L ^ j) x) μ / (K : ℤ) = 0 := by
      refine Int.ediv_eq_zero_of_lt ?_ ?_
      · exact add_nonneg (mul_nonneg hb.le hq0) (Int.natCast_nonneg _)
      · simp only [blockCenter, blockIndex]
        push_cast at hle hhalf ⊢
        nlinarith
    rw [h0, Int.cast_zero, mul_zero]
  rw [nestedContourSumₗ_apply_eq]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik := Finset.mem_range.1 hi
  rw [hg, contourSumₗ_gradient]
  have hsum : ∀ (z m : Fin (n + 1) → ℤ), z + ∑ ν, m ν • (Pi.single ν 1 : Fin (n + 1) → ℤ) =
      z + m := fun z m ↦ by
    congr 1
    funext μ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, add_sub_cancel, hc i hik.le, hc (i + 1) hik, sub_zero]

/-- **The averaging phases do not see the character** (FBM1's phases `ψ_A = e^{i q τ_k A}` on the
torus `(ℤ/K)^(n+1)` with the nested blocks aligned to the fundamental domain, `L^k ∣ K`): the
phase map vanishes on the seam connection, so `τ_k (A + A_χ) = τ_k A`. -/
theorem nestedPhaseMap_seam_eq_zero {L k : ℕ} (hL : 0 < L) (hLK : L ^ k ∣ K)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    nestedPhaseMap (torusCast K) L k torusLift
      (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) = 0 := by
  funext v
  rw [nestedPhaseMap_ofReal, Pi.zero_apply, Complex.ofReal_eq_zero]
  exact nestedContourSumₗ_seam_eq_zero hL hLK α (fun μ ↦ Int.natCast_nonneg _)
    fun μ ↦ by rw [torusLift_apply]; exact_mod_cast (v.1 μ).val_lt

omit [NeZero K] in
theorem torusCast_eq_cubicProjHom : torusCast K = cubicProjHom (fun _ : Fin (n + 1) ↦ K) :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- **The character-twisted chamber Dirac operator at `A` is the carrier's operator at
`A + A_χ`**: on the torus `(ℤ/K)^(n+1)`, for a complex connection `A` and the unitary character
`χ_ν = e^{i q α {ν}}`, the torus chamber Dirac matrix at the link field `e^{i q (A + A_χ)}`,
`A_χ = seam α`, applied to the restriction of a `χ`-quasi-periodic field `ψ` of the cover, is the
cover chamber Dirac matrix at the lifted link field `e^{i q A}` applied to `ψ`, at the
representatives. With `α {ν} = (θ_ν + π) / q` this is QED3's character
`f(c + R e_ν, g) = -e^{iθ_ν} f(c, g)` (`QED3/QED3.tex` 31a47c5 l.6429–6430). -/
theorem chamberDiracC_expLinkC_add_seam_mulVec {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod K) (Fin (n + 1)) 1 → ℂ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    {ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ}
    (hψ : AbelianGauge.IsQuasiPeriodic (fun _ ↦ K) s
      (fun ν ↦ Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν))) ψ)
    (a : ((Fin (n + 1) → ZMod K) × SignedPerm (Fin (n + 1))) × s) :
    (chamberDiracC (torusCast K) γ w ρ M
        (expLinkC q (A + fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ))) *ᵥ
        fun b ↦ ψ ((torusLift b.1.1, b.1.2), b.2)) a =
      ∑ᶠ b, chamberDiracC (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ M
        (AbelianGauge.coverLinkField (fun _ ↦ K) (expLinkC q A))
        ((torusLift a.1.1, a.1.2), a.2) b * ψ b := by
  have hsplit : expLinkC q (A + fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) =
      expLinkC q A * fun b ↦
        Complex.exp (Complex.I * q * ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) := by
    funext b
    simp only [expLinkC, Pi.add_apply, Pi.mul_apply, mul_add, Complex.exp_add]
  rw [hsplit, torusCast_eq_cubicProjHom]
  exact AbelianGauge.chamberDiracC_mul_seam_mulVec (fun _ ↦ K) γ w ρ M _ _
    (fun ν ↦ Complex.exp_ne_zero _) (AbelianGauge.exp_seam_linkEquiv (fun _ ↦ K) q α) hψ a

end AffineSignedPerm
