/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHMinimizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurlFormTrace
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange

/-!
# The flat `H` of the retained rows minimises the trace form of the curl, row by row

At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, §C, extract C l.7–11: `H` gives "a minimum of the quadratic form
`½ ⟨A, Δ A⟩` under the restrictions `L^j η Q_j A = B` on `Λ_j`, `j = 0, 1, …, k`, `R D* A = 0`",
and `L^j η Q_j H B = B` on `Λ_j`, `R D* H B = 0`; the pairing `⟨A, B⟩ = ∑_b η^d tr A(b) B(b)` of
(85) (extract D l.75). The literal form, alongside
`exists_isLeast_towerFlatVariationalH` (the vectorised form with the restrictions on every bond of
the levels): the restrictions are read on the retained rows only, and the quadratic form is the
trace form of the curl of matrix-valued `1`-forms.

* `star_vec_dotProduct_curlForm_eq_sum_trace` — `X* Δ₁ X = ∑_p tr ((curl A)(p)ᴴ (curl A)(p))`.
* `star_vec_dotProduct_curlForm_eq_sum_trace_sq_of_isHermitian` — for Hermitian values,
  `∑_p tr ((curl A)(p)²)`, the pairing of (85) at `η = 1`.
* `sum_retainedBonds_ite_retainedLevelBond_eq` — the datum of the bonds of the levels at a row.
* `exists_isLeast_half_sum_trace_towerFlatVariationalH` — the literal statement at `Ω 0 = univ`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace LatticeGauge

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The flat curl form is the trace form of the curl** (CMP 102b (85), extract D l.75, the
pairing `∑_b tr A(b) B(b)`, at `U₀ = 1`; the flat-tier sentence: at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): for a field `A` of
`κ × κ` matrices on the links of the torus, vectorised at the colours `κ × κ`
(`vec A ((x, μ), (a, a′)) = A(x, μ)_{a a′}`, the coordinates `BondOn univ (κ × κ)`), and
`Δ₁ = ½ Cᴴ C` with `C` the flat curl (each plaquette with both orientations),
`(vec A)* Δ₁ (vec A) = ∑_p tr ((curl A)(p)ᴴ (curl A)(p))`, every plaquette of the torus counted
(`Multiscale.sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm` at `δ = (A*)ᵀ`, `B = Aᵀ`). -/
theorem star_vec_dotProduct_curlForm_eq_sum_trace {T : ℕ} [NeZero T] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (A : LatticeLink (ι → ZMod T) ι → Matrix κ κ ℂ) :
    star (fun r : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) ↦
        A ⟨r.1.1.1, r.1.1.2⟩ r.1.2.1 r.1.2.2) ⬝ᵥ
      (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ))))ᴴ *
        Multiscale.covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ))))).submatrix
        (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) → _)
        (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) → _) *ᵥ
      (fun r : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) ↦
        A ⟨r.1.1.1, r.1.1.2⟩ r.1.2.1 r.1.2.2) =
    ∑ p : LatticePlaquette (ι → ZMod T) ι,
      ((curlC (Pi.single · 1) A p)ᴴ * curlC (Pi.single · 1) A p).trace := by
  have h2 := Multiscale.dotProduct_curlForm_bondOn_univ (n := T) (κ := κ × κ)
    (fun r ↦ star (A ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2)) (fun r ↦ A ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2)
  have h1 : ∑ p : LatticePlaquette (ι → ZMod T) ι,
      (curlC (Pi.single · 1) (fun l ↦ (star (A l))ᵀ) p *
        curlC (Pi.single · 1) (fun l ↦ (A l)ᵀ) p).trace =
      (fun r : ((ι → ZMod T) × ι) × (κ × κ) ↦ star (A ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2)) ⬝ᵥ
        ((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ))))ᴴ *
          Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod T) ι →
              unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ))))) *ᵥ
          fun r : ((ι → ZMod T) × ι) × (κ × κ) ↦ A ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) := by
    simpa only [Matrix.transpose_apply, Matrix.star_apply] using
      Multiscale.sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm (n := T) (m := κ)
        (fun l ↦ (star (A l))ᵀ) (fun l ↦ (A l)ᵀ)
  have hcurl (p : LatticePlaquette (ι → ZMod T) ι) :
      curlC (Pi.single · 1) (fun l ↦ (star (A l))ᵀ) p =
        (star (curlC (Pi.single · 1) A p))ᵀ := by
    rw [curlC_eq_sub, curlC_eq_sub]
    simp only [star_add, star_sub, transpose_add, transpose_sub]
  have hcurlT (p : LatticePlaquette (ι → ZMod T) ι) :
      curlC (Pi.single · 1) (fun l ↦ (A l)ᵀ) p = (curlC (Pi.single · 1) A p)ᵀ := by
    rw [curlC_eq_sub, curlC_eq_sub]
    simp only [transpose_add, transpose_sub]
  refine h2.trans (h1.symm.trans (Finset.sum_congr rfl fun p _ ↦ ?_))
  rw [hcurl, hcurlT, ← transpose_mul, trace_transpose, trace_mul_comm, star_eq_conjTranspose]

/-- **For Hermitian values the flat curl form is the pairing of (85) of the curls** (CMP 102b
(85), extract D l.75, at `η = 1`; the flat-tier sentence: at the flat background (`U₀ = 1`), the
§F use of CMP 102b; the regular-background form is owed): if every value `A(b)` is Hermitian,
`(vec A)* Δ₁ (vec A) = ∑_p tr ((curl A)(p) (curl A)(p))`
(`star_vec_dotProduct_curlForm_eq_sum_trace`, the curl of a Hermitian field is Hermitian,
`curlC_star`). -/
theorem star_vec_dotProduct_curlForm_eq_sum_trace_sq_of_isHermitian {T : ℕ} [NeZero T]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : LatticeLink (ι → ZMod T) ι → Matrix κ κ ℂ)
    (hA : ∀ b, (A b).IsHermitian) :
    star (fun r : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) ↦
        A ⟨r.1.1.1, r.1.1.2⟩ r.1.2.1 r.1.2.2) ⬝ᵥ
      (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ))))ᴴ *
        Multiscale.covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod T) ι →
            unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ))))).submatrix
        (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) → _)
        (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) → _) *ᵥ
      (fun r : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (κ × κ) ↦
        A ⟨r.1.1.1, r.1.1.2⟩ r.1.2.1 r.1.2.2) =
    ∑ p : LatticePlaquette (ι → ZMod T) ι,
      (curlC (Pi.single · 1) A p * curlC (Pi.single · 1) A p).trace := by
  rw [star_vec_dotProduct_curlForm_eq_sum_trace]
  have hstar : (fun l ↦ star (A l)) = A := funext fun l ↦ hA l
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← star_eq_conjTranspose, ← curlC_star, hstar]

/-- **The datum of the bonds of the levels at a retained row** (CMP 102b extract C l.11, the datum
`B` on `Λ_j`): for a domain sequence and a family `f` on the retained rows, the sum over the rows
whose bond of the levels is the bond of the row `(j, b)` is `f j b` (`retainedLevelBond_injective`):
the datum `B(c) = ∑_{rows ↦ c} m^d w` of `exists_isLeast_towerFlatVariationalH` is `m^d w(j, b)` on
the bond of the row `(j, b)`. -/
theorem sum_retainedBonds_ite_retainedLevelBond_eq {L : ℕ} [NeZero L] {N K Mc : ℕ} [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {M : Type*} [AddCommMonoid M] (f : (j : Fin (K + 1)) → retainedBonds L N K Ω j → M)
    (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) :
    ∑ j' : Fin (K + 1), ∑ b' : retainedBonds L N K Ω j',
      (if retainedLevelBond hΩ j' b' = retainedLevelBond hΩ j b then f j' b' else 0) = f j b := by
  rw [← Fintype.sum_sigma' (fun j' (b' : retainedBonds L N K Ω j') ↦
    if retainedLevelBond hΩ j' b' = retainedLevelBond hΩ j b then f j' b' else 0)]
  rw [Finset.sum_eq_single ⟨j, b⟩ (fun s _ hs ↦ ite_eq_right_iff.2 fun h ↦
    absurd h ((retainedLevelBond_injective hΩ).ne hs)) (fun h ↦ absurd (mem_univ _) h)]
  exact ite_eq_left_iff.2 fun h ↦ absurd rfl h

variable (ι) in
/-- **The flat `H` of the retained rows is the operator `H` of CMP 102b §C, row by row** (extract
C l.7–11; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is
owed). WEAKER THAN THE PRINT, said first: the operator `Δ` of the print's `½ ⟨A, Δ A⟩` is read as
`D* D` at `U = 1` (CMP 99b (3.10), extract balaban1985-2 A l.97: `Δ = D* D + Δ′`, `Δ′` built on
`Re U(∂p) − 1` and `Im U(∂p)`), the flat curl form of the torus in the trace pairing of (85)
(extract D l.75) at `η = 1` (a READING), so that `½ ⟨A, Δ A⟩` is
`½ ∑_p tr ((curl A)(p)ᴴ (curl A)(p))`, every plaquette of the torus counted
(`star_vec_dotProduct_curlForm_eq_sum_trace`; for Hermitian values the pairing
`½ ∑_p tr ((curl A)(p)²)`); the `1`-forms are `κ × κ` matrix valued (`Mat_κ(ℂ)`, not the
traceless Lie algebra) and the minimum is among all of them; NOT SHOWN: that `H w` has Hermitian
or traceless values when `w` has; the Landau rows `R D*` are those of the torus
(`Multiscale.flatLandauCodiff`); the domains are the torus-rooted tower, `Ω 0 = univ` (for `Ω₀` a
proper subset the all-level-bonds form `exists_isLeast_towerFlatVariationalH` pins the bonds of
layer `0` with no end point in `Ω₀` to `0`, `isLevelBond_zero_of_notMem`: the set-up of CMP 99a
(1.131), not that of CMP 102b (148), and not this statement). The
restrictions are the print's on the rows: the line sums of the levels `Q`
(`Multiscale.levelLineSumMatrix`) at the bond of every retained row `(j, b)`
(`retainedLevelBond`), `Q (vec A)(c_{j b}, (a, a′)) = m^d w(j, b)_{a a′}`, `m = L^{K - j}` (the
carrier's line sums are `m^d` times Bałaban's `L^j η Q_j` at `η = 1`); at `Ω 0 = univ` every bond
of the levels is the bond of a retained row (`retainedLevelBond_bijective`), so these are all the
restrictions of `exists_isLeast_towerFlatVariationalH`. For domain sequences separated by
`ϱ ≥ ϱ₀`, every complete axial order `o`, every finite type `κ` and every datum `w` of the
retained rows, with `H = towerFlatVariationalH (Mat_κ ℂ) … w`:
(i) `Q (vec H) = m^d w` at the bond of every retained row (extract C l.11, `L^j η Q_j H B = B` on
`Λ_j`); (ii) `R D* (vec H) = 0` (extract C l.11); (iii) every matrix-valued `1`-form `A` with (i)
and (ii) has `½ ∑_p tr ((curl H)(p)ᴴ (curl H)(p)) ≤ ½ ∑_p tr ((curl A)(p)ᴴ (curl A)(p))`, with
equality only at `A = H` (extract C l.7). BINDERS: `ϱ₀` first (`d` and `L` only), then `ϱ`, `N`,
`K`, `Mc`, `Ω`, `o`, `κ`, `w`. -/
theorem exists_isLeast_half_sum_trace_towerFlatVariationalH [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), Ω 0 = univ →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix κ κ ℂ),
    let vec : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix κ κ ℂ) →
        Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (κ × κ) → ℂ :=
      fun A r ↦ A ⟨r.1.1.1, r.1.1.2⟩ r.1.2.1 r.1.2.2
    let U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ (κ × κ) →L[ℂ] EuclideanSpace ℂ (κ × κ)) := 1
    let Q := (Multiscale.levelLineSumMatrix univ o L K Ω U₁).submatrix id
      (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (κ × κ) →
        ((ι → ZMod (towerSize L N K)) × ι) × (κ × κ))
    let E : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix κ κ ℂ) → ℂ := fun A ↦
      ((1 / 2 : ℝ) : ℂ) * ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((curlC (Pi.single · 1) A p)ᴴ * curlC (Pi.single · 1) A p).trace
    let H := ScaledSup.toFun (towerFlatVariationalH (Matrix κ κ ℂ) L K N Ω o w)
    (∀ j b a a', (Q *ᵥ vec H) (retainedLevelBond hΩ j b, (a, a')) =
        ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b a a') ∧
      Multiscale.flatLandauCodiff (κ × κ) o L K Ω *ᵥ vec H = 0 ∧
      ∀ A : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix κ κ ℂ,
        (∀ j b a a', (Q *ᵥ vec A) (retainedLevelBond hΩ j b, (a, a')) =
          ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b a a') →
        Multiscale.flatLandauCodiff (κ × κ) o L K Ω *ᵥ vec A = 0 →
        E H ≤ E A ∧ (E A = E H → A = H) := by
  obtain ⟨ϱ₀, H0⟩ := exists_isLeast_towerFlatVariationalH ι hL
  refine ⟨ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hΩ0 o ho ho' κ _ _ w ↦ ?_⟩
  intro vec U₁ Q E H
  obtain ⟨h1, h2, h3⟩ := H0 ϱ hϱ N K Mc Ω hΩ o ho ho' κ w
  have hrow (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) (a a' : κ) :
      ∑ j' : Fin (K + 1), ∑ b' : retainedBonds L N K Ω j',
        (if retainedLevelBond hΩ j' b' = retainedLevelBond hΩ j b then
          ((L : ℂ) ^ (K - (j' : ℕ))) ^ Fintype.card ι * w j' b' a a' else 0) =
        ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b a a' :=
    sum_retainedBonds_ite_retainedLevelBond_eq hΩ
      (fun j' b' ↦ ((L : ℂ) ^ (K - (j' : ℕ))) ^ Fintype.card ι * w j' b' a a') j b
  have h0 : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (by norm_num)
  have h0' : ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num)
  refine ⟨fun j b a a' ↦ (congrFun h1 (retainedLevelBond hΩ j b, (a, a'))).trans (hrow j b a a'),
    h2, fun A hA1 hA2 ↦ ?_⟩
  have hQA : Q *ᵥ vec A = fun r : Multiscale.LevelBond
      (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × (κ × κ) ↦
        ∑ j : Fin (K + 1), ∑ b : retainedBonds L N K Ω j,
          if retainedLevelBond hΩ j b = r.1 then
            ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b r.2.1 r.2.2 else 0 := by
    funext r
    obtain ⟨c, a, a'⟩ := r
    obtain ⟨⟨j, b⟩, hjb⟩ := retainedLevelBond_surjective hΩ hΩ0 c
    dsimp only at hjb
    subst hjb
    exact (hA1 j b a a').trans (hrow j b a a').symm
  obtain ⟨hle, heq⟩ := h3 A hQA hA2
  have hXH := star_vec_dotProduct_curlForm_eq_sum_trace (ι := ι) (κ := κ) H
  have hXA := star_vec_dotProduct_curlForm_eq_sum_trace (ι := ι) (κ := κ) A
  have hle' : ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ((curlC (Pi.single · 1) H p)ᴴ * curlC (Pi.single · 1) H p).trace ≤
      ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((curlC (Pi.single · 1) A p)ᴴ * curlC (Pi.single · 1) A p).trace := by
    rw [← hXH, ← hXA]
    exact hle
  refine ⟨mul_le_mul_of_nonneg_left hle' h0, fun hE ↦ heq ?_⟩
  have hE' : ((1 / 2 : ℝ) : ℂ) * ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((curlC (Pi.single · 1) A p)ᴴ * curlC (Pi.single · 1) A p).trace =
      ((1 / 2 : ℝ) : ℂ) * ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((curlC (Pi.single · 1) H p)ᴴ * curlC (Pi.single · 1) H p).trace := hE
  exact hXA.trans ((mul_left_cancel₀ h0' hE').trans hXH.symm)

end LatticeGauge
