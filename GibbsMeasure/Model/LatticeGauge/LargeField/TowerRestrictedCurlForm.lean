/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RestrictedCurlForm
public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianClose
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCubicGradientDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapTranspose
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapSeparated

/-!
# CMP 102b P4a and P4c at the restricted curl form `Δ₁^c` of a first domain

T. Bałaban, CMP 102 (1985) 277, (87)–(89) (D.md:89–105) with the plaquettes of the action
restricted to the first domain `Ω₀` (F.md:87–93): the quadratic part of `V` is the weighted curl
pairing `∑_p c_p τ (curl A(p) curl B(p))`, `c_p = 1_{p ⊂ Ω₀}`, whose operator is `Δ₁^c = ½ Cᴴ
diag(c̃) C` (`sum_smul_curl_mul_curl_eq`, `sum_mul_curl_single_smul_curl_eq`). P4a and P4c are
compiled at `Δ₁ = ½ Cᴴ C` (all plaquettes of the torus). Here they are carried to `Δ₁^c`:
`Δ₁^c = Δ₁ − Δ₁^{1−c}` (`conjTranspose_mul_diagonal_symmPlaquette_add_mul`), and the correction
`Δ₁^{1−c}` lives on the plaquettes with a corner outside `Ω₀`; by the separation `ϱ ≥ 2` every
link of such a plaquette lies in the outer layer `j = 0`
(`IsDomainSequence.forall_mem_or_layer_eq_zero`), where `ℓ = L⁰ = 1`, so the correction is a field
of size `(-3)` and the second line of (90) (P6) bounds its pairing with `H D′(A′)`. At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

## Main statements

* `norm_curl_single_le_count`, `sum_smul_curl_mul_curl_eq_sum_mul`,
  `norm_sum_mul_curl_single_smul_curl_le`, `sum_mul_curl_single_smul_curl_eq_zero`: the incidence
  sums of a plaquette weight, on any finite lattice.
* `norm_sum_sub_indicator_mul_curl_single_smul_curl_le`: the correction `Δ₁^{1−c} Y` of a bounded
  field is of size `(-3)` on a domain sequence with `ϱ ≥ 2`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

section Incidence

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι]

/-- **The incidence of a link in a plaquette is at most its multiplicity in the boundary**:
`‖ε(b, p)‖ ≤ #{edges of p equal to b}`, `ε(b, p) = curl (1_b)(p)`. -/
theorem norm_curl_single_le_count (e : ι → X) (b : LatticeLink X ι) (p : LatticePlaquette X ι) :
    ‖curl e (Pi.single b (1 : ℂ)) p‖ ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) := by
  have hs (l : LatticeLink X ι) :
      ‖(Pi.single b (1 : ℂ) : LatticeLink X ι → ℂ) l‖ = if l = b then 1 else 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have h4 (a₁ a₂ a₃ a₄ : ℂ) : ‖a₁ + a₂ - a₃ - a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by
    have h1 := norm_sub_le (a₁ + a₂ - a₃) a₄
    have h2 := norm_sub_le (a₁ + a₂) a₃
    have h3 := norm_add_le a₁ a₂
    linarith
  rw [pathLinks_squareWord, curl_apply]
  refine (h4 _ _ _ _).trans (le_of_eq ?_)
  rw [hs, hs, hs, hs]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  push_cast
  ring

/-- **The weighted pairing of curls in the incidence form**: in any `ℂ`-algebra,
`∑_p c_p • (curl Y(p) * curl W(p)) = ∑_b (∑_p (c_p ε(b, p)) • curl Y(p)) * W(b)`. -/
theorem sum_smul_curl_mul_curl_eq_sum_mul [Fintype X] [Fintype ι] {R : Type*} [Ring R]
    [Algebra ℂ R] (e : ι → X) (c : LatticePlaquette X ι → ℂ) (Y W : LatticeLink X ι → R) :
    ∑ p : LatticePlaquette X ι, c p • (curl e Y p * curl e W p) =
      ∑ b : LatticeLink X ι,
        (∑ p : LatticePlaquette X ι, (c p * curl e (Pi.single b (1 : ℂ)) p) • curl e Y p) *
          W b := by
  simp only [curl_eq_sum_curl_single_smul e W, Finset.mul_sum, mul_smul_comm, Finset.smul_sum,
    smul_smul, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

/-- **The incidence sum of a weight of size at most `1`**: for a field with `‖Y(l)‖ ≤ M`,
`‖∑_p (a_p ε(b, p)) • curl Y(p)‖ ≤ 8 d M` (each link lies on `2 (d − 1)` plaquette boundaries,
`sum_count_pathLinks_squareWord`; each curl is at most `4 M`). -/
theorem norm_sum_mul_curl_single_smul_curl_le [Fintype X] [Fintype ι] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (e : ι → X) (a : LatticePlaquette X ι → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ 1) (Y : LatticeLink X ι → E) {M : ℝ} (hM : 0 ≤ M) (hY : ∀ l, ‖Y l‖ ≤ M)
    (b : LatticeLink X ι) :
    ‖∑ p : LatticePlaquette X ι, (a p * curl e (Pi.single b (1 : ℂ)) p) • curl e Y p‖ ≤
      8 * Fintype.card ι * M := by
  have h4 (a₁ a₂ a₃ a₄ : E) : ‖a₁ + a₂ - a₃ - a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by
    have h1 := norm_sub_le (a₁ + a₂ - a₃) a₄
    have h2 := norm_sub_le (a₁ + a₂) a₃
    have h3 := norm_add_le a₁ a₂
    linarith
  have hcurl (p : LatticePlaquette X ι) : ‖curl e Y p‖ ≤ 4 * M := by
    rw [curl_apply]
    calc _ ≤ _ := h4 _ _ _ _
      _ ≤ M + M + M + M := by gcongr <;> exact hY _
      _ = 4 * M := by ring
  have hcount : ((2 * (Fintype.card ι - 1) : ℕ) : ℝ) ≤ 2 * Fintype.card ι := by
    exact_mod_cast (by omega : 2 * (Fintype.card ι - 1) ≤ 2 * Fintype.card ι)
  calc ‖∑ p : LatticePlaquette X ι, (a p * curl e (Pi.single b (1 : ℂ)) p) • curl e Y p‖
      ≤ ∑ p : LatticePlaquette X ι, ‖curl e (Pi.single b (1 : ℂ)) p‖ * (4 * M) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [norm_smul, norm_mul]
        calc ‖a p‖ * ‖curl e (Pi.single b (1 : ℂ)) p‖ * ‖curl e Y p‖
            ≤ 1 * ‖curl e (Pi.single b (1 : ℂ)) p‖ * (4 * M) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (ha p) (norm_nonneg _)) (hcurl p)
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ ≤ ∑ p : LatticePlaquette X ι,
          ((pathLinks e p.site (squareWord p)).count b : ℝ) * (4 * M) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_right (norm_curl_single_le_count e b p) (by positivity)
    _ = ((2 * (Fintype.card ι - 1) : ℕ) : ℝ) * (4 * M) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
    _ ≤ (2 * Fintype.card ι) * (4 * M) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 8 * Fintype.card ι * M := by ring

/-- **The incidence sum vanishes at a link off the weight's support**: if `a_p = 0` for every
plaquette `p` whose boundary contains `b`, then `∑_p (a_p ε(b, p)) • curl Y(p) = 0`. -/
theorem sum_mul_curl_single_smul_curl_eq_zero [Fintype X] [Fintype ι] {M : Type*}
    [AddCommGroup M] [Module ℂ M] (e : ι → X) (a : LatticePlaquette X ι → ℂ)
    (Y : LatticeLink X ι → M) (b : LatticeLink X ι)
    (ha : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) → a p = 0) :
    ∑ p : LatticePlaquette X ι, (a p * curl e (Pi.single b (1 : ℂ)) p) • curl e Y p = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hb : b ∈ pathLinks e p.site (squareWord p)
  · rw [ha p hb, zero_mul, zero_smul]
  · have h0 : curl e (Pi.single b (1 : ℂ)) p = 0 := by
      have h := norm_curl_single_le_count e b p
      rw [List.count_eq_zero.2 hb, Nat.cast_zero] at h
      exact norm_le_zero_iff.1 h
    rw [h0, mul_zero, zero_smul]

/-- **At the weight `1`, the pairing of curls is the pairing with `Δ₁ = ½ Cᴴ C`** (the form of
P4c and of (88)–(89) as compiled). -/
theorem sum_curl_mul_curl_eq_curlForm [Fintype X] [Fintype ι] {R : Type*} [Ring R]
    [Algebra ℂ R] (e : ι → X) (δ B : LatticeLink X ι → R) :
    ∑ p : LatticePlaquette X ι, curl e δ p * curl e B p =
      ∑ l : LatticeLink X ι, δ l * ∑ b' : (X × ι) × Unit,
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          Multiscale.covariantCurlMatrix e 1) :
          Matrix ((X × ι) × Unit) ((X × ι) × Unit) ℂ) ((l.site, l.dir), ()) b' •
          B ⟨b'.1.1, b'.1.2⟩ := by
  have h := sum_smul_curl_mul_curl_eq e (fun _ ↦ (1 : ℂ)) δ B
  simp only [one_smul, conjTranspose_mul_diagonal_symmPlaquette_one_mul] at h
  exact h

/-- **At the weight `1`, the incidence sum of the curl is `Δ₁ = ½ Cᴴ C`** (the form of P4a as
compiled). -/
theorem sum_curl_single_smul_curl_eq_curlForm [Fintype X] [Fintype ι] {M : Type*}
    [AddCommGroup M] [Module ℂ M] (e : ι → X) (Z : LatticeLink X ι → M) (b : LatticeLink X ι) :
    ∑ p : LatticePlaquette X ι, curl e (Pi.single b (1 : ℂ)) p • curl e Z p =
      ∑ b' : (X × ι) × Unit,
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          Multiscale.covariantCurlMatrix e 1) :
          Matrix ((X × ι) × Unit) ((X × ι) × Unit) ℂ) ((b.site, b.dir), ()) b' •
          Z ⟨b'.1.1, b'.1.2⟩ := by
  have h := sum_mul_curl_single_smul_curl_eq e (fun _ ↦ (1 : ℂ)) Z b
  simp only [one_mul, conjTranspose_mul_diagonal_symmPlaquette_one_mul] at h
  exact h

/-- `∑_p c_p • v_p = ∑_p v_p − ∑_p (1 − c_p) • v_p`. -/
theorem sum_smul_eq_sum_sub_sum_one_sub_smul {P M : Type*} [Fintype P] [AddCommGroup M]
    [Module ℂ M] (c : P → ℂ) (v : P → M) :
    ∑ p, c p • v p = ∑ p, v p - ∑ p, (1 - c p) • v p := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sub_smul, one_smul, sub_sub_cancel]

/-- `∑_p (c_p ε_p) • v_p = ∑_p ε_p • v_p − ∑_p ((1 − c_p) ε_p) • v_p`. -/
theorem sum_mul_smul_eq_sum_smul_sub_sum {P M : Type*} [Fintype P] [AddCommGroup M]
    [Module ℂ M] (c ε : P → ℂ) (v : P → M) :
    ∑ p, (c p * ε p) • v p = ∑ p, ε p • v p - ∑ p, ((1 - c p) * ε p) • v p := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← sub_smul]
  congr 1
  ring

end Incidence

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open Classical in
/-- **The correction `Δ₁^{1−c}` is of size `(-3)`** (the boundary of `Ω₀` in CMP 102b (87)–(89)
at the plaquettes of the action; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): on a domain sequence with `ϱ ≥ 2`, for `c_p = 1_{p ⊂ Ω₀}` and a
field with `‖Y(l)‖ ≤ M`, `‖∑_p ((1 − c_p) ε(b, p)) • curl Y(p)‖ ≤ 8 d M ℓ(b)^{-3}`: the sum is `0`
unless a plaquette through `b` leaves `Ω₀`, and then `b` lies in the outer layer, `ℓ(b) = 1`. -/
theorem norm_sum_sub_indicator_mul_curl_single_smul_curl_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 2 ≤ ϱ) (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) {M : ℝ} (hM : 0 ≤ M)
    (hY : ∀ l, ‖Y l‖ ≤ M) (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((1 - if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then 1 else 0) * curl (Pi.single · 1) (Pi.single b (1 : ℂ)) p) •
          curl (Pi.single · 1) Y p‖ ≤
      8 * Fintype.card ι * M * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
      ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) :=
    ⟨Finset.univ.filter fun p ↦
      p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))),
      fun p ↦ by simp⟩
  rcases hΩ.forall_mem_or_layer_eq_zero hϱ hP b with hint | h0
  · rw [sum_mul_curl_single_smul_curl_eq_zero _ _ _ b fun p hp ↦ by
      simp only [(hP p).1 (hint p hp), ↓reduceIte, sub_self], norm_zero]
    have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      b.site
    positivity
  · have h1 : Multiscale.layerScale L K Ω b.site = 1 := by
      unfold Multiscale.layerScale
      rw [h0, pow_zero]
    rw [h1, one_pow, inv_one, mul_one]
    refine norm_sum_mul_curl_single_smul_curl_le _ _ (fun p ↦ ?_) Y hM hY b
    split_ifs <;> simp

open Classical in
/-- **The correction `Δ₁^{1−c}` on the separated two-layer sequence** (the witness of
`norm_sum_sub_indicator_mul_curl_single_smul_curl_le`; at the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed): for every `ϱ ≥ 2` the bound holds on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (a site outside `Ω₀`, a
site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`), where plaquettes leaving `Ω₀` exist. -/
theorem norm_sum_sub_indicator_mul_curl_single_smul_curl_le_separated [Nonempty ι] (hL : 2 ≤ L)
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℂ E] (ϱ : ℝ) (hϱ : 2 ≤ ϱ) :
    ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      IsDomainSequence L N 1 1 ϱ Ω ∧ (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧
      (∃ y, y ∈ Ω 1) ∧
      ∀ (Y : LatticeLink (ι → ZMod (towerSize L N 1)) ι → E) (M : ℝ), 0 ≤ M →
        (∀ l, ‖Y l‖ ≤ M) → ∀ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
        ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
            ((1 - if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
              then 1 else 0) * curl (Pi.single · 1) (Pi.single b (1 : ℂ)) p) •
              curl (Pi.single · 1) Y p‖ ≤
          8 * Fintype.card ι * M * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ := by
  obtain ⟨N, hN0, Ω, hΩ, -, hx, hz, hy, -, -, -⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hx, hz, hy, fun Y M hM hY b ↦
    norm_sum_sub_indicator_mul_curl_single_smul_curl_le hΩ hϱ Y hM hY b⟩

variable {A : Type*} [CStarAlgebra A]

open Classical in
/-- **CMP 102b P4c at the restricted curl form `Δ₁^c`: a field of size `(-1)` against
`Δ₁^c H D′(A′)(δ_l u)`** ((87)–(89) with (73) on the plaquettes of `Ω₀`, D.md:89–105, F.md:87–93;
at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every
tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete
axial order, every `A′` of the layered ball of radius `a`, every fine field `X` with
`‖X(l′)‖ ≤ M ℓ(l′)⁻¹`, every fine link `l` and value `u`,
`‖∑_p c_p • (curl X(p) * curl (H D′(A′)(δ_l u))(p))‖ ≤ B M ‖A′‖ ℓ(l)^{-3} ‖u‖`, `c_p = 1_{p ⊂ Ω₀}`
— the pairing `⟨X, Δ₁^c H D′(A′) δ_l u⟩` (`sum_smul_curl_mul_curl_eq`). `B = B₄ + 8 d B₆`: the
whole-torus pairing (`exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le`, `B₄`) and the
correction on the plaquettes leaving `Ω₀`, a field of size `(-3)`
(`norm_sum_sub_indicator_mul_curl_single_smul_curl_le`) paired by P6
(`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`, `B₆`). -/
theorem exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖X l'‖ ≤ M * (Multiscale.layerScale L K Ω l'.site)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) X p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a₄, ha₄, B₄, hB₄, ϱ₄, H₄⟩ :=
    exists_norm_sum_mul_curlForm_towerFlatVariationalH_fderiv_le (ι := ι) (A := A) hL
  obtain ⟨a₆, ha₆, B₆, hB₆, ϱ₆, H₆⟩ :=
    exists_norm_sum_mul_towerFlatVariationalH_fderiv_le (ι := ι) (A := A) hL
  refine ⟨min a₄ a₆, lt_min ha₄ ha₆, B₄ + 8 * Fintype.card ι * B₆, by positivity,
    max ϱ₄ (max ϱ₆ 2), fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' X M hM hX l u ↦ ?_⟩
  have hϱ4 : ϱ₄ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ2 : 2 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      W = ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
        (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
          (ScaledSup.ofFun _ (Pi.single l u)))) := ⟨_, rfl⟩
  have hXM : ∀ l', ‖X l'‖ ≤ M := fun l' ↦ (hX l').trans (mul_le_of_le_one_right hM
    (inv_le_one_of_one_le₀ (Multiscale.one_le_layerScale (k := K) (Ω := Ω) (by omega) _)))
  have hsplit := sum_smul_eq_sum_sub_sum_one_sub_smul
    (fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0)
    (fun p ↦ curl (Pi.single · 1) X p * curl (Pi.single · 1) W p)
  have hfull := sum_curl_mul_curl_eq_curlForm
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) X W
  have hcorr := sum_smul_curl_mul_curl_eq_sum_mul
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (fun p ↦ 1 - if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0) X W
  beta_reduce at hsplit hcorr
  have hF := norm_sum_sub_indicator_mul_curl_single_smul_curl_le hΩ hϱ2 X hM hXM
  have h1 := H₄ ϱ hϱ4 N K Mc Ω hΩ hN o ho ho' A' (hA'.trans_le (min_le_left _ _)) X M hM hX l u
  have h2 := H₆ ϱ hϱ6 N K Mc Ω hΩ hN o ho ho' A' (hA'.trans_le (min_le_right _ _)) _
    (8 * Fintype.card ι * M) (by positivity) hF l u
  rw [← hW] at h1 h2
  rw [← hW, hsplit, hfull, hcorr]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

open Classical in
/-- **CMP 102b P4c at the restricted curl form `Δ₁^c`: (88) lines 3–4 and (89)** (D.md:91–105 on
the plaquettes of `Ω₀`, F.md:87–93; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`
and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order, every `A′` of the layered ball of radius `a`, every fine
link `l` and value `u`, with `c_p = 1_{p ⊂ Ω₀}`:
* (88), lines 3–4: `‖∑_p c_p • (curl A′(p) * curl (H D′(A′)(δ_l u))(p))‖ ≤ B ‖A′‖² ℓ(l)^{-3} ‖u‖`;
* (89): `‖∑_p c_p • (curl (H D(A′))(p) * curl (H D′(A′)(δ_l u))(p))‖ ≤ B ‖A′‖³ ℓ(l)^{-3} ‖u‖` —
  the power of the READING of the scan (journal p. 291): `ε₃³` after (89). READING. Printed
  (journal p. 291, read on the scan): no sign between the two terms of (89). Used: their
  difference, the sign forced by (87).
These are `⟨A′, Δ₁^c H D′ δ_l u⟩` and `⟨H D, Δ₁^c H D′ δ_l u⟩` (`sum_smul_curl_mul_curl_eq`), the
print's `O(1) ε₃² (L^j η)^{-3}` with `ε₃ ↦ ‖A′‖`, `L^j η ↦ ℓ(l)`. From
`exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le` at `X = A′` and
`X = H D(A′)`, as P4c at `Δ₁` (`exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le`). -/
theorem exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun A') p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (towerFlatLinearizingMap A L K N Ω o A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le (ι := ι)
      (A := A) hL
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρc ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  refine ⟨min a (min (ρc / 8) (1 / (4 * Kc * η + 1))),
    lt_min ha (lt_min (by linarith) (by positivity)), B * (1 + η * (2 * Kc)), by positivity,
    max ϱ₀ ϱc, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' l u ↦ ?_⟩
  have hA'a : ‖A'‖ < a := hA'.trans_le (min_le_left _ _)
  have hA'b : A' ∈ Metric.ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) := by
    rw [← hKc]
    exact mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _))
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖towerFlatLinearizingMap A L K N Ω o A'‖ ≤ 2 * Kc * ‖A'‖ ^ 2 := by
    rw [hKc]
    exact (hDB A' hA'b).2.1
  have hHD : ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ ≤
      η * (2 * Kc * ‖A'‖ ^ 2) :=
    ((towerFlatVariationalH A L K N Ω o).le_opNorm _).trans
      (mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη)
  have hX1 : ∀ l', ‖ScaledSup.toFun A' l'‖ ≤ ‖A'‖ * (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg A')).1 le_rfl).1 l'
  have hX2 : ∀ l', ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
      (towerFlatLinearizingMap A L K N Ω o A')) l'‖ ≤
      ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ *
        (Multiscale.layerScale L K Ω l'.site)⁻¹ :=
    fun l' ↦ ((CurlNorm.norm_le_iff (norm_nonneg _)).1 le_rfl).1 l'
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have h1 := H ϱ hϱ₀ N K Mc Ω hΩ hN o ho ho' A' hA'a _ ‖A'‖ (norm_nonneg _) hX1 l u
  have h2 := H ϱ hϱ₀ N K Mc Ω hΩ hN o ho ho' A' hA'a _ _ (norm_nonneg _) hX2 l u
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hA0 := norm_nonneg A'
  have hu := norm_nonneg u
  have hT : 0 ≤ B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by positivity
  have hT2 : 0 ≤ η * (2 * Kc) := by positivity
  have hP : 0 ≤ B * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · nlinarith [mul_nonneg hT hT2]
  · calc B * ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ *
          ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖
        = ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ *
            (B * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
      _ ≤ (η * (2 * Kc * ‖A'‖ ^ 2)) *
            (B * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_right hHD hP
      _ ≤ _ := by nlinarith [mul_nonneg hP (pow_nonneg hA0 2), mul_nonneg hP hT2]

open Classical in
/-- **CMP 102b P4a at the restricted curl form `Δ₁^c` with (55): (88) lines 1–2** (D.md:91–97 on
the plaquettes of `Ω₀`, F.md:87–93; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`
and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence
with `ϱ ≥ ϱ₀`, every complete axial order, every `A′` of the layered ball of radius `a` and every
fine link `l`, with `c_p = 1_{p ⊂ Ω₀}`,
`‖∑_p (c_p ε(l, p)) • curl (H D(A′))(p)‖ ≤ B ‖A′‖² ℓ(l)^{-3}` — the link `l` of `Δ₁^c H D(A′)`
(`sum_mul_curl_single_smul_curl_eq`), the print's `O(1) ε₃² (L^j η)^{-3}`. `B = 2 Kc (B₁ + 8 d η)`:
P4a at `Δ₁` (`exists_norm_curlForm_towerFlatVariationalH_le`, `B₁`) with `‖D(A′)‖ ≤ 2 Kc ‖A′‖²`
((55), the layered chart) and the correction on the plaquettes leaving `Ω₀`
(`norm_sum_sub_indicator_mul_curl_single_smul_curl_le`, with `‖H D(A′)‖ ≤ η 2 Kc ‖A′‖²`). -/
theorem exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            ((if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p) •
              curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A'))) p‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
  obtain ⟨B₁, ϱ₁, hB₁, H₁⟩ := exists_norm_curlForm_towerFlatVariationalH_le ι L hL
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρc ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  refine ⟨min (ρc / 8) (1 / (4 * Kc * η + 1)), lt_min (by linarith) (by positivity),
    2 * Kc * (B₁ + 8 * Fintype.card ι * η), by positivity, max ϱ₁ (max ϱc 2),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' l ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ2 : 2 ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hA'b : A' ∈ Metric.ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) := by
    rw [← hKc]
    exact mem_ball_zero_iff.2 hA'
  have hch := (Hc ϱ hϱc N K Mc Ω hΩ hN o ho ho').1
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hDle : ‖towerFlatLinearizingMap A L K N Ω o A'‖ ≤ 2 * Kc * ‖A'‖ ^ 2 := by
    rw [hKc]
    exact (hDB A' hA'b).2.1
  have hHD : ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')‖ ≤
      η * (2 * Kc * ‖A'‖ ^ 2) :=
    ((towerFlatVariationalH A L K N Ω o).le_opNorm _).trans
      (mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη)
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      W = ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
        (towerFlatLinearizingMap A L K N Ω o A')) := ⟨_, rfl⟩
  have hWM : ∀ l', ‖W l'‖ ≤ η * (2 * Kc * ‖A'‖ ^ 2) := fun l' ↦ by
    rw [hW]
    refine (((CurlNorm.norm_le_iff (norm_nonneg _)).1 le_rfl).1 l').trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀
      (Multiscale.one_le_layerScale (k := K) (Ω := Ω) (by omega) _))).trans hHD
  have hsplit := sum_mul_smul_eq_sum_smul_sub_sum
    (fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0)
    (fun p ↦ curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p)
    (fun p ↦ curl (Pi.single · 1) W p)
  have hfull := sum_curl_single_smul_curl_eq_curlForm
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W l
  beta_reduce at hsplit
  have hF := norm_sum_sub_indicator_mul_curl_single_smul_curl_le hΩ hϱ2 W (by positivity) hWM l
  have h1 := H₁ ϱ hϱ1 N K Mc Ω hΩ o ho ho' A (towerFlatLinearizingMap A L K N Ω o A') l
  rw [← hW] at h1
  rw [← hW, hsplit, hfull]
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hℓ3 : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by positivity
  have h1' : B₁ * ‖towerFlatLinearizingMap A L K N Ω o A'‖ *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ ≤
      B₁ * (2 * Kc * ‖A'‖ ^ 2) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDle hB₁) hℓ3
  refine (norm_sub_le _ _).trans ((add_le_add (h1.trans h1') hF).trans_eq ?_)
  ring

open Classical in
/-- **Witness of** `exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so
plaquettes leaving `Ω₀` exist and the correction is not void; a site of `Ω₀ ∖ Ω₁`; a site of
`Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le_separated
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (X : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A) (M : ℝ), 0 ≤ M →
        (∀ l', ‖X l'‖ ≤ M * (Multiscale.layerScale L 1 Ω l'.site)⁻¹) →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) X p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            B * M * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_indicator_smul_curl_mul_curl_towerFlatVariationalH_fderiv_le (ι := ι)
      (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

open Classical in
/-- **Witness of** `exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so
plaquettes leaving `Ω₀` exist and the correction is not void; a site of `Ω₀ ∖ Ω₁`; a site of
`Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le_separated
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun A') p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
            (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
              then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (towerFlatLinearizingMap A L 1 N Ω o A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                    (ScaledSup.ofFun _ (Pi.single l u))))) p)‖ ≤
            B * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le (ι := ι)
      (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

open Classical in
/-- **Witness of** `exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` the bound holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so
plaquettes leaving `Ω₀` exist and the correction is not void; a site of `Ω₀ ∖ Ω₁`; a site of
`Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le_separated
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
          ‖∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
            ((if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
              then 1 else 0) * curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p) •
              curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o A'))) p‖ ≤
            B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le (ι := ι)
      (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
