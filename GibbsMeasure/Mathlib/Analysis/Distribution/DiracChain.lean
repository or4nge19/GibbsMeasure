/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracWard
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.Basic
public import GibbsMeasure.Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.List

/-!
# Dirac chains, their nested differences and their words

For a Clifford family `γ`, `ŝ = diracSymbol γ M` and a list of legs `(κ_j, X_j)`:

* **the open chain** `diracChain γ M L v = ŝ(v) X₀ ŝ(v - κ₀) X₁ ⋯ ŝ(v - κ₀ - ⋯ - κ_{n-1})`, and
  **its Ward identity**: inserting the gauge leg `(k, Y(k))` at every position and summing gives
  `chain(v - k) - chain(v)`
  (`ContinuousLinearMap.IsCliffordFamily.sum_diracChain_permutations'Aux`);
* **words** `diracWord γ M t w v = ŝ(v - t q₀) B₀ ŝ(v - t q₁) B₁ ⋯` and their differences
  `w(v - t κ) - w(v) = t ∑_{w' ∈ δ_κ w} w'(v)` (`IsCliffordFamily.diracWord_sub_sub`), where
  `wordDelta` inserts `Y(κ)` after each propagator;
* **the nested difference chain** `diracDeltaChain γ M L = ŝ X₀ δ_{κ₀}[ŝ X₁ δ_{κ₁}[⋯]]` is
  `tⁿ ∑_{w ∈ chainWords L} w_t` at momenta `t κ` (`IsCliffordFamily.diracDeltaChain_legScale`)
  and, by inclusion–exclusion, the alternating sum of the chains with the momenta outside `S`
  set to zero (`ContinuousLinearMap.diracDeltaChain_map_eq_sum_powerset`);
* **second-order expansions** at unit mass: `w_t = w_0 + t L + O(t²)` with explicit constants
  (`IsCliffordFamily.exists_norm_diracWord_sub_le`), hence, for an even number `n` of legs,
  `δ(t κ) + δ(-t κ) = 2 tⁿ ∑_w w₀ + O(t^{n+2} (1 + ‖v‖)^{-(2n+1)})`
  (`IsCliffordFamily.norm_diracDeltaChain_add_neg_sub_le`).

These are the momentum-space loop integrands of the large-mass expansion of the quartic
response `tr (S_M V_a)⁴` ([PR1] §2.2): `δ`-chains isolate the part of a symmetrized loop that is
linear in every leg momentum.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.

## Searches

Mathlib `d13f23b7` has no Dirac symbol; the carrier has the symbol (`DiracResolvent`) and its
Ward identity (`DiracWard`), and no chain, word or nested-difference calculus.
-/

@[expose] public section

open MeasureTheory Filter

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-! ### Open Dirac chains -/

/-- **The open Dirac chain** of a list of legs `(κ_j, X_j)`:
`ŝ(v) X₀ ŝ(v - κ₀) X₁ ŝ(v - κ₀ - κ₁) ⋯ X_{n-1} ŝ(v - κ₀ - ⋯ - κ_{n-1})`. -/
noncomputable def diracChain (γ : Fin d → F →L[ℂ] F) (M : ℝ) :
    List (V × (F →L[ℂ] F)) → V → F →L[ℂ] F
  | [], v => diracSymbol γ M v
  | (κ, X) :: L, v => diracSymbol γ M v * X * diracChain γ M L (v - κ)

/-- **The Ward identity for chains**: inserting the gauge leg `(k, Y(k))` at every position of a
chain and summing gives `chain(v - k) - chain(v)`. -/
theorem IsCliffordFamily.sum_diracChain_permutations'Aux (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (k : V) (L : List (V × (F →L[ℂ] F))) (v : V) :
    ((List.permutations'Aux (k, gaugeVertex γ k) L).map fun l ↦ diracChain γ M l v).sum =
      diracChain γ M L (v - k) - diracChain γ M L v := by
  induction L generalizing v with
  | nil =>
    simp [List.permutations'Aux, diracChain, hγ.diracSymbol_mul_gaugeVertex_mul hM]
  | cons a L ih =>
    obtain ⟨κ, X⟩ := a
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons,
      Function.comp_def, diracChain]
    rw [List.sum_map_mul_left, ih (v - κ), sub_right_comm v κ k]
    have hW := hγ.diracSymbol_mul_gaugeVertex_mul hM v k
    calc diracSymbol γ M v * gaugeVertex γ k *
          (diracSymbol γ M (v - k) * X * diracChain γ M L (v - k - κ)) +
        diracSymbol γ M v * X *
          (diracChain γ M L (v - k - κ) - diracChain γ M L (v - κ))
        = (diracSymbol γ M v * gaugeVertex γ k * diracSymbol γ M (v - k)) * X *
            diracChain γ M L (v - k - κ) +
          diracSymbol γ M v * X *
            (diracChain γ M L (v - k - κ) - diracChain γ M L (v - κ)) := by noncomm_ring
      _ = _ := by rw [hW]; noncomm_ring

/-! ### Dirac words -/

/-- **A Dirac word** `ŝ(v - t q₀) B₀ ŝ(v - t q₁) B₁ ⋯ ŝ(v - t q_{n-1}) B_{n-1}`. -/
noncomputable def diracWord (γ : Fin d → F →L[ℂ] F) (M t : ℝ) :
    List (V × (F →L[ℂ] F)) → V → F →L[ℂ] F
  | [], _ => 1
  | (q, B) :: w, v => diracSymbol γ M (v - t • q) * B * diracWord γ M t w v

/-- Shift every momentum of a word by `κ`. -/
def wordShift (κ : V) (w : List (V × (F →L[ℂ] F))) : List (V × (F →L[ℂ] F)) :=
  w.map fun p ↦ (p.1 + κ, p.2)

omit [CompleteSpace F] in
theorem diracWord_wordShift (M t : ℝ) (κ : V) (w : List (V × (F →L[ℂ] F))) (v : V) :
    diracWord γ M t (wordShift κ w) v = diracWord γ M t w (v - t • κ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨q, B⟩ := a
    simp only [wordShift, List.map_cons] at ih ⊢
    rw [diracWord, diracWord, ih, smul_add, sub_add_eq_sub_sub, sub_right_comm]

/-- **The difference of a word** along `κ`: the words obtained by inserting `Y(κ)` after each
propagator and shifting the later momenta by `κ`. -/
noncomputable def wordDelta (γ : Fin d → F →L[ℂ] F) (κ : V) :
    List (V × (F →L[ℂ] F)) → List (List (V × (F →L[ℂ] F)))
  | [] => []
  | (q, B) :: w =>
    ((q, gaugeVertex γ κ) :: (q + κ, B) :: wordShift κ w) :: (wordDelta γ κ w).map ((q, B) :: ·)

/-- **The difference of a word**: `w(v - t κ) - w(v) = t ∑_{w' ∈ δ_κ w} w'(v)`. -/
theorem IsCliffordFamily.diracWord_sub_sub (hγ : IsCliffordFamily γ) {M : ℝ} (hM : M ≠ 0)
    (t : ℝ) (κ : V) (w : List (V × (F →L[ℂ] F))) (v : V) :
    diracWord γ M t w (v - t • κ) - diracWord γ M t w v =
      (t : ℂ) • ((wordDelta γ κ w).map fun w' ↦ diracWord γ M t w' v).sum := by
  induction w with
  | nil => simp [diracWord, wordDelta]
  | cons a w ih =>
    obtain ⟨q, B⟩ := a
    have hW := hγ.diracSymbol_mul_gaugeVertex_mul hM (v - t • q) (t • κ)
    have e1 : v - t • q - t • κ = v - t • (q + κ) := by rw [smul_add]; abel
    have e2 : v - t • κ - t • q = v - t • (q + κ) := by rw [smul_add]; abel
    rw [e1, gaugeVertex_smul, mul_smul_comm, smul_mul_assoc] at hW
    simp only [wordDelta, List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      diracWord, diracWord_wordShift, e2]
    rw [List.sum_map_mul_left]
    set s := diracSymbol γ M (v - t • q)
    set s' := diracSymbol γ M (v - t • (q + κ))
    set S := (List.map (fun x ↦ diracWord γ M t x v) (wordDelta γ κ w)).sum
    have key : (t : ℂ) • (s * gaugeVertex γ κ * (s' * B * diracWord γ M t w (v - t • κ)) +
        s * B * S) = ((t : ℂ) • (s * gaugeVertex γ κ * s')) * B *
          diracWord γ M t w (v - t • κ) + s * B * ((t : ℂ) • S) := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add]
      congr 1
    rw [key, hW, ← ih]
    noncomm_ring

/-! ### Nested differences of chains -/

/-- **The nested difference chain**
`ŝ(v) X₀ δ_{κ₀}[ŝ X₁ δ_{κ₁}[⋯ ŝ X_{n-1} δ_{κ_{n-1}}[ŝ]]](v)`, `δ_κ f = f(· - κ) - f`. -/
noncomputable def diracDeltaChain (γ : Fin d → F →L[ℂ] F) (M : ℝ) :
    List (V × (F →L[ℂ] F)) → V → F →L[ℂ] F
  | [], v => diracSymbol γ M v
  | (κ, X) :: L, v =>
    diracSymbol γ M v * X * (diracDeltaChain γ M L (v - κ) - diracDeltaChain γ M L v)

/-- The words of the nested difference chain. -/
noncomputable def chainWords (γ : Fin d → F →L[ℂ] F) :
    List (V × (F →L[ℂ] F)) → List (List (V × (F →L[ℂ] F)))
  | [] => [[(0, 1)]]
  | (κ, X) :: L => ((chainWords γ L).flatMap (wordDelta γ κ)).map ((0, X) :: ·)

/-- Scale the momenta of the legs by `t`. -/
def legScale (t : ℝ) (L : List (V × (F →L[ℂ] F))) : List (V × (F →L[ℂ] F)) :=
  L.map fun p ↦ (t • p.1, p.2)

/-- **The nested difference chain as a sum of words**: at momenta `t κ`,
`δ-chain = tⁿ ∑_w w_t`. -/
theorem IsCliffordFamily.diracDeltaChain_legScale (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (t : ℝ) (L : List (V × (F →L[ℂ] F))) (v : V) :
    diracDeltaChain γ M (legScale t L) v =
      (t : ℂ) ^ L.length • ((chainWords γ L).map fun w ↦ diracWord γ M t w v).sum := by
  induction L generalizing v with
  | nil => simp [legScale, diracDeltaChain, chainWords, diracWord]
  | cons a L ih =>
    obtain ⟨κ, X⟩ := a
    simp only [legScale, List.map_cons] at ih ⊢
    rw [diracDeltaChain, ih, ih, ← smul_sub, List.sum_map_sub_sum_map]
    simp only [hγ.diracWord_sub_sub hM, chainWords, List.map_map, Function.comp_def,
      diracWord, sub_zero, smul_zero, List.length_cons, List.sum_map_flatMap]
    have hs : ∀ (l : List (List (V × (F →L[ℂ] F)))) (f : List (V × (F →L[ℂ] F)) → F →L[ℂ] F)
        (r : ℂ), (l.map fun x ↦ r • f x).sum = r • (l.map f).sum := fun l f r ↦ by
      rw [List.smul_sum, List.map_map]; rfl
    simp only [List.sum_map_mul_left, hs, mul_smul_comm, smul_smul, pow_succ]

omit [CompleteSpace F] in
theorem diracChain_cons (M : ℝ) (p : V × (F →L[ℂ] F)) (L : List (V × (F →L[ℂ] F))) (v : V) :
    diracChain γ M (p :: L) v = diracSymbol γ M v * p.2 * diracChain γ M L (v - p.1) :=
  rfl

omit [CompleteSpace F] in
theorem diracDeltaChain_cons (M : ℝ) (p : V × (F →L[ℂ] F)) (L : List (V × (F →L[ℂ] F)))
    (v : V) :
    diracDeltaChain γ M (p :: L) v =
      diracSymbol γ M v * p.2 * (diracDeltaChain γ M L (v - p.1) - diracDeltaChain γ M L v) :=
  rfl

section Mask

variable {ι : Type*} [DecidableEq ι]

/-- Set the momenta of the legs outside `S` to zero. -/
def legMask (ℓ : ι → V × (F →L[ℂ] F)) (S : Finset ι) (i : ι) : V × (F →L[ℂ] F) :=
  if i ∈ S then ℓ i else (0, (ℓ i).2)

omit [CompleteSpace F] in
/-- **Inclusion–exclusion**: the nested difference chain is the alternating sum of the chains
with the momenta outside `S` set to zero. -/
theorem diracDeltaChain_map_eq_sum_powerset (M : ℝ) (ℓ : ι → V × (F →L[ℂ] F)) (π : List ι)
    (hπ : π.Nodup) (v : V) :
    diracDeltaChain γ M (π.map ℓ) v = ∑ S ∈ π.toFinset.powerset,
      ((-1 : ℂ) ^ (π.toFinset \ S).card) • diracChain γ M (π.map (legMask ℓ S)) v := by
  induction π generalizing v with
  | nil => simp [diracDeltaChain, diracChain]
  | cons i π ih =>
    rw [List.nodup_cons] at hπ
    have hi : i ∉ π.toFinset := by simpa using hπ.1
    rw [List.map_cons, diracDeltaChain_cons, ih hπ.2, ih hπ.2, List.toFinset_cons,
      Finset.sum_powerset_insert hi, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    have hiT : i ∉ T := fun h ↦ hi (hT h)
    have hmap : π.map (legMask ℓ (insert i T)) = π.map (legMask ℓ T) := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hπ.1 (h ▸ hj)
      simp [legMask, Finset.mem_insert, hji]
    have h1 : legMask ℓ (insert i T) i = ℓ i := by simp [legMask]
    have h2 : legMask ℓ T i = (0, (ℓ i).2) := by simp [legMask, hiT]
    have hc1 : (insert i π.toFinset \ insert i T).card = (π.toFinset \ T).card := by
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi]
    have hc2 : (insert i π.toFinset \ T).card = (π.toFinset \ T).card + 1 := by
      rw [Finset.insert_sdiff_of_notMem _ hiT, Finset.card_insert_of_notMem]
      simp [hi]
    rw [List.map_cons, List.map_cons, hmap, h1, h2, diracChain_cons, diracChain_cons, hc1, hc2,
      sub_zero, pow_succ, mul_neg_one, neg_smul, mul_sub, mul_smul_comm, mul_smul_comm]
    abel

end Mask

/-! ### Second-order expansion of words -/

/-- The weight `∏ 4 ‖B‖ (1 + 2π ‖q‖)² (1 + ‖q‖)` of a word. -/
noncomputable def wordWeight (w : List (V × (F →L[ℂ] F))) : ℝ :=
  (w.map fun p ↦ 4 * ‖p.2‖ * (1 + 2 * Real.pi * ‖p.1‖) ^ 2 * (1 + ‖p.1‖)).prod

omit [CompleteSpace F] in
theorem wordWeight_nonneg (w : List (V × (F →L[ℂ] F))) : 0 ≤ wordWeight w := by
  unfold wordWeight
  exact List.prod_nonneg fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    positivity

/-- **The second-order expansion of a word** at unit mass: there is `L` with
`‖w_t - w_0 - t L‖ ≤ 5ⁿ K t²` for `|t| ≤ 1`, `K = weight(w) (2 (1 + ‖v‖)⁻¹)ⁿ`. -/
theorem IsCliffordFamily.exists_norm_diracWord_sub_le (hγ : IsCliffordFamily γ)
    (w : List (V × (F →L[ℂ] F))) (v : V) :
    ∃ L : F →L[ℂ] F,
      ‖diracWord γ 1 0 w v‖ ≤ wordWeight w * (2 * (1 + ‖v‖)⁻¹) ^ w.length ∧
      ‖L‖ ≤ w.length * (wordWeight w * (2 * (1 + ‖v‖)⁻¹) ^ w.length) ∧
      ∀ t : ℝ, |t| ≤ 1 → ‖diracWord γ 1 t w v - diracWord γ 1 0 w v - (t : ℂ) • L‖ ≤
        5 ^ w.length * (wordWeight w * (2 * (1 + ‖v‖)⁻¹) ^ w.length) * t ^ 2 := by
  set ρ := 2 * (1 + ‖v‖)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ2 : ρ ≤ 2 := by
    rw [hρ]
    have : (1 + ‖v‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg v])
    linarith
  have hs : ∀ u : V, ‖diracSymbol γ 1 u‖ ≤ (1 + ‖v - u‖) * ρ := fun u ↦ by
    calc ‖diracSymbol γ 1 u‖ ≤ 2 * (1 + ‖u‖)⁻¹ := hγ.norm_diracSymbol_one_le u
      _ = 2 * (1 + ‖v - (v - u)‖)⁻¹ := by rw [sub_sub_cancel]
      _ ≤ 2 * ((1 + ‖v - u‖) * (1 + ‖v‖)⁻¹) := by
          gcongr; exact one_add_norm_sub_inv_le v (v - u)
      _ = (1 + ‖v - u‖) * ρ := by rw [hρ]; ring
  induction w with
  | nil =>
    refine ⟨0, ?_, by simp, fun t _ ↦ by
      simp only [diracWord, wordWeight, List.map_nil, List.prod_nil, smul_zero,
        sub_self, norm_zero, List.length_nil, pow_zero, one_mul]
      positivity⟩
    simp only [diracWord, wordWeight, List.map_nil, List.prod_nil, List.length_nil, pow_zero,
      mul_one]
    exact norm_id_le
  | cons p w ih =>
    obtain ⟨L', hW0, hL', hE'⟩ := ih
    obtain ⟨q, B⟩ := p
    set K' := wordWeight w * ρ ^ w.length
    set A := 1 + 2 * Real.pi * ‖q‖
    set P := 4 * A ^ 2 * (1 + ‖q‖)
    set k := ρ * ‖B‖ * P
    have hq0 := norm_nonneg q
    have hB0 := norm_nonneg B
    have hpi := Real.pi_pos
    have hA1 : 1 ≤ A := by simp only [A]; nlinarith
    have hAq : 2 * Real.pi * ‖q‖ ≤ A := by simp only [A]; linarith
    have hP1 : 1 ≤ P := by
      simp only [P]; nlinarith [one_le_pow₀ (n := 2) hA1, mul_le_mul hA1 hA1 zero_le_one
        (by linarith)]
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
    have hP2 : 2 * (2 * Real.pi * ‖q‖) ≤ P := by
      simp only [P]; nlinarith [mul_le_mul hAq hA1 zero_le_one (by linarith)]
    have hP3 : (2 * (2 * Real.pi * ‖q‖)) ^ 2 * (1 + ‖q‖) ≤ P := by
      simp only [P]
      have : (2 * Real.pi * ‖q‖) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hAq 2
      nlinarith
    have hP4 : 1 + ‖q‖ ≤ P := by simp only [P]; nlinarith
    have hK' : 0 ≤ K' := mul_nonneg (wordWeight_nonneg w) (pow_nonneg hρ0 _)
    have hk : 0 ≤ k := by positivity
    have hKk : wordWeight ((q, B) :: w) * ρ ^ ((q, B) :: w).length = k * K' := by
      simp only [wordWeight, List.map_cons, List.prod_cons, List.length_cons, pow_succ, k, K',
        P, A]
      ring
    set s := diracSymbol γ 1 v
    set Y := gaugeVertex γ q
    have hs0 : ‖s‖ ≤ ρ := by simpa using hs v
    have hY : ‖Y‖ ≤ 2 * Real.pi * ‖q‖ := norm_gaugeVertex_le hγ q
    have hst : ∀ t : ℝ, |t| ≤ 1 → ‖diracSymbol γ 1 (v - t • q)‖ ≤ (1 + ‖q‖) * ρ := by
      intro t ht
      refine (hs _).trans ?_
      rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_left hq0 ht
    set a := s * B
    set b := s * Y * s * B
    set c : ℝ → F →L[ℂ] F := fun t ↦ (s * Y) ^ 2 * diracSymbol γ 1 (v - t • q) * B
    have ha : ‖a‖ ≤ k :=
      calc ‖a‖ ≤ ‖s‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ ρ * ‖B‖ * 1 := by rw [mul_one]; gcongr
        _ ≤ k := mul_le_mul_of_nonneg_left hP1 (by positivity)
    have hb : ‖b‖ ≤ k :=
      calc ‖b‖ ≤ ‖s‖ * ‖Y‖ * ‖s‖ * ‖B‖ := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ ρ * (2 * Real.pi * ‖q‖) * 2 * ‖B‖ := by gcongr; exact hs0.trans hρ2
        _ = ρ * ‖B‖ * (2 * (2 * Real.pi * ‖q‖)) := by ring
        _ ≤ k := mul_le_mul_of_nonneg_left hP2 (by positivity)
    have hc : ∀ t : ℝ, |t| ≤ 1 → ‖c t‖ ≤ k := fun t ht ↦
      calc ‖c t‖ ≤ (‖s‖ * ‖Y‖) ^ 2 * ‖diracSymbol γ 1 (v - t • q)‖ * ‖B‖ := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact (norm_pow_le' _ two_pos).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ (2 * (2 * Real.pi * ‖q‖)) ^ 2 * ((1 + ‖q‖) * ρ) * ‖B‖ := by
            gcongr
            · exact hs0.trans hρ2
            · exact hst t ht
        _ = ρ * ‖B‖ * ((2 * (2 * Real.pi * ‖q‖)) ^ 2 * (1 + ‖q‖)) := by ring
        _ ≤ k := mul_le_mul_of_nonneg_left hP3 (by positivity)
    have hf : ∀ t : ℝ, |t| ≤ 1 → ‖diracSymbol γ 1 (v - t • q) * B‖ ≤ k := fun t ht ↦
      calc ‖diracSymbol γ 1 (v - t • q) * B‖ ≤ ‖diracSymbol γ 1 (v - t • q)‖ * ‖B‖ :=
            norm_mul_le _ _
        _ ≤ (1 + ‖q‖) * ρ * ‖B‖ := by gcongr; exact hst t ht
        _ = ρ * ‖B‖ * (1 + ‖q‖) := by ring
        _ ≤ k := mul_le_mul_of_nonneg_left hP4 (by positivity)
    have hexp : ∀ t : ℝ, diracSymbol γ 1 (v - t • q) * B =
        a + (t : ℂ) • b + ((t : ℂ) ^ 2) • c t := by
      intro t
      rw [hγ.diracSymbol_sub_eq_two one_ne_zero v (t • q), gaugeVertex_smul]
      simp only [a, b, c, s, Y, mul_smul_comm, smul_mul_assoc, smul_pow, add_mul]
    refine ⟨b * diracWord γ 1 0 w v + a * L', ?_, ?_, fun t ht ↦ ?_⟩
    · rw [hKk]
      simp only [diracWord, zero_smul, sub_zero]
      calc ‖diracSymbol γ 1 v * B * diracWord γ 1 0 w v‖ ≤ ‖a‖ * ‖diracWord γ 1 0 w v‖ :=
            norm_mul_le _ _
        _ ≤ k * K' := by gcongr
    · rw [hKk, List.length_cons]
      calc ‖b * diracWord γ 1 0 w v + a * L'‖ ≤ ‖b‖ * ‖diracWord γ 1 0 w v‖ + ‖a‖ * ‖L'‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ k * K' + k * (w.length * K') := by gcongr
        _ = ((w.length + 1 : ℕ) : ℝ) * (k * K') := by push_cast; ring
    · rw [hKk, List.length_cons]
      set W0 := diracWord γ 1 0 w v
      set E' := diracWord γ 1 t w v - W0 - (t : ℂ) • L'
      have hWt : diracWord γ 1 t w v = W0 + (t : ℂ) • L' + E' := by simp only [E']; abel
      have h0 : diracWord γ 1 0 ((q, B) :: w) v = a * W0 := by
        simp [diracWord, a, s, W0]
      have h1 : diracWord γ 1 t ((q, B) :: w) v = (diracSymbol γ 1 (v - t • q) * B) *
          diracWord γ 1 t w v := rfl
      have key : diracWord γ 1 t ((q, B) :: w) v - diracWord γ 1 0 ((q, B) :: w) v -
          (t : ℂ) • (b * W0 + a * L') = (diracSymbol γ 1 (v - t • q) * B) * E' +
            ((t : ℂ) ^ 2) • (b * L' + c t * W0) + ((t : ℂ) ^ 3) • (c t * L') := by
        rw [h0, h1, hWt, mul_add, mul_add, hexp t]
        simp only [add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
        module
      rw [key]
      have hE := hE' t ht
      have ht2 : |t| ^ 3 ≤ t ^ 2 := by
        rw [pow_succ, ← sq_abs t]
        exact mul_le_of_le_one_right (sq_nonneg _) ht
      have hn : (2 * w.length + 1 : ℝ) ≤ 4 * 5 ^ w.length := by
        have : (w.length : ℝ) + 1 ≤ 5 ^ w.length := by
          have := one_add_mul_le_pow (a := (4 : ℝ)) (by norm_num) w.length
          norm_num at this
          nlinarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
        nlinarith
      calc ‖(diracSymbol γ 1 (v - t • q) * B) * E' + ((t : ℂ) ^ 2) • (b * L' + c t * W0) +
            ((t : ℂ) ^ 3) • (c t * L')‖
          ≤ ‖diracSymbol γ 1 (v - t • q) * B‖ * ‖E'‖ + t ^ 2 * (‖b‖ * ‖L'‖ + ‖c t‖ * ‖W0‖) +
            |t| ^ 3 * (‖c t‖ * ‖L'‖) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_mul_le _ _) ?_)) ?_)
            · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
              gcongr
              exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
              gcongr
              exact norm_mul_le _ _
        _ ≤ k * (5 ^ w.length * K' * t ^ 2) + t ^ 2 * (k * (w.length * K') + k * K') +
            t ^ 2 * (k * (w.length * K')) := by
            gcongr
            · exact hf t ht
            · exact hc t ht
            · exact hc t ht
        _ = k * K' * t ^ 2 * (5 ^ w.length + (2 * w.length + 1)) := by ring
        _ ≤ k * K' * t ^ 2 * (5 ^ w.length + 4 * 5 ^ w.length) := by gcongr
        _ = 5 ^ (w.length + 1) * (k * K') * t ^ 2 := by ring

/-! ### The shape of the words of a nested difference chain -/

omit [CompleteSpace F] in
theorem length_wordDelta (κ : V) (w : List (V × (F →L[ℂ] F))) :
    (wordDelta γ κ w).length = w.length := by
  induction w with
  | nil => rfl
  | cons p w ih => obtain ⟨q, B⟩ := p; simp [wordDelta, ih]

omit [CompleteSpace F] in
theorem length_of_mem_wordDelta {κ : V} {w w' : List (V × (F →L[ℂ] F))}
    (h : w' ∈ wordDelta γ κ w) : w'.length = w.length + 1 := by
  induction w generalizing w' with
  | nil => simp [wordDelta] at h
  | cons p w ih =>
    obtain ⟨q, B⟩ := p
    simp only [wordDelta, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨w'', hw'', rfl⟩
    · simp [wordShift]
    · simp [ih hw'']

omit [CompleteSpace F] in
theorem norm_fst_le_of_mem_wordDelta {κ : V} {r : ℝ} {w w' : List (V × (F →L[ℂ] F))}
    (hw : ∀ p ∈ w, ‖p.1‖ ≤ r) (h : w' ∈ wordDelta γ κ w) : ∀ p ∈ w', ‖p.1‖ ≤ r + ‖κ‖ := by
  induction w generalizing w' with
  | nil => simp [wordDelta] at h
  | cons p w ih =>
    obtain ⟨q, B⟩ := p
    have hq : ‖q‖ ≤ r := hw (q, B) (by simp)
    have hw' : ∀ p ∈ w, ‖p.1‖ ≤ r := fun p hp ↦ hw p (by simp [hp])
    simp only [wordDelta, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨w'', hw'', rfl⟩
    · intro p hp
      simp only [List.mem_cons, wordShift, List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨p', hp', rfl⟩
      · simp only; linarith [norm_nonneg κ]
      · exact (norm_add_le _ _).trans (by linarith)
      · exact (norm_add_le _ _).trans (by linarith [hw' p' hp'])
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp only; linarith [norm_nonneg κ]
      · exact ih hw' hw'' p hp

theorem IsCliffordFamily.prod_norm_snd_le_of_mem_wordDelta (hγ : IsCliffordFamily γ) {κ : V}
    {w w' : List (V × (F →L[ℂ] F))} (h : w' ∈ wordDelta γ κ w) :
    (w'.map fun p ↦ ‖p.2‖).prod ≤ (w.map fun p ↦ ‖p.2‖).prod * (2 * Real.pi * ‖κ‖) := by
  have h0 : ∀ l : List (V × (F →L[ℂ] F)), 0 ≤ (l.map fun p ↦ ‖p.2‖).prod := fun l ↦
    List.prod_nonneg fun x hx ↦ by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  induction w generalizing w' with
  | nil => simp [wordDelta] at h
  | cons p w ih =>
    obtain ⟨q, B⟩ := p
    simp only [wordDelta, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨w'', hw'', rfl⟩
    · have hs : ((wordShift κ w).map fun p ↦ ‖p.2‖) = w.map fun p ↦ ‖p.2‖ := by
        simp [wordShift, Function.comp_def]
      simp only [List.map_cons, List.prod_cons, hs]
      have h1 := mul_le_mul_of_nonneg_right (norm_gaugeVertex_le hγ κ)
        (mul_nonneg (norm_nonneg B) (h0 w))
      linarith
    · simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hw'') (norm_nonneg B)

omit [CompleteSpace F] in
theorem length_of_mem_chainWords {L : List (V × (F →L[ℂ] F))} {w : List (V × (F →L[ℂ] F))}
    (h : w ∈ chainWords γ L) : w.length = 2 * L.length + 1 := by
  induction L generalizing w with
  | nil => simp [chainWords] at h; simp [h]
  | cons a L ih =>
    obtain ⟨κ, X⟩ := a
    simp only [chainWords, List.mem_map, List.mem_flatMap] at h
    obtain ⟨w', ⟨w₀, hw₀, hw'⟩, rfl⟩ := h
    simp [length_of_mem_wordDelta hw', ih hw₀]
    ring

omit [CompleteSpace F] in
theorem norm_fst_le_of_mem_chainWords {L : List (V × (F →L[ℂ] F))}
    {w : List (V × (F →L[ℂ] F))} (h : w ∈ chainWords γ L) :
    ∀ p ∈ w, ‖p.1‖ ≤ (L.map fun p ↦ ‖p.1‖).sum := by
  induction L generalizing w with
  | nil => simp [chainWords] at h; simp [h]
  | cons a L ih =>
    obtain ⟨κ, X⟩ := a
    simp only [chainWords, List.mem_map, List.mem_flatMap] at h
    obtain ⟨w', ⟨w₀, hw₀, hw'⟩, rfl⟩ := h
    intro p hp
    have hR : 0 ≤ (L.map fun p ↦ ‖p.1‖).sum :=
      List.sum_nonneg fun x hx ↦ by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [norm_zero, List.map_cons, List.sum_cons]; positivity
    · have := norm_fst_le_of_mem_wordDelta (ih hw₀) hw' p hp
      simp only [List.map_cons, List.sum_cons]; linarith

theorem IsCliffordFamily.prod_norm_snd_le_of_mem_chainWords (hγ : IsCliffordFamily γ)
    {L : List (V × (F →L[ℂ] F))} {w : List (V × (F →L[ℂ] F))} (h : w ∈ chainWords γ L) :
    (w.map fun p ↦ ‖p.2‖).prod ≤ (L.map fun p ↦ ‖p.2‖ * (2 * Real.pi * ‖p.1‖)).prod := by
  induction L generalizing w with
  | nil =>
    simp [chainWords] at h
    simp only [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact norm_id_le
  | cons a L ih =>
    obtain ⟨κ, X⟩ := a
    simp only [chainWords, List.mem_map, List.mem_flatMap] at h
    obtain ⟨w', ⟨w₀, hw₀, hw'⟩, rfl⟩ := h
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg X)
    calc (w'.map fun p ↦ ‖p.2‖).prod ≤ (w₀.map fun p ↦ ‖p.2‖).prod * (2 * Real.pi * ‖κ‖) :=
          hγ.prod_norm_snd_le_of_mem_wordDelta hw'
      _ ≤ (L.map fun p ↦ ‖p.2‖ * (2 * Real.pi * ‖p.1‖)).prod * (2 * Real.pi * ‖κ‖) := by
          gcongr; exact ih hw₀
      _ = _ := by ring

/-! ### The second-order expansion of the nested difference chain -/

/-- The constant `(4 (1 + 2π R)² (1 + R))^{2n+1} ∏ ‖X‖ 2π ‖κ‖` of a list of `n` legs,
`R = ∑ ‖κ‖`. -/
noncomputable def chainConst (L : List (V × (F →L[ℂ] F))) : ℝ :=
  (4 * (1 + 2 * Real.pi * (L.map fun p ↦ ‖p.1‖).sum) ^ 2 *
    (1 + (L.map fun p ↦ ‖p.1‖).sum)) ^ (2 * L.length + 1) *
      (L.map fun p ↦ ‖p.2‖ * (2 * Real.pi * ‖p.1‖)).prod

theorem IsCliffordFamily.wordWeight_le_chainConst (hγ : IsCliffordFamily γ)
    {L : List (V × (F →L[ℂ] F))} {w : List (V × (F →L[ℂ] F))} (h : w ∈ chainWords γ L) :
    wordWeight w ≤ chainConst L := by
  set R := (L.map fun p ↦ ‖p.1‖).sum
  have hR := norm_fst_le_of_mem_chainWords h
  have hlen := length_of_mem_chainWords h
  have hsplit : wordWeight w = (w.map fun p ↦ ‖p.2‖).prod *
      (w.map fun p ↦ 4 * (1 + 2 * Real.pi * ‖p.1‖) ^ 2 * (1 + ‖p.1‖)).prod := by
    rw [wordWeight, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    ring
  have h1 : (w.map fun p ↦ 4 * (1 + 2 * Real.pi * ‖p.1‖) ^ 2 * (1 + ‖p.1‖)).prod ≤
      (4 * (1 + 2 * Real.pi * R) ^ 2 * (1 + R)) ^ w.length :=
    List.prod_map_le_pow_length _ _ (fun p _ ↦ by positivity) fun p hp ↦ by
      have := hR p hp
      have := norm_nonneg p.1
      gcongr
  have h0 : 0 ≤ (w.map fun p ↦ ‖p.2‖).prod :=
    List.prod_nonneg fun x hx ↦ by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  have hR0 : 0 ≤ R := List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
  rw [hsplit, chainConst, ← hlen, mul_comm]
  exact mul_le_mul h1 (hγ.prod_norm_snd_le_of_mem_chainWords h) h0 (by positivity)

/-- **The second-order expansion of the nested difference chain**: for an even number `n` of
legs and `|t| ≤ 1`, `δ(t κ) + δ(-t κ) = 2 tⁿ ∑_w w₀ + O(t^{n+2})`, with the explicit
constant `#words · 2 · 5^{2n+1} · chainConst L` and the decay `(2 (1 + ‖v‖)⁻¹)^{2n+1}`. -/
theorem IsCliffordFamily.norm_diracDeltaChain_add_neg_sub_le (hγ : IsCliffordFamily γ)
    (L : List (V × (F →L[ℂ] F))) (hL : Even L.length) (v : V) {t : ℝ} (ht : |t| ≤ 1) :
    ‖diracDeltaChain γ 1 (legScale t L) v + diracDeltaChain γ 1 (legScale (-t) L) v -
        (2 * (t : ℂ) ^ L.length) • ((chainWords γ L).map fun w ↦ diracWord γ 1 0 w v).sum‖ ≤
      (chainWords γ L).length * (2 * 5 ^ (2 * L.length + 1) * chainConst L) *
        (2 * (1 + ‖v‖)⁻¹) ^ (2 * L.length + 1) * t ^ (L.length + 2) := by
  set n := L.length
  set ρ := 2 * (1 + ‖v‖)⁻¹
  rw [hγ.diracDeltaChain_legScale one_ne_zero, hγ.diracDeltaChain_legScale one_ne_zero,
    Complex.ofReal_neg, hL.neg_pow]
  have hsum : (t : ℂ) ^ n • ((chainWords γ L).map fun w ↦ diracWord γ 1 t w v).sum +
      (t : ℂ) ^ n • ((chainWords γ L).map fun w ↦ diracWord γ 1 (-t) w v).sum -
      (2 * (t : ℂ) ^ n) • ((chainWords γ L).map fun w ↦ diracWord γ 1 0 w v).sum =
      (t : ℂ) ^ n • ((chainWords γ L).map fun w ↦ diracWord γ 1 t w v +
        diracWord γ 1 (-t) w v - (2 : ℂ) • diracWord γ 1 0 w v).sum := by
    have hs2 : ((chainWords γ L).map fun w ↦ (2 : ℂ) • diracWord γ 1 0 w v).sum =
        (2 : ℂ) • ((chainWords γ L).map fun w ↦ diracWord γ 1 0 w v).sum := by
      rw [List.smul_sum, List.map_map]; rfl
    rw [← List.sum_map_sub_sum_map, List.sum_map_add, hs2, smul_sub, smul_add, mul_smul,
      smul_comm (2 : ℂ)]
  rw [hsum, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ∀ w ∈ chainWords γ L, ‖diracWord γ 1 t w v + diracWord γ 1 (-t) w v -
      (2 : ℂ) • diracWord γ 1 0 w v‖ ≤ 2 * 5 ^ (2 * n + 1) * chainConst L * ρ ^ (2 * n + 1) *
        t ^ 2 := by
    intro w hw
    obtain ⟨L', -, -, hE⟩ := hγ.exists_norm_diracWord_sub_le w v
    have h1 := hE t ht
    have h2 := hE (-t) (by rwa [abs_neg])
    have hlen := length_of_mem_chainWords hw
    have hww := hγ.wordWeight_le_chainConst hw
    rw [hlen] at h1 h2
    have e : diracWord γ 1 t w v + diracWord γ 1 (-t) w v - (2 : ℂ) • diracWord γ 1 0 w v =
        (diracWord γ 1 t w v - diracWord γ 1 0 w v - (t : ℂ) • L') +
          (diracWord γ 1 (-t) w v - diracWord γ 1 0 w v - ((-t : ℝ) : ℂ) • L') := by
      rw [Complex.ofReal_neg, neg_smul, two_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hρ : 0 ≤ ρ ^ (2 * n + 1) := by positivity
    have hw0 := wordWeight_nonneg w
    calc _ ≤ 5 ^ (2 * n + 1) * (wordWeight w * ρ ^ (2 * n + 1)) * t ^ 2 +
          5 ^ (2 * n + 1) * (wordWeight w * ρ ^ (2 * n + 1)) * (-t) ^ 2 := add_le_add h1 h2
      _ = 2 * 5 ^ (2 * n + 1) * wordWeight w * ρ ^ (2 * n + 1) * t ^ 2 := by ring
      _ ≤ 2 * 5 ^ (2 * n + 1) * chainConst L * ρ ^ (2 * n + 1) * t ^ 2 := by gcongr
  calc |t| ^ n * ‖((chainWords γ L).map fun w ↦ diracWord γ 1 t w v +
        diracWord γ 1 (-t) w v - (2 : ℂ) • diracWord γ 1 0 w v).sum‖
      ≤ |t| ^ n * ((chainWords γ L).length *
          (2 * 5 ^ (2 * n + 1) * chainConst L * ρ ^ (2 * n + 1) * t ^ 2)) := by
        gcongr
        exact List.norm_sum_map_le_length_mul _ _ hterm
    _ = _ := by
        rw [hL.pow_abs, pow_add]
        ring

end ContinuousLinearMap
