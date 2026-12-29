/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowAccumulatedDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLocalBound

/-!
# The level family of the probe and locality to the probe cubes

Three steps of the proof of eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18240–18339).

* **S3 at the chamber determinant term** (l.18260–18262, "By locality only polymers containing a
  cube of `𝒬_j` contribute to eq:interacting-P-telescope"): a theorem, at the window data of the
  step. `E^d_k(X, ·)` reads only the links based in the cubes of `X`
  (`chamberDeterminantTerm_congr_of_cubeIndex`, stronger than "bonds meeting `X`"), so a polymer
  that contains no cube of `𝒬_j` (the cubes of the endpoints of the supporting bonds of `B`, the
  set of `card_probeCubes_le`) has `E^det_k(X, t B) = 0`
  (`externalDeterminant_chamberDeterminantTerm_smul_eq_zero_of_disjoint`), and the sum over any
  family of polymers is the sum over those meeting `𝒬_j`
  (`sum_filter_externalDeterminant_chamberDeterminantTerm_smul_eq_sum`).
* **The level family** (eq:interacting-connection-rescaling l.17110, `a^{[j]} = L^{-i/2} a^{[k_*]}`
  in level units, `i = k_* - j`): on the sides `K'_j = chamberFlowSide L m T K j` of the flow, every
  family obeying `a_j = (a_{j+1})_L` below `k` (the one-step scaling `connectionScale` read through
  the identification of the step's output torus with the next level's torus, the hypothesis form of
  `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`) is
  `a_j = L^{(k - j)/2} a_k` read on the level-`k` torus (`levelFamily_apply_eq_rpow_mul`); the
  family given by that formula obeys the relation (`exists_levelFamily_eq_rpow_mul`); at a stop
  field `a_k = t ĉ`, `a_j = t B_j` with the level probe `B_j = L^{(k - j)/2} ĉ` of
  `mul_sqrt_mul_abs_rescaledProbe_sub_le` (`levelFamily_apply_eq_mul_rescaledProbe`). All level
  tori have the same number of sites (`pow_mul_chamberFlowSide_eq`).
* **One fermion threshold** (QED3.tex 31a47c5 l.18260–18313): the local bound
  eq:interacting-local-constant-removal at the chamber determinant term with one threshold
  constant `a = max a₁ a₂` in place of the two of
  `exists_chargeCeiling_norm_chamberDeterminantTerm_sub_le_localConstantRemoval`
  (`fermionThreshold_mono`); a REDUCTION on the same two premises, named first in its docstring.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Locality

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **S3 at the chamber determinant term** (QED3.tex 31a47c5 l.18260–18262): at the window data
(odd `L`, `L ∣ M`, `M / L` odd, `4 L < M`, `3 M + L ≤ L M K'`), at every level `k`, every character
and every mass, a polymer `X` disjoint from the cubes `𝒬_j` of the endpoints of the supporting
bonds of a real probe `B` has `E^det_k(X, t B) = E^d_k(X, t B) - E^d_k(X, 0) = 0`: `t B` vanishes
on every link based in a cube of `X`. -/
theorem externalDeterminant_chamberDeterminantTerm_smul_eq_zero_of_disjoint (hL : Odd L)
    (hLM : L ∣ M) (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K'))
    (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ) (t : ℂ)
    {X : Finset (Fin 3 → ZMod (L * K'))}
    (hX : Disjoint X (((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
      ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (cubeIndex (L ^ k * M) (L * K')))) :
    externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X
      (t • fun l ↦ (B l : ℂ)) = 0 := by
  rw [externalDeterminant, sub_eq_zero]
  refine chamberDeterminantTerm_congr_of_cubeIndex hL hLM hoddM h4 h3 k m q αχ X fun l hl ↦ ?_
  have hB : B l = 0 := by
    by_contra hne
    exact Finset.disjoint_left.1 hX hl (Finset.mem_image.2 ⟨l.site, Finset.mem_filter.2
      ⟨Finset.mem_univ _, l.dir, Or.inl hne⟩, rfl⟩)
  simp only [Pi.smul_apply, smul_eq_mul, hB, Complex.ofReal_zero, mul_zero, Pi.zero_apply]

/-- **The polymer sum sees only the polymers meeting `𝒬_j`** (QED3.tex 31a47c5 l.18260–18262 in
eq:interacting-P-telescope): at the window data, for every finite family `𝒳` of polymers, the sum
of `E^det_k(X, t B)` over the members meeting the cubes `𝒬_j` of `B` is the sum over `𝒳`. -/
theorem sum_filter_externalDeterminant_chamberDeterminantTerm_smul_eq_sum (hL : Odd L)
    (hLM : L ∣ M) (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K'))
    (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ) (t : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    ∑ X ∈ 𝒳 with ¬Disjoint X (((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter
        fun x ↦ ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (cubeIndex (L ^ k * M) (L * K'))),
        externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X (t • fun l ↦ (B l : ℂ)) =
      ∑ X ∈ 𝒳, externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X
        (t • fun l ↦ (B l : ℂ)) :=
  Finset.sum_filter_of_ne fun _ _ hX hd ↦
    hX (externalDeterminant_chamberDeterminantTerm_smul_eq_zero_of_disjoint hL hLM hoddM h4 h3 k
      m q αχ B t hd)

end Locality

section LevelFamily

/-- **Three readings of the links across equal torus sides compose to one** (no printed line: the
identification of equal tori). -/
theorem linkCongr_siteCast_linkCongr_siteCast_symm {ι : Type*} {T₀ T₁ T₂ T₃ : ℕ} (r : T₁ = T₀)
    (e : T₁ = T₂) (h' : T₂ = T₃) (h : T₀ = T₃) (l : LatticeLink (ι → ZMod T₀) ι) :
    LatticeLink.congr (siteCast h') (Equiv.refl ι) (LatticeLink.congr (siteCast e) (Equiv.refl ι)
      ((LatticeLink.congr (siteCast r) (Equiv.refl ι)).symm l)) =
      LatticeLink.congr (siteCast h) (Equiv.refl ι) l := by
  subst r e h'
  rw [linkCongr_siteCast_symm_rfl]
  simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]

/-- **The exponent of one more step** (`e_{j+1} = L^{1/2} e_j` read on the probe):
`L^{1/2} L^{(k - (j+1))/2} = L^{(k - j)/2}`. -/
theorem rpow_half_mul_rpow_sub_succ_div_two {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    L ^ (1 / 2 : ℝ) * L ^ (((k : ℝ) - ((j + 1 : ℕ) : ℝ)) / 2) = L ^ (((k : ℝ) - j) / 2) := by
  rw [← Real.rpow_add hL]
  congr 1
  push_cast
  ring

/-- **All level tori of the flow have the same sites** (QED3.tex 31a47c5 l.13395–13420:
`η_j ℓ_j` is the fine side at every level): on the sides `K'_j = chamberFlowSide L m T K j`, with
`j + 1 ≤ K` and `m + 2 ≤ T + (K - (j + 1))` below `k`, the level-`j` torus `L^j L M K'_j`
(`M = L^m`) is the level-`k` torus for every `j ≤ k`. -/
theorem pow_mul_chamberFlowSide_eq (L m T K : ℕ) {k : ℕ}
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) {j : ℕ} (hj : j ≤ k) :
    L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : j = 0 := by omega
    rfl
  · obtain ⟨h1, h2⟩ := hlev (k - 1) (by omega)
    have e : ∀ i a : ℕ, L ^ i * (L * (L ^ m * L ^ a)) = L ^ (i + 1 + m + a) := fun i a ↦ by
      ring
    unfold chamberFlowSide
    rw [e, e]
    congr 1
    omega

/-- **The level family of the flow is the rescaled stop field** (QED3.tex 31a47c5
eq:interacting-connection-rescaling l.17110 with l.17934–17936: `a^{[j]} = L^{-i/2} a^{[k_*]}`,
`i = k - j`, in level units; in link variables on the fine sites the factor is `L^{(k-j)/2}`). On
the sides `K'_j = chamberFlowSide L m T K j` below `k` (`j + 1 ≤ K`, `m + 2 ≤ T + (K - (j+1))`), if
a family obeys `a_j = (a_{j+1})_L` for `j < k` — `connectionScale` of `a_{j+1}` read on the
step's output torus through `siteCast` (the hypothesis form of
`exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`) — then for every
`j ≤ k` and every identification `h` of the level-`j` torus with the level-`k` torus,
`a_j(l) = L^{(k - j)/2} a_k(l read through h)`. -/
theorem levelFamily_apply_eq_rpow_mul (L m T K : ℕ) [NeZero L] (k : ℕ)
    (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    (j : ℕ) (hj : j ≤ k)
    (h : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (l : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3)) :
    a j l = (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
      a k (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  obtain ⟨n, hn⟩ : ∃ n, j + n = k := ⟨k - j, by omega⟩
  induction n generalizing j with
  | zero =>
    obtain rfl : j = k := by omega
    rw [sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]
    congr 1
    obtain ⟨x, μ⟩ := l
    simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
  | succ n ih =>
    have hjk : j < k := by omega
    have h1 := pow_mul_chamberFlowSide_eq L m T K hlev (Nat.succ_le_of_lt hjk)
    rw [ha j hjk]
    simp only [connectionScale]
    rw [ih (j + 1) (by omega) h1 _ (by omega), ← mul_assoc (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ),
      ← Complex.ofReal_mul,
      rpow_half_mul_rpow_sub_succ_div_two hL0, linkCongr_siteCast_linkCongr_siteCast_symm (h := h)]

/-- **The rescaled stop field is a level family** (QED3.tex 31a47c5
eq:interacting-connection-rescaling l.17110): on the sides of the flow below `k`, for every field
`c` on the level-`k` torus there is a family obeying the hypothesis `a_j = (a_{j+1})_L` of
`levelFamily_apply_eq_rpow_mul` below `k` with `a_j(l) = L^{(k - j)/2} c(l read through h)` for
every identification `h` of the level-`j` torus with the level-`k` torus (at `j = k`, `a_k = c`). -/
theorem exists_levelFamily_eq_rpow_mul (L m T K : ℕ) [NeZero L] (k : ℕ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℂ) :
    ∃ a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ,
      (∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
        ((fun l : LatticeLink
            (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
          a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
            (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
          0)).1) ∧
      ∀ j (h : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
        (l : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3)),
        a j l = (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          c (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  refine ⟨fun j l ↦ if h : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
      (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
        c (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l) else 0,
    fun j hj ↦ ?_, fun j h l ↦ dite_eq_left h⟩
  have hj0 := pow_mul_chamberFlowSide_eq L m T K hlev hj.le
  have hj1 := pow_mul_chamberFlowSide_eq L m T K hlev (Nat.succ_le_of_lt hj)
  funext l
  simp only [connectionScale]
  rw [dite_eq_left hj0, dite_eq_left hj1, ← mul_assoc (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ),
    ← Complex.ofReal_mul,
    rpow_half_mul_rpow_sub_succ_div_two hL0, linkCongr_siteCast_linkCongr_siteCast_symm (h := hj0)]

/-- **At a stop field `t ĉ` the level family is `t B_j`** with the level probe
`B_j = L^{(k - j)/2} ĉ` of `mul_sqrt_mul_abs_rescaledProbe_sub_le` read on the level-`j` torus
(QED3.tex 31a47c5 l.18245, `B_j = e^{-1} â_c^{[j]}`, the factor `e^{-1}` in `ĉ`): under the
hypotheses of `levelFamily_apply_eq_rpow_mul` with `a_k = t ĉ` for a real `ĉ`,
`a_j(l) = t B_j(l)`. -/
theorem levelFamily_apply_eq_mul_rescaledProbe (L m T K : ℕ) [NeZero L] (k : ℕ)
    (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    (t : ℂ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hk : a k = fun l ↦ t * (ĉ l : ℂ)) (j : ℕ) (hj : j ≤ k)
    (h : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (l : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3)) :
    a j l = t * (((L : ℝ) ^ (((k : ℝ) - j) / 2) *
      ĉ (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l) : ℝ) : ℂ) := by
  rw [levelFamily_apply_eq_rpow_mul L m T K k a hlev ha j hj h l, hk, Complex.ofReal_mul]
  ring

end LevelFamily

section OneThreshold

/-- **eq:interacting-local-constant-removal at the chamber determinant term with ONE fermion
threshold** (QED3.tex 31a47c5 l.18260–18313; one threshold constant for two), REDUCTION.
PREMISES, named first, as in
`exists_chargeCeiling_norm_chamberDeterminantTerm_sub_le_localConstantRemoval`:
eq:interacting-determinant-input on the ball (`‖E_k^d(X, A)‖ ≤ C_d M³ e^{-(κ+1) d_M(X)}` whenever
`L^k |A|_∞ < e^{-1+ε}`, l.17951–17955; at the chamber term, real characters:
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`) and
eq:interacting-probe-derivative
in the form `e (L^{2k} G) ≤ a_j² a_*^{-3/2} C_β`. The two fermion thresholds of that statement
(the constants of the carrier's analyticity and gauge identity theorems) are replaced by one, at
the larger constant `a = max a₁ a₂` (`fermionThreshold_mono`); the charge ceiling is the same.
Conclusion:
`|E_k^d(X, t B) - E_k^d(X, 0)| ≤ 18 C_d M⁵ C_β² (d + 3)² e^{-(κ+1)d} |t|² e^{-2ε} a_j⁴ a_*^{-3}`. -/
theorem exists_fermionThreshold_norm_chamberDeterminantTerm_sub_le_localConstantRemoval {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ∀ Cd κ : ℝ,
      (∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < e ^ (-1 + ε)) →
        ‖chamberDeterminantTerm ρ L M K' k m e αχ X A‖ ≤
          Cd * (M : ℝ) ^ 3 * Real.exp (-(κ + 1) * Polymer.size (L * K') X)) →
      0 ≤ Cd →
      2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3)) <
        ((L ^ k * (L * (M * K')) : ℕ) : ℝ) →
      ∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ) (G : ℝ),
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))),
        |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ G) → 0 < G →
      ∀ aj as Cβ : ℝ, e * (((L ^ k : ℕ) : ℝ) ^ 2 * G) ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ →
      0 ≤ as →
      ∀ t : ℂ, (∀ l, ((L ^ k : ℕ) : ℝ) * ‖t * (B l : ℂ)‖ < e ^ (-1 + ε)) →
      ‖chamberDeterminantTerm ρ L M K' k m e αχ X (t • fun l ↦ (B l : ℂ)) -
          chamberDeterminantTerm ρ L M K' k m e αχ X 0‖ ≤
        18 * Cd * (M : ℝ) ^ 5 * Cβ ^ 2 * (Polymer.size (L * K') X + 3) ^ 2 *
          Real.exp (-(κ + 1) * Polymer.size (L * K') X) * ‖t‖ ^ 2 * e ^ (-2 * ε) * aj ^ 4 *
          as ^ (-3 : ℝ) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_norm_chamberDeterminantTerm_sub_le_localConstantRemoval hρ hρ1 L hL hL5
      hε hαh0 hαh1
  have hCV : (0 : ℝ) ≤ 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  exact ⟨max a₁ a₂, le_max_of_le_left ha₁, ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr ↦
    H M K' hLM hoddM h4 ((fermionThreshold_mono hCV ha₁ (le_max_left _ _)).trans hthr)
      ((fermionThreshold_mono hCV ha₂ (le_max_right _ _)).trans hthr)⟩

end OneThreshold

end AbelianGauge
