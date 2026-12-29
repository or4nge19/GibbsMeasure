/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeProperties

/-!
# The logarithm of the transport along one axial word from a link bound: CMP 99a (1.71)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), (1.71), PDF p. 88: "Using (130) and (1.69) we obtain
`|(1/i) log(R̄ⁿ_{0,x_{n+1}} Ū̄₁ⁿ)(Γ_{x_{n+1},x})| ≦ |Q_n(U₀,ηA)|(Γ_{x_{n+1},x}) +
O((|Q_n(U₀,ηA)|(Γ_{x_{n+1},x}))²) < 2B₁(α₀+α₁)L^{n−j}dL + O((2B₁(α₀+α₁)L^{n−j}dL)²) ≦
4dB₁(α₀+α₁)L^{n+1−j}` for `α₀ + α₁` sufficiently small", at the average of CMP 98 (one axial
word `Γ_{x_{n+1},x}` per offset, CMP 98 (2), PDF p. 17) and at the unit background (`R̄₀ = 1`);
then the existence and uniqueness of the gauge of CMP 98 (106) with the bounds (1.72)–(1.73)
(`existsUnique_determination_and_norm_le_of_geometric`) with its premise (1.71) given by the first
statement.

**Reductions; the premise of both, named first, is the link bound `‖W(b) - 1‖ ≤ ε` of the field.**
In the print that bound is (1.69) (PDF p. 88: "`U₁ = e^{iηA}`, `|A| < B₁(α₀+α₁)(L^jη)⁻¹` on
`Ω_j`") carried to the level `n` by CMP 98 (130) (PDF pp. 39–40) at the new averages (89)–(91)
of the axial words; at these contours it is not composed here
(`exists_norm_towerNewAverage_twistField_one_sub_one_le` gives it at the contours of CMP 109
(0.4)). Weaker than the print, said first: arbitrary unitary fields (the new averages (89)–(91)
are not composed); in the second statement the link bound on every link of every level; the
linear term `Q_n` of the print is not identified (the logarithm is bounded by twice the bound of
`‖T - 1‖`); the constants `ρ`, `ρ₀` are existential (the print's "sufficiently small"); the
constant of (1.72)–(1.73) is that of `existsUnique_determination_and_norm_le_of_geometric`, not the
print's `16dB₁(α₀+α₁)`.

* `exists_norm_localLog_pathHolonomy_axialWord_le`: there is `ρ > 0`, of `A` only, such that on
  every torus, at every site `y`, every duplicate-free ordering `o` and every offset
  `q ∈ blockOffsets L`, if the links of `axialWord o q` from `y` are within `ε ≥ 0` of `1` and
  `d L ε < ρ`, the transport `T` along the word has `exp (log T) = T` and `‖log T‖ ≤ 2 d L ε`:
  at `ε = 2B₁(α₀+α₁)L^{n−j}` the print's bound `4dB₁(α₀+α₁)L^{n+1−j}`.
* `exists_existsUnique_determination_and_norm_le_of_linkBound`: there is `ρ₀ > 0` such that at
  the unit background, if the level fields `W (m + 1)` are within `a ρᵐ` of `1` on every link,
  `0 ≤ ρ < 1` and `d L a < ρ₀`, exactly one gauge has (81) and (108), and its averages on every
  level `i ≤ K` are within `exp (2 e^{a′} a′ / (1 − ρ)) − 1` of `1`, `a′ = 2 d L a`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION: its premise, named first, is the link bound `‖V(b) - 1‖ ≤ ε` on the links of the
axial word, in the print (1.69) carried to the level by CMP 98 (130) at the new averages of the
axial words (CMP 99a PDF p. 88), not composed here. The statement holds at every unitary field;
the tier names its use. Weaker than the print: an arbitrary unitary field (the new averages
(89)–(91) are not composed); the linear term `Q_n` is not identified; `ρ` is existential.
**CMP 99a (1.71) at the average of CMP 98 (one axial word per offset)** (PDF p. 88): there is
`ρ > 0`, chosen before the torus, the ordering, the field, the site and the offset (it depends on
`A` only), such that if `o` is duplicate-free, `q ∈ blockOffsets L`, the links of `axialWord o q`
from `y` are within `ε ≥ 0` of `1` and `d L ε < ρ`, the transport `T` along the word has
`exp (log T) = T` and `‖log T‖ ≤ 2 d L ε` (`norm_pathHolonomy_sub_one_le`, `length_axialWord_le`,
`exists_exp_localLog_eq_of_norm_sub_one_lt`); at `ε = 2B₁(α₀+α₁)L^{n−j}` the bound is the
print's `4dB₁(α₀+α₁)L^{n+1−j}`. -/
theorem exists_norm_localLog_pathHolonomy_axialWord_le :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {L M : ℕ} {o : List ι}, o.Nodup →
      ∀ (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (y : ι → ZMod (L * M)),
      ∀ q ∈ blockOffsets (ι := ι) L, ∀ ε : ℝ, 0 ≤ ε → (Fintype.card ι * L : ℝ) * ε < ρ →
      (∀ l ∈ pathLinks (Pi.single · 1) y (axialWord o q),
        ‖((V l : unitary A) : A) - 1‖ ≤ ε) →
      NormedSpace.exp (localLog ℂ A
          ((pathHolonomy (Pi.single · 1) V y (axialWord o q) : unitary A) : A)) =
        ((pathHolonomy (Pi.single · 1) V y (axialWord o q) : unitary A) : A) ∧
      ‖localLog ℂ A ((pathHolonomy (Pi.single · 1) V y (axialWord o q) : unitary A) : A)‖ ≤
        2 * ((Fintype.card ι * L : ℝ) * ε) := by
  obtain ⟨δ, hδ, h⟩ := exists_exp_localLog_eq_of_norm_sub_one_lt A
  refine ⟨δ, hδ, fun {L M o} ho V y q hq ε hε hερ hV ↦ ?_⟩
  have hn : ∀ ν, (q ν).natAbs ≤ L := fun ν ↦ by
    obtain ⟨h₁, h₂⟩ := mem_blockOffsets.1 hq ν
    omega
  have hlen : ((axialWord o q).length : ℝ) ≤ (Fintype.card ι * L : ℝ) := by
    exact_mod_cast length_axialWord_le ho hn
  have hT : ‖((pathHolonomy (Pi.single · 1) V y (axialWord o q) : unitary A) : A) - 1‖ ≤
      (Fintype.card ι * L : ℝ) * ε :=
    (norm_pathHolonomy_sub_one_le (U := V) (e := (Pi.single · 1)) (x := y)
      (w := axialWord o q) hV).trans (mul_le_mul_of_nonneg_right hlen hε)
  obtain ⟨h1, h2⟩ := h _ (hT.trans_lt hερ)
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hT zero_le_two)⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION, NOT counted as CMP 99a (1.71), (1.72) or (1.73). Premise, named first: the link bound
`‖W(b) - 1‖ ≤ a ρᵐ` of the level fields `W (m + 1)` on every link, `0 ≤ ρ < 1`, `d L a < ρ₀` —
in the print (1.69) carried to the level by CMP 98 (130) at the new averages of the axial words
(CMP 99a PDF p. 88: `m = j − 1 − n`, `ρ = L⁻¹`, `a = 2B₁(α₀+α₁)L⁻¹`), not composed here. The
background `W₀` is `1` by hypothesis. Weaker than the print: arbitrary unitary level fields; the
link bound on every link of every level `m + 1`; the constant `exp (2 e^{a′} a′ / (1 − ρ)) − 1`,
`a′ = 2 d L a`, in place of the print's `16dB₁(α₀+α₁)`; otherwise as
`existsUnique_determination_and_norm_le_of_geometric` (the whole torus; (108) in the place of the
axial gauge of `U₁^{v}`; a gauge is unit-valued, not shown unitary; the carrier's centre in the
place of the base point of the block). **The gauge of (106) and the bounds (1.72)–(1.73) with
(1.71) given by the link bound** (CMP 99a PDF p. 88): there is `ρ₀ > 0`, chosen before the torus,
the ordering, the depth and the fields (it depends on `A` only), such that
`existsUnique_determination_and_norm_le_of_geometric` holds at `W₀ = 1` with `a′ = 2 d L a`; its
premises `exp (log r) = r` and `‖log r‖ ≤ 2 d L a ρᵐ` are
`exists_norm_localLog_pathHolonomy_axialWord_le` at `ε = a ρᵐ`. -/
theorem exists_existsUnique_determination_and_norm_le_of_linkBound :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}, o.Nodup →
      (∀ μ, μ ∈ o) →
      ∀ (K : ℕ) (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A),
      W₀ = 1 → ∀ a ρ : ℝ, 0 ≤ a → 0 ≤ ρ → ρ < 1 → (Fintype.card ι * L : ℝ) * a < ρ₀ →
      (∀ (m : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι),
        ‖((W (m + 1) b : unitary A) : A) - 1‖ ≤ a * ρ ^ m) →
      ∃! v : (ι → ZMod (towerSize L N K)) → Aˣ,
        (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1 ∧
          ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
            relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
                (Unitary.toUnits ∘ W₀ (i + 1))
                (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                  (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
                (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
              Unitary.toUnits
                (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
                    (W (i + 1)) (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
                  (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
                    (W₀ (i + 1)) (torusBlockCenter L (towerSize L N i) z)
                    (axialWord o q))⁻¹)) ∧
          ∀ i, i ≤ K → ∀ x : ι → ZMod (towerSize L N i),
            ‖(finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) i v x : A) - 1‖ ≤
              Real.exp (2 * Real.exp (2 * ((Fintype.card ι * L : ℝ) * a)) *
                (2 * ((Fintype.card ι * L : ℝ) * a)) / (1 - ρ)) - 1 := by
  obtain ⟨ρ₀, hρ₀, H⟩ := exists_norm_localLog_pathHolonomy_axialWord_le (ι := ι) (A := A)
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro L N _ _ o ho ho' K W₀ W hW₀ a ρ ha hρ0 hρ1 hsmall hW
  subst hW₀
  have hd : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
  have key : ∀ (m : ℕ) (z : ι → ZMod (towerSize L N m)), ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A ((pathHolonomy (X := ι → ZMod (L * towerSize L N m))
          (Pi.single · 1) (W (m + 1)) (torusBlockCenter L (towerSize L N m) z)
          (axialWord o q) : unitary A) : A)) =
        ((pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) : unitary A) : A) ∧
      ‖localLog ℂ A ((pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
          (W (m + 1)) (torusBlockCenter L (towerSize L N m) z) (axialWord o q) :
            unitary A) : A)‖ ≤ 2 * ((Fintype.card ι * L : ℝ) * (a * ρ ^ m)) := by
    intro m z q hq
    have hpow : a * ρ ^ m ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hρ0 hρ1.le)
    exact H (L := L) (M := towerSize L N m) ho (W (m + 1))
      (torusBlockCenter L (towerSize L N m) z) q hq (a * ρ ^ m)
      (mul_nonneg ha (pow_nonneg hρ0 m))
      ((mul_le_mul_of_nonneg_left hpow hd).trans_lt hsmall) fun l _ ↦ hW m l
  have hr1 : ∀ (m : ℕ) (z : ι → ZMod (towerSize L N m)) (q : ι → ℤ),
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) =
        pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
            (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
          (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
            ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (m + 1))
            (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹ := by
    intro m z q
    rw [show pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
        ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (m + 1))
        (torusBlockCenter L (towerSize L N m) z) (axialWord o q) = 1 from
      pathHolonomy_one _ _ _, inv_one, mul_one]
  exact existsUnique_determination_and_norm_le_of_geometric (W₀ := 1) (W := W) o ho ho' K
    (lam := fun m ↦ 2 * ((Fintype.card ι * L : ℝ) * (a * ρ ^ m)))
    (a := 2 * ((Fintype.card ι * L : ℝ) * a)) (ρ := ρ) hρ0 hρ1
    (fun m ↦ mul_nonneg zero_le_two (mul_nonneg hd (mul_nonneg ha (pow_nonneg hρ0 m))))
    (fun m ↦ (by ring : 2 * ((Fintype.card ι * L : ℝ) * (a * ρ ^ m)) =
      2 * ((Fintype.card ι * L : ℝ) * a) * ρ ^ m).le)
    (fun m z q ↦ pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
      (W (m + 1)) (torusBlockCenter L (towerSize L N m) z) (axialWord o q))
    hr1 (fun m z q hq ↦ (key m z q hq).1) (fun m z q hq ↦ (key m z q hq).2)

end LatticeGauge
