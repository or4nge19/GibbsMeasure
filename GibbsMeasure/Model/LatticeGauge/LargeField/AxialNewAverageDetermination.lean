/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageCurlBallLink
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContourLogBound

/-!
# The gauge of (106) at the new averages of a field with (1.69): (1.71) derived

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), the proof of Theorem 4, PDF p. 88: the field `U₁ = e^{iηA}` with
(1.69), "`u₁` is determined uniquely in terms of `U₁` and is given by (106)", (1.70), "Using (130)
and (1.69) we obtain" (1.71), "hence" (1.72), and (1.73); CMP 98 (89)–(91), PDF p. 31, (106)–
(108), PDF p. 33, (130)–(131), PDF p. 38.

* `towerNewAverageUnits_one_toUnits_eq_of_norm_sub_one_le`: at the unit background, for every
  choice of contours with contours of at most `ℓ` steps, the new averages in the units of a unitary
  field are the carrier's unitary new averages on every level `j ∈ [i, K]`, once the new averages
  in the units of the levels `m ∈ (i, K]` are within `β m` of `1` with `2 (d + 1) L β m` and
  `ℓ β m` below a radius on which `log` is `i` times the argument.
* `exists_existsUnique_determination_axialWord_of_curlBall`: for a Hermitian field with links at
  most `η s` and curls at most `η² s` (the form of (1.69)), `L^K η ≤ 1` and `s` small, the new
  averages at one axial word per offset are unitary, and exactly one gauge has (81) and the
  relative transports (108) of those new averages, with its averages on every level within
  `exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1` of `1`, `a′ = 2 d C s`: the premise (1.71) of
  `exists_existsUnique_determination_and_norm_le_of_linkBound` is discharged by the link bound
  `exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall`.

**Weaker than the print, said first.** The whole torus (the print: `Ω_j`, (1.68)); the derived
system (81), (108) in the place of the axial gauge (64), (66), (67) of `U₁^{u}` (the step from the
axial gauge of a given gauge `u` to (108) and the identification of `u` with the solution are not
composed here); a gauge is unit-valued; the root average is CMP 109 (0.4) iterated, not CMP 98
(42); the constant `exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1` in place of `16dB₁(α₀+α₁)`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
Said first: the link bounds `β m` of the new averages in the units are premises on numbers, on ALL
links of the levels `m ∈ (i, K]`. **The new averages in the units are the carrier's, along the
tower, where they are near `1`** (CMP 98 (63), (89)–(91), PDF p. 31): at the unit background, for
every choice of contours `F` whose contours have at most `ℓ` steps and every unitary field `W`, if
`log` is `i` times the argument on the ball of radius `ρ` about `1` and the new averages in the
units of `W` of the levels `m ∈ (i, K]` are within `β m` of `1` on every link with
`2 (d + 1) L β m < ρ` and `ℓ β m < ρ`, then on every level `j ∈ [i, K]` the new average in the
units of `W` is the unitary new average of `W` (`coe_stepNewAverageUnits_toUnits` level by level:
the loops of the double-contour average have at most `2 (d + 1) L` links). -/
theorem towerNewAverageUnits_one_toUnits_eq_of_norm_sub_one_le
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {ℓ : ℕ}
    (hℓ : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ) {N K : ℕ}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ}
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    {i : ℕ} (β : ℕ → ℝ)
    (hβ : ∀ m, i < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ‖(towerNewAverageUnits F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Unitary.toUnits ∘ W) m l : A) - 1‖ ≤ β m)
    (hβρ : ∀ m, i < m → m ≤ K →
      (2 * (Fintype.card ι + 1) * L : ℝ) * β m < ρ ∧ (ℓ : ℝ) * β m < ρ) :
    ∀ j, i ≤ j → j ≤ K →
      towerNewAverageUnits F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (Unitary.toUnits ∘ W) j =
        Unitary.toUnits ∘ towerNewAverage F 1 W j := by
  intro j hij hj
  revert hij
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    rw [towerNewAverageUnits_self, towerNewAverage_of_le F 1 W le_rfl, levelFieldN_self]
  | of_succ j hjK ih =>
    intro hij
    have e := ih (by omega)
    have hlink : ∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        ‖((towerNewAverage F 1 W (j + 1) l : unitary A) : A) - 1‖ ≤ β (j + 1) := by
      intro l
      have h := hβ (j + 1) (by omega) (by omega) l
      rw [e, Function.comp_apply, Unitary.val_toUnits_apply] at h
      exact h
    obtain ⟨hρ1, hρ2⟩ := hβρ (j + 1) (by omega) (by omega)
    have hP : ∀ V : LatticeLink (ι → ZMod (L * towerSize L N j)) ι → unitary A, V = 1 →
        ∀ (y : ι → ZMod (L * towerSize L N j)) (w : List (ι × Bool)),
          pathHolonomy (Pi.single · 1) V y w = 1 := by
      rintro V rfl y w
      exact pathHolonomy_one _ _ _
    have hV : (levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (j + 1) : LatticeLink (ι → ZMod (L * towerSize L N j)) ι → unitary A) = 1 :=
      levelFieldN_one (j + 1)
    rw [towerNewAverageUnits_of_lt F 1 _ hjK, e, towerNewAverage_of_lt F 1 W hjK]
    funext c
    have hβ0 : 0 ≤ β (j + 1) := (norm_nonneg _).trans (hlink ⟨0, c.dir⟩)
    refine Units.ext ((coe_stepNewAverageUnits_toUnits F L (towerSize L N j) harg
      (levelFieldN A L N K 1 (j + 1)) (towerNewAverage F 1 W (j + 1)) c
      (fun t ht ↦ ?_) (fun z n hn Γ hΓ ↦ ?_)).trans ?_)
    · refine lt_of_le_of_lt ((norm_pathHolonomy_sub_one_le
        (U := towerNewAverage F 1 W (j + 1)) (e := (Pi.single · 1))
        (x := torusBlockCenter L (towerSize L N j) c.site)
        (w := blockLoopWord L c.dir t.2.1 t.2.2) fun l _ ↦ hlink l).trans ?_) hρ1
      refine mul_le_mul_of_nonneg_right ?_ hβ0
      exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir
    · have hQ : pathHolonomy (X := ι → ZMod (L * towerSize L N j)) (Pi.single · 1)
          (levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (j + 1)) (torusBlockCenter L (towerSize L N j) z) Γ = 1 := hP _ hV _ _
      rw [hQ, inv_one, mul_one]
      refine lt_of_le_of_lt ((norm_pathHolonomy_sub_one_le
        (U := towerNewAverage F 1 W (j + 1)) (e := (Pi.single · 1))
        (x := torusBlockCenter L (towerSize L N j) z) (w := Γ) fun l _ ↦ hlink l).trans ?_) hρ2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ n hn Γ hΓ) hβ0
    · rw [Function.comp_apply, Unitary.val_toUnits_apply]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the whole torus, where the conditions (1.68) are read as (81) on
the coarsest level; the derived system (81), (108) in the place of the axial gauge (64), (66), (67)
of `U₁^{u}` (CMP 98 PDF pp. 29–33; the identification of a gauge with that axial gauge and the
solution is not composed here); a gauge is unit-valued; the field condition is the curl-aware ball
on ALL fine links and plaquettes (the print's (1.69): on `Ω_j`); the root average is CMP 109 (0.4)
iterated, not CMP 98 (42); the bound `exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1`, `a′ = 2 (d L) (C s L⁻¹)
= 2 d C s`, in place of the print's `16dB₁(α₀+α₁)`. The background is `W₀ = 1` by hypothesis.

**The gauge of (106) and the bounds (1.72)–(1.73) at the new averages of a field with (1.69), with
(1.71) derived** (CMP 99a PDF p. 88; CMP 98 (106)–(108), PDF p. 33, (130)–(131), PDF p. 38): for
`L ≥ 2` there are `r > 0` and `C ≥ 0`, depending on `d`, `L` and `A` only, such that for every
volume with `2 (R + 1) ≤ L N`, every duplicate-free ordering `o` of all the directions, every depth
`K` and spacing `η` with `L^K η ≤ 1`, and every Hermitian field `Y` with links at most `η s` and
curls at most `η² s`, `0 < s ≤ r`: (i) on every level `j ≤ K` the new average in the units of
`exp (i Y)` over the contours `axialWord o q` is the unitary new average `W j` of `exp (i Y)`;
(ii) exactly one unit-valued gauge `v` of the finest level has average `1` on the coarsest level
(81) and the relative transports (108) of the fields `W` on every level, and its averages on every
level `i ≤ K` are within `exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1` of `1`. The premise of
`exists_existsUnique_determination_and_norm_le_of_linkBound`, `‖W (m + 1) − 1‖ ≤ a ρᵐ`, holds at
`a = C s L⁻¹`, `ρ = L⁻¹`, from
`exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall` and (i). BINDERS: `r`,
`C` before `N`, `o`, `K`, `η`, `Y`, `s`. -/
theorem exists_existsUnique_determination_axialWord_of_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
      0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
      ∀ W₀ : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A, W₀ = 1 →
      (∀ j ≤ K, towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y) j =
        Unitary.toUnits ∘ towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) j) ∧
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
                    (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (i + 1))
                    (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
                  (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
                    (W₀ (i + 1)) (torusBlockCenter L (towerSize L N i) z)
                    (axialWord o q))⁻¹)) ∧
          ∀ i, i ≤ K → ∀ x : ι → ZMod (towerSize L N i),
            ‖(finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) i v x : A) - 1‖ ≤
              Real.exp (2 * Real.exp (2 * ((Fintype.card ι * L : ℝ) * (C * s * (L : ℝ)⁻¹))) *
                (2 * ((Fintype.card ι * L : ℝ) * (C * s * (L : ℝ)⁻¹))) /
                  (1 - (L : ℝ)⁻¹)) - 1 := by
  obtain ⟨r₁, hr₁, C₁, hC₁, H1⟩ :=
    exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall (ι := ι) A L hL
  obtain ⟨ρ₀, hρ₀, H3⟩ :=
    exists_existsUnique_determination_and_norm_le_of_linkBound (ι := ι) (A := A)
  obtain ⟨ρa, hρa, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = 2 * ((Fintype.card ι : ℝ) + 1) * L * C₁ + (Fintype.card ι : ℝ) * L * C₁ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min r₁ (min (ρ₀ / (2 * ((Fintype.card ι : ℝ) * C₁ + 1)))
      (ρa / (2 * (X + 1)))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min hr₁ (lt_min (by positivity) (by positivity))
  refine ⟨r, hr0, C₁, hC₁, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc W₀ hW₀
  have hs₁ : s ≤ r₁ := hsr.trans (by rw [hrdef]; exact min_le_left _ _)
  have hdC0 : 0 ≤ (Fintype.card ι : ℝ) * C₁ * s := by positivity
  have hs₀ : (Fintype.card ι : ℝ) * C₁ * s < ρ₀ := by
    have h : s ≤ ρ₀ / (2 * ((Fintype.card ι : ℝ) * C₁ + 1)) :=
      hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hsa : X * s < ρa := by
    have h : s ≤ ρa / (2 * (X + 1)) :=
      hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    have hXs : 0 ≤ X * s := mul_nonneg hX0 hs.le
    nlinarith
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := hL0.ne'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hσ0 : (L : ℝ) ^ (K - 0) * η ≤ 1 := by rw [Nat.sub_zero]; exact hσ
  have hσj : ∀ j, (L : ℝ) ^ (K - j) * η ≤ 1 := fun j ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - j ≤ K - 0))
      hη.le).trans hσ0
  have hlink : ∀ j, j ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ‖(towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y) j c : A) -
        1‖ ≤ C₁ * ((L : ℝ) ^ (K - j) * η) * s :=
    fun j hj c ↦ H1 N hN o ho ho' K 0 η hη hσ0 Y s hs hs₁ hYl hYc j (Nat.zero_le j) hj c
  have hℓ : ∀ n ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ ({axialWord o n} : Finset (List (ι × Bool))),
      Γ.length ≤ Fintype.card ι * L := by
    intro n hn Γ hΓ
    rw [Finset.mem_singleton.1 hΓ]
    exact length_axialWord_le ho fun ν ↦ by
      obtain ⟨h₁, h₂⟩ := mem_blockOffsets.1 hn ν
      omega
  have hTU : Unitary.toUnits ∘ unitaryField Y hY = expField Y := toUnits_comp_unitaryField Y hY
  have hβm : ∀ m, C₁ * ((L : ℝ) ^ (K - m) * η) * s ≤ C₁ * s := fun m ↦ by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσj m) hC₁) hs.le
    rw [mul_one] at h
    exact h
  have hbr := towerNewAverageUnits_one_toUnits_eq_of_norm_sub_one_le
    (fun q ↦ ({axialWord o q} : Finset (List (ι × Bool)))) hℓ (unitaryField Y hY) harg (i := 0)
    (fun m ↦ C₁ * ((L : ℝ) ^ (K - m) * η) * s)
    (fun m _ hm l ↦ by rw [hTU]; exact hlink m hm l)
    (fun m _ _ ↦ by
      have h0 : 0 ≤ C₁ * ((L : ℝ) ^ (K - m) * η) * s := by positivity
      have h1 := mul_le_mul_of_nonneg_left (hβm m)
        (by positivity : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L)
      have h2 := mul_le_mul_of_nonneg_left (hβm m)
        (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * L)
      have h3 : 0 ≤ (Fintype.card ι : ℝ) * L * (C₁ * s) := by positivity
      have h4 : 0 ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) := by positivity
      have hXs : X * s = 2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) +
          (Fintype.card ι : ℝ) * L * (C₁ * s) := by rw [hX]; ring
      push_cast
      constructor <;> nlinarith)
  have hbr' : ∀ j ≤ K, towerNewAverageUnits (fun q ↦ {axialWord o q})
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y) j =
      Unitary.toUnits ∘ towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) j :=
    fun j hj ↦ by
      have h := hbr j (Nat.zero_le j) hj
      rwa [hTU] at h
  refine ⟨hbr', ?_⟩
  have hW : ∀ (m : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι),
      ‖((towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1) b :
        unitary A) : A) - 1‖ ≤ C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m := by
    intro m b
    by_cases hm : m + 1 ≤ K
    · have e : ((towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1) b :
          unitary A) : A) = (towerNewAverageUnits (fun q ↦ {axialWord o q})
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y)
            (m + 1) b : A) := by
        rw [hbr' (m + 1) hm, Function.comp_apply, Unitary.val_toUnits_apply]
      rw [e]
      have hp : (L : ℝ) ^ (K - (m + 1)) * (L : ℝ) ^ (m + 1) = (L : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      have hpos : (0 : ℝ) < (L : ℝ) ^ (m + 1) := pow_pos hL0 _
      have hx1 : (L : ℝ) ^ (K - (m + 1)) * η ≤ 1 / (L : ℝ) ^ (m + 1) := by
        rw [le_div_iff₀ hpos]
        calc (L : ℝ) ^ (K - (m + 1)) * η * (L : ℝ) ^ (m + 1) = (L : ℝ) ^ K * η := by
              rw [mul_right_comm, hp]
          _ ≤ 1 := hσ
      have hx : (L : ℝ) ^ (K - (m + 1)) * η ≤ (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m := by
        refine hx1.trans_eq ?_
        rw [one_div, ← inv_pow, pow_succ']
      refine (hlink (m + 1) hm b).trans ?_
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC₁) hs.le
      refine h.trans_eq ?_
      ring
    · have hle : K ≤ m + 1 := by omega
      have h1 : towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1) b = 1 := by
        rw [towerNewAverage_of_le _ _ _ hle]
        simp [levelFieldN, show ¬ (m + 1 < K + 1) by omega]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have hsmall : (Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹) < ρ₀ := by
    have e : (Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹) =
        Fintype.card ι * C₁ * s * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
    rw [e, mul_inv_cancel₀ hLne, mul_one]
    exact hs₀
  exact H3 ho ho' K W₀ (fun i ↦ towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) i)
    hW₀ (C₁ * s * (L : ℝ)⁻¹) (L : ℝ)⁻¹ (by positivity) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < L))) hsmall hW

end LatticeGauge
