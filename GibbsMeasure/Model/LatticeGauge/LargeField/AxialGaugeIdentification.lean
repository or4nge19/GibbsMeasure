/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialGaugeNewAverageTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialNewAverageDetermination

/-!
# A given axial gauge is the gauge of (106) at the new averages

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), 17, §C, (64)–(108), PDF pp. 29–33, and CMP 99a (1985), the proof of
Theorem 4, PDF p. 88: "`u₁` is determined uniquely in terms of `U₁` and is given by (106)".

* `chartGaugeFactorOf_congr`, `chartGaugeLevelOf_congr`: the bracket of CMP 98 (106) and the
  levels (107) over a transport see the transports only through their images in the units: two
  transports, over two groups, whose images agree on the backgrounds and on the fields of the
  levels `i + 1 ≤ K` give the same levels `i ≤ K`.
* `exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall`: for a Hermitian field `Y` with links
  at most `η s` and curls at most `η² s` (the form of CMP 99a (1.69)) and a unitary gauge `u` for
  which `(e^{iY})^u` is in the axial gauge (64), (66), (67) with (81), `u` is the gauge of (106)
  at the unitary new averages of `e^{iY}` over one axial word per offset — the unique solution of
  `exists_existsUnique_determination_axialWord_of_curlBall` — and its averages on every level are
  within that statement's constant of `1`.

**Weaker than the print, said first.** The whole torus; the field hypotheses on all fine links and
plaquettes (the print: `Ω_j`); the root average is CMP 109 (0.4) iterated, not CMP 98 (42); the
loops of the root averages of `(e^{iY})^u` within a radius `ρ` of `1` (the print's (1.66) on the
axial configuration `U′`); the averages `ū` of `u` (CMP 98 (78)–(80)) with `‖ū‖ ‖ū⁻¹‖ ≤ 2` at the
block centres, a displayed hypothesis (in the print the averages of a `G`-valued gauge are
`G`-valued and this number is `1`; that is not shown here); the constant
`exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1`, `a′ = 2 d C s`, in place of `16dB₁(α₀+α₁)`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### Congruence over a change of the transport -/

section Congr

variable {G G' : Type*} [Group G] [Group G']

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every pair of transports and fields; the tier names its use. **The bracket
of CMP 98 (106) over a transport sees the transport only through its image in the units** (PDF
p. 33): if `φ (T V₀ x) = φ′ (T′ V₀′ x)` and `φ (T V x) = φ′ (T′ V′ x)` at every site, the
brackets `chartGaugeFactorOf` over `(φ, T, V₀, V)` and over `(φ′, T′, V₀′, V′)` are equal. -/
theorem chartGaugeFactorOf_congr (L : ℕ) {M : ℕ} (φ : G →* Aˣ) (φ' : G' →* Aˣ)
    {T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G}
    {T' : (LatticeLink (ι → ZMod (L * M)) ι → G') → (ι → ZMod (L * M)) → G'}
    {V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G}
    {V₀' V' : LatticeLink (ι → ZMod (L * M)) ι → G'}
    (h₀ : ∀ x, φ (T V₀ x) = φ' (T' V₀' x)) (h : ∀ x, φ (T V x) = φ' (T' V' x)) :
    chartGaugeFactorOf L φ T V₀ V = chartGaugeFactorOf L φ' T' V₀' V' := by
  have hr : ∀ x, φ (T V x * (T V₀ x)⁻¹) = φ' (T' V' x * (T' V₀' x)⁻¹) := fun x ↦ by
    rw [map_mul, map_inv, map_mul, map_inv, h₀, h]
  funext x
  simp only [chartGaugeFactorOf, relativeLogAverageOf_eq_sum, hr]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every pair of families of transports and level fields; the tier names its
use. **The levels CMP 98 (107) over a transport see the transports only through their images in
the units** (PDF p. 33): if, on the levels `i < K`, `φ (T (W₀ (i + 1)) x) = φ′ (T′ (W₀′ (i + 1)) x)`
and `φ (T (W (i + 1)) x) = φ′ (T′ (W′ (i + 1)) x)` at every site, then `chartGaugeLevelOf` over
`(φ, T, W₀, W)` and over `(φ′, T′, W₀′, W′)` agree on every level `i ≤ K` (induction on the level
with `chartGaugeLevelOf_succ` and `chartGaugeFactorOf_congr`). -/
theorem chartGaugeLevelOf_congr {L N : ℕ} (φ : G →* Aˣ) (φ' : G' →* Aˣ)
    (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (T' : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G') → (ι → ZMod (L * M)) → G')
    {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G}
    {W₀' W' : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G'} {K : ℕ}
    (h₀ : ∀ i < K, ∀ x, φ (T (towerSize L N i) (W₀ (i + 1)) x) =
      φ' (T' (towerSize L N i) (W₀' (i + 1)) x))
    (h : ∀ i < K, ∀ x, φ (T (towerSize L N i) (W (i + 1)) x) =
      φ' (T' (towerSize L N i) (W' (i + 1)) x)) :
    ∀ i ≤ K, chartGaugeLevelOf L N φ T W₀ W i = chartGaugeLevelOf L N φ' T' W₀' W' i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [chartGaugeLevelOf_succ, chartGaugeLevelOf_succ, ih (by omega),
      chartGaugeFactorOf_congr L φ φ' (h₀ i (by omega)) (h i (by omega)), h₀ i (by omega) x]

end Congr

/-! ### A given axial gauge -/

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the whole torus; the field condition is the curl-aware ball on
ALL fine links and plaquettes (the print's (1.69): on `Ω_j`); the root average is CMP 109 (0.4)
iterated, not CMP 98 (42); two displayed hypotheses besides the axial gauge (64), (66), (67) and
(81): the loops of the root averages of `(e^{iY})^u` within `ρ` of `1` (the print's (1.66) on the
axial configuration `U′`), and the averages `ū` of `u` (CMP 98 (78)–(80)) with
`‖ū‖ ‖ū⁻¹‖ ≤ 2` at the block centres of every level (in the print the averages of a `G`-valued
gauge are `G`-valued, so this number is `1`; that is not shown here); the bound
`exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1`, `a′ = 2 (d L) (C s L⁻¹)`, in place of `16dB₁(α₀+α₁)`.

**A given axial gauge is the gauge of (106) at the new averages of a field with (1.69)** (CMP 98
(64)–(87), (106)–(108), PDF pp. 29–33; CMP 99a PDF p. 88, "`u₁` is determined uniquely in terms
of `U₁` and is given by (106)"): for `L ≥ 2` there are `ρ > 0`, `r > 0` and `C ≥ 0`, depending on
`d`, `L` and `A` only, such that for every volume with `2 (R + 1) ≤ L N`, every duplicate-free
ordering `o` of all the directions, every depth `K` and spacing `η` with `L^K η ≤ 1`, every
Hermitian field `Y` with links at most `η s` and curls at most `η² s`, `0 < s ≤ r`, and every
unitary gauge `u` such that the root averages of `(e^{iY})^u` have trivial transports along the
axial words from every block centre of every level (64), (66), (67), with the two displayed
hypotheses above and with average `1` on the coarsest level (81): `u` is `chartGaugeLevel` at the
unit backgrounds and the unitary new averages of `e^{iY}` (`towerNewAverage`, CMP 98 (89)–(91)),
the unique gauge of `exists_existsUnique_determination_axialWord_of_curlBall`, and its averages
on every level `i ≤ K` are within `exp (2 e^{a′} a′ / (1 − L⁻¹)) − 1` of `1`. The proof composes
`exists_eq_chartGaugeLevelOf_one_towerNewAverageUnits_of_axial` (whose hypothesis on the loops of
the new averages is discharged by
`exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall`),
`chartGaugeLevelOf_congr` along `Unitary.toUnits` and `chartGaugeLevelOf_blockTransport`.
BINDERS: `ρ`, `r`, `C` before `N`, `o`, `K`, `η`, `Y`, `s`, `u`. -/
theorem exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N],
    2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
      0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
    ∀ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField Y hY)) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) (axialWord o q) = 1) →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField Y hY)) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j),
        ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
            (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) z) : Aˣ) : A)‖ *
          ‖(((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
            (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) z))⁻¹ : Aˣ) : A)‖ ≤
          2) →
      finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) 0
          (Unitary.toUnits ∘ u) = 1 →
      Unitary.toUnits ∘ u = chartGaugeLevel A L N o 1
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K ∧
      ∀ i, i ≤ K → ∀ x : ι → ZMod (towerSize L N i),
        ‖(finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) i
            (Unitary.toUnits ∘ u) x : A) - 1‖ ≤
          Real.exp (2 * Real.exp (2 * ((Fintype.card ι * L : ℝ) * (C * s * (L : ℝ)⁻¹))) *
            (2 * ((Fintype.card ι * L : ℝ) * (C * s * (L : ℝ)⁻¹))) /
              (1 - (L : ℝ)⁻¹)) - 1 := by
  obtain ⟨ρ, hρ, H194⟩ := exists_eq_chartGaugeLevelOf_one_towerNewAverageUnits_of_axial ι A
  obtain ⟨r₁, hr₁, C₁, hC₁, H1⟩ :=
    exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall (ι := ι) A L hL
  obtain ⟨r₂, hr₂, C, hC, H2⟩ :=
    exists_existsUnique_determination_axialWord_of_curlBall (ι := ι) A L hL
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * ((Fintype.card ι : ℝ) + 1) * L * C₁ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min r₁ (min r₂ (ρ / (4 * (X + 1)))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min hr₁ (lt_min hr₂ (by positivity))
  refine ⟨ρ, hρ, r, hr0, C, hC, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc u hax hloop hu h81
  have hs₁ : s ≤ r₁ := hsr.trans (by rw [hrdef]; exact min_le_left _ _)
  have hs₂ : s ≤ r₂ :=
    hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hXs : 0 ≤ X * s := mul_nonneg hX0 hs.le
  have hsX : 2 * (X * s) < ρ := by
    have h : s ≤ ρ / (4 * (X + 1)) :=
      hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hXs1 : X * s < ρ := by linarith
  obtain ⟨hbr', hex⟩ := H2 N hN o ho ho' K η hη hσ Y hY s hs hs₂ hYl hYc 1 rfl
  have hTU : Unitary.toUnits ∘ unitaryField Y hY = expField Y := toUnits_comp_unitaryField Y hY
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hσ0 : (L : ℝ) ^ (K - 0) * η ≤ 1 := by rw [Nat.sub_zero]; exact hσ
  -- the links of the unitary new averages, from the link bound and the bridge
  have hlinkU : ∀ m, m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ‖((towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) m l : unitary A) :
        A) - 1‖ ≤ C₁ * s := by
    intro m hm l
    have h := H1 N hN o ho ho' K 0 η hη hσ0 Y s hs hs₁ hYl hYc m (Nat.zero_le m) hm l
    rw [hbr' m hm, Function.comp_apply, Unitary.val_toUnits_apply] at h
    refine h.trans ?_
    have hp : (L : ℝ) ^ (K - m) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - m ≤ K - 0))
        hη.le).trans hσ0
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC₁) hs.le
    rw [mul_one] at h2
    exact h2
  -- the loops of the new averages in the units
  have hloopNew : ∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q}) 1
          (Unitary.toUnits ∘ unitaryField Y hY) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ ≤ X * s := by
    intro j hj c t ht
    have e : towerNewAverageUnits (fun q ↦ {axialWord o q})
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Unitary.toUnits ∘ unitaryField Y hY) (j + 1) =
        Unitary.toUnits ∘ towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)
          (j + 1) := by
      rw [hTU]
      exact hbr' (j + 1) (by omega)
    have hP : pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Unitary.toUnits ∘ unitaryField Y hY) (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
        Unitary.toUnits (pathHolonomy (Pi.single · 1)
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) :=
      (congrArg (fun V ↦ pathHolonomy (Pi.single · 1) V
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2)) e).trans (map_pathHolonomy _ Unitary.toUnits _ _).symm
    rw [hP, Unitary.val_toUnits_apply]
    have hlen' : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
        2 * ((Fintype.card ι : ℝ) + 1) * L := by
      exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir
    refine (norm_pathHolonomy_sub_one_le (U := towerNewAverage (fun q ↦ {axialWord o q}) 1
      (unitaryField Y hY) (j + 1)) (e := (Pi.single · 1))
      (x := torusBlockCenter L (towerSize L N j) c.site)
      (w := blockLoopWord L c.dir t.2.1 t.2.2) fun l _ ↦ hlinkU (j + 1) (by omega) l).trans ?_
    calc ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) * (C₁ * s)
        ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) :=
          mul_le_mul_of_nonneg_right hlen' (by positivity)
      _ = X * s := by rw [hX]; ring
  -- `u` is the formula (107) at the new averages in the units
  have h194 := H194 L N K o ho ho' (unitaryField Y hY) u hax hloop
    (fun j hj c t ht ↦ ⟨(hloopNew j hj c t ht).trans_lt hXs1,
      lt_of_le_of_lt (mul_le_mul (hu j hj c.site) (hloopNew j hj c t ht) (norm_nonneg _)
        zero_le_two) hsX⟩) h81
  rw [hTU] at h194
  -- along `toUnits` it is the formula at the unitary new averages
  have hcongr := chartGaugeLevelOf_congr (MonoidHom.id Aˣ) Unitary.toUnits
    (fun M V x ↦ pathHolonomy (Pi.single · 1) V
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)))
    (fun M ↦ blockTransport L o (M := M))
    (W₀ := 1) (W := towerNewAverageUnits (fun q ↦ {axialWord o q})
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y))
    (W₀' := 1) (W' := towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY))
    (K := K)
    (fun i _ x ↦ by
      change pathHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → Aˣ) _ _ =
        Unitary.toUnits (pathHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary A) _ _)
      rw [pathHolonomy_one, pathHolonomy_one, map_one])
    (fun i hi x ↦ by
      change pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y) (i + 1))
          _ _ =
        Unitary.toUnits (pathHolonomy (Pi.single · 1)
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (i + 1)) _ _)
      rw [hbr' (i + 1) (by omega)]
      exact (map_pathHolonomy _ Unitary.toUnits _ _).symm)
    K le_rfl
  have hid : Unitary.toUnits ∘ u = chartGaugeLevel A L N o 1
      (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K :=
    h194.trans (hcongr.trans (congrFun (chartGaugeLevelOf_blockTransport o 1
      (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY))) K))
  -- it is the unique solution of the determination, whose averages are bounded
  obtain ⟨v, ⟨⟨h81v, h108v⟩, hbd⟩, -⟩ := hex
  have hvu : v = Unitary.toUnits ∘ u :=
    (eq_chartGaugeLevel_of_relTransport o ho ho' v h81v h108v).trans hid.symm
  have hbg : (fun j ↦ Unitary.toUnits ∘
      (1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) j) =
      fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ) := by
    funext m l
    simp
  refine ⟨hid, fun i hi x ↦ ?_⟩
  have h := hbd i hi x
  rw [hbg, hvu] at h
  exact h

end LatticeGauge
