/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeCone

/-!
# The composite T2-1′ on the backward cone of a link, with every premise on the cone

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed —
here `Y_m` is Hermitian with `‖Y_m l‖ ≤ r₀` only at the links `l` of the backward cone.
T. Bałaban, CMP 98 (1985) 17, §D, (127)–(131), (150) (extract D l.147–197, l.337) and the first
paragraph of §D ("involves only the gauge fields at bonds `b ⊂ B^k(c₋) ∪ B^k(c₊)`"): the chart at a
link `c` reads the background and the field on the double block of `c` only, so the one-step
hypotheses are needed at a background that is link-small on that double block only. The two
premises of `IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone` that were read on the whole level
torus — the link-smallness of the level backgrounds and the averages of the background (`h0`, from
the loops of every level) — are read here on the backward cone of `c₀`.

* `exists_cut_doubleBlock` — a background Hermitian and link-small on the double block of `c` is,
  on that double block, a background Hermitian and link-small on the whole torus.
* `plaquetteHolonomy_expField_congr_of_corners` — a plaquette with its corners in the double block
  of `c` reads the background on that double block only.
* `IsStepChartAt.towerNewAverageUnits_toUnits_apply_of_cone` — `h0` on the cone, from the loops at
  the links of the cone.
* `IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone_of_local` — **the composite T2-1′ on the
  cone with every premise on the cone**.
* `exists_norm_towerNewCoordC_apply_le_of_cone_of_local` — the instance at the step of (0.4),
  with the loops on the cone.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The background cut to a double block** (CMP 98 §D, first paragraph; AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all
`V₀` with the plaquette bound (109); the regular-background form is owed): a field `Y` that is
Hermitian with `‖Y l‖ ≤ r₀` at the links `l` of the double block of `c` agrees on that double block
with a field `Y′` that is Hermitian with `‖Y′‖ ≤ r₀` on the whole torus (`Y` on the double block,
`0` off it). -/
theorem exists_cut_doubleBlock {L M : ℕ} [NeZero L] [NeZero M] (c : LatticeLink (ι → ZMod M) ι)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → A) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hY : ∀ l ∈ LargeField.doubleBlockLinks L M c, star (Y l) = Y l ∧ ‖Y l‖ ≤ r₀) :
    ∃ Y' : LatticeLink (ι → ZMod (L * M)) ι → A, fieldStar Y' = Y' ∧ ‖Y'‖ ≤ r₀ ∧
      ∀ l ∈ LargeField.doubleBlockLinks L M c, Y' l = Y l := by
  classical
  refine ⟨fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then Y l else 0, ?_, ?_, ?_⟩
  · funext l
    change star (if l ∈ LargeField.doubleBlockLinks L M c then Y l else 0) =
      if l ∈ LargeField.doubleBlockLinks L M c then Y l else 0
    split_ifs with hl
    · exact (hY l hl).1
    · exact star_zero _
  · refine (pi_norm_le_iff_of_nonneg hr₀).2 fun l ↦ ?_
    change ‖if l ∈ LargeField.doubleBlockLinks L M c then Y l else 0‖ ≤ r₀
    split_ifs with hl
    · exact (hY l hl).2
    · rw [norm_zero]
      exact hr₀
  · intro l hl
    change (if l ∈ LargeField.doubleBlockLinks L M c then Y l else 0) = Y l
    split_ifs
    rfl

/-- **A plaquette with its corners in a double block reads the background there** (CMP 98 (109),
(139): the plaquettes of the premise of (139) at `c` are those with corners in `B(c₋) ∪ B(c₊)`): if
`Y′ = Y` on the double block of `c` and every corner of `p` lies in the blocks of `c₋` or `c₊`,
the holonomies of `p` at `exp (i Y′)` and at `exp (i Y)` agree. -/
theorem plaquetteHolonomy_expField_congr_of_corners {L M : ℕ} [NeZero L] [NeZero M]
    (c : LatticeLink (ι → ZMod M) ι) {Y Y' : LatticeLink (ι → ZMod (L * M)) ι → A}
    (h : ∀ l ∈ LargeField.doubleBlockLinks L M c, Y' l = Y l)
    {p : LatticePlaquette (ι → ZMod (L * M)) ι}
    (hp : ∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
      torusBlockIndex L M x = c.site + Pi.single c.dir 1) :
    plaquetteHolonomy (Pi.single · 1) (expField Y') p =
      plaquetteHolonomy (Pi.single · 1) (expField Y) p := by
  have hl : ∀ l ∈ p.links (Pi.single · 1), expField Y' l = expField Y l := fun l hl ↦ by
    have hmem : l ∈ LargeField.doubleBlockLinks L M c := by
      simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp l.site ⟨l, hl, Or.inl rfl⟩,
        hp (l.site + Pi.single l.dir 1) ⟨l, hl, Or.inr rfl⟩⟩
    exact Units.ext (by rw [coe_expField, coe_expField, h l hmem])
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links]),
    hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links])]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The new averages of the background are its averages on the backward cone, from the loops on
the cone** (CMP 98 (120)–(121), (127); CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed — no background field is read
here). For the step `S = stepNewAverageUnits F L` with the bundle and `M₀ ≤ N`, a link `c₀` of
level `j`: if at every
link `c` of the cone of level `i`, `j ≤ i < K`, the loops of level `i + 1` read at `c` are within a
ball `ρ` on which `log` is `i` times the argument, then at every link `c` of the cone of level
`m ∈ [j, K]` the new average of `U` itself is `Ū^{K-m}(U)_c` (the form of
`towerNewAverageUnits_toUnits_of_loops` read on the cone: the step at `c` reads the double block of
`c`, which lies in the cone of the next level). -/
theorem towerNewAverageUnits_toUnits_apply_of_cone
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ}
    (hρ : 0 < ρ) (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c) := by
  intro m hjm hmK
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _ c _
    rw [towerNewAverageUnits_self, levelFieldN_self, Function.comp_apply]
  | of_succ m hmK ih =>
    intro hjm c hc
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hdb : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
        ((towerIndex L N (m + 1) j l.site = c₀.site ∨
          towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)) := fun l hl ↦ by
      simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ,
        true_and] at hl
      exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.1,
        towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.2⟩
    have hcongr : stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (towerNewAverageUnits F U (Unitary.toUnits ∘ U) (m + 1)) c =
        stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c :=
      hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨rfl, ih (by omega) l (hdb l hl)⟩
    rw [towerNewAverageUnits_of_lt F U _ hmK, hcongr]
    refine Units.ext ((coe_stepNewAverageUnits_toUnits F L (towerSize L N m) harg
      (levelFieldN A L N K U (m + 1)) (levelFieldN A L N K U (m + 1)) c
      (fun t ht ↦ hloops m hjm hmK c hc t ht) (fun z n _ Γ _ ↦ by simp [hρ])).trans ?_)
    rw [Unitary.val_toUnits_apply, levelFieldN_succ U hmK]
    exact congrArg (fun f ↦ ((f c : unitary A) : A))
      (stepNewAverage_self F L (towerSize L N m) (levelFieldN A L N K U (m + 1)))

/-- **The composite T2-1′ on the backward cone of a link, with every premise on the cone** (CMP 98
(127)–(131), (150), extract D l.147–197, l.337; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109);
the regular-background form is owed — here `Y_m` is Hermitian with `‖Y_m l‖ ≤ r₀` at the links `l`
of the cone only). WEAKER THAN THE PRINT: every level background `Ū^{K-m}(U) = exp (i Y_m)`,
`j < m ≤ K`, is link-small at the links of the cone of level `m` (the print: the plaquette bound
(109) and no smallness of the links); `α_m` is a free premise, one number per level (the print's
is `2 α₀ (L^j η)²`, from Proposition 2), and the bounds are uniform in the depth only when
`∑ α_m` is bounded; the constants are those of the bundle (of `L` and the algebra at (0.4)).
THE SCALES (extract D l.149): `Z` is the print's `ηA`, `e` is `ηα₁`,
`Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`. THE CONE: `c₀` a link of level `j`; at level `m` the
links whose two end points have their sites of level `j` in `{c₀₋, c₀₊}`. EVERY PREMISE IS READ ON
THE CONE: `exp (i Y_m)` is the level background, `Y_m` Hermitian and `‖Y_m l‖ ≤ r₀` at the links
of the cone of level `m`; the new averages of `U` itself are its averages at the links of the cone
of every level `m ≥ j` (`h0`); the plaquette premise on the plaquettes of level `m` whose corners
have their sites of level `j` in `{c₀₋, c₀₊}`; `Z` on the cone of the finest level. At each link
`c` the bundle is used at the background cut to the double block of `c` (`exists_cut_doubleBlock`),
which the chart at `c` does not tell from `Y_{m+1}` (field (s3)). Under these premises,
`8 (8 B / r²) Λ_j e ≤ L²` and `2 Λ_{j+1} e ≤ r / 4`, at every level `m ∈ [j, K]` and every link
`c` of the cone of level `m`: the bridge (150) at `c` (for `m < K`), `log` inverts `exp` at the
value of level `m` at `c`, `L² ‖z_m(c)‖ ≤ L² Λ_m e + 8 (8 B / r²) Λ_m² e²` and
`‖z_m(c)‖ ≤ 2 Λ_m e`. -/
theorem norm_towerNewCoordC_apply_le_of_cone_of_local
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c₀.site ∨
          towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K U m l) = expField (Y m) l ∧
        star (Y m l) = Y m l ∧ ‖Y m l‖ ≤ r₀)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    (m < K → towerNewCoordC F U m Z c = stepChartAt (stepNewAverageUnits F L) (towerSize L N m)
      (Y (m + 1)) (towerNewCoordC F U (m + 1) Z) c) ∧
    exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
      (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
        (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) ∧
    (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z c‖ ≤
      (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e +
        8 * (8 * B / r ^ 2) *
          (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 ∧
    ‖towerNewCoordC F U m Z c‖ ≤
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega))))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h1' : 8 * (8 * B / r ^ 2) * (∏ l ∈ Ico j K, lam l) * e ≤ (L : ℝ) ^ 2 := by
    simp only [hlam]
    exact h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      (m < K → towerNewCoordC F U m Z c = stepChartAt (stepNewAverageUnits F L)
        (towerSize L N m) (Y (m + 1)) (towerNewCoordC F U (m + 1) Z) c) ∧
      exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) ∧
      (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z c‖ ≤
        (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC F U m Z c‖ ≤ 2 * (∏ l ∈ Ico m K, lam l) * e := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _ c hc
      obtain ⟨hZc, hZρc⟩ := hZ c hc.1 hc.2
      have hq : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) K c : A) *
          (((levelFieldN A L N K U K c)⁻¹ : unitary A) : A) = exp (I • Z c) := by
        rw [towerNewAverageUnits_self, levelFieldN_self, Pi.mul_apply, Units.val_mul,
          coe_expField, Function.comp_apply, Unitary.val_toUnits_apply, mul_assoc,
          ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, mul_one]
      have hlogc : localLog ℂ A (exp (I • Z c)) = I • Z c := hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact hZρc)
      have hzK : towerNewCoordC F U K Z c = Z c := by
        simp only [towerNewCoordC]
        rw [hq, hlogc, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
      refine ⟨fun h ↦ absurd h (lt_irrefl K), by rw [hq, hlogc], ?_, ?_⟩
      · simp only [hzK, Ico_self, prod_empty, one_pow, mul_one]
        have h3 := mul_le_mul_of_nonneg_left hZc (sq_nonneg (L : ℝ))
        have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) (sq_nonneg e)
        linarith
      · simp only [hzK, Ico_self, prod_empty, mul_one]
        linarith
    | of_succ m hmK ih =>
      intro hjm c hc
      have hαm := hα (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hdb : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
            towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
              c₀.site + Pi.single c₀.dir 1)) := fun l hl ↦ by
        simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ,
          true_and] at hl
        exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.1,
          towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.2⟩
      obtain ⟨Y', hY'h, hY'r, hY'eq⟩ : ∃ Y' : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          fieldStar Y' = Y' ∧ ‖Y'‖ ≤ r₀ ∧
            ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, Y' l = Y (m + 1) l :=
        exists_cut_doubleBlock c (Y (m + 1)) hS.pos_r₀.le
          fun l hl ↦ ⟨(hY (m + 1) (by omega) hmK l (hdb l hl)).2.1,
            (hY (m + 1) (by omega) hmK l (hdb l hl)).2.2⟩
      have hexpY : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          expField (Y (m + 1)) l = expField Y' l := fun l hl ↦
        Units.ext (by rw [coe_expField, coe_expField, hY'eq l hl])
      have ih' := fun l hl ↦ ih (by omega) l (hdb l hl)
      obtain ⟨zt, hzt⟩ : ∃ zt : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          zt = fun l ↦ if l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c then
            towerNewCoordC F U (m + 1) Z l else 0 := ⟨_, rfl⟩
      have hzt_eq : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          zt l = towerNewCoordC F U (m + 1) Z l := fun l hl ↦ by
        simp only [hzt]
        split_ifs with h
        · rfl
        · exact absurd hl h
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have hX0 : 0 ≤ (L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 :=
        add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hΛ0) he0)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e))
      have h2Λ : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0
      have hzt1 : ‖zt‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        refine (pi_norm_le_iff_of_nonneg h2Λ).2 fun l ↦ ?_
        simp only [hzt]
        split_ifs with hl
        · exact (ih' l hl).2.2.2
        · rw [norm_zero]
          exact h2Λ
      have hzt2 : (L : ℝ) ^ 2 * ‖zt‖ ≤ (L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2 := by
        have hb : ‖zt‖ ≤ ((L : ℝ) ^ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e +
            8 * (8 * B / r ^ 2) * (∏ l ∈ Ico (m + 1) K, lam l) ^ 2 * e ^ 2) / (L : ℝ) ^ 2 := by
          refine (pi_norm_le_iff_of_nonneg (div_nonneg hX0 hLsq.le)).2 fun l ↦ ?_
          simp only [hzt]
          split_ifs with hl
          · rw [le_div_iff₀ hLsq, mul_comm]
            exact (ih' l hl).2.2.1
          · rw [norm_zero]
            exact div_nonneg hX0 hLsq.le
        have h3 := (le_div_iff₀ hLsq).1 hb
        linarith
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hzb : zt ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
      have hval := hS.towerNewAverageUnits_mul_inv_apply_eq_of_lt hN U hmK (Y (m + 1)) c
        (fun l hl ↦ (hY (m + 1) (by omega) hmK l (hdb l hl)).1) (h0 m hjm hmK.le c hc)
        (fun l hl ↦ h0 (m + 1) (by omega) hmK l (hdb l hl)) Z fun l hl ↦ (ih' l hl).2.1
      have hcond : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          (expField (towerNewCoordC F U (m + 1) Z) * expField (Y (m + 1))) l =
            (expField zt * expField (Y (m + 1))) l := fun l hl ↦ by
        simp only [Pi.mul_apply, expField, hzt_eq l hl]
      have hS_eq : stepNewAverageUnits F L (towerSize L N m) (expField (Y (m + 1)))
            (expField (towerNewCoordC F U (m + 1) Z) * expField (Y (m + 1))) c =
          stepNewAverageUnits F L (towerSize L N m) (expField (Y (m + 1)))
            (expField zt * expField (Y (m + 1))) c :=
        hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨rfl, hcond l hl⟩
      have hcond' : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c →
          (expField zt * expField (Y (m + 1))) l = (expField zt * expField Y') l := fun l hl ↦ by
        simp only [Pi.mul_apply, hexpY l hl]
      have hS_eq' : stepNewAverageUnits F L (towerSize L N m) (expField (Y (m + 1)))
            (expField zt * expField (Y (m + 1))) c =
          stepNewAverageUnits F L (towerSize L N m) (expField Y') (expField zt * expField Y') c :=
        hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨hexpY l hl, hcond' l hl⟩
      have hS_eq0 : stepNewAverageUnits F L (towerSize L N m) (expField (Y (m + 1)))
            (expField (Y (m + 1))) c =
          stepNewAverageUnits F L (towerSize L N m) (expField Y') (expField Y') c :=
        hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨hexpY l hl, hexpY l hl⟩
      have hbr : towerNewCoordC F U m Z c = stepChartAt (stepNewAverageUnits F L)
          (towerSize L N m) (Y (m + 1)) (towerNewCoordC F U (m + 1) Z) c := by
        change -(I • localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) = _
        rw [hval]
        rfl
      have hbr' : stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))
          (towerNewCoordC F U (m + 1) Z) c =
          stepChartAt (stepNewAverageUnits F L) (towerSize L N m) Y' zt c :=
        hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨(hY'eq l hl).symm, (hzt_eq l hl).symm⟩
      have hexp0 : exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) := by
        rw [hval, hS_eq, hS_eq', hS_eq0]
        exact hS.exp_localLog (towerSize L N m) hM Y' hY'h hY'r zt hzb c
      have hstep := norm_apply_le_of_lineSumKernelBound_at hr
        (hS.analyticOnNhd (towerSize L N m) hM Y' hY'h hY'r)
        (hS.norm_le (towerSize L N m) hM Y' hY'h hY'r)
        (stepChartAt_zero_right _ (towerSize L N m) Y') (mul_nonneg hC hαm) c
        (fun w ↦ hS.norm_fderiv_le (towerSize L N m) hM Y' hY'h hY'r c (α (m + 1)) hαm
          (fun p hpc ↦ by
            rw [plaquetteHolonomy_expField_congr_of_corners c hY'eq hpc]
            exact hp (m + 1) (by omega) hmK p fun x hx ↦
              towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpc x hx)) w) hzt1 hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z c‖ ≤ lam m * ‖zt‖ +
          8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hbr, hbr']
        exact hstep
      have hmono := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j) (b := m) le_rfl hjm
      have h1m : 8 * (8 * B / r ^ 2) * (lam m * ∏ l ∈ Ico (m + 1) K, lam l) * e ≤
          (L : ℝ) ^ 2 := by
        rw [← hΛs]
        have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)) he0
        linarith
      obtain ⟨g1, g2⟩ := growth_le_of_step hL2 (hlamL m hjm hmK) hK₂ he0 hΛ0 h1m hzt2 hxm
      rw [hΛs]
      exact ⟨fun _ ↦ hbr, hexp0, g1, g2⟩
  have hk := key m hjm hmK c hc
  subst hlam
  exact hk

end IsStepChartAt

variable (A) in
/-- **The composite T2-1′ on the backward cone of a link, with every premise on the cone, for the
step of (0.4), constants before the threshold and the torus** (CMP 98 (127)–(131), (150), extract
D l.147–197, l.337, on the print's contours `contourFamily`, CMP 109 (0.4); AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all
`V₀` with the plaquette bound (109); the regular-background form is owed — here `Y_m` is Hermitian
with `‖Y_m l‖ ≤ r₀` at the links `l` of the cone only). WEAKER THAN THE PRINT: as
`IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone_of_local`; the loops of `U` are bounded at the
links of the cone of every level `j ≤ i < K` (they give `h0` on the cone,
`IsStepChartAt.towerNewAverageUnits_toUnits_apply_of_cone`); the constants `r`, `B`, `r₀`, `C₁′`,
`ρ₁` depend on `d`, `L` and the algebra `A` (a READING of "depend on d and L only"); the coarse
side is `N ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`; `C₁′` stands for the print's `C₁′ L³`. BINDERS:
`r, B, r₀, C₁′, ρ₁` are chosen first, then the threshold `M₀`, the torus `N` and the depth `K`,
the background `U`, the loop ball `ρ`, the level `j`, the link `c₀`, the level backgrounds `Y`,
`α`, the field `Z` and its bound `e`: the constants do not depend on `M₀`, `N`, `K`, `U`, `c₀` or
`Z`. For `2 ≤ L` and finite-dimensional `A`: at every level `m ∈ [j, K]` and every link `c` of the
cone of `c₀` of level `m`, the bridge (150) at `c` (for `m < K`) and `‖z_m(c)‖ ≤ 2 Λ_m e`. -/
theorem exists_norm_towerNewCoordC_apply_le_of_cone_of_local [FiniteDimensional ℂ A] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι),
      (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c.site = c₀.site ∨
            towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j l.site = c₀.site ∨
            towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        Unitary.toUnits (levelFieldN A L N K U m l) = expField (Y m) l ∧
          star (Y m l) = Y m l ∧ ‖Y m l‖ ≤ r₀) →
      (∀ m, j < m → m ≤ K → 0 ≤ α m) →
      (∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁) →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        (m < K → towerNewCoordC contourFamily U m Z c =
          stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m) (Y (m + 1))
            (towerNewCoordC contourFamily U (m + 1) Z) c) ∧
        ‖towerNewCoordC contourFamily U m Z c‖ ≤
          2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j c₀
    hloops Y α hY hα hp Z e he hZ h1 h2 m hjm hmK c hc ↦ ?_⟩
  have h0 := (H M₀ hM₀ hM₀4).towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c₀ hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have g := (H M₀ hM₀ hM₀4).norm_towerNewCoordC_apply_le_of_cone_of_local hC₁' hL hN U c₀ h0 Y
    α hY hα hp hlog' Z he hZ h1 h2 hjm hmK c hc
  exact ⟨g.1, g.2.2.2⟩

end LatticeGauge
