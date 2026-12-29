/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialGaugeLinearBound
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductUnitary

/-!
# The averages of a given axial gauge are unitary

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), 17, §C, (64)–(108), PDF pp. 29–33; CMP 99a (1985), the proof of
Theorem 4, PDF pp. 88–89. In the print the averages `(R̄₀u)^j` (CMP 98 (78)–(80)) of a `G`-valued
gauge are `G`-valued. Here this is derived for a given unitary gauge `u` for which `(e^{iY})^u` is
in the axial gauge (64), (66), (67), `Y` a field with the bounds of CMP 99a (1.69), level by level
from the finest: the relation (108) on the level `i + 1` asks the smallness of the averages of `u`
only on the levels `i + 2, …, K`.

* `exists_relTransport_finestGaugeTransformAverage_eq_of_finer`: (108) on one level `i + 1`, with
  the smallness of the conjugates of the loops of the new averages by the averages of `u` asked on
  the levels `j + 1 ≥ i + 2` only (`exists_relTransport_finestGaugeTransformAverage_eq` asks it on
  every level).
* `exists_mem_unitary_finestGaugeTransformAverage_of_axial_of_curlBall`: the averages of `u` at the
  unit backgrounds are unitary on every level.
* `exists_mem_unitary_and_norm_sub_one_le_of_axial_of_curlBall`: CMP 99a (1.72)–(1.74) for a given
  axial gauge (`exists_norm_sub_one_le_of_axial_of_curlBall`) and its identification with the gauge
  of (106) (`exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall`) without their hypothesis
  `‖ū‖ ‖ū⁻¹‖ ≤ 2` on the averages of `u`: the averages are unitary, so the number is `1`.

**Weaker than the print, said first.** The whole torus; the field hypotheses on all fine links and
plaquettes (the print: `Ω_j`); the root average is CMP 109 (0.4) iterated, not CMP 98 (42); the
loops of the root averages of `(e^{iY})^u` within a radius `ρ` of `1` (the print's (1.66) on the
axial configuration `U′`), a displayed hypothesis.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### (108) on one level from the finer levels -/

section Level

variable (ι A) in
/-- A THEOREM at every unitary background and every contour choice, under displayed branch
hypotheses (weaker than the print, said first: the root averages are CMP 109 (0.4) iterated, not
CMP 98 (42); the loops of the root averages of `W^u` within `ρ` of `1`, and on the levels
`j + 1 ≥ i + 2` the loops of the new averages of `W` and their conjugates by the averages of `u`
within `ρ` of `1`, in the print the standing smallness of the fields of CMP 98 §C; the whole
torus). **CMP 98 (108) on one level, from the axial gauge and the finer levels** (CMP 98 (64),
(66), (67), (84), (92), (97)–(100), (108), PDF pp. 29–33): there is `ρ > 0`, depending on `A`
only, such that on every tower, for every contour choice `F`, every unitary background `U₀`,
field `W` and gauge `u`, if the root averages of `U′ = W^u` have the transports of those of `U₀`
along the chosen contours from every block centre of every level (64), (66), (67), then for every
level `i < K` at which the conjugation smallness holds on the levels `i + 1 ≤ j < K`, the relative
transport of the average of `u` of the level `i + 1` at the averaged background, along a chosen
contour from a centre of the level `i`, is the transport of the new average of `W` times the
inverse transport of the background (108). The recursion of the new averages of the transform
(`towerNewAverageUnits_gaugeTransform_field_apply`) is run on the links of the levels
`j ≥ i + 1` only. -/
theorem exists_relTransport_finestGaugeTransformAverage_eq_of_finer :
    ∃ ρ > 0, ∀ (L N K : ℕ) [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (U₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (u : (ι → ZMod (towerSize L N K)) → unitary A),
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ F q,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ =
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ) →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      ∀ i < K,
      (∀ j < K, i + 1 ≤ j → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ W) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ ∧
        ‖((finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) (Unitary.toUnits ∘ u)
            (torusBlockCenter L (towerSize L N j) c.site) : Aˣ) : A)‖ *
          ‖(((finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) (Unitary.toUnits ∘ u)
            (torusBlockCenter L (towerSize L N j) c.site))⁻¹ : Aˣ) : A)‖ *
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ W) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ) →
      ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ F q,
        relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
            (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
            (finestGaugeTransformAverage F L N K
              (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) (Unitary.toUnits ∘ u))
            (torusBlockCenter L (towerSize L N i) z) Γ =
          pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ W) (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ *
            (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ := by
  obtain ⟨ρ₁, hρ₁, _C, -, hlog⟩ := exists_localLog_conj A
  obtain ⟨ρ₂, hρ₂, -, harg⟩ := exists_ball_localLog_unitary A
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro L N K _ _ F U₀ W u hax hloop i hi hsmall z q hq Γ hΓ
  have hρ : ∀ a : A, ‖a - 1‖ < min ρ₁ ρ₂ → ∀ w : Aˣ,
      ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < min ρ₁ ρ₂ →
      localLog ℂ A (w * a * ((w⁻¹ : Aˣ) : A)) = w * localLog ℂ A a * ((w⁻¹ : Aˣ) : A) :=
    fun a ha w hw ↦ (hlog a (ha.trans_le (min_le_left _ _))).2.2 w
      (hw.trans_le (min_le_left _ _))
  have harg' : ∀ w : unitary A, ‖(w : A) - 1‖ < min ρ₁ ρ₂ →
      localLog ℂ A w = I • (Unitary.argSelfAdjoint w : A) :=
    fun w hw ↦ harg w (hw.trans_le (min_le_right _ _))
  have hU' : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ u) (Unitary.toUnits ∘ W) =
      Unitary.toUnits ∘ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W :=
    (map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) Unitary.toUnits u
      W).symm
  -- (92) at `u = 1`: the new averages of `U′ = W^u` are its root averages
  have hD := towerNewAverageUnits_toUnits_apply_of_axial F harg' (S := fun _ ↦ Set.univ)
    (fun _ _ _ _ ↦ ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩)
    U₀ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
    (fun j hj _ _ z _ n hn Γ hΓ ↦ hax j hj z n hn Γ hΓ)
    (fun j hj c _ t ht ↦ hloop j hj c t ht)
  -- the axial gauge (64), (66), (67) read on the new averages of `U′`
  have hax' : ∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ n ∈ blockOffsets (ι := ι) L,
      ∀ Γ ∈ F n,
      pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀ (Unitary.toUnits ∘
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
        (torusBlockCenter L (towerSize L N j) z) Γ =
      pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U₀ (j + 1))
        (torusBlockCenter L (towerSize L N j) z) Γ := by
    intro j hj z n hn Γ hΓ
    have hnew : towerNewAverageUnits F U₀ (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1) =
        Unitary.toUnits ∘ levelFieldN A L N K
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1) :=
      funext fun c ↦ hD (j + 1) hj c (Set.mem_univ c)
    rw [hnew]
    exact (map_pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (e := (Pi.single · 1))
      (U := levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
      Unitary.toUnits _ Γ).symm.trans ((congrArg Unitary.toUnits (hax j hj z n hn Γ hΓ)).trans
        (map_pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (e := (Pi.single · 1))
          (U := levelFieldN A L N K U₀ (j + 1)) Unitary.toUnits _ Γ))
  -- (84), (97)–(100): the new averages of `W^u` are those of `W` conjugated by the averages of `u`
  -- (84), (97)–(100) on the levels `j ≥ i + 1` only
  have hG := towerNewAverageUnits_gaugeTransform_field_apply F hρ
    (S := fun j ↦ {_c : LatticeLink (ι → ZMod (towerSize L N j)) ι | i + 1 ≤ j})
    (fun j _ c hc ↦ ⟨fun _ _ ↦ (Nat.le_succ_of_le hc : i + 1 ≤ j + 1),
      fun _ _ _ _ _ _ _ _ ↦ (Nat.le_succ_of_le hc : i + 1 ≤ j + 1)⟩) U₀
    (Unitary.toUnits ∘ W) (Unitary.toUnits ∘ u) (fun j hj c hc t ht ↦ hsmall j hj hc c t ht)
    (fun j hj _ _ z _ ↦ Or.inl fun n hn Γ hΓ ↦ by rw [hU']; exact hax' j hj z n hn Γ hΓ)
    (i := i + 1) hi
  have hfun : towerNewAverageUnits F U₀ (Unitary.toUnits ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (i + 1) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (finestGaugeTransformAverage F L N K
          (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) (Unitary.toUnits ∘ u))
        (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ W) (i + 1)) := by
    funext c
    rw [← hU', hG c (show i + 1 ≤ i + 1 from le_rfl), gaugeTransform_apply]
  have hcov := pathHolonomy_gaugeTransform (X := ι → ZMod (towerSize L N (i + 1)))
    (e := (Pi.single · 1)) (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ W) (i + 1))
    (finestGaugeTransformAverage F L N K
      (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) (Unitary.toUnits ∘ u))
    (torusBlockCenter L (towerSize L N i) z) Γ
  have key := (hcov.symm.trans (congrArg
    (fun V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → Aˣ ↦
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L (towerSize L N i) z) Γ)
    hfun.symm)).trans (hax' i hi z q hq Γ hΓ)
  have alg : ∀ a H H₀ b : Aˣ, a * H * b⁻¹ = H₀ → a⁻¹ * H₀ * b * H₀⁻¹ = H * H₀⁻¹ := by
    intro a H H₀ b h
    subst h
    group
  unfold relTransport
  exact alg _ _ _ _ key

end Level

/-! ### The averages of a given axial gauge -/

section Axial

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the whole torus; the field condition is the curl-aware ball on
ALL fine links and plaquettes (the print's (1.69): on `Ω_j`); the root average is CMP 109 (0.4)
iterated, not CMP 98 (42); the loops of the root averages of `(e^{iY})^u` within `ρ` of `1` (the
print's (1.66) on the axial configuration `U′`), a displayed hypothesis.

**The averages of a given axial gauge are unitary** (CMP 98 (78)–(80), (108), PDF pp. 29–33;
CMP 99a PDF p. 88): for `L ≥ 2` there are `ρ > 0` and `r > 0`, depending on `d`, `L` and `A`
only, such that for every volume with `2 (R + 1) ≤ L N`, every duplicate-free ordering `o` of all
the directions, every depth `K` and spacing `η` with `L^K η ≤ 1`, every Hermitian field `Y` with
links at most `η s` and curls at most `η² s`, `0 < s ≤ r`, and every unitary gauge `u` such that
the root averages of `(e^{iY})^u` have trivial transports along the axial words from every block
centre of every level (64), (66), (67) and loops within `ρ` of `1`: the averages of `u` at the
unit backgrounds (`finestGaugeTransformAverage`) are unitary on every level `i ≤ K`. The proof
descends from the finest level: on the level `i` the average is the one-step average of the
unitary average of the level `i + 1` (`coe_gaugeTransformAverage_mem_unitary`), whose relative
transports along the axial words are, by (108) on the level `i + 1`
(`exists_relTransport_finestGaugeTransformAverage_eq_of_finer`, which asks the unitarity of the
averages on the levels `i + 2, …, K` only), the transports of the new averages along an axial
word, within `2 (d + 1) L C s` of `1`. BINDERS: `ρ`, `r` before `N`, `o`, `K`, `η`, `Y`, `s`,
`u`. -/
theorem exists_mem_unitary_finestGaugeTransformAverage_of_axial_of_curlBall (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ r > 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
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
      ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) i
            (Unitary.toUnits ∘ u) x : Aˣ) : A) ∈ unitary A := by
  obtain ⟨ρ, hρ, H108⟩ := exists_relTransport_finestGaugeTransformAverage_eq_of_finer ι A
  obtain ⟨ρu, hρu, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨r₁, hr₁, C₁, hC₁, H1⟩ :=
    exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall (ι := ι) A L hL
  obtain ⟨r₂, hr₂, C, -, H2⟩ :=
    exists_existsUnique_determination_axialWord_of_curlBall (ι := ι) A L hL
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * ((Fintype.card ι : ℝ) + 1) * L * C₁ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min r₁ (min r₂ (min (ρ / (X + 1)) (ρu / (X + 1)))) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min hr₁ (lt_min hr₂ (lt_min (by positivity) (by positivity)))
  refine ⟨ρ, hρ, r, hr0, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc u hax hloop
  have hs₁ : s ≤ r₁ := hsr.trans (by rw [hrdef]; exact min_le_left _ _)
  have hs₂ : s ≤ r₂ :=
    hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hXρ : X * s < ρ := by
    have h : s ≤ ρ / (X + 1) := hsr.trans (by
      rw [hrdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hXρu : X * s < ρu := by
    have h : s ≤ ρu / (X + 1) := hsr.trans (by
      rw [hrdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨hbr', -⟩ := H2 N hN o ho ho' K η hη hσ Y hY s hs hs₂ hYl hYc 1 rfl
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
  -- a path of the new averages in the units: within its length times `C₁ s` of `1`
  have hpath : ∀ j < K, ∀ (y : ι → ZMod (towerSize L N (j + 1))) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (Unitary.toUnits ∘ unitaryField Y hY) (j + 1)) y w : Aˣ) : A) - 1‖ ≤
        w.length * (C₁ * s) := by
    intro j hj y w
    have e : towerNewAverageUnits (fun q ↦ {axialWord o q})
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Unitary.toUnits ∘ unitaryField Y hY) (j + 1) =
        Unitary.toUnits ∘ towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)
          (j + 1) := by
      rw [hTU]
      exact hbr' (j + 1) (by omega)
    have hP : pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Unitary.toUnits ∘ unitaryField Y hY) (j + 1)) y w =
        Unitary.toUnits (pathHolonomy (Pi.single · 1)
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (j + 1)) y w) :=
      (congrArg (fun V ↦ pathHolonomy (Pi.single · 1) V y w) e).trans
        (map_pathHolonomy _ Unitary.toUnits _ _).symm
    rw [hP, Unitary.val_toUnits_apply]
    exact norm_pathHolonomy_sub_one_le (U := towerNewAverage (fun q ↦ {axialWord o q}) 1
      (unitaryField Y hY) (j + 1)) (e := (Pi.single · 1)) (x := y) (w := w)
      fun l _ ↦ hlinkU (j + 1) (by omega) l
  -- the loops of the new averages
  have hloopNew : ∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (Unitary.toUnits ∘ unitaryField Y hY) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ ≤ X * s := by
    intro j hj c t ht
    have hlen' : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
        2 * ((Fintype.card ι : ℝ) + 1) * L := by
      exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir
    refine (hpath j hj _ _).trans ?_
    calc ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) * (C₁ * s)
        ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) :=
          mul_le_mul_of_nonneg_right hlen' (by positivity)
      _ = X * s := by rw [hX]; ring
  -- the transports of the new averages along the axial words
  have hax1 : ∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (Unitary.toUnits ∘ unitaryField Y hY) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) (axialWord o q) : Aˣ) : A) - 1‖ ≤
        X * s := by
    intro j hj z q hq
    have hn : ∀ ν, (q ν).natAbs ≤ L := fun ν ↦ by
      obtain ⟨h₁, h₂⟩ := mem_blockOffsets.1 hq ν
      omega
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hlen : ((axialWord o q).length : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L := by
      have h' : ((axialWord o q).length : ℝ) ≤ (Fintype.card ι : ℝ) * L := by
        exact_mod_cast length_axialWord_le ho hn
      exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    refine (hpath j hj _ _).trans ?_
    calc ((axialWord o q).length : ℝ) * (C₁ * s)
        ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = X * s := by rw [hX]; ring
  have hbg : (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m) =
      fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ) := by
    funext m l
    simp [levelFieldN_one]
  have hnorm : ∀ w : Aˣ, (w : A) ∈ unitary A → ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    intro w hw
    have hwi : ((w⁻¹ : Aˣ) : A) ∈ unitary A := by
      rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem hw)]
      exact Unitary.star_mem hw
    calc ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ ≤ 1 * 1 :=
          mul_le_mul (norm_coe_unitary_le_one ⟨_, hw⟩) (norm_coe_unitary_le_one ⟨_, hwi⟩)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have alg : ∀ a b H P P' Q : Aˣ, P = 1 → P' = 1 → Q = 1 → a⁻¹ * P * b * P⁻¹ = H * P'⁻¹ →
      a⁻¹ * Q * b * Q⁻¹ = H := by
    intro a b H P P' Q hP hP' hQ h
    subst hP hP' hQ
    simpa using h
  have H := H108 L N K (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) u
    (fun j hj z q hq Γ hΓ ↦ by
      rw [Finset.mem_singleton.1 hΓ, hax j hj z q hq, levelFieldN_one]
      exact (pathHolonomy_one _ _ _).symm)
    hloop
  -- downward from the finest level
  have main : ∀ i, i ≤ K → ∀ m, i ≤ m → m ≤ K → ∀ x : ι → ZMod (towerSize L N m),
      ((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) m
          (Unitary.toUnits ∘ u) x : Aˣ) : A) ∈ unitary A := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro m hm hmK x
      obtain rfl : m = K := le_antisymm hmK hm
      rw [finestGaugeTransformAverage_self, Function.comp_apply, Unitary.val_toUnits_apply]
      exact (u x).prop
    | of_succ k hk ih =>
      have hlev : ∀ x : ι → ZMod (towerSize L N k),
          ((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) k
            (Unitary.toUnits ∘ u) x : Aˣ) : A) ∈ unitary A := by
        intro x
        -- (108) on the level `k + 1`, from the unitarity on the levels `k + 2, …, K`
        have hsm := H k hk (fun j hj hkj c t ht ↦ by
          rw [hbg]
          have hw := ih (j + 1) (by omega) (by omega)
            (torusBlockCenter L (towerSize L N j) c.site)
          have hl := hloopNew j hj c t ht
          exact ⟨hl.trans_lt hXρ, lt_of_le_of_lt
            (mul_le_of_le_one_left (norm_nonneg _) (hnorm _ hw)) (hl.trans_lt hXρ)⟩)
        have hV : (Unitary.toUnits ∘ levelFieldN A L N K
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (k + 1)) = 1 := by
          funext l
          simp [levelFieldN_one]
        have hP : ∀ V : LatticeLink (ι → ZMod (L * towerSize L N k)) ι → Aˣ, V = 1 →
            ∀ (y : ι → ZMod (L * towerSize L N k)) (w : List (ι × Bool)),
              pathHolonomy (Pi.single · 1) V y w = 1 := by
          rintro V rfl y w
          exact pathHolonomy_one _ _ _
        have hr : ∀ n ∈ blockOffsets (ι := ι) L,
            ∀ Γ ∈ ({axialWord o n} : Finset (List (ι × Bool))),
            ‖((relTransport (X := ι → ZMod (L * towerSize L N k)) (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod (L * towerSize L N k)) ι → Aˣ)
              (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (k + 1)
                (Unitary.toUnits ∘ u))
              (torusBlockCenter L (towerSize L N k) x) Γ : Aˣ) : A) - 1‖ < ρu := by
          intro n hn Γ hΓ
          have h := hsm x n hn Γ hΓ
          rw [hbg] at h
          have e : relTransport (X := ι → ZMod (L * towerSize L N k)) (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod (L * towerSize L N k)) ι → Aˣ)
              (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (k + 1)
                (Unitary.toUnits ∘ u))
              (torusBlockCenter L (towerSize L N k) x) Γ =
              pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q})
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (Unitary.toUnits ∘ unitaryField Y hY) (k + 1))
                (torusBlockCenter L (towerSize L N k) x) Γ := by
            unfold relTransport at h ⊢
            exact alg _ _ _ _ _ _ (hP _ hV _ _) (hP _ hV _ _) (pathHolonomy_one _ _ _) h
          rw [e, Finset.mem_singleton.1 hΓ]
          exact (hax1 k hk x n hn).trans_lt hXρu
        rw [finestGaugeTransformAverage_succ _ (show k + 1 ≤ K by omega)]
        exact coe_gaugeTransformAverage_mem_unitary harg
          (V := (1 : LatticeLink (ι → ZMod (L * towerSize L N k)) ι → Aˣ)) (fun _ ↦ by simp)
          (fun y ↦ ih (k + 1) le_rfl hk y) x hr
      intro m hm hmK x
      rcases eq_or_lt_of_le hm with h | hlt
      · subst h
        exact hlev x
      · exact ih m hlt hmK x
  exact fun i hi x ↦ main i hi i le_rfl hi x

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: as `exists_norm_sub_one_le_of_axial_of_curlBall` (the whole
torus; `≤` in place of `<`; the field condition on all fine links and plaquettes, the print's
(1.69) on `Ω_j`; the root average CMP 109 (0.4) iterated, not CMP 98 (42); `C` existential; the
second factor of (1.74) read as the average of `u₁`, PDF p. 89 printing `u₀ⁿ`; the loops of the
root averages of `(e^{iY})^u` within `ρ` of `1`, the print's (1.66) on `U′`), WITHOUT its
hypothesis `‖ū‖ ‖ū⁻¹‖ ≤ 2` on the averages of `u`, which is discharged here.

**CMP 99a (1.72)–(1.74) for the gauge of a given axial gauge, with the unitarity of its averages**
(PDF pp. 88–89; CMP 98 (64)–(87), (106)–(108)): for `L ≥ 2` there are `ρ > 0`, `r > 0` and
`C ≥ 0`, depending on `d`, `L` and `A` only, such that for every volume with `2 (R + 1) ≤ L N`,
every duplicate-free ordering `o` of all the directions, every depth `K` and spacing `η` with
`L^K η ≤ 1`, every Hermitian field `Y` with links at most `η s` and curls at most `η² s`,
`0 < s ≤ r`, and every unitary gauge `u` such that the root averages of `(e^{iY})^u` have trivial
transports along the axial words from every block centre of every level (64), (66), (67), loops
within `ρ` of `1` and average `1` on the coarsest level (81): the averages of `u` are unitary on
every level `i ≤ K`; `u` is the gauge of (106) at the unitary new averages (`chartGaugeLevel`);
(1.72) `u` is within `8 d C s` of `1`; (1.73) its averages on every level are within `8 d C s` of
`1`; (1.74) the relative transports (108) of its averages of the level `i + 1` from the centres of
the level `i`, along the axial words, are within `2 d C s L⁻ⁱ` of `1`. The hypothesis
`‖ū‖ ‖ū⁻¹‖ ≤ 2` of `exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall` and of
`exists_norm_sub_one_le_of_axial_of_curlBall` follows from the unitarity
(`exists_mem_unitary_finestGaugeTransformAverage_of_axial_of_curlBall`), where the number is `1`.
BINDERS: `ρ`, `r`, `C` before `N`, `o`, `K`, `η`, `Y`, `s`, `u`. -/
theorem exists_mem_unitary_and_norm_sub_one_le_of_axial_of_curlBall (hL : 2 ≤ L) :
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
      finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) 0
          (Unitary.toUnits ∘ u) = 1 →
      (∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) i
            (Unitary.toUnits ∘ u) x : Aˣ) : A) ∈ unitary A) ∧
      Unitary.toUnits ∘ u = chartGaugeLevel A L N o 1
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K ∧
      (∀ x, ‖((u x : unitary A) : A) - 1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s) ∧
      (∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) i
            (Unitary.toUnits ∘ u) x : Aˣ) : A) - 1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s) ∧
      ∀ i < K, ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
        ‖(relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
            (Unitary.toUnits ∘
              (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) (i + 1))
            (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
              (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (i + 1)
              (Unitary.toUnits ∘ u))
            (torusBlockCenter L (towerSize L N i) z) (axialWord o q) : A) - 1‖ ≤
          2 * (Fintype.card ι : ℝ) * C * s * ((L : ℝ)⁻¹) ^ i := by
  obtain ⟨ρ₁, hρ₁, r₁, hr₁, HU⟩ :=
    exists_mem_unitary_finestGaugeTransformAverage_of_axial_of_curlBall (ι := ι) A L hL
  obtain ⟨ρ₂, hρ₂, r₂, hr₂, C₂, -, HI⟩ :=
    exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall (ι := ι) A L hL
  obtain ⟨ρ₃, hρ₃, r₃, hr₃, C, hC, HB⟩ :=
    exists_norm_sub_one_le_of_axial_of_curlBall (ι := ι) A L hL
  refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), min r₁ (min r₂ r₃),
    lt_min hr₁ (lt_min hr₂ hr₃), C, hC, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc u hax hloop h81
  have hnorm : ∀ w : Aˣ, (w : A) ∈ unitary A → ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    intro w hw
    have hwi : ((w⁻¹ : Aˣ) : A) ∈ unitary A := by
      rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem hw)]
      exact Unitary.star_mem hw
    calc ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ ≤ 1 * 1 :=
          mul_le_mul (norm_coe_unitary_le_one ⟨_, hw⟩) (norm_coe_unitary_le_one ⟨_, hwi⟩)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hU := HU N hN o ho ho' K η hη hσ Y hY s hs (hsr.trans (min_le_left _ _)) hYl hYc u hax
    fun j hj c t ht ↦ (hloop j hj c t ht).trans_le (min_le_left _ _)
  have hu : ∀ j < K, ∀ z : ι → ZMod (towerSize L N j),
      ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
          (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) z) : Aˣ) : A)‖ *
        ‖(((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
          (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) z))⁻¹ : Aˣ) : A)‖ ≤
        2 :=
    fun j hj z ↦ (hnorm _ (hU (j + 1) (by omega) _)).trans one_le_two
  have hs₂ : s ≤ r₂ := hsr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₃ : s ≤ r₃ := hsr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hid, -⟩ := HI N hN o ho ho' K η hη hσ Y hY s hs hs₂ hYl hYc u hax
    (fun j hj c t ht ↦ (hloop j hj c t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    hu h81
  obtain ⟨h72, h73, h74⟩ := HB N hN o ho ho' K η hη hσ Y hY s hs hs₃ hYl hYc u hax
    (fun j hj c t ht ↦ (hloop j hj c t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    hu h81
  exact ⟨hU, hid, h72, h73, h74⟩

end Axial

end LatticeGauge
