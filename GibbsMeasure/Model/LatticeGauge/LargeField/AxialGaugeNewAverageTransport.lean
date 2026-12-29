/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGaugeAverageTransport

/-!
# The relative transports of the averages of the gauge of the axial gauge: CMP 98 (108)

T. Bałaban, CMP 98 (1985), 17, §C, (64)–(108), PDF pp. 29–33 (extract; PDF p. 33 read as an
image): for a configuration `U′ = U₁^u` in the axial gauge (64), (66), (67) relative to the
backgrounds `Ū₀^j`, the averages `(R̄₀u)^j` of the gauge (78)–(80) have the relative transports
(108), `(R̄₀u^j)⁻¹(x_{j+1}) R(Ū₀^j(Γ_{x_{j+1},x_j})) (R̄₀u^j)(x_j)` equal to
`(R̄^j_{0,x_{j+1}} Ū̄₁^j)(Γ_{x_{j+1},x_j})`
(double bar: the new averages `Ū̄₁^j` of (89)–(91)). The print obtains (108) from (84), (85) and
(97)–(100) through the closed form (101)–(107). Here (108) is composed from the carrier's
statements of those steps: the new averages of the transform are the new averages of the field
conjugated by the averages of the gauge (`towerNewAverageUnits_gaugeTransform_field_apply`, (84),
(97), (99)), and the new averages of a field axial at every finer level are its averages
(`towerNewAverageUnits_toUnits_apply_of_axial`, (92) at `u = 1`).

* `exists_relTransport_finestGaugeTransformAverage_eq`: (108) at every unitary background `U₀`
  and for every contour choice, from the axial gauge (64), (66), (67) of `W^u`.
* `exists_eq_chartGaugeLevelOf_one_towerNewAverageUnits_of_axial`: at the unit background, with one
  axial word per offset, the gauge `u` of the axial gauge with (81) is the formula (107) at the new
  averages of the field: the print's "`u` is given by (106)" (PDF p. 33).

**Weaker than the print, said first.** The averages of fields are the carrier's root averages, CMP
109 (0.4) iterated (`levelFieldN`), not the single-contour average CMP 98 (42), and the new averages
are built on them (`towerNewAverageUnits`, the print's `Ū̄₁^j` times the root average of the
background). The logarithms are read on a ball of `A` displayed as hypotheses: the loops of the root
averages of `W^u` and of the new averages of `W`, and the latter conjugated by the averages of `u`,
within `ρ` of `1` (in the print the standing smallness of the fields of §C, not composed here). The
whole torus. For a contour choice other than single axial words (e.g. `contourFamily`) the axial
hypothesis is not a gauge condition: the print's instance is `F q = {axialWord o q}`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (ι A) in
/-- A THEOREM at every unitary background and every contour choice, under displayed branch
hypotheses (weaker than the print, said first: the root averages are CMP 109 (0.4) iterated, not
CMP 98 (42); the loops of the root averages of `W^u`, of the new averages of `W` and of their
conjugates by the averages of `u` within `ρ` of `1`, in the print the standing smallness of the
fields of CMP 98 §C; the whole torus). **CMP 98 (108) from the axial gauge** (CMP 98 (64), (66),
(67), (84), (92), (97)–(100), (108), PDF pp. 29–33): there is `ρ > 0`, depending on `A` only, such
that on every tower, for every contour choice `F`, every unitary background `U₀`, field `W` and
gauge `u`, if the root averages of `U′ = W^u` have the transports of those of `U₀` along the chosen
contours from every block centre of every level (64), (66), (67), then on every level `i + 1 ≤ K`
the relative transport of the average `(R̄₀u)^{K-i-1}` of `u` (`finestGaugeTransformAverage`, (78)–
(80)) at the averaged background along a chosen contour from a centre is the transport of the new
average of `W` (`towerNewAverageUnits`, (89)–(91)) times the inverse transport of the background
(108). -/
theorem exists_relTransport_finestGaugeTransformAverage_eq :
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
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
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
      ∀ i < K, ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ F q,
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
  intro L N K _ _ F U₀ W u hax hloop hsmall i hi z q hq Γ hΓ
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
  have hG := towerNewAverageUnits_gaugeTransform_field_apply F hρ (S := fun _ ↦ Set.univ)
    (fun _ _ _ _ ↦ ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩) U₀
    (Unitary.toUnits ∘ W) (Unitary.toUnits ∘ u) (fun j hj c _ t ht ↦ hsmall j hj c t ht)
    (fun j hj _ _ z _ ↦ Or.inl fun n hn Γ hΓ ↦ by rw [hU']; exact hax' j hj z n hn Γ hΓ)
    (i := i + 1) hi
  have hfun : towerNewAverageUnits F U₀ (Unitary.toUnits ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (i + 1) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (finestGaugeTransformAverage F L N K
          (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) (Unitary.toUnits ∘ u))
        (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ W) (i + 1)) := by
    funext c
    rw [← hU', hG c (Set.mem_univ c), gaugeTransform_apply]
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

variable (ι A) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM under displayed branch hypotheses (weaker than the print, said first: the root averages
are CMP 109 (0.4) iterated, not CMP 98 (42); the loops of the root averages of `W^u`, of the new
averages of `W` and of their conjugates by the averages of `u` within `ρ` of `1`; the whole torus;
the gauge and the formula are unit-valued). One axial word per offset, as in the print (CMP 98
(52)). **At the unit background the gauge of the axial gauge is the formula (107) at the new
averages of the field** (CMP 98 (64)–(87), (101)–(108), PDF pp. 29–33: "`u` is determined uniquely
in terms of `U₁` and is given by (106)", as used in CMP 99a Theorem 4, PDF p. 88): there is
`ρ > 0`, depending on `A` only, such that on every tower, for every order `o` of the directions,
every field `W` and every gauge `u`, if the root averages of `W^u` have trivial transports along
the axial words from every block centre of every level (64), (66), (67) and the average of `u` on
the coarsest level is `1` (81), then `u` is `chartGaugeLevelOf` at the axial transport, the unit
backgrounds and the new averages `Ū̄₁^j` of `W` (`towerNewAverageUnits`, (89)–(91)). The relative
transports (108), a hypothesis of
`eq_chartGaugeLevelOf_one_of_finestGaugeTransformAverage`, are discharged by
`exists_relTransport_finestGaugeTransformAverage_eq`. -/
theorem exists_eq_chartGaugeLevelOf_one_towerNewAverageUnits_of_axial :
    ∃ ρ > 0, ∀ (L N K : ℕ) [NeZero L] [NeZero N] (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (u : (ι → ZMod (towerSize L N K)) → unitary A),
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) (axialWord o q) = 1) →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q}) 1
            (Unitary.toUnits ∘ W) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ ∧
        ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
            (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) c.site) : Aˣ) : A)‖ *
          ‖(((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
            (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) c.site))⁻¹ : Aˣ) : A)‖ *
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits (fun q ↦ {axialWord o q}) 1
            (Unitary.toUnits ∘ W) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ) →
      finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) 0
          (Unitary.toUnits ∘ u) = 1 →
      Unitary.toUnits ∘ u = chartGaugeLevelOf L N (MonoidHom.id Aˣ)
        (fun M V x ↦ pathHolonomy (Pi.single · 1) V
          (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)))
        1 (towerNewAverageUnits (fun q ↦ {axialWord o q}) 1 (Unitary.toUnits ∘ W)) K := by
  obtain ⟨ρ, hρ, hcore⟩ := exists_relTransport_finestGaugeTransformAverage_eq ι A
  refine ⟨ρ, hρ, ?_⟩
  intro L N K _ _ o ho ho' W u hax hloop hsmall h81
  have hbg : (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m) =
      fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ) := by
    funext m l
    simp [levelFieldN_one]
  have h108 := hcore L N K (fun q ↦ {axialWord o q}) 1 W u
    (fun j hj z q hq Γ hΓ ↦ by
      rw [Finset.mem_singleton.1 hΓ, hax j hj z q hq, levelFieldN_one]
      exact (pathHolonomy_one _ _ _).symm)
    hloop (fun j hj c t ht ↦ by rw [hbg]; exact hsmall j hj c t ht)
  rw [hbg] at h108
  have hc : ∀ (M : ℕ) [NeZero M] (V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (z : ι → ZMod M),
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M
        (torusBlockCenter L M z))) (axialWord o (torusBlockOffset L M (torusBlockCenter L M z))) =
        1 := by
    intro M _ V z
    simp [torusBlockOffset_torusBlockCenter, axialWord_zero]
  refine eq_chartGaugeLevelOf_one_of_finestGaugeTransformAverage (MonoidHom.id Aˣ)
    (fun M V x ↦ pathHolonomy (Pi.single · 1) V
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)))
    (isContourChoice_axialWord ho ho') (fun i V z ↦ hc (towerSize L N i) V z)
    (fun i x ↦ pathHolonomy_one _ _ _) _ _ h81 (fun i hi x ↦ ?_)
  have h := h108 i hi (torusBlockIndex L (towerSize L N i) x)
    (torusBlockOffset L (towerSize L N i) x) (torusBlockOffset_mem_blockOffsets x)
    (axialWord o (torusBlockOffset L (towerSize L N i) x)) (Finset.mem_singleton_self _)
  unfold relTransport at h
  have hV : (Unitary.toUnits ∘ levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1)) = 1 := by
    funext l
    simp [levelFieldN_one]
  have hP : ∀ V : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → Aˣ, V = 1 →
      ∀ (y : ι → ZMod (L * towerSize L N i)) (w : List (ι × Bool)),
        pathHolonomy (Pi.single · 1) V y w = 1 := by
    rintro V rfl y w
    exact pathHolonomy_one _ _ _
  have hx := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L)
    (N := towerSize L N i) x
  have hend : pathEnd (Pi.single · (1 : ZMod (L * towerSize L N i)))
      (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
      (axialWord o (torusBlockOffset L (towerSize L N i) x)) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact hx
  have alg2 : ∀ a b b' H P P' : Aˣ, b = b' → P = 1 → P' = 1 →
      a⁻¹ * P * b * P⁻¹ = H * P'⁻¹ → a⁻¹ * b' = H := by
    intro a b b' H P P' hb hP hP' h
    subst hb hP hP'
    simpa using h
  have alg3 : ∀ a b H Q : Aˣ, Q = 1 → a⁻¹ * b = H → a⁻¹ * Q * b * Q⁻¹ = H * Q⁻¹ := by
    intro a b H Q hQ h
    subst hQ
    simpa using h
  simp only [MonoidHom.id_apply]
  exact alg3 _ _ _ _ (pathHolonomy_one _ _ _)
    (alg2 _ _ _ _ _ _ (congrArg (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (i + 1)
      (Unitary.toUnits ∘ u)) hend) (hP _ hV _ _) (hP _ hV _ _) h)

end LatticeGauge
