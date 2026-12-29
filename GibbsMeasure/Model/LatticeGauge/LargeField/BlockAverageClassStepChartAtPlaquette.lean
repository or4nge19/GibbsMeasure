/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOfGerm
public import GibbsMeasure.Model.LatticeGauge.LargeField.SpecialUnitaryTreeGauge

/-!
# The one-step hypotheses at a regular background for a member of `IsBlockAverage`

T. Bałaban, CMP 98 (1985) 17, §D, (109), (121)–(125), (139)–(140), Proposition 3, with a member `𝓐`
of `IsBlockAverage` in the place of the average (15) of the print.

* `IsBlockAverage.exists_germ`: the germ of a member at the flat field, extended to all complex
  fields by the linear part on the central ones;
* `IsBlockAverage.exists_isStepChartAtPlaquette`: the normalised step of a member satisfies
  `IsStepChartAtPlaquette`, with constants bound before the volume, the background and the link, and
  is `exp (-ν(c₋)) 𝓐(V)(c) exp (ν(c₊))` at every pair of `SU(n)` fields;
* `exists_isStepChartAtPlaquette_torusSpecialUnitaryBlockAverageMap`,
  `exists_isStepChartAtPlaquette_lieMeanExtendedBlockAverageMap`: the averages (0.4) and (0.12) of
  CMP 109.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The germ of a member at the flat field, on all complex fields** (CMP 98 (121)–(125) at the
flat background): on a torus `N ≥ M₀` there is `g`, analytic at `0`, `g 0 = 0`, with linear part
`linearAverageC` in every direction, and `𝓐 (e^{iZ}) = e^{i g(Z)}` for `Z` Hermitian traceless near
`0`. It is the germ of the class on the traceless part and the linear part on the central one. -/
theorem IsBlockAverage.exists_germ
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {N : ℕ} [NeZero N] (hN : M₀ ≤ N) :
    ∃ g : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix n n ℂ,
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ (∀ w, fderiv ℂ g 0 w = linearAverageC L N w) ∧
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (c : LatticeLink (ι → ZMod N) ι),
          ((𝓐 N (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) = NormedSpace.exp (I • g Z c) := by
  obtain ⟨τ, hτ0, hτfix, -⟩ := exists_tracelessProjection (n := n)
  obtain ⟨σ, hσ⟩ : ∃ σ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ]
      ↥(tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι)), ∀ w l,
        (σ w : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) l = τ (w l) :=
    ⟨(ContinuousLinearMap.pi fun l ↦ τ.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ Matrix n n ℂ) l)).codRestrict _
      fun w l ↦ hτ0 (w l), fun _ _ ↦ rfl⟩
  have hσfix : ∀ w ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι),
      (σ w : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = w :=
    fun w hw ↦ funext fun l ↦ (hσ w l).trans (hτfix _ (hw l))
  obtain ⟨G, hG0, hGa, hGlin, hGsu⟩ := h𝓐.analytic N hN
  have hD : ∀ h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι)),
      fderiv ℂ G 0 h =
        linearAverageC L N (h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
    fun h ↦ fderiv_apply_eq_of_hasDerivAt_real_line hGa.differentiableAt (by simpa using hGlin h)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ), ∀ w, Λ w = linearAverageC L N w :=
    ⟨fderiv ℂ (coarseLogC (A := Matrix n n ℂ) L N) 0, fderiv_coarseLogC_zero⟩
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ), ∀ w, Λ' w = Λ w - Λ (σ w) :=
    ⟨Λ - Λ.comp ((Submodule.subtypeL _).comp σ), fun w ↦ by simp⟩
  have h1 : AnalyticAt ℂ (fun w ↦ G (σ w)) 0 := hGa.comp_of_eq (σ.analyticAt 0) (map_zero σ)
  have h2 : HasFDerivAt (fun w ↦ G (σ w)) ((fderiv ℂ G 0).comp σ) 0 := by
    have h : HasFDerivAt G (fderiv ℂ G 0) (σ 0) := by
      rw [map_zero]
      exact hGa.differentiableAt.hasFDerivAt
    exact h.comp 0 σ.hasFDerivAt
  refine ⟨fun w ↦ G (σ w) + Λ' w, h1.add (Λ'.analyticAt 0), by simp [hG0], fun w ↦ ?_, ?_⟩
  · have h3 : HasFDerivAt (fun w ↦ G (σ w) + Λ' w) ((fderiv ℂ G 0).comp σ + Λ') 0 :=
      h2.add Λ'.hasFDerivAt
    rw [h3.fderiv, _root_.add_apply, ContinuousLinearMap.comp_apply, hD,
      hΛ', hΛ, hΛ, add_sub_cancel]
  · filter_upwards [(σ.continuous.tendsto' 0 0 (map_zero σ)).eventually hGsu] with Z hZ' hZ htr c
    have hσZ := hσfix Z htr
    have hs : fieldStar (σ Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = σ Z := by
      rw [hσZ, hZ]
    have e : specialUnitaryField Z hZ htr = specialUnitaryField (σ Z : _) hs (σ Z).2 :=
      funext fun l ↦ Subtype.ext (by rw [coe_specialUnitaryField, coe_specialUnitaryField, hσZ])
    have h0 : Λ' Z = 0 := by rw [hΛ', hσZ, sub_self]
    rw [e, hZ' hs c, h0, add_zero]

/-- **The one-step hypotheses at a regular background, for a member of the class** (CMP 98 §D,
(109), (121)–(125), (139)–(140), Proposition 3, with a member `𝓐` in the place of the average (15)
of the print, which asserts the extension to other averages without proof, p. 20). There are a step
`S` of a background and a field with values in the units and constants `r`, `B`, `α₀`, `C₁′`, all
bound before the volume, the background and the coarse link, such that `S` satisfies
`IsStepChartAtPlaquette` on every torus of side `M ≥ M₀`, and at EVERY pair of `SU(n)` fields it is
the normalised average `S(V₀, V)_c = exp (-ν(c₋)) 𝓐(V)(c) exp (ν(c₊))`, `ν` the contour average of
the logarithms of the relative contour variables of `V` at `V₀` (CMP 98 (62)–(63), (105), the mean
over the contour family of CMP 109 p. 252). Without the last clause the statement says nothing about
`𝓐`.

AGAINST THE PRINT: the constants depend on the member (its germ, and the radius on which it is the
exponential of the germ), on `n` and on `d`, `L`; those of the print on `d` and `L`. They cannot be
bound before the member (`exists_not_isStepChartAtPlaquette_ite`). The backgrounds of the bundle are
the `U(n)` fields; those of the print take values in the gauge group. -/
theorem IsBlockAverage.exists_isStepChartAtPlaquette
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B α₀ C₁' : ℝ),
      0 ≤ B ∧ 0 ≤ C₁' ∧ IsStepChartAtPlaquette L M₀ S r B α₀ C₁' ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
          (c : LatticeLink (ι → ZMod M) ι),
          S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V) c =
            expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L
                (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
                (torusBlockCenter L M c.site)) *
              Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (𝓐 M V c)) *
              expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L
                (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
                (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
  classical
  -- the fixed torus and the germ there
  obtain ⟨N, hNe⟩ : ∃ N : ℕ, N = max M₀ 4 := ⟨_, rfl⟩
  have h4 : 4 ≤ N := hNe ▸ le_max_right _ _
  have hN : M₀ ≤ N := hNe ▸ le_max_left _ _
  have h3 : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  obtain ⟨g, hg, hg0, hlin, hgsu⟩ := h𝓐.exists_germ hN
  obtain ⟨rg, hrg, hgb⟩ := Metric.eventually_nhds_iff_ball.1 hgsu
  obtain ⟨rl, hrl, hlb⟩ := Metric.eventually_nhds_iff_ball.1
    (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.1
  obtain ⟨rc, hrc, H3⟩ := exists_combGauge_pair_of_plaquette_le (ι := ι) (Matrix n n ℂ) L
  -- the smallness of the links in the comb gauge
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (1 / ((Fintype.card n : ℝ) + 1)) (min rg rl / π) := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have hδ0 : 0 < δ := hδ ▸ lt_min (by positivity) (div_pos (lt_min hrg hrl) hπ)
  have hδπ : π / 2 * δ < min rg rl := by
    have h1 : δ * π ≤ min rg rl := (le_div_iff₀ hπ).1 (hδ ▸ min_le_right _ _)
    have h2 := lt_min hrg hrl
    linarith
  obtain ⟨rs, hrs, hrsδ⟩ := exists_pos_lt_of_continuous
    (f := fun s : ℝ ↦ Real.exp s * Real.exp s - 1) (by fun_prop) (by simp) hδ0
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = min rs rc := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := hr₁ ▸ lt_min hrs hrc
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = r₁ / (Kc + 1) := ⟨_, rfl⟩
  have hα₁0 : 0 < α₁ := by rw [hα₁]; positivity
  have hKα : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α₁) ≤ r₁ := by
    have h1 : α₁ * (Kc + 1) = r₁ := by rw [hα₁]; field_simp
    have h2 : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α₁) = Kc * α₁ := by
      rw [hKc, mul_assoc]
    rw [h2]
    nlinarith
  choose ρ hρD hρ using fun μ : ι ↦ exists_doubleBlockLinks_read (L := L) h3 μ
  obtain ⟨r, B, α₀, C₁', hB, hC, H⟩ :=
    exists_isStepChartAtPlaquette_of_germ h4 hg hg0 hlin hρD hρ hr₁0 hα₁0
  -- the root: the member at pairs of `SU(n)` fields, the germ in the comb gauge elsewhere
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ι → (LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) →
      (LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) → (Matrix n n ℂ)ˣ, ∀ μ W₀ W,
      Sm μ W₀ W = (combGauge (univ : Finset ι).toList (ZMod.torusCast (L * N) fun κ ↦
          (L : ℤ) * ((0 : ι → ZMod N) κ).val) W₀ (torusBlockCenter L N 0))⁻¹ *
        expUnit (I • g (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ then
          -(I • localLog ℂ (Matrix n n ℂ) ((LatticeGauge.gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) (combGauge (univ : Finset ι).toList
              (ZMod.torusCast (L * N) fun κ ↦ (L : ℤ) * ((0 : ι → ZMod N) κ).val) W₀)
            W l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) else 0) ⟨0, μ⟩) *
        combGauge (univ : Finset ι).toList (ZMod.torusCast (L * N) fun κ ↦
          (L : ℤ) * ((0 : ι → ZMod N) κ).val) W₀ (torusBlockCenter L N (0 + Pi.single μ 1)) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hφ : Function.Injective fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦
      (Unitary.toUnits ∘ toUnitaryField U : LatticeLink (ι → ZMod (L * N)) ι → _) :=
    fun U U' h ↦ funext fun l ↦ Subtype.ext
      (congrArg Units.val (congrFun h l : Unitary.toUnits (toUnitaryField U l) = _))
  obtain ⟨R, hRsu, hRsm⟩ : ∃ R : ι → (LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) →
      (LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) → (Matrix n n ℂ)ˣ,
      (∀ μ U₀ U, R μ (Unitary.toUnits ∘ toUnitaryField U₀) (Unitary.toUnits ∘ toUnitaryField U) =
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (𝓐 N U ⟨0, μ⟩))) ∧
      ∀ μ W₀ W, (¬ ∃ U₀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        Unitary.toUnits ∘ toUnitaryField U₀ = W₀ ∧ Unitary.toUnits ∘ toUnitaryField U = W) →
          R μ W₀ W = Sm μ W₀ W := by
    refine ⟨fun μ W₀ W ↦ if h : ∃ U₀ U : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.specialUnitaryGroup n ℂ, Unitary.toUnits ∘ toUnitaryField U₀ = W₀ ∧
          Unitary.toUnits ∘ toUnitaryField U = W then
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (𝓐 N h.choose_spec.choose ⟨0, μ⟩))
      else Sm μ W₀ W, fun μ U₀ U ↦ ?_, fun μ W₀ W h ↦ dite_eq_right h⟩
    have h : ∃ U₀' U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        Unitary.toUnits ∘ toUnitaryField U₀' = Unitary.toUnits ∘ toUnitaryField U₀ ∧
          Unitary.toUnits ∘ toUnitaryField U' = Unitary.toUnits ∘ toUnitaryField U :=
      ⟨U₀, U, rfl, rfl⟩
    dsimp only
    rw [dite_eq_left h, hφ h.choose_spec.choose_spec.2]
  have hR := H M₀ R fun μ W₀ h hh hp z hz ↦ ?_
  · refine ⟨_, r, B, α₀, C₁', hB, hC, hR, fun M _ hM V₀ V c ↦ ?_⟩
    have hrd : ∀ U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
        (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
          (Unitary.toUnits ∘ toUnitaryField U) (ρ c.dir M c.site l) else 1) =
        Unitary.toUnits ∘ toUnitaryField fun l ↦
          if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then U (ρ c.dir M c.site l) else 1 :=
      fun U ↦ funext fun l ↦ by
        simp only [Function.comp_apply, toUnitaryField]
        split_ifs <;> simp
    have h𝓐M : 𝓐 N (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
        V (ρ c.dir M c.site l) else 1) ⟨0, c.dir⟩ = 𝓐 M V c :=
      h𝓐.apply_eq_of_box hN hM _ _ ⟨0, c.dir⟩ c rfl fun v ν hv hv' ↦ by
        dsimp only
        rw [ite_eq_left (mem_doubleBlockLinks_torusBlockCenter_add 0 c.dir hv hv'),
          hρ c.dir M c.site v ν hv hv']
    rw [hrd V₀, hrd V, hRsu, h𝓐M]
  -- the root in the comb gauge
  rcases isEmpty_or_nonempty n with hn | hn
  · have : Subsingleton (Matrix n n ℂ)ˣ := ⟨fun a b ↦ Units.ext (Subsingleton.elim _ _)⟩
    exact Subsingleton.elim _ _
  have hcomb : combGauge (univ : Finset ι).toList (ZMod.torusCast (L * N) fun κ ↦
      (L : ℤ) * ((0 : ι → ZMod N) κ).val) (Unitary.toUnits ∘ W₀) = Unitary.toUnits ∘ h := by
    rw [hh]
    exact funext fun x ↦ (map_pathHolonomy W₀ Unitary.toUnits _ _).symm
  by_cases hsu : ∃ U₀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      Unitary.toUnits ∘ toUnitaryField U₀ = Unitary.toUnits ∘ W₀ ∧
        Unitary.toUnits ∘ toUnitaryField U = expField z * (Unitary.toUnits ∘ W₀)
  swap
  · rw [hRsm μ _ _ hsu, hSm, hcomb]
    rfl
  obtain ⟨U₀, U, hU₀, hU⟩ := hsu
  have hU₀' : toUnitaryField U₀ = W₀ :=
    funext fun l ↦ Unitary.toUnits_injective (congrFun hU₀ l)
  rw [← hU, ← hU₀, hRsu]
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      u = combGauge (univ : Finset ι).toList (ZMod.torusCast (L * N) fun κ ↦
        (L : ℤ) * ((0 : ι → ZMod N) κ).val) U₀ := ⟨_, rfl⟩
  have huh : Matrix.specialUnitaryGroup.toUnitary ∘ u = h := by
    rw [hu, hh, ← hU₀']
    exact funext fun x ↦ map_pathHolonomy U₀ Matrix.specialUnitaryGroup.toUnitary _ _
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      W = LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U :=
    ⟨_, rfl⟩
  have hWg : ∀ l, LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ h) (Unitary.toUnits ∘ toUnitaryField U) l =
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (W l)) := fun l ↦ by
    rw [hW, ← huh]
    simp only [gaugeTransform_apply, map_mul, map_inv, Function.comp_apply]
  obtain ⟨Y, -, hYn, hred⟩ := H3 N h4 ⟨0, μ⟩ W₀ h hh α₁ hα₁0.le
    (hKα.trans (hr₁ ▸ min_le_right _ _)) hp
  have hrsr : r₁ ≤ rs := hr₁ ▸ min_le_left _ _
  have hz₁ := mem_ball_zero_iff.1 hz
  have hWδ : ∀ l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩,
      ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ := fun l hl ↦ by
    have h1 := (hred z (ball_subset_ball (hr₁ ▸ min_le_right _ _) hz)).1 l hl
    rw [← hU, hWg l] at h1
    have h2 := (norm_coe_expField_pair_sub_one_le (r := rs) (Y := Y)
      (z := fun l ↦ (h l.site : Matrix n n ℂ) * z l *
        ((star (h l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ))
      (fun l ↦ (norm_le_pi_norm Y l).trans (hYn.trans (hKα.trans hrsr))) (fun l ↦ by
        rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
        exact ((norm_le_pi_norm z l).trans hz₁.le).trans hrsr) l).2.1
    rw [← h1] at h2
    exact h2.trans hrsδ.le
  -- the logarithm of the gauged field on the double block
  have hδn : δ < 2 / (Fintype.card n : ℝ) := by
    have hk : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
    refine (hδ ▸ min_le_left _ _ : δ ≤ 1 / ((Fintype.card n : ℝ) + 1)).trans_lt ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨Z, hZs, hZt, hZn, hZe⟩ := exists_specialUnitaryField_eq_of_norm_sub_one_le W hδ0.le hδn
  obtain ⟨X, hX⟩ : ∃ X : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ, ∀ l, X l =
      if l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ then Z l else 0 := ⟨_, fun _ ↦ rfl⟩
  have hXs : fieldStar X = X := funext fun l ↦ by
    rw [fieldStar_apply, hX]
    split_ifs
    · exact congrFun hZs l
    · exact star_zero _
  have hXt : X ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) := fun l ↦ by
    rw [hX]
    split_ifs
    · exact hZt l
    · exact Matrix.trace_zero n ℂ
  have hXn : ‖X‖ < min rg rl := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_) hδπ
    rw [hX]
    split_ifs
    · exact hZn l
    · rw [norm_zero]
      positivity
  have hcut : (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ then
      -(I • localLog ℂ (Matrix n n ℂ) ((LatticeGauge.gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (Unitary.toUnits ∘ toUnitaryField U) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) else 0) = X :=
    funext fun l ↦ by
    rw [hX]
    split_ifs with hl
    · have h1 : ((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (W l)) :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = NormedSpace.exp (I • Z l) :=
        congrArg Subtype.val (hZe l (hWδ l hl)).symm
      rw [hWg l, h1, hlb (I • Z l) (by
        rw [mem_ball_zero_iff, norm_smul, norm_I, one_mul]
        exact ((hZn l).trans_lt hδπ).trans_le (min_le_right _ _)), smul_smul, I_mul_I,
        neg_one_smul, neg_neg]
    · rfl
  have h𝓐W : 𝓐 N W ⟨0, μ⟩ = 𝓐 N (specialUnitaryField X hXs hXt) ⟨0, μ⟩ :=
    h𝓐.congr N _ _ _ fun l hl ↦ (hZe l (hWδ l hl)).symm.trans
      (Subtype.ext (by rw [coe_specialUnitaryField, coe_specialUnitaryField, hX, ite_eq_left hl]))
  have hval : Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (𝓐 N W ⟨0, μ⟩)) =
      expUnit (I • g X ⟨0, μ⟩) := by
    refine Units.ext ?_
    rw [coe_expUnit, h𝓐W, ← hgb X (mem_ball_zero_iff.2 (hXn.trans_le (min_le_left _ _))) hXs hXt]
    rfl
  have hcov : 𝓐 N U ⟨0, μ⟩ = (u (torusBlockCenter L N 0))⁻¹ * 𝓐 N W ⟨0, μ⟩ *
      u (torusBlockCenter L N (0 + Pi.single μ 1)) := by
    rw [hW, h𝓐.gaugeTransform N u U, gaugeTransform_apply]
    simp only [Function.comp_apply, LatticeLink.target]
    group
  rw [hcut, ← hval, hcov, ← huh]
  simp only [map_mul, map_inv, Function.comp_apply]

/-- **The average (0.4) of CMP 109 satisfies the one-step hypotheses at regular backgrounds**, on
tori of every side (`isStepChartAtPlaquette_stepNewAverageUnits`, for the continued step of the
carrier, asks `M ≥ 4`). -/
theorem exists_isStepChartAtPlaquette_torusSpecialUnitaryBlockAverageMap :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B α₀ C₁' : ℝ),
      0 ≤ B ∧ 0 ≤ C₁' ∧ IsStepChartAtPlaquette L 1 S r B α₀ C₁' ∧
      ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
          (c : LatticeLink (ι → ZMod M) ι),
          S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V) c =
            expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L
                (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
                (torusBlockCenter L M c.site)) *
              Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
                (torusSpecialUnitaryBlockAverageMap L M V c)) *
              expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L
                (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
                (torusBlockCenter L M (c.target (Pi.single · 1)))) :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_isStepChartAtPlaquette

/-- **The average (0.12) of CMP 109 with the Lie mean (0.10) satisfies the one-step hypotheses at
regular backgrounds**, at a threshold `ω` of `IsLieMeanThreshold`, on tori of side at least `3`. -/
theorem exists_isStepChartAtPlaquette_lieMeanExtendedBlockAverageMap {ω : ℝ}
    (hω : IsLieMeanThreshold ι n L ω) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B α₀ C₁' : ℝ),
      0 ≤ B ∧ 0 ≤ C₁' ∧ IsStepChartAtPlaquette L 3 S r B α₀ C₁' ∧
      ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
          (c : LatticeLink (ι → ZMod M) ι),
          S M (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V) c =
            expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L
                (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
                (torusBlockCenter L M c.site)) *
              Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
                (lieMeanExtendedBlockAverageMap ω L M V c)) *
              expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L
                (Unitary.toUnits ∘ toUnitaryField V₀) (Unitary.toUnits ∘ toUnitaryField V)
                (torusBlockCenter L M (c.target (Pi.single · 1)))) :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hω).exists_isStepChartAtPlaquette

end LatticeGauge
