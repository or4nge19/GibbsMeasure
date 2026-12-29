/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRealMinimiserOf
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# No axial continuation along the twist tube at a collar plaquette

The tower condition (iv) (`LargeField.TowerCondition`, `LargeField.TowerConditionOf`) and the
leaves that quantify over the axial continuations along the twist tube
(`LargeField.IsAxialContinuation`, `LargeField.IsAxialContinuationOf`) read the tube
`twistTube e V α₁ Ξ`, `‖B l‖ < α₁` on the links meeting `Ξ`: the neighbourhood of CMP 98 (158),
the size of the twist only (the gradient bound of CMP 109 (1.13) is condition (ii), in
`IsSmallTwist`). A continuation asks, at every real point `B` of the tube, for an axial minimiser
in the class of constant `ε₀` with the data of `exp (i ξ B) U`. The data freeze the minimiser on
the links of layer `0` (`apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map`) and the class
bounds the plaquettes of layer `0` meeting `Ω₀` by `ε₀` (`domainRegularSet`; the layer thresholds
are those of CMP 99 (1.7)). At the constants of `analyticityDomains(Of)` the class constant is the
small-field threshold `𝔭.ε₀` of CMP 109 (1.2), chosen after and below the radii, whereas the
functions `U_n(V)` of CMP 109 p. 262 are those of CMP 102b Theorem 1 and Proposition 9, whose
constants depend on `d` and `L` only, with the continuation domain CMP 102b (172). That this class
constant is the cause of the vacuity below is INFERRED from CMP 102b Introduction L52–62 (its
constants `a₀, a₁, B₃` depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field
`ε₀` is chosen small, below the radii),
not compiled. So:

* `IsAxialContinuationOf.norm_plaquetteHolonomy_twistedField_sub_one_lt`: a continuation keeps
  `‖∂(exp (i ξ B) U)(p) - 1‖ < ε₀` at every real `B` of its tube, on every plaquette `p` whose four
  corners lie in `Ω₀` with layer `0`, for every family of one-step maps;
* `plaquetteHolonomy_twistedField_of_eq_zero`: a twist on the first link of `p` only multiplies
  `∂U(p)` from the left by `exp (i ξ B)`;
* `not_exists_isAxialContinuationOf_twistTube`: hence NO continuation along `twistTube … α₁ Ξ`
  exists when a real traceless `X₀` with `‖X₀‖ < α₁` has
  `ε₀ + ‖∂U(p) - 1‖ ≤ ‖exp (i ξ X₀) - 1‖`; `exists_mem_realForm_norm_exp_sub_one` gives such an
  `X₀` with `‖exp (i ξ X₀) - 1‖ ≥ |sin (ξ t)|`, `‖X₀‖ ≤ |t|`;
* `layer_maximalDomainsUpTo_eq_zero`: on the maximal subsequences of the tower condition, every site
  within graph distance `ϱ` of a site outside `Ξ` has layer `0` (the collar);
* `EventuallyChosen.zero_lt_α₁_and_ε₀_lt_sin`: at each fixed level `j`, far enough along the
  order, `ε₀ < sin (L^{-j} α₁ / 2)` (`ε₀` is chosen after `α₁`; a fixed choice covers finitely many
  levels), and `EventuallyChosen.not_exists_isAxialContinuationOf_one`: there, at the flat
  background `U = 1`, on every domain sequence with a plaquette of layer `0` in `Ω₀`, no axial
  continuation along `twistTube … α₁ Ξ` at spacing `L^{-j}` exists, for every family of one-step
  maps (at the double-contour average (0.4) this is `IsAxialContinuation`, by `rfl`; by name
  `EventuallyChosen.not_exists_isAxialContinuation_one`, in `AxialContinuationCollarLeaf`): every
  statement quantified over these continuations is vacuous there.

Not compiled in this file: the collar plaquette at the domains of the continuation leaf and the
backgrounds of its regular decompositions (compiled in `AxialContinuationCollarLeaf` and
`AxialContinuationLeafInstances`); the whole torus and the deep layers (by hand only, not compiled).
-/

@[expose] public section

noncomputable section

open Filter Topology Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Twist

variable {ι X A : Type*} [LinearOrder ι] [AddCommGroup X] [CStarAlgebra A]

/-- **A twist on the first link of a plaquette multiplies its holonomy from the left**: if `B`
vanishes off `⟨x, μ⟩`, `p = (x; μ, ν)`, and `⟨x + e ν, μ⟩ ≠ ⟨x, μ⟩` (a torus of side at least
`2`), then `∂(exp (i ξ B) U)(p) = exp (i ξ B(x, μ)) ∂U(p)`. -/
theorem plaquetteHolonomy_twistedField_of_eq_zero (e : ι → X) (ξ : ℝ)
    {B : LatticeLink X ι → A} (U : LatticeLink X ι → unitary A) (p : LatticePlaquette X ι)
    (hB : ∀ l, l ≠ ⟨p.site, p.dir1⟩ → B l = 0)
    (h3 : (⟨p.site + e p.dir2, p.dir1⟩ : LatticeLink X ι) ≠ ⟨p.site, p.dir1⟩) :
    plaquetteHolonomy e (twistedField ξ B U) p =
      expUnit ((ξ : ℂ) • I • B ⟨p.site, p.dir1⟩) * Unitary.toUnits (plaquetteHolonomy e U p) := by
  have h2 : B ⟨p.site + e p.dir1, p.dir2⟩ = 0 :=
    hB _ fun h ↦ p.dir1_lt_dir2.ne' (congrArg LatticeLink.dir h)
  have h4 : B ⟨p.site, p.dir2⟩ = 0 :=
    hB _ fun h ↦ p.dir1_lt_dir2.ne' (congrArg LatticeLink.dir h)
  rw [← LargeField.plaquetteHolonomy_toUnits]
  simp only [plaquetteHolonomy, squareHolonomy, twistedField, h2, hB _ h3, h4, smul_zero,
    expUnit_zero, one_mul, mul_assoc]

end Twist

namespace LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **An axial continuation keeps the plaquettes of layer `0` in `Ω₀` `ε₀`-flat at every real twist
of its tube** (a necessary condition, for every family `A` of one-step maps): if `F` is an axial
continuation along `T` (`IsAxialContinuationOf`) through an `SU(n)` field `U`, then at every real
point `B ∈ T`, on every plaquette `p` whose four corners lie in `Ω 0` with layer `0`,
`‖∂(exp (i ξ B) U)(p) - 1‖ < ε₀`: the axial minimiser for the data of the twisted field equals it
on the links of layer `0` (`apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map`) and lies in
the class whose threshold on the plaquettes of layer `0` is `ε₀` (`domainRegularSet`). -/
theorem IsAxialContinuationOf.norm_plaquetteHolonomy_twistedField_sub_one_lt {ε₀ ξ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)}
    {F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hF : IsAxialContinuationOf ε₀ ξ Ω U T F A) (hU : ∀ l, U l ∈ specialUnitarySubgroup n)
    {B : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n} (hB : B ∈ T)
    (hBr : ∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : ∀ x ∈ [p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1], x ∈ Ω 0 ∧ Multiscale.layer K Ω x = 0) :
    ‖((plaquetteHolonomy (Pi.single · 1) (twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U) p :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < ε₀ := by
  obtain ⟨V, hV⟩ := exists_levelField_twistedField (L := L) (N := N) (ξ := ξ) hU hBr
  obtain ⟨W, hW, -⟩ := hF.2 B hB hBr V fun l _ ↦ hV l
  have h0 := hp p.site (by simp)
  have h1 := hp (p.site + Pi.single p.dir1 1) (by simp)
  have h2 := hp (p.site + Pi.single p.dir2 1) (by simp)
  have h3 := hp (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (by simp)
  have h3' : Multiscale.layer K Ω (p.site + Pi.single p.dir2 1 + Pi.single p.dir1 1) = 0 := by
    rw [add_right_comm]
    exact h3.2
  have hfr (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl : l.site ∈ Ω 0)
      (hs : Multiscale.layer K Ω l.site = 0)
      (ht : Multiscale.layer K Ω (l.site + Pi.single l.dir 1) = 0) :
      toUnitaryLevelField W l = toUnitaryLevelField V l :=
    congrArg Matrix.specialUnitaryGroup.toUnitary
      (apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map hW.1.2.1
      (Or.inl (Finset.mem_coe.2 hl)) hs ht)
  have hWV : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p =
      plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hfr ⟨p.site, p.dir1⟩ h0.1 h0.2 h1.2,
      hfr ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ h1.1 h1.2 h3.2,
      hfr ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ h2.1 h2.2 h3',
      hfr ⟨p.site, p.dir2⟩ h0.1 h0.2 h2.2]
  have htw : twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U =
      fun l ↦ Unitary.toUnits (toUnitaryLevelField V l) :=
    funext fun l ↦ Units.ext ((hV l).symm.trans (coe_toUnits_toUnitaryLevelField V l).symm)
  have hcl := hW.1.1.1 p (Or.inl (Finset.mem_coe.2 h0.1))
  have hlayer : plaquetteLayer (Pi.single · 1) K Ω p = 0 := by
    simp only [plaquetteLayer, h0.2, h1.2, h2.2, h3.2, max_self]
  rw [htw, plaquetteHolonomy_toUnits, Unitary.val_toUnits_apply, ← hWV]
  refine hcl.trans_eq ?_
  rw [hlayer]
  simp [levelSpacing]

/-- **No axial continuation along the twist tube at a collar plaquette** (for every family `A` of
one-step maps; at the double-contour average (0.4) for `IsAxialContinuation`, by `rfl`): on a torus
of side at least `2`, if the four corners of a plaquette `p` lie in `Ω 0` with layer `0` and a real
traceless `X₀` (`(tracelessSubmodule n).realForm`) with `‖X₀‖ < α₁` twists `p` by at least the
threshold, `ε₀ + ‖∂U(p) - 1‖ ≤ ‖exp (i ξ X₀) - 1‖`, then no `F` is an axial continuation along
`twistTube … α₁ Ξ` through the `SU(n)` field `U`: the real point `B = X₀` on `⟨p.site, p.dir1⟩`, `0`
elsewhere, violates `IsAxialContinuationOf.norm_plaquetteHolonomy_twistedField_sub_one_lt`. -/
theorem not_exists_isAxialContinuationOf_twistTube {ε₀ ξ α₁ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (Ξ : Set (ι → ZMod (towerSize L N K)))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (hside : 1 < towerSize L N K) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : ∀ x ∈ [p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1], x ∈ Ω 0 ∧ Multiscale.layer K Ω x = 0)
    {X₀ : Matrix n n ℂ} (hX₀ : X₀ ∈ (tracelessSubmodule n).realForm) (hX₀α : ‖X₀‖ < α₁)
    (hineq : ε₀ + ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) - 1‖ ≤ ‖NormedSpace.exp ((ξ : ℂ) • I • X₀) - 1‖) :
    ¬ ∃ F, IsAxialContinuationOf ε₀ ξ Ω U
      (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ) F A := by
  rintro ⟨F, hF⟩
  classical
  have hX₀' : X₀ ∈ tracelessSubmodule n := (Submodule.mem_realForm.1 hX₀).1
  let B : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n :=
    fun l ↦ if l = ⟨p.site, p.dir1⟩ then ⟨X₀, hX₀'⟩ else 0
  have hBl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      (B l : Matrix n n ℂ) = if l = ⟨p.site, p.dir1⟩ then X₀ else 0 := by
    by_cases h : l = ⟨p.site, p.dir1⟩ <;> simp [B, h]
  have hBr (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm := by
    rw [hBl]
    split_ifs
    exacts [hX₀, zero_mem _]
  have hBT : B ∈ twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ := fun l _ ↦ by
    rw [hBl]
    split_ifs
    exacts [hX₀α, by simpa using (norm_nonneg X₀).trans_lt hX₀α]
  have hlt := hF.norm_plaquetteHolonomy_twistedField_sub_one_lt hU hBT hBr p hp
  have h1 : (1 : ZMod (towerSize L N K)) ≠ 0 := by
    have : Fact (1 < towerSize L N K) := ⟨hside⟩
    exact one_ne_zero
  have h3 : (⟨p.site + Pi.single p.dir2 1, p.dir1⟩ :
      LatticeLink (ι → ZMod (towerSize L N K)) ι) ≠ ⟨p.site, p.dir1⟩ := by
    intro h
    have hs : p.site + Pi.single p.dir2 (1 : ZMod (towerSize L N K)) = p.site :=
      congrArg LatticeLink.site h
    exact h1 (by simpa using congrFun (add_eq_left.1 hs) p.dir2)
  have hB1 : (B ⟨p.site, p.dir1⟩ : Matrix n n ℂ) = X₀ := by simp [B]
  rw [plaquetteHolonomy_twistedField_of_eq_zero (Pi.single · 1) ξ U p
    (fun l hl ↦ (hBl l).trans (ite_eq_right_iff.2 fun h ↦ absurd h hl)) h3, Units.val_mul,
    coe_expUnit, Unitary.val_toUnits_apply, hB1] at hlt
  have hH : ((ξ : ℂ) • X₀).IsHermitian :=
    IsSelfAdjoint.smul (Complex.conj_ofReal ξ) (Submodule.mem_realForm.1 hX₀).2
  have htr : ((ξ : ℂ) • X₀).trace = 0 := by
    have h : X₀.trace = 0 := LinearMap.mem_ker.1 hX₀'
    rw [Matrix.trace_smul, h, smul_zero]
  have hexp := Matrix.exp_I_smul_mem_specialUnitaryGroup hH htr
  rw [smul_comm] at hexp
  set E := NormedSpace.exp ((ξ : ℂ) • I • X₀) with hE
  set h := ((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
  have hEu : E ∈ unitary (Matrix n n ℂ) := (Matrix.mem_specialUnitaryGroup_iff.1 hexp).1
  have key : ‖E - 1‖ ≤ ‖E * h - 1‖ + ‖h - 1‖ := by
    have hEq : E - 1 = (E * h - 1) - E * (h - 1) := by
      rw [mul_sub, mul_one]
      abel
    calc ‖E - 1‖ = ‖(E * h - 1) - E * (h - 1)‖ := by rw [← hEq]
      _ ≤ ‖E * h - 1‖ + ‖E * (h - 1)‖ := norm_sub_le _ _
      _ = ‖E * h - 1‖ + ‖h - 1‖ := by
        rw [show ‖E * (h - 1)‖ = ‖h - 1‖ from
          CStarRing.norm_coe_unitary_mul (⟨E, hEu⟩ : unitary (Matrix n n ℂ)) (h - 1)]
  linarith

/-- **A real traceless twist of size `|t|` whose exponential is `|sin (ξ t)|` away from `1`**: for
two distinct indices, `X₀ = diag(t, -t, 0, …)` (at `i₀`, `i₁`) is traceless Hermitian, `‖X₀‖ ≤ |t|`
and `|sin (ξ t)| ≤ ‖exp (i ξ X₀) - 1‖` (the entry `(i₀, i₀)` of `exp (i ξ X₀) - 1` is
`exp (i ξ t) - 1`, whose imaginary part is `sin (ξ t)`). -/
theorem exists_mem_realForm_norm_exp_sub_one {i₀ i₁ : n} (hi : i₀ ≠ i₁) (t ξ : ℝ) :
    ∃ X₀ : Matrix n n ℂ, X₀ ∈ (tracelessSubmodule n).realForm ∧ ‖X₀‖ ≤ |t| ∧
      |Real.sin (ξ * t)| ≤ ‖NormedSpace.exp ((ξ : ℂ) • I • X₀) - 1‖ := by
  refine ⟨Matrix.diagonal fun i ↦ ((Pi.single i₀ t - Pi.single i₁ t : n → ℝ) i : ℂ),
    Submodule.mem_realForm.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · refine LinearMap.mem_ker.2 ?_
    change (Matrix.diagonal _).trace = 0
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum]
    simp [Finset.sum_sub_distrib, Finset.sum_pi_single']
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext i
    simp
  · rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun i ↦ ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply, Pi.single_apply]
    split_ifs with h₀ h₁ <;> simp
  · rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    refine le_trans ?_ (Matrix.norm_apply_le_l2_opNorm _ i₀ i₀)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.coe_exp,
      Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi, sub_zero]
    rw [← Complex.exp_eq_exp_ℂ]
    have he : (ξ : ℂ) • I • (t : ℂ) = ((ξ * t : ℝ) : ℂ) * I := by
      simp only [smul_eq_mul]
      push_cast
      ring
    rw [he]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]

/-- **The collar of `Ξ` has layer `0`** on the maximal subsequences of the tower condition (iv): a
site within graph distance `ϱ` (of the nearest-neighbour torus) of a site outside `Ξ` lies in no
maximal domain `Ω_j`, `j ≥ 1` (`maximalDomains`: `Ω_{j+1}` keeps only the sites farther than
`ϱ L^j` from the complement of `Ω_j`, and `Ω_j ⊆ Ξ`), so its layer in
`maximalDomainsUpTo L N K M₁ ϱ Ξ m` is `0`. -/
theorem layer_maximalDomainsUpTo_eq_zero {M₁ : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Ξ : Set (ι → ZMod (towerSize L N K))} (m : ℕ) {x z : ι → ZMod (towerSize L N K)}
    (hz : z ∉ Ξ)
    (hd : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z x : ℝ) ≤ ϱ) :
    Multiscale.layer K (maximalDomainsUpTo L N K M₁ ϱ Ξ m) x = 0 := by
  classical
  unfold Multiscale.layer
  have hsub : ∀ j y, y ∈ maximalDomains L N M₁ ϱ (Finset.univ.filter (· ∈ Ξ)) j → y ∈ Ξ := by
    intro j
    induction j with
    | zero => intro y hy; simpa [maximalDomains] using hy
    | succ j ih =>
      intro y hy
      refine ih y (by_contra fun hny ↦ ?_)
      have h := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) y hny
      rw [SimpleGraph.dist_self] at h
      have : (0 : ℝ) ≤ ϱ * L ^ j := by positivity
      push_cast at h
      linarith
  have hnot : ∀ j, x ∉ maximalDomains L N M₁ ϱ (Finset.univ.filter (· ∈ Ξ)) (j + 1) := by
    intro j hx
    have h := (mem_maximalDomains_succ.1 hx) x (fun _ ↦ rfl) z fun hzj ↦ hz (hsub j z hzj)
    have hL : (1 : ℝ) ≤ (L : ℝ) ^ j :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
    nlinarith [mul_le_mul_of_nonneg_left hL hϱ]
  refine Nat.findGreatest_eq_zero_iff.2 fun j hj _ hx ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [maximalDomainsUpTo, truncatedDomains] at hx
  split_ifs at hx
  · exact hnot j (by simpa using hx)
  · simp at hx

end LargeField

/-! ### The vacuity at the parameters of the order of choice -/

namespace EventuallyChosen

/-- **`ε₀` below the twist of the tube at every fixed level** (the order of choice of [CA]
Notation 2.3: `ε₀` is chosen after `L` and `α₁`): at every level `j`, far enough along the order,
`0 < α₁` and `ε₀ < sin (L^{-j} α₁ / 2)`. -/
theorem zero_lt_α₁_and_ε₀_lt_sin (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ 0 < 𝔭.α₁ ∧ 𝔭.ε₀ < Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with L hL _
  iterate 8 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with α₁ hα₁
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (by omega) j
  have hξ1 : levelSpacing L j ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))
  have hpos : 0 < Real.sin (levelSpacing L j * (α₁ / 2)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ (by linarith [hα₁.1])) ?_
    nlinarith [Real.pi_gt_three, hα₁.1, hα₁.2, hξ, hξ1]
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε₀ hε₀
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ⟨hα₁.1, hε₀.2⟩

/-- **The tower over `(ℤ/2)⁴` has side at least `2`.** -/
theorem one_lt_towerSize_two (L : ℕ) [NeZero L] (p : ℕ) : 1 < towerSize L 2 p := by
  induction p with
  | zero => simp [towerSize]
  | succ p ih =>
    rw [towerSize_succ]
    exact ih.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos L))

/-- **The continuation half of (iv) is vacuous at the flat background at every fixed level**: far
enough along the order of choice, for every `N ≥ 2`, every torus `(ℤ/2L^p)⁴`, every family `A` of
one-step maps, every domain sequence `Ω` with a plaquette `q` whose four corners lie in `Ω 0` with
layer `0` (e.g. a collar plaquette of a maximal subsequence, `layer_maximalDomainsUpTo_eq_zero`)
and every `Ξ`, there is NO axial continuation along `twistTube … α₁ Ξ` at spacing `L^{-j}` through
the flat field `U = 1`, in the class of constant `𝔭.ε₀` (the small-field threshold, chosen after
the radii). The order is per level: a fixed choice covers finitely many levels. At the
double-contour average (0.4) the continuations are `IsAxialContinuation`
(`isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`). -/
theorem not_exists_isAxialContinuationOf_one (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)))
        (Ξ : Set (Fin 4 → ZMod (towerSize L 2 p)))
        (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) → LevelField (Fin 4) (Fin N) L 2 k)
        (q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)),
        (∀ x ∈ [q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
          q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1],
            x ∈ Ω 0 ∧ Multiscale.layer p Ω x = 0) →
        ¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁ Ξ) F A :=
  (zero_lt_α₁_and_ε₀_lt_sin j).mono fun L 𝔭 _ h ↦ by
    intro _ N p _ hN Ω Ξ A q hq
    obtain ⟨X₀, hX₀, hX₀n, hX₀s⟩ := LargeField.exists_mem_realForm_norm_exp_sub_one
      (n := Fin N) (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp) (𝔭.α₁ / 2)
      (levelSpacing L j)
    refine LargeField.not_exists_isAxialContinuationOf_twistTube (fun _ ↦ one_mem _) Ξ A
      (one_lt_towerSize_two L p) q hq hX₀ ?_ ?_
    · rw [abs_of_pos (by linarith [h.1])] at hX₀n
      linarith [h.1]
    · have h1 : plaquetteHolonomy (Pi.single · 1)
          (fun _ : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) ↦
            (1 : unitary (Matrix (Fin N) (Fin N) ℂ))) q = 1 := by
        simp [plaquetteHolonomy, squareHolonomy]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero, add_zero]
      exact (h.2.le.trans (le_abs_self _)).trans hX₀s

end EventuallyChosen

end LatticeGauge
