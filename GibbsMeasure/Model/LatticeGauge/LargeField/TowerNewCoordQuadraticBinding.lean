/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplierSecondJetNondegenerate
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordQuadratic

/-!
# The nonlinear part of a row is not zero

At the flat background of `2 × 2` unitaries the nonlinear part `Q_c(Z) - Q_c(0) - Q_c′(0) Z` of a
row of the continued chart `towerNewCoordC` is not zero at small fields on two links, so the `l²`
bound `exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette` is not
vacuous at its premises.

* `deriv_deriv_eq_zero_of_eventually_eq_add`: an affine plane has zero mixed second derivative;
* `exists_towerNewCoordC_sub_sub_fderiv_ne_zero_of_two_links`: the nonlinear part at two links;
* `towerNewCoordC_sub_sub_fderiv_rect_plaquette_ne_zero_witness`: jointly with the premises.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

/-- **A function affine on a plane has zero mixed second derivative**: if
`φ s t = a + s • p + t • q` for `s`, `t` near `0`, then `∂_s ∂_t φ = 0` at `(0, 0)`. -/
theorem deriv_deriv_eq_zero_of_eventually_eq_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → ℝ → E} {a p q : E}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), φ s t = a + s • p + t • q) :
    deriv (fun s ↦ deriv (fun t ↦ φ s t) 0) 0 = 0 := by
  have h1 : (fun s ↦ deriv (fun t ↦ φ s t) 0) =ᶠ[𝓝 0] fun _ ↦ q := h.mono fun s hs ↦ by
    have e : (fun t ↦ φ s t) =ᶠ[𝓝 0] fun t ↦ a + s • p + t • q := hs
    change deriv (fun t ↦ φ s t) 0 = q
    rw [e.deriv_eq, (((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add (a + s • p)).deriv,
      one_smul]
  rw [h1.deriv_eq, deriv_const]

section TwoLinks

open Multiscale
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The nonlinear part of a row is not zero at fields on two links**: for `L ≥ 2` there is
`ν₁` such that on every torus `(ℤ/LN)^d`, `N ≥ ν₁`, for every coarse link `c` of depth one and
every `e > 0`, at the flat background of `2 × 2` unitaries some field `Z = δ_l x + δ_{l'} x'`
with `‖Z‖ < e` has `Q_c(Z) - Q_c(0) - Q_c′(0) Z ≠ 0`, `Q_c` the row `c` of `towerNewCoordC`.
Proof: the real row has a nonzero mixed second jet at single-link directions
(`exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero`); were the nonlinear part zero at all
small fields on those two links, the real row would be affine on the plane they span near `0`
(`exists_towerNewCoordC`), with zero mixed second derivative
(`deriv_deriv_eq_zero_of_eventually_eq_add`). -/
theorem exists_towerNewCoordC_sub_sub_fderiv_ne_zero_of_two_links {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ ν₁ : ℕ, ∀ (N : ℕ) [NeZero N], ν₁ ≤ N → ∀ (c : LatticeLink (ι → ZMod (towerSize L N 0)) ι)
      (e : ℝ), 0 < e → ∃ (l l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι)
        (x x' : Matrix (Fin 2) (Fin 2) ℂ),
        ‖(Pi.single l x + Pi.single l' x' :
            LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ)‖ < e ∧
        towerNewCoordC contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 (Pi.single l x + Pi.single l' x') c -
          towerNewCoordC contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 c -
          fderiv ℂ (fun z ↦ towerNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 z c) 0
            (Pi.single l x + Pi.single l' x') ≠ 0 := by
  have : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule
      (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℝ
      (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))) :=
    ⟨Module.finBasis ℝ _⟩
  obtain ⟨ν₁, H1⟩ := exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero (ι := ι) b hL
  obtain ⟨α₀, hα₀, _C, -, ν₂, H2⟩ := exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer
    (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) hL
  obtain ⟨r, hr, H3⟩ := exists_towerNewCoordC (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L)
  refine ⟨max ν₁ ν₂, fun N _ hN c e he ↦ ?_⟩
  obtain ⟨l, l', α, β, i, hne⟩ := H1 N (le_of_max_le_left hN) c
  obtain ⟨Q, hQ⟩ : ∃ Q : (LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ) →
      LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix (Fin 2) (Fin 2) ℂ,
      Q = towerNewCoordC contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨G, hG⟩ : ∃ G : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1 →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      G = fun Y ↦ towerNewCoord contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 Y c := ⟨_, rfl⟩
  rw [← hG] at hne
  have hGa : AnalyticAt ℝ G 0 := by
    rw [hG]
    exact (H2 N 1 (le_of_max_le_right hN) 1 (fun _ ↦ Finset.univ)
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) _ le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) 1 0 le_rfl hα₀.le 0
      (Nat.zero_le 1) c _ (Or.inl rfl) (by simp [layer_const_univ])
      (fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy])).1
  obtain ⟨v, hv⟩ : ∃ v : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1, v = Pi.single l (b α) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1, w = Pi.single l' (b β) :=
    ⟨_, rfl⟩
  rw [← hv, ← hw] at hne
  have hD : fderiv ℝ (fderiv ℝ G) 0 v w ≠ 0 := fun h0 ↦
    hne (by rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply])
  -- the mixed second derivative along the plane of `v` and `w`
  let o : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)).subtypeL
  have hplane := AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv
    ((o.analyticAt (G 0)).comp hGa) v w
  have hclm := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply (𝕜' := ℝ) (f := G) ℝ
    (ContinuousLinearMap.id ℝ (FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1)) o (x := 0)
    (by simpa using hGa.contDiffAt (n := 2)) v w
  simp only [zero_add, Function.comp_def, ContinuousLinearMap.id_apply] at hplane hclm
  have hmix : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      (G (s • v + t • w) : Matrix (Fin 2) (Fin 2) ℂ)) 0) 0 =
      ((fderiv ℝ (fderiv ℝ G) 0 v w : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) := hplane.trans hclm
  -- the plane of `v` and `w` in the complex variable
  have hsingle : ∀ (m : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (s : ℝ)
      (y : Matrix (Fin 2) (Fin 2) ℂ),
      (Pi.single m (s • y) : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        Matrix (Fin 2) (Fin 2) ℂ) = s • Pi.single m y := by
    intro m s y
    funext m'
    simp only [Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  have hcoe : ∀ s t : ℝ, (fun m ↦ ((s • v + t • w) m : Matrix (Fin 2) (Fin 2) ℂ)) =
      Pi.single l (s • (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
        Pi.single l' (t • (b β : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro s t
    funext m
    rw [hv, hw]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  by_contra hall
  have hz : ∀ s t : ℝ, ‖(Pi.single l (s • (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
      Pi.single l' (t • (b β : Matrix (Fin 2) (Fin 2) ℂ)) :
        LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ)‖ < e →
      Q (Pi.single l (s • (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
          Pi.single l' (t • (b β : Matrix (Fin 2) (Fin 2) ℂ))) c =
        Q 0 c + fderiv ℂ (fun z ↦ Q z c) 0 (Pi.single l (s • (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
          Pi.single l' (t • (b β : Matrix (Fin 2) (Fin 2) ℂ))) := fun s t hst ↦ by
    by_contra h
    exact hall ⟨l, l', s • (b α : Matrix (Fin 2) (Fin 2) ℂ), t • (b β : Matrix (Fin 2) (Fin 2) ℂ),
      hst, fun h0 ↦ h (by rw [← sub_eq_zero, ← sub_sub]; exact h0)⟩
  have hcn : ∀ Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1,
      ‖(fun m ↦ (Y m : Matrix (Fin 2) (Fin 2) ℂ))‖ ≤ ‖Y‖ := fun Y ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 fun m ↦ norm_le_pi_norm Y m
  have key : ∀ s t : ℝ, (Q (fun m ↦ ((s • v + t • w) m : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun c' ↦ (towerNewCoord contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 (s • v + t • w) c' : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      s • v + t • w ∈ Metric.ball (0 : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1) e →
      (G (s • v + t • w) : Matrix (Fin 2) (Fin 2) ℂ) =
        Q 0 c + s • fderiv ℂ (fun z ↦ Q z c) 0 (Pi.single l (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
          t • fderiv ℂ (fun z ↦ Q z c) 0 (Pi.single l' (b β : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro s t hst
    have e1 : (G (s • v + t • w) : Matrix (Fin 2) (Fin 2) ℂ) =
        Q (Pi.single l (s • (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
          Pi.single l' (t • (b β : Matrix (Fin 2) (Fin 2) ℂ))) c := by
      rw [← hcoe s t, hst.1, hG]
    have hn : ‖(Pi.single l (s • (b α : Matrix (Fin 2) (Fin 2) ℂ)) +
        Pi.single l' (t • (b β : Matrix (Fin 2) (Fin 2) ℂ)) :
          LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ)‖ < e := by
      rw [← hcoe s t]
      exact (hcn _).trans_lt (mem_ball_zero_iff.1 hst.2)
    rw [e1, hz s t hn, hsingle, hsingle, map_add, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower, ← add_assoc]
  have hid := (H3 N 1 (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
    unitary (Matrix (Fin 2) (Fin 2) ℂ)) (towerLoopsNear_one hr) contourFamily (i := 0)
      (Nat.zero_le 1)).2.2
  rw [← hQ] at hid
  have hball : ∀ᶠ Y in 𝓝 (0 : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1),
      Y ∈ Metric.ball (0 : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1) e :=
    Metric.ball_mem_nhds _ he
  have hφ : Tendsto (fun p : ℝ × ℝ ↦ p.1 • v + p.2 • w) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
    have h := (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 • v + p.2 • w).tendsto
      ((0 : ℝ), (0 : ℝ))
    simpa using h
  have hzero := deriv_deriv_eq_zero_of_eventually_eq_add
    (φ := fun s t ↦ (G (s • v + t • w) : Matrix (Fin 2) (Fin 2) ℂ))
    ((hφ.eventually (hid.and hball)).curry_nhds.mono fun s hs ↦ hs.mono fun t ht ↦ key s t ht)
  exact hD (Subtype.ext (hmix.symm.trans hzero))

omit [Fintype ι] in
/-- At the flat background the rectangle plaquette premise holds for every `a ≥ 0`. -/
theorem norm_coe_plaquetteHolonomy_one_sub_one_le {L : ℕ} [NeZero L] (N K i : ℕ) [NeZero N]
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {a : ℝ} (ha : 0 ≤ a) :
    ∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
      (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (Matrix (Fin 2) (Fin 2) ℂ))
        ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        a * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 := by
  have hp1 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
          p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun p ↦ by
    simp [plaquetteHolonomy, squareHolonomy]
  intro _ _ _ _ _ _ _
  rw [hp1, sub_self, norm_zero]
  exact mul_nonneg ha (sq_nonneg _)

/-- The restriction of a field to the fine links of the two blocks of `c` has at most its norm. -/
theorem norm_ite_mem_blockPair_le {L : ℕ} [NeZero L] (N K i : ℕ) [NeZero N]
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ ≤ ‖Z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 fun m ↦ ?_
  split_ifs
  · exact norm_le_pi_norm Z m
  · rw [norm_zero]
    exact norm_nonneg Z

/-- **Joint witness of the premises of
`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette` with a nonzero
left side**: for `L ≥ 2` there is `ν₁` such that for `N ≥ ν₁`, every coarse link `c` of depth
one, every `a ≥ 0` and every radius `ρ₂ > 0`, at the flat background of `2 × 2` unitaries
(`K = 1`, `i = 0`) a field `Z = δ_l x + δ_{l'} x'` on two links satisfies the rectangle plaquette
premise and the radius premise of that bound, and `Q_c(Z) - Q_c(0) - Q_c′(0) Z ≠ 0`.
Exercises: (i) premise satisfiability; (iii) the nonlinear part, the left side of the bound, is
not zero in the same example. The background is flat. -/
theorem towerNewCoordC_sub_sub_fderiv_rect_plaquette_ne_zero_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ ν₁ : ℕ, ∀ (N : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N 0)) ι) (a ρ₂ : ℝ), 0 ≤ a → 0 < ρ₂ →
      ∃ Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ,
      (∃ (l l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (x x' : Matrix (Fin 2) (Fin 2) ℂ),
        Z = Pi.single l x + Pi.single l' x') ∧
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (1 - 0) - 1 else L ^ (1 - 0) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (1 - 0) - 1 else L ^ (1 - 0) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (1 - 0) - 1 else L ^ (1 - 0) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
            unitary (Matrix (Fin 2) (Fin 2) ℂ))
          ⟨towerCorner L N 1 0 c.site + fun κ ↦ (j κ : ZMod (towerSize L N 1)), μ, ν, h⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          a * (((L : ℝ) ^ (1 - 0))⁻¹) ^ 2) ∧
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
          if towerIndex L N 1 0 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N 1 0 (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ <
        ρ₂ * ((L : ℝ) ^ (1 - 0))⁻¹ ∧
      towerNewCoordC contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 Z c -
        towerNewCoordC contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 c -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 x c) 0 Z ≠ 0 := by
  obtain ⟨ν₁, H⟩ := exists_towerNewCoordC_sub_sub_fderiv_ne_zero_of_two_links (ι := ι) hL
  refine ⟨ν₁, fun N _ hN c a ρ₂ ha hρ₂ ↦ ?_⟩
  have hs : 0 < ρ₂ * ((L : ℝ) ^ (1 - 0))⁻¹ :=
    mul_pos hρ₂ (inv_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _))
  obtain ⟨l, l', x, x', hn, hne⟩ := H N hN c _ hs
  have h1 := norm_coe_plaquetteHolonomy_one_sub_one_le (L := L) N 1 0 c ha
  have h2 := (norm_ite_mem_blockPair_le (L := L) N 1 0 c _).trans_lt hn
  exact ⟨_, ⟨l, l', x, x', rfl⟩, h1, h2, hne⟩

end TwoLinks

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.deriv_deriv_eq_zero_of_eventually_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deriv_deriv_eq_zero_of_eventually_eq_add

/-- info: 'LatticeGauge.exists_towerNewCoordC_sub_sub_fderiv_ne_zero_of_two_links' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_towerNewCoordC_sub_sub_fderiv_ne_zero_of_two_links

/-- info: 'LatticeGauge.norm_coe_plaquetteHolonomy_one_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_coe_plaquetteHolonomy_one_sub_one_le

/-- info: 'LatticeGauge.norm_ite_mem_blockPair_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_ite_mem_blockPair_le

/-- info: 'LatticeGauge.towerNewCoordC_sub_sub_fderiv_rect_plaquette_ne_zero_witness' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms towerNewCoordC_sub_sub_fderiv_rect_plaquette_ne_zero_witness

end LatticeGauge
