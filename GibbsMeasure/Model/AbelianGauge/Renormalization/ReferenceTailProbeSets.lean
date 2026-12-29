/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDistSets
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportNumber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellWallImage

/-!
# The probe-set premises of the reference frame's tail: the counts and the separation of `P_c^+`

The tail of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`,
`ReferenceRootFlowStopOrders.lean`) takes the probe sets as binders: `Q_c` (the unit blocks of the
endpoints of the supporting bonds of the copy `ĉ_c`, QED3.tex 31a47c5 l.17271–17273), `P_c^+`
(their closed `(M+1)`-neighbourhood, l.17273–17274), the polymers `𝒳_c` meeting `P_c`
(l.18646–18647) and the distance `d_0` of `P_c^+` and `P_{c'}^+` (l.18699–18702). At these objects
four of its premises are theorems:

* `B_hcount` (`∑_{X meets P_c} e^{-(κ-1) d_M(X)} ≤ K_pol p_β`, l.18646–18647),
* `B_hPc` (`|P_c^+| ≤ p_β`, eq:interacting-support-number l.17283–17284),
* `B_hQc` (`|P_c| ≤ p_β`),
* `B_hd₀sep` (`d_0 ≥ d_sep - 2M - 2`, l.18702).

Main statements:

* `AbelianGauge.Polymer.sum_exp_neg_mul_size_filter_not_disjoint_le_count₀_mul_card`: the anchored
  polymer sum `∑_{X meets Y} e^{-κ d_M(X)} ≤ K₀ |Y|_M` for `κ ≥ κ₀`.
* `AbelianGauge.referenceTail_hd₀sep_of_sepQ`: `B_hd₀sep` from the frame's separation premise
  `B_hsepQ` at nonempty probe sets.
* `AbelianGauge.periodizedSource_referenceCellForm_eq_zero_iff`,
  `AbelianGauge.ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource`,
  `AbelianGauge.referenceTail_probeSets_nonempty_admittedPlacement`: one copy vanishes if and only
  if the first does, so a nonzero lattice probe has every copy nonzero and every `P_c` nonempty.
* `AbelianGauge.referenceTail_hPc_hQc_admittedPlacement`,
  `AbelianGauge.referenceTail_hcount_admittedPlacement`: `B_hPc`, `B_hQc`, `B_hcount` at the copies
  of a placed probe.
* `AbelianGauge.referenceTail_hd₀sep_admittedPlacement`: `B_hd₀sep` at the nonzero copies of an
  admitted placement.
* `AbelianGauge.referenceTail_probeSets_admittedPlacement_witness`: the hypotheses hold jointly at
  two distinct cells with nonzero copies.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge.Polymer

/-- **The anchored polymer sum** (QED3.tex 31a47c5 l.18646–18647, "the sum of polymers meeting
`P_c` is at most `K_pol p_β`"; the polymer count eq:polymer-counting, l.21807–21816): for a
finite family `𝒮` of wall-connected polymers of `(ℤ/N)³`, a set `Y` of cubes and `κ ≥ κ₀`,
`∑_{X ∈ 𝒮 meets Y} e^{-κ d_M(X)} ≤ K₀ |Y|_M`, `K₀ = count₀`. -/
theorem sum_exp_neg_mul_size_filter_not_disjoint_le_count₀_mul_card {N : ℕ}
    (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮,
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    (Y : Finset (Fin 3 → ZMod N)) {κ : ℝ} (hκ : decay₀ ≤ κ) :
    ∑ X ∈ 𝒮 with ¬Disjoint X Y, Real.exp (-κ * size N X) ≤ count₀ * Y.card := by
  refine (sum_filter_not_disjoint_le_sum_sum 𝒮 Y _ fun _ _ ↦ (Real.exp_pos _).le).trans ?_
  calc ∑ q ∈ Y, ∑ X ∈ 𝒮 with q ∈ X, Real.exp (-κ * size N X)
      ≤ ∑ _q ∈ Y, count₀ := sum_le_sum fun q _ ↦ sum_exp_neg_mul_size_le q _
        (fun X hX ↦ ⟨(mem_filter.1 hX).2, h𝒮 X (mem_filter.1 hX).1⟩) hκ
    _ = count₀ * Y.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

end AbelianGauge.Polymer

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section ProbeSets

/-- **`B_hd₀sep` from `B_hsepQ`** (QED3.tex 31a47c5 l.18699–18702: `d_0 = d(P_c^+, P_{c'}^+) ≥
d_sep - 2M - 2`), a THEOREM in the frame's form. For probe sets `Q_c` of `(ℤ/n)³`, their closed
`(M+1)`-neighbourhoods `P_c^+`, `d_Y` the periodic sup distance and
`d_0(c, c') = d(P_c^+, P_{c'}^+)`:
if every `Q_c` is nonempty (every copy is nonzero; for a zero copy `Q_c = ∅`, l.17293–17294) and
`d_sep ≤ d_Y(z, z')` for `z ∈ Q_c`, `z' ∈ Q_{c'}`, `c ≠ c'` (the frame's premise `B_hsepQ`), then
`d_sep - 2M - 2 ≤ d_0(c, c')` for `c ≠ c'`. -/
theorem referenceTail_hd₀sep_of_sepQ {Ξ F : Type*} {n : ℕ} [NeZero n] (Ωsf : Set Ξ)
    (Qz Pz : Ξ → F → Finset (Fin 3 → ZMod n)) (Mn : ℕ)
    (hPz : ∀ x c, Pz x c = univ.filter fun y ↦ ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ Mn + 1)
    (dY : Ξ → (Fin 3 → ZMod n) → (Fin 3 → ZMod n) → ℝ)
    (hdY : ∀ x y y', dY x y y' = ZMod.torusSupDist y y') (d₀f : Ξ → F → F → ℝ)
    (hd₀f : ∀ x c c', d₀f x c c' = ZMod.setTorusSupDist (Pz x c) (Pz x c')) {dsep : ℝ}
    (hne : ∀ x ∈ Ωsf, ∀ c, (Qz x c).Nonempty)
    (hsepQ : ∀ x ∈ Ωsf, ∀ c c' : F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x c', dsep ≤ dY x z z') :
    ∀ x ∈ Ωsf, ∀ c c' : F, c ≠ c' → dsep - 2 * (Mn : ℝ) - 2 ≤ d₀f x c c' := by
  intro x hx c c' hcc
  obtain ⟨z, hz, z', hz', h⟩ := ZMod.exists_eq_setTorusSupDist (hne x hx c) (hne x hx c')
  have h1 := hsepQ x hx c c' hcc z hz z' hz'
  rw [hdY, ← h] at h1
  have h2 := ZMod.setTorusSupDist_le_setTorusSupDist_filter_add (hne x hx c) (hne x hx c')
    (Mn + 1)
  rw [← hPz, ← hPz] at h2
  have h3 : (ZMod.setTorusSupDist (Qz x c) (Qz x c') : ℝ) ≤
      (ZMod.setTorusSupDist (Pz x c) (Pz x c') : ℝ) + 2 * ((Mn : ℝ) + 1) := by
    exact_mod_cast h2
  rw [hd₀f]
  linarith

/-- **A copy vanishes if and only if the first copy does** (QED3.tex 31a47c5 l.17144–17153: the
copy in every cell is the image of the first copy under the wall map of the cell, odd indices
included; `cellProbe_eq_connectionAct_wallSymm`): on every torus `(ℤ/n)³` the periodized source of
`referenceCellForm p η v β c` vanishes on every link exactly when that of the first cell does. -/
theorem periodizedSource_referenceCellForm_eq_zero_iff {n : ℕ} (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) :
    (∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) = 0) ↔
      ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : AffineSignedPerm (Fin 3),
      (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ (1 : ℂ) * (periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℂ)) =
      connectionAct g (fun l ↦ (1 : ℂ) * (periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l) : ℂ)) :=
    ⟨_, cellProbe_eq_connectionAct_wallSymm p η v β c 1⟩
  constructor
  · intro h l
    have h0 : connectionAct g (fun l ↦ (1 : ℂ) * (periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l) : ℂ)) = 0 := by
      rw [← hg]
      funext l'
      simp [h l']
    have h1 := congrArg (connectionAct g⁻¹) h0
    rw [← connectionAct_mul, inv_mul_cancel, connectionAct_one, map_zero] at h1
    have h2 := congrFun h1 l
    simpa using h2
  · intro h l
    have h0 : (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ (1 : ℂ) *
        (periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0)
          (LatticeLink.equivCubicalCell l) : ℂ)) = 0 := by
      funext l'
      simp [h l']
    rw [h0, map_zero] at hg
    have h2 := congrFun hg l
    simpa using h2

/-- **A nonzero lattice probe has every copy nonzero** (QED3.tex 31a47c5 l.17144–17153,
l.17293–17294): for copies `ĉ_c = κ S_c` (`S_c` the periodized source of
`referenceCellForm p η v β c`), if some copy is nonzero then every copy is nonzero. -/
theorem ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource {n p : ℕ} {η κ : ℝ}
    {v : ProbeSpace} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = κ * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
      (LatticeLink.equivCubicalCell l))
    (hne : ∃ c₀, ĉ c₀ ≠ 0) (c : Fin 3 → ℕ) : ĉ c ≠ 0 := by
  obtain ⟨c₀, h₀⟩ := hne
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact h₀ (funext fun l ↦ by simp [hĉ])
  intro hc
  have hz : ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) = 0 := fun l ↦ by
    have h1 := congrFun hc l
    rw [hĉ] at h1
    exact (mul_eq_zero.1 h1).resolve_left hκ
  have hz₀ := (periodizedSource_referenceCellForm_eq_zero_iff p η v β c₀).2
    ((periodizedSource_referenceCellForm_eq_zero_iff p η v β c).1 hz)
  exact h₀ (funext fun l ↦ by simp [hĉ, hz₀ l])

/-- **The probe sets of a nonzero lattice probe are nonempty** (QED3.tex 31a47c5 l.17271–17273,
l.17293–17294): at the copies `ĉ_c = e⁻¹ L^{-k/2} S_c` of the stop, if some copy is nonzero then
every `Q_c` (the unit blocks of the endpoints of the supporting bonds of `ĉ_c`) is nonempty; the
hypothesis of `B_hd₁Z` in `referenceTail_geometry_coarseTorus`. -/
theorem referenceTail_probeSets_nonempty_admittedPlacement (L m T K k : ℕ) [NeZero L] {η e : ℝ}
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {p : ℕ} {v : ProbeSpace}
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (hne : ∃ c₀, ĉ c₀ ≠ 0) {F : Finset (Fin 3 → ℕ)} {Ξ : Type*} (Ωsf : Set Ξ)
    (Qz : Ξ → F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))))
    (hQz : ∀ x c, Qz x c = ((univ : Finset
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun y ↦
      ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))) :
    ∀ x ∈ Ωsf, ∀ c : F, (Qz x c).Nonempty := by
  intro x _ c
  obtain ⟨⟨y, μ⟩, hy⟩ := Function.ne_iff.1 (ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource ĉ
    hĉ hne c)
  rw [hQz]
  exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, μ, Or.inl hy⟩)⟩

/-- **`B_hPc` and `B_hQc` at the copies of a placed probe** (QED3.tex 31a47c5
eq:interacting-support-number l.17283–17284, `|P_c^+| ≤ p_β = (D_β^buf/a_* + 2M + 4)³`, and
`P_c ⊆ P_c^+`), a THEOREM in the frame's form. WHAT DIFFERS, said first: `D_β^buf` is any
`D_β ≥ 2r + 4` (the frame's `Dβ` with its premise `2r + 4 ≤ Dβ`;
`card_supportNeighbourhood_referenceCellForm_le` reads `D_β^buf` as `2r + 4`). At the stop torus
`(ℤ/L^k N₁)³`, `N₁ = L L^m K'_k` unit blocks per side, `M = L^m`, for the copies
`ĉ_c = e⁻¹ L^{-k/2} S_c` (`S_c` the periodized source of `referenceCellForm p η v β c`, a probe
supported in the ball of radius `r`, `0 < η ≤ 1`), marks `c ∈ F` and the instance objects `Q_c`
(the unit blocks `torusCoarse (L^k) N₁` of the endpoints of the supporting bonds of `ĉ_c`) and
`P_c^+ = {y : d(y, Q_c) ≤ M + 1}`: the premises `B_hPc` (`|P_c^+| ≤ p_β`) and `B_hQc`
(`|Q_c| ≤ p_β`), `p_β = (D_β/(η L^k) + 2M + 4)³`, over the fields `x ∈ Ωsf`. -/
theorem referenceTail_hPc_hQc_admittedPlacement (L m T K k : ℕ) [NeZero L] {η r e Dβ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) (hDβ : 2 * r + 4 ≤ Dβ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {p : ℕ} (v : ProbeSpace)
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (F : Finset (Fin 3 → ℕ)) {Ξ : Type*} (Ωsf : Set Ξ)
    (Qz Pz : Ξ → F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))))
    (hQz : ∀ x c, Qz x c = ((univ : Finset
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun y ↦
      ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
    (hPz : ∀ x c, Pz x c = (univ : Finset
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))).filter fun y ↦
      ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ L ^ m + 1) :
    (∀ x ∈ Ωsf, ∀ c : F, ((Pz x c).card : ℝ) ≤
      (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3) ∧
    (∀ x ∈ Ωsf, ∀ c : F, ((Qz x c).card : ℝ) ≤
      (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3) := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have h0 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) := by
    rw [← Nat.cast_pow]
    exact div_nonneg (by linarith) (mul_pos hη hLk).le
  have hpβ : ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 ≤
      (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
    have hd : (2 * r + 4) / (η * (L : ℝ) ^ k) ≤ Dβ / (η * ((L ^ k : ℕ) : ℝ)) := by
      rw [Nat.cast_pow]
      exact div_le_div_of_nonneg_right hDβ (by rw [← Nat.cast_pow]; exact (mul_pos hη hLk).le)
    exact pow_le_pow_left₀ (add_nonneg (add_nonneg h0 (by positivity)) (by norm_num))
      (by linarith) 3
  have hPc : ∀ x ∈ Ωsf, ∀ c : F, ((Pz x c).card : ℝ) ≤
      (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
    intro x _ c
    have h1 := card_supportNeighbourhood_referenceCellForm_le L m T K k hη hη1 hr hβz p v c
      (ĉ c) (hĉ c)
    rw [hPz, hQz]
    convert h1.trans hpβ
  refine ⟨hPc, fun x hx c ↦ ?_⟩
  have hsub : Qz x c ⊆ Pz x c := by
    rw [hPz]
    exact ZMod.subset_filter_exists_torusSupDist_le _ _
  exact (Nat.cast_le.2 (card_le_card hsub)).trans (hPc x hx c)

/-- **`B_hcount` at the copies of a placed probe** (QED3.tex 31a47c5 l.18646–18647: "the sum of
polymers meeting `P_c` is at most `K_pol p_β`"), a THEOREM in the frame's form. WHAT DIFFERS,
said first: as `referenceTail_hPc_hQc_admittedPlacement`; the rate is `κ_V - 1 ≥ κ₀` (at the
instance `κ_V = κ`, with the frame's `κ - κ₀ ≥ 2`) and `K_V ≥ K₀` (at the instance
`K_V = K_pol = K₀`, l.20875). With the data of `referenceTail_hPc_hQc_admittedPlacement`, the
polymers `𝒳_c = {X ∈ 𝒫 : X meets the cubes of Q_c}` of the cube torus `(ℤ/L K'_k)³` and
`d_M = Polymer.size`: `∑_{X ∈ 𝒳_c} e^{-(κ_V - 1) d_M(X)} ≤ K_V p_β` over the fields
`x ∈ Ωsf`. -/
theorem referenceTail_hcount_admittedPlacement (L m T K k : ℕ) [NeZero L] {η r e Dβ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) (hDβ : 2 * r + 4 ≤ Dβ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {p : ℕ} (v : ProbeSpace)
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (F : Finset (Fin 3 → ℕ)) {Ξ : Type*} (Ωsf : Set Ξ)
    (Qz Pz : Ξ → F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))))
    (hQz : ∀ x c, Qz x c = ((univ : Finset
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun y ↦
      ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
    (hPz : ∀ x c, Pz x c = (univ : Finset
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))).filter fun y ↦
      ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ L ^ m + 1)
    (𝒳P : Ξ → F → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k))))
    (h𝒳P : ∀ x c, 𝒳P x c = (connectedPolymers (L * chamberFlowSide L m T K k)).filter fun X ↦
      ¬Disjoint X ((Qz x c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m T K k))))
    (dM : Ξ → Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) → ℝ)
    (hdM : ∀ x X, dM x X = Polymer.size (L * chamberFlowSide L m T K k) X) {κV KV : ℝ}
    (hκV : decay₀ + 1 ≤ κV) (hKV : count₀ ≤ KV) :
    ∀ x ∈ Ωsf, ∀ c : F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM x X)) ≤
      KV * (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
  have hQc := (referenceTail_hPc_hQc_admittedPlacement L m T K k hη hη1 hr hDβ hβz v ĉ hĉ F Ωsf
    Qz Pz hQz hPz).2
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  intro x hx c
  have h1 := sum_exp_neg_mul_size_filter_not_disjoint_le_count₀_mul_card
    (connectedPolymers (L * chamberFlowSide L m T K k)) (fun X hX ↦ mem_connectedPolymers.1 hX)
    ((Qz x c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m T K k))) (κ := κV - 1)
    (by linarith)
  simp only [neg_mul] at h1
  rw [h𝒳P]
  simp only [hdM]
  refine h1.trans ?_
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) hc0).trans
    (mul_le_mul hKV (hQc x hx c) (Nat.cast_nonneg _) (hc0.trans hKV))

/-- **`B_hd₀sep` at the copies of an admitted placement** (QED3.tex 31a47c5
eq:interacting-probe-separation l.17279–17282 and `d_0 ≥ d_sep - 2M - 2`, l.18702), a THEOREM in
the frame's form. WHAT DIFFERS, said first: the lattice probe is assumed nonzero (some copy
`ĉ_{c₀} ≠ 0`; then every copy is nonzero, `ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource`);
for the zero probe `Q_c = P_c^+ = ∅`, the print's `d_sep = ∞`, l.17293–17294, and the premise is
false at this instance's `d_0 = 0`. With the data of `referenceTail_hPc_hQc_admittedPlacement`, an
admitted placement `v` (the cube `z + v ± (r + 2)` in `[ℓ_c/8, 7ℓ_c/8]³`, `ℓ_c = p η/2`,
`L^k N₁ = L p`), marks in `{0, …, 2L - 1}³`, `d_Y` the periodic sup distance,
`d_0(c, c') = d(P_c^+, P_{c'}^+)` and `d_sep = M r_*/(8L) - 1` (`r_* = L K'_k`):
`d_sep - 2M - 2 ≤ d_0(c, c')` for `c ≠ c'`, over the fields `x ∈ Ωsf`. -/
theorem referenceTail_hd₀sep_admittedPlacement (L m T K k : ℕ) [NeZero L] {p : ℕ}
    (hnp : L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p) {η r e : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) (hne : ∃ c₀, ĉ c₀ ≠ 0)
    {Ξ : Type*} (Ωsf : Set Ξ)
    (Qz Pz : Ξ → F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))))
    (hQz : ∀ x c, Qz x c = ((univ : Finset
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun y ↦
      ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
    (hPz : ∀ x c, Pz x c = (univ : Finset
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))).filter fun y ↦
      ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ L ^ m + 1)
    (dY : Ξ → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) →
      (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) → ℝ)
    (hdY : ∀ x y y', dY x y y' = ZMod.torusSupDist y y') (d₀f : Ξ → F → F → ℝ)
    (hd₀f : ∀ x c c', d₀f x c c' = ZMod.setTorusSupDist (Pz x c) (Pz x c')) {dsep : ℝ}
    (hdsep : dsep = ((L ^ m : ℕ) : ℝ) * ((L * chamberFlowSide L m T K k : ℕ) : ℝ) / (8 * L) - 1) :
    ∀ x ∈ Ωsf, ∀ c c' : F, c ≠ c' → dsep - 2 * ((L ^ m : ℕ) : ℝ) - 2 ≤ d₀f x c c' := by
  have hall := ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource ĉ hĉ hne
  have hne' := referenceTail_probeSets_nonempty_admittedPlacement L m T K k ĉ hĉ hne Ωsf Qz hQz
  refine referenceTail_hd₀sep_of_sepQ Ωsf Qz Pz (L ^ m) hPz dY hdY d₀f hd₀f hne' ?_
  intro x _ c c' hcc y hy y' hy'
  have key := div_sub_one_le_setTorusSupDist_of_admittedPlacement
    (t := L ^ k) (N₁ := L * (L ^ m * chamberFlowSide L m T K k)) hnp (NeZero.pos L) hη hη1 hr
    hβz v hadm ĉ hĉ (hF c c.2) (hF c' c'.2) (fun h ↦ hcc (Subtype.ext h)) (hall c)
    (hall c')
  have e1 : ((L ^ m : ℕ) : ℝ) * ((L * chamberFlowSide L m T K k : ℕ) : ℝ) =
      ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hdY, hdsep, e1]
  refine key.trans (Nat.cast_le.2 ?_)
  rw [hQz] at hy hy'
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
  obtain ⟨a', ha', rfl⟩ := mem_image.1 hy'
  exact ZMod.setTorusSupDist_le
    (mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩, rfl⟩)
    (mem_image.2 ⟨a', mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha').2⟩, rfl⟩)

/-- **Witness at non-constant data** for `referenceTail_hPc_hQc_admittedPlacement`,
`referenceTail_hcount_admittedPlacement` and `referenceTail_hd₀sep_admittedPlacement`: for odd
`L ≥ 5` and every stop level `k`, at the data of `exists_probeGain_stop_markedField_witness`
(the smooth bump source, `η = 1/(L L^k)`, an admitted placement, two distinct cells), the
hypotheses on the torus, the scale, the probe, the placement and the marks hold jointly, with
`e = 1`, and every copy `ĉ_c = L^{-k/2} S_c`, `c ∈ F`, is NONZERO (the hypothesis of
`referenceTail_hd₀sep_admittedPlacement`). The remaining hypotheses are the defining equations
of the instance objects and `D_β = 2r + 4`, `κ_V = κ₀ + 1`, `K_V = K₀`, satisfied by choice. -/
theorem referenceTail_probeSets_admittedPlacement_witness {L : ℕ} [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (k : ℕ) :
    ∃ (m T K p : ℕ) (η r : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
      (F : Finset (Fin 3 → ℕ)),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ r ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧ (∃ c ∈ F, ∃ c' ∈ F, c ≠ c') ∧
      ∀ c ∈ F, (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
        (1 : ℝ)⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) ≠ 0 := by
  obtain ⟨_, _, _, _, m, T, K, _, _, _, _, _, _, _, _, _, g, z, η, r, _, _, hη, hr, _, _, hgz,
    _, _, hη1, p, v, hp, hadm, F, _, hF, _, h0F, hc1, _, hcopy, _⟩ :=
    exists_probeGain_stop_markedField_witness hL hL5 k 0 0 1 1 one_pos
  obtain ⟨c1, hc1F, hc1ne⟩ := hc1
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  refine ⟨m, T, K, p, η, r, g, z, v, F, hp, hη, hη1, hr, hgz, hadm, hF,
    ⟨0, h0F, c1, hc1F, fun h ↦ hc1ne h.symm⟩, fun c hc h0 ↦ ?_⟩
  obtain ⟨l, hl⟩ := hcopy c hc
  have h1 := congrFun h0 l
  simp only [Pi.zero_apply] at h1
  exact hl ((mul_eq_zero.1 h1).resolve_left
    (mul_ne_zero (inv_ne_zero one_ne_zero) (inv_ne_zero (Real.sqrt_pos.2 hLk).ne')))

end ProbeSets

end AbelianGauge

/-- info:
'AbelianGauge.Polymer.sum_exp_neg_mul_size_filter_not_disjoint_le_count₀_mul_card'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.sum_exp_neg_mul_size_filter_not_disjoint_le_count₀_mul_card

/-- info:
'AbelianGauge.referenceTail_hd₀sep_of_sepQ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hd₀sep_of_sepQ

/-- info:
'AbelianGauge.referenceTail_hPc_hQc_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hPc_hQc_admittedPlacement

/-- info:
'AbelianGauge.referenceTail_hcount_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hcount_admittedPlacement

/-- info:
'AbelianGauge.referenceTail_hd₀sep_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hd₀sep_admittedPlacement

/-- info:
'AbelianGauge.referenceTail_probeSets_admittedPlacement_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_probeSets_admittedPlacement_witness

/-- info:
'AbelianGauge.periodizedSource_referenceCellForm_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.periodizedSource_referenceCellForm_eq_zero_iff

/-- info:
'AbelianGauge.ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.ne_zero_of_exists_ne_zero_of_eq_mul_periodizedSource

/-- info:
'AbelianGauge.referenceTail_probeSets_nonempty_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_probeSets_nonempty_admittedPlacement
