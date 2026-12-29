/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailProbeSets
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLocalBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLiftedCube

/-!
# The coarse-torus geometry premises of the reference frame's tail

The tail of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`,
`ReferenceRootFlowStopOrders.lean`) takes the distances of the tree norms as binders. In the proof
of prop:interacting-differentiated-norms (QED3.tex 31a47c5 l.18551–18761) they are distances on
the unit sites of the stop: a polymer `X` (a wall-connected set of `M`-cubes) has the unit-site
one-neighbourhood `X^+` (l.18554), its diameter `D_X = diam X^+` obeys eq:interacting-X-diameter
(`ϑ₀ diam X^+ ≤ d_M(X) + 3`, l.18562), the fine indices supported on `X` have their positions in
`X^+` (l.18555–18559), and `d(u, X^+)`, `d(X^+, P_c)` (l.18571–18592, l.18645–18668),
`d_1 = d(X^+, P_c^+)`, `d_0 = d(P_c^+, P_{c'}^+)` (l.18699–18702) are set distances of the
periodic sup distance. At these objects thirteen premises of the tail are theorems: `B_hd`,
`B_hdiam`, `B_hmeet`, `B_heX`, `B_hXP`, `B_hdZ`, `B_hcmp`, `B_h𝒳c₁`, `B_hd₁`, `B_hd₀`, `B_htri`,
`B_hdPs` and, at nonempty probe sets, `B_hd₁Z`.

* `AbelianGauge.Polymer.nonempty_of_mem_connectedPolymers`,
  `AbelianGauge.Polymer.nonempty_filter_exists_cubeIndex_mem`: a polymer and its neighbourhood
  are nonempty.
* `AbelianGauge.Polymer.cast_sup_torusSupDist_filter_le`: `diam X^+ ≤ M d_M(X) + 2M + 1`.
* `AbelianGauge.Polymer.mul_cast_sup_torusSupDist_filter_le`: eq:interacting-X-diameter.
* `AbelianGauge.referenceTail_geometry_coarseTorus`: the thirteen premises in the frame's form.
* `AbelianGauge.not_referenceTail_hd₁Z_of_eq_empty`: at an empty probe set the frame's form of
  `B_hd₁Z` is false.
* `AbelianGauge.referenceTail_geometry_coarseTorus_witness`: a witness on `(ℤ/6)³` with cubes of
  side `2`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge.Polymer

open LatticeGauge

/-- **A polymer is nonempty**: a member of `𝒫` induces a connected, hence nonempty, graph. -/
theorem nonempty_of_mem_connectedPolymers {K : ℕ} [NeZero K] {X : Finset (Fin 3 → ZMod K)}
    (hX : X ∈ connectedPolymers K) : X.Nonempty := by
  obtain ⟨⟨q, hq⟩⟩ := (mem_connectedPolymers.1 hX).nonempty
  exact ⟨q, hq⟩

/-- **The unit-site one-neighbourhood of a polymer is nonempty** (QED3.tex 31a47c5 l.18554): on
`(ℤ/n)³`, `n = M K`, the sites within sup distance `1` of a site in a cube of `X ∈ 𝒫`. -/
theorem nonempty_filter_exists_cubeIndex_mem {Mn Kc n : ℕ} [NeZero Mn] [NeZero Kc] [NeZero n]
    (hn : Mn * Kc = n) {X : Finset (Fin 3 → ZMod Kc)} (hX : X ∈ connectedPolymers Kc) :
    ((univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
      ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1).Nonempty := by
  obtain ⟨q, hq⟩ := nonempty_of_mem_connectedPolymers hX
  obtain ⟨y, hy⟩ := exists_cubeIndex_eq hn q
  refine ⟨y, mem_filter.2 ⟨mem_univ _, y, by rw [hy]; exact hq, ?_⟩⟩
  rw [ZMod.torusSupDist_self]
  exact Nat.zero_le 1

/-- **The diameter of the one-neighbourhood of a polymer** (QED3.tex 31a47c5 l.18560–18562, the
polymer diameter estimate): on `(ℤ/n)³`, `n = M K`, for `X ∈ 𝒫` of the cube torus `(ℤ/K)³`, two
sites within sup distance `1` of sites in cubes of `X` are within `M d_M(X) + 2M + 1`: the sites
in cubes of `X` are within `M (d_M(X) + 2) - 1` (`abs_valMinAbs_sub_le_of_cubeIndex_mem`). -/
theorem cast_sup_torusSupDist_filter_le {Mn Kc n : ℕ} [NeZero Mn] [NeZero Kc] [NeZero n]
    (hn : Mn * Kc = n) {X : Finset (Fin 3 → ZMod Kc)} (hX : X ∈ connectedPolymers Kc) :
    (((((univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
        ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) ×ˢ
      ((univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
        ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)).sup
        (fun p ↦ ZMod.torusSupDist p.1 p.2) : ℕ) : ℝ) ≤ Mn * size Kc X + 2 * Mn + 1 := by
  have hne := nonempty_filter_exists_cubeIndex_mem hn hX
  obtain ⟨q, hq, hqeq⟩ := Finset.exists_mem_eq_sup _ (hne.product hne)
    (fun p : (Fin 3 → ZMod n) × (Fin 3 → ZMod n) ↦ ZMod.torusSupDist p.1 p.2)
  rw [hqeq]
  change ((ZMod.torusSupDist q.1 q.2 : ℕ) : ℝ) ≤ _
  obtain ⟨hy, hy'⟩ := mem_product.1 hq
  obtain ⟨s, hs, hys⟩ := (mem_filter.1 hy).2
  obtain ⟨s', hs', hys'⟩ := (mem_filter.1 hy').2
  obtain ⟨μ, hμ⟩ := ZMod.exists_eq_torusSupDist s s'
  have h1 := abs_valMinAbs_sub_le_of_cubeIndex_mem hn (mem_connectedPolymers.1 hX) hs hs' μ
  have h2 : (ZMod.torusSupDist s s' : ℝ) ≤ Mn * (size Kc X + 2) - 1 := by
    rw [← hμ, Nat.cast_natAbs, Int.cast_abs]
    exact h1
  have h3 := ZMod.torusSupDist_triangle q.1 s q.2
  have h4 := ZMod.torusSupDist_triangle s s' q.2
  rw [ZMod.torusSupDist_comm s' q.2] at h4
  have h5 : ZMod.torusSupDist q.1 q.2 ≤
      ZMod.torusSupDist q.1 s + ZMod.torusSupDist s s' + ZMod.torusSupDist q.2 s' := by
    omega
  have h6 : (ZMod.torusSupDist q.1 q.2 : ℝ) ≤
      ZMod.torusSupDist q.1 s + ZMod.torusSupDist s s' + ZMod.torusSupDist q.2 s' := by
    exact_mod_cast h5
  have h7 : (ZMod.torusSupDist q.1 s : ℝ) ≤ 1 := by exact_mod_cast hys
  have h8 : (ZMod.torusSupDist q.2 s' : ℝ) ≤ 1 := by exact_mod_cast hys'
  linarith

/-- **eq:interacting-X-diameter** (QED3.tex 31a47c5 l.18560–18562,
`ϑ₀ diam(X^+) ≤ d_M(X) + 3`), a THEOREM. For `0 ≤ ϑ₀` with `ϑ₀ M ≤ 1` (l.17788, the frame's
premises `0 ≤ ϑ₀` and `ϑ₀ M ≤ 1`), `X ∈ 𝒫` of the cube torus `(ℤ/K)³` and its unit-site
one-neighbourhood `X^+` on `(ℤ/n)³`, `n = M K`. -/
theorem mul_cast_sup_torusSupDist_filter_le {Mn Kc n : ℕ} [NeZero Mn] [NeZero Kc] [NeZero n]
    (hn : Mn * Kc = n) {X : Finset (Fin 3 → ZMod Kc)} (hX : X ∈ connectedPolymers Kc) {ϑ₀ : ℝ}
    (hϑ₀ : 0 ≤ ϑ₀) (hϑM : ϑ₀ * Mn ≤ 1) :
    ϑ₀ * (((((univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
        ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) ×ˢ
      ((univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
        ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)).sup
        (fun p ↦ ZMod.torusSupDist p.1 p.2) : ℕ) : ℝ) ≤ size Kc X + 3 := by
  have hD := cast_sup_torusSupDist_filter_le hn hX
  have hs := size_nonneg (N := Kc) X
  have hM1 : (1 : ℝ) ≤ Mn := by exact_mod_cast NeZero.one_le
  have a1 := mul_le_mul_of_nonneg_left hD hϑ₀
  have a2 : ϑ₀ * Mn * size Kc X ≤ size Kc X := mul_le_of_le_one_left hs hϑM
  have a3 : ϑ₀ ≤ 1 := (le_mul_of_one_le_right hϑ₀ hM1).trans hϑM
  have e : ϑ₀ * (Mn * size Kc X + 2 * Mn + 1) = ϑ₀ * Mn * size Kc X + 2 * (ϑ₀ * Mn) + ϑ₀ := by
    ring
  linarith

end AbelianGauge.Polymer

namespace AbelianGauge

open LatticeGauge Polymer

/-- **The coarse-torus geometry premises of the reference frame's tail** (QED3.tex 31a47c5, proof
of prop:interacting-differentiated-norms l.18551–18761: the positions in `X^+`, l.18555–18559;
eq:interacting-X-diameter, l.18562; the weight comparisons through `X^+` and `P_c`,
l.18571–18592, l.18645–18668; `d_1 = d(X^+, P_c^+)`, `d_0 = d(P_c^+, P_{c'}^+)`, the triangle
inequality `d_0 ≤ d_1 + d_2 + M d_M(X) + 2M + 2`, l.18699–18738), a THEOREM in the frame's form.
WHAT DIFFERS, said first: `B_hd₁Z` is stated for nonempty probe sets (at the copies of a nonzero
lattice probe they are nonempty, `referenceTail_probeSets_nonempty_admittedPlacement`; for the zero
probe `P_c^+ = ∅` and its frame form is false, `not_referenceTail_hd₁Z_of_eq_empty`); the polymers
`𝒳`, the supports and `𝒳_c` are any sets with the properties used (every polymer in `𝒫`, the
positions of a supported index in `X^+`, a polymer of `𝒳_c` meets the cubes of `Q_c`).
On the unit sites `(ℤ/n)³`, `n = M K`, of the cube torus `(ℤ/K)³`, with the instance objects
`X^+ = {y : ∃ y' in a cube of X, d(y, y') ≤ 1}`, `D_X = diam X^+`, `d_M = Polymer.size`,
`e_X(j) = d({π'(j)}, X^+)`, `d_J(i, j) = d(π'(i), π'(j))`, `P_c^+ = {y : d(y, Q_c) ≤ M + 1}`,
`d_{XP}(c, X) = d(X^+, Q_c)`, `d_{PX}(c, X) = d(X^+, P_c^+)`, `d_Z(z, X) = d({z}, X^+)`,
`d_P(c, j) = d_{Ps}(c, π'(j))`, `d_{Ps}(c, y) = d({y}, Q_c)`, `d_0(c, c') = d(P_c^+, P_{c'}^+)`,
`d_Y` the periodic sup distance, and `0 ≤ ϑ₀`, `ϑ₀ M ≤ 1`: the premises `B_hd`, `B_hdiam`,
`B_hmeet`, `B_heX`, `B_hXP`, `B_hdZ`, `B_hcmp`, `B_h𝒳c₁`, `B_hd₁`, `B_hd₀`, `B_htri`, `B_hdPs`
and, if every `Q_c` is nonempty, `B_hd₁Z`, over the fields `x ∈ Ωsf`. -/
theorem referenceTail_geometry_coarseTorus {Ξ F Ig Jg : Type*} {Mn Kc n : ℕ} [NeZero Mn]
    [NeZero Kc] [NeZero n] (hn : Mn * Kc = n) (Ωsf : Set Ξ)
    (𝒳 : Ξ → Finset (Finset (Fin 3 → ZMod Kc)))
    (h𝒳 : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, X ∈ connectedPolymers Kc)
    (Xp : Finset (Fin 3 → ZMod Kc) → Finset (Fin 3 → ZMod n))
    (hXp : ∀ X, Xp X = univ.filter fun y ↦
      ∃ y', cubeIndex Mn Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
    (π' : Ξ → Jg → Fin 3 → ZMod n) (pos : Ξ → Ig → Fin 2 → Fin 3 → ZMod n)
    (supp : Ξ → Finset (Fin 3 → ZMod Kc) → Finset Ig)
    (hsupp : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, pos x i k ∈ Xp X)
    (Qz Pz : Ξ → F → Finset (Fin 3 → ZMod n))
    (hPz : ∀ x c, Pz x c = univ.filter fun y ↦ ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ Mn + 1)
    (𝒳P : Ξ → F → Finset (Finset (Fin 3 → ZMod Kc)))
    (h𝒳P : ∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳P x c, ¬Disjoint X ((Qz x c).image (cubeIndex Mn Kc)))
    (dJ : Ξ → Jg → Jg → ℕ) (hdJ : ∀ x i j, dJ x i j = ZMod.torusSupDist (π' x i) (π' x j))
    (eX : Ξ → Finset (Fin 3 → ZMod Kc) → Jg → ℕ)
    (heX : ∀ x X j, eX x X j = ZMod.setTorusSupDist {π' x j} (Xp X))
    (DX dM : Ξ → Finset (Fin 3 → ZMod Kc) → ℝ)
    (hDX : ∀ x X, DX x X = ((Xp X ×ˢ Xp X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ))
    (hdM : ∀ x X, dM x X = Polymer.size Kc X) (dXP dPX : Ξ → F → Finset (Fin 3 → ZMod Kc) → ℝ)
    (hdXP : ∀ x c X, dXP x c X = ZMod.setTorusSupDist (Xp X) (Qz x c))
    (hdPX : ∀ x c X, dPX x c X = ZMod.setTorusSupDist (Xp X) (Pz x c))
    (dP : Ξ → F → Jg → ℕ) (dPs : Ξ → F → (Fin 3 → ZMod n) → ℕ)
    (hdP : ∀ x c j, dP x c j = dPs x c (π' x j))
    (hdPs : ∀ x c y, dPs x c y = ZMod.setTorusSupDist {y} (Qz x c))
    (dZ : Ξ → (Fin 3 → ZMod n) → Finset (Fin 3 → ZMod Kc) → ℝ)
    (hdZ : ∀ x z X, dZ x z X = ZMod.setTorusSupDist {z} (Xp X))
    (dY : Ξ → (Fin 3 → ZMod n) → (Fin 3 → ZMod n) → ℝ)
    (hdY : ∀ x y y', dY x y y' = ZMod.torusSupDist y y') (d₀f : Ξ → F → F → ℝ)
    (hd₀f : ∀ x c c', d₀f x c c' = ZMod.setTorusSupDist (Pz x c) (Pz x c')) {ϑ₀ : ℝ}
    (hϑ₀ : 0 ≤ ϑ₀) (hϑM : ϑ₀ * Mn ≤ 1) :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) ∧
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x X + eX x X j) ∧
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j,
      (eX x X j : ℝ) ≤ dY x (pos x i k) (π' x j)) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c,
      dXP x c X ≤ dY x (pos x i k) z + ((Mn : ℝ) + 1)) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c,
      dZ x z X ≤ dY x (pos x i k) z) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X + dXP x c X + eX x X j) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳P x c, dPX x c X = 0) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c,
      dPX x c X ≤ dY x (pos x i k) z) ∧
    (∀ x ∈ Ωsf, ∀ c c' : F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x c',
      d₀f x c c' ≤ dY x z z' ∧ d₀f x c c' ≤ dY x z' z) ∧
    (∀ x ∈ Ωsf, ∀ c c' : F, c ≠ c' → ∀ X ∈ 𝒳 x,
      d₀f x c c' ≤ dPX x c X + dPX x c' X + (Mn : ℝ) * dM x X + 2 * (Mn : ℝ) + 2) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ j, dP x c j = dPs x c (π' x j)) ∧
    ((∀ x ∈ Ωsf, ∀ c, (Qz x c).Nonempty) →
      ∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX x c X) := by
  have hXne : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, (Xp X).Nonempty := fun x hx X hX ↦ by
    rw [hXp]
    exact nonempty_filter_exists_cubeIndex_mem hn (h𝒳 x hx X hX)
  have hdiam : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x,
      (((Xp X ×ˢ Xp X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) : ℝ) ≤
        Mn * Polymer.size Kc X + 2 * Mn + 1 := fun x hx X hX ↦ by
    rw [hXp]
    exact cast_sup_torusSupDist_filter_le hn (h𝒳 x hx X hX)
  have hmeet : ∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳P x c, ∃ b ∈ Qz x c, b ∈ Xp X ∧ b ∈ Pz x c := by
    intro x hx c X hXP
    obtain ⟨q, hqX, hqQ⟩ := Finset.not_disjoint_iff.1 (h𝒳P x hx c X hXP)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hqQ
    refine ⟨b, hb, ?_, ?_⟩
    · rw [hXp]
      exact mem_filter.2 ⟨mem_univ _, b, hqX, by rw [ZMod.torusSupDist_self]; exact Nat.zero_le 1⟩
    · rw [hPz]
      exact mem_filter.2 ⟨mem_univ _, b, hb, by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _⟩
  refine ⟨fun x hx X hX i j ↦ ?_, fun x hx X hX ↦ ?_, fun x hx c X hXP j ↦ ?_,
    fun x hx X hX i hi k j ↦ ?_, fun x hx c X hX i hi k z hz ↦ ?_,
    fun x hx c X hX i hi k z hz ↦ ?_, fun x hx c X hX j ↦ ?_, fun x hx c X hXP ↦ ?_,
    fun x hx c X hX i hi k z hz ↦ ?_, fun x _ c c' _ z hz z' hz' ↦ ?_,
    fun x hx c c' _ X hX ↦ ?_, fun x _ c j ↦ hdP x c j, fun hne x hx c X hX ↦ ?_⟩
  · -- B_hd
    have h := ZMod.setTorusSupDist_le_add_sup_add (hXne x hx X hX) {π' x i} {π' x j}
    rw [ZMod.setTorusSupDist_singleton_singleton, ZMod.setTorusSupDist_comm (Xp X)] at h
    rw [hdJ, heX, heX, hDX]
    exact_mod_cast h
  · -- B_hdiam
    rw [hDX, hdM, hXp]
    exact mul_cast_sup_torusSupDist_filter_le hn (h𝒳 x hx X hX) hϑ₀ hϑM
  · -- B_hmeet
    obtain ⟨b, hb, hbX, -⟩ := hmeet x hx c X hXP
    have h := ZMod.setTorusSupDist_le_add_sup_add (A := Xp X) ⟨b, hbX⟩ {π' x j} (Qz x c)
    have h0 : ZMod.setTorusSupDist (Xp X) (Qz x c) ≤ 0 :=
      (ZMod.setTorusSupDist_le hbX hb).trans_eq (ZMod.torusSupDist_self b)
    rw [hdP, hdPs, heX, hDX]
    have hR : (ZMod.setTorusSupDist {π' x j} (Qz x c) : ℝ) ≤
        ZMod.setTorusSupDist {π' x j} (Xp X) +
          ((Xp X ×ˢ Xp X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) +
            ZMod.setTorusSupDist (Xp X) (Qz x c) := by
      exact_mod_cast h
    have h0R : (ZMod.setTorusSupDist (Xp X) (Qz x c) : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  · -- B_heX
    rw [heX, hdY, ZMod.torusSupDist_comm]
    exact_mod_cast ZMod.setTorusSupDist_le (mem_singleton_self _) (hsupp x hx X hX i hi k)
  · -- B_hXP
    rw [hPz] at hz
    obtain ⟨b, hb, hzb⟩ := (mem_filter.1 hz).2
    have h1 := ZMod.setTorusSupDist_le (hsupp x hx X hX i hi k) hb
    have h2 := ZMod.torusSupDist_triangle (pos x i k) z b
    have hN : ZMod.setTorusSupDist (Xp X) (Qz x c) ≤
        ZMod.torusSupDist (pos x i k) z + (Mn + 1) := by
      omega
    rw [hdXP, hdY]
    exact_mod_cast hN
  · -- B_hdZ
    rw [hdZ, hdY, ZMod.torusSupDist_comm]
    exact_mod_cast ZMod.setTorusSupDist_le (mem_singleton_self z) (hsupp x hx X hX i hi k)
  · -- B_hcmp
    have h := ZMod.setTorusSupDist_le_add_sup_add (hXne x hx X hX) {π' x j} (Qz x c)
    rw [hdP, hdPs, hDX, hdXP, heX]
    have hR : (ZMod.setTorusSupDist {π' x j} (Qz x c) : ℝ) ≤
        ZMod.setTorusSupDist {π' x j} (Xp X) +
          ((Xp X ×ˢ Xp X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) +
            ZMod.setTorusSupDist (Xp X) (Qz x c) := by
      exact_mod_cast h
    linarith
  · -- B_h𝒳c₁
    obtain ⟨b, -, hbX, hbP⟩ := hmeet x hx c X hXP
    have h0 : ZMod.setTorusSupDist (Xp X) (Pz x c) ≤ 0 :=
      (ZMod.setTorusSupDist_le hbX hbP).trans_eq (ZMod.torusSupDist_self b)
    rw [hdPX]
    exact_mod_cast Nat.le_zero.1 h0
  · -- B_hd₁
    rw [hdPX, hdY]
    exact_mod_cast ZMod.setTorusSupDist_le (hsupp x hx X hX i hi k) hz
  · -- B_hd₀
    rw [hd₀f, hdY, hdY]
    refine ⟨by exact_mod_cast ZMod.setTorusSupDist_le hz hz', ?_⟩
    rw [ZMod.torusSupDist_comm]
    exact_mod_cast ZMod.setTorusSupDist_le hz hz'
  · -- B_htri
    have h := ZMod.setTorusSupDist_le_add_sup_add (hXne x hx X hX) (Pz x c) (Pz x c')
    rw [ZMod.setTorusSupDist_comm (Pz x c) (Xp X)] at h
    have hR : (ZMod.setTorusSupDist (Pz x c) (Pz x c') : ℝ) ≤
        ZMod.setTorusSupDist (Xp X) (Pz x c) +
          ((Xp X ×ˢ Xp X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) +
            ZMod.setTorusSupDist (Xp X) (Pz x c') := by
      exact_mod_cast h
    have hD := hdiam x hx X hX
    rw [hd₀f, hdPX, hdPX, hdM]
    linarith
  · -- B_hd₁Z
    have hPne : (Pz x c).Nonempty := (hne x hx c).mono (by
      rw [hPz]
      exact ZMod.subset_filter_exists_torusSupDist_le _ _)
    obtain ⟨z, hz, h⟩ := ZMod.exists_mem_setTorusSupDist_singleton_le (hXne x hx X hX) hPne
    refine ⟨z, hz, ?_⟩
    rw [hdZ, hdPX]
    exact_mod_cast h

/-- **At an empty probe set the frame's form of `B_hd₁Z` is false** (QED3.tex 31a47c5
l.17293–17294: a vanishing lattice probe has `P_c = P_c^+ = ∅`): if a field `x ∈ Ωsf` has a
nonempty polymer family and a mark `c` with `P_c^+ = ∅`, no choice of `d_Z` and `d_{PX}`
satisfies `B_hd₁Z`. This is why `referenceTail_geometry_coarseTorus` states `B_hd₁Z` for
nonempty probe sets (the print treats the vanishing probe separately, l.18547–18548). -/
theorem not_referenceTail_hd₁Z_of_eq_empty {Ξ F P Z : Type*} (Ωsf : Set Ξ) (𝒳 : Ξ → Finset P)
    (Pz : Ξ → F → Finset Z) (dZ : Ξ → Z → P → ℝ) (dPX : Ξ → F → P → ℝ) {x : Ξ} (hx : x ∈ Ωsf)
    {c : F} (hc : Pz x c = ∅) (h𝒳 : (𝒳 x).Nonempty) :
    ¬∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX x c X := by
  intro h
  obtain ⟨X, hX⟩ := h𝒳
  obtain ⟨z, hz, -⟩ := h x hx c X hX
  rw [hc] at hz
  exact Finset.notMem_empty z hz

/-- **Witness at non-constant data** for `referenceTail_geometry_coarseTorus`: on `(ℤ/6)³` with
cubes of side `M = 2` (the cube torus `(ℤ/3)³`), every polymer of `𝒫`, the generators and the
fine indices at their own sites, the supports `X^+`, the probe sets `Q_c = {c}`, the polymers
`𝒳_c` meeting the cube of `c` and `ϑ₀ = 1/2`: every hypothesis holds (the defining equations by
`rfl`), and the conclusions `B_hdiam` (eq:interacting-X-diameter) and, the probe sets being
nonempty, `B_hd₁Z` follow at every polymer and mark. -/
theorem referenceTail_geometry_coarseTorus_witness :
    (∀ X ∈ connectedPolymers 3, (1 / 2 : ℝ) *
      (((((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
          ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) ×ˢ
        ((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
          ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)).sup
          (fun p ↦ ZMod.torusSupDist p.1 p.2) : ℕ) : ℝ) ≤ Polymer.size 3 X + 3) ∧
    ∀ c : Fin 3 → ZMod 6, ∀ X ∈ connectedPolymers 3,
      ∃ z ∈ (univ : Finset (Fin 3 → ZMod 6)).filter
          (fun y ↦ ∃ b ∈ ({c} : Finset (Fin 3 → ZMod 6)), ZMod.torusSupDist y b ≤ 2 + 1),
        ZMod.setTorusSupDist {z} ((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
            ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) ≤
          ZMod.setTorusSupDist ((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
              ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
            ((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
              ∃ b ∈ ({c} : Finset (Fin 3 → ZMod 6)), ZMod.torusSupDist y b ≤ 2 + 1) := by
  have H := referenceTail_geometry_coarseTorus (Ξ := Unit) (F := Fin 3 → ZMod 6)
    (Ig := Fin 3 → ZMod 6) (Jg := Fin 3 → ZMod 6) (Mn := 2) (Kc := 3) (n := 6)
    (hn := by norm_num) (Ωsf := Set.univ) (𝒳 := fun _ ↦ connectedPolymers 3)
    (h𝒳 := fun _ _ _ hX ↦ hX)
    (Xp := fun X ↦ univ.filter fun y ↦ ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
    (hXp := fun _ ↦ rfl) (π' := fun _ j ↦ j) (pos := fun _ i _ ↦ i)
    (supp := fun _ X ↦ univ.filter fun y ↦
      ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
    (hsupp := fun _ _ _ _ _ hi _ ↦ hi) (Qz := fun _ c ↦ {c})
    (Pz := fun _ c ↦ univ.filter fun y ↦
      ∃ b ∈ ({c} : Finset (Fin 3 → ZMod 6)), ZMod.torusSupDist y b ≤ 2 + 1)
    (hPz := fun _ _ ↦ rfl)
    (𝒳P := fun _ c ↦ (connectedPolymers 3).filter fun X ↦
      ¬Disjoint X (({c} : Finset (Fin 3 → ZMod 6)).image (cubeIndex 2 3)))
    (h𝒳P := fun _ _ _ _ hX ↦ (mem_filter.1 hX).2)
    (dJ := fun _ i j ↦ ZMod.torusSupDist i j) (hdJ := fun _ _ _ ↦ rfl)
    (eX := fun _ X j ↦ ZMod.setTorusSupDist {j} (univ.filter fun y ↦
      ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)) (heX := fun _ _ _ ↦ rfl)
    (DX := fun _ X ↦ ((((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
        ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) ×ˢ
          ((univ : Finset (Fin 3 → ZMod 6)).filter fun y ↦
        ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)).sup
          fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ)) (hDX := fun _ _ ↦ rfl)
    (dM := fun _ X ↦ Polymer.size 3 X) (hdM := fun _ _ ↦ rfl)
    (dXP := fun _ c X ↦ ZMod.setTorusSupDist (univ.filter fun y ↦
      ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) {c}) (hdXP := fun _ _ _ ↦ rfl)
    (dPX := fun _ c X ↦ ZMod.setTorusSupDist (univ.filter fun y ↦
      ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) (univ.filter fun y ↦
        ∃ b ∈ ({c} : Finset (Fin 3 → ZMod 6)), ZMod.torusSupDist y b ≤ 2 + 1))
    (hdPX := fun _ _ _ ↦ rfl)
    (dP := fun _ c j ↦ ZMod.setTorusSupDist {j} {c})
    (dPs := fun _ c y ↦ ZMod.setTorusSupDist {y} {c}) (hdP := fun _ _ _ ↦ rfl)
    (hdPs := fun _ _ _ ↦ rfl)
    (dZ := fun _ z X ↦ ZMod.setTorusSupDist {z} (univ.filter fun y ↦
      ∃ y', cubeIndex 2 3 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)) (hdZ := fun _ _ _ ↦ rfl)
    (dY := fun _ y y' ↦ ZMod.torusSupDist y y') (hdY := fun _ _ _ ↦ rfl)
    (d₀f := fun _ c c' ↦ ZMod.setTorusSupDist (univ.filter fun y ↦
      ∃ b ∈ ({c} : Finset (Fin 3 → ZMod 6)), ZMod.torusSupDist y b ≤ 2 + 1) (univ.filter fun y ↦
        ∃ b ∈ ({c'} : Finset (Fin 3 → ZMod 6)), ZMod.torusSupDist y b ≤ 2 + 1))
    (hd₀f := fun _ _ _ ↦ rfl) (ϑ₀ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, hdiam, -, -, -, -, -, -, -, -, -, -, hZ⟩ := H
  refine ⟨fun X hX ↦ hdiam () (Set.mem_univ _) X hX, fun c X hX ↦ ?_⟩
  obtain ⟨z, hz, h⟩ := hZ (fun _ _ c ↦ ⟨c, mem_singleton_self c⟩) () (Set.mem_univ _) c X hX
  exact ⟨z, hz, by exact_mod_cast h⟩

end AbelianGauge

/-- info:
'AbelianGauge.Polymer.nonempty_of_mem_connectedPolymers'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.nonempty_of_mem_connectedPolymers

/-- info:
'AbelianGauge.Polymer.nonempty_filter_exists_cubeIndex_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.nonempty_filter_exists_cubeIndex_mem

/-- info:
'AbelianGauge.Polymer.cast_sup_torusSupDist_filter_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.cast_sup_torusSupDist_filter_le

/-- info:
'AbelianGauge.Polymer.mul_cast_sup_torusSupDist_filter_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Polymer.mul_cast_sup_torusSupDist_filter_le

/-- info:
'AbelianGauge.referenceTail_geometry_coarseTorus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_geometry_coarseTorus

/-- info:
'AbelianGauge.not_referenceTail_hd₁Z_of_eq_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.not_referenceTail_hd₁Z_of_eq_empty

/-- info:
'AbelianGauge.referenceTail_geometry_coarseTorus_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_geometry_coarseTorus_witness
