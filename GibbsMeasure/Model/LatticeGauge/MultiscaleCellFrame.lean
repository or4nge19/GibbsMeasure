/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleSliceGauge

/-!
# The frame of the cells at a regular background

On the torus `(ℤ/n)^ι` with a multiscale geometry (`L^k < n`, separated by `ϱ ≥ 4 d L`) and a gauge
field whose plaquettes satisfy `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` (the variable-scale form of the first half
of CMP 102b (2)), the axial transports to the cell corners (`layerTransport`, the frame of the
covariant cell sums `Q'(U)` of T. Bałaban, CMP 99 (1985), 389, (3.19), in the carrier's covariant
model) make the links inside a cell nearly flat:

* `LatticeGauge.norm_pathHolonomy_axialWord_append_sub_le`: an axial word followed by one step
  along `μ`, against the axial word of the offset plus `e_μ`, costs at most `(∑ offsets) δ`: the
  step passes the steps of the later directions only, reading the plaquettes at the visited
  points (with `norm_pathHolonomy_cons_sub_append_le_of_subperm`);
* `norm_layerTransport_mul_sub_layerTransport_le`: **inside a cell**
  `‖T(x) U(x, μ) - T(x + e_μ)‖ ≤ d L² κ₀ / ℓ(x)`;
* `sum_norm_sq_le_of_sum_layerTransport_eq_zero`: **the covariant cell Poincaré inequality**: a
  field with vanishing covariant sum on the cell of `c` has
  `∑_{cell} ‖f‖² ≤ 4 d ℓ(c)² ∑_{bonds in the cell} ‖U(x, μ) f(x + e_μ) - f(x)‖²` once
  `2 d⁴ L⁴ κ₀² ≤ 1/2`: the flat inequality (`sum_norm_sub_sq_le_cellError`) in the frame, the
  frame defect absorbed; for two fields against a `1`-form,
  `sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero`;
* `sum_div_norm_sq_le_of_sum_layerTransport_eq_zero`: **the Poincaré inequality on `N(Q'(U))`**,
  `∑_x ℓ(x)⁻⁴ ‖f(x)‖² ≤ 4 d ∑_{x, μ} ℓ(x)⁻² ‖U(x, μ) f(x + e_μ) - f(x)‖²` for every field with
  vanishing covariant cell sums (the hypothesis `hpoinc` of
  `Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`, `c_N = 4 d`).

These are the cell tools of the covariant multiscale slice (item 2 of the CMP 99b block at a
regular background, route R3). The hypothesis on the background (plaquettes only) has the compiled
non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`
(`MultiscaleLevelLineDefectWitness`, a central `U(1)` background). The cell sums are the covariant
model of the averages, weaker than CMP 99 (3.19) in the object.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section AxialStep

variable [AddCommGroup X] {e : ι → X} [LinearOrder ι] {U : LatticeLink X ι → unitary A}
  {δ : ℝ}

omit [LinearOrder ι] in
/-- **A common prefix does not change the distance of two transports**. -/
theorem norm_pathHolonomy_append_sub_pathHolonomy_append (x : X) (w₁ w w' : List (ι × Bool)) :
    ‖((pathHolonomy e U x (w₁ ++ w) : unitary A) : A) - pathHolonomy e U x (w₁ ++ w')‖ =
      ‖((pathHolonomy e U (pathEnd e x w₁) w : unitary A) : A) -
        pathHolonomy e U (pathEnd e x w₁) w'‖ := by
  rw [pathHolonomy_append, pathHolonomy_append]
  have h := CStarRing.norm_coe_unitary_mul_mul_sub (pathHolonomy e U x w₁) 1
    (pathHolonomy e U (pathEnd e x w₁) w) (pathHolonomy e U (pathEnd e x w₁) w')
  simp only [mul_one] at h
  exact h

/-- **One forward step moved into its place in an axial word**: for a duplicate-free order `o`
containing `μ` and offsets `m, m' ≥ 0` with `m' μ = m μ + 1` and `m' = m` off `μ`, the transport
along `axialWord o m` followed by one step along `μ` and the transport along `axialWord o m'`
differ by at most `(∑_{ν ∈ o} m ν) δ`, if the plaquettes based at the points `pathEnd x u`, `u` a
subpermutation of the second word, are within `δ` of `1`. -/
theorem norm_pathHolonomy_axialWord_append_sub_le (hδ : 0 ≤ δ) {o : List ι} (ho : o.Nodup)
    {μ : ι} (hμ : μ ∈ o) (x : X) {m m' : ι → ℕ} (hmμ : m' μ = m μ + 1)
    (hm : ∀ ν, ν ≠ μ → m' ν = m ν)
    (hU : ∀ u : List (ι × Bool), u.Subperm (axialWord o fun ν ↦ (m' ν : ℤ)) →
      ∀ p : LatticePlaquette X ι, p.site = pathEnd e x u →
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x ((axialWord o fun ν ↦ (m ν : ℤ)) ++ [(μ, true)]) : unitary A) : A) -
        pathHolonomy e U x (axialWord o fun ν ↦ (m' ν : ℤ))‖ ≤ ((o.map m).sum : ℝ) * δ := by
  revert ho hμ x hU
  induction o with
  | nil => intro _ hμ; simp at hμ
  | cons ν o ih =>
    intro ho hμ x hU
    have hw : ∀ c : ι → ℕ, (axialWord (ν :: o) fun ν' ↦ (c ν' : ℤ)) =
        List.replicate (c ν) (ν, true) ++ axialWord o fun ν' ↦ (c ν' : ℤ) := fun c ↦ by
      simp [axialWord]
    obtain ⟨hνo, ho₁⟩ := List.nodup_cons.1 ho
    have hsum : ((o.map m).sum : ℝ) * δ ≤ (((ν :: o).map m).sum : ℝ) * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    by_cases hνμ : ν = μ
    · subst hνμ
      have hrest : (axialWord o fun ν' ↦ (m' ν' : ℤ)) = axialWord o fun ν' ↦ (m ν' : ℤ) :=
        axialWord_congr fun ν' hν' ↦ by rw [hm ν' fun h ↦ hνo (h ▸ hν')]
      have hW : ((axialWord (ν :: o) fun ν' ↦ (m ν' : ℤ)) ++ [(ν, true)]) =
          List.replicate (m ν) (ν, true) ++
            ((axialWord o fun ν' ↦ (m ν' : ℤ)) ++ [(ν, true)]) := by
        rw [hw m, List.append_assoc]
      have hW' : (axialWord (ν :: o) fun ν' ↦ (m' ν' : ℤ)) =
          List.replicate (m ν) (ν, true) ++
            ((ν, true) :: axialWord o fun ν' ↦ (m ν' : ℤ)) := by
        rw [hw m', hrest, hmμ, List.replicate_succ', List.append_assoc]
        all_goals rfl
      rw [hW, hW', norm_pathHolonomy_append_sub_pathHolonomy_append, norm_sub_rev]
      refine (norm_pathHolonomy_cons_sub_append_le_of_subperm hδ (ν, true) _ _
        (fun s hs ↦ ?_) (fun u hu p hp ↦ ?_)).trans ?_
      · rcases List.mem_cons.1 hs with rfl | hs
        · rfl
        · exact Multiscale.snd_eq_true_of_mem_axialWord_natCast hs
      · refine hU (List.replicate (m ν) (ν, true) ++ u) ?_ p (by rw [pathEnd_append]; exact hp)
        rw [hW']
        exact (List.subperm_append_left _).2 hu
      · refine le_trans (le_of_eq ?_) hsum
        rw [length_axialWord]
        simp
    · have hμo : μ ∈ o := (List.mem_cons.1 hμ).resolve_left (Ne.symm hνμ)
      have hW : ((axialWord (ν :: o) fun ν' ↦ (m ν' : ℤ)) ++ [(μ, true)]) =
          List.replicate (m ν) (ν, true) ++
            ((axialWord o fun ν' ↦ (m ν' : ℤ)) ++ [(μ, true)]) := by
        rw [hw m, List.append_assoc]
      have hW' : (axialWord (ν :: o) fun ν' ↦ (m' ν' : ℤ)) =
          List.replicate (m ν) (ν, true) ++ axialWord o fun ν' ↦ (m' ν' : ℤ) := by
        rw [hw m', hm ν hνμ]
      rw [hW, hW', norm_pathHolonomy_append_sub_pathHolonomy_append]
      refine (ih ho₁ hμo _ fun u hu p hp ↦ ?_).trans hsum
      refine hU (List.replicate (m ν) (ν, true) ++ u) ?_ p (by rw [pathEnd_append]; exact hp)
      rw [hW']
      exact (List.subperm_append_left _).2 hu

end AxialStep

namespace Multiscale

variable [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **A bond inside a cell has positive layer**: the cells of layer `0` are single sites. -/
theorem layer_pos_of_layerCorner_add_single_eq (hgeom : IsMultiscaleGeometry L k Ω) (hn : 1 < n)
    {x : ι → ZMod n} {μ : ι}
    (hxy : layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x) : 0 < layer k Ω x := by
  by_contra h0
  have hx0 : layer k Ω x = 0 := by omega
  have hL : 0 < L := hgeom.one_le
  have hl := layer_layerCorner hL hgeom.nested hgeom.block (x + Pi.single μ 1)
  rw [hxy, layer_layerCorner hL hgeom.nested hgeom.block, hx0] at hl
  have hbc : ∀ z : ι → ZMod n, blockCorner L 0 z = z := fun z ↦ by
    funext ν
    simp [blockCorner]
  have h1 := hxy
  simp only [layerCorner] at h1
  rw [← hl, hx0, hbc, hbc] at h1
  have h2 := congrFun h1 μ
  simp only [Pi.add_apply, Pi.single_eq_same, add_eq_left] at h2
  have h3 := congrArg ZMod.val h2
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at h3
  exact one_ne_zero h3

/-- `norm_layerTransport_mul_sub_layerTransport_le` from the plaquettes within `rP ℓ(y)` of a site
`y` of positive layer, `rP ≥ 2 d`: a bond inside a cell has positive layer. -/
theorem norm_layerTransport_mul_sub_layerTransport_le_of_near (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary A}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (x : ι → ZMod n) (μ : ι)
    (hxy : layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x) :
    ‖((layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary A) : A) -
        layerTransport o L k Ω U (x + Pi.single μ 1)‖ ≤
      Fintype.card ι * L ^ 2 * κ₀ / layerScale L k Ω x := by
  have hL : 0 < L := hgeom.one_le
  have hx0 : 0 < layer k Ω x := layer_pos_of_layerCorner_add_single_eq hgeom
    (lt_of_le_of_lt (Nat.one_le_pow k L hL) hn) hxy
  set c := layerCorner L k Ω x with hcdef
  have hc : layerCorner L k Ω c = c := layerCorner_layerCorner hL hgeom.nested hgeom.block x
  have hmx : ∀ ν, (x ν - c ν).val < L ^ layer k Ω c := fun ν ↦
    val_sub_lt_of_layerCorner_eq hgeom hc rfl ν
  have hmy : ∀ ν, ((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val < L ^ layer k Ω c := fun ν ↦
    val_sub_lt_of_layerCorner_eq hgeom hc hxy ν
  have hbk : L ^ layer k Ω c ≤ L ^ k := Nat.pow_le_pow_right hL (layer_le k Ω c)
  have hn1 : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ hL) hn
  have hmμ : ((x + Pi.single μ 1 : ι → ZMod n) μ - c μ).val = (x μ - c μ).val + 1 := by
    have e : (x + Pi.single μ 1 : ι → ZMod n) μ - c μ = (x μ - c μ) + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    have h1 : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn1]
    have h2 := hmx μ
    rw [e, ZMod.val_add_of_lt (by rw [h1]; omega), h1]
  have hm : ∀ ν, ν ≠ μ → ((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val = (x ν - c ν).val :=
    fun ν hν ↦ by rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
  -- the transports as axial words from the corner
  have hend : pathEnd (Pi.single · 1) c (axialWord o fun ν ↦ ((x ν - c ν).val : ℤ)) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    funext ν
    simp
  have hTx : (layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary A) =
      pathHolonomy (Pi.single · 1) U c
        ((axialWord o fun ν ↦ ((x ν - c ν).val : ℤ)) ++ [(μ, true)]) := by
    rw [pathHolonomy_append, hend, pathHolonomy_singleton]
    rfl
  have hTy : layerTransport o L k Ω U (x + Pi.single μ 1) =
      pathHolonomy (Pi.single · 1) U c
        (axialWord o fun ν ↦ (((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val : ℤ)) := by
    rw [layerTransport, hxy]
  rw [hTx, hTy]
  -- the scale
  have hℓ : layerScale L k Ω x = ((L ^ layer k Ω c : ℕ) : ℝ) := by
    rw [← layerScale_layerCorner hgeom x, layerScale, Nat.cast_pow]
  have hℓ0 : 0 < layerScale L k Ω x := layerScale_pos hL x
  have hsumle : ∀ f : ι → ℕ, (∀ ν, f ν < L ^ layer k Ω c) →
      (((o.map f).sum : ℕ) : ℝ) ≤ Fintype.card ι * layerScale L k Ω x := by
    intro f hf
    have h1 : (o.map f).sum ≤ o.length * L ^ layer k Ω c := by
      have := List.sum_le_length_nsmul (o.map f) (L ^ layer k Ω c) fun a ha ↦ by
        obtain ⟨ν, -, rfl⟩ := List.mem_map.1 ha
        exact (hf ν).le
      simpa using this
    have h2 : o.length ≤ Fintype.card ι := ho.length_le_card
    rw [hℓ]
    calc (((o.map f).sum : ℕ) : ℝ) ≤ ((o.length * L ^ layer k Ω c : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ((Fintype.card ι * L ^ layer k Ω c : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right _ h2
      _ = _ := by rw [Nat.cast_mul]
  have hlen : ∀ f : ι → ℕ, (axialWord o fun ν ↦ (f ν : ℤ)).length = (o.map f).sum := by
    intro f
    rw [length_axialWord]
    simp
  -- the visited points are within `2 d ℓ(x)` of `x`
  set δ : ℝ := (L : ℝ) ^ 2 * κ₀ / layerScale L k Ω x ^ 2 with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hdx : torusDist x c ≤ Fintype.card ι * layerScale L k Ω x := by
    have h := torusDist_pathEnd_le c (axialWord o fun ν ↦ ((x ν - c ν).val : ℤ))
    have hlx : (axialWord o fun ν ↦ ((x ν - c ν).val : ℤ)).length =
        (o.map fun ν ↦ (x ν - c ν).val).sum := hlen _
    rw [hend, hlx] at h
    exact h.trans (hsumle _ hmx)
  have hplaq : ∀ u : List (ι × Bool),
      u.Subperm (axialWord o fun ν ↦ (((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val : ℤ)) →
      ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = pathEnd (Pi.single · 1) c u →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ := by
    intro u hu p hp
    have hdu : torusDist p.site c ≤ Fintype.card ι * layerScale L k Ω x := by
      rw [hp]
      refine (torusDist_pathEnd_le c u).trans ?_
      have h1 : (u.length : ℝ) ≤
          ((axialWord o fun ν ↦ (((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val : ℤ)).length :
            ℝ) := by
        exact_mod_cast hu.length_le
      refine h1.trans ?_
      have hly : (axialWord o fun ν ↦ (((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val : ℤ)).length =
          (o.map fun ν ↦ ((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val).sum := hlen _
      rw [hly]
      exact hsumle _ hmy
    have hd : torusDist x p.site ≤ (2 * Fintype.card ι : ℝ) * layerScale L k Ω x := by
      have t := torusDist_triangle x c p.site
      rw [torusDist_comm c p.site] at t
      linarith
    refine (hU p ⟨x, hx0, ?_⟩).trans ?_
    · rw [torusDist_comm]
      exact hd.trans (mul_le_mul_of_nonneg_right hrP hℓ0.le)
    have hϱ' : 2 * (2 * (Fintype.card ι : ℝ)) * L ≤ ϱ := by
      rw [show 2 * (2 * (Fintype.card ι : ℝ)) * L = 4 * Fintype.card ι * L by ring]
      exact hϱ
    exact div_layerScale_sq_le_of_torusDist_le hgeom.one_le hgeom.nested hsep (by positivity)
      hϱ' hd hκ₀
  refine (norm_pathHolonomy_axialWord_append_sub_le hδ0 ho (ho' μ) c
    (m := fun ν ↦ (x ν - c ν).val) (m' := fun ν ↦ ((x + Pi.single μ 1 : ι → ZMod n) ν - c ν).val)
    hmμ hm hplaq).trans ?_
  calc (((o.map fun ν ↦ (x ν - c ν).val).sum : ℕ) : ℝ) * δ ≤
        (Fintype.card ι * layerScale L k Ω x) * δ :=
        mul_le_mul_of_nonneg_right (hsumle _ hmx) hδ0
    _ = Fintype.card ι * L ^ 2 * κ₀ / layerScale L k Ω x := by
        rw [hδdef]
        field_simp

/-- **The frame of a cell is nearly flat inside the cell**: for a bond `(x, μ)` inside a cell
(`layerCorner (x + e_μ) = layerCorner x`), on a geometry with `L^k < n` separated by `ϱ ≥ 4 d L`,
and a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, the transport from the corner to `x` followed by
the link is within `d L² κ₀ / ℓ(x)` of the transport to `x + e_μ`. The hypothesis on the
background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem norm_layerTransport_mul_sub_layerTransport_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary A}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (x : ι → ZMod n) (μ : ι)
    (hxy : layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x) :
    ‖((layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary A) : A) -
        layerTransport o L k Ω U (x + Pi.single μ 1)‖ ≤
      Fintype.card ι * L ^ 2 * κ₀ / layerScale L k Ω x :=
  norm_layerTransport_mul_sub_layerTransport_le_of_near hgeom hn ho ho' hsep hϱ hκ₀ le_rfl
    (fun p _ ↦ hU p) x μ hxy

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- `sum_norm_sq_le_of_sum_layerTransport_eq_zero` from the plaquettes within `rP ℓ(y)` of a site
`y` of positive layer, `rP ≥ 2 d`. -/
theorem sum_norm_sq_le_of_sum_layerTransport_eq_zero_of_near (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) → 𝔼)
    (hf : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x‖ ^ 2 ≤
      4 * Fintype.card ι * layerScale L k Ω c ^ 2 * ∑ μ, ∑ x,
        (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 else 0) := by
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hℓ0 : 0 < layerScale L k Ω c := layerScale_pos hgeom.one_le c
  set S := ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x‖ ^ 2 with hS
  set D := ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c
    then ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 else 0) with hD
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  set η : ℝ := d * L ^ 2 * κ₀ / layerScale L k Ω c with hη
  -- the field in the frame of the cell
  have h0 := sum_norm_sub_sq_le_cellError hgeom (fun _ _ ↦ (0 : 𝔼)) hc
    (f := fun x ↦ ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x))
    (f' := fun _ ↦ 0) hf (by simp)
  have hz : cellError L k Ω (fun _ _ ↦ (0 : 𝔼)) c (fun _ ↦ (0 : 𝔼)) = 0 := by
    simp [cellError]
  rw [hz, add_zero] at h0
  have h0' : S ≤ d * layerScale L k Ω c ^ 2 * cellError L k Ω (fun _ _ ↦ (0 : 𝔼)) c
      (fun x ↦ ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x)) := by
    refine le_trans (le_of_eq ?_) h0
    rw [hS]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [sub_zero, Unitary.norm_map]
  -- the frame defect on a bond inside the cell
  have hpt : ∀ μ x, layerCorner L k Ω x = c → layerCorner L k Ω (x + Pi.single μ 1) = c →
      ‖(0 : 𝔼) - (((layerTransport o L k Ω U (x + Pi.single μ 1) : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) -
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x))‖ ^ 2 ≤
        2 * ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 +
          2 * (η ^ 2 * ‖f (x + Pi.single μ 1)‖ ^ 2) := by
    intro μ x hx hy
    have hB := norm_layerTransport_mul_sub_layerTransport_le_of_near hgeom hn ho ho' hsep hϱ hκ₀ hrP
      hU x μ
      (hy.trans hx.symm)
    rw [← layerScale_layerCorner hgeom x, hx] at hB
    set Tx := ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
    set Ty := ((layerTransport o L k Ω U (x + Pi.single μ 1) : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼)
    set V := ((U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
    have hTV : ((layerTransport o L k Ω U x * U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) =
        Tx * V := rfl
    rw [hTV] at hB
    have e : (0 : 𝔼) - (Ty (f (x + Pi.single μ 1)) - Tx (f x)) =
        (Tx * V - Ty) (f (x + Pi.single μ 1)) - Tx (V (f (x + Pi.single μ 1)) - f x) := by
      rw [show (Tx * V - Ty) (f (x + Pi.single μ 1)) =
          Tx (V (f (x + Pi.single μ 1))) - Ty (f (x + Pi.single μ 1)) from rfl, map_sub]
      abel
    have h1 : ‖(Tx * V - Ty) (f (x + Pi.single μ 1))‖ ≤ η * ‖f (x + Pi.single μ 1)‖ :=
      ((Tx * V - Ty).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have h2 : ‖Tx (V (f (x + Pi.single μ 1)) - f x)‖ =
        ‖V (f (x + Pi.single μ 1)) - f x‖ := Unitary.norm_map _ _
    rw [e]
    have h3 := norm_sub_le ((Tx * V - Ty) (f (x + Pi.single μ 1)))
      (Tx (V (f (x + Pi.single μ 1)) - f x))
    rw [h2] at h3
    have hη0 : 0 ≤ η := by
      rw [hη]
      exact div_nonneg (mul_nonneg (mul_nonneg hd0 (by positivity)) hκ₀) hℓ0.le
    have hN : ‖(Tx * V - Ty) (f (x + Pi.single μ 1)) - Tx (V (f (x + Pi.single μ 1)) - f x)‖ ≤
        η * ‖f (x + Pi.single μ 1)‖ + ‖V (f (x + Pi.single μ 1)) - f x‖ := by linarith
    have hN0 := norm_nonneg ((Tx * V - Ty) (f (x + Pi.single μ 1)) -
      Tx (V (f (x + Pi.single μ 1)) - f x))
    have hsq := mul_le_mul hN hN hN0
      (add_nonneg (mul_nonneg hη0 (norm_nonneg _)) (norm_nonneg _))
    nlinarith [hsq, sq_nonneg (η * ‖f (x + Pi.single μ 1)‖ - ‖V (f (x + Pi.single μ 1)) - f x‖)]
  -- the sum of the shifted squares is the sum over the cell
  have hshift : ∀ μ : ι, ∑ x, (if layerCorner L k Ω x = c ∧
      layerCorner L k Ω (x + Pi.single μ 1) = c then ‖f (x + Pi.single μ 1)‖ ^ 2 else 0) ≤ S := by
    intro μ
    calc _ ≤ ∑ x, (if layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖f (x + Pi.single μ 1)‖ ^ 2 else 0) := sum_le_sum fun x _ ↦ by
            by_cases h : layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c
            · rw [ite_eq_left h, ite_eq_left h.2]
            · rw [ite_eq_right h]
              split_ifs <;> positivity
      _ = ∑ y, (if layerCorner L k Ω y = c then ‖f y‖ ^ 2 else 0) :=
          sum_comp_add_right (Pi.single μ 1) (fun y ↦
            if layerCorner L k Ω y = c then ‖f y‖ ^ 2 else 0)
      _ = S := by rw [hS, sum_filter]
  have hcell : cellError L k Ω (fun _ _ ↦ (0 : 𝔼)) c
      (fun x ↦ ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x)) ≤
      2 * D + 2 * η ^ 2 * (d * S) := by
    simp only [cellError]
    calc _ ≤ ∑ μ, ∑ x, ((if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c
          then 2 * ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 else 0) +
          2 * η ^ 2 * (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c
            then ‖f (x + Pi.single μ 1)‖ ^ 2 else 0)) :=
          sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ by
            by_cases h : layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c
            · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
              have := hpt μ x h.1 h.2
              linarith
            · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
              simp
      _ = 2 * D + 2 * η ^ 2 * ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
            layerCorner L k Ω (x + Pi.single μ 1) = c then ‖f (x + Pi.single μ 1)‖ ^ 2 else 0) := by
          rw [hD, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
      _ ≤ 2 * D + 2 * η ^ 2 * (d * S) := by
          have hsum : ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
              layerCorner L k Ω (x + Pi.single μ 1) = c then ‖f (x + Pi.single μ 1)‖ ^ 2
                else 0) ≤ d * S := by
            calc _ ≤ ∑ _μ : ι, S := sum_le_sum fun μ _ ↦ hshift μ
              _ = d * S := by rw [sum_const, card_univ, nsmul_eq_mul, hd]
          have : 0 ≤ 2 * η ^ 2 := by positivity
          nlinarith
  have hkey : d * layerScale L k Ω c ^ 2 * (2 * η ^ 2 * (d * S)) =
      2 * d ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 * S := by
    rw [hη]
    field_simp
  have h5 : d * layerScale L k Ω c ^ 2 * (2 * D + 2 * η ^ 2 * (d * S)) ≤
      2 * d * layerScale L k Ω c ^ 2 * D + 1 / 2 * S := by
    have h6 : 2 * d ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 * S ≤ 1 / 2 * S :=
      mul_le_mul_of_nonneg_right hsmall hS0
    nlinarith [hkey]
  have h7 := h0'.trans (mul_le_mul_of_nonneg_left hcell (mul_nonneg hd0 (sq_nonneg _)))
  nlinarith [h7, h5]

/-- **The covariant cell Poincaré inequality**: on a geometry with `L^k < n` separated by
`ϱ ≥ 4 d L`, at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and `2 d⁴ L⁴ κ₀² ≤ 1/2`, a field with
vanishing covariant sum on the cell of `c`, `∑_{cell c} T(x) f(x) = 0`, has
`∑_{cell c} ‖f‖² ≤ 4 d ℓ(c)² ∑_{bonds inside the cell} ‖U(x, μ) f(x + e_μ) - f(x)‖²`. The
hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem sum_norm_sq_le_of_sum_layerTransport_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) → 𝔼)
    (hf : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x‖ ^ 2 ≤
      4 * Fintype.card ι * layerScale L k Ω c ^ 2 * ∑ μ, ∑ x,
        (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 else 0) :=
  sum_norm_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ hκ₀ le_rfl
    (fun p _ ↦ hU p) hsmall hc f hf

/-- `sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero` from the plaquettes within `rP ℓ(y)` of a
site `y` of positive layer, `rP ≥ 2 d`. -/
theorem sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero_of_near
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (v : ι → (ι → ZMod n) → 𝔼)
    (f f' : (ι → ZMod n) → 𝔼)
    (hf : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) = 0)
    (hf' : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f' x) = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x - f' x‖ ^ 2 ≤
      8 * Fintype.card ι * layerScale L k Ω c ^ 2 *
        (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 else 0) +
        ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)‖ ^ 2 else 0)) := by
  have hh : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x - f' x) = 0 := by
    simp only [map_sub, sum_sub_distrib, hf, hf', sub_zero]
  have h := sum_norm_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ hκ₀ hrP hU
    hsmall hc
    (fun x ↦ f x - f' x) hh
  refine h.trans ?_
  have hℓ : 0 ≤ 4 * (Fintype.card ι : ℝ) * layerScale L k Ω c ^ 2 := by
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
    positivity
  have hpt : ∀ μ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
      ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1) - f' (x + Pi.single μ 1)) -
        (f x - f' x)‖ ^ 2 else 0) ≤
      2 * (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 else 0) +
      2 * (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)‖ ^ 2 else 0) := by
    intro μ x
    split_ifs
    · have e : (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1) - f' (x + Pi.single μ 1)) -
          (f x - f' x) = (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)) -
            (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)) := by
        rw [map_sub]
        abel
      rw [e]
      have := norm_sub_le (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x))
        (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x))
      nlinarith [norm_nonneg (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)),
        norm_nonneg (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)),
        norm_nonneg ((v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)) -
          (v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x))),
        sq_nonneg (‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)‖ -
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖)]
    · simp
  have hsum := sum_le_sum fun μ (_ : μ ∈ univ) ↦ sum_le_sum fun x (_ : x ∈ univ) ↦ hpt μ x
  simp only [sum_add_distrib, ← mul_sum] at hsum
  calc 4 * (Fintype.card ι : ℝ) * layerScale L k Ω c ^ 2 * _ ≤
      4 * (Fintype.card ι : ℝ) * layerScale L k Ω c ^ 2 * (2 * _ + 2 * _) :=
        mul_le_mul_of_nonneg_left hsum hℓ
    _ = _ := by ring

/-- **The covariant cell Poincaré inequality for two fields against a `1`-form**: under the
hypotheses of `sum_norm_sq_le_of_sum_layerTransport_eq_zero`, two fields with vanishing covariant
sums on the cell of `c` satisfy
`∑_{cell c} ‖f - f'‖² ≤ 8 d ℓ(c)² (E_c(f) + E_c(f'))`, `E_c(f)` the sum over the bonds inside the
cell of `‖v(x, μ) - (U(x, μ) f(x + e_μ) - f(x))‖²`. The hypothesis on the background has the
compiled non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (v : ι → (ι → ZMod n) → 𝔼)
    (f f' : (ι → ZMod n) → 𝔼)
    (hf : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) = 0)
    (hf' : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f' x) = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x - f' x‖ ^ 2 ≤
      8 * Fintype.card ι * layerScale L k Ω c ^ 2 *
        (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 else 0) +
        ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f' (x + Pi.single μ 1)) - f' x)‖ ^ 2 else 0)) :=
  sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ hκ₀ le_rfl
    (fun p _ ↦ hU p) hsmall hc v f f' hf hf'

/-- `sum_div_norm_sq_le_of_sum_layerTransport_eq_zero` from the plaquettes within `rP ℓ(y)` of a
site `y` of positive layer, `rP ≥ 2 d`. -/
theorem sum_div_norm_sq_le_of_sum_layerTransport_eq_zero_of_near
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (f : (ι → ZMod n) → 𝔼)
    (hf : ∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) = 0) :
    ∑ x, (layerScale L k Ω x ^ 4)⁻¹ * ‖f x‖ ^ 2 ≤
      4 * Fintype.card ι * ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hcorner : ∀ x, layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block
  set C := univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c) with hC
  -- the flat form of the covariant differences, for the cell errors
  set Af : ι → (ι → ZMod n) → 𝔼 := fun μ x ↦ (f (x + Pi.single μ 1) - f x) -
    ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x) with hAf
  have hAf' : ∀ μ x, ‖Af μ x - (f (x + Pi.single μ 1) - f x)‖ =
      ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ := fun μ x ↦ by
    rw [hAf, sub_sub_cancel_left, norm_neg]
  have hcellD : ∀ c, cellError L k Ω Af c f = ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
      layerCorner L k Ω (x + Pi.single μ 1) = c then
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 else 0) := fun c ↦ by
    simp only [cellError, hAf']
  have hglue := sum_ite_div_cellError_le hgeom Af f (fun _ ↦ True) (fun _ _ ↦ True)
    fun _ _ _ _ _ _ _ ↦ trivial
  simp only [ite_true, hAf'] at hglue
  calc ∑ x, (layerScale L k Ω x ^ 4)⁻¹ * ‖f x‖ ^ 2
      = ∑ c ∈ C, ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          (layerScale L k Ω x ^ 4)⁻¹ * ‖f x‖ ^ 2 := by
        rw [sum_fiberwise_of_maps_to (s := univ) (t := C) (g := layerCorner L k Ω)
          (fun y _ ↦ mem_filter.2 ⟨mem_univ _, hcorner y⟩)]
    _ = ∑ c ∈ C, (layerScale L k Ω c ^ 4)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x‖ ^ 2 := by
        refine sum_congr rfl fun c _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [← layerScale_layerCorner hgeom x, (mem_filter.1 hx).2]
    _ ≤ ∑ c ∈ C, (layerScale L k Ω c ^ 4)⁻¹ * (4 * Fintype.card ι * layerScale L k Ω c ^ 2 *
          cellError L k Ω Af c f) := by
        refine sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left ?_ (by
          have := layerScale_pos (k := k) (Ω := Ω) hL c
          positivity)
        rw [hcellD]
        exact sum_norm_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ hκ₀ hrP
          hU hsmall (mem_filter.1 hc).2 f (hf c (mem_filter.1 hc).2)
    _ = 4 * Fintype.card ι * ∑ c ∈ C, (layerScale L k Ω c ^ 2)⁻¹ * cellError L k Ω Af c f := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        have := layerScale_pos (k := k) (Ω := Ω) hL c
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hglue) (by positivity)
        rfl

/-- **The Poincaré inequality on `N(Q'(U))`**: under the hypotheses of
`sum_norm_sq_le_of_sum_layerTransport_eq_zero`, a field with vanishing covariant sums on every cell
has `∑_x ℓ(x)⁻⁴ ‖f(x)‖² ≤ 4 d ∑_{μ, x} ℓ(x)⁻² ‖U(x, μ) f(x + e_μ) - f(x)‖²`: the hypothesis `hpoinc`
of `Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak` with `c_N = 4 d`. The hypothesis on
the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem sum_div_norm_sq_le_of_sum_layerTransport_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hn : L ^ k < n) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (f : (ι → ZMod n) → 𝔼)
    (hf : ∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f x) = 0) :
    ∑ x, (layerScale L k Ω x ^ 4)⁻¹ * ‖f x‖ ^ 2 ≤
      4 * Fintype.card ι * ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x‖ ^ 2 :=
  sum_div_norm_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ hκ₀ le_rfl
    (fun p _ ↦ hU p) hsmall f hf

end Multiscale

end LatticeGauge
