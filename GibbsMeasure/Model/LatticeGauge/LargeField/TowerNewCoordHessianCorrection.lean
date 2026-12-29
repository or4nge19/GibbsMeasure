/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJetLayer
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBond
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineEnergyCompare

/-!
# The correction `Ξ` of the second variation by the second jets of the rows

T. Bałaban, CMP 99 (1985), 389, (3.134)–(3.137) (the operator `Δ^{(2)}` and its local bound, as
CMP 102 (1985), 277, (133) uses it), read at the carrier's real coordinate `towerNewCoord`. For a
multiplier `φm` on the bonds of the levels of a multiscale geometry and a basis `b` of
`selfAdjoint A`, `Ξ p q = ∑_c ∑_i φm c i (b.repr (D²Q_c(0)[e_p, e_q]))_i`, `Q_c` the real row of
the bond `c` and `e_p` the single link field of colour `b p.2`. Under the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`:

* `exists_norm_euclideanField_towerNewCoordHessian_mulVec_le`: for every multiplier with
  `‖φm c i‖ ≤ B_φ s_c^d / s_c^4`, `s_c = L^{j(c)}`,
  `‖(Ξ v)(x)‖ ≤ C_Ξ B_φ ℓ(x)⁻² · sup_{dist(x', x) ≤ 2(d + 1) L ℓ(x)} ‖v(x')‖` (a reduction of
  (3.137) to the bound of the multiplier);
* `exists_isHermitian_towerNewCoordHessian`: `Ξ` is Hermitian for a real multiplier.

The steps: the second jet at a bond of the levels
(`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond`, from
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer`); the bonds of the levels that read a
link (`blockCorner_eq_or_of_towerIndex_mem`, `layer_le_of_isLevelBond_of_towerIndex_mem`), their
sum with `s_c⁻²` (`sum_inv_pow_sq_le_of_blockCorner`) and their reach
(`dist_le_of_isLevelBond_of_towerIndex_mem`); one row and one colour
(`norm_sum_repr_rowHessian_single_mul_le`, from `norm_sum_repr_apply_single_mul_le`,
`norm_sum_smul_single_apply_le`, `blockPairSum_norm_single_le`); the assembly for any symmetric
family of row Hessians with the row bound (`norm_euclideanField_rowHessian_mulVec_le_of_rows`,
`isHermitian_rowHessianMatrix_of_symm`). `towerNewCoordHessian_mulVec_witness`: joint witness of
the hypotheses of both theorems.

The scope is `N ≥ ν₁`, as for the second jet.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The second jet of a real row at a bond of the levels**: for `2 ≤ L` there are `α₀ > 0`,
`C ≥ 0` and `ν₁`, depending on `d`, `L` and the algebra, such that for every torus base `N ≥ ν₁`,
depth `K`, multiscale geometry `(k, Ω)` with nested domains separated at `ϱ ≥ (d + 2) L`, field `W`
with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on every plaquette, `0 ≤ α ≤ α₀`, and bond `(j, y, μ)` of the
level `j ≤ K` (`IsLevelBond`): the real row `Y ↦ towerNewCoord … W (K - j) Y ⟨towerIndex … y, μ⟩`
is analytic at `0`, and its second derivative there is bounded by `C s^{2-d}`, `s = L^j`, times the
sup of the first argument on the links of the two blocks of the bond and the sum of the norms of
the second over them. Proof: on the plaquettes within `(d + 1) s` of the corner `y` the layer bound
gives `L² α s⁻²` (`norm_plaquetteHolonomy_sub_one_le_of_isLevelBond`), which is the layer
hypothesis of `exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer` in the geometry of depth
`j` with every domain the whole torus (`layer_const_univ`), at the level `K - j` and `L² α`; the
`α₀` here is that theorem's divided by `L²`. -/
theorem exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → (Fintype.card ι + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
        {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
      AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) 0 ∧
      ∀ u δ : FineField ι A L N K,
        ‖fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
            towerNewCoord contourFamily W (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩)) 0 u δ‖ ≤
          C * ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
            ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              if towerIndex L N K (K - j) l.site ∈
                  ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                    Finset _) ∧
                towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                  ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                    Finset _) then u l else 0‖ *
            blockPairSum (towerIndex L N K (K - j)) (fun b ↦ ‖δ b‖)
              ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨α₀, hα₀, C, hC, ν₁, H⟩ :=
    exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  refine ⟨α₀ / (L : ℝ) ^ 2, div_pos hα₀ (by positivity), C, hC, ν₁,
    fun N K _ hN k Ω ϱ hΩ hϱ hsep W α hα hαα hU j hjK S y μ hb ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ α₀ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hcs : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j) (by rw [hKj]; exact hb.1)
  have hpl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist (towerCorner L N K (K - j) (towerIndex L N K (K - j) y)) p.site ≤
        (Fintype.card ι + 1) * (L : ℝ) ^ (K - (K - j)) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        (L : ℝ) ^ 2 * α / layerScale L j
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 := by
    intro p hp
    rw [hcs, hKj, torusDist_comm] at hp
    have h := norm_plaquetteHolonomy_sub_one_le_of_isLevelBond hΩ hsep (by omega)
      (R := (Fintype.card ι : ℝ) + 1) (by positivity) ((le_of_eq (by ring)).trans hϱ) hα hU hb
      p hp
    rw [layerScale, layer_const_univ]
    exact h
  have key := H N K hN j (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K))))
    (fun _ _ _ ↦ subset_rfl) (2 * (Fintype.card ι + 1) * L) le_rfl
    (fun _ _ _ x hx ↦ absurd (Finset.mem_univ x) hx) W ((L : ℝ) ^ 2 * α) (by positivity) hLα
    (K - j) (Nat.sub_le K j) ⟨towerIndex L N K (K - j) y, μ⟩
    (towerCorner L N K (K - j) (towerIndex L N K (K - j) y)) (Or.inl rfl)
    (le_of_eq (by rw [layer_const_univ, hKj])) hpl
  rw [hKj] at key
  exact key

/-- **A fine site read by a link of a level lies in one of its two blocks**: if `y` is the corner
of a block of side `L^j` (`j ≤ K`) and the coarse index of `x` at the level `K - j` is that of `y`
or of its neighbour in the direction `μ`, then the block corner of `x` is `y` or `y + L^j e_μ`
(`blockCorner_eq_towerCorner_towerIndex`, `towerCorner_add_nsmul_single`). -/
theorem blockCorner_eq_or_of_towerIndex_mem {L N K : ℕ} [NeZero L] [NeZero N] {j : ℕ}
    (hjK : j ≤ K) {y : ι → ZMod (towerSize L N K)} (hy : blockCorner L j y = y) (μ : ι)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K (K - j) x ∈ ({towerIndex L N K (K - j) y,
      towerIndex L N K (K - j) y + Pi.single μ 1} : Finset _)) :
    blockCorner L j x = y ∨
      blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K)) := by
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hb : blockCorner L j x = towerCorner L N K (K - j) (towerIndex L N K (K - j) x) := by
    have := blockCorner_eq_towerCorner_towerIndex (L := L) (N := N) (Nat.sub_le K j) x
    rwa [hKj] at this
  have hcs : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j) (by rw [hKj]; exact hy)
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h
  · left
    rw [hb, h, hcs]
  · right
    have e := towerCorner_add_nsmul_single (L := L) (N := N) (K := K) (Nat.sub_le K j)
      (towerIndex L N K (K - j) y) μ 1
    rw [one_nsmul, one_mul, hKj, hcs] at e
    rw [hb, h, e]

/-- **A site of the two blocks of a bond of level `j` has layer at most `j`**: the two block
clauses of `IsLevelBond`, through `blockCorner_eq_or_of_towerIndex_mem`. -/
theorem layer_le_of_isLevelBond_of_towerIndex_mem {L N K : ℕ} [NeZero L] [NeZero N] {k j : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) (hjK : j ≤ K)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K (K - j) x ∈ ({towerIndex L N K (K - j) y,
      towerIndex L N K (K - j) y + Pi.single μ 1} : Finset _)) :
    layer k Ω x ≤ j :=
  (blockCorner_eq_or_of_towerIndex_mem hjK hb.1 μ hx).elim (hb.2.1 x) (hb.2.2.1 x)

/-- **The bonds of the levels at a site, summed with `s⁻²`**: for `2 ≤ L` and a finite set `F` of
bonds of the levels of a geometry `(k, Ω)` such that each `c ∈ F` has level `j(c)` at least the
layer of the site `x` and the block of side `L^{j(c)}` of `x` is one of the two blocks of `c`,
`∑_{c ∈ F} (L^{j(c)})⁻² ≤ 2d / (1 - L⁻²) · ℓ(x)⁻²`. A level contributes at most `2d` bonds (a
bond of level `j` is fixed by its direction and by which of its two blocks is the block of `x`),
and `∑_{j ≥ j(x)} L^{-2j} ≤ L^{-2j(x)} / (1 - L⁻²)` (`geom_sum_Ico_le_of_lt_one`). -/
theorem sum_inv_pow_sq_le_of_blockCorner {n L k : ℕ} (hL : 2 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)}
    {S : Finset (ι → ZMod n)} (x : ι → ZMod n) (F : Finset (LevelBond S L k Ω))
    (hF : ∀ c ∈ F, layer k Ω x ≤ (c.1.1.1 : ℕ) ∧ (blockCorner L (c.1.1.1 : ℕ) x = c.1.1.2 ∨
      blockCorner L (c.1.1.1 : ℕ) x =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))) :
    ∑ c ∈ F, (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ^ 2 ≤
      2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L k Ω x)⁻¹) ^ 2 := by
  classical
  have hmaps : ∀ c ∈ F, (c.1.1.1 : ℕ) ∈ Finset.Ico (layer k Ω x) (k + 1) := fun c hc ↦
    Finset.mem_Ico.2 ⟨(hF c hc).1, c.1.1.1.2⟩
  have hcard : ∀ j, (F.filter (fun c ↦ (c.1.1.1 : ℕ) = j)).card ≤ 2 * Fintype.card ι := by
    intro j
    let ψ : LevelBond S L k Ω → ι × (ι → ZMod n) := fun c ↦ (c.1.2, c.1.1.2)
    have hinj : Set.InjOn ψ (F.filter (fun c ↦ (c.1.1.1 : ℕ) = j)) := by
      intro c hc c' hc' h
      have h1 := (Finset.mem_filter.1 hc).2
      have h1' := (Finset.mem_filter.1 hc').2
      simp only [ψ, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext (h1.trans h1'.symm)) h.2) h.1)
    have hsub : (F.filter (fun c ↦ (c.1.1.1 : ℕ) = j)).image ψ ⊆
        (Finset.univ : Finset ι).biUnion (fun μ ↦ ({(μ, blockCorner L j x),
          (μ, blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n))} : Finset _)) := by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hcF, hcj⟩ := Finset.mem_filter.1 hc
      refine Finset.mem_biUnion.2 ⟨c.1.2, Finset.mem_univ _, ?_⟩
      rcases (hF c hcF).2 with h | h
      · rw [hcj] at h
        refine Finset.mem_insert.2 (Or.inl ?_)
        simp only [ψ, h]
      · rw [hcj] at h
        refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 ?_))
        simp only [ψ, h, add_sub_cancel_right]
    calc (F.filter (fun c ↦ (c.1.1.1 : ℕ) = j)).card
        = ((F.filter (fun c ↦ (c.1.1.1 : ℕ) = j)).image ψ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset ι).biUnion (fun μ ↦ ({(μ, blockCorner L j x),
          (μ, blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n))} : Finset _))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ μ : ι, ({(μ, blockCorner L j x),
          (μ, blockCorner L j x - (L ^ j) • (Pi.single μ 1 : ι → ZMod n))} : Finset _).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _μ : ι, 2 := Finset.sum_le_sum fun μ _ ↦ Finset.card_le_two
      _ = 2 * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hq0 : (0 : ℝ) ≤ ((L : ℝ)⁻¹) ^ 2 := by positivity
  have hq1 : ((L : ℝ)⁻¹) ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hL1) (by norm_num)
  have hpow : ∀ j : ℕ, (((L : ℝ) ^ j)⁻¹) ^ 2 = (((L : ℝ)⁻¹) ^ 2) ^ j := fun j ↦ by
    rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun j : ℕ ↦ (((L : ℝ) ^ j)⁻¹) ^ 2)]
  calc ∑ j ∈ Finset.Ico (layer k Ω x) (k + 1),
        ∑ _c ∈ F with (_c.1.1.1 : ℕ) = j, (((L : ℝ) ^ j)⁻¹) ^ 2
      ≤ ∑ j ∈ Finset.Ico (layer k Ω x) (k + 1), (2 * Fintype.card ι : ℝ) * (((L : ℝ)⁻¹) ^ 2) ^ j :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul, hpow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)
    _ = 2 * Fintype.card ι * ∑ j ∈ Finset.Ico (layer k Ω x) (k + 1), (((L : ℝ)⁻¹) ^ 2) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Fintype.card ι * ((((L : ℝ)⁻¹) ^ 2) ^ layer k Ω x / (1 - ((L : ℝ)⁻¹) ^ 2)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 hq1) (by positivity)
    _ = 2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L k Ω x)⁻¹) ^ 2 := by
        unfold layerScale
        rw [hpow]
        ring

/-- **The reach of a bond of the levels**: in a geometry with nested domains separated at
`ϱ ≥ 2(d + 2) L`, two fine sites `x`, `z` of the two blocks of a bond of level `j ≤ K` are within
`2(d + 1) L ℓ(x)` of each other. Each is within `(d + 1) L^j - d` of the corner `y` of the bond
(`torusDist_le_of_towerIndex_eq_or`); the end of the bond of layer `j` is within `L^j` of `y`, so
`x` is within `(d + 2) L^j` of a site of layer `j`, whence `j - 1 ≤ j(x)` (`local_layers_radius`
at `r₀ = d + 2`) and `L^j ≤ L ℓ(x)`. -/
theorem dist_le_of_isLevelBond_of_towerIndex_mem {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ)
    {S : Finset (ι → ZMod (towerSize L N K))} {j : ℕ} {y : ι → ZMod (towerSize L N K)} {μ : ι}
    (hb : IsLevelBond S L k Ω j y μ) (hjK : j ≤ K) {x z : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K (K - j) x ∈ ({towerIndex L N K (K - j) y,
      towerIndex L N K (K - j) y + Pi.single μ 1} : Finset _))
    (hz : towerIndex L N K (K - j) z ∈ ({towerIndex L N K (K - j) y,
      towerIndex L N K (K - j) y + Pi.single μ 1} : Finset _)) :
    ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z x : ℝ) ≤
      2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hz
  have hdx := torusDist_le_of_towerIndex_eq_or (Nat.sub_le K j)
    (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) rfl hx
  have hdz := torusDist_le_of_towerIndex_eq_or (Nat.sub_le K j)
    (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) rfl hz
  rw [hKj] at hdx hdz
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- the end of the bond of layer `j`
  obtain ⟨w, hw, hwy⟩ : ∃ w, layer k Ω w = j ∧ torusDist w y ≤ (L : ℝ) ^ j := by
    rcases hb.2.2.2.1 with h | h
    · exact ⟨y, h, by rw [torusDist_self]; positivity⟩
    · refine ⟨_, h, ?_⟩
      have h2 := Abelian.torusDist_add_nsmul_single_le y (L ^ j) μ
      rw [Nat.cast_pow] at h2
      exact h2
  have hwx : torusDist w x ≤ ((Fintype.card ι : ℝ) + 2) * (L : ℝ) ^ layer k Ω w := by
    rw [hw]
    have h3 := torusDist_triangle w y x
    rw [torusDist_comm y x] at h3
    nlinarith
  have hlay := (local_layers_radius (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) hΩ hsep
    (r₀ := (Fintype.card ι : ℝ) + 2) (by positivity) hϱ hwx).1
  rw [hw] at hlay
  have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω x := by
    unfold layerScale
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have h4 := torusDist_triangle z y x
  rw [torusDist_comm y x] at h4
  calc ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z x : ℝ) = torusDist z x :=
        (torusDist_eq_dist z x).symm
    _ ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x := by
        nlinarith [mul_le_mul_of_nonneg_left hℓ
          (show (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) by positivity)]

/-- **A colour coordinate of a real-linear map tested against a complex vector**: for `T`
real-linear from link fields to `selfAdjoint A`, a basis `b` with `|b.repr w i| ≤ c_b ‖w‖` and a
complex vector `v` on links and colours,
`‖∑_q (b.repr (T e_q))_i v_q‖ ≤ c_b (‖T (∑_q Re v_q • e_q)‖ + ‖T (∑_q Im v_q • e_q)‖)`, `e_q` the
single link field of colour `b q.2` at the link of `q`: split `v` into its real and imaginary
parts. -/
theorem norm_sum_repr_apply_single_mul_le {X κ : Type*} [Fintype X] [DecidableEq X] [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {cb : ℝ}
    (hcb : ∀ (w : selfAdjoint A) (i : κ), |b.repr w i| ≤ cb * ‖w‖)
    (T : (LatticeLink X ι → selfAdjoint A) →L[ℝ] selfAdjoint A) (i : κ) (v : (X × ι) × κ → ℂ) :
    ‖∑ q, ((b.repr (T (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i : ℝ) : ℂ) * v q‖ ≤
      cb * (‖T (∑ q, (v q).re • Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))‖ +
        ‖T (∑ q, (v q).im • Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))‖) := by
  have hre : ∀ w : (X × ι) × κ → ℝ,
      b.repr (T (∑ q, w q • Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i =
        ∑ q, w q * b.repr (T (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i := by
    intro w
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hsplit : ∑ q, ((b.repr (T (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i : ℝ) :
      ℂ) * v q =
      ((∑ q, (v q).re * b.repr (T (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i :
        ℝ) : ℂ) +
      ((∑ q, (v q).im * b.repr (T (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i :
        ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (v q)]
    ring
  rw [hsplit, ← hre, ← hre]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_add]
  exact add_le_add (hcb _ i) (hcb _ i)

/-- **A field assembled from colour coordinates, at one link**: if `|w_q| ≤ ‖v_q‖` for every `q`,
the field `∑_q w_q • e_q` has at the link `l` norm at most `(∑_κ ‖b κ‖) ‖v(l)‖`, `v(l)` the colour
vector of `v` at `l` (`euclideanField`). -/
theorem norm_sum_smul_single_apply_le {X κ : Type*} [Fintype X] [DecidableEq X] [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (w : (X × ι) × κ → ℝ) (v : (X × ι) × κ → ℂ)
    (hw : ∀ q, |w q| ≤ ‖v q‖) (l : LatticeLink X ι) :
    ‖(∑ q, w q • (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2) :
      LatticeLink X ι → selfAdjoint A)) l‖ ≤
      (∑ κ', ‖(b κ' : selfAdjoint A)‖) * ‖euclideanField v (l.site, l.dir)‖ := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (l.site, l.dir)]
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun κ' _ ↦ ?_
    change ‖w ((l.site, l.dir), κ') •
      (Pi.single l (b κ') : LatticeLink X ι → selfAdjoint A) l‖ ≤ _
    rw [Pi.single_eq_same, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((hw _).trans (norm_le_norm_euclideanField v (l.site, l.dir) κ')) (norm_nonneg _)
  · intro s _ hs
    refine Finset.sum_eq_zero fun κ' _ ↦ ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro h
    exact hs (by rw [h])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The block pair sum of a single link field**: at a coarse link `c`, the sum of the norms of
the single link field `e` at `l₀` over the links of the two blocks of `c` is at most `‖e‖` if the
base of `l₀` lies in one of the two blocks, and `0` otherwise. -/
theorem blockPairSum_norm_single_le {m n : ℕ} [NeZero m]
    (π : (ι → ZMod m) → ι → ZMod n) (l₀ : LatticeLink (ι → ZMod m) ι) (e : selfAdjoint A)
    (c : LatticeLink (ι → ZMod n) ι) :
    blockPairSum π (fun l ↦ ‖(Pi.single l₀ e : LatticeLink (ι → ZMod m) ι → selfAdjoint A) l‖) c ≤
      if π l₀.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) then ‖e‖ else 0 := by
  rw [blockPairSum_apply]
  by_cases hl : l₀ ∈ Finset.univ.filter (fun b : LatticeLink (ι → ZMod m) ι ↦
      π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod n)) ∧
        π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
  · rw [Finset.sum_eq_single_of_mem l₀ hl fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, norm_zero],
      Pi.single_eq_same, ite_eq_left (Finset.mem_filter.1 hl).2.1]
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      rw [Pi.single_eq_of_ne (fun (h : b = l₀) ↦ hl (h ▸ hb)), norm_zero]]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl

/-- **One row, one colour, one link**: let `T` be a symmetric real-bilinear map on fine link
fields with the row bound `‖T u δ‖ ≤ C_r ‖u|_{pair(c')}‖ · ∑_{pair(c')} ‖δ‖` of a coarse link `c'`
(the form of `exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond`), and let
`‖v(l)‖ ≤ M_v` on the links based in the two blocks of `c'` whenever the base of the link `x` lies
there. Then `‖∑_q (b.repr (T e_{x, κ'} e_q))_i v_q‖ ≤ c_b · 2 C_r (∑_κ ‖b κ‖) M_v ‖b κ'‖` if the
base of `x` lies in the two blocks of `c'`, and `0` otherwise: the symmetry puts the single link in
the slot of the block pair sum (`norm_sum_repr_apply_single_mul_le`,
`norm_sum_smul_single_apply_le`, `blockPairSum_norm_single_le`). -/
theorem norm_sum_repr_rowHessian_single_mul_le {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {cb : ℝ} (hcb0 : 0 ≤ cb)
    (hcb : ∀ (w : selfAdjoint A) (i : κ), |b.repr w i| ≤ cb * ‖w‖) {m n : ℕ} [NeZero m]
    (π : (ι → ZMod m) → ι → ZMod n) (c' : LatticeLink (ι → ZMod n) ι)
    (T : (LatticeLink (ι → ZMod m) ι → selfAdjoint A) →L[ℝ]
      (LatticeLink (ι → ZMod m) ι → selfAdjoint A) →L[ℝ] selfAdjoint A)
    (hsymm : ∀ u δ, T u δ = T δ u) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hrow : ∀ u δ, ‖T u δ‖ ≤ Cr *
      ‖fun l : LatticeLink (ι → ZMod m) ι ↦
        if π l.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          π (l.site + Pi.single l.dir 1) ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
        then u l else 0‖ * blockPairSum π (fun l ↦ ‖δ l‖) c')
    (v : ((ι → ZMod m) × ι) × κ → ℂ) (x : (ι → ZMod m) × ι) {Mv : ℝ} (hM0 : 0 ≤ Mv)
    (hball : π x.1 ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      ∀ l : LatticeLink (ι → ZMod m) ι,
        π l.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        ‖euclideanField v (l.site, l.dir)‖ ≤ Mv)
    (κ' i : κ) :
    ‖∑ q, ((b.repr (T (Pi.single (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod m) ι) (b κ'))
        (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod m) ι) (b q.2))) i : ℝ) : ℂ) * v q‖ ≤
      cb * (2 * (Cr * ((∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv) *
        (if π x.1 ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then
          ‖(b κ' : selfAdjoint A)‖ else 0))) := by
  have hnb0 : 0 ≤ ∑ κ'', ‖(b κ'' : selfAdjoint A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbps0 : 0 ≤ blockPairSum π (fun l ↦ ‖(Pi.single (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod m) ι)
      (b κ') : LatticeLink (ι → ZMod m) ι → selfAdjoint A) l‖) c' :=
    blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) c'
  have hbps := blockPairSum_norm_single_le π (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod m) ι) (b κ') c'
  have hV : ∀ w : ((ι → ZMod m) × ι) × κ → ℝ, (∀ q, |w q| ≤ ‖v q‖) →
      ‖T (Pi.single (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod m) ι) (b κ'))
        (∑ q, w q • Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod m) ι) (b q.2))‖ ≤
      Cr * ((∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv) *
        (if π x.1 ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then
          ‖(b κ' : selfAdjoint A)‖ else 0) := by
    intro w hw
    rw [hsymm]
    refine (hrow _ _).trans ?_
    by_cases hx : π x.1 ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
    · have hbps' := hbps.trans_eq (ite_eq_left hx)
      have hVc : ‖fun l : LatticeLink (ι → ZMod m) ι ↦
          if π l.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
            π (l.site + Pi.single l.dir 1) ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
          then (∑ q, w q • (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod m) ι) (b q.2) :
            LatticeLink (ι → ZMod m) ι → selfAdjoint A)) l
          else 0‖ ≤ (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hnb0 hM0)).2 fun l ↦ ?_
        by_cases hl : π l.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
            π (l.site + Pi.single l.dir 1) ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
        · rw [ite_eq_left hl]
          exact (norm_sum_smul_single_apply_le b w v hw l).trans
            (mul_le_mul_of_nonneg_left (hball hx l hl.1) hnb0)
        · rw [ite_eq_right hl, norm_zero]
          exact mul_nonneg hnb0 hM0
      rw [ite_eq_left hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hVc hCr) hbps' hbps0
        (mul_nonneg hCr (mul_nonneg hnb0 hM0))
    · have hbps' := hbps.trans_eq (ite_eq_right hx)
      have h0 : blockPairSum π (fun l ↦ ‖(Pi.single (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod m) ι)
          (b κ') : LatticeLink (ι → ZMod m) ι → selfAdjoint A) l‖) c' = 0 :=
        le_antisymm hbps' hbps0
      rw [ite_eq_right hx, h0, mul_zero, mul_zero]
  refine (norm_sum_repr_apply_single_mul_le b hcb _ i v).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hcb0
  rw [two_mul]
  exact add_le_add (hV _ fun q ↦ Complex.abs_re_le_norm (v q))
    (hV _ fun q ↦ Complex.abs_im_le_norm (v q))

open scoped _root_.Matrix in
/-- **One output colour of a multiplier sum of row Hessians**: under the hypotheses of
`norm_euclideanField_rowHessian_mulVec_le_of_rows` except `2 ≤ L`, and `‖v(z)‖ ≤ M_v` on the links
`z` based within `2(d + 1) L ℓ(x)` of the base of `x`, the entry of colour `κ'` of `Ξ v` at `x` is
at most `|κ| · 2 c_b C (∑_κ ‖b κ‖) M_v ‖b κ'‖ B_φ` times the sum of `s_c⁻²` over the bonds `c` whose
two blocks contain the base of `x`. Only those bonds contribute
(`norm_sum_repr_rowHessian_single_mul_le`), the sites of their blocks are within `2(d + 1) L ℓ(x)`
of `x` (`dist_le_of_isLevelBond_of_towerIndex_mem`), and `s_c^{2-d} · s_c^d / s_c^4 = s_c⁻²`. -/
theorem norm_rowHessian_mulVec_apply_le_of_rows {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {cb : ℝ} (hcb0 : 0 ≤ cb)
    (hcb : ∀ (w : selfAdjoint A) (i : κ), |b.repr w i| ≤ cb * ‖w‖) {L N K k : ℕ} [NeZero L]
    [NeZero N] (hkK : k ≤ K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (D : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω →
      FineField ι A L N K →L[ℝ] FineField ι A L N K →L[ℝ] selfAdjoint A)
    (hsymm : ∀ c u δ, D c u δ = D c δ u) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ c u δ, ‖D c u δ‖ ≤ C * ((((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ))⁻¹ *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) *
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K (K - (c.1.1.1 : ℕ)) l.site ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _) ∧
          towerIndex L N K (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)
        then u l else 0‖ *
      blockPairSum (towerIndex L N K (K - (c.1.1.1 : ℕ))) (fun l ↦ ‖δ l‖)
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
    (φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ)
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ)
    (hφ : ∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4))
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι)
    {Mv : ℝ} (hM0 : 0 ≤ Mv)
    (hMle : ∀ z : (ι → ZMod (towerSize L N K)) × ι,
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z.1 x.1 : ℝ) ≤
          2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1 →
      ‖euclideanField v z‖ ≤ Mv)
    (κ' : κ) :
    ‖(Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ∑ c, ∑ i : κ, φm c i * ((b.repr (D c (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2))
        (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i : ℝ) : ℂ)) *ᵥ v) (x, κ')‖ ≤
      Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv *
        ‖(b κ' : selfAdjoint A)‖ * Bφ) *
        ∑ c ∈ (Finset.univ : Finset (LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K)))
          L k Ω)).filter (fun c ↦ towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)),
          (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ^ 2 := by
  have hnb0 : 0 ≤ ∑ κ'', ‖(b κ'' : selfAdjoint A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hjK : ∀ c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      (c.1.1.1 : ℕ) ≤ K := fun c ↦ (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hX : ∀ j : ℕ, ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
      (((L : ℝ) ^ Fintype.card ι) ^ j / ((L : ℝ) ^ j) ^ 4) = (((L : ℝ) ^ j)⁻¹) ^ 2 := by
    intro j
    have h1 : ((L : ℝ) ^ j) ≠ 0 := by positivity
    have h2 : (((L : ℝ) ^ Fintype.card ι) ^ j) ≠ 0 := by positivity
    field_simp
  have e : (Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ∑ c, ∑ i : κ, φm c i * ((b.repr (D c (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2))
        (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i : ℝ) : ℂ)) *ᵥ v) (x, κ') =
      ∑ c, ∑ i : κ, φm c i * ∑ q, ((b.repr (D c
        (Pi.single (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b κ'))
        (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b q.2))) i :
          ℝ) : ℂ) * v q := by
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm)
  rw [e, Finset.sum_filter, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  have hinner := norm_sum_repr_rowHessian_single_mul_le b hcb0 hcb
    (towerIndex L N K (K - (c.1.1.1 : ℕ)))
    (⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ :
      LatticeLink (ι → ZMod (towerSize L N (K - (c.1.1.1 : ℕ)))) ι)
    (D c) (hsymm c) (mul_nonneg hC (by positivity)) (hrow c) v x hM0
    (fun hx l hl ↦ hMle (l.site, l.dir)
      (dist_le_of_isLevelBond_of_towerIndex_mem hΩ hsep hϱ c.2 (hjK c) hx hl)) κ'
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖φm c i * ∑ q, ((b.repr (D c
        (Pi.single (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b κ'))
        (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b q.2))) i :
          ℝ) : ℂ) * v q‖
      ≤ ∑ _i : κ, Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) *
        (cb * (2 * (C * ((((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ))⁻¹ *
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) * ((∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv) *
          (if towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)
          then ‖(b κ' : selfAdjoint A)‖ else 0)))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hφ c i) (hinner i) (norm_nonneg _)
          (mul_nonneg hBφ (by positivity))
    _ ≤ Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv *
          ‖(b κ' : selfAdjoint A)‖ * Bφ) *
        (if towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)
          then (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ^ 2 else 0) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        split_ifs
        · rw [← hX (c.1.1.1 : ℕ)]
          exact le_of_eq (by ring)
        · exact le_of_eq (by ring)

open scoped _root_.Matrix in
/-- **The local bound of a multiplier sum of row Hessians**: let `D c` be symmetric real-bilinear
maps indexed by the bonds of the levels of a geometry with nested domains separated at
`ϱ ≥ 2(d + 2) L`, `2 ≤ L`, `k ≤ K`, each with the row bound of
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond` at the constant `C`, and let
`‖φm c i‖ ≤ B_φ s_c^d / s_c^4`, `s_c = L^{j(c)}`. Then the matrix
`Ξ p q = ∑_c ∑_i φm c i (b.repr (D c e_p e_q))_i` satisfies
`‖(Ξ v)(x)‖ ≤ |κ| · 2 c_b C (∑_κ ‖b κ‖)² · 2d / (1 - L⁻²) · B_φ ℓ(x)⁻² · M`, `M` the sup of
`‖v(x')‖` over `dist(x', x) ≤ 2(d + 1) L ℓ(x)`: sum `norm_rowHessian_mulVec_apply_le_of_rows` over
the colours, and bound the sum of `s_c⁻²` over the bonds whose two blocks contain the base of `x`
by `sum_inv_pow_sq_le_of_blockCorner` (through `layer_le_of_isLevelBond_of_towerIndex_mem` and
`blockCorner_eq_or_of_towerIndex_mem`). -/
theorem norm_euclideanField_rowHessian_mulVec_le_of_rows {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {cb : ℝ} (hcb0 : 0 ≤ cb)
    (hcb : ∀ (w : selfAdjoint A) (i : κ), |b.repr w i| ≤ cb * ‖w‖) {L N K k : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (hkK : k ≤ K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (D : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω →
      FineField ι A L N K →L[ℝ] FineField ι A L N K →L[ℝ] selfAdjoint A)
    (hsymm : ∀ c u δ, D c u δ = D c δ u) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ c u δ, ‖D c u δ‖ ≤ C * ((((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ))⁻¹ *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) *
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K (K - (c.1.1.1 : ℕ)) l.site ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _) ∧
          towerIndex L N K (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) ∈
            ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)
        then u l else 0‖ *
      blockPairSum (towerIndex L N K (K - (c.1.1.1 : ℕ))) (fun l ↦ ‖δ l‖)
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
    (φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ)
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ)
    (hφ : ∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4))
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι) :
    ‖euclideanField ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (D c (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2))
          (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i : ℝ) : ℂ)) *ᵥ v) x‖ ≤
      Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) ^ 2) *
        (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)) * Bφ / layerScale L k Ω x.1 ^ 2 *
        ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
            2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1},
          ‖euclideanField v b'.1‖ := by
  obtain ⟨Mv, hMdef⟩ : ∃ Mv : ℝ, Mv = ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
          2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1}, ‖euclideanField v b'.1‖ :=
    ⟨_, rfl⟩
  rw [← hMdef]
  have hM0 : 0 ≤ Mv := by
    rw [hMdef]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hMle : ∀ z : (ι → ZMod (towerSize L N K)) × ι,
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z.1 x.1 : ℝ) ≤
          2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1 →
      ‖euclideanField v z‖ ≤ Mv := by
    intro z hz
    rw [hMdef]
    exact le_ciSup (f := fun b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
          2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1} ↦ ‖euclideanField v b'.1‖)
      (Set.finite_range _).bddAbove ⟨z, hz⟩
  have hnb0 : 0 ≤ ∑ κ'', ‖(b κ'' : selfAdjoint A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hjK : ∀ c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      (c.1.1.1 : ℕ) ≤ K := fun c ↦ (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
  -- all colours, all rows
  refine (norm_euclideanField_le_sum _ x).trans ?_
  refine (Finset.sum_le_sum fun κ' _ ↦ norm_rowHessian_mulVec_apply_le_of_rows b hcb0 hcb hkK hΩ
    hϱ hsep D hsymm hC hrow φm hBφ hφ v x hM0 hMle κ').trans ?_
  have hsum := sum_inv_pow_sq_le_of_blockCorner hL x.1
    ((Finset.univ : Finset (LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K)))
      L k Ω)).filter (fun c ↦ towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 ∈
        ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
          towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)))
    fun c hc ↦ ⟨layer_le_of_isLevelBond_of_towerIndex_mem c.2 (hjK c) (Finset.mem_filter.1 hc).2,
      blockCorner_eq_or_of_towerIndex_mem (hjK c) c.2.1 c.1.2 (Finset.mem_filter.1 hc).2⟩
  have hK0 : ∀ κ' : κ, 0 ≤ (Fintype.card κ : ℝ) * (2 * cb * C *
      (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv * ‖(b κ' : selfAdjoint A)‖ * Bφ) := fun κ' ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hcb0) hC) hnb0) hM0) (norm_nonneg _)) hBφ)
  calc ∑ κ', Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv *
          ‖(b κ' : selfAdjoint A)‖ * Bφ) *
        ∑ c ∈ (Finset.univ : Finset (LevelBond (Finset.univ : Finset
          (ι → ZMod (towerSize L N K))) L k Ω)).filter (fun c ↦
            towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 ∈
              ({towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2,
                towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1} : Finset _)),
          (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ^ 2
      ≤ ∑ κ', Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv *
          ‖(b κ' : selfAdjoint A)‖ * Bφ) *
        (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L k Ω x.1)⁻¹) ^ 2) :=
        Finset.sum_le_sum fun κ' _ ↦ mul_le_mul_of_nonneg_left hsum (hK0 κ')
    _ = _ := by
        have e2 : ∀ κ' : κ, (Fintype.card κ : ℝ) * (2 * cb * C *
            (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv * ‖(b κ' : selfAdjoint A)‖ * Bφ) *
            (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L k Ω x.1)⁻¹) ^ 2) =
            ((Fintype.card κ : ℝ) * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) * Mv) * Bφ *
              (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2) * ((layerScale L k Ω x.1)⁻¹) ^ 2)) *
              ‖(b κ' : selfAdjoint A)‖ := fun _ ↦ by ring
        rw [Finset.sum_congr rfl fun κ' _ ↦ e2 κ', ← Finset.mul_sum]
        ring

open scoped _root_.Matrix in
/-- **Reduction of the local bound of `Δ^{(2)}` (CMP 99 (1985), 389, (3.137)) to the bound of its
multiplier**. Said first: a READING of (3.134), (3.136) at the carrier's real coordinate: for a
multiplier `φm` on the bonds of the levels and a basis `b` of `selfAdjoint A`,
`Ξ p q = ∑_c ∑_i φm c i (b.repr (D²Q_c(0)[e_p, e_q]))_i`, `Q_c` the real row
`towerNewCoord … W (K - j(c)) · ⟨towerIndex … y_c, μ_c⟩` of the bond `c = (j(c), y_c, μ_c)` and
`e_p` the single link field of colour `b p.2` at the link of `p`. For `2 ≤ L` there are `α₀ > 0`,
`C_Ξ ≥ 0` and `ν₁`, depending on `d`, `L`, the algebra and `b`, such that for every torus base
`N ≥ ν₁`, depth `K`, geometry `(k, Ω)`, `k ≤ K`, with nested domains separated at
`ϱ ≥ 2(d + 2) L`, field `W` with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on every plaquette, `0 ≤ α ≤ α₀`, and
multiplier with `‖φm c i‖ ≤ B_φ s_c^d / s_c^4`, `s_c = L^{j(c)}`:
`‖(Ξ v)(x)‖ ≤ C_Ξ B_φ ℓ(x)⁻² · sup_{dist(x', x) ≤ 2(d + 1) L ℓ(x)} ‖v(x')‖`. In CMP 99 the
multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136), bounded there from (3.36) and (3.133); here its
bound is the hypothesis `hφ`, in the normalisation of `towerNewCoord`. Proof:
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond` at every bond (the rows are
analytic, so their second derivatives are symmetric), then
`norm_euclideanField_rowHessian_mulVec_le_of_rows`; `c_b` bounds the coordinates of `b`. -/
theorem exists_norm_euclideanField_towerNewCoordHessian_mulVec_le {κ : Type*} [Fintype κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ CΞ ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ}, k ≤ K → ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ (φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ)
        (Bφ : ℝ), 0 ≤ Bφ →
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) →
      ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) *ᵥ v) x‖ ≤
          CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
            ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
                2 * ((Fintype.card ι : ℝ) + 1) * L * layerScale L k Ω x.1},
              ‖euclideanField v b'.1‖ := by
  obtain ⟨α₀, hα₀, C, hC, ν₁, HB⟩ :=
    exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond (ι := ι) (A := A) hL
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  obtain ⟨cb, hcb0, hcb⟩ : ∃ cb : ℝ, 0 ≤ cb ∧
      ∀ (w : selfAdjoint A) (i : κ), |b.repr w i| ≤ cb * ‖w‖ := by
    refine ⟨∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖,
      Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _, fun w i ↦ ?_⟩
    have h1 : |b.repr w i| ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖w‖ := by
      have := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm w
      rwa [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Real.norm_eq_abs]
        at this
    exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun i ↦ ‖LinearMap.toContinuousLinearMap (b.coord i)‖)
      (fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (Finset.mem_univ i)) (norm_nonneg _))
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hq : 0 < 1 - ((L : ℝ)⁻¹) ^ 2 :=
    sub_pos.2 (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hL1) (by norm_num))
  have hnb0 : 0 ≤ ∑ κ'', ‖(b κ'' : selfAdjoint A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨α₀, hα₀, Fintype.card κ * (2 * cb * C * (∑ κ'', ‖(b κ'' : selfAdjoint A)‖) ^ 2) *
    (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      hcb0) hC) (sq_nonneg _))) (div_nonneg (by positivity) hq.le), ν₁,
    fun N K _ hN k hkK Ω ϱ hΩ hϱ hsep W α hα hαα hU φm Bφ hBφ hφ v x ↦ ?_⟩
  have hϱ' : ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    linarith
  have hrows := fun c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
    HB N K hN hΩ hϱ' hsep W α hα hαα hU ((Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK) c.2
  exact norm_euclideanField_rowHessian_mulVec_le_of_rows b hcb0 hcb hL hkK hΩ hϱ hsep
    (fun c ↦ fderiv ℝ (fun Yf : FineField ι A L N K ↦ fderiv ℝ (fun Y : FineField ι A L N K ↦
      towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
        ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf) 0)
    (fun c u δ ↦ (hrows c).1.contDiffAt.isSymmSndFDerivAt_of_omega u δ) hC
    (fun c u δ ↦ (hrows c).2 u δ) φm hBφ hφ v x

omit [Fintype ι] in
/-- **A real multiplier sum of symmetric row Hessians is Hermitian**: for real-bilinear maps
`D c` on link fields with `D c u δ = D c δ u` and a multiplier with `star (φm c i) = φm c i`, the
matrix `∑_c ∑_i φm c i (b.repr (D c e_p e_q))_i` is Hermitian. -/
theorem isHermitian_rowHessianMatrix_of_symm {κ R : Type*} [Fintype κ] [Fintype R]
    {X : Type*} [DecidableEq X] (b : Module.Basis κ ℝ (selfAdjoint A))
    (D : R → (LatticeLink X ι → selfAdjoint A) →L[ℝ]
      (LatticeLink X ι → selfAdjoint A) →L[ℝ] selfAdjoint A)
    (hsymm : ∀ c u δ, D c u δ = D c δ u) (φm : R → κ → ℂ)
    (hreal : ∀ c i, star (φm c i) = φm c i) :
    (Matrix.of fun p q : (X × ι) × κ ↦ ∑ c, ∑ i : κ, φm c i *
      ((b.repr (D c (Pi.single (⟨p.1.1, p.1.2⟩ : LatticeLink X ι) (b p.2))
        (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink X ι) (b q.2))) i : ℝ) : ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q ↦ ?_
  simp only [Matrix.of_apply, star_sum, star_mul', hreal, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsymm]

open scoped _root_.Matrix in
/-- **The correction `Ξ` is Hermitian for a real multiplier** (CMP 99 (1985), 389, (3.134) defines
`Δ^{(2)}` by a quadratic form): with `Ξ` as in
`exists_norm_euclideanField_towerNewCoordHessian_mulVec_le`, for `2 ≤ L` there are `α₀ > 0` and
`ν₁` such that, under the same hypotheses on the geometry (here `ϱ ≥ (d + 2) L`) and on `W`, and
for a REAL multiplier (`star (φm c i) = φm c i`, a hypothesis), `Ξ` is Hermitian. Each row is
analytic at `0` (`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond`), so its second
derivative is symmetric (`ContDiffAt.isSymmSndFDerivAt_of_omega`), and
`isHermitian_rowHessianMatrix_of_symm` applies. -/
theorem exists_isHermitian_towerNewCoordHessian {κ : Type*} [Fintype κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ}, k ≤ K → ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      (∀ c i, star (φm c i) = φm c i) →
        (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)).IsHermitian := by
  obtain ⟨α₀, hα₀, C, -, ν₁, HB⟩ :=
    exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ν₁, fun N K _ hN k hkK Ω ϱ hΩ hϱ hsep W α hα hαα hU φm hreal ↦ ?_⟩
  exact isHermitian_rowHessianMatrix_of_symm b
    (fun c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
      fderiv ℝ (fun Yf : FineField ι A L N K ↦ fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W (K - (c.1.1.1 : ℕ)) Y
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf) 0)
    (fun (c : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (u δ : FineField ι A L N K) ↦ (HB N K hN hΩ hϱ hsep W α hα hαα hU
        ((Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK) c.2).1.contDiffAt.isSymmSndFDerivAt_of_omega
          u δ)
    φm hreal

open scoped Matrix.Norms.L2Operator in
/-- **Joint witness of the hypotheses of
`exists_norm_euclideanField_towerNewCoordHessian_mulVec_le` and
`exists_isHermitian_towerNewCoordHessian`**: for every `α₀ > 0` (in particular the theorems'),
`B_φ > 0`, colour type `κ`, torus base `N` (in particular `N ≥ ν₁`), depth `K` and geometry depth
`k`: the geometry with every domain the whole torus (nested; separated for every `ϱ`), a field `W`
of `2 × 2` unitaries with every plaquette within `α₀ ℓ(p)⁻² = α₀ L^{-2k}` of `1` (the hypothesis at
`α = α₀`), and the real multiplier `φm c i = B_φ s_c^d / s_c^4` (the bound, with equality).

Exercises: (i) premise satisfiability (all hypotheses of both theorems jointly, at `α = α₀`, every
`N`); (iii) the field is curved (its plaquettes in the directions `μ₀ < ν₀` are `≠ 1`,
`exists_const_plaquetteHolonomy_le_and_ne`) and the multiplier is nonzero on a nonempty set of
bonds. Not (ii). The separation hypothesis holds vacuously here (one layer); in the theorems' use
the multiplier bound is a property of the multiplier at the background (CMP 99 (1985), 389, after
(3.136), from (3.36) and (3.133)), which this witness meets by the explicit multiplier. -/
theorem towerNewCoordHessian_mulVec_witness {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (κ : Type*) {L : ℕ}
    [NeZero L] (N K k : ℕ) [NeZero N] {α₀ : ℝ} (hα₀ : 0 < α₀) {Bφ : ℝ} (hBφ : 0 < Bφ) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) ∧
      (∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α₀ / layerScale L k Ω p.site ^ 2) ∧
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) ∧
      ∀ c i, φm c i ≠ 0 := by
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L N K)) (Pi.single · 1) hμν
    (η := α₀ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hα₀ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hb0 : blockCorner L k (0 : ι → ZMod (towerSize L N K)) = 0 := by
    funext μ
    simp [blockCorner]
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine ⟨fun _ ↦ Finset.univ, W, fun c _ ↦ ((Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ), fun _ _ _ ↦ subset_rfl,
    fun _ _ _ _ x hx ↦ absurd (Finset.mem_univ x) hx, fun p ↦ ?_, fun c _ ↦ ?_,
    fun c _ ↦ ?_, h3,
    ⟨⟨((⟨k, Nat.lt_succ_self k⟩, 0), μ₀), hb0, fun x _ ↦ (layer_const_univ k x).le,
      fun x _ ↦ (layer_const_univ k x).le, Or.inl (layer_const_univ k _),
      Or.inl (Finset.mem_univ _)⟩⟩, fun c _ ↦ ?_⟩
  · rw [hls]
    exact h1 p
  · have h0 : (0 : ℝ) ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) := by positivity
    exact (Complex.norm_real _).trans_le (Real.norm_of_nonneg h0).le
  · simp only [Complex.star_def, Complex.conj_ofReal]
  · exact Complex.ofReal_ne_zero.2 (by positivity)

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_isLevelBond

/-- info:
'LatticeGauge.blockCorner_eq_or_of_towerIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockCorner_eq_or_of_towerIndex_mem

/-- info:
'LatticeGauge.layer_le_of_isLevelBond_of_towerIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.layer_le_of_isLevelBond_of_towerIndex_mem

/-- info:
'LatticeGauge.sum_inv_pow_sq_le_of_blockCorner' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_inv_pow_sq_le_of_blockCorner

/-- info:
'LatticeGauge.dist_le_of_isLevelBond_of_towerIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dist_le_of_isLevelBond_of_towerIndex_mem

/-- info:
'LatticeGauge.norm_sum_repr_apply_single_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_repr_apply_single_mul_le

/-- info:
'LatticeGauge.norm_sum_smul_single_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_smul_single_apply_le

/-- info:
'LatticeGauge.blockPairSum_norm_single_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockPairSum_norm_single_le

/-- info:
'LatticeGauge.norm_sum_repr_rowHessian_single_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_repr_rowHessian_single_mul_le

/-- info:
'LatticeGauge.norm_rowHessian_mulVec_apply_le_of_rows' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_rowHessian_mulVec_apply_le_of_rows

/-- info:
'LatticeGauge.norm_euclideanField_rowHessian_mulVec_le_of_rows' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_euclideanField_rowHessian_mulVec_le_of_rows

/-- info:
'LatticeGauge.exists_norm_euclideanField_towerNewCoordHessian_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_euclideanField_towerNewCoordHessian_mulVec_le

/-- info:
'LatticeGauge.isHermitian_rowHessianMatrix_of_symm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isHermitian_rowHessianMatrix_of_symm

/-- info:
'LatticeGauge.exists_isHermitian_towerNewCoordHessian' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isHermitian_towerNewCoordHessian

/-- info:
'LatticeGauge.towerNewCoordHessian_mulVec_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoordHessian_mulVec_witness

end LatticeGauge
