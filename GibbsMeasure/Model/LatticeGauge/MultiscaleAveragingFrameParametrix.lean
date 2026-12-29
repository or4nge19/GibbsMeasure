/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCornerParametrixBound

/-!
# The coarse operator of a uniformly averaging frame family

The block-spin theorems of T. Bałaban, CMP 99 (1985), 389, §3, on the coarse operator
`Q'G'²Q'*`, restated for every uniformly averaging frame family (`IsUniformAveragingFrame`, a
frame `Φ` read at the layer of the cell whose kernels satisfy the funnel's conclusion), so that
the (0.4) kernel (`exists_isUniformAveragingFrame_contourFrame`), the kernel of every tower under
the tower hypotheses (`TowerNearIdentity.isUniformAveragingFrame`) and the kernel of the tower of
the extended block average (`eventuallyChosenAt_exists_isUniformAveragingFrame_extended`) are
instances. The field takes values in a group `G`, read through `φ : G →* unitary B` and
represented by `ρ`; the side condition `M' ≤ L N` of the family is carried by each statement.

* `IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le`: the entries of `Q'G'²Q'*` decay
  (CMP 99 (3.25), Theorem 3.1);
* `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`: the
  local coarse operator of a patch is invertible with entry decay of its inverse (CMP 99, p. 411).

Each carrier statement on `gaugeAverageKernel` is derived at the (0.4) instance (an `example`
against `type_of%` of the carrier theorem).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The entries of `Q'G'²Q'*` decay for every uniformly averaging frame family** (T. Bałaban,
CMP 99 (1985), 389, (3.25) and Theorem 3.1; the abstract form of
`Multiscale.exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette`): if `Φ` is uniformly
averaging at `(M', a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, then for `L ≥ 2`, `a > 0` there are
`cK ≥ 0`, a rate `rK > 0`, a separation `ϱK > 1` and `εK > 0` such that on every torus with
`M' ≤ L N`, for every geometry separated by `ϱK`, contour choice, field with plaquettes within
`ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ εK`, and every union of cells `S`:
`‖(Q'G'²Q'*)(i, j)‖ ≤ cK ℓ(i)^{(d+4)/2} ℓ(j)^{(d+4)/2} e^{-rK ρ(i, j)}` for the represented field
`ρ ∘ φ ∘ U` and the kernel of `Φ`. The carrier's proof, with the cell coercivity of the family. -/
theorem IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ cK rK ϱK εK : ℝ, 0 ≤ cK ∧ 0 < rK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱK * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))) (i j : CornerIndex L k Ω S κ),
      ‖cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a i j‖ ≤
        cK * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(rK * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨ε, hε, -, herr⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  have hLR : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos hLR
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨ϱK, hϱKdef⟩ : ∃ ϱK : ℝ,
      ϱK = max ϱ₁ (2 + 16 * (Fintype.card ι + 1) * Real.log L / ε) := ⟨_, rfl⟩
  have hϱK2 : 2 + 16 * (Fintype.card ι + 1) * Real.log L / ε ≤ ϱK :=
    hϱKdef ▸ le_max_right _ _
  have hq0 : 0 < 16 * (Fintype.card ι + 1) * Real.log L / ε := by positivity
  have hϱK1 : 1 < ϱK := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.log L / (ϱK - 1) := ⟨_, rfl⟩
  have hϱKm : 16 * (Fintype.card ι + 1) * Real.log L / ε ≤ ϱK - 1 := by linarith
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd0 hlog.le
  have h1 : 16 * (Fintype.card ι + 1) * Real.log L ≤ (ϱK - 1) * ε := (div_le_iff₀ hε).1 hϱKm
  have hθ : θ ≤ ε / 2 := by
    rw [hθdef, div_le_iff₀ (by linarith)]
    nlinarith
  have hrate : 0 < ε - Real.log L / (ϱK - 1) := by rw [← hθdef]; linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱK - 1)) / 2 / 2 * (ϱK - 1) := by
    rw [← hθdef]
    have h4 : 0 ≤ (ε / 2 - θ) * (ϱK - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * Real.sqrt (Fintype.card κ) / γ) ^ 2 * (L : ℝ) ^ 2 *
      layerSumConst (Fintype.card ι) L ((ε - Real.log L / (ϱK - 1)) / 2),
    (ε - Real.log L / (ϱK - 1)) / 2, ϱK, ε₁, ?_, by linarith, hϱK1, hε₁,
    fun N K _ k Ω hgeom hkK hM' hsep o ho ho' F hF U ε' hε' hε'1 hU S i j ↦ ?_⟩
  · have := layerSumConst_nonneg (Fintype.card ι) L ((ε - Real.log L / (ϱK - 1)) / 2)
    positivity
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hϱKdef ▸ le_max_left _ _) (by positivity))
      (hsep j hj hjk x hx y hy)
  have hQ := (hΦ N K k Ω hgeom hkK hM' hsep₁ o ho ho' F hF U ε' hε' hε'1 hU).2
  have h := norm_cornerGreenSq_apply_le hgeom ha.le hγ hQ S hε.le herr hϱK1 hsep hrate hcond i j
  refine h.trans (le_of_eq ?_)
  ring

open scoped ComplexOrder in
/-- **The local coarse operator of a patch for every uniformly averaging frame family** (T. Bałaban,
CMP 99 (1985), 389, p. 411; the abstract form of
`Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`): if `Φ` is uniformly
averaging at `(M', a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
then for `L ≥ 2`, `a > 0` there are `B₀ ≥ 0`, a rate `b > 0`, a separation `ϱc` and `ε₂ > 0` such
that for every domain sequence with `Ω₀` the torus, `M' ≤ L N`, `ϱc ≤ ϱ`, `ϱc ≤ 2A`, `ϱc ≤ M`, every
`M₀` with `M₀ ∣ N`, `M₀ L ∣ M`, `M₀ ∣ A`, every centre `c` on the grid of side `M L^j` with the
margin `2 r₀ ≤ L^k N`, contours `F` and field with
plaquettes within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ ε₂`: the coarse operator of
`Ωc = Ω_n ∩ B_n` on its own coarse lattice is invertible and
`|K'⁻¹(i, i')| ℓ(i)^{(d+4)/2} ℓ(i')^{(d+4)/2} ≤ B₀ e^{-b ρ(i, i')}`. The carrier's proof, with
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` at `Ωc`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ b ϱc ε₂ : ℝ, 0 ≤ B₀ ∧ 0 < b ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → M' ≤ L * N → ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M →
      M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ∀ (j : ℕ) (c : ι → ZMod (towerSize L N k)), (∀ ν, M * L ^ j ∣ (c ν).val) →
      2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ Ωc : ℕ → Finset (ι → ZMod (towerSize L N k)), Ωc = (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n)) →
      IsUnit (cornerGreenSq (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ωc (fun c x ↦ Φ N k F U (layer k Ωc c) x)) a) ∧
      ∀ i i' : CornerIndex L k Ωc (Ωc 0) κ,
      ‖(cornerGreenSq (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ωc (fun c x ↦ Φ N k F U (layer k Ωc c) x)) a)⁻¹ i i'‖ *
          (Real.sqrt (layerScale L k Ωc i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ωc i'.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(b * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ωc i.1.1 i'.1.1)) := by
  obtain ⟨B₀, b, ϱ₀, ε₂, hB, hb, hε₂, H⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨B₀, b, ϱ₀, ε₂, hB, hb, hε₂, fun N k M M₀ A _ ϱ Ω hΩ h0 hM' hϱ hA hM hM₀N hM₀M hM₀A j c hc
    hmarg F hF U ε hε hεε hU Ωc hΩc ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hDS : IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) Ωc := by
    rw [hΩc]
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hc hmarg
  have hsep : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ωc j', ∀ y ∈ Ωc (j' + 1), ϱ₀ * (L : ℝ) ^ j' <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun j' hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_min hϱ (le_min hA hM)) (by positivity)) (hDS.separated_of_one_le j' hj hjk x hx y hy)
  have hUc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k Ωc p.site ^ 2 := fun p ↦ by
    rw [hΩc]
    exact (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hsub : Ωc 1 ⊆ Ωc 0 := fun x hx ↦ by
    rw [hΩc] at hx ⊢
    exact mem_inter.2 ⟨by rw [h0]; exact mem_univ _, torusBox_sub_subset
      (patchRadius_le_of_le L M A j (Nat.zero_le 1)) hmarg c (mem_inter.1 hx).2⟩
  have hS : ∀ x, layerCorner L k Ωc x ∈ Ωc 0 → x ∈ Ωc 0 := fun x hx ↦
    (mem_iff_layerCorner_mem_of_subset hDS.isMultiscaleGeometry hsub x).2 hx
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  exact H N k k Ωc hDS.isMultiscaleGeometry le_rfl hM' hsep o ho ho' F hF U ε hε hεε hUc (Ωc 0) hS

/-- The carrier's `Multiscale.exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_norm_cornerGreenSq_gaugeAverage_apply_le_of_plaquette := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  obtain ⟨cK, rK, ϱK, εK, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_norm_cornerGreenSq_apply_le hγ hε₁ hL ha
  exact ⟨cK, rK, ϱK, εK, h0, h1, h2, h3,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε' hU S i j ↦
      H N K k Ω hgeom hkK (Nat.zero_le _) hsep o ho ho' F hF U ε hε hε' hU S i j⟩

/-- The carrier's `Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, b, ϱc, ε₂, h0, h1, h2, H⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, b, ϱc, ε₂, h0, h1, h2,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hϱ hA hM hM₀N hM₀M hM₀A j c hc hmarg F hF U ε hε hεε hU Ωc hΩc ↦
      H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _) hϱ hA hM hM₀N hM₀M hM₀A j c hc hmarg F hF U ε hε
        hεε hU Ωc hΩc⟩

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le
