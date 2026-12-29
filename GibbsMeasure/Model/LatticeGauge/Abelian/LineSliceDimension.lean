/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauGreen
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity
public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare

/-!
# The dimension and the coordinate norm of the photon fluctuation space

[MB1, eq:photon-fluctuation-dimension]: the fluctuation space
`V_k = ⊕_y ker τ_y ⊕ ⊕_{b noncentral face bond} ℝ δ_b` of one block integration on the torus
`(ℤ/L N)^ι` (`d = #ι`, odd `L`) has dimension `dim V_k = d_V ℓ^d`, `ℓ = L N`,
`d_V = (d - 1)(1 - L^{-d})` (`= 2 - 2 L^{-3}` for `d = 3`).

* `card_blockBonds`: a block has `d L^{d-1} (L - 1)` interior bonds;
* `range_blockAxialAverage`: the averaged axial gauge `τ_0` of a block maps onto the functions of
  the offsets vanishing at the centre (`τ_0 (∇φ) = φ - φ(0)`, `blockAxialAverage_gradient`), so
  `ker τ_0` has dimension `d L^{d-1} (L - 1) - (L^d - 1)` (`finrank_blockAxialKernel`);
* `card_filter_isFaceLink`, `card_noncentralFace`: there are `d N^d L^{d-1}` face links, of which
  `d N^d` are central;
* `card_sliceBasisIndex`: `dim V_k = (d - 1)(L^d - 1) N^d = d_V ℓ^d`;
* `sliceBoxEnergy_eq`: the vacuum energy per site of the box is
  `δε⁰ = -d_V log P(|g| ≤ q)` ([MB1, eq:photon-Gaussian-box-mass]), so
  `δε⁰ ≤ 2 d_V e^{-q²/2}` (`sliceBoxEnergy_le_two_mul`; `≤ 4 e^{-q²/2}` for `d = 3`);
* `finrank_range_blockAxialAverage`: `rank τ_0 = L^d - 1`; at `d = 3`,
  `dim ker τ_0 = 2 L³ - 3 L² + 1` (`finrank_blockAxialKernel_fin_three`);
* `sum_abs_sliceCoordinate_mul_sliceBasis_apply_le`: the rows of the coordinate map `C = C_link E`
  have `∑_Υ |C(l, Υ)| ≤ L^d max(1, (dim ker τ_0)^{1/2})` (an interior value is at most
  `(dim ker τ_0)^{1/2}` by Bessel and Cauchy–Schwarz, `sum_abs_blockAxialKernel_apply_le_sqrt`; a
  central value is `L^{d-1}` times a row of `Q`, of `ℓ¹` mass `L`); at `d = 3` this is
  `≤ c_C = 3 L^{9/2}` ([MB1, eq:photon-coordinate-estimates], first bound:
  `sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three`,
  `norm_sliceCoordinate_mul_sliceBasis_map_mulVec_le`);
* `sum_towerBasisIndex_exp_le`, `sum_towerBasisIndex_exp_towerThreshold_le` ([TP1,
  eq:term-complement-union]): the basis coordinates of a tower, counted exactly, give
  `∑_{j, Υ} 2 e^{-qⱼ²/2} ≤ 2 (d - 1) N^d ∑ⱼ L^{d(j+1)} e^{-qⱼ²/2}`, and at the [TP1] thresholds
  `≤ 2 (d - 1) N^d e^{-v^{p₀}/2}` (`4 ℓ_*³ e^{-p_{0,*}/2}` at `d = 3`).

## References

* [MB1] *Maxwell block analysis* (`MBM1.tex` of the paper host), §3.2,
  eq:photon-fluctuation-dimension, eq:photon-coordinate-estimates and
  eq:photon-Gaussian-box-mass.
* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), Propositions 3.1–3.2,
  eq:term-tower-coordinate-count and eq:term-complement-union.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ProbabilityTheory

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Counting in a block -/

section Count

variable {L : ℕ}

/-- **The offsets with a prescribed range in one coordinate**: if the coordinate `μ` ranges over
`[-h, h + 1 - j)` and the others over the box, there are `(L - j) L^{d-1}` of them. -/
theorem card_filter_blockOffsets_of_odd (hL : Odd L) (μ : ι) (p : ℤ → Prop) [DecidablePred p]
    (s : Finset ℤ) (hs : ∀ t, -((L / 2 : ℕ) : ℤ) ≤ t ∧ t ≤ (L / 2 : ℕ) → (p t ↔ t ∈ s))
    (hs' : s ⊆ Icc (-((L / 2 : ℕ) : ℤ)) (L / 2 : ℕ)) :
    #((blockOffsets L).filter fun m : ι → ℤ ↦ p (m μ)) = #s * L ^ (Fintype.card ι - 1) := by
  classical
  have hbox : ∀ t : ℤ, t ∈ Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ)) ↔
      -((L / 2 : ℕ) : ℤ) ≤ t ∧ t ≤ (L / 2 : ℕ) := by
    obtain ⟨h, rfl⟩ := hL
    intro t
    rw [mem_Ico]
    have : (2 * h + 1) / 2 = h := by omega
    rw [this]
    push_cast
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hfil : (blockOffsets L).filter (fun m : ι → ℤ ↦ p (m μ)) =
      Fintype.piFinset fun ν ↦ if ν = μ then s else
        Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ)) := by
    ext m
    simp only [blockOffsets, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hm, hp⟩ ν
      split_ifs with hν
      · subst hν
        exact (hs _ ((hbox _).1 (hm ν))).1 hp
      · exact hm ν
    · intro hm
      refine ⟨fun ν ↦ ?_, ?_⟩
      · by_cases hν : ν = μ
        · subst hν
          have := hm ν
          rw [ite_eq_left rfl] at this
          exact (hbox _).2 (by have := hs' this; rw [mem_Icc] at this; exact this)
        · have := hm ν
          rwa [ite_eq_right hν] at this
      · have := hm μ
        rw [ite_eq_left rfl] at this
        have hI := hs' this
        rw [mem_Icc] at hI
        exact (hs _ hI).2 this
  have h1 : #(univ.filter fun ν : ι ↦ ν = μ) = 1 := by
    rw [filter_eq' univ μ, ite_eq_left (mem_univ μ), card_singleton]
  have h2 : #(univ.filter fun ν : ι ↦ ¬ν = μ) = Fintype.card ι - 1 := by
    rw [filter_ne' univ μ, card_erase_of_mem (mem_univ μ), card_univ]
  have h3 : #(Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ))) = L := by
    rw [Int.card_Ico]
    omega
  rw [hfil, Fintype.card_piFinset]
  simp_rw [apply_ite card]
  rw [prod_ite, prod_const, prod_const, h1, h2, h3, pow_one]

/-- **The interior bonds of a block**: `d L^{d-1} (L - 1)`. -/
theorem card_blockBonds (hL : Odd L) :
    #(blockBonds ι L) = Fintype.card ι * ((L - 1) * L ^ (Fintype.card ι - 1)) := by
  classical
  have hμ : ∀ μ : ι, #((blockOffsets L).filter fun m : ι → ℤ ↦ m μ + 1 ≤ (L / 2 : ℕ)) =
      (L - 1) * L ^ (Fintype.card ι - 1) := by
    intro μ
    obtain ⟨h, rfl⟩ := hL
    have hh : (2 * h + 1) / 2 = h := by omega
    have key := card_filter_blockOffsets_of_odd (ι := ι) ⟨h, rfl⟩ μ
      (fun t ↦ t + 1 ≤ ((2 * h + 1) / 2 : ℕ)) (Ico (-(h : ℤ)) h)
      (fun t _ ↦ by rw [hh, mem_Ico]; omega)
      (fun t ht ↦ by rw [hh]; rw [mem_Ico] at ht; rw [mem_Icc]; omega)
    beta_reduce at key
    rw [key, Int.card_Ico]
    congr 1
    omega
  rw [blockBonds, card_filter, sum_product_right]
  simp_rw [← card_filter]
  rw [sum_congr rfl fun μ _ ↦ hμ μ, sum_const, card_univ, smul_eq_mul]

end Count

/-! ### The rank of the axial gauge of a block -/

section Rank

variable {L : ℕ}

/-- **The axial gauge of a gradient** in a block: `τ_0 (∇φ) (n) = φ(n) - φ(0)`. -/
theorem blockAxialAverage_gradient (hL : Odd L) (φ : (ι → ℤ) → ℝ)
    (n : (blockOffsets L : Finset (ι → ℤ))) :
    blockAxialAverage ι L (fun p ↦ gradient (Pi.single · 1) φ ⟨p.1.1, p.1.2⟩) n =
      φ n - φ 0 := by
  simp only [blockAxialAverage, LinearMap.coe_mk, AddHom.coe_mk]
  have hpath : ∀ π : Equiv.Perm ι,
      pathSum (Pi.single · 1)
        (blockExtend ι (L := L) fun p ↦ gradient (Pi.single · 1) φ ⟨p.1.1, p.1.2⟩) 0
          (axialWord ((univ : Finset ι).toList.map π) n) = φ n - φ 0 := by
    intro π
    rw [pathSum_congr (B := gradient (Pi.single · 1) φ) fun l hl ↦ ?_, pathSum_gradient,
      pathEnd_axialWord_of_nodup (nodup_map_toList π) (mem_map_toList π), zero_add,
      sum_zsmul_single_one]
    · congr 1
    · simp only [blockExtend, mem_blockBonds_of_mem_pathLinks hL π n.2 hl, ↓reduceDIte]
  simp only [hpath]
  exact sum_inv_card_perm_mul _

/-- The averaged axial gauge vanishes at the centre of the block. -/
theorem blockAxialAverage_zero (f : BlockBond ι L → ℝ) (h0 : (0 : ι → ℤ) ∈ blockOffsets L) :
    blockAxialAverage ι L f ⟨0, h0⟩ = 0 := by
  simp [blockAxialAverage, axialWord_zero]

/-- **The range of the axial gauge of a block**: the functions of the offsets vanishing at the
centre. -/
theorem range_blockAxialAverage (hL : Odd L) (h0 : (0 : ι → ℤ) ∈ blockOffsets L) :
    LinearMap.range (blockAxialAverage ι L) =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : (blockOffsets L : Finset (ι → ℤ)) ↦ ℝ)
        ⟨0, h0⟩) := by
  classical
  ext g
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval]
  constructor
  · rintro ⟨f, rfl⟩
    exact blockAxialAverage_zero f h0
  · intro hg
    set φ : (ι → ℤ) → ℝ := fun m ↦ if hm : m ∈ blockOffsets L then g ⟨m, hm⟩ else 0
    refine ⟨fun p ↦ gradient (Pi.single · 1) φ ⟨p.1.1, p.1.2⟩, funext fun n ↦ ?_⟩
    rw [blockAxialAverage_gradient hL]
    simp only [φ, dite_eq_left n.2, dite_eq_left h0, hg, sub_zero]

/-- **The rank of the axial gauge of a block**: `rank τ_0 = L^d - 1`, its range being the
functions of the offsets vanishing at the centre (`range_blockAxialAverage`). -/
theorem finrank_range_blockAxialAverage (hL : Odd L) :
    Module.finrank ℝ (LinearMap.range (blockAxialAverage ι L)) = L ^ Fintype.card ι - 1 := by
  classical
  have h0 : (0 : ι → ℤ) ∈ blockOffsets L := zero_mem_blockOffsets (Nat.pos_of_ne_zero
    (by rintro rfl; exact absurd hL (by decide))).ne'
  have hsurj : LinearMap.range (LinearMap.proj (R := ℝ)
      (φ := fun _ : (blockOffsets L : Finset (ι → ℤ)) ↦ ℝ) ⟨0, h0⟩) = ⊤ :=
    LinearMap.range_eq_top.2 fun c ↦ ⟨fun _ ↦ c, rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ)
    (φ := fun _ : (blockOffsets L : Finset (ι → ℤ)) ↦ ℝ) ⟨0, h0⟩)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, card_blockOffsets] at h
  rw [range_blockAxialAverage hL h0]
  omega

/-- **The dimension of the kernel of the axial gauge of a block**:
`dim ker τ_0 = #bonds - (L^d - 1)`. -/
theorem finrank_blockAxialKernel (hL : Odd L) :
    Module.finrank ℝ (blockAxialKernel ι L) + (L ^ Fintype.card ι - 1) = #(blockBonds ι L) := by
  set τ := blockAxialAverage ι L ∘ₗ
    (WithLp.linearEquiv 2 ℝ (BlockBond ι L → ℝ)).toLinearMap with hτ
  have hrange : LinearMap.range τ = LinearMap.range (blockAxialAverage ι L) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have h2 := LinearMap.finrank_range_add_finrank_ker τ
  rw [hrange, finrank_range_blockAxialAverage hL, finrank_euclideanSpace, Fintype.card_coe] at h2
  have hk : blockAxialKernel ι L = LinearMap.ker τ := rfl
  rw [hk, add_comm]
  exact h2

end Rank

/-! ### The face links of the torus -/

section Torus

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The face links**: there are `d N^d L^{d-1}` of them, one per direction and site of the
fine torus whose block offset along the direction is `⌊L/2⌋`. -/
theorem card_filter_isFaceLink (hL : Odd L) :
    #(univ.filter (IsFaceLink (ι := ι) L N)) =
      Fintype.card ι * (N ^ Fintype.card ι * L ^ (Fintype.card ι - 1)) := by
  classical
  have hμ : ∀ μ : ι, ∑ x : ι → ZMod (L * N),
      (if IsFaceLink L N (⟨x, μ⟩ : LatticeLink (ι → ZMod (L * N)) ι) then 1 else 0 : ℕ) =
        N ^ Fintype.card ι * L ^ (Fintype.card ι - 1) := by
    intro μ
    have key := card_filter_blockOffsets_of_odd (ι := ι) hL μ (fun t ↦ t = ((L / 2 : ℕ) : ℤ))
      {((L / 2 : ℕ) : ℤ)} (fun t _ ↦ by rw [mem_singleton])
      (fun t ht ↦ by rw [mem_singleton] at ht; rw [ht, mem_Icc]; omega)
    beta_reduce at key
    rw [card_singleton, one_mul] at key
    rw [← sum_sum_blockOffsets_torusBlockCenter_add (L := L) (N := N)]
    simp only [sum_zsmul_single_one]
    rw [sum_const_nat fun z _ ↦ ?_, card_univ, Fintype.card_fun, ZMod.card]
    rw [← key, card_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    simp only [IsFaceLink,
      (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hn)).2]
  rw [card_filter, ← Equiv.sum_comp LatticeLink.equivProd.symm, Fintype.sum_prod_type, sum_comm]
  have hμ' : ∀ μ : ι, ∑ x : ι → ZMod (L * N),
      (if IsFaceLink L N (LatticeLink.equivProd.symm (x, μ)) then 1 else 0 : ℕ) =
        N ^ Fintype.card ι * L ^ (Fintype.card ι - 1) := hμ
  rw [sum_congr rfl fun μ _ ↦ hμ' μ, sum_const, card_univ, smul_eq_mul]

/-- **The noncentral face links**: the `d N^d L^{d-1}` face links less the `d N^d` central ones. -/
theorem card_noncentralFace (hL : Odd L) :
    Fintype.card (NoncentralFace ι L N) + Fintype.card ι * N ^ Fintype.card ι =
      Fintype.card ι * (N ^ Fintype.card ι * L ^ (Fintype.card ι - 1)) := by
  classical
  have hsub : centralLinks ι L N ⊆ univ.filter (IsFaceLink (ι := ι) L N) := by
    intro l hl
    obtain ⟨c, -, rfl⟩ := mem_image.1 hl
    exact mem_filter.2 ⟨mem_univ _, isFaceLink_centralLink hL c⟩
  have hc : #(centralLinks ι L N) = Fintype.card ι * N ^ Fintype.card ι := by
    rw [centralLinks, card_image_of_injective _ (centralLink_injective hL), card_univ,
      Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      mul_comm]
  have he : univ.filter (fun l ↦ IsFaceLink L N l ∧ l ∉ centralLinks ι L N) =
      univ.filter (IsFaceLink (ι := ι) L N) \ centralLinks ι L N := by
    ext l
    simp
  rw [Fintype.card_subtype, he, ← hc, card_sdiff_add_card_eq_card hsub, card_filter_isFaceLink hL]

/-- **The dimension of the photon fluctuation space** ([MB1, eq:photon-fluctuation-dimension]):
`dim V = N^d dim ker τ_0 + #(noncentral face links) = (d - 1)(L^d - 1) N^d`. -/
theorem card_sliceBasisIndex (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    Fintype.card ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) =
      (Fintype.card ι - 1) * (L ^ Fintype.card ι - 1) * N ^ Fintype.card ι := by
  classical
  have hk := finrank_blockAxialKernel (ι := ι) hL
  rw [Module.finrank_eq_card_basis b.toBasis, card_blockBonds hL] at hk
  have hF := card_noncentralFace (ι := ι) (N := N) hL
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card]
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  generalize Fintype.card κ = K at hk ⊢
  generalize Fintype.card (NoncentralFace ι L N) = F at hF ⊢
  generalize Fintype.card ι = d at hk hF ⊢
  rcases d with _ | d
  · simp only [pow_zero, Nat.sub_self, add_zero, mul_zero, zero_mul] at hk hF ⊢
    rw [hk, hF]
    simp
  · have hP : 1 ≤ L ^ (d + 1) := Nat.one_le_pow _ _ hL1
    simp only [Nat.add_sub_cancel] at hk hF ⊢
    zify [hP, hL1] at hk hF ⊢
    rw [pow_succ] at hk ⊢
    linear_combination ((N : ℤ) ^ (d + 1)) * hk + hF

/-- **The vacuum energy per site of the box** ([MB1, eq:photon-Gaussian-box-mass]):
`δε⁰ = d_V (-log P(|g| ≤ q))`, `d_V = (d - 1)(1 - L^{-d})`. -/
theorem sliceBoxEnergy_eq (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (q : ℝ) :
    sliceBoxEnergy ι L κ N q = ((Fintype.card ι : ℝ) - 1) * (1 - ((L : ℝ) ^ Fintype.card ι)⁻¹) *
      -Real.log (gaussianReal 0 1 (Set.Icc (-q) q)).toReal := by
  classical
  rw [sliceBoxEnergy, card_sliceBasisIndex hL b, Fintype.card_fun, ZMod.card]
  congr 1
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hP : 1 ≤ L ^ Fintype.card ι := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne L))
  generalize Fintype.card ι = d at hP ⊢
  rcases d with _ | d
  · simp
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hP, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **The box energy with the exact dimension** ([MB1, eq:photon-Gaussian-box-mass]):
`δε⁰ ≤ 2 d_V e^{-q²/2}`, `d_V = (d - 1)(1 - L^{-d})`; for `d = 3` it is `≤ 4 e^{-q²/2}`. -/
theorem sliceBoxEnergy_le_two_mul (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {q : ℝ} (hq : 1 ≤ q) :
    sliceBoxEnergy ι L κ N q ≤ 2 * (((Fintype.card ι : ℝ) - 1) *
      (1 - ((L : ℝ) ^ Fintype.card ι)⁻¹)) * Real.exp (-q ^ 2 / 2) := by
  obtain ⟨-, -, h3⟩ := pi_gaussianReal_box_toReal (V := Unit) hq
  have hdV : 0 ≤ ((Fintype.card ι : ℝ) - 1) * (1 - ((L : ℝ) ^ Fintype.card ι)⁻¹) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι :=
      one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne L)))
    have hinv : 0 ≤ 1 - ((L : ℝ) ^ Fintype.card ι)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hL1)
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [h]
    · exact mul_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 h)) hinv
  rw [sliceBoxEnergy_eq hL b]
  calc _ ≤ ((Fintype.card ι : ℝ) - 1) * (1 - ((L : ℝ) ^ Fintype.card ι)⁻¹) *
        (2 * Real.exp (-q ^ 2 / 2)) := mul_le_mul_of_nonneg_left h3 hdV
    _ = _ := by ring

end Torus

/-! ### The basis coordinates of a tower -/

section Tower

variable {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))

include b in
/-- **The coordinate count of the tower** ([TP1, eq:term-complement-union], the first term, with
the count eq:term-tower-coordinate-count `dim V_j ≤ (d - 1) ℓ_*^d L^{d(k-j)}`): the basis
coordinates of all levels give `∑_{j, Υ} 2 e^{-qⱼ²/2} ≤ 2 (d - 1) N^d ∑ⱼ L^{d(j+1)} e^{-qⱼ²/2}`
(`4 ℓ_*³ ∑ᵢ L^{3i} e^{-p_{0,j}²/2}` at `d = 3`, `ℓ_* = N`, `i = j + 1`). -/
theorem sum_towerBasisIndex_exp_le (hL : Odd L) (k N : ℕ) [NeZero N] (q : Fin k → ℝ) :
    ∑ c : TowerBasisIndex ι L κ N k, 2 * Real.exp (-q c.1 ^ 2 / 2) ≤
      2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ Fintype.card ι *
        ∑ i : Fin k, (L : ℝ) ^ (Fintype.card ι * ((i : ℕ) + 1)) * Real.exp (-q i ^ 2 / 2) := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sliceBasisIndex hL b, towerSize_eq]
  set d := Fintype.card ι
  have hLd : ((L ^ d - 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ d := by
    exact_mod_cast Nat.sub_le _ _
  have key : ((L : ℝ) ^ (i : ℕ) * N) ^ d * (L : ℝ) ^ d =
      (N : ℝ) ^ d * (L : ℝ) ^ (d * ((i : ℕ) + 1)) := by
    rw [mul_pow, ← pow_mul, mul_add, mul_one, pow_add, mul_comm (i : ℕ) d]
    ring
  calc (((d - 1) * (L ^ d - 1) * (L ^ (i : ℕ) * N) ^ d : ℕ) : ℝ) *
        (2 * Real.exp (-q i ^ 2 / 2))
      = 2 * ((d - 1 : ℕ) : ℝ) * ((L ^ d - 1 : ℕ) : ℝ) * ((L : ℝ) ^ (i : ℕ) * N) ^ d *
          Real.exp (-q i ^ 2 / 2) := by
        push_cast
        ring
    _ ≤ 2 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) ^ d * ((L : ℝ) ^ (i : ℕ) * N) ^ d *
          Real.exp (-q i ^ 2 / 2) := by gcongr
    _ = _ := by linear_combination (2 * ((d - 1 : ℕ) : ℝ) * Real.exp (-q i ^ 2 / 2)) * key

include b in
/-- **The [TP1] thresholds beat the coordinate count** ([TP1, eq:term-complement-union] and the
bound after it): with `qⱼ = (v + (j + 1) log L / 2)^{p₀}` on the level `j`, `v ≥ 1`,
`p₀ v^{p₀-1} ≥ 28`, odd `L ≥ 2` and `d = |ι| ≤ 6`, the basis coordinates of all levels give
`∑_{j, Υ} 2 e^{-qⱼ²/2} ≤ 2 (d - 1) N^d e^{-v^{p₀}/2}` ([TP1]'s `4 ℓ_*³ e^{-p_{0,*}/2}` at
`d = 3`). -/
theorem sum_towerBasisIndex_exp_towerThreshold_le (hL : Odd L) (hL2 : 2 ≤ L)
    (hd : Fintype.card ι ≤ 6) (k N : ℕ) [NeZero N] {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) :
    ∑ c : TowerBasisIndex ι L κ N k,
        2 * Real.exp (-((v + ((c.1 : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) ^ 2 / 2) ≤
      2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ Fintype.card ι * Real.exp (-v ^ p₀ / 2) :=
  (sum_towerBasisIndex_exp_le b hL k N fun i ↦ (v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀).trans
    (mul_le_mul_of_nonneg_left (sum_pow_mul_exp_towerThreshold_le hL2 hd k hv h28)
      (by positivity))

end Tower

/-! ### The coordinate norm -/

section CoordinateNorm

variable {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} [Fintype κ]

omit [NeZero L] in
/-- **An interior value of the block basis is at most `(dim ker τ_0)^{1/2}`**: the values `b_i(p)`
of an orthonormal basis of `ker τ_0` at a bond have `∑_i b_i(p)² ≤ 1` (Bessel), so
`∑_i |b_i(p)| ≤ (#κ)^{1/2}` (Cauchy–Schwarz). -/
theorem sum_abs_blockAxialKernel_apply_le_sqrt (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (p : BlockBond ι L) :
    ∑ i, |(b i : EuclideanSpace ℝ (BlockBond ι L)) p| ≤ √(Fintype.card κ) := by
  classical
  have hB : ∑ i, (b i : EuclideanSpace ℝ (BlockBond ι L)) p ^ 2 ≤ 1 := by
    have h := (b.orthonormal.comp_linearIsometry
      (blockAxialKernel ι L).subtypeₗᵢ).sum_inner_products_le (s := univ)
        (x := EuclideanSpace.single p (1 : ℝ))
    simpa [EuclideanSpace.inner_single_right] using h
  have hCS := sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun i ↦ |(b i : EuclideanSpace ℝ (BlockBond ι L)) p|)
  simp only [card_univ, sq_abs] at hCS
  exact (le_abs_self _).trans (Real.abs_le_sqrt (hCS.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hB)))

/-- **The rows of the basis**: `∑_Υ |E(l, Υ)| ≤ max(1, (#κ)^{1/2})`; an interior link sees the
block basis of its block, a face link at most its own point mass. -/
theorem sum_abs_sliceBasis_le_max_sqrt (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ∑ Υ, |sliceBasis N b l Υ| ≤ max 1 √(Fintype.card κ) := by
  classical
  rw [Fintype.sum_sum_type]
  rcases exists_blockLink_eq_or_isFaceLink hL l with ⟨y, p, rfl⟩ | hf
  · have h2 : ∀ f : NoncentralFace ι L N, sliceBasis N b (blockLink L N y p) (.inr f) = 0 :=
      fun f ↦ by
        rw [sliceBasis_apply_inr, ite_eq_right_iff]
        intro h
        exact absurd (h ▸ f.2.1) (not_isFaceLink_blockLink y p)
    simp only [h2, abs_zero, sum_const_zero, add_zero, sliceBasis_apply_inl,
      blockLinkMatrix_mulVec_blockLink, Fintype.sum_prod_type]
    rw [sum_eq_single y (fun y' _ hy' ↦ sum_eq_zero fun i _ ↦ by
      simp [blockBasisMatrix, Ne.symm hy']) (fun h ↦ absurd (mem_univ _) h)]
    simp only [blockBasisMatrix, ↓reduceIte]
    exact (sum_abs_blockAxialKernel_apply_le_sqrt b p).trans (le_max_right _ _)
  · have h1 : ∀ c, sliceBasis N b l (.inl c) = 0 := fun c ↦ by
      rw [sliceBasis_apply_inl, blockLinkMatrix_mulVec_of_isFaceLink _ hf]
    have hF := faceMatrix_mulVec (ι := ι) (L := L) (N := N) (fun _ ↦ 1) l
    simp only [mulVec, dotProduct, faceMatrix, mul_one] at hF
    simp only [h1, abs_zero, sum_const_zero, zero_add, sliceBasis_apply_inr]
    calc ∑ f : NoncentralFace ι L N, |if f.1 = l then (1 : ℝ) else 0|
        = ∑ f : NoncentralFace ι L N, if f.1 = l then (1 : ℝ) else 0 :=
          sum_congr rfl fun f _ ↦ by split_ifs <;> simp
      _ ≤ 1 := by rw [hF]; split_ifs <;> norm_num
      _ ≤ _ := le_max_left _ _

/-- **The basis vanishes on the central links**: they are face links, and not noncentral. -/
theorem sliceBasis_centralLink (hL : Odd L) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (c : LatticeLink (ι → ZMod N) ι) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    sliceBasis N b (centralLink L N c) Υ = 0 := by
  rcases Υ with q | f
  · rw [sliceBasis_apply_inl, blockLinkMatrix_mulVec_of_isFaceLink _ (isFaceLink_centralLink hL c)]
  · rw [sliceBasis_apply_inr, ite_eq_right_iff]
    intro h
    exact absurd (h ▸ centralLink_mem_centralLinks c) f.2.2

/-- **The coordinate map on the rows**, any `d`:
`∑_Υ |(C_link E)(l, Υ)| ≤ L^d max(1, (#κ)^{1/2})`.
Off the central links `C_link E = E`; on the central link of `c`, `E` vanishes and
`(C_link E)(b_c, ·) = -L^{d-1} (Q E)(c, ·)`, `Q` having nonnegative entries summing to `L` on a
row. -/
theorem sum_abs_sliceCoordinate_mul_sliceBasis_apply_le (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ∑ Υ, |(sliceCoordinate ι L N * sliceBasis N b) l Υ| ≤
      (L : ℝ) ^ Fintype.card ι * max 1 √(Fintype.card κ) := by
  set R := max 1 √(Fintype.card κ)
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) L N)
  have hR := sum_abs_sliceBasis_le_max_sqrt (N := N) hL b
  have hLd : (1 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  have hCE : sliceCoordinate ι L N * sliceBasis N b = sliceBasis N b -
      ((L : ℝ) ^ Fintype.card ι / L) • (centralLift ι L N * (Q * sliceBasis N b)) := by
    rw [sliceCoordinate_eq hL, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  by_cases hl : l ∈ centralLinks ι L N
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hl
    have hrow : ∀ Υ, (sliceCoordinate ι L N * sliceBasis N b) (centralLink L N c) Υ =
          -((L : ℝ) ^ Fintype.card ι / L * ∑ l', Q c l' * sliceBasis N b l' Υ) := fun Υ ↦ by
      rw [hCE, Matrix.sub_apply, Matrix.smul_apply, sliceBasis_centralLink hL, Matrix.mul_apply,
        smul_eq_mul, zero_sub]
      simp only [centralLift_apply_centralLink hL, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_univ, ↓reduceIte, Matrix.mul_apply]
    simp only [hrow, abs_neg, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι / L)]
    rw [← mul_sum]
    calc (L : ℝ) ^ Fintype.card ι / L * ∑ Υ, |∑ l', Q c l' * sliceBasis N b l' Υ|
        ≤ (L : ℝ) ^ Fintype.card ι / L * ∑ l', Q c l' * R := by
          gcongr
          calc ∑ Υ, |∑ l', Q c l' * sliceBasis N b l' Υ|
              ≤ ∑ Υ, ∑ l', Q c l' * |sliceBasis N b l' Υ| :=
                sum_le_sum fun Υ _ ↦ (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl
                  fun l' _ ↦ by rw [abs_mul, abs_of_nonneg
                    (toMatrix'_torusLineAverage_apply_nonneg c l')]))
            _ = ∑ l', Q c l' * ∑ Υ, |sliceBasis N b l' Υ| := by
                rw [sum_comm]; simp only [mul_sum]
            _ ≤ ∑ l', Q c l' * R := sum_le_sum fun l' _ ↦
                mul_le_mul_of_nonneg_left (hR l') (toMatrix'_torusLineAverage_apply_nonneg c l')
      _ = (L : ℝ) ^ Fintype.card ι * R := by
          have hQ1 : ∑ l', Q c l' = L := by
            have h := congrFun (LinearMap.toMatrix'_mulVec (torusLineAverage L N)
              fun _ ↦ (1 : ℝ)) c
            simp only [mulVec, dotProduct, mul_one] at h
            rw [h, torusLineAverage_const, mul_one]
          rw [← sum_mul, hQ1]
          have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
          field_simp
  · have hrow : ∀ Υ, (sliceCoordinate ι L N * sliceBasis N b) l Υ = sliceBasis N b l Υ :=
      fun Υ ↦ by
      rw [hCE, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
      simp only [centralLift_apply_of_notMem hl, zero_mul, sum_const_zero, smul_zero, sub_zero]
    simp only [hrow]
    exact (hR l).trans (le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) hLd)

omit [NeZero L] in
/-- **The dimension of `ker τ_0` at `d = 3`**: `dim ker τ_0 = 2 L³ - 3 L² + 1`, from
`rank τ_0 = L³ - 1` (`finrank_range_blockAxialAverage`) and `3 L² (L - 1)` bonds. -/
theorem finrank_blockAxialKernel_fin_three (hL : Odd L) :
    Module.finrank ℝ (blockAxialKernel (Fin 3) L) + 3 * L ^ 2 = 2 * L ^ 3 + 1 := by
  have h := finrank_blockAxialKernel (ι := Fin 3) hL
  rw [card_blockBonds hL, Fintype.card_fin] at h
  have hL1 : 1 ≤ L := hL.pos
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL1
  norm_num at h
  zify [hL1, hL3] at h ⊢
  linear_combination h

/-- **[MB1, eq:photon-coordinate-estimates], first bound, on the rows** (`d = 3`):
`∑_Υ |(C_link E)(l, Υ)| ≤ c_C = 3 L^{9/2}`. The row bound `L³ max(1, (dim ker τ_0)^{1/2})` of
`sum_abs_sliceCoordinate_mul_sliceBasis_apply_le` with `dim ker τ_0 ≤ 2 L³`
(`finrank_blockAxialKernel_fin_three`) gives `2^{1/2} L^{9/2}`. -/
theorem sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (l : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3)) :
    ∑ Υ, |(sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ| ≤ 3 * (L : ℝ) ^ (9 / 2 : ℝ) := by
  refine (sum_abs_sliceCoordinate_mul_sliceBasis_apply_le hL b l).trans ?_
  have hD := finrank_blockAxialKernel_fin_three (L := L) hL
  rw [Module.finrank_eq_card_basis b.toBasis] at hD
  have hD' : (Fintype.card κ : ℝ) + 3 * (L : ℝ) ^ 2 = 2 * (L : ℝ) ^ 3 + 1 := by exact_mod_cast hD
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  set t := √(L : ℝ) with ht
  have ht2 : t ^ 2 = L := Real.sq_sqrt hL0
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hL1
  have h92 : (L : ℝ) ^ (9 / 2 : ℝ) = t ^ 9 := by
    rw [show (9 / 2 : ℝ) = ((9 : ℕ) : ℝ) / 2 by norm_num, Real.rpow_div_two_eq_sqrt _ hL0,
      Real.rpow_natCast]
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
  have hmax : max 1 √(Fintype.card κ) ≤ 3 / 2 * t ^ 3 := by
    refine max_le (by linarith) ?_
    rw [Real.sqrt_le_left (by positivity)]
    have : (L : ℝ) ^ 3 = (t ^ 3) ^ 2 := by rw [← ht2]; ring
    nlinarith
  rw [Fintype.card_fin, h92, ← ht2]
  calc (t ^ 2) ^ 3 * max 1 √(Fintype.card κ) ≤ (t ^ 2) ^ 3 * (3 / 2 * t ^ 3) := by gcongr
    _ ≤ 3 * t ^ 9 := by nlinarith [pow_nonneg (zero_le_one.trans ht1) 9]

/-- **[MB1, eq:photon-coordinate-estimates], first bound** (`d = 3`): `‖C z‖_∞ ≤ c_C sup_Υ |z(Υ)|`,
`c_C = 3 L^{9/2}`, `C = C_link E`, for complex coordinates `z`. -/
theorem norm_sliceCoordinate_mul_sliceBasis_map_mulVec_le (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {z : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℂ} {V : ℝ} (hV : 0 ≤ V)
    (hz : ∀ Υ, ‖z Υ‖ ≤ V) (l : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3)) :
    ‖((sliceCoordinate (Fin 3) L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ z) l‖ ≤
      3 * (L : ℝ) ^ (9 / 2 : ℝ) * V := by
  calc ‖((sliceCoordinate (Fin 3) L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ z) l‖
      ≤ ∑ Υ, |(sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ| * V := by
        rw [mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (sum_le_sum fun Υ _ ↦ ?_)
        rw [norm_mul, map_apply, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hz Υ) (abs_nonneg _)
    _ = (∑ Υ, |(sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ|) * V := by rw [sum_mul]
    _ ≤ _ := by gcongr; exact sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three hL b l

end CoordinateNorm

end LatticeGauge.Abelian
