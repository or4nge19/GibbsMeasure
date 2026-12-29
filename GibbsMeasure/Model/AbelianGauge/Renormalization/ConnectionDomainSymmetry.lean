/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLattice

/-!
# The lattice symmetries preserve the connection domains

[RN1, RNM1.tex:599–601]: "Coordinate sign changes and `M` translations preserve [the domains].
Their derivative and Hölder norms are preserved, with a possible reversal of a bond and
translation of its base point." The local norms read only the cells in the region
(RNM1.tex:352, `IsLocallyRegular`), so a symmetry carries the local norms on `S` to those on its
image.

* `inv_smul_add_single`, `connectionAct_apply_mk`: `(g B)⟨y, μ⟩ = ε_μ B⟨w, σ⁻¹ μ⟩` with `w` the
  lower end point of the preimage bond (`lowerCorner`), `ε_μ = ±1` the orientation sign.
* `IsLocallyRegular.connectionAct`: the three local norms on `S` of `B` are those of `g B` on
  `g S`; `IsDifferenceBounded.connectionAct`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (eq:connection-domains and the paragraph after it), §2.2.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

section Action

variable {N : ℕ}

/-- The image of a unit step under the inverse of a lattice symmetry: `g⁻¹ (y + e_μ) =
g⁻¹ y + ε_μ e_{σ⁻¹ μ}`, `σ = g.right.right`, `ε_μ = g.right.left μ`. -/
theorem inv_smul_add_single (g : AffineSignedPerm (Fin 3)) (y : Fin 3 → ZMod N) (μ : Fin 3) :
    g⁻¹ • (y + Pi.single μ 1) = g⁻¹ • y +
      ((g.right.left μ : ℤ) : ZMod N) • Pi.single (g.right.right⁻¹ μ) 1 := by
  rw [inv_smul_eq_iff]
  obtain ⟨x, rfl⟩ : ∃ x, y = g • x := ⟨g⁻¹ • y, (smul_inv_smul g y).symm⟩
  rw [inv_smul_smul, AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, smul_add, smul_comm,
    SignedPerm.smul_single, add_assoc]
  congr 2
  have hσ : g.right.right (g.right.right⁻¹ μ) = μ := by simp
  rw [hσ]
  ext i
  rcases eq_or_ne i μ with rfl | hi
  · rcases Int.units_eq_one_or (g.right.left i) with h | h <;> simp [h, Units.smul_def]
  · simp [Pi.single_eq_of_ne hi]

/-- **The lattice symmetry of a bond field on a bond**: `(g B)⟨y, μ⟩ = ε_μ B⟨w, σ⁻¹ μ⟩`, where
`w = g⁻¹ y` if the bond keeps its orientation (`ε_μ = 1`) and `w = g⁻¹ (y + e_μ)` if it is
reversed: `w` is the lower end point of the preimage bond. -/
theorem connectionAct_apply_mk (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (y : Fin 3 → ZMod N) (μ : Fin 3) :
    connectionAct g B ⟨y, μ⟩ = ((g.right.left μ : ℤ) : ℂ) *
      B ⟨if g.right.left μ = 1 then g⁻¹ • y else g⁻¹ • (y + Pi.single μ 1),
        g.right.right⁻¹ μ⟩ := by
  have hσ : g.right.right (g.right.right.symm μ) = μ := Equiv.apply_symm_apply _ _
  simp only [connectionAct, LinearMap.coe_mk, AddHom.coe_mk, linkMap, Equiv.coe_fn_symm_mk, hσ,
    MulAction.toPerm_symm_apply]
  split_ifs <;> rfl

/-- **The lower corner of the preimage cell**: for the cell spanned by `e_α, e_μ` at `z`, the
site `g⁻¹ z - δ_α e_{σ⁻¹ α} - δ_μ e_{σ⁻¹ μ}`, `δ = 0` on a kept and `1` on a reversed orientation;
the preimage cell is the cell spanned by `e_{σ⁻¹ α}, e_{σ⁻¹ μ}` at it (`cellCorner_mem`). -/
def cellCorner (g : AffineSignedPerm (Fin 3)) (z : Fin 3 → ZMod N) (α μ : Fin 3) :
    Fin 3 → ZMod N :=
  g⁻¹ • z - (if g.right.left α = 1 then 0 else Pi.single (g.right.right⁻¹ α) 1) -
    (if g.right.left μ = 1 then 0 else Pi.single (g.right.right⁻¹ μ) 1)

/-- **The preimage cell**: the four sites `w, w + e_β, w + e_ν, w + e_β + e_ν` of the cell at the
lower corner `w = cellCorner g z α μ` (`β = σ⁻¹ α`, `ν = σ⁻¹ μ`) are the preimages of the four
sites `z, z + e_α, z + e_μ, z + e_α + e_μ`; so a property of the latter holds for the former. -/
theorem cellCorner_mem (g : AffineSignedPerm (Fin 3)) (z : Fin 3 → ZMod N) (α μ : Fin 3)
    {P : (Fin 3 → ZMod N) → Prop} (h0 : P (g⁻¹ • z)) (hα : P (g⁻¹ • (z + Pi.single α 1)))
    (hμ : P (g⁻¹ • (z + Pi.single μ 1)))
    (hαμ : P (g⁻¹ • (z + Pi.single α 1 + Pi.single μ 1))) :
    P (cellCorner g z α μ) ∧ P (cellCorner g z α μ + Pi.single (g.right.right⁻¹ α) 1) ∧
      P (cellCorner g z α μ + Pi.single (g.right.right⁻¹ μ) 1) ∧
      P (cellCorner g z α μ + Pi.single (g.right.right⁻¹ α) 1 +
        Pi.single (g.right.right⁻¹ μ) 1) := by
  rw [inv_smul_add_single] at hα hμ
  rw [inv_smul_add_single, inv_smul_add_single] at hαμ
  unfold cellCorner
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or (g.right.left α) with ha | ha <;>
    rcases Int.units_eq_one_or (g.right.left μ) with hm | hm <;>
    simp only [ha, hm, hne, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
      neg_smul, ↓reduceIte, sub_zero, ← sub_eq_add_neg] at h0 hα hμ hαμ ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | (convert h0 using 1 <;> abel1)
    | (convert hα using 1 <;> abel1)
    | (convert hμ using 1 <;> abel1)
    | (convert hαμ using 1 <;> abel1)

/-- **The forward differences of `g B`** on the cell at `z` spanned by `e_α, e_μ` are, up to the
orientation signs, those of `B` on the preimage cell at its lower corner `w = cellCorner g z α μ`:
`(g B)⟨z + e_α, μ⟩ - (g B)⟨z, μ⟩ = ε_α ε_μ (B⟨w + e_β, ν⟩ - B⟨w, ν⟩)`. -/
theorem connectionAct_add_single_sub (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (z : Fin 3 → ZMod N) (α μ : Fin 3) :
    connectionAct g B ⟨z + Pi.single α 1, μ⟩ - connectionAct g B ⟨z, μ⟩ =
      ((g.right.left α : ℤ) : ℂ) * ((g.right.left μ : ℤ) : ℂ) *
        (B ⟨cellCorner g z α μ + Pi.single (g.right.right⁻¹ α) 1, g.right.right⁻¹ μ⟩ -
          B ⟨cellCorner g z α μ, g.right.right⁻¹ μ⟩) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [connectionAct_apply_mk, connectionAct_apply_mk]
  unfold cellCorner
  simp only [inv_smul_add_single]
  rcases Int.units_eq_one_or (g.right.left α) with ha | ha <;>
    rcases Int.units_eq_one_or (g.right.left μ) with hm | hm <;>
    simp only [ha, hm, hne, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
      neg_smul, ↓reduceIte, sub_zero, ← sub_eq_add_neg, one_mul, neg_neg,
      neg_sub, mul_one, neg_mul, sub_add_cancel] <;>
    abel_nf

/-- The corner moves with the cell: `cellCorner g (z + v) α μ = cellCorner g z α μ + g⁻¹ v`
(the linear part). -/
theorem cellCorner_add (g : AffineSignedPerm (Fin 3)) (z v : Fin 3 → ZMod N) (α μ : Fin 3) :
    cellCorner g (z + v) α μ = cellCorner g z α μ + g.right⁻¹ • v := by
  unfold cellCorner
  rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, smul_add, SemidirectProduct.inv_right]
  abel

/-- An orientation sign has norm one. -/
theorem norm_intCast_units (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- Two orientation signs do not change a norm: `‖w (u v z)‖ = ‖w z‖`. -/
theorem norm_mul_units_mul (u v : ℤˣ) (w z : ℂ) :
    ‖w * (((u : ℤ) : ℂ) * ((v : ℤ) : ℂ) * z)‖ = ‖w * z‖ := by
  rw [mul_left_comm w, norm_mul (((u : ℤ) : ℂ) * ((v : ℤ) : ℂ)), norm_mul, norm_intCast_units,
    norm_intCast_units, one_mul, one_mul]

/-- The signed permutations are isometries of the sup norm of `ℤ^ι`. -/
theorem norm_signedPerm_smul (r : SignedPerm (Fin 3)) (x : Fin 3 → ℤ) : ‖r • x‖ = ‖x‖ := by
  have key : ∀ (r : SignedPerm (Fin 3)) (x : Fin 3 → ℤ), ‖r • x‖ ≤ ‖x‖ := fun r x ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      rw [SignedPerm.smul_apply]
      rcases Int.units_eq_one_or (r.left i) with h | h <;>
        simp only [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
          norm_neg] <;> exact norm_le_pi_norm x _
  refine le_antisymm (key r x) ?_
  calc ‖x‖ = ‖r⁻¹ • r • x‖ := by rw [inv_smul_smul]
    _ ≤ ‖r • x‖ := key _ _

end Action

section Norms

variable {N n : ℕ} {θ t₁ t₂ t₃ : ℝ}

/-- **The local norms are carried by the lattice symmetries** ([RN1, RNM1.tex:599–601]: the
derivative and Hölder norms are preserved, with a possible reversal of a bond and translation of
its base point): if `B` has the bounds `t₁, t₂, t₃` on the cells in `S`, then `g B` has them on
the cells in `g S = {y | g⁻¹ y ∈ S}`. -/
theorem _root_.LatticeGauge.Abelian.IsLocallyRegular.connectionAct {S : Set (Fin 3 → ZMod N)}
    {B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (h : IsLocallyRegular n S θ t₁ t₂ t₃ B)
    (g : AffineSignedPerm (Fin 3)) :
    IsLocallyRegular n {y | g⁻¹ • y ∈ S} θ t₁ t₂ t₃ (Extraction.connectionAct g B) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hy hyμ
    rw [connectionAct_apply_mk, norm_mul, norm_intCast_units, one_mul]
    rw [inv_smul_add_single] at hyμ
    rcases Int.units_eq_one_or (g.right.left μ) with hm | hm
    · simp only [hm, ↓reduceIte, Units.val_one, Int.cast_one, one_smul] at hyμ ⊢
      exact h1 _ hy _ hyμ
    · simp only [hm, hne, ↓reduceIte] at hyμ ⊢
      rw [inv_smul_add_single, hm] at ⊢
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        ← sub_eq_add_neg] at hyμ ⊢
      exact h1 _ hyμ _ (by rwa [sub_add_cancel])
  · obtain ⟨m0, m1, m2, m3⟩ := cellCorner_mem (P := (· ∈ S)) g y α μ hy hyα hyμ hyαμ
    rw [connectionAct_add_single_sub, norm_mul_units_mul]
    exact h2 _ m0 _ m1 _ m2 m3
  · simp only [Set.mem_ofPred_eq] at hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ
    obtain ⟨m0, m1, m2, m3⟩ := cellCorner_mem (P := (· ∈ S)) g y α μ hy hyα hyμ hyαμ
    obtain ⟨m4, m5, m6, m7⟩ := cellCorner_mem (P := (· ∈ S)) g _ α μ hyr hyrα hyrμ hyrαμ
    set r' : Fin 3 → ℤ := g.right⁻¹ • r with hr'
    have hcast : g.right⁻¹ • (fun σ ↦ (r σ : ZMod N)) = fun σ ↦ (r' σ : ZMod N) := by
      have := SignedPerm.comp_smul (Int.castAddHom (ZMod N)) g.right⁻¹ r
      simp only [Int.coe_castAddHom] at this
      exact this.symm
    rw [cellCorner_add, hcast] at m4 m5 m6 m7
    have hr'n : ‖r'‖ = ‖r‖ := norm_signedPerm_smul _ r
    rw [connectionAct_add_single_sub, connectionAct_add_single_sub, cellCorner_add, hcast,
      show ∀ c D₁ D₀ : ℂ, (n : ℂ) * (c * D₁) - n * (c * D₀) = 1 * (c * (n * D₁ - n * D₀)) from
        fun _ _ _ ↦ by ring, norm_mul_units_mul, one_mul, ← hr'n]
    exact h3 _ r' _ _ (hr'n ▸ hr) m0 m1 m4 m5 m2 m3 m6 m7

/-- **`𝔛_k`-bounds are carried by the lattice symmetries.** -/
theorem IsDifferenceBounded.connectionAct {C : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}
    (h : IsDifferenceBounded n t₁ t₂ C) (g : AffineSignedPerm (Fin 3)) :
    IsDifferenceBounded n t₁ t₂ (connectionAct g C) :=
  ⟨fun y μ ↦ by
    rw [connectionAct_apply_mk, norm_mul, norm_intCast_units, one_mul]
    exact h.1 _ _,
  fun y α μ ↦ by
    rw [connectionAct_add_single_sub, norm_mul_units_mul]
    exact h.2 _ _ _⟩

/-- **A moved gradient is the gradient of the moved potential**:
`g (∇ν) = ∇(ν ∘ g⁻¹)`. -/
theorem connectionAct_gradient (g : AffineSignedPerm (Fin 3)) (ν : (Fin 3 → ZMod N) → ℝ) :
    connectionAct g (fun l ↦ (gradient (Pi.single · 1) ν l : ℂ)) =
      fun l ↦ (gradient (Pi.single · 1) (fun y ↦ ν (g⁻¹ • y)) l : ℂ) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  funext ⟨y, μ⟩
  rw [connectionAct_apply_mk]
  simp only [gradient_apply, LatticeLink.target]
  rw [inv_smul_add_single]
  rcases Int.units_eq_one_or (g.right.left μ) with hm | hm
  · simp [hm]
  · simp only [hm, hne, ↓reduceIte, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_smul, one_smul, ← sub_eq_add_neg, sub_add_cancel]
    push_cast
    ring

/-- A moved real field is real. -/
theorem im_connectionAct_eq_zero (g : AffineSignedPerm (Fin 3))
    {B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (h : ∀ l, (B l).im = 0)
    (l : LatticeLink (Fin 3 → ZMod N) (Fin 3)) : (connectionAct g B l).im = 0 := by
  obtain ⟨y, μ⟩ := l
  rw [connectionAct_apply_mk, Complex.mul_im, h, mul_zero, Complex.intCast_im, zero_mul,
    add_zero]

end Norms

section Gauge

variable {n N : ℕ} {M : ℕ} {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}

/-- **The split gauge bounds are carried by a lattice symmetry that maps the enlarged cubes into
enlarged cubes** ([RN1, RNM1.tex:599–601]): the global summand keeps its bounds, the real summand
stays real, and on the enlarged cube `□†(z₀)` the moved field has the moved representative
`g (B₀ - ∇ν) = g B₀ - ∇(ν ∘ g⁻¹)` of the cube `□†(z₁) ⊇ g⁻¹ □†(z₀)`. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.connectionAct
    {B : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ}
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) (g : AffineSignedPerm (Fin 3))
    (hg : ∀ z₀ : Fin 3 → ZMod N, ∃ z₁ : Fin 3 → ZMod N, ∀ y ∈ enlargedCube n N M z₀ R,
      g⁻¹ • y ∈ enlargedCube n N M z₁ R) :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ (Extraction.connectionAct g B) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, hloc⟩ := h
  refine ⟨Extraction.connectionAct g B₀, Extraction.connectionAct g B₁, by rw [hB, map_add],
    im_connectionAct_eq_zero g hre,
    (hB₁.connectionAct g).mono (fun _ _ ↦ Set.mem_univ _) le_rfl le_rfl le_rfl, fun z₀ ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := hg z₀
  obtain ⟨ν, hν⟩ := hloc z₁
  refine ⟨fun y ↦ ν (g⁻¹ • y), ?_⟩
  have e : (fun l ↦ Extraction.connectionAct g B₀ l -
      (gradient (Pi.single · 1) (fun y ↦ ν (g⁻¹ • y)) l : ℂ)) =
      Extraction.connectionAct g (fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ)) := by
    funext l
    have hgr := congrFun (connectionAct_gradient g ν) l
    rw [show (fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ)) =
      B₀ - fun l ↦ (gradient (Pi.single · 1) ν l : ℂ) from rfl, map_sub, Pi.sub_apply, hgr]
  rw [e]
  exact (hν.connectionAct g).mono hz₁ le_rfl le_rfl le_rfl

end Gauge

section Blocks

open AffineSignedPerm

variable {n N M K : ℕ}

/-- **A block symmetry of the `M`-cubes permutes the blocks of side `n`**: for odd `n` and `M`,
the block of `blockSymm (n M) r a • x` is `blockSymm M r a` of the block of `x`
(`blockSymm_mul_eq`, `cubeIndex_blockSymm_smul`). -/
theorem torusBlockIndex_blockSymm_smul [NeZero n] [NeZero N] (hn : Odd n) (hM : Odd M)
    (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ) (x : Fin 3 → ZMod (n * N)) :
    torusBlockIndex n N (blockSymm (n * M) r a • x) = blockSymm M r a • torusBlockIndex n N x := by
  rw [mul_comm n M, blockSymm_mul_eq hn hM, ← blockSymm_one_fineTranslation M r a]
  exact cubeIndex_blockSymm_smul hn rfl r _ x

/-- The centre block of an `M`-cube is the block centre of side `M` of its cube index, for odd
`M`. -/
theorem cubeCentre_eq_torusBlockCenter [NeZero K] (hM : Odd M) (z : Fin 3 → ZMod (M * K)) :
    cubeCentre M z = torusBlockCenter M K (cubeIndex M K z) := by
  have hM0 : 0 < M := hM.pos
  have : NeZero (M * K) := ⟨Nat.mul_ne_zero hM0.ne' (NeZero.ne K)⟩
  have h2 : (M - 1) / 2 = M / 2 := by
    obtain ⟨k, rfl⟩ := hM
    omega
  funext σ
  simp only [cubeCentre, torusBlockCenter, cubeIndex]
  have hlt : (z σ).val / M < K := by
    rw [Nat.div_lt_iff_lt_mul hM0]
    exact (ZMod.val_lt _).trans_eq (Nat.mul_comm _ _)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, h2,
    show (z σ).val / M * M = M * ((z σ).val / M) from Nat.mul_comm _ _]

/-- **A block symmetry of side `M` moves the centre blocks of the `M`-cubes**, for odd `M`. -/
theorem cubeCentre_blockSymm_smul [NeZero M] [NeZero K] (hM : Odd M) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) (z : Fin 3 → ZMod (M * K)) :
    cubeCentre M (blockSymm M r a • z) = blockSymm M r a • cubeCentre M z := by
  rw [cubeCentre_eq_torusBlockCenter hM, cubeCentre_eq_torusBlockCenter hM,
    cubeIndex_blockSymm_smul hM rfl, blockSymm_smul_torusBlockCenter]

/-- **The lattice symmetries are isometries of the block distance**: the sup norm of the
shortest offsets of `G b` from `G c` is that of `b` from `c`. -/
theorem norm_valMinAbs_smul_sub_smul (G : AffineSignedPerm (Fin 3)) (b c : Fin 3 → ZMod N) :
    ‖fun σ ↦ ((G • b) σ - (G • c) σ).valMinAbs‖ = ‖fun σ ↦ (b σ - c σ).valMinAbs‖ := by
  have key (σ : Fin 3) : ‖((G • b) σ - (G • c) σ).valMinAbs‖ =
      ‖(b (G.right.right⁻¹ σ) - c (G.right.right⁻¹ σ)).valMinAbs‖ := by
    rw [AffineSignedPerm.smul_apply, AffineSignedPerm.smul_apply, add_sub_add_left_eq_sub,
      SignedPerm.smul_apply, SignedPerm.smul_apply, ← smul_sub, Int.norm_eq_abs,
      Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    rcases Int.units_eq_one_or (G.right.left σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, ZMod.natAbs_valMinAbs_neg]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun σ ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun τ ↦ ?_)
  · rw [key]
    exact norm_le_pi_norm (fun σ ↦ (b σ - c σ).valMinAbs) _
  · have := key (G.right.right τ)
    have hτ : G.right.right⁻¹ (G.right.right τ) = τ := by simp
    rw [hτ] at this
    rw [← this]
    exact norm_le_pi_norm (fun σ ↦ ((G • b) σ - (G • c) σ).valMinAbs) _

/-- **A block symmetry carries an enlarged cube onto an enlarged cube**: for odd `n`, `M` and
`M K = N`, the preimage under `g = blockSymm (n M) r a` of a site of `□†(z₀)` lies in
`□†(G⁻¹ z₀)`, `G = blockSymm M r a`. -/
theorem inv_smul_mem_enlargedCube [NeZero n] [NeZero M] [NeZero K] (hn : Odd n) (hM : Odd M)
    (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ) (z₀ : Fin 3 → ZMod (M * K)) {R : ℝ}
    {y : Fin 3 → ZMod (n * (M * K))} (hy : y ∈ enlargedCube n (M * K) M z₀ R) :
    (blockSymm (n * M) r a)⁻¹ • y ∈
      enlargedCube n (M * K) M ((blockSymm M r a)⁻¹ • z₀) R := by
  have hy' : y = blockSymm (n * M) r a • ((blockSymm (n * M) r a)⁻¹ • y) :=
    (smul_inv_smul _ y).symm
  have hz : z₀ = blockSymm M r a • ((blockSymm M r a)⁻¹ • z₀) := (smul_inv_smul _ z₀).symm
  unfold enlargedCube torusBlockBall at hy ⊢
  rw [Set.mem_ofPred_eq] at hy ⊢
  rw [hy', hz, torusBlockIndex_blockSymm_smul hn hM, cubeCentre_blockSymm_smul hM,
    norm_valMinAbs_smul_sub_smul] at hy
  exact hy

end Blocks

section Domain

open AffineSignedPerm

variable {n N M : ℕ} {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}

/-- **The connection domain is invariant under a lattice symmetry that maps the enlarged cubes
into enlarged cubes.** -/
theorem connectionPairAct_mem_connectionDomain_of (g : AffineSignedPerm (Fin 3))
    (hg : ∀ z₀ : Fin 3 → ZMod N, ∃ z₁ : Fin 3 → ZMod N, ∀ y ∈ enlargedCube n N M z₀ R,
      g⁻¹ • y ∈ enlargedCube n N M z₁ R)
    {ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    connectionPairAct g ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  obtain ⟨⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, b₁, hb₁, b₂, hb₂, b₃, hb₃, hA⟩,
    ⟨c₁, hc₁, c₂, hc₂, hC⟩⟩ := hζ
  exact ⟨⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, b₁, hb₁, b₂, hb₂, b₃, hb₃, hA.connectionAct g hg⟩,
    ⟨c₁, hc₁, c₂, hc₂, hC.connectionAct g⟩⟩

/-- **[RN1, RNM1.tex:599–601]: the coordinate sign changes and the `M` translations preserve the
connection domain `R̃_k × 𝔛_k`**: for odd `n` and `M` and `M K = N`, every block symmetry
`blockSymm (n M) r a` of the `M`-cubes (any signed permutation `r`, a superset of RN1's sign
changes) maps `connectionDomain` into itself. -/
theorem connectionPairAct_blockSymm_mem_connectionDomain {K : ℕ} [NeZero n] [NeZero M] [NeZero K]
    (hn : Odd n) (hM : Odd M) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    {ζ : (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain n (M * K) M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    connectionPairAct (blockSymm (n * M) r a) ζ ∈
      connectionDomain n (M * K) M R θ θ₁ θ₂ θ₃ t₁ t₂ :=
  connectionPairAct_mem_connectionDomain_of _
    (fun z₀ ↦ ⟨_, fun _ hy ↦ inv_smul_mem_enlargedCube hn hM r a z₀ hy⟩) hζ

end Domain

end AbelianGauge.Extraction
