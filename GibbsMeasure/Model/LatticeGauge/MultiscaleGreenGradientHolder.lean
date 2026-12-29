/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitness

/-!
# Transported Hölder bounds of the covariant gradient of a colour field

For a colour field `v` on a multiscale geometry of the torus, at a background `U` whose plaquettes
are within `κ₀ ℓ(p)⁻²` of `1`, pointwise bounds of the value, of the covariant gradient and of the
covariant Laplacian `Dᴴ D v` give a transported Hölder bound of the covariant gradient `D_μ v` at
the scale of an observation site. The engine is the plaquette-only local bound on every torus
(`norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift`); unlike the `1`-form case
(`exists_norm_pathHolonomy_covariantDiff_component_sub_le`) no curvature term enters, and no
bound on the growth of the layers is used.

* `exists_norm_pathHolonomy_covariantDiff_sub_le`: for an observation radius `R` there are
  `ε₀ > 0`, `C ≥ 0` (from `d`, the colours and `R` only) such that, if `L² κ₀ ≤ ε₀`,
  `‖T_w (D_μ v)(x_w) - (D_μ v)(x)‖ ≤ Q e E ℓ(y)^{1-γ} |w|^γ` for `x` within `R ℓ(y)` of `y` and
  `|w| ≤ ℓ(y)`, `Q` explicit, `e = e^{r (r_* L + 2 d)}`, `E = e^{-r D(r(y), c)}`;
* `exists_norm_pathHolonomy_smul_covariantDiff_sub_le`: the same for the product with a scalar `ζ`
  supported within `R ℓ(y)` of `y`, at every site and for every word,
  `≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`;
* `norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two`: the scalar mass
  `Qᴴ W_a Q` of a cell kernel of contractions at weight two,
  `‖(Qᴴ W_a Q v)(x)‖ ≤ a N e^{-r D(r(x), c)}` when `‖v(z)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}`;
* `conjTranspose_mul_torusDiffMatrix_mulVec_inv_multiscaleOperatorW_eq`: for `B_W = Dᴴ D + Qᴴ W Q`
  invertible, `Dᴴ D (B_W⁻¹ f) = f - Qᴴ W Q (B_W⁻¹ f)`;
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le` (REDUCTION of the
  first entry of (3.43) of T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, for `G′`, premises named):
  the cut bound at `v = G′ f` for the scalar operator `G′ = (Dᴴ D + Qᴴ W_a Q)⁻¹` of an averaging
  kernel within `δ` of the axial cell sum with a cell lower bound, `f` on one cell, the value and
  gradient bounds of `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` and the three
  lemmas above.

Two joint examples at a curved background close the file, for the last theorem and for
`exists_norm_pathHolonomy_smul_covariantDiff_sub_le`: depth `1` with the constant domains, the
field of one flux quantum, nonzero data (the axial transports as the kernel and the indicator of
one cell as the source; a colour field at one site) and the indicator of one site as the cutoff;
every premise holds there together, and the conclusion with it.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The transported Hölder bound of the covariant gradient of a colour field, near an
observation site** (the scalar form of `exists_norm_pathHolonomy_covariantDiff_component_sub_le`:
no curvature term, and no bound on the growth of the layers): for an observation radius `R` there
are `ε₀ > 0` and `C ≥ 0`, depending on `d`, the colours and `R` only, such that for every `L`,
`0 ≤ γ < 1`, torus, multiscale geometry separated by `ϱ ≥ 2 r_* L`
(`r_* = d (3 (d (R + 3) + 6) + 2)`), unitary field `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` on every
plaquette and `L² κ₀ ≤ ε₀`, and colour field `v` with `‖v(z)‖ ≤ N₂ ℓ(z)² e^{-r D(r(z), c)}`,
`‖(D v)(z, μ)‖ ≤ N₁ ℓ(z) e^{-r D(r(z), c)}` and `‖(Dᴴ D v)(z)‖ ≤ N₀ e^{-r D(r(z), c)}` (`r(z)` the
corner of `z`), at every site `x` within `R ℓ(y)` of `y` and for every word `w` from `x` of length
at most `ℓ(y)`:
`‖T_w (D_μ v)(x_w) - (D_μ v)(x)‖ ≤ Q e^{r (r_* L + 2 d)} e^{-r D(r(y), c)} ℓ(y)^{1-γ} |w|^γ`,
`Q` explicit below. The proof: `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift` at the
side `m = ℓ(y)` with `ε = L² κ₀`, the three bounds read on its box by
`layerScale_le_and_exp_neg_layerDist_layerCorner_le`, the plaquettes of the box by
`div_layerScale_sq_le_of_torusDist_le`. -/
theorem exists_norm_pathHolonomy_covariantDiff_sub_le [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) (r N₀ N₁ N₂ : ℝ), 0 ≤ r →
        0 ≤ N₁ → 0 ≤ N₂ →
        (∀ z, ‖euclideanField v z‖ ≤ N₂ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z μ, ‖euclideanField (torusDiffMatrix U *ᵥ v) (z, μ)‖ ≤
          N₁ * layerScale L k Ω z * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
        (∀ z, ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z‖ ≤
          N₀ * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
      ∀ (y x : ι → ZMod n) (w : List (ι × Bool)), torusDist y x ≤ R * layerScale L k Ω y →
        (w.length : ℝ) ≤ layerScale L k Ω y → ∀ μ : ι,
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (euclideanField (torusDiffMatrix U *ᵥ v)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          euclideanField (torusDiffMatrix U *ᵥ v) (x, μ)‖ ≤
        (32 / (1 - γ) * (N₀ +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (N₂ * (L : ℝ) ^ 2)) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) *
          layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    norm_covariantDiff_pathHolonomy_sub_le_of_plaquette_lift (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU v c r N₀
    N₁ N₂ hr hN₁ hN₂ hu hDu hΔ y x w hx hw μ ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hm1 : 1 ≤ L ^ layer k Ω y := Nat.one_le_pow _ _ hgeom.one_le
  have hmℓ : ((L ^ layer k Ω y : ℕ) : ℝ) = layerScale L k Ω y := by
    unfold layerScale
    push_cast
    rfl
  have hℓ0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hℓ1 : (1 : ℝ) ≤ layerScale L k Ω y := by rw [← hmℓ]; exact_mod_cast hm1
  have hN₀ : 0 ≤ N₀ := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans (hΔ y)) (Real.exp_pos _)
  have hrs : ((Fintype.card ι * (R + 3) : ℕ) : ℝ) + 1 ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) := by
    push_cast
    nlinarith [hd1, (Nat.cast_nonneg R : (0 : ℝ) ≤ R), mul_nonneg
      (by linarith : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1)
      (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ((R : ℝ) + 3))]
  have hball : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 → torusDist y z ≤
        ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          layerScale L k Ω y := by
    intro z hz
    rw [torusDist_comm, hmℓ] at hz
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hrs hℓ0.le]
  have hT := fun z (hz : torusDist y z ≤
      ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        layerScale L k Ω y) ↦
    layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep (Nat.cast_nonneg _) hϱ hr c hz
  -- the plaquettes of the box of the lift
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (fun ν ↦ y ν - (((Fintype.card ι * (R + 3) + 4 + 2) *
          L ^ layer k Ω y : ℕ) : ZMod n))
        (2 * ((Fintype.card ι * (R + 3) + 4 + 2) * L ^ layer k Ω y) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (L : ℝ) ^ 2 * κ₀ / ((L ^ layer k Ω y : ℕ) : ℝ) ^ 2 := by
    intro p hp
    have hd := torusDist_site_le_of_inCornerBox_sub hp
    have hd' : torusDist y p.site ≤
        ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          layerScale L k Ω y := by
      refine hd.trans ?_
      rw [← hmℓ]
      push_cast
      have hm1' : (1 : ℝ) ≤ ((L ^ layer k Ω y : ℕ) : ℝ) := by exact_mod_cast hm1
      push_cast at hm1'
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ι) (sub_nonneg.2 hm1')]
    refine (hU p).trans ?_
    rw [hmℓ]
    exact div_layerScale_sq_le_of_torusDist_le hgeom.one_le hgeom.nested hsep (Nat.cast_nonneg _)
      hϱ hd' hκ₀
  -- the value, gradient and Laplacian bounds on the balls of the lift
  have hv : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 →
      ‖euclideanField v z‖ ≤
        N₂ * (L : ℝ) ^ 2 * ((L ^ layer k Ω y : ℕ) : ℝ) ^ 2 *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hT z (hball z hz)
    have hsq : layerScale L k Ω z ^ 2 ≤ (L * layerScale L k Ω y) ^ 2 :=
      pow_le_pow_left₀ (layerScale_pos hgeom.one_le z).le h1 2
    calc ‖euclideanField v z‖ ≤ _ := hu z
      _ ≤ N₂ * (L * layerScale L k Ω y) ^ 2 *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hN₂) h2 (Real.exp_pos _).le
          (mul_nonneg hN₂ (sq_nonneg _))
      _ = _ := by rw [hmℓ]; ring
  have hDv : ∀ z ν', torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) + 1 →
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        v) (z, ν')‖ ≤
        N₁ * L * ((L ^ layer k Ω y : ℕ) : ℝ) *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z ν' hz
    obtain ⟨h1, h2⟩ := hT z (hball z hz)
    calc _ ≤ _ := hDu z ν'
      _ ≤ N₁ * (L * layerScale L k Ω y) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₁) h2 (Real.exp_pos _).le
          (mul_nonneg hN₁ (mul_nonneg (by linarith) hℓ0.le))
      _ = _ := by rw [hmℓ]; ring
  have hWv : ∀ z, torusDist z y ≤ ((Fintype.card ι * (R + 3) : ℕ) : ℝ) *
      ((L ^ layer k Ω y : ℕ) : ℝ) →
      ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
          v) z‖ ≤
        N₀ *
          Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro z hz
    obtain ⟨-, h2⟩ := hT z (hball z (hz.trans (le_add_of_nonneg_right zero_le_one)))
    calc _ ≤ _ := hΔ z
      _ ≤ N₀ * (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) :
            ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul_of_nonneg_left h2 hN₀
      _ = _ := (mul_assoc _ _ _).symm
  have key := H γ hγ0 hγ1 n (L ^ layer k Ω y) hm1 y U ((L : ℝ) ^ 2 * κ₀) (by positivity) hLκ
    hbox v _ _ _ hv hDv hWv μ x w
    (hx.trans_eq (by rw [hmℓ])) (hw.trans_eq hmℓ.symm)
  have hm0 : (0 : ℝ) < ((L ^ layer k Ω y : ℕ) : ℝ) := by rw [hmℓ]; exact hℓ0
  refine key.trans_eq ?_
  rw [rpow_mul_rpow_mul_lift_eq hm0, hmℓ]

/-- **The transported Hölder bound of a cut covariant gradient of a colour field** (the cutoff
form of `exists_norm_pathHolonomy_covariantDiff_sub_le`, with its constants `ε₀`, `C`; the scalar
form of `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le`): under the same
hypotheses, for every observation site `y` and scalar `ζ` with `‖ζ‖ ≤ Z`, vanishing outside
`R ℓ(y)` of `y` and with `ℓ(y)^γ ‖ζ(z') - ζ(z)‖ ≤ Z_γ d(z, z')^γ` whenever `d(z, z') ≤ ℓ(y)`, at
every site `x` and for every word `w` from `x` (of any length):
`‖T_w (ζ D_μ v)(x_w) - (ζ D_μ v)(x)‖ ≤ (Q + 2 N₁ L) (Z_γ + Z) ℓ(y)^{1-γ} |w|^γ e E`, `Q` the
constant of that theorem, `e = e^{r (r_* L + 2 d)}`, `E = e^{-r D(r(y), c)}`
(`norm_apply_smul_sub_smul_le_rpow` at `R = ℓ(y)`, `p = 1`; the values of `D_μ v` where `ζ ≠ 0`
by `layerScale_le_and_exp_neg_layerDist_layerCorner_le`). -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_sub_le [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) (r N₀ N₁ N₂ : ℝ), 0 ≤ r →
        0 ≤ N₁ → 0 ≤ N₂ →
        (∀ z, ‖euclideanField v z‖ ≤ N₂ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z μ, ‖euclideanField (torusDiffMatrix U *ᵥ v) (z, μ)‖ ≤
          N₁ * layerScale L k Ω z * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
        (∀ z, ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z‖ ≤
          N₀ * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ γ * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ γ) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ v)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ v) (x, μ)‖ ≤
        ((32 / (1 - γ) * (N₀ +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (N₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    exists_norm_pathHolonomy_covariantDiff_sub_le (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ hγ0 hγ1 n _ k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU v c r N₀
    N₁ N₂ hr hN₁ hN₂ hu hDu hΔ y ζ Z Zβ hZβ hζZ hζy hζβ μ x w ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ0 : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have h1γ : 0 < 1 - γ := by linarith
  have hN₀ : 0 ≤ N₀ := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans (hΔ y)) (Real.exp_pos _)
  have hRr : (R : ℝ) ≤ ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) := by
    have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    have hd2 : (1 : ℝ) ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hval : ∀ z, ζ z ≠ 0 →
      ‖euclideanField (torusDiffMatrix U *ᵥ v) (z, μ)‖ ≤
        N₁ * L * layerScale L k Ω y ^ (1 : ℝ) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
    intro z hz
    obtain ⟨h1, h2⟩ := layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep
      (Nat.cast_nonneg _) hϱ hr c ((hζy z hz).trans (mul_le_mul_of_nonneg_right hRr hℓ0.le))
    calc _ ≤ _ := hDu z μ
      _ ≤ N₁ * (L * layerScale L k Ω y) *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₁) h2 (Real.exp_pos _).le
          (mul_nonneg hN₁ (mul_nonneg (by linarith) hℓ0.le))
      _ = _ := by rw [Real.rpow_one]; ring
  refine norm_apply_smul_sub_smul_le_rpow
    (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼)) (fun a ↦ (Unitary.norm_map _ a).le) hℓ0 (Nat.cast_nonneg _) hγ0 hZβ
    (mul_nonneg hN₁ (by linarith)) (by positivity)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (hζZ _) (hζZ _) (hval _) (hval _) ?_ ?_
  · intro hx hw
    exact (H L γ hγ0 hγ1 n k Ω ϱ hgeom hϱ hsep U κ₀ hκ₀ hLκ hU v c r N₀ N₁ N₂ hr hN₁ hN₂
      hu hDu hΔ y x w (hζy x hx) hw μ).trans_eq (by ring)
  · intro hw
    have hd : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) := by
      unfold torusDist
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc _ ≤ Zβ * torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ^ γ :=
          hζβ _ _ (hd.trans hw)
      _ ≤ Zβ * (w.length : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hd hγ0) hZβ

section Mass

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The actual scalar mass at weight two**: for a cell kernel of contractions and `a ≥ 0`, a
colour field with `‖v(z)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` at every site has
`‖(Qᴴ W_a Q v)(x)‖ ≤ a N e^{-r D(r(x), c)}`, `Q = cellKernelMatrix`, `W_a = cellWeight a` (the
weight-two form of `mul_norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_one`;
`norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le`: the mass reads only the cell of `x`,
whose `ℓ(x)^d` sites have the scale and the corner of `x`). -/
theorem norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two
    (hgeom : IsMultiscaleGeometry L k Ω) {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼}
    (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) {r : ℝ} {c : ι → ZMod n} {N : ℝ}
    (hN : 0 ≤ N) {v : (ι → ZMod n) × κ → ℂ}
    (hv : ∀ z, ‖euclideanField v z‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) :
    ‖euclideanField (((cellKernelMatrix L k Ω Mk)ᴴ *
        diagonal (fun b ↦ (cellWeight L k Ω a b.1 : ℂ)) * cellKernelMatrix L k Ω Mk) *ᵥ v) x‖ ≤
      a * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
  set E := Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hNE : 0 ≤ N * layerScale L k Ω x ^ 2 * E :=
    mul_nonneg (mul_nonneg hN (pow_nonneg hℓ.le 2)) hE0.le
  have hcell : ∀ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖ ^ 2 ≤ (N * layerScale L k Ω x ^ 2 * E) ^ 2 := by
    intro y hy
    have hyc : layerCorner L k Ω y = layerCorner L k Ω x := (mem_filter.1 hy).2
    have hℓy : layerScale L k Ω y = layerScale L k Ω x := by
      rw [← layerScale_layerCorner hgeom y, hyc, layerScale_layerCorner hgeom x]
    have h := hv y
    rw [hℓy, hyc] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsum : ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖ ^ 2 ≤
        layerScale L k Ω x ^ Fintype.card ι * (N * layerScale L k Ω x ^ 2 * E) ^ 2 := by
    refine (sum_le_card_nsmul _ _ _ hcell).trans_eq ?_
    rw [nsmul_eq_mul, card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested
      hgeom.block hc, layerScale_layerCorner hgeom x]
  have hsq : √(∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖ ^ 2) ≤
        √(layerScale L k Ω x ^ Fintype.card ι) * (N * layerScale L k Ω x ^ 2 * E) := by
    calc √(∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          ‖euclideanField v y‖ ^ 2)
        ≤ √(layerScale L k Ω x ^ Fintype.card ι * (N * layerScale L k Ω x ^ 2 * E) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = √(layerScale L k Ω x ^ Fintype.card ι) * (N * layerScale L k Ω x ^ 2 * E) := by
          rw [Real.sqrt_mul (pow_nonneg hℓ.le _), Real.sqrt_sq hNE]
  have hs : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos hℓ _)
  have hmass := norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le hgeom hMk ha v x
  have hA : 0 ≤ a / (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι)) :=
    div_nonneg ha (mul_nonneg (pow_nonneg hℓ.le 2) hs.le)
  refine (hmass.trans (mul_le_mul_of_nonneg_left hsq hA)).trans_eq ?_
  calc a / (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι)) *
          (√(layerScale L k Ω x ^ Fintype.card ι) * (N * layerScale L k Ω x ^ 2 * E))
      = a * N * E * (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι) /
          (layerScale L k Ω x ^ 2 * √(layerScale L k Ω x ^ Fintype.card ι))) := by ring
    _ = a * N * E := by rw [div_self (mul_pos (pow_pos hℓ 2) hs).ne', mul_one]

end Mass

/-- **The covariant Laplacian of the scalar Green operator**: if `B_W = Dᴴ D + Qᴴ W Q`
(`multiscaleOperatorW`) is invertible, then `Dᴴ D (B_W⁻¹ f) = f - Qᴴ W Q (B_W⁻¹ f)` for every
colour field `f`. -/
theorem conjTranspose_mul_torusDiffMatrix_mulVec_inv_multiscaleOperatorW_eq {n : ℕ} [NeZero n]
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {W : (ι → ZMod n) → ℝ}
    (hB : IsUnit (multiscaleOperatorW U Q W)) (f : (ι → ZMod n) × κ → ℂ) :
    ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ f) =
      f - (Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ
        ((multiscaleOperatorW U Q W)⁻¹ *ᵥ f) := by
  have h : multiscaleOperatorW U Q W *ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ f) = f := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB), one_mulVec]
  rw [eq_sub_iff_add_eq, ← add_mulVec]
  exact h

/-- **The transported Hölder bound of the cut covariant gradient of the scalar Green operator at a
cell kernel** (REDUCTION of the first entry of (3.43) of T. Bałaban, CMP 99 (1985), 389,
Theorem 3.1, to the premises of `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`;
AGAINST THE PRINT, FIRST: Theorem 3.1 (p. 397) states the first entry of (3.43) (p. 398),
`‖ζ ∇_U G′(U) λ‖_β ≤ B₀(β₀) (L^j η)^{1-β} (‖ζ‖^ξ_β + |ζ|) e^{-δ₀ d(y, y')} |λ|`, for
`G′(U) = (Δ_U + Q′* a Q′)⁻¹` with Dirichlet conditions on the boundary of a domain `Ω₀` and the
couplings `a_j` of (3.24), under the regularity conditions (3.35); here the torus of side at least
`ν₀ L^k`, unit spacing, the constant coupling `a` (`cellWeight`), an averaging kernel `M` within
`δ ≤ δ₀` of the axial cell sum with the cell lower bound `γ`, the plaquettes only in the place of
(3.35), `ζ` supported within `R ℓ(y)` of `y`, and the Hölder quotient read along words): for
`L ≥ 2`, `a > 0`, `γ > 0` and an observation radius `R`, the constants `B`, `δ'`, `ϱ₀`, `δ₀`, `ε₁`,
`ν₀` of `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` (`B` multiplied by the
corner conversion `e^{2 d δ'}` of `exp_neg_mul_infLayerDist_cellSites_le`) and `ε₀`, `C` of
`exists_norm_pathHolonomy_smul_covariantDiff_sub_le` at `R` are chosen first; then on every such
torus, for every multiscale geometry separated by `ϱ ≥ ϱ₀` with `ϱ ≥ 2 r_* L`
(`r_* = d (3 (d (R + 3) + 6) + 2)`), every field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₁`,
`L² ε ≤ ε₀`, and every `f` on the cell of a corner `c` with colour vectors of norm at most `m₀`,
the field `v = G′ f`, `G′` the inverse of `multiscaleOperator` at the kernel, obeys for every
`0 ≤ β < 1`, observation site `y`, scalar `ζ` with `‖ζ‖ ≤ Z`, vanishing outside `R ℓ(y)` of `y`
and with `ℓ(y)^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` whenever `d(z, z') ≤ ℓ(y)`, every site `x`, word
`w` and direction `μ`:
`‖T_w (ζ D_μ v)(x_w) - (ζ D_μ v)(x)‖ ≤ (Q + 2 B m₀ L) (Z_β + Z) ℓ(y)^{1-β} |w|^β e E`, `Q` the
constant of `exists_norm_pathHolonomy_covariantDiff_sub_le` at `N₀ = m₀ + a B m₀`,
`N₁ = N₂ = B m₀`, `κ₀ = ε` and the rate `δ'`, `e = e^{δ' (r_* L + 2 d)}`, `E = e^{-δ' D(r(y), c)}`.
The value and gradient bounds are those of the scalar theorem; the third bound is
`Dᴴ D v = f - Qᴴ W_a Q v` (`conjTranspose_mul_torusDiffMatrix_mulVec_inv_multiscaleOperatorW_eq`,
the operator invertible by `IsCellAverage.isUnit_multiscaleOperator`) with the mass at weight two
(`norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two`). -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n → ϱ₀ ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (δ : ℝ),
        IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → (L : ℝ) ^ 2 * ε ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod n), layerCorner L k Ω c = c →
      ∀ (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
        (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ
                ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        ((32 / (1 - β) * ((m₀ + a * (B * m₀)) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * ((B * m₀) * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * ((B * m₀) * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * ((B * m₀) * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * ((B * m₀) * (L : ℝ) ^ 2)) +
          2 * ((B * m₀) * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨Bs, δ', ϱ₀, δ₀, ε₁, ν₀, hBs, hδ', hδ₀, hε₁, HS⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_sub_le (κ := κ) (ι := ι) R
  refine ⟨Bs * Real.exp (2 * Fintype.card ι * δ'), δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC,
    mul_nonneg hBs (Real.exp_pos _).le, hδ', hδ₀, hε₁, fun n _ k Ω ϱ hgeom hn hϱ₀ hϱR hsep o ho
    ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU c hc f m₀ hf hm β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ
    μ x w ↦ ?_⟩
  have hsep' : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ (mul_le_mul_of_nonneg_right hϱ₀ (by positivity)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm 0)
  have hN : 0 ≤ Bs * Real.exp (2 * Fintype.card ι * δ') * m₀ :=
    mul_nonneg (mul_nonneg hBs (Real.exp_pos _).le) hm0
  have hS := HS n k Ω hgeom hn hsep' o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hU c hc f m₀ hf hm
  have hv : ∀ z, ‖euclideanField
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) z‖ ≤
      Bs * Real.exp (2 * Fintype.card ι * δ') * m₀ * layerScale L k Ω z ^ 2 *
        Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z
    have hz := exp_neg_mul_infLayerDist_cellSites_le hgeom hc hδ'.le z
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z).le
    refine (hS z).1.trans ?_
    calc _ ≤ Bs * layerScale L k Ω z ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) * m₀ := by
          gcongr
      _ = _ := by ring
  have hDv : ∀ z μ', ‖euclideanField (torusDiffMatrix U *ᵥ
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (z, μ')‖ ≤
      Bs * Real.exp (2 * Fintype.card ι * δ') * m₀ * layerScale L k Ω z *
        Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z μ'
    have hz := exp_neg_mul_infLayerDist_cellSites_le hgeom hc hδ'.le z
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z).le
    refine ((hS z).2 μ').trans ?_
    calc _ ≤ Bs * layerScale L k Ω z * (Real.exp (2 * Fintype.card ι * δ') *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) * m₀ := by
          gcongr
      _ = _ := by ring
  have hfz : ∀ z, ‖euclideanField f z‖ ≤ m₀ * Real.exp (-(δ' * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (layerCorner L k Ω z) c)) := by
    intro z
    by_cases hz : layerCorner L k Ω z = c
    · rw [hz, layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hm z
    · have h0 : euclideanField f z = 0 := by
        ext i
        simp only [euclideanField, PiLp.zero_apply]
        by_contra hfi
        exact hz (hf (z, i) hfi)
      rw [h0, norm_zero]
      exact mul_nonneg hm0 (Real.exp_pos _).le
  have he : ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) =
      f - ((cellKernelMatrix L k Ω M)ᴴ * diagonal (fun b ↦ (cellWeight L k Ω a b.1 : ℂ)) *
        cellKernelMatrix L k Ω M) *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) :=
    conjTranspose_mul_torusDiffMatrix_mulVec_inv_multiscaleOperatorW_eq (U := U)
      (Q := cellKernelMatrix L k Ω M) (W := cellWeight L k Ω a)
      (hQ.isUnit_multiscaleOperator hgeom ha.le hγ) f
  have hΔ : ∀ z, ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) z‖ ≤
      (m₀ + a * (Bs * Real.exp (2 * Fintype.card ι * δ') * m₀)) *
        Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z
    rw [he]
    have hsub : ∀ g g' : (ι → ZMod n) × κ → ℂ,
        euclideanField (g - g') z = euclideanField g z - euclideanField g' z :=
      fun g g' ↦ by ext i; rfl
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two hgeom
      hM.norm_le ha.le hN hv z
    calc _ ≤ m₀ * Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) +
          a * (Bs * Real.exp (2 * Fintype.card ι * δ') * m₀) *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) :=
          add_le_add (hfz z) h2
      _ = _ := by ring
  exact H L β hβ0 hβ1 n k Ω ϱ hgeom hϱR hsep U ε hε0 hLε hU
    ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) c δ'
    (m₀ + a * (Bs * Real.exp (2 * Fintype.card ι * δ') * m₀))
    (Bs * Real.exp (2 * Fintype.card ι * δ') * m₀) (Bs * Real.exp (2 * Fintype.card ι * δ') * m₀)
    hδ'.le hN hN hv hDv hΔ y ζ Z Zβ hZβ hζZ hζy hζβ μ x w

/-- **The premises of `exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le`
hold jointly at a curved background, and its conclusion holds there**: for `L ≥ 2`, `a > 0`, two
directions `μ₁ < μ₂`, the cell lower bound `γ = cellBound d (1/2) a 0 / 2 > 0`
(`cellBound_one_pos`) and an observation radius `R`, at the constants `B`, `δ'`, `ϱ₀`, `δ₀`,
`ε₁`, `ν₀`, `ε₀`, `C` of that theorem there are: the torus `(ℤ/n)^ι`, `n = L m`, of side at least
`ν₀ L`; the constant domains `Ω_j = univ` at depth `1` (cells of side `L`; the separation premise
is vacuous at depth `1`, `isMultiscaleGeometry_const_univ_and_separated`); `ϱ = max ϱ₀ (2 r_* L)`;
the field of one flux quantum in the plane `(μ₁, μ₂)`
(`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`), whose plaquettes are
within `ε ℓ(p)⁻²` of `1` for `ε = min (min ε₁ (ε₀ / L²)) (min 1 (c_γ / (2 (d³ L⁴ + 1))))`,
`c_γ = cellBound d (1/2) a 0`; the axial transports as the kernel (`δ = 0`,
`isAveragingKernel_layerTransport`), with the cell lower bound `γ` from
`isCellAverage_layerCellSumMatrix` at `θ = 1/2` and `ε₀ = L² ε` (`IsCellAverage.mono`); the
corner `c` of the origin and the source `f` equal to `1` on the cell of `c` in every colour,
`m₀ = ∑ ‖f‖`; and the cutoff `ζ₀` equal to `1` at `c` and `0` elsewhere, which obeys the
premises on the cutoff at `y = c`, `Z = 1`, `Z_β = ℓ(c)^β` for every `β ≥ 0` (sites at distinct
points are at distance at least `1`). Every premise of the theorem holds there together, the
plaquette at the origin in the plane `(μ₁, μ₂)` is not `1`, `f ≠ 0`, `ζ₀ ≠ 0`, and the
conclusion of the theorem holds there.
Exercises: (iii) non-degeneracy: the background is curved (the plaquette at the origin in the
plane `(μ₁, μ₂)` is not `1`, stated), the source and the cutoff are nonzero (stated). The
regime-dependent premises (`ε ≤ ε₁`, `L² ε ≤ ε₀`, `ν₀ L ≤ n`, `ϱ₀ ≤ ϱ`, the cell lower bound
`γ`) are met by the choices of `ε`, `n` and `ϱ` after the constants; depth `1` with one domain
is the simplest geometry, not the leaf's. -/
example [Nonempty ι] [Nonempty κ] {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧
      ∃ (n : ℕ) (_ : NeZero n) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ)
        (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (ε : ℝ) (c : ι → ZMod n)
        (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ) (ζ₀ : (ι → ZMod n) → ℂ),
      IsMultiscaleGeometry L 1 Ω ∧ ν₀ * L ^ 1 ≤ n ∧ ϱ₀ ≤ ϱ ∧
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ ∧
      (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) ∧
      (univ : Finset ι).toList.Nodup ∧ (∀ μ, μ ∈ (univ : Finset ι).toList) ∧
      IsAveragingKernel (univ : Finset ι).toList L 1 Ω U M 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ δ₀ ∧
      IsCellAverage L 1 Ω U (cellKernelMatrix L 1 Ω M) a
        (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) ∧
      0 ≤ ε ∧ ε ≤ ε₁ ∧ (L : ℝ) ^ 2 * ε ≤ ε₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      layerCorner L 1 Ω c = c ∧ (∀ y, f y ≠ 0 → layerCorner L 1 Ω y.1 = c) ∧
      (∀ y, ‖euclideanField f y‖ ≤ m₀) ∧
      (∀ z, ‖ζ₀ z‖ ≤ 1) ∧ (∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
        layerScale L 1 Ω c ^ β * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ β * torusDist z z' ^ β) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₁, μ₂, hμ⟩ ≠ 1 ∧ f ≠ 0 ∧ ζ₀ ≠ 0 ∧
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
          layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ
                ((multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω M) a)⁻¹ *ᵥ f))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ
            ((multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        ((32 / (1 - β) * ((m₀ + a * (B * m₀)) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * ((B * m₀) * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * ((B * m₀) * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * ((B * m₀) * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * ((B * m₀) * (L : ℝ) ^ 2)) +
          2 * ((B * m₀) * L)) *
          (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω (layerCorner L 1 Ω y) c))) := by
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL0
  have hcb0 := cellBound_one_pos (ι := ι) ha
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, HB⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le (ι := ι) (κ := κ)
      hL ha (half_pos hcb0) R
  -- the smallness of the field
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min ε₁ (ε₀ / (L : ℝ) ^ 2))
      (min 1 (cellBound (Fintype.card ι) (1 / 2) a 0 /
        (2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1)))) := ⟨_, rfl⟩
  have hD : 0 ≤ (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 := by positivity
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min hε₁ (div_pos hε₀ (pow_pos hLp 2)))
      (lt_min one_pos (div_pos hcb0 (by positivity)))
  have hεε₁ : ε ≤ ε₁ := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ / (L : ℝ) ^ 2 := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ cellBound (Fintype.card ι) (1 / 2) a 0 /
      (2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1)) := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hLε : (L : ℝ) ^ 2 * ε ≤ ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 hεε₀
  have hcbε : cellBound (Fintype.card ι) (1 / 2) a 0 / 2 ≤
      cellBound (Fintype.card ι) (1 / 2) a ((L : ℝ) ^ 2 * ε) := by
    have e : cellBound (Fintype.card ι) (1 / 2) a ((L : ℝ) ^ 2 * ε) =
        cellBound (Fintype.card ι) (1 / 2) a 0 -
          (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε * ε := by
      unfold cellBound
      ring
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) <
      2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1))).1 hεc
    have h2 : (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε * ε ≤
        (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε :=
      mul_le_of_le_one_right (mul_nonneg hD hε0.le) hε1
    rw [e]
    linarith
  -- the torus
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi / ε + ν₀ + 2)
  have hpi : 0 ≤ 4 * Real.pi / ε := div_nonneg (by positivity) hε0.le
  have hmν : ν₀ + 2 ≤ m := by
    have h : (ν₀ : ℝ) + 2 < m := by linarith
    exact_mod_cast h.le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hM3 : 3 ≤ L * m := (show 3 ≤ 2 * 2 by norm_num).trans (Nat.mul_le_mul hL (by omega))
  have hεm : 4 * Real.pi < ε * m := by
    have h : 4 * Real.pi / ε < m := by linarith
    have h' := (div_lt_iff₀ hε0).1 h
    linarith
  have hκ : 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 ≤ ε * ((L * m : ℕ) : ℝ) ^ 2 := by
    have e : ((L * m : ℕ) : ℝ) = (L : ℝ) * m := by push_cast; ring
    rw [e, pow_one]
    have h1 : ε * (m : ℝ) ≤ ε * ((m : ℝ) * m) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hm1) hε0.le
    have h2 : 4 * Real.pi ≤ ε * ((m : ℝ) * m) := by linarith
    calc 4 * Real.pi * (L : ℝ) ^ 2 ≤ ε * ((m : ℝ) * m) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * ((L : ℝ) * m) ^ 2 := by ring
  have hn : ν₀ * L ^ 1 ≤ L * m := by
    rw [pow_one, mul_comm]
    exact Nat.mul_le_mul le_rfl (by omega)
  -- the geometry, the field, the kernel
  set Ω : ℕ → Finset (ι → ZMod (L * m)) := fun _ ↦ univ with hΩ
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    (isMultiscaleGeometry_const_univ_and_separated (ι := ι) (n := L * m) (L := L) (k := 1)
      (by omega) (by rw [pow_one]; exact dvd_mul_right L m) 0).1
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (ι := ι) (κ := κ) (M := L * m) hM3 hμ (L := L) (k := 1) (by omega) Ω hκ
  have hM : IsAveragingKernel (univ : Finset ι).toList L 1 Ω U
      (fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼)) 0 :=
    isAveragingKernel_layerTransport
  have hUc : ∀ c', layerCorner L 1 Ω c' = c' → ∀ p : LatticePlaquette (ι → ZMod (L * m)) ι,
      p.InCornerBox c' (L ^ layer 1 Ω c') →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (L : ℝ) ^ 2 * ε / layerScale L 1 Ω c' ^ 2 := by
    intro c' _ p _
    have hℓp := one_le_layerScale (k := 1) (Ω := Ω) (by omega : 1 ≤ L) p.site
    have hℓc0 := layerScale_pos (k := 1) (Ω := Ω) hL0 c'
    have hℓc : layerScale L 1 Ω c' ≤ L := by
      unfold layerScale
      calc (L : ℝ) ^ layer 1 Ω c' ≤ (L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 (layer_le 1 Ω c')
        _ = L := pow_one _
    have hsq := pow_le_pow_left₀ hℓc0.le hℓc 2
    calc _ ≤ ε / layerScale L 1 Ω p.site ^ 2 := hU p
      _ ≤ ε := div_le_self hε0.le (one_le_pow₀ hℓp)
      _ ≤ (L : ℝ) ^ 2 * ε / layerScale L 1 Ω c' ^ 2 := by
          rw [le_div_iff₀ (pow_pos hℓc0 2)]
          nlinarith
  have hQ : IsCellAverage L 1 Ω U (cellKernelMatrix L 1 Ω
      (fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼))) a (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) :=
    (isCellAverage_layerCellSumMatrix hgeom (Finset.nodup_toList _)
      (fun μ ↦ Finset.mem_toList.2 (mem_univ μ)) (mul_nonneg (by positivity) hε0.le) hUc
      (θ := 1 / 2) (by norm_num) (by norm_num) ha.le).mono hcbε
  -- the corner and the source
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ZMod (L * m), c = layerCorner L 1 Ω 0 := ⟨_, rfl⟩
  have hc : layerCorner L 1 Ω c = c := by
    rw [hcdef]
    exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block 0
  obtain ⟨f, hfdef⟩ : ∃ f : (ι → ZMod (L * m)) × κ → ℂ, f = fun y ↦ if y.1 = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hf : ∀ y, f y ≠ 0 → layerCorner L 1 Ω y.1 = c := by
    intro y hy
    by_cases h : y.1 = c
    · rw [h, hc]
    · exact absurd (by simp [hfdef, h]) hy
  have hf0 : f ≠ 0 := by
    intro h
    have h1 := congrFun h (c, Classical.arbitrary κ)
    rw [hfdef] at h1
    simp at h1
  have hm : ∀ y, ‖euclideanField f y‖ ≤ ∑ z, ‖euclideanField f z‖ := fun y ↦
    single_le_sum (f := fun z ↦ ‖euclideanField f z‖) (fun _ _ ↦ norm_nonneg _) (mem_univ y)
  -- the cutoff
  obtain ⟨ζ₀, hζdef⟩ : ∃ ζ₀ : (ι → ZMod (L * m)) → ℂ, ζ₀ = fun z ↦ if z = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hℓc := layerScale_pos (k := 1) (Ω := Ω) hL0 c
  have hζ1 : ∀ z, ‖ζ₀ z‖ ≤ 1 := by
    intro z
    by_cases h : z = c <;> simp [hζdef, h]
  have hζs : ∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c := by
    intro z hz
    by_cases h : z = c
    · rw [h, torusDist_self]
      exact mul_nonneg (Nat.cast_nonneg R) hℓc.le
    · exact absurd (by simp [hζdef, h]) hz
  have hd1 : ∀ z z' : ι → ZMod (L * m), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hζβ0 : ∀ β : ℝ, 0 ≤ β → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
      layerScale L 1 Ω c ^ β * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ β * torusDist z z' ^ β := by
    intro β hβ z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓc.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ₀ z' - ζ₀ z‖ ≤ 1 := by
        by_cases h2 : z' = c <;> by_cases h3 : z = c <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓc.le β)
  have hζ0 : ζ₀ ≠ 0 := by
    intro h
    have h1 := congrFun h c
    rw [hζdef] at h1
    simp at h1
  refine ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', L * m, inferInstance, Ω,
    max ϱ₀ (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L), U,
    fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼), ε, c, f, ∑ z, ‖euclideanField f z‖, ζ₀, hgeom, hn, le_max_left _ _,
    le_max_right _ _, fun j hj hj1 ↦ absurd hj1 (by omega), Finset.nodup_toList _,
    fun μ ↦ Finset.mem_toList.2 (mem_univ μ), hM, le_rfl, hδ₀.le, hQ, hε0.le, hεε₁, hLε, hU, hc,
    hf, hm, hζ1, hζs, hζβ0, hne, hf0, hζ0, fun β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w ↦ ?_⟩
  exact HB (L * m) 1 Ω _ hgeom hn (le_max_left _ _) (le_max_right _ _)
    (fun j hj hj1 ↦ absurd hj1 (by omega)) _ (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (mem_univ μ)) U _ 0 hM le_rfl hδ₀.le hQ ε hε0.le hεε₁ hLε hU c
    hc f _ hf hm β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w

/-- **The premises of `exists_norm_pathHolonomy_smul_covariantDiff_sub_le` hold jointly at a curved
background, and its conclusion holds there**: for `L ≥ 2`, two directions `μ₁ < μ₂` and an
observation radius `R`, at the constants `ε₀`, `C` of that theorem: the torus `(ℤ/n)^ι`,
`n = L m`, with the constant domains `Ω_j = univ` at depth `1` (the separation premise is vacuous
at depth `1`), `ϱ = 2 r_* L`, `κ₀ = ε₀ / L²` and the field of one flux quantum in the plane
`(μ₁, μ₂)` with every plaquette within `κ₀ ℓ(p)⁻²` of `1`
(`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`, `m > 4π / κ₀`), the colour
field `v` equal to `1` at the origin `c = 0` in every colour and `0` elsewhere, the rate
`r = 0` (the decay is not exercised) with `N₂ = ∑ ‖v‖`, `N₁ = ∑ ‖D v‖`, `N₀ = ∑ ‖Dᴴ D v‖`, and the
cutoff `ζ₀` equal to `1` at `c` and `0` elsewhere, at `y = c`, `Z = 1`, `Z_γ = ℓ(c)^γ`. Every
premise of the theorem holds there together for every `0 ≤ γ < 1`, the plaquette at the origin in
the plane `(μ₁, μ₂)` is not `1`, `v ≠ 0`, `ζ₀ ≠ 0`, and the conclusion holds there.
Exercises: (iii) non-degeneracy: the background is curved (stated), the field and the cutoff are
nonzero (stated). The regime-dependent premise `L² κ₀ ≤ ε₀` is met by the choice of `κ₀` after
the constants; the rate `r = 0` and depth `1` are the simplest choices, not the leaf's. -/
example [Nonempty ι] [Nonempty κ] {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) {L : ℕ} (hL : 2 ≤ L) (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0,
      ∃ (n : ℕ) (_ : NeZero n) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ)
        (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ)
        (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) (N₀ N₁ N₂ : ℝ) (ζ₀ : (ι → ZMod n) → ℂ),
      IsMultiscaleGeometry L 1 Ω ∧
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ ∧
      (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) ∧
      0 ≤ κ₀ ∧ (L : ℝ) ^ 2 * κ₀ ≤ ε₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L 1 Ω p.site ^ 2) ∧
      (0 : ℝ) ≤ 0 ∧ 0 ≤ N₁ ∧ 0 ≤ N₂ ∧
      (∀ z, ‖euclideanField v z‖ ≤ N₂ * layerScale L 1 Ω z ^ 2 *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω (layerCorner L 1 Ω z) c))) ∧
      (∀ z μ, ‖euclideanField (torusDiffMatrix U *ᵥ v) (z, μ)‖ ≤
        N₁ * layerScale L 1 Ω z * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω z) c))) ∧
      (∀ z, ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z‖ ≤
        N₀ * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω z) c))) ∧
      (∀ z, ‖ζ₀ z‖ ≤ 1) ∧ (∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c) ∧
      (∀ γ : ℝ, 0 ≤ γ → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
        layerScale L 1 Ω c ^ γ * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ γ * torusDist z z' ^ γ) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₁, μ₂, hμ⟩ ≠ 1 ∧ v ≠ 0 ∧ ζ₀ ≠ 0 ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ v)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ₀ x • euclideanField (torusDiffMatrix U *ᵥ v) (x, μ)‖ ≤
        ((32 / (1 - γ) * (N₀ +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (N₁ * L)) *
          (layerScale L 1 Ω c ^ γ + 1) * layerScale L 1 Ω c ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (0 * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω (layerCorner L 1 Ω c) c))) := by
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_sub_le (ι := ι) (κ := κ) R
  obtain ⟨κ₀, hκdef⟩ : ∃ κ₀ : ℝ, κ₀ = ε₀ / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ₀ := by
    rw [hκdef]
    exact div_pos hε₀ (pow_pos hLp 2)
  have hLκ : (L : ℝ) ^ 2 * κ₀ ≤ ε₀ := by
    have h := (le_div_iff₀ (pow_pos hLp 2)).1 (le_of_eq hκdef)
    linarith
  -- the torus
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi / κ₀ + 2)
  have hpi : 0 ≤ 4 * Real.pi / κ₀ := div_nonneg (by positivity) hκ0.le
  have hm2 : 2 ≤ m := by
    have h : (2 : ℝ) < m := by linarith
    exact_mod_cast h.le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hM3 : 3 ≤ L * m := (show 3 ≤ 2 * 2 by norm_num).trans (Nat.mul_le_mul hL hm2)
  have hκm : 4 * Real.pi < κ₀ * m := by
    have h : 4 * Real.pi / κ₀ < m := by linarith
    have h' := (div_lt_iff₀ hκ0).1 h
    linarith
  have hκ : 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 ≤ κ₀ * ((L * m : ℕ) : ℝ) ^ 2 := by
    have e : ((L * m : ℕ) : ℝ) = (L : ℝ) * m := by push_cast; ring
    rw [e, pow_one]
    have h1 : κ₀ * (m : ℝ) ≤ κ₀ * ((m : ℝ) * m) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hm1) hκ0.le
    have h2 : 4 * Real.pi ≤ κ₀ * ((m : ℝ) * m) := by linarith
    calc 4 * Real.pi * (L : ℝ) ^ 2 ≤ κ₀ * ((m : ℝ) * m) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = κ₀ * ((L : ℝ) * m) ^ 2 := by ring
  -- the geometry and the field
  set Ω : ℕ → Finset (ι → ZMod (L * m)) := fun _ ↦ univ with hΩ
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    (isMultiscaleGeometry_const_univ_and_separated (ι := ι) (n := L * m) (L := L) (k := 1)
      (by omega) (by rw [pow_one]; exact dvd_mul_right L m) 0).1
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (ι := ι) (κ := κ) (M := L * m) hM3 hμ (L := L) (k := 1) (by omega) Ω hκ
  -- the colour field and its three bounds at the rate `0`
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ZMod (L * m), c = 0 := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : (ι → ZMod (L * m)) × κ → ℂ, v = fun y ↦ if y.1 = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := congrFun h (c, Classical.arbitrary κ)
    rw [hvdef] at h1
    simp at h1
  have hN₂ : 0 ≤ ∑ z, ‖euclideanField v z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hN₁ : 0 ≤ ∑ b, ‖euclideanField (torusDiffMatrix U *ᵥ v) b‖ :=
    sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu : ∀ z, ‖euclideanField v z‖ ≤ (∑ z', ‖euclideanField v z'‖) * layerScale L 1 Ω z ^ 2 *
      Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (L * m)))) (L : ℝ) 1 Ω (layerCorner L 1 Ω z) c)) := by
    intro z
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact (single_le_sum (f := fun z' ↦ ‖euclideanField v z'‖) (fun _ _ ↦ norm_nonneg _)
      (mem_univ z)).trans (le_mul_of_one_le_right hN₂
        (one_le_pow₀ (one_le_layerScale (k := 1) (Ω := Ω) (by omega) z)))
  have hDu : ∀ z μ, ‖euclideanField (torusDiffMatrix U *ᵥ v) (z, μ)‖ ≤
      (∑ b, ‖euclideanField (torusDiffMatrix U *ᵥ v) b‖) * layerScale L 1 Ω z *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (L * m)))) (L : ℝ) 1 Ω (layerCorner L 1 Ω z) c)) := by
    intro z μ
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact (single_le_sum (f := fun b ↦ ‖euclideanField (torusDiffMatrix U *ᵥ v) b‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ (z, μ))).trans (le_mul_of_one_le_right hN₁
        (one_le_layerScale (k := 1) (Ω := Ω) (by omega) z))
  have hΔ : ∀ z, ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z‖ ≤
      (∑ z', ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z'‖) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (L * m)))) (L : ℝ) 1 Ω (layerCorner L 1 Ω z) c)) := by
    intro z
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact single_le_sum
      (f := fun z' ↦ ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z'‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ z)
  -- the cutoff
  obtain ⟨ζ₀, hζdef⟩ : ∃ ζ₀ : (ι → ZMod (L * m)) → ℂ, ζ₀ = fun z ↦ if z = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hℓc := layerScale_pos (k := 1) (Ω := Ω) hL0 c
  have hζ1 : ∀ z, ‖ζ₀ z‖ ≤ 1 := by
    intro z
    by_cases h : z = c <;> simp [hζdef, h]
  have hζs : ∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c := by
    intro z hz
    by_cases h : z = c
    · rw [h, torusDist_self]
      exact mul_nonneg (Nat.cast_nonneg R) hℓc.le
    · exact absurd (by simp [hζdef, h]) hz
  have hd1 : ∀ z z' : ι → ZMod (L * m), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hζβ0 : ∀ γ : ℝ, 0 ≤ γ → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
      layerScale L 1 Ω c ^ γ * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ γ * torusDist z z' ^ γ := by
    intro γ hγ z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓc.le γ) (Real.rpow_nonneg le_rfl γ)
    · have h1 : ‖ζ₀ z' - ζ₀ z‖ ≤ 1 := by
        by_cases h2 : z' = c <;> by_cases h3 : z = c <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ γ := Real.one_le_rpow (hd1 z z' h) hγ
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓc.le γ)
  have hζ0 : ζ₀ ≠ 0 := by
    intro h
    have h1 := congrFun h c
    rw [hζdef] at h1
    simp at h1
  refine ⟨ε₀, hε₀, C, hC, L * m, inferInstance, Ω,
    2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L, U, κ₀, v, c,
    ∑ z, ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) z‖,
    ∑ b, ‖euclideanField (torusDiffMatrix U *ᵥ v) b‖, ∑ z, ‖euclideanField v z‖, ζ₀, hgeom,
    le_rfl, fun j hj hj1 ↦ absurd hj1 (by omega), hκ0.le, hLκ, hU, le_rfl, hN₁, hN₂, hu, hDu, hΔ,
    hζ1, hζs, hζβ0, hne, hv0, hζ0, fun γ hγ0 hγ1 μ x w ↦ ?_⟩
  exact H L γ hγ0 hγ1 (L * m) 1 Ω _ hgeom le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega)) U κ₀
    hκ0.le hLκ hU v c 0 _ _ _ le_rfl hN₁ hN₂ hu hDu hΔ c ζ₀ 1 (layerScale L 1 Ω c ^ γ)
    (Real.rpow_nonneg hℓc.le γ) hζ1 hζs (hζβ0 γ hγ0) μ x w

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantDiff_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_sub_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two

/-- info:
'LatticeGauge.Multiscale.conjTranspose_mul_torusDiffMatrix_mulVec_inv_multiscaleOperatorW_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_mul_torusDiffMatrix_mulVec_inv_multiscaleOperatorW_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le
