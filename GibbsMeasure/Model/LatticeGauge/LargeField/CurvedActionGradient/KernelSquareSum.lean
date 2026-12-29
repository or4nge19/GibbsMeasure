/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CurrentBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapKernel

/-!
# The kernel bound of the linearizing map in the sum of squares

* `Multiscale.sum_inv_layerScale_pow_mul_exp_neg_layerDist_le`: the fine-site sum with the weight
  `ℓ⁻ˢ`, every `s` (the case `s = 3` is `sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

section FineSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The fine-site sum with the weight `ℓ⁻ˢ`** (CMP 96 Lemma 2.1, (2.61), with the scale ratio):
for nested separated domains with `ϱ > 1`, `ν > 0`, `ν + (d + s) θ ≤ a` (`θ = log L / (ϱ - 1)`)
and the counting condition at `ν`, `Σ_x ℓ(x)⁻ˢ e^{-a D(x̄, y)} ≤ L^{d+s} ℓ(y)^d ℓ(y)⁻ˢ C(d, L, ν)`
for every site `y`, uniformly in the volume, the depth and the domains. -/
theorem sum_inv_layerScale_pow_mul_exp_neg_layerDist_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (s : ℕ) {a ν : ℝ} (hν : 0 < ν)
    (hνa : ν + ((Fintype.card ι : ℝ) + s) * (Real.log L / (ϱ - 1)) ≤ a)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) (y : ι → ZMod n) :
    ∑ x, (layerScale L k Ω x ^ s)⁻¹ * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) y)) ≤
      (L : ℝ) ^ (Fintype.card ι + s) * (layerScale L k Ω y ^ Fintype.card ι *
        (layerScale L k Ω y ^ s)⁻¹) * layerSumConst (Fintype.card ι) L ν := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hy := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  obtain ⟨F, hF⟩ : ∃ F : (ι → ZMod n) → ℝ, ∀ c, F c =
      layerScale L k Ω c ^ Fintype.card ι * (layerScale L k Ω c ^ s)⁻¹ *
        Real.exp (-(a * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω c y)) :=
    ⟨_, fun _ ↦ rfl⟩
  have key : ∑ x, (layerScale L k Ω x ^ s)⁻¹ * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) y)) =
      ∑ x, F (layerCorner L k Ω x) / layerScale L k Ω x ^ Fintype.card ι := by
    refine sum_congr rfl fun x _ ↦ ?_
    have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
    have hxd : layerScale L k Ω x ^ Fintype.card ι ≠ 0 := (pow_pos hx _).ne'
    rw [hF, layerScale_layerCorner hgeom, eq_div_iff hxd]
    ring
  rw [key, sum_div_layerScale_pow_eq_sum_corners hgeom F]
  have hterm : ∀ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), F c ≤
      (L : ℝ) ^ (Fintype.card ι + s) * (layerScale L k Ω y ^ Fintype.card ι *
        (layerScale L k Ω y ^ s)⁻¹) * Real.exp (-(ν * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) := by
    intro c _
    have hc := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
    rw [hF, layerDist_comm hL0.le c y]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c := ⟨_, rfl⟩
    rw [← hD]
    have hD0 : 0 ≤ D := by rw [hD]; exact layerDist_nonneg hL0.le _ _
    have r1 : layerScale L k Ω c ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) *
        layerScale L k Ω y := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y c
      rw [← hD] at h
      calc layerScale L k Ω c ≤ L * layerScale L k Ω y * Real.exp (Real.log L / (ϱ - 1) * D) := h
        _ = _ := by ring
    have r2 : layerScale L k Ω y ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) *
        layerScale L k Ω c := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c y
      rw [layerDist_comm hL0.le c y, ← hD] at h
      calc layerScale L k Ω y ≤ L * layerScale L k Ω c * Real.exp (Real.log L / (ϱ - 1) * D) := h
        _ = _ := by ring
    have hrat := pow_mul_inv_pow_le_of_le_mul_of_le_mul hc hy r1 r2 (Fintype.card ι) s
    have hexp : (L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (Fintype.card ι + s) *
        Real.exp (-(a * D)) ≤ (L : ℝ) ^ (Fintype.card ι + s) * Real.exp (-(ν * D)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      gcongr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hνa hD0]
    have hE := Real.exp_pos (-(a * D))
    calc layerScale L k Ω c ^ Fintype.card ι * (layerScale L k Ω c ^ s)⁻¹ * Real.exp (-(a * D))
        ≤ (L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (Fintype.card ι + s) *
            (layerScale L k Ω y ^ Fintype.card ι * (layerScale L k Ω y ^ s)⁻¹) *
              Real.exp (-(a * D)) := mul_le_mul_of_nonneg_right hrat hE.le
      _ = ((L * Real.exp (Real.log L / (ϱ - 1) * D)) ^ (Fintype.card ι + s) *
            Real.exp (-(a * D))) *
            (layerScale L k Ω y ^ Fintype.card ι * (layerScale L k Ω y ^ s)⁻¹) := by ring
      _ ≤ ((L : ℝ) ^ (Fintype.card ι + s) * Real.exp (-(ν * D))) *
            (layerScale L k Ω y ^ Fintype.card ι * (layerScale L k Ω y ^ s)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = _ := by ring
  calc ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), F c
      ≤ ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          (L : ℝ) ^ (Fintype.card ι + s) * (layerScale L k Ω y ^ Fintype.card ι *
            (layerScale L k Ω y ^ s)⁻¹) * Real.exp (-(ν * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) :=
        sum_le_sum hterm
    _ = (L : ℝ) ^ (Fintype.card ι + s) * (layerScale L k Ω y ^ Fintype.card ι *
            (layerScale L k Ω y ^ s)⁻¹) * ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
            Real.exp (-(ν * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hν le_rfl hcond y) (by positivity)

end FineSum

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.sum_inv_layerScale_pow_mul_exp_neg_layerDist_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_inv_layerScale_pow_mul_exp_neg_layerDist_le

end LatticeGauge.Multiscale

namespace LatticeGauge

/-- **The kernel bound of `H` in the sum of squares** (a Schur test): if the kernel of `H` has the
value bound `B₀ e^{-δ₀ D(l̄, p₋)} s_p⁻¹` (`s_p = L^{K-j(p)}`, `p₋` the anchor of the row), then
`Σ_l ℓ(l)⁻² ‖(H X)(l)‖² ≤ B₀² C_A (|ι| L^{d+2} S(ν)) Σ_p s_p^{d-4} ‖X_p‖²`, `C_A` the row count of
`sum_exp_neg_layerDist_retainedAnchor_le` at a rate `b ≤ δ₀`, uniformly in the volume, the depth
and the domains. Proof: Cauchy–Schwarz in `p` with the weights `s_p`, the row count in `p` and the
fine-site sum with the weight `ℓ⁻²` (`Multiscale.sum_inv_layerScale_pow_mul_exp_neg_layerDist_le`)
in `l`. -/
theorem sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay {ι A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N K Mc : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 1 < ϱ) {κ : Type*} [Fintype κ]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) {B₀ δ₀ : ℝ}
    (hB₀ : 0 ≤ B₀)
    (hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖)
    {ν b : ℝ} (hν : 0 < ν)
    (hνδ : ν + ((Fintype.card ι : ℝ) + 2) * (Real.log L / (ϱ - 1)) ≤ δ₀)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (hb : 0 < b) (hθ : Real.log L / (ϱ - 1) ≤ b / 2)
    (hcondb : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1)) (hbδ : b ≤ δ₀)
    (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
      B₀ ^ 2 * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
        (Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 2) *
          Multiscale.layerSumConst (Fintype.card ι) L ν) *
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ^ 2 := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨y, hy⟩ : ∃ y : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      ι → ZMod (towerSize L N K), ∀ p, y p =
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ,
      ∀ p, s p = (L : ℝ) ^ (K - (p.1 : ℕ)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (ι → ZMod (towerSize L N K)) → (ι → ZMod (towerSize L N K)) → ℝ,
      ∀ x z, D x z = Multiscale.layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω x z :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hs0 : ∀ p, 0 < s p := fun p ↦ by rw [hs]; exact pow_pos hL0 _
  have hD0 : ∀ x z, 0 ≤ D x z := fun x z ↦ by rw [hD]; exact Multiscale.layerDist_nonneg hL0.le _ _
  have hsa : ∀ p, Multiscale.layerScale L K Ω (y p) = s p := fun p ↦ by
    rw [hy, hs, Multiscale.layerScale,
      (Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1)
        (isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2)).1]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ, ∀ l p,
        k₀ l p = B₀ * Real.exp (-(δ₀ * D (Multiscale.layerCorner L K Ω l.site) (y p))) *
          (s p)⁻¹ := ⟨_, fun _ _ ↦ rfl⟩
  have hk0 : ∀ l p, 0 ≤ k₀ l p := fun l p ↦ by
    rw [hk₀]
    exact mul_nonneg (mul_nonneg hB₀ (Real.exp_pos _).le) (inv_nonneg.2 (hs0 p).le)
  -- the rows of `H X`
  have hdec : ∀ l, ScaledSup.toFun (H X) l =
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ScaledSup.toFun (H fun j b ↦
        (Pi.single p (X p.1 p.2) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l := by
    intro l
    have hw : X = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        fun j b ↦ (Pi.single p (X p.1 p.2) :
          (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩ := by
      funext j b
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ∀ v, ScaledSup.toFun (H v) l =
        ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) l).comp
          ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp H)) v := fun _ ↦ rfl
    rw [hlin]
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ (hlin _).symm
  have hpt : ∀ l, ‖ScaledSup.toFun (H X) l‖ ≤
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), k₀ l p * ‖X p.1 p.2‖ := fun l ↦ by
    rw [hdec l]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have h := hker p (X p.1 p.2) l
    rw [hk₀, hD, hy, hs]
    exact h
  -- Cauchy–Schwarz in `p` with the weights `s_p`
  have hcs : ∀ l, ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
      (∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), k₀ l p * s p) *
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), k₀ l p * ‖X p.1 p.2‖ ^ 2 / s p :=
    fun l ↦ by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpt l) 2).trans ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun p _ ↦ mul_nonneg (hk0 l p) (hs0 p).le)
      (fun p _ ↦ div_nonneg (mul_nonneg (hk0 l p) (sq_nonneg _)) (hs0 p).le) fun p _ ↦ ?_
    refine le_of_eq ?_
    rw [mul_div_assoc', eq_div_iff (hs0 p).ne']
    ring
  -- the row count in `p`
  have hCA : ∀ x : ι → ZMod (towerSize L N K),
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(b * D (Multiscale.layerCorner L K Ω x) (y p))) ≤
      L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))) := fun x ↦ by
    simpa only [hD, hy] using sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ hb hθ hcondb x
  have hCA0 : 0 ≤ (L : ℝ) * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
      Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))) :=
    (Finset.sum_nonneg fun p _ ↦ (Real.exp_pos _).le).trans (hCA 0)
  have hA : ∀ l, ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), k₀ l p * s p ≤
      B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) := fun l ↦ by
    calc ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), k₀ l p * s p
        = B₀ * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            Real.exp (-(δ₀ * D (Multiscale.layerCorner L K Ω l.site) (y p))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hk₀, inv_mul_cancel_right₀ (hs0 p).ne']
      _ ≤ B₀ * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            Real.exp (-(b * D (Multiscale.layerCorner L K Ω l.site) (y p))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hB₀
          exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hbδ (hD0 _ _)))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCA l.site) hB₀
  -- the fine-site sum in `l`
  have hB : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * k₀ l p ≤
      B₀ * (s p)⁻¹ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 2) *
        (s p ^ Fintype.card ι * (s p ^ 2)⁻¹) * Multiscale.layerSumConst (Fintype.card ι) L ν)) :=
    fun p ↦ by
    have hsum := Multiscale.sum_inv_layerScale_pow_mul_exp_neg_layerDist_le hgeom hϱ
      hΩ.separated_of_one_le 2 hν (by exact_mod_cast hνδ) hcond (y p)
    rw [hsa p] at hsum
    have hBs : 0 ≤ B₀ * (s p)⁻¹ := mul_nonneg hB₀ (inv_nonneg.2 (hs0 p).le)
    calc ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * k₀ l p
        = B₀ * (s p)⁻¹ * (Fintype.card ι * ∑ x, (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω x) (y p)))) := by
          rw [Abelian.sum_latticeLink_eq]
          simp only [hk₀, hD, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)) hBs
  -- one link
  have hstep : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
        B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * k₀ l p * (‖X p.1 p.2‖ ^ 2 / s p) :=
    fun l ↦ by
    have hℓ : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ := inv_nonneg.2 (pow_nonneg
      (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) l.site).le _)
    have hg : 0 ≤ ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        k₀ l p * ‖X p.1 p.2‖ ^ 2 / s p := Finset.sum_nonneg fun p _ ↦
      div_nonneg (mul_nonneg (hk0 l p) (sq_nonneg _)) (hs0 p).le
    calc (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2
        ≤ (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ *
            ((B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))))) *
            ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
              k₀ l p * ‖X p.1 p.2‖ ^ 2 / s p) :=
          mul_le_mul_of_nonneg_left ((hcs l).trans (mul_le_mul_of_nonneg_right (hA l) hg)) hℓ
      _ = _ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
  calc ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2
      ≤ ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * k₀ l p * (‖X p.1 p.2‖ ^ 2 / s p) :=
        Finset.sum_le_sum fun l _ ↦ hstep l
    _ = B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * k₀ l p * (‖X p.1 p.2‖ ^ 2 / s p) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            (∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (Multiscale.layerScale L K Ω l.site ^ 2)⁻¹ * k₀ l p) * (‖X p.1 p.2‖ ^ 2 / s p) := by
        simp only [Finset.sum_mul]
    _ ≤ B₀ * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            (B₀ * (s p)⁻¹ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 2) *
              (s p ^ Fintype.card ι * (s p ^ 2)⁻¹) *
                Multiscale.layerSumConst (Fintype.card ι) L ν))) * (‖X p.1 p.2‖ ^ 2 / s p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hB p)
          (div_nonneg (sq_nonneg _) (hs0 p).le)) (mul_nonneg hB₀ hCA0)
    _ = _ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hz : ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
            s p ^ Fintype.card ι / s p ^ 4 := by
          rw [← hs p, zpow_sub₀ (hs0 p).ne', zpow_natCast]
          norm_num
        rw [hz]
        ring

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay

end LatticeGauge
