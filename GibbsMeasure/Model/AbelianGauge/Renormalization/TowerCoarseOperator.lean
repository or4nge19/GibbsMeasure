/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling

/-!
# The coarse operator of the photon tower

On the photon tower of `k` block steps above `(ℤ/N)³` (fine torus `(ℤ/L^k N)³`), the Gaussian
block integrations of the renormalization steps turn the fine chamber operator
`𝒟_0 = D_{A_0} + m` at the fine field `A_0 = A_0^↓(A, ζ)` into the coarse operator
`𝒟(ζ) = b_k - b_k² 𝓡 B⁻¹ 𝓡^*`, `B = L^k 𝒟_0 + b_k 𝓡^* 𝓡`, with `𝓡 = R_{k-1} ⋯ R_0` the product
of the averaging maps of the steps (QED3_supplement.tex l.4439–4450, l.4493–4500). This file owns:

* `AbelianGauge.towerStepPhase`, `AbelianGauge.towerSitePhase`, `AbelianGauge.towerBlockMap`: the
  phases of one averaging map (the block phases and the outgoing gauge phases of the step, at
  the zero external connection), the site phases of the product `𝓡`, by recursion from the top
  step, and the block map;
* `AbelianGauge.towerSeamLinkField`, `AbelianGauge.towerCoarseOperator`,
  `AbelianGauge.towerBlockedOperator`: the fine link field at the boundary character, `𝒟(ζ)` and
  `B(ζ)`, with the penalty `b_k = blockPenaltyCoeff L k`;
* `AbelianGauge.towerCoarseOperator_one`, `AbelianGauge.towerCoarseOperator_succ`: the operator of
  one step is `L` times the block step of the fine operator, and the operator of `k + 1` steps is
  `L` times the block step of the operator of `k` steps (QED3_supplement.tex l.4507–4515).

The tower step `i = 0` is the top step: the fluctuation `ζ i` belongs to the level `k - 1 - i` of
the source. The fine link field is the one at the boundary character and link fluctuations; no
second link field is defined.

## References

* QED3_supplement.tex: Theorem 5.16 and its proof, Steps 1–7 (l.4410–4580); the proof of
  Proposition 6.2, Step 1 (i) (l.5158–5166); Definitions `qcm:rg-operators`, `qcm:rg-density`
  (l.8628–8777).
* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

/-! ### The site phases, the coarse operator and the blocked operator of the tower -/

section PhotonTower

variable (L : ℕ) [NeZero L]

/-- **The phases of the top averaging map of a tower** (QED3_supplement.tex l.4493–4500,
`R_j = 𝖲_j⁻¹ e^{-i e_j ω_j} Q(𝓑_j)`; QED3.tex l.10666–10682): for the tower of `k + 1` steps
above `(ℤ/N)³` with the terminal field `A`, the block phases of the step (`chamberStepBlockPhase`
at the background `𝓑_k`, the boundary character included, at the zero external connection: its
argument `C'` is `0`) times the inverse of the outgoing gauge phases
(`chamberStepOutgoingPhase`) at the block, on the unit sites `(ℤ/L N)³`. The data of the step
are the source's: the charge `e_k = q c_k`, the level-`(k + 1)` field `c_{k+1}⁻¹ A` and the
character `c_k⁻¹ α_χ`, `c_j = towerCurlScale L (Fin 3) j`, for the level-zero charge `q` and
character `α_χ`. -/
def towerStepPhase (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) : (Fin 3 → ZMod (L * N)) → ℂˣ :=
  fun y ↦ chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
      ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0 y *
    (chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
      ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) (torusBlockIndex L N y))⁻¹

/-- **The site phases of the tower** (QED3_supplement.tex l.4493–4500, the phases of
`𝓡 = R_{k-1} ⋯ R_0`): by recursion from the top step, parallel to `towerField`: `1` without
steps; for `k + 1` steps above `(ℤ/N)³`, the phase of the top averaging map at the unit block of
the site times the site phase of the tower of `k` steps above `(ℤ/L N)³` at the terminal field
`A^min(A) + Sq ζ₀` and the remaining fluctuations. -/
def towerSitePhase : (k N : ℕ) → [NeZero N] → ℝ → (Set.powersetCard (Fin 3) 1 → ℝ) →
    (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → TowerFluct (Fin 3) L N k →
    (Fin 3 → ZMod (towerSize L N k)) → ℂˣ
  | 0, _, _, _, _, _, _ => fun _ ↦ 1
  | k + 1, N, _, q, αχ, A, ζ => fun x ↦
      towerStepPhase L k N q αχ A (torusBlockIndex (L ^ k) (L * N)
        (siteCast (towerSize_eq k) (siteCast (towerSize_succ' k) x))) *
      towerSitePhase k (L * N) q αχ (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head)
        ζ.tail (siteCast (towerSize_succ' k) x)

/-- **The block map of the tower**: the block of side `L^k` of a fine site. -/
def towerBlockMap (k N : ℕ) [NeZero N] : (Fin 3 → ZMod (towerSize L N k)) → Fin 3 → ZMod N :=
  fun x ↦ torusBlockIndex (L ^ k) N (siteCast (towerSize_eq k) x)

/-- **The fine link field of the tower at the boundary character** (QED3_supplement.tex
l.4439–4442): `e^{i q (A_0^↓(A, ζ) + A_χ)}` for link fluctuations `ζ`, with the seam field `A_χ`
of the character `α_χ`. -/
def towerSeamLinkField (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → ℂ :=
  linkPhaseC q ((fun l ↦ (towerField (Fin 3) L k N A ζ l : ℂ)) +
    chamberSeamField (towerSize L N k) αχ)

theorem towerSitePhase_zero (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 0) :
    towerSitePhase L 0 N q αχ A ζ = fun _ ↦ 1 :=
  rfl

theorem towerSitePhase_succ (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    towerSitePhase L (k + 1) N q αχ A ζ = fun x ↦
      towerStepPhase L k N q αχ A
        (towerBlockMap L k (L * N) (siteCast (towerSize_succ' k) x)) *
      towerSitePhase L k (L * N) q αχ
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail
        (siteCast (towerSize_succ' k) x) :=
  rfl

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **The coarse operator of the tower** `𝒟(ζ) = b_k - b_k² 𝓡 B⁻¹ 𝓡^*`,
`B = L^k 𝒟_0 + b_k 𝓡^* 𝓡` (QED3_supplement.tex l.4444–4447): the chamber coarse operator at the
fine link field of the tower, the mesh `L^{-k}`, the penalty `b_k = blockPenaltyCoeff L k` and
the mass `L^k m` of the lattice mass `m`, with the block map and the site phases of the tower.
For `k = 0` the penalty is `0` and the operator is `0`. Where `det B(ζ) = 0` the matrix inverse
is `0` and the operator is `b_k • 1`
(`towerCoarseOperator_of_det_towerBlockedOperator_eq_zero`); the source defines `𝒟` off the null
set `{det B = 0}` (QED3_supplement.tex l.5161), and the statements carry `IsUnit (det B)` or a
positive lattice mass. -/
def towerCoarseOperator (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ :=
  coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
    (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ)

/-- **The blocked operator of the tower** `B(ζ) = L^k 𝒟_0 + b_k 𝓡^* 𝓡` (QED3_supplement.tex
l.4444–4447): the chamber blocked operator at the data of `towerCoarseOperator`. -/
def towerBlockedOperator (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    Matrix (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s) ℂ :=
  blockedOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
    (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ)

/-- **The coarse operator of the tower in the block maps** (QED3_supplement.tex l.4444–4447):
the coarse operator of `L^k 𝒟_0`, `𝒟_0 = ∑ᵢ Δᵢ + m` the massive fine operator at the fine link
field, with the block average and its reverse of the tower's site phases over the tower's block
map, at the penalty `b_k`. -/
theorem towerCoarseOperator_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    towerCoarseOperator L γ w ρ k N q αχ m A ζ =
      ChamberDirac.terminalCoarseMaps ((L : ℂ) ^ k •
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
            (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1))
        (blockAverageUnits (s := s)
          (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
            towerBlockMap L k N v.1)
          (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))
        (blockLiftUnits (s := s)
          (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
            towerBlockMap L k N v.1)
          (fun v ↦ towerSitePhase L k N q αχ A ζ v.1)) (blockPenaltyCoeff L k) := by
  have h1 : ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ = (L : ℂ) ^ k := by
    rw [Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast, Nat.cast_pow]
  have h2 : (((L : ℝ) ^ k * m : ℝ) : ℂ) = (L : ℂ) ^ k * (m : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [towerCoarseOperator, coarseOperatorC, h1, h2, smul_add, smul_smul]

/-- **The base step of the tower** (QED3_supplement.tex l.4507–4515 at `j = 0`): the coarse
operator of one step is `L` times the coarse operator of the massive fine operator at the block
average of the step's phases over the blocks of side `L`, with the penalty `1 / L`. -/
theorem towerCoarseOperator_one (hL : 1 < L) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1) :
    towerCoarseOperator L γ w ρ 1 N q αχ m A ζ =
      ((L : ℝ) : ℂ) • ChamberDirac.terminalCoarseMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N 1)) γ w ρ
          (towerSeamLinkField L 1 N q αχ A ζ) i + (m : ℂ) • 1)
        (blockAverageUnits (s := s)
          (fun v : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
            towerBlockMap L 1 N v.1)
          (fun v ↦ towerSitePhase L 1 N q αχ A ζ v.1))
        (blockLiftUnits (s := s)
          (fun v : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
            towerBlockMap L 1 N v.1)
          (fun v ↦ towerSitePhase L 1 N q αχ A ζ v.1)) (1 / (L : ℝ)) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hL1 : (L : ℝ) ≠ 1 := by exact_mod_cast hL.ne'
  rw [towerCoarseOperator_eq, pow_one, blockPenaltyCoeff_one hL1,
    ← ChamberDirac.terminalCoarseMaps_smul _ _ _ _ _ hL0, mul_one_div_cancel hL0,
    Complex.ofReal_natCast]

/-- **Relabelling the side of the fine torus** leaves the chamber coarse operator at a real
field and the boundary character. -/
theorem coarseOperatorC_siteCast {T T' : ℕ} [NeZero T] [NeZero T'] (h : T = T') {B : Type*}
    [DecidableEq B] [Fintype B] (β : (Fin 3 → ZMod T') → B) (η b μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (F : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℝ)
    (ψ : (Fin 3 → ZMod T') → ℂˣ) :
    coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ (fun x ↦ β (siteCast h x)) η b μ
        (linkPhaseC q ((fun l ↦ (linkTransport h.symm F l : ℂ)) + chamberSeamField T αχ))
        (fun x ↦ ψ (siteCast h x)) =
      coarseOperatorC (n := 2) (ZMod.torusCast T') γ w ρ β η b μ
        (linkPhaseC q ((fun l ↦ (F l : ℂ)) + chamberSeamField T' αχ)) ψ := by
  subst h
  simp only [siteCast_rfl]
  rfl

/-- **The step of the tower** (QED3_supplement.tex l.4507–4515,
`𝒟_{j+1} = L [b_L - b_L² R_j G_j⁻¹ R_j^*]`, at the data of the tower): for `1 ≤ k`, the coarse
operator of the tower of `k + 1` steps above `(ℤ/N)³` is `L` times the coarse operator of the
block step - the block average of the phases of the top averaging map over the blocks of side
`L`, with the penalty `1 / L` - over the coarse operator of the tower of `k` steps above
`(ℤ/L N)³` at the terminal field `A^min(A) + Sq ζ₀` and the remaining fluctuations, where the
blocked operator of that tower and the fine operator of the step are invertible. -/
theorem towerCoarseOperator_succ (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N (k + 1))
    (hF : IsUnit (towerBlockedOperator L γ w ρ k (L * N) q αχ m
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det) :
    towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ =
      ((L : ℝ) : ℂ) • ChamberDirac.terminalCoarseMaps
        (towerCoarseOperator L γ w ρ k (L * N) q αχ m
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
        (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
        (1 / (L : ℝ)) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have hbL : blockPenaltyCoeff (L : ℝ) k + 1 / L ≠ 0 :=
    (add_pos hb (one_div_pos.2 (by linarith))).ne'
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hN : ∀ e : Fin 3 → ZMod (L * N), #{x | towerBlockMap L k (L * N) x = e} = (L ^ k) ^ 3 :=
    fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e
  have h2 : towerSize L (L * N) k = L ^ (k + 1) * N := by
    rw [towerSize_eq]
    ring
  have hβ : ∀ x, towerBlockMap L (k + 1) N x =
      torusBlockIndex (L ^ (k + 1)) N (siteCast h2 (siteCast (towerSize_succ' k) x)) :=
    fun x ↦ by
      rw [siteCast_siteCast]
      rfl
  have hβ' : (torusBlockIndex L N ∘ towerBlockMap L k (L * N)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h2 x) :=
    funext fun x ↦ torusBlockIndex_torusBlockIndex_siteCast L k N (towerSize_eq k) h2 x
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ / (L : ℝ) = ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ, mul_inv, div_eq_mul_inv]
  have hμ : (L : ℝ) * ((L : ℝ) ^ k * m) = (L : ℝ) ^ (k + 1) * m := by ring
  have hA : towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ =
      coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L (L * N) k)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h2 x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) ((L : ℝ) ^ (k + 1) * m)
        (towerSeamLinkField L k (L * N) q αχ
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
        (fun x ↦ towerStepPhase L k N q αχ A (towerBlockMap L k (L * N) x) *
          towerSitePhase L k (L * N) q αχ
            (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail x) := by
    refine Eq.trans ?_ (coarseOperatorC_siteCast γ w ρ (towerSize_succ' k)
      (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h2 x)) _ _ _ q αχ
      (towerField (Fin 3) L k (L * N)
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (fun x ↦ towerStepPhase L k N q αχ A (towerBlockMap L k (L * N) x) *
        towerSitePhase L k (L * N) q αχ
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail x))
    rw [towerCoarseOperator, funext hβ]
    rfl
  rw [towerBlockedOperator] at hF
  rw [towerCoarseOperator] at hK
  have hstep := terminalCoarseMaps_coarseOperatorC hL0 hb.ne' hbL hN hπ hF hK
  rw [hA, towerCoarseOperator, hstep, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hL0),
    one_smul, hβ', hη, mul_blockPenaltyCoeff_div L k hL hk, hμ]

end PhotonTower

end AbelianGauge
