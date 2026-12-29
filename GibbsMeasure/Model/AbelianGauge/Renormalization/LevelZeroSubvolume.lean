/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLocality

/-!
# The subvolume substitution at the level-zero activities

NLM1 eq:rgnl-subvolume-substitution (QED3.tex 31a47c5 l.12425–12435) at the first level `k = 0`,
for the level-zero local terms `F = levelZeroFiniteActivity` of the source's polymer family (the
connected polymers, l.12012–12024): for every union `U` of cubes,
`∑_{Y ⊆ U} F(Y) = I_{1_U} 𝒱`, `𝒱 = ad ∑_{X ⊆ U} (E_{≤3}(X) + I(X)) - ∑_{X ⊆ U} I(X)`
("interpolation restricted to cubes of `U`, with the disconnected terms removed", l.12423–12425).
The disconnected terms vanish because the columns of `W_0^#(t)`, `W̄_0^#(t)` at the legs of
`E_{≤3}(X)` and `I(X)` only read the parameters of the component of `X` (FBM1 Proposition 4.1 at
`k = 0`, QED3.tex 31a47c5 l.7548–7553).

* `AffineSignedPerm.levelZeroCovariance_apply_congr`: a row of `Γ_0(t)` only reads the parameters
  of a closed set `Y` containing a neighbour of every corner whose cutoff is nonzero at the row
  (the level-zero form of `weakenedSum_perturbedPolymerKernel_apply_congr`).
* `AffineSignedPerm.prod_levelZeroCubes_congr`, `AffineSignedPerm.levelZeroDiagonal_apply_congr`:
  a row of `H_0(t)` only reads the parameters of a closed set `Y` meeting `Cub(c)`
  (`connected_induce_levelZeroCubes`).
* `Extraction.exists_torusSupDist_le_one_of_isActivityLeg`: every site of a leg admissible for
  `X` is within one step of a site over `X`.
* `levelZeroFluctuationField_apply_congr_of_parameters`,
  `barLevelZeroFluctuationField_apply_congr_of_parameters`: the columns of `W_0^#(t)`,
  `W̄_0^#(t)` at a leg admissible for `X ⊆ Y` agree at `t`, `t'` with `t = t'` on the closed `Y`.
* `interpolate_secondFamily_levelZero_eq_zero`: the disconnected terms of the second
  localization of the level-zero `F` vanish.
* `sum_levelZeroFiniteActivity_filter_subset`: eq:rgnl-subvolume-substitution at `k = 0`, the
  premise `hsub` of `isChargeConjugate_fluctuationActivity_of_val_eq` at the level-zero `F`.
* `levelZeroSubvolumeData_five`: witness of the data hypotheses.

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac Localization
open scoped Kronecker

namespace AffineSignedPerm

section Rows

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*} [DecidableEq B]
  (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  (sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **A row of the level-zero covariance only reads the parameters of its component** (FBM1
Proposition 4.1, locality, at `k = 0`, QED3.tex 31a47c5 l.7548–7553; the level-zero form of
`weakenedSum_perturbedPolymerKernel_apply_congr`): let `F_0` have sup range `R` with `2R ≤ s`,
let `Y` contain every cube face-adjacent to it with a nonzero parameter under `t` or `t'`, let
`t = t'` on `Y`, and let every corner whose cutoff is nonzero at the row `x` have a cube of
`□_k^{~1}` in `Y`. Then the row `x` of `Γ_0(t)` and of `Γ_0(t')` agree. -/
theorem levelZeroCovariance_apply_congr (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0 d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t t' : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t x x' =
      levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours t' x x' := by
  have hmeet : ∀ Z : Finset (Fin (n + 1) → ZMod K),
      (∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0) → (Z ∩ Y).Nonempty := by
    rintro Z ⟨k, hkZ, hk⟩
    obtain ⟨c, hc⟩ := hx k hk
    exact ⟨c, mem_inter.2 ⟨hkZ (mem_inter.1 hc).1, (mem_inter.1 hc).2⟩⟩
  rw [levelZeroCovariance, levelZeroCovariance]
  refine weakenedSum_apply_congr_of_preconnected _ x x' (fun Z hZ ↦ ?_) hY htt'
  have hZ' : levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours Z 0 x x' ≠ 0 :=
    hZ
  by_cases h₁ : levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours Z 0 x x' = 0
  · have h₂ : levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL cubeNeighbours Z 0 x x' ≠ 0 :=
      fun h₂ ↦ hZ' (by simp [levelZeroPolymerKernelSym, h₁, h₂])
    exact ⟨preconnected_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
        chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
          (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL 0 k))
        hn hsc hA hR Z h₂,
      hmeet Z (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (sc := sc)
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
          (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL 0 k))
        (A := levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)
        cubeNeighbours Z h₂).1⟩
  · exact ⟨preconnected_of_polymerKernel_apply_ne_zero (G := fun k ↦
        chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
          (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL 0 k))
        hn hsc hA hR Z h₁,
      hmeet Z (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (sc := sc)
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
          (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL 0 k))
        (A := levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)
        cubeNeighbours Z h₁).1⟩

end Rows

section Diagonal

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] {sc K L : ℕ}

omit [DecidableEq s] in
/-- **The product over `Cub(c)` only reads the parameters of a closed set meeting it**: `Cub(c)`
is connected (`connected_induce_levelZeroCubes`), so if it meets `Y`, either all its parameters
are nonzero under `t` (or under `t'`) and it lies in `Y`, or both products vanish. -/
theorem prod_levelZeroCubes_congr (hN : sc * K = N) {t t' : (Fin (n + 1) → ZMod K) → ℂ}
    {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {c : Fin (n + 1) → ZMod N} (hc : (levelZeroCubes sc K L c ∩ Y).Nonempty) :
    ∏ a ∈ levelZeroCubes sc K L c, t a = ∏ a ∈ levelZeroCubes sc K L c, t' a := by
  by_cases h : (∀ a ∈ levelZeroCubes sc K L c, t a ≠ 0) ∨
      ∀ a ∈ levelZeroCubes sc K L c, t' a ≠ 0
  · obtain ⟨u, hu⟩ := hc
    rw [mem_inter] at hu
    have hsub := SimpleGraph.subset_of_preconnected_induce
      (connected_induce_levelZeroCubes hN c).preconnected (Y := (Y : Set (Fin (n + 1) → ZMod K)))
      (fun a ha b hb hab ↦ hY a ha b hab (h.imp (fun h ↦ h b hb) fun h ↦ h b hb)) hu.1 hu.2
    exact prod_congr rfl fun a ha ↦ htt' a (hsub ha)
  · push Not at h
    obtain ⟨⟨a, ha, hs⟩, a', ha', hs'⟩ := h
    rw [prod_eq_zero ha hs, prod_eq_zero ha' hs']

/-- **A row of `H_0(t)` only reads the parameters of a closed set meeting `Cub(c)`.** -/
theorem levelZeroDiagonal_apply_congr (hN : sc * K = N) {t t' : (Fin (n + 1) → ZMod K) → ℂ}
    {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : (levelZeroCubes sc K L x.1.1 ∩ Y).Nonempty)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroDiagonal sc K L t x x' = levelZeroDiagonal sc K L t' x x' := by
  rw [levelZeroDiagonal, levelZeroDiagonal, diagonal_apply, diagonal_apply,
    prod_levelZeroCubes_congr hN hY htt' hx]

end Diagonal

end AffineSignedPerm

namespace AbelianGauge.Extraction

open AffineSignedPerm

/-- **Every site of an admissible leg is within one step of a site over `X`** (the content of
`cubeNeighbours_inter_nonempty_of_isActivityLeg`): an ordinary leg over `X`, a pair over `X`, or a
bond `(x, x^{(3)})` of type `3` with one site over `X`. -/
theorem exists_torusSupDist_le_one_of_isActivityLeg {N sc K : ℕ} [NeZero N] {s : Type*}
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {X : Finset (Fin 3 → ZMod K)} {ξ : ActivityLeg N sc s} (hξ : IsActivityLeg p sc K X ξ)
    {x : ChamberSite N}
    (hx : (∃ σ, ξ = Sum.inl (x, σ)) ∨ ∃ (r : HolderPair N sc) (σ : s),
      ξ = Sum.inr (r, σ) ∧ (x = r.1.1 ∨ x = r.1.2)) :
    ∃ y : Fin 3 → ZMod N, cubeIndex sc K y ∈ X ∧ ZMod.torusSupDist x.1 y ≤ 1 := by
  have h0 : ZMod.torusSupDist x.1 x.1 ≤ 1 := by rw [ZMod.torusSupDist_self]; exact zero_le_one
  rcases hx with ⟨σ, rfl⟩ | ⟨r, σ, rfl, hxr⟩
  · exact ⟨x.1, hξ, h0⟩
  have h3 : ∀ r : HolderPair N sc, r.1.2 = chamberNeighbor p r.1.1 (Fin.last 3) →
      ZMod.torusSupDist r.1.1.1 r.1.2.1 ≤ 1 := fun r hr ↦ by
    have h := (torusSupDist_le_torusDist r.1.1.1 r.1.2.1).trans
      (hr ▸ torusDist_chamberNeighbor_last_le hp r.1.1)
    exact_mod_cast h
  rcases hξ with ⟨h₁, h₂, -⟩ | ⟨hr, h₁ | h₂⟩
  · rcases hxr with rfl | rfl
    · exact ⟨_, h₁, h0⟩
    · exact ⟨_, h₂, h0⟩
  · rcases hxr with rfl | rfl
    · exact ⟨_, h₁, h0⟩
    · exact ⟨_, h₁, by rw [ZMod.torusSupDist_comm]; exact h3 r hr⟩
  · rcases hxr with rfl | rfl
    · exact ⟨_, h₂, h3 r hr⟩
    · exact ⟨_, h₂, h0⟩

end AbelianGauge.Extraction

namespace AbelianGauge

open AffineSignedPerm Extraction

section LevelZeroColumns

variable {N K sc : ℕ} [NeZero N] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

omit [NeZero N] [Fintype s] in
/-- **The sites read by a column of an evaluated field at a leg**: the ordinary leg at `x`, or a
nonzero Hölder entry `δ_{(r, σ)}(x)`, whose site is one of the two sites of `r`. -/
theorem site_of_evalMatrix_holderQuotient_leg (D : HolderPair N sc → ℝ)
    (U : HolderPair N sc → ℂ) {ξ : ActivityLeg N sc s} {x : ChamberSite N × s}
    (hx : ξ = Sum.inl x ∨ ∃ r, ξ = Sum.inr r ∧
      holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D U r x ≠ 0) :
    (∃ σ, ξ = Sum.inl (x.1, σ)) ∨ ∃ (r : HolderPair N sc) (σ : s),
      ξ = Sum.inr (r, σ) ∧ (x.1 = r.1.1 ∨ x.1 = r.1.2) := by
  rcases hx with h | ⟨r, h, hr⟩
  · exact Or.inl ⟨x.2, h⟩
  · exact Or.inr ⟨r.1, r.2, h, Matrix.holderQuotient_apply_ne_zero hr⟩

/-- **A column of `W_0^#(t)` at a leg admissible for `X` only reads the parameters of the
component of `X`** (the premise `hW` of `interpolate_secondFamily_eq_zero` at `k = 0`, unbarred
half): at aligned blocks of side `ℓ` with `2ℓ ≤ s` (`F_0` has sup range `ℓ`,
`torusSupDist_le_of_levelZeroDiracAt_ne_zero`), for `X ⊆ Y`, `Y` closed under the active
neighbours of `t`, `t'` and `t = t'` on `Y`, the rows of `H_0 Γ_0` at the sites of the leg agree
(`levelZeroCovariance_apply_congr`, `levelZeroDiagonal_apply_congr`). -/
theorem levelZeroFluctuationField_apply_congr_of_parameters
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (h2ℓ : 2 * ℓ ≤ sc)
    (hL : 1 ≤ L) (hβ : IsTorusBlocks ℓ β) (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    {X Y : Finset (Fin 3 → ZMod K)} (hXY : X ⊆ Y) {t t' : (Fin 3 → ZMod K) → ℂ}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {ξ : ActivityLeg N sc s} (hξ : IsActivityLeg p sc K X ξ) (v : ChamberSite N × s) :
    levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl t v ξ =
      levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl t' v ξ := by
  have hℓ : 1 ≤ ℓ := NeZero.one_le
  have hβ' := fun x ↦ hβ.exists_photonCube (NeZero.pos ℓ) hp x
  unfold levelZeroFluctuationField
  refine evalMatrix_apply_congr _ (fun x hx ↦ ?_) v
  have hsite := site_of_evalMatrix_holderQuotient_leg _ _ hx
  obtain ⟨y, hy, hxy⟩ := exists_torusSupDist_le_one_of_isActivityLeg hp hξ hsite
  have hcub : (levelZeroCubes sc K L x.1.1 ∩ Y).Nonempty :=
    ⟨cubeIndex sc K y, mem_inter.2 ⟨mem_levelZeroCubes.2 ⟨y, by
      rw [ZMod.torusSupDist_comm]; omega, rfl⟩, hXY hy⟩⟩
  have hatt : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty :=
    fun k hk ↦ by
      obtain ⟨c, hc⟩ := cubeNeighbours_inter_nonempty_of_isActivityLeg hp hNK (by omega) hξ hsite hk
      exact ⟨c, mem_inter.2 ⟨(mem_inter.1 hc).1, hXY (mem_inter.1 hc).2⟩⟩
  funext v'
  simp only [levelZeroDiagonal, diagonal_mul]
  rw [prod_levelZeroCubes_congr hNK hY htt' hcub,
    levelZeroCovariance_apply_congr γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc _ _ hNK
      (by omega) (fun d e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero hp γ w ρ _ _ Γ hℓ hβ' _
        bL 0 h) h2ℓ hY htt' hatt v']

omit [NeZero K] in
/-- **A column of `W̄_0^#(t)` at a leg admissible for `X` only reads the parameters of the
component of `X`** (barred half: `W̄_0^# = evalMatrix H_0 δ_{α,-B}`,
`levelZeroDiagonal_apply_congr`). -/
theorem barLevelZeroFluctuationField_apply_congr_of_parameters
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (hL : 1 ≤ L)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {X Y : Finset (Fin 3 → ZMod K)}
    (hXY : X ⊆ Y) {t t' : (Fin 3 → ZMod K) → ℂ}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {ξ : ActivityLeg N sc s} (hξ : IsActivityLeg p sc K X ξ) (v : ChamberSite N × s) :
    barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t v ξ =
      barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t' v ξ := by
  unfold barLevelZeroFluctuationField
  refine evalMatrix_apply_congr _ (fun x hx ↦ ?_) v
  obtain ⟨y, hy, hxy⟩ := exists_torusSupDist_le_one_of_isActivityLeg hp hξ
    (site_of_evalMatrix_holderQuotient_leg _ _ hx)
  have hcub : (levelZeroCubes sc K L x.1.1 ∩ Y).Nonempty :=
    ⟨cubeIndex sc K y, mem_inter.2 ⟨mem_levelZeroCubes.2 ⟨y, by
      rw [ZMod.torusSupDist_comm]; omega, rfl⟩, hXY hy⟩⟩
  funext v'
  exact levelZeroDiagonal_apply_congr hNK hY htt' hcub v'

end LevelZeroColumns

section LevelZeroSubvolume

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

open Classical in
/-- **The disconnected terms of the level-zero second localization vanish** ([NL1,
prop:rgnl-finite-locality] at `k = 0`; the premise `h𝒴` of
`sum_finiteActivity_fluctuationShift_filter_subset` at the level-zero `F`): for a family `𝒳` of
connected polymers containing every connected polymer, `X ∈ 𝒳` and `P ⊆ Xᶜ` with `X ∪ P ∉ 𝒳`,
the interpolated term of the shift `ψ ↦ ψ + W_0^#(t)`, `ψ̄ ↦ ψ̄ + W̄_0^#(t)` of `E_{≤3}(X)` and
`I(X)` vanishes: both have only the legs admissible for `X`
(`levelZeroFirstActivity_mem_supportAlg_isActivityLeg`, `localInteraction_mem_supportAlg_of_mem`),
whose columns only read the parameters of the component of `X`
(`levelZeroFluctuationField_apply_congr_of_parameters`,
`barLevelZeroFluctuationField_apply_congr_of_parameters`; `interpolate_secondFamily_eq_zero`). -/
theorem interpolate_secondFamily_levelZero_eq_zero [LinearOrder (ActivityLeg N sc s)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (h2ℓ : 2 * ℓ ≤ sc)
    (hL : 1 ≤ L) (hβ : IsTorusBlocks ℓ β) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected) (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    ∀ X ∈ 𝒳, ∀ P ⊆ univ \ X, X ∪ P ∉ 𝒳 →
      interpolate X P (secondFamily
        (fun t ↦ (fluctuationShift (pairMap
          (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl t)
          (barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t))).toLinearMap)
        (fun X ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
            (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
          (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
            (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) X))
        (fun X ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
            (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
          (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) X) = 0 := by
  intro X hX P _ hXP
  let _ : LinearOrder (ChamberSite N × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hS : ((univ.filter fun ξ : ActivityLeg N sc s ↦ IsActivityLeg p sc K X ξ :
      Finset (ActivityLeg N sc s)) : Set (ActivityLeg N sc s)) =
      {ξ | IsActivityLeg p sc K X ξ} := by
    ext ξ
    simp
  have h₃ := levelZeroFirstActivity_mem_supportAlg_isActivityLeg (sc := sc) γ w ρ p q L Zf 𝒳 X
  have hI : localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X ∈
        supportAlg ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} :=
    localInteraction_mem_supportAlg_of_mem _ _ m' (zero_mem _) (fun _ ha ↦ ha) (fun _ ha ↦ ha)
  rw [← hS] at h₃ hI
  let _ : DecidableEq (ActivityLeg N sc s) := LinearOrder.toDecidableEq
  refine interpolate_secondFamily_eq_zero (N := fun a ↦ {a}) (fun a ↦ mem_singleton_self a)
    (fun a u v ↦ by
      have hu := u.2
      have hv := v.2
      simp only [coe_singleton, Set.mem_singleton_iff] at hu hv
      rw [Subtype.ext (hu.trans hv.symm)]) ((h𝒳 X).1 hX)
    (fun h ↦ hXP ((h𝒳 _).2 (by rwa [biUnion_singleton_eq_self] at h))) _ _ _ _
    (S := univ.filter fun ξ : ActivityLeg N sc s ↦ IsActivityLeg p sc K X ξ)
    (Sb := univ.filter fun ξ : ActivityLeg N sc s ↦ IsActivityLeg p sc K X ξ)
    (map_eq_self_of_mem_supportAlg _ (fun _ hv ↦ apply_eq_self_of_mem_supportSpan _
      (fun _ hq ↦ by rw [pairMap_diagonal_single]; simp [Finset.mem_coe.1 hq]) hv) h₃)
    (map_eq_self_of_mem_supportAlg _ (fun _ hv ↦ apply_eq_self_of_mem_supportSpan _
      (fun _ hq ↦ by rw [pairMap_diagonal_single]; simp [Finset.mem_coe.1 hq]) hv) hI)
    fun Y t t' hY htt' hXY ↦ ⟨fun v j hj ↦ ?_, fun v j hj ↦ ?_⟩
  · exact levelZeroFluctuationField_apply_congr_of_parameters γ w ρ p β ℓ m Γ bL τ q α L hp hNK
      h2ℓ hL hβ Bl hXY hY htt' (mem_filter.1 hj).2 v
  · exact barLevelZeroFluctuationField_apply_congr_of_parameters p q α L hp hNK hL Bl hXY hY htt'
      (mem_filter.1 hj).2 v

/-- **NLM1 eq:rgnl-subvolume-substitution at `k = 0`** (QED3.tex 31a47c5 l.12425–12435; the
premise `hsub` of `isChargeConjugate_fluctuationActivity_of_val_eq` at the level-zero local terms
`F = levelZeroFiniteActivity`): for the source's polymer family (every connected polymer, in both
localizations, l.12012–12024), aligned blocks of side `ℓ` with `2ℓ ≤ s` and every union `U` of
cubes, the level-zero `F` on the polymers inside `U` is the substitution `I_{1_U}`
(`ψ^# ↦ ψ^# + W_0^#(1_U, 𝒜 + 𝒞) W`, `ψ̄^# ↦ ψ̄^# + W̄_0^#(1_U, 𝒜 + 𝒞) W̄`) of
`𝒱 = ad ∑_{X ⊆ U} (E_{≤3}(X) + I(X)) - ∑_{X ⊆ U} I(X)`:
`∑_{Y ⊆ U} F(Y) = (inl ∘ (W(1_U), W̄(1_U)) + inr)_* ∑_{X ⊆ U} (E_{≤3}(X) + I(X)) -
inr_* ∑_{X ⊆ U} I(X)` (`sum_finiteActivity_fluctuationShift_filter_subset`, the disconnected
terms by `interpolate_secondFamily_levelZero_eq_zero`). -/
theorem sum_levelZeroFiniteActivity_filter_subset [LinearOrder (ActivityLeg N sc s)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (h2ℓ : 2 * ℓ ≤ sc)
    (hL : 1 ≤ L) (hβ : IsTorusBlocks ℓ β) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (U : Finset (Fin 3 → ZMod K)) :
    ∑ Y ∈ 𝒳 with Y ⊆ U, levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y =
      ExteriorAlgebra.map (LinearMap.inl ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) (vertex U))
            (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) (vertex U)) +
          LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
        (∑ X ∈ 𝒳 with X ⊆ U,
          (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
              (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
              (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) X +
            localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
              (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
              (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) -
      ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))
        (∑ X ∈ 𝒳 with X ⊆ U, localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) := by
  let _ : LinearOrder (ChamberSite N × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hid : (ExteriorAlgebra.map
      (LinearMap.id : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)).toLinearMap = LinearMap.id := by
    rw [ExteriorAlgebra.map_id, AlgHom.toLinearMap_id]
  have hid' : (ExteriorAlgebra.map (LinearMap.prodMap
      (LinearMap.id : ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)
      (LinearMap.id : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))).toLinearMap =
      LinearMap.id := by
    rw [LinearMap.prodMap_id, ExteriorAlgebra.map_id, AlgHom.toLinearMap_id]
  have h0 := interpolate_secondFamily_levelZero_eq_zero γ w ρ p β ℓ m Γ bL τ q α L hp hNK h2ℓ hL
    hβ m' Zf h𝒳 (ζ.1 + ζ.2)
  have key := sum_finiteActivity_fluctuationShift_filter_subset 𝒳
    (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
    (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) 𝒳
    (fun t ↦ pairMap (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) t))
    (fun X ↦ localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) U
    (fun X hX P hP hXP ↦ by simp only [hid]; exact h0 X hX P hP hXP)
  simp only [hid, hid'] at key
  unfold levelZeroFiniteActivity
  exact key

/-- **Witness of the data hypotheses of `sum_levelZeroFiniteActivity_filter_subset`** at the
source's level-zero data with `L = 5`, `M = 25`, `K' = 13`: the reduction `torusCast` maps unit
vectors to unit vectors, the cubes of side `s = M = 25` tile `(ℤ/5·25·13)³` in `K = 65` cubes,
`2ℓ ≤ s` at `ℓ = L = 5`, `1 ≤ L`, the `L`-blocks are aligned blocks of side `5`, and the
connected polymers form a family `𝒳` as required. -/
theorem levelZeroSubvolumeData_five :
    (∀ μ : Fin 3, ZMod.torusCast (5 ^ 0 * (5 * (25 * 13))) (Pi.single μ 1) = Pi.single μ 1) ∧
      25 * (5 * 13) = 5 ^ 0 * (5 * (25 * 13)) ∧ 2 * 5 ≤ 25 ∧ 1 ≤ 5 ∧
      IsTorusBlocks 5 (fun x : Fin 3 → ZMod (5 ^ 0 * (5 * (25 * 13))) ↦
        EuclideanSpace.torusCoarse 5 (25 * 13)
          (EuclideanSpace.torusCoarse (5 ^ 0) (5 * (25 * 13)) x)) ∧
      ∃ 𝒳 : Finset (Finset (Fin 3 → ZMod (5 * 13))), ∀ X, X ∈ 𝒳 ↔
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (5 * 13))).induce
          (X : Set (Fin 3 → ZMod (5 * 13)))).Connected := by
  classical
  refine ⟨fun μ ↦ ZMod.torusCast_single _ μ, by norm_num, by norm_num, by norm_num, ?_,
    ⟨univ.filter fun X : Finset (Fin 3 → ZMod (5 * 13)) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (5 * 13))).induce
        (X : Set (Fin 3 → ZMod (5 * 13)))).Connected, fun X ↦ by simp⟩⟩
  have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (5 ^ 0) 5 (25 * 13)
  rwa [show 5 * 5 ^ 0 = 5 by norm_num] at h

end LevelZeroSubvolume

end AbelianGauge
