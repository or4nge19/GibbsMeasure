/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualChainStep
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferUnitMul
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Unitary

/-!
# The gauge covariance of the dual slab operator on both boundary spaces

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299: the slab operator `𝔖[G_j]` depends only on the cross-section and the two endpoints of
the slab. Two tori with the same cross-section read backgrounds on a slab window that differ by
the coboundary `d g` of a gauge `g = ±1` of the cylinder (for the first fold of
`prop:fold-any-side`, L4496–4503, at an odd side `n`: `readLinkField_cubicTorus_eq_diagTorus_mul_
gauge`). Such a gauge is in general NOT trivial at the crossing sites of either level of a slab;
it acts on BOTH boundary spaces, by the diagonal Fock signs `W(g)` of the crossing modes:

  `𝔖[u · d g; G'] = W_up(g) 𝔖[u; G] W_low(g)`,

`G'` the insertion `G` with every generator multiplied by `g` at its photon site (`G' = G` for a
photon insertion). Both `W` are unitary, so the two slab operators have the same Schatten norms.

* `AbelianGauge.fockWeight_mul_gauge_eq`, `AbelianGauge.fockWeight_mul_gauge_apply`: the matrix
  identities `β (L F U) α P = (β L) F α (U P)` and `((β L) F α (U P))_{I I'} =
  L(I) (β F α P)_{I I'} U(I')` for diagonal Fock weights and `U P = P U`.
* `AbelianGauge.dualSlabEntry_mul_gaugeLinkField_eq` (generalizes
  `dualSlabEntry_mul_gaugeLinkField`, which assumes `g = 1` at the lower crossing sites): the
  lower gauge is a Fock weight on the left, absorbed in the weights `β` of the lower crossing
  modes; the upper gauge multiplies the matrix `P` of the upper Fock states.
* `AbelianGauge.dualSlabEntry_mul_gaugeLinkField_apply`: the entries are
  `W_low(I) · entry(I, I') · W_up(I')` when `P` commutes with the diagonal Fock weights.
* `AbelianGauge.dualGaugeOp`, `dualGaugeOp_mem_unitary`: the diagonal Fock signs
  `F(z, ⟨c, I⟩) ↦ ∏_{q ∈ I} ε_c(q) F(z, ⟨c, I⟩)` on the dual mirror spaces, unitary.
* `AbelianGauge.dualSlabOp_mul_gaugeLinkField` (GAUGE-COV) and
  `AbelianGauge.schattenNorm_dualSlabOp_mul_gaugeLinkField`: the covariance and the equality of
  the Schatten norms, with no integrability hypothesis
  (`MeasureTheory.transferOp_eq_unitMul_comp_comp_unitMul`).
* `AbelianGauge.dualSlabOp_fockWeight_mul_eq_comp`,
  `AbelianGauge.schattenNorm_dualSlabOp_fockParity`: a diagonal Fock weight on the upper Fock
  states is `W` on the left; the closing parity does not change the Schatten norms.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §4.2 (`eq:slab-kernel`, `eq:slab-trace`), §10
  `prop:unequal-slabs`, `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### Matrix identities for diagonal Fock weights -/

section FockWeight

variable {K K' : Type*} [DecidableEq K] [DecidableEq K'] [Fintype K] [Fintype K']

/-- **A diagonal Fock weight on the lower Fock states is absorbed in the lower weights**:
`β (L F U) α P = (β L) F α (U P)` (diagonal Fock weights commute). -/
theorem fockWeight_mul_gauge_eq (β L : K → ℂ) (U α : K' → ℂ)
    (F : Matrix (Finset K) (Finset K') ℂ) (P : Matrix (Finset K') (Finset K') ℂ) :
    fockWeight β * (fockWeight L * F * fockWeight U) * fockWeight α * P =
      fockWeight (fun q ↦ β q * L q) * F * fockWeight α * (fockWeight U * P) := by
  have e1 : fockWeight (fun q ↦ β q * L q) = fockWeight β * fockWeight L :=
    (fockWeight_mul β L).symm
  have hUα : fockWeight U * fockWeight α = fockWeight α * fockWeight U := by
    rw [fockWeight_mul, fockWeight_mul, mul_comm]
  rw [e1]
  calc fockWeight β * (fockWeight L * F * fockWeight U) * fockWeight α * P =
        fockWeight β * fockWeight L * F * (fockWeight U * fockWeight α) * P := by
          simp only [Matrix.mul_assoc]
    _ = fockWeight β * fockWeight L * F * fockWeight α * (fockWeight U * P) := by
          rw [hUα]
          simp only [Matrix.mul_assoc]

/-- **The entries of a matrix with diagonal Fock weights on both sides**: for `U P = P U`,
`((β L) F α (U P))_{I I'} = (∏_{q ∈ I} L q) (β F α P)_{I I'} ∏_{q ∈ I'} U q`. -/
theorem fockWeight_mul_gauge_apply (β L : K → ℂ) (U α : K' → ℂ)
    (F : Matrix (Finset K) (Finset K') ℂ) (P : Matrix (Finset K') (Finset K') ℂ)
    (hP : fockWeight U * P = P * fockWeight U) (I : Finset K) (I' : Finset K') :
    (fockWeight (fun q ↦ β q * L q) * F * fockWeight α * (fockWeight U * P)) I I' =
      (∏ q ∈ I, L q) * (fockWeight β * F * fockWeight α * P) I I' * ∏ q ∈ I', U q := by
  have e1 : fockWeight (fun q ↦ β q * L q) = fockWeight L * fockWeight β := by
    rw [fockWeight_mul]
    congr 1
    funext q
    exact mul_comm _ _
  have e2 : fockWeight (fun q ↦ β q * L q) * F * fockWeight α * (fockWeight U * P) =
      fockWeight L * (fockWeight β * F * fockWeight α * P) * fockWeight U := by
    rw [e1, hP]
    simp only [Matrix.mul_assoc]
  rw [e2]
  generalize fockWeight β * F * fockWeight α * P = Y
  simp only [fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [DecidableEq K] [Fintype K] in
/-- **A diagonal Fock weight on the upper Fock states** of a matrix that commutes with it:
`(A (U P))_{I I'} = (A P)_{I I'} ∏_{q ∈ I'} U q`. -/
theorem mul_fockWeight_mul_apply (U : K' → ℂ) (A : Matrix (Finset K) (Finset K') ℂ)
    (P : Matrix (Finset K') (Finset K') ℂ) (hP : fockWeight U * P = P * fockWeight U)
    (I : Finset K) (I' : Finset K') :
    (A * (fockWeight U * P)) I I' = (A * P) I I' * ∏ q ∈ I', U q := by
  rw [hP, ← Matrix.mul_assoc]
  generalize A * P = Y
  simp only [fockWeight, Matrix.mul_diagonal]

end FockWeight

/-! ### The entries of the dual slab operator under a gauge of the background -/

section Entry

open scoped ComplexConjugate

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

/-- **A gauge transformation of the background of a slab acts on both boundary spaces** (the
generalization of `dualSlabEntry_mul_gaugeLinkField` to a gauge `g = ±1` that need not be
trivial at the lower crossing sites): the dual slab entries in the background `u · d g` with the
matrix `P` on the upper Fock states and the insertion `G'` (`G` with every generator multiplied
by `g` at its photon site) are those in the background `u` with the lower weights `β · g` (`g`
read at the site above the lower level of each mode), the matrix `diag(g) P` (`g` read at the
site below the upper level of each mode, translated by the step `v`) and the insertion `G`
(`AffineSignedPerm.slabFock_of_gauge`). -/
theorem dualSlabEntry_mul_gaugeLinkField_eq (hm : m ⬝ᵥ m ∣ 2) {o o' H : ℤ} (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))) (G D)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap (u * gaugeLinkField p g) β α P θ G' =
      dualSlabEntry h m p hfin r γ w ρ M v hH hgap u
        (fun q ↦ β q * (g (ofLex (ofLex q).1).2.1.1.1 : ℂ)) α
        (fockWeight (fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦
          (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ)) * P) θ G := by
  have hsq : ∀ x, ((g x : Circle) : ℂ) * (g x : ℂ) = 1 := fun x ↦ by
    rcases hg x with h' | h' <;> rw [h'] <;> simp
  have hinv : ∀ x, (((g x)⁻¹ : Circle) : ℂ) = (g x : ℂ) := fun x ↦ by
    rcases hg x with h' | h' <;> rw [h'] <;> simp
  funext ξ y ξ' I I'
  simp only [dualSlabEntry]
  set D := slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1
  rw [slabBlockMatrix_congr γ w ρ M hm
    (u := slabLinkField p hfin 0 r (u * gaugeLinkField p g) D)
    (u' := slabLinkField p hfin 0 r u D * gaugeLinkField p g) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf, Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_of_gauge v hH hgap (g := fun z ↦ (g z.1.1.1 : ℂ)) (fun z ↦ hsq _)
      (fun z z' ↦ by rw [slabBlockMatrix_mul_gaugeLinkField, hinv]) (G D) (G' D) (hG D)]
  rw [fockWeight_mul_gauge_eq]
  rfl

/-- **The dual slab entries under a gauge of the background**, entrywise: for a matrix `P` on
the upper Fock states commuting with the diagonal Fock weights, the entry from `I` to `I'` in the
background `u · d g` with the insertion `G'` is `(∏_{q ∈ I} g) · entry(I, I') · ∏_{q ∈ I'} g`
in the background `u` with the insertion `G`, `g` read at the crossing sites inside the slab
(`dualSlabEntry_mul_gaugeLinkField_eq`, `fockWeight_mul_gauge_apply`). -/
theorem dualSlabEntry_mul_gaugeLinkField_apply (hm : m ⬝ᵥ m ∣ 2) {o o' H : ℤ} (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))) (G D))
    (ξ : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap (u * gaugeLinkField p g) β α P θ G' ξ y ξ' I I' =
      (∏ q ∈ I, (g (ofLex (ofLex q).1).2.1.1.1 : ℂ)) *
        dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α P θ G ξ y ξ' I I' *
        ∏ q ∈ I', (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ) := by
  rw [dualSlabEntry_mul_gaugeLinkField_eq p hfin r γ w ρ M hm v hH hgap u hg β α P θ G G' hG]
  unfold dualSlabEntry
  rw [fockWeight_mul_gauge_apply _ _ _ _ _ _ (hP _)]
  ring

/-- **A diagonal Fock weight on the upper Fock states multiplies the dual slab entries**: for a
matrix `P` commuting with the diagonal Fock weights, the entry with the matrix `diag(ε) P` is the
entry with `P` times `∏_{q ∈ I'} ε q` (`mul_fockWeight_mul_apply`). -/
theorem dualSlabEntry_fockWeight_mul_apply {o o' H : ℤ} (v : X) (hH : H = h v + o')
    (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (ε : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (ξ : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α (fockWeight ε * P) θ G ξ y ξ' I I' =
      dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α P θ G ξ y ξ' I I' *
        ∏ q ∈ I', ε q := by
  unfold dualSlabEntry
  rw [mul_fockWeight_mul_apply _ _ _ (hP _)]
  ring

end Entry

/-! ### The diagonal Fock signs of the dual mirror spaces and the covariance of the slab operator -/

section SlabOp

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] (ofs : O → ℤ)

omit [DecidableEq X] [DecidableEq Sp] in
/-- **The diagonal Fock signs `W(ε)` of the dual mirror spaces** (the gauge unitary of a
boundary space): the multiplication of `F(z, ⟨c, I⟩)` by `∏_{q ∈ I} ε_c(q)`, for unimodular
weights `ε` of the crossing modes of every class (`Lp.unitMulₗᵢ`). -/
noncomputable def dualGaugeOp [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (ε : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hε : ∀ o q, ‖ε o q‖ = 1) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) :=
  (Lp.unitMulₗᵢ (fun x : (Σ c : O, DualMirrorVar p hfin ofs c) ×
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ↦ ∏ q ∈ x.2.2, ε x.2.1 q)
    ((measurable_of_countable fun I : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2) ↦
      ∏ q ∈ I.2, ε I.1 q).comp measurable_snd)
    fun x ↦ by
      rw [norm_prod]
      exact Finset.prod_eq_one fun q _ ↦ hε _ _).toContinuousLinearMap

omit [DecidableEq X] [DecidableEq Sp] [DecidableEq O]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] in
/-- **The diagonal Fock signs are unitary** (`Lp.unitMulₗᵢ_surjective`). -/
theorem dualGaugeOp_mem_unitary [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (ε : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hε : ∀ o q, ‖ε o q‖ = 1) :
    dualGaugeOp p hfin r ofs ε hε ∈ unitary _ :=
  LinearIsometry.toContinuousLinearMap_mem_unitary _ (Lp.unitMulₗᵢ_surjective _ _ _)

/-- **GAUGE-COV: the dual slab operator under a gauge of the background, on both boundary
spaces** (the boundary data of a slab depend only on the cross-section and the endpoints, [LP1]
`prop:unequal-slabs` L4297–4299, for two backgrounds that differ by a gauge `g = ±1` of the
cylinder, e.g. `readLinkField_cubicTorus_eq_diagTorus_mul_gauge` at an odd side): for a matrix
`P` on the upper Fock states commuting with the diagonal Fock weights (`P = 1`, the closing
parity) and the insertion `G'` (`G` with every generator multiplied by `g` at its photon site),

  `𝔖[u · d g; G'] = W_up(g) 𝔖[u; G] W_low(g)`,

`W_up` the signs of `g` at the sites below the upper level (translated by the step `v`), `W_low`
those at the sites above the lower level (`dualGaugeOp`, unitary). No integrability hypothesis
(`MeasureTheory.transferOp_eq_unitMul_comp_comp_unitMul`,
`dualSlabEntry_mul_gaugeLinkField_apply`). -/
theorem dualSlabOp_mul_gaugeLinkField [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (hm : m ⬝ᵥ m ∣ 2) (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (G D)) :
    dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap (u * gaugeLinkField p g) β α P θ G' =
      dualGaugeOp p hfin r ofs (fun _ q ↦ (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ))
          (fun _ _ ↦ Circle.norm_coe _) ∘L
        dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u β α P θ G ∘L
        dualGaugeOp p hfin r ofs (fun _ q ↦ (g (ofLex (ofLex q).1).2.1.1.1 : ℂ))
          (fun _ _ ↦ Circle.norm_coe _) := by
  unfold dualSlabOp dualGaugeOp
  refine transferOp_eq_unitMul_comp_comp_unitMul _ _ _ _ _ _ fun x y x' I' I ↦ ?_
  obtain ⟨a, z⟩ := x
  obtain ⟨b, z'⟩ := x'
  obtain ⟨d', K'⟩ := I'
  obtain ⟨d, K⟩ := I
  change _ = (∏ q ∈ K', (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ)) * _ *
    ∏ q ∈ K, (g (ofLex (ofLex q).1).2.1.1.1 : ℂ)
  by_cases hc : a = c ∧ b = c'
  · obtain ⟨rfl, rfl⟩ := hc
    rw [sigmaKernel_mk, sigmaKernel_mk]
    unfold dualSlabKernel
    rw [transpose_apply, transpose_apply]
    by_cases hd : d = a ∧ d' = b
    · obtain ⟨rfl, rfl⟩ := hd
      rw [sigmaBlock_apply_mk, sigmaBlock_apply_mk, of_apply, of_apply,
        dualSlabEntry_mul_gaugeLinkField_apply p hfin r γ w ρ M hm v hH hgap u hg β α P hP θ G G'
          hG]
      ring
    · rw [sigmaBlock_apply_of_not _ _ _ hd, sigmaBlock_apply_of_not _ _ _ hd, mul_zero, zero_mul]
  · rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ hc]
    simp

/-- **GAUGE-COV for the Schatten norms**: under the hypotheses of `dualSlabOp_mul_gaugeLinkField`,
`‖𝔖[u · d g; G']‖_p = ‖𝔖[u; G]‖_p` for every exponent `p`
(`ContinuousLinearMap.schattenNorm_comp_comp_of_mem_unitary`, `dualGaugeOp_mem_unitary`). -/
theorem schattenNorm_dualSlabOp_mul_gaugeLinkField [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (hm : m ⬝ᵥ m ∣ 2) (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (G D)) (e : ℝ) :
    (dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap (u * gaugeLinkField p g) β α P θ
        G').schattenNorm e =
      (dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u β α P θ G).schattenNorm e := by
  rw [dualSlabOp_mul_gaugeLinkField p hfin r γ w ρ M ofs hm c c' v hH hgap u hg β α P hP θ G G'
    hG]
  exact ContinuousLinearMap.schattenNorm_comp_comp_of_mem_unitary
    (dualGaugeOp_mem_unitary _ _ _ _ _ _) (dualGaugeOp_mem_unitary _ _ _ _ _ _) _ e

/-- **A diagonal Fock weight on the upper Fock states is `W` on the left**: for unimodular
weights `ε` and a matrix `P` commuting with the diagonal Fock weights, the slab operator with the
matrix `diag(ε) P` is `W(ε) 𝔖[P]` (`dualGaugeOp`; `MeasureTheory.transferOp_eq_unitMul_comp_of_mul`,
`dualSlabEntry_fockWeight_mul_apply`). -/
theorem dualSlabOp_fockWeight_mul_eq_comp [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (ε : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hε : ∀ o q, ‖ε o q‖ = 1)
    (P : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)) :
    dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u β α (fockWeight (ε c') * P) θ G =
      dualGaugeOp p hfin r ofs ε hε ∘L
        dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u β α P θ G := by
  unfold dualSlabOp dualGaugeOp
  refine transferOp_eq_unitMul_comp_of_mul _ _ _ fun x y x' I' I ↦ ?_
  obtain ⟨a, z⟩ := x
  obtain ⟨b, z'⟩ := x'
  obtain ⟨d', K'⟩ := I'
  obtain ⟨d, K⟩ := I
  change _ = (∏ q ∈ K', ε d' q) * _
  by_cases hc : a = c ∧ b = c'
  · obtain ⟨rfl, rfl⟩ := hc
    rw [sigmaKernel_mk, sigmaKernel_mk]
    unfold dualSlabKernel
    rw [transpose_apply, transpose_apply]
    by_cases hd : d = a ∧ d' = b
    · obtain ⟨rfl, rfl⟩ := hd
      rw [sigmaBlock_apply_mk, sigmaBlock_apply_mk, of_apply, of_apply,
        dualSlabEntry_fockWeight_mul_apply p hfin r γ w ρ M v hH hgap u β α (ε d') P hP θ G]
      ring
    · rw [sigmaBlock_apply_of_not _ _ _ hd, sigmaBlock_apply_of_not _ _ _ hd, mul_zero]
  · rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ hc]
    simp

/-- **The closing parity does not change the Schatten norms of a slab operator**:
`‖𝔖[fockParity]‖_p = ‖𝔖[1]‖_p` (`dualSlabOp_fockWeight_mul_eq_comp` with `ε = -1`,
`fockWeight_neg_one`; `ContinuousLinearMap.schattenNorm_comp_of_mem_unitary`). -/
theorem schattenNorm_dualSlabOp_fockParity [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)) (e : ℝ) :
    (dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u β α fockParity θ G).schattenNorm e =
      (dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u β α 1 θ G).schattenNorm e := by
  have key := dualSlabOp_fockWeight_mul_eq_comp p hfin r γ w ρ M ofs c c' v hH hgap u β α
    (fun _ _ ↦ -1) (fun _ _ ↦ by rw [norm_neg, norm_one]) 1
    (fun d ↦ by rw [Matrix.mul_one, Matrix.one_mul]) θ G
  simp only [Matrix.mul_one, fockWeight_neg_one] at key
  rw [key]
  exact ContinuousLinearMap.schattenNorm_comp_of_mem_unitary (dualGaugeOp_mem_unitary _ _ _ _ _ _)
    _ e

end SlabOp

end AbelianGauge
