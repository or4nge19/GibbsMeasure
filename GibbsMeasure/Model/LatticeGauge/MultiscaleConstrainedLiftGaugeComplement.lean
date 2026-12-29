/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedLiftGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerGaugeInvariance

/-!
# The gauge clause of the print's `H` at the print's operator `Δ_π` and the print's averages

T. Bałaban, CMP 99 (1985), 389: `G⁻¹ = Δ_π + D R D* + Q* a Q` ((3.122), p. 420) with
`⟨A, Δ_π A⟩ = ⟨A - D G' R D* A, Δ (A - D G' R D* A)⟩` ((3.119), p. 419), every operator on `Ω₀`
with Dirichlet conditions on `Ω₀ᶜ` (p. 417); "RD*GQ* = 0, hence QGDR = 0" (3.124), p. 420, from
(3.115), p. 418, and the invariance of `⟨A, Δ_π A⟩` under the gauge transformations `λ ∈ N(Q')`
(p. 419); with `H B = G Q* (Q G Q*)⁻¹ B` (3.126) the second clause of CMP 102 (1985), 277, (45),
p. 285, `R D* H B = 0`. Here `Δ_π` is the compression to the `1`-forms of `S` of
`(1 - D 𝖵)ᴴ M (1 - D 𝖵)`, `𝖵 = G' R D*` the Landau gauge function of `S`
(`multiscaleLandauGauge`), for EVERY matrix `M` on the links in the place of the Hessian `Δ`.

* `multiscaleLandauGauge_mulVec_torusDiffMatrix_mulVec_eq_self`: `𝖵 D λ = λ` for `λ ∈ N(Q')`
  (the gauge function of a pure gauge is the gauge transformation itself);
* `gaugeComplement_submatrix_mulVec_torusDiffMatrix_eq_zero`: `Δ_π D λ = 0` for `λ ∈ N(Q')`, every
  `M`: the invariance of the print's `Δ_π` (p. 419) as a theorem;
* `exists_landau_mul_torusDiff_conjTranspose_mul_inv_gaugeComplement_eq_zero`: (3.124) in both
  forms and the second clause of (45) at the print's `Δ_π` for every Hermitian `M`, at the
  print's averages, with (3.115) on `N(Q')`
  (`exists_mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero`).

WEAKER THAN THE PRINT, FIRST: the hypothesis on the background is that its loops of every level
are within a radius `r₀` of `1` (`TowerLoopsNear`), in the place of (3.35); the averages are the
carrier's tower averages with the contour family, a READING of `Q_j(U)` of (3.15) and of `Q'_j(U)`
of (3.18)–(3.19), p. 393; the inverses `G'` and `(Q' G'² Q'*)⁻¹` of `S` are units by hypothesis;
the Gaussian integral (3.125) is replaced by linear algebra.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15)–(3.25), pp. 393–394, (3.115)–(3.126), pp. 418–420.
* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (45), p. 285.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Domain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The Landau gauge function of a pure gauge is the gauge transformation** (T. Bałaban, CMP 99
(1985), 389, (3.21)–(3.25), p. 394: `λ = G' R D* A` is the function of `N(Q')` with
`Δ_U λ = R D* A`; at `A = D λ₀`, `λ₀ ∈ N(Q')`, `R D* D λ₀ = R Δ_U λ₀ = Δ_U λ₀`): on a union of
cells `S`, for an averaging `Q'` that reads each cell on its sites, with `G'` and `Q' G'² Q'*` of
`S` units, at every background `U`, `𝖵 (D λ) = λ` for every `λ` on the fields of `S` with
`Q' λ = 0`, `D` the covariant differences on the fields of `S`. -/
theorem multiscaleLandauGauge_mulVec_torusDiffMatrix_mulVec_eq_self
    (hgeom : IsMultiscaleGeometry L k Ω) {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q' b y ≠ 0 → layerCorner L k Ω y.1 = b.1) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {a : ℝ} (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q' a))
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hl : averageOn S L k Ω Q' *ᵥ l = 0) :
    multiscaleLandauGauge S L k Ω U Q' a *ᵥ
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) = l := by
  refine (eq_multiscaleLandauGauge_mulVec hgeom hsupp S hS hB hl ?_).symm
  rw [mulVec_mulVec l, ← laplacianOn_eq_conjTranspose_mul]
  exact ((multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK
    (laplacianOn S U *ᵥ l)).2 ⟨l, hl, rfl⟩).symm

/-- **The print's `Δ_π` annihilates the gauge directions of `N(Q')`** (T. Bałaban, CMP 99 (1985),
389, p. 419: `⟨A, Δ_π A⟩ = ⟨A - D G' R D* A, Δ (A - D G' R D* A)⟩` (3.119) is invariant under
`A ↦ A + D λ`, `λ ∈ N(Q')`): on a union of cells `S`, for an averaging `Q'` that reads each cell on
its sites, with `G'` and `Q' G'² Q'*` of `S` units, at every background `U` and for EVERY matrix
`M` on the links, the compression to the `1`-forms of `S` of `(1 - D 𝖵)ᴴ M (1 - D 𝖵)`
(`𝖵` the Landau gauge function of `S`) vanishes at `D λ` for every `λ` with `Q' λ = 0`:
`(1 - D 𝖵) D λ = 0` (`multiscaleLandauGauge_mulVec_torusDiffMatrix_mulVec_eq_self`), and `D λ`
vanishes on the links without an end point in `S` (`torusDiffMatrix_apply_eq_zero`). -/
theorem gaugeComplement_submatrix_mulVec_torusDiffMatrix_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q' b y ≠ 0 → layerCorner L k Ω y.1 = b.1) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {a : ℝ} (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q' a))
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hl : averageOn S L k Ω Q' *ᵥ l = 0) :
    ((1 - (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        multiscaleLandauGauge S L k Ω U Q' a)ᴴ * M *
      (1 - (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        multiscaleLandauGauge S L k Ω U Q' a)).submatrix
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
      ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) = 0 := by
  have h0 : ∀ q : ((ι → ZMod n) × ι) × κ, ¬(q.1.1 ∈ S ∨ q.1.1 + Pi.single q.1.2 1 ∈ S) →
      ((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) q = 0 :=
    fun q hq ↦ by
      obtain ⟨h₀, h₁⟩ := not_or.1 hq
      simp only [mulVec, dotProduct, submatrix_apply, id]
      exact Finset.sum_eq_zero fun y _ ↦ by
        rw [torusDiffMatrix_apply_eq_zero U (b := q) (y := y.1) (fun h ↦ h₀ (h ▸ y.2))
          (fun h ↦ h₁ (h ▸ y.2)), zero_mul]
  have key : ∀ M' : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      M' *ᵥ ((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) = 0 →
      M'.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) = 0 := by
    intro M' hM'
    funext i
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun q : ((ι → ZMod n) × ι) × κ ↦ q.1.1 ∈ S ∨ q.1.1 + Pi.single q.1.2 1 ∈ S)
      (fun q ↦ M' i.1 q * ((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) q)
    have hz : ∑ q : {q : ((ι → ZMod n) × ι) × κ //
        ¬(q.1.1 ∈ S ∨ q.1.1 + Pi.single q.1.2 1 ∈ S)},
        M' i.1 q.1 * ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) q.1 = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [h0 q.1 q.2, mul_zero]
    rw [hz, add_zero] at hsplit
    exact hsplit.trans (congrFun hM' i.1)
  have h1 : (1 - (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
      multiscaleLandauGauge S L k Ω U Q' a) *ᵥ ((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ l) = 0 := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec,
      multiscaleLandauGauge_mulVec_torusDiffMatrix_mulVec_eq_self hgeom hsupp hS hB hK hl,
      sub_self]
  refine key _ ?_
  rw [← mulVec_mulVec, h1, mulVec_zero]

end Domain

section Print

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- Said first: the print's averages `Q_j(U)` of (3.15) and `Q'_j(U)` of (3.18)–(3.19) (T.
Bałaban, CMP 99 (1985), 389, p. 393) are read as the carrier's tower averages with the contour
family, the averages of the cells as the cell matrix of their kernels; the operators are on the
`1`-forms and the fields of a domain `S` with Dirichlet conditions on `Sᶜ` (p. 417), `S` a union of
cells. WEAKER THAN THE PRINT: the loops of every level of the background within `r₀` of `1`
(`TowerLoopsNear`) in the place of (3.35); `G'` and `Q' G'² Q'*` of `S` units by hypothesis; the
Gaussian integral (3.125) replaced by linear algebra.

**CMP 99 (3.124) and the second clause of CMP 102 (45) at the print's operator and averages**:
there is `r₀ > 0`, chosen before the volume, the background, the depth, the domains, `S`, the line
sums, `a`, `M` and `W`, such that at every background whose loops of every level are within `r₀`
of `1`, on every multiscale geometry of depth `k ≤ K` and every union of cells `S`, for `Q` the
print's line sums, `Qs` their columns on the `1`-forms of `S`, `D` the covariant differences at
`Ad U` on the `1`-forms of `S`, `R` the Landau projection of the print's cell averages, every
Hermitian `M` on the links and `Δ_π` the compression of `(1 - D 𝖵)ᴴ M (1 - D 𝖵)` ((3.119),
p. 419), every Hermitian weight `W`, and `G⁻¹ = Δ_π + D R D* + Qsᴴ W Qs` ((3.122), p. 420):
`R D* G Qs* = 0`, `Qs G D R = 0` ((3.124)) and `R D* H = 0` for `H = G Qs* (Qs G Qs*)⁻¹`
((3.126); CMP 102 (1985), 277, (45), p. 285). -/
theorem exists_landau_mul_torusDiff_conjTranspose_mul_inv_gaugeComplement_eq_zero
    {L : ℕ} [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r₀ > 0, ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r₀ U → ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      k ≤ K → IsMultiscaleGeometry L k Ω → ∀ S : Finset (ι → ZMod (towerSize L N K)),
      (∀ x ∈ S, layerCorner L k Ω x ∈ S) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ a : ℝ,
      IsUnit (multiscaleOperatorOn S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a) →
      IsUnit (cornerGreenSq S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a) →
      ∀ M : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ, Mᴴ = M →
      ∀ W : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ, Wᴴ = W →
      ∀ D : Matrix (BondOn S κ) {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ,
      D = (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ) →
      ∀ R : Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
        {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ,
      R = multiscaleLandauProjection S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a →
      ∀ Δπ : Matrix (BondOn S κ) (BondOn S κ) ℂ,
      Δπ = ((1 - (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
            id (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
          multiscaleLandauGauge S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * M *
        (1 - (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
            id (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
          multiscaleLandauGauge S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) a)).submatrix
        (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) →
      ∀ Qs : Matrix (LevelBond S L k Ω × κ) (BondOn S κ) ℂ, Qs = Q.submatrix id Subtype.val →
        R * Dᴴ * (Δπ + D * R * Dᴴ + Qsᴴ * W * Qs)⁻¹ * Qsᴴ = 0 ∧
          Qs * (Δπ + D * R * Dᴴ + Qsᴴ * W * Qs)⁻¹ * D * R = 0 ∧
          R * Dᴴ * Matrix.constrainedMinimizer (Δπ + D * R * Dᴴ + Qsᴴ * W * Qs)⁻¹ Qs = 0 := by
  obtain ⟨r₀, hr₀, H3115⟩ :=
    exists_mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero (ι := ι) (L := L) b
      hτ hb
  refine ⟨r₀, hr₀, fun N K _ U hU k Ω hkK hgeom S hS Q hQ a hBu hKu M hM W hW D hD R hR Δπ hΔπ
    Qs hQs ↦ ?_⟩
  have hsupp : ∀ (c y : (ι → ZMod (towerSize L N K)) × κ), cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
        (selfAdjoint.adjointColour b τ hτ hb)) c y ≠ 0 → layerCorner L k Ω y.1 = c.1 :=
    fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h
  have hΔh : Δπᴴ = Δπ := by
    rw [hΔπ]
    exact (isHermitian_conjTranspose_mul_mul _ hM).submatrix _
  subst hD hR hQs
  exact landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero hgeom hsupp
    hS hBu hKu hW hΔh rfl rfl (fun l hl ↦ H3115 N K U hU k Ω hkK hgeom S hS Q hQ l hl)
    (fun l hl ↦ by
      rw [hΔπ]
      exact gaugeComplement_submatrix_mulVec_torusDiffMatrix_eq_zero hgeom hsupp hS hBu hKu M hl)

end Print

end LatticeGauge.Multiscale
