/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChainDirac
public import GibbsMeasure.Model.ChamberDirac.Mirror
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd

/-!
# The fermion matrices of the slabs of a chain, as functions of the slab variables

A torus `T` is cut along a chain of levels of its cylinder `X` (`ChamberChainGauss`). This file
writes the fermion side of every slab as a function of the variables of the slab alone
(`CubicalCochain.SlabCellVar`, read on the torus by `CubicalCochain.readSlab`).

* **Torus entries are cylinder entries** (`chamberDirac_chamberProj`): between two chamber sites
  whose keys differ by at most `2`, read on the torus at `v`, the chamber Dirac matrix of the torus
  is that of the cylinder in the link field of the torus read at `v` (`readLinkField`), when the
  torus projection separates the sites with keys at most `4` apart (a closing height at least `3`,
  `chamberProj_injOn`).
* **Bonds stay in the slab window** (`bondLink_mem_slabWindowCells`): the link under a bond between
  two sites with keys in `[2 o - 1, 2 H + 1]` lies in the window `[o - δ, H + δ]` of the slab
  (`δ ≥ 1`), and between two sites of the block in `[o, H]`
  (`bondLink_mem_heightWindow_of_block`); an entry of the chamber Dirac matrix depends on the link
  field only at the link under its bond (`chamberDirac_congr`), so the block matrix depends on it
  only on `[o, H]` (`slabBlockMatrix_congr`), and at a diagonal normal so does the slab transfer
  matrix (`slabCross_congr`, `slabTransfer_congr`).
* **The slab objects** (from the lower level `o` to the upper level `H = h v + o'`): the link
  field of the slab variables, the background `τ'` times `exp (2πi A / r)` on the window
  (`slabLinkField`); the block matrix of the slab (`slabBlockMatrix`); the slab Fock matrix with an
  insertion `ξ` of the open slab, `𝔑[D; ξ]_{I I'} = ∫ β_I e^{-ψ̄ D_block ψ} ξ ᵗα_{I'}`, between the
  crossing modes of the lower and of the upper level (`slabFock`, Gaussian for `ξ = 1`); the
  crossing coefficients of the upper level (`slabCross`); and their product, the slab transfer
  matrix (`slabTransfer`). They depend on the slab only through its
  levels, its translation and its background: congruent slabs have the same matrices.
* **The chain matrices are the slab matrices of the slabs read on the torus**
  (`chainBlockMatrix_eq_slabBlockMatrix`, `chainEntry_chainUp_eq`, `chainEntry_chainUp_swap_eq`).
* **The chamber Berezin integral of the torus with insertions of any parity in the slabs is the
  trace of the slab transfer matrices with the insertions**
  (`berezin_exp_chamberDirac_mul_eq_trace_chainFock`):
  with the offsets of the levels taken from a finite set of classes, the slab transfer matrix of
  the slab `l` with its insertion `ξ_l` placed between the Fock spaces of the classes of its two
  levels in `J = Σ q, Finset (chainMode (ofs q) ×ₗ Fin 2)` (`chainFock`, the closing parity on the
  last slab), `∫ e^{-ψ̄ 𝒟 ψ} ξ_0 ⋯ ξ_{r-1} = tr (𝔉₀(D₀; ξ₀) ⋯ 𝔉_{r-1}(D_{r-1}; ξ_{r-1}))`, `D_l` the
  slab `l` read on the torus; for `ξ = 1`, `det 𝒟(τ e^{2πi A/r}) = tr (𝔉₀(D₀) ⋯ 𝔉_{r-1}(D_{r-1}))`
  (`det_chamberDirac_eq_trace_chainFock`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-fermion-matrix`, `eq:slab-trace`).
-/

@[expose] public section

open Finset Matrix CubicalCochain CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T]

/-! ### Torus entries as cylinder entries -/

section Read

variable (π : X →+ T)

/-- **The link field of the torus read on the cylinder at `v`**: `ℓ ↦ u (π (ℓ + v))`. -/
def readLinkField (v : X) (u : CubicalCell T (Fin (n + 1)) 1 → Circle) :
    CubicalCell X (Fin (n + 1)) 1 → Circle :=
  fun ℓ ↦ u (cellProj π (cellTranslate v ℓ))

/-- **The link under a bond of the torus is read from the link under the cylinder bond.** -/
theorem bondLink_chamberProj (p : (Fin (n + 1) → ℤ) →+ X) (v : X)
    (x : X × SignedPerm (Fin (n + 1))) :
    bondLink (π.comp p) (chamberProj π v x) = cellProj π (cellTranslate v (bondLink p x)) := by
  by_cases hs : x.2.left (x.2.right 0) = 1
  · simp only [bondLink, chamberProj, hs, ↓reduceIte]
    rfl
  · simp only [bondLink, chamberProj, hs, ↓reduceIte]
    refine CubicalCell.ext ?_ rfl
    simp only [linkEquiv_apply, cellProj_site, cellTranslate_site, AddMonoidHom.comp_apply,
      map_add, map_sub]
    abel

theorem bondPhase_chamberProj (p : (Fin (n + 1) → ℤ) →+ X) (v : X)
    (u : CubicalCell T (Fin (n + 1)) 1 → Circle) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    bondPhase (π.comp p) u (chamberProj π v x) i = bondPhase p (readLinkField π v u) x i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [bondPhase_last_eq_zpow, bondPhase_last_eq_zpow, bondLink_chamberProj]
    rfl
  · simp [bondPhase, hi]

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}

/-- **Lifts with close keys are separated by the torus** if the closing vector has height at least
`3`: two chamber sites with the same torus site and keys at most `4` apart are equal. -/
theorem chamberProj_injOn {g : X} (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • g) (hg : 3 ≤ h g)
    (v : X) {y y' : X × SignedPerm (Fin (n + 1))} (hyy : chamberProj π v y = chamberProj π v y')
    (hk : |chamberKey h m y - chamberKey h m y'| ≤ 4) : y = y' := by
  have h1 : π (y.1 - y'.1) = 0 := by
    have := congrArg Prod.fst hyy
    simp only [chamberProj, map_add] at this
    rw [map_sub, sub_eq_zero]
    exact add_right_cancel this
  obtain ⟨k, hk'⟩ := hker _ h1
  have h2 : y.2 = y'.2 := by
    have := congrArg Prod.snd hyy
    exact this
  have hy : y = (y'.1 + k • g, y'.2) :=
    Prod.ext (by change y.1 = y'.1 + k • g; rw [← hk']; abel) h2
  have hkey : chamberKey h m y = chamberKey h m y' + 2 * (k * h g) := by
    rw [hy, chamberKey_translate, map_zsmul, smul_eq_mul]
  have hk0 : k = 0 := by
    rw [hkey, abs_le] at hk
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · nlinarith
    · nlinarith
  refine Prod.ext ?_ h2
  rw [← sub_eq_zero, hk', hk0, zero_smul]

variable [DecidableEq X] [DecidableEq T] {Sp : Type*} [DecidableEq Sp]

/-- **The chamber Dirac matrix of the torus between sites read at `v` is that of the cylinder in
the link field read at `v`**, for sites with keys at most `2` apart, if the torus projection
separates the lifts with keys at most `4` apart. -/
theorem chamberDirac_chamberProj (hm : m ⬝ᵥ m ∣ 2) (p : (Fin (n + 1) → ℤ) →+ X)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (v : X)
    (hinj : ∀ y y' : X × SignedPerm (Fin (n + 1)), chamberProj π v y = chamberProj π v y' →
      |chamberKey h m y - chamberKey h m y'| ≤ 4 → y = y')
    (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell T (Fin (n + 1)) 1 → Circle) {x y : X × SignedPerm (Fin (n + 1))}
    (hxy : |chamberKey h m y - chamberKey h m x| ≤ 2) (σ τ : Sp) :
    chamberDirac (π.comp p) γ w ρ M u (chamberProj π v x, σ) (chamberProj π v y, τ) =
      chamberDirac p γ w ρ M (readLinkField π v u) (x, σ) (y, τ) := by
  rw [chamberDirac_apply, chamberDirac_apply]
  congr 1
  · by_cases hxy' : x = y
    · subst hxy'
      simp
    · have hne : chamberProj π v x ≠ chamberProj π v y := fun h' ↦
        hxy' (hinj _ _ h' (by rw [abs_le] at hxy ⊢; constructor <;> omega))
      rw [ite_eq_right (fun h' ↦ hne (congrArg Prod.fst h')),
        ite_eq_right (fun h' ↦ hxy' (congrArg Prod.fst h'))]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [chamberNeighbor_chamberProj, bondPhase_chamberProj]
    have hn := abs_chamberKey_chamberNeighbor_sub_le p hm hh x i
    by_cases hc : chamberNeighbor p x i = y
    · rw [ite_eq_left (by rw [hc]), ite_eq_left hc]
      rfl
    · rw [ite_eq_right (fun h' ↦ hc (hinj _ _ h'
          (by rw [abs_le] at hxy hn ⊢; constructor <;> omega))),
        ite_eq_right hc]

/-- **An entry of the chamber Dirac matrix depends on the link field only at the link under its
bond.** -/
theorem chamberDirac_congr (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    {x y : X × SignedPerm (Fin (n + 1))}
    (hu : chamberNeighbor p x (Fin.last (n + 1)) = y → u (bondLink p x) = u' (bondLink p x))
    (σ τ : Sp) :
    chamberDirac p γ w ρ M u (x, σ) (y, τ) = chamberDirac p γ w ρ M u' (x, σ) (y, τ) := by
  rw [chamberDirac_apply, chamberDirac_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  by_cases hc : chamberNeighbor p x i = y
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      rw [bondPhase_last_eq_zpow, bondPhase_last_eq_zpow, hu hc]
    · simp [bondPhase, hi]
  · rw [ite_eq_right hc, ite_eq_right hc]

end Read

/-! ### Bonds stay in the slab window -/

section Window

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}

theorem two_mul_le_chamberKey_add_one (hm : m ⬝ᵥ m ∣ 2) (x : X × SignedPerm (Fin (n + 1))) :
    2 * h x.1 ≤ chamberKey h m x + 1 ∧ chamberKey h m x - 1 ≤ 2 * h x.1 := by
  rcases leadSign_inv_smul_eq_one_or hm x.2 with hs | hs <;>
    simp only [chamberKey, hs] <;> omega

/-- **The link under a bond between two sites with keys in `[2 lo - 1, 2 hi + 1]`** lies in the
height window `[lo - 1, hi + 1]`. -/
theorem bondLink_mem_heightWindow (hm : m ⬝ᵥ m ∣ 2) (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) {lo hi : ℤ}
    (hx : 2 * lo - 1 ≤ chamberKey h m x ∧ chamberKey h m x ≤ 2 * hi + 1)
    (hy : 2 * lo - 1 ≤ chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) ∧
      chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) ≤ 2 * hi + 1) :
    bondLink p x ∈ heightWindow h (fun i ↦ p (Pi.single i 1)) (lo - 1) (hi + 1) 1 := by
  obtain ⟨b, hbl, hb⟩ := bondLink_eq_linkEquiv p x
  have h0 := two_mul_le_chamberKey_add_one (h := h) hm x
  have h1 := two_mul_le_chamberKey_add_one (h := h) hm (chamberNeighbor p x (Fin.last (n + 1)))
  have hn := chamberNeighbor_last_fst p x
  set d := x.2.right 0
  set t := h (p (Pi.single d 1))
  have hmin : (bondLink p x).heightMin h (fun i ↦ p (Pi.single i 1)) = h b + min 0 t := by
    rw [hbl, heightMin, linkEquiv_apply]
    simp [d, t]
  have hmax : (bondLink p x).heightMax h (fun i ↦ p (Pi.single i 1)) = h b + max 0 t := by
    rw [hbl, heightMax, linkEquiv_apply]
    simp [d, t]
  refine ⟨?_, ?_⟩
  · rw [hmin]
    rcases hb with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · rw [hs, one_smul] at hn
      rw [hn, map_add] at h1
      omega
    · rw [hs, neg_one_smul ℤ (p (Pi.single d 1)), ← sub_eq_add_neg] at hn
      rw [hn, map_sub] at h1 ⊢
      omega
  · rw [hmax]
    rcases hb with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · rw [hs, one_smul] at hn
      rw [hn, map_add] at h1
      omega
    · rw [hs, neg_one_smul ℤ (p (Pi.single d 1)), ← sub_eq_add_neg] at hn
      rw [hn, map_sub] at h1 ⊢
      omega

/-- **The link under a bond between two sites of a block** (keys in `(2 o, 2 H)`) lies in the
height window `[o, H]` of the block. -/
theorem bondLink_mem_heightWindow_of_block (hm : m ⬝ᵥ m ∣ 2) (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) {o H : ℤ}
    (hx : 2 * o < chamberKey h m x ∧ chamberKey h m x < 2 * H)
    (hy : 2 * o < chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) ∧
      chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) < 2 * H) :
    bondLink p x ∈ heightWindow h (fun i ↦ p (Pi.single i 1)) o H 1 := by
  have := bondLink_mem_heightWindow (h := h) (lo := o + 1) (hi := H - 1) hm p x
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rwa [add_sub_cancel_right, sub_add_cancel] at this

variable (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ)

/-- **The link under a bond between two sites with keys in `[2 o - 1, 2 H + 1]`** lies in the
window `[o - δ, H + δ]` of the slab, `δ ≥ 1`. -/
theorem bondLink_mem_slabWindowCells (hm : m ⬝ᵥ m ∣ 2) (p : (Fin (n + 1) → ℤ) →+ X)
    (hδ : 1 ≤ δ) (x : X × SignedPerm (Fin (n + 1))) {o H : ℤ}
    (hx : 2 * o - 1 ≤ chamberKey h m x ∧ chamberKey h m x ≤ 2 * H + 1)
    (hy : 2 * o - 1 ≤ chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) ∧
      chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) ≤ 2 * H + 1) :
    bondLink p x ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ o H 1 :=
  (mem_windowCells hfin).2
    (heightWindow_mono (by omega) (by omega) (bondLink_mem_heightWindow hm p x hx hy))

end Window

/-! ### The slab objects -/

section Slab

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ)

open Classical in
/-- **A cylinder link field from the link variables of a slab window**: the background `τ'` times
the variables `φ` on the links of the window, and the background elsewhere. -/
noncomputable def slabLinkFieldOf (τ' : CubicalCell X (Fin (n + 1)) 1 → Circle) {o H : ℤ}
    (φ : slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ o H 1 → Circle) :
    CubicalCell X (Fin (n + 1)) 1 → Circle :=
  fun ℓ ↦ τ' ℓ * if hℓ : ℓ ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ o H 1 then
    φ ⟨ℓ, hℓ⟩ else 1

/-- The cylinder link field of window variables depends continuously on them. -/
theorem continuous_slabLinkFieldOf (τ' : CubicalCell X (Fin (n + 1)) 1 → Circle) {o H : ℤ} :
    Continuous fun φ : slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ o H 1 → Circle ↦
      slabLinkFieldOf p hfin δ τ' φ := by
  classical
  refine continuous_pi fun ℓ ↦ continuous_const.mul ?_
  by_cases hℓ : ℓ ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ o H 1
  · simp only [hℓ, ↓reduceDIte]
    exact continuous_apply _
  · simp only [hℓ, ↓reduceDIte]
    exact continuous_const

/-- **The link field of the variables of a slab**: the background `τ'` times `exp (2πi A / r)` on
the links of the window of the slab, and the background elsewhere. -/
noncomputable def slabLinkField (τ' : CubicalCell X (Fin (n + 1)) 1 → Circle) {o H : ℤ}
    (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 o H) :
    CubicalCell X (Fin (n + 1)) 1 → Circle :=
  slabLinkFieldOf p hfin δ τ' fun ℓ ↦ Circle.exp (2 * Real.pi / r * D.1 ℓ)

open Classical in
/-- **On the window, the link field of a slab read on the torus is the link field of the torus
read at the slab.** -/
theorem slabLinkField_readSlab (π : X →+ T) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle) (s : X)
    {o H : ℤ}
    (q : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ))
    {ℓ : CubicalCell X (Fin (n + 1)) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ o H 1) :
    slabLinkField p hfin δ r (readLinkField π s τ)
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ s o H q) ℓ =
      readLinkField π s (τ * fun b ↦ Circle.exp (2 * Real.pi / r * q.1 b)) ℓ := by
  simp only [slabLinkField, slabLinkFieldOf, dite_eq_left hℓ, readLinkField, readSlab, readCells,
    Pi.mul_apply]

variable [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

variable (h m) in
/-- **The block matrix of a slab** between the levels `o` and `H`, in a cylinder link field `u`:
the entries of the cylinder chamber Dirac matrix between the chamber sites of the slab with keys
at most `2` apart. -/
noncomputable def slabBlockMatrix (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (o H : ℤ) :
    Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ :=
  Matrix.of fun a b ↦ if |chamberKey h m b.1.1 - chamberKey h m a.1.1| ≤ 2 then
    chamberDirac p γ w ρ M u a.1 b.1 else 0

variable {p} in
/-- **The block matrix of a slab depends on the link field only on the height window `[o, H]`**
of the slab: a bond between two sites of the block lies over a link of the window. -/
theorem slabBlockMatrix_congr (hm : m ⬝ᵥ m ∣ 2) {o H : ℤ}
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ b ∈ heightWindow h (fun i ↦ p (Pi.single i 1)) o H 1, u b = u' b) :
    slabBlockMatrix h m p γ w ρ M u o H = slabBlockMatrix (Sp := Sp) h m p γ w ρ M u' o H := by
  ext a b
  simp only [slabBlockMatrix, Matrix.of_apply]
  split_ifs
  · refine chamberDirac_congr p γ w ρ M (fun hc ↦ hu _ ?_) _ _
    have ha := a.2
    have hb := b.2
    simp only [stdChamberBlock, Set.mem_ofPred_eq] at ha hb
    refine bondLink_mem_heightWindow_of_block hm p a.1.1 ha ?_
    rw [hc]
    exact hb
  · rfl

/-- A chamber site with spin translated by `v`. -/
def siteAdd (z : (X × SignedPerm (Fin (n + 1))) × Sp) (v : X) :
    (X × SignedPerm (Fin (n + 1))) × Sp :=
  ((z.1.1 + v, z.1.2), z.2)

variable (h m) in
/-- **The crossing coefficients of the upper level of a slab**, in a cylinder link field `u`: for
the crossing pair `μ` of the level `o'` (a site of key `2 o' - 1` and one of key `2 o' + 1`),
translated by `v` to the upper level of the slab, the entries of the cylinder chamber Dirac
matrix from the lower site to the upper one (`ε = 0`) and back (`ε = 1`). -/
noncomputable def slabCross (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) {o' : ℤ} :
    chainMode h m Sp o' ×ₗ Fin 2 → ℂ :=
  ExteriorAlgebra.crossCoeff
    (fun μ ↦ chamberDirac p γ w ρ M u (siteAdd (ofLex μ).1.1 v) (siteAdd (ofLex μ).2.1 v))
    (fun μ ↦ chamberDirac p γ w ρ M u (siteAdd (ofLex μ).2.1 v) (siteAdd (ofLex μ).1.1 v))

variable {p} in
/-- **At a diagonal normal the crossing coefficients do not depend on the link field**: a
crossing pair (keys `2 o' - 1` and `2 o' + 1`) is joined by no bond of type `n + 1`, which keeps
the key (`chamberKey_chamberNeighbor_last`). -/
theorem slabCross_congr (hm2 : m ⬝ᵥ m = 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) {o' : ℤ} :
    slabCross h m p γ w ρ M u v (o' := o') = slabCross (Sp := Sp) h m p γ w ρ M u' v := by
  have hne : ∀ x y : (X × SignedPerm (Fin (n + 1))) × Sp,
      chamberKey h m y.1 ≠ chamberKey h m x.1 →
        chamberDirac p γ w ρ M u (siteAdd x v) (siteAdd y v) =
          chamberDirac p γ w ρ M u' (siteAdd x v) (siteAdd y v) := fun x y hxy ↦
    chamberDirac_congr p γ w ρ M (fun hc ↦ absurd (by
      have := chamberKey_chamberNeighbor_last p hm2 hh (x.1.1 + v, x.1.2)
      rw [hc, chamberKey_translate, chamberKey_translate] at this
      exact add_right_cancel this) hxy) _ _
  unfold slabCross
  congr 1 <;> funext μ
  · exact hne _ _ (by rw [(ofLex μ).1.2, (ofLex μ).2.2]; omega)
  · exact hne _ _ (by rw [(ofLex μ).1.2, (ofLex μ).2.2]; omega)

/-- **Between chamber sites over different photon sites the chamber Dirac entry is the phase of the
bond of type `n + 1` times the entry in the trivial field**: no other bond leaves the photon site
(`chamberNeighbor_fst_of_ne`). -/
theorem chamberDirac_eq_bondPhase_mul (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {a b : (X × SignedPerm (Fin (n + 1))) × Sp} (hab : a.1.1 ≠ b.1.1) :
    chamberDirac p γ w ρ M u a b =
      (bondPhase p u a.1 (Fin.last (n + 1)) : ℂ) * chamberDirac p γ w ρ M (fun _ ↦ 1) a b := by
  have hne : a ≠ b := fun h ↦ hab (by rw [h])
  rw [chamberDirac_apply, chamberDirac_apply, ite_eq_right hne, zero_sub, zero_sub, mul_neg,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    split_ifs
    · have h1 : bondPhase p (fun _ ↦ 1) a.1 (Fin.last (n + 1)) = 1 := by simp [bondPhase]
      rw [h1, Circle.coe_one, one_mul]
    · rw [mul_zero]
  · have hc : chamberNeighbor p a.1 i ≠ b.1 := fun hc ↦
      hab (by rw [← hc, chamberNeighbor_fst_of_ne p a.1 hi])
    rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

variable (h m) in
/-- **The phase of a crossing mode** `(μ, ε)` of the level `o'`, translated by `v`: the phase of
the bond of type `n + 1` from the lower site of the pair (`ε = 0`) or from its upper site
(`ε = 1`), in the link field `u`. -/
noncomputable def crossPhase (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) {o' : ℤ}
    (q : chainMode h m Sp o' ×ₗ Fin 2) : ℂ :=
  if (ofLex q).2 = 0 then
    (bondPhase p u (siteAdd (ofLex (ofLex q).1).1.1 v).1 (Fin.last (n + 1)) : ℂ)
  else (bondPhase p u (siteAdd (ofLex (ofLex q).1).2.1 v).1 (Fin.last (n + 1)) : ℂ)

variable {p} in
/-- **At a level whose crossing pairs lie over different photon sites** (a coordinate link plane:
`ne_fst_of_chainMode_link`), **the crossing coefficients are the bond phases times the coefficients
in the trivial field**: `c(u) = φ(u) c(1)`. -/
theorem slabCross_eq_crossPhase_mul {o' : ℤ}
    (hne : ∀ μ : chainMode h m Sp o', (ofLex μ).1.1.1.1 ≠ (ofLex μ).2.1.1.1)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) :
    slabCross h m p γ w ρ M u v (o' := o') =
      crossPhase h m p u v * slabCross h m p γ w ρ M (fun _ ↦ 1) v := by
  funext q
  have h1 : ((siteAdd (ofLex (ofLex q).1).1.1 v).1.1 ≠ (siteAdd (ofLex (ofLex q).1).2.1 v).1.1) :=
    fun hc ↦ hne (ofLex q).1 (add_right_cancel hc)
  simp only [slabCross, ExteriorAlgebra.crossCoeff, crossPhase, Pi.mul_apply]
  split_ifs
  · rw [chamberDirac_eq_bondPhase_mul p γ w ρ M u h1, mul_neg]
  · rw [chamberDirac_eq_bondPhase_mul p γ w ρ M u (Ne.symm h1)]

omit [DecidableEq X] [DecidableEq Sp] in
/-- **The crossing pairs of a level at odd height lie over different photon sites** when all
photon sites have even height (a coordinate direction, `h (p v) = 2 v_μ`): a chamber site of key
`2 o ± 1` lies at height `o ± 1`. -/
theorem ne_fst_of_chainMode_link (hm : m ⬝ᵥ m ∣ 2) (hev : ∀ x, Even (h x)) {o' : ℤ}
    (ho : Odd o') (μ : chainMode h m Sp o') : (ofLex μ).1.1.1.1 ≠ (ofLex μ).2.1.1.1 := by
  intro hc
  have h1 := (ofLex μ).1.2
  have h2 := (ofLex μ).2.2
  obtain ⟨a, ha⟩ := hev (ofLex μ).1.1.1.1
  rcases leadSign_inv_smul_eq_one_or hm (ofLex μ).1.1.1.2 with hs | hs <;>
    rcases leadSign_inv_smul_eq_one_or hm (ofLex μ).2.1.1.2 with hs' | hs' <;>
    · simp only [chamberKey, hs, hs', ← hc, ha] at h1 h2
      obtain ⟨b, hb⟩ := ho
      omega

end Slab

/-! ### The slab Fock matrices -/

section Fock

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} {Sp : Type*}
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

open ExteriorAlgebra in
variable (h m) in
/-- **The slab Fock matrix** of a block matrix `B` with an insertion `x` ([LP1]
`eq:slab-fermion-matrix`, the matrix `N_{c,c'}[x e^{-S}]` of the Grassmann element `x e^{-ψ̄ B ψ}`
of the open slab): for a slab from the level `o` to the level `H = h v + o'`,
`𝔑[B; x]_{I I'} = ∫ β_I e^{-ψ̄ B ψ} x ᵗα_{I'}`, `I` crossing modes of the lower level (their upper
generators in the slab, `slabHigh`) and `I'` crossing modes of the upper level (their lower
generators in the slab, `slabLow`). The Gaussian slab Fock matrix is the case `x = 1`. -/
noncomputable def slabFock {o o' H : ℤ}
    (B : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)] :
    Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ :=
  Matrix.of fun I I' ↦ berezin (Pi.basisFun ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2))
    (((I.sort.map fun q ↦ ι ℂ (crossUpper (R := ℂ)
        (fun μ ↦ slabHigh (Sp := Sp) hgap (ofLex μ).2) q)).prod *
      (IsNilpotent.exp (gaussianForm B) * x) *
      CliffordAlgebra.reverse ((I'.sort.map fun q ↦ ι ℂ (crossLower (R := ℂ)
        (fun μ ↦ slabLow (Sp := Sp) v hH hgap (ofLex μ).1) q)).prod)))

end Fock

/-! ### The slab transfer matrices -/

section Transfer

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

variable (h m) in
/-- **The slab transfer matrix** in a cylinder link field `u`, with an insertion `x` in the open
slab: the slab Fock matrix of the block matrix of the slab with the insertion times the crossing
weights of the upper level, `𝔑[u; x] c(u)`. The Gaussian transfer matrix is the case `x = 1`. -/
noncomputable def slabTransfer (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X)
    {o o' H : ℤ} (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) :
    Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ :=
  slabFock h m (slabBlockMatrix h m p γ w ρ M u o H) x v hH hgap *
    ExteriorAlgebra.fockWeight (slabCross h m p γ w ρ M u v)

/-- **At a diagonal normal the slab transfer matrix depends on the link field only on the
height window `[o, H]`** of the slab (`slabBlockMatrix_congr`, `slabCross_congr`): the links of
the collars outside the window do not enter. -/
theorem slabTransfer_congr (hm2 : m ⬝ᵥ m = 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle} (v : X) {o o' H : ℤ} (hH : H = h v + o')
    (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (hu : ∀ b ∈ heightWindow h (fun i ↦ p (Pi.single i 1)) o H 1, u b = u' b)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) :
    slabTransfer h m p γ w ρ M u v hH hgap x = slabTransfer h m p γ w ρ M u' v hH hgap x := by
  rw [slabTransfer, slabTransfer, slabBlockMatrix_congr γ w ρ M (hm2 ▸ dvd_rfl) hu,
    slabCross_congr γ w ρ M hm2 hh u u' v]

end Transfer

/-! ### The chain matrices are the slab matrices read on the torus -/

section Chain

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2) (p : (Fin (n + 1) → ℤ) →+ X)
  (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (π : X →+ T)
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} (hδ : 1 ≤ δ) (r : ℝ) {N : ℕ}
  {s : Fin (N + 1 + 1) → X} {o : Fin (N + 1 + 1) → ℤ}
  (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (N + 1)) - s 0))
  (hπ : π (s (Fin.last (N + 1)) - s 0) = 0) (hP3 : 3 ≤ h (s (Fin.last (N + 1)) - s 0))
  (ho : o (Fin.last (N + 1)) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)
  [DecidableEq X] [DecidableEq T] {Sp : Type*} [DecidableEq Sp]
  (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  (q : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ))

/-- The variables of the slab `j` of the chain read on the torus. -/
abbrev chainSlab (s : Fin (N + 1 + 1) → X) (o : Fin (N + 1 + 1) → ℤ)
    (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (j : Fin (N + 1))
    (q : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 (o j.castSucc)
      (chainHeight (h := h) s j + o j.succ) :=
  readSlab π (fun i ↦ p (Pi.single i 1)) hfin δ (s j.castSucc) (o j.castSucc)
    (chainHeight (h := h) s j + o j.succ) q

include hm hh hδ hker hP3 in
/-- **An entry of the chamber Dirac matrix of the torus between two sites read at the slab `c` is
the entry of the cylinder chamber Dirac matrix in the link field of the slab `c` read on the
torus**, for sites with keys in `[2 o_c - 1, 2 a_{c+1} + 1]` at most `2` apart. -/
theorem chamberDirac_chamberProj_eq_slab (c : Fin (N + 1)) {x y : X × SignedPerm (Fin (n + 1))}
    (hx : 2 * o c.castSucc - 1 ≤ chamberKey h m x ∧
      chamberKey h m x ≤ 2 * (chainHeight (h := h) s c + o c.succ) + 1)
    (hy : 2 * o c.castSucc - 1 ≤ chamberKey h m y ∧
      chamberKey h m y ≤ 2 * (chainHeight (h := h) s c + o c.succ) + 1)
    (hxy : |chamberKey h m y - chamberKey h m x| ≤ 2) (σ σ' : Sp) :
    chamberDirac (π.comp p) γ w ρ M (τ * fun b ↦ Circle.exp (2 * Real.pi / r * q.1 b))
        (chamberProj π (s c.castSucc) x, σ) (chamberProj π (s c.castSucc) y, σ') =
      chamberDirac p γ w ρ M (slabLinkField p hfin δ r (readLinkField π (s c.castSucc) τ)
        (chainSlab p π s o hfin δ c q)) (x, σ) (y, σ') := by
  rw [chamberDirac_chamberProj π hm p hh (s c.castSucc)
    (fun y y' h1 h2 ↦ chamberProj_injOn π hker hP3 _ h1 h2) γ w ρ M _ hxy]
  refine chamberDirac_congr p γ w ρ M (fun hc ↦ ?_) _ _
  rw [slabLinkField_readSlab p hfin δ r π τ (s c.castSucc) q
    (bondLink_mem_slabWindowCells hfin δ hm p hδ x hx (by rw [hc]; exact hy))]

include hm hh hδ hker hP3 in
/-- **The block matrix of the block `j` of the chain is the block matrix of the slab `j` read on
the torus**, in the link field `τ · exp (2πi A / r)` of the torus variables `q = (A, z)`. -/
theorem chainBlockMatrix_eq_slabBlockMatrix (j : Fin (N + 1)) :
    chainBlockMatrix π s o
        (chamberDirac (π.comp p) γ w ρ M (τ * fun b ↦ Circle.exp (2 * Real.pi / r * q.1 b))) j =
      slabBlockMatrix h m p γ w ρ M (slabLinkField p hfin δ r (readLinkField π (s j.castSucc) τ)
        (chainSlab p π s o hfin δ j q)) (o j.castSucc) (chainHeight (h := h) s j + o j.succ) := by
  ext a b
  simp only [chainBlockMatrix, slabBlockMatrix, Matrix.of_apply]
  split_ifs with hab
  · have ha := a.2
    have hb := b.2
    simp only [stdChamberBlock, Set.mem_ofPred_eq] at ha hb
    exact chamberDirac_chamberProj_eq_slab hm p hh π hδ r hker hP3 γ w ρ M τ q j
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hab _ _
  · rfl

omit [DecidableEq X] [DecidableEq T] [DecidableEq Sp] in
include hπ in
/-- The two sites of a crossing pair of the cut `c`, read on the torus at the slab `c`. -/
theorem chainProj_chainUp (c : Fin (N + 1))
    (μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc)) :
    chainProj π s o (ofLex (chainUp ho hmono c μ).1).1 (ofLex (chainUp ho hmono c μ).1).2 =
        (chamberProj π (s c.castSucc) (siteAdd (ofLex μ).1.1 (s c.succ - s c.castSucc)).1,
          (ofLex μ).1.1.2) ∧
      chainProj π s o (ofLex (chainUp ho hmono c μ).2).1 (ofLex (chainUp ho hmono c μ).2).2 =
        (chamberProj π (s c.castSucc) (siteAdd (ofLex μ).2.1 (s c.succ - s c.castSucc)).1,
          (ofLex μ).2.1.2) := by
  refine ⟨rfl, ?_⟩
  simp only [chainUp, ofLex_toLex, chainProj, chainHigh, slabHigh, chamberProj, siteAdd,
    Prod.mk.injEq, and_true]
  rw [add_assoc, sub_add_cancel, map_add, map_add, π_s_castSucc_finRotate s hπ c]

omit [DecidableEq X] [DecidableEq T] [DecidableEq Sp] in
include ho in
/-- The keys of the two sites of a crossing pair of the cut `c`, read in the slab `c`: `2 a - 1`
and `2 a + 1`, `a = H_c + o_{c+1}` the upper level of the slab. -/
theorem chamberKey_siteAdd_chainMode (c : Fin (N + 1))
    (μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc)) :
    chamberKey h m (siteAdd (ofLex μ).1.1 (s c.succ - s c.castSucc)).1 =
        2 * (chainHeight (h := h) s c + o c.succ) - 1 ∧
      chamberKey h m (siteAdd (ofLex μ).2.1 (s c.succ - s c.castSucc)).1 =
        2 * (chainHeight (h := h) s c + o c.succ) + 1 := by
  have hoc := CubicalCochain.apply_succ_eq_apply_castSucc_finRotate ho c
  have h1 := chamberKey_translate (h := h) (m := m) (ofLex μ).1.1.1 (s c.succ - s c.castSucc)
  have h2 := chamberKey_translate (h := h) (m := m) (ofLex μ).2.1.1 (s c.succ - s c.castSucc)
  have hz1 := (ofLex μ).1.2
  have hz2 := (ofLex μ).2.2
  simp only [siteAdd, chainHeight] at h1 h2 ⊢
  rw [h1, h2, hz1, hz2, ← hoc]
  constructor <;> ring

include hm hh hδ hker hP3 hπ in
/-- **The crossing entries at the cut `c` are the cylinder entries in the link field of the slab
`c` read on the torus**, from the site below the cut to the site above it. -/
theorem chainEntry_chainUp_eq (c : Fin (N + 1))
    (μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc)) :
    chainEntry π s o
        (chamberDirac (π.comp p) γ w ρ M (τ * fun b ↦ Circle.exp (2 * Real.pi / r * q.1 b)))
        (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2 =
      chamberDirac p γ w ρ M (slabLinkField p hfin δ r (readLinkField π (s c.castSucc) τ)
          (chainSlab p π s o hfin δ c q))
        (siteAdd (ofLex μ).1.1 (s c.succ - s c.castSucc))
        (siteAdd (ofLex μ).2.1 (s c.succ - s c.castSucc)) := by
  obtain ⟨hA, hB⟩ := chainProj_chainUp π hπ ho hmono c μ
  obtain ⟨hk1, hk2⟩ := chamberKey_siteAdd_chainMode (s := s) (h := h) ho c μ
  have hlo := lt_chainHeight_add hmono c
  rw [chainEntry, hA, hB]
  exact chamberDirac_chamberProj_eq_slab hm p hh π hδ r hker hP3 γ w ρ M τ q c
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [hk1, hk2, abs_le]; omega) _ _

include hm hh hδ hker hP3 hπ in
/-- **The crossing entries back across the cut `c`.** -/
theorem chainEntry_chainUp_swap_eq (c : Fin (N + 1))
    (μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc)) :
    chainEntry π s o
        (chamberDirac (π.comp p) γ w ρ M (τ * fun b ↦ Circle.exp (2 * Real.pi / r * q.1 b)))
        (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1 =
      chamberDirac p γ w ρ M (slabLinkField p hfin δ r (readLinkField π (s c.castSucc) τ)
          (chainSlab p π s o hfin δ c q))
        (siteAdd (ofLex μ).2.1 (s c.succ - s c.castSucc))
        (siteAdd (ofLex μ).1.1 (s c.succ - s c.castSucc)) := by
  obtain ⟨hA, hB⟩ := chainProj_chainUp π hπ ho hmono c μ
  obtain ⟨hk1, hk2⟩ := chamberKey_siteAdd_chainMode (s := s) (h := h) ho c μ
  have hlo := lt_chainHeight_add hmono c
  rw [chainEntry, hA, hB]
  exact chamberDirac_chamberProj_eq_slab hm p hh π hδ r hker hP3 γ w ρ M τ q c
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [hk1, hk2, abs_le]; omega) _ _

end Chain

/-! ### The chamber determinant as the trace of the slab transfer matrices -/

section Trace

open ExteriorAlgebra

variable {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ) {L : ℕ} (s : Fin (L + 2 + 1) → X)
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) (q : Fin (L + 2 + 1) → O)
  [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]

omit [AddCommGroup T] [DecidableEq O] [DecidableEq X] [DecidableEq Sp]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))] in
/-- The upper level of the slab `l` is the lower level of the next slab, read through the
translation of the slab. -/
theorem chainHeight_add_eq {s : Fin (L + 2 + 1) → X} {q : Fin (L + 2 + 1) → O}
    (hq : q (Fin.last (L + 2)) = q 0) (l : Fin (L + 2)) :
    chainHeight (h := h) s l + ofs (q l.succ) =
      h (s l.succ - s l.castSucc) + ofs (q (finRotate (L + 2) l).castSucc) := by
  rw [CubicalCochain.apply_succ_eq_apply_castSucc_finRotate hq l]

omit [AddCommGroup T] [DecidableEq O] [DecidableEq X] [DecidableEq Sp]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))] in
theorem lt_chainHeight_add_of_gap {s : Fin (L + 2 + 1) → X} {q : Fin (L + 2 + 1) → O}
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) : ofs (q l.castSucc) < chainHeight (h := h) s l + ofs (q l.succ) := by
  have := hgap l
  simp only [chainHeight, map_sub]
  omega

variable {s ofs q} in
variable (h m) in
/-- **The slab transfer matrix of the slab `l` of the chain, with the insertion `x` in its open
slab, placed between the Fock spaces of the classes of its levels**: `𝔑_l[D; x] c_l(D)` (the closing
parity on the last slab) from the piece of the class of the lower level to the piece of the class of
the upper level of `J = Σ q, Finset (chainMode (ofs q) ×ₗ Fin 2)`, the background read at the
slab. -/
noncomputable def chainFock (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2))
    (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)))
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
    Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ :=
  Matrix.sigmaBlock (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
    (slabTransfer h m p γ w ρ M (slabLinkField p hfin δ r (readLinkField π (s l.castSucc) τ) D)
      (s l.succ - s l.castSucc) (chainHeight_add_eq ofs hq l) (lt_chainHeight_add_of_gap ofs hgap l)
      x * (if l = Fin.last (L + 1) then fockParity else 1))

omit [DecidableEq X] [DecidableEq Sp] [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))] in
/-- **The entries of a slab transfer matrix with the closing parity.** -/
theorem slabTransfer_mul_parity_apply {o o' : ℤ} (B : Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2))
      (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ) (c : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (b : Prop) [Decidable b] (I : Finset (chainMode h m Sp o ×ₗ Fin 2))
    (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    (B * fockWeight c *
        (if b then (fockParity : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) _ ℂ) else 1)) I I' =
      B I I' * (∏ q ∈ I', c q) * (if b then (-1) ^ I'.card else 1) := by
  split_ifs <;> simp [fockWeight, fockParity, Matrix.mul_diagonal]

/-- **The chamber Berezin integral of the torus with insertions of any parity in the slabs is the
trace of the slab transfer matrices with the insertions** ([LP1] `eq:slab-trace`, the fermion
part, for integrands `G_0 ⋯ G_{L+1}` with `G_l` supported in the open slab `l`): for a torus cut
along a chain of its cylinder at levels of classes `q j` (offsets `ofs (q j)`, at least `3`
apart, the chain closing on the class of its first level), the link field `τ e^{2πi A / r}` of
the torus variables `x = (A, z)`, and elements `ξ_l` of the Grassmann algebras of the open
slabs, placed on the torus along the sites of their slabs (`chainProj`, extension by zero),
`∫ e^{-ψ̄ 𝒟 ψ} ξ_0 ⋯ ξ_{L+1} = tr (𝔉₀(D₀; ξ₀) ⋯ 𝔉_{L+1}(D_{L+1}; ξ_{L+1}))`, `D_l` the slab `l`
read on the torus and `𝔉_l` its slab transfer matrix with the insertion between the Fock spaces of
the classes of its levels (`chainFock`). -/
theorem berezin_exp_chamberDirac_mul_eq_trace_chainFock [DecidableEq T] [Fintype O]
    [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
    [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (ξ : (l : Fin (L + 2)) → ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ))
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M
          (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) *
          (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (chainProj π s (fun j ↦ ofs (q j)) l))) (ξ l)).prod) =
      trace (List.ofFn fun l : Fin (L + 2) ↦ chainFock h m p π hfin δ r γ w ρ M τ hq hgap l
        (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x) (ξ l)).prod := by
  have ho : (fun j ↦ ofs (q j)) (Fin.last (L + 1 + 1)) = (fun j ↦ ofs (q j)) 0 :=
    congrArg ofs hq
  have hmono : StrictMono fun j ↦ h (s j) + ofs (q j) :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ by have := hgap j; omega
  have hH3 : ∀ c : Fin (L + 1 + 1),
      3 ≤ chainHeight (h := h) s c + ofs (q c.succ) - ofs (q c.castSucc) :=
    fun c ↦ by have := hgap c; simp only [chainHeight, map_sub]; omega
  have hP3 : 3 ≤ h (s (Fin.last (L + 2)) - s 0) := by
    have h1 : h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) + 2 <
        h (s (Fin.last (L + 2))) + ofs (q (Fin.last (L + 2))) := hgap (Fin.last (L + 1))
    have h2 : h (s 0) + ofs (q 0) ≤
        h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) :=
      hmono.monotone (Fin.zero_le _)
    rw [hq] at h1
    rw [map_sub]
    omega
  have hP : 0 < h (s (Fin.last (L + 2)) - s 0) := by omega
  have hloc := isChainLocal_chamberDirac hm p hh π γ w ρ M
    (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b))
  rw [berezin_exp_gaussianForm_chain (R := ℂ) (N := L + 1)
    (o := fun j ↦ ofs (q j)) π hm hsurj hker hπ hP ho hmono hloc hH3 ξ]
  have hB := chainBlockMatrix_eq_slabBlockMatrix (N := L + 1) (o := fun j ↦ ofs (q j))
    (hfin := hfin) (δ := δ) hm p hh π hδ r hker hP3 γ w ρ M τ x
  have hE := chainEntry_chainUp_eq (N := L + 1) (o := fun j ↦ ofs (q j)) (hfin := hfin) (δ := δ)
    hm p hh π hδ r hker hπ hP3 ho hmono γ w ρ M τ x
  have hE' := chainEntry_chainUp_swap_eq (N := L + 1) (o := fun j ↦ ofs (q j)) (hfin := hfin)
    (δ := δ) hm p hh π hδ r hker hπ hP3 ho hmono γ w ρ M τ x
  simp only [hB, hE, hE']
  simp only [chainFock]
  rw [Matrix.trace_list_ofFn_prod_sigmaBlock (fun i ↦ q i.castSucc)]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft
    (fun i : Fin (L + 2) ↦ Finset (chainMode h m Sp (ofs (q i.castSucc)) ×ₗ Fin 2))
      (finRotate (L + 2))).symm _ _ fun I ↦ ?_
  simp only [Equiv.piCongrLeft_symm_apply, slabTransfer, slabTransfer_mul_parity_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ (Fin.last (L + 1))]
  simp only [Finset.mem_univ, ite_true]
  rw [mul_assoc, mul_comm]
  congr 1
  symm
  exact Fintype.prod_equiv (finRotate (L + 2)) _ _ fun c ↦ rfl

/-- **The chamber determinant of the torus is the trace of the slab transfer matrices** ([LP1]
`eq:slab-trace`, the fermion part): the case `ξ = 1` of
`berezin_exp_chamberDirac_mul_eq_trace_chainFock`, `det 𝒟 = tr (𝔉₀(D₀) ⋯ 𝔉_{L+1}(D_{L+1}))`,
`𝔉_l` the Gaussian slab transfer matrices (`chainFock` with the insertion `1`). -/
theorem det_chamberDirac_eq_trace_chainFock [DecidableEq T] [Fintype O]
    [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
    [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    det (chamberDirac (π.comp p) γ w ρ M (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b))) =
      trace (List.ofFn fun l : Fin (L + 2) ↦ chainFock h m p π hfin δ r γ w ρ M τ hq hgap l
        (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x) 1).prod := by
  have key := berezin_exp_chamberDirac_mul_eq_trace_chainFock p π hfin δ r s ofs q γ w ρ M τ hm hh
    hδ hsurj hker hπ hq hgap (fun _ ↦ 1) x
  simp only [map_one, List.ofFn_const, List.prod_replicate, one_pow, mul_one] at key
  rw [← key]
  convert (berezin_exp_gaussianForm (R := ℂ) (chamberDirac (π.comp p) γ w ρ M
    (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))).symm using 2

end Trace

end AffineSignedPerm
