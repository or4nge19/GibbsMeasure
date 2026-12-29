/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualChainReflection
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.Alternate

/-!
# The dual trace formula with prescribed slab data

The dual slab operator of the slab `l` of a chain (`dualKernel`) sees the chain only through the
data of that slab: its step `v = s_{l+1} - s_l`, its levels `o`, `o'` and height `H = h v + o'`, the
background read on its window, the weights `β`, `α` of the crossing modes of its two levels, and the
closing parity on the last slab. When the slabs of a chain are translates of one standard slab, the
steps and heights are equal, not identical, to those of the standard slab.

* `unitOfs`: the offsets of a chain with one class.
* `dualSlabEntry`, `dualSlabKernel`: the entries and the kernel of the dual slab operator of a slab
  with prescribed data and a Grassmann insertion `G` of the open slab (scalar insertions:
  `dualSlabEntry_algebraMap`); `dualKernel_eq_dualSlabKernel`: the kernel of the slab `l` of a
  chain is the one of its data.
* `dualSlabEntry_congr_read`: the entries see the background only on the window of the slab.
* `dualSlabOp`: the dual slab operator of a slab with prescribed data; its reflection rule
  `𝔖[Θ G] = 𝔖[G]⋆` (`transferOp_dualSlabKernel_reflect`, `dualSlabOp_reflect_of_gap`); it is
  Hilbert–Schmidt
  (`measurable_dualSlabKernel_apply_of_gap`, `lintegral_dualSlabKernel_sq_ne_top_of_gap`,
  `tsum_enorm_dualSlabOp_apply_sq_ne_top`, through the two-slab chain `0, v, 2v`).
* `slabFoldIns`: the insertions of the fold of an insertion of one slab, `G` on the even slabs and
  its reflection `Θ (G ∘ μ)` on the odd ones (`comp_slabFoldIns`: maps intertwining reflections).
* `prod_ofFn_dualSlabOp_fold`: the fold product `(𝔖[G]⋆ 𝔖[G])^{k+1}` of the slab operators of the
  fold insertions, from the reflection rule and the closing of the slab.
* `chamberFunctional_slabFold_eq_tsum_inner`, `integral_photonFermionWeight_slabFold_eq_tsum_inner`:
  the fold identity `Z_{𝕋⁰}[fold G] = Tr ((𝔖[G]⋆ 𝔖[G])^{k+1})` on the straightened torus of a
  straight chain of one slab along any normal ([LP1] `prop:slab-fold-holder`, first line).
* `integral_photonFermionWeight_eq_tsum_inner_dual_of_step`: the trace formula
  `integral_photonFermionWeight_eq_tsum_inner_dual` with the steps `v l`, the heights `H l` and the
  backgrounds `u l` of the slabs given as data equal to those of the chain (the backgrounds on the
  windows). For a straight chain the slab operators are then those of the standard slab.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-kernel`, `eq:slab-operator-rules`, `eq:slab-trace`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-- **The offset `o` of the levels of a chain with one class.** -/
abbrev unitOfs (o : ℤ) : Unit → ℤ := fun _ ↦ o

/-! ### The dual slab operator of a slab with prescribed data -/

section Entry

open scoped ComplexConjugate

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

variable (h m) in
/-- **The entries of the dual slab operator of a slab with prescribed data** ([LP1]
`eq:slab-kernel` on the dual mirror spaces): for the slab of step `v` between the levels `o` and
`o'`, of height `H = h v + o'`, in the background `u`, with the weights `β` of the crossing modes of
its lower level, `α` of those of its upper level and the matrix `P` on the Fock states of the upper
level, from the Fock state `I` to `I'`: the slab weight with the split `θ`, the symmetric slab
transfer matrix `β 𝔑[G] α P` with the Grassmann insertion `G` of the open slab, the Gram vector
at the lower level with the charge of `I` and the conjugate Gram vector at the upper level with the
charge of `I'`. -/
noncomputable def dualSlabEntry {o o' H : ℤ} (v : X) (hH : H = h v + o') (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (ξ : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    ℂ :=
  ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v o'
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) : ℝ) : ℂ) *
    (fockWeight β * slabFock h m (slabBlockMatrix h m p γ w ρ M (slabLinkField p hfin 0 r u
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1)) o H)
        (G (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1)) v hH hgap *
        fockWeight α * P) I I' *
    upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin I)
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) ξ.2 *
    conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v o' (fockCharge h m p hfin I')
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) ξ'.2)

/-- **The dual slab entries with a scalar insertion** `G = Y` (real): the slab weight times `Y`
times the symmetric slab transfer matrix without insertion (`slabFock_algebraMap`). -/
theorem dualSlabEntry_algebraMap {o o' H : ℤ} (v : X) (hH : H = h v + o') (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (Y : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H → ℝ)
    (ξ : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α P θ
        (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) ξ y ξ' I I' =
      ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v o'
          (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) *
          Y (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) : ℝ) : ℂ) *
        (fockWeight β * slabFock h m (slabBlockMatrix h m p γ w ρ M (slabLinkField p hfin 0 r u
          (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1)) o H) 1 v hH hgap *
            fockWeight α * P) I I' *
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin I)
          (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) ξ.2 *
        conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v o' (fockCharge h m p hfin I')
          (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1) ξ'.2) := by
  rw [dualSlabEntry, slabFock_algebraMap, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

variable {O : Type*} [DecidableEq O] (ofs : O → ℤ)

variable (h m) in
/-- **The dual slab integrand of a slab with prescribed data**, placed between the Fock spaces of
the classes `c` of its lower level and `c'` of its upper level, rows the upper Fock states. -/
noncomputable def dualSlabKernel (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (ξ : DualMirrorVar p hfin ofs c)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H)
    (ξ' : DualMirrorVar p hfin ofs c') :
    Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ :=
  (Matrix.sigmaBlock c c' (Matrix.of fun I I' ↦
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α P θ G ξ y ξ' I I'))ᵀ

/-- **The entries of a dual slab operator see the background only on the window of the slab**
(`slabBlockMatrix_congr`). -/
theorem dualSlabEntry_congr_read (hm : m ⬝ᵥ m ∣ 2) {o o' H : ℤ} (v : X) (hH : H = h v + o')
    (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 o H 1, u b = u' b)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α P θ G =
      dualSlabEntry h m p hfin r γ w ρ M v hH hgap u' β α P θ G := by
  funext ξ y ξ' I I'
  unfold dualSlabEntry
  rw [slabBlockMatrix_congr γ w ρ M hm
    (u := slabLinkField p hfin 0 r u
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1))
    (u' := slabLinkField p hfin 0 r u'
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1)) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]]

variable {T : Type*} [AddCommGroup T] (π : X →+ T) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  {L : ℕ} {s : Fin (L + 2 + 1) → X} {q : Fin (L + 2 + 1) → O}
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The dual slab integrand of the slab `l` of a chain is the one of its data**: the step
`s_{l+1} - s_l`, the background read at `s_l`, the weights of the classes of its levels and the
closing parity on the last slab. -/
theorem dualKernel_eq_dualSlabKernel (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2)) :
    dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l =
      dualSlabKernel h m p hfin r γ w ρ M ofs (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
        (s l.succ - s l.castSucc) (chainHeight_add_eq ofs hq l)
        (lt_chainHeight_add_of_gap ofs hgap l) (readLinkField π (s l.castSucc) τ)
        (β (q l.castSucc)) (α (q (finRotate (L + 2) l).castSucc))
        (if l = Fin.last (L + 1) then fockParity else 1) θ (G l) := by
  funext ξ y ξ'
  simp only [dualKernel, dualSlabKernel, dualEntry, dualSlabEntry, chainSymFock,
    Matrix.sigmaBlock_apply_mk]

end Entry

/-! ### The trace formula with prescribed slab data -/

section GrassmannBridge

open scoped InnerProductSpace

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] [DecidableEq T] [Fintype T] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The chamber functional of a Grassmann observable is the trace of the dual slab operators of
the slab data** (`chamberFunctional_eq_tsum_inner_dual` with prescribed data): if the steps of
the chain are `v l`, its heights `H l = h (v l) + o_{l+1}` and the background read at the slab
`l` is `u l` on its window, then for insertions `G l` of any parity of the slabs of heights
`H l` with
`Φ(A, z) = ∏_l G_l(D_l)` placed on the torus along the sites of the slab `l` (`chamberProj` at
`s_l`, extension by zero), `Z[Φ] = Tr (𝔖[G_{r-1}] ⋯ 𝔖[G₀])`, `𝔖[G_l]` the transfer operator of
the dual slab integrand of the data of the slab `l` (`dualSlabKernel`), with the closing parity on
the last slab. -/
theorem chamberFunctional_eq_tsum_inner_dual_of_step (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (hαβ : ∀ l : Fin (L + 2), slabCross h m p γ w ρ M (readLinkField π (s l.castSucc) τ)
      (s l.succ - s l.castSucc) (o' := ofs (q (finRotate (L + 2) l).castSucc)) =
        α (q (finRotate (L + 2) l).castSucc) * β (q (finRotate (L + 2) l).castSucc))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (v : Fin (L + 2) → X) (H : Fin (L + 2) → ℤ) (hv : ∀ l, s l.succ - s l.castSucc = v l)
    (hH : ∀ l, H l = h (v l) + ofs (q (finRotate (L + 2) l).castSucc))
    (hHg : ∀ l, ofs (q l.castSucc) < H l)
    [∀ l, Fintype (chainBlockSite h m Sp (ofs (q l.castSucc)) (H l))]
    (u : Fin (L + 2) → CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ l, ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc))
      (H l) 1, readLinkField π (s l.castSucc) τ b = u l b)
    {G : (l : Fin (L + 2)) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q l.castSucc)) (H l) →
        ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) (H l) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (H l) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (H l) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (v l)
          (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (v l)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : chainBlockSite h m Sp (ofs (q l.castSucc)) (H l) ↦
            (chamberProj π (s l.castSucc) a.1.1, a.1.2)))
            (G l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc)
              (ofs (q l.castSucc)) (H l) (A, z)))).prod)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (H l.rev))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q l.rev.castSucc)
          (q (finRotate (L + 2) l.rev).castSucc)
          (dualSlabKernel h m p hfin r γ w ρ M ofs (q l.rev.castSucc)
            (q (finRotate (L + 2) l.rev).castSucc) (v l.rev) (hH l.rev) (hHg l.rev) (u l.rev)
            (β (q l.rev.castSucc)) (α (q (finRotate (L + 2) l.rev).castSucc))
            (if l.rev = Fin.last (L + 1) then fockParity else 1) θ (G l.rev)))).prod
        (b i)⟫_ℂ := by
  have hv' : v = fun l ↦ s l.succ - s l.castSucc := funext fun l ↦ (hv l).symm
  subst hv'
  have hH' : H = fun l ↦ chainHeight (h := h) s l + ofs (q l.succ) :=
    funext fun l ↦ (hH l).trans (chainHeight_add_eq ofs hq l).symm
  subst hH'
  have hK : ∀ l, dualSlabKernel h m p hfin r γ w ρ M ofs
      (q l.castSucc) (q (finRotate (L + 2) l).castSucc) (s l.succ - s l.castSucc)
      (chainHeight_add_eq ofs hq l) (lt_chainHeight_add_of_gap ofs hgap l)
      (readLinkField π (s l.castSucc) τ) (β (q l.castSucc))
      (α (q (finRotate (L + 2) l).castSucc))
      (if l = Fin.last (L + 1) then fockParity else 1) θ (G l) =
      dualSlabKernel h m p hfin r γ w ρ M ofs
        (q l.castSucc) (q (finRotate (L + 2) l).castSucc) (s l.succ - s l.castSucc) (hH l)
        (hHg l) (u l) (β (q l.castSucc)) (α (q (finRotate (L + 2) l).castSucc))
        (if l = Fin.last (L + 1) then fockParity else 1) θ (G l) := fun l ↦ by
    unfold dualSlabKernel
    rw [dualSlabEntry_congr_read p hfin r _ w ρ M hm _ _ _ (hu l)]
  rw [chamberFunctional_eq_tsum_inner_dual p π hfin r ofs γ w ρ M τ α β hr hm hh hδe hsurj hker
    hπ hq hgap hαβ θ hGm hκ hCG hG hΦ b]
  simp only [dualKernel_eq_dualSlabKernel, hK]

end GrassmannBridge

section Bridge

open scoped InnerProductSpace

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] [DecidableEq T] [Fintype T] {S : Type*} [Fintype S] [DecidableEq S]
  (σ : Fin (n + 1) → Matrix S S ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  [∀ k, Fintype (keySite h m (S ⊕ S) k)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  (α β : (o : O) → chainMode h m (S ⊕ S) (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The chamber functional is the trace of the dual slab operators of the slab data**
(`integral_photonFermionWeight_eq_tsum_inner_dual` with prescribed data): if the steps of the
chain are `v l`, its heights `H l = h (v l) + o_{l+1}` and the background read at the slab `l` is
`u l` on its window, then for insertions `Y l` of the slabs of heights `H l`,
`Z[G] = Tr (𝔖[G_{r-1}] ⋯ 𝔖[G₀])`, `𝔖[G_l]` the transfer operator of the dual slab integrand of
the data of the slab `l` (`dualSlabKernel`), with the closing parity on the last slab. -/
theorem integral_photonFermionWeight_eq_tsum_inner_dual_of_step (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (hαβ : ∀ l : Fin (L + 2), slabCross h m p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (readLinkField π (s l.castSucc) τ) (s l.succ - s l.castSucc)
        (o' := ofs (q (finRotate (L + 2) l).castSucc)) =
          α (q (finRotate (L + 2) l).castSucc) * β (q (finRotate (L + 2) l).castSucc))
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (v : Fin (L + 2) → X) (H : Fin (L + 2) → ℤ) (hv : ∀ l, s l.succ - s l.castSucc = v l)
    (hH : ∀ l, H l = h (v l) + ofs (q (finRotate (L + 2) l).castSucc))
    (hHg : ∀ l, ofs (q l.castSucc) < H l)
    [∀ l, Fintype (chainBlockSite h m (S ⊕ S) (ofs (q l.castSucc)) (H l))]
    (u : Fin (L + 2) → CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ l, ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc))
      (H l) 1, readLinkField π (s l.castSucc) τ b = u l b)
    {Y : (l : Fin (L + 2)) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q l.castSucc)) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (v l)
      (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (v l)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc)
        (ofs (q l.castSucc)) (H l) x))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (H l.rev))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q l.rev.castSucc)
          (q (finRotate (L + 2) l.rev).castSucc)
          (dualSlabKernel h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs
            (q l.rev.castSucc) (q (finRotate (L + 2) l.rev).castSucc) (v l.rev) (hH l.rev)
            (hHg l.rev) (u l.rev) (β (q l.rev.castSucc))
            (α (q (finRotate (L + 2) l.rev).castSucc))
            (if l.rev = Fin.last (L + 1) then fockParity else 1) θ
            (fun D ↦ algebraMap ℂ _ (Y l.rev D : ℂ))))).prod
        (b i)⟫_ℂ := by
  have hv' : v = fun l ↦ s l.succ - s l.castSucc := funext fun l ↦ (hv l).symm
  subst hv'
  have hH' : H = fun l ↦ chainHeight (h := h) s l + ofs (q l.succ) :=
    funext fun l ↦ (hH l).trans (chainHeight_add_eq ofs hq l).symm
  subst hH'
  have hK : ∀ l, dualSlabKernel h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs
      (q l.castSucc) (q (finRotate (L + 2) l).castSucc) (s l.succ - s l.castSucc)
      (chainHeight_add_eq ofs hq l) (lt_chainHeight_add_of_gap ofs hgap l)
      (readLinkField π (s l.castSucc) τ) (β (q l.castSucc))
      (α (q (finRotate (L + 2) l).castSucc))
      (if l = Fin.last (L + 1) then fockParity else 1) θ
        (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)) =
      dualSlabKernel h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs
        (q l.castSucc) (q (finRotate (L + 2) l).castSucc) (s l.succ - s l.castSucc) (hH l)
        (hHg l) (u l) (β (q l.castSucc)) (α (q (finRotate (L + 2) l).castSucc))
        (if l = Fin.last (L + 1) then fockParity else 1) θ
        (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)) := fun l ↦ by
    unfold dualSlabKernel
    rw [dualSlabEntry_congr_read p hfin r _ w ρ M hm _ _ _ (hu l)]
  rw [integral_photonFermionWeight_eq_tsum_inner_dual p π hfin r ofs σ w ρ M τ α β hr hm hh hδe
    hsurj hker hπ hq hgap hαβ hσ θ hYm hκ hCY hY hYG b]
  simp only [dualKernel_eq_dualSlabKernel, hK]

end Bridge

/-! ### The reflection rule of a slab with prescribed data -/

section Reflect

open scoped ComplexConjugate

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  (θ : LatticeReflection fun i ↦ p (Pi.single i 1)) {a : ℤ}
  (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {o o' H H' : ℤ} {v v' : X}
  (hH : H = h v + o') (hg : o < H) (hH' : H' = h v' + o) (hg' : o' < H')
  (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a)
  [Fintype (chainBlockSite h m Sp o H)] [Fintype (chainBlockSite h m Sp o' H')]

include hθ in
/-- **The reflection rule of the dual slab entries of two slabs with prescribed data** (reduction
of [LP1] `eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, at the level of the entries, to `hF`, `hG₁`,
`hG₂`): for a reflection `θ` carrying the slab `B` (step `v'`, from the level `o'` to `o`) onto the
slab `A` (step `v`, from `o` to `o'`), the cells in the two levels as in
`CubicalCochain.slabMirrorVar_slabAssemble`, no plaquette in a level, adjoint symmetric slab
transfer matrices with the Grassmann insertions `G'` of `B` and `G` of `A` at the reflected
variables (`hF`; for `G' = Θ G`, `ChamberChainReflection.slabReflectIns`, this is
`fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight`) and the Gram vectors of both levels
exchanged (`hG₁`, `hG₂`), the entry of `B` between `K` and `K'` at `ξ_l, y, ξ_s` is the conjugate
of the entry of `A` between `K'` and `K` at `ξ_s, Θ y, ξ_l`. -/
theorem dualSlabEntry_reflect
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 o k,
      θ.cellMap c = cellTranslate v' c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 o' k,
      θ.cellMap (cellTranslate v c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 o 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 o' 3 = ∅)
    (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle) (β α' : chainMode h m Sp o ×ₗ Fin 2 → ℂ)
    (α β' : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (P' : Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2)) (Finset (chainMode h m Sp o ×ₗ Fin 2)) ℂ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' H' →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o' H' ×ₗ Fin 2 → ℂ))
    (hF : ∀ D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' H',
      fockWeight β' * slabFock h m (slabBlockMatrix h m p γ w ρ M
          (slabLinkField p hfin 0 r u' D) o' H') (G' D) v' hH' hg' * fockWeight α' * P' =
        (fockWeight β * slabFock h m (slabBlockMatrix h m p γ w ρ M
          (slabLinkField p hfin 0 r u (slabMirrorVar θ r hθ hoH hHo D)) o H)
            (G (slabMirrorVar θ r hθ hoH hHo D)) v hH hg * fockWeight α * P)ᴴ)
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1 → ℤ)
      (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' H')
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v o' c (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin o 1 → ℤ)
      (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' H')
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v' o c D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r c (slabMirrorVar θ r hθ hoH hHo D) η)
    (ξl : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' H')
    (ξs : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (K : Finset (chainMode h m Sp o' ×ₗ Fin 2)) (K' : Finset (chainMode h m Sp o ×ₗ Fin 2)) :
    dualSlabEntry h m p hfin r γ w ρ M v' hH' hg' u' β' α' P' (fun _ ↦ 1 / 4) G' ξl y ξs K K' =
      conj (dualSlabEntry h m p hfin r γ w ρ M v hH hg u β α P (fun _ ↦ 1 / 4) G ξs
        (mirrorInterior θ r hθ hoH hHo y) ξl K' K) := by
  have hD : slabMirrorVar θ r hθ hoH hHo
      (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v' o' o H' ξl.1 y ξs.1) =
      slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξs.1
        (mirrorInterior θ r hθ hoH hHo y) ξl.1 :=
    slabMirrorVar_slabAssemble θ r hθ le_rfl (Or.inl rfl) hH hH' hoH hHo (by omega) (by omega)
      hcol hcol' ξl.1 y ξs.1
  unfold dualSlabEntry
  rw [← hD]
  set D := slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v' o' o H' ξl.1 y ξs.1 with hDdef
  have e1 : slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v' o D =
      slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) v o'
        (slabMirrorVar θ r hθ hoH hHo D) :=
    (slabWeight_slabMirrorVar θ r hθ le_rfl hH hH' hoH hHo (by omega)
      (fun c hc ↦ (hcol 2 c hc).1) (fun c hc ↦ (hcol' 2 c hc).1) hcube hcube' D).symm
  have e2 := congrFun (congrFun (hF D) K) K'
  rw [conjTranspose_apply] at e2
  have e3 := hG₁ (fockCharge h m p hfin K) D ξl.2
  have e4 := hG₂ (fockCharge h m p hfin K') D ξs.2
  have key : ∀ (a₁ a₀ : ℝ) (b₁ b₀ c₁ c₀ e₁ e₀ : ℂ), a₁ = a₀ → b₁ = star b₀ → c₁ = e₀ →
      e₁ = c₀ → (a₁ : ℂ) * b₁ * c₁ * conj e₁ = conj ((a₀ : ℂ) * b₀ * c₀ * conj e₀) := by
    intro a₁ a₀ b₁ b₀ c₁ c₀ e₁ e₀ ha hb hc he
    rw [ha, hb, hc, he, map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    simp only [Complex.star_def]
    ring
  exact key _ _ _ _ _ _ _ _ e1 e2 e3 e4

end Reflect

/-! ### The dual slab operator of a slab with prescribed data -/

section SlabOp

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] (ofs : O → ℤ)

variable (h m) in
/-- **The dual slab operator of a slab with prescribed data** ([LP1] `eq:slab-operator` on the
dual mirror spaces of `eq:slab-dual-measure`): the transfer operator on `L²` of the disjoint union
of the dual mirror spaces of the classes (`dualMirrorMeasure`) with the dual slab integrand
(`dualSlabKernel`) of the slab of step `v` from the class `c` to the class `c'`, in the background
`u`, with the weights `β`, `α` of the crossing modes of its two levels, the matrix `P` on the upper
Fock states, the split `θ` and the Grassmann insertion `G` of the open slab. -/
noncomputable abbrev dualSlabOp [Finite O] (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
      (ofs c) H)
    (Measure.sigma (dualMirrorMeasure p hfin r ofs))
    (sigmaKernel (Z := DualMirrorVar p hfin ofs) c c'
      (dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u β α P θ G))

end SlabOp

section ReflectOp

open scoped ComplexConjugate ENNReal

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) (c c' : O)
  (θ : LatticeReflection fun i ↦ p (Pi.single i 1)) {a : ℤ}
  (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {H H' : ℤ} {v v' : X}
  (hH : H = h v + ofs c') (hg : ofs c < H) (hH' : H' = h v' + ofs c) (hg' : ofs c' < H')
  (hoH : ofs c + H' = 2 * a) (hHo : H + ofs c' = 2 * a)
  [Fintype (chainBlockSite h m Sp (ofs c) H)] [Fintype (chainBlockSite h m Sp (ofs c') H')]

include hθ in
/-- **The reflection rule of the dual slab operators of two slabs with prescribed data**
(reduction of [LP1] `eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, to `hF`, `hG₁`, `hG₂`): under the
hypotheses of `dualSlabEntry_reflect`, for a measurable Hilbert–Schmidt kernel of the slab `A`,
the slab operator of `B` on the dual mirror spaces is the adjoint of that of `A`
(`MeasureTheory.transferOp_sigmaKernel_eq_adjoint`). -/
theorem transferOp_dualSlabKernel_reflect [Finite O]
    (hcol : ∀ k, ∀ x ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c) k,
      θ.cellMap x = cellTranslate v' x ∧ cellSign θ x = 1)
    (hcol' : ∀ k, ∀ x ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c') k,
      θ.cellMap (cellTranslate v x) = x ∧ cellSign θ x = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c') 3 = ∅)
    (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β α' : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α β' : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (P' : Matrix (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H' →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c') H' ×ₗ Fin 2 → ℂ))
    (hF : ∀ D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H',
      fockWeight β' * slabFock h m (slabBlockMatrix h m p γ w ρ M
          (slabLinkField p hfin 0 r u' D) (ofs c') H') (G' D) v' hH' hg' * fockWeight α' * P' =
        (fockWeight β * slabFock h m (slabBlockMatrix h m p γ w ρ M
          (slabLinkField p hfin 0 r u (slabMirrorVar θ r hθ hoH hHo D)) (ofs c) H)
            (G (slabMirrorVar θ r hθ hoH hHo D)) v hH hg * fockWeight α * P)ᴴ)
    (hG₁ : ∀ (x : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs c') 1 → ℤ)
      (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H')
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs c') 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r x D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v (ofs c') x
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (x : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs c) 1 → ℤ)
      (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H')
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs c) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v' (ofs c) x D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r x (slabMirrorVar θ r hθ hoH hHo D) η)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (hm : ∀ I I', Measurable fun x : (DualMirrorVar p hfin ofs c ×
        InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H) ×
        DualMirrorVar p hfin ofs c' ↦
      dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hg u β α P (fun _ ↦ 1 / 4) G x.1.1 x.1.2
        x.2 I I')
    (h2 : ∫⁻ x, (∫⁻ y, ‖dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hg u β α P
        (fun _ ↦ 1 / 4) G x.2.1 y x.1.1 x.1.2 x.2.2‖ₑ
          ∂(interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
            (Measure.count : Measure ℤ) (ofs c) H)) ^ 2
      ∂(((dualMirrorMeasure p hfin r ofs c').prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))).prod
        ((dualMirrorMeasure p hfin r ofs c).prod Measure.count)) ≠ ⊤) :
    dualSlabOp h m p hfin r γ w ρ M ofs c' c v' hH' hg' u' β' α' P' (fun _ ↦ 1 / 4) G' =
      ContinuousLinearMap.adjoint
        (dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hg u β α P (fun _ ↦ 1 / 4) G) := by
  have hθm : MeasurePreserving (mirrorInteriorEquiv θ r hθ hoH hHo)
      (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs c') H')
      (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs c) H) := by
    rw [coe_mirrorInteriorEquiv]
    exact measurePreserving_mirrorInterior θ r hθ hoH hHo
  refine transferOp_sigmaKernel_eq_adjoint _ _ hθm (fun z x z' I' I ↦ ?_) hm h2
  rw [coe_mirrorInteriorEquiv]
  unfold dualSlabKernel
  rw [transpose_apply, transpose_apply]
  obtain ⟨b, K⟩ := I
  obtain ⟨b', K'⟩ := I'
  by_cases hb : b = c' ∧ b' = c
  · obtain ⟨rfl, rfl⟩ := hb
    rw [sigmaBlock_apply_mk, sigmaBlock_apply_mk, of_apply, of_apply]
    exact dualSlabEntry_reflect p hfin r γ w ρ M θ hθ hH hg hH' hg' hoH hHo hcol hcol' hcube
      hcube' u u' β α' α β' P P' G G' hF hG₁ hG₂ z x z' K K'
  · rw [sigmaBlock_apply_of_not _ _ _ hb,
      sigmaBlock_apply_of_not _ _ _ fun h' ↦ hb ⟨h'.2, h'.1⟩, map_zero]

end ReflectOp

/-! ### Measurability and square integrability of the dual slab operator of a slab of a chain -/

section Bounds

open scoped ENNReal

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Finite (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The dual slab operator of the data of a slab of a chain is measurable**: the step `v` and the
height `H` of the slab `l`, the background `u` read at `s_l` on its window, the closing parity on
the last slab and an insertion `G` with measurable coefficients (`measurable_dualKernel_apply`). -/
theorem measurable_dualSlabKernel_apply_of_step (hm : m ⬝ᵥ m ∣ 2)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (l : Fin (L + 2)) {v : X} {H : ℤ}
    (hv : s l.succ - s l.castSucc = v) (hH : H = h v + ofs (q (finRotate (L + 2) l).castSucc))
    (hg : ofs (q l.castSucc) < H) [Fintype (chainBlockSite h m Sp (ofs (q l.castSucc)) H)]
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc)) H 1,
      readLinkField π (s l.castSucc) τ b = u b)
    {G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc)) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) S)
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    Measurable fun x : (DualMirrorVar p hfin ofs (q l.castSucc) ×
        InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc)) H) ×
        DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc) ↦
      dualSlabKernel h m p hfin r γ w ρ M ofs (q l.castSucc) (q (finRotate (L + 2) l).castSucc) v
        hH hg u (β (q l.castSucc)) (α (q (finRotate (L + 2) l).castSucc))
        (if l = Fin.last (L + 1) then fockParity else 1) θ G x.1.1 x.1.2 x.2 I I' := by
  subst hv
  have hH' : H = chainHeight (h := h) s l + ofs (q l.succ) :=
    hH.trans (chainHeight_add_eq ofs hq l).symm
  subst hH'
  unfold dualSlabKernel
  rw [← dualSlabEntry_congr_read p hfin r γ w ρ M hm _ _ _ hu]
  let : ∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
      (chainHeight (h := h) s j + ofs (q j.succ))) := fun j ↦ Fintype.ofFinite _
  have key := measurable_dualKernel_apply p π hfin r ofs γ w ρ M τ α β hq hgap θ
    (G := Function.update (fun j (_ : ChainSlabVar p ofs hfin 0 s q j) ↦
      (0 : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q j.castSucc))
        (chainHeight (h := h) s j + ofs (q j.succ)) ×ₗ Fin 2 → ℂ))) l G)
    (fun j S ↦ by
      by_cases hj : j = l
      · subst hj
        simp only [Function.update_self]
        exact hGm S
      · simp only [Function.update_of_ne hj, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        exact measurable_const) l I I'
  simp only [dualKernel_eq_dualSlabKernel, Function.update_self] at key
  unfold dualSlabKernel at key
  convert key

/-- **The dual slab operator of the data of a slab of a chain is Hilbert–Schmidt**, for an
insertion whose coefficients, weighted by the photon weight, are dominated by the slab Gaussian of
half-width `0` (`lintegral_dualKernel_sq_ne_top`). -/
theorem lintegral_dualSlabKernel_sq_ne_top_of_step [Finite O] (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (l : Fin (L + 2)) {v : X} {H : ℤ}
    (hv : s l.succ - s l.castSucc = v) (hH : H = h v + ofs (q (finRotate (L + 2) l).castSucc))
    (hg : ofs (q l.castSucc) < H) [Fintype (chainBlockSite h m Sp (ofs (q l.castSucc)) H)]
    {u : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc)) H 1,
      readLinkField π (s l.castSucc) τ b = u b)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc)) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ Fin 2 → ℂ))
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc)) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) S‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v
        (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
      CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v
        (ofs (q (finRotate (L + 2) l).castSucc)) D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    ∫⁻ x, (∫⁻ y, ‖dualSlabKernel h m p hfin r γ w ρ M ofs (q l.castSucc)
        (q (finRotate (L + 2) l).castSucc) v hH hg u (β (q l.castSucc))
        (α (q (finRotate (L + 2) l).castSucc)) (if l = Fin.last (L + 1) then fockParity else 1) θ
        G x.2.1 y x.1.1 x.1.2 x.2.2‖ₑ ∂(interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc)) H)) ^ 2
      ∂(((dualMirrorMeasure p hfin r ofs (q (finRotate (L + 2) l).castSucc)).prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))).prod
        ((dualMirrorMeasure p hfin r ofs (q l.castSucc)).prod Measure.count)) ≠ ⊤ := by
  subst hv
  have hH' : H = chainHeight (h := h) s l + ofs (q l.succ) :=
    hH.trans (chainHeight_add_eq ofs hq l).symm
  subst hH'
  unfold dualSlabKernel
  rw [← dualSlabEntry_congr_read p hfin r γ w ρ M hm _ _ _ hu]
  let : ∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
      (chainHeight (h := h) s j + ofs (q j.succ))) := fun j ↦ Fintype.ofFinite _
  have key := lintegral_dualKernel_sq_ne_top (m := m) p π hfin r ofs γ w ρ M τ α β hr hq hgap θ
    (Function.update (fun j (_ : ChainSlabVar p ofs hfin 0 s q j) ↦
      (0 : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q j.castSucc))
        (chainHeight (h := h) s j + ofs (q j.succ)) ×ₗ Fin 2 → ℂ))) l G)
    hκ hCG l (fun D S ↦ by simp only [Function.update_self]; exact hG D S)
  simp only [dualKernel_eq_dualSlabKernel, Function.update_self] at key
  unfold dualSlabKernel at key
  convert key

end Bounds

/-! ### The dual slab operator of a slab with prescribed data: bounds and reflection -/

section Op

open scoped ENNReal

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] (ofs : O → ℤ)

omit [DecidableEq X] in
/-- A background of the cylinder read at the origin is itself. -/
theorem readLinkField_id_zero (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (b : CubicalCell X (Fin (n + 1)) 1) : readLinkField (AddMonoidHom.id X) 0 u b = u b := by
  change u (cellProj (AddMonoidHom.id X) (cellTranslate 0 b)) = u b
  rw [cellTranslate_zero]
  rfl

omit [DecidableEq X] [DecidableEq O] in
/-- **The gaps of the two-slab chain `0, v, 2v` with the classes `c, c', c`**, through which the
bounds of the dual slab operator of the slab of step `v` from `c` to `c'` are proved. -/
theorem dualSlabPair_gap {c c' : O} {v : X} (hg : ofs c + 2 < h v + ofs c')
    (hg' : ofs c' + 2 < h v + ofs c) :
    ∀ j : Fin (0 + 2), h ((![0, v, v + v] : Fin (0 + 2 + 1) → X) j.castSucc) +
        ofs ((![c, c', c] : Fin (0 + 2 + 1) → O) j.castSucc) + 2 <
      h ((![0, v, v + v] : Fin (0 + 2 + 1) → X) j.succ) +
        ofs ((![c, c', c] : Fin (0 + 2 + 1) → O) j.succ) := by
  intro j
  fin_cases j
  · change h 0 + ofs c + 2 < h v + ofs c'
    rw [map_zero]
    omega
  · change h v + ofs c' + 2 < h (v + v) + ofs c
    rw [map_add]
    omega

variable [∀ o H, Fintype (chainBlockSite h m Sp o H)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The dual slab integrand of a slab with prescribed data is measurable** for an insertion `G`
with measurable coefficients: the slab of step `v` from the class `c` to the class `c'` with the
gaps `hg`, `hg'` of the two-slab chain `0, v, 2v` with the classes `c, c', c`
(`measurable_dualSlabKernel_apply_of_step`). -/
theorem measurable_dualSlabKernel_apply_of_gap (hm : m ⬝ᵥ m ∣ 2) {c c' : O} {H : ℤ} (v : X)
    (hH : H = h v + ofs c') (hgap : ofs c < H) (hg : ofs c + 2 < H)
    (hg' : ofs c' + 2 < h v + ofs c) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K)
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    Measurable fun x : (DualMirrorVar p hfin ofs c ×
        InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H) ×
        DualMirrorVar p hfin ofs c' ↦
      dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u (β c) (α c') 1 θ G x.1.1 x.1.2
        x.2 I I' := by
  subst hH
  have key := measurable_dualSlabKernel_apply_of_step p (AddMonoidHom.id X) hfin r ofs
    (s := ![0, v, v + v]) (q := ![c, c', c]) γ w ρ M u α β hm rfl
    (dualSlabPair_gap ofs hg hg') θ 0 (v := v) (sub_zero v) rfl hgap
    (fun b _ ↦ readLinkField_id_zero u b) hGm I I'
  rwa [ite_eq_right (by decide)] at key

/-- **The dual slab integrand of a slab with prescribed data is Hilbert–Schmidt** for an insertion
whose coefficients, weighted by the photon weight, are dominated by the slab Gaussian: the slab of
step `v` from the class `c` to the class `c'` with the gaps `hg`, `hg'` of the two-slab chain
`0, v, 2v` with the classes `c, c', c` (`lintegral_dualSlabKernel_sq_ne_top_of_step`). -/
theorem lintegral_dualSlabKernel_sq_ne_top_of_gap [Finite O] (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r)
    {c c' : O} {H : ℤ} (v : X) (hH : H = h v + ofs c') (hgap : ofs c < H) (hg : ofs c + 2 < H)
    (hg' : ofs c' + 2 < h v + ofs c) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v
        (ofs c') D ≤ CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c') D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    ∫⁻ x, (∫⁻ y, ‖dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u (β c) (α c') 1 θ G
        x.2.1 y x.1.1 x.1.2 x.2.2‖ₑ ∂(interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs c) H)) ^ 2
      ∂(((dualMirrorMeasure p hfin r ofs c').prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))).prod
        ((dualMirrorMeasure p hfin r ofs c).prod Measure.count)) ≠ ⊤ := by
  subst hH
  have key := lintegral_dualSlabKernel_sq_ne_top_of_step p (AddMonoidHom.id X) hfin r ofs
    (s := ![0, v, v + v]) (q := ![c, c', c]) γ w ρ M u α β hm hr rfl
    (dualSlabPair_gap ofs hg hg') θ 0 (v := v) (sub_zero v) rfl hgap
    (fun b _ ↦ readLinkField_id_zero u b) G hκ hCG hG
  rwa [ite_eq_right (by decide)] at key

/-- **The dual slab operator of a slab with prescribed data is Hilbert–Schmidt** for a Grassmann
insertion `G` (any parity) with measurable coefficients dominated by the slab Gaussian:
`∑ᵢ ‖𝔖[G] bᵢ‖² < ∞` in every Hilbert basis of the dual mirror space
(`measurable_dualSlabKernel_apply_of_gap`, `lintegral_dualSlabKernel_sq_ne_top_of_gap`). -/
theorem tsum_enorm_dualSlabOp_apply_sq_ne_top [Finite O] (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r)
    {c c' : O} {H : ℤ} (v : X) (hH : H = h v + ofs c') (hgap : ofs c < H) (hg : ofs c + 2 < H)
    (hg' : ofs c' + 2 < h v + ofs c) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v
        (ofs c') D ≤ CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c') D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {ι' : Type*}
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    ∑' i, ‖dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u (β c) (α c') 1 θ G (b i)‖ₑ ^ 2 ≠
      ⊤ := by
  have := Fintype.ofFinite O
  have hK := measurable_sigmaKernel (Z := DualMirrorVar p hfin ofs) c c'
    (measurable_dualSlabKernel_apply_of_gap p hfin r γ w ρ M ofs α β hm v hH hgap hg hg' u θ hGm)
  have h2 := (lintegral_transferAbsKernel_sigmaKernel_sq (dualMirrorMeasure p hfin r ofs) _ _ _
    _).trans_ne (lintegral_dualSlabKernel_sq_ne_top_of_gap p hfin r γ w ρ M ofs α β hm hr v hH hgap
      hg hg' u θ G hκ hCG hG)
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hK h2)
    (memLp_transferKernel hK h2) b

/-- **The reflection rule of the dual slab operator of a slab with prescribed data** ([LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`; reduction to the per-level hypotheses `hF`, `hG₁`,
`hG₂` of `transferOp_dualSlabKernel_reflect`): the slab `A` of step `v` from the class `c` to the
class `c'` with the matrix `1`, the gaps `hgA`, `hgA'` of `measurable_dualSlabKernel_apply_of_gap`
and an insertion `G` with measurable coefficients dominated by the slab Gaussian, reflected by `θ`
onto the slab `B` of step `v'` from `c'` to `c`. -/
theorem dualSlabOp_reflect_of_gap [Finite O] (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r) (c c' : O)
    (θ : LatticeReflection fun i ↦ p (Pi.single i 1)) {a : ℤ}
    (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {H H' : ℤ} {v v' : X}
    (hH : H = h v + ofs c') (hg : ofs c < H) (hH' : H' = h v' + ofs c) (hg' : ofs c' < H')
    (hoH : ofs c + H' = 2 * a) (hHo : H + ofs c' = 2 * a) (hgA : ofs c + 2 < H)
    (hgA' : ofs c' + 2 < h v + ofs c)
    (hcol : ∀ k, ∀ x ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c) k,
      θ.cellMap x = cellTranslate v' x ∧ cellSign θ x = 1)
    (hcol' : ∀ k, ∀ x ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c') k,
      θ.cellMap (cellTranslate v x) = x ∧ cellSign θ x = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs c') 3 = ∅)
    (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle) (α' : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (β' : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P' : Matrix (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ)
    {G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r
        (fun _ ↦ 1 / 4) v (ofs c') D ≤
      CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c') D)
    (G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H' →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c') H' ×ₗ Fin 2 → ℂ))
    (hF : ∀ D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H',
      fockWeight β' * slabFock h m (slabBlockMatrix h m p γ w ρ M
          (slabLinkField p hfin 0 r u' D) (ofs c') H') (G' D) v' hH' hg' * fockWeight α' * P' =
        (fockWeight (β c) * slabFock h m (slabBlockMatrix h m p γ w ρ M
          (slabLinkField p hfin 0 r u (slabMirrorVar θ r hθ hoH hHo D)) (ofs c) H)
            (G (slabMirrorVar θ r hθ hoH hHo D)) v hH hg * fockWeight (α c') *
              (1 : Matrix (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2))
                (Finset (chainMode h m Sp (ofs c') ×ₗ Fin 2)) ℂ))ᴴ)
    (hG₁ : ∀ (x : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs c') 1 → ℤ)
      (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H')
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs c') 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r x D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v (ofs c') x
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (x : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs c) 1 → ℤ)
      (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c') H')
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs c) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r v' (ofs c) x D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r x (slabMirrorVar θ r hθ hoH hHo D) η)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    dualSlabOp h m p hfin r γ w ρ M ofs c' c v' hH' hg' u' β' α' P' (fun _ ↦ 1 / 4) G' =
      ContinuousLinearMap.adjoint
        (dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hg u (β c) (α c') 1 (fun _ ↦ 1 / 4) G) :=
  transferOp_dualSlabKernel_reflect p hfin r γ w ρ M ofs c c' θ hθ hH hg hH' hg' hoH hHo hcol
    hcol' hcube hcube' u u' (β c) α' (α c') β' 1 P' G G' hF hG₁ hG₂
    (measurable_dualSlabKernel_apply_of_gap p hfin r γ w ρ M ofs α β hm v hH hg hgA hgA' u
      (fun _ ↦ 1 / 4) hGm)
    (lintegral_dualSlabKernel_sq_ne_top_of_gap p hfin r γ w ρ M ofs α β hm hr v hH hg hgA hgA' u
      (fun _ ↦ 1 / 4) G hκ hCG hG)

end Op

/-! ### The fold insertions of a slab -/

section FoldIns

variable {V E : Type*}

/-- **The insertions of the fold of `G`** ([LP1] `prop:slab-fold-holder`: the fold of an integrand
of one slab by successive reflections in the bounding planes): `G` on the even slabs and its
reflection `Θ (G ∘ μ)` on the odd ones, `μ` the reflected variables of the slab
(`slabMirrorVar`) and `Θ` the reflection of the values (the Grassmann reflection on Grassmann
insertions, the identity on real photon insertions). -/
noncomputable def slabFoldIns (μ : V → V) (Θ : E → E) (G : V → E) (l : ℕ) : V → E :=
  if Even l then G else fun D ↦ Θ (G (μ D))

/-- The fold insertion of an even slab is `G`. -/
theorem slabFoldIns_of_even (μ : V → V) (Θ : E → E) (G : V → E) {l : ℕ} (hl : Even l) :
    slabFoldIns μ Θ G l = G := by
  simp only [slabFoldIns, hl, ↓reduceIte]

/-- The fold insertion of an odd slab is `Θ (G ∘ μ)`. -/
theorem slabFoldIns_of_not_even (μ : V → V) (Θ : E → E) (G : V → E) {l : ℕ} (hl : ¬Even l) :
    slabFoldIns μ Θ G l = fun D ↦ Θ (G (μ D)) := by
  simp only [slabFoldIns, hl, ↓reduceIte]

/-- **The fold insertions are measurable** for a measurable `G`, mirror `μ` and reflection `Θ`. -/
theorem measurable_slabFoldIns [MeasurableSpace V] [MeasurableSpace E] {μ : V → V} {Θ : E → E}
    {G : V → E} (hμ : Measurable μ) (hΘ : Measurable Θ) (hGm : Measurable G) (l : ℕ) :
    Measurable (slabFoldIns μ Θ G l) := by
  unfold slabFoldIns
  split_ifs
  · exact hGm
  · exact hΘ.comp (hGm.comp hμ)

/-- **A map intertwining two reflections carries fold insertions to fold insertions**:
`f ∘ fold_Θ G = fold_{Θ'} (f ∘ G)` if `f ∘ Θ = Θ' ∘ f`. -/
theorem comp_slabFoldIns {E' : Type*} (μ : V → V) {Θ : E → E} {Θ' : E' → E'} (f : E → E')
    (hf : ∀ x, f (Θ x) = Θ' (f x)) (G : V → E) (l : ℕ) :
    (fun D ↦ f (slabFoldIns μ Θ G l D)) = slabFoldIns μ Θ' (fun D ↦ f (G D)) l := by
  unfold slabFoldIns
  split_ifs
  · rfl
  · exact funext fun D ↦ hf _

end FoldIns

/-! ### The fold product of the dual slab operators of a slab -/

section FoldProduct

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]

/-- **The fold product of the dual slab operators of a slab** (the telescoping product in the
proof of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988; reduction to the reflection
rule `hrefl` and the closing `hclose` of the slab): the slab of step `v` from the class `c` to
itself in the background `u`, with the weights `β`, `α`, the split `θ`, the mirror `μ` of its
variables and the reflection `Θ` of its insertions. If the reflected insertion `Θ (G ∘ μ)` has the
adjoint slab operator, `𝔖[Θ (G ∘ μ)] = 𝔖[G]⋆`, and the closing slab (background `u'`, matrix `P'`
on the upper Fock states, the map `g` on its insertion) of the reflected insertion is the slab of
`u` with the matrix `1`, then the slab operators of the fold insertions (`slabFoldIns`), the last
one closing, multiply in reverse order to `(𝔖[G]⋆ 𝔖[G])^{k+1}` (`List.prod_ofFn_rev_ite_even`). -/
theorem prod_ofFn_dualSlabOp_fold (c : O) {H : ℤ} (v : X) (hH : H = h v + ofs c)
    (hg : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle) (β α : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (P' : Matrix (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (μ : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H)
    (Θ g : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ) →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (hrefl : dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ
        (fun D ↦ Θ (G (μ D))) =
      ContinuousLinearMap.adjoint (dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ G))
    (hclose : dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u' β α P' θ
        (fun D ↦ g (Θ (G (μ D)))) =
      dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ (fun D ↦ Θ (G (μ D))))
    (k : ℕ) :
    (List.ofFn fun l : Fin (2 * k + 2) ↦ dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg
      (if l.rev = Fin.last (2 * k + 1) then u' else u) β α
      (if l.rev = Fin.last (2 * k + 1) then P' else 1) θ
      (if l.rev = Fin.last (2 * k + 1) then fun D ↦ g (slabFoldIns μ Θ G l.rev D)
        else slabFoldIns μ Θ G l.rev)).prod =
      (ContinuousLinearMap.adjoint (dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ G) *
        dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ G) ^ (k + 1) := by
  have hop : ∀ j : Fin (2 * k + 2), dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg
      (if j = Fin.last (2 * k + 1) then u' else u) β α
      (if j = Fin.last (2 * k + 1) then P' else 1) θ
      (if j = Fin.last (2 * k + 1) then fun D ↦ g (slabFoldIns μ Θ G j D)
        else slabFoldIns μ Θ G j) =
      if Even (j : ℕ) then dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ G
      else ContinuousLinearMap.adjoint
        (dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hg u β α 1 θ G) := fun j ↦ by
    by_cases hj : j = Fin.last (2 * k + 1)
    · subst hj
      have hodd : ¬Even ((Fin.last (2 * k + 1) : Fin (2 * k + 2)) : ℕ) := by
        rw [Fin.val_last]
        exact Nat.not_even_two_mul_add_one k
      simp only [↓reduceIte, hodd, slabFoldIns]
      exact hclose.trans hrefl
    · simp only [hj, ↓reduceIte]
      by_cases he : Even (j : ℕ)
      · simp only [he, ↓reduceIte, slabFoldIns]
      · simp only [he, ↓reduceIte, slabFoldIns]
        exact hrefl
  rw [← List.prod_ofFn_rev_ite_even]
  exact congrArg List.prod (congrArg List.ofFn (funext fun l ↦ hop l.rev))

end FoldProduct

/-! ### The fold identity on the straightened torus -/

section FoldTrace

open scoped InnerProductSpace

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {O : Type*} [DecidableEq O] [Finite O]
  (ofs : O → ℤ) [DecidableEq X] [DecidableEq T] [Fintype T] {Sp : Type*} [Fintype Sp]
  [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)] [∀ o H, Fintype (chainBlockSite h m Sp o H)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The folded partition function of a Grassmann insertion on the straightened torus is the
Schatten norm of its slab operator** (the first line of [LP1] `prop:slab-fold-holder`, QED3.tex
31a47c5 L1950–1988, along any normal `m`; reduction to the reflection rule `hrefl` and the closing
`hclose` of the slab): let the chain `s` of the torus (`π`, kernel `ℤ (s_{2k+2} - s_0)`) consist
of `2k + 2` slabs of one step `v` from the class `c` to itself, whose crossings split as
`α c * β c`, and let the background read on the window of the slab `l` be `u`, and `u'` on the
last (closing) slab. For the fold insertions `F_l` of `G` (`slabFoldIns`, the map `g` on the last
one) placed on the torus by `Φ`, `Z[Φ] = Tr ((𝔖[G]⋆ 𝔖[G])^{k+1})` in every countable Hilbert
basis of the dual mirror space (`chamberFunctional_eq_tsum_inner_dual_of_step`,
`prod_ofFn_dualSlabOp_fold`). -/
theorem chamberFunctional_slabFold_eq_tsum_inner (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π) {k : ℕ}
    {s : Fin (2 * k + 2 + 1) → X}
    (hker : ∀ x, π x = 0 → ∃ j : ℤ, x = j • (s (Fin.last (2 * k + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * k + 2)) - s 0) = 0) (c : O)
    (hgap : ∀ j : Fin (2 * k + 2), h (s j.castSucc) + ofs c + 2 < h (s j.succ) + ofs c)
    (hαβ : ∀ l : Fin (2 * k + 2), slabCross h m p γ w ρ M (readLinkField π (s l.castSucc) τ)
      (s l.succ - s l.castSucc) (o' := ofs c) = α c * β c)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) {v : X} {H : ℤ}
    (hv : ∀ l : Fin (2 * k + 2), s l.succ - s l.castSucc = v) (hH : H = h v + ofs c)
    (hHg : ofs c < H) (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0
      (ofs c) H 1, readLinkField π (s l.castSucc) τ b =
        (if l = Fin.last (2 * k + 1) then u' else u) b)
    (μ : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H)
    (Θ g : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ) →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (hrefl : dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ
        (fun D ↦ Θ (G (μ D))) =
      ContinuousLinearMap.adjoint
        (dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ G))
    (hclose : dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u' (β c) (α c) fockParity θ
        (fun D ↦ g (Θ (G (μ D)))) =
      dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ (fun D ↦ Θ (G (μ D))))
    (F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (hF : ∀ l, F l = if l = Fin.last (2 * k + 1) then fun D ↦ g (slabFoldIns μ Θ G l D)
      else slabFoldIns μ Θ G l)
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hFG : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (F l D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r
        θ v (ofs c) D ≤ CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c) D)
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : chainBlockSite h m Sp (ofs c) H ↦
            (chamberProj π (s l.castSucc) a.1.1, a.1.2)))
            (F l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc) (ofs c) H
              (A, z)))).prod)
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (dualSlabOp h m p hfin r γ w ρ M ofs c c v hH
          hHg u (β c) (α c) 1 θ G) *
        dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ G) ^ (k + 1))
          (b i)⟫_ℂ := by
  have hF' : F = fun l ↦ if l = Fin.last (2 * k + 1) then fun D ↦ g (slabFoldIns μ Θ G l D)
      else slabFoldIns μ Θ G l := funext hF
  subst hF'
  have hprod := prod_ofFn_dualSlabOp_fold p hfin r γ w ρ M ofs c v hH hHg u u' (β c) (α c)
    fockParity θ μ Θ g G hrefl hclose k
  have hbridge := chamberFunctional_eq_tsum_inner_dual_of_step p π hfin r ofs
    (q := fun _ ↦ c) γ w ρ M τ α β hr hm hh hδe hsurj hker hπ rfl hgap hαβ θ (fun _ ↦ v)
    (fun _ ↦ H) hv (fun _ ↦ hH) (fun _ ↦ hHg) (fun l ↦ if l = Fin.last (2 * k + 1) then u' else u)
    hu hFm hκ hCG hFG hΦ b
  refine hbridge.trans ((congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) ?_).trans
    (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) hprod))
  rfl

end FoldTrace

section FoldTracePhoton

open scoped InnerProductSpace

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {O : Type*} [DecidableEq O] [Finite O]
  (ofs : O → ℤ) [DecidableEq X] [DecidableEq T] [Fintype T] {S : Type*} [Fintype S]
  [DecidableEq S] (σ : Fin (n + 1) → Matrix S S ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  [∀ k, Fintype (keySite h m (S ⊕ S) k)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  [∀ o H, Fintype (chainBlockSite h m (S ⊕ S) o H)]
  (α β : (o : O) → chainMode h m (S ⊕ S) (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The folded partition function on the straightened torus is the Schatten norm of the slab
operator** (the first line of [LP1] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, for a
real photon insertion, along any normal `m`; reduction to the reflection rule `hrefl` and the
closing `hclose` of the slab): under the chain hypotheses of
`chamberFunctional_slabFold_eq_tsum_inner`, for an observable `G` reading the fold insertions
`Y_l` of `Y₀` (`slabFoldIns` with the reflection `id`), `Z[G] = Tr ((𝔖[Y₀]⋆ 𝔖[Y₀])^{k+1})` in
every countable Hilbert basis of the dual mirror space
(`integral_photonFermionWeight_eq_tsum_inner_dual_of_step`, `prod_ofFn_dualSlabOp_fold`). -/
theorem integral_photonFermionWeight_slabFold_eq_tsum_inner (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π) {k : ℕ}
    {s : Fin (2 * k + 2 + 1) → X}
    (hker : ∀ x, π x = 0 → ∃ j : ℤ, x = j • (s (Fin.last (2 * k + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * k + 2)) - s 0) = 0) (c : O)
    (hgap : ∀ j : Fin (2 * k + 2), h (s j.castSucc) + ofs c + 2 < h (s j.succ) + ofs c)
    (hαβ : ∀ l : Fin (2 * k + 2), slabCross h m p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (readLinkField π (s l.castSucc) τ) (s l.succ - s l.castSucc) (o' := ofs c) = α c * β c)
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) {v : X} {H : ℤ}
    (hv : ∀ l : Fin (2 * k + 2), s l.succ - s l.castSucc = v) (hH : H = h v + ofs c)
    (hHg : ofs c < H) (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0
      (ofs c) H 1, readLinkField π (s l.castSucc) τ b =
        (if l = Fin.last (2 * k + 1) then u' else u) b)
    (μ : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H)
    (Y₀ : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H → ℝ)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    (hrefl : dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs c c v hH
        hHg u (β c) (α c) 1 θ (fun D ↦ algebraMap ℂ _ (Y₀ (μ D) : ℂ)) =
      ContinuousLinearMap.adjoint (dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ (fun D ↦ algebraMap ℂ _ (Y₀ D : ℂ))))
    (hclose : dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs c c v hH
        hHg u' (β c) (α c) fockParity θ (fun D ↦ algebraMap ℂ _ (Y₀ (μ D) : ℂ)) =
      dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs c c v hH hHg u
        (β c) (α c) 1 θ (fun D ↦ algebraMap ℂ _ (Y₀ (μ D) : ℂ)))
    (Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H → ℝ)
    (hYF : ∀ l, Y l = slabFoldIns μ id Y₀ l) (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v (ofs c) D ≤
      CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc) (ofs c) H x))
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (dualSlabOp h m p hfin r
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ
            (fun D ↦ algebraMap ℂ _ (Y₀ D : ℂ))) *
        dualSlabOp h m p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M ofs c c v hH hHg u
          (β c) (α c) 1 θ (fun D ↦ algebraMap ℂ _ (Y₀ D : ℂ))) ^ (k + 1)) (b i)⟫_ℂ := by
  have hY' : Y = fun l : Fin (2 * k + 2) ↦ slabFoldIns μ id Y₀ l := funext hYF
  subst hY'
  have hprod := prod_ofFn_dualSlabOp_fold p hfin r (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
    ofs c v hH hHg u u' (β c) (α c) fockParity θ μ id id (fun D ↦ algebraMap ℂ _ (Y₀ D : ℂ))
    hrefl hclose k
  have hbridge := integral_photonFermionWeight_eq_tsum_inner_dual_of_step p π hfin r ofs
    (q := fun _ ↦ c) σ w ρ M τ α β hr hm hh hδe hsurj hker hπ rfl hgap hαβ hσ θ (fun _ ↦ v)
    (fun _ ↦ H) hv (fun _ ↦ hH) (fun _ ↦ hHg) (fun l ↦ if l = Fin.last (2 * k + 1) then u' else u)
    hu hYm hκ hCY hY hYG b
  refine hbridge.trans ((congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) ?_).trans
    (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ) hprod))
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  have e := comp_slabFoldIns μ (Θ := (id : ℝ → ℝ)) (Θ' := id)
    (fun y : ℝ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (chainBlockSite h m (S ⊕ S) (ofs c) H ×ₗ
      Fin 2 → ℂ)) (y : ℂ)) (fun _ ↦ rfl) Y₀ l.rev
  have e' : (if l.rev = Fin.last (2 * k + 1) then fun D ↦ id (slabFoldIns μ id
      (fun D ↦ algebraMap ℂ (ExteriorAlgebra ℂ (chainBlockSite h m (S ⊕ S) (ofs c) H ×ₗ
        Fin 2 → ℂ)) (Y₀ D : ℂ)) l.rev D)
      else slabFoldIns μ id (fun D ↦ algebraMap ℂ (ExteriorAlgebra ℂ (chainBlockSite h m
        (S ⊕ S) (ofs c) H ×ₗ Fin 2 → ℂ)) (Y₀ D : ℂ)) l.rev) =
      fun D ↦ algebraMap ℂ _ ((slabFoldIns μ id Y₀ l.rev D : ℝ) : ℂ) := by
    rw [← e]
    exact ite_self _
  rw [e']

end FoldTracePhoton

end AbelianGauge
