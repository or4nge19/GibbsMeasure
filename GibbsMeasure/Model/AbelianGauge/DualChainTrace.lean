/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualMirror
public import GibbsMeasure.Model.AbelianGauge.ChamberChainTrace
public import GibbsMeasure.Model.ChamberDirac.ChamberChainReflection
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTraceSigma
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PiGlue
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Separable
public import GibbsMeasure.Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The chamber functional of a torus along a chain, with the cut cells of the levels

A torus `T` is cut along a chain of levels of its cylinder `X`. In `ChamberChainTrace` the slabs
have half-width `1`: every cell cut by a level belongs to the collars of the two slabs of the level.
Here the slabs have half-width `0` (the cells of their windows `[o, H]`), and the cells cut by the
levels carry their own variables (`CubicalCochain.torusCutSplit`), the setting of the dual mirror
spaces of [LP1] §4.2.

* **The fermion side** (`slabTransfer_readSlab_one_apply`): the slab transfer matrix of the slab of
  half-width `1` read on the torus is that of the slab of half-width `0` times the charge character
  of the upper Fock state, `exp (2πi ⟨𝔮(I'), A_cut⟩ / r)`, `A_cut` the potentials of the links cut
  by the upper level (`AffineSignedPerm.fockCharge`). The block matrix sees only the window
  `[o, H]`, and the crossing coefficients only the cut links
  (`AffineSignedPerm.slabCross_congr_cut`).
* **The integrand along the chain** (`ofReal_mul_berezin_eq_sum_cutPathIntegrand`): on the variables
  of the blocks at the levels and of the cut cells (`CubicalCochain.torusCutPairSplit`), the chamber
  integrand is a sum over the Fock states of the levels of the slab factors of half-width `0` times
  the weights of the cut cells with the charges of the states (`levelWeight`).
* **Integrating out the cut cells** (`integral_cutPathIntegrand_eq`): the cut cells of every level
  integrate to the Gram pairing of its two slabs.
* **The trace formula on the dual mirror spaces** (`chamberFunctional_eq_tsum_inner_dual`):
  `Z_𝕋[Φ] = Tr (𝔖[G_{r-1}] ⋯ 𝔖[G₀])` for any spins `γ` and every Grassmann observable
  `Φ = ∏_l G_l(D_l)` that factors over the slabs, `𝔖[G_l]` the slab operators of the dual slab
  integrands (`dualKernel`, with the insertion `G_l` of any parity in the transfer matrix) on
  `L²` of the
  dual mirror variables (`dualMirrorMeasure`: the cells in a level and the Gram variables of its
  cut cells) and the Fock states, with the crossing weights of every level split symmetrically
  between its two slabs (`chainSymFock`, `prod_chainFock_apply_eq_prod_chainSymFock_apply`), the
  form of [LP1] `eq:slab-kernel` whose slab operators obey the reflection rule. For insertions in
  the printed class of `eq:slab-integrand-growth`: `chamberFunctional_eq_tsum_inner_dual_of_growth`;
  for the doubled spins `diag(σ, -σ)` and insertions of the field strength:
  `integral_photonFermionWeight_eq_tsum_inner_dual`. The space has a countable Hilbert basis
  (`exists_countable_hilbertBasis_dualMirror`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-dual-measure`, `eq:slab-photon-gluing`, `eq:slab-fermion-matrix`,
  `eq:slab-trace`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### The fermion side: the slab transfer matrices of half-width `0` and the charges -/

section Fermion

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ)

omit [AddCommGroup T] in
/-- **The translates of the links cut by the upper level of a slab lie in its window of half-width
`1` and outside its window of half-width `0`.** -/
theorem cellTranslate_mem_slabWindowCells_of_mem_cutCells {o o' H : ℤ} {v : X}
    (hH : H = h v + o') (hoH : o ≤ H) {b : CubicalCell X (Fin (n + 1)) 1}
    (hb : b ∈ cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1) :
    cellTranslate v b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 1 o H 1 ∧
      cellTranslate v b ∉ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 o H 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_cutCells.1 hb
  have hmin : (cellTranslate v b).heightMin h (fun i ↦ p (Pi.single i 1)) =
      b.heightMin h (fun i ↦ p (Pi.single i 1)) + h v := heightMin_translate h _ b v
  have hmax : (cellTranslate v b).heightMax h (fun i ↦ p (Pi.single i 1)) =
      b.heightMax h (fun i ↦ p (Pi.single i 1)) + h v := heightMax_translate h _ b v
  refine ⟨(mem_windowCells hfin).2 ⟨by omega, by omega⟩, fun hc ↦ ?_⟩
  have := ((mem_windowCells hfin).1 hc).2
  omega

variable [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

omit [AddCommGroup T] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [∀ k, Fintype (keySite h m Sp k)] in
/-- **At half-width `0` the crossing coefficients of the upper level of a slab are those of the
background link field**: the links cut by the upper level lie outside the window of the slab
(`cellTranslate_mem_slabWindowCells_of_mem_cutCells`). -/
theorem slabCross_slabLinkField_zero (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {v : X} {o o' H : ℤ} (hH : H = h v + o') (hoH : o ≤ H)
    (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H) :
    slabCross h m p γ w ρ M (slabLinkField p hfin 0 r u D) v (o' := o') =
      slabCross (Sp := Sp) h m p γ w ρ M u v :=
  slabCross_congr_cut p γ w ρ M hm hh hfin v fun b hb ↦ by
    have := (cellTranslate_mem_slabWindowCells_of_mem_cutCells p hfin hH hoH hb).2
    simp only [slabLinkField, slabLinkFieldOf, this, ↓reduceDIte, mul_one]

/-- **The slab transfer matrix of half-width `1` read on the torus is that of half-width `0` times
the charge character of the upper Fock state**, for every insertion `ξ` of the open slab: for the
torus variables `x = (A, z)`, `𝔗¹(D¹; ξ)_{I I'} = 𝔗⁰(D⁰; ξ)_{I I'} exp (2πi ⟨𝔮(I'), A_cut⟩ / r)`,
`A_cut` the potentials of the links cut by the upper level, read at the slab. -/
theorem slabTransfer_readSlab_one_apply (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
    (s v : X) {o o' H : ℤ} (hH : H = h v + o') (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)]
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ))
    (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    slabTransfer h m p γ w ρ M (slabLinkField p hfin 1 r (readLinkField π s τ)
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 1 s o H x)) v hH hgap ξ I I' =
      slabTransfer h m p γ w ρ M (slabLinkField p hfin 0 r (readLinkField π s τ)
          (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 s o H x)) v hH hgap ξ I I' *
        (Circle.exp (2 * Real.pi / r * ∑ b, (fockCharge h m p hfin I' b : ℝ) *
          x.1 (cellProj π (cellTranslate s (cellTranslate v b.1)))) : ℂ) := by
  classical
  have hoH : o ≤ H := hgap.le
  have h1 : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 1 o H 1,
      slabLinkField p hfin 1 r (readLinkField π s τ)
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 1 s o H x) b =
      readLinkField π s (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)) b :=
    fun b hb ↦ slabLinkField_readSlab p hfin 1 r π τ s x hb
  have h0 : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 o H 1,
      slabLinkField p hfin 0 r (readLinkField π s τ)
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 s o H x) b =
      readLinkField π s (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)) b :=
    fun b hb ↦ slabLinkField_readSlab p hfin 0 r π τ s x hb
  have hB : slabBlockMatrix h m p γ w ρ M (slabLinkField p hfin 1 r (readLinkField π s τ)
      (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 1 s o H x)) o H =
      slabBlockMatrix h m p γ w ρ M (slabLinkField p hfin 0 r (readLinkField π s τ)
        (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 s o H x)) o H :=
    slabBlockMatrix_congr γ w ρ M hm fun b hb ↦
      (h1 b (mem_slabWindowCells_of_mem_heightWindow zero_le_one hb)).trans
        (h0 b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)).symm
  have hC1 : slabCross h m p γ w ρ M (slabLinkField p hfin 1 r (readLinkField π s τ)
      (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 1 s o H x)) v (o' := o') =
      slabCross h m p γ w ρ M (readLinkField π s τ * fun b ↦
        Circle.exp (2 * Real.pi / r * x.1 (cellProj π (cellTranslate s b)))) v :=
    slabCross_congr_cut p γ w ρ M hm hh hfin v fun b hb ↦
      h1 _ (cellTranslate_mem_slabWindowCells_of_mem_cutCells p hfin hH hoH hb).1
  have hC0 := slabCross_slabLinkField_zero p hfin r γ w ρ M (Sp := Sp) hm hh (readLinkField π s τ)
    hH hoH (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 s o H x)
  rw [slabTransfer, slabTransfer]
  simp only [fockWeight, Matrix.mul_diagonal]
  rw [hB, hC1, hC0, prod_slabCross_mul_exp p γ w ρ M hm hh hfin _ r _ v I']
  ring

end Fermion

/-! ### The integrand along the chain as a sum over the Fock states of the levels -/

section Integrand

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]

/-- **The entries of the slab transfer matrices of half-width `1` along the chain are those of
half-width `0` times the charge characters of the upper Fock states**, for every insertion `ξ` of
the open slab (`slabTransfer_readSlab_one_apply`), the potentials of the cut links read at the
upper level. -/
theorem chainFock_one_apply_mk (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ))
    (l : Fin (L + 2)) (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ))
    (I : Finset (chainMode h m Sp (ofs (q l.castSucc)) ×ₗ Fin 2))
    (I' : Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) :
    chainFock h m p π hfin 1 r γ w ρ M τ hq hgap l
        (chainSlab p π s (fun j ↦ ofs (q j)) hfin 1 l x) ξ ⟨_, I⟩ ⟨_, I'⟩ =
      chainFock h m p π hfin 0 r γ w ρ M τ hq hgap l
          (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x) ξ ⟨_, I⟩ ⟨_, I'⟩ *
        (Circle.exp (2 * Real.pi / r * ∑ b, (fockCharge h m p hfin I' b : ℝ) *
          cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q (finRotate (L + 2) l).castSucc))
            (s (finRotate (L + 2) l).castSucc) x.1 b) : ℂ) := by
  have hpar (A : Matrix (Finset (chainMode h m Sp (ofs (q l.castSucc)) ×ₗ Fin 2))
      (Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) ℂ) :
      (A * (if l = Fin.last (L + 1) then (fockParity : Matrix (Finset (chainMode h m Sp
        (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) _ ℂ) else 1)) I I' =
        A I I' * (if l = Fin.last (L + 1) then (-1) ^ I'.card else 1) := by
    split_ifs <;> simp [fockParity, Matrix.mul_diagonal]
  have hcut (b : cutCells (fun i ↦ p (Pi.single i 1)) hfin
      (ofs (q (finRotate (L + 2) l).castSucc)) 1) :
      x.1 (cellProj π (cellTranslate (s l.castSucc)
        (cellTranslate (s l.succ - s l.castSucc) b.1))) =
        cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q (finRotate (L + 2) l).castSucc))
          (s (finRotate (L + 2) l).castSucc) x.1 b := by
    rw [cutRead, cellTranslate_cellTranslate, sub_add_cancel, cellProj_cellTranslate_succ hπ]
  simp only [chainFock, Matrix.sigmaBlock_apply_mk, hpar, chainSlab]
  rw [slabTransfer_readSlab_one_apply p π hfin r γ w ρ M hm hh]
  simp only [hcut]
  ring

/-- **The symmetric slab transfer matrices along a closed path of Fock states**: if the crossing
coefficients of the upper level of every slab split as `α β` of its class, the product of the
entries of the slab transfer matrices along any closed path of Fock states of the levels, with
any insertions `ξ_l` of the slabs, is that of the symmetric slab transfer matrices
(`chainSymFock`): the pathwise form of
`AffineSignedPerm.trace_chainFock_eq_trace_chainSymFock`. -/
theorem prod_chainFock_apply_eq_prod_chainSymFock_apply {δ : ℤ}
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (D : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin δ s q l)
    (hαβ : ∀ l, slabCross h m p γ w ρ M
      (slabLinkField p hfin δ r (readLinkField π (s l.castSucc) τ) (D l))
        (s l.succ - s l.castSucc) (o' := ofs (q (finRotate (L + 2) l).castSucc)) =
      α (q (finRotate (L + 2) l).castSucc) * β (q (finRotate (L + 2) l).castSucc))
    (ξ : (l : Fin (L + 2)) → ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ))
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
    ∏ l, chainFock h m p π hfin δ r γ w ρ M τ hq hgap l (D l) (ξ l) ⟨_, I l⟩
        ⟨_, I (finRotate (L + 2) l)⟩ =
      ∏ l, chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l (D l) (ξ l) ⟨_, I l⟩
        ⟨_, I (finRotate (L + 2) l)⟩ := by
  simp only [chainFock, chainSymFock, Matrix.sigmaBlock_apply_mk, slabTransfer,
    slabTransfer_mul_parity_apply, fockWeight_mul_mul_fockWeight_mul_apply, hαβ, Pi.mul_apply,
    Finset.prod_mul_distrib]
  have hrot : ∏ l, ∏ x ∈ I (finRotate (L + 2) l), β (q (finRotate (L + 2) l).castSucc) x =
      ∏ l, ∏ x ∈ I l, β (q l.castSucc) x :=
    Equiv.prod_comp (finRotate (L + 2)) fun l ↦ ∏ x ∈ I l, β (q l.castSucc) x
  rw [hrot]
  ring

/-- **The symmetric slab transfer matrix of the slab `l` with an insertion `ξ` depends
continuously on the link field of the cylinder.** -/
theorem continuous_chainSymFock_linkField
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
    Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      (Matrix.sigmaBlock (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
        (fockWeight (β (q l.castSucc)) *
          slabFock h m (slabBlockMatrix h m p γ w ρ M u (ofs (q l.castSucc))
            (chainHeight (h := h) s l + ofs (q l.succ))) ξ (s l.succ - s l.castSucc)
            (chainHeight_add_eq ofs hq l) (lt_chainHeight_add_of_gap ofs hgap l) *
          fockWeight (α (q (finRotate (L + 2) l).castSucc)) *
          (if l = Fin.last (L + 1) then fockParity else 1)) :
        Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
          (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ) := by
  have h1 := (((continuous_const (y := (fockWeight (β (q l.castSucc)) :
      Matrix (Finset (chainMode h m Sp (ofs (q l.castSucc)) ×ₗ Fin 2)) _ ℂ))).matrix_mul
    (continuous_slabFock p γ w ρ M (s l.succ - s l.castSucc) (chainHeight_add_eq ofs hq l)
      (lt_chainHeight_add_of_gap ofs hgap l) ξ)).matrix_mul
      (continuous_const (y := fockWeight (α (q (finRotate (L + 2) l).castSucc))))).matrix_mul
    (continuous_const (y := (if l = Fin.last (L + 1) then fockParity else 1 :
      Matrix (Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) _ ℂ)))
  refine continuous_matrix fun x y ↦ ?_
  simp only [Matrix.sigmaBlock, Matrix.of_apply]
  by_cases hxy : x.1 = q l.castSucc ∧ y.1 = q (finRotate (L + 2) l).castSucc
  · simp only [dite_eq_left hxy]
    exact h1.matrix_elem _ _
  · simp only [dite_eq_right hxy]
    exact continuous_const

/-- **The entries of a symmetric slab transfer matrix are linear in the insertion**: for the
ordered monomials `ψ^S` of the Grassmann algebra of the open slab,
`(β 𝔑[D; ξ] α)_{I I'} = ∑_S ξ_S (β 𝔑[D; ψ^S] α)_{I I'}`. -/
theorem chainSymFock_apply_eq_sum_repr (δ : ℤ)
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l)
    (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ))
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D ξ I I' =
      ∑ S, (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr ξ S *
        chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D
          ((Pi.basisFun ℂ _).ExteriorAlgebra S) I I' := by
  obtain ⟨c, I⟩ := I
  obtain ⟨c', I'⟩ := I'
  by_cases hc : c = q l.castSucc ∧ c' = q (finRotate (L + 2) l).castSucc
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [chainSymFock, Matrix.sigmaBlock_apply_mk, fockWeight_mul_mul_fockWeight_mul_apply,
      slabFock, Matrix.of_apply]
    conv_lhs => rw [← (Pi.basisFun ℂ _).ExteriorAlgebra.sum_repr ξ]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  · have h0 : ∀ y,
        chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D y ⟨c, I⟩ ⟨c', I'⟩ = 0 :=
      fun y ↦ by unfold chainSymFock; exact Matrix.sigmaBlock_apply_of_not _ _ _ hc
    simp only [h0, mul_zero, Finset.sum_const_zero]

/-- **The entries of the symmetric slab transfer matrices with an insertion `G(D)` are measurable**
in the slab variables, for insertions with measurable coefficients: the entries are linear in the
insertion (`chainSymFock_apply_eq_sum_repr`), and for a fixed insertion continuous in the link
field. -/
theorem measurable_chainSymFock_apply (δ : ℤ)
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) {G : ChainSlabVar p ofs hfin δ s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hG : ∀ S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) S)
    (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    Measurable fun D : ChainSlabVar p ofs hfin δ s q l ↦
      chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D (G D) I I' := by
  have hc : Continuous fun A : slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin δ
      (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) 1 → ℝ ↦
      slabLinkFieldOf p hfin δ (readLinkField π (s l.castSucc) τ)
        fun ℓ ↦ Circle.exp (2 * Real.pi / r * A ℓ) :=
    (continuous_slabLinkFieldOf p hfin δ _).comp (continuous_pi fun ℓ ↦
      Circle.exp.continuous.comp (continuous_const.mul (continuous_apply ℓ)))
  have hfix (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
      Measurable fun D : ChainSlabVar p ofs hfin δ s q l ↦
        chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D ξ I I' :=
    (((continuous_chainSymFock_linkField p ofs γ w ρ M α β hq hgap l ξ).matrix_elem I
      I').comp hc).measurable.comp measurable_fst
  simp only [chainSymFock_apply_eq_sum_repr p π hfin r ofs γ w ρ M τ δ α β hq hgap l _ (G _) I I']
  exact Finset.measurable_sum _ fun S _ ↦ (hG S).mul (hfix _)

/-- **The symmetric slab transfer matrices of the chain are bounded by the coefficients of the
insertion**, uniformly in the slab variables: `|(β 𝔑[D; ξ] α)_{I I'}| ≤ C ‖ξ‖₁`, `‖ξ‖₁ = ∑_S |ξ_S|`
(`weightedCoeffNorm` with unit weights). The matrix is linear in `ξ`
(`chainSymFock_apply_eq_sum_repr`), and for every monomial `ψ^S` a continuous function of the
link field of the cylinder, which ranges over a compact space. -/
theorem exists_norm_chainSymFock_le [Finite O] (δ : ℤ)
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) :
    ∃ C, 0 ≤ C ∧ ∀ (D : ChainSlabVar p ofs hfin δ s q l) ξ I I',
      ‖chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D ξ I I'‖ ≤
        C * weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)) (fun _ ↦ 1) ξ := by
  classical
  have := Fintype.ofFinite O
  have hfix (ξ : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
      ∃ C, 0 ≤ C ∧ ∀ (D : ChainSlabVar p ofs hfin δ s q l) I I',
      ‖chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D ξ I I'‖ ≤ C := by
    have hf := continuous_pi fun xy : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ×
        (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ↦
      (continuous_chainSymFock_linkField p ofs γ w ρ M α β hq hgap l ξ).matrix_elem xy.1 xy.2
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨C, (norm_nonneg _).trans (hC (fun _ ↦ 1) (Set.mem_univ _)), fun D I I' ↦ ?_⟩
    exact (norm_le_pi_norm (fun xy : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ×
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ↦
        chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D ξ xy.1 xy.2) (I, I')).trans
      (hC (slabLinkField p hfin δ r (readLinkField π (s l.castSucc) τ) D) (Set.mem_univ _))
  choose C hC0 hC using fun S ↦ hfix ((Pi.basisFun ℂ _).ExteriorAlgebra S)
  refine ⟨∑ S, C S, Finset.sum_nonneg fun S _ ↦ hC0 S, fun D ξ I I' ↦ ?_⟩
  rw [chainSymFock_apply_eq_sum_repr p π hfin r ofs γ w ρ M τ δ α β hq hgap l D ξ I I']
  simp only [weightedCoeffNorm, Finset.prod_const_one, mul_one, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [norm_mul, mul_comm (∑ S, C S)]
  exact mul_le_mul_of_nonneg_left ((hC S D I I').trans
    (Finset.single_le_sum (fun S _ ↦ hC0 S) (Finset.mem_univ S))) (norm_nonneg _)

/-- **A scalar insertion factors out of the symmetric slab transfer matrix**:
`β 𝔑[D; c] α = c β 𝔑[D] α`. -/
theorem chainSymFock_algebraMap {δ : ℤ}
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin δ s q l) (c : ℂ) :
    chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D (algebraMap ℂ _ c) =
      c • chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D 1 := by
  rw [chainSymFock, chainSymFock, slabFock_algebraMap, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul]
  ext a b
  simp only [Matrix.sigmaBlock, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

variable {p π hfin r ofs γ w ρ M τ} in
/-- **Real scalar insertions carry the adjointness of the symmetric slab transfer matrices**: if
`β 𝔑[D] α` and `β 𝔑[D'] α` are adjoint, so are `β 𝔑[D; y] α` and `β 𝔑[D'; y'] α` for `y = y'`
real (the scalar instance of the Grassmann reflection rule). -/
theorem chainSymFock_algebraMap_eq_conjTranspose {δ : ℤ}
    {α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ} {hq : q (Fin.last (L + 2)) = q 0}
    {hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ)}
    {l l' : Fin (L + 2)} {D : ChainSlabVar p ofs hfin δ s q l}
    {D' : ChainSlabVar p ofs hfin δ s q l'} {y y' : ℝ} (hy : y = y')
    (hF : chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D 1 =
      (chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l' D' 1)ᴴ) :
    chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D (algebraMap ℂ _ (y : ℂ)) =
      (chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l' D' (algebraMap ℂ _ (y' : ℂ)))ᴴ := by
  rw [chainSymFock_algebraMap, chainSymFock_algebraMap, hF, Matrix.conjTranspose_smul, hy,
    Complex.star_def, Complex.conj_ofReal]

variable {p π hfin r ofs γ w ρ M τ} in
/-- **Real scalar insertions carry a twisted reflection rule of the entries of the symmetric slab
transfer matrices**: if `(β 𝔑[D] α)_{I J} = x · conj (β 𝔑[D'] α)_{I' J'}`, the same holds with the
insertions `y = y'` real (the scalar instance of the Grassmann rule). -/
theorem chainSymFock_algebraMap_apply_eq_mul_conj {δ : ℤ}
    {α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ} {hq : q (Fin.last (L + 2)) = q 0}
    {hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ)}
    {l l' : Fin (L + 2)} {D : ChainSlabVar p ofs hfin δ s q l}
    {D' : ChainSlabVar p ofs hfin δ s q l'} {y y' : ℝ} (hy : y = y')
    {I J I' J' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)} {x : ℂ}
    (hF : chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D 1 I J =
      x * starRingEnd ℂ (chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l' D' 1 I' J')) :
    chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l D (algebraMap ℂ _ (y : ℂ)) I J =
      x * starRingEnd ℂ (chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l' D'
        (algebraMap ℂ _ (y' : ℂ)) I' J') := by
  rw [chainSymFock_algebraMap, chainSymFock_algebraMap, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, hF, hy, map_mul, Complex.conj_ofReal]
  ring

variable [DecidableEq T] [Fintype T] [Finite O] [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]

/-- **The integrand of the chamber functional along the chain, as a sum over the Fock states of
the levels** ([LP1] `eq:slab-dual-measure` before the cut cells are integrated out), for
Grassmann insertions `G_l` of the open slabs of any parity: for the torus variables `x`,
`e^{-‖F‖²/2} [dz = 0] ∫ e^{-ψ̄ 𝒟 ψ} ∏_l G_l(D_l) =
∑_I ∏_l w_l(D_l) 𝔗_l(D_l; G_l(D_l))_{I_l I_{l+1}} ∏_j K_j(I_j)`, `D_l` the slab `l` of half-width
`0` read on the torus, `G_l(D_l)` placed on the torus along the sites of the slab (`chainProj`,
extension by zero), `𝔗_l(·; ξ)` its transfer matrix with the insertion `ξ` (`chainFock` at
half-width `0`) and `K_j(I_j)` the weight of the cells cut by the level `j` with the charge of
`I_j` (`levelWeight`). -/
theorem ofReal_mul_berezin_eq_sum_levelWeight (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1)
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    ((Real.exp (-(∑ σ, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x σ ^ 2) / 2) *
        (if coboundary (fun i ↦ (π.comp p) (Pi.single i 1)) (1 + 1) x.2 = 0 then 1 else 0) :
          ℝ) : ℂ) *
      berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M
          (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) *
          (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
              (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x))).prod) =
    ∑ I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
      (∏ l, ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc))
            (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x) : ℝ) : ℂ) *
        chainFock h m p π hfin 0 r γ w ρ M τ hq hgap l
          (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)) ⟨_, I l⟩
              ⟨_, I (finRotate (L + 2) l)⟩) *
      ∏ j, levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
        (fockCharge h m p hfin (I j)) (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 j x)
        (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 ((finRotate (L + 2)).symm j) x)
        (cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.1,
          cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.2) := by
  have := Fintype.ofFinite O
  have hgap3 : ∀ l : Fin (L + 2),
      ofs (q l.castSucc) + 3 ≤ h (s l.succ - s l.castSucc) + ofs (q l.succ) := fun l ↦ by
    have := hgap l
    rw [map_sub]
    omega
  have hmono : StrictMono fun j ↦ h (s j) + ofs (q j) :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ by have := hgap j; omega
  have hP : 0 < h (s (Fin.last (L + 2)) - s 0) := by
    have h1 : h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) + 2 <
        h (s (Fin.last (L + 2))) + ofs (q (Fin.last (L + 2))) := hgap (Fin.last (L + 1))
    have h2 : h (s 0) + ofs (q 0) ≤
        h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) :=
      hmono.monotone (Fin.zero_le _)
    rw [hq] at h1
    rw [map_sub]
    omega
  have ho' : (fun j ↦ ofs (q j)) (Fin.last (L + 2)) = (fun j ↦ ofs (q j)) 0 := congrArg ofs hq
  -- the photon weight, from the slabs of half-width `0` and the cut cells
  have hph : (∏ l : Fin (L + 2), slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
        (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)) *
      ∏ j : Fin (L + 2), torusCutWeight π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc))
        (fun i ↦ (π.comp p) (Pi.single i 1)) r (s j.castSucc) x =
      Real.exp (-(∑ σ, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x σ ^ 2) / 2) *
        if coboundary (fun i ↦ (π.comp p) (Pi.single i 1)) (1 + 1) x.2 = 0 then 1 else 0 :=
    prod_slabWeight_readSlab_mul_torusCutWeight (π := π) (e := fun i ↦ p (Pi.single i 1))
      (hfin := hfin) (r := L + 2) (s := s) (o := fun j ↦ ofs (q j)) (k := 1) (fun _ ↦ rfl) r θ
      hsurj hker hπ hP hδe ho' hgap3 x
  -- the fermion determinant, as a sum over the Fock states of the levels
  have hsum : trace (List.ofFn fun l : Fin (L + 2) ↦ chainFock h m p π hfin 1 r γ w ρ M τ hq hgap
      l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 1 l x)
        (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x))).prod =
      ∑ I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
        ∏ l, chainFock h m p π hfin 1 r γ w ρ M τ hq hgap l
          (chainSlab p π s (fun j ↦ ofs (q j)) hfin 1 l x)
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)) ⟨_, I l⟩
              ⟨_, I (finRotate (L + 2) l)⟩ := by
    simp only [chainFock]
    rw [Matrix.trace_list_ofFn_prod_sigmaBlock (fun i ↦ q i.castSucc)]
    simp only [Matrix.sigmaBlock_apply_mk]
  -- the cut cells: the weight times the charge character is the level weight
  have hK (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2))
      (j : Fin (L + 2)) :
      levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
        (fockCharge h m p hfin (I j)) (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 j x)
        (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 ((finRotate (L + 2)).symm j) x)
        (cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.1,
          cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.2) =
      ((torusCutWeight π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc))
          (fun i ↦ (π.comp p) (Pi.single i 1)) r (s j.castSucc) x : ℝ) : ℂ) *
        (Circle.exp (2 * Real.pi / r * ∑ b, (fockCharge h m p hfin (I j) b : ℝ) *
          cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.1 b) :
            ℂ) :=
    (torusCutWeight_mul_eq_levelWeight (π := π) (e := fun i ↦ p (Pi.single i 1)) (hfin := hfin)
      (r := L + 2) (s := s) (o := fun j ↦ ofs (q j)) (k := 1) (fun _ ↦ rfl) r ho' hπ hgap3 j _
      x).symm
  -- the charge characters, from the upper levels of the slabs to the levels
  have hχ (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
      ∏ l : Fin (L + 2), (Circle.exp (2 * Real.pi / r *
        ∑ b, (fockCharge h m p hfin (I (finRotate (L + 2) l)) b : ℝ) *
          cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q (finRotate (L + 2) l).castSucc))
            (s (finRotate (L + 2) l).castSucc) x.1 b) : ℂ) =
      ∏ j : Fin (L + 2), (Circle.exp (2 * Real.pi / r * ∑ b, (fockCharge h m p hfin (I j) b : ℝ) *
        cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.1 b) :
          ℂ) :=
    Fintype.prod_equiv (finRotate (L + 2)) _ _ fun l ↦ rfl
  rw [berezin_exp_chamberDirac_mul_eq_trace_chainFock p π hfin 1 r s ofs q γ w ρ M τ hm hh le_rfl
    hsurj hker hπ hq hgap (fun l ↦ G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x))
    x, hsum, ← hph, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [chainFock_one_apply_mk p π hfin r ofs γ w ρ M τ hm hh hπ hq hgap x, hK,
    Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib, hχ]
  ring

end Integrand

/-! ### The slab operators on the dual mirror spaces -/

section Dual

open scoped ComplexConjugate

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) {q : Fin (L + 2 + 1) → O}
  [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The dual mirror variables of the class `c`** ([LP1] `eq:slab-dual-measure`): the variables
of the cells in the level (the collar of half-width `0`) and the Gram variables of the cells cut by
the level. -/
abbrev DualMirrorVar (c : O) : Type _ :=
  CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) ×
    GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs c) 1

/-- **The measure on the dual mirror variables**: the box and counting measures on the cells in the
level, and the Gram measure on the Gram variables. -/
noncomputable def dualMirrorMeasure (c : O) : Measure (DualMirrorVar p hfin ofs c) :=
  (collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) (Measure.count : Measure ℤ)
    (ofs c)).prod (gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs c) 1)

instance (c : O) : SigmaFinite (dualMirrorMeasure p hfin r ofs c) := by
  unfold dualMirrorMeasure
  infer_instance

/-- The variables of the slab `l` of half-width `0`, assembled from the dual mirror variables of
its two levels and its interior. -/
noncomputable abbrev dualSlab (l : Fin (L + 2)) (ξ : DualMirrorVar p hfin ofs (q l.castSucc))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)))
    (ξ' : DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc)) :
    ChainSlabVar p ofs hfin 0 s q l :=
  slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.succ - s l.castSucc) (ofs (q l.castSucc))
    (ofs (q (finRotate (L + 2) l).castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ξ.1 y ξ'.1

variable (h m) in
/-- **The entries of the slab operator of the slab `l` on the dual mirror spaces** ([LP1]
`eq:slab-kernel` with the dual mirrors of `eq:slab-dual-measure`): from the Fock state `I` of the
lower level to the Fock state `I'` of the upper level, the slab weight with the split `θ` of the
slab of half-width `0`, its symmetric transfer matrix `β 𝔑[G_l] α` with the Grassmann
insertion `G_l` of the slab (`chainSymFock`: the weights `β` of the crossing modes of the lower
level and `α` of those of the upper level), the
Gram vector of the slab at its lower level with the charge of `I`, and the conjugate Gram vector
at its upper level with the charge of `I'`. -/
noncomputable def dualEntry (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2))
    (ξ : DualMirrorVar p hfin ofs (q l.castSucc))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)))
    (ξ' : DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc))
    (I : Finset (chainMode h m Sp (ofs (q l.castSucc)) ×ₗ Fin 2))
    (I' : Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) : ℂ :=
  ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
      (ofs (q (finRotate (L + 2) l).castSucc)) (dualSlab p hfin ofs l ξ y ξ') : ℝ) : ℂ) *
    chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap l (dualSlab p hfin ofs l ξ y ξ')
      (G l (dualSlab p hfin ofs l ξ y ξ')) ⟨_, I⟩ ⟨_, I'⟩ *
    upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin I)
      (dualSlab p hfin ofs l ξ y ξ') ξ.2 *
    conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s l.succ - s l.castSucc)
      (ofs (q (finRotate (L + 2) l).castSucc)) (fockCharge h m p hfin I')
        (dualSlab p hfin ofs l ξ y ξ') ξ'.2)

variable (h m) in
/-- **The slab integrand of the slab `l` on the dual mirror spaces**: the entries `dualEntry`
placed between the Fock spaces of the classes of its two levels, rows the upper Fock states (the
orientation of `MeasureTheory.sigmaKernel`). -/
noncomputable def dualKernel (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2))
    (ξ : DualMirrorVar p hfin ofs (q l.castSucc))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)))
    (ξ' : DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc)) :
    Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ :=
  (Matrix.sigmaBlock (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
    (Matrix.of fun I I' ↦ dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l ξ y ξ' I I'))ᵀ

/-- **The dual slab entries with a scalar insertion** `G_l = Y_l` (real): the slab weight times
`Y_l` times the symmetric transfer matrix without insertion (`chainSymFock_algebraMap`). -/
theorem dualEntry_algebraMap (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (Y : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ℝ) (l : Fin (L + 2))
    (ξ : DualMirrorVar p hfin ofs (q l.castSucc))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)))
    (ξ' : DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc))
    (I : Finset (chainMode h m Sp (ofs (q l.castSucc)) ×ₗ Fin 2))
    (I' : Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) :
    dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l
        ξ y ξ' I I' =
      ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) (dualSlab p hfin ofs l ξ y ξ') *
          Y l (dualSlab p hfin ofs l ξ y ξ') : ℝ) : ℂ) *
        chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap l (dualSlab p hfin ofs l ξ y ξ') 1
          ⟨_, I⟩ ⟨_, I'⟩ *
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin I)
          (dualSlab p hfin ofs l ξ y ξ') ξ.2 *
        conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) (fockCharge h m p hfin I')
            (dualSlab p hfin ofs l ξ y ξ') ξ'.2) := by
  rw [dualEntry, chainSymFock_algebraMap, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- **The dual slab integrand of a slab depends on the background only on the window of the
slab**: for backgrounds `τ` on `T` and `τ'` on `T'` read the same at the slab `l` on its window
`[o, H]` (half-width `0`), the dual slab integrands of `l` agree (`slabBlockMatrix_congr`). -/
theorem dualKernel_congr_read {T' : Type*} [AddCommGroup T'] (π' : X →+ T')
    (τ' : CubicalCell T' (Fin (n + 1)) 1 → Circle) (hm : m ⬝ᵥ m ∣ 2)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) (l : Fin (L + 2))
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) 1,
        readLinkField π (s l.castSucc) τ b = readLinkField π' (s l.castSucc) τ' b) :
    dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l =
      dualKernel h m p π' hfin r ofs γ w ρ M τ' α β hq hgap θ G l := by
  funext ξ y ξ'
  unfold dualKernel dualEntry chainSymFock
  rw [slabBlockMatrix_congr γ w ρ M hm
    (u := slabLinkField p hfin 0 r (readLinkField π (s l.castSucc) τ)
      (dualSlab p hfin ofs l ξ y ξ'))
    (u' := slabLinkField p hfin 0 r (readLinkField π' (s l.castSucc) τ')
      (dualSlab p hfin ofs l ξ y ξ')) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]]

/-- **The trace of the dual slab integrands** along the chain is the sum over the Fock states of the
levels of the products of their entries. -/
theorem trace_dualKernel [Fintype O] (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (P : ((j : Fin (L + 2)) → DualMirrorVar p hfin ofs (q j.castSucc)) ×
      ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)))) :
    trace (List.ofFn fun l : Fin (L + 2) ↦ dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G
        l.rev (P.1 l.rev) (P.2 l.rev) (P.1 (finRotate (L + 2) l.rev))).prod =
      ∑ I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
        ∏ l, dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l (P.1 l) (P.2 l)
          (P.1 (finRotate (L + 2) l)) (I l) (I (finRotate (L + 2) l)) := by
  let S : Fin (L + 2) → Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ := fun l ↦
    (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l (P.1 l) (P.2 l)
      (P.1 (finRotate (L + 2) l)))ᵀ
  have hS : (List.ofFn fun l : Fin (L + 2) ↦ dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G
      l.rev (P.1 l.rev) (P.2 l.rev) (P.1 (finRotate (L + 2) l.rev))) =
      List.ofFn fun l ↦ (S l.rev)ᵀ := by
    simp only [S, Matrix.transpose_transpose]
  have hT : (List.ofFn fun l : Fin (L + 2) ↦ (S l.rev)ᵀ).prod = (List.ofFn S).prodᵀ := by
    rw [Matrix.transpose_list_prod, List.map_ofFn, List.reverse_ofFn]
    rfl
  rw [hS, hT, trace_transpose]
  simp only [S, dualKernel, Matrix.transpose_transpose]
  rw [Matrix.trace_list_ofFn_prod_sigmaBlock (fun i ↦ q i.castSucc)]
  simp only [Matrix.of_apply]

/-- **The entries of the dual slab integrands are measurable** for measurable insertions. -/
theorem measurable_dualEntry (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    (l : Fin (L + 2)) (I : Finset (chainMode h m Sp (ofs (q l.castSucc)) ×ₗ Fin 2))
    (I' : Finset (chainMode h m Sp (ofs (q (finRotate (L + 2) l).castSucc)) ×ₗ Fin 2)) :
    Measurable fun x : (DualMirrorVar p hfin ofs (q l.castSucc) ×
        InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ))) ×
        DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc) ↦
      dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l x.1.1 x.1.2 x.2 I I' := by
  have hD : Measurable fun x : (DualMirrorVar p hfin ofs (q l.castSucc) ×
      InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
        (chainHeight (h := h) s l + ofs (q l.succ))) ×
      DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc) ↦
        dualSlab p hfin ofs l x.1.1 x.1.2 x.2 :=
    (measurable_slabAssemble _ _ _ _).comp (f := fun x : (DualMirrorVar p hfin ofs (q l.castSucc) ×
      InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
        (chainHeight (h := h) s l + ofs (q l.succ))) ×
      DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc) ↦ ((x.1.1.1, x.1.2), x.2.1))
      (by fun_prop)
  have hW := (measurable_slabWeight (r := r) θ (s l.succ - s l.castSucc)
    (ofs (q (finRotate (L + 2) l).castSucc))).comp hD
  have hF := (measurable_chainSymFock_apply (m := m) p π hfin r ofs γ w ρ M τ 0 α β hq hgap l
    (G := G l) (hGm l) ⟨_, I⟩ ⟨_, I'⟩).comp hD
  have hU := (measurable_upperGram (e := fun i ↦ p (Pi.single i 1)) (hfin := hfin) r
    (fockCharge h m p hfin I)).comp (hD.prodMk measurable_fst.fst.snd)
  have hL := (measurable_lowerGram (e := fun i ↦ p (Pi.single i 1)) (hfin := hfin) r
    (s l.succ - s l.castSucc)
    (ofs (q (finRotate (L + 2) l).castSucc)) (fockCharge h m p hfin I')).comp
      (hD.prodMk measurable_snd.snd)
  have h := (((Complex.measurable_ofReal.comp hW).mul hF).mul hU).mul
    (Complex.continuous_conj.measurable.comp hL)
  exact h

/-- **The weighted slab transfer matrices with the insertions are dominated by the slab Gaussian**
of half-width `0`, when the coefficients of the insertions are, `|(G_l)_S| w_θ ≤ C_G e^{-κ ∑ F²}`
(cf. [LP1] `eq:slab-integrand-growth` after the photon weight):
`|w_θ(D) (β 𝔑[D; G_l(D)] α)_{I I'}| ≤ C e^{-κ ∑ F²}`, `C = C_F 2^{|I|} C_G` with `C_F` the bound
of the transfer matrices in the `ℓ¹` norm of the insertion (`exists_norm_chainSymFock_le`). -/
theorem exists_norm_slabWeight_mul_chainSymFock_le [Finite O] (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) {κ CG : ℝ} (hCG : 0 ≤ CG) (l : Fin (L + 2))
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) :
    ∃ C, 0 ≤ C ∧ ∀ (D : ChainSlabVar p ofs hfin 0 s q l) I I',
      ‖((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D : ℝ) : ℂ) *
        chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap l D (G l D) I I'‖ ≤
      C * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
        (ofs (q (finRotate (L + 2) l).castSucc)) D := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_norm_chainSymFock_le (m := m) p π hfin r ofs γ w ρ M τ 0 α β hq
      hgap l
  refine ⟨CF * (Fintype.card (Finset (chainBlockSite h m Sp (ofs (q l.castSucc))
    (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)) * CG), by positivity, fun D I I' ↦ ?_⟩
  have hw := slabWeight_nonneg (r := r) θ (v := s l.succ - s l.castSucc)
    (o' := ofs (q (finRotate (L + 2) l).castSucc)) D
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  calc slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D *
        ‖chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap l D (G l D) I I'‖
      ≤ slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D *
        (CF * weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G l D)) :=
        mul_le_mul_of_nonneg_left (hCF D _ I I') hw
    _ = CF * (weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G l D) *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) := by ring
    _ ≤ CF * (Fintype.card (Finset (chainBlockSite h m Sp (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)) *
        (CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)) :=
        mul_le_mul_of_nonneg_left (weightedCoeffNorm_mul_le_card_mul _ (hG D)) hCF0
    _ = _ := by ring

open scoped ENNReal in
/-- **The entries of the dual slab integrands are dominated** by the slab Gaussian of half-width
`0` times the envelopes of the Gram vectors of the two levels, when the coefficients of the
insertions are dominated by the slab Gaussian, `|(G_l)_S| w_θ ≤ C_G e^{-κ ∑ F²}`. -/
theorem exists_enorm_dualEntry_le [Finite O] (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) {κ CG : ℝ} (hCG : 0 ≤ CG)
    (l : Fin (L + 2))
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ y ξ' I I',
      ‖dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l ξ y ξ' I I'‖ₑ ≤
        C * ENNReal.ofReal (slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ
            (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
            (dualSlab p hfin ofs l ξ y ξ')) *
          upperEnvelope (fun i ↦ p (Pi.single i 1)) hfin r (dualSlab p hfin ofs l ξ y ξ') ξ.2 *
          lowerEnvelope (fun i ↦ p (Pi.single i 1)) hfin r (s l.succ - s l.castSucc)
            (ofs (q (finRotate (L + 2) l).castSucc)) (dualSlab p hfin ofs l ξ y ξ') ξ'.2 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_slabWeight_mul_chainSymFock_le (m := m) p π hfin r ofs γ w
    ρ M τ α β hq hgap θ G hCG l hG
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun ξ y ξ' I I' ↦ ?_⟩
  set D := dualSlab p hfin ofs l ξ y ξ'
  have hreal := hC D ⟨_, I⟩ ⟨_, I'⟩
  rw [dualEntry, enorm_mul, enorm_mul]
  have hconj : ‖(starRingEnd ℂ) (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
      (fockCharge h m p hfin I') D ξ'.2)‖ₑ = ‖lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
        (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
        (fockCharge h m p hfin I') D ξ'.2‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  rw [hconj]
  refine mul_le_mul (mul_le_mul ?_ (enorm_upperGram_le _ _ _ _) zero_le zero_le)
    (enorm_lowerGram_le _ _ _ _ _ _) zero_le zero_le
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hreal

open scoped ENNReal in
/-- **The dual slab kernels are Hilbert–Schmidt** ([LP1] `eq:slab-kernel-bound` on the dual mirror
spaces): when the insertions are dominated by the slab Gaussian of half-width `0` with exponent
`κ > 0`, the absolute kernel of the dual slab integrand is square integrable on the dual mirror
spaces of its two levels with the modes. The entries are dominated by the slab Gaussian times the
envelopes of the Gram vectors (`exists_enorm_dualEntry_le`); the interior integrates the Gaussian
to the two collar Gaussians (`lintegral_slabGauss_slabAssemble_le`) and the Gram variables
integrate the squares of the envelopes (`lintegral_upperEnvelope_sq_le`,
`lintegral_lowerEnvelope_sq_le`). -/
theorem lintegral_dualKernel_sq_ne_top [Finite O] (hr : 0 < r)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) {κ CG : ℝ} (hκ : 0 < κ)
    (hCG : 0 ≤ CG) (l : Fin (L + 2))
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    ∫⁻ x, (∫⁻ y, ‖dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l x.2.1 y x.1.1 x.1.2
        x.2.2‖ₑ ∂(interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
          (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)))) ^ 2
      ∂(((dualMirrorMeasure p hfin r ofs (q (finRotate (L + 2) l).castSucc)).prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))).prod
        ((dualMirrorMeasure p hfin r ofs (q l.castSucc)).prod Measure.count)) ≠ ⊤ := by
  classical
  obtain ⟨C, hC, hCb⟩ := exists_enorm_dualEntry_le (m := m) p π hfin r ofs γ w ρ M τ α β hq hgap θ G
    hCG l hG
  have hHv : chainHeight (h := h) s l + ofs (q l.succ) =
      h (s l.succ - s l.castSucc) + ofs (q (finRotate (L + 2) l).castSucc) :=
    chainHeight_add_eq ofs hq l
  have hH : ofs (q l.castSucc) + 0 + 0 <
      h (s l.succ - s l.castSucc) + ofs (q (finRotate (L + 2) l).castSucc) := by
    have := lt_chainHeight_add_of_gap ofs hgap l
    rw [chainHeight_add_eq ofs hq l] at this
    omega
  exact lintegral_dualSlabKernel_sq_ne_top hr hκ hHv hH hC fun ξ y ξ' I' I ↦ by
    simp only [dualKernel, Matrix.transpose_apply, Matrix.sigmaBlock, Matrix.of_apply]
    split_ifs
    · exact hCb ξ y ξ' _ _
    · simp

/-- **The slab `l` of half-width `0` assembled from the variables of the blocks at the levels**
(`CubicalCochain.torusCutPairSplit`): the cells of its two levels and of its interior. -/
noncomputable abbrev blockSlab (l : Fin (L + 2))
    (z : ((j : Fin (L + 2)) → CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q j.castSucc))) ×
      ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ)))) :
    ChainSlabVar p ofs hfin 0 s q l :=
  slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.succ - s l.castSucc) (ofs (q l.castSucc))
    (ofs (q (finRotate (L + 2) l).castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ))
    (z.1 l) (z.2 l) (z.1 (finRotate (L + 2) l))

variable (h m) in
/-- **The factor of the slab `l` along the Fock states `I` of the levels**: the slab weight with
the split `θ`, times the entry `(I_l, I_{l+1})` of the symmetric transfer matrix of the slab of
half-width `0` with the insertion `G_l` (`chainSymFock`). -/
noncomputable def chainSlabFactor (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2))
    (l : Fin (L + 2)) (D : ChainSlabVar p ofs hfin 0 s q l) : ℂ :=
  ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
      (ofs (q (finRotate (L + 2) l).castSucc)) D : ℝ) : ℂ) *
    chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap l D (G l D) ⟨_, I l⟩
      ⟨_, I (finRotate (L + 2) l)⟩

variable (h m) in
/-- **The integrand along the Fock states `I` of the levels, on the variables of the blocks**
([LP1] `eq:slab-dual-measure` before integrating the cut cells): the slab factors and the weights
of the cells cut by the levels with the charges of the states (`levelWeight`). -/
noncomputable def cutPathIntegrand (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2))
    (z : (((j : Fin (L + 2)) → CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q j.castSucc))) ×
      ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ)))) ×
      ((j : Fin (L + 2)) → CutCellVar (fun i ↦ p (Pi.single i 1)) hfin ℝ ℤ 1
        (ofs (q j.castSucc)))) : ℂ :=
  (∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l (blockSlab p hfin ofs l
    z.1)) *
    ∏ j, levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
      (fockCharge h m p hfin (I j)) (blockSlab p hfin ofs j z.1)
      (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) z.1) (z.2 j)

section Torus

variable [DecidableEq T] [Fintype T] [Finite O] [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]

/-- **The integrand of the chamber functional along the chain, on the variables of the blocks at
the levels**, for Grassmann insertions `G_l` of the open slabs of any parity:
`ofReal_mul_berezin_eq_sum_levelWeight` with the slabs and the cut cells read from
`CubicalCochain.torusCutPairSplit`, the crossing weights of every level split as `α β` between
its two slabs (`chainSymFock`, `prod_chainFock_apply_eq_prod_chainSymFock_apply`). -/
theorem ofReal_mul_berezin_eq_sum_cutPathIntegrand (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1)
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (hαβ : ∀ l : Fin (L + 2), slabCross h m p γ w ρ M (readLinkField π (s l.castSucc) τ)
      (s l.succ - s l.castSucc) (o' := ofs (q (finRotate (L + 2) l).castSucc)) =
        α (q (finRotate (L + 2) l).castSucc) * β (q (finRotate (L + 2) l).castSucc))
    (hP : 0 < h (s (Fin.last (L + 2)) - s 0))
    (hgap3 : ∀ l : Fin (L + 2),
      ofs (q l.castSucc) + 3 ≤ h (s l.succ - s l.castSucc) + ofs (q l.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
    ((Real.exp (-(∑ σ, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x σ ^ 2) / 2) *
        (if coboundary (fun i ↦ (π.comp p) (Pi.single i 1)) (1 + 1) x.2 = 0 then 1 else 0) :
          ℝ) : ℂ) *
      berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M
          (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) *
          (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
              (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x))).prod) =
    ∑ I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
      cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I
        (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) ℝ ℤ 1 hsurj
          hker hπ hP hδe (congrArg ofs hq) hgap3 x) := by
  have hread (l : Fin (L + 2)) : chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x =
      blockSlab p hfin ofs l (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s
        (fun j ↦ ofs (q j)) ℝ ℤ 1 hsurj hker hπ hP hδe (congrArg ofs hq) hgap3 x).1 :=
    readSlab_zero_eq_slabAssemble (π := π) (e := fun i ↦ p (Pi.single i 1)) (hfin := hfin)
      (s := s) (o := fun j ↦ ofs (q j)) (M₁ := ℝ) (M₂ := ℤ) (k := 1) hsurj hker hπ hP hδe
      (congrArg ofs hq) hgap3 x l
  have hcut (j : Fin (L + 2)) :
      (cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.1,
        cutRead π (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (s j.castSucc) x.2) =
      (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) ℝ ℤ 1 hsurj
        hker hπ hP hδe (congrArg ofs hq) hgap3 x).2 j :=
    (torusCutPairSplit_snd (π := π) (e := fun i ↦ p (Pi.single i 1)) (hfin := hfin) (s := s)
      (o := fun j ↦ ofs (q j)) (M₁ := ℝ) (M₂ := ℤ) (k := 1) hsurj hker hπ hP hδe
      (congrArg ofs hq) hgap3 x j).symm
  have hsym (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
      ∏ l, ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc))
            (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x) : ℝ) : ℂ) *
        chainFock h m p π hfin 0 r γ w ρ M τ hq hgap l
          (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)) ⟨_, I l⟩
              ⟨_, I (finRotate (L + 2) l)⟩ =
      ∏ l, ((slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc))
            (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x) : ℝ) : ℂ) *
        chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap l
          (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x)) ⟨_, I l⟩
              ⟨_, I (finRotate (L + 2) l)⟩ := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_chainFock_apply_eq_prod_chainSymFock_apply p π hfin r ofs γ w ρ M τ α β hq hgap _
        (fun l ↦ (slabCross_slabLinkField_zero p hfin r γ w ρ M hm hh _
          (chainHeight_add_eq ofs hq l) (lt_chainHeight_add_of_gap ofs hgap l).le _).trans
            (hαβ l))]
  rw [ofReal_mul_berezin_eq_sum_levelWeight p π hfin r ofs γ w ρ M τ hm hh hδe hsurj hker hπ hq
    hgap θ G x]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hsym I]
  simp only [hread, hcut]
  rfl

end Torus

variable (h m) in
/-- **The integrand along the Fock states `I` of the levels, on the variables of the blocks and the
Gram variables of the levels** ([LP1] `eq:slab-dual-measure`): the slab factors and, at each level,
the Gram pairing of its two slabs with the charge of its state (`integral_levelWeight`). -/
noncomputable def gramPathIntegrand (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2))
    (z : (((j : Fin (L + 2)) → CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q j.castSucc))) ×
      ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ)))) ×
      ((j : Fin (L + 2)) → GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1)) :
    ℂ :=
  (∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l (blockSlab p hfin ofs l
    z.1)) *
    ∏ j, upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin (I j))
        (blockSlab p hfin ofs j z.1) (z.2 j) *
      conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
        (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
        (ofs (q j.castSucc)) (fockCharge h m p hfin (I j))
        (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) z.1) (z.2 j))

omit [DecidableEq O] [DecidableEq X] in
/-- The slab of the blocks is measurable in the variables of the blocks. -/
theorem measurable_blockSlab (l : Fin (L + 2)) :
    Measurable fun z : ((j : Fin (L + 2)) → CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q j.castSucc))) ×
      ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ))) ↦
        blockSlab p hfin ofs l z :=
  (measurable_slabAssemble _ _ _ _).comp (f := fun z : ((j : Fin (L + 2)) →
      CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q j.castSucc))) ×
    ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ))) ↦
        ((z.1 l, z.2 l), z.1 (finRotate (L + 2) l))) (by fun_prop)

/-- The slab factors are measurable in the slab variables, for measurable insertions. -/
theorem measurable_chainSlabFactor (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2))
    (l : Fin (L + 2)) :
    Measurable (chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l) :=
  (Complex.measurable_ofReal.comp (measurable_slabWeight θ _ _)).mul
    (measurable_chainSymFock_apply (m := m) p π hfin r ofs γ w ρ M τ 0 α β hq hgap l
      (G := G l) (hGm l) _ _)

open scoped ENNReal in
/-- **The slab factors are dominated by the slab Gaussian** of half-width `0`. -/
theorem exists_enorm_chainSlabFactor_le [Finite O] (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) {κ CG : ℝ} (hCG : 0 ≤ CG)
    (l : Fin (L + 2))
    (hG : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ I D, ‖chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l
      D‖ₑ ≤
      C * ENNReal.ofReal (slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ
        (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_slabWeight_mul_chainSymFock_le (m := m) p π hfin r ofs γ w
    ρ M τ α β hq hgap θ G hCG l hG
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun I D ↦ ?_⟩
  rw [chainSlabFactor, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (hC D _ _)

/-- `‖∏ᵢ fᵢ‖ = ∏ᵢ ‖fᵢ‖` in `ℝ≥0∞`. -/
theorem enorm_prod_complex {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ t, f i‖ₑ = ∏ i ∈ t, ‖f i‖ₑ := by
  rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [ofReal_norm]

omit [DecidableEq O] [DecidableEq X] in
variable (s q) in
/-- **The variables of the blocks at the levels of the chain** (`CubicalCochain.torusCutPairSplit`):
of the cells in the levels and of the slab interiors, of half-width `0`. -/
abbrev ChainBlockVar : Type _ :=
  ((j : Fin (L + 2)) → CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q j.castSucc))) ×
    ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ)))

/-- The product of the slab factors along the Fock states `I` of the levels is measurable in the
variables of the blocks, for measurable insertions. -/
theorem measurable_prod_chainSlabFactor (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
    Measurable fun wz : ChainBlockVar p hfin s ofs q ↦
      ∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l
        (blockSlab p hfin ofs l wz) :=
  Finset.measurable_prod _ fun l _ ↦
    (measurable_chainSlabFactor p π hfin r ofs γ w ρ M τ α β hq hgap θ hGm I l).comp
      (measurable_blockSlab p hfin ofs l)

open scoped ENNReal in
/-- **The products of the slab factors along the chain are dominated by an integrable function of
the variables of the blocks**, uniformly in the Fock states of the levels: the product of the slab
Gaussians of half-width `0` (`lintegral_prod_slabGauss_ne_top`). -/
theorem exists_enorm_prod_chainSlabFactor_le [Finite O] (hr : 0 < r)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)) {κ CG : ℝ} (hκ : 0 < κ)
    (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D) :
    ∃ b : ChainBlockVar p hfin s ofs q → ℝ≥0∞,
      (∀ I wz, ‖∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l
        (blockSlab p hfin ofs l wz)‖ₑ ≤ b wz) ∧
      ∫⁻ wz, b wz ∂((Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1))
          hfin 0 1 (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc))).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (h (s l.succ - s l.castSucc) + ofs (q l.succ)))) ≠ ⊤ := by
  choose CS hCS hCSb using fun l ↦ exists_enorm_chainSlabFactor_le (m := m) p π hfin r ofs γ w ρ M
    τ α β hq hgap θ G hCG l (hG l)
  have hH (l : Fin (L + 2)) : ofs (q l.castSucc) + 0 + 0 <
      h (s l.succ - s l.castSucc) + ofs (q l.succ) := by
    have := hgap l
    rw [map_sub]
    omega
  refine ⟨fun wz ↦ ∏ l, CS l * ENNReal.ofReal (slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ
    (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
    (blockSlab p hfin ofs l wz)), fun I wz ↦ ?_, ?_⟩
  · rw [enorm_prod_complex]
    exact Finset.prod_le_prod fun l _ ↦ hCSb l I _
  · simp_rw [Finset.prod_mul_distrib]
    rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun l _ ↦ hCS l)]
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun l _ ↦ hCS l)
      (lintegral_prod_slabGauss_ne_top hr hκ 0 le_rfl s (fun j ↦ ofs (q j)) (congrArg ofs hq) hH)

/-- The integrand along the Fock states `I` of the levels is measurable on the blocks and the cut
variables, for insertions with measurable coefficients. -/
theorem measurable_cutPathIntegrand (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
    Measurable (cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I) := by
  unfold cutPathIntegrand
  refine ((measurable_prod_chainSlabFactor p π hfin r ofs γ w ρ M τ α β hq hgap θ hGm I).comp
    measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦ ?_)
  exact (measurable_levelWeight (s := s) (o := fun j ↦ ofs (q j)) r j _).comp
    (f := fun x : ChainBlockVar p hfin s ofs q × ((j : Fin (L + 2)) →
      CutCellVar (fun i ↦ p (Pi.single i 1)) hfin ℝ ℤ 1 (ofs (q j.castSucc))) ↦
        ((blockSlab p hfin ofs j x.1,
          blockSlab p hfin ofs ((finRotate (L + 2)).symm j) x.1), x.2 j))
    (Measurable.prodMk (Measurable.prodMk ((measurable_blockSlab p hfin ofs j).comp
      measurable_fst) ((measurable_blockSlab p hfin ofs _).comp measurable_fst))
      ((measurable_pi_apply j).comp measurable_snd))

open scoped ENNReal in
/-- **The integrand along the Fock states `I` of the levels is integrable** on the blocks and the
cut variables: the slab factors are dominated by an integrable function
(`exists_enorm_prod_chainSlabFactor_le`) and the weights of the cut cells integrate to constants
(`lintegral_enorm_levelWeight_le`). -/
theorem integrable_cutPathIntegrand [Finite O] (hr : 0 < r) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
    Integrable (cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I)
      (((Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc))).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (h (s l.succ - s l.castSucc) + ofs (q l.succ)))).prod
        (Measure.pi fun j : Fin (L + 2) ↦ cutMeasure (fun i ↦ p (Pi.single i 1)) hfin 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc)))) := by
  classical
  obtain ⟨b, hBle, hb⟩ := exists_enorm_prod_chainSlabFactor_le (m := m) p π hfin r ofs γ w ρ M τ α β
    hr hq hgap θ G hκ hCG hG
  have hKb (j : Fin (L + 2)) (wz : ChainBlockVar p hfin s ofs q) :
      ∫⁻ c, ‖levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
        (fockCharge h m p hfin (I j)) (blockSlab p hfin ofs j wz)
        (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz) c‖ₑ
        ∂(cutMeasure (fun i ↦ p (Pi.single i 1)) hfin 1 (boxReal r 0)
          (Measure.count : Measure ℤ) (ofs (q j.castSucc))) ≤
      ENNReal.ofReal (2 + √(2 * Real.pi) / r) ^ Fintype.card (cutCells
        (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) (1 + 1)) * ENNReal.ofReal r ^
          Fintype.card (cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1) :=
    lintegral_enorm_levelWeight_le (s := s) (o := fun j ↦ ofs (q j)) hr j _ _ _
  have hKm (j : Fin (L + 2)) (wz : ChainBlockVar p hfin s ofs q) : Measurable fun c ↦
      levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
        (fockCharge h m p hfin (I j)) (blockSlab p hfin ofs j wz)
        (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz) c :=
    (measurable_levelWeight (s := s) (o := fun j ↦ ofs (q j)) r j _).comp
      (f := fun c ↦ ((blockSlab p hfin ofs j wz,
        blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz), c)) (by fun_prop)
  have hm : Measurable fun x : ChainBlockVar p hfin s ofs q × ((j : Fin (L + 2)) →
      CutCellVar (fun i ↦ p (Pi.single i 1)) hfin ℝ ℤ 1 (ofs (q j.castSucc))) ↦
      (∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l
        (blockSlab p hfin ofs l x.1)) *
        ∏ j, levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
          (fockCharge h m p hfin (I j)) (blockSlab p hfin ofs j x.1)
          (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) x.1) (x.2 j) :=
    measurable_cutPathIntegrand p π hfin r ofs γ w ρ M τ α β hq hgap θ hGm I
  have := integrable_mul_prod_pi_of_le hm hKm (hBle I) hb (fun j ↦ ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hKb
  exact this

open scoped ENNReal in
/-- **The integrand along the Fock states `I` of the levels is integrable** on the blocks and the
Gram variables: the slab factors are dominated by an integrable function
(`exists_enorm_prod_chainSlabFactor_le`) and the Gram pairings of the levels integrate to constants
(`lintegral_enorm_gramPair_le`). -/
theorem integrable_gramPathIntegrand [Finite O] (hr : 0 < r) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
    Integrable (gramPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I)
      (((Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc))).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (h (s l.succ - s l.castSucc) + ofs (q l.succ)))).prod
        (Measure.pi fun j : Fin (L + 2) ↦
          gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1)) := by
  classical
  obtain ⟨b, hBle, hb⟩ := exists_enorm_prod_chainSlabFactor_le (m := m) p π hfin r ofs γ w ρ M τ α β
    hr hq hgap θ G hκ hCG hG
  have hGb (j : Fin (L + 2)) (wz : ChainBlockVar p hfin s ofs q) :=
    lintegral_enorm_gramPair_le hr (fockCharge h m p hfin (I j)) (fockCharge h m p hfin (I j))
      (blockSlab p hfin ofs j wz)
      (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
      (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz)
  have hUg (j : Fin (L + 2)) := measurable_upperGram (e := fun i ↦ p (Pi.single i 1))
    (hfin := hfin) (k := 1) (a := ofs (q j.castSucc))
    (H := h (s j.succ - s j.castSucc) + ofs (q j.succ)) r (fockCharge h m p hfin (I j))
  have hLg (j : Fin (L + 2)) := measurable_lowerGram (e := fun i ↦ p (Pi.single i 1))
    (hfin := hfin) (k := 1) (o' := ofs (q ((finRotate (L + 2)).symm j).castSucc))
    (H := h (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc) +
      ofs (q ((finRotate (L + 2)).symm j).succ)) r
    (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
    (ofs (q j.castSucc)) (fockCharge h m p hfin (I j))
  have hGp (j : Fin (L + 2)) (wz : ChainBlockVar p hfin s ofs q) : Measurable fun η ↦
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin (I j))
          (blockSlab p hfin ofs j wz) η *
        conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
          (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
          (ofs (q j.castSucc)) (fockCharge h m p hfin (I j))
          (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz) η) :=
    ((hUg j).comp (f := fun η ↦ (blockSlab p hfin ofs j wz, η)) (by fun_prop)).mul
      (Complex.continuous_conj.measurable.comp ((hLg j).comp
        (f := fun η ↦ (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz, η))
        (by fun_prop)))
  have hm : Measurable fun x : ChainBlockVar p hfin s ofs q ×
      ((j : Fin (L + 2)) → GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1) ↦
      (∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l
        (blockSlab p hfin ofs l x.1)) *
        ∏ j, upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin (I j))
            (blockSlab p hfin ofs j x.1) (x.2 j) *
          conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
            (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
            (ofs (q j.castSucc)) (fockCharge h m p hfin (I j))
            (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) x.1) (x.2 j)) := by
    refine ((measurable_prod_chainSlabFactor p π hfin r ofs γ w ρ M τ α β hq hgap θ hGm I).comp
      measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦ ?_)
    refine Measurable.mul ?_ (Complex.continuous_conj.measurable.comp ?_)
    · exact (hUg j).comp (f := fun x : ChainBlockVar p hfin s ofs q ×
        ((j : Fin (L + 2)) → GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1) ↦
          (blockSlab p hfin ofs j x.1, x.2 j))
        (Measurable.prodMk ((measurable_blockSlab p hfin ofs j).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_snd))
    · exact (hLg j).comp (f := fun x : ChainBlockVar p hfin s ofs q ×
        ((j : Fin (L + 2)) → GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1) ↦
          (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) x.1, x.2 j))
        (Measurable.prodMk ((measurable_blockSlab p hfin ofs _).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_snd))
  have := integrable_mul_prod_pi_of_le hm hGp (hBle I) hb
    (fun j ↦ gramPairBound_ne_top _ _ _) hGb
  exact this

/-- **Integrating out the cells cut by the levels** ([LP1] `eq:slab-photon-gluing` at every level):
along the Fock states `I` of the levels, the integral of the slab factors and the weights of the cut
cells over the blocks and the cut variables is the integral of the slab factors and the Gram
pairings of the levels over the blocks and the Gram variables (`integral_levelWeight`,
`MeasureTheory.integral_mul_prod_pi_eq_of_integral_eq`), both integrands being integrable
(`integrable_cutPathIntegrand`, `integrable_gramPathIntegrand`). -/
theorem integral_cutPathIntegrand_eq [Finite O] (hr : 0 < r)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2)) :
    ∫ z, cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I z
      ∂(((Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc))).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (h (s l.succ - s l.castSucc) + ofs (q l.succ)))).prod
        (Measure.pi fun j : Fin (L + 2) ↦ cutMeasure (fun i ↦ p (Pi.single i 1)) hfin 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc)))) =
    ∫ z, gramPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I z
      ∂(((Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc))).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (h (s l.succ - s l.castSucc) + ofs (q l.succ)))).prod
        (Measure.pi fun j : Fin (L + 2) ↦
          gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1)) := by
  refine integral_mul_prod_pi_eq_of_integral_eq
    (fun wz : ChainBlockVar p hfin s ofs q ↦
      ∏ l, chainSlabFactor h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I l (blockSlab p hfin ofs l
          wz))
    (fun j wz c ↦ levelWeight (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) r j
      (fockCharge h m p hfin (I j)) (blockSlab p hfin ofs j wz)
      (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz) c)
    (fun j wz η ↦ upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin (I j))
        (blockSlab p hfin ofs j wz) η *
      conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
        (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
        (ofs (q j.castSucc)) (fockCharge h m p hfin (I j))
        (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) wz) η))
    (integrable_cutPathIntegrand p π hfin r ofs γ w ρ M τ α β hr hq hgap θ hGm hκ hCG hG I)
    (integrable_gramPathIntegrand p π hfin r ofs γ w ρ M τ α β hr hq hgap θ hGm hκ hCG hG I)
    fun wz j ↦ integral_levelWeight (s := s) (o := fun j ↦ ofs (q j)) hr hδe j _ _ _

/-- **The products of the entries of the dual slab integrands along the Fock states `I` of the
levels are the integrands on the blocks and the Gram variables**: the conjugate Gram vector of the
slab `l` at its upper level is the conjugate factor of the Gram pairing of the level `l + 1`. -/
theorem prod_dualEntry_eq_gramPathIntegrand (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2))
    (z : ChainBlockVar p hfin s ofs q ×
      ((j : Fin (L + 2)) → GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1)) :
    ∏ l, dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l (z.1.1 l, z.2 l) (z.1.2 l)
        (z.1.1 (finRotate (L + 2) l), z.2 (finRotate (L + 2) l)) (I l)
        (I (finRotate (L + 2) l)) =
      gramPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I z := by
  have hlow : ∏ j, conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
        (s ((finRotate (L + 2)).symm j).succ - s ((finRotate (L + 2)).symm j).castSucc)
        (ofs (q j.castSucc)) (fockCharge h m p hfin (I j))
        (blockSlab p hfin ofs ((finRotate (L + 2)).symm j) z.1) (z.2 j)) =
      ∏ l, conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s l.succ - s l.castSucc)
        (ofs (q (finRotate (L + 2) l).castSucc)) (fockCharge h m p hfin (I (finRotate (L + 2) l)))
        (blockSlab p hfin ofs l z.1) (z.2 (finRotate (L + 2) l))) := by
    rw [← Equiv.prod_comp (finRotate (L + 2))]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have key : ∀ k, k = l → conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
        (s k.succ - s k.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
        (fockCharge h m p hfin (I (finRotate (L + 2) l))) (blockSlab p hfin ofs k z.1)
        (z.2 (finRotate (L + 2) l))) = conj (lowerGram (fun i ↦ p (Pi.single i 1)) hfin r
        (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc))
        (fockCharge h m p hfin (I (finRotate (L + 2) l))) (blockSlab p hfin ofs l z.1)
        (z.2 (finRotate (L + 2) l))) := by
      rintro k rfl
      rfl
    exact key _ (Equiv.symm_apply_apply _ _)
  simp only [gramPathIntegrand, Finset.prod_mul_distrib, hlow]
  simp only [dualEntry, chainSlabFactor, Finset.prod_mul_distrib]
  ring

/-- **The entries of the dual slab integrands are measurable** on the dual mirror spaces of the two
levels and the interior, for measurable insertions. -/
theorem measurable_dualKernel_apply (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    (l : Fin (L + 2)) (I I' : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) :
    Measurable fun x : (DualMirrorVar p hfin ofs (q l.castSucc) ×
        InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ))) ×
        DualMirrorVar p hfin ofs (q (finRotate (L + 2) l).castSucc) ↦
      dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l x.1.1 x.1.2 x.2 I I' := by
  obtain ⟨b, J⟩ := I
  obtain ⟨a, J'⟩ := I'
  by_cases ha : a = q l.castSucc
  · by_cases hb : b = q (finRotate (L + 2) l).castSucc
    · subst ha hb
      simp only [dualKernel, Matrix.transpose_apply, Matrix.sigmaBlock_apply_mk, Matrix.of_apply]
      exact measurable_dualEntry p π hfin r ofs γ w ρ M τ α β hq hgap θ hGm l J' J
    · simp only [dualKernel, Matrix.transpose_apply, Matrix.sigmaBlock, Matrix.of_apply, hb,
        and_false, dite_false]
      exact measurable_const
  · simp only [dualKernel, Matrix.transpose_apply, Matrix.sigmaBlock, Matrix.of_apply, ha,
      false_and, dite_false]
    exact measurable_const

omit [DecidableEq O] [DecidableEq X] in
/-- **The dual mirror variables are the cells in the levels regrouped with the Gram variables**:
the integral over the dual mirror variables of the levels and the slab interiors is the integral
over the blocks and the Gram variables, `(wⱼ, ηⱼ)ⱼ` the dual mirror variable of the level `j`. -/
theorem integral_dualMirror_eq_integral_block {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (F : ((j : Fin (L + 2)) → DualMirrorVar p hfin ofs (q j.castSucc)) ×
      ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ))) → E) :
    ∫ P, F P ∂((Measure.pi fun j : Fin (L + 2) ↦ dualMirrorMeasure p hfin r ofs (q j.castSucc)).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ)))) =
      ∫ z, F (fun j ↦ (z.1.1 j, z.2 j), z.1.2)
        ∂(((Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc))).prod
        (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
          (h (s l.succ - s l.castSucc) + ofs (q l.succ)))).prod
        (Measure.pi fun j : Fin (L + 2) ↦
          gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1)) := by
  let E : ChainBlockVar p hfin s ofs q ×
      ((j : Fin (L + 2)) → GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q j.castSucc)) 1) ≃ᵐ
      ((j : Fin (L + 2)) → DualMirrorVar p hfin ofs (q j.castSucc)) ×
        ((l : Fin (L + 2)) → InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1
          (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ))) :=
    ((MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
      MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.piProdEquivProdPi _).symm.prodCongr (MeasurableEquiv.refl _))
  have h1 := measurePreserving_prodAssoc
    (Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
      (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc)))
    (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
      (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
      (h (s l.succ - s l.castSucc) + ofs (q l.succ)))
    (Measure.pi fun j : Fin (L + 2) ↦
      gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1)
  have h2 := (MeasurePreserving.id (Measure.pi fun j : Fin (L + 2) ↦
    collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) (Measure.count : Measure ℤ)
      (ofs (q j.castSucc)))).prod (Measure.measurePreserving_swap
    (μ := Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
      (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
      (h (s l.succ - s l.castSucc) + ofs (q l.succ)))
    (ν := Measure.pi fun j : Fin (L + 2) ↦
      gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1))
  have h3 := (measurePreserving_prodAssoc
    (Measure.pi fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
      (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc)))
    (Measure.pi fun j : Fin (L + 2) ↦
      gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1)
    (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
      (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q l.castSucc))
      (h (s l.succ - s l.castSucc) + ofs (q l.succ)))).symm
  have h4 := (measurePreserving_piProdEquivProdPi _
    (fun j : Fin (L + 2) ↦ collarMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
      (boxReal r 0) (Measure.count : Measure ℤ) (ofs (q j.castSucc)))
    (fun j : Fin (L + 2) ↦
      gramMeasure (fun i ↦ p (Pi.single i 1)) hfin r (ofs (q j.castSucc)) 1)).symm.prod
    (MeasurePreserving.id (Measure.pi fun l : Fin (L + 2) ↦ interiorMeasure
      (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) (Measure.count : Measure ℤ)
      (ofs (q l.castSucc)) (h (s l.succ - s l.castSucc) + ofs (q l.succ))))
  have hE : MeasurePreserving E _ _ :=
    (h4.comp (h3.comp (h2.comp h1))).congr E.measurable (ae_of_all _ fun z ↦ rfl)
  exact (hE.integral_comp' F).symm

end Dual

/-! ### The printed growth of the insertions -/

section Growth

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {k : ℕ} {r : ℝ}

/-- **A slab weight absorbs an insertion growing on the open slab** (the majorant of [LP1]
`eq:slab-integrand-growth` after the photon weight): for `κ ≤ ε` and a split `θ` leaving at least
`κ` on both collars, `e^{(1/2 - ε) ∑_{σ ∈ 𝓑²} F_σ²} w_θ ≤ e^{-κ ∑ F²}` (`slabGauss`), `𝓑²` the
cells of the slab interior. -/
theorem exp_mul_slabWeight_le_slabGauss_of_interior {θ : CubicalCell X ι (k + 1) → ℝ} {κ ε : ℝ}
    (hκε : κ ≤ ε) (hθ : ∀ c, κ ≤ θ c ∧ κ ≤ 1 / 2 - θ c) {v : X} {o' o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    Real.exp ((1 / 2 - ε) * ∑ σ ∈ interiorCells e hfin δ o H (k + 1),
        slabField e hfin δ r D σ ^ 2) * slabWeight e hfin δ r θ v o' D ≤
      slabGauss e hfin δ r κ v o' D := by
  classical
  have hind : (∏ Q ∈ interiorCells e hfin δ o H (k + 2),
      if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) *
      (∏ Q ∈ collarCells e hfin δ o (k + 2), if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) ≤
        1 := by
    rw [Finset.prod_boole, Finset.prod_boole]
    split_ifs <;> norm_num
  have hind0 : 0 ≤ (∏ Q ∈ interiorCells e hfin δ o H (k + 2),
      if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) *
      (∏ Q ∈ collarCells e hfin δ o (k + 2), if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hint : Real.exp ((1 / 2 - ε) * ∑ σ ∈ interiorCells e hfin δ o H (k + 1),
      slabField e hfin δ r D σ ^ 2) * ∏ σ ∈ interiorCells e hfin δ o H (k + 1),
        Real.exp (-slabField e hfin δ r D σ ^ 2 / 2) ≤
      ∏ σ ∈ interiorCells e hfin δ o H (k + 1), Real.exp (-(κ * slabField e hfin δ r D σ ^ 2)) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ _ ↦ ?_
    rw [← Real.exp_add]
    have := mul_le_mul_of_nonneg_right hκε (sq_nonneg (slabField e hfin δ r D σ))
    exact Real.exp_le_exp.2 (by nlinarith)
  have hlow : ∏ c ∈ collarCells e hfin δ o (k + 1),
      Real.exp (-(θ c * slabField e hfin δ r D c ^ 2)) ≤
      ∏ c ∈ collarCells e hfin δ o (k + 1), Real.exp (-(κ * slabField e hfin δ r D c ^ 2)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun c _ ↦ Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right (hθ c).1 (sq_nonneg _)))
  have hup : ∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate v c) ^ 2)) ≤
      ∏ c ∈ collarCells e hfin δ o' (k + 1),
        Real.exp (-(κ * slabField e hfin δ r D (cellTranslate v c) ^ 2)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun c _ ↦ Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right (hθ c).2 (sq_nonneg _)))
  have key := mul_le_mul (mul_le_mul (mul_le_mul hint hlow (Finset.prod_nonneg fun _ _ ↦
    (Real.exp_pos _).le) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) hup
    (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)) hind hind0 (by positivity)
  rw [slabWeight, slabGauss]
  linarith [key]

end Growth

/-! ### The chamber functional as the trace of the dual slab operators -/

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
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The chamber functional is the trace of the product of the slab operators on the dual mirror
spaces** (reduction of [LP1] `eq:slab-trace` to Grassmann observables that factor over the slabs,
on the dual mirror spaces of `eq:slab-dual-measure`; the class `𝓘_Ξ` of `eq:slab-integrand-growth`
is owed in the form `|(G_l)_S| w_θ ≤ C_G e^{-κ ∑ F²}` after the slab weight): for a Grassmann
observable `Φ` with `Φ(A, z) = ∏_l G_l(D_l)`, `D_l` the slab `l` of half-width `0` read on the
torus and `G_l(D_l)` placed on the torus along its sites (`chainProj`, extension by zero),
insertions of any parity ([LP1] `thm:slab-operators` applies to arbitrary parities) with
measurable coefficients, `|(G_l)_S| w_θ ≤ C_G e^{-κ ∑ F²}` (`κ > 0`), levels more than `2` apart,
and in every countable Hilbert basis of `L²(Ξ ⊗ count)`, `Ξ` the dual mirror variables of the
classes (`dualMirrorMeasure`),
`Z_𝕋[Φ] = Tr (𝔖[G_{r-1}] ⋯ 𝔖[G₀])`, `𝔖[G_l]` the transfer operator of the dual slab integrand of
`G_l` (`dualKernel`), the crossing coefficients `c = α β` of every level split between its two
slabs (`hαβ`). The chamber integrand is a sum over the Fock states of the levels
(`ofReal_mul_berezin_eq_sum_cutPathIntegrand`), the cut cells of every level are integrated out
into the Gram pairings of its two slabs (`integral_cutPathIntegrand_eq`), and every hypothesis of
`MeasureTheory.integral_trace_eq_tsum_inner_sigmaKernel` is discharged. Any spins `γ`. -/
theorem chamberFunctional_eq_tsum_inner_dual (hr : 0 < r)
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
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ *
        slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l (A, z)))).prod)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (chainHeight (h := h) s l.rev + ofs (q l.rev.succ)))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q l.rev.castSucc)
          (q (finRotate (L + 2) l.rev).castSucc)
          (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l.rev))).prod (b i)⟫_ℂ := by
  have := Fintype.ofFinite O
  have hgap3 (l : Fin (L + 2)) :
      ofs (q l.castSucc) + 3 ≤ h (s l.succ - s l.castSucc) + ofs (q l.succ) := by
    have := hgap l
    rw [map_sub]
    omega
  have hP : 0 < h (s (Fin.last (L + 2)) - s 0) := by
    have hmono : StrictMono fun j ↦ h (s j) + ofs (q j) :=
      Fin.strictMono_iff_lt_succ.2 fun j ↦ by have := hgap j; omega
    have h1 : h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) + 2 <
        h (s (Fin.last (L + 2))) + ofs (q (Fin.last (L + 2))) := hgap (Fin.last (L + 1))
    have h2 : h (s 0) + ofs (q 0) ≤
        h (s (Fin.last (L + 1)).castSucc) + ofs (q (Fin.last (L + 1)).castSucc) :=
      hmono.monotone (Fin.zero_le _)
    rw [hq] at h1
    rw [map_sub]
    omega
  -- the integrand on the variables, without the closedness indicator
  have hind (x : (CubicalCell T (Fin (n + 1)) 1 → ℝ) × (CubicalCell T (Fin (n + 1)) (1 + 1) → ℤ)) :
      (if coboundary (fun i ↦ (π.comp p) (Pi.single i 1)) (1 + 1) x.2 = 0 then
        ((Real.exp (-(∑ b, torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x b ^ 2) / 2) :
          ℝ) : ℂ) *
        berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M
            (τ * fun b ↦ Circle.exp (2 * Real.pi / r * x.1 b)))) *
            (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
              (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
                (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x))).prod) else 0) =
      ∑ I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
        cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I
          (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) ℝ ℤ 1
            hsurj hker hπ hP hδe (congrArg ofs hq) hgap3 x) := by
    rw [← ofReal_mul_berezin_eq_sum_cutPathIntegrand p π hfin r ofs γ w ρ M τ α β hm hh hδe hsurj
      hker hπ hq hgap hαβ hP hgap3 θ G x]
    split_ifs <;> simp
  -- on the representatives, the chamber integrand is the sum over the Fock states of the levels
  have hrep (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)) :
      ((Real.exp (-(∑ b, fieldStrength _ r 1
        ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) b ^ 2) / 2) : ℝ) : ℂ) *
        berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M (τ * linkField
            ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1)))) *
            Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1)) =
      ∑ I : (j : Fin (L + 2)) → Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
        cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I
          (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) ℝ ℤ 1
            hsurj hker hπ hP hδe (congrArg ofs hq) hgap3 (A, z)) := by
    rw [hΦ, ← hind, ite_eq_left (mem_cocycles_iff.1 z.2), linkField_mk]
    rfl
  have hsplit := measurePreserving_torusCutPairSplit (π := π) (e := fun i ↦ p (Pi.single i 1))
    (hfin := hfin) (s := s) (o := fun j ↦ ofs (q j)) (k := 1) (boxReal r 0)
    (Measure.count : Measure ℤ) hsurj hker hπ hP hδe (congrArg ofs hq) hgap3
  have hmeas : Measurable fun c : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 ↦
      ((Real.exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) : ℝ) : ℂ) *
        berezin (Pi.basisFun ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (chamberDirac (π.comp p) γ w ρ M (τ * linkField c))) *
            Φ c) := by
    refine measurable_from_quotient.2 ?_
    convert (Finset.measurable_sum Finset.univ fun I _ ↦ (measurable_cutPathIntegrand p π hfin r
      ofs γ w ρ M τ α β hq hgap θ hGm I).comp hsplit.measurable).comp
        (measurable_id.prodMap measurable_subtype_coe) using 1
    funext ⟨A, z⟩
    exact hrep A z
  refine Eq.trans ?_ (integral_trace_eq_tsum_inner_sigmaKernel (Z := DualMirrorVar p hfin ofs)
    (dualMirrorMeasure p hfin r ofs) q
    (fun l ↦ interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
      (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)))
    (fun l ↦ dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G l)
    (fun l I I' ↦ measurable_dualKernel_apply p π hfin r ofs γ w ρ M τ α β hq hgap θ hGm l I I')
    (fun l ↦ lintegral_dualKernel_sq_ne_top (m := m) p π hfin r ofs γ w ρ M τ α β hr hq hgap θ G
      hκ hCG l (hG l)) b)
  rw [chamberFunctional_eq_integral]
  refine (integral_configuration_eq hmeas.aestronglyMeasurable (fun x ↦ ∑ I : (j : Fin (L + 2)) →
      Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
      cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I
        (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) ℝ ℤ 1
          hsurj hker hπ hP hδe (congrArg ofs hq) hgap3 x)) hrep).trans ?_
  refine (integral_congr_ae (g := fun x ↦ ∑ I : (j : Fin (L + 2)) →
      Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
      cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I
        (torusCutPairSplit π (fun i ↦ p (Pi.single i 1)) hfin s (fun j ↦ ofs (q j)) ℝ ℤ 1
          hsurj hker hπ hP hδe (congrArg ofs hq) hgap3 x)) (ae_of_all _ fun x ↦ ?_)).trans ?_
  · dsimp only
    split_ifs with hz
    · rfl
    · rw [← hind, ite_eq_right hz]
  refine (hsplit.integral_comp' (fun z ↦ ∑ I : (j : Fin (L + 2)) →
      Finset (chainMode h m Sp (ofs (q j.castSucc)) ×ₗ Fin 2),
      cutPathIntegrand h m p π hfin r ofs γ w ρ M τ α β hq hgap θ G I z)).trans ?_
  rw [integral_finsetSum Finset.univ fun I _ ↦ integrable_cutPathIntegrand (m := m) p π hfin r
      ofs γ w ρ M τ α β hr hq hgap θ hGm hκ hCG hG I,
    Finset.sum_congr rfl fun I _ ↦ integral_cutPathIntegrand_eq (m := m) p π hfin r ofs
      γ w ρ M τ α β hr hδe hq hgap θ hGm hκ hCG hG I,
    ← integral_finsetSum Finset.univ fun I _ ↦ integrable_gramPathIntegrand (m := m) p π hfin r
      ofs γ w ρ M τ α β hr hq hgap θ hGm hκ hCG hG I]
  refine Eq.trans ?_ (integral_dualMirror_eq_integral_block p hfin r ofs _).symm
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  beta_reduce
  rw [trace_dualKernel]
  exact Finset.sum_congr rfl fun I _ ↦ (prod_dualEntry_eq_gramPathIntegrand p π hfin r ofs
    γ w ρ M τ α β hq hgap θ G I z).symm

/-- **The chamber functional is the trace of the product of the slab operators on the dual mirror
spaces, for insertions in the printed class of [LP1] `eq:slab-integrand-growth`** (reduction of
[LP1] `eq:slab-trace` to Grassmann observables that factor over the slabs, on the dual mirror
spaces of `eq:slab-dual-measure`): the coefficients of the insertions (of any parity) obey
`|(G_l)_S(D)| ≤ C_G e^{(1/2 - ε_G) ∑_{σ ∈ 𝓑²} F_σ²}`, `0 < ε_G` (the printed `ε_G ≤ 1/2` is
not needed), `𝓑²` the plaquettes of the open slab; the collars split symmetrically (`θ = 1/4`).
The case `κ = min ε_G (1/4)` of `chamberFunctional_eq_tsum_inner_dual`
(`exp_mul_slabWeight_le_slabGauss_of_interior`). -/
theorem chamberFunctional_eq_tsum_inner_dual_of_growth (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (L + 2)) - s 0))
    (hπ : π (s (Fin.last (L + 2)) - s 0) = 0) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (hαβ : ∀ l : Fin (L + 2), slabCross h m p γ w ρ M (readLinkField π (s l.castSucc) τ)
      (s l.succ - s l.castSucc) (o' := ofs (q (finRotate (L + 2) l).castSucc)) =
        α (q (finRotate (L + 2) l).castSucc) * β (q (finRotate (L + 2) l).castSucc))
    {G : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ)}
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {εG CG : ℝ} (hεG : 0 < εG)
    (hG : ∀ l D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S‖ ≤
        CG * Real.exp ((1 / 2 - εG) * ∑ σ ∈ interiorCells (fun i ↦ p (Pi.single i 1)) hfin 0
          (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) (1 + 1),
            slabField (fun i ↦ p (Pi.single i 1)) hfin 0 r D σ ^ 2))
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (chainProj π s (fun j ↦ ofs (q j)) l)))
            (G l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l (A, z)))).prod)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (chainHeight (h := h) s l.rev + ofs (q l.rev.succ)))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q l.rev.castSucc)
          (q (finRotate (L + 2) l.rev).castSucc)
          (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4) G l.rev))).prod
        (b i)⟫_ℂ := by
  have hCG : 0 ≤ CG :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (hG 0 default ∅))
  refine chamberFunctional_eq_tsum_inner_dual p π hfin r ofs γ w ρ M τ α β hr hm hh hδe hsurj hker
    hπ hq hgap hαβ (fun _ ↦ 1 / 4) hGm (κ := min εG (1 / 4)) (lt_min hεG (by norm_num)) hCG
    (fun l D S ↦ ?_) hΦ b
  refine (mul_le_mul_of_nonneg_right (hG l D S) (slabWeight_nonneg _ D)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_mul_slabWeight_le_slabGauss_of_interior (min_le_left _ _)
    (fun _ ↦ ⟨min_le_right _ _, (min_le_right _ _).trans (by norm_num)⟩) D) hCG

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
  [∀ j, Fintype (chainBlockSite h m (S ⊕ S) (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  (α β : (o : O) → chainMode h m (S ⊕ S) (ofs o) ×ₗ Fin 2 → ℂ)

/-- **The chamber functional is the trace of the product of the slab operators on the dual mirror
spaces** (the case of insertions of the field strength of [LP1] `eq:slab-trace`, on the dual
mirror spaces of `eq:slab-dual-measure`; the instance `γ = diag(σ, -σ)`, `G_l = Y_l` of
`chamberFunctional_eq_tsum_inner_dual`): for an
observable `G` of the field strength that factors over the slabs of half-width `0` of the chain,
`G(F(x)) = ∏_l Y_l(D_l)`, measurable insertions dominated on each slab by a slab Gaussian,
`|Y_l| w_θ ≤ C_Y e^{-κ ∑ F²}` (`κ > 0`), levels more than `2` apart, and in every countable
Hilbert basis of `L²(Ξ ⊗ count)`, `Ξ` the dual mirror variables of the classes
(`dualMirrorMeasure`: the cells in a level and the Gram variables of the cells it cuts),
`Z[G] = Tr (𝔖[G_{r-1}] ⋯ 𝔖[G₀])`, `𝔖[G_l]` the transfer operator of the dual slab integrand of
`G_l` (`dualKernel`) from the piece of the class of its lower level to the piece of the class of
its upper level, the crossing coefficients `c = α β` of every level split between its two slabs
(`hαβ`; at half-width `0` they are those of the background, `slabCross_slabLinkField_zero`). The
cut cells of every level are integrated out into the Gram pairings of its two slabs
(`integral_cutPathIntegrand_eq`). The doubled spins `diag(σ, -σ)` carry `|det 𝒟̄|²`
(`chamberFunctional_algebraMap_fromBlocks`). -/
theorem integral_photonFermionWeight_eq_tsum_inner_dual (hr : 0 < r)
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
    {Y : (l : Fin (L + 2)) → ChainSlabVar p ofs hfin 0 s q l → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (L + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (L + 2) l).castSucc)) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin 0 l x))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (L + 2) ↦ transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (ofs (q l.rev.castSucc)) (chainHeight (h := h) s l.rev + ofs (q l.rev.succ)))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q l.rev.castSucc)
          (q (finRotate (L + 2) l.rev).castSucc)
          (dualKernel h m p π hfin r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ α β hq hgap θ
            (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev))).prod (b i)⟫_ℂ := by
  have hprod (c : Fin (L + 2) → ℂ) : (List.ofFn fun l ↦ algebraMap ℂ (ExteriorAlgebra ℂ
      (((T × SignedPerm (Fin (n + 1))) × (S ⊕ S)) ×ₗ Fin 2 → ℂ)) (c l)).prod =
      algebraMap ℂ _ (∏ l, c l) := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  rw [← chamberFunctional_eq_tsum_inner_dual p π hfin r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
      ρ M τ α β hr hm hh hδe hsurj hker hπ hq hgap hαβ θ
      (G := fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
      (fun l S ↦ measurable_repr_algebraMap (f := fun D ↦ (Y l D : ℂ))
        (Complex.measurable_ofReal.comp (hYm l)) S)
      hκ hCY
      (fun l D S ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) θ D) (hY l D) S)
      (Φ := fun c ↦ algebraMap ℂ _ (G (fieldStrength _ r 1 c) : ℂ)) (fun A z ↦ ?_) b,
    chamberFunctional_algebraMap_fromBlocks (π.comp p) w ρ M τ r hσ, ← integral_complex_ofReal]
  · simp only [Complex.ofReal_mul]
  · simp only [AlgHom.commutes]
    rw [hprod, ← Complex.ofReal_prod, ← hYG]
    rfl

end Bridge

/-! ### A countable Hilbert basis of the dual mirror space -/

section Basis

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ)
  {O : Type*} [Finite O] (ofs : O → ℤ)

/-- **The dual mirror space has a countable Hilbert basis**: `L²(Σ_c Ξ_c ⊗ count)` is separable,
the dual mirror variables being countably generated and the measure `s`-finite; the traces of
`integral_photonFermionWeight_eq_tsum_inner_dual` are taken in such a basis. -/
theorem exists_countable_hilbertBasis_dualMirror (J : Type*) [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] :
    ∃ (w : Set (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure J)))) (_ : Countable w),
      Nonempty (HilbertBasis w ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure J)))) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure J))) :=
    Lp.SecondCountableTopology
  exact exists_countable_hilbertBasis ℂ _

end Basis

end AbelianGauge
