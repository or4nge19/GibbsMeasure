/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminantCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConnectionDomainSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# The even cell copies of the probe are block translates of the first one

QED3.tex 31a47c5 l.17146–17153 (the cell copies `â_c`; the wall map carrying the first cell to the
cell `c` translates the coordinate `μ` through `2 i ℓ_c` if `c_μ = 2i` and reflects it,
`y_μ ↦ (2i + 2) ℓ_c - y_μ`, if `c_μ = 2i + 1`) and prop:interacting-one-cell l.18200–18201
("independent of `c`"), proof l.18350–18352. On the torus of the flow (`n = L p`, cells of side
`p η / 2`, `p` a multiple of the side `s = L L^k M` of the top cubes) the copy of an EVEN cell `2c`
is the lattice translate by `c p` of the first cell's copy, a block symmetry of every level; a
REFLECTED cell is not a block image: a block symmetry with a reflected coordinate sends `0` to
`s - 1 + s a`, the wall reflection sends it to `(i + 1) p`, a multiple of `s`.

* `referenceCellForm_two_mul_eq_translateForm`, `periodizedSource_translateForm_equivCubicalCell`,
  `connectionAct_blockSymm_one_one_apply`, `blockSymm_one_eq_blockSymm_one_one`,
  `cellProbe_two_mul_eq_connectionAct`: the even cell copy as the image of the first cell's copy.
* `sum_accumulatedDeterminant_flow_succ_twoMulCell`: the determinant half of "independent of `c`"
  at the even cells.
* `blockSymm_smul_zero_ne_of_dvd`: the reflected cells are not block images.
* `sum_accumulatedDeterminant_flow_twoMulCell_witness`: the even-cell statement applied at the cells
  `0` and `2 e_0`, both copies nonzero.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section CellTranslate

/-- **The copy in an even cell is a lattice translate of the copy in the first cell** (QED3.tex
31a47c5 l.17149–17153 at even indices): `â_{2c} = τ_{η c p} â_0` for cells of side `p η / 2`. -/
theorem referenceCellForm_two_mul_eq_translateForm (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) :
    referenceCellForm p η v β (fun i ↦ 2 * c i) =
      translateForm (latticePoint η (fun i ↦ ((c i * p : ℕ) : ℤ)))
        (referenceCellForm p η v β 0) := by
  rw [referenceCellForm_two_mul_cell, referenceCellForm_zero, translateForm_translateForm]

/-- **The periodized source of a lattice translate, on one link**: on `(ℤ/n)³` the source of
`τ_{η w} g` on the link `⟨x, ν⟩` is the source of `g` on `⟨x - w, ν⟩`. -/
theorem periodizedSource_translateForm_equivCubicalCell {n : ℕ} (η : ℝ)
    (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (w : ProbeLattice)
    (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)) :
    periodizedSource (fun _ ↦ n) η (translateForm (latticePoint η w) g)
        (LatticeLink.equivCubicalCell l) =
      periodizedSource (fun _ ↦ n) η g
        (LatticeLink.equivCubicalCell ⟨l.site - cubicProjHom (fun _ ↦ n) w, l.dir⟩) := by
  have hinj : Function.Injective
      (cellTranslate (ι := Fin 3) (k := 1) (cubicProjHom (fun _ : Fin 3 ↦ n) w)) :=
    fun c c' h ↦ by
      simpa only [cellTranslate_neg_cellTranslate] using
        congrArg (cellTranslate (-(cubicProjHom (fun _ : Fin 3 ↦ n) w))) h
  have hc : cellTranslate (cubicProjHom (fun _ : Fin 3 ↦ n) w)
      (LatticeLink.equivCubicalCell
        (⟨l.site - cubicProjHom (fun _ ↦ n) w, l.dir⟩ : LatticeLink (Fin 3 → ZMod n) (Fin 3))) =
      LatticeLink.equivCubicalCell l := by
    refine CubicalCell.ext ?_ rfl
    change l.site - cubicProjHom (fun _ : Fin 3 ↦ n) w + cubicProjHom (fun _ : Fin 3 ↦ n) w =
      l.site
    exact sub_add_cancel _ _
  rw [periodizedSource_translateForm, ← hc, Finsupp.mapDomain_apply_of_injective hinj]

/-- **The lattice translation of a bond field**: `(τ_w B)⟨x, ν⟩ = B⟨x - w, ν⟩` for
`τ_w = blockSymm 1 1 w`. -/
theorem connectionAct_blockSymm_one_one_apply {N : ℕ} (w : Fin 3 → ℤ)
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (l : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    connectionAct (blockSymm 1 1 w) B l = B ⟨l.site - cubicProjHom (fun _ ↦ N) w, l.dir⟩ := by
  obtain ⟨y, μ⟩ := l
  have hinv : (blockSymm 1 1 w)⁻¹ • y = y - cubicProjHom (fun _ ↦ N) w := by
    rw [inv_smul_eq_iff]
    funext i
    rw [blockSymm_one_smul_apply]
    simp
  rw [connectionAct_apply_mk]
  simp only [blockSymm_right, SemidirectProduct.one_left, Pi.one_apply, ↓reduceIte,
    Units.val_one, Int.cast_one, one_mul, SemidirectProduct.one_right, inv_one,
    Equiv.Perm.one_apply, hinv]

/-- **A translation of the blocks of side `s` is a fine translation**:
`blockSymm s 1 a = blockSymm 1 1 (s a)`. -/
theorem blockSymm_one_eq_blockSymm_one_one {ι : Type*} (s : ℕ) (a : ι → ℤ) :
    blockSymm s (1 : SignedPerm ι) a = blockSymm 1 1 ((s : ℤ) • a) := by
  refine SemidirectProduct.ext ?_ rfl
  simp only [blockSymm, one_smul, sub_self, zero_add, Nat.cast_one]

/-- **The probe of an even cell is the translate of the first cell's probe** (QED3.tex 31a47c5
l.17149–17153, the form `connectionAct g ĉ_0` that the covariance of the accumulated activities
consumes): on `(ℤ/n)³`, for every complex factor `a`, the complex link field
`a · (periodized source of â_{2c})` is `connectionAct (blockSymm 1 1 (c p))` of the one of `â_0`. -/
theorem cellProbe_two_mul_eq_connectionAct {n : ℕ} (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) (a : ℂ) :
    (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ a * (periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β (fun i ↦ 2 * c i)) (LatticeLink.equivCubicalCell l) : ℂ)) =
      connectionAct (blockSymm 1 1 (fun i ↦ ((c i * p : ℕ) : ℤ)))
        (fun l ↦ a * (periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0)
          (LatticeLink.equivCubicalCell l) : ℂ)) := by
  funext l
  rw [connectionAct_blockSymm_one_one_apply, referenceCellForm_two_mul_eq_translateForm,
    periodizedSource_translateForm_equivCubicalCell]

/-- **The determinant part of `ℓ₀` is the same at every EVEN cell** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18201, "independent of `c`", for `∑_X 𝔓_*(X, t ĉ_c)` at the
cells `c ∈ 2ℕ³`; proof l.18350–18352), a THEOREM. Weaker than the print, said first: the cells with
an odd index (reflected copies, not block images: `blockSymm_smul_zero_ne_of_dvd`) are not covered;
the `g_D^0` half is not stated here; the frame of
`accumulatedDeterminant_flow_succ_finsetCongr_blockSymm` (the window `L ∣ M`, `M / L` odd,
`4 L < M`, odd `L ≥ 5`, the level conditions, `χ² = 1` at the levels `j ≤ k`). Shown: on the torus
`n = L p` of the level `k + 1`, for the probe data `ĉ_c = a · (periodized source of â_c)` with
every complex factor `a`, `∑_X 𝔓_{k+1}(X, ĉ_{2c}) = ∑_X 𝔓_{k+1}(X, ĉ_0)` (the translation by
`c p`, `p = L L^k M K'_{k+1}`, is `blockSymm (L L^k M) 1 b_{k+1}`, `b_j = L^{k+1-j} c K'_{k+1}`).
-/
theorem sum_accumulatedDeterminant_flow_succ_twoMulCell {ρ : ℝ} (L m T K : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L)) (h4 : 4 * L < L ^ m)
    (k : ℕ) (hlev : ∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ j < k + 1, ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) {p : ℕ}
    (hp : L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))) = L * p) (η : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (a : ℂ)
    (ĉ : (Fin 3 → ℕ) → LatticeLink
      (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) → ℂ)
    (hĉ : ∀ c l, ĉ c l = a * (periodizedSource
      (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℂ))
    (c : Fin 3 → ℕ) :
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        (k + 1) X (ĉ (fun i ↦ 2 * c i)) =
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        (k + 1) X (ĉ 0) := by
  have hp' : p = L * L ^ k * L ^ m * chamberFlowSide L m T K (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos L)
    rw [← hp]
    ring
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → Fin 3 → ℤ, ∀ j i,
      b j i = ((L ^ (k + 1 - j) * (c i * chamberFlowSide L m T K (k + 1)) : ℕ) : ℤ) :=
    ⟨fun j i ↦ ((L ^ (k + 1 - j) * (c i * chamberFlowSide L m T K (k + 1)) : ℕ) : ℤ),
      fun _ _ ↦ rfl⟩
  have hb : ∀ j ≤ k, b j = (L : ℤ) • b (j + 1) + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      (1 : SignedPerm (Fin 3)) • (fun _ ↦ ((L / 2 : ℕ) : ℤ)) := by
    intro j hj
    funext i
    rw [one_smul, add_sub_cancel_right, Pi.smul_apply, hbdef, hbdef, smul_eq_mul,
      show k + 1 - j = k + 1 - (j + 1) + 1 by omega, pow_succ]
    push_cast
    ring
  have hg : ĉ (fun i ↦ 2 * c i) =
      connectionAct (blockSymm (L * L ^ k * L ^ m) 1 (b (k + 1))) (ĉ 0) := by
    have e1 : ĉ = fun c' l ↦ a * (periodizedSource
        (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
        (referenceCellForm p η v β c') (LatticeLink.equivCubicalCell l) : ℂ) :=
      funext fun c' ↦ funext fun l ↦ hĉ c' l
    have e2 : blockSymm (L * L ^ k * L ^ m) 1 (b (k + 1)) =
        blockSymm 1 1 (fun i ↦ ((c i * p : ℕ) : ℤ)) := by
      rw [blockSymm_one_eq_blockSymm_one_one]
      congr 1
      funext i
      rw [Pi.smul_apply, hbdef, smul_eq_mul, hp', Nat.sub_self, pow_zero, one_mul]
      push_cast
      ring
    rw [e1, e2]
    exact cellProbe_two_mul_eq_connectionAct p η v β c a
  rw [hg]
  exact sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm (ρ := ρ) L m T K hL hL5 hLM
    hoddM h4 k hlev mj ej αχ hχ 1 SemidirectProduct.one_right b hb (ĉ 0)

/-- **The reflected cells are not block images** (the frame finding behind
`sum_accumulatedDeterminant_flow_succ_twoMulCell`): for odd `s > 1` and every block symmetry
`blockSymm s r a` whose sign at the coordinate `μ` is `-1`, the image of the site `0` has the
coordinate `μ` equal to `2 ⌊s/2⌋ + s a_μ = s - 1 + s a_μ`, never a multiple `A` of `s`. The wall
reflection `y_μ ↦ (2i + 2) ℓ_c - y_μ` of QED3.tex 31a47c5 l.17149–17153 sends the site `0` to
`A = (i + 1) p` with `s ∣ p` at the flow datum (`s = L L^k M`, `p = s K'`), so it is no block
symmetry of the carrier's blocks (which start at the multiples of `s`). -/
theorem blockSymm_smul_zero_ne_of_dvd {s : ℕ} (hs : Odd s) (hs1 : 1 < s) {A : ℤ}
    (hA : (s : ℤ) ∣ A) {r : SignedPerm (Fin 3)} {μ : Fin 3} (hr : r.left μ = -1)
    (a : Fin 3 → ℤ) : (blockSymm s r a • (0 : Fin 3 → ℤ)) μ ≠ A := by
  have h2 : 2 * (s / 2) + 1 = s := by
    obtain ⟨u, hu⟩ := hs
    omega
  have key : (blockSymm s r a • (0 : Fin 3 → ℤ)) μ = 2 * ((s / 2 : ℕ) : ℤ) + s * a μ := by
    rw [blockSymm_smul_apply, hr]
    simp only [Pi.zero_apply, Units.val_neg, Units.val_one, Int.cast_id]
    ring
  intro h
  rw [key] at h
  have h3 : (s : ℤ) ∣ 2 * ((s / 2 : ℕ) : ℤ) := by
    have h4 : 2 * ((s / 2 : ℕ) : ℤ) = A - s * a μ := by
      rw [← h]
      ring
    rw [h4]
    exact dvd_sub hA (dvd_mul_right _ _)
  have h5 : (0 : ℤ) < 2 * ((s / 2 : ℕ) : ℤ) := by omega
  have h6 := Int.le_of_dvd h5 h3
  have h7 : 2 * ((s / 2 : ℕ) : ℤ) + 1 = s := by exact_mod_cast h2
  omega

/-- **The determinant part of `ℓ₀` at two DIFFERENT cells, APPLIED at the flow's frame** (witness
of `sum_accumulatedDeterminant_flow_succ_twoMulCell`; QED3.tex 31a47c5 l.18200–18201). NOT shown,
said first: a reflected (odd) cell; the `g_D^0` half; the size of either side; that the datum's `η`
is `L^{-K}`. Shown: for odd `L ≥ 5` and every level `k`, at the datum of
`exists_probeGain_stop_markedField_witness` at the stop level `k + 1` (`K = k + 2`, its window and
level conditions, `n = L p`), the masses `depthMass L 1 K`, the antiperiodic characters
`α_χ = π / e_j`, the copies `ĉ_c` of the placed probe: the copies in the cells `0` and `2 e_0` are
both NONZERO and `∑_X 𝔓_{k+1}(X, t ĉ_{2e_0}) = ∑_X 𝔓_{k+1}(X, t ĉ_0)` for every complex `t`. -/
theorem sum_accumulatedDeterminant_flow_twoMulCell_witness {ρ : ℝ} {L : ℕ} [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (k : ℕ) :
    ∃ (m T K : ℕ) (ej : ℕ → ℝ)
      (ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) →
        ℝ),
      K = k + 2 ∧ L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      (∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      (∀ j < k + 1, 0 < ej j ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
        Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1) ∧
      (∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (η e : ℝ) (p : ℕ) (v : ProbeSpace),
        L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))) = L * p ∧ ∀ c l,
        ĉ c l = e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource
            (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
            (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) ∧
      ĉ 0 ≠ 0 ∧ ĉ (fun i ↦ 2 * (Pi.single 0 1 : Fin 3 → ℕ) i) ≠ 0 ∧
      ∀ t : ℂ,
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
              (depthMass L 1 K) (ej j) (fun _ ↦ Real.pi / ej j))
            (k + 1) X (fun l ↦ t * (ĉ (fun i ↦ 2 * (Pi.single 0 1 : Fin 3 → ℕ) i) l : ℂ)) =
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
              (depthMass L 1 K) (ej j) (fun _ ↦ Real.pi / ej j))
            (k + 1) X (fun l ↦ t * (ĉ 0 l : ℂ)) := by
  obtain ⟨_, _, _, _, m, T, K, hK, hLM, hoddM, h4, _, _, _, hlev, _, β, _, η, _, _, _, _, _, _,
    _, _, _, _, _, p, v, hp, _, F, _, _, _, h0F, _, _, hcopy, _, _, _, _, _, _, e, _, _, _, _, he,
    _, _, _, _, _, _, _, _, _, ej, _, _, hdata, _, _⟩ :=
    exists_probeGain_stop_markedField_witness hL hL5 (k + 1) 0 0 1 1 one_pos
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : (Fin 3 → ℕ) → LatticeLink
      (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) → ℝ,
      ∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource
          (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hLk : (0 : ℝ) < ((L ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (NeZero.pos L) (k + 1)
  have hne : ∀ c, (∃ l, periodizedSource
      (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) ≠ 0) → ĉ c ≠ 0 := by
    intro c ⟨l0, hl0⟩ h0
    have h1 := congrFun h0 l0
    rw [Pi.zero_apply, hĉ] at h1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h1
  have h0 := hcopy 0 h0F
  have h2 : ∃ l, periodizedSource
      (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
      (referenceCellForm p η v β (fun i ↦ 2 * (Pi.single 0 1 : Fin 3 → ℕ) i))
      (LatticeLink.equivCubicalCell l) ≠ 0 := by
    rw [referenceCellForm_two_mul_eq_translateForm]
    refine exists_periodizedSource_translateForm_ne_zero _ fun hz ↦ ?_
    obtain ⟨l0, hl0⟩ := h0
    rw [hz] at hl0
    exact hl0 Finsupp.zero_apply
  have hχ : ∀ j < k + 1, 0 < ej j ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
      Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1 := by
    intro j hj
    have hej := (hdata j hj).2.2.1
    have hej0 : (ej j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hej.ne'
    refine ⟨hej, fun _ ↦ ?_⟩
    have e1 : Complex.I * (ej j : ℂ) * ((Real.pi / ej j : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (ej j : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hej0, mul_comm]
    rw [e1, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨m, T, K, ej, ĉ, by omega, hLM, hoddM, h4, hlev, hχ, ⟨β, η, e, p, v, hp, hĉ⟩,
    hne 0 h0, hne _ h2, fun t ↦ ?_⟩
  exact sum_accumulatedDeterminant_flow_succ_twoMulCell (ρ := ρ) L m T K hL hL5 hLM hoddM h4 k
    hlev (fun _ ↦ depthMass L 1 K) ej (fun j _ ↦ Real.pi / ej j) (fun j hj I ↦ (hχ j hj).2 I) hp
    η v β (t * ((e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) (fun c l ↦ t * (ĉ c l : ℂ))
    (fun c l ↦ by rw [hĉ]; push_cast; ring) (Pi.single 0 1)

end CellTranslate

end AbelianGauge
