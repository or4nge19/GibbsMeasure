/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystemGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCoreTrivial
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessUnitaryConj

/-!
# The regional fluctuation form at a gauge-transformed pair

`YM3/YM3_main.tex` @5d883a6, Proposition II-147-20 (L43800–43803: the terms of the real
progression are gauge invariant on their cores) at the regional fluctuation forms of a step
(L37660–37700, eq:cv-form L31375–31405). For a unitary gauge `g` of the bare sites and the pair
`P^g = (U^g, Ad(g) 𝐉)` (`pairGaugeTransform`):

* `castSite_levelEmbedN_towerSize`: the iterated block centres of the regional tower over the
  torus of level `m` are those of the tower from level `m` (the tower shift `towerSize_add`);
* `castLink_pairGaugeTransform`: the pair read on an equal torus (`castLink`) is transformed by
  the gauge read through `castSite`;
* `pairStepField_pairGaugeTransform`: **the block field of the step is covariant**,
  `V(P^g) = V(P)^{g_k}` on the domain of the complex iterate (`V = 𝓜^k 𝐔`, L31335–31336), with
  `g_k(x) = g` at the bare site `levelEmbedN x` of the level-`k` site `x` (`stepGauge`-free:
  `levelEmbedN L N K (K - k)`);
* `restrictedSecondCorrection_gaugeTransform`: `𝖣_V^{(2)}` read on `χ` is covariant on the germ of
  the chart domain (L31379–31385, `pivotSecondCorrection_gaugeTransform`);
* `topRowExtension_colourConj`: the extension `𝖩` to the top rows commutes with the colour
  conjugations when the gauges agree on the top rows (L31376–31378);
* `regionalCorrection_pairGaugeTransform`: **the fluctuation part is conjugated**,
  `Δ_k(P^g) = Ad_χ Δ_k(P) Ad_χ⁻¹` (eq:cv-form, L31387–31393), at the background system of the
  maximal tower (`backgroundSystemIn_pairGaugeTransform`);
* `regionalForm_pairGaugeTransform`: **the regional form is invariant**,
  `T_Y(P^g)(Ad B₁, Ad B₂) = T_Y(P)(B₁, B₂)` (L31394–31400).

The domain hypotheses are the source's "wherever the local maps exist" (L19288–19290): the complex
iterates of the regional tower at its tops, its physical constraint near `0`, the complex iterate
of the step at every link, and the germ of the chart domain of the block field;
`regionalFormDefined` is their conjunction (the last two are `stepFieldDefined`, the domain of the
block field of the step), witnessed at every flat pair (`𝐔 = 𝟏`, `L ≥ 2`) by
`regionalFormDefined_of_fst_eq_one` (hence `regionalForm_pairGaugeTransform_of_fst_eq_one`).

The kernels in a colour basis (L37460–37462, `regionalFormMatrix`):

* `colourRotation β u`: the colour rotation `O = ⊕_b Ad(u(b))`, the block-diagonal matrix on
  bonds × colours of the adjoint actions in the real colour basis `β`
  (`Matrix.tracelessUnitaryConj`); `tracelessConj_colourVector`: `Ad(u) t_a = ∑_c R_{c a} t_c`;
* `colourRotation_star`, `colourRotation_mul_transpose`, `transpose_mul_colourRotation`: in a basis
  orthogonal for the trace form (`tr (t_a t_{a′}) = c₀ δ_{a a′}`, `c₀ ≠ 0`; the Pauli basis,
  `trace_pauliTracelessBasis_mul`), `O(u⋆) = O(u)ᵀ` and `O` is orthogonal;
* `regionalFormMatrix_pairGaugeTransform`: in every real colour basis, on the domain,
  `M(P^g) = O(g_k⋆)ᵀ M(P) O(g_k⋆)`; `regionalFormMatrix_pairGaugeTransform_of_trace`: in an
  orthogonal basis, **`M(P^g) = O M(P) Oᵀ`**, `O = ⊕_b Ad(g_k(b₋))`.
-/

@[expose] public section

open Finset Filter Topology

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator Matrix

/-! ### Casts of sites along the tower -/

section Cast

variable {ι : Type*} {L N : ℕ}

/-- The cast of residues along `a = b` composed with a further cast. -/
theorem castSite_trans {a b c : ℕ} (h : a = b) (x : ι → ZMod a) :
    castSite ι b c (castSite ι a b x) = castSite ι a c x := by
  subst h
  rw [castSite_self]

/-- The cast of residues along `a = b` commutes with the block centres. -/
theorem castSite_torusBlockCenter {a b : ℕ} (h : a = b)
    (z : ι → ZMod a) :
    castSite ι (L * a) (L * b) (torusBlockCenter L a z) =
      torusBlockCenter L b (castSite ι a b z) := by
  subst h
  rw [castSite_self, castSite_self]

/-- **The tower shift of the iterated block centres** (`towerSize_add`): the block centres of
level `0` in the depth-`j` tower over the torus `towerSize L N m` are, read on the bare torus,
those of level `m` in the depth-`(m + j)` tower over `N`. -/
theorem castSite_levelEmbedN_towerSize (m : ℕ) : ∀ (j : ℕ)
    (z : ι → ZMod (towerSize L N m)),
    castSite ι (towerSize L (towerSize L N m) j) (towerSize L N (m + j))
        (levelEmbedN L (towerSize L N m) j 0 z) = levelEmbedN L N (m + j) m z
  | 0, z => (castSite_self _ _).trans ((levelEmbedN_self (L := L) (N := towerSize L N m)
      (K := 0) z).trans (levelEmbedN_self (L := L) (N := N) (K := m) z).symm)
  | j + 1, z => by
    have h1 : levelEmbedN L (towerSize L N m) (j + 1) 0 z =
        torusBlockCenter L (towerSize L (towerSize L N m) j)
          (levelEmbedN L (towerSize L N m) j 0 z) := by
      have e1 := levelEmbedN_of_le (L := L) (N := towerSize L N m) (K := j + 1)
        (Nat.zero_le (j + 1)) z
      have e2 := levelEmbedN_of_le (L := L) (N := towerSize L N m) (K := j) (Nat.zero_le j) z
      have e3 := levelEmbed_castSucc_apply (L := L) (N := towerSize L N m) j ⟨0, Nat.succ_pos j⟩ z
      exact e1.trans (e3.trans (congrArg (torusBlockCenter L (towerSize L (towerSize L N m) j))
        e2.symm))
    rw [h1, levelEmbedN_add_succ (L := L) (N := N) m j z, ← castSite_levelEmbedN_towerSize m j z]
    exact castSite_torusBlockCenter (towerSize_add L N m j).symm _

end Cast

/-! ### The one-step ingredients -/

section OneStep

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (n) in
/-- **The extension to the top rows commutes with the colour conjugations** (L31376–31378) when
the gauge of every top row `c` with `c ∈ χ` is the gauge of `c` as a bond of `χ`:
`Ad_ρ 𝖩 Ad_χ⁻¹ = 𝖩`. -/
theorem topRowExtension_colourConj {L' N' K' a : ℕ} (R : RowFamily ι L' N' K')
    (χ : Finset (LatticeLink (ι → ZMod a) ι)) (gρ : RowIndex R → unitary (Matrix n n ℂ))
    (gχ : ↥χ → unitary (Matrix n n ℂ))
    (hg : ∀ (c : RowIndex R) (hc : (c.1 : ℕ) = 0 ∧ castLink _ a c.2.1 ∈ χ),
      gρ c = gχ ⟨_, hc.2⟩) :
    colourConj n gρ ∘ₗ topRowExtension n R χ ∘ₗ colourConj n (star gχ) =
      topRowExtension n R χ := by
  refine LinearMap.ext fun B ↦ funext fun c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, colourConj_apply, topRowExtension_apply,
    topRowExtension_apply]
  split_ifs with hc
  · rw [hg c hc]
    exact congrFun (colourConj_colourConj_star gχ B) ⟨_, hc.2⟩
  · exact map_zero _

/-- **The restricted second correction at a pair of bond fields of `χ`** (L31379–31385):
`𝖣_V^{(2)}|_χ(B₁, B₂)(b) = 𝖣_V^{(2)}(χᵀ B₁, χᵀ B₂)(b)`. -/
theorem restrictedSecondCorrection_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι)) (B₁ B₂ : ↥χ → tracelessSubmodule n)
    (b : ↥χ) :
    restrictedSecondCorrection L N V χ B₁ B₂ b =
      pivotSecondCorrection L N V
        ((LinearMap.pi fun b ↦ if hb : b ∈ χ then LinearMap.proj (R := ℂ)
          (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, hb⟩ else 0 :
          (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N))) B₁)
        ((LinearMap.pi fun b ↦ if hb : b ∈ χ then LinearMap.proj (R := ℂ)
          (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, hb⟩ else 0 :
          (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N))) B₂) b.1 :=
  rfl

variable [Nonempty n]

/-- **The restricted second correction is covariant** (L31379–31385 with
`pivotSecondCorrection_gaugeTransform`, L31372–31374): on the germ of the chart domain, for a
unitary gauge `h`, `𝖣_{V^h}^{(2)}|_χ = Ad_χ 𝖣_V^{(2)}|_χ(Ad_χ⁻¹ ·, Ad_χ⁻¹ ·)`, `Ad_χ` the
conjugation by `h(b₋)` on the bonds `b ∈ χ`. -/
theorem restrictedSecondCorrection_gaugeTransform
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι)) :
    restrictedSecondCorrection L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) χ =
      ((restrictedSecondCorrection L N V χ).compl₁₂
          (colourConj n (star fun b : ↥χ ↦ h b.1.site))
          (colourConj n (star fun b : ↥χ ↦ h b.1.site))).compr₂
        (colourConj n fun b : ↥χ ↦ h b.1.site) := by
  have hE (B : ↥χ → tracelessSubmodule n) :
      (LinearMap.pi fun b ↦ if hb : b ∈ χ then LinearMap.proj (R := ℂ)
          (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, hb⟩ else 0 :
          (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N)))
        (colourConj n (star fun b : ↥χ ↦ h b.1.site) B) =
      colourConj n (star fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ h l.site)
        ((LinearMap.pi fun b ↦ if hb : b ∈ χ then LinearMap.proj (R := ℂ)
          (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, hb⟩ else 0 :
          (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N))) B) := by
    funext b
    by_cases hb : b ∈ χ <;> simp [hb]
  refine LinearMap.ext₂ fun B₁ B₂ ↦ funext fun b ↦ ?_
  have e := pivotSecondCorrection_gaugeTransform h hV
    (colourConj n (star fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ h l.site)
      ((LinearMap.pi fun b ↦ if hb : b ∈ χ then LinearMap.proj (R := ℂ)
        (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, hb⟩ else 0 :
        (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N))) B₁))
    (colourConj n (star fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ h l.site)
      ((LinearMap.pi fun b ↦ if hb : b ∈ χ then LinearMap.proj (R := ℂ)
        (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, hb⟩ else 0 :
        (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N))) B₂))
  rw [colourConj_colourConj_star, colourConj_colourConj_star] at e
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, colourConj_apply]
  rw [restrictedSecondCorrection_apply, restrictedSecondCorrection_apply, hE, hE, e]
  rfl

end OneStep

/-! ### The colour rotation -/

section Rotation

variable {n B κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [DecidableEq B]

/-- **The adjoint action on a colour vector in the colour basis**: `Ad(u) t_a = ∑_c R_{c a} t_c`,
`R` the matrix of `Ad(u)` on `𝔰𝔲(n)` in the real basis `β` (`Matrix.tracelessUnitaryConj`). -/
theorem tracelessConj_colourVector (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (u : unitary (Matrix n n ℂ)) (a : κ) :
    tracelessConj n (u : Matrix n n ℂ) (colourVector β a) =
      ∑ c, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj u) c a : ℝ) : ℂ) •
        colourVector β c := by
  apply Subtype.ext
  rw [coe_tracelessConj_apply, ring_inverse_coe_unitary, Submodule.coe_sum, ← Matrix.mul_assoc]
  have h := Matrix.coe_eq_sum_repr_smul β (Matrix.tracelessUnitaryConj u (β a))
  rw [Matrix.coe_tracelessUnitaryConj_apply] at h
  rw [show ((colourVector β a : tracelessSubmodule n) : Matrix n n ℂ) = β a from rfl, h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Submodule.coe_smul, LinearMap.toMatrix_apply]
  rfl

/-- **The conjugate of a colour delta field** in the colour basis: if the unitary family `G` is `u`
on the fibre `p⁻¹(b)`, then `Ad(G⋆) (t_a 1_{p = b}) = ∑_c R_{c a} t_c 1_{p = b}`, `R` the matrix of
`Ad(u⋆)` in `β`. -/
theorem colourConj_star_colourDelta {Y : Type*} (p : Y → B)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (G : Y → unitary (Matrix n n ℂ))
    (b : B) (u : unitary (Matrix n n ℂ)) (hG : ∀ y, p y = b → G y = u) (a : κ) :
    colourConj n (star G) (fun y ↦ if p y = b then colourVector β a else 0) =
      ∑ c, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (star u)) c a : ℝ) : ℂ) •
        fun y ↦ if p y = b then colourVector β c else 0 := by
  funext y
  rw [colourConj_apply, Finset.sum_apply]
  by_cases h : p y = b
  · simp only [Pi.smul_apply, h, ite_true, Pi.star_apply, hG y h]
    rw [tracelessConj_colourVector]
  · simp only [Pi.smul_apply, h, ite_false, smul_zero, Finset.sum_const_zero, map_zero]

/-- **The colour rotation** `O = ⊕_b Ad(u(b))` (the adjoint action on the colour basis at every
bond, L37460–37462): on bonds × colours, the block-diagonal matrix whose block at the bond `b` is
the matrix of `Ad(u(b)) : X ↦ u(b) X u(b)⋆` in the real colour basis `β`
(`Matrix.tracelessUnitaryConj`), with complex entries. -/
noncomputable def colourRotation (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (u : B → unitary (Matrix n n ℂ)) : Matrix (B × κ) (B × κ) ℂ :=
  Matrix.reindex (Equiv.prodComm κ B) (Equiv.prodComm κ B)
    (Matrix.blockDiagonal fun b ↦
      (LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b))).map (algebraMap ℝ ℂ))

theorem colourRotation_apply (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (u : B → unitary (Matrix n n ℂ)) (i j : B × κ) :
    colourRotation β u i j = if i.1 = j.1 then
      ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u i.1)) i.2 j.2 : ℝ) : ℂ) else 0 := by
  simp only [colourRotation, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Matrix.blockDiagonal_apply, Prod.fst_swap, Prod.snd_swap,
    Matrix.map_apply]
  rfl

/-- The rows of a product with the colour rotation on the left collapse to the bond of the column:
`∑_x O(x, i) F(x) = ∑_c R_{c, i₂} F(i₁, c)`. -/
theorem sum_colourRotation_mul [Fintype B] (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (u : B → unitary (Matrix n n ℂ)) (F : B × κ → ℂ) (i : B × κ) :
    ∑ x, colourRotation β u x i * F x =
      ∑ c, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u i.1)) c i.2 : ℝ) : ℂ) *
        F (i.1, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp only [colourRotation_apply, ite_true]
  · intro b _ hb
    simp only [colourRotation_apply, hb, ite_false, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The columns of a product with the colour rotation on the right collapse to the bond of the
row: `∑_x F(x) O(x, j) = ∑_c F(j₁, c) R_{c, j₂}`. -/
theorem sum_mul_colourRotation [Fintype B] (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (u : B → unitary (Matrix n n ℂ)) (F : B × κ → ℂ) (j : B × κ) :
    ∑ x, F x * colourRotation β u x j =
      ∑ c, F (j.1, c) *
        ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u j.1)) c j.2 : ℝ) : ℂ) := by
  simp only [mul_comm (F _)]
  exact sum_colourRotation_mul β u F j

/-- **The entries of `Oᵀ F O′`** for two colour rotations: the bond sums collapse to the bonds of
the entry, `(Oᵀ F O′)(i, j) = ∑_{c′} ∑_c R′_{c′ j₂} R_{c i₂} F((i₁, c), (j₁, c′))`. -/
theorem transpose_colourRotation_mul_mul_apply [Fintype B]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (u u' : B → unitary (Matrix n n ℂ))
    (F : Matrix (B × κ) (B × κ) ℂ) (i j : B × κ) :
    ((colourRotation β u)ᵀ * F * colourRotation β u') i j =
      ∑ c', ∑ c, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u' j.1)) c' j.2 : ℝ) : ℂ) *
        (((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u i.1)) c i.2 : ℝ) : ℂ) *
          F (i.1, c) (j.1, c')) := by
  rw [Matrix.mul_apply, sum_mul_colourRotation β u' (((colourRotation β u)ᵀ * F) i) j]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [sum_colourRotation_mul β u (fun y ↦ F y (j.1, c')) i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

variable {c₀ : ℂ} {β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)}

/-- **The colour rotation of the conjugate family** in a colour basis orthogonal for the trace
form, `tr (t_a t_{a′}) = c₀ δ_{a a′}` with `c₀ ≠ 0` (the source's `½ tr (t_a t_b) = δ_ab`,
L42730–42735, is `c₀ = 2`): `O(u⋆) = O(u)ᵀ`. -/
theorem colourRotation_star
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : B → unitary (Matrix n n ℂ)) :
    colourRotation β (fun b ↦ star (u b)) = (colourRotation β u)ᵀ := by
  ext i j
  rw [colourRotation_apply, Matrix.transpose_apply, colourRotation_apply]
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, ite_eq_left h.symm,
      Matrix.toMatrix_tracelessUnitaryConj_star hβ hc₀, Matrix.transpose_apply, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **The colour rotation is orthogonal** in a colour basis orthogonal for the trace form:
`O Oᵀ = 1`. -/
theorem colourRotation_mul_transpose [Fintype B]
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : B → unitary (Matrix n n ℂ)) :
    colourRotation β u * (colourRotation β u)ᵀ = 1 := by
  have hb (b : B) :
      (LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b))).map (algebraMap ℝ ℂ) *
        ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b))).map (algebraMap ℝ ℂ))ᵀ =
          1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, mul_eq_one_comm.1
      (Matrix.transpose_toMatrix_tracelessUnitaryConj_mul_self hβ hc₀ (u b)),
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [colourRotation, Matrix.transpose_reindex, Matrix.blockDiagonal_transpose,
    ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← Matrix.blockDiagonal_mul]
  simp only [hb]
  rw [show (fun _ : B ↦ (1 : Matrix κ κ ℂ)) = 1 from rfl, Matrix.blockDiagonal_one, map_one]

/-- **The colour rotation is orthogonal**: `Oᵀ O = 1`. -/
theorem transpose_mul_colourRotation [Fintype B]
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : B → unitary (Matrix n n ℂ)) :
    (colourRotation β u)ᵀ * colourRotation β u = 1 :=
  mul_eq_one_comm.1 (colourRotation_mul_transpose hβ hc₀ u)

end Rotation

/-- **Witness of the trace-orthogonality of the source's colour basis** (L42730–42735,
`½ Tr(t_a t_b) = δ_ab`): the Pauli basis has `tr (σ_a σ_b) = 2 δ_ab`. -/
theorem trace_pauliTracelessBasis_mul (a a' : Fin 3) :
    ((Matrix.pauliTracelessBasis a : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.pauliTracelessBasis a').trace = if a = a' then 2 else 0 := by
  rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis, Matrix.trace_pauli_mul_pauli]

/-! ### The block field and the fluctuation part at a gauge-transformed pair -/

section Regional

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] in
/-- **A gauge-transformed pair read on an equal torus** (`castLink`, `a = b`) is the read pair
transformed by the gauge read through `castSite`. -/
theorem castLink_pairGaugeTransform {a b : ℕ} (hab : a = b)
    (g : (ι → ZMod b) → unitary (Matrix n n ℂ)) (P : Pair ι n (ι → ZMod b)) :
    ((fun l ↦ (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P).1 (castLink a b l),
      fun l ↦ (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P).2
        (castLink a b l)) : Pair ι n (ι → ZMod a)) =
      pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ fun x ↦ g (castSite ι a b x))
        (fun l ↦ P.1 (castLink a b l), fun l ↦ P.2 (castLink a b l)) := by
  subst hab
  simp only [castLink_self, castSite_self]

variable [Nonempty n] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The block field of the step is gauge covariant** (`V = 𝓜^k 𝐔`, L31335–31336, with I-3-55
along the iterate, `complexLevelAverage_gaugeTransform_unitary`; `k < K`): if the configuration
of `P` is in the domain of the `k`-fold complex average at every link of the step, then
`V(P^g) = V(P)^{g_k}`, `g_k(x) = g` at the bare site `levelEmbedN x` of the level-`k` site `x`. -/
theorem pairStepField_pairGaugeTransform {k : ℕ} (hk : k < K)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ)) (P : Pair ι n (BareSite ι L N K))
    (hc : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) :
    pairStepField L N K k (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ fun x ↦
          g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) x)))
        (pairStepField L N K k P) := by
  have hK : towerSize L N (K - k + k) = towerSize L N K := by rw [Nat.sub_add_cancel hk.le]
  funext l
  have key := (complexLevelAverage_gaugeTransform_unitary (K - k) k
    (fun x ↦ g (castSite ι _ (towerSize L N K) x)) (hc l)).2
  have hbare : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ fun x ↦ g (castSite ι _ (towerSize L N K) x))
      (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) =
      fun l ↦ (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P).1
        (castLink (towerSize L N (K - k + k)) _ l) := by
    funext l
    simp only [pairGaugeTransform, gaugeTransform_apply, Function.comp_apply, castLink,
      LatticeLink.target, castSite_add_single_of_eq hK]
  rw [hbare] at key
  unfold pairStepField stepField
  rw [key, gaugeTransform_apply, gaugeTransform_apply]
  simp only [Function.comp_apply, castLink, LatticeLink.target, castSite_add_single hk,
    levelGaugeN_eq _ (Nat.le_add_right (K - k) k), castSite_levelEmbedN (Nat.sub_add_cancel hk.le)]

/-- **The fluctuation part of the regional tower is conjugated** (eq:cv-form, L31387–31393, with
II-147-20, L43800–43803): at a pair whose regional tower has its complex iterates at the tops
(`hQ`) and its physical constraint near `0` (`hC`), whose configuration is in the domain of the
complex iterate at every link of the step (`hc`) and whose block field `V` has the germ of the
chart domain (`hV`), `Δ_k(P^g) = Ad_χ Δ_k(P) Ad_χ⁻¹`, `Ad_χ` the conjugation by `g_k(b₋)` on the
bonds `b ∈ χ = 𝔛(Θ)`: the background system is conjugated (`backgroundSystemIn_pairGaugeTransform`,
its top-row gauge is `g_k` by the tower shift `castSite_levelEmbedN_towerSize`), so are `𝖩`
(`topRowExtension_colourConj`) and `𝖣^{(2)}` (`restrictedSecondCorrection_gaugeTransform`). -/
theorem regionalCorrection_pairGaugeTransform {k : ℕ} (hk : k < K) (𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K))
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hQ : ∀ y : TopIndex ι L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)), ∃ μ : ι,
      finestComplexAverageDefined L (towerSize L N (K - k)) k y.1
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) ⟨y.2.1, μ⟩)
    (hC : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)) →
          tracelessSubmodule n),
      physicalConstraintDefined L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) A)
    (hc : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l))
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * towerSize L N (K - (k + 1))))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * pairStepField L N K k P ∈
        complexBlockAverageDomain (Matrix n n ℂ) L _ c) :
    regionalCorrection L N K k 𝔐 R₁ Ξ
        (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P) =
      colourConj n (fun b : ↥(blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) ↦
        g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.site))) ∘ₗ
        regionalCorrection L N K k 𝔐 R₁ Ξ P ∘ₗ
          colourConj n (star fun b : ↥(blockIncidentLinks L (towerSize L N (K - (k + 1)))
              (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) ↦
            g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.site))) := by
  have hK' : towerSize L (towerSize L N (K - k)) k = towerSize L N K :=
    (towerSize_add L N (K - k) k).symm.trans (by rw [Nat.sub_add_cancel hk.le])
  have hcompat : ∀ (c : RowIndex (reducedRows L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))))
      (_ : (c.1 : ℕ) = 0 ∧ castLink _ (L * towerSize L N (K - (k + 1))) c.2.1 ∈
        blockIncidentLinks L (towerSize L N (K - (k + 1))) (regionalCoarseSites L N K k 𝔐 R₁ Ξ)),
      g (castSite ι _ (towerSize L N K)
          (levelEmbedN L (towerSize L N (K - k)) k c.1 c.2.1.site)) =
        g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k))
          (castLink _ (L * towerSize L N (K - (k + 1))) c.2.1).site)) := by
    rintro ⟨⟨i, hi⟩, l, hl⟩ ⟨hi0, -⟩
    simp only at hi0
    subst hi0
    exact congrArg g (((castSite_trans (c := towerSize L N K) (towerSize_add L N (K - k) k).symm
      (levelEmbedN L (towerSize L N (K - k)) k 0 l.site)).symm.trans
        ((congrArg (castSite ι (towerSize L N (K - k + k)) (towerSize L N K))
          (castSite_levelEmbedN_towerSize (K - k) k l.site)).trans
          (castSite_levelEmbedN (Nat.sub_add_cancel hk.le) (K - k) l.site))).trans
      (congrArg (levelEmbedN L N K (K - k))
        (castSite_castSite (towerSize_sub_eq_mul L N hk) l.site).symm))
  unfold regionalCorrection
  rw [castLink_pairGaugeTransform hK', backgroundSystem,
    backgroundSystemIn_pairGaugeTransform L (towerSize L N (K - k)) k _ _ _ _ hQ hC,
    pairStepField_pairGaugeTransform hk g P hc,
    restrictedSecondCorrection_gaugeTransform _ hV]
  conv_lhs => rw [← topRowExtension_colourConj n _ _
    (fun c ↦ g (castSite ι _ (towerSize L N K)
      (levelEmbedN L (towerSize L N (K - k)) k c.1 c.2.1.site)))
    (fun b ↦ g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.site)))
    fun c hc ↦ hcompat c hc]
  exact fluctuationCorrection_colourTransform _ _ _ _ _ _ _ _

/-- **The regional fluctuation form is gauge invariant** (L31394–31400 with II-147-20,
L43800–43803): under the hypotheses of `regionalCorrection_pairGaugeTransform`,
`T_Y(P^g)(Ad B₁, Ad B₂) = T_Y(P)(B₁, B₂)`, `Ad` the conjugation by `g_k(b₋)` on the bonds of
`𝔛̌(Θ)` (`fluctuationFormOn_gaugeTransform`). -/
theorem regionalForm_pairGaugeTransform {k : ℕ} (hk : k < K) (𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K))
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hQ : ∀ y : TopIndex ι L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)), ∃ μ : ι,
      finestComplexAverageDefined L (towerSize L N (K - k)) k y.1
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) ⟨y.2.1, μ⟩)
    (hC : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)) →
          tracelessSubmodule n),
      physicalConstraintDefined L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) A)
    (hc : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l))
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * towerSize L N (K - (k + 1))))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * pairStepField L N K k P ∈
        complexBlockAverageDomain (Matrix n n ℂ) L _ c)
    (B₁ B₂ : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) →
        tracelessSubmodule n) :
    regionalForm L N K k 𝔐 R₁ Ξ (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P)
        (colourConj n (fun b ↦
          g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.1.site))) B₁)
        (colourConj n (fun b ↦
          g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.1.site))) B₂) =
      regionalForm L N K k 𝔐 R₁ Ξ P B₁ B₂ := by
  unfold regionalForm
  rw [regionalCorrection_pairGaugeTransform hk 𝔐 R₁ Ξ P g hQ hC hc hV,
    pairStepField_pairGaugeTransform hk g P hc]
  have key := fluctuationFormOn_gaugeTransform (L := L) (N := towerSize L N (K - (k + 1)))
    (fun x ↦ g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) x))) hV
    (regionalCoarseSites L N K k 𝔐 R₁ Ξ)
    (blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ))
    (regionalCorrection L N K k 𝔐 R₁ Ξ P)
    ((blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype
      (· ∉ pivotLinks L _)) B₁ B₂
  rw [key]

variable (L N K) in
/-- **The domain of the block field of the step and the germ of its chart domain** (L31335–31336,
L38826–38829): the configuration of `P` is in the domain of the `k`-fold complex average at every
link of the step, and `e^{iB} V`, `V = 𝓜^k 𝐔`, is in the domain `𝒪'_c` of the one-step complex
average at every coarse link for all `B` near `0`. It reads only the configuration of `P`;
witness `stepFieldDefined_of_fst_eq_one`. -/
def stepFieldDefined (k : ℕ) (P : Pair ι n (BareSite ι L N K)) : Prop :=
  (∀ l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι,
    complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
      (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) ∧
  (∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * towerSize L N (K - (k + 1))))), ∀ c,
    expField (fun l ↦ (B l : Matrix n n ℂ)) * pairStepField L N K k P ∈
      complexBlockAverageDomain (Matrix n n ℂ) L _ c)

variable (L N K) in
/-- **The domain of the regional form of the maximal tower over `Ξ` at `P`** (L19288–19290: "These
definitions are made wherever the local maps exist", at the step `k → k + 1`, L31335–31405): the
four hypotheses of `regionalCorrection_pairGaugeTransform` — the complex iterates of the regional
tower exist at its tops, its physical constraint is defined for all `A` near `0`, and the block
field of the step is defined with the germ of its chart domain (`stepFieldDefined`). It reads only
the configuration of `P`. Witness: `regionalFormDefined_of_fst_eq_one` (the flat pairs, `L ≥ 2`);
the inclusion of the analytic core (I-93-100) is owed. -/
def regionalFormDefined (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K))
    (P : Pair ι n (BareSite ι L N K)) : Prop :=
  (∀ y : TopIndex ι L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)), ∃ μ : ι,
    finestComplexAverageDefined L (towerSize L N (K - k)) k y.1
      (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) ⟨y.2.1, μ⟩) ∧
  (∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)) →
        tracelessSubmodule n),
    physicalConstraintDefined L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
      (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) A) ∧
  stepFieldDefined L N K k P

/-- **Witness of the domain of the block field** at a flat pair (`𝐔 = 𝟏`, any current): the
complex iterate of the step exists at every link (`complexLevelAverageDefined_one`), and the block
field `V = 𝓜^k 𝟏 = 𝟏` has the germ of the chart domain: `e^{iB} ∈ 𝒪'_c` for `sup |B| ≤ r_*`
(`oneStepChart_bounds`). -/
theorem stepFieldDefined_of_fst_eq_one (k : ℕ) {P : Pair ι n (BareSite ι L N K)}
    (hP : P.1 = 1) : stepFieldDefined L N K k P := by
  obtain ⟨U, J⟩ := P
  obtain rfl : U = 1 := hP
  have hstep : pairStepField L N K k ((1, J) : Pair ι n (BareSite ι L N K)) = 1 := by
    unfold pairStepField
    rw [show (fun l ↦ ((1, J) : Pair ι n (BareSite ι L N K)).1 (castLink _ _ l)) =
      (1 : LatticeLink (ι → ZMod (towerSize L N (K - k + k))) ι → (Matrix n n ℂ)ˣ) from rfl,
      complexLevelAverage_one]
    rfl
  refine ⟨fun l ↦ complexLevelAverageDefined_one (K - k) k _, ?_⟩
  rw [hstep]
  filter_upwards [Metric.closedBall_mem_nhds (0 : Form ι n (ι → ZMod (L * towerSize L N
    (K - (k + 1))))) (averageLogRadius_pos (Fintype.card ι) L)] with B hB c
  rw [mul_one]
  exact (oneStepChart_bounds (mem_closedBall_zero_iff.1 hB)
    (B := 0) (by rw [norm_zero]; exact (averageLogRadius_pos _ L).le) c).2.1

/-- **Witness of the domain of the regional form** (the four domain hypotheses of
`regionalCorrection_pairGaugeTransform`) at a flat pair (`𝐔 = 𝟏`, any current; `L ≥ 2`, at least
one direction): the complex iterates of the regional tower exist at its tops
(`finestComplexAverageDefined_one`), its physical constraint is defined for all `A` near `0`
(`eventually_physicalConstraintDefined_one`), and the block field of the step is defined with the
germ of its chart domain (`stepFieldDefined_of_fst_eq_one`). -/
theorem regionalFormDefined_of_fst_eq_one [Nonempty ι] (hL : 2 ≤ L) (k 𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) {P : Pair ι n (BareSite ι L N K)} (hP : P.1 = 1) :
    regionalFormDefined L N K k 𝔐 R₁ Ξ P := by
  have hS := stepFieldDefined_of_fst_eq_one (L := L) (N := N) (K := K) k hP
  obtain ⟨U, J⟩ := P
  obtain rfl : U = 1 := hP
  exact ⟨fun y ↦ ⟨Classical.arbitrary ι, finestComplexAverageDefined_one (L := L)
      (N := towerSize L N (K - k)) (K := k) _ _⟩,
    eventually_physicalConstraintDefined_one L (towerSize L N (K - k)) k hL _, hS⟩

/-- **The regional fluctuation form is gauge invariant at a flat pair**, unconditionally
(`L ≥ 2`, at least one direction): `regionalForm_pairGaugeTransform` with its four domain
hypotheses discharged by `regionalFormDefined_of_fst_eq_one`. -/
theorem regionalForm_pairGaugeTransform_of_fst_eq_one [Nonempty ι] (hL : 2 ≤ L) {k : ℕ}
    (hk : k < K) (𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K)) {P : Pair ι n (BareSite ι L N K)}
    (hP : P.1 = 1) (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (B₁ B₂ : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) →
        tracelessSubmodule n) :
    regionalForm L N K k 𝔐 R₁ Ξ (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P)
        (colourConj n (fun b ↦
          g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.1.site))) B₁)
        (colourConj n (fun b ↦
          g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) b.1.1.site))) B₂) =
      regionalForm L N K k 𝔐 R₁ Ξ P B₁ B₂ :=
  have h := regionalFormDefined_of_fst_eq_one hL k 𝔐 R₁ Ξ hP
  regionalForm_pairGaugeTransform hk 𝔐 R₁ Ξ P g h.1 h.2.1 h.2.2.1 h.2.2.2 B₁ B₂

/-- **The kernel of the regional form at a gauge-transformed pair** (II-147-20 at the kernels
`𝖠_Y`, L37460–37462 with L31394–31400): on the domain of the regional form
(`regionalFormDefined`), in every real colour basis `β`,
`M(P^g) = Rᵀ M(P) R` with `R = ⊕_b Ad(g_k(b₋)⋆)` the colour rotation (`colourRotation`) of the
conjugate gauge at the level-`k` sites, `g_k = g ∘ levelEmbedN`. -/
theorem regionalFormMatrix_pairGaugeTransform {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (hk : k < K) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K))
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hD : regionalFormDefined L N K k 𝔐 R₁ Ξ P) :
    regionalFormMatrix L N K β k 𝔐 R₁ Ξ
        (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P) =
      (colourRotation β fun b ↦ star (g (levelEmbedN L N K (K - k) b.site)))ᵀ *
        regionalFormMatrix L N K β k 𝔐 R₁ Ξ P *
          colourRotation β fun b ↦ star (g (levelEmbedN L N K (K - k) b.site)) := by
  have hdelta (i : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) :
      (fun y : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) ↦
          if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0) =
        colourConj n (fun y ↦
            g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) y.1.1.site)))
          (∑ c, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj
              (star (g (levelEmbedN L N K (K - k) i.1.site)))) c i.2 : ℝ) : ℂ) •
            fun y : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
              (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) ↦
              if y.1.1 = castLink _ _ i.1 then colourVector β c else 0) := by
    rw [← colourConj_star_colourDelta (fun y : ↥((blockIncidentLinks L
        (towerSize L N (K - (k + 1))) (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype
          (· ∉ pivotLinks L _)) ↦ y.1.1) β (fun y ↦
        g (levelEmbedN L N K (K - k) (castSite ι _ (towerSize L N (K - k)) y.1.1.site)))
        (castLink _ _ i.1) (g (levelEmbedN L N K (K - k) i.1.site)) (fun y hy ↦ by
        rw [hy, castLink, castSite_castSite (towerSize_sub_eq_mul L N hk)]) i.2]
    exact (colourConj_colourConj_star _ _).symm
  ext i j
  change regionalForm L N K k 𝔐 R₁ Ξ (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P)
      (fun y ↦ if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0)
      (fun y ↦ if y.1.1 = castLink _ _ j.1 then colourVector β j.2 else 0) = _
  rw [hdelta i, hdelta j,
    regionalForm_pairGaugeTransform hk 𝔐 R₁ Ξ P g hD.1 hD.2.1 hD.2.2.1 hD.2.2.2]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [transpose_colourRotation_mul_mul_apply]
  rfl

/-- **The kernel of the regional form at a gauge-transformed pair is conjugated by an orthogonal
colour rotation** (II-147-20 at the kernels `𝖠_Y`, L37460–37462 with L31394–31400): in a colour
basis orthogonal for the trace form (`tr (t_a t_{a′}) = c₀ δ_{a a′}`, `c₀ ≠ 0`; the source's
`½ tr`, L42730–42735, `trace_pauliTracelessBasis_mul`), on the domain of the regional form
(`regionalFormDefined`), `M(P^g) = O M(P) Oᵀ` with `O = ⊕_b Ad(g_k(b₋))`
(`colourRotation`, orthogonal: `colourRotation_mul_transpose`). -/
theorem regionalFormMatrix_pairGaugeTransform_of_trace {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c₀ : ℂ} {k : ℕ} (hk : k < K) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K))
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hD : regionalFormDefined L N K k 𝔐 R₁ Ξ P) :
    regionalFormMatrix L N K β k 𝔐 R₁ Ξ
        (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P) =
      (colourRotation β fun b ↦ g (levelEmbedN L N K (K - k) b.site)) *
        regionalFormMatrix L N K β k 𝔐 R₁ Ξ P *
          (colourRotation β fun b ↦ g (levelEmbedN L N K (K - k) b.site))ᵀ := by
  have h : (colourRotation β fun b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦
      star (g (levelEmbedN L N K (K - k) b.site))) =
      (colourRotation β fun b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦
        g (levelEmbedN L N K (K - k) b.site))ᵀ :=
    colourRotation_star hβ hc₀ fun b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦
      g (levelEmbedN L N K (K - k) b.site)
  rw [regionalFormMatrix_pairGaugeTransform hk β 𝔐 R₁ Ξ P g hD, h,
    Matrix.transpose_transpose]

end Regional

end LatticeGauge.LargeField
