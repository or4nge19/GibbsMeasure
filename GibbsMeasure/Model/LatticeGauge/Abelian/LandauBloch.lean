/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauSymbol
public import GibbsMeasure.Model.LatticeGauge.LandauFormula
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlock

/-!
# The block-mean Landau complex in the Bloch decomposition

The real operators of the abelian averaged complex on the torus `(ℤ/ℓN)^ι` with blocks of side
`ℓ` — the gradient `∂`, the curl `d`, the straight-line average `Q` (`torusLineAverage`) and the
block mean `Q′` (`torusSiteAverage`) — commute with the translations by `ℓ w`. Complexified and
read on the block chart (`chartMatrix`, with `blockLinkChart`, `blockSiteChart`,
`blockPlaquetteChart`), they are torus invariant on the coarse torus
(`isTorusInvariant_chartMatrix`, `isTorusInvariant_chartMatrix_right`), so they have Bloch
symbols over the coarse momenta `p` (`Matrix.blochSymbol`). On the fibre waves `f_{p,m}` of the
class of `p` (`ZMod.fibreWave`), the symbols act diagonally by the symbols of
`GibbsMeasure.Model.LatticeGauge.Abelian.LandauSymbol` at the class momenta `P = P(p, m)`:

* `blochSymbol_gradient_fibreWave`: `∂̂ (f ⊗ a) = f ⊗ σ(P) a`;
* `blochSymbol_curl_fibreWave`: `d̂ (f ⊗ a) = f ⊗ (σ_μ(P) a_ν - σ_ν(P) a_μ)_{μ < ν}`;
* `blochSymbol_lineAverage_fibreWave`: `Q̂ (f ⊗ a) = (U(P) V_μ(P) a_μ)_μ`;
* `blochSymbol_siteAverage_fibreWave`: `Q̂′ (f ⊗ a) = U(P) a`.

These are T. Bałaban, CMP 95 (1984), 17, (1.30)–(1.31), (1.61): `u_k(p) = U` and
`v_μ(p) = V_μ / ℓ` in the units of the coarse lattice. The plane-wave actions are
`complexGradient_torusChar_mul`, `complexCurl_torusChar_mul`, `complexLineAverage_torusChar_mul`,
`complexSiteAverage_torusChar_mul`.

**The Landau projection** `R = landauProjectionOf ∂ Q′` is the Gram projection
`1 - X (X* X)⁻¹ X*` with `X = (∂*∂ + Q′*Q′)⁻¹ Q′*` (`landauProjectionOf_eq_gram`, from
`Matrix.landauProjectionOf_eq_one_sub`); read on the block chart it is torus invariant, and its
Bloch symbol at `p` is the projection orthogonal to the Landau vector `x_p = X̂_p`:
`‖R̂_p w‖² = ‖w‖² - |⟨x_p, w⟩|² / ‖x_p‖²` (`sum_norm_sq_blochSymbol_landau_mulVec`), with
`B̂ x_p = Q̂′*`, `B̂ = ∂̂*∂̂ + Q̂′*Q̂′` (`blochSymbol_landauB_mulVec_landauVector`).
-/

@[expose] public section

open Finset Matrix Complex ZMod Function

namespace LatticeGauge.Abelian

/-! ### Real matrices read on charts -/

section Chart

variable {α β γ δ ε ζ : Type*}

/-- **The complexification of a real matrix read on charts** `e`, `e'` of its rows and
columns. -/
noncomputable def chartMatrix (e : α ≃ γ) (e' : β ≃ δ) (T : Matrix α β ℝ) : Matrix γ δ ℂ :=
  (T.map Complex.ofRealHom).submatrix e.symm e'.symm

theorem chartMatrix_apply (e : α ≃ γ) (e' : β ≃ δ) (T : Matrix α β ℝ) (i : γ) (j : δ) :
    chartMatrix e e' T i j = (T (e.symm i) (e'.symm j) : ℂ) :=
  rfl

theorem chartMatrix_trans {γ' δ' : Type*} (e : α ≃ γ) (e' : β ≃ δ) (f : γ ≃ γ') (f' : δ ≃ δ')
    (T : Matrix α β ℝ) :
    chartMatrix (e.trans f) (e'.trans f') T = (chartMatrix e e' T).submatrix f.symm f'.symm :=
  rfl

theorem chartMatrix_mul [Fintype β] [Fintype δ] (e : α ≃ γ) (e' : β ≃ δ) (e'' : ε ≃ ζ)
    (A : Matrix α β ℝ) (B : Matrix β ε ℝ) :
    chartMatrix e e'' (A * B) = chartMatrix e e' A * chartMatrix e' e'' B := by
  rw [chartMatrix, chartMatrix, chartMatrix, Matrix.map_mul]
  exact (submatrix_mul_equiv _ _ _ e'.symm _).symm

theorem chartMatrix_transpose (e : α ≃ γ) (e' : β ≃ δ) (A : Matrix α β ℝ) :
    chartMatrix e' e Aᵀ = (chartMatrix e e' A)ᴴ := by
  ext i j
  simp [chartMatrix_apply, conjTranspose_apply, RCLike.star_def]

theorem chartMatrix_one [DecidableEq α] [DecidableEq γ] (e : α ≃ γ) :
    chartMatrix e e (1 : Matrix α α ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · simp [chartMatrix_apply, Matrix.one_apply, h]
  · simp [chartMatrix_apply, Matrix.one_apply, h]

theorem chartMatrix_add (e : α ≃ γ) (e' : β ≃ δ) (A B : Matrix α β ℝ) :
    chartMatrix e e' (A + B) = chartMatrix e e' A + chartMatrix e e' B := by
  ext i j
  simp [chartMatrix_apply]

theorem chartMatrix_sub (e : α ≃ γ) (e' : β ≃ δ) (A B : Matrix α β ℝ) :
    chartMatrix e e' (A - B) = chartMatrix e e' A - chartMatrix e e' B := by
  ext i j
  simp [chartMatrix_apply]

theorem chartMatrix_smul (e : α ≃ γ) (e' : β ≃ δ) (c : ℝ) (A : Matrix α β ℝ) :
    chartMatrix e e' (c • A) = (c : ℂ) • chartMatrix e e' A := by
  ext i j
  simp [chartMatrix_apply]

theorem chartMatrix_inv [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] (e : α ≃ γ)
    (A : Matrix α α ℝ) (hA : IsUnit A.det) :
    chartMatrix e e A⁻¹ = (chartMatrix e e A)⁻¹ := by
  have h1 : A⁻¹.map Complex.ofRealHom = (A.map Complex.ofRealHom)⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← Matrix.map_mul, nonsing_inv_mul A hA, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [chartMatrix, chartMatrix, h1, inv_submatrix_equiv]

theorem det_chartMatrix [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] (e : α ≃ γ)
    (A : Matrix α α ℝ) : (chartMatrix e e A).det = (A.det : ℂ) := by
  rw [chartMatrix, det_submatrix_equiv_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- **The complexified matrix of a real linear map acts by its complex extension**: if
`F' (↑f) = ↑(F f)` for real `f`, then `(toMatrix' F).map ↑ *ᵥ v = F' v`. -/
theorem map_ofRealHom_toMatrix'_mulVec [Fintype β] [DecidableEq β] {F : (β → ℝ) →ₗ[ℝ] α → ℝ}
    (F' : (β → ℂ) →ₗ[ℂ] α → ℂ)
    (hF : ∀ f : β → ℝ, F' (fun j ↦ (f j : ℂ)) = fun i ↦ (F f i : ℂ)) (v : β → ℂ) :
    (LinearMap.toMatrix' F).map Complex.ofRealHom *ᵥ v = F' v := by
  have h : (LinearMap.toMatrix' F).map Complex.ofRealHom = LinearMap.toMatrix' F' := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have e : (Pi.single j (1 : ℂ) : β → ℂ) =
        fun k ↦ ((Pi.single j (1 : ℝ) : β → ℝ) k : ℂ) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    rw [e, hF]
    rfl
  rw [h, LinearMap.toMatrix'_mulVec]

/-- **Translation-covariant maps have translation-invariant matrices**: if
`F (f ∘ τ) = F f ∘ τ'`, then `toMatrix' F (τ' i) (τ j) = toMatrix' F i j`. -/
theorem toMatrix'_apply_comp [Fintype β] [DecidableEq β] (F : (β → ℝ) →ₗ[ℝ] α → ℝ) (τ : β ≃ β)
    (τ' : α → α) (hF : ∀ f, F (f ∘ τ) = F f ∘ τ') (i : α) (j : β) :
    LinearMap.toMatrix' F (τ' i) (τ j) = LinearMap.toMatrix' F i j := by
  have h : (Pi.single (τ j) (1 : ℝ) : β → ℝ) ∘ τ = Pi.single j 1 := by
    funext k
    simp only [Function.comp_apply, Pi.single_apply, τ.injective.eq_iff]
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, ← h, hF]
  rfl

end Chart

/-! ### Charts on the block chart and torus invariance -/

section Invariance

variable {ι : Type*} [Fintype ι] {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {α β κ κ' : Type*}

omit [Fintype ι] in
/-- **Block-periodic real matrices are torus invariant on the block chart.** -/
theorem isTorusInvariant_chartMatrix (eα : α ≃ (ι → ZMod (ℓ * N)) × κ)
    (eβ : β ≃ (ι → ZMod (ℓ * N)) × κ') (T : Matrix α β ℝ)
    (hT : ∀ s x y i j, T (eα.symm (x + s, i)) (eβ.symm (y + s, j)) =
      T (eα.symm (x, i)) (eβ.symm (y, j))) :
    (chartMatrix (eα.trans (fineEquiv ℓ N ι κ)) (eβ.trans (fineEquiv ℓ N ι κ')) T).IsTorusInvariant
    := by
  rw [chartMatrix_trans]
  exact isTorusInvariant_submatrix_fineEquiv _ fun w x y i j ↦ by
    simp only [chartMatrix_apply, hT]

omit [Fintype ι] in
/-- **Coarse-fine block-periodic real matrices are torus invariant on the block chart.** -/
theorem isTorusInvariant_chartMatrix_right (eα : α ≃ (ι → ZMod N) × κ)
    (eβ : β ≃ (ι → ZMod (ℓ * N)) × κ') (T : Matrix α β ℝ)
    (hT : ∀ (w : ι → ZMod N) z y i j, T (eα.symm (z + w, i))
        (eβ.symm (y + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), j)) =
      T (eα.symm (z, i)) (eβ.symm (y, j))) :
    (chartMatrix eα (eβ.trans (fineEquiv ℓ N ι κ')) T).IsTorusInvariant := by
  have e : chartMatrix eα (eβ.trans (fineEquiv ℓ N ι κ')) T =
      (chartMatrix eα eβ T).submatrix id (fineEquiv ℓ N ι κ').symm := rfl
  rw [e]
  exact isTorusInvariant_submatrix_fineEquiv_right _ fun w z y i j ↦ by
    simp only [chartMatrix_apply, hT]

variable [DecidableEq ι]

/-- **The Bloch symbol of a block-periodic matrix on the fibre waves**: if `T` maps the fine
waves `e_P ⊗ a` to `e_P ⊗ S_P a`, then `T̂_p (f_{p,m} ⊗ a) = f_{p,m} ⊗ S_{P(p,m)} a`. -/
theorem blochSymbol_chartMatrix_mulVec_fibreWave [Fintype β] [Fintype κ']
    (eα : α ≃ (ι → ZMod (ℓ * N)) × κ) (eβ : β ≃ (ι → ZMod (ℓ * N)) × κ') (T : Matrix α β ℝ)
    (hT : (chartMatrix (eα.trans (fineEquiv ℓ N ι κ))
      (eβ.trans (fineEquiv ℓ N ι κ')) T).IsTorusInvariant)
    (S : (ι → ZMod (ℓ * N)) → (κ' → ℂ) → κ → ℂ)
    (hS : ∀ P a, T.map Complex.ofRealHom *ᵥ
      (fun j ↦ torusChar (ℓ * N) P (eβ j).1 * a (eβ j).2) =
        fun i ↦ torusChar (ℓ * N) P (eα i).1 * S P a (eα i).2)
    (p : ι → ZMod N) (m : ι → ZMod ℓ) (a : κ' → ℂ) :
    (chartMatrix (eα.trans (fineEquiv ℓ N ι κ)) (eβ.trans (fineEquiv ℓ N ι κ')) T).blochSymbol p
        *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 * S (classMomentum ℓ N p m) a ri.2 := by
  refine hT.blochSymbol_mulVec_eq ?_
  have hin : blochWave p (fun ri : (ι → ZMod ℓ) × κ' ↦ fibreWave ℓ N p m ri.1 * a ri.2) ∘
      (eβ.trans (fineEquiv ℓ N ι κ')) =
      fun j ↦ torusChar (ℓ * N) (classMomentum ℓ N p m) (eβ j).1 * a (eβ j).2 := by
    funext j
    exact blochWave_fibreWave p m a (eβ j).1 (eβ j).2
  rw [chartMatrix, submatrix_mulVec_equiv, Equiv.symm_symm, hin, hS]
  funext ri
  obtain ⟨i, rfl⟩ := (eα.trans (fineEquiv ℓ N ι κ)).surjective ri
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact (blochWave_fibreWave p m (S (classMomentum ℓ N p m) a) (eα i).1 (eα i).2).symm

/-- **The Bloch symbol of a coarse-fine block-periodic matrix on the fibre waves**: if `T` maps
the fine waves `e_{P(p,m)} ⊗ a` to `e_p ⊗ S_{P(p,m)} a`, then
`T̂_p (f_{p,m} ⊗ a) = S_{P(p,m)} a`. -/
theorem blochSymbol_chartMatrix_mulVec_fibreWave_right [Fintype β] [Fintype κ']
    (eα : α ≃ (ι → ZMod N) × κ)
    (eβ : β ≃ (ι → ZMod (ℓ * N)) × κ') (T : Matrix α β ℝ)
    (hT : (chartMatrix eα (eβ.trans (fineEquiv ℓ N ι κ')) T).IsTorusInvariant)
    (S : (ι → ZMod (ℓ * N)) → (κ' → ℂ) → κ → ℂ)
    (hS : ∀ p m a, T.map Complex.ofRealHom *ᵥ
      (fun j ↦ torusChar (ℓ * N) (classMomentum ℓ N p m) (eβ j).1 * a (eβ j).2) =
        fun i ↦ torusChar N p (eα i).1 * S (classMomentum ℓ N p m) a (eα i).2)
    (p : ι → ZMod N) (m : ι → ZMod ℓ) (a : κ' → ℂ) :
    (chartMatrix eα (eβ.trans (fineEquiv ℓ N ι κ')) T).blochSymbol p
        *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) = S (classMomentum ℓ N p m) a := by
  refine hT.blochSymbol_mulVec_eq ?_
  have hin : blochWave p (fun ri : (ι → ZMod ℓ) × κ' ↦ fibreWave ℓ N p m ri.1 * a ri.2) ∘
      (eβ.trans (fineEquiv ℓ N ι κ')) =
      fun j ↦ torusChar (ℓ * N) (classMomentum ℓ N p m) (eβ j).1 * a (eβ j).2 := by
    funext j
    exact blochWave_fibreWave p m a (eβ j).1 (eβ j).2
  rw [chartMatrix, submatrix_mulVec_equiv, Equiv.symm_symm, hin, hS]
  funext zi
  obtain ⟨i, rfl⟩ := eα.surjective zi
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end Invariance

/-! ### The operators on plane waves -/

section Waves

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

theorem torusChar_nsmul_single (P : ι → ZMod M) (μ : ι) (t : ℕ) :
    torusChar M P (t • Pi.single μ 1) = ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) ^ t := by
  have h := torusChar_add_nsmul_single P 0 μ t
  rwa [zero_add, torusChar_zero_right, one_mul] at h

variable (ι M) in
/-- The gradient of complex fields on the torus `(ℤ/M)^ι`. -/
def complexGradient : ((ι → ZMod M) → ℂ) →ₗ[ℂ] LatticeLink (ι → ZMod M) ι → ℂ where
  toFun χ l := χ (l.site + Pi.single l.dir 1) - χ l.site
  map_add' χ ψ := by funext l; simp only [Pi.add_apply]; ring
  map_smul' c χ := by funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem gradient_map_ofRealHom_mulVec (v : (ι → ZMod M) → ℂ) :
    (LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1))).map
      Complex.ofRealHom *ᵥ v = complexGradient ι M v :=
  map_ofRealHom_toMatrix'_mulVec _ (fun f ↦ by
    funext l
    simp [complexGradient, gradient_apply, LatticeLink.target]) v

/-- **The gradient of a plane wave**: `∇ (e_P c) (x, μ) = e_P(x) σ_μ(P) c`. -/
theorem complexGradient_torusChar_mul (P : ι → ZMod M) (c : ℂ)
    (l : LatticeLink (ι → ZMod M) ι) :
    complexGradient ι M (fun x ↦ torusChar M P x * c) l =
      torusChar M P l.site * (gradSymbol P l.dir * c) := by
  simp only [complexGradient, LinearMap.coe_mk, AddHom.coe_mk, gradSymbol, torusChar_add_single]
  ring

variable (ι M) in
/-- The curl of complex fields on the torus `(ℤ/M)^ι`. -/
def complexCurl : (LatticeLink (ι → ZMod M) ι → ℂ) →ₗ[ℂ] LatticePlaquette (ι → ZMod M) ι → ℂ where
  toFun A p := A ⟨p.site, p.dir1⟩ + A ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
    A ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - A ⟨p.site, p.dir2⟩
  map_add' A B := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c A := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem curlMatrix_map_ofRealHom_mulVec (A : LatticeLink (ι → ZMod M) ι → ℂ) :
    (curlMatrix ι M).map Complex.ofRealHom *ᵥ A = complexCurl ι M A :=
  map_ofRealHom_toMatrix'_mulVec _ (fun f ↦ by
    funext p
    simp [complexCurl, curl_apply]) A

/-- **The curl of a polarized plane wave**:
`curl (e_P ⊗ a)(x; μ < ν) = e_P(x) (σ_μ a_ν - σ_ν a_μ)`. -/
theorem complexCurl_torusChar_mul (P : ι → ZMod M) (a : ι → ℂ)
    (p : LatticePlaquette (ι → ZMod M) ι) :
    complexCurl ι M (fun l ↦ torusChar M P l.site * a l.dir) p =
      torusChar M P p.site * (gradSymbol P p.dir1 * a p.dir2 - gradSymbol P p.dir2 * a p.dir1) := by
  simp only [complexCurl, LinearMap.coe_mk, AddHom.coe_mk, gradSymbol, torusChar_add_single]
  ring

end Waves

section Averages

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- The centre of the block `z` is the corner `ℓ z` plus `⌊ℓ/2⌋` in every direction. -/
theorem torusBlockCenter_eq (z : ι → ZMod N) :
    torusBlockCenter ℓ N z =
      (piBlockEquiv ℓ N ι).symm (z, 0) + fun _ ↦ ((ℓ / 2 : ℕ) : ZMod (ℓ * N)) := by
  funext μ
  simp only [torusBlockCenter, Pi.add_apply, piBlockEquiv_symm_apply, blockEquiv_symm_apply,
    Pi.zero_apply, ZMod.val_zero, add_zero, Nat.cast_add]

omit [Fintype ι] [LinearOrder ι] in
/-- A coarse translation moves the block centres by `ℓ w`. -/
theorem torusBlockCenter_add (z w : ι → ZMod N) :
    torusBlockCenter ℓ N (z + w) =
      torusBlockCenter ℓ N z + fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N)) := by
  rw [torusBlockCenter_eq, torusBlockCenter_eq, piBlockEquiv_symm_add]
  abel

variable (ℓ N) in
/-- The straight-line average of complex fields, `torusLineAverage` with complex values. -/
noncomputable def complexLineAverage :
    (LatticeLink (ι → ZMod (ℓ * N)) ι → ℂ) →ₗ[ℂ] LatticeLink (ι → ZMod N) ι → ℂ where
  toFun A c := ∑ n ∈ blockOffsets ℓ, ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ * ∑ t ∈ range ℓ,
    A ⟨torusBlockCenter ℓ N c.site + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single c.dir 1, c.dir⟩
  map_add' A B := by
    funext c
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' z A := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun n _ ↦ sum_congr rfl fun t _ ↦ by ring

variable (ℓ N) in
/-- The block mean of complex fields, `torusSiteAverage` with complex values. -/
noncomputable def complexSiteAverage :
    ((ι → ZMod (ℓ * N)) → ℂ) →ₗ[ℂ] (ι → ZMod N) → ℂ where
  toFun χ z := ∑ n ∈ blockOffsets ℓ, ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ *
    χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1)
  map_add' χ ψ := by
    funext z
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' c χ := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring

theorem lineAverage_map_ofRealHom_mulVec (A : LatticeLink (ι → ZMod (ℓ * N)) ι → ℂ) :
    (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)).map Complex.ofRealHom *ᵥ A =
      complexLineAverage ℓ N A :=
  map_ofRealHom_toMatrix'_mulVec _ (fun f ↦ by
    funext c
    simp only [complexLineAverage, LinearMap.coe_mk, AddHom.coe_mk, torusLineAverage_apply,
      pathSum_replicate, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_natCast]) A

theorem siteAverage_map_ofRealHom_mulVec (χ : (ι → ZMod (ℓ * N)) → ℂ) :
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)).map Complex.ofRealHom *ᵥ χ =
      complexSiteAverage ℓ N χ :=
  map_ofRealHom_toMatrix'_mulVec _ (fun f ↦ by
    funext z
    simp only [complexSiteAverage, LinearMap.coe_mk, AddHom.coe_mk, torusSiteAverage_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast]) χ

/-- `e_P` at a site of the block `z` with offset `n` from the centre:
`e_P(ℓ z + ⌊ℓ/2⌋ + n) = e_{P mod N}(z) e_P(⌊ℓ/2⌋ + n)`. -/
theorem torusChar_torusBlockCenter_add (P : ι → ZMod (ℓ * N)) (z : ι → ZMod N)
    (n : ι → ℤ) :
    torusChar (ℓ * N) P (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1) =
      torusChar N (fun μ ↦ coarseMomentum ℓ N (P μ)) z *
        torusChar (ℓ * N) P
          ((fun _ ↦ ((ℓ / 2 : ℕ) : ZMod (ℓ * N))) + ∑ ν, n ν • Pi.single ν 1) := by
  rw [torusBlockCenter_eq, add_assoc, torusChar_add_right, torusChar_piBlockEquiv_symm]
  have h0 : (fun μ ↦ (((0 : ι → ZMod ℓ) μ).val : ZMod (ℓ * N))) = 0 := by
    funext μ
    simp
  rw [h0, torusChar_zero_right, mul_one]

/-- **The straight-line average of a polarized plane wave**:
`Q (e_P ⊗ a)(z, μ) = e_{P mod N}(z) U(P) V_μ(P) a_μ`. -/
theorem complexLineAverage_torusChar_mul (P : ι → ZMod (ℓ * N)) (a : ι → ℂ)
    (c : LatticeLink (ι → ZMod N) ι) :
    complexLineAverage ℓ N (fun l ↦ torusChar (ℓ * N) P l.site * a l.dir) c =
      torusChar N (fun μ ↦ coarseMomentum ℓ N (P μ)) c.site *
        (boxSymbol ℓ P * segmentSymbol ℓ P c.dir * a c.dir) := by
  calc complexLineAverage ℓ N (fun l ↦ torusChar (ℓ * N) P l.site * a l.dir) c
      = ∑ n ∈ blockOffsets ℓ, (((ℓ : ℂ) ^ Fintype.card ι)⁻¹ *
          torusChar N (fun μ ↦ coarseMomentum ℓ N (P μ)) c.site * a c.dir) *
          torusChar (ℓ * N) P ((fun _ ↦ ((ℓ / 2 : ℕ) : ZMod (ℓ * N))) + ∑ ν, n ν • Pi.single ν 1) *
          ∑ t ∈ range ℓ, ((AddChar.zmod (ℓ * N) (P c.dir) 1 : Circle) : ℂ) ^ t := by
        simp only [complexLineAverage, LinearMap.coe_mk, AddHom.coe_mk]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [torusChar_add_right, torusChar_torusBlockCenter_add, torusChar_nsmul_single]
        ring
    _ = torusChar N (fun μ ↦ coarseMomentum ℓ N (P μ)) c.site *
          (boxSymbol ℓ P * segmentSymbol ℓ P c.dir * a c.dir) := by
        rw [← sum_mul, ← mul_sum, boxSymbol_eq_sum, segmentSymbol]
        ring

/-- **The block mean of a plane wave**: `Q′ (e_P c)(z) = e_{P mod N}(z) U(P) c`. -/
theorem complexSiteAverage_torusChar_mul (P : ι → ZMod (ℓ * N)) (c : ℂ) (z : ι → ZMod N) :
    complexSiteAverage ℓ N (fun x ↦ torusChar (ℓ * N) P x * c) z =
      torusChar N (fun μ ↦ coarseMomentum ℓ N (P μ)) z * (boxSymbol ℓ P * c) := by
  simp only [complexSiteAverage, LinearMap.coe_mk, AddHom.coe_mk,
    torusChar_torusBlockCenter_add, boxSymbol_eq_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun n _ ↦ by ring

end Averages

/-! ### The operators on the block chart -/

section Operators

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ℓ N ι) in
/-- The links of the fine torus on the block chart, `(x, μ) ↦ (⌊x / ℓ⌋, (x mod ℓ, μ))`. -/
def blockLinkChart : LatticeLink (ι → ZMod (ℓ * N)) ι ≃ (ι → ZMod N) × ((ι → ZMod ℓ) × ι) :=
  LatticeLink.equivProd.trans (fineEquiv ℓ N ι ι)

variable (ℓ N ι) in
/-- The sites of the fine torus on the block chart, `x ↦ (⌊x / ℓ⌋, (x mod ℓ, ()))`. -/
def blockSiteChart : (ι → ZMod (ℓ * N)) ≃ (ι → ZMod N) × ((ι → ZMod ℓ) × Unit) :=
  (Equiv.prodPUnit _).symm.trans (fineEquiv ℓ N ι Unit)

variable (N ι) in
/-- The sites of the coarse torus with the one-point fibre. -/
def coarseSiteChart : (ι → ZMod N) ≃ (ι → ZMod N) × Unit :=
  (Equiv.prodPUnit _).symm

variable (ℓ N ι) in
/-- The plaquettes of the fine torus on the block chart. -/
def blockPlaquetteChart : LatticePlaquette (ι → ZMod (ℓ * N)) ι ≃
    (ι → ZMod N) × ((ι → ZMod ℓ) × {p : ι × ι // p.1 < p.2}) :=
  LatticePlaquette.equivProd.trans (fineEquiv ℓ N ι _)

theorem isTorusInvariant_chartGradient :
    (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
        (Pi.single · 1)))).IsTorusInvariant :=
  isTorusInvariant_chartMatrix LatticeLink.equivProd (Equiv.prodPUnit _).symm _ fun s x y i _ ↦
    toMatrix'_apply_comp (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))
      (Equiv.addRight s) (fun l ↦ ⟨l.site + s, l.dir⟩) (fun f ↦ by
        funext l
        simp only [Function.comp_apply, gradient_apply, LatticeLink.target, Equiv.coe_addRight]
        rw [add_right_comm]) ⟨x, i⟩ y

theorem isTorusInvariant_chartCurl :
    (chartMatrix (blockPlaquetteChart ℓ N ι) (blockLinkChart ℓ N ι)
      (curlMatrix ι (ℓ * N))).IsTorusInvariant :=
  isTorusInvariant_chartMatrix LatticePlaquette.equivProd LatticeLink.equivProd _ fun s x y i j ↦
    toMatrix'_apply_comp (curl (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))
      (LatticeLink.congr (Equiv.addRight s) (Equiv.refl ι))
      (fun q ↦ ⟨q.site + s, q.dir1, q.dir2, q.dir1_lt_dir2⟩) (fun f ↦ by
        funext q
        simp only [Function.comp_apply, curl_apply, LatticeLink.congr_apply, Equiv.coe_addRight,
          Equiv.refl_apply]
        rw [add_right_comm q.site s, add_right_comm q.site s]) ⟨x, i.1.1, i.1.2, i.2⟩ ⟨y, j⟩

theorem isTorusInvariant_chartLineAverage :
    (chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))).IsTorusInvariant :=
  isTorusInvariant_chartMatrix_right LatticeLink.equivProd LatticeLink.equivProd _
    fun w z y i j ↦ toMatrix'_apply_comp (torusLineAverage (ι := ι) ℓ N)
      (LatticeLink.congr (Equiv.addRight fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N)))
        (Equiv.refl ι)) (fun c ↦ ⟨c.site + w, c.dir⟩) (fun f ↦ by
        funext c
        simp only [Function.comp_apply, torusLineAverage_apply, pathSum_replicate,
          LatticeLink.congr_apply, Equiv.coe_addRight, Equiv.refl_apply, torusBlockCenter_add]
        refine sum_congr rfl fun n _ ↦ ?_
        congr 1
        refine sum_congr rfl fun t _ ↦ ?_
        congr 2
        abel) ⟨z, i⟩ ⟨y, j⟩

theorem isTorusInvariant_chartSiteAverage :
    (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))).IsTorusInvariant :=
  isTorusInvariant_chartMatrix_right (coarseSiteChart N ι) (Equiv.prodPUnit _).symm _
    fun w z y _ _ ↦ toMatrix'_apply_comp (torusSiteAverage (ι := ι) ℓ N)
      (Equiv.addRight fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))) (fun z ↦ z + w) (fun f ↦ by
        funext z
        simp only [Function.comp_apply, torusSiteAverage_apply, Equiv.coe_addRight,
          torusBlockCenter_add]
        refine sum_congr rfl fun n _ ↦ ?_
        congr 2
        abel) z y

/-- **The Bloch symbol of the gradient**: `∂̂_p (f_{p,m} ⊗ a) = f_{p,m} ⊗ σ(P(p, m)) a`. -/
theorem blochSymbol_chartGradient_fibreWave (p : ι → ZMod N) (m : ι → ZMod ℓ) (a : Unit → ℂ) :
    (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))).blochSymbol
        p *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 * (gradSymbol (classMomentum ℓ N p m) ri.2 * a ()) :=
  blochSymbol_chartMatrix_mulVec_fibreWave LatticeLink.equivProd (Equiv.prodPUnit _).symm _
    isTorusInvariant_chartGradient (fun P a μ ↦ gradSymbol P μ * a ()) (fun P a ↦ by
      rw [gradient_map_ofRealHom_mulVec]
      funext l
      exact complexGradient_torusChar_mul P (a ()) l) p m a

/-- **The Bloch symbol of the curl**:
`d̂_p (f_{p,m} ⊗ a) = f_{p,m} ⊗ (σ_μ a_ν - σ_ν a_μ)_{μ < ν}`, `σ = σ(P(p, m))`. -/
theorem blochSymbol_chartCurl_fibreWave (p : ι → ZMod N) (m : ι → ZMod ℓ) (a : ι → ℂ) :
    (chartMatrix (blockPlaquetteChart ℓ N ι) (blockLinkChart ℓ N ι)
      (curlMatrix ι (ℓ * N))).blochSymbol p *ᵥ (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p m ri.1 *
        (gradSymbol (classMomentum ℓ N p m) ri.2.1.1 * a ri.2.1.2 -
          gradSymbol (classMomentum ℓ N p m) ri.2.1.2 * a ri.2.1.1) :=
  blochSymbol_chartMatrix_mulVec_fibreWave LatticePlaquette.equivProd LatticeLink.equivProd _
    isTorusInvariant_chartCurl
    (fun P a q ↦ gradSymbol P q.1.1 * a q.1.2 - gradSymbol P q.1.2 * a q.1.1) (fun P a ↦ by
      rw [curlMatrix_map_ofRealHom_mulVec]
      funext q
      exact complexCurl_torusChar_mul P a q) p m a

/-- **The Bloch symbol of the straight-line average**:
`Q̂_p (f_{p,m} ⊗ a) = (U(P) V_μ(P) a_μ)_μ`, `P = P(p, m)`. -/
theorem blochSymbol_chartLineAverage_fibreWave (p : ι → ZMod N) (m : ι → ZMod ℓ) (a : ι → ℂ) :
    (chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))).blochSymbol p *ᵥ
        (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun μ ↦ boxSymbol ℓ (classMomentum ℓ N p m) * segmentSymbol ℓ (classMomentum ℓ N p m) μ *
        a μ :=
  blochSymbol_chartMatrix_mulVec_fibreWave_right LatticeLink.equivProd LatticeLink.equivProd _
    isTorusInvariant_chartLineAverage (fun P a μ ↦ boxSymbol ℓ P * segmentSymbol ℓ P μ * a μ)
    (fun p m a ↦ by
      simp only [LatticeLink.equivProd_apply]
      rw [lineAverage_map_ofRealHom_mulVec]
      funext c
      rw [complexLineAverage_torusChar_mul]
      simp only [coarseMomentum_classMomentum]) p m a

/-- **The Bloch symbol of the block mean**: `Q̂′_p (f_{p,m} ⊗ a) = U(P(p, m)) a`. -/
theorem blochSymbol_chartSiteAverage_fibreWave (p : ι → ZMod N) (m : ι → ZMod ℓ)
    (a : Unit → ℂ) :
    (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))).blochSymbol p *ᵥ
        (fun ri ↦ fibreWave ℓ N p m ri.1 * a ri.2) =
      fun _ ↦ boxSymbol ℓ (classMomentum ℓ N p m) * a () :=
  blochSymbol_chartMatrix_mulVec_fibreWave_right (coarseSiteChart N ι) (Equiv.prodPUnit _).symm
    _ isTorusInvariant_chartSiteAverage (fun P a _ ↦ boxSymbol ℓ P * a ())
    (fun p m a ↦ by
      simp only [coarseSiteChart, Equiv.prodPUnit_symm_apply]
      rw [siteAverage_map_ofRealHom_mulVec]
      funext z
      rw [complexSiteAverage_torusChar_mul]
      simp only [coarseMomentum_classMomentum]) p m a

end Operators

/-! ### The Gram projection of one vector -/

section Gram

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Gram projection of one vector**: `(1 - X (X* X)⁻¹ X*) w = w - (⟨x, w⟩ / ⟨x, x⟩) x` for
the column `x` of `X`. -/
theorem one_sub_gram_mulVec (X : Matrix n Unit ℂ) (w : n → ℂ) :
    (1 - X * (Xᴴ * X)⁻¹ * Xᴴ) *ᵥ w =
      w - ((star (fun i ↦ X i ()) ⬝ᵥ w) / (star (fun i ↦ X i ()) ⬝ᵥ fun i ↦ X i ())) •
        fun i ↦ X i () := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, inv_subsingleton]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fintype.sum_unique,
    diagonal_apply_eq, conjTranspose_apply, Matrix.mul_apply, Ring.inverse_eq_inv', Pi.star_apply,
    PUnit.default_eq_unit]
  ring

omit [DecidableEq n] in
/-- **The norm after removing one direction**:
`‖w - (⟨x, w⟩ / ⟨x, x⟩) x‖² = ‖w‖² - |⟨x, w⟩|² / ‖x‖²`. -/
theorem sum_norm_sq_sub_smul (x w : n → ℂ) :
    ∑ i, ‖(w - ((star x ⬝ᵥ w) / (star x ⬝ᵥ x)) • x) i‖ ^ 2 =
      ∑ i, ‖w i‖ ^ 2 - ‖star x ⬝ᵥ w‖ ^ 2 / ∑ i, ‖x i‖ ^ 2 := by
  set a := star x ⬝ᵥ w with ha_def
  set s := ∑ i, ‖x i‖ ^ 2 with hs_def
  have hxx : star x ⬝ᵥ x = (s : ℂ) := star_dotProduct_self_eq x
  have hwx : star w ⬝ᵥ x = star a := star_dotProduct w x
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hnorm : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj a
  have key : star (w - (a / (s : ℂ)) • x) ⬝ᵥ (w - (a / (s : ℂ)) • x) =
      star w ⬝ᵥ w - ((‖a‖ ^ 2 / s : ℝ) : ℂ) := by
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hxx, hwx, ← ha_def]
    rcases eq_or_ne s 0 with hs | hs
    · simp [hs]
    · have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
      rw [star_div₀, hstar, Complex.ofReal_div, ← hnorm]
      simp only [smul_eq_mul]
      field_simp
      ring
  rw [hxx, ← re_star_dotProduct_self, key, map_sub, re_star_dotProduct_self,
    RCLike.re_to_complex, Complex.ofReal_re]

end Gram

/-! ### The Landau projection on the block chart -/

section Landau

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ℓ N ι) in
/-- **The Landau form of potentials** `B = ∂*∂ + Q′*Q′`. -/
noncomputable def landauB : Matrix (ι → ZMod (ℓ * N)) (ι → ZMod (ℓ * N)) ℝ :=
  (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ *
      LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)) +
    (1 : ℝ) • ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ *
      LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))

variable (ℓ N ι) in
/-- **The Landau vectors** `X = B⁻¹ Q′*`: the columns span the complement of the Landau gauge. -/
noncomputable def landauVectors : Matrix (ι → ZMod (ℓ * N)) (ι → ZMod N) ℝ :=
  (landauB ℓ N ι)⁻¹ * (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ

theorem posDef_landauB : (landauB ℓ N ι).PosDef :=
  posDef_transpose_mul_add_smul_transpose_mul isAveragedComplex_torusLineAverage.eq_zero one_pos

theorem isUnit_det_landauB : IsUnit (landauB ℓ N ι).det :=
  (posDef_landauB (ℓ := ℓ) (N := N) (ι := ι)).det_pos.ne'.isUnit

theorem transpose_inv_landauB : ((landauB ℓ N ι)⁻¹)ᵀ = (landauB ℓ N ι)⁻¹ := by
  have h := (posDef_landauB (ℓ := ℓ) (N := N) (ι := ι)).isHermitian.inv
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem injective_mulVec_landauVectors : Injective (landauVectors ℓ N ι).mulVec := fun v w h ↦ by
  have hB' : Injective ((landauB ℓ N ι)⁻¹).mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (isUnit_nonsing_inv_det _ isUnit_det_landauB))
  have h' := hB' (by simpa only [landauVectors, ← mulVec_mulVec] using h)
  rw [mulVec_transpose, mulVec_transpose] at h'
  exact injective_vecMul_toMatrix' torusSiteAverage_surjective h'

theorem isUnit_det_landauGram :
    IsUnit ((landauVectors ℓ N ι)ᵀ * landauVectors ℓ N ι).det := by
  have h := PosDef.conjTranspose_mul_self (landauVectors ℓ N ι) injective_mulVec_landauVectors
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_pos.ne'.isUnit

/-- **The Landau projection is the Gram projection of the Landau vectors**:
`R = 1 - X (Xᵀ X)⁻¹ Xᵀ` (T. Bałaban, CMP 99 (1985), 389, (3.25), with `a = 1`). -/
theorem landauProjectionOf_eq_gram :
    landauProjectionOf
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)) =
      1 - landauVectors ℓ N ι * ((landauVectors ℓ N ι)ᵀ * landauVectors ℓ N ι)⁻¹ *
        (landauVectors ℓ N ι)ᵀ := by
  have hXt : (landauVectors ℓ N ι)ᵀ =
      LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N) * (landauB ℓ N ι)⁻¹ := by
    rw [landauVectors, transpose_mul, transpose_transpose, transpose_inv_landauB]
  rw [Matrix.landauProjectionOf_eq_one_sub _ _ isAveragedComplex_torusLineAverage.eq_zero
    (injective_vecMul_toMatrix' torusSiteAverage_surjective) one_pos, hXt]
  simp only [landauVectors, landauB, Matrix.mul_assoc]

/-! The Landau projection on the block chart. -/

theorem chartMatrix_landauB :
    chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauB ℓ N ι) =
      (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))))ᴴ *
        chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))) +
      (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)))ᴴ *
        chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)) := by
  rw [landauB, chartMatrix_add, chartMatrix_mul _ (blockLinkChart ℓ N ι), chartMatrix_transpose,
    chartMatrix_smul, chartMatrix_mul _ (coarseSiteChart N ι),
    chartMatrix_transpose, Complex.ofReal_one, one_smul]

theorem chartMatrix_landauVectors :
    chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι) (landauVectors ℓ N ι) =
      (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauB ℓ N ι))⁻¹ *
        (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)))ᴴ := by
  rw [landauVectors, chartMatrix_mul _ (blockSiteChart ℓ N ι),
    chartMatrix_inv _ _ isUnit_det_landauB, chartMatrix_transpose]

theorem isTorusInvariant_chartLandauB :
    (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauB ℓ N ι)).IsTorusInvariant
    := by
  rw [chartMatrix_landauB]
  exact (isTorusInvariant_chartGradient.conjTranspose.mul isTorusInvariant_chartGradient).add
    (isTorusInvariant_chartSiteAverage.conjTranspose.mul isTorusInvariant_chartSiteAverage)

theorem isTorusInvariant_chartLandauVectors :
    (chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
      (landauVectors ℓ N ι)).IsTorusInvariant := by
  rw [chartMatrix_landauVectors]
  exact isTorusInvariant_chartLandauB.inv.mul isTorusInvariant_chartSiteAverage.conjTranspose

theorem isUnit_det_chartLandauB :
    IsUnit (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauB ℓ N ι)).det := by
  rw [det_chartMatrix]
  exact (Complex.ofReal_ne_zero.2 (isUnit_det_landauB (ℓ := ℓ) (N := N) (ι := ι)).ne_zero).isUnit

theorem isUnit_det_chartLandauGram :
    IsUnit ((chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
      (landauVectors ℓ N ι))ᴴ * chartMatrix (blockSiteChart ℓ N ι)
        (coarseSiteChart N ι) (landauVectors ℓ N ι)).det := by
  rw [← chartMatrix_transpose, ← chartMatrix_mul, det_chartMatrix]
  exact (Complex.ofReal_ne_zero.2 (isUnit_det_landauGram (ℓ := ℓ) (N := N) (ι := ι)).ne_zero).isUnit

/-- **The Landau projection on the block chart** is the Gram projection of the chart Landau
vectors `X̃`: `R̃ = 1 - X̃ (X̃* X̃)⁻¹ X̃*`. -/
theorem chartMatrix_landauProjectionOf :
    chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauProjectionOf
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))) =
      1 - chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι) *
        ((chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι))ᴴ * chartMatrix (blockSiteChart ℓ N ι)
            (coarseSiteChart N ι) (landauVectors ℓ N ι))⁻¹ *
        (chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι))ᴴ := by
  rw [landauProjectionOf_eq_gram, chartMatrix_sub, chartMatrix_one,
    chartMatrix_mul _ (coarseSiteChart N ι),
    chartMatrix_mul _ (coarseSiteChart N ι),
    chartMatrix_inv _ _ isUnit_det_landauGram, chartMatrix_mul _ (blockSiteChart ℓ N ι),
    chartMatrix_transpose]

theorem isTorusInvariant_chartLandauProjectionOf :
    (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauProjectionOf
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)))).IsTorusInvariant := by
  rw [chartMatrix_landauProjectionOf]
  have hX := isTorusInvariant_chartLandauVectors (ℓ := ℓ) (N := N) (ι := ι)
  exact isTorusInvariant_one.sub ((hX.mul (hX.conjTranspose.mul hX).inv).mul hX.conjTranspose)

/-- **The Bloch symbol of the Landau projection**: at the coarse momentum `p` it is the Gram
projection of the Bloch symbol `X̂_p` of the Landau vectors. -/
theorem blochSymbol_chartLandauProjectionOf (p : ι → ZMod N) :
    (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauProjectionOf
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)))).blochSymbol p =
      1 - (chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι)).blochSymbol p *
        (((chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι)).blochSymbol p)ᴴ *
          (chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
            (landauVectors ℓ N ι)).blochSymbol p)⁻¹ *
        ((chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι)).blochSymbol p)ᴴ := by
  have hX := isTorusInvariant_chartLandauVectors (ℓ := ℓ) (N := N) (ι := ι)
  have hG := hX.conjTranspose.mul hX
  rw [chartMatrix_landauProjectionOf, blochSymbol_sub, blochSymbol_one,
    (hX.mul hG.inv).blochSymbol_mul, hX.blochSymbol_mul,
    hG.blochSymbol_inv isUnit_det_chartLandauGram, hX.conjTranspose.blochSymbol_mul,
    hX.blochSymbol_conjTranspose]

/-- **The Landau vector equation**: `B̂_p X̂_p = Q̂′_p*`, `B̂ = ∂̂*∂̂ + Q̂′*Q̂′`. -/
theorem blochSymbol_landauB_mul_landauVectors (p : ι → ZMod N) :
    (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (landauB ℓ N ι)).blochSymbol p *
        (chartMatrix (blockSiteChart ℓ N ι) (coarseSiteChart N ι)
          (landauVectors ℓ N ι)).blochSymbol p =
      ((chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))).blochSymbol p)ᴴ := by
  rw [← isTorusInvariant_chartLandauB.blochSymbol_mul, chartMatrix_landauVectors,
    ← Matrix.mul_assoc, mul_nonsing_inv _ isUnit_det_chartLandauB, Matrix.one_mul,
    isTorusInvariant_chartSiteAverage.blochSymbol_conjTranspose]

end Landau

end LatticeGauge.Abelian
