/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LayerChain
public import GibbsMeasure.Model.LatticeGauge.TorusTransfer
public import GibbsMeasure.Model.LatticeGauge.WilsonConvolution
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.OrthogonalFeatureLimit
public import GibbsMeasure.Model.LatticeGauge.SmearedAction

/-!
# The Wilson chain perturbed at anchored blocks

YM4/LP §5 (`YM4/LP/YM4_LP.tex` L748–803, upstream `58f1e2e`): the transfer kernel of a layered
Wilson lattice, perturbed at finitely many anchored spatial blocks, and the contraction bound
(eq:lp-transfer-contraction) for it.

* `transportedPair e i₀ bond U`: on the bonds `bond b` of a block, the array `U (bond b)` and the
  upper array transported back by the time links at its endpoints,
  `U⟨x, i₀⟩ U⟨x + e i₀, μ⟩ U⟨x + e μ, i₀⟩⁻¹` — LP's two arrays "compared after transporting the
  upper one by the intervening time links" (L776–777). The time-like plaquette over `bond b` has the
  holonomy `(upper) (lower)⁻¹`. It commutes with lattice isometries
  (`transportedPair_comp_linkEquiv_symm`) and on the layered lattice is the pair
  `(u_t, v_t · u_{t+1})` of `LayerChain` (`transportedPair_layerGlue`).
* `hasOrthogonalFeatureLimit_prod_bondWeight`: the Wilson block kernel
  `∏_b e^{β Re tr ρ(y_b x_b⁻¹)}` (LP's `C_𝓑`, L704–708, up to a constant) is an orthogonal feature
  limit of itself.
* `hasOrthogonalFeatureLimit_anchored`: for a block kernel `K` which is an orthogonal feature limit
  over `C_𝓑` and disjoint copies `e s` of the block in a layer, the time-step kernels with `K` at
  the copies switched on at a step and `C_𝓑` elsewhere are an orthogonal feature limit over the
  Wilson kernel of the whole layer (LP's `Ξ_j`, "the tensor product of the inserted contractions and
  identities on the other bonds", L786–788).
* `abs_integral_mul_prod_anchored_le` (**the contraction bound (eq:lp-transfer-contraction)
  L796–800 on the layered lattice**): for a ratio `F = K / C_𝓑`,
  `|∫ ∏_q e^{β Re tr ρ(V_q)} ∏_{a ∈ A} F(pair_a V) dV| ≤ ∫ ∏_q e^{β Re tr ρ(V_q)} dV`, every anchor
  `a = (t, s)` reading the copy `e s` of the block across the time step `t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace LatticeGauge

/-! ### The two arrays of a block across a time step -/

section Pair

variable {X ι G B : Type*} [Group G]

/-- **The two arrays of a block across a time step** (YM4/LP L776–777): on the bonds `bond b`, the
array `U (bond b)` and the upper array `U (bond b + e i₀)` transported back by the time links at its
endpoints, `U⟨x, i₀⟩ U⟨x + e i₀, μ⟩ U⟨x + e μ, i₀⟩⁻¹` (`x`, `μ` the site and direction of
`bond b`). -/
def transportedPair [Add X] (e : ι → X) (i₀ : ι) (bond : B → LatticeLink X ι)
    (U : LatticeLink X ι → G) : (B → G) × (B → G) :=
  (fun b ↦ U (bond b), fun b ↦ U ⟨(bond b).site, i₀⟩ * U ⟨(bond b).site + e i₀, (bond b).dir⟩ *
    (U ⟨(bond b).site + e (bond b).dir, i₀⟩)⁻¹)

theorem measurable_transportedPair [Add X] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (e : ι → X) (i₀ : ι) (bond : B → LatticeLink X ι) :
    Measurable (transportedPair (G := G) e i₀ bond) :=
  (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun _ ↦ by fun_prop)

/-- **The pair along a lattice isometry** with all signs `+1`: the pair of the transported field
at the transported bonds, in the transported time direction, is the pair of the field. -/
theorem transportedPair_comp_linkEquiv_symm {Y κ : Type*} [AddCommGroup X] [AddCommGroup Y]
    {e : ι → X} {e' : κ → Y} (φ : CubicalCochain.LatticeIsometry e e') (hs : ∀ i, φ.sign i = 1)
    (i₀ : ι) (bond : B → LatticeLink X ι) (U : LatticeLink X ι → G) :
    transportedPair e' (φ.dirs i₀) (φ.linkEquiv ∘ bond) (U ∘ φ.linkEquiv.symm) =
      transportedPair e i₀ bond U := by
  have hstep : ∀ x i, φ.toEquiv x + e' (φ.dirs i) = φ.toEquiv (x + e i) := fun x i ↦ by
    have := φ.map_add_step x i
    rw [hs i, Units.val_one, one_zsmul] at this
    exact this.symm
  have hL : ∀ x i, φ.linkEquiv.symm ⟨φ.toEquiv x, φ.dirs i⟩ = ⟨x, i⟩ := fun x i ↦ by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [transportedPair, Function.comp_apply,
    CubicalCochain.LatticeIsometry.linkEquiv_apply, hstep, hL]

/-- **The pair on the layered lattice** at the time step `t`: the spatial field `u_t` of the layer
and the field `v_t · u_{t+1}` of the next layer transported by the time-like field. -/
theorem transportedPair_layerGlue {S : Type*} [AddCommGroup S] {d n : ℕ} (es : Fin d → S)
    (p : (Fin (n + 2) → LatticeLink S (Fin d) → G) × (Fin (n + 2) → S → G)) (t : Fin (n + 2))
    (eb : B → LatticeLink S (Fin d)) :
    transportedPair (layerUnit (n := n) es) 0 (fun b ↦ ⟨(t, (eb b).site), (eb b).dir.succ⟩)
        (layerGlue p) =
      (p.1 t ∘ eb,
        gaugeTransform LatticeLink.site (LatticeLink.target es) (p.2 t) (p.1 (t + 1)) ∘ eb) := by
  refine Prod.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
  · simp [transportedPair, layerGlue, Fin.succ_ne_zero]
  · simp [transportedPair, layerGlue, Fin.succ_ne_zero, LatticeLink.target]

end Pair

/-! ### The Wilson block kernel and the anchored time-step kernels -/

section Kernel

variable {G : Type*} [Group G] [MeasurableSpace G] {n' : Type} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ)

omit [MeasurableSpace G] in
theorem abs_realCoord_le_one (g : G) (j : (n' × n') ⊕ (n' × n')) :
    |realCoord (ρ g : Matrix n' n' ℂ) j| ≤ 1 := by
  rcases j with kl | kl
  · exact (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary (ρ g).2 kl.1 kl.2)
  · exact (Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary (ρ g).2 kl.1 kl.2)

omit [MeasurableSpace G] in
/-- `|∏_{l ∈ s} e^{β Re tr ρ(x_l)}| ≤ e^{|β| n |s|}`. -/
theorem abs_prod_bondWeight_le {L : Type*} (β : ℝ) (s : Finset L) (x : L → G) :
    |∏ l ∈ s, bondWeight ρ β (x l)| ≤ Real.exp (|β| * Fintype.card n') ^ s.card := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (bondWeight_pos ρ β _).le)]
  calc ∏ l ∈ s, bondWeight ρ β (x l) ≤ ∏ _l ∈ s, Real.exp (|β| * Fintype.card n') :=
        Finset.prod_le_prod₀ (fun l _ ↦ (bondWeight_pos ρ β _).le) fun l _ ↦ bondWeight_le ρ β _
    _ = _ := Finset.prod_const _

theorem measurable_prod_bondWeight_uncurry
    (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j) [MeasurableMul₂ G]
    [MeasurableInv G] (β : ℝ) {L : Type*} (s : Finset L) :
    Measurable fun q : (L → G) × (L → G) ↦ ∏ l ∈ s, bondWeight ρ β (q.2 l * (q.1 l)⁻¹) :=
  Finset.measurable_prod _ fun l _ ↦ (measurable_bondWeight ρ hρ β).comp
    (((measurable_pi_apply l).comp measurable_snd).mul
      ((measurable_pi_apply l).comp measurable_fst).inv)

/-- **Witness: the Wilson block kernel is an orthogonal feature limit of itself** (`β ≥ 0`): in the
real coordinates `s(x)` of the `ρ(x_b)`, `∏_b e^{β Re tr ρ(y_b x_b⁻¹)} = e^{β ⟨s(x), s(y)⟩}`
(`prod_bondWeight_mul_inv_eq_exp`), the exponential Gram kernel with the identity perturbation
(`hasOrthogonalFeatureLimit_expGram`). -/
theorem hasOrthogonalFeatureLimit_prod_bondWeight {T : Type*}
    (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    (B : Type) [Fintype B] :
    HasOrthogonalFeatureLimit (fun (_ : T) (x y : B → G) ↦ ∏ b, bondWeight ρ β (y b * (x b)⁻¹))
      fun x y ↦ ∏ b, bondWeight ρ β (y b * (x b)⁻¹) := by
  classical
  set S : (B → G) → B × ((n' × n') ⊕ (n' × n')) → ℝ :=
    fun x j ↦ realCoord (ρ (x j.1) : Matrix n' n' ℂ) j.2 with hSdef
  have hS : ∀ j, Measurable fun x ↦ S x j := fun j ↦
    (measurable_realCoord ρ hρ j.2).comp (measurable_pi_apply j.1)
  have hS1 : ∀ x j, |S x j| ≤ 1 := fun x j ↦ abs_realCoord_le_one ρ _ _
  have h := (hasOrthogonalFeatureLimit_expGram (T := Empty) hS hS1 hβ 0 (fun t ↦ t.elim)
    fun t ↦ t.elim).self T
  have e : ∀ x y : B → G, ∏ b, bondWeight ρ β (y b * (x b)⁻¹) =
      Real.exp (β * (S x ⬝ᵥ S y)) := fun x y ↦ by
    rw [prod_bondWeight_mul_inv_eq_exp, dotProduct]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp only [e]
  exact h

/-- **A product over a set split along disjoint copies of a block**: for `(s, b) ↦ e s b`
injective, `∏_l f l = (∏_s ∏_b f (e s b)) ∏_{l ∉ e} f l`. -/
theorem prod_eq_prod_prod_mul_prod_sdiff {L Sp B M : Type*} [Fintype L] [DecidableEq L]
    [Fintype Sp] [Fintype B] [CommMonoid M] (e : Sp → B → L)
    (he : Function.Injective fun q : Sp × B ↦ e q.1 q.2) (f : L → M) :
    ∏ l, f l = (∏ s, ∏ b, f (e s b)) *
      ∏ l ∈ Finset.univ \ Finset.univ.image (fun q : Sp × B ↦ e q.1 q.2), f l := by
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image fun q : Sp × B ↦ e q.1 q.2)),
    Finset.prod_image fun q _ q' _ h ↦ he h, Fintype.prod_prod_type, mul_comm]

/-- **The anchored time-step kernels** (YM4/LP L784–788): for disjoint copies `e s` of a block in
the bonds `L` of a layer and a block kernel `K` which is an orthogonal feature limit over the Wilson
block kernel `C_𝓑`, the kernels with `K` at the copies `s` with `P t s` and `C_𝓑` at the other
copies and bonds are an orthogonal feature limit over the Wilson kernel
`∏_l e^{β Re tr ρ(w_l u_l⁻¹)}` of the layer. -/
theorem hasOrthogonalFeatureLimit_anchored
    (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    {L B Sp : Type} [Fintype L] [DecidableEq L] [Fintype B] [Fintype Sp] (e : Sp → B → L)
    (he : Function.Injective fun q : Sp × B ↦ e q.1 q.2) {K : (B → G) × (B → G) → ℝ} {c : ℝ}
    (hKb : ∀ q, |K q| ≤ c)
    (hK : HasOrthogonalFeatureLimit (fun (_ : Unit) x y ↦ K (x, y))
      fun x y ↦ ∏ b, bondWeight ρ β (y b * (x b)⁻¹))
    {T : Type*} (P : T → Sp → Prop) [∀ t s, Decidable (P t s)] :
    HasOrthogonalFeatureLimit (fun t (u w : L → G) ↦
        (∏ s, if P t s then K (u ∘ e s, w ∘ e s)
          else ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)) *
        ∏ l ∈ Finset.univ \ Finset.univ.image (fun q : Sp × B ↦ e q.1 q.2),
          bondWeight ρ β (w l * (u l)⁻¹))
      fun u w ↦ ∏ l, bondWeight ρ β (w l * (u l)⁻¹) := by
  set R := Finset.univ \ Finset.univ.image (fun q : Sp × B ↦ e q.1 q.2) with hR
  set cB := Real.exp (|β| * Fintype.card n') ^ (Finset.univ : Finset B).card with hcB
  have hblock : ∀ s, HasOrthogonalFeatureLimit (fun t (u w : L → G) ↦
      if P t s then K (u ∘ e s, w ∘ e s) else ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹))
      fun u w ↦ ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹) := fun s ↦
    (hK.ite (fun t ↦ P t s) fun _ ↦ ()).comp (π := fun u : L → G ↦ u ∘ e s)
      (measurable_pi_iff.2 fun b ↦ measurable_pi_apply (e s b))
  have hCs : ∀ (s : Sp) (u w : L → G),
      |∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)| ≤ cB := fun s u w ↦
    abs_prod_bondWeight_le ρ β _ _
  have hks : ∀ s t (u w : L → G), |if P t s then K (u ∘ e s, w ∘ e s)
      else ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)| ≤ max c cB := fun s t u w ↦ by
    split_ifs
    · exact (hKb _).trans (le_max_left _ _)
    · exact (hCs s u w).trans (le_max_right _ _)
  have hprod := HasOrthogonalFeatureLimit.prod hblock hks hCs
  have hrest : HasOrthogonalFeatureLimit (fun (_ : T) (u w : L → G) ↦
      ∏ l ∈ R, bondWeight ρ β (w l * (u l)⁻¹))
        fun u w ↦ ∏ l ∈ R, bondWeight ρ β (w l * (u l)⁻¹) := by
    have h := (hasOrthogonalFeatureLimit_prod_bondWeight ρ (T := T) hρ hβ R).comp
      (π := fun (u : L → G) (l : R) ↦ u l) (measurable_pi_iff.2 fun l ↦ measurable_pi_apply _)
    have hk : (fun (_ : T) (u w : L → G) ↦ ∏ l ∈ R, bondWeight ρ β (w l * (u l)⁻¹)) =
        fun (_ : T) (u w : L → G) ↦ ∏ l : R, bondWeight ρ β (w l * (u l)⁻¹) := by
      funext t u w
      exact (Finset.prod_coe_sort R _).symm
    have hC : (fun (u w : L → G) ↦ ∏ l ∈ R, bondWeight ρ β (w l * (u l)⁻¹)) =
        fun (u w : L → G) ↦ ∏ l : R, bondWeight ρ β (w l * (u l)⁻¹) := by
      funext u w
      exact (Finset.prod_coe_sort R _).symm
    rw [hk, hC]
    exact h
  have hm := hprod.mul hrest (B₁ := ∏ _s : Sp, max c cB) (B₂ := Real.exp (|β| * Fintype.card n') ^
      R.card) (D₁ := ∏ _s : Sp, cB) (D₂ := Real.exp (|β| * Fintype.card n') ^ R.card)
    (fun t u w ↦ by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ hks s t u w)
    (fun t u w ↦ abs_prod_bondWeight_le ρ β _ _)
    (fun u w ↦ by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ hCs s u w)
    (fun u w ↦ abs_prod_bondWeight_le ρ β _ _)
  have hC : (fun u w : L → G ↦ ∏ l, bondWeight ρ β (w l * (u l)⁻¹)) = fun u w ↦
      (∏ s, ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)) *
        ∏ l ∈ R, bondWeight ρ β (w l * (u l)⁻¹) :=
    funext₂ fun u w ↦ prod_eq_prod_prod_mul_prod_sdiff e he _
  rw [hC]
  exact hm

end Kernel

/-! ### The contraction bound on the layered lattice -/

section Chain

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {n' : Type} [Fintype n'] [DecidableEq n'] (ρ : G →* unitaryGroup n' ℂ)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The Wilson weight of the layered lattice in layers**: the spatial plaquettes of the layers
and the time-like plaquettes, `e^{β Re tr ρ((v_t · u_{t+1})_b (u_t)_b⁻¹)}`. -/
theorem prod_bondWeight_plaquette_layerGlue {S : Type*} [AddCommGroup S] [Fintype S] {d n : ℕ}
    (es : Fin d → S) (β : ℝ)
    (p : (Fin (n + 2) → LatticeLink S (Fin d) → G) × (Fin (n + 2) → S → G)) :
    ∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit es) (layerGlue p) q) =
      ∏ t, (∏ q, bondWeight ρ β (plaquetteHolonomy es (p.1 t) q)) *
        ∏ b, bondWeight ρ β (gaugeTransform LatticeLink.site (LatticeLink.target es) (p.2 t)
          (p.1 (t + 1)) b * (p.1 t b)⁻¹) := by
  have h := prod_plaquette_layerGlue es (fun _ g ↦ ((bondWeight ρ β g : ℝ) : ℂ)) p
  simp only [layerWeight, layerTimeWeight, ← Complex.ofReal_prod, ← Complex.ofReal_mul] at h
  exact_mod_cast h

/-- **The contraction bound (eq:lp-transfer-contraction) on the layered lattice** (YM4/LP
L780–800): let `K` be a bounded measurable block kernel which is an orthogonal feature limit over
the Wilson block kernel `C_𝓑 = ∏_b e^{β Re tr ρ(y_b x_b⁻¹)}` (`β ≥ 0`), `F = K / C_𝓑`, and let
`e s` (`s ∈ Sp`) be disjoint copies of the block in the bonds of a layer. For every set `A` of
anchors `(t, s)`, each reading the pair of the copy `e s` across the time step `t`
(`transportedPair`),
`|∫ ∏_q e^{β Re tr ρ(V_q)} ∏_{a ∈ A} F(pair_a V) dV| ≤ ∫ ∏_q e^{β Re tr ρ(V_q)} dV`
for an invariant probability `ν` on `G`: LP's `Z_s(φ_Ξ) ≤ Z_s(0)`, `F = e^{φ_Ξ}`. -/
theorem abs_integral_mul_prod_anchored_le {S : Type} [AddCommGroup S] [Fintype S]
    {d n : ℕ} (es : Fin d → S)
    (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    {B Sp : Type} [Fintype B] [Finite Sp] (e : Sp → B → LatticeLink S (Fin d))
    (he : Function.Injective fun q : Sp × B ↦ e q.1 q.2) (A : Finset (Fin (n + 2) × Sp))
    {K F : (B → G) × (B → G) → ℝ} (hKm : Measurable K) {c : ℝ} (hKb : ∀ q, |K q| ≤ c)
    (hK : HasOrthogonalFeatureLimit (fun (_ : Unit) x y ↦ K (x, y))
      fun x y ↦ ∏ b, bondWeight ρ β (y b * (x b)⁻¹))
    (hF : ∀ q, F q * ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) = K q) :
    |∫ V : LatticeLink (Fin (n + 2) × S) (Fin (d + 1)) → G,
        (∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit (n := n) es) V q)) *
          ∏ a ∈ A, F (transportedPair (layerUnit (n := n) es) 0
            (fun b ↦ ⟨(a.1, (e a.2 b).site), (e a.2 b).dir.succ⟩) V) ∂(Measure.pi fun _ ↦ ν)| ≤
      ∫ V : LatticeLink (Fin (n + 2) × S) (Fin (d + 1)) → G,
        ∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit (n := n) es) V q)
          ∂(Measure.pi fun _ ↦ ν) := by
  classical
  have := Fintype.ofFinite Sp
  have hCpos : ∀ q : (B → G) × (B → G), 0 < ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) :=
    fun q ↦ Finset.prod_pos fun b _ ↦ bondWeight_pos ρ β _
  have hFe : F = fun q ↦ K q / ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) := funext fun q ↦ by
    rw [← hF q, mul_div_cancel_right₀ _ (hCpos q).ne']
  set R := Finset.univ \ Finset.univ.image (fun q : Sp × B ↦ e q.1 q.2) with hR
  set cB := Real.exp (|β| * Fintype.card n') with hcB
  set M : (LatticeLink S (Fin d) → G) → ℝ := fun u ↦
    ∏ q, bondWeight ρ β (plaquetteHolonomy es u q) with hMdef
  set Kt : Fin (n + 2) → (LatticeLink S (Fin d) → G) → (LatticeLink S (Fin d) → G) → ℝ :=
    fun t u w ↦ (∏ s, if (t, s) ∈ A then K (u ∘ e s, w ∘ e s)
      else ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)) *
    ∏ l ∈ R, bondWeight ρ β (w l * (u l)⁻¹) with hKtdef
  set C₀ : (LatticeLink S (Fin d) → G) → (LatticeLink S (Fin d) → G) → ℝ :=
    fun u w ↦ ∏ l, bondWeight ρ β (w l * (u l)⁻¹) with hC₀def
  have hfl := hasOrthogonalFeatureLimit_anchored ρ hρ hβ e he hKb hK fun t s ↦ (t, s) ∈ A
  -- the anchored kernels are the Wilson kernel times the anchored ratios
  have hKt : ∀ t u w, Kt t u w = C₀ u w * ∏ s, if (t, s) ∈ A then F (u ∘ e s, w ∘ e s) else 1 := by
    intro t u w
    have hs : ∀ s, (if (t, s) ∈ A then K (u ∘ e s, w ∘ e s)
        else ∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)) =
        (∏ b, bondWeight ρ β (w (e s b) * (u (e s b))⁻¹)) *
          if (t, s) ∈ A then F (u ∘ e s, w ∘ e s) else 1 := fun s ↦ by
      split_ifs
      · rw [← hF]
        simp only [Function.comp_apply]
        ring
      · ring
    simp only [hKtdef, hC₀def, hs, Finset.prod_mul_distrib]
    rw [prod_eq_prod_prod_mul_prod_sdiff e he]
    ring
  -- the Wilson weight and the anchored product in layers
  have hW : ∀ p : (Fin (n + 2) → LatticeLink S (Fin d) → G) × (Fin (n + 2) → S → G),
      ∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit es) (layerGlue p) q) =
        ∏ t, M (p.1 t) * C₀ (p.1 t)
          (gaugeTransform LatticeLink.site (LatticeLink.target es) (p.2 t) (p.1 (t + 1))) :=
    fun p ↦ prod_bondWeight_plaquette_layerGlue ρ es β p
  have hA : ∀ p : (Fin (n + 2) → LatticeLink S (Fin d) → G) × (Fin (n + 2) → S → G),
      ∏ a ∈ A, F (transportedPair (layerUnit es) 0
        (fun b ↦ ⟨(a.1, (e a.2 b).site), (e a.2 b).dir.succ⟩) (layerGlue p)) =
      ∏ t, ∏ s, if (t, s) ∈ A then F (p.1 t ∘ e s, gaugeTransform LatticeLink.site
        (LatticeLink.target es) (p.2 t) (p.1 (t + 1)) ∘ e s) else 1 := fun p ↦ by
    simp only [transportedPair_layerGlue]
    rw [← Fintype.prod_prod_type (fun a : Fin (n + 2) × Sp ↦ if a ∈ A then F (p.1 a.1 ∘ e a.2,
      gaugeTransform LatticeLink.site (LatticeLink.target es) (p.2 a.1) (p.1 (a.1 + 1)) ∘ e a.2)
      else 1), Finset.prod_ite_mem, Finset.univ_inter]
  -- measurability and bounds
  have hact : Measurable fun q : (S → G) × (LatticeLink S (Fin d) → G) ↦
      gaugeTransform LatticeLink.site (LatticeLink.target es) q.1 q.2 := by
    refine Measurable.of_eval (X := fun _ : LatticeLink S (Fin d) ↦ G) fun l ↦ ?_
    simp only [gaugeTransform_apply]
    fun_prop
  have hM : Measurable M := Finset.measurable_prod _ fun q _ ↦
    (measurable_bondWeight ρ hρ β).comp (measurable_plaquetteHolonomy es q)
  have hMb : ∀ u, |M u| ≤ cB ^ (Finset.univ : Finset (LatticePlaquette S (Fin d))).card :=
    fun u ↦ abs_prod_bondWeight_le ρ β _ _
  have hM0 : ∀ u, 0 ≤ M u := fun u ↦ Finset.prod_nonneg fun _ _ ↦ (bondWeight_pos ρ β _).le
  have hMg : ∀ g u, M (gaugeTransform LatticeLink.site (LatticeLink.target es) g u) = M u := by
    intro g u
    simp only [hMdef, plaquetteHolonomy_gaugeTransform]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have h := bondWeight_conj ρ β (g q.site)⁻¹ (plaquetteHolonomy es u q)
    rwa [inv_inv] at h
  have hC₀m : Measurable (Function.uncurry C₀) := measurable_prod_bondWeight_uncurry ρ hρ β _
  have hC₀b : ∀ u w, |C₀ u w| ≤ cB ^ (Finset.univ : Finset (LatticeLink S (Fin d))).card :=
    fun u w ↦ abs_prod_bondWeight_le ρ β _ _
  have hKtm : ∀ t, Measurable (Function.uncurry (Kt t)) := fun t ↦ by
    change Measurable fun q : (LatticeLink S (Fin d) → G) × (LatticeLink S (Fin d) → G) ↦
      Kt t q.1 q.2
    simp only [hKtdef]
    refine (Finset.measurable_prod _ fun s _ ↦ ?_).mul
      (measurable_prod_bondWeight_uncurry ρ hρ β R)
    by_cases h : (t, s) ∈ A
    · simp only [h, ↓reduceIte]
      exact hKm.comp ((measurable_pi_iff.2 fun b ↦ (measurable_pi_apply _).comp
        measurable_fst).prodMk (measurable_pi_iff.2 fun b ↦ (measurable_pi_apply _).comp
          measurable_snd))
    · simp only [h, ↓reduceIte]
      exact Finset.measurable_prod _ fun b _ ↦ (measurable_bondWeight ρ hρ β).comp
        (((measurable_pi_apply _).comp measurable_snd).mul
          ((measurable_pi_apply _).comp measurable_fst).inv)
  have hKtb : ∀ t u w, |Kt t u w| ≤
      (∏ _s : Sp, max c (cB ^ (Finset.univ : Finset B).card)) * cB ^ R.card := by
    intro t u w
    simp only [hKtdef]
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ ?_)
      (abs_prod_bondWeight_le ρ β _ _) (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦
        (pow_nonneg (Real.exp_pos _).le _).trans (le_max_right _ _))
    split_ifs
    · exact (hKb _).trans (le_max_left _ _)
    · exact (abs_prod_bondWeight_le ρ β _ _).trans (le_max_right _ _)
  have hFm : Measurable F := by
    rw [hFe]
    exact hKm.div (measurable_prod_bondWeight_uncurry ρ hρ β Finset.univ)
  have hWm : Measurable fun V : LatticeLink (Fin (n + 2) × S) (Fin (d + 1)) → G ↦
      ∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit es) V q) :=
    Finset.measurable_prod _ fun q _ ↦
      (measurable_bondWeight ρ hρ β).comp (measurable_plaquetteHolonomy _ q)
  have hIm : Measurable fun V : LatticeLink (Fin (n + 2) × S) (Fin (d + 1)) → G ↦
      (∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit es) V q)) *
        ∏ a ∈ A, F (transportedPair (layerUnit es) 0
          (fun b ↦ ⟨(a.1, (e a.2 b).site), (e a.2 b).dir.succ⟩) V) :=
    hWm.mul (Finset.measurable_prod _ fun a _ ↦ hFm.comp (measurable_transportedPair _ _ _))
  rw [integral_eq_averagedChainIntegral es ν hIm M Kt hM hKtm hMb hKtb fun p ↦ by
      rw [hW p, hA p, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [hKt]
      ring,
    integral_eq_averagedChainIntegral es ν hWm M (fun _ ↦ C₀) hM (fun _ ↦ hC₀m) hMb
      (fun _ ↦ hC₀b) hW]
  exact hfl.abs_averagedChainIntegral_le hact (fun g ↦ measurePreserving_gaugeTransform _ _ ν g)
    (fun g h u ↦ (gaugeTransform_mul _ _ g h u).symm) hM hMb hM0 hMg hKtb hC₀b

end Chain

/-! ### The contraction bound on the Wilson torus -/

section Torus

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {n' : Type} [Fintype n'] [DecidableEq n'] (ρ : G →* unitaryGroup n' ℂ) {d : ℕ}

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The Wilson weight of the torus is the product of the bond weights of its plaquettes. -/
theorem wilsonTorusWeight_eq_prod_bondWeight {N : ℕ} [NeZero N] (β : ℝ)
    (U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) :
    wilsonTorusWeight ρ β U = ∏ p, bondWeight ρ β (plaquetteHolonomy (Pi.single · 1) U p) := by
  rw [wilsonTorusWeight, Finset.mul_sum, Real.exp_sum]
  rfl

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The plaquette weight along a lattice isometry** with all signs `+1`. -/
theorem prod_bondWeight_plaquetteHolonomy_comp_linkEquiv_symm {X Y ι κ : Type*}
    [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [LinearOrder κ] [Fintype X] [Fintype Y]
    [Fintype ι] [Fintype κ] {e : ι → X} {e' : κ → Y} (φ : CubicalCochain.LatticeIsometry e e')
    (hs : ∀ i, φ.sign i = 1) (β : ℝ) (U : LatticeLink X ι → G) :
    ∏ q, bondWeight ρ β (plaquetteHolonomy e' (U ∘ φ.linkEquiv.symm) q) =
      ∏ p, bondWeight ρ β (plaquetteHolonomy e U p) := by
  rw [← Fintype.prod_equiv φ.plaquetteEquiv (fun p ↦ bondWeight ρ β
    (plaquetteHolonomy e' (U ∘ φ.linkEquiv.symm) (φ.plaquetteEquiv p))) _ fun _ ↦ rfl]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [φ.plaquetteHolonomy_plaquetteEquiv hs U p]
  split_ifs
  · rfl
  · exact bondWeight_inv ρ β _

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **Integrals along a lattice isometry**: `∫ g (U ∘ φ⁻¹) dν^{links} = ∫ g dν^{links}`. -/
theorem integral_comp_linkEquiv_symm {X Y ι κ : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ] {e : ι → X} {e' : κ → Y}
    (φ : CubicalCochain.LatticeIsometry e e') (ν : Measure G) [SigmaFinite ν]
    (g : (LatticeLink Y κ → G) → ℝ) :
    ∫ U, g (U ∘ φ.linkEquiv.symm) ∂(Measure.pi fun _ ↦ ν) = ∫ V, g V ∂(Measure.pi fun _ ↦ ν) := by
  have hmp := measurePreserving_piCongrLeft (α := fun _ : LatticeLink Y κ ↦ G) (fun _ ↦ ν)
    φ.linkEquiv
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  refine congrArg g (funext fun l ↦ ?_)
  obtain ⟨l, rfl⟩ := φ.linkEquiv.surjective l
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply,
    Equiv.symm_apply_apply]

/-- **The contraction bound (eq:lp-transfer-contraction) on the Wilson torus** (YM4/LP
L780–800): on the torus `(ℤ/2N)^{d+1}`, `N = n + 1`, with time direction `μ`, let the bonds
`bond b` of a block lie in the layer `x_μ = 0` and point in spatial directions, and let `A` be a set
of anchors whose translated blocks are disjoint copies in their layers, two anchors with the same
spatial part reading the same copy (`hA`). For a bounded measurable block kernel `K` which is an
orthogonal feature limit over the Wilson block kernel `C_𝓑` (`β ≥ 0`) and `F = K / C_𝓑`,
`|∫ e^{β ∑_p Re tr ρ(U_p)} ∏_{α ∈ A} F(pair_α U) dU| ≤ Z`, the torus partition function (LP's
`Z_s(φ_Ξ) ≤ Z_s(0)`, `F = e^{φ_Ξ}`, for the perturbations `Ξ` acting on finitely many features by
orthogonal matrices, which are those of L815–837). -/
theorem abs_integral_wilsonTorusWeight_mul_prod_anchored_le
    (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (μ : Fin (d + 1)) {B : Type} [Fintype B]
    (bond : B → LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)))
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ)
    (A : Finset (Fin (d + 1) → ZMod (2 * (n + 1))))
    (hA : ∀ α ∈ A, ∀ α' ∈ A, ∀ b b', (bond b).dir = (bond b').dir →
      (∀ j, ((bond b).site + α) (μ.succAbove j) = ((bond b').site + α') (μ.succAbove j)) →
        (∀ j, α (μ.succAbove j) = α' (μ.succAbove j)) ∧ b = b')
    {K F : (B → G) × (B → G) → ℝ} (hKm : Measurable K) {c : ℝ} (hKb : ∀ q, |K q| ≤ c)
    (hK : HasOrthogonalFeatureLimit (fun (_ : Unit) x y ↦ K (x, y))
      fun x y ↦ ∏ b, bondWeight ρ β (y b * (x b)⁻¹))
    (hF : ∀ q, F q * ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) = K q) :
    |∫ V, wilsonTorusWeight ρ β V * ∏ α ∈ A, F (transportedPair (Pi.single · 1) μ
        (fun b ↦ ⟨(bond b).site + α, (bond b).dir⟩) V) ∂(Measure.pi fun _ ↦ ν)| ≤
      wilsonTorusPartition ρ ν β d (n + 1) := by
  classical
  have h₀ : (fun _ : Fin (d + 1) ↦ 2 * (n + 1)) μ = 2 * n + 2 := by ring
  set φ := timeSplit (fun _ : Fin (d + 1) ↦ 2 * (n + 1)) μ (fun _ : Fin d ↦ 2 * (n + 1)) h₀
    fun _ ↦ rfl with hφ
  set ts := timeSplitSites (fun _ : Fin (d + 1) ↦ 2 * (n + 1)) μ (fun _ : Fin d ↦ 2 * (n + 1)) h₀
    fun _ ↦ rfl with hts
  have hadd : ∀ x x' : Fin (d + 1) → ZMod (2 * (n + 1)), ts (x + x') = ts x + ts x' :=
    fun x x' ↦ timeSplitSites_add _ μ _ h₀ _ x x'
  have hs : ∀ i, φ.sign i = 1 := fun _ ↦ rfl
  have hne : ∀ b, timeSplitDirs μ (bond b).dir ≠ 0 := fun b h ↦ (hbond b).2
    ((timeSplitDirs μ).injective (h.trans (timeSplitDirs_self μ).symm))
  have hts2 : ∀ x j, (ts x).2 j = x (μ.succAbove j) := fun x j ↦ by
    simp [hts, timeSplitSites]
  have hts1 : ∀ x : Fin (d + 1) → ZMod (2 * (n + 1)), x μ = 0 → (ts x).1 = 0 := fun x hx ↦ by
    simp [hts, timeSplitSites, hx]
  set Sp := A.image fun α ↦ (ts α).2 with hSp
  set e : Sp → B → LatticeLink (Fin d → ZMod (2 * (n + 1))) (Fin d) := fun σ b ↦
    ⟨σ.1 + (ts (bond b).site).2, (timeSplitDirs μ (bond b).dir).pred (hne b)⟩ with hedef
  have he : Function.Injective fun q : Sp × B ↦ e q.1 q.2 := by
    rintro ⟨σ, b⟩ ⟨σ', b'⟩ h
    have hsite := congrArg LatticeLink.site h
    have hdir := congrArg LatticeLink.dir h
    simp only [hedef] at hsite hdir
    have hdir' : (bond b).dir = (bond b').dir :=
      (timeSplitDirs μ).injective (Fin.pred_inj.1 hdir)
    obtain ⟨α, hα, hσ⟩ := Finset.mem_image.1 σ.2
    obtain ⟨α', hα', hσ'⟩ := Finset.mem_image.1 σ'.2
    obtain ⟨h1, h2⟩ := hA α hα α' hα' b b' hdir' fun j ↦ by
      have := congrFun hsite j
      simp only [Pi.add_apply, ← hσ, ← hσ', hts2] at this
      simp only [Pi.add_apply]
      linear_combination this
    subst h2
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [← hσ, ← hσ']
    funext j
    rw [hts2, hts2, h1 j]
  set f : {α // α ∈ A} → Fin (2 * n + 2) × Sp := fun α ↦
    ((ts α.1).1, ⟨(ts α.1).2, Finset.mem_image_of_mem _ α.2⟩) with hfdef
  have hf : Function.Injective f := by
    intro α α' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun q ↦ q.2.1) h
    simp only [hfdef] at h1 h2
    exact Subtype.ext (ts.injective (Prod.ext h1 h2))
  set A' := A.attach.map ⟨f, hf⟩ with hA'
  have hbonds : ∀ α : {α // α ∈ A}, φ.linkEquiv ∘
      (fun b ↦ (⟨(bond b).site + α.1, (bond b).dir⟩ :
        LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)))) =
      fun b ↦ ⟨((f α).1, (e (f α).2 b).site), (e (f α).2 b).dir.succ⟩ := by
    intro α
    funext b
    refine LatticeLink.ext ?_ ?_
    · change ts ((bond b).site + α.1) = ((ts α.1).1, (ts α.1).2 + (ts (bond b).site).2)
      rw [hadd, Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · rw [Prod.fst_add, hts1 _ (hbond b).1, zero_add]
      · rw [Prod.snd_add, add_comm (ts (bond b).site).2]
    · exact (Fin.succ_pred (timeSplitDirs μ (bond b).dir) (hne b)).symm
  have hd : φ.dirs μ = 0 := timeSplitDirs_self μ
  have hprod : ∀ V : LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)) → G,
      ∏ α ∈ A, F (transportedPair (Pi.single · 1) μ
        (fun b ↦ ⟨(bond b).site + α, (bond b).dir⟩) V) =
      ∏ a ∈ A', F (transportedPair (layerUnit (n := 2 * n)
        (crossUnit fun _ : Fin d ↦ 2 * (n + 1))) 0
          (fun b ↦ ⟨(a.1, (e a.2 b).site), (e a.2 b).dir.succ⟩) (V ∘ φ.linkEquiv.symm)) := by
    intro V
    rw [hA', Finset.prod_map, ← Finset.prod_attach A]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have := transportedPair_comp_linkEquiv_symm φ hs μ
      (fun b ↦ ⟨(bond b).site + α.1, (bond b).dir⟩) V
    rw [hd, hbonds α] at this
    exact congrArg F this.symm
  have hW : ∀ V : LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)) → G,
      wilsonTorusWeight ρ β V = ∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit (n := 2 * n)
        (crossUnit fun _ : Fin d ↦ 2 * (n + 1))) (V ∘ φ.linkEquiv.symm) q) := fun V ↦ by
    rw [wilsonTorusWeight_eq_prod_bondWeight,
      prod_bondWeight_plaquetteHolonomy_comp_linkEquiv_symm ρ φ hs]
    rfl
  have key := abs_integral_mul_prod_anchored_le ρ (crossUnit fun _ : Fin d ↦ 2 * (n + 1)) hρ ν hβ
    e he A' hKm hKb hK hF
  have e1 : ∫ V, wilsonTorusWeight ρ β V * ∏ α ∈ A, F (transportedPair (Pi.single · 1) μ
        (fun b ↦ ⟨(bond b).site + α, (bond b).dir⟩) V) ∂(Measure.pi fun _ ↦ ν) =
      ∫ W, (∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit (n := 2 * n)
          (crossUnit fun _ : Fin d ↦ 2 * (n + 1))) W q)) *
        ∏ a ∈ A', F (transportedPair (layerUnit (n := 2 * n)
          (crossUnit fun _ : Fin d ↦ 2 * (n + 1))) 0
            (fun b ↦ ⟨(a.1, (e a.2 b).site), (e a.2 b).dir.succ⟩) W) ∂(Measure.pi fun _ ↦ ν) := by
    rw [← integral_comp_linkEquiv_symm φ ν]
    exact integral_congr_ae (ae_of_all _ fun V ↦ by dsimp only; rw [hW V, hprod V])
  have e2 : wilsonTorusPartition ρ ν β d (n + 1) =
      ∫ W, ∏ q, bondWeight ρ β (plaquetteHolonomy (layerUnit (n := 2 * n)
        (crossUnit fun _ : Fin d ↦ 2 * (n + 1))) W q) ∂(Measure.pi fun _ ↦ ν) := by
    rw [wilsonTorusPartition, ← integral_comp_linkEquiv_symm φ ν]
    exact integral_congr_ae (ae_of_all _ fun V ↦ hW V)
  rw [e1, e2]
  exact key

end Torus

end LatticeGauge
