/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LayerTransfer

/-!
# The mirror relation of the slab operators

A slab of `r + 1` consecutive layers `t₀, …, t₀ + r` of the layered lattice carries the slab
operator `Y = M_{t₀} K_{t₀} M_{t₀+1} ⋯ K_{t₀+r-1} M_{t₀+r}` ([Y] §6.2, `𝖸_a`): the layer weights
`M_t` and the transfer operators `K_t` between the layers of the slab. Its adjoint is the product of
the adjoints in the reverse order (`LatticeGauge.star_slab`).

The reflection of [Y] Lemma 6.4 (3) maps the layers of one slab onto those of the next in the
reverse order and conjugates the weights. On the layered lattice this is the **mirror condition**
on the plaquette weights: the spatial plaquettes of the layer `t₁ + s` carry the conjugate weights
of those of `t₀ + r - s`, and the time-like plaquettes between `t₁ + s` and `t₁ + s + 1` the
conjugate weights of those between `t₀ + r - 1 - s` and `t₀ + r - s`. For class functions invariant
under inversion it gives

* `layerWeight_mirror`: `m_{t₁+s} = conj m_{t₀+r-s}`, so `M_{t₁+s} = M_{t₀+r-s}†`
  (`eq_adjoint_of_mul`);
* `layerKernel_mirror`: `k_{t₁+s}(u, u') = conj k_{t₀+r-1-s}(u', u)` (the inversion `v ↦ v⁻¹` of the
  time-like links), so `K_{t₁+s} = K_{t₀+r-1-s}†` (`MeasureTheory.HasL2Kernel.eq_adjoint`);
* `slab_mirror`: **`Y_{a+1} = Y_a†`**.

`prod_ofFn_eq_pow_of_slabs`: a cyclic word of `N` periods of two mirrored slabs separated by the
face operator `K⁰` is `(Y K⁰ Y† K⁰)^N`, the word whose trace is
`ContinuousLinearMap.re_tsum_inner_pow_mul_le`'s; `layerKernel_eq_faceKernel`: across a face the
transfer kernel is the face kernel `LatticeGauge.faceKernel`, whose operator is `T T†`.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, Lemma 6.4 (1)–(3).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace LatticeGauge

/-- **The adjoint of a slab word**: `(a₀ b₀ a₁ ⋯ b_{r-1} a_r)⋆ = a_r⋆ b_{r-1}⋆ ⋯ b₀⋆ a₀⋆`. -/
theorem star_slab {R : Type*} [Monoid R] [StarMul R] (a b : ℕ → R) (r : ℕ) :
    star ((List.ofFn fun s : Fin r ↦ a s * b s).prod * a r) =
      (List.ofFn fun s : Fin r ↦ star (a (r - s)) * star (b (r - 1 - s))).prod * star (a 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hQ : (List.ofFn fun i : Fin r ↦
        star (a (r + 1 - ((i.succ : Fin (r + 1)) : ℕ))) *
          star (b (r + 1 - 1 - ((i.succ : Fin (r + 1)) : ℕ)))) =
        List.ofFn fun s : Fin r ↦ star (a (r - s)) * star (b (r - 1 - s)) := by
      congr 1
      funext i
      rw [Fin.val_succ]
      congr 3 <;> omega
    calc star ((List.ofFn fun s : Fin (r + 1) ↦ a s * b s).prod * a (r + 1))
        = star (a (r + 1)) * star (b r) *
            star ((List.ofFn fun s : Fin r ↦ a s * b s).prod * a r) := by
          rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
          simp only [Fin.val_castSucc, Fin.val_last, star_mul, mul_assoc]
      _ = star (a (r + 1)) * star (b r) *
            ((List.ofFn fun s : Fin r ↦ star (a (r - s)) * star (b (r - 1 - s))).prod *
              star (a 0)) := by rw [ih]
      _ = (List.ofFn fun s : Fin (r + 1) ↦
            star (a (r + 1 - s)) * star (b (r + 1 - 1 - s))).prod * star (a 0) := by
          rw [List.ofFn_succ, List.prod_cons, hQ]
          simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, mul_assoc]

/-- **The adjoint of a multiplication operator** is the multiplication by the conjugate. -/
theorem eq_adjoint_of_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M M' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {m : X → ℂ}
    (hM : ∀ g, (M g : X → ℂ) =ᵐ[μ] fun x ↦ m x * g x)
    (hM' : ∀ g, (M' g : X → ℂ) =ᵐ[μ] fun x ↦ conj (m x) * g x) :
    M' = ContinuousLinearMap.adjoint M := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hM' g, hM f] with x hx hy
  rw [hx, hy, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- **The slab mirror relation** `Y_{a+1} = Y_a†`: if the layer weights of the slab `t₁, …, t₁ + r`
are the adjoints of those of `t₀ + r, …, t₀` and its transfer operators the adjoints of those of
`t₀ + r - 1, …, t₀`, its slab operator is the adjoint of the slab operator of `t₀`. -/
theorem slab_mirror {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M K : ℕ → E →L[ℂ] E) (t₀ t₁ r : ℕ)
    (hM : ∀ s ≤ r, M (t₁ + s) = ContinuousLinearMap.adjoint (M (t₀ + (r - s))))
    (hK : ∀ s < r, K (t₁ + s) = ContinuousLinearMap.adjoint (K (t₀ + (r - 1 - s)))) :
    (List.ofFn fun s : Fin r ↦ M (t₁ + s) * K (t₁ + s)).prod * M (t₁ + r) =
      ContinuousLinearMap.adjoint
        ((List.ofFn fun s : Fin r ↦ M (t₀ + s) * K (t₀ + s)).prod * M (t₀ + r)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_slab (fun s ↦ M (t₀ + s)) (fun s ↦ K (t₀ + s)) r]
  simp only [ContinuousLinearMap.star_eq_adjoint, add_zero]
  rw [hM r le_rfl, Nat.sub_self, add_zero]
  congr 2
  congr 1
  funext s
  rw [hM s s.isLt.le, hK s s.isLt]

/-- **A cyclic word of `N` periods of two mirrored slabs**: if the letters `x_t = M_t K_t` are
periodic with period `2 (r + 1)`, the transfer operators across the two faces of a period are `K⁰`,
and the second slab operator of a period is the adjoint of the first, `Y`, then the word of
`N (2 (r + 1))` letters is `(Y K⁰ Y† K⁰)^N`. -/
theorem prod_ofFn_eq_pow_of_slabs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E) (r N : ℕ)
    (hper : ∀ t, M (t + 2 * (r + 1)) * K (t + 2 * (r + 1)) = M t * K t)
    (hface₀ : K r = K₀) (hface₁ : K (r + 1 + r) = K₀)
    (hmir : (List.ofFn fun s : Fin r ↦ M (r + 1 + s) * K (r + 1 + s)).prod * M (r + 1 + r) =
      ContinuousLinearMap.adjoint ((List.ofFn fun s : Fin r ↦ M (0 + s) * K (0 + s)).prod *
        M (0 + r))) :
    (List.ofFn fun t : Fin (N * (2 * (r + 1))) ↦ M t * K t).prod =
      (((List.ofFn fun s : Fin r ↦ M (0 + s) * K (0 + s)).prod * M (0 + r)) * K₀ *
        ContinuousLinearMap.adjoint ((List.ofFn fun s : Fin r ↦ M (0 + s) * K (0 + s)).prod *
          M (0 + r)) * K₀) ^ N := by
  set Y := (List.ofFn fun s : Fin r ↦ M (0 + s) * K (0 + s)).prod * M (0 + r) with hY
  -- the letters are periodic
  have hper' : ∀ i j, M (i * (2 * (r + 1)) + j) * K (i * (2 * (r + 1)) + j) = M j * K j := by
    intro i j
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show (i + 1) * (2 * (r + 1)) + j = (i * (2 * (r + 1)) + j) + 2 * (r + 1) by ring,
        hper, ih]
  -- one slab of `r + 1` layers starting at `t₀`
  have hslab : ∀ t₀, (List.ofFn fun s : Fin (r + 1) ↦ M (t₀ + s) * K (t₀ + s)).prod =
      ((List.ofFn fun s : Fin r ↦ M (t₀ + s) * K (t₀ + s)).prod * M (t₀ + r)) * K (t₀ + r) := by
    intro t₀
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last, mul_assoc]
  -- one period of two slabs
  have hperiod : (List.ofFn fun j : Fin (2 * (r + 1)) ↦ M j * K j).prod =
      Y * K₀ * ContinuousLinearMap.adjoint Y * K₀ := by
    rw [show 2 * (r + 1) = (r + 1) + (r + 1) by ring, List.ofFn_add, List.prod_append]
    have h1 := hslab 0
    have h2 := hslab (r + 1)
    simp only [zero_add] at h1
    simp only [Fin.val_natAdd, Fin.val_castLE]
    rw [show (fun i : Fin (r + 1) ↦ M (r + 1 + (i : ℕ)) * K (r + 1 + i)) =
      fun s : Fin (r + 1) ↦ M (r + 1 + s) * K (r + 1 + s) from rfl, h2, hmir, h1, hface₀,
      hface₁]
    simp only [hY, zero_add, mul_assoc]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (N + 1) * (2 * (r + 1)) = N * (2 * (r + 1)) + 2 * (r + 1) by ring, List.ofFn_add,
      List.prod_append]
    simp only [Fin.val_natAdd, Fin.val_castLE]
    rw [ih, pow_succ, ← hperiod]
    congr 2
    congr 1
    funext j
    exact hper' N j

/-! ### The mirror condition on the plaquette weights -/

section Layers

variable {S : Type*} [AddCommGroup S] [Fintype S] {k n : ℕ} (es : Fin k → S)
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The mirrored layer weight is the conjugate one.** -/
theorem layerWeight_mirror {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ}
    {t t' : Fin (n + 2)}
    (hmir : ∀ q g, f (spatialPlaquette t' q) g = conj (f (spatialPlaquette t q) g))
    (u : LatticeLink S (Fin k) → G) :
    layerWeight es f t' u = conj (layerWeight es f t u) := by
  simp only [layerWeight, map_prod, hmir]

omit [MeasurableMul₂ G] in
/-- **The mirrored transfer kernel is the conjugate transposed one** ([Y] Lemma 6.4 (1)): if the
time-like plaquettes between `t'` and `t' + 1` carry the conjugate weights of those between `t` and
`t + 1`, class functions invariant under inversion, then `k_{t'}(u, u') = conj k_t(u', u)`. -/
theorem layerKernel_mirror (ν : Measure G) [SigmaFinite ν] [ν.IsInvInvariant]
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} {t t' : Fin (n + 2)}
    (hmir : ∀ b g, f (timePlaquette t' b) g = conj (f (timePlaquette t b) g))
    (hcl : ∀ b c g, f (timePlaquette t' b) (c * g * c⁻¹) = f (timePlaquette t' b) g)
    (hinv : ∀ b g, f (timePlaquette t' b) g⁻¹ = f (timePlaquette t' b) g)
    (q : (LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) :
    layerKernel es ν f t' q = conj (layerKernel es ν f t (q.2, q.1)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.inv (S → G))
      (Measure.pi fun _ : S ↦ ν) (Measure.pi fun _ : S ↦ ν) :=
    measurePreserving_pi (fun _ ↦ ν) (fun _ ↦ ν) fun _ ↦ Measure.measurePreserving_inv ν
  -- the inversion of the time-like links transposes the kernel
  have hpt : ∀ v : S → G, layerTimeWeight es f t' q.1 (MeasurableEquiv.inv (S → G) v) q.2 =
      conj (layerTimeWeight es f t q.2 v q.1) := fun v ↦ by
    simp only [layerTimeWeight, map_prod, ← hmir]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp only [MeasurableEquiv.inv_apply, Pi.inv_apply, inv_inv]
    set g := q.1 b * (v (b.site + es b.dir))⁻¹ * (q.2 b)⁻¹ * v b.site with hg
    have e1 : (v b.site)⁻¹ * q.2 b * v (b.site + es b.dir) * (q.1 b)⁻¹ = g⁻¹ := by
      rw [hg]; group
    have e2 : v b.site * q.1 b * (v (b.site + es b.dir))⁻¹ * (q.2 b)⁻¹ =
        v b.site * g * (v b.site)⁻¹ := by
      rw [hg]; group
    rw [e1, e2, hinv, hcl]
  calc layerKernel es ν f t' q
      = ∫ v, layerTimeWeight es f t' q.1 (MeasurableEquiv.inv (S → G) v) q.2
          ∂Measure.pi fun _ : S ↦ ν := (hmp.integral_comp' _).symm
    _ = ∫ v, conj (layerTimeWeight es f t q.2 v q.1) ∂Measure.pi fun _ : S ↦ ν :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = conj (layerKernel es ν f t (q.2, q.1)) := integral_conj

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The source-free kernel across a face is the face kernel**: if the time-like plaquettes
between `t` and `t + 1` carry the Wilson bond weight `e^{β Re tr ρ(g)}`, the transfer kernel is
`LatticeGauge.faceKernel` of the cross-section `(S, links of S, b ↦ b₋, b ↦ b₊)`. -/
theorem layerKernel_eq_faceKernel {n' : Type*} [Fintype n'] [DecidableEq n'] (ν : Measure G)
    (ρ : G →* Matrix.unitaryGroup n' ℂ) (β : ℝ)
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} {t : Fin (n + 2)}
    (hf : ∀ b g, f (timePlaquette t b) g = (bondWeight ρ β g : ℂ))
    (q : (LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) :
    layerKernel es ν f t q = (faceKernel ρ ν β (fun b : LatticeLink S (Fin k) ↦ b.site)
      (fun b ↦ b.site + es b.dir) q : ℂ) := by
  rw [faceKernel, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [layerTimeWeight, faceWeight, hf, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [← bondWeight_inv]
  congr 2
  group

open Fin.NatCast in
/-- **[Y] (6.4) with the mirror structure** ([Y] Lemma 6.4 (3)): on the layered lattice of
`n + 2 = N · 2 (r + 1)` layers, let the plaquette weights be periodic with period `2 (r + 1)`
(`hper`), the Wilson bond weight on the time-like plaquettes across the two faces `r → r + 1` and
`2r + 1 → 2r + 2` of a period (`hface`, [Y]'s (M2)), and mirror-symmetric across the face between
the two slabs of a period (`hsp`, `htm`, [Y]'s (M1)), with class functions invariant under
inversion on the time-like plaquettes (`hcl`, `hinv`). Then for operators `K_t` with the transfer
kernels and `M_t` with the layer weights, the partition function is
`Tr (Y K⁰ Y† K⁰)^N`, with the slab operator `Y = M₀ K₀ ⋯ K_{r-1} M_r` and `K⁰ = K_r`. -/
theorem integral_prod_plaquette_eq_tsum_inner_pow (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] {n' : Type*} [Fintype n'] [DecidableEq n']
    (ρ : G →* Matrix.unitaryGroup n' ℂ) (β : ℝ) {r N : ℕ} (hn : n + 2 = N * (2 * (r + 1)))
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
    {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C)
    (hper : ∀ t : ℕ, (∀ q, f (spatialPlaquette ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)) q) =
        f (spatialPlaquette (t : Fin (n + 2)) q)) ∧
      ∀ b, f (timePlaquette ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)) b) =
        f (timePlaquette (t : Fin (n + 2)) b))
    (hface : ∀ t ∈ ({r, r + 1 + r} : Set ℕ), ∀ b g,
      f (timePlaquette (t : Fin (n + 2)) b) g = (bondWeight ρ β g : ℂ))
    (hsp : ∀ s ≤ r, ∀ q g, f (spatialPlaquette ((r + 1 + s : ℕ) : Fin (n + 2)) q) g =
      conj (f (spatialPlaquette ((r - s : ℕ) : Fin (n + 2)) q) g))
    (htm : ∀ s < r, ∀ b g, f (timePlaquette ((r + 1 + s : ℕ) : Fin (n + 2)) b) g =
      conj (f (timePlaquette ((r - 1 - s : ℕ) : Fin (n + 2)) b) g))
    (hcl : ∀ t b c g, f (timePlaquette t b) (c * g * c⁻¹) = f (timePlaquette t b) g)
    (hinv : ∀ t b g, f (timePlaquette t b) g⁻¹ = f (timePlaquette t b) g)
    (K M : Fin (n + 2) → Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν))
    (hK : ∀ t, HasL2Kernel (K t) (layerKernel es ν f t))
    (hM : ∀ t g, (M t g : (LatticeLink S (Fin k) → G) → ℂ) =ᵐ[Measure.pi fun _ ↦ ν]
      fun x ↦ layerWeight es f t x * g x)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν))) :
    ∫ U, ∏ P, f P (plaquetteHolonomy (layerUnit es) U P) ∂(Measure.pi fun _ ↦ ν) =
      ∑' j, ⟪b j, ((((List.ofFn fun s : Fin r ↦ M ((0 + s : ℕ) : Fin (n + 2)) *
          K ((0 + s : ℕ) : Fin (n + 2))).prod * M ((0 + r : ℕ) : Fin (n + 2))) *
        K (r : Fin (n + 2)) * ContinuousLinearMap.adjoint
          ((List.ofFn fun s : Fin r ↦ M ((0 + s : ℕ) : Fin (n + 2)) *
            K ((0 + s : ℕ) : Fin (n + 2))).prod * M ((0 + r : ℕ) : Fin (n + 2))) *
        K (r : Fin (n + 2))) ^ N) (b j)⟫_ℂ := by
  set M' : ℕ → _ := fun t : ℕ ↦ M (t : Fin (n + 2)) with hM'
  set K' : ℕ → _ := fun t : ℕ ↦ K (t : Fin (n + 2)) with hK'
  -- equal weights give equal operators
  have hMeq : ∀ t t' : Fin (n + 2), layerWeight es f t = layerWeight es f t' → M t = M t' := by
    intro t t' h
    ext1 g
    refine Lp.ext ((hM t g).trans ?_)
    rw [h]
    exact (hM t' g).symm
  have hKeq : ∀ t t' : Fin (n + 2), layerKernel es ν f t = layerKernel es ν f t' → K t = K t' :=
    fun t t' h ↦ (hK t).unique (h ▸ hK t')
  have hkernel_mem : ∀ t, MemLp (layerKernel es ν f t) 2
      ((Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν).prod
        (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)) := fun t ↦
    MemLp.of_bound (stronglyMeasurable_layerKernel es ν hf t).aestronglyMeasurable _
      (ae_of_all _ fun q ↦ norm_layerKernel_le es ν hC t q)
  -- the periodicity of the letters
  have hperML : ∀ t : ℕ, M' (t + 2 * (r + 1)) * K' (t + 2 * (r + 1)) = M' t * K' t := by
    intro t
    obtain ⟨h1, h2⟩ := hper t
    have eM : M ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)) = M (t : Fin (n + 2)) :=
      hMeq _ _ (funext fun u ↦ by simp only [layerWeight, h1])
    have eK : K ((t + 2 * (r + 1) : ℕ) : Fin (n + 2)) = K (t : Fin (n + 2)) :=
      hKeq _ _ (funext fun q ↦ by simp only [layerKernel, layerTimeWeight, h2])
    simp only [hM', hK']
    rw [eM, eK]
  -- the face operators
  have hface' : ∀ t ∈ ({r, r + 1 + r} : Set ℕ), K' t = K (r : Fin (n + 2)) := by
    intro t ht
    refine hKeq _ _ (funext fun q ↦ ?_)
    rw [layerKernel_eq_faceKernel es ν ρ β (hface t ht) q,
      layerKernel_eq_faceKernel es ν ρ β (hface r (by simp)) q]
  -- the mirror relation of the two slabs of a period
  have hmir : (List.ofFn fun s : Fin r ↦ M' (r + 1 + s) * K' (r + 1 + s)).prod * M' (r + 1 + r) =
      ContinuousLinearMap.adjoint ((List.ofFn fun s : Fin r ↦ M' (0 + s) * K' (0 + s)).prod *
        M' (0 + r)) := by
    refine slab_mirror M' K' 0 (r + 1) r (fun s hs ↦ ?_) fun s hs ↦ ?_
    · simp only [hM', zero_add]
      refine eq_adjoint_of_mul (hM _) fun g ↦ ?_
      refine (hM _ g).trans (ae_of_all _ fun x ↦ ?_)
      simp only
      rw [layerWeight_mirror es (hsp s hs) x]
    · simp only [hK', zero_add]
      refine (hK _).eq_adjoint (k := layerKernel es ν f _) ?_ (hkernel_mem _)
      have : (fun q ↦ conj (layerKernel es ν f ((r - 1 - s : ℕ) : Fin (n + 2)) (q.2, q.1))) =
          layerKernel es ν f ((r + 1 + s : ℕ) : Fin (n + 2)) := funext fun q ↦
        (layerKernel_mirror es ν (htm s hs) (hcl _) (hinv _) q).symm
      rw [this]
      exact hK _
  -- the trace formula and the slab word
  rw [integral_prod_plaquette_eq_tsum_inner es ν hf hC K M hK hM b]
  congr 1
  funext j
  congr 2
  have hword := prod_ofFn_eq_pow_of_slabs M' K' (K (r : Fin (n + 2))) r N hperML
    (hface' r (by simp)) (hface' (r + 1 + r) (by simp)) hmir
  rw [← hword, List.ofFn_congr hn]
  congr 1
  congr 1
  funext t
  have ht : ((t : ℕ) : Fin (n + 2)) = Fin.cast hn.symm t := by
    rw [← Fin.cast_val_eq_self (Fin.cast hn.symm t), Fin.val_cast]
  simp only [hM', hK', ht]
  rfl

end Layers

end LatticeGauge
