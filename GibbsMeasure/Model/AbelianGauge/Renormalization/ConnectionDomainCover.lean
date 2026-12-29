/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomainCover

/-!
# The connection domains along the reduction of the torus

QED3.tex 31a47c5 prop:rgcov-projected-system (l.12974–12981), proof l.12941: "Pullback preserves
the parameter polydisc and the connection domains." The connection domain is `R̃_k × 𝔛_k` of
eq:connection-domains with strict bounds (`connectionDomain`): the first connection in the gauge
domain (`IsSplitGaugeRegular`), the second with the sup and difference bounds of `𝔛_k`
(`IsDifferenceBounded`). Along the reduction `p : (ℤ/nP)^ι → (ℤ/nN)^ι`, `N ∣ P`, with the
`M`-cubes of blocks of the smaller torus aligned (`M ∣ N`), the pullback of a pair in the domain
is in the domain with the same constants.

* `AbelianGauge.Extraction.IsDifferenceBounded.comp_torusReduce`: the pullback of `𝔛_k`;
* `AbelianGauge.Extraction.mem_connectionDomain_comp_torusReduce`: the pullback of the domain.

NOT HERE: the parameter polydisc.
-/

@[expose] public section

open LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **The second connection domain is pulled back along the reduction of the torus**: if `C` on
`(ℤ/m)^ι` has the sup and difference bounds `(t₁, t₂)` of `𝔛_k` at scale `n`, so has `C ∘ p` on
`(ℤ/m')^ι`, `m ∣ m'` (the reduction maps unit steps to unit steps). -/
theorem IsDifferenceBounded.comp_torusReduce {m m' : ℕ} (h : m ∣ m') {n : ℕ} {t₁ t₂ : ℝ}
    {C : LatticeLink (ι → ZMod m) ι → ℂ} (hC : IsDifferenceBounded n t₁ t₂ C) :
    IsDifferenceBounded n t₁ t₂ fun l : LatticeLink (ι → ZMod m') ι ↦
      C ⟨torusReduce ι h l.site, l.dir⟩ :=
  ⟨fun y μ ↦ hC.1 (torusReduce ι h y) μ, fun y α μ ↦ by
    simpa only [map_add, torusReduce_single] using hC.2 (torusReduce ι h y) α μ⟩

/-- **The connection domains are preserved by the pullback along the reduction of the torus**
(QED3.tex 31a47c5 l.12941, "Pullback preserves the parameter polydisc and the connection
domains", the clause for the connection domains, at `R̃_k × 𝔛_k` with strict bounds,
`connectionDomain`): for `N ∣ P` and `M ∣ N` (the `M`-cubes of blocks of the smaller torus
aligned, the print's `ℓ_i / (LM)` integers, l.12926), if `(B, C)` on `(ℤ/nN)^ι` is in the domain,
so is `(B ∘ p, C ∘ p)` on `(ℤ/nP)^ι`, with the same constants. -/
theorem mem_connectionDomain_comp_torusReduce {n N P M : ℕ} [NeZero n] [NeZero N] [NeZero P]
    (h : N ∣ P) (hM : M ∣ N) {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {B C : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hBC : (B, C) ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    ((fun l ↦ B ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩),
      fun l ↦ C ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩) ∈
        connectionDomain n P M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  unfold connectionDomain at hBC ⊢
  obtain ⟨⟨t₁', ht₁, t₂', ht₂, t₃', ht₃, u₁', hu₁, u₂', hu₂, u₃', hu₃, hB⟩,
    ⟨s₁, hs₁, s₂, hs₂, hC⟩⟩ := hBC
  refine Set.mk_mem_prod ?_ ?_
  · exact ⟨t₁', ht₁, t₂', ht₂, t₃', ht₃, u₁', hu₁, u₂', hu₂, u₃', hu₃, hB.comp_torusReduce h hM⟩
  · exact ⟨s₁, hs₁, s₂, hs₂, hC.comp_torusReduce (mul_dvd_mul_left n h)⟩

end AbelianGauge.Extraction
