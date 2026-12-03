import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Normalizer of the isotropy representation of a symmetric space

Source: https://mathoverflow.net/questions/490803
Credit: @Midvoy

We use the symmetric-pair description of a Riemannian symmetric space. The compact
subgroup `K` lies in the fixed group of the involution and agrees with it near the
identity. This is the usual open-subgroup condition on the fixed group. The map
`j` identifies the inner product space `V` with the negative tangent eigenspace.
The intertwining equation identifies `ρ` with the differential of conjugation
on that space. Its range is the image denoted by `K` in the question's quotient.
-/

namespace OMA.S_mo_490803

open Filter
open scoped ContDiff Manifold Topology

/-- The quotient of the normalizer by the subgroup, taken inside the normalizer. -/
abbrev normalizerQuotient {O : Type*} [Group O] (H : Subgroup O) :=
  (Subgroup.normalizer (H : Set O)) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set O))

/-- Is the orthogonal normalizer of the isotropy image always a finite extension? -/
theorem main :
    ∀ (E G V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (σ : G ≃* G) (K : Subgroup G) (j : V →ₗ[ℝ] E) (ρ : K →* (V ≃ₗᵢ[ℝ] V)),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ → Function.Involutive σ →
      IsCompact (K : Set G) → (∀ k ∈ K, σ k = k) →
      (∀ᶠ g in 𝓝 (1 : G), σ g = g → g ∈ K) →
      Function.Injective j →
      (∀ x : E, x ∈ LinearMap.range j ↔
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ (1 : G) x = -x) →
      (∀ (k : K) (v : V), j (ρ k v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (MulAut.conj (k : G)) (1 : G) (j v)) →
      Finite (normalizerQuotient ρ.range) := by
  sorry

end OMA.S_mo_490803
