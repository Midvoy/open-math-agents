import OMAStatements.S_mo_490803
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Source: https://mathoverflow.net/questions/490803
Credit: @Midvoy

Take the flat Hermitian line, with its group of translations and the involution
`z ↦ -z`. Its fixed subgroup is trivial and its negative tangent eigenspace is
the whole real plane. Every rotation therefore survives in the normalizer quotient.
-/

open OMA.S_mo_490803
open scoped ContDiff Manifold Topology

private abbrev Translations := Multiplicative ℂ
private abbrev Orthogonal := ℂ ≃ₗᵢ[ℝ] ℂ

-- Give the additive group of the complex plane multiplicative Lie-group notation.
noncomputable local instance : ChartedSpace ℂ Translations := inferInstanceAs (ChartedSpace ℂ ℂ)
local instance : ConnectedSpace Translations := inferInstanceAs (ConnectedSpace ℂ)

local instance : LieGroup 𝓘(ℝ, ℂ) ∞ Translations where
  toIsManifold := inferInstanceAs (IsManifold 𝓘(ℝ, ℂ) ∞ ℂ)
  contMDiff_mul := ContMDiffAdd.contMDiff_add (I := 𝓘(ℝ, ℂ)) (n := ∞) (G := ℂ)
  contMDiff_inv := LieAddGroup.contMDiff_neg (I := 𝓘(ℝ, ℂ)) (n := ∞) (G := ℂ)

-- Each point symmetry of this example is a holomorphic isometry of the Hermitian line.
private theorem hermitian_reflection (p : ℂ) :
    let s := AffineIsometryEquiv.pointReflection ℂ p
    Differentiable ℂ s ∧ Function.Involutive s ∧ ∀ z, s z = z ↔ z = p := by
  refine ⟨?_, AffineIsometryEquiv.pointReflection_involutive p, fun _ =>
    AffineIsometryEquiv.pointReflection_fixed_iff⟩
  change Differentiable ℂ (fun z : ℂ => (p - z) + p)
  exact ((differentiable_const p).sub differentiable_id).add (differentiable_const p)

private theorem infinite_orthogonal : Infinite Orthogonal := by
  let : Infinite (Set.Ioc (-Real.pi) Real.pi) := Set.Ioc.infinite (neg_lt_self Real.pi_pos)
  let : Infinite Circle := Infinite.of_injective Circle.argEquiv.symm Circle.argEquiv.symm.injective
  exact Infinite.of_injective rotation (Function.LeftInverse.injective rotationOf_rotation)

private theorem infinite_quotient : Infinite (normalizerQuotient (⊥ : Subgroup Orthogonal)) := by
  let := infinite_orthogonal
  unfold normalizerQuotient
  rw [Subgroup.bot_subgroupOf, Subgroup.normalizer_eq_top]
  exact Infinite.of_injective _ (QuotientGroup.quotientBot.trans Subgroup.topEquiv).symm.injective

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490803.main) := by
  intro h
  let σ : Translations ≃* Translations := MulEquiv.ofBijective invMonoidHom inv_involutive.bijective
  let K : Subgroup Translations := ⊥
  let ρ : K →* Orthogonal := 1
  have fixed (g : Translations) : σ g = g ↔ g ∈ K := by
    change -g.toAdd = g.toAdd ↔ g.toAdd = 0
    simpa [AffineIsometryEquiv.pointReflection_apply] using (hermitian_reflection 0).2.2 g.toAdd
  have hfin := h ℂ Translations ℂ σ K (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ρ
    (LieAddGroup.contMDiff_neg (I := 𝓘(ℝ, ℂ)) (n := ∞) (G := ℂ))
    inv_involutive (by simp [K])
    (fun k hk => (fixed k).2 hk) (Filter.Eventually.of_forall fun g => (fixed g).1)
    Function.injective_id
    (by
      intro x
      change x ∈ LinearMap.range (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ↔
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => -z) 0 x = -x
      rw [mfderiv_eq_fderiv]
      change x ∈ LinearMap.range (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ↔
        (fderiv ℝ (-id : ℂ → ℂ) 0) x = -x
      simp [fderiv_neg, fderiv_id])
    (by
      intro k v
      have hk : (k : Translations) = 1 := k.property
      rw [hk]
      change v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (MulAut.conj (1 : Translations)) 1 v
      have hc : (⇑(MulAut.conj (1 : Translations))) = id := by
        funext z
        simp
      rw [hc, mfderiv_id]
      rfl)
  rw [show ρ.range = ⊥ from MonoidHom.range_one] at hfin
  exact (not_finite_iff_infinite.mpr infinite_quotient) hfin
