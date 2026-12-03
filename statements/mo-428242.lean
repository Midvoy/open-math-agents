import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Isometric embeddings of real `c₀` and its closed unit ball

Source: https://mathoverflow.net/questions/428242
Credit: @Midvoy

Damian Sobota asks for criteria for a metric space to contain an isometric copy
of `c₀` or of its unit ball. We give a separate criterion for each domain.
For the whole space it suffices for a nonexpansive map to preserve distances
between opposite integer multiples of each coordinate vector. For the ball
it suffices to preserve the pairs at distance two. The target is any metric
space, and the maps need not be linear.
-/

namespace OMA.S_mo_428242

open scoped ZeroAtInfty

/-- Real null sequences, with the supremum metric. -/
abbrev C0 := C₀(ℕ, ℝ)

/-- The closed unit ball of real null sequences. -/
abbrev Ball := Metric.closedBall (0 : C0) 1

/-- The sequence with value `r` in coordinate `i` and zero elsewhere. -/
def spike (i : ℕ) (r : ℝ) : C0 where
  toFun j := if j = i then r else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite]
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_cofinite_ne i] with j h
    simp [h]

theorem main : ∀ (M : Type*) [MetricSpace M],
    ((∃ f : C0 → M, Isometry f) ↔
      ∃ f : C0 → M, LipschitzWith 1 f ∧ ∀ i n : ℕ,
        dist (f (spike i n)) (f (spike i (-(n : ℝ)))) = 2 * n) ∧
    ((∃ f : Ball → M, Isometry f) ↔
      ∃ f : Ball → M, LipschitzWith 1 f ∧ ∀ x y : Ball,
        dist x y = 2 → dist (f x) (f y) = 2) := by
  sorry

end OMA.S_mo_428242
