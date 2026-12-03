import OMAStatements.S_mo_428242
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Detecting isometries into a metric space

Source: https://mathoverflow.net/questions/428242
Credit: @Midvoy
-/

namespace OMA.S_mo_428242

private theorem coord_le (x y : C0) (i : ℕ) : |x i - y i| ≤ dist x y :=
  BoundedContinuousFunction.dist_coe_le_dist (f := x.toBCF) (g := y.toBCF) i

private theorem dist_le_coords {x y : C0} {r : ℝ} :
    dist x y ≤ r ↔ ∀ i, |x i - y i| ≤ r :=
  BoundedContinuousFunction.dist_le_iff_of_nonempty (f := x.toBCF) (g := y.toBCF)

private theorem coord_zero (x : C0) (i : ℕ) : |x i| ≤ dist x 0 := by
  simpa using coord_le x 0 i

private theorem spike_apply (i j : ℕ) (r : ℝ) :
    spike i r j = if j = i then r else 0 := rfl

private theorem spike_dist (i : ℕ) (s t : ℝ) :
    dist (spike i s) (spike i t) = |s - t| := by
  refine le_antisymm (dist_le_coords.mpr fun j => ?_) ?_
  · by_cases h : j = i <;> simp [spike_apply, h]
  · simpa [spike_apply] using coord_le (spike i s) (spike i t) i

private theorem nonexp {A M : Type*} [MetricSpace A] [MetricSpace M]
    {f : A → M} (hf : LipschitzWith 1 f) (x y : A) :
    dist (f x) (f y) ≤ dist x y := by
  simpa using hf.dist_le_mul x y

/-- The two outside legs of a path may be estimated in the domain. -/
private theorem bridge {A M : Type*} [MetricSpace A] [MetricSpace M]
    {f : A → M} (hf : LipschitzWith 1 f) (a x y b : A) :
    dist (f a) (f b) ≤ dist a x + dist (f x) (f y) + dist y b :=
  (dist_triangle4 (f a) (f x) (f y) (f b)).trans
    (add_le_add (add_le_add (nonexp hf a x) le_rfl) (nonexp hf y b))

/-- At this radius the selected coordinate controls both distances. -/
private theorem spike_legs (x : C0) (i : ℕ) (t : ℝ) (ht : 2 * dist x 0 ≤ t) :
    dist (spike i t) x ≤ t - x i ∧ dist x (spike i (-t)) ≤ t + x i := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (coord_zero x i)
  have h0 : 0 ≤ dist x 0 := dist_nonneg
  constructor
  · apply dist_le_coords.mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [spike_apply, if_pos rfl]
      exact (abs_of_nonneg (by linarith)).le
    · simp only [spike_apply, if_neg hj, zero_sub, abs_neg]
      linarith [coord_zero x j]
  · apply dist_le_coords.mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [spike_apply, if_pos rfl, sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [spike_apply, if_neg hj, sub_zero]
      linarith [coord_zero x j]

private theorem whole_lower {M : Type*} [MetricSpace M] {f : C0 → M}
    (hf : LipschitzWith 1 f)
    (htest : ∀ i n : ℕ, dist (f (spike i n)) (f (spike i (-(n : ℝ)))) = 2 * n)
    (x y : C0) (i : ℕ) : x i - y i ≤ dist (f x) (f y) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * max (dist x 0) (dist y 0))
  have hx : 2 * dist x 0 ≤ (n : ℝ) := by linarith [le_max_left (dist x 0) (dist y 0)]
  have hy : 2 * dist y 0 ≤ (n : ℝ) := by linarith [le_max_right (dist x 0) (dist y 0)]
  have h := bridge hf (spike i n) x y (spike i (-(n : ℝ)))
  rw [htest] at h
  linarith [(spike_legs x i n hx).1, (spike_legs y i n hy).2]

private theorem whole_isometry {M : Type*} [MetricSpace M] {f : C0 → M}
    (hf : LipschitzWith 1 f)
    (htest : ∀ i n : ℕ, dist (f (spike i n)) (f (spike i (-(n : ℝ)))) = 2 * n) :
    Isometry f := by
  refine isometry_iff_dist_eq.mpr fun x y => le_antisymm (nonexp hf x y) ?_
  apply dist_le_coords.mpr
  intro i
  have hyx := whole_lower hf htest y x i
  rw [dist_comm (f y) (f x)] at hyx
  exact abs_le.mpr ⟨by linarith, whole_lower hf htest x y i⟩

private theorem ball_coord (x : Ball) (i : ℕ) : |x.1 i| ≤ 1 :=
  (coord_zero x.1 i).trans x.property

/-- Replace one coordinate of a point of the ball by a value in the unit interval. -/
private def face (x : Ball) (i : ℕ) (r : ℝ) (hr : |r| ≤ 1) : Ball :=
  ⟨x.1 + spike i (r - x.1 i), by
    apply dist_le_coords.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa [ZeroAtInftyContinuousMap.add_apply, spike_apply] using hr
    · simpa [ZeroAtInftyContinuousMap.add_apply, spike_apply, hj] using ball_coord x j⟩

private theorem face_apply (x : Ball) (i j : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    (face x i r hr).1 j = if j = i then r else x.1 j := by
  by_cases h : j = i <;> simp [face, ZeroAtInftyContinuousMap.add_apply, spike_apply, h]

private theorem face_leg (x : Ball) (i : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    dist (face x i r hr) x ≤ |r - x.1 i| := by
  change dist (face x i r hr).1 x.1 ≤ _
  apply dist_le_coords.mpr
  intro j
  by_cases hj : j = i <;> simp [face_apply, hj]

private theorem opposite_faces (a b : Ball) (i : ℕ)
    (ha : a.1 i = 1) (hb : b.1 i = -1) : dist a b = 2 := by
  have h := coord_le a.1 b.1 i
  rw [ha, hb] at h
  norm_num at h
  change dist a.1 b.1 = 2
  refine le_antisymm ?_ h
  have htri := dist_triangle a.1 (0 : C0) b.1
  rw [dist_comm (0 : C0) b.1] at htri
  have ha' : dist a.1 0 ≤ 1 := a.property
  have hb' : dist b.1 0 ≤ 1 := b.property
  linarith

private theorem ball_lower {M : Type*} [MetricSpace M] {f : Ball → M}
    (hf : LipschitzWith 1 f)
    (htest : ∀ x y : Ball, dist x y = 2 → dist (f x) (f y) = 2)
    (x y : Ball) (i : ℕ) : x.1 i - y.1 i ≤ dist (f x) (f y) := by
  let a := face x i 1 (by norm_num)
  let b := face y i (-1) (by norm_num)
  have hab := opposite_faces a b i (by simp [a, face_apply]) (by simp [b, face_apply])
  have h := bridge hf a x y b
  rw [htest a b hab] at h
  have hax : dist a x ≤ 1 - x.1 i := by
    have hx := (abs_le.mp (ball_coord x i)).2
    simpa [a, abs_of_nonneg (sub_nonneg.mpr hx)] using face_leg x i 1 (by norm_num)
  have hyb : dist y b ≤ -(-1 - y.1 i) := by
    have hy := (abs_le.mp (ball_coord y i)).1
    rw [dist_comm y b]
    simpa [b, abs_of_nonpos (sub_nonpos.mpr hy)] using face_leg y i (-1) (by norm_num)
  linarith

private theorem ball_isometry {M : Type*} [MetricSpace M] {f : Ball → M}
    (hf : LipschitzWith 1 f)
    (htest : ∀ x y : Ball, dist x y = 2 → dist (f x) (f y) = 2) :
    Isometry f := by
  refine isometry_iff_dist_eq.mpr fun x y => le_antisymm (nonexp hf x y) ?_
  change dist x.1 y.1 ≤ _
  apply dist_le_coords.mpr
  intro i
  have hyx := ball_lower hf htest y x i
  rw [dist_comm (f y) (f x)] at hyx
  exact abs_le.mpr ⟨by linarith, ball_lower hf htest x y i⟩

end OMA.S_mo_428242

open OMA.S_mo_428242 in
theorem OMA.solution : type_of% @OMA.S_mo_428242.main := by
  intro M _
  constructor
  · constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, hf.lipschitz, fun i n => ?_⟩
      rw [hf.dist_eq, spike_dist, sub_neg_eq_add, abs_of_nonneg (by positivity)]
      ring
    · rintro ⟨f, hf, htest⟩
      exact ⟨f, whole_isometry hf htest⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, hf.lipschitz, fun x y hxy => (hf.dist_eq x y).trans hxy⟩
    · rintro ⟨f, hf, htest⟩
      exact ⟨f, ball_isometry hf htest⟩
