import Std

/-!
Finite algebraic checks for the degree-at-most-14 case of MathOverflow 136061.
The accompanying derivation identifies the matrices with sampled Fourier forms.
Only rational arithmetic is used. A pair (a,b) denotes a + b √(29/120).
-/

namespace MO136061.Certificate

private structure Quadratic where
  a : Rat
  b : Rat
  deriving BEq, Inhabited

private def rational (a : Rat) : Quadratic := ⟨a, 0⟩
private def radicand : Rat := 29 / 120
private instance (n : Nat) : OfNat Quadratic n := ⟨rational n⟩
private instance : Add Quadratic := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Sub Quadratic := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Neg Quadratic := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Mul Quadratic := ⟨fun x y =>
  ⟨x.a * y.a + radicand * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

/-- The sign in the real embedding with positive square root. -/
private def positive (x : Quadratic) : Bool :=
  if x.a ≥ 0 then
    if x.b ≥ 0 then decide (x.a > 0 ∨ x.b > 0)
    else decide (x.a * x.a > radicand * x.b * x.b)
  else decide (x.b > 0 ∧ radicand * x.b * x.b > x.a * x.a)

private def chebyshev (z : Quadratic) : Nat → Quadratic
  | 0 => 1
  | 1 => z
  | n + 2 => 2 * z * chebyshev z (n + 1) - chebyshev z n

/-- Mean of cos(kθ) over the six rotations of both sample angles. -/
private def moment (z : Quadratic) (k : Nat) : Quadratic :=
  if k % 6 == 0 then chebyshev z (k / 6) else 0

private abbrev MatrixFn := Nat → Nat → Quadratic

/-- Matrix entries in the cosine or sine block, indexed by actual frequencies. -/
private def entry (n : Nat) (z lam : Quadratic) (sine : Bool) (i j : Nat) : Quadratic :=
  let ij := rational (((i * j : Nat) : Rat) / ((n * n : Nat) : Rat))
  let diff := (1 + ij) * moment z (max i j - min i j)
  let sum := (1 - ij) * moment z (i + j)
  let gram := rational (1 / 2) * (if sine then diff - sum else diff + sum)
  let weight := rational (8 / (((i * i : Nat) : Rat) - 1))
  gram - (if i == j then lam * weight else 0)

private def determinant : Nat → MatrixFn → Quadratic
  | 0, _ => 1
  | k + 1, m =>
    ((List.range (k + 1)).map fun j =>
      let minor := fun i l => m (i + 1) (if l < j then l else l + 1)
      let term := m 0 j * determinant k minor
      if j % 2 == 0 then term else -term).foldl (· + ·) 0

private def positiveMinors (m : MatrixFn) (freqs : List Nat) : Bool :=
  let indexed := fun i j => m (freqs[i]?.getD 0) (freqs[j]?.getD 0)
  (List.range freqs.length).all fun k => positive (determinant (k + 1) indexed)

private def verify (n : Nat) (z lam ratio : Quadratic) (others : List Nat) : Bool :=
  let cosBlock := entry n z lam false
  let sinBlock := entry n z lam true
  let nullVector := (3 :: others).all fun i =>
    (cosBlock i 3 + (if n ≥ 9 then ratio * cosBlock i 9 else 0)) == 0
  nullVector && positiveMinors cosBlock others && positiveMinors sinBlock others

private def smallCase := verify 7 1 1 0 [5, 7]

private def largeCase : Bool :=
  let z : Quadratic := ⟨0, 1⟩
  let d := 2 * z - 1
  let lam := rational (1 / 2) * (1 + z) * (1 + 10 * d * d)
  verify 13 z lam (10 * d) [5, 7, 9, 11, 13]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The proposed null direction is exact and all complementary leading
principal minors are strictly positive, in each of the two degree ranges. -/
theorem finiteCertificates : smallCase = true ∧ largeCase = true := by decide +kernel

#print axioms finiteCertificates

end MO136061.Certificate
