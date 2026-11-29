import Mathlib

/-!
# Impossibility of trisecting the angle and doubling the cube (statement B)

Formalizer B (Gauss), written blind to statement A. Elementary phrasing: points are pairs of real
coordinates `(x, y) : ℝ × ℝ`, and every geometric notion (on a line, on a circle, distance, angle)
is written out with explicit coordinate formulas. We never use `dist` on `ℝ × ℝ`, because Mathlib's
metric on a product is the sup metric, not the Euclidean one.

## Mapping from the source quote to the Lean

* "using only two tools: an unmarked straightedge and a compass" ↦ the inductive predicate
  `Constructible`, whose only ways of producing a new point are the three intersection rules below.
* starting data: the given unit segment (the edge of the given cube) ↦ `Constructible.base0`
  (the point `(0, 0)`) and `Constructible.base1` (the point `(1, 0)`), at distance 1.
* straightedge: the line through two different constructed points `a ≠ b` ↦ `OnLine a b p`.
* compass: the circle centred at a constructed point `c` through another constructed point `d ≠ c`
  ↦ `OnCircle c d p`, i.e. `sqDist c p = sqDist c d`.
* "intersection points of two distinct lines or circles" ↦ `Constructible.lineLine`
  (the lines are distinct: not both `c` and `d` lie on line `ab`), `Constructible.lineCircle`
  (a line and a circle are never the same curve), `Constructible.circleCircle`
  (the circles are distinct: different centres or different squared radii).
* "a finite sequence of steps" ↦ `Constructible` is inductive, so every derivation is finite.
* "an angle" with constructed points ↦ `angle a o b`, the unoriented angle at vertex `o` between the
  rays `o→a` and `o→b`, a number in `[0, π]` given by the usual arccos-of-cosine formula.
* "an angle equal to one third of a given arbitrary angle … impossible … for arbitrary angles"
  ↦ `TrisectionImpossible`: there is a constructed angle `∠AOB` (with `A ≠ O`, `B ≠ O`) such that
  no three constructed points `Q, P, R` (with `Q ≠ P`, `R ≠ P`) make the angle `∠QPR = ∠AOB / 3`.
  This is one fixed angle, not every angle (a right angle can be trisected).
* "the edge of a second cube whose volume is double that of the first … impossible" ↦
  `CubeDoublingImpossible`: no two constructed points are at Euclidean distance `d` with `d ^ 3 = 2`
  (the first cube has edge 1, so volume 1, and the second would have volume `d ^ 3 = 2`).
* "and" joining the two problems ↦ `Statement := TrisectionImpossible ∧ CubeDoublingImpossible`.
-/

namespace TuriMath.TrisectionAndCubeDoubling.B

/-- Squared Euclidean distance between two points of the plane, in coordinates. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `p` lies on the straight line through `a` and `b` (meant for `a ≠ b`): the vectors `b - a`
and `p - a` are parallel (their 2×2 determinant vanishes). -/
def OnLine (a b p : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (p.2 - a.2) = (b.2 - a.2) * (p.1 - a.1)

/-- `p` lies on the circle centred at `c` passing through `d`. -/
def OnCircle (c d p : ℝ × ℝ) : Prop := sqDist c p = sqDist c d

/-- Points constructible with straightedge and compass from the unit segment `(0,0)`–`(1,0)`. -/
inductive Constructible : ℝ × ℝ → Prop
  | base0 : Constructible (0, 0)
  | base1 : Constructible (1, 0)
  /-- Intersection of two distinct lines, each through two different constructed points. -/
  | lineLine {a b c d p : ℝ × ℝ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → ¬ (OnLine a b c ∧ OnLine a b d) →
      OnLine a b p → OnLine c d p → Constructible p
  /-- Intersection of a line (through `a ≠ b`) with a circle (centre `c`, through `d ≠ c`). -/
  | lineCircle {a b c d p : ℝ × ℝ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d →
      OnLine a b p → OnCircle c d p → Constructible p
  /-- Intersection of two distinct circles (centre `c₁` through `d₁`, centre `c₂` through `d₂`). -/
  | circleCircle {c₁ d₁ c₂ d₂ p : ℝ × ℝ} :
      Constructible c₁ → Constructible d₁ → Constructible c₂ → Constructible d₂ →
      c₁ ≠ d₁ → c₂ ≠ d₂ → (c₁ ≠ c₂ ∨ sqDist c₁ d₁ ≠ sqDist c₂ d₂) →
      OnCircle c₁ d₁ p → OnCircle c₂ d₂ p → Constructible p

/-- The unoriented angle `∠aob ∈ [0, π]` at vertex `o`, from the coordinate formula
`cos ∠aob = ⟨a - o, b - o⟩ / (|a - o| |b - o|)`. Meant for `a ≠ o` and `b ≠ o`. -/
noncomputable def angle (a o b : ℝ × ℝ) : ℝ :=
  Real.arccos
    (((a.1 - o.1) * (b.1 - o.1) + (a.2 - o.2) * (b.2 - o.2)) /
      (Real.sqrt (sqDist a o) * Real.sqrt (sqDist b o)))

/-- Part (1): some constructible angle has a third that no constructible angle equals. -/
def TrisectionImpossible : Prop :=
  ∃ a o b : ℝ × ℝ, Constructible a ∧ Constructible o ∧ Constructible b ∧ a ≠ o ∧ b ≠ o ∧
    ∀ q p r : ℝ × ℝ, Constructible q → Constructible p → Constructible r → q ≠ p → r ≠ p →
      angle q p r ≠ angle a o b / 3

/-- Part (2): no two constructible points are at distance `d` with `d ^ 3 = 2`, i.e. `d = ∛2`. -/
def CubeDoublingImpossible : Prop :=
  ∀ p q : ℝ × ℝ, Constructible p → Constructible q → Real.sqrt (sqDist p q) ^ 3 ≠ 2

/-- Wantzel (1837): angle trisection and cube doubling are impossible with straightedge and compass. -/
def Statement : Prop := TrisectionImpossible ∧ CubeDoublingImpossible

/-! ## Sanity section: the hypotheses can hold, and the definitions do what they say -/

/-- The given unit segment really has length 1: `sqDist (0,0) (1,0) = 1`. -/
example : sqDist (0, 0) (1, 0) = 1 := by norm_num [sqDist]

/-- The construction rules fire: `(2, 0)` is where the line `(0,0)(1,0)` meets the circle
centred at `(1,0)` through `(0,0)`. -/
example : Constructible (2, 0) :=
  Constructible.lineCircle (a := (0, 0)) (b := (1, 0)) (c := (1, 0)) (d := (0, 0))
    .base0 .base1 .base1 .base0 (by simp) (by simp)
    (by norm_num [OnLine]) (by norm_num [OnCircle, sqDist])

/-- The apex of the equilateral triangle on the unit segment is constructible
(two unit circles centred at `(0,0)` and `(1,0)`). -/
theorem apex_constructible : Constructible (1 / 2, Real.sqrt 3 / 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine Constructible.circleCircle (c₁ := (0, 0)) (d₁ := (1, 0)) (c₂ := (1, 0)) (d₂ := (0, 0))
    .base0 .base1 .base1 .base0 (by simp) (by simp) (Or.inl (by simp)) ?_ ?_
  · simp only [OnCircle, sqDist]; nlinarith
  · simp only [OnCircle, sqDist]; nlinarith

/-- The angle formula is right on a concrete case: the angle at `(0,0)` between `(1,0)` and the
apex `(1/2, √3/2)` is `π / 3` (60°), whose third, 20°, is the classical non-trisectable case. -/
example : angle (1, 0) (0, 0) (1 / 2, Real.sqrt 3 / 2) = Real.pi / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : sqDist (1 / 2, Real.sqrt 3 / 2) (0, 0) = 1 := by simp only [sqDist]; nlinarith
  have hs1 : sqDist (1, 0) (0, 0) = 1 := by norm_num [sqDist]
  rw [angle, hs, hs1, ← Real.cos_pi_div_three]
  norm_num
  rw [← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- And a right angle: at `(0,0)` between `(1,0)` and `(0,1)` it is `π / 2`. -/
example : angle (1, 0) (0, 0) (0, 1) = Real.pi / 2 := by
  norm_num [angle, sqDist]

/-- The hypotheses of part (1) can all hold at once: three constructible points with
`a ≠ o`, `b ≠ o`, forming a non-degenerate (60°) angle. -/
example : ∃ a o b : ℝ × ℝ, Constructible a ∧ Constructible o ∧ Constructible b ∧ a ≠ o ∧ b ≠ o :=
  ⟨(1, 0), (0, 0), (1 / 2, Real.sqrt 3 / 2), .base1, .base0, apex_constructible,
    by simp, by simp⟩

/-- Part (2) is not vacuous: the base segment has length `√1 = 1`, and `1 ^ 3 = 1 ≠ 2`;
the distance `(1,0)`–`(2,0)` is also 1, and `(0,0)`–`(2,0)` is 2 with `2 ^ 3 = 8 ≠ 2`. -/
example : Real.sqrt (sqDist (0, 0) (1, 0)) ^ 3 ≠ 2 := by norm_num [sqDist]

example : Real.sqrt (sqDist (0, 0) (2, 0)) ^ 3 = 8 := by
  have : sqDist ((0 : ℝ), (0 : ℝ)) (2, 0) = 2 ^ 2 := by norm_num [sqDist]
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

/-- The number the cube problem asks for exists: a real `d ≥ 0` with `d ^ 3 = 2` (namely `2^(1/3)`). -/
example : ∃ d : ℝ, 0 ≤ d ∧ d ^ 3 = 2 :=
  ⟨(2 : ℝ) ^ ((1 : ℝ) / 3), by positivity, by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩

end TuriMath.TrisectionAndCubeDoubling.B
