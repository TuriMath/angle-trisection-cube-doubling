import Mathlib

/-!
# Impossibility of trisecting the angle and doubling the cube (statement A)

Formalizer A (Noether). Freek 100, item 8. Wantzel (1837).

Choices:
* The Euclidean plane is `ℂ` (as a real inner product space), so lines, circles, distances and
  angles are Mathlib's: `line[ℝ, a, b]` (`affineSpan ℝ {a, b}`), `Metric.sphere`, `dist`,
  `EuclideanGeometry.angle` (unoriented, in `[0, π]`).
* The two given points at distance 1 are `0` and `1`. Any unit segment is carried to this one by a
  similarity, which preserves every straightedge-and-compass step, so nothing is lost.
* Constructibility is the inductive closure under the three geometric moves (not the algebraic
  "square roots and field operations" description, which is what the proof must establish).
  An inductive predicate holds exactly for points reached by a finite sequence of moves.
-/

namespace TuriMath.TrisectionAndCubeDoubling.A

open EuclideanGeometry

/-- Points of the plane `ℂ` constructible by straightedge and compass from the unit segment `0`–`1`.

* `zero`, `one`: the two given points.
* `lineLine`: a common point of two distinct lines, each drawn through two distinct constructed
  points.
* `lineCircle`: a common point of a line (through two distinct constructed points) and a circle
  (centred at a constructed point, through another, distinct, constructed point).
* `circleCircle`: a common point of two distinct such circles. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | lineLine {a b c d z : ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
      z ∈ line[ℝ, a, b] → z ∈ line[ℝ, c, d] → Constructible z
  | lineCircle {a b c d z : ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d →
      z ∈ line[ℝ, a, b] → z ∈ Metric.sphere c (dist d c) → Constructible z
  | circleCircle {a b c d z : ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → Metric.sphere a (dist b a) ≠ Metric.sphere c (dist d c) →
      z ∈ Metric.sphere a (dist b a) → z ∈ Metric.sphere c (dist d c) → Constructible z

/-- Source → Lean, one line each.

* "Angle trisection … using only … an unmarked straightedge and a compass" → `Constructible`
  (the three moves above, from the unit segment `0`–`1`).
* "a given arbitrary angle" → an angle `∠ A O B` with `A`, `O`, `B` constructible, `A ≠ O`,
  `B ≠ O` (the given angle must itself be constructible from the starting data).
* "impossible to solve for arbitrary angles" → `∃` such an angle for which the construction fails;
  not "every angle fails" (a right angle can be trisected).
* "the construction of an angle equal to one third of [it]" → constructible `X`, `Y`, `Z` with
  `X ≠ Y`, `Z ≠ Y` and `∠ X Y Z = ∠ A O B / 3`; the new angle may be placed anywhere.
  The claim negates its existence.
* "and" → `∧`: the statement has two parts.
* "Given the edge of a cube" → the unit segment `0`–`1`, edge length `dist 0 1`.
* "the edge of a second cube whose volume is double that of the first" → a segment `p`–`q`
  with `dist p q ^ 3 = 2 * dist 0 1 ^ 3`.
* "impossible to construct by using only a compass and straightedge" → no constructible `p`, `q`
  give such a segment. -/
def Statement : Prop :=
  (∃ A O B : ℂ, Constructible A ∧ Constructible O ∧ Constructible B ∧ A ≠ O ∧ B ≠ O ∧
      ¬ ∃ X Y Z : ℂ, Constructible X ∧ Constructible Y ∧ Constructible Z ∧ X ≠ Y ∧ Z ≠ Y ∧
          ∠ X Y Z = ∠ A O B / 3) ∧
    ¬ ∃ p q : ℂ, Constructible p ∧ Constructible q ∧
        dist p q ^ 3 = 2 * dist (0 : ℂ) 1 ^ 3

/-! ## Sanity section

The statement has no hypotheses of its own; it is a conjunction of an existential and a negated
existential. The hypotheses live in the constructors of `Constructible` and in the side conditions
of the given angle. The examples below show each can be met at once. -/

/-- The starting data is a unit segment. -/
example : dist (0 : ℂ) 1 = 1 := by simp

/-- `-1` is constructible: line through `0`, `1` meets the circle centred `0` through `1`. -/
theorem constructible_neg_one : Constructible (-1) := by
  refine Constructible.lineCircle (a := 0) (b := 1) (c := 0) (d := 1)
    .zero .one .zero .one zero_ne_one zero_ne_one ?_ ?_
  · have h : (-1 : ℂ) = AffineMap.lineMap (0 : ℂ) 1 (-1 : ℝ) := by
      simp [AffineMap.lineMap_apply]
    rw [h]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · simp

/-- `2` is constructible: line through `0`, `1` meets the circle centred `1` through `0`. -/
theorem constructible_two : Constructible 2 := by
  refine Constructible.lineCircle (a := 0) (b := 1) (c := 1) (d := 0)
    .zero .one .one .zero zero_ne_one one_ne_zero ?_ ?_
  · have h : (2 : ℂ) = AffineMap.lineMap (0 : ℂ) 1 (2 : ℝ) := by
      simp [AffineMap.lineMap_apply]
    rw [h]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · simp [dist_eq_norm]
    norm_num

/-- `ω = 1/2 + (√3/2) i`, the apex of the equilateral triangle on `0`–`1`. -/
noncomputable def ω : ℂ := ⟨1 / 2, √3 / 2⟩

lemma dist_ω_zero : dist ω 0 = 1 := by
  rw [dist_zero_right, Complex.norm_def, Complex.normSq_apply]
  simp [ω]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]; norm_num

lemma dist_ω_one : dist ω 1 = 1 := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  simp [ω]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The circle-circle move can fire: the distinct circles centred `0` through `1` and centred `1`
through `0` meet at `ω`. -/
theorem constructible_ω : Constructible ω := by
  refine Constructible.circleCircle (a := 0) (b := 1) (c := 1) (d := 0)
    .zero .one .one .zero zero_ne_one one_ne_zero ?_ ?_ ?_
  · intro h
    have h0 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) (dist (1 : ℂ) 0) := by
      simp only [Metric.mem_sphere, Complex.dist_eq]; norm_num
    have h1 : (-1 : ℂ) ∉ Metric.sphere (1 : ℂ) (dist (0 : ℂ) 1) := by
      simp only [Metric.mem_sphere, Complex.dist_eq]; norm_num
    exact h1 (h ▸ h0)
  · rw [Metric.mem_sphere, dist_ω_zero]; simp
  · rw [Metric.mem_sphere, dist_ω_one]; simp

lemma ω_not_mem_line : ω ∉ line[ℝ, (0 : ℂ), 1] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  rintro ⟨r, hr⟩
  have := congrArg Complex.im hr
  simp [AffineMap.lineMap_apply, ω] at this
  have : (0 : ℝ) < √3 := by positivity
  linarith

/-- The line-line move can fire: the distinct lines `0`–`1` and `0`–`ω` meet at `0`. -/
example : Constructible 0 := by
  refine Constructible.lineLine (a := 0) (b := 1) (c := 0) (d := ω)
    .zero .one .zero constructible_ω zero_ne_one ?_ ?_ ?_ ?_
  · intro h; exact ω_not_mem_line (h ▸ left_mem_affineSpan_pair ℝ _ _)
  · intro h
    have := (h ▸ right_mem_affineSpan_pair ℝ (0 : ℂ) ω : ω ∈ line[ℝ, (0 : ℂ), 1])
    exact ω_not_mem_line this
  · exact left_mem_affineSpan_pair ℝ _ _
  · exact left_mem_affineSpan_pair ℝ _ _

/-- The side conditions of the given angle can all hold: `1`, `0`, `ω` are constructible,
`1 ≠ 0` and `ω ≠ 0` (this is the 60° angle). -/
example : ∃ A O B : ℂ, Constructible A ∧ Constructible O ∧ Constructible B ∧ A ≠ O ∧ B ≠ O :=
  ⟨1, 0, ω, .one, .zero, constructible_ω, one_ne_zero, fun h => by
    simpa [h] using dist_ω_zero⟩

/-- The two side conditions of a trisecting angle `X ≠ Y`, `Z ≠ Y` can hold with constructible
points. -/
example : ∃ X Y Z : ℂ, Constructible X ∧ Constructible Y ∧ Constructible Z ∧ X ≠ Y ∧ Z ≠ Y :=
  ⟨1, 0, -1, .one, .zero, constructible_neg_one, one_ne_zero, by norm_num⟩

/-- The cube-edge condition is satisfiable in `ℂ` (by a pair that is not constructible, which is
the content of the theorem): `0` and `∛2` work. -/
example : ∃ p q : ℂ, dist p q ^ 3 = 2 * dist (0 : ℂ) 1 ^ 3 := by
  refine ⟨0, ((2 : ℝ) ^ ((1 : ℝ) / 3) : ℝ), ?_⟩
  rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

end TuriMath.TrisectionAndCubeDoubling.A
