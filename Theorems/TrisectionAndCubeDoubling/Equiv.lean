import Theorems.TrisectionAndCubeDoubling.A
import Theorems.TrisectionAndCubeDoubling.B

/-!
# Equivalence of statements A and B

Statement A lives in `ℂ` with Mathlib's lines, spheres and angles; statement B lives in `ℝ × ℝ`
with explicit coordinate formulas. We use the coordinate bijection `f z = (z.re, z.im)` and show
that every geometric notion of A corresponds to the one of B, so that `Constructible` agrees
under `f`; then the two statements are matched clause by clause.
-/

namespace TuriMath.TrisectionAndCubeDoubling

open EuclideanGeometry

/-- Coordinates of a complex number. -/
def f (z : ℂ) : ℝ × ℝ := (z.re, z.im)

/-- Inverse of `f`. -/
def g (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

@[simp] lemma g_f (z : ℂ) : g (f z) = z := rfl
@[simp] lemma f_g (p : ℝ × ℝ) : f (g p) = p := rfl

lemma f_inj {a b : ℂ} : f a = f b ↔ a = b := by
  constructor
  · intro h
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro rfl; rfl

lemma sqDist_f (p q : ℂ) : B.sqDist (f p) (f q) = dist p q ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [B.sqDist, f]; ring

lemma sqrt_sqDist_f (p q : ℂ) : Real.sqrt (B.sqDist (f p) (f q)) = dist p q := by
  rw [sqDist_f, Real.sqrt_sq dist_nonneg]

lemma mem_line_iff {a b z : ℂ} (hab : a ≠ b) :
    z ∈ line[ℝ, a, b] ↔ B.OnLine (f a) (f b) (f z) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [B.OnLine, f]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
    ring
  · intro h
    have hne : b.re - a.re ≠ 0 ∨ b.im - a.im ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hab (Complex.ext (by linarith [hc.1]) (by linarith [hc.2])).symm
    have hre : ∀ r : ℝ, (AffineMap.lineMap a b r : ℂ).re = a.re + r * (b.re - a.re) := by
      intro r; simp [AffineMap.lineMap_apply]; ring
    have him : ∀ r : ℝ, (AffineMap.lineMap a b r : ℂ).im = a.im + r * (b.im - a.im) := by
      intro r; simp [AffineMap.lineMap_apply]; ring
    rcases hne with h1 | h1
    · refine ⟨(z.re - a.re) / (b.re - a.re), Complex.ext ?_ ?_⟩
      · rw [hre]; field_simp; ring
      · rw [him]; field_simp; linarith
    · refine ⟨(z.im - a.im) / (b.im - a.im), Complex.ext ?_ ?_⟩
      · rw [hre]; field_simp; linarith
      · rw [him]; field_simp; ring

lemma mem_sphere_iff {c d z : ℂ} :
    z ∈ Metric.sphere c (dist d c) ↔ B.OnCircle (f c) (f d) (f z) := by
  rw [Metric.mem_sphere, B.OnCircle, sqDist_f, sqDist_f, dist_comm c z, dist_comm c d]
  constructor
  · intro h; rw [h]
  · intro h; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

lemma line_ne_iff {a b c d : ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    line[ℝ, a, b] ≠ line[ℝ, c, d] ↔ ¬ (B.OnLine (f a) (f b) (f c) ∧ B.OnLine (f a) (f b) (f d)) := by
  rw [← mem_line_iff hab, ← mem_line_iff hab]
  constructor
  · intro h ⟨hc, hd⟩
    apply h
    have hcol : Collinear ℝ {c, d, a, b} :=
      collinear_insert_insert_of_mem_affineSpan_pair hc hd
    have e1 := hcol.affineSpan_eq_of_ne (p₁ := c) (p₂ := d) (by simp) (by simp) hcd
    have e2 := hcol.affineSpan_eq_of_ne (p₁ := a) (p₂ := b) (by simp) (by simp) hab
    rw [e1, e2]
  · intro h e
    apply h
    rw [e]
    exact ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _⟩

lemma sphere_eq_centre {a c : ℂ} {r s : ℝ} (hr : 0 < r)
    (h : Metric.sphere a r = Metric.sphere c s) : a = c := by
  have hm : ∀ u : ℂ, ‖u‖ = 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → dist (a + σ * r * u) c = s := by
    intro u hu σ hσ
    have : a + σ * r * u ∈ Metric.sphere a r := by
      rw [Metric.mem_sphere, Complex.dist_eq]
      simp [hu, abs_of_pos hr]
      rcases hσ with rfl | rfl <;> simp
    rw [h] at this
    exact this
  have key : ∀ u : ℂ, ‖u‖ = 1 → ((a - c) * star u).re = 0 := by
    intro u hu
    have h1 := hm u hu 1 (Or.inl rfl)
    have h2 := hm u hu (-1) (Or.inr rfl)
    rw [Complex.dist_eq] at h1 h2
    have h3 : ‖a + (1:ℝ) * r * u - c‖ ^ 2 = ‖a + ((-1:ℝ)) * r * u - c‖ ^ 2 := by rw [h1, h2]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h3
    have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Complex.sq_norm u
      rw [hu, Complex.normSq_apply] at this
      nlinarith
    simp at h3
    simp
    nlinarith
  have k1 := key 1 (by simp)
  have k2 := key Complex.I (by simp)
  simp at k1 k2
  exact Complex.ext (by linarith) (by linarith)

lemma angle_f (X Y Z : ℂ) : ∠ X Y Z = B.angle (f X) (f Y) (f Z) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, B.angle]
  congr 1
  have h1 : ‖X -ᵥ Y‖ = Real.sqrt (B.sqDist (f X) (f Y)) := by
    rw [sqrt_sqDist_f, vsub_eq_sub, ← dist_eq_norm]
  have h2 : ‖Z -ᵥ Y‖ = Real.sqrt (B.sqDist (f Z) (f Y)) := by
    rw [sqrt_sqDist_f, vsub_eq_sub, ← dist_eq_norm]
  rw [h1, h2]
  congr 1
  rw [Complex.inner]
  simp [f]
  ring

/-- Constructible in A implies constructible in B (after passing to coordinates). -/
lemma toB {z : ℂ} (h : A.Constructible z) : B.Constructible (f z) := by
  induction h with
  | zero => exact B.Constructible.base0
  | one => exact B.Constructible.base1
  | @lineLine a b c d z _ _ _ _ hab hcd hne hz1 hz2 iha ihb ihc ihd =>
    exact B.Constructible.lineLine iha ihb ihc ihd (fun e => hab (f_inj.1 e))
      (fun e => hcd (f_inj.1 e)) ((line_ne_iff hab hcd).1 hne)
      ((mem_line_iff hab).1 hz1) ((mem_line_iff hcd).1 hz2)
  | @lineCircle a b c d z _ _ _ _ hab hcd hz1 hz2 iha ihb ihc ihd =>
    exact B.Constructible.lineCircle iha ihb ihc ihd (fun e => hab (f_inj.1 e))
      (fun e => hcd (f_inj.1 e)) ((mem_line_iff hab).1 hz1) (mem_sphere_iff.1 hz2)
  | @circleCircle a b c d z _ _ _ _ hab hcd hne hz1 hz2 iha ihb ihc ihd =>
    refine B.Constructible.circleCircle iha ihb ihc ihd (fun e => hab (f_inj.1 e))
      (fun e => hcd (f_inj.1 e)) ?_ (mem_sphere_iff.1 hz1) (mem_sphere_iff.1 hz2)
    by_contra hc
    push Not at hc
    obtain ⟨hac, hr⟩ := hc
    apply hne
    have hac' : a = c := f_inj.1 hac
    subst hac'
    have : dist b a = dist d a := by
      have := hr; rw [sqDist_f, sqDist_f] at this
      rw [dist_comm a b, dist_comm a d] at this
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
    rw [this]

/-- Constructible in B implies constructible in A. -/
lemma toA {p : ℝ × ℝ} (h : B.Constructible p) : A.Constructible (g p) := by
  induction h with
  | base0 => exact A.Constructible.zero
  | base1 => exact A.Constructible.one
  | @lineLine a b c d p _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd =>
    have hab' : g a ≠ g b := fun e => hab (by simpa using congrArg f e)
    have hcd' : g c ≠ g d := fun e => hcd (by simpa using congrArg f e)
    exact A.Constructible.lineLine iha ihb ihc ihd hab' hcd'
      ((line_ne_iff hab' hcd').2 (by simpa using hne))
      ((mem_line_iff hab').2 (by simpa using hp1)) ((mem_line_iff hcd').2 (by simpa using hp2))
  | @lineCircle a b c d p _ _ _ _ hab hcd hp1 hp2 iha ihb ihc ihd =>
    have hab' : g a ≠ g b := fun e => hab (by simpa using congrArg f e)
    have hcd' : g c ≠ g d := fun e => hcd (by simpa using congrArg f e)
    exact A.Constructible.lineCircle iha ihb ihc ihd hab' hcd'
      ((mem_line_iff hab').2 (by simpa using hp1)) (mem_sphere_iff.2 (by simpa using hp2))
  | @circleCircle a b c d p _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd =>
    have hab' : g a ≠ g b := fun e => hab (by simpa using congrArg f e)
    have hcd' : g c ≠ g d := fun e => hcd (by simpa using congrArg f e)
    refine A.Constructible.circleCircle iha ihb ihc ihd hab' hcd' ?_
      (mem_sphere_iff.2 (by simpa using hp1)) (mem_sphere_iff.2 (by simpa using hp2))
    intro hs
    have hr : 0 < dist (g b) (g a) := dist_pos.2 hab'.symm
    have hac := sphere_eq_centre hr hs
    have hr2 : dist (g b) (g a) = dist (g d) (g c) := by
      have hb : g b ∈ Metric.sphere (g a) (dist (g b) (g a)) := Metric.mem_sphere.2 rfl
      rw [hs, Metric.mem_sphere] at hb
      rw [hac]; exact hb
    rcases hne with h | h
    · exact h (by simpa using congrArg f hac)
    · apply h
      have e1 := sqDist_f (g a) (g b)
      have e2 := sqDist_f (g c) (g d)
      simp only [f_g] at e1 e2
      rw [e1, e2, dist_comm (g a), dist_comm (g c), hr2]

theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement B.TrisectionImpossible B.CubeDoublingImpossible
  constructor
  · rintro ⟨⟨a, o, b, ha, ho, hb, hao, hbo, hno⟩, hcube⟩
    refine ⟨⟨f a, f o, f b, toB ha, toB ho, toB hb, fun e => hao (f_inj.1 e),
      fun e => hbo (f_inj.1 e), ?_⟩, ?_⟩
    · intro q p r hq hp hr hqp hrp hang
      apply hno
      refine ⟨g q, g p, g r, toA hq, toA hp, toA hr, fun e => hqp (by simpa using congrArg f e),
        fun e => hrp (by simpa using congrArg f e), ?_⟩
      rw [angle_f, angle_f]
      simpa using hang
    · intro p q hp hq hd
      apply hcube
      refine ⟨g p, g q, toA hp, toA hq, ?_⟩
      have := sqrt_sqDist_f (g p) (g q)
      simp only [f_g] at this
      rw [this] at hd
      have h01 : dist (0 : ℂ) 1 = 1 := by simp
      rw [h01, hd]; norm_num
  · rintro ⟨⟨a, o, b, ha, ho, hb, hao, hbo, hno⟩, hcube⟩
    refine ⟨⟨g a, g o, g b, toA ha, toA ho, toA hb, fun e => hao (by simpa using congrArg f e),
      fun e => hbo (by simpa using congrArg f e), ?_⟩, ?_⟩
    · rintro ⟨x, y, z, hx, hy, hz, hxy, hzy, hang⟩
      refine hno (f x) (f y) (f z) (toB hx) (toB hy) (toB hz) (fun e => hxy (f_inj.1 e))
        (fun e => hzy (f_inj.1 e)) ?_
      rw [angle_f, angle_f] at hang
      simpa using hang
    · rintro ⟨p, q, hp, hq, hd⟩
      refine hcube (f p) (f q) (toB hp) (toB hq) ?_
      rw [sqrt_sqDist_f]
      have h01 : dist (0 : ℂ) 1 = 1 := by simp
      rw [h01] at hd; linarith

end TuriMath.TrisectionAndCubeDoubling
