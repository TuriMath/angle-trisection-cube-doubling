import Mathlib
import Theorems.TrisectionAndCubeDoubling.B
import Theorems.TrisectionAndCubeDoubling.Equiv

namespace TuriMath.TrisectionAndCubeDoubling.Tw

open IntermediateField Polynomial

/-- Fields reached from `ℚ` by finitely many adjunctions of square roots. -/
inductive Tower : IntermediateField ℚ ℝ → Prop
  | bot : Tower ⊥
  | step {K : IntermediateField ℚ ℝ} (y : ℝ) : Tower K → y ^ 2 ∈ K → Tower (K ⊔ ℚ⟮y⟯)

lemma Tower.finrank {K : IntermediateField ℚ ℝ} (h : Tower K) :
    ∃ k : ℕ, Module.finrank ℚ K = 2 ^ k := by
  induction h with
  | bot => exact ⟨0, by simp⟩
  | @step K y hK hy ih =>
    obtain ⟨j, hj⟩ := ih
    have hfin : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hj]; positivity)
    rw [← restrictScalars_adjoin_eq_sup]
    set L : IntermediateField K ℝ := IntermediateField.adjoin K {y} with hL
    have hint : IsIntegral K y := by
      refine ⟨X ^ 2 - C (⟨y ^ 2, hy⟩ : K), ?_, ?_⟩
      · exact monic_X_pow_sub_C _ (by norm_num)
      · simp [eval₂_sub]
    have hdeg : Module.finrank K L = (minpoly K y).natDegree := IntermediateField.adjoin.finrank hint
    have hle : (minpoly K y).natDegree ≤ 2 := by
      have hne : (X ^ 2 - C (⟨y ^ 2, hy⟩ : K) : K[X]) ≠ 0 := (monic_X_pow_sub_C _ (by norm_num)).ne_zero
      have := minpoly.degree_le_of_ne_zero (A := K) (x := y) (p := X ^ 2 - C (⟨y ^ 2, hy⟩ : K)) hne (by simp)
      rw [degree_X_pow_sub_C (by norm_num)] at this
      exact natDegree_le_of_degree_le this
    have hpos : 0 < (minpoly K y).natDegree := minpoly.natDegree_pos hint
    have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ (restrictScalars ℚ L) :=
      Module.finrank_mul_finrank ℚ K L
    rw [← htower, hdeg, hj]
    interval_cases h2 : (minpoly K y).natDegree
    · exact ⟨j, by simp⟩
    · exact ⟨j + 1, by ring⟩

lemma Tower.le_step {K : IntermediateField ℚ ℝ} (hK : Tower K) {y : ℝ} (hy : y ^ 2 ∈ K) :
    ∃ K', Tower K' ∧ K ≤ K' ∧ y ∈ K' :=
  ⟨K ⊔ ℚ⟮y⟯, Tower.step y hK hy, le_sup_left, le_sup_right (a := K) (mem_adjoin_simple_self ℚ y)⟩

lemma Tower.sup {K₁ K₂ : IntermediateField ℚ ℝ} (h₁ : Tower K₁) (h₂ : Tower K₂) :
    ∃ K, Tower K ∧ K₁ ≤ K ∧ K₂ ≤ K := by
  induction h₂ with
  | bot => exact ⟨K₁, h₁, le_rfl, bot_le⟩
  | @step K y hK hy ih =>
    obtain ⟨K3, h3, h13, hK3⟩ := ih
    refine ⟨K3 ⊔ ℚ⟮y⟯, Tower.step y h3 (hK3 hy), h13.trans le_sup_left, sup_le_sup hK3 le_rfl⟩

lemma Tower.sup_mem {K₁ K₂ : IntermediateField ℚ ℝ} (h₁ : Tower K₁) (h₂ : Tower K₂) :
    ∃ K, Tower K ∧ K₁ ≤ K ∧ K₂ ≤ K := Tower.sup h₁ h₂

/-- A real number satisfying a nondegenerate quadratic over a tower field lies in a bigger one. -/
lemma Tower.quad {K : IntermediateField ℚ ℝ} (hK : Tower K) {A B C t : ℝ} (hA : A ∈ K)
    (hB : B ∈ K) (hC : C ∈ K) (hA0 : A ≠ 0) (ht : A * t ^ 2 + B * t + C = 0) :
    ∃ K', Tower K' ∧ K ≤ K' ∧ t ∈ K' := by
  have hs : (2 * A * t + B) ^ 2 ∈ K := by
    have : (2 * A * t + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * ht
    rw [this]
    exact K.sub_mem (K.pow_mem hB 2) (K.mul_mem (K.mul_mem (by exact_mod_cast K.natCast_mem 4) hA) hC)
  obtain ⟨K', h', hle, hmem⟩ := hK.le_step hs
  refine ⟨K', h', hle, ?_⟩
  have : t = (2 * A * t + B - B) / (2 * A) := by field_simp; ring
  rw [this]
  exact K'.div_mem (K'.sub_mem hmem (hle hB))
    (K'.mul_mem (by exact_mod_cast K'.natCast_mem 2) (hle hA))

lemma Tower.not_cubic {K : IntermediateField ℚ ℝ} (hK : Tower K) {a b : ℚ} {y : ℝ} (hy : y ∈ K)
    (hirr : Irreducible (X ^ 3 + C (a : ℚ) * X + C (b : ℚ)))
    (hroot : y ^ 3 + a * y + b = 0) : False := by
  obtain ⟨k, hk⟩ := hK.finrank
  have hfin : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hk]; positivity)
  have hmon : (X ^ 3 + C (a : ℚ) * X + C (b : ℚ) : ℚ[X]).Monic := by
    monicity!
  have hr : aeval y (X ^ 3 + C (a : ℚ) * X + C (b : ℚ) : ℚ[X]) = 0 := by
    simp [hroot]
  have hint : IsIntegral ℚ y := ⟨_, hmon, by simpa [aeval_def] using hr⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hr hmon
  have h3 : Module.finrank ℚ ℚ⟮y⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin]
    compute_degree!
  have hdvd := IntermediateField.finrank_dvd_of_le_right (K := ℚ)
    ((adjoin_simple_le_iff).2 hy)
  rw [h3, hk] at hdvd
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega


lemma rat_root_int (a b : ℤ) (q : ℚ) (h : q ^ 3 + a * q + b = 0) : ∃ z : ℤ, (z : ℚ) = q := by
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ 3 + (C a : ℤ[X]) * X + C b, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simpa using h
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hint
  exact ⟨z, by simpa using hz⟩

lemma irr_a : Irreducible (X ^ 3 + C (-3 : ℚ) * X + C (-1 : ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 3 + C (-3 : ℚ) * X + C (-1 : ℚ) : ℚ[X]).natDegree = 3 := by compute_degree!
    rw [this]; simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
    obtain ⟨z, rfl⟩ := rat_root_int (-3) (-1) x (by push_cast; linarith)
    have : (z : ℤ) ^ 3 + (-3) * z + (-1) = 0 := by exact_mod_cast hx
    have h1 : z ∣ 1 := ⟨z ^ 2 - 3, by linear_combination -this⟩
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h1) with rfl | rfl <;> simp at this

lemma irr_b : Irreducible (X ^ 3 + C (0 : ℚ) * X + C (-2 : ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 3 + C (0 : ℚ) * X + C (-2 : ℚ) : ℚ[X]).natDegree = 3 := by compute_degree!
    rw [this]; simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
    obtain ⟨z, rfl⟩ := rat_root_int 0 (-2) x (by push_cast; linarith)
    have : (z : ℤ) ^ 3 = 2 := by
      have : (z : ℚ) ^ 3 = 2 := by linarith
      exact_mod_cast this
    have h1 : z ≤ 1 ∨ 2 ≤ z := by omega
    rcases h1 with h1 | h1
    · nlinarith [sq_nonneg z, sq_nonneg (z - 1), sq_nonneg (z + 1)]
    · nlinarith [sq_nonneg z]


lemma lineLine_mem (K : IntermediateField ℚ ℝ) {a1 a2 b1 b2 c1 c2 d1 d2 p1 p2 : ℝ}
    (ha1 : a1 ∈ K) (ha2 : a2 ∈ K) (hb1 : b1 ∈ K) (hb2 : b2 ∈ K)
    (hc1 : c1 ∈ K) (hc2 : c2 ∈ K) (hd1 : d1 ∈ K) (hd2 : d2 ∈ K)
    (hab : (a1, a2) ≠ (b1, b2)) (hcd : (c1, c2) ≠ (d1, d2))
    (hne : ¬ ((b1 - a1) * (c2 - a2) = (b2 - a2) * (c1 - a1) ∧
              (b1 - a1) * (d2 - a2) = (b2 - a2) * (d1 - a1)))
    (h1 : (b1 - a1) * (p2 - a2) = (b2 - a2) * (p1 - a1))
    (h2 : (d1 - c1) * (p2 - c2) = (d2 - c2) * (p1 - c1)) : p1 ∈ K ∧ p2 ∈ K := by
  have hD : (b1 - a1) * (d2 - c2) - (b2 - a2) * (d1 - c1) ≠ 0 := by
    intro hD
    apply hne
    have hv : d1 - c1 ≠ 0 ∨ d2 - c2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hcd (by rw [Prod.mk.injEq]; constructor <;> linarith [hc.1, hc.2])
    have hw : (b1 - a1) * (p2 - c2) = (b2 - a2) * (p1 - c1) := by
      rcases hv with hv | hv
      · apply mul_left_cancel₀ hv
        linear_combination (p1 - c1) * hD + (b1 - a1) * h2
      · apply mul_left_cancel₀ hv
        linear_combination (p2 - c2) * hD + (b2 - a2) * h2
    constructor
    · linear_combination h1 - hw
    · linear_combination h1 - hw + hD
  have hp1 : p1 = ((d1 - c1) * ((b1 - a1) * a2 - (b2 - a2) * a1)
      - (b1 - a1) * ((d1 - c1) * c2 - (d2 - c2) * c1)) /
      ((b1 - a1) * (d2 - c2) - (b2 - a2) * (d1 - c1)) := by
    rw [eq_div_iff hD]
    linear_combination (d1 - c1) * h1 - (b1 - a1) * h2
  have hp2 : p2 = ((d2 - c2) * ((b1 - a1) * a2 - (b2 - a2) * a1)
      - (b2 - a2) * ((d1 - c1) * c2 - (d2 - c2) * c1)) /
      ((b1 - a1) * (d2 - c2) - (b2 - a2) * (d1 - c1)) := by
    rw [eq_div_iff hD]
    linear_combination (d2 - c2) * h1 - (b2 - a2) * h2
  constructor
  · rw [hp1]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  · rw [hp2]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))

lemma line_param {a1 a2 b1 b2 p1 p2 : ℝ} (hab : (a1, a2) ≠ (b1, b2))
    (h : (b1 - a1) * (p2 - a2) = (b2 - a2) * (p1 - a1)) :
    ∃ t : ℝ, p1 = a1 + t * (b1 - a1) ∧ p2 = a2 + t * (b2 - a2) := by
  have hv : b1 - a1 ≠ 0 ∨ b2 - a2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hab (by rw [Prod.mk.injEq]; constructor <;> linarith [hc.1, hc.2])
  rcases hv with hv | hv
  · refine ⟨(p1 - a1) / (b1 - a1), ?_, ?_⟩
    · field_simp; ring
    · field_simp; linarith
  · refine ⟨(p2 - a2) / (b2 - a2), ?_, ?_⟩
    · field_simp; linarith
    · field_simp; ring

lemma Tower.circ {K : IntermediateField ℚ ℝ} (hK : Tower K) {P1 P2 U1 U2 C1 C2 R t : ℝ}
    (hP1 : P1 ∈ K) (hP2 : P2 ∈ K) (hU1 : U1 ∈ K) (hU2 : U2 ∈ K) (hC1 : C1 ∈ K) (hC2 : C2 ∈ K)
    (hR : R ∈ K) (hU : U1 ^ 2 + U2 ^ 2 ≠ 0)
    (h : (P1 + t * U1 - C1) ^ 2 + (P2 + t * U2 - C2) ^ 2 = R) :
    ∃ K', Tower K' ∧ K ≤ K' ∧ t ∈ K' := by
  refine hK.quad (A := U1 ^ 2 + U2 ^ 2) (B := 2 * (U1 * (P1 - C1) + U2 * (P2 - C2)))
    (C := (P1 - C1) ^ 2 + (P2 - C2) ^ 2 - R) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) hU ?_
  linear_combination h

lemma perp_param {w1 w2 p1 p2 : ℝ} (hW : w1 ^ 2 + w2 ^ 2 ≠ 0) :
    ∃ t : ℝ, p1 = (w1 * p1 + w2 * p2) / (w1 ^ 2 + w2 ^ 2) * w1 + t * (-w2) ∧
      p2 = (w1 * p1 + w2 * p2) / (w1 ^ 2 + w2 ^ 2) * w2 + t * w1 := by
  refine ⟨(-w2 * p1 + w1 * p2) / (w1 ^ 2 + w2 ^ 2), ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring


lemma Tower.sup4 {K₁ K₂ K₃ K₄ : IntermediateField ℚ ℝ} (h₁ : Tower K₁) (h₂ : Tower K₂)
    (h₃ : Tower K₃) (h₄ : Tower K₄) :
    ∃ K, Tower K ∧ K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K := by
  obtain ⟨L, hL, h1L, h2L⟩ := h₁.sup h₂
  obtain ⟨M, hM, hLM, h3M⟩ := hL.sup h₃
  obtain ⟨N, hN, hMN, h4N⟩ := hM.sup h₄
  exact ⟨N, hN, h1L.trans (hLM.trans hMN), h2L.trans (hLM.trans hMN), h3M.trans hMN, h4N⟩

lemma cc_mem {K : IntermediateField ℚ ℝ} (hK : Tower K) {x1 y1 x2 y2 u1 u2 v1 v2 p1 p2 : ℝ}
    (ha1 : x1 ∈ K) (ha2 : y1 ∈ K) (hb1 : x2 ∈ K) (hb2 : y2 ∈ K) (hc1 : u1 ∈ K) (hc2 : u2 ∈ K)
    (hd1 : v1 ∈ K) (hd2 : v2 ∈ K)
    (h1 : (x1 - p1) ^ 2 + (y1 - p2) ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2)
    (h2 : (u1 - p1) ^ 2 + (u2 - p2) ^ 2 = (u1 - v1) ^ 2 + (u2 - v2) ^ 2)
    (hW : (u1 - x1) ^ 2 + (u2 - y1) ^ 2 ≠ 0) :
    ∃ K', Tower K' ∧ K ≤ K' ∧ p1 ∈ K' ∧ p2 ∈ K' := by
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℝ, m0 = (((x1 - x2) ^ 2 + (y1 - y2) ^ 2 -
      ((u1 - v1) ^ 2 + (u2 - v2) ^ 2)) + (u1 ^ 2 + u2 ^ 2) - (x1 ^ 2 + y1 ^ 2)) / 2 := ⟨_, rfl⟩
  have hm0K : m0 ∈ K := by rw [hm0]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := ⟨_, rfl⟩
  have hRK : R ∈ K := by rw [hR]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = (u1 - x1) ^ 2 + (u2 - y1) ^ 2 := ⟨_, rfl⟩
  have hWK : W ∈ K := by rw [hWd]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  have hm : (u1 - x1) * p1 + (u2 - y1) * p2 = m0 := by
    rw [hm0]; linear_combination (h1 - h2) / 2
  obtain ⟨t, ht1, ht2⟩ := perp_param (p1 := p1) (p2 := p2) hW
  rw [hm, ← hWd] at ht1 ht2
  have hU : (-(u2 - y1)) ^ 2 + (u1 - x1) ^ 2 ≠ 0 := by
    intro hz; apply hW; linarith [hz]
  have hw1 : u1 - x1 ∈ K := by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  have hw2 : u2 - y1 ∈ K := by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  have hWne : W ≠ 0 := by rw [hWd]; exact hW
  obtain ⟨K', hK', hle, ht⟩ := hK.circ (U1 := -(u2 - y1)) (U2 := u1 - x1)
    (P1 := m0 / W * (u1 - x1)) (P2 := m0 / W * (u2 - y1))
    (C1 := x1) (C2 := y1) (R := R) (t := t)
    (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) ha1 ha2 hRK hU (by
      rw [← ht1, ← ht2, hR]
      linear_combination h1)
  have hm0K' := hle hm0K
  have hWK' := hle hWK
  have hw1' := hle hw1
  have hw2' := hle hw2
  refine ⟨K', hK', hle, ?_, ?_⟩
  · rw [ht1]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  · rw [ht2]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))

open TuriMath.TrisectionAndCubeDoubling.B in
lemma constructible_mem {p : ℝ × ℝ} (h : Constructible p) :
    ∃ K : IntermediateField ℚ ℝ, Tower K ∧ p.1 ∈ K ∧ p.2 ∈ K := by
  induction h with
  | base0 => exact ⟨⊥, Tower.bot, by simp, by simp⟩
  | base1 => exact ⟨⊥, Tower.bot, by simp, by simp⟩
  | @lineLine a b c d p _ _ _ _ hab hcd hne h1 h2 iha ihb ihc ihd =>
    obtain ⟨Ka, hKa, ha1, ha2⟩ := iha
    obtain ⟨Kb, hKb, hb1, hb2⟩ := ihb
    obtain ⟨Kc, hKc, hc1, hc2⟩ := ihc
    obtain ⟨Kd, hKd, hd1, hd2⟩ := ihd
    obtain ⟨K, hK, hKa', hKb', hKc', hKd'⟩ := hKa.sup4 hKb hKc hKd
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    obtain ⟨d1, d2⟩ := d
    obtain ⟨p1, p2⟩ := p
    exact ⟨K, hK, lineLine_mem K (hKa' ha1) (hKa' ha2) (hKb' hb1) (hKb' hb2) (hKc' hc1)
      (hKc' hc2) (hKd' hd1) (hKd' hd2) hab hcd hne h1 h2⟩
  | @lineCircle a b c d p _ _ _ _ hab hcd h1 h2 iha ihb ihc ihd =>
    obtain ⟨Ka, hKa, ha1, ha2⟩ := iha
    obtain ⟨Kb, hKb, hb1, hb2⟩ := ihb
    obtain ⟨Kc, hKc, hc1, hc2⟩ := ihc
    obtain ⟨Kd, hKd, hd1, hd2⟩ := ihd
    obtain ⟨K, hK, hKa', hKb', hKc', hKd'⟩ := hKa.sup4 hKb hKc hKd
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    obtain ⟨d1, d2⟩ := d
    obtain ⟨p1, p2⟩ := p
    simp only at ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 ⊢
    obtain ⟨t, ht1, ht2⟩ := line_param hab h1
    simp only at ht1 ht2
    have hU : (b1 - a1) ^ 2 + (b2 - a2) ^ 2 ≠ 0 := by
      intro hz
      apply hab
      have e1 : b1 - a1 = 0 := by nlinarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
      have e2 : b2 - a2 = 0 := by nlinarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
      rw [Prod.mk.injEq]; constructor <;> linarith
    have ha1 := hKa' ha1
    have ha2 := hKa' ha2
    have hb1 := hKb' hb1
    have hb2 := hKb' hb2
    have hc1 := hKc' hc1
    have hc2 := hKc' hc2
    have hd1 := hKd' hd1
    have hd2 := hKd' hd2
    obtain ⟨K', hK', hle, ht⟩ := hK.circ (P1 := a1) (P2 := a2) (U1 := b1 - a1) (U2 := b2 - a2)
      (C1 := c1) (C2 := c2) (R := (c1 - d1) ^ 2 + (c2 - d2) ^ 2) (t := t) ha1 ha2
      (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) hc1 hc2 (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) hU (by
        have := h2
        simp only [OnCircle, sqDist] at this
        rw [ht1, ht2] at this
        linear_combination this)
    have ha1' := hle ha1
    have ha2' := hle ha2
    have hb1' := hle hb1
    have hb2' := hle hb2
    refine ⟨K', hK', ?_, ?_⟩
    · show p1 ∈ K'
      rw [ht1]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
    · show p2 ∈ K'
      rw [ht2]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  | @circleCircle c₁ d₁ c₂ d₂ p _ _ _ _ _hn1 _hn2 hne h1 h2 ihc1 ihd1 ihc2 ihd2 =>
    obtain ⟨Ka, hKa, ha1, ha2⟩ := ihc1
    obtain ⟨Kb, hKb, hb1, hb2⟩ := ihd1
    obtain ⟨Kc, hKc, hc1, hc2⟩ := ihc2
    obtain ⟨Kd, hKd, hd1, hd2⟩ := ihd2
    obtain ⟨K, hK, hKa', hKb', hKc', hKd'⟩ := hKa.sup4 hKb hKc hKd
    obtain ⟨x1, y1⟩ := c₁
    obtain ⟨x2, y2⟩ := d₁
    obtain ⟨u1, u2⟩ := c₂
    obtain ⟨v1, v2⟩ := d₂
    obtain ⟨p1, p2⟩ := p
    simp only at ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 ⊢
    simp only [OnCircle, sqDist] at h1 h2 hne
    have hW : (u1 - x1) ^ 2 + (u2 - y1) ^ 2 ≠ 0 := by
      intro hz
      have e1 : u1 - x1 = 0 := by nlinarith [sq_nonneg (u1 - x1), sq_nonneg (u2 - y1)]
      have e2 : u2 - y1 = 0 := by nlinarith [sq_nonneg (u1 - x1), sq_nonneg (u2 - y1)]
      rcases hne with hne | hne
      · apply hne
        rw [Prod.mk.injEq]; constructor <;> linarith
      · apply hne
        have e1' : u1 = x1 := by linarith
        have e2' : u2 = y1 := by linarith
        subst e1' e2'
        linarith
    obtain ⟨K', hK', _, hp1, hp2⟩ := cc_mem hK (hKa' ha1) (hKa' ha2) (hKb' hb1) (hKb' hb2)
      (hKc' hc1) (hKc' hc2) (hKd' hd1) (hKd' hd2) h1 h2 hW
    exact ⟨K', hK', hp1, hp2⟩


open TuriMath.TrisectionAndCubeDoubling.B in
lemma cube_part : CubeDoublingImpossible := by
  intro p q hp hq hd
  obtain ⟨Kp, hKp, hp1, hp2⟩ := constructible_mem hp
  obtain ⟨Kq, hKq, hq1, hq2⟩ := constructible_mem hq
  obtain ⟨K, hK, hKp', hKq'⟩ := hKp.sup hKq
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hp1 hp2 hq1 hq2
  have hp1 := hKp' hp1
  have hp2 := hKp' hp2
  have hq1 := hKq' hq1
  have hq2 := hKq' hq2
  have he : sqDist (p1, p2) (q1, q2) ∈ K := by simp only [sqDist]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  set e := sqDist (p1, p2) (q1, q2) with hedef
  have hnn : 0 ≤ e := by simp only [hedef, sqDist]; positivity
  have hd2 : Real.sqrt e ^ 2 = e := Real.sq_sqrt hnn
  have hf : (e ^ 2 / 2) ^ 3 + (0 : ℚ) * (e ^ 2 / 2) + (-2 : ℚ) = 0 := by
    have : e ^ 6 = 16 := by
      calc e ^ 6 = (Real.sqrt e ^ 2) ^ 6 := by rw [hd2]
        _ = (Real.sqrt e ^ 3) ^ 4 := by ring
        _ = 16 := by rw [hd]; norm_num
    push_cast
    linear_combination this / 8
  exact Tower.not_cubic hK (by (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))) irr_b hf

open TuriMath.TrisectionAndCubeDoubling.B in
lemma angle_third : angle (1, 0) (0, 0) (1 / 2, Real.sqrt 3 / 2) / 3 = Real.pi / 9 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : sqDist (1 / 2, Real.sqrt 3 / 2) (0, 0) = 1 := by simp only [sqDist]; nlinarith
  have hs1 : sqDist (1, 0) (0, 0) = 1 := by norm_num [sqDist]
  have : angle (1, 0) (0, 0) (1 / 2, Real.sqrt 3 / 2) = Real.pi / 3 := by
    rw [angle, hs, hs1, ← Real.cos_pi_div_three]
    norm_num
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  rw [this]; ring

lemma arccos_eq_third {z : ℝ} (h : Real.arccos z = Real.pi / 9) : z = Real.cos (Real.pi / 9) := by
  have hpi := Real.pi_pos
  by_cases h1 : 1 ≤ z
  · rw [Real.arccos_of_one_le h1] at h; linarith
  by_cases h2 : z ≤ -1
  · rw [Real.arccos_of_le_neg_one h2] at h; linarith
  push Not at h1 h2
  rw [← h, Real.cos_arccos h2.le h1.le]

open TuriMath.TrisectionAndCubeDoubling.B in
lemma angle_part : TrisectionImpossible := by
  refine ⟨(1, 0), (0, 0), (1 / 2, Real.sqrt 3 / 2), .base1, .base0, apex_constructible,
    by simp, by simp, ?_⟩
  intro q p r hq hp hr hqp hrp hang
  rw [angle_third] at hang
  obtain ⟨Kq, hKq, hq1, hq2⟩ := constructible_mem hq
  obtain ⟨Kp, hKp, hp1, hp2⟩ := constructible_mem hp
  obtain ⟨Kr, hKr, hr1, hr2⟩ := constructible_mem hr
  obtain ⟨K, hK, hKq', hKp', hKr', -⟩ := hKq.sup4 hKp hKr Tower.bot
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  simp only at hq1 hq2 hp1 hp2 hr1 hr2
  have hq1 := hKq' hq1
  have hq2 := hKq' hq2
  have hp1 := hKp' hp1
  have hp2 := hKp' hp2
  have hr1 := hKr' hr1
  have hr2 := hKr' hr2
  have hs1 : 0 < sqDist (q1, q2) (p1, p2) := by
    simp only [sqDist]
    by_contra hc
    apply hqp
    have e1 : q1 - p1 = 0 := by nlinarith [sq_nonneg (q1 - p1), sq_nonneg (q2 - p2)]
    have e2 : q2 - p2 = 0 := by nlinarith [sq_nonneg (q1 - p1), sq_nonneg (q2 - p2)]
    rw [Prod.mk.injEq]; constructor <;> linarith
  have hs2 : 0 < sqDist (r1, r2) (p1, p2) := by
    simp only [sqDist]
    by_contra hc
    apply hrp
    have e1 : r1 - p1 = 0 := by nlinarith [sq_nonneg (r1 - p1), sq_nonneg (r2 - p2)]
    have e2 : r2 - p2 = 0 := by nlinarith [sq_nonneg (r1 - p1), sq_nonneg (r2 - p2)]
    rw [Prod.mk.injEq]; constructor <;> linarith
  unfold angle at hang
  simp only at hang
  have hc := arccos_eq_third hang
  set z := ((q1 - p1) * (r1 - p1) + (q2 - p2) * (r2 - p2)) /
    (Real.sqrt (sqDist (q1, q2) (p1, p2)) * Real.sqrt (sqDist (r1, r2) (p1, p2))) with hz
  have hx : z ^ 2 = ((q1 - p1) * (r1 - p1) + (q2 - p2) * (r2 - p2)) ^ 2 /
      (sqDist (q1, q2) (p1, p2) * sqDist (r1, r2) (p1, p2)) := by
    rw [hz, div_pow, mul_pow, Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le]
  have hxK : z ^ 2 ∈ K := by
    rw [hx]
    simp only [sqDist]
    (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  have hcos : 8 * z ^ 3 - 6 * z - 1 = 0 := by
    have h3 := Real.cos_three_mul (Real.pi / 9)
    have : 3 * (Real.pi / 9) = Real.pi / 3 := by ring
    rw [this, Real.cos_pi_div_three, ← hc] at h3
    linarith
  have h4 : 4 * z ^ 2 - 3 ≠ 0 := by
    intro h0
    have e : 8 * z ^ 3 - 6 * z - 1 = 2 * z * (4 * z ^ 2 - 3) - 1 := by ring
    rw [e, h0] at hcos
    norm_num at hcos
  have hzK : 2 * z ∈ K := by
    have : 2 * z = 1 / (4 * z ^ 2 - 3) := by
      rw [eq_div_iff h4]
      linear_combination hcos
    rw [this]; (repeat (first | assumption | exact ofNat_mem _ _ | refine IntermediateField.div_mem _ ?_ ?_ | refine sub_mem ?_ ?_ | refine neg_mem ?_ | refine pow_mem ?_ _ | refine mul_mem ?_ ?_ | refine add_mem ?_ ?_ | exact one_mem _ | exact zero_mem _))
  have hy : (2 * z) ^ 3 + ((-3 : ℚ) : ℝ) * (2 * z) + ((-1 : ℚ) : ℝ) = 0 := by
    push_cast; linear_combination hcos
  exact Tower.not_cubic hK hzK irr_a hy

end TuriMath.TrisectionAndCubeDoubling.Tw

namespace TuriMath.TrisectionAndCubeDoubling

/-- Wantzel (1837): trisecting the angle and doubling the cube are impossible. -/
theorem main : A.Statement :=
  equiv.2 ⟨Tw.angle_part, Tw.cube_part⟩

end TuriMath.TrisectionAndCubeDoubling
