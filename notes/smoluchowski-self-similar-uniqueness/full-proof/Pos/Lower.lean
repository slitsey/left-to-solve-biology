import Mathlib
open Real

lemma e044 : exp 0.044 ≤ 1.0449825 := by
  have := Real.exp_bound' (x := 0.044) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
lemma eP (k : ℕ) (x : ℝ) (h : 4.4 * x = k * 0.044) : exp (4.4 * x) ≤ 1.0449825 ^ k := by
  rw [h, Real.exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le e044 k
/-- chord of the exponential -/
lemma chord {s u v x U V : ℝ} (h1 : u ≤ x) (h2 : x ≤ v) (hU : exp (s * u) ≤ U) (hV : exp (s * v) ≤ V) :
    (v - u) * exp (s * x) ≤ (v - x) * U + (x - u) * V := by
  rcases h1.eq_or_lt with rfl | h1
  · nlinarith
  have uv : 0 < v - u := by linarith
  have := convexOn_exp.2 (Set.mem_univ (s * u)) (Set.mem_univ (s * v))
    (div_nonneg (sub_nonneg.2 h2) uv.le) (div_nonneg (sub_nonneg.2 h1.le) uv.le) (by field_simp; ring)
  have e : ((v - x) / (v - u)) • (s * u) + ((x - u) / (v - u)) • (s * v) = s * x := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at this; simp only [smul_eq_mul] at this
  have := mul_le_mul_of_nonneg_left this uv.le
  have q : (v - u) * ((v - x) / (v - u) * exp (s * u) + (x - u) / (v - u) * exp (s * v)) =
    (v - x) * exp (s * u) + (x - u) * exp (s * v) := by field_simp
  nlinarith
lemma eR {x : ℝ} (k : ℕ) (E : ℝ) (h : 4.4 * x = k * 0.044) (hE : (1.0449825:ℝ) ^ k ≤ E) : exp (4.4 * x) ≤ E := (eP k x h).trans hE
lemma hump {x : ℝ} (h0 : 0.2 ≤ x) (h1 : x ≤ 1) : (1 - x) * exp (4.4 * x) ≤ 9.68 * x := by
  have f : ∀ u v U V : ℝ, u ≤ x → x ≤ v → u < v → exp (4.4 * u) ≤ U → exp (4.4 * v) ≤ V →
      (1 - x) * ((v - x) * U + (x - u) * V) ≤ 9.68 * x * (v - u) → (1 - x) * exp (4.4 * x) ≤ 9.68 * x :=
    fun u v U V a b uv hU hV h => by
      have := mul_le_mul_of_nonneg_left (chord a b hU hV) (sub_nonneg.2 h1)
      exact le_of_mul_le_mul_right (a := v - u) (by nlinarith) (sub_pos.2 uv)
  rcases le_total x 0.25 with a0 | a0
  · exact f 0.2 0.25 2.413 3.006 h0 a0 (by norm_num) (eR 20 _ (by norm_num) (by norm_num)) (eR 25 _ (by norm_num) (by norm_num)) (by nlinarith)
  rcases le_total x 0.35 with a1 | a1
  · exact f 0.25 0.35 3.006 4.668 a0 a1 (by norm_num) (eR 25 _ (by norm_num) (by norm_num)) (eR 35 _ (by norm_num) (by norm_num)) (by nlinarith)
  rcases le_total x 0.5 with a2 | a2
  · exact f 0.35 0.5 4.668 9.031 a1 a2 (by norm_num) (eR 35 _ (by norm_num) (by norm_num)) (eR 50 _ (by norm_num) (by norm_num)) (by nlinarith)
  rcases le_total x 0.6 with a3 | a3
  · exact f 0.5 0.6 9.031 14.022 a2 a3 (by norm_num) (eR 50 _ (by norm_num) (by norm_num)) (eR 60 _ (by norm_num) (by norm_num)) (by nlinarith)
  rcases le_total x 0.65 with a4 | a4
  · exact f 0.6 0.65 14.022 17.473 a3 a4 (by norm_num) (eR 60 _ (by norm_num) (by norm_num)) (eR 65 _ (by norm_num) (by norm_num)) (by nlinarith)
  rcases le_total x 0.7 with a5 | a5
  · exact f 0.65 0.7 17.473 21.772 a4 a5 (by norm_num) (eR 65 _ (by norm_num) (by norm_num)) (eR 70 _ (by norm_num) (by norm_num)) (by nlinarith)
  rcases le_total x 0.8 with a6 | a6
  · exact f 0.7 0.8 21.772 33.805 a5 a6 (by norm_num) (eR 70 _ (by norm_num) (by norm_num)) (eR 80 _ (by norm_num) (by norm_num)) (by nlinarith)
  · exact f 0.8 1 33.805 81.5 a6 h1 (by norm_num) (eR 80 _ (by norm_num) (by norm_num)) (eR 100 _ (by norm_num) (by norm_num)) (by nlinarith)
lemma hump2 {x : ℝ} (h0 : 0.18 ≤ x) (h1 : x ≤ 0.2) : (1 - x) * exp (4.4 * x) ≤ 10.1 * x := by
  have := mul_le_mul_of_nonneg_left (chord h0 h1 (eR 18 2.21 (by norm_num) (by norm_num)) (eR 20 2.414 (by norm_num) (by norm_num))) (sub_nonneg.2 (h1.trans (by norm_num : (0.2:ℝ) ≤ 1)))
  linarith only [this, mul_nonneg (sub_nonneg.2 h0) ((by norm_num : (0:ℝ) ≤ 0.18).trans h0), h0]
lemma lg {c q L : ℝ} (hc : 0 < c) (hq : 0 < q) (h : log c ≤ L) : c * log q ≤ c * L + (q - c) := by
  have := log_le_sub_one_of_pos (div_pos hq hc)
  rw [log_div hq.ne' hc.ne'] at this
  have := mul_le_mul_of_nonneg_left this hc.le
  have : c * (q / c - 1) = q - c := by field_simp
  nlinarith
lemma e0365 : exp 0.0365 ≤ 1.0371744 := by
  have := Real.exp_bound' (x := 0.0365) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
lemma e044n : exp (-0.044) ≤ 0.958 := by
  have := add_one_le_exp (0.044 : ℝ)
  rw [exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
lemma l60 : log 0.6 ≤ -0.51082 := by
  have := Real.exp_bound' (x := 0.51082) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  rw [log_le_iff_le_exp (by norm_num), exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
lemma l569 : log 0.569 ≤ -0.56387 := by
  have := Real.exp_bound' (x := 0.56387) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  rw [log_le_iff_le_exp (by norm_num), exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith

lemma last {y q F l C D : ℝ} (y1 : 1 ≤ y) (c : 0.42 ≤ q) (q1 : q ≤ 0.442) (hF : F = 0.992 - 3.016 * q + 1.94 * q ^ 2)
    (hl : l = 20 * (0.581 + log (1 - q))) (hD : D = 0.0982 * q / F) (F0 : 0.037 < F) (D0 : 0 < D) (t : 1 / 15 * D ≤ C)
    (y3' : y * C ≤ 0.2 * D) (H : y * C + 0.22 * y ^ 2 / q ^ 2 * exp (-(y * l)) ≤ D) : False := by
  have r : 0 < 1 - q := by linarith
  have q00 : 0 < q := by linarith
  have y3 : y ≤ 3 := by
    by_contra! h
    nlinarith
  have L := lg (by norm_num) r l569
  obtain ⟨m, hm⟩ : ∃ m, m = 0.3429 - 35.149 * (q - 0.431) := ⟨_, rfl⟩
  have l1 : l ≤ m := by
    linarith
  have m0 : m ≤ 0.73 := by linarith
  have ch := chord (s := 1) (u := -0.044) (v := 0.73) (x := m) (U := 0.958) (V := 2.0755) (by linarith) m0
    (by have := e044n; norm_num at this ⊢; linarith) (by rw [show (1:ℝ) * 0.73 = 0.0365 * (20 : ℕ) by norm_num, mul_comm, exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le e0365 20).trans (by norm_num))
  have cy := chord (s := 0.73) (u := 0) (v := 2) (x := y - 1) (U := 1) (V := 4.35) (by linarith) (by linarith) (by norm_num) (by rw [show (0.73:ℝ) * 2 = 0.0365 * (40 : ℕ) by norm_num, mul_comm, exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le e0365 40).trans (by norm_num))
  rw [one_mul] at ch
  have e1 : exp (-l) ≤ y ^ 2 * exp (-(y * l)) := by
    have : exp ((y - 1) * l) ≤ y ^ 2 := by
      have : (y - 1) * l ≤ 0.73 * (y - 1) := by nlinarith
      have := exp_le_exp.2 this
      nlinarith
    calc exp (-l) = exp ((y - 1) * l) * exp (-(y * l)) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have e2 : 0.22 / q ^ 2 * exp (-l) ≤ 14 / 15 * D := by
    have : 0.22 / q ^ 2 * exp (-l) ≤ 0.22 / q ^ 2 * (y ^ 2 * exp (-(y * l))) := by gcongr
    have h : 0.22 / q ^ 2 * (y ^ 2 * exp (-(y * l))) = 0.22 * y ^ 2 / q ^ 2 * exp (-(y * l)) := by ring
    nlinarith
  have e3 := exp_le_exp.2 l1
  rw [exp_neg, hD, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), div_le_iff₀ (by positivity)] at e2
  have e4 : 14 / 15 * (0.0982 * q / F) * exp l * q ^ 2 = 14 / 15 * 0.0982 * q ^ 3 * exp l / F := by ring
  rw [e4, le_div_iff₀ (by linarith)] at e2
  have e5 : 14 / 15 * 0.0982 * q ^ 3 * (0.774 * exp l) ≤ 14 / 15 * 0.0982 * q ^ 3 * ((0.73 - m) * 0.958 + (m + 0.044) * 2.0755) := by
    gcongr; norm_num at ch ⊢; linarith
  rw [hF] at e2; rw [hm] at e5
  have : 0 ≤ (q - 0.42) * (0.442 - q) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- END-LOWER-SLOPE. -/
theorem lower {y q : ℝ} (y1 : 1 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0.0982 * q / (0.992 - 3.016 * q + 1.94 * q ^ 2) < y * (0.4 * (1 - 2 * q) / (1 - q)) +
      0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := by
  obtain ⟨F, hF⟩ : ∃ F, F = 0.992 - 3.016 * q + 1.94 * q ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 20 * (0.581 + log (1 - q)) := ⟨_, rfl⟩
  have F0 : 0.037 < F := by nlinarith
  have r : 0 < 1 - q := by linarith
  have q00 : 0 < q := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = 0.4 * (1 - 2 * q) / (1 - q) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 0.0982 * q / F := ⟨_, rfl⟩
  have C0 : 0 < C := hC ▸ div_pos (by nlinarith) r
  have D0 : 0 < D := hD ▸ div_pos (by nlinarith) (by linarith)
  rw [← hF, ← hl, ← hC, ← hD]
  have cmp : ∀ t : ℝ, t * (0.0982 * q) * (1 - q) ≤ 0.4 * (1 - 2 * q) * F → t * D ≤ C := fun t h => by
    rw [hC, hD, ← mul_div_assoc, div_le_div_iff₀ (by linarith) r]; linarith
  have E0 : 0 < 0.22 * y ^ 2 / q ^ 2 * exp (-(y * l)) := by positivity
  rcases le_total q 0.34 with a | a
  · have := cmp 1 (by rw [hF]; linarith only [a, pow_nonneg (sub_nonneg.2 a) 2, pow_nonneg (sub_nonneg.2 a) 3])
    nlinarith
  by_contra! H
  have xD : y * C < D := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = y * C / D := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x < 1 := by rw [hx, div_lt_one D0]; exact xD
  have ex : x * D = y * C := by rw [hx]; field_simp
  have L := lg (by norm_num) r l60
  have g : l * D ≤ 4.4 * C := by
    have h : l ≤ 14.7370 - 33.3333 * q := by linarith
    have h2 : l * (0.0982 * q * (1 - q)) ≤ (14.7370 - 33.3333 * q) * (0.0982 * q * (1 - q)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have h3 := cmp (l * (5 / 22)) (by
      rw [hF]; linarith only [h2, sq_nonneg (q - 0.4077), mul_nonneg (sub_nonneg.2 q1) (sq_nonneg (q - 0.4)), a, q1])
    linarith
  have yl : y * l ≤ 4.4 * x := by
    refine le_of_mul_le_mul_right ?_ D0
    calc y * l * D = y * (l * D) := by ring
      _ ≤ y * (4.4 * C) := by gcongr
      _ = 4.4 * x * D := by rw [mul_assoc, ex]; ring
  -- the inequality after division
  have K : ∀ c : ℝ, (1 - x) * exp (4.4 * x) ≤ c * x → c * (q ^ 2 * C) < 0.22 → False := fun c h1 h2 => by
    have e1 : exp (-(4.4 * x)) ≤ exp (-(y * l)) := exp_le_exp.2 (by linarith)
    have h3 : (1 - x) ≤ c * x * exp (-(4.4 * x)) := by rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]; exact h1
    have h4 : 0.22 * y ^ 2 / q ^ 2 * exp (-(4.4 * x)) ≤ D - y * C :=
      (mul_le_mul_of_nonneg_left e1 (by positivity)).trans (by linarith)
    rw [← ex, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
    have p := exp_pos (-(4.4 * x))
    have h5 : 0.22 * y ^ 2 * exp (-(4.4 * x)) * C ≤ (c * x * exp (-(4.4 * x))) * D * q ^ 2 * C := by
      refine mul_le_mul_of_nonneg_right (h4.trans ?_) C0.le
      have : D * (1 - x) ≤ D * (c * x * exp (-(4.4 * x))) := by gcongr
      nlinarith [sq_nonneg q]
    have h6 : (c * x * exp (-(4.4 * x))) * D * q ^ 2 * C = c * (q ^ 2 * C) * (y * C) * exp (-(4.4 * x)) := by rw [← ex]; ring
    rw [h6] at h5
    have h7 : c * (q ^ 2 * C) * (y * C) * exp (-(4.4 * x)) < 0.22 * (y * C) * exp (-(4.4 * x)) := by gcongr
    have h8 : 0.22 * (y * C) * exp (-(4.4 * x)) ≤ 0.22 * y ^ 2 * exp (-(4.4 * x)) * C := by
      have : 0 ≤ (y - 1) * (y * C * exp (-(4.4 * x))) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    linarith
  have qC : ∀ c : ℝ, c * q ^ 2 * (0.4 * (1 - 2 * q)) < 0.22 * (1 - q) → c * (q ^ 2 * C) < 0.22 := fun c h => by
    rw [hC, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ r]; linarith
  rcases le_total 0.2 x with b | b
  · exact K 9.68 (hump b x1.le) (qC _ (by linarith only [mul_nonneg (sub_nonneg.2 a) (sq_nonneg (q - 0.3596)), sq_nonneg (q - 0.3596), a, q1]))
  have Cx : C ≤ x * D := by nlinarith
  have q4 : 0.4 ≤ q := by
    by_contra! h
    have := cmp 0.21 (by rw [hF]; linarith only [h.le, pow_nonneg (sub_nonneg.2 h.le) 2, pow_nonneg (sub_nonneg.2 h.le) 3])
    nlinarith
  rcases le_total q 0.42 with c | c
  · have := cmp 0.18 (by rw [hF]; linarith only [c, pow_nonneg (sub_nonneg.2 c) 2, pow_nonneg (sub_nonneg.2 c) 3])
    have x18 : 0.18 ≤ x := le_of_mul_le_mul_right (this.trans Cx) D0
    exact K 10.1 (hump2 x18 b) (qC _ (by linarith only [q4, pow_nonneg (sub_nonneg.2 q4) 2, pow_nonneg (sub_nonneg.2 q4) 3]))
  · exact last y1 c q1 hF hl hD F0 D0 (cmp (1 / 15) (by rw [hF]; linarith only [q1, pow_nonneg (sub_nonneg.2 q1) 2, pow_nonneg (sub_nonneg.2 q1) 3])) (by rw [← ex]; gcongr) H
#print axioms lower
