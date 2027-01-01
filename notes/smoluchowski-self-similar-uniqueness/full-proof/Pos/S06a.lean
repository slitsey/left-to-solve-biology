import Pos.Pass6
import Pos.Pass7
import Pos.Adm
/-! S06, part a: ASCENT-END row two, first passage. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s06_lg {y : ℝ} (hy : 1 ≤ y) :
    2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5 + ((y - 1) / (y + 1)) ^ 7 / 7) ≤ log y ∧
    log y ≤ 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5 + ((y - 1) / (y + 1)) ^ 7 / 7
      + ((y - 1) / (y + 1)) ^ 9 / (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  have p : 0 < y + 1 := by linarith
  have x0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) p.le
  have x1 : (y - 1) / (y + 1) < 1 := by rw [div_lt_one p]; linarith
  have e : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    rw [div_eq_iff (by linarith), ]; field_simp; ring
  have h1 := Real.sum_range_le_log_div x0 x1 4
  have h2 := Real.log_div_le_sum_range_add x0 x1 4
  rw [e] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-- `K(n) = (6n)^n (1-n)^{1-n} / 2` is below `.444 + .45 (.06 - n)` -/
lemma s06_Kn {n : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) :
    (6 * n) ^ n * (1 - n) ^ (1 - n) / 2 ≤ 0.444 + 0.45 * (0.06 - n) := by
  set f : ℝ → ℝ := fun x => x * log x + (1 - x) * log (1 - x) + x * log 6 with hf
  have cv : ConvexOn ℝ (Icc (0.05:ℝ) 0.06) f := by
    have c1 : ConvexOn ℝ (Icc (0.05:ℝ) 0.06) (fun x => x * log x) :=
      Real.convexOn_mul_log.subset (fun x hx => by have := hx.1; exact mem_Ici.2 (by linarith)) (convex_Icc _ _)
    have c2 : ConvexOn ℝ (Icc (0.05:ℝ) 0.06) (fun x => (1 - x) * log (1 - x)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy s t s0 t0 st => ?_⟩
      have h := Real.convexOn_mul_log.2 (x := 1 - x) (y := 1 - y)
        (mem_Ici.2 (by linarith [hx.2])) (mem_Ici.2 (by linarith [hy.2])) s0 t0 st
      simp only [smul_eq_mul] at h ⊢
      have e : s * (1 - x) + t * (1 - y) = 1 - (s * x + t * y) := by linear_combination st
      rwa [e] at h
    have c3 : ConvexOn ℝ (Icc (0.05:ℝ) 0.06) (fun x => x * log 6) := by
      refine ⟨convex_Icc _ _, fun x _ y _ s t _ _ _ => le_of_eq ?_⟩
      simp only [smul_eq_mul]; ring
    exact (c1.add c2).add c3
  -- endpoint values
  have l6 : log 6 = log 2 + log 3 := by
    rw [← log_mul two_ne_zero three_ne_zero]; norm_num
  have e3 : log 3 = log 2 + log 1.5 := by
    rw [← log_mul two_ne_zero (by norm_num)]; norm_num
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l15 := s06_lg (y := 1.5) (by norm_num)
  norm_num at l15
  have v : ∀ x : ℝ, 0 < x → x < 1 → (6 * x) ^ x * (1 - x) ^ (1 - x) = exp (f x) := by
    intro x x0 x1
    rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith), ← exp_add, hf]
    congr 1
    simp only []
    rw [log_mul (by norm_num) x0.ne']; ring
  have A : exp (f 0.05) ≤ 2 * 0.4485 := by
    rw [← exp_log (show (0:ℝ) < 2 * 0.4485 by norm_num)]
    refine exp_le_exp.2 ?_
    have l20 : log (1/20 : ℝ) = -(4 * log 2 + log 1.25) := by
      have e : (1/20:ℝ) = (2 ^ 4 * 1.25)⁻¹ := by norm_num
      rw [e, log_inv, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have l95 : log (19/20 : ℝ) = -log (20 / 19) := by
      rw [← log_inv]; norm_num
    have lt : log (897/1000 : ℝ) = -log (1000 / 897) := by
      rw [← log_inv]; norm_num
    have a1 := s06_lg (y := 1.25) (by norm_num)
    have a2 := s06_lg (y := 20 / 19) (by norm_num)
    have a3 := s06_lg (y := 1000 / 897) (by norm_num)
    norm_num at a1 a2 a3
    rw [hf]; norm_num only
    rw [lt, l20, l95, l6, e3]
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, l15.1, l15.2]
  have B : exp (f 0.06) ≤ 2 * 0.444 := by
    rw [← exp_log (show (0:ℝ) < 2 * 0.444 by norm_num)]
    refine exp_le_exp.2 ?_
    have l20 : log (3/50 : ℝ) = log 6 - (6 * log 2 + log (25 / 16)) := by
      have e : (3/50:ℝ) = 6 / (2 ^ 6 * (25 / 16)) := by norm_num
      rw [e, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have l94 : log (47/50 : ℝ) = -log (50 / 47) := by
      rw [← log_inv]; norm_num
    have lt : log (111/125 : ℝ) = -log (125 / 111) := by
      rw [← log_inv]; norm_num
    have a1 := s06_lg (y := 25 / 16) (by norm_num)
    have a2 := s06_lg (y := 50 / 47) (by norm_num)
    have a3 := s06_lg (y := 125 / 111) (by norm_num)
    norm_num at a1 a2 a3
    rw [hf]; norm_num only
    rw [lt, l20, l94, l6, e3]
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, l15.1, l15.2]
  have x0 : 0 < n := by linarith
  have x1 : n < 1 := by linarith
  rw [v n x0 x1]
  -- chord of exp ∘ f
  have cve : ConvexOn ℝ (Icc (0.05:ℝ) 0.06) (fun x => exp (f x)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy s t s0 t0 st => ?_⟩
    have h1 := cv.2 hx hy s0 t0 st
    have h2 := convexOn_exp.2 (mem_univ (f x)) (mem_univ (f y)) s0 t0 st
    simp only [smul_eq_mul] at h1 h2 ⊢
    exact (exp_le_exp.2 h1).trans h2
  have t0 : 0 ≤ (0.06 - n) / 0.01 := div_nonneg (by linarith) (by norm_num)
  have t1 : 0 ≤ (n - 0.05) / 0.01 := div_nonneg (by linarith) (by norm_num)
  have h := cve.2 (x := 0.05) (y := 0.06) (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) t0 t1 (by ring)
  have e : (0.06 - n) / 0.01 * 0.05 + (n - 0.05) / 0.01 * 0.06 = n := by ring
  simp only [smul_eq_mul, e] at h
  have m1 := mul_le_mul_of_nonneg_left A t0
  have m2 := mul_le_mul_of_nonneg_left B t1
  have : (0.06 - n) / 0.01 * (2 * 0.4485) + (n - 0.05) / 0.01 * (2 * 0.444) = 2 * (0.444 + 0.45 * (0.06 - n)) := by ring
  linarith

lemma s06_Kc {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t : ℝ) :
    Qp a b (dens φ) t ≤ 0.444 + 0.45 * (0.06 - (1 - a)) ∧ Qp a b (dens φ) t < 0.4485 + 0.000001 := by
  have H := adm hb hab hs p t
  have k := s06_Kn (n := 1 - a) (by linarith) (by linarith)
  have e : 1 - (1 - a) = a := by ring
  rw [e] at k
  have h := H.Q1.trans k
  exact ⟨h, by linarith⟩
end
end Smol1
