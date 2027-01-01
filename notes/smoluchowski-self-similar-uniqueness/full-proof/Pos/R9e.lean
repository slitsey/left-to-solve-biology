import Pos.R9d
/-! R9, the channel bounds (A): rational positivity checks and interpolation. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def r9fa : ℕ → ℝ
  | 0 => 0.444
  | 1 => 0.339
  | 2 => 0.287
  | 3 => 0.256
  | 4 => 0.231
  | _ => 0
def r9fb : ℕ → ℝ
  | 0 => 0.77
  | 1 => 0.49
  | 2 => (1/3)
  | _ => 0
def r9th1 : ℕ → ℝ
  | 0 => 0.36
  | 1 => 0.27
  | 2 => 0.21
  | 3 => 0.16
  | 4 => 0.13
  | _ => 0
def r9et1 (i : ℕ) : ℝ := r9fa i * (i + 1 + 0.345) - r9th1 i
def r9th2 : ℕ → ℝ
  | 0 => 0.335
  | 1 => 0.24
  | 2 => 0.175
  | 3 => 0.12
  | 4 => 0.085
  | _ => 0
def r9et2 (i : ℕ) : ℝ := r9fa i * (i + 1 + 0.43) - r9th2 i
def r9th3 : ℕ → ℝ
  | 0 => 0.356
  | 1 => 0.151
  | 2 => 0.072
  | 3 => 0.044
  | 4 => 0.03
  | _ => 0
def r9et3 (i : ℕ) : ℝ := r9fa i * (i + 1 + 0.637) - r9th3 i
def r9th5 : ℕ → ℝ
  | 0 => 0.336
  | 1 => 0.218
  | 2 => 0.148
  | 3 => 0.105
  | 4 => 0.078
  | _ => 0
def r9et5 (i : ℕ) : ℝ := r9fa i * (i + 1 + 0.512) - r9th5 i
def r9th4 : ℕ → ℝ
  | 0 => 0.33
  | 1 => 0.42
  | 2 => 0.28
  | _ => 0
def r9et4 (i : ℕ) : ℝ := r9fb i * (i + 1) - r9th4 i

def r9l (τ : ℝ) : ℝ := min (0.505 + 0.25 * (3 * τ - 1)) (0.54 + 0.14 * (3 * τ - 1))
def r9Sa (γ : ℝ) : ℝ := ∑ i ∈ Finset.range 5, r9fa i / (i + 1 + γ)
def r9Sb (γ : ℝ) : ℝ := ∑ i ∈ Finset.range 3, r9fb i / (i + 1 + γ)
def r9La (τ γ : ℝ) : ℝ := r9l τ - 1.48 * (γ - τ) + 2 * max (0.06 - γ) 0
def r9Lb (γ : ℝ) : ℝ := 0.38 + 0.95 * max (-(2 * γ)) 0 + 1.60 * max (-(2 * γ) - 0.54) 0
def r9Da (a τ γ : ℝ) : ℝ := r9La τ γ + (γ - τ) * (r9H a γ - r9Sa γ)
def r9Db (b γ : ℝ) : ℝ := r9Lb γ + γ * (r9H b γ - r9Sb γ)

lemma r9Q_conv1 {N : ℕ} {f η θ : ℕ → ℝ} {v τ0 τ1 γ0 γ1 D0 D1 τ γ D s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (h0 : r9Q N f η θ v τ0 γ0 D0) (h1 : r9Q N f η θ v τ1 γ1 D1)
    (et : τ = (1 - s) * τ0 + s * τ1) (eg : γ = (1 - s) * γ0 + s * γ1) (hD : (1 - s) * D0 + s * D1 ≤ D) :
    r9Q N f η θ v τ γ D := by
  refine r9Q_mono ?_ hD
  intro a y b
  have p := add_nonneg (mul_nonneg (sub_nonneg.2 s1) (h0 a y b)) (mul_nonneg s0 (h1 a y b))
  refine p.trans_eq ?_
  have key : ∀ (A B C : ℕ → ℝ), (∀ i, C i = (1 - s) * A i + s * B i) →
      ∑ i ∈ Finset.range N, C i = (1 - s) * ∑ i ∈ Finset.range N, A i + s * ∑ i ∈ Finset.range N, B i := fun A B C h => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h i
  rw [key (fun i => η i * (i + 1 + γ0) * b i ^ 2 + 2 * (θ i * (i / 2 + γ0)) * a * b i + y * b i * (-(f i * (i + 1 + τ0)) - η i + θ i))
    (fun i => η i * (i + 1 + γ1) * b i ^ 2 + 2 * (θ i * (i / 2 + γ1)) * a * b i + y * b i * (-(f i * (i + 1 + τ1)) - η i + θ i))
    (fun i => η i * (i + 1 + γ) * b i ^ 2 + 2 * (θ i * (i / 2 + γ)) * a * b i + y * b i * (-(f i * (i + 1 + τ)) - η i + θ i))
    (fun i => by rw [et, eg]; ring), et, eg]
  ring

lemma r9Q_conv2 {N : ℕ} {f η0 θ0 η1 θ1 : ℕ → ℝ} {v0 v1 τ0 τ1 γ D0 D1 τ D s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (h0 : r9Q N f η0 θ0 v0 τ0 γ D0) (h1 : r9Q N f η1 θ1 v1 τ1 γ D1)
    (et : τ = (1 - s) * τ0 + s * τ1) (hD : (1 - s) * D0 + s * D1 ≤ D) :
    r9Q N f (fun i => (1 - s) * η0 i + s * η1 i) (fun i => (1 - s) * θ0 i + s * θ1 i) ((1 - s) * v0 + s * v1) τ γ D := by
  refine r9Q_mono ?_ hD
  intro a y b
  have p := add_nonneg (mul_nonneg (sub_nonneg.2 s1) (h0 a y b)) (mul_nonneg s0 (h1 a y b))
  refine p.trans_eq ?_
  have key : ∀ (A B C : ℕ → ℝ), (∀ i, C i = (1 - s) * A i + s * B i) →
      ∑ i ∈ Finset.range N, C i = (1 - s) * ∑ i ∈ Finset.range N, A i + s * ∑ i ∈ Finset.range N, B i := fun A B C h => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h i
  rw [key (fun i => η0 i * (i + 1 + γ) * b i ^ 2 + 2 * (θ0 i * (i / 2 + γ)) * a * b i + y * b i * (-(f i * (i + 1 + τ0)) - η0 i + θ0 i))
    (fun i => η1 i * (i + 1 + γ) * b i ^ 2 + 2 * (θ1 i * (i / 2 + γ)) * a * b i + y * b i * (-(f i * (i + 1 + τ1)) - η1 i + θ1 i))
    (fun i => ((1 - s) * η0 i + s * η1 i) * (i + 1 + γ) * b i ^ 2 + 2 * (((1 - s) * θ0 i + s * θ1 i) * (i / 2 + γ)) * a * b i
      + y * b i * (-(f i * (i + 1 + τ)) - ((1 - s) * η0 i + s * η1 i) + ((1 - s) * θ0 i + s * θ1 i)))
    (fun i => by rw [et]; ring),
    key θ0 θ1 (fun i => (1 - s) * θ0 i + s * θ1 i) (fun i => rfl), et]
  ring

/-! facts on the profile exponents -/
lemma r9fa_le {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : ∀ i ∈ Finset.range 5, r9fa i ≤ hc a (i + 1) / a := by
  intro i hi
  have a0 : a ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  have t := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have t2 := mul_nonneg t (sub_nonneg.2 h1)
  have t3 := mul_nonneg t (sub_nonneg.2 h2)
  have t4 := mul_nonneg t t
  have i5 := Finset.mem_range.1 hi
  interval_cases i <;> simp only [r9fa, hc_eq, pf_succ, pf_zero] <;> rw [le_div_iff₀ (by linarith)] <;> push_cast
  · nlinarith
  · nlinarith
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h1), mul_nonneg t3 (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h1), mul_nonneg t3 (sub_nonneg.2 h2), mul_nonneg t4 (sub_nonneg.2 h1), mul_nonneg t4 (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h1), mul_nonneg t3 (sub_nonneg.2 h2), mul_nonneg t4 (sub_nonneg.2 h1), mul_nonneg t4 (sub_nonneg.2 h2), mul_nonneg t4 t]

lemma r9fb_le {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) : ∀ i ∈ Finset.range 3, r9fb i ≤ hc b (i + 1) / b := by
  intro i hi
  have t := mul_nonneg h1.le (sub_nonneg.2 h2)
  have t2 := mul_nonneg t h1.le
  have t3 := mul_nonneg t (sub_nonneg.2 h2)
  have i3 := Finset.mem_range.1 hi
  interval_cases i <;> simp only [r9fb, hc_eq, pf_succ, pf_zero] <;> rw [le_div_iff₀ h1] <;> push_cast
  · nlinarith
  · nlinarith
  · nlinarith [mul_nonneg t2 h1.le, mul_nonneg t3 (sub_nonneg.2 h2)]

lemma r9_Sl_ge {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : 1.285 ≤ Sl a := by
  have a0 : 0 ≤ a := by linarith
  have a1 : a < 1 := by linarith
  have s := Sl_summable a0 a1
  have h := s.sum_add_tsum_nat_add 8
  have t := tel_hasSum (a := 9) (by norm_num)
  have u := tel_hasSum (a := 10) (by norm_num)
  have tail : (1:ℝ) / 9 ≤ ∑' k : ℕ, 1 / ((((k + 8 : ℕ) : ℝ) + 1) * (((k + 8 : ℕ) : ℝ) + 2 - a)) := by
    rw [← t.tsum_eq]
    refine t.summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 8).2 s)
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have e : 1 / ((k:ℝ) + 9) - 1 / (k + 1 + 9) = 1 / ((k + 9) * (k + 10)) := by
      have : (k:ℝ) + 9 ≠ 0 := by positivity
      have : (k:ℝ) + 10 ≠ 0 := by positivity
      rw [show (k:ℝ) + 1 + 9 = k + 10 by ring]; field_simp; ring
    rw [e]; push_cast
    refine one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith)) ?_
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have head : ∑ k ∈ Finset.range 8, 1 / (((k:ℝ) + 1) * (k + 1.4)) ≤ ∑ k ∈ Finset.range 8, 1 / (((k:ℝ) + 1) * (k + 2 - a)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    refine one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith)) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have num : (1.285:ℝ) - 1/9 ≤ ∑ k ∈ Finset.range 8, 1 / (((k:ℝ) + 1) * (k + 1.4)) := by
    norm_num [Finset.sum_range_succ]
  unfold Sl
  rw [← h]; linarith

lemma r9_S2a {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9H a 0 ≤ 1.5184 ∧ 1 - (a + a ^ 2) / 2 ≤ 0.52 := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have J : 1 - (a + a ^ 2) / 2 ≤ 0.52 := by nlinarith
  refine ⟨?_, J⟩
  rw [r9H0 a0 a1]
  have S := r9_Sl_ge h1 h2
  have e := S2_eq a0 a1
  have m := mul_le_mul_of_nonneg_left S (show 0 ≤ (1 + a) * (1 - a) ^ 2 by positivity)
  have h : S2 a / a ≤ 1.5184 - (1 - (a + a ^ 2) / 2) := by
    rw [div_le_iff₀ a0, e]
    have t := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have c : 0 ≤ (a - 0.6) * (1.5184 - 1 + 1.285 * (a ^ 2 - 0.4 * a - 1.24) + (a + 0.6)) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    nlinarith
  linarith

lemma r9_Hb {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) :
    S2 b / b ≤ 1.69 - (1 - (b + b ^ 2) / 2) ∧ 0.5 ≤ S2 b / b ∧ 0.777 ≤ 1 - (b + b ^ 2) / 2 ∧ 1 - (b + b ^ 2) / 2 ≤ 1 := by
  have b1 : b < 1 := by linarith
  have e := S2_eq h1 b1
  have c : 0 ≤ (1 + b) * (1 - b) ^ 2 := by positivity
  have lo := mul_le_mul_of_nonneg_left (le_Sl h1.le b1) c
  have hi := mul_le_mul_of_nonneg_left (Sl_le h1.le b1) c
  have d3 : (0:ℝ) < 1 - b / 3 := by linarith
  have d2 : (0:ℝ) < 1 - b / 2 := by linarith
  have J0 : 0.777 ≤ 1 - (b + b ^ 2) / 2 := by nlinarith
  have J1 : 1 - (b + b ^ 2) / 2 ≤ 1 := by nlinarith
  have t := mul_nonneg h1.le (sub_nonneg.2 h2)
  have t2 := mul_nonneg t h1.le
  have t3 := mul_nonneg t2 h1.le
  refine ⟨?_, ?_, J0, J1⟩
  · rw [div_le_iff₀ h1, e]
    have key : 1 + b - b ^ 2 - (1 + b) * (1 - b) ^ 2 * (1 / (1 - b / 3)) - (1 - b) * (1 + b / 2) * b
        ≤ (1.69 - (1 - (b + b ^ 2) / 2)) * b := by
      rw [mul_one_div, sub_right_comm, sub_le_comm, le_div_iff₀ d3]
      nlinarith [mul_nonneg h1.le (sq_nonneg (b - 0.1725)), h1]
    linarith
  · rw [le_div_iff₀ h1, e]
    have key : 0.5 * b ≤ 1 + b - b ^ 2 - (1 + b) * (1 - b) ^ 2 * (1 / (1 - b / 2)) - (1 - b) * (1 + b / 2) * b := by
      rw [mul_one_div, sub_right_comm, le_sub_comm, div_le_iff₀ d2]
      nlinarith
    linarith

lemma r9_Ha {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) :
    r9H a (-0.24) ≤ 1.84 ∧ r9H a 0.06 ≤ 1.485 ∧ r9H a 0.55 ≤ 1.33 := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  obtain ⟨H0, J⟩ := r9_S2a h1 h2
  have e := r9H0 a0 a1
  refine ⟨?_, ?_, ?_⟩
  · refine (r9H_neg a0 a1 (by norm_num) (by norm_num)).trans ?_
    norm_num
    linarith
  · have h := r9H_sub a0 a1 (γ := 0.06) (by norm_num) 5 r9fa (r9fa_le h1 h2)
    norm_num [Finset.sum_range_succ, r9fa] at h
    norm_num
    linarith
  · have h := r9H_sub a0 a1 (γ := 0.55) (by norm_num) 5 r9fa (r9fa_le h1 h2)
    norm_num [Finset.sum_range_succ, r9fa] at h
    norm_num
    linarith

lemma r9_Hbv {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) : r9H b (-0.53) ≤ 3.07 ∧ r9H b (-0.27) ≤ 2.17 ∧ 1.06 ≤ r9H b 0.25 := by
  have b1 : b < 1 := by linarith
  obtain ⟨u, l, J0, J1⟩ := r9_Hb h1 h2
  refine ⟨?_, ?_, ?_⟩
  · refine (r9H_neg h1 b1 (by norm_num) (by norm_num)).trans ?_
    norm_num
    linarith
  · refine (r9H_neg h1 b1 (by norm_num) (by norm_num)).trans ?_
    norm_num
    linarith
  · refine le_trans ?_ (r9H_ge h1 b1 (by norm_num))
    norm_num
    linarith

lemma r9c100n : r9Q 5 r9fa r9et1 r9th1 0.38 (1/3) (-0.24) (r9La (1/3) (-0.24) - ((1/3) - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c100 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et1 r9th1 0.38 (1/3) (-0.24) (r9Da a (1/3) (-0.24)) := by
  refine r9Q_mono r9c100n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ (1/3) - (-0.24) by norm_num)
  linarith

lemma r9c101n : r9Q 5 r9fa r9et1 r9th1 0.38 (1/3) (0.06) (r9La (1/3) (0.06) - ((1/3) - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c101 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et1 r9th1 0.38 (1/3) (0.06) (r9Da a (1/3) (0.06)) := by
  refine r9Q_mono r9c101n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ (1/3) - (0.06) by norm_num)
  linarith

lemma r9c102n : r9Q 5 r9fa r9et1 r9th1 0.38 (1/3) ((1/3)) (r9l (1/3)) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th1, r9et1, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l]
lemma r9c102 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et1 r9th1 0.38 (1/3) ((1/3)) (r9Da a (1/3) ((1/3))) := by
  refine r9Q_mono r9c102n (le_of_eq ?_)
  have m : max (0.06 - ((1/3))) 0 = (0:ℝ) := max_eq_right (by norm_num)
  unfold r9Da r9La
  rw [m]; ring

lemma r9c110n : r9Q 5 r9fa r9et1 r9th1 0.38 0.44 (-0.24) (r9La 0.44 (-0.24) - (0.44 - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c110 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et1 r9th1 0.38 0.44 (-0.24) (r9Da a 0.44 (-0.24)) := by
  refine r9Q_mono r9c110n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ 0.44 - (-0.24) by norm_num)
  linarith

lemma r9c111n : r9Q 5 r9fa r9et1 r9th1 0.38 0.44 (0.06) (r9La 0.44 (0.06) - (0.44 - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c111 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et1 r9th1 0.38 0.44 (0.06) (r9Da a 0.44 (0.06)) := by
  refine r9Q_mono r9c111n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ 0.44 - (0.06) by norm_num)
  linarith

lemma r9c112n : r9Q 5 r9fa r9et1 r9th1 0.38 0.44 (0.44) (r9l 0.44) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th1, r9et1, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th1, r9et1, r9l]
lemma r9c112 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et1 r9th1 0.38 0.44 (0.44) (r9Da a 0.44 (0.44)) := by
  refine r9Q_mono r9c112n (le_of_eq ?_)
  have m : max (0.06 - (0.44)) 0 = (0:ℝ) := max_eq_right (by norm_num)
  unfold r9Da r9La
  rw [m]; ring

lemma r9c200n : r9Q 5 r9fa r9et2 r9th2 0.34 0.44 (-0.24) (r9La 0.44 (-0.24) - (0.44 - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c200 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et2 r9th2 0.34 0.44 (-0.24) (r9Da a 0.44 (-0.24)) := by
  refine r9Q_mono r9c200n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ 0.44 - (-0.24) by norm_num)
  linarith

lemma r9c201n : r9Q 5 r9fa r9et2 r9th2 0.34 0.44 (0.06) (r9La 0.44 (0.06) - (0.44 - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c201 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et2 r9th2 0.34 0.44 (0.06) (r9Da a 0.44 (0.06)) := by
  refine r9Q_mono r9c201n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ 0.44 - (0.06) by norm_num)
  linarith

lemma r9c202n : r9Q 5 r9fa r9et2 r9th2 0.34 0.44 (0.44) (r9l 0.44) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th2, r9et2, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l]
lemma r9c202 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et2 r9th2 0.34 0.44 (0.44) (r9Da a 0.44 (0.44)) := by
  refine r9Q_mono r9c202n (le_of_eq ?_)
  have m : max (0.06 - (0.44)) 0 = (0:ℝ) := max_eq_right (by norm_num)
  unfold r9Da r9La
  rw [m]; ring

lemma r9c210n : r9Q 5 r9fa r9et2 r9th2 0.34 0.52 (-0.24) (r9La 0.52 (-0.24) - (0.52 - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c210 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et2 r9th2 0.34 0.52 (-0.24) (r9Da a 0.52 (-0.24)) := by
  refine r9Q_mono r9c210n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ 0.52 - (-0.24) by norm_num)
  linarith

lemma r9c211n : r9Q 5 r9fa r9et2 r9th2 0.34 0.52 (0.06) (r9La 0.52 (0.06) - (0.52 - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c211 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et2 r9th2 0.34 0.52 (0.06) (r9Da a 0.52 (0.06)) := by
  refine r9Q_mono r9c211n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ 0.52 - (0.06) by norm_num)
  linarith

lemma r9c212n : r9Q 5 r9fa r9et2 r9th2 0.34 0.52 (0.52) (r9l 0.52) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th2, r9et2, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th2, r9et2, r9l]
lemma r9c212 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et2 r9th2 0.34 0.52 (0.52) (r9Da a 0.52 (0.52)) := by
  refine r9Q_mono r9c212n (le_of_eq ?_)
  have m : max (0.06 - (0.52)) 0 = (0:ℝ) := max_eq_right (by norm_num)
  unfold r9Da r9La
  rw [m]; ring

lemma r9c300n : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) (-0.24) (r9La (2/3) (-0.24) - ((2/3) - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c300 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) (-0.24) (r9Da a (2/3) (-0.24)) := by
  refine r9Q_mono r9c300n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ (2/3) - (-0.24) by norm_num)
  linarith

lemma r9c301n : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) (0.06) (r9La (2/3) (0.06) - ((2/3) - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c301 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) (0.06) (r9Da a (2/3) (0.06)) := by
  refine r9Q_mono r9c301n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ (2/3) - (0.06) by norm_num)
  linarith

lemma r9c302n : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) (0.55) (r9La (2/3) (0.55) - ((2/3) - (0.55)) * (1.33 - r9Sa (0.55))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th3, r9et3, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c302 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) (0.55) (r9Da a (2/3) (0.55)) := by
  refine r9Q_mono r9c302n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.2 (r9Sa (0.55))) (show (0:ℝ) ≤ (2/3) - (0.55) by norm_num)
  linarith

lemma r9c500n : r9Q 5 r9fa r9et5 r9th5 0.292 0.52 (-0.24) (r9La 0.52 (-0.24) - (0.52 - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c500 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et5 r9th5 0.292 0.52 (-0.24) (r9Da a 0.52 (-0.24)) := by
  refine r9Q_mono r9c500n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ 0.52 - (-0.24) by norm_num)
  linarith

lemma r9c501n : r9Q 5 r9fa r9et5 r9th5 0.292 0.52 (0.06) (r9La 0.52 (0.06) - (0.52 - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c501 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et5 r9th5 0.292 0.52 (0.06) (r9Da a 0.52 (0.06)) := by
  refine r9Q_mono r9c501n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ 0.52 - (0.06) by norm_num)
  linarith

lemma r9c502n : r9Q 5 r9fa r9et5 r9th5 0.292 0.52 (0.52) (r9l 0.52) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th5, r9et5, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l]
lemma r9c502 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et5 r9th5 0.292 0.52 (0.52) (r9Da a 0.52 (0.52)) := by
  refine r9Q_mono r9c502n (le_of_eq ?_)
  have m : max (0.06 - (0.52)) 0 = (0:ℝ) := max_eq_right (by norm_num)
  unfold r9Da r9La
  rw [m]; ring

lemma r9c510n : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 (-0.24) (r9La 0.55 (-0.24) - (0.55 - (-0.24)) * (1.84 - r9Sa (-0.24))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c510 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 (-0.24) (r9Da a 0.55 (-0.24)) := by
  refine r9Q_mono r9c510n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).1 (r9Sa (-0.24))) (show (0:ℝ) ≤ 0.55 - (-0.24) by norm_num)
  linarith

lemma r9c511n : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 (0.06) (r9La 0.55 (0.06) - (0.55 - (0.06)) * (1.485 - r9Sa (0.06))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l, r9La, r9Sa, Finset.sum_range_succ]
lemma r9c511 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 (0.06) (r9Da a 0.55 (0.06)) := by
  refine r9Q_mono r9c511n ?_
  unfold r9Da
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (r9_Ha h1 h2).2.1 (r9Sa (0.06))) (show (0:ℝ) ≤ 0.55 - (0.06) by norm_num)
  linarith

lemma r9c512n : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 (0.55) (r9l 0.55) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fa, r9th5, r9et5, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l]
  · norm_num [Finset.sum_range_succ, r9fa, r9th5, r9et5, r9l]
lemma r9c512 {a : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 (0.55) (r9Da a 0.55 (0.55)) := by
  refine r9Q_mono r9c512n (le_of_eq ?_)
  have m : max (0.06 - (0.55)) 0 = (0:ℝ) := max_eq_right (by norm_num)
  unfold r9Da r9La
  rw [m]; ring

lemma r9c40n : r9Q 3 r9fb r9et4 r9th4 0.4 0 (-0.53) (r9Lb (-0.53) + (-0.53) * (3.07 - r9Sb (-0.53))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
lemma r9c40 {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) : r9Q 3 r9fb r9et4 r9th4 0.4 0 (-0.53) (r9Db b (-0.53)) := by
  refine r9Q_mono r9c40n ?_
  unfold r9Db
  have h := (r9_Hbv h1 h2).1
  linarith

lemma r9c41n : r9Q 3 r9fb r9et4 r9th4 0.4 0 (-0.27) (r9Lb (-0.27) + (-0.27) * (2.17 - r9Sb (-0.27))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
lemma r9c41 {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) : r9Q 3 r9fb r9et4 r9th4 0.4 0 (-0.27) (r9Db b (-0.27)) := by
  refine r9Q_mono r9c41n ?_
  unfold r9Db
  have h := (r9_Hbv h1 h2).2.1
  linarith

lemma r9c42n : r9Q 3 r9fb r9et4 r9th4 0.4 0 (0) (r9Lb (0) + (0) * (0 - r9Sb (0))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
lemma r9c42 {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) : r9Q 3 r9fb r9et4 r9th4 0.4 0 (0) (r9Db b (0)) := by
  refine r9Q_mono r9c42n (le_of_eq ?_)
  unfold r9Db
  ring

lemma r9c43n : r9Q 3 r9fb r9et4 r9th4 0.4 0 (0.25) (r9Lb (0.25) + (0.25) * (1.06 - r9Sb (0.25))) := by
  refine r9Q_of (fun i hi => ?_) rfl rfl rfl ?_ ?_
  · have h := Finset.mem_range.1 hi
    interval_cases i <;> norm_num [r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ, r9fb, r9th4, r9et4, r9Lb, r9Sb, Finset.sum_range_succ]
lemma r9c43 {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) : r9Q 3 r9fb r9et4 r9th4 0.4 0 (0.25) (r9Db b (0.25)) := by
  refine r9Q_mono r9c43n ?_
  unfold r9Db
  have h := (r9_Hbv h1 h2).2.2
  linarith

end
end Smol1
