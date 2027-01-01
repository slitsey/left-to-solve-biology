import Pos.R9f
import Pos.R6c
import Pos.Pass3
/-! R9: the multiplier on one profile. The scalar sign is the hypothesis `R9Sign`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def r9S (a q : ℝ) : ℝ := (1 - a ^ 2) * q / Gamma (2 - a)
def r9X (a q : ℝ) : ℝ := r9S a q / (1 - a)
def r9r (a b q : ℝ) : ℝ := sqrt ((1 - a) / (a - b)) * exp ((r9X a q - 1) / 2)
def r9Js (a b q : ℝ) : ℝ := (a - b) * r9r a b q + r9S a q / r9r a b q
def r9D (a b q : ℝ) : ℝ := q * ((a - b) - (1 - a))
def r9W (a b q w : ℝ) : ℝ := r9Js a b q + r9D a b q - 2 * (a - b) - r9X a q * (1 - a - w)

/-- the scalar sign of R9, the one remaining inequality -/
def R9Sign : Prop := ∀ a b q P u w : ℝ, 0.6 ≤ a → a ≤ 2/3 → 0 < b → b ≤ 2 * a - 1 → 0 < q → q ≤ r6Z a → 0 < P →
  0 < w → w ≤ u → u < 1 →
  (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (q / r6Z a) ^ ((a - b) / (1 - a)) ≤ P / q →
  (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (q / r6Z a) ^ ((a - b) / (1 - a)) * (1 - w) ^ ((1 - b) / (1 - a)) ≤ (1 - u) * (P / q) →
  w ≤ P * (u / q) ^ (b / a) → q * (2 - u - w) ≤ (4:ℝ) ^ (1 - a) * (1 - u) →
  0 < r9Ka a (a - b) (r9W a b q w + (1 - a - w)) * q / Gamma (2 - a)
    + r9Kb b (r9W a b q w + (1 - b - u)) * P / Gamma (2 - b) + (a - b) - r9Js a b q + r9X a q * (1 - a - w) / 2
    - r9D a b q ^ 2 / (2 * (r9Js a b q + r9D a b q))

lemma r9_exp {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1/2) : exp (-y) + (1 - 2 * y) * exp y ≤ 2 - 2 * y - y ^ 2 := by
  have h1 := (abs_le.1 (exp_bound (x := y) (by rw [abs_of_nonneg y0]; linarith) (n := 4) (by norm_num))).2
  have h2 := (abs_le.1 (exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg y0]; linarith) (n := 4) (by norm_num))).2
  rw [abs_of_nonneg y0] at h1
  rw [abs_neg, abs_of_nonneg y0] at h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1 - 2 * y by linarith)
  have p3 := pow_nonneg y0 3
  have p4 := mul_le_mul_of_nonneg_left y1 p3
  nlinarith only [h2, h3, p3, p4, y0, y1, mul_nonneg p3 y0, mul_nonneg (mul_nonneg p3 y0) y0]

/-- (3) of the paper -/
lemma r9_M {d n X : ℝ} (n0 : 0 < n) (nd : n ≤ d) (X0 : 0 ≤ X) (X1 : X ≤ 1) :
    (sqrt d - sqrt n * (1 + X) / 2) ^ 2 ≤ d + X * n - (d * (sqrt (n / d) * exp ((X - 1) / 2))
      + X * n / (sqrt (n / d) * exp ((X - 1) / 2))) := by
  have d0 : 0 < d := n0.trans_le nd
  obtain ⟨s, hs⟩ : ∃ s, s = sqrt d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = sqrt n := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.2 d0
  have t0 : 0 < t := by rw [ht]; exact sqrt_pos.2 n0
  have ed : d = s ^ 2 := by rw [hs, sq_sqrt d0.le]
  have en : n = t ^ 2 := by rw [ht, sq_sqrt n0.le]
  have ts : t ≤ s := by rw [hs, ht]; exact sqrt_le_sqrt nd
  have er : sqrt (n / d) = t / s := by rw [hs, ht, sqrt_div n0.le]
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - X) / 2 := ⟨_, rfl⟩
  have eX : X = 1 - 2 * y := by rw [hy]; ring
  have ee : exp ((X - 1) / 2) = exp (-y) := by rw [hy]; ring_nf
  have J : d * (sqrt (n / d) * exp ((X - 1) / 2)) + X * n / (sqrt (n / d) * exp ((X - 1) / 2))
      = s * t * (exp (-y) + X * exp y) := by
    rw [er, ee, ed, en, exp_neg]
    have := s0.ne'; have := t0.ne'; have := (exp_pos y).ne'
    field_simp
  have e := r9_exp (y := y) (by linarith) (by linarith)
  rw [← eX] at e
  have h := mul_le_mul_of_nonneg_left e (mul_nonneg s0.le t0.le)
  rw [J, ← hs, ← ht, ed, en]
  have e2 : 2 - 2 * y - y ^ 2 = 1 + X - y ^ 2 := by rw [eX]; ring
  rw [e2] at h
  have k : 0 ≤ y ^ 2 * (t * (s - t)) := mul_nonneg (sq_nonneg _) (mul_nonneg t0.le (by linarith))
  have e3 : (1 + X) ^ 2 = 4 * X + 4 * y ^ 2 := by rw [eX]; ring
  have e4 : (s - t * (1 + X) / 2) ^ 2 = s ^ 2 - s * t * (1 + X) + t ^ 2 * (1 + X) ^ 2 / 4 := by ring
  rw [e4, e3]
  nlinarith only [h, k]

lemma r9_Gl {x : ℝ} (h1 : 1.33 ≤ x) (h2 : x ≤ 1.45) : 0.883 ≤ Gamma x := by
  have G := Gamma32
  have x0 : 0 < x := by linarith
  have d0 : (0:ℝ) ≤ 3/2 - x := by linarith
  have l : log (x + ((40:ℕ):ℝ) + (3/2 - x)) ≤ 3.7267 := by
    rw [show x + ((40:ℕ):ℝ) + (3/2 - x) = 41.5 by push_cast; ring]
    exact log_le_of (by norm_num) 3 0.7267 (by norm_num) (by norm_num) rfl (by norm_num)
  have dif := lG_diff_le (x := x) (d := 3/2 - x) x0 d0 40
  rw [add_sub_cancel] at dif
  have s : ∀ c s : ℝ, x + 3/2 ≤ c → 0 < c → s ≤ ∑ i ∈ Finset.range 40, 2 / (c + 2 * (i:ℝ)) →
      (3/2 - x) * s ≤ ∑ i ∈ Finset.range 40, 2 * (3/2 - x) / (2 * (x + (i:ℝ)) + (3/2 - x)) := fun c s hc c0 hs => by
    refine le_trans (mul_le_mul_of_nonneg_left hs d0) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have i0 := i.cast_nonneg (α := ℝ)
    rw [mul_div_assoc', mul_comm (3/2 - x) 2]
    refine div_le_div_of_nonneg_left (by linarith only [d0]) (by linarith only [i0, x0]) (by linarith only [hc])
  have key : -0.0035 ≤ lG x - lG (3/2) := by
    have m := mul_le_mul_of_nonneg_left l d0
    rcases le_total x 1.4 with h | h
    · have := s 2.9 3.71 (by linarith) (by norm_num) (by norm_num [Finset.sum_range_succ])
      linarith
    · have := s 2.95 3.693 (by linarith) (by norm_num) (by norm_num [Finset.sum_range_succ])
      linarith
  have p := Gamma_pos_of_pos x0
  have e : Gamma x = Gamma (3/2) * exp (lG x - lG (3/2)) := by
    rw [lG, lG, exp_sub, exp_log p, exp_log (Gamma_pos_of_pos (by norm_num))]
    field_simp
  rw [e]
  have : 0.9965 ≤ exp (lG x - lG (3/2)) := by
    have := add_one_le_exp (lG x - lG (3/2)); linarith
  have := mul_le_mul G.1 this (by norm_num) (Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/2)).le
  linarith

set_option maxHeartbeats 400000 in
/-- facts on the constants of one state -/
lemma r9_facts {a b q : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b) (hb : b ≤ 2 * a - 1) (q0 : 0 < q) (q1 : q ≤ 0.46) :
    0 ≤ r9X a q ∧ r9X a q ≤ 0.87 ∧ r9S a q = r9X a q * (1 - a) ∧ 0 < r9r a b q ∧ r9r a b q ≤ 1 ∧ 0 < r9Js a b q ∧
    0.6 * (1 - a) * (1 + r9X a q / 2) ≤ r9Js a b q ∧ 0 ≤ (a - b) + r9S a q - r9Js a b q ∧
    r9D a b q - ((a - b) + r9S a q - r9Js a b q) ≤ 0.1 ∧ (a - b) + r9S a q - r9Js a b q + a ≤ 1.06 ∧
    0 ≤ r9D a b q ∧ r9D a b q ≤ (a - b) - (1 - a) := by
  have n0 : 0 < 1 - a := by linarith
  have d0 : 0 < a - b := by linarith
  have nd : 1 - a ≤ a - b := by linarith
  have G := Gamma32
  have Ga0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have Gl : 0.883 ≤ Gamma (2 - a) := r9_Gl (by linarith) (by linarith)
  have X0 : 0 ≤ r9X a q := by
    unfold r9X r9S
    exact div_nonneg (div_nonneg (mul_nonneg (by nlinarith) q0.le) Ga0.le) n0.le
  have eX : r9X a q = (1 + a) * q / Gamma (2 - a) := by
    unfold r9X r9S
    have := n0.ne'; have := Ga0.ne'
    field_simp; ring
  have X9 : r9X a q ≤ 0.869 := by
    rw [eX, div_le_iff₀ Ga0]
    have := mul_le_mul (show 1 + a ≤ 5/3 by linarith) q1 q0.le (by norm_num)
    linarith
  have X1 : r9X a q ≤ 0.87 := by linarith only [X9]
  have eS : r9S a q = r9X a q * (1 - a) := by
    unfold r9X; rw [div_mul_cancel₀ _ n0.ne']
  have r0 : 0 < r9r a b q := by
    unfold r9r
    exact mul_pos (sqrt_pos.2 (div_pos n0 d0)) (exp_pos _)
  have r1 : r9r a b q ≤ 1 := by
    unfold r9r
    have h1 : sqrt ((1 - a) / (a - b)) ≤ 1 := by
      rw [sqrt_le_one, div_le_one d0]; exact nd
    have h2 : exp ((r9X a q - 1) / 2) ≤ 1 := by
      rw [exp_le_one_iff]; linarith
    exact mul_le_one₀ h1 (exp_pos _).le h2
  have S0 : 0 ≤ r9S a q := by rw [eS]; exact mul_nonneg X0 n0.le
  have Js0 : 0 < r9Js a b q := by
    unfold r9Js
    exact add_pos_of_pos_of_nonneg (mul_pos d0 r0) (div_nonneg S0 r0.le)
  -- `d r ≥ .6 √(dn) (1 + X/2)`
  have sq : sqrt ((1 - a) / (a - b)) * (a - b) = sqrt ((a - b) * (1 - a)) := by
    rw [eq_comm, sqrt_eq_iff_eq_sq (mul_nonneg d0.le n0.le) (mul_nonneg (sqrt_nonneg _) d0.le), mul_pow,
      sq_sqrt (div_nonneg n0.le d0.le)]
    have := d0.ne'
    field_simp
  have e6 : (0.606:ℝ) ≤ exp (-(1/2)) := by
    have h := exp_one_lt_d9
    have e : exp (-(1/2)) * exp (-(1/2)) = (exp 1)⁻¹ := by
      rw [← exp_add, ← exp_neg]; norm_num
    have h3 : (0.367236:ℝ) ≤ (exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (exp_pos 1)]; norm_num; linarith only [h]
    nlinarith only [e, h3, exp_pos (-(1/2))]
  have ex : 0.606 * (1 + r9X a q / 2) ≤ exp ((r9X a q - 1) / 2) := by
    have e : exp ((r9X a q - 1) / 2) = exp (-(1/2)) * exp (r9X a q / 2) := by
      rw [← exp_add]; ring_nf
    rw [e]
    exact mul_le_mul e6 (by linarith only [add_one_le_exp (r9X a q / 2)]) (by linarith only [X0]) (exp_pos _).le
  have dr0 : 0.606 * sqrt ((a - b) * (1 - a)) * (1 + r9X a q / 2) ≤ (a - b) * r9r a b q := by
    have h := mul_le_mul_of_nonneg_left ex (sqrt_nonneg ((a - b) * (1 - a)))
    have e : (a - b) * r9r a b q = sqrt ((a - b) * (1 - a)) * exp ((r9X a q - 1) / 2) := by
      unfold r9r; rw [← sq]; ring
    rw [e]; linarith
  have dr : 0.6 * sqrt ((a - b) * (1 - a)) * (1 + r9X a q / 2) ≤ (a - b) * r9r a b q := by
    refine le_trans ?_ dr0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)) (by linarith only [X0])
  have sn : 1 - a ≤ sqrt ((a - b) * (1 - a)) := by
    refine le_sqrt_of_sq_le ?_
    rw [pow_two (1 - a)]
    exact mul_le_mul_of_nonneg_right nd n0.le
  have sn2 : sqrt ((1/3) * (1/3)) ≤ sqrt ((a - b) * (1 - a)) :=
    sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by norm_num) d0.le)
  rw [sqrt_mul_self (by norm_num)] at sn2
  have drJ : (a - b) * r9r a b q ≤ r9Js a b q := by
    unfold r9Js; exact le_add_of_nonneg_right (div_nonneg S0 r0.le)
  have J1 : 0.6 * (1 - a) * (1 + r9X a q / 2) ≤ r9Js a b q := by
    have := mul_le_mul_of_nonneg_right sn (show (0:ℝ) ≤ 0.6 * (1 + r9X a q / 2) by linarith only [X0])
    linarith only [this, dr, drJ]
  have M0 : 0 ≤ (a - b) + r9S a q - r9Js a b q := by
    have e : (a - b) + r9S a q - r9Js a b q = (1 - r9r a b q) * ((a - b) * r9r a b q - r9S a q) / r9r a b q := by
      unfold r9Js
      have := r0.ne'
      field_simp; ring
    rw [e]
    refine div_nonneg (mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 ?_)) r0.le
    have h1 : r9S a q ≤ (1 - a) * (0.606 * (1 + r9X a q / 2)) := by
      rw [eS, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [X9]) n0.le
    have h3 := mul_le_mul sn ex (by linarith only [X0]) (sqrt_nonneg _)
    have e2 : (a - b) * r9r a b q = sqrt ((a - b) * (1 - a)) * exp ((r9X a q - 1) / 2) := by
      unfold r9r; rw [← sq]; ring
    rw [e2]; exact h1.trans h3
  have ss : sqrt (a - b) ≤ 0.8166 := by
    rw [sqrt_le_left (by norm_num)]; norm_num; linarith only [b0, ha']
  have tt : 0.577 ≤ sqrt (1 - a) := by
    refine le_sqrt_of_sq_le ?_; norm_num; linarith only [ha']
  have ts : sqrt (1 - a) ≤ sqrt (a - b) := sqrt_le_sqrt nd
  have es : a - b = sqrt (a - b) ^ 2 := (sq_sqrt d0.le).symm
  have et : 1 - a = sqrt (1 - a) ^ 2 := (sq_sqrt n0.le).symm
  have D0 : 0 ≤ r9D a b q := mul_nonneg q0.le (by linarith)
  have D1 : r9D a b q ≤ (a - b) - (1 - a) := by
    unfold r9D
    exact mul_le_of_le_one_left (by linarith) (by linarith)
  have DM : r9D a b q - ((a - b) + r9S a q - r9Js a b q) ≤ 0.1 := by
    have M := r9_M (d := a - b) n0 nd X0 (by linarith only [X1])
    have e : (a - b) + r9X a q * (1 - a) - ((a - b) * (sqrt ((1 - a) / (a - b)) * exp ((r9X a q - 1) / 2))
        + r9X a q * (1 - a) / (sqrt ((1 - a) / (a - b)) * exp ((r9X a q - 1) / 2))) = (a - b) + r9S a q - r9Js a b q := by
      unfold r9Js r9r; rw [eS]
    rw [e] at M
    have D : r9D a b q ≤ 0.46 * (sqrt (a - b) ^ 2 - sqrt (1 - a) ^ 2) := by
      rw [← es, ← et]; unfold r9D
      exact mul_le_mul_of_nonneg_right q1 (by linarith only [nd])
    obtain ⟨s, hs⟩ : ∃ s, s = sqrt (a - b) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = sqrt (1 - a) := ⟨_, rfl⟩
    rw [← hs, ← ht] at M D
    rw [← hs] at ss ts
    rw [← ht] at tt ts
    have t0 : 0 ≤ t := by linarith only [tt]
    have m1 : (s - t * 0.935) ^ 2 ≤ (s - t * (1 + r9X a q) / 2) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left X1 t0
      exact pow_le_pow_left₀ (by linarith only [ts, t0]) (by linarith only [h]) 2
    have k : 0 ≤ (0.8166 - s) * (1.87 * t - 0.54 * (s + 0.8166)) :=
      mul_nonneg (by linarith only [ss]) (by linarith only [ss, tt])
    nlinarith only [M, D, m1, k, sq_nonneg (t - 0.5725)]
  have Ma : (a - b) + r9S a q - r9Js a b q + a ≤ 1.06 := by
    have h1 : r9S a q ≤ r9S a q / r9r a b q := by
      rw [le_div_iff₀ r0]; exact mul_le_of_le_one_right S0 r1
    have h2 : 0.6 * sqrt ((a - b) * (1 - a)) ≤ (a - b) * r9r a b q :=
      le_trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sqrt_nonneg _)) (by linarith only [X0])) dr
    have h3 : (a - b) * r9r a b q + r9S a q ≤ r9Js a b q := by
      unfold r9Js; linarith only [h1]
    rw [sqrt_mul d0.le] at h2
    have eb : a = 1 - sqrt (1 - a) ^ 2 := by linarith only [et]
    have k : sqrt (a - b) ^ 2 - 0.6 * sqrt (a - b) * sqrt (1 - a) - sqrt (1 - a) ^ 2 ≤ 0.06 := by
      obtain ⟨s, hs⟩ : ∃ s, s = sqrt (a - b) := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = sqrt (1 - a) := ⟨_, rfl⟩
      rw [← hs] at ss ts ⊢
      rw [← ht] at tt ts ⊢
      have k1 : 0 ≤ (0.8166 - s) * (s + 0.8166 - 0.6 * t) :=
        mul_nonneg (by linarith only [ss]) (by linarith only [ts, tt, ss])
      have k2 : 0 ≤ (t - 0.577) * (t + 0.577 + 0.6 * 0.8166) :=
        mul_nonneg (by linarith only [tt]) (by linarith only [tt])
      nlinarith only [k1, k2]
    linarith only [k, h2, h3, es, et]
  exact ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩

lemma r9_Kbd {a d x y : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (l0 : 0 ≤ y) (l1 : y ≤ 3) (e : x = 1 - a ^ 2 - a * y) (d0 : 0 ≤ d) :
    |x| ≤ 10 := by
  have p := mul_le_mul_of_nonneg_left l1 a0
  have q := mul_nonneg a0 l0
  have s := pow_le_one₀ (n := 2) a0 a1
  have s0 := sq_nonneg a
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem r9_of_sign (HS : R9Sign) {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.6 ≤ a) (h' : a ≤ 2 / 3)
    (h2 : b ≤ 2 * a - 1) : InjAt a b := by
  refine inj9 hb hab hs fun φ p => ⟨?_⟩
  have A := fun t => Smol1.adm hb hab hs p t
  have PQ := fun t => Smol1.PQ_deriv hb hab hs p t
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have Z0 : 0 < r6Z a := by
    unfold r6Z
    have : 0 < (a / 16) ^ a := rpow_pos_of_pos (by linarith) _
    have : 0 < ((1 - a) / 5) ^ (1 - a) := rpow_pos_of_pos (by linarith) _
    positivity
  have QZ : ∀ t, Qp a b (dens φ) t ≤ r6Z a := fun t => by
    have P := p.wp
    have := P.sfin
    have ia : HasMom (dens φ) (1 + a) := ad_mom hb hab hs P (by linarith) (by linarith)
    have s0 := exp_pos t
    have A0 := ra_tr_pos P s0 ia
    have c := ad_ceil hb hab hs P s0 a0.le a1.le (fun v v0 => r6_ceil v0 a0 a1)
    have H : Tr (dens φ) b (exp t) ≤ r6Z a * exp t ^ a := by
      refine le_of_mul_le_mul_left ?_ A0
      linarith
    rw [ad_Qp, div_le_iff₀ (rpow_pos_of_pos s0 a)]
    exact H
  have Q46 : ∀ t, Qp a b (dens φ) t ≤ 0.46 := fun t => (QZ t).trans (r6_Z46 h h')
  have ch := fun t => Smol1.chord hb hab hs p (L := 1 / r6Z a) (one_div_pos.2 Z0)
    (fun s => by rw [one_div_one_div]; exact QZ s) t
  set d := a - b with hd
  set n := 1 - a with hn
  set P := Pp a b (dens φ)
  set Q := Qp a b (dens φ) with hQ
  set u := sl a (dens φ)
  set w := sl b (dens φ)
  have F := fun t => r9_facts h h' hb h2 (A t).Q0 (Q46 t)
  have d0 : 0 < a - b := by linarith
  have t1 : 1/3 ≤ d := by rw [hd]; linarith
  have t2 : d ≤ 2/3 := by rw [hd]; linarith
  set W : ℝ → ℝ := fun t => r9W a b (Q t) (w t) with hW
  set ha : ℝ → ℝ := fun t => W t + (1 - a - w t) with hha
  set hbb : ℝ → ℝ := fun t => W t + (1 - b - u t) with hhb
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (PQ t).2.1.continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (ps_du hb hab hs p t).2.continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (ps_du hb hab hs p t).1.continuousAt
  have cr : Continuous fun t => r9r a b (Q t) := by
    unfold r9r r9X r9S; fun_prop
  have cJ : Continuous fun t => r9Js a b (Q t) := by
    unfold r9Js r9S
    exact (continuous_const.mul cr).add ((by fun_prop : Continuous fun t => (1 - a ^ 2) * Q t / Gamma (2 - a)).div cr
      fun t => (F t).2.2.2.1.ne')
  have cW : Continuous W := by
    have : Continuous fun t => r9D a b (Q t) := by unfold r9D; fun_prop
    have : Continuous fun t => r9X a (Q t) := by unfold r9X r9S; fun_prop
    simp only [hW]; unfold r9W; fun_prop
  -- the two slopes
  have key : ∀ t, ha t ≤ 0 ∧ -0.24 ≤ d + ha t / 2 ∧ d + ha t / 2 ≤ 0.55 ∧ -0.53 ≤ hbb t / 2 ∧ hbb t / 2 ≤ 0.25
      ∧ 2 * n - 2 * 1 ≤ 2 * n ∧ -(2 * (1 - b)) + 0.05 ≤ W t ∧ W t ≤ 2 * (1 - a) - 0.05 := fun t => by
    obtain ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩ := F t
    have w0 := (A t).w0
    have wu := (A t).wu
    have u1 := (A t).u1
    have w1 : w t < 1 := wu.trans_lt u1
    have Xw : r9X a (Q t) * w t ≤ w t := mul_le_of_le_one_left w0.le (by linarith)
    have Xw0 : 0 ≤ r9X a (Q t) * w t := mul_nonneg X0 w0.le
    have Xn : r9X a (Q t) * n ≤ 0.87 * 0.4 := mul_le_mul X1 (by rw [hn]; linarith) n0.le (by norm_num)
    have Xn0 : 0 ≤ r9X a (Q t) * n := mul_nonneg X0 n0.le
    obtain ⟨M, hM⟩ : ∃ M, M = d + r9S a (Q t) - r9Js a b (Q t) := ⟨_, rfl⟩
    rw [← hM] at M0 DM Ma
    have eW : W t = -M + r9D a b (Q t) - d + r9X a (Q t) * w t := by
      simp only [hW, r9W]; rw [hM, eS, ← hn, ← hd]; ring
    have ea : ha t = -M + r9D a b (Q t) + n - d - (1 - r9X a (Q t)) * w t := by
      simp only [hha]; rw [eW]; ring
    have eb : hbb t = -a + (1 - u t) - M + r9D a b (Q t) + r9X a (Q t) * w t := by
      simp only [hhb]; rw [eW, hd]; ring
    have Xw1 : 0 ≤ (1 - r9X a (Q t)) * w t := mul_nonneg (by linarith) w0.le
    have hle : ha t ≤ 0 := by linarith
    have g2 : 2 * d + ha t = r9Js a b (Q t) + r9D a b (Q t) + (1 - r9X a (Q t)) * (n - w t) := by
      simp only [hha, hW, r9W, ← hn, ← hd]; ring
    have l1 : -((1 - r9X a (Q t)) * a) ≤ (1 - r9X a (Q t)) * (n - w t) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by rw [hn]; linarith) (by linarith)
    have gl : -0.24 ≤ d + ha t / 2 := by
      have n3 : 1/3 ≤ n := by rw [hn]; linarith only [h']
      have n4 : n ≤ 0.4 := by rw [hn]; linarith only [h]
      have k : -0.48 ≤ 0.6 * n * (1 + r9X a (Q t) / 2) - (1 - r9X a (Q t)) * (1 - n) := by
        have k1 := mul_nonneg X0 (show 0 ≤ 1 - n + 0.3 * n by linarith only [n3, n4])
        linarith only [k1, n3]
      have ea' : a = 1 - n := by rw [hn]; ring
      rw [← ea'] at k
      have D0' := D0
      linarith only [k, J1, l1, g2, D0']
    have gr : d + ha t / 2 ≤ 0.55 := by
      have : d + n ≤ 1 := by rw [hd, hn]; linarith
      linarith
    refine ⟨hle, gl, gr, by linarith, ?_, by linarith, ?_, ?_⟩
    · have : n ≤ 0.4 := by rw [hn]; linarith
      have : a + n = 1 := by rw [hn]; ring
      linarith
    · have J := Js0
      have e : W t = r9Js a b (Q t) + r9D a b (Q t) - 2 * d - r9X a (Q t) * n + r9X a (Q t) * w t := by
        simp only [hW, r9W, ← hn, ← hd]; ring
      have : n + d = 1 - b := by rw [hn, hd]; ring
      have : 1/3 ≤ n := by rw [hn]; linarith
      linarith
    · have nd : n ≤ d := by rw [hn, hd]; linarith only [h2]
      have n3 : 1/3 ≤ n := by rw [hn]; linarith only [h']
      have D2 : r9D a b (Q t) ≤ d - n := by rw [hd, hn]; exact D1
      rw [eW, ← hn]; linarith only [M0, D2, Xw, Xw1, X1, w1, n3, nd, mul_le_mul_of_nonneg_left w1.le X0]
  have mha : Measurable ha := by
    simp only [hha]; exact (cW.add (continuous_const.sub cw)).measurable
  have mhb : Measurable hbb := by
    simp only [hhb]; exact (cW.add (continuous_const.sub cu)).measurable
  have mKa : Measurable fun t => r9Ka a d (ha t) := by unfold r9Ka r9La r9l; fun_prop
  have mKb : Measurable fun t => r9Kb b (hbb t) := by unfold r9Kb r9Lb; fun_prop
  have bKa : ∀ t, |r9Ka a d (ha t)| ≤ 10 := fun t => by
    obtain ⟨hle, gl, gr, _⟩ := key t
    have m0 : (0:ℝ) ≤ max (0.06 - (d + ha t / 2)) 0 := le_max_right _ _
    have m1 : max (0.06 - (d + ha t / 2)) 0 ≤ 0.3 := max_le (by linarith) (by norm_num)
    have l0 : 0 ≤ r9l d := le_min (by linarith) (by linarith)
    have l1 : r9l d ≤ 1 := (min_le_left _ _).trans (by linarith)
    refine r9_Kbd (d := 0) (y := r9La d (d + ha t / 2)) a0.le a1.le ?_ ?_ rfl le_rfl
    · unfold r9La; linarith
    · unfold r9La; linarith
  have bKb : ∀ t, |r9Kb b (hbb t)| ≤ 10 := fun t => by
    obtain ⟨_, _, _, gl, gr, _⟩ := key t
    have m0 : (0:ℝ) ≤ max (-(2 * (hbb t / 2))) 0 := le_max_right _ _
    have m1 : max (-(2 * (hbb t / 2))) 0 ≤ 1.06 := max_le (by linarith) (by norm_num)
    have n0 : (0:ℝ) ≤ max (-(2 * (hbb t / 2)) - 0.54) 0 := le_max_right _ _
    have n1 : max (-(2 * (hbb t / 2)) - 0.54) 0 ≤ 0.52 := max_le (by linarith) (by norm_num)
    refine r9_Kbd (d := 0) (y := r9Lb (hbb t / 2)) hb.le (by linarith) ?_ ?_ rfl le_rfl
    · unfold r9Lb; linarith
    · unfold r9Lb; linarith
  refine
    { r := fun t => r9r a b (Q t), r' := fun t => r9X a (Q t) * (n - w t) / 2, W' := W,
      Ka := fun t => r9Ka a d (ha t), Kb := fun t => r9Kb b (hbb t),
      C := 1, ε := 0.05, δ := 0.1, ε0 := by norm_num, δ0 := by norm_num, cW := cW,
      r0 := fun t => ⟨(F t).2.2.2.1, (F t).2.2.2.2.1⟩,
      dr := fun t => ?_, br := fun t => ?_,
      Wlo := fun t => by have := (key t).2.2.2.2.2.2.1; linarith,
      Whi := fun t => (key t).2.2.2.2.2.2.2,
      J0 := fun t => ?_, ga := fun t => ?_, gb := fun t => ?_,
      CK := 10, mKa := mKa, mKb := mKb, bKa := bKa, bKb := bKb,
      Ha := r9_SLa h h' t1 t2 mha (fun t => (key t).2.1) (fun t => by have := (key t).1; linarith) (fun t => (key t).2.2.1),
      Hb := r9_SLb hb (by linarith) mhb (fun t => (key t).2.2.2.1) (fun t => (key t).2.2.2.2.1),
      sign := fun t => ?_ }
  · have X : HasDerivAt (fun x => r9X a (Q x)) (r9X a (Q t) * (n - w t)) t := by
      have h := ((((PQ t).2.1).const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))).div_const (1 - a)
      refine h.congr_deriv ?_
      unfold r9X r9S; rw [← hn]; ring
    have h := (((X.sub_const 1).div_const 2).exp).const_mul (sqrt ((1 - a) / (a - b)))
    refine h.congr_deriv ?_
    unfold r9r; ring
  · have e : 2 * (a - b) + W t + 2 * (r9X a (Q t) * (n - w t) / 2) = r9Js a b (Q t) + r9D a b (Q t) := by
      simp only [hW, r9W, ← hn]; ring
    rw [e]
    have := (F t).2.2.2.2.2.1
    have := (F t).2.2.2.2.2.2.2.2.2.2.1
    linarith
  · obtain ⟨hle, gl, gr, _⟩ := key t
    rw [← hd]
    exact abs_le.2 ⟨by simp only [hha] at gl; linarith, by simp only [hha] at gr; linarith⟩
  · obtain ⟨_, _, _, gl, gr, _⟩ := key t
    exact abs_le.2 ⟨by simp only [hhb] at gl; linarith, by simp only [hhb] at gr; linarith⟩
  · have I1 : Q t * (2 - u t - w t) ≤ (4:ℝ) ^ n * (1 - u t) := by
      have h4 := rpow_le_rpow (A t).M0.le (A t).M4 n0.le
      have u1 := (A t).u1
      exact (A t).I1.trans (mul_le_mul_of_nonneg_right h4 (by linarith))
    have c := ch t
    have eL : 1 / r6Z a * Q t = Q t / r6Z a := by ring
    simp only [eL] at c
    have s := HS a b (Q t) (P t) (u t) (w t) h h' hb h2 (A t).Q0 (QZ t) (A t).P0 (A t).w0 (A t).wu (A t).u1
      c.1 c.2 (A t).wP I1
    intro S Js
    have e : 2 * (a - b) + W t + 2 * (r9X a (Q t) * (n - w t) / 2) = r9Js a b (Q t) + r9D a b (Q t) := by
      simp only [hW, r9W, ← hn]; ring
    have eJs : Js = r9Js a b (Q t) := rfl
    rw [e, eJs, show r9Js a b (Q t) + r9D a b (Q t) - r9Js a b (Q t) = r9D a b (Q t) by ring]
    exact s
  · have X := (F t).1
    have X1 := (F t).2.1
    have w0 := (A t).w0
    have w1 : w t < 1 := (A t).wu.trans_lt (A t).u1
    have : |n - w t| ≤ 1 := abs_le.2 ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩
    rw [abs_div, abs_mul, abs_of_nonneg X, abs_two]
    have := mul_le_mul X1 this (abs_nonneg _) (by norm_num)
    linarith
end
end Smol1
