import Pos.BothScalar
/-! C8, part a: the parameters (2) and the coefficients (PAPER.md 4366-4415).
Throughout `x = .87 - a`, `d = a - b`, `c = 1/a - a`, `t = 1 - c`, `z = d(1-a²)/a`, `k = 1 - d`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma c8_t {a : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) :
    0.72055 - 2.355 * (0.87 - a) ≤ 1 - (1 / a - a) ∧ 1 - (1 / a - a) ≤ 0.72058 - 2.32 * (0.87 - a) := by
  have a0 : 0 < a := by linarith
  have e : 1 - (1 / a - a) = (a - 1 + a ^ 2) / a := by field_simp; ring
  have p := mul_nonneg (show 0 ≤ 0.87 - a by linarith) (show 0 ≤ a - 0.85 by linarith)
  rw [e, le_div_iff₀ a0, div_le_iff₀ a0]
  constructor <;> nlinarith only [p, ha, ha', sq_nonneg (0.87 - a)]

lemma c8_ez {a b : ℝ} (a0 : 0 < a) :
    (a - b) * (1 - a ^ 2) / a = (a - b) * (1 - (1 - (1 / a - a))) := by
  field_simp; ring

/-- `h = k - z = (1+c)b - an ≥ .0378 - .45x` -/
lemma c8_h {a b : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b) :
    0.0378 - 0.45 * (0.87 - a) ≤ (1 - (a - b)) - (a - b) * (1 - a ^ 2) / a := by
  have a0 : 0 < a := by linarith
  have e : (1 - (a - b)) - (a - b) * (1 - a ^ 2) / a = (b * (a + 1 - a ^ 2) - a ^ 2 * (1 - a)) / a := by
    field_simp; ring
  rw [e, le_div_iff₀ a0]
  have p := mul_le_mul_of_nonneg_right hb (show 0 ≤ a + 1 - a ^ 2 by nlinarith only [ha, ha'])
  obtain ⟨x, hx⟩ : ∃ x, a = 0.87 - x := ⟨0.87 - a, by ring⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.02 := by linarith
  have q := mul_nonneg x0 (show 0 ≤ 0.02 - x by linarith)
  have key : (0.0378 - 0.45 * (0.87 - a)) * a ≤ 0.118 * (a + 1 - a ^ 2) - a ^ 2 * (1 - a) := by
    rw [hx]; ring_nf; nlinarith only [q, sq_nonneg (x - 0.0083), mul_nonneg x0 (sq_nonneg (x - 0.0083)), mul_nonneg x0 q, x0, x1]
  linarith

/-- `λ C₂ ≤ 1.45` -/
lemma c8_lamC {a b : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b) (hbn : b ≤ 1 - a) :
    (1 - 20 * (0.87 - a)) * ((1 - (a - b)) + (a - b) * (1 - a ^ 2) / a) ^ 2
      ≤ 5.8 * ((1 - (a - b)) - (a - b) * (1 - a ^ 2) / a) := by
  have a0 : 0 < a := by linarith
  have T := c8_t ha ha'
  have H := c8_h (b := 0.118) ha ha' le_rfl
  rw [c8_ez a0] at H
  rw [c8_ez a0]
  set t := 1 - (1 / a - a) with ht
  obtain ⟨x, hx⟩ : ∃ x, a = 0.87 - x := ⟨0.87 - a, by ring⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.02 := by linarith
  have ex : 0.87 - a = x := by linarith
  rw [ex] at T H ⊢
  have e1 : (1 - (a - b)) + (a - b) * (1 - t) = (1 - (a - 0.118) * t) + (b - 0.118) * t := by ring
  have e2 : (1 - (a - b)) - (a - b) * (1 - t)
      = ((1 - (a - 0.118)) - (a - 0.118) * (1 - t)) + (b - 0.118) * (2 - t) := by ring
  rw [e1, e2]
  set E := 1 - (a - 0.118) * t with hE
  set β := b - 0.118 with hβ
  have β0 : 0 ≤ β := by linarith
  have β1 : β ≤ 0.032 := by linarith
  have t0 : 0.67 ≤ t := by linarith [T.1]
  have t1 : t ≤ 0.73 := by linarith [T.2]
  have Eu : E ≤ 0.459 + 2.60 * x := by
    have m := mul_le_mul_of_nonneg_left T.1 (show 0 ≤ a - 0.118 by linarith)
    rw [hE]; nlinarith only [m, hx, x0, x1, sq_nonneg x]
  have E0 : 0 ≤ E := by
    have m := mul_le_mul (show a - 0.118 ≤ 0.76 by linarith) t1 (by linarith) (by norm_num)
    rw [hE]; linarith
  have E1 : E ≤ 0.52 := by linarith
  have core : (1 - 20 * x) * (0.459 + 2.60 * x) ^ 2 ≤ 5.8 * (0.0378 - 0.45 * x) := by
    have p := mul_nonneg x0 (show 0 ≤ 0.02 - x by linarith)
    nlinarith only [p, mul_nonneg x0 p, x0, x1, sq_nonneg (x - 0.008)]
  have l0 : 0 ≤ 1 - 20 * x := by linarith
  have l1 : 1 - 20 * x ≤ 1 := by linarith
  have k1 : (1 - 20 * x) * E ^ 2 ≤ 5.8 * ((1 - (a - 0.118)) - (a - 0.118) * (1 - t)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ E0 Eu 2) l0).trans (core.trans (by linarith))
  have k2 : t * (2 * E + β * t) ≤ 5.8 * (2 - t) := by
    have m : β * t ≤ 0.032 * 0.73 := mul_le_mul β1 t1 (by linarith) (by norm_num)
    have n : t * (2 * E + β * t) ≤ 0.73 * (2 * 0.52 + 0.032 * 0.73) :=
      mul_le_mul t1 (by linarith) (add_nonneg (by linarith) (mul_nonneg β0 (by linarith))) (by norm_num)
    linarith
  have k3 : (1 - 20 * x) * (β * (t * (2 * E + β * t))) ≤ β * (5.8 * (2 - t)) :=
    (mul_le_of_le_one_left (mul_nonneg β0 (mul_nonneg (by linarith)
      (add_nonneg (by linarith) (mul_nonneg β0 (by linarith))))) l1).trans (mul_le_mul_of_nonneg_left k2 β0)
  nlinarith only [k1, k3]

/-- `.43 ≤ σ < .50` -/
lemma c8_sig {a b : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b) (hbn : b ≤ 1 - a) :
    let z := (a - b) * (1 - a ^ 2) / a
    let k := 1 - (a - b)
    0 < k + z ∧ 0.43 ≤ z / (k + z) ∧ z / (k + z) < 0.50 := by
  intro z k
  have a0 : 0 < a := by linarith
  have T := c8_t ha ha'
  have H := c8_h ha ha' hb
  have ez : z = (a - b) * (1 - (1 - (1 / a - a))) := c8_ez a0
  have z0 : 0 ≤ z := by
    have : 0 ≤ 1 - a ^ 2 := by nlinarith only [ha, ha']
    have : 0 ≤ a - b := by linarith
    positivity
  have k0 : 0 < k := by simp only [k]; linarith
  have kz : 0 < k + z := by linarith
  have hk : z < k := by
    have : (0:ℝ) < 0.0378 - 0.45 * (0.87 - a) := by linarith
    have := this.trans_le H
    simp only [z, k]; linarith
  refine ⟨kz, ?_, ?_⟩
  · rw [le_div_iff₀ kz, ez]
    simp only [k]
    set t := 1 - (1 / a - a) with ht
    have t1 : t ≤ 0.73 := by linarith [T.2]
    have m := mul_le_mul (show 2 * a - 1 ≤ a - b by linarith)
      (show 1 - 0.57 * (0.72058 - 2.32 * (0.87 - a)) ≤ 1 - 0.57 * t by linarith [T.2])
      (by linarith) (by linarith)
    have n : 0.43 ≤ (2 * a - 1) * (1 - 0.57 * (0.72058 - 2.32 * (0.87 - a))) := by
      have q := mul_nonneg (show 0 ≤ 0.87 - a by linarith) (show 0 ≤ a - 0.85 by linarith)
      nlinarith only [q, ha, ha']
    nlinarith only [m, n]
  · rw [div_lt_iff₀ kz]; linarith

/-- `.70 ≤ Λ ≤ .856` -/
lemma c8_Lam {a b : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b) (hbn : b ≤ 1 - a) :
    let z := (a - b) * (1 - a ^ 2) / a
    let k := 1 - (a - b)
    0.70 ≤ 1 + (a - b) - 2 * (z / (k + z)) ∧ 1 + (a - b) - 2 * (z / (k + z)) ≤ 0.856 := by
  intro z k
  have a0 : 0 < a := by linarith
  have T := c8_t ha ha'
  obtain ⟨kz, _, s1⟩ := c8_sig ha ha' hb hbn
  change 0 < k + z at kz
  change z / (k + z) < 0.50 at s1
  have ez : z = (a - b) * (1 - (1 - (1 / a - a))) := c8_ez a0
  refine ⟨by linarith, ?_⟩
  have key : (a - b + 0.144) * (k + z) ≤ 2 * z := by
    rw [ez]; simp only [k]
    set t := 1 - (1 / a - a) with ht
    set d := a - b with hd
    have t0 : 0.67 ≤ t := by linarith [T.1]
    have t1 : t ≤ 0.73 := by linarith [T.2]
    have d0 : 2 * a - 1 ≤ d := by linarith
    have d1 : d ≤ 0.76 := by linarith
    have d2 : 0.69 ≤ d := by linarith
    -- decreasing in `d`, increasing in `t`
    have m1 : (d + 0.144) * (1 - d * t) - 2 * (1 - t) * d
        ≤ (2 * a - 1 + 0.144) * (1 - (2 * a - 1) * t) - 2 * (1 - t) * (2 * a - 1) := by
      have q : 0 ≤ (d - (2 * a - 1)) * (t * (d + (2 * a - 1) + 0.144) + 2 * (1 - t) - 1) := by
        refine mul_nonneg (by linarith) ?_
        have := mul_le_mul_of_nonneg_left (show (1.5:ℝ) ≤ d + (2 * a - 1) + 0.144 by linarith) (show 0 ≤ t by linarith)
        nlinarith only [this, t0, t1]
      nlinarith only [q]
    have m2 : (2 * a - 1 + 0.144) * (1 - (2 * a - 1) * t) - 2 * (1 - t) * (2 * a - 1)
        ≤ (2 * a - 1 + 0.144) * (1 - (2 * a - 1) * (0.72058 - 2.32 * (0.87 - a)))
          - 2 * (1 - (0.72058 - 2.32 * (0.87 - a))) * (2 * a - 1) := by
      have q : 0 ≤ ((0.72058 - 2.32 * (0.87 - a)) - t) * ((2 * a - 1) * (2 - (2 * a - 1) - 0.144)) :=
        mul_nonneg (by linarith [T.2]) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [q]
    have m3 : (2 * a - 1 + 0.144) * (1 - (2 * a - 1) * (0.72058 - 2.32 * (0.87 - a)))
          - 2 * (1 - (0.72058 - 2.32 * (0.87 - a))) * (2 * a - 1) ≤ 0 := by
      obtain ⟨x, hx⟩ : ∃ x, a = 0.87 - x := ⟨0.87 - a, by ring⟩
      have x0 : 0 ≤ x := by linarith
      have x1 : x ≤ 0.02 := by linarith
      rw [hx]
      have p := mul_nonneg x0 (show 0 ≤ 0.02 - x by linarith)
      nlinarith only [p, x0, x1, mul_nonneg x0 p]
    nlinarith only [m1, m2, m3]
  have : a - b + 0.144 ≤ 2 * (z / (k + z)) := by
    rw [mul_div_assoc', le_div_iff₀ kz]; exact key
  linarith

/-- `.293 - 1.71x ≤ D ≤ .31` -/
lemma c8_D {a b : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b) (hbn : b ≤ 1 - a) :
    let z := (a - b) * (1 - a ^ 2) / a
    let k := 1 - (a - b)
    0.293 - 1.71 * (0.87 - a) ≤ a - b - z / (k + z) ∧ a - b - z / (k + z) ≤ 0.31 := by
  intro z k
  have a0 : 0 < a := by linarith
  have T := c8_t ha ha'
  obtain ⟨kz, _, _⟩ := c8_sig ha ha' hb hbn
  change 0 < k + z at kz
  have ez : z = (a - b) * (1 - (1 - (1 / a - a))) := c8_ez a0
  obtain ⟨x, hx⟩ : ∃ x, a = 0.87 - x := ⟨0.87 - a, by ring⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.02 := by linarith
  have ex : 0.87 - a = x := by linarith
  rw [ex] at T ⊢
  set t := 1 - (1 / a - a) with ht
  have t0 : 0 ≤ t := by linarith [T.1]
  have t1 : t ≤ 0.72058 := by linarith [T.2]
  set d := a - b with hd
  have d0 : 0.74 - 2 * x ≤ d := by linarith
  have d1 : d ≤ 0.752 - x := by linarith
  have ek : k + z = 1 - d * t := by rw [ez]; simp only [k] <;> ring
  have ez' : z = d * (1 - t) := by rw [ez]
  constructor
  · have key : z ≤ (d - (0.293 - 1.71 * x)) * (k + z) := by
      rw [ek, ez']
      set l := 0.293 - 1.71 * x with hl
      have l0 : 0 < l := by linarith
      have g : 0 ≤ (0.72055 - 2.355 * x) * d * (1 + l - d) - l := by
        have e0 : 0 ≤ (0.72055 - 2.355 * x) * (0.74 - 2 * x) * (1 + l - (0.74 - 2 * x)) - l := by
          have p := mul_nonneg x0 x0
          rw [hl]; nlinarith only [p, mul_nonneg p x0, x0]
        have e1 : 0 ≤ (0.72055 - 2.355 * x) * (0.752 - x) * (1 + l - (0.752 - x)) - l := by
          have p := mul_nonneg x0 x0
          rw [hl]
          nlinarith only [p, mul_nonneg p (show 0 ≤ 0.02 - x by linarith), sq_nonneg (x - 0.0038), x0, x1]
        have w : 0 < 0.752 - x - (0.74 - 2 * x) := by linarith
        have tl : 0 ≤ 0.72055 - 2.355 * x := by linarith
        have conc := mul_nonneg tl (mul_nonneg (sub_nonneg.2 d0) (sub_nonneg.2 d1))
        have s := add_nonneg (mul_nonneg e0 (sub_nonneg.2 d1)) (mul_nonneg e1 (sub_nonneg.2 d0))
        have s2 := add_nonneg s (mul_nonneg conc w.le)
        have : 0 ≤ ((0.72055 - 2.355 * x) * d * (1 + l - d) - l) * (0.752 - x - (0.74 - 2 * x)) :=
          s2.trans_eq (by ring)
        exact nonneg_of_mul_nonneg_left this w
      have m : (0.72055 - 2.355 * x) * (d * (1 + l - d)) ≤ t * (d * (1 + l - d)) :=
        mul_le_mul_of_nonneg_right T.1 (mul_nonneg (by linarith) (by linarith))
      nlinarith only [g, m]
    have : z / (k + z) ≤ d - (0.293 - 1.71 * x) := by rw [div_le_iff₀ kz]; exact key
    linarith
  · have key : (d - 0.31) * (k + z) ≤ z := by
      rw [ek, ez']
      have q : d * (1.31 - d) ≤ 0.429025 := by nlinarith only [sq_nonneg (d - 0.655)]
      have m := mul_le_mul t1 q (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      nlinarith only [m]
    have : d - 0.31 ≤ z / (k + z) := by rw [le_div_iff₀ kz]; exact key
    linarith

/-! ## `A` and `H_a` -/
lemma c8_G13 : (0.9396:ℝ) ≤ Gamma (1 + 0.13) := by
  refine Gamma_check 13 100 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

lemma c8_dlog {y : ℝ} (y0 : 0 ≤ y) : -(0.40 * y) ≤ lG (1.13 + y) - lG 1.13 := by
  have h := le_lG_diff (x := 1.13) (d := y) (by norm_num) y0 32 (by push_cast; norm_num)
  refine le_trans ?_ h
  have l : (3.4697:ℝ) ≤ log (1.13 + (32:ℕ) - 1) := by
    have e : (1.13:ℝ) + (32:ℕ) - 1 = 2 ^ 5 * (1 + 0.13 / 32) := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num), log_pow]
    have a := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 0.13/32 by norm_num)
    have := Real.log_two_gt_d9
    norm_num at a ⊢; linarith
  have s : ∑ i ∈ Finset.range 32, y / (1.13 + (i:ℝ)) = y * ∑ i ∈ Finset.range 32, 1 / (1.13 + (i:ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (mul_one_div _ _).symm
  have v : ∑ i ∈ Finset.range 32, 1 / (1.13 + (i:ℝ)) ≤ 3.8697 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have m1 := mul_le_mul_of_nonneg_left l y0
  have m2 := mul_le_mul_of_nonneg_left v y0
  rw [s]
  linarith

/-- `A ≥ 1.080 + .80x` -/
lemma c8_A {a : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) : 1.080 + 0.80 * (0.87 - a) ≤ Aa a := by
  have a0 : 0 < a := by linarith
  obtain ⟨x, hx⟩ : ∃ x, a = 0.87 - x := ⟨0.87 - a, by ring⟩
  have x0 : 0 ≤ x := by linarith
  have ex : 0.87 - a = x := by linarith
  rw [ex]
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have A0 : 0 < Aa a := div_pos G0 a0
  have D := c8_dlog x0
  have e2 : (1.13:ℝ) + x = 2 - a := by rw [hx]; ring
  rw [e2] at D
  have g13 : log 0.9396 ≤ lG 1.13 := by
    have := log_le_log (by norm_num) c8_G13
    rwa [show (1:ℝ) + 0.13 = 1.13 by norm_num] at this
  have c : log 1.080 ≤ log 0.9396 - log 0.87 := by
    rw [← log_div (by norm_num) (by norm_num)]
    exact log_le_log (by norm_num) (by norm_num)
  have u : x / 0.87 ≤ log 0.87 - log a := by
    have h := one_sub_inv_le_log_of_pos (show 0 < 0.87 / a by positivity)
    rw [log_div (by norm_num) a0.ne', inv_div] at h
    refine le_trans (le_of_eq ?_) h
    rw [hx]; ring
  have lA : log (Aa a) = lG (2 - a) - log a := by unfold Aa lG; rw [log_div G0.ne' a0.ne']
  have key : log 1.080 + 0.749 * x ≤ log (Aa a) := by
    rw [lA]
    have : 0.749 * x ≤ x / 0.87 - 0.40 * x := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
    linarith
  have e := exp_le_exp.2 key
  rw [exp_add, exp_log (by norm_num), exp_log A0] at e
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (0.749 * x)) (show (0:ℝ) ≤ 1.080 by norm_num)
  linarith

/-- `H_a(0) ≤ 1.226 + 1.60x` -/
lemma c8_H0 {a : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) : Hs a 0 / a ≤ 1.226 + 1.60 * (0.87 - a) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  refine (Ha0_le a0 a1 (Sl_zeta a0.le a1)).trans ?_
  obtain ⟨x, hx⟩ : ∃ x, a = 0.87 - x := ⟨0.87 - a, by ring⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.02 := by linarith
  rw [div_le_iff₀ a0, hx]
  have p := mul_nonneg x0 (show 0 ≤ 0.02 - x by linarith)
  ring_nf
  nlinarith only [p, x0, x1, mul_nonneg x0 p, mul_nonneg (mul_nonneg x0 x0) p]

lemma c8_Hsig {a y : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (y0 : 0.43 ≤ y) :
    Hs a y / a ≤ 1.146 + 1.60 * (0.87 - a) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have h := Ha_le a0 a1 (y := 0.43) (by norm_num) 6 (fun i => L87.getD i 0)
    (fun i hi => (Jc_table (a := a) (by linarith)).2.2.2.2 hi ha')
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, L87, List.getD_cons_zero, List.getD_cons_succ] at h
  norm_num only at h
  have m := Hs_anti a0 a1 (y := 0.43) (y' := y) (by norm_num) y0
  have := div_le_div_of_nonneg_right m a0.le
  have := c8_H0 ha ha'
  linarith

lemma c8_Hs0 {a y : ℝ} (a0 : 0 < a) (a1 : a < 1) (y0 : -0.5 ≤ y) : 0 ≤ Hs a y / a := by
  refine div_nonneg (tsum_nonneg fun i => ?_) a0.le
  have := i.cast_nonneg (α := ℝ)
  exact div_nonneg (hc_pos a0 a1 _).le (by linarith)

/-- `H_a(γ) ≤ H_a(0)/.914` for `γ ≥ -.086` -/
lemma c8_Hneg {a y : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (y0 : -0.086 ≤ y) :
    Hs a y / a ≤ 1.38 := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have m := Hs_anti a0 a1 (y := -0.086) (y' := y) (by norm_num) y0
  have s0 := Hs_summable a0 a1 (y := 0) (by norm_num)
  have s1 := Hs_summable a0 a1 (y := -0.086) (by norm_num)
  have c : Hs a (-0.086) ≤ Hs a 0 / 0.914 := by
    unfold Hs
    rw [← tsum_div_const]
    refine Summable.tsum_le_tsum (fun i => ?_) s1 (s0.div_const _)
    have i0 := i.cast_nonneg (α := ℝ)
    have h := (hc_pos a0 a1 (i+1)).le
    rw [add_zero, div_div]
    exact div_le_div_of_nonneg_left h (by positivity) (by nlinarith only [i0])
  have := c8_H0 ha ha'
  have h0 : Hs a 0 ≤ 1.258 * a := by
    rw [← div_le_iff₀ a0]; linarith
  rw [div_le_iff₀ a0]
  have : Hs a 0 / 0.914 ≤ 1.258 * a / 0.914 := div_le_div_of_nonneg_right h0 (by norm_num)
  have : 1.258 * a / 0.914 ≤ 1.38 * a := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- `|H'_a(γ)| < .24` for `γ ≥ .34`, as used -/
lemma c8_Hdiff {a y1 y2 : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (l : 0.34 ≤ y1) (u : y1 ≤ y2) :
    Hs a y1 / a ≤ Hs a y2 / a + 0.24 * (y2 - y1) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have s1 := (Hs_summable a0 a1 (y := y1) (by linarith)).hasSum
  have s2 := (Hs_summable a0 a1 (y := y2) (by linarith)).hasSum
  have D := (s1.sub s2).div_const a
  have J1 : Jc a 1 ≤ 0.21375 := by
    rw [Jc_succ a a0.ne' 0]
    simp only [Finset.prod_range_zero, CharP.cast_eq_zero, zero_add, div_one, mul_one]
    have := mul_le_mul (show 1 - a ≤ 0.15 by linarith) (show 1 + a / 2 ≤ 1.435 by linarith)
      (by linarith) (by norm_num)
    have q := mul_nonneg (show 0 ≤ a - 0.85 by linarith) (show 0 ≤ 0.87 - a by linarith)
    nlinarith only [q, ha, ha']
  have Jle : ∀ n : ℕ, Jc a (n + 1) ≤ 0.21375 := by
    intro n
    induction n with
    | zero => exact J1
    | succ n ih => exact (Jc_succ_le a0 a1 (n + 1)).trans ih
  have T : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 1.84) - 1 / ((n:ℝ) + 1 + 1.84)) (1 / 1.84) := by
    have h := tel_hasSum (a := 1.84) (by norm_num)
    refine h.congr_fun fun k => ?_
    have k0 := k.cast_nonneg (α := ℝ)
    have p : (k:ℝ) + 1.84 ≠ 0 := by positivity
    have q : (k:ℝ) + 1.84 + 1 ≠ 0 := by positivity
    rw [show (k:ℝ) + 1 + 1.84 = k + 1.84 + 1 by ring, div_sub_div _ _ p q]
  have U : HasSum (fun n : ℕ => (0.21375 * (y2 - y1)) *
      (if n = 0 then 1 / 1.34 ^ 2 else 1 / (((n - 1 : ℕ) : ℝ) + 1.84) - 1 / (((n - 1 : ℕ) : ℝ) + 1 + 1.84)))
      ((0.21375 * (y2 - y1)) * (1 / 1.34 ^ 2 + 1 / 1.84)) := by
    refine HasSum.mul_left _ ?_
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.sum_range_one, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      add_tsub_cancel_right, add_sub_cancel_left]
    exact T
  have le : (∑' i : ℕ, hc a (i + 1) / (i + 1 + y1) - ∑' i : ℕ, hc a (i + 1) / (i + 1 + y2)) / a
      ≤ (0.21375 * (y2 - y1)) * (1 / 1.34 ^ 2 + 1 / 1.84) := by
    refine hasSum_le (fun n => ?_) D U
    have n0 := n.cast_nonneg (α := ℝ)
    have p1 : (0:ℝ) < n + 1 + y1 := by linarith
    have p2 : (0:ℝ) < n + 1 + y2 := by linarith
    have e : (hc a (n + 1) / (n + 1 + y1) - hc a (n + 1) / (n + 1 + y2)) / a
        = Jc a (n + 1) * (y2 - y1) * (1 / ((n + 1 + y1) * (n + 1 + y2))) := by
      unfold Jc; field_simp; ring
    rw [e, mul_assoc, mul_assoc (0.21375:ℝ)]
    refine mul_le_mul (Jle n) (mul_le_mul_of_nonneg_left ?_ (by linarith)) (mul_nonneg (by linarith)
      (by positivity)) (by norm_num)
    have big : ((n:ℝ) + 1.34) ^ 2 ≤ (n + 1 + y1) * (n + 1 + y2) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) p1.le
    refine (one_div_le_one_div_of_le (by positivity) big).trans ?_
    split_ifs with h
    · subst h; norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have m0 := m.cast_nonneg (α := ℝ)
      have q1 : (m:ℝ) + 1.84 ≠ 0 := by positivity
      have q2 : (m:ℝ) + 1 + 1.84 ≠ 0 := by positivity
      rw [Nat.succ_eq_add_one, add_tsub_cancel_right, div_sub_div _ _ q1 q2, Nat.cast_add, Nat.cast_one,
        show (1:ℝ) * (m + 1 + 1.84) - (m + 1.84) * 1 = 1 by ring]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith only [m0]
  have k : (0.21375:ℝ) * (1 / 1.34 ^ 2 + 1 / 1.84) ≤ 0.24 := by norm_num
  have := mul_le_mul_of_nonneg_right k (show 0 ≤ y2 - y1 by linarith)
  have e : (∑' i : ℕ, hc a (i + 1) / (i + 1 + y1) - ∑' i : ℕ, hc a (i + 1) / (i + 1 + y2)) / a
      = Hs a y1 / a - Hs a y2 / a := by unfold Hs; rw [sub_div]
  rw [e] at le
  nlinarith only [le, this]

/-! ## `η` -/
/-- `η ≥ (1+.36b)(1 - b² - b(.40 + .97H + 1.40(H-.54)₊))` for any upper bound `H` of `(-2γ_b)₊` -/
lemma c8_eta_ge {b y H : ℝ} (hb : 0.118 ≤ b) (b1 : b ≤ 0.15) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (hH : max (-2 * y) 0 ≤ H) (H1 : H ≤ 0.86) :
    (1 + 0.36 * b) * (1 - b ^ 2 - b * (0.40 + 0.97 * H + 1.40 * max (H - 0.54) 0)) ≤ etaB b y ∧
    0.74 ≤ (1 + 0.36 * b) * (1 - b ^ 2 - b * (0.40 + 0.97 * H + 1.40 * max (H - 0.54) 0)) := by
  have b0 : 0 < b := by linarith
  set h := max (-2 * y) 0 with hh
  have h0 : 0 ≤ h := le_max_right _ _
  have H0 : 0 ≤ H := h0.trans hH
  set F := 0.40 + 0.97 * H + 1.40 * max (H - 0.54) 0 with hF
  set F' := 0.40 + 0.97 * h + 1.40 * max (h - 0.54) 0 with hF'
  have FF : F' ≤ F := by
    have : max (h - 0.54) 0 ≤ max (H - 0.54) 0 := max_le_max (by linarith) le_rfl
    rw [hF, hF']; linarith
  have F0 : 0.40 ≤ F := by
    have := le_max_right (H - 0.54) 0
    rw [hF]; linarith
  have F1 : F ≤ 1.6822 := by
    have : max (H - 0.54) 0 ≤ 0.32 := max_le (by linarith) (by norm_num)
    rw [hF]; linarith
  have lb : 1 - 0.15 ^ 2 - 0.15 * F ≤ 1 - b ^ 2 - b * F := by
    have m := mul_le_mul_of_nonneg_right b1 (show 0 ≤ F by linarith)
    have s := pow_le_pow_left₀ b0.le b1 2
    linarith
  have key : 0.74 ≤ (1 + 0.36 * b) * (1 - b ^ 2 - b * F) := by
    have v : 0.72517 ≤ 1 - b ^ 2 - b * F := by
      refine le_trans ?_ lb
      nlinarith only [F1]
    have := mul_le_mul (show 1.042 ≤ 1 + 0.36 * b by linarith) v (by norm_num) (by linarith)
    linarith
  refine ⟨?_, key⟩
  have pos : 0 ≤ 1 - b ^ 2 - b * F := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + 0.36 * b by linarith) (not_le.1 c).le
    linarith
  have le : 1 - b ^ 2 - b * F ≤ 1 - b ^ 2 - b * F' := by
    have := mul_le_mul_of_nonneg_left FF b0.le
    linarith
  have G := Gb36 b0 b1
  have e := etaB_ge (G := 1 + 0.36 * b) b0 (by linarith) yl yu (by linarith) G (pos.trans le)
  rw [← hh, ← hF'] at e
  exact (mul_le_mul_of_nonneg_left le (by linarith)).trans e

end
end Smol1
