import Pos.R2
import Pos.R3
/-! R4: `0.45 ≤ a ≤ 0.55`, `0.10 ≤ a - b ≤ 0.20` (PAPER.md 1209-1395). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r4_amgm {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (pq : p + q = 1) (x0 : 0 < x) (y0 : 0 < y) {c : ℝ} (c0 : 0 < c)
    (h : log c < p * log (x / p) + q * log (y / q)) : c < x + y := by
  have hx : 0 < x / p := div_pos x0 hp
  have hy : 0 < y / q := div_pos y0 hq
  have m := geom_mean_le_arith_mean2_weighted hp.le hq.le hx.le hy.le pq
  rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne'] at m
  refine lt_of_lt_of_le ?_ m
  rw [rpow_def_of_pos hx, rpow_def_of_pos hy, ← exp_add, ← log_lt_iff_lt_exp c0]
  linarith only [h]

lemma r4_logs : log (1.5:ℝ) ≤ 0.4055 ∧ log (1.734375:ℝ) ≤ 0.5507 ∧ (1.0945:ℝ) ≤ log 2.992 ∧
    (1.413:ℝ) ≤ log 4.11 ∧ (2.077:ℝ) ≤ log 7.99 ∧ (-5.115:ℝ) ≤ log 0.00605 ∧ -0.3778 ≤ log (0.686:ℝ) ∧
    -0.5467 ≤ log (0.58:ℝ) ∧ log (0.283:ℝ) ≤ -1.262 := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have up : ∀ y c : ℝ, 0 < y → 0 ≤ c → y ≤ ∑ i ∈ Finset.range 6, c ^ i / i.factorial → log y ≤ c :=
    fun y c h1 h2 h3 => r3_logle h1 h2 h3
  have lo : ∀ x : ℝ, 0 ≤ x → 2 * x / (x + 2) ≤ log (1 + x) := fun x hx => le_log_one_add_of_nonneg hx
  have dbl : ∀ k x z : ℝ, 0 < k → 0 ≤ x → k * (1 + x) = z → log k + 2 * x / (x + 2) ≤ log z := by
    intro k x z k0 x0 e
    rw [← e, log_mul k0.ne' (by linarith : (1:ℝ) + x ≠ 0)]
    linarith only [lo x x0]
  have p2 : ∀ n : ℕ, log ((2:ℝ) ^ n) = n * log 2 := fun n => log_pow _ _
  refine ⟨up _ _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    up _ _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : log (2.992:ℝ) = log 2 + 2 * log (sqrt 1.496) := by
      rw [log_sqrt (by norm_num), show (2.992:ℝ) = 2 * 1.496 by norm_num, log_mul (by norm_num) (by norm_num)]; ring
    have s : (1.2231:ℝ) ≤ sqrt 1.496 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    have := log_le_log (by norm_num) s
    have k := lo 0.2231 (by norm_num)
    rw [show (1:ℝ) + 0.2231 = 1.2231 by norm_num] at k
    have n : (0.2007:ℝ) ≤ 2 * 0.2231 / (0.2231 + 2) := by norm_num
    linarith only [e, this, k, n, l2]
  · have k := dbl (2 ^ 2) 0.0275 4.11 (by norm_num) (by norm_num) (by norm_num)
    rw [p2] at k
    have n : (0.027:ℝ) ≤ 2 * 0.0275 / (0.0275 + 2) := by norm_num
    push_cast at k; linarith only [k, n, l2]
  · have k := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.99875 by norm_num)
    have e : log (7.99:ℝ) = 3 * log 2 + log 0.99875 := by
      rw [show (7.99:ℝ) = 2 ^ 3 * 0.99875 by norm_num, log_mul (by norm_num) (by norm_num), p2]; norm_num
    have n : (-0.0013:ℝ) ≤ 1 - 0.99875⁻¹ := by norm_num
    linarith only [e, k, n, l2]
  · have e : log (0.00605:ℝ) = log 1.5488 - 8 * log 2 := by
      rw [show (0.00605:ℝ) = 1.5488 / 2 ^ 8 by norm_num, log_div (by norm_num) (by norm_num), p2]; norm_num
    have k := lo 0.5488 (by norm_num)
    rw [show (1:ℝ) + 0.5488 = 1.5488 by norm_num] at k
    have n : (0.4306:ℝ) ≤ 2 * 0.5488 / (0.5488 + 2) := by norm_num
    linarith only [e, k, n, l2']
  · have e : log (0.686:ℝ) = log 1.372 - log 2 := by
      rw [show (0.686:ℝ) = 1.372 / 2 by norm_num, log_div (by norm_num) (by norm_num)]
    have k := lo 0.372 (by norm_num)
    rw [show (1:ℝ) + 0.372 = 1.372 by norm_num] at k
    have n : (0.3136:ℝ) ≤ 2 * 0.372 / (0.372 + 2) := by norm_num
    have s : (1.1713:ℝ) ≤ sqrt 1.372 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    have := log_le_log (by norm_num) s
    rw [log_sqrt (by norm_num)] at this
    have k' := lo 0.1713 (by norm_num)
    rw [show (1:ℝ) + 0.1713 = 1.1713 by norm_num] at k'
    have n' : (0.15777:ℝ) ≤ 2 * 0.1713 / (0.1713 + 2) := by norm_num
    linarith only [e, this, k', n', l2']
  · have e : log (0.58:ℝ) = log 1.16 - log 2 := by
      rw [show (0.58:ℝ) = 1.16 / 2 by norm_num, log_div (by norm_num) (by norm_num)]
    have k := lo 0.16 (by norm_num)
    rw [show (1:ℝ) + 0.16 = 1.16 by norm_num] at k
    have n : (0.148:ℝ) ≤ 2 * 0.16 / (0.16 + 2) := by norm_num
    linarith only [e, k, n, l2']
  · have e : log (0.283:ℝ) = log 1.132 - 2 * log 2 := by
      rw [show (0.283:ℝ) = 1.132 / 2 ^ 2 by norm_num, log_div (by norm_num) (by norm_num), p2]; norm_num
    have k := up 1.132 0.1241 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [e, k, l2]

/-- the two lines of (8) -/
lemma r4_line1 {t d S D Y R ρ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ed : d = 0.1 * (1 + t)) (er : ρ = 0.1 + 0.3 * t)
    (S0 : 0 < S) (S1 : S < 0.49) (D0 : 0.26037 ≤ D) (Yb : Y ≤ 0.276 - 0.083 * t) (R0 : 0 ≤ R)
    (R1 : S ≤ 0.16 → 0.65 * ρ * (d - S) ^ 2 / S ≤ R) :
    Y < (0.686 - 0.106 * t) * ((2 * S) ^ (d / 0.45) / (1 + d / 0.45)) + D * (1 - 1.1 * ρ) * S + R := by
  have d0 : 0.1 ≤ d := by linarith only [ed, t0]
  have d1 : d ≤ 0.2 := by linarith only [ed, t1]
  have r0 : 0.1 ≤ ρ := by linarith only [er, t0]
  have r1 : ρ ≤ 0.4 := by linarith only [er, t1]
  have L0 : 0 < 0.686 - 0.106 * t := by linarith only [t1]
  obtain ⟨lam, hl⟩ : ∃ x, x = d / 0.45 := ⟨_, rfl⟩
  rw [← hl]
  have l0 : 0 < lam := by rw [hl]; exact div_pos (by linarith only [d0]) (by norm_num)
  have l1 : lam ≤ 4/9 := by rw [hl, div_le_iff₀ (by norm_num)]; linarith only [d1]
  have p0 : 0 < 1 + lam := by linarith only [l0]
  have DS : 0.26037 * (1 - 1.1 * ρ) * S ≤ D * (1 - 1.1 * ρ) * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D0 (by linarith only [r1])) S0.le
  rcases le_or_gt S 0.16 with h | h
  swap
  · have W : 0.416 ≤ (2 * S) ^ lam / (1 + lam) := by
      have a1 : (0.32:ℝ) ^ ((4:ℝ)/9) ≤ (2 * S) ^ lam :=
        (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) l1).trans
          (rpow_le_rpow (by norm_num) (by linarith only [h]) l0.le)
      have a2 : (0.6025:ℝ) ≤ 0.32 ^ ((4:ℝ)/9) := by
        refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
        rw [← rpow_natCast (_ ^ _) 9, ← rpow_mul (by norm_num),
          show (4:ℝ)/9 * ((9:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      rw [le_div_iff₀ p0]; linarith only [a1, a2, l1]
    have m1 := mul_le_mul_of_nonneg_left W L0.le
    have m2 : 0.26037 * (1 - 1.1 * ρ) * 0.16 ≤ 0.26037 * (1 - 1.1 * ρ) * S :=
      mul_le_mul_of_nonneg_left h.le (mul_nonneg (by norm_num) (by linarith only [r1]))
    linarith only [m1, m2, DS, R0, Yb, er, t0, t1]
  · have R2 := R1 h
    obtain ⟨Y3, hY3⟩ : ∃ x, x = 0.283 - 0.036 * t := ⟨_, rfl⟩
    have Y30 : 0 < Y3 := by linarith only [hY3, t1]
    have dS : 0 < d ^ 2 / S := div_pos (pow_pos (by linarith only [d0]) 2) S0
    have low : 0.55 * ρ * d ^ 2 / S - 0.67 * ρ * d ≤ R + 0.26037 * (1 - 1.1 * ρ) * S := by
      have am : 0.63 * ρ * d ≤ 0.1 * ρ * d ^ 2 / S + (0.26 + 0.364 * ρ) * S := by
        rw [← sub_nonneg]
        have e : 0.1 * ρ * d ^ 2 / S + (0.26 + 0.364 * ρ) * S - 0.63 * ρ * d
            = (0.1 * ρ * d ^ 2 + (0.26 + 0.364 * ρ) * S ^ 2 - 0.63 * ρ * d * S) / S := by field_simp
        rw [e]
        refine div_nonneg ?_ S0.le
        have k : 0.63 ^ 2 * ρ ≤ 4 * 0.1 * (0.26 + 0.364 * ρ) := by
          norm_num; linarith only [r1]
        have q := sq_nonneg (0.2 * d - 0.63 * S)
        have k2 := mul_le_mul_of_nonneg_right k (sq_nonneg S)
        have i : 0.4 * (0.1 * ρ * d ^ 2 + (0.26 + 0.364 * ρ) * S ^ 2 - 0.63 * ρ * d * S)
            = ρ * (0.2 * d - 0.63 * S) ^ 2 + (4 * 0.1 * (0.26 + 0.364 * ρ) * S ^ 2 - 0.63 ^ 2 * ρ * S ^ 2) := by ring
        have := mul_nonneg (show 0 ≤ ρ by linarith only [r0]) q
        linarith only [i, this, k2]
      have e1 : 0.65 * ρ * (d - S) ^ 2 / S = 0.65 * ρ * d ^ 2 / S - 1.3 * ρ * d + 0.65 * ρ * S := by field_simp; ring
      have e2 : 0.65 * ρ * d ^ 2 / S = 0.55 * ρ * d ^ 2 / S + 0.1 * ρ * d ^ 2 / S := by ring
      have r2 : 0 ≤ ρ * S := mul_nonneg (by linarith only [r0]) S0.le
      have e3 : 0.65 * ρ * S + 0.26037 * (1 - 1.1 * ρ) * S - (0.26 + 0.364 * ρ) * S
          = 0.00037 * S - 0.000407 * (ρ * S) := by ring
      have r3 : ρ * S ≤ 0.4 * S := mul_le_mul_of_nonneg_right r1 S0.le
      linarith only [am, e1, e2, e3, r3, R2, S0]
    have Yc : Y + 0.67 * ρ * d ≤ Y3 := by
      rw [er, ed, hY3]
      have := mul_nonneg t0 (sub_nonneg.2 t1)
      nlinarith only [this, Yb, t0]
    have x0 : 0 < (0.686 - 0.106 * t) * ((2 * S) ^ lam / (1 + lam)) :=
      mul_pos L0 (div_pos (rpow_pos_of_pos (by linarith only [S0]) _) p0)
    have y0 : 0 < 0.55 * ρ * d ^ 2 / S :=
      div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [r0])) (pow_pos (by linarith only [d0]) 2)) S0
    have main : Y3 < (0.686 - 0.106 * t) * ((2 * S) ^ lam / (1 + lam)) + 0.55 * ρ * d ^ 2 / S := by
      refine r4_amgm (p := 1 / (1 + lam)) (q := lam / (1 + lam)) (one_div_pos.2 p0) (div_pos l0 p0)
        (by field_simp) x0 y0 Y30 ?_
      have e1 : (0.686 - 0.106 * t) * ((2 * S) ^ lam / (1 + lam)) / (1 / (1 + lam))
          = (0.686 - 0.106 * t) * (2 * S) ^ lam := by field_simp
      have e2 : 0.55 * ρ * d ^ 2 / S / (lam / (1 + lam)) = 0.2475 * ρ * d * (1 + lam) / S := by
        have := l0.ne'
        have hd : d = 0.45 * lam := by rw [hl]; ring
        rw [hd]; field_simp; ring
      have q1 : 0 < 0.2475 * ρ * d * (1 + lam) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [r0])) (by linarith only [d0])) p0
      rw [e1, e2, log_mul L0.ne' (rpow_pos_of_pos (by linarith only [S0]) _).ne', log_rpow (by linarith only [S0]),
        log_div q1.ne' S0.ne', log_mul two_ne_zero S0.ne']
      have e3 : log (0.495 * ρ * d * (1 + lam)) = log 2 + log (0.2475 * ρ * d * (1 + lam)) := by
        rw [← log_mul two_ne_zero q1.ne']; congr 1; ring
      have e4 : 0.495 * ρ * d * (1 + lam) = 0.00605 * ((1 + 3 * t) * ((1 + t) * (1 + 2 * t / 11))) := by
        rw [hl, er, ed]; ring
      have nine : (0.45 + d) * log Y3 < 0.45 * log (0.686 - 0.106 * t) + d * log (0.495 * ρ * d * (1 + lam)) := by
        obtain ⟨-, -, -, -, -, g6, g7, g8, g9⟩ := r4_logs
        have c1 : (1 - t) * log 0.686 + t * log 0.58 ≤ log (0.686 - 0.106 * t) := by
          have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (0.686:ℝ) ∈ Ioi 0 by norm_num)
            (show (0.58:ℝ) ∈ Ioi 0 by norm_num) (show 0 ≤ 1 - t by linarith only [t1]) t0 (by ring)
          simp only [smul_eq_mul] at h
          rwa [show (1 - t) * 0.686 + t * 0.58 = 0.686 - 0.106 * t by ring] at h
        have c3 : log Y3 ≤ -1.262 - 0.1272 * t := by
          have h := log_le_sub_one_of_pos (show 0 < Y3 / 0.283 from div_pos Y30 (by norm_num))
          rw [log_div Y30.ne' (by norm_num)] at h
          have e : Y3 / 0.283 - 1 ≤ -(0.1272 * t) := by
            rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num), hY3]; ring_nf; linarith only [t0]
          linarith only [h, e, g9]
        have l3 : 3 * t / (1 + 1.5 * t) ≤ log (1 + 3 * t) := by
          refine le_trans (le_of_eq ?_) (le_log_one_add_of_nonneg (show 0 ≤ 3 * t by linarith only [t0]))
          have : 0 < 1 + 1.5 * t := by linarith only [t0]
          have : 0 < 3 * t + 2 := by linarith only [t0]
          field_simp; ring
        have l1' : t / (1 + 0.5 * t) ≤ log (1 + t) := by
          refine le_trans (le_of_eq ?_) (le_log_one_add_of_nonneg t0)
          have : 0 < 1 + 0.5 * t := by linarith only [t0]
          have : 0 < t + 2 := by linarith only [t0]
          field_simp; ring
        have l2 : 4 * t / (2 * t + 22) ≤ log (1 + 2 * t / 11) := by
          refine le_trans (le_of_eq ?_) (le_log_one_add_of_nonneg (show 0 ≤ 2 * t / 11 by linarith only [t0]))
          have : 0 < 2 * t + 22 := by linarith only [t0]
          have : 0 < 2 * t / 11 + 2 := by linarith only [t0]
          field_simp; ring
        have s1 : 3.7 * t ≤ (1 + t) * (3 * t / (1 + 1.5 * t) + t / (1 + 0.5 * t)) := by
          have a1 : 0 < 1 + 1.5 * t := by linarith only [t0]
          have a2 : 0 < 1 + 0.5 * t := by linarith only [t0]
          have e : (1 + t) * (3 * t / (1 + 1.5 * t) + t / (1 + 0.5 * t))
              = t * (1 + t) * (3 * (1 + 0.5 * t) + (1 + 1.5 * t)) / ((1 + 1.5 * t) * (1 + 0.5 * t)) := by
            field_simp
          rw [e, le_div_iff₀ (mul_pos a1 a2)]
          have : 0 ≤ 0.3 - 0.4 * t + 0.225 * t ^ 2 := by nlinarith only [sq_nonneg (t - 0.9), t1]
          nlinarith only [mul_nonneg t0 this]
        have s2 : t / 6 ≤ (1 + t) * (4 * t / (2 * t + 22)) := by
          have : 0 < 2 * t + 22 := by linarith only [t0]
          rw [mul_div_assoc', le_div_iff₀ this]
          nlinarith only [t0, mul_nonneg t0 t0]
        have c2 : 0.1 * (1 + t) * (-5.115) + 0.3866 * t ≤ d * log (0.495 * ρ * d * (1 + lam)) := by
          have p1 : (0:ℝ) < 1 + 3 * t := by linarith only [t0]
          have p2 : (0:ℝ) < 1 + t := by linarith only [t0]
          have p3 : (0:ℝ) < 1 + 2 * t / 11 := by linarith only [t0]
          rw [e4, log_mul (by norm_num) (mul_pos p1 (mul_pos p2 p3)).ne', log_mul p1.ne' (mul_pos p2 p3).ne',
            log_mul p2.ne' p3.ne', ed]
          have m1 := mul_le_mul_of_nonneg_left (add_le_add l3 l1') p2.le
          have m2 := mul_le_mul_of_nonneg_left l2 p2.le
          have m3 := mul_le_mul_of_nonneg_left g6 p2.le
          linarith only [m1, m2, m3, s1, s2, t0]
        have c1' : -0.17001 - 0.07601 * t ≤ 0.45 * log (0.686 - 0.106 * t) := by
          have m1 := mul_le_mul_of_nonneg_left g7 (show 0 ≤ 1 - t by linarith only [t1])
          have m2 := mul_le_mul_of_nonneg_left g8 t0
          linarith only [c1, m1, m2, t0]
        have c3' : (0.45 + d) * log Y3 ≤ -(0.694 + 0.196 * t) := by
          have := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 0.45 + d by linarith only [d0])
          rw [ed] at this ⊢
          nlinarith only [this, mul_nonneg t0 t0, t0]
        linarith only [c1', c2, c3', t0, t1]
      have hd : d = 0.45 * lam := by rw [hl]; ring
      rw [e3] at nine
      have e5 : 1 / (1 + lam) * (log (0.686 - 0.106 * t) + lam * (log 2 + log S))
          + lam / (1 + lam) * (log (0.2475 * ρ * d * (1 + lam)) - log S)
          = (0.45 * log (0.686 - 0.106 * t) + d * (log 2 + log (0.2475 * ρ * d * (1 + lam)))) / (0.45 + d) := by
        obtain ⟨X, hX⟩ : ∃ X, X = log (0.2475 * ρ * d * (1 + lam)) := ⟨_, rfl⟩
        rw [← hX]
        have a1 := p0.ne'
        have a2 : 0.45 + d ≠ 0 := by linarith only [d0]
        rw [hd] at a2 ⊢; field_simp; ring
      rw [e5, lt_div_iff₀ (by linarith only [d0]), mul_comm]
      exact nine
    linarith only [main, low, Yc, DS]

lemma r4_line2 {t d S B C D ρ c p Y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ed : d = 0.1 * (1 + t)) (er : ρ = 0.1 + 0.3 * t)
    (S0 : 0 < S) (S1 : S < 0.49) (eB : B = 0.56 + 0.175 * t) (ec : c = (0.31 - 0.09 * t) * (1 - 1.1 * ρ))
    (ep : p = 1 + d / 0.45) (hD : D = 0.26037 ∨ D = 0.60753) (eY : Y = 0.789 * (0.522 + 0.032 * t) - 0.45 * ρ - D * (0.45 - d)) :
    p * Y + D + ρ < (B + c * S) * (0.775 / S) ^ (d / 0.55) + D * (2 * ρ + p * (1 - 1.1 * ρ)) * S ∧
    0 < (B + c * S) * (0.775 / S) ^ (d / 0.55) - ρ - D * (1 - 2 * ρ * S) := by
  obtain ⟨z, hz⟩ : ∃ z, z = d / 0.55 := ⟨_, rfl⟩
  rw [← hz]
  have z0 : 0 < z := by rw [hz, ed]; exact div_pos (by linarith only [t0]) (by norm_num)
  have ez : z = (1 + t) / 5.5 := by rw [hz, ed]; ring
  have r0 : 0.1 ≤ ρ := by linarith only [er, t0]
  have r1 : ρ ≤ 0.4 := by linarith only [er, t1]
  have B0 : 0 < B := by linarith only [eB, t0]
  have c0 : 0 ≤ c := by rw [ec]; exact mul_nonneg (by linarith only [t1]) (by linarith only [r1])
  have q0 : 0 < 0.775 / S := div_pos (by norm_num) S0
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = (0.775 / S) ^ z := ⟨_, rfl⟩
  rw [← hχ]
  have q1 : 1 ≤ 0.775 / S := by rw [le_div_iff₀ S0]; linarith only [S1]
  have χ1 : 1 ≤ χ := by rw [hχ]; exact one_le_rpow q1 z0.le
  have expb : ∀ x0 : ℝ, exp x0 * (1 - x0 + z * log (0.775 / S)) ≤ χ := fun x0 => by
    have h := add_one_le_exp (z * log (0.775 / S) - x0)
    have m := mul_le_mul_of_nonneg_left h (exp_pos x0).le
    rw [← exp_add, add_sub_cancel] at m
    rw [hχ, rpow_def_of_pos q0, mul_comm (log _)]
    refine le_trans (le_of_eq (by ring)) m
  have tang : ∀ α k : ℝ, 0 < α → 0 < k → α * log (0.775 * k / α) + α - k * S ≤ α * log (0.775 / S) := fun α k a0 k0 => by
    have h := log_le_sub_one_of_pos (show 0 < k * S / α from div_pos (mul_pos k0 S0) a0)
    have e : log (0.775 / S) = log (0.775 * k / α) - log (k * S / α) := by
      rw [← log_div (div_pos (mul_pos (by norm_num) k0) a0).ne' (div_pos (mul_pos k0 S0) a0).ne']
      congr 1; have := S0.ne'; have := a0.ne'; have := k0.ne'; field_simp
    have m := mul_le_mul_of_nonneg_left h a0.le
    have e2 : α * (k * S / α - 1) = k * S - α := by field_simp
    rw [e]; linarith only [m, e2]
  obtain ⟨g1, g2, g3, g4, g5, -, -, -, -⟩ := r4_logs
  have BZ : ∀ C : ℝ, 0 < C → log (0.775 * C / (B * z)) = log (4.2625 * C / 0.56) - log ((1 + 0.3125 * t) * (1 + t)) := by
    intro C C0
    have a1 : (0:ℝ) < 1 + 0.3125 * t := by linarith only [t0]
    have a2 : (0:ℝ) < 1 + t := by linarith only [t0]
    have e : 0.775 * C / (B * z) = 4.2625 * C / 0.56 / ((1 + 0.3125 * t) * (1 + t)) := by
      have := a1.ne'; have := a2.ne'
      rw [eB, ez, show 0.56 + 0.175 * t = 0.56 * (1 + 0.3125 * t) by ring]; field_simp; ring
    rw [e, log_div (by positivity) (mul_pos a1 a2).ne']
  have lt' : log ((1 + 0.3125 * t) * (1 + t)) ≤ 0.0823 + 0.93694 * t := by
    have a1 : (0:ℝ) < 1 + 0.3125 * t := by linarith only [t0]
    have a2 : (0:ℝ) < 1 + t := by linarith only [t0]
    have h1 := log_le_sub_one_of_pos (show 0 < (1 + 0.3125 * t) / 1.15625 from div_pos a1 (by norm_num))
    have h2 := log_le_sub_one_of_pos (show 0 < (1 + t) / 1.5 from div_pos a2 (by norm_num))
    rw [log_div a1.ne' (by norm_num)] at h1
    rw [log_div a2.ne' (by norm_num)] at h2
    have e : log (1.734375:ℝ) = log 1.15625 + log 1.5 := by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    rw [log_mul a1.ne' a2.ne']
    have n : (1 + 0.3125 * t) / 1.15625 - 1 + ((1 + t) / 1.5 - 1) ≤ -0.4684 + 0.93694 * t := by
      ring_nf; linarith only [t0]
    linarith only [h1, h2, e, g2, n]
  have Bz0 : 0 < B * z := mul_pos B0 z0
  have Sχ : S ≤ S * χ := le_mul_of_one_le_right S0.le χ1
  have cSχ := mul_le_mul_of_nonneg_left Sχ c0
  have eexp : (B + c * S) * χ = B * χ + c * (S * χ) := by ring
  refine ⟨?_, ?_⟩
  · rcases hD with e | e
    · have C : 0.54 ≤ c + D * (2 * ρ + p * (1 - 1.1 * ρ)) := by
        rw [ec, e, ep, er, ed]
        ring_nf; norm_num
        have h2 : t ^ 2 ≤ t := by nlinarith only [t0, t1]
        have h3 : t ^ 3 ≤ t := (pow_le_pow_of_le_one t0 t1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one t)
        linarith only [h2, h3, t0, sq_nonneg t, pow_nonneg t0 3, sq_nonneg (t - 1)]
      have CS := mul_le_mul_of_nonneg_right C S0.le
      have T := tang (B * z) 0.54 Bz0 (by norm_num)
      have l : 1.3307 - 0.93694 * t ≤ log (0.775 * 0.54 / (B * z)) := by
        rw [BZ 0.54 (by norm_num), show (4.2625:ℝ) * 0.54 / 0.56 = 2.30175 / 0.56 by norm_num]
        have : log (4.11:ℝ) ≤ log (2.30175 / 0.56) := log_le_log (by norm_num) (by norm_num)
        linarith only [this, g4, lt']
      have e0 := expb 0
      rw [exp_zero, one_mul, sub_zero] at e0
      have m0 := mul_le_mul_of_nonneg_left e0 B0.le
      have m1 := mul_le_mul_of_nonneg_left l Bz0.le
      have num : p * Y + D + ρ < B + B * z * (1.3307 - 0.93694 * t) + B * z := by
        rw [eY, e, ep, eB, ez, er, ed]
        ring_nf; norm_num
        have h2 : t ^ 2 ≤ t := by nlinarith only [t0, t1]
        have h3 : t ^ 3 ≤ t := (pow_le_pow_of_le_one t0 t1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one t)
        linarith only [h2, h3, t0, sq_nonneg t, pow_nonneg t0 3, sq_nonneg (t - 1)]
      linarith only [num, m0, m1, T, CS, cSχ, eexp]
    · have C : 1.05 ≤ c + D * (2 * ρ + p * (1 - 1.1 * ρ)) := by
        rw [ec, e, ep, er, ed]
        ring_nf; norm_num
        have h2 : t ^ 2 ≤ t := by nlinarith only [t0, t1]
        have h3 : t ^ 3 ≤ t := (pow_le_pow_of_le_one t0 t1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one t)
        linarith only [h2, h3, t0, sq_nonneg t, pow_nonneg t0 3, sq_nonneg (t - 1)]
      have CS := mul_le_mul_of_nonneg_right C S0.le
      have E : (1.3498:ℝ) ≤ exp 0.3 := by
        refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
        norm_num [Finset.sum_range_succ, Nat.factorial]
      obtain ⟨E3, hE⟩ : ∃ x, x = exp (0.3:ℝ) := ⟨_, rfl⟩
      rw [← hE] at E
      have E0 : 0 < E3 := by linarith only [E]
      have T := tang (E3 * (B * z)) 1.05 (mul_pos E0 Bz0) (by norm_num)
      have l : 1.6942 - 0.93694 * t ≤ log (0.775 * 1.05 / (E3 * (B * z))) := by
        have q : 0 < 0.775 * 1.05 / (B * z) := div_pos (by norm_num) Bz0
        have e1 : 0.775 * 1.05 / (E3 * (B * z)) = 0.775 * 1.05 / (B * z) / E3 := by
          rw [div_div, mul_comm E3]
        have le : log E3 = 0.3 := by rw [hE, log_exp]
        rw [e1, log_div q.ne' E0.ne', le, BZ 1.05 (by norm_num), show (4.2625:ℝ) * 1.05 / 0.56 = 4.475625 / 0.56 by norm_num]
        have : log (7.99:ℝ) ≤ log (4.475625 / 0.56) := log_le_log (by norm_num) (by norm_num)
        linarith only [this, g5, lt']
      have e3 := expb 0.3
      rw [← hE] at e3
      have m0 := mul_le_mul_of_nonneg_left e3 B0.le
      have m1 := mul_le_mul_of_nonneg_left l (mul_pos E0 Bz0).le
      have inner : 0 ≤ 0.7 + z * (2.6942 - 0.93694 * t) := by
        have := mul_nonneg z0.le (show 0 ≤ 2.6942 - 0.93694 * t by linarith only [t1])
        linarith only [this]
      have num : p * Y + D + ρ < 1.3498 * (B * (0.7 + z * (2.6942 - 0.93694 * t))) := by
        rw [eY, e, ep, eB, ez, er, ed]
        have := mul_nonneg t0 (sub_nonneg.2 t1)
        ring_nf; norm_num
        have h2 : t ^ 2 ≤ t := by nlinarith only [this]
        have h3 : t ^ 3 ≤ t := (pow_le_pow_of_le_one t0 t1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one t)
        linarith only [h2, h3, t0, sq_nonneg t, pow_nonneg t0 3, sq_nonneg (t - 1)]
      have m2 := mul_le_mul_of_nonneg_right E (mul_nonneg B0.le inner)
      linarith only [num, m0, m1, m2, T, CS, cSχ, eexp]
  · have α0 : 0 < 0.101 * (1 + t) := by linarith only [t0]
    have αz : 0.101 * (1 + t) ≤ B * z := by
      have h : 0.101 * 5.5 ≤ B := by rw [eB]; norm_num; linarith only [t0]
      rw [ez]
      have := mul_le_mul_of_nonneg_right h (show 0 ≤ (1 + t) / 5.5 from div_nonneg (by linarith only [t0]) (by norm_num))
      ring_nf at this ⊢; linarith only [this]
    have l : 1.022 - 0.6667 * t ≤ log (0.775 * 0.39 / (0.101 * (1 + t))) := by
      have a2 : (0:ℝ) < 1 + t := by linarith only [t0]
      have e1 : 0.775 * 0.39 / (0.101 * (1 + t)) = 0.30225 / 0.101 / (1 + t) := by
        rw [div_div]; norm_num
      rw [e1, log_div (by norm_num) a2.ne']
      have h2 := log_le_sub_one_of_pos (show 0 < (1 + t) / 1.5 from div_pos a2 (by norm_num))
      rw [log_div a2.ne' (by norm_num)] at h2
      have : log (2.992:ℝ) ≤ log (0.30225 / 0.101) := log_le_log (by norm_num) (by norm_num)
      have n : (1 + t) / 1.5 - 1 ≤ -0.3333 + 0.6667 * t := by ring_nf; linarith only [t0]
      linarith only [this, g3, h2, g1, n]
    have T := tang (0.101 * (1 + t)) 0.39 α0 (by norm_num)
    have m1 := mul_le_mul_of_nonneg_left l α0.le
    have lg0 : 0 ≤ log (0.775 / S) := log_nonneg q1
    have m2 := mul_le_mul_of_nonneg_right αz lg0
    have e0 := expb 0
    rw [exp_zero, one_mul, sub_zero] at e0
    have m0 := mul_le_mul_of_nonneg_left e0 B0.le
    have k : 0.39 ≤ c + 2 * ρ * 0.60753 := by
      rw [ec, er]
      have := mul_nonneg t0 (sub_nonneg.2 t1)
      nlinarith only [this, t0, t1]
    have kS := mul_le_mul_of_nonneg_right k S0.le
    have D1 : D ≤ 0.60753 := by rcases hD with e | e <;> rw [e] <;> norm_num
    have D2 : D * (1 - 2 * ρ * S) ≤ 0.60753 * (1 - 2 * ρ * S) := by
      refine mul_le_mul_of_nonneg_right D1 ?_
      have := mul_le_mul r1 S1.le S0.le (by norm_num)
      nlinarith only [this]
    have num : 0 < B + 0.101 * (1 + t) * (1.022 - 0.6667 * t) + 0.101 * (1 + t) - ρ - 0.60753 := by
      rw [eB, er]
      have := mul_nonneg t0 (sub_nonneg.2 t1)
      nlinarith only [this, t0, t1]
    linarith only [num, T, m1, m2, m0, kS, cSχ, eexp, D2]
end
end Smol1
