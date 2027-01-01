import Pos.R5a
import Pos.R5b
/-! R5: assembly. `0.45 ≤ a ≤ 0.55`, `0.15 ≤ b`, `0.20 ≤ a - b`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r5_pow {a d Q : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4) (Q0 : 0 < Q)
    (Q2 : Q ≤ 1 / min (4 ^ a) 2) (Q54 : Q ≤ 0.54) : Q ^ (d / a) ≤ 0.78 ∧ Q ^ (d / a) ≤ 0.42 + 0.775 * Q := by
  have a0 : 0 < a := by linarith only [h1]
  have da : 4/11 ≤ d / a := by rw [le_div_iff₀ a0]; linarith only [d0, h2]
  have da0 : 0 ≤ d / a := le_trans (by norm_num) da
  have Q1 : Q ≤ 1 := by linarith only [Q54]
  have pw : ∀ (y c : ℝ) (n m : ℕ), 0 ≤ y → 0 ≤ c → m ≠ 0 → y ^ n ≤ c ^ m → y ^ ((n:ℝ) / m) ≤ c := by
    intro y c n m y0 c0 m0 h
    refine le_of_pow_le_pow_left₀ m0 c0 (le_trans (le_of_eq ?_) h)
    have : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
    rw [← rpow_natCast (y ^ ((n:ℝ) / m)) m, ← rpow_mul y0, div_mul_cancel₀ _ this, rpow_natCast]
  refine ⟨?_, ?_⟩
  · rcases le_total ((4:ℝ) ^ a) 2 with h | h
    · rw [min_eq_left h] at Q2
      refine (rpow_le_rpow Q0.le Q2 da0).trans ?_
      have e : (1 / (4:ℝ) ^ a) ^ (d / a) = (1/4 : ℝ) ^ d := by
        rw [show 1 / (4:ℝ) ^ a = (1/4 : ℝ) ^ a by rw [div_rpow (by norm_num) (by norm_num), one_rpow],
          ← rpow_mul (by norm_num), mul_div_cancel₀ _ a0.ne']
      rw [e]
      refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) d0).trans ?_
      have := pw (1/4) 0.78 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show ((1:ℕ):ℝ) / ((5:ℕ):ℝ) = 0.2 by norm_num] at this
    · rw [min_eq_right h] at Q2
      refine (rpow_le_rpow Q0.le Q2 da0).trans ((rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) da).trans ?_)
      have := pw (1/2) 0.78 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show ((4:ℕ):ℝ) / ((11:ℕ):ℝ) = 4/11 by norm_num, show (1/2 : ℝ) = 1 / 2 by norm_num] at this
  · refine (rpow_le_rpow_of_exponent_ge Q0 Q1 da).trans ?_
    have c : (0.3044:ℝ) ^ ((4:ℝ)/11) ≤ 0.649 := by
      have := pw 0.3044 0.649 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show ((4:ℕ):ℝ) / ((11:ℕ):ℝ) = 4/11 by norm_num] at this
    have b1 := rpow_one_add_le_one_add_mul_self (s := Q / 0.3044 - 1) (by
      have : 0 ≤ Q / 0.3044 := div_nonneg Q0.le (by norm_num)
      linarith only [this]) (p := 4/11) (by norm_num) (by norm_num)
    rw [add_sub_cancel, div_rpow Q0.le (by norm_num), div_le_iff₀ (rpow_pos_of_pos (by norm_num) _)] at b1
    have pos : 0 ≤ 1 + 4 / 11 * (Q / 0.3044 - 1) := by
      have : 0 ≤ Q / 0.3044 := div_nonneg Q0.le (by norm_num)
      linarith only [this]
    have k := b1.trans (mul_le_mul_of_nonneg_left c pos)
    have e : (1 + 4 / 11 * (Q / 0.3044 - 1)) * 0.649 = 0.649 * (7/11) + 0.649 * (4/11) / 0.3044 * Q := by ring
    rw [e] at k
    refine k.trans ?_
    ring_nf; linarith only [Q0, Q54]

/-- the profile bounds `τ ≥ 1.08 S`, `g τ ≥ 1.08 S (1-w)²` -/
lemma r5_tau {a b d n L Q S P u w : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (ed : d = a - b) (hn : n = 1 - a)
    (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4) (b0 : 0.15 ≤ b) (Q0 : 0 < Q) (S0 : 0 < S) (S903 : S ≤ 0.903 * Q) (L186 : 1.86 ≤ L)
    (LQ : L * Q ≤ 1) (w0 : 0 < w) (w1 : w < 1)
    (ch : (1 - a) / ((1 - b) * Gamma (2 - d)) * (1 + d) * (2 - a) ^ (-(d / (1 - a))) * (L * Q) ^ (d / (1 - a)) ≤ P / Q ∧
      (1 - a) / ((1 - b) * Gamma (2 - d)) * (1 + d) * (2 - a) ^ (-(d / (1 - a))) * (L * Q) ^ (d / (1 - a)) *
        (1 - w) ^ ((1 - b) / (1 - a)) ≤ (1 - u) * (P / Q)) :
    1.08 * S ≤ P / Q ∧ 1.08 * S * (1 - w) ^ 2 ≤ (1 - u) * (P / Q) := by
  rw [show 2 - a = 1 + n by rw [hn]; ring, ← hn] at ch
  have n0 : 0.45 ≤ n := by linarith only [hn, h2]
  have np : 0 < n := by linarith only [n0]
  have dn : d ≤ n := by linarith only [ed, hn, b0, d1, h2, n0, d0]
  have dn1 : d / n ≤ 1 := (div_le_one np).2 dn
  have dn0 : 0 ≤ d / n := div_nonneg (by linarith only [d0]) np.le
  have m0 : 0 < 1 - b := by linarith only [ed, h2, d0]
  have eb : 1 - b = n + d := by linarith only [ed, hn]
  have LQ0 : 0 < L * Q := mul_pos (by linarith only [L186]) Q0
  have G1 : Gamma (2 - d) ≤ 1 := Gamma_le_one (by linarith only [d1]) (by linarith only [d0])
  have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith only [d1])
  have p : 0 < (1 + n) ^ (d / n) := rpow_pos_of_pos (by linarith only [np]) _
  have b1 := rpow_one_add_le_one_add_mul_self (s := n) (by linarith only [np]) dn0 dn1
  rw [div_mul_cancel₀ _ np.ne'] at b1
  have B : 1 ≤ (1 + d) * (1 + n) ^ (-(d / n)) := by
    rw [rpow_neg (by linarith only [np]), ← div_eq_mul_inv, le_div_iff₀ p, one_mul]; exact b1
  have A : 0.529 ≤ n / ((1 - b) * Gamma (2 - d)) := by
    rw [le_div_iff₀ (mul_pos m0 G0)]
    have := mul_le_mul_of_nonneg_left G1 m0.le
    linarith only [this, eb, d1, n0, ed, b0]
  have C : L * Q ≤ (L * Q) ^ (d / n) := by
    have := rpow_le_rpow_of_exponent_ge LQ0 LQ dn1
    rwa [rpow_one] at this
  have LS : 2.0598 * S ≤ L * Q := by
    have := mul_le_mul_of_nonneg_right L186 Q0.le
    linarith only [this, S903, Q0]
  have T : 1.08 * S ≤ n / ((1 - b) * Gamma (2 - d)) * (1 + d) * (2 - a) ^ (-(d / n)) * (L * Q) ^ (d / n) := by
    rw [show 2 - a = 1 + n by rw [hn]; ring]
    have AB := mul_le_mul A B zero_le_one (le_trans (by norm_num) A)
    have := mul_le_mul AB (LS.trans C) (by linarith only [S0]) (le_trans (by norm_num) AB)
    refine le_trans ?_ (this.trans (le_of_eq (by ring)))
    linarith only [S0]
  rw [show 2 - a = 1 + n by rw [hn]; ring] at T
  refine ⟨T.trans ch.1, le_trans ?_ ch.2⟩
  have mw : 0 < 1 - w := by linarith only [w1]
  have pw : (1 - w) ^ 2 ≤ (1 - w) ^ ((1 - b) / n) := by
    rw [← rpow_natCast (1 - w) 2]
    refine rpow_le_rpow_of_exponent_ge mw (by linarith only [w0]) ?_
    rw [eb, add_div, div_self np.ne']; push_cast; linarith only [dn1]
  exact mul_le_mul T pw (sq_nonneg _) (le_trans (by linarith only [S0]) T)

/-- the three affine lower bounds for the remainder -/
lemma r5_R {S d w v M X : ℝ} (S0 : 0 < S) (S1 : S < 0.49) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (ev : v = min (0.42 + S) 0.78) (eX : X = max (w / v) (1.08 * S)) (Mlo : (1 - (S + d) / 2) * (S - d) ^ 2 ≤ M) :
    let R := M * (1 / S - 0.671 - 0.515 * X)
    0 ≤ M → 0 ≤ R ∧ (S ≤ 0.3 → 0.25 * d - 0.3 * S ≤ R) ∧ (S ≤ 0.22 → 0.3 * d - 0.36 * S ≤ R) ∧
      (S ≤ 0.1 → 0.45 * (2 * d - 3 * S) ≤ R) := by
  intro R M0
  have v0 : 0 < v := by rw [ev]; exact lt_min (by linarith only [S0]) (by norm_num)
  have vlo : ∀ s : ℝ, S ≤ s → s ≤ 0.36 → S / v ≤ s / (0.42 + s) := by
    intro s h h'
    have s0 : 0 < 0.42 + s := by linarith only [S0, h]
    have e : v = 0.42 + S := by rw [ev]; exact min_eq_left (by linarith only [h, h'])
    rw [e, div_le_div_iff₀ (by linarith only [S0]) s0]; linarith only [h]
  have SX : ∀ c : ℝ, S / v ≤ c → 1.08 * S * S ≤ c → S * X ≤ c := by
    intro c h h'
    rw [eX, mul_max_of_nonneg _ _ S0.le]
    refine max_le (le_trans ?_ h) (by linarith only [h'])
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right S0.le w1) v0.le
  have eR : R = M / S * (1 - 0.671 * S - 0.515 * (S * X)) := by
    have := S0.ne'
    simp only [R]; field_simp
  have MS : 0 ≤ M / S := div_nonneg M0 S0.le
  have gen : ∀ s f k c : ℝ, S ≤ s → S * X ≤ c → 0 ≤ k → k ≤ (1 - (s + 0.4) / 2) * f →
      f = 1 - 0.671 * s - 0.515 * c → 0 ≤ f → k * (S - d) ^ 2 / S ≤ R := by
    intro s f k c h hc k0 hk ef f0
    have m1 : (1 - (s + 0.4) / 2) * (S - d) ^ 2 ≤ M :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith only [h, d1]) (sq_nonneg _)) Mlo
    have m2 : f ≤ 1 - 0.671 * S - 0.515 * (S * X) := by linarith only [ef, h, hc]
    have m3 := mul_le_mul (div_le_div_of_nonneg_right m1 S0.le) m2 f0 MS
    rw [eR]
    refine le_trans ?_ m3
    have m4 := mul_le_mul_of_nonneg_right hk (div_nonneg (sq_nonneg (S - d)) S0.le)
    exact le_trans (le_of_eq (by ring)) (m4.trans (le_of_eq (by ring)))
  have aff : ∀ k p q : ℝ, 0 ≤ k * d ^ 2 - (2 * k + p) * d * S + (k + q) * S ^ 2 → p * d - q * S ≤ k * (S - d) ^ 2 / S := by
    intro k p q h
    rw [le_div_iff₀ S0]; linarith only [h]
  have X0 : 0 ≤ X := by rw [eX]; exact le_trans (by linarith only [S0]) (le_max_right _ _)
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have X1 : X ≤ 2.381 := by
      rw [eX]
      refine max_le ?_ (by linarith only [S1])
      have v42 : 0.42 ≤ v := by rw [ev]; exact le_min (by linarith only [S0]) (by norm_num)
      rw [div_le_iff₀ v0]; linarith only [v42, w1]
    have iS : 2.04 ≤ 1 / S := by rw [le_div_iff₀ S0]; linarith only [S1]
    exact mul_nonneg M0 (by linarith only [iS, X1])
  · have c : S * X ≤ 0.4167 := SX _ ((vlo 0.3 h (by norm_num)).trans (by norm_num)) (by
      have := mul_le_mul h h S0.le (by norm_num : (0:ℝ) ≤ 0.3); linarith only [this])
    refine (aff 0.32 0.25 0.3 ?_).trans (gen 0.3 _ 0.32 0.4167 h c (by norm_num) (by norm_num) rfl (by norm_num))
    nlinarith only [sq_nonneg (0.32 * d - 0.445 * S), sq_nonneg S]
  · have c : S * X ≤ 0.344 := SX _ ((vlo 0.22 h (by norm_num)).trans (by norm_num)) (by
      have := mul_le_mul h h S0.le (by norm_num : (0:ℝ) ≤ 0.22); linarith only [this])
    refine (aff 0.38 0.3 0.36 ?_).trans (gen 0.22 _ 0.38 0.344 h c (by norm_num) (by norm_num) rfl (by norm_num))
    nlinarith only [sq_nonneg (0.38 * d - 0.53 * S), sq_nonneg S]
  · have c : S * X ≤ 0.193 := SX _ ((vlo 0.1 h (by norm_num)).trans (by norm_num)) (by
      have := mul_le_mul h h S0.le (by norm_num : (0:ℝ) ≤ 0.1); linarith only [this])
    have k := gen 0.1 _ 0.45 0.193 h c (by norm_num) (by norm_num) rfl (by norm_num)
    refine le_trans ?_ ((aff 0.45 0.9 1.35 ?_).trans k)
    · linarith only
    · nlinarith only [sq_nonneg (d - 2 * S)]

lemma r5_gam {S d n u w J γ : ℝ} (S0 : 0 < S) (S1 : S < 0.49) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4) (n0 : 0.45 ≤ n)
    (n1 : n ≤ 0.55) (dn : d + n ≤ 0.85) (w0 : 0 < w) (wu : w ≤ u) (u1 : u < 1) (eJ : J = d * exp (S - d) + S / exp (S - d))
    (JS : J ≤ d + S) (eγ : γ = (J + (1 - 2 * S) * (n - w)) / 2) :
    -0.2 ≤ γ ∧ γ ≤ 0.45 ∧ -0.35 ≤ γ - (d + (u - w)) / 2 ∧ γ - (d + (u - w)) / 2 ≤ 0.275 := by
  have e1 : 1 - d ≤ exp (-d) := by linarith only [add_one_le_exp (-d)]
  have e4 : 0.66 ≤ exp (-d) := by
    refine le_trans ?_ (exp_le_exp.2 (neg_le_neg d1))
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.96 by norm_num)
      (show (0.96:ℝ) ≤ exp (-0.04) by linarith only [add_one_le_exp (-(0.04:ℝ))]) 10
    rw [← exp_nat_mul] at h
    rw [show (-0.4:ℝ) = (10:ℕ) * -0.04 by norm_num]
    refine le_trans ?_ h
    norm_num
  have e29 : 0.74 ≤ exp (-(S - d)) := by
    refine le_trans ?_ (exp_le_exp.2 (show -0.29 ≤ -(S - d) by linarith only [S1, d0]))
    have h : log (1.35:ℝ) ≥ 0.29 := by
      have k := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 0.35 by norm_num)
      rw [show (1:ℝ) + 0.35 = 1.35 by norm_num] at k
      have n : (0.2978:ℝ) ≤ 2 * 0.35 / (0.35 + 2) := by norm_num
      linarith only [k, n]
    have := exp_le_exp.2 h
    rw [exp_log (by norm_num)] at this
    rw [exp_neg]
    refine le_trans ?_ (inv_anti₀ (exp_pos _) this)
    norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = d * exp (-d) := ⟨_, rfl⟩
  have E16 : 0.16 ≤ E := by
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ d by linarith only [d0])
    have := mul_nonneg (sub_nonneg.2 d0) (show 0 ≤ 0.8 - d by linarith only [d1])
    linarith only [‹d * (1 - d) ≤ d * exp (-d)›, this, hE]
  have Ed : d - E ≤ 0.14 := by
    have := mul_le_mul_of_nonneg_left e4 (show 0 ≤ d by linarith only [d0])
    linarith only [this, hE, d1]
  have Jlow : E + 0.9 * S ≤ J := by
    have a1 : E * (1 + S) ≤ d * exp (S - d) := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp S) (show 0 ≤ E by linarith only [E16])
      rw [add_comm (1:ℝ) S]
      refine h.trans (le_of_eq ?_)
      rw [hE, mul_assoc, ← exp_add, neg_add_eq_sub]
    have a2 : 0.74 * S ≤ S / exp (S - d) := by
      rw [div_eq_mul_inv, ← exp_neg, mul_comm (0.74:ℝ)]
      exact mul_le_mul_of_nonneg_left e29 S0.le
    have a3 := mul_le_mul_of_nonneg_right E16 S0.le
    linarith only [a1, a2, a3, eJ]
  have k : 0 ≤ 1 - 2 * S := by linarith only [S1]
  have pw : -(0.55 * (1 - 2 * S)) ≤ (1 - 2 * S) * (n - w) := by
    have := mul_le_mul_of_nonneg_left (show -0.55 ≤ n - w by linarith only [n0, wu, u1]) k
    linarith only [this]
  have up : (1 - 2 * S) * (n - w) ≤ (1 - 2 * S) * n := mul_le_mul_of_nonneg_left (by linarith only [w0]) k
  have S2n : S + (1 - 2 * S) * n ≤ 0.55 := by
    rcases le_total n 0.5 with h | h
    · have := mul_le_mul_of_nonneg_right S1.le (show 0 ≤ 1 - 2 * n by linarith only [h])
      linarith only [this, h]
    · have := mul_nonneg S0.le (show 0 ≤ 2 * n - 1 by linarith only [h])
      linarith only [this, n1]
  have uw : 0 ≤ u - w := by linarith only [wu]
  refine ⟨by linarith only [eγ, pw, Jlow, E16, S0], ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (show 1 - 2 * n ≤ 0.1 by linarith only [n0]) S0.le
    linarith only [eγ, up, JS, this, dn, S1]
  · have e : (1 - 2 * S) * (n - w) = n - w - 2 * (S * n) + 2 * (S * w) := by ring
    have p1 := mul_nonneg S0.le w0.le
    have p2 := mul_le_mul_of_nonneg_left n0 k
    linarith only [eγ, e, p1, p2, Jlow, Ed, u1, S0]
  · linarith only [eγ, up, JS, S2n, uw]

set_option maxHeartbeats 400000 in
lemma r5_point {a b P Q u w M0' : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55)
    (h3 : 0.15 ≤ b) (h4 : 0.20 ≤ a - b) (A : Adm a b P Q u w M0')
    (ch : let T0 := (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
        (min (4 ^ a) 2 * Q) ^ ((a - b) / (1 - a))
      T0 ≤ P / Q ∧ T0 * (1 - w) ^ ((1 - b) / (1 - a)) ≤ (1 - u) * (P / Q)) :
    let d := a - b
    let S := (1 - a ^ 2) * Q / Gamma (2 - a)
    let J := d * exp (S - d) + S / exp (S - d)
    let γ := (J + (1 - 2 * S) * (1 - a - w)) / 2
    (0 < J ∧ J ≤ d + S ∧ S ≤ 0.49 ∧ -0.2 ≤ γ ∧ γ ≤ 0.45 ∧ -0.35 ≤ γ - (d + (u - w)) / 2 ∧
      γ - (d + (u - w)) / 2 ≤ 0.275) ∧
    0 < Kpar a d 0.50 0.62 0.56 (2 * γ - 2 * d) * Q / Gamma (2 - a)
      + Kpar b 0 0.50 0.62 0.56 (2 * γ - d - (u - w)) * P / Gamma (2 - b) + d - J + S * (1 - a - w) := by
  intro d S J γ
  have ed : d = a - b := rfl
  have hS : S = (1 - a ^ 2) * Q / Gamma (2 - a) := rfl
  have eJ : J = d * exp (S - d) + S / exp (S - d) := rfl
  have eγ : γ = (J + (1 - 2 * S) * (1 - a - w)) / 2 := rfl
  clear_value d S J γ
  have d0 : 0.2 ≤ d := by linarith only [ed, h4]
  have d1 : d ≤ 0.4 := by linarith only [ed, h2, h3]
  have a0 : 0 < a := by linarith only [h1]
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have n0 : 0.45 ≤ n := by linarith only [hn, h2]
  have n1 : n ≤ 0.55 := by linarith only [hn, h1]
  have eb : b = a - d := by linarith only [ed]
  have b35 : b ≤ 0.35 := by linarith only [eb, h2, d0]
  have P0 := A.P0
  have Q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have u0 : 0 < u := lt_of_lt_of_le w0 wu
  have Ga0 : 0.884 ≤ Gamma (2 - a) := Gamma_ge (by linarith only [h2]) (by linarith only [h1])
  have Ga1 : Gamma (2 - a) ≤ 0.9 := Gamma_le90 (by linarith only [h2]) (by linarith only [h1])
  have Gap : 0 < Gamma (2 - a) := by linarith only [Ga0]
  have Gbp : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith only [b35])
  have ca : 0.6975 ≤ 1 - a ^ 2 ∧ 1 - a ^ 2 ≤ 0.7975 := by
    have := pow_le_pow_left₀ a0.le h2 2
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.45) h1 2
    constructor <;> linarith
  have cap : 0 < 1 - a ^ 2 := by linarith only [ca.1]
  have S775 : 0.775 * Q ≤ S := by
    rw [hS, le_div_iff₀ Gap]
    nlinarith only [mul_le_mul_of_nonneg_left Ga1 Q0.le, mul_le_mul_of_nonneg_right ca.1 Q0.le]
  have S903 : S ≤ 0.903 * Q := by
    rw [hS, div_le_iff₀ Gap]
    nlinarith only [mul_le_mul_of_nonneg_left Ga0 Q0.le, mul_le_mul_of_nonneg_right ca.2 Q0.le, Q0]
  have S0 : 0 < S := lt_of_lt_of_le (by linarith only [Q0]) S775
  obtain ⟨L, hL⟩ : ∃ L, L = min ((4:ℝ) ^ a) 2 := ⟨_, rfl⟩
  have L186 : 1.86 ≤ L := by
    rw [hL]
    refine le_min ?_ (by norm_num)
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) h1)
    rw [← log_le_log_iff (by norm_num) (by positivity), log_rpow (by norm_num),
      show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    have e : log ((1.86:ℝ) ^ 10) ≤ log (2 ^ 9) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow, log_pow] at e
    push_cast at e ⊢; linarith only [e]
  have L0 : 0 < L := by linarith only [L186]
  have QL : Q ≤ 1 / L := by rw [hL]; exact A.Q2
  have LQ : L * Q ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ L0).1 QL
  have Q54 : Q ≤ 0.5377 := by
    refine QL.trans ?_
    rw [div_le_iff₀ L0]; linarith only [L186]
  have S49 : S < 0.49 := by linarith only [S903, Q54]
  obtain ⟨M, eM⟩ : ∃ M, M = d + S - J := ⟨_, rfl⟩
  have MB := r4_M (ρ := 1) (x := S - d) (M := M) (d := d) (S := S) (by rw [one_mul]) (by rw [eM, eJ]) (by linarith only [d0])
    S0.le zero_le_one (by linarith only [S49, d1])
  rw [one_mul, one_mul, one_mul] at MB
  have M0 : 0 ≤ M := le_trans (mul_nonneg (by linarith only [S49, d1]) (sq_nonneg _)) MB.2
  have M1 : M ≤ 0.16 := by
    have := pow_le_pow_left₀ (abs_nonneg (S - d)) (show |S - d| ≤ 0.4 by
      rw [abs_le]; constructor <;> linarith only [S49, d0, d1, S0]) 2
    rw [sq_abs] at this; linarith only [this, MB.1]
  have Jp : 0 < J := by
    rw [eJ]; exact add_pos (mul_pos (by linarith only [d0]) (exp_pos _)) (div_pos S0 (exp_pos _))
  have JS : J ≤ d + S := by linarith only [eM, M0]
  have dn : d + n ≤ 0.85 := by linarith only [ed, hn, h3]
  rw [← hn] at eγ ⊢
  have G := r5_gam S0 S49 d0 d1 n0 n1 dn w0 wu u1 eJ JS eγ
  refine ⟨⟨Jp, JS, S49.le, G⟩, ?_⟩
  -- profile bounds
  rw [← ed, ← hL] at ch
  have TAU := r5_tau (P := P) (u := u) h1 h2 ed hn d0 d1 h3 Q0 S0 S903 L186 LQ w0 w1 ch
  have tau0 : 0 < P / Q := div_pos P0 Q0
  obtain ⟨v, ev⟩ : ∃ v, v = min (0.42 + S) 0.78 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [ev]; exact lt_min (by linarith only [S0]) (by norm_num)
  have wv : w ≤ P / Q * v := by
    have pw := r5_pow h1 h2 d0 d1 Q0 A.Q2 (by linarith only [Q54])
    have y : Q ^ (d / a) ≤ v := by
      rw [ev]; exact le_min (pw.2.trans (by linarith only [S775])) pw.1
    have h := A.wP
    rw [div_rpow u0.le Q0.le] at h
    have Qb : 0 < Q ^ (b / a) := rpow_pos_of_pos Q0 _
    have ub : u ^ (b / a) ≤ 1 := rpow_le_one u0.le u1.le (div_nonneg hb.le a0.le)
    rw [mul_div_assoc', le_div_iff₀ Qb] at h
    have k : w * Q ^ (b / a) ≤ P := h.trans (mul_le_of_le_one_right P0.le ub)
    have e : Q = Q ^ (b / a) * Q ^ (d / a) := by
      rw [← rpow_add Q0, ← add_div, show b + d = a by rw [eb]; ring, div_self a0.ne', rpow_one]
    have k2 : w ≤ P / Q * Q ^ (d / a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Q0]
      have := mul_le_mul_of_nonneg_right k (rpow_nonneg Q0.le (d / a))
      rwa [mul_assoc, ← e] at this
    exact k2.trans (mul_le_mul_of_nonneg_left y tau0.le)
  obtain ⟨X, eX⟩ : ∃ X, X = max (w / v) (1.08 * S) := ⟨_, rfl⟩
  have X0 : w / v ≤ X := by rw [eX]; exact le_max_left _ _
  have X1 : 1.08 * S ≤ X := by rw [eX]; exact le_max_right _ _
  have Xt : X ≤ P / Q := by rw [eX]; exact max_le ((div_le_iff₀ v0).2 wv) TAU.1
  have RR := r5_R (M := M) S0 S49 d0 d1 w0.le w1.le ev eX MB.2 M0
  -- channels
  obtain ⟨ha', hha⟩ : ∃ x, x = 2 * γ - 2 * d := ⟨_, rfl⟩
  obtain ⟨hb', hhb⟩ : ∃ x, x = 2 * γ - d - (u - w) := ⟨_, rfl⟩
  rw [← hha, ← hhb]
  have eha : d + ha' / 2 = γ := by rw [hha]; ring
  have ehb : hb' / 2 = γ - (d + (u - w)) / 2 := by rw [hhb]; ring
  have CA := r5_chanA (d := d) (h := ha') h1 h2 d0 d1 (by rw [eha]; exact G.1) (by rw [eha]; exact G.2.1)
  have CB := r5_chanB (b := b) (h := hb') h3 b35 (by rw [ehb]; exact G.2.2.1) (by rw [ehb]; exact G.2.2.2)
  obtain ⟨Ka, hKa⟩ : ∃ x, x = Kpar a d 0.50 0.62 0.56 ha' := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ x, x = Kpar b 0 0.50 0.62 0.56 hb' := ⟨_, rfl⟩
  rw [← hKa] at CA ⊢
  rw [← hKb] at CB ⊢
  obtain ⟨e, he⟩ : ∃ x, x = d - 0.2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith only [he, d0]
  have e2 : e ≤ 0.2 := by linarith only [he, d1]
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - u := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = 0.55 - (0.1 + 2 * w) * S := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ x, x = Gamma (2 - a) * Kb / (Gamma (2 - b) * (1 - a ^ 2)) := ⟨_, rfl⟩
  have k1 : 0 ≤ 1 - 2 * S := by linarith only [S49]
  obtain ⟨l, hl⟩ : ∃ x, x = (1 - 2 * S) * w - 0.25 + e - 0.1 * S := ⟨_, rfl⟩
  have hal : max (-ha') 0 ≤ max (l + M) 0 := by
    refine max_le_max ?_ le_rfl
    have := mul_le_mul_of_nonneg_left n0 k1
    have i : -ha' = d - S + M - (1 - 2 * S) * n + (1 - 2 * S) * w := by rw [hha, eγ, eM]; ring
    linarith only [this, i, hl, he]
  have hbl : max (-hb') 0 ≤ max (z + M - g) 0 := by
    refine max_le_max ?_ le_rfl
    have := mul_le_mul_of_nonneg_left n0 k1
    have i : -hb' = 1 - g - S + M - (1 - 2 * S) * n - 2 * (S * w) := by rw [hhb, eγ, eM, hg]; ring
    have i2 : z = 0.55 - 0.1 * S - 2 * (S * w) := by rw [ez]; ring
    linarith only [this, i, i2]
  have LA : (1 - a ^ 2 - Ka) / (1 - a ^ 2) ≤ 0.789 * (0.56 + 0.36 * d) + 0.671 * max (l + M) 0 := by
    have m0 : 0 ≤ max (l + M) 0 := le_max_right _ _
    have c1 : 1 - a ^ 2 - Ka ≤ a * (0.56 + 0.36 * d + 0.85 * max (l + M) 0) :=
      CA.trans (mul_le_mul_of_nonneg_left (by linarith only [hal]) a0.le)
    have aA : a ≤ 0.789 * (1 - a ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 a0.le, h2]
    have c2 := mul_le_mul_of_nonneg_right aA (show 0 ≤ 0.56 + 0.36 * d + 0.85 * max (l + M) 0 by
      linarith only [m0, d0])
    rw [div_le_iff₀ cap]
    refine c1.trans (c2.trans ?_)
    have := mul_nonneg cap.le m0
    nlinarith only [this]
  have Rc1 : 0.934 + 0.8 * e - 0.515 * max (z + M - g) 0 ≤ R := by
    obtain ⟨mz, hmz⟩ : ∃ x, x = max (z + M - g) 0 := ⟨_, rfl⟩
    rw [← hmz]
    have mz0 : 0 ≤ mz := by rw [hmz]; exact le_max_right _ _
    have Kbl : (1 - b ^ 2 - 0.52 * b) - 1.02 * b * mz ≤ Kb := by
      have := mul_le_mul_of_nonneg_left (hmz ▸ hbl) hb.le
      linarith only [CB, this]
    have GG := r5_G h1 h2 ed d0 d1 h3
    rw [← he] at GG
    have N : (0.997 + 1.1 * e) * (1 - a ^ 2) ≤ 1 - b ^ 2 - 0.52 * b := by
      have i : 1 - b ^ 2 - 0.52 * b = (1 - a ^ 2) + (0.52 * d - d ^ 2 + (2 * d - 0.52) * a) := by rw [eb]; ring
      have N1 : -0.002 + 0.88 * e ≤ 0.52 * d - d ^ 2 + (2 * d - 0.52) * a := by
        have p := mul_nonneg e0 (sub_nonneg.2 e2)
        have ed' : d = 0.2 + e := by linarith only [he]
        rw [ed']
        rcases le_total e 0.06 with h | h
        · have := mul_le_mul_of_nonpos_right h2 (show 2 * (0.2 + e) - 0.52 ≤ 0 by linarith only [h])
          nlinarith only [this, p, e0, h]
        · have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (0.2 + e) - 0.52 by linarith only [h])
          nlinarith only [this, p, e0, h]
      have N2 : (-0.003 + 1.1 * e) * (1 - a ^ 2) ≤ -0.002 + 0.88 * e := by
        rcases le_total 0 (-0.003 + 1.1 * e) with h | h
        · have := mul_le_mul_of_nonneg_left ca.2 h
          linarith only [this, e0]
        · have := mul_le_mul_of_nonpos_left ca.1 h
          linarith only [this, e0]
      linarith only [i, N1, N2]
    have r1 : (0.934 + 0.8 * e) * (Gamma (2 - b) * (1 - a ^ 2)) ≤ Gamma (2 - a) * (1 - b ^ 2 - 0.52 * b) := by
      have m1 := mul_le_mul_of_nonneg_right GG.2 cap.le
      have m2 := mul_le_mul_of_nonneg_left N Gap.le
      linarith only [m1, m2]
    have r2 : Gamma (2 - a) * (1.02 * b) ≤ 0.515 * (Gamma (2 - b) * (1 - a ^ 2)) := by
      have m1 := mul_le_mul_of_nonneg_right GG.1 (show 0 ≤ 1.02 * b by linarith only [hb])
      have m2 := mul_le_mul_of_nonneg_left (show 1.006 * (1.02 * b) ≤ 0.515 * (1 - a ^ 2) by
        linarith only [b35, ca.1]) Gbp.le
      linarith only [m1, m2]
    rw [hR, le_div_iff₀ (mul_pos Gbp cap)]
    have m3 := mul_le_mul_of_nonneg_left Kbl Gap.le
    have m4 := mul_le_mul_of_nonneg_right r2 mz0
    linarith only [r1, m3, m4]
  have pos : 0 < M / S + (n - w) - (1 - a ^ 2 - Ka) / (1 - a ^ 2) + R * (P / Q) := by
    have T0e : 0.789 * (0.56 + 0.36 * d) - n ≤ 0.049 + 0.285 * e := by linarith only [he, n0, e0]
    refine r5_sign (e := e) (v := v) (Rl := M * (1 / S - 0.671 - 0.515 * X)) (M := M) (Rc := R) (τ := P / Q) (g := g)
      (z := z) (X := X) S0 S49 w0.le w1 e0 e2 ev rfl RR.1 ?_ ?_ ?_ M0 M1 ez tau0.le X0 X1 Xt (hg ▸ TAU.2) Rc1 ?_
    · have := RR.2.1; rwa [show 0.2 + e = d by linarith only [he]]
    · have := RR.2.2.1; rwa [show 0.2 + e = d by linarith only [he]]
    · have := RR.2.2.2; rwa [show 0.2 + e = d by linarith only [he]]
    rcases le_total (l + M) 0 with h | h
    · rw [max_eq_right h] at LA
      exact Or.inl (by linarith only [LA, T0e, M0])
    · rw [max_eq_left h] at LA
      have i : (1.671 - 1.342 * S) * w = w + 0.671 * ((1 - 2 * S) * w) := by ring
      have i2 : 0.671 * l = 0.671 * ((1 - 2 * S) * w) - 0.671 * (0.25 - e + 0.1 * S) := by rw [hl]; ring
      exact Or.inr (by linarith only [LA, i, i2, he, n0, e0, S0])
  have fin : Ka * Q / Gamma (2 - a) + Kb * P / Gamma (2 - b) + d - J + S * (n - w)
      = S * (M / S + (n - w) - (1 - a ^ 2 - Ka) / (1 - a ^ 2) + R * (P / Q)) := by
    have eS : S = (1 - a ^ 2) * Q / Gamma (2 - a) := hS
    have eJ' : J = d + S - M := by linarith only [eM]
    have s0 := S0.ne'
    have c0 := cap.ne'
    have g0' := Gap.ne'
    have q0 := Q0.ne'
    have e1 : S * (M / S) = M := by field_simp
    have e2 : S * ((1 - a ^ 2 - Ka) / (1 - a ^ 2)) = S - Ka * Q / Gamma (2 - a) := by
      rw [eS]; field_simp
    have e3 : S * (R * (P / Q)) = Kb * P / Gamma (2 - b) := by
      have := Gbp.ne'
      rw [eS, hR]; field_simp
    rw [eJ']
    linear_combination -e1 + e2 - e3
  rw [fin]; exact mul_pos S0 pos

theorem R5 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.45 ≤ a) (h' : a ≤ 0.55)
    (h2 : 0.15 ≤ b) (h3 : 0.20 ≤ a - b) : InjAt a b := by
  refine inj_future hb hab hs fun φ p => ?_
  have A := fun t => adm hb hab hs p t
  have a0 : 0 < a := by linarith
  have L0 : (0:ℝ) < min (4 ^ a) 2 := lt_min (by positivity) two_pos
  have pt := fun t => r5_point hb hab hs h h' h2 h3 (A t) (chord hb hab hs p L0 (fun s => (A s).Q2) t)
  have cQ : Continuous (Qp a b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.1.continuousAt
  have cw : Continuous (sl b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt
  have ca : 0 < 1 - a ^ 2 := by nlinarith
  have Gap : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) := ⟨_, rfl⟩
  have S0 : ∀ t, 0 < S t := fun t => by rw [hS]; exact div_pos (mul_pos ca (A t).Q0) Gap
  have dS : ∀ t, HasDerivAt S (S t * (1 - a - sl b (dens φ) t)) t := fun t => by
    have := ((PQ_deriv hb hab hs p t).2.1.const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))
    rw [hS]; exact this.congr_deriv (by ring)
  have cS : Continuous S := continuous_iff_continuousAt.2 fun t => (dS t).continuousAt
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have d0 : 0.2 ≤ d := by linarith
  have d1 : d ≤ 0.4 := by linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t => d * exp (S t - d) + S t / exp (S t - d) := ⟨_, rfl⟩
  have cJ : Continuous J := by
    rw [hJ]
    exact (continuous_const.mul (by fun_prop)).add (cS.div (by fun_prop) fun t => (exp_pos _).ne')
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ, γ = fun t => (J t + (1 - 2 * S t) * (1 - a - sl b (dens φ) t)) / 2 := ⟨_, rfl⟩
  have pt' : ∀ t, (0 < J t ∧ J t ≤ d + S t ∧ S t ≤ 0.49 ∧ -0.2 ≤ γ t ∧ γ t ≤ 0.45 ∧
      -0.35 ≤ γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 ∧
      γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 ≤ 0.275) ∧
      0 < Kpar a d 0.50 0.62 0.56 (2 * γ t - 2 * d) * Qp a b (dens φ) t / Gamma (2 - a)
        + Kpar b 0 0.50 0.62 0.56 (2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t)) * Pp a b (dens φ) t / Gamma (2 - b)
        + d - J t + S t * (1 - a - sl b (dens φ) t) := fun t => by
    simp only [hγ, hJ, hS, hd]; exact pt t
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun t => J t - 2 * d - 2 * (S t * (1 - a - sl b (dens φ) t)) := ⟨_, rfl⟩
  have w01 : ∀ t, 0 < sl b (dens φ) t ∧ sl b (dens φ) t < 1 := fun t => ⟨(A t).w0, lt_of_le_of_lt (A t).wu (A t).u1⟩
  have ea : ∀ t, W t + (1 - a - sl b (dens φ) t) = 2 * γ t - 2 * d := fun t => by simp only [hW, hγ]; ring
  have eb : ∀ t, W t + (1 - b - sl a (dens φ) t) = 2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t) := fun t => by
    simp only [hW, hγ, hd]; ring
  have eJ : ∀ t, 2 * (a - b) + W t + 2 * (S t * (1 - a - sl b (dens φ) t)) = J t := fun t => by
    simp only [hW, hd]; ring
  have rsn : ∀ t, -(0.27) ≤ S t * (1 - a - sl b (dens φ) t) ∧ S t * (1 - a - sl b (dens φ) t) ≤ 0.27 := fun t => by
    have s := (pt' t).1.2.2.1
    have k1 : -0.55 ≤ 1 - a - sl b (dens φ) t := by have := w01 t; linarith
    have k2 : 1 - a - sl b (dens φ) t ≤ 0.55 := by have := w01 t; linarith
    have m1 := mul_le_mul_of_nonneg_left k1 (S0 t).le
    have m2 := mul_le_mul_of_nonneg_left k2 (S0 t).le
    constructor <;> linarith
  refine ⟨
    { r := fun t => exp (S t - d), r' := fun t => S t * (1 - a - sl b (dens φ) t), W' := W,
      Ka := fun t => Kpar a d 0.50 0.62 0.56 (W t + (1 - a - sl b (dens φ) t)),
      Kb := fun t => Kpar b 0 0.50 0.62 0.56 (W t + (1 - b - sl a (dens φ) t)),
      C := 2, ε := 0.01, δ := 0.01, ε0 := by norm_num, δ0 := by norm_num,
      cW := by rw [hW]; fun_prop,
      r0 := fun t => ?_, dr := fun t => ?_, br := fun t => ?_,
      Wlo := fun t => ?_, Whi := fun t => ?_, J0 := fun t => ?_,
      ga := fun t => ?_, gb := fun t => ?_,
      Ha := ?_, Hb := ?_, sign := fun t => ?_ }⟩
  · refine ⟨exp_pos _, ?_⟩
    have s := (pt' t).1.2.2.1
    refine (exp_le_exp.2 (show S t - d ≤ log 2 by linarith [Real.log_two_gt_d9])).trans ?_
    rw [exp_log two_pos]
  · exact ((dS t).sub_const d).exp.congr_deriv (by ring)
  · rw [abs_le]; have := rsn t; constructor <;> linarith
  · have j := (pt' t).1.1
    have s := (pt' t).1.2.2.1
    have m := mul_le_mul_of_nonneg_left (show 1 - a - sl b (dens φ) t ≤ 1 - a by have := w01 t; linarith) (S0 t).le
    have m2 := mul_le_mul_of_nonneg_right (show S t ≤ 0.49 from s) (show 0 ≤ 1 - a by linarith)
    simp only [hW]; linarith
  · have j := (pt' t).1.2.1
    have s := (pt' t).1.2.2.1
    have := rsn t
    simp only [hW]; linarith
  · rw [eJ t]; exact (pt' t).1.1
  · have g := (pt' t).1
    have e : (a - b) + (W t + (1 - a - sl b (dens φ) t)) / 2 = γ t := by rw [ea t, hd]; ring
    rw [e, abs_le]; constructor <;> linarith [g.2.2.2.1, g.2.2.2.2.1]
  · have g := (pt' t).1
    have e : (W t + (1 - b - sl a (dens φ) t)) / 2 = γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 := by
      rw [eb t]; ring
    rw [e, abs_le]; constructor <;> linarith [g.2.2.2.2.2.1, g.2.2.2.2.2.2]
  · rw [← hd]
    refine Or.inr ⟨0.50, 0.62, 0.56, 0.01, by norm_num, by norm_num, by norm_num, fun t => ?_, fun _ => rfl⟩
    have g := (pt' t).1
    have e : d + (W t + (1 - a - sl b (dens φ) t)) / 2 = γ t := by rw [ea t]; ring
    have l := g.2.2.2.1
    have u := g.2.2.2.2.1
    rw [e]
    nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
  · refine Or.inr ⟨0.50, 0.62, 0.56, 0.01, by norm_num, by norm_num, by norm_num, fun t => ?_, fun _ => rfl⟩
    have g := (pt' t).1
    have e : 0 + (W t + (1 - b - sl a (dens φ) t)) / 2 = γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 := by
      rw [eb t]; ring
    have l := g.2.2.2.2.2.1
    have u := g.2.2.2.2.2.2
    rw [e]
    nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
  · intro S' Js
    have eS : S' = S t := by rw [hS]
    have eJs : Js = J t := by
      simp only [Js]; rw [eS, hJ, ← hd]
    rw [eJ t, eJs, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
    have k := (pt' t).2
    rw [← ea t, ← eb t, ← hd] at *
    linarith only [k]
end
end Smol1
