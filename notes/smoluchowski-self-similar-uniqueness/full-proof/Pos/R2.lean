import Pos.Region
import Pos.Gam
/-! R2: `0.45 ≤ a ≤ 0.55`, `0 < b ≤ 0.15` (PAPER.md 957-1077). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r2_S2a {j : ℝ} (h1 : 0.45 ≤ j) (h2 : j ≤ 0.55) : S2 j ≤ j := by
  have j0 : 0 < j := by linarith
  have j1 : j < 1 := by linarith
  have p : 0 ≤ (j - 0.45) * (0.55 - j) := mul_nonneg (by linarith) (by linarith)
  refine (S2_bounds j0 j1).2.trans ?_
  have : 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - j ≤ (1 + j) * (1 - j) ^ 2 / (1 - j / 3) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg p j0.le]
  linarith

lemma r2_Sb {b : ℝ} (b0 : 0 < b) (b15 : b ≤ 0.15) : ∑' i : ℕ, hc b (i + 1) / ((i:ℝ) + 1) ≤ 1.7 * b := by
  have b1 : b < 1 := by linarith
  have s := summable_hc_div b0 b1
  rw [s.tsum_eq_zero_add]
  have e : (∑' i : ℕ, hc b (i + 1 + 1) / (((i+1 : ℕ):ℝ) + 1)) = S2 b := by
    refine tsum_congr fun i => ?_
    push_cast; ring_nf
  have e1 : hc b 1 = b * (1 - (b + b ^ 2) / 2) := by
    have := hc_one b0.ne'
    rw [div_eq_iff b0.ne'] at this
    rw [this]; ring
  have h := (S2_bounds b0 b1).2
  have k : 1 + b - b ^ 2 - 1.7 * b ≤ (1 + b) * (1 - b) ^ 2 / (1 - b / 3) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg b0.le (sub_nonneg.2 b15), mul_nonneg (mul_nonneg b0.le b0.le) b0.le, b0]
  rw [e, zero_add, e1, Nat.cast_zero, zero_add, div_one]
  nlinarith only [h, k]

/-- the second channel -/
lemma r2_Kb {b h : ℝ} (b0 : 0 < b) (b15 : b ≤ 0.15) (hh : -2 < h) :
    0 ≤ h ∧ 1 - b ^ 2 - b ≤ Kbas b 0 h ∨
      h < 0 ∧ 1 - b ^ 2 + 0.7 * b - 3.4 * b / (2 + h) ≤ Kbas b 0 h := by
  have b1 : b < 1 := by linarith
  by_cases h0 : 0 ≤ h
  · refine Or.inl ⟨h0, ?_⟩
    unfold Kbas
    refine le_add_of_nonneg_right (tsum_nonneg fun i => ?_)
    have := hc_nonneg b0 b1.le (i+1)
    have : (0:ℝ) < i + 1 + 0 + h / 2 := by linarith [i.cast_nonneg (α := ℝ)]
    positivity
  · have h0' := not_le.1 h0
    refine Or.inr ⟨h0', ?_⟩
    have s := summable_hc_div b0 b1
    have D : 0 < 2 + h := by linarith
    set k := -h / (2 + h) with hk
    have k0 : 0 ≤ k := div_nonneg (by linarith) D.le
    have bd : ∀ i : ℕ, ‖hc b (i + 1) * (h / 2) / (i + 1 + 0 + h / 2)‖ ≤ hc b (i + 1) / ((i:ℝ) + 1) * k := fun i => by
      have c0 := hc_nonneg b0 b1.le (i+1)
      have i0 := i.cast_nonneg (α := ℝ)
      have p : (0:ℝ) < i + 1 + 0 + h / 2 := by linarith
      rw [norm_div, norm_mul, Real.norm_of_nonneg c0, Real.norm_of_nonpos (by linarith : h / 2 ≤ 0), Real.norm_of_nonneg p.le,
        hk, div_mul_div_comm, div_le_div_iff₀ p (mul_pos (by linarith) D)]
      have : (-(h / 2)) * (((i:ℝ) + 1) * (2 + h)) ≤ -h * (i + 1 + 0 + h / 2) := by
        nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h0'.le) i0) (neg_nonneg.2 h0'.le)]
      nlinarith only [mul_le_mul_of_nonneg_left this c0]
    have t := tsum_of_norm_bounded (s.hasSum.mul_right k) bd
    have S := r2_Sb b0 b15
    have t2 := t.trans (mul_le_mul_of_nonneg_right S k0)
    rw [Real.norm_eq_abs] at t2
    have e : 1.7 * b * k = 3.4 * b / (2 + h) - 1.7 * b := by rw [hk]; field_simp; ring
    unfold Kbas
    linarith only [(abs_le.1 t2).1, e]

lemma r2_Kv {b h v : ℝ} (b0 : 0 < b) (b15 : b ≤ 0.15) (v0 : 0.6 ≤ v) (hv : v ≤ 2 + h) (hh : -2 < h) :
    1 - b / 0.15 * (1 - min 0.8275 (1.0825 - 0.51 / v)) ≤ Kbas b 0 h := by
  have k1 : min 0.8275 (1.0825 - 0.51 / v) ≤ 0.8275 := min_le_left _ _
  have k2 : min 0.8275 (1.0825 - 0.51 / v) ≤ 1.0825 - 0.51 / v := min_le_right _ _
  have β0 : 0 ≤ b / 0.15 := by positivity
  rcases r2_Kb b0 b15 hh with ⟨-, k⟩ | ⟨-, k⟩
  · refine le_trans ?_ k
    have := mul_le_mul_of_nonneg_left (show (0.1725:ℝ) ≤ 1 - min 0.8275 (1.0825 - 0.51 / v) by linarith only [k1]) β0
    have e : b / 0.15 * 0.1725 = 1.15 * b := by ring
    nlinarith only [this, e, b0, b15, mul_nonneg b0.le (sub_nonneg.2 b15)]
  · refine le_trans ?_ k
    have e : 3.4 * b / (2 + h) ≤ 3.4 * b / v := div_le_div_of_nonneg_left (by linarith) (by linarith) hv
    have := mul_le_mul_of_nonneg_left (show -0.0825 + 0.51 / v ≤ 1 - min 0.8275 (1.0825 - 0.51 / v) by linarith only [k2]) β0
    have e2 : b / 0.15 * (-0.0825 + 0.51 / v) = -0.55 * b + 3.4 * b / v := by ring
    nlinarith only [this, e, e2, mul_nonneg b0.le (sub_nonneg.2 b15)]

lemma r2_Kv' {b h v : ℝ} (b0 : 0 < b) (b15 : b ≤ 0.15) (v0 : 0.6 ≤ v) (hv : v ≤ 2 + h) (hh : -2 < h) :
    min 0.8275 (1.0825 - 0.51 / v) ≤ Kbas b 0 h := by
  refine le_trans ?_ (r2_Kv b0 b15 v0 hv hh)
  have k1 : min 0.8275 (1.0825 - 0.51 / v) ≤ 0.8275 := min_le_left _ _
  have β1 : b / 0.15 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b15
  have := mul_le_mul_of_nonneg_right β1 (show 0 ≤ 1 - min 0.8275 (1.0825 - 0.51 / v) by linarith only [k1])
  linarith only [this]

/-- the variant used for small `Q` -/
lemma r2_Ks {b h w : ℝ} (b0 : 0 < b) (b15 : b ≤ 0.15) (w0 : 0 ≤ w) (w1 : w ≤ 1) (hv : 0.45 + w + b ≤ 2 + h) (hh : -2 < h) :
    min 0.8275 (1.0825 - 0.51 / (0.6 + w)) ≤ Kbas b 0 h := by
  rcases r2_Kb b0 b15 hh with ⟨-, k⟩ | ⟨-, k⟩
  · refine (min_le_left _ _).trans (le_trans ?_ k)
    nlinarith only [b0, b15, mul_nonneg b0.le (sub_nonneg.2 b15)]
  · refine (min_le_right _ _).trans (le_trans ?_ k)
    have V0 : 0 < 0.45 + w + b := by linarith
    have W0 : 0 < 0.6 + w := by linarith
    have e : 3.4 * b / (2 + h) ≤ 3.4 * b / (0.45 + w + b) := div_le_div_of_nonneg_left (by linarith) V0 hv
    have m : 1.0825 - 0.51 / (0.6 + w) ≤ 1 - b ^ 2 + 0.7 * b - 3.4 * b / (0.45 + w + b) := by
      have i : (1 - b ^ 2 + 0.7 * b - 3.4 * b / (0.45 + w + b)) - (1.0825 - 0.51 / (0.6 + w))
          = (0.15 - b) * (3.4 * (0.45 + w) - (0.55 - b) * ((0.45 + w + b) * (0.6 + w))) / ((0.45 + w + b) * (0.6 + w)) := by
        field_simp; ring
      have p : (0.55 - b) * ((0.45 + w + b) * (0.6 + w)) ≤ 3.4 * (0.45 + w) := by
        have h1 : (0.45 + w + b) * (0.6 + w) ≤ (0.6 + w) * (0.6 + w) :=
          mul_le_mul_of_nonneg_right (by linarith) W0.le
        have h2 := mul_le_mul (show 0.55 - b ≤ 0.55 by linarith) h1 (mul_pos V0 W0).le (by norm_num)
        nlinarith only [h2, w0, w1, mul_nonneg w0 (sub_nonneg.2 w1)]
      have := div_nonneg (mul_nonneg (sub_nonneg.2 b15) (sub_nonneg.2 p)) (mul_pos V0 W0).le
      linarith only [this, i]
    linarith only [m, e]

lemma r2_mono {q r c : ℝ} (q0 : 0 ≤ q) (qr : q ≤ r) (r1 : r ≤ 0.75) (c1 : 1.1 ≤ c) :
    q ^ 2 * (c - 0.887 * q) ≤ r ^ 2 * (c - 0.887 * r) := by
  have q1 : q ≤ 0.75 := qr.trans r1
  have r0 := q0.trans qr
  have : 0 ≤ c * (r + q) - 0.887 * (r ^ 2 + r * q + q ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right c1 (add_nonneg r0 q0)
    nlinarith only [h1, mul_nonneg r0 (sub_nonneg.2 r1), mul_nonneg q0 (sub_nonneg.2 q1), mul_nonneg q0 (sub_nonneg.2 r1), q0, r0]
  nlinarith only [mul_nonneg (sub_nonneg.2 qr) this]

lemma r2_b1 {t : ℝ} (h1 : 0.8394 ≤ t) (h2 : t ≤ 0.891) :
    0 < 0.225 - 0.62218 * (t ^ 6 * (1.399 - 0.887 * t ^ 3))
      + 0.42 * ((22 * t ^ 6 - 2) / 9) * (0.7218 * t ^ 6 - 0.5 * t ^ 4) := by
  have p : 0 ≤ (t - 0.8394) * (0.891 - t) := mul_nonneg (by linarith) (by linarith)
  have t0 : 0 ≤ t := by linarith
  nlinarith [mul_nonneg p (pow_nonneg t0 2), mul_nonneg p (pow_nonneg t0 4), mul_nonneg p (pow_nonneg t0 7),
    mul_nonneg p (pow_nonneg t0 10), p, pow_le_pow_left₀ t0 h2 3, pow_le_pow_left₀ t0 h2 6]

set_option maxHeartbeats 400000 in
/-- the sign after all the profile facts -/
lemma r2_E {a b Q t w P S x y K d L : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (b0 : 0 < b) (b15 : b ≤ 0.15)
    (t0 : 0 < t) (eQ : Q = t ^ 6) (ed : d = a - b) (w0 : 0 ≤ w) (w1 : w ≤ 1) (P0 : 0 ≤ P)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (ex : x ^ 2 = d) (ey : y ^ 2 = S) (S0 : 0.775 * Q ≤ S) (S1 : S ≤ 0.903 * Q)
    (L1 : 1.86 ≤ L) (L2 : 0.5 ≤ a → L = 2) (QL : L * Q ≤ 1)
    (Pz : w * t ^ 2 ≤ P) (Pa : w * Q ^ (b / a) ≤ P) (Pl : 0.42 * Q * (L * Q) ^ ((11:ℝ)/9) ≤ P)
    (Ks : Q ≤ 0.1 → min 0.8275 (1.0825 - 0.51 / (0.6 + w)) ≤ K)
    (Kv : ∀ v : ℝ, 0.6 ≤ v → v ≤ 0.45 + 1.3 * t ^ 3 + Q / (2.144 - Q) * (1 - w) + w →
      1 - b / 0.15 * (1 - min 0.8275 (1.0825 - 0.51 / v)) ≤ K) :
    0 < (x - y) ^ 2 + (1 - a) / 2 - a / 0.884 * Q * (1.564 - 0.887 * t ^ 3 - 1.1 * b) + K * P - w / 2 := by
  have Q0 : 0 < Q := by rw [eQ]; positivity
  have a0 : 0 < a := by linarith
  have Q54 : Q ≤ 0.5377 := by
    have := mul_le_mul_of_nonneg_right L1 Q0.le
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = t ^ 3 := ⟨_, rfl⟩
  rw [← hq]
  rw [← hq] at Kv
  have q0 : 0 ≤ q := by rw [hq]; exact pow_nonneg t0.le 3
  have eq2 : q ^ 2 = Q := by rw [eQ, hq]; ring
  obtain ⟨z, hz⟩ : ∃ z, z = t ^ 2 := ⟨_, rfl⟩
  rw [← hz] at Pz
  have z0 : 0 ≤ z := by rw [hz]; exact pow_nonneg t0.le 2
  have ez : z ^ 3 = Q := by rw [eQ, hz]; ring
  have qle : ∀ r : ℝ, 0 ≤ r → Q ≤ r ^ 2 → q ≤ r := fun r r0 h => by
    rw [← eq2] at h; exact (sq_le_sq₀ q0 r0).1 h
  have qge : ∀ r : ℝ, r ^ 2 ≤ Q → r ≤ q := fun r h => by
    rw [← eq2] at h; exact le_of_pow_le_pow_left₀ two_ne_zero q0 h
  have zge : ∀ r : ℝ, r ^ 3 ≤ Q → r ≤ z := fun r h => by
    rw [← ez] at h; exact le_of_pow_le_pow_left₀ three_ne_zero z0 h
  have zle : ∀ r : ℝ, 0 ≤ r → Q ≤ r ^ 3 → z ≤ r := fun r r0 h => by
    rw [← ez] at h; exact le_of_pow_le_pow_left₀ three_ne_zero r0 h
  have cost : ∀ c : ℝ, 0 ≤ c - 0.887 * q → a / 0.884 * Q * (c - 0.887 * q) ≤ 0.62218 * (q ^ 2 * (c - 0.887 * q)) := by
    intro c hc0
    rw [eq2, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by norm_num)]; linarith) (mul_nonneg Q0.le hc0)
  have q74 : q ≤ 0.7334 := qle _ (by norm_num) (Q54.trans (by norm_num))
  have xl : 0.5477 ≤ x := by
    refine le_of_pow_le_pow_left₀ two_ne_zero x0 ?_
    rw [ex, ed]; linarith
  have gain : ∀ Y : ℝ, 0 ≤ Y → Y ≤ 0.5477 → 0.903 * Q ≤ Y ^ 2 → (0.5477 - Y) ^ 2 ≤ (x - y) ^ 2 := by
    intro Y Y0 Y1 h
    have : y ≤ Y := (sq_le_sq₀ y0 Y0).1 (by rw [ey]; exact S1.trans h)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have KPz : ∀ k : ℝ, 0 ≤ k → k ≤ K → k * z * w ≤ K * P := fun k k0 hk => by
    refine le_trans (le_of_eq (by ring)) (mul_le_mul hk Pz (mul_nonneg w0 z0) (k0.trans hk))
  have nn : 0 ≤ 1.564 - 0.887 * q - 1.1 * b := by linarith
  have cost0 : a / 0.884 * Q * (1.564 - 0.887 * q - 1.1 * b) ≤ a / 0.884 * Q * (1.564 - 0.887 * q) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (div_nonneg a0.le (by norm_num)) Q0.le)
  have Kpos : ∀ v : ℝ, 0.6 ≤ v → 0 < min 0.8275 (1.0825 - 0.51 / v) := fun v v0 => by
    refine lt_min (by norm_num) ?_
    have : 0.51 / v ≤ 0.51 / 0.6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) v0
    linarith [show (0.51:ℝ) / 0.6 = 0.85 by norm_num]
  have R0 : ∀ r : ℝ, r * (2.144 - Q) ≤ Q → r ≤ Q / (2.144 - Q) := fun r h =>
    (le_div_iff₀ (by linarith)).2 h
  have β1 : b / 0.15 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b15
  have β0 : 0 ≤ b / 0.15 := by positivity
  have Kv' : ∀ v : ℝ, 0.6 ≤ v → v ≤ 0.45 + 1.3 * q + Q / (2.144 - Q) * (1 - w) + w →
      min 0.8275 (1.0825 - 0.51 / v) ≤ K := fun v v0 hv => by
    refine le_trans ?_ (Kv v v0 hv)
    have k1 : min 0.8275 (1.0825 - 0.51 / v) ≤ 0.8275 := min_le_left _ _
    have := mul_le_mul_of_nonneg_right β1 (show 0 ≤ 1 - min 0.8275 (1.0825 - 0.51 / v) by linarith only [k1])
    linarith only [this]
  have row : ∀ ql r0 c e : ℝ, 0 ≤ ql → ql ^ 2 ≤ Q → 0 ≤ r0 → r0 * (2.144 - Q) ≤ Q → c ≤ 0.45 + 1.3 * ql + r0 → e = 1 - r0 →
      c + e * w ≤ 0.45 + 1.3 * q + Q / (2.144 - Q) * (1 - w) + w := by
    intro ql r0 c e l0 l1 r00 r01 hc0 he
    have := qge ql l1
    have := mul_le_mul_of_nonneg_right (R0 r0 r01) (sub_nonneg.2 w1)
    rw [he]; nlinarith only [this, hc0, ‹ql ≤ q›]
  rcases le_or_gt Q 0.1 with Q1 | Q1
  · have q32 : q ≤ 0.3163 := qle _ (by norm_num) (Q1.trans (by norm_num))
    have z47 : z ≤ 0.465 := zle _ (by norm_num) (Q1.trans (by norm_num))
    have g := gain (0.9503 * q) (by linarith) (by linarith) (by rw [mul_pow, eq2]; nlinarith only [Q0])
    have W0 : 0 < 0.6 + w := by linarith
    have KP := KPz _ (Kpos (0.6 + w) (by linarith)).le (Ks Q1)
    have loss : w / 2 - min 0.8275 (1.0825 - 0.51 / (0.6 + w)) * z * w ≤ 0.5 - 0.76 * z := by
      rcases min_cases (0.8275:ℝ) (1.0825 - 0.51 / (0.6 + w)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · have := mul_le_mul_of_nonneg_left w1 (show 0 ≤ 0.5 - 0.8275 * z by linarith)
        nlinarith only [this, z0]
      · have i : (0.5 - 0.76 * z) - (w / 2 - (1.0825 - 0.51 / (0.6 + w)) * z * w)
            = ((0.5 - 0.76 * z - w / 2 + 1.0825 * z * w) * (0.6 + w) - 0.51 * z * w) / (0.6 + w) := by
          field_simp; ring
        have : 0 ≤ (0.5 - 0.76 * z - w / 2 + 1.0825 * z * w) * (0.6 + w) - 0.51 * z * w := by
          nlinarith only [mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 z47), mul_nonneg (mul_nonneg w0 z0) (sub_nonneg.2 w1),
            mul_nonneg w0 (sub_nonneg.2 w1), mul_nonneg z0 (sub_nonneg.2 w1), w0, w1, z0, z47]
        have := div_nonneg this W0.le
        linarith only [this, i]
    have c := cost 1.564 (by linarith)
    have c' : 0.62218 * (q ^ 2 * (1.564 - 0.887 * q)) ≤ 0.98 * q ^ 2 := by
      nlinarith only [mul_nonneg (sq_nonneg q) q0, sq_nonneg q]
    have main : 0 < (0.5477 - 0.9503 * q) ^ 2 + 0.225 - 0.98 * q ^ 2 - 0.5 + 0.76 * z := by
      have hq3 : q = t ^ 3 := hq
      have hz2 : z = t ^ 2 := hz
      have t7 : t ≤ 0.69 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [← hz2]; linarith only [z47])
      rw [hq3, hz2]
      have c1 := pow_le_pow_left₀ t0.le t7 4
      have c2 : 0 ≤ 0.76 - 1.041 * t - 0.077 * t ^ 4 := by
        have : (0.69:ℝ) ^ 4 = 0.22667121 := by norm_num
        linarith only [c1, this, t7]
      have := mul_nonneg (pow_nonneg t0.le 2) c2
      nlinarith only [this, pow_nonneg t0.le 3]
    linarith only [g, KP, loss, c, c', main, cost0, h2]
  have z46 : 0.464 ≤ z := zge _ (le_trans (by norm_num) Q1.le)
  have q316 : 0.316 ≤ q := qge _ (le_trans (by norm_num) Q1.le)
  rcases le_or_gt Q 0.35 with Q3 | Q3
  swap
  · have q59 : 0.5916 ≤ q := qge _ (le_trans (by norm_num) Q3.le)
    have tl : 0.8394 ≤ t := le_of_pow_le_pow_left₀ (n := 6) (by norm_num) t0.le (by rw [← eQ]; exact le_trans (by norm_num) Q3.le)
    have z70 : 0.7045 ≤ z := by rw [hz]; nlinarith only [tl]
    have R35 : (0.195:ℝ) ≤ Q / (2.144 - Q) := R0 _ (by linarith)
    have K1 := Kv 1.414 (by norm_num) (by
      have := mul_le_mul_of_nonneg_right R35 (sub_nonneg.2 w1)
      linarith only [this, q59, w0])
    have e7 : min (0.8275:ℝ) (1.0825 - 0.51 / 1.414) = 1.0825 - 0.51 / 1.414 := min_eq_right (by norm_num)
    have K2 : 1 - b / 0.15 * 0.2782 ≤ K := by
      refine le_trans ?_ K1
      rw [e7]
      have := mul_le_mul_of_nonneg_left (show 1 - (1.0825 - 0.51 / 1.414) ≤ (0.2782:ℝ) by norm_num) β0
      linarith only [this]
    have Qb0 : 0 < Q ^ (b / a) := rpow_pos_of_pos Q0 _
    have inv : 1 ≤ (1 / z) ^ (b / 0.15) * Q ^ (b / a) := by
      have zi : 1 / z = Q ^ (-(1:ℝ)/3) := by
        rw [← ez, ← rpow_natCast z 3, ← rpow_mul z0]
        norm_num [rpow_neg_one]
      rw [zi, ← rpow_mul Q0.le, ← rpow_add Q0]
      refine one_le_rpow_of_pos_of_le_one_of_nonpos Q0 (by linarith) ?_
      have : b / a ≤ b / 0.45 := div_le_div_of_nonneg_left b0.le (by norm_num) h1
      have e : -(1:ℝ)/3 * (b / 0.15) = -(b / 0.45) := by ring
      linarith only [this, e]
    have bern : (1 / z) ^ (b / 0.15) ≤ 1 + b / 0.15 * (1 / z - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := 1 / z - 1) (by
        have : 0 ≤ 1 / z := by positivity
        linarith) β0 β1
      rwa [add_sub_cancel] at this
    obtain ⟨β, hβ⟩ : ∃ x, x = b / 0.15 := ⟨_, rfl⟩
    rw [← hβ] at K2 bern inv β0 β1
    obtain ⟨κ, hκ⟩ : ∃ x, x = (1 - β) * 0.5 + β * (0.7218 - 0.5 / z) := ⟨_, rfl⟩
    have zz : 0.5 / z ≤ 0.7098 := by rw [div_le_iff₀ (by linarith)]; linarith only [z70]
    have κ0 : 0 ≤ κ := by
      rw [hκ]; exact add_nonneg (mul_nonneg (by linarith only [β1]) (by norm_num)) (mul_nonneg β0 (by linarith only [zz]))
    have KP : P * κ ≤ K * P - w / 2 := by
      have h1' : w ≤ P * (1 + β * (1 / z - 1)) := by
        have a1 := mul_le_mul_of_nonneg_left inv w0
        have a2 := mul_le_mul_of_nonneg_right Pa (rpow_nonneg (show 0 ≤ 1 / z by positivity) β)
        have a3 := mul_le_mul_of_nonneg_left bern P0
        nlinarith only [a1, a2, a3]
      have h2' := mul_le_mul_of_nonneg_right K2 P0
      have e : P * κ = (1 - β * 0.2782) * P - P * (1 + β * (1 / z - 1)) / 2 := by rw [hκ]; ring
      linarith only [h1', h2', e]
    have LQ0 : 0 < L * Q := mul_pos (by linarith) Q0
    have bn : 1 + (11/9) * (L * Q - 1) ≤ (L * Q) ^ ((11:ℝ)/9) := by
      have := one_add_mul_self_le_rpow_one_add (s := L * Q - 1) (by linarith) (p := 11/9) (by norm_num)
      rwa [add_sub_cancel] at this
    have PX : ∀ X : ℝ, X ≤ 1 + (11/9) * (L * Q - 1) → 0.42 * Q * X ≤ P := fun X hX =>
      (mul_le_mul_of_nonneg_left (hX.trans bn) (by positivity)).trans Pl
    have eβ : 1.1 * b = 0.165 * β := by rw [hβ]; ring
    suffices main : 0 < (1 - a) / 2 - a / 0.884 * Q * (1.564 - 0.887 * q - 0.165 * β) + P * κ by
      rw [eβ]; linarith only [main, KP, sq_nonneg (x - y)]
    have lin : ∀ A C0 C1 X : ℝ, 0 < A - C0 + X * 0.5 → 0 < A - C1 + X * (0.7218 - 0.5 / z) →
        0 < A - ((1 - β) * C0 + β * C1) + X * κ := by
      intro A C0 C1 X p0 p1
      have e : A - ((1 - β) * C0 + β * C1) + X * κ
          = (1 - β) * (A - C0 + X * 0.5) + β * (A - C1 + X * (0.7218 - 0.5 / z)) := by rw [hκ]; ring
      rw [e]
      rcases eq_or_lt_of_le β1 with h | h
      · rw [h]; simpa using p1
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) p0) (mul_nonneg β0 p1.le)
    have esp : a / 0.884 * Q * (1.564 - 0.887 * q - 0.165 * β)
        = (1 - β) * (a / 0.884 * Q * (1.564 - 0.887 * q)) + β * (a / 0.884 * Q * (1.399 - 0.887 * q)) := by ring
    rw [esp]
    have κ1 : 0 ≤ 0.7218 - 0.5 / z := by linarith only [zz]
    rcases le_total a 0.5 with ha | ha
    · have PL : 0.07 ≤ P := by
        have LQ6 : 0.651 ≤ L * Q := by
          have := mul_le_mul L1 Q3.le (by norm_num) (by linarith)
          linarith only [this]
        have := PX 0.573 (by linarith only [LQ6])
        linarith only [this, Q3]
      have c5 : ∀ c : ℝ, 1.1 ≤ c → 0 ≤ c - 0.887 * q → a / 0.884 * Q * (c - 0.887 * q) ≤ 0.5657 * (0.7334 ^ 2 * (c - 0.887 * 0.7334)) := by
        intro c c1 c0
        have m := r2_mono q0 q74 (by norm_num) c1
        rw [eq2] at m
        rw [mul_assoc]
        exact mul_le_mul (by rw [div_le_iff₀ (by norm_num)]; linarith) m (mul_nonneg Q0.le c0) (by norm_num)
      have c0 := c5 1.564 (by norm_num) (by linarith)
      have c1 := c5 1.399 (by norm_num) (by linarith)
      refine lin _ _ _ _ ?_ ?_
      · linarith only [c0, ha, PL]
      · have := mul_nonneg P0 κ1
        linarith only [c1, ha, this]
    · have eL := L2 ha
      have Q5 : Q ≤ 0.5 := by rw [eL] at QL; linarith only [QL]
      have PQ : 0.42 * Q * ((22 * Q - 2) / 9) ≤ P := PX _ (by rw [eL]; linarith only)
      have X0 : 0 ≤ (22 * Q - 2) / 9 := by linarith only [Q3]
      have q71 : q ≤ 0.7072 := qle _ (by norm_num) (Q5.trans (by norm_num))
      have c0 := cost 1.564 (by linarith)
      have c1 := cost 1.399 (by linarith)
      refine lin _ _ _ _ ?_ ?_
      · have m : 0 < 0.225 - 0.62218 * (q ^ 2 * (1.564 - 0.887 * q)) + 0.42 * q ^ 2 * ((22 * q ^ 2 - 2) / 9) * 0.5 := by
          have p := mul_nonneg (sub_nonneg.2 q59) (sub_nonneg.2 q71)
          nlinarith only [p, q59, q71, mul_nonneg p q0, mul_nonneg p (sq_nonneg q)]
        rw [eq2] at m c0
        have := mul_le_mul_of_nonneg_right PQ (by norm_num : (0:ℝ) ≤ 0.5)
        linarith only [m, c0, this, h2]
      · have th : t ≤ 0.891 := le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) (by rw [← eQ]; exact Q5.trans (by norm_num))
        have m := r2_b1 tl th
        have e1 : t ^ 6 * (1.399 - 0.887 * t ^ 3) = q ^ 2 * (1.399 - 0.887 * q) := by rw [hq]; ring
        have e2 : 0.42 * ((22 * t ^ 6 - 2) / 9) * (0.7218 * t ^ 6 - 0.5 * t ^ 4)
            = 0.42 * Q * ((22 * Q - 2) / 9) * (0.7218 - 0.5 / z) := by
          have := t0.ne'
          rw [eQ, hz]; field_simp
        rw [e1, e2] at m
        have := mul_le_mul_of_nonneg_right PQ κ1
        linarith only [m, c1, this, h2]
  have c3 : 0 ≤ 1.564 - 0.887 * q := by linarith
  have c := cost 1.564 c3
  have rows : ∀ Qr r Y zl c0 e l g kap : ℝ, Q ≤ Qr → 0 ≤ r → r ≤ 0.75 → Qr ≤ r ^ 2 → 0 ≤ Y → Y ≤ 0.5477 → 0.903 * Qr ≤ Y ^ 2 →
      g ≤ (0.5477 - Y) ^ 2 → 0 ≤ zl → zl ≤ z → 0.6 ≤ c0 → 0 ≤ e → c0 + e * w ≤ 0.45 + 1.3 * q + Q / (2.144 - Q) * (1 - w) + w →
      w / 2 - min 0.8275 (1.0825 - 0.51 / (c0 + e * w)) * zl * w ≤ l →
      0.62218 * (r ^ 2 * (1.564 - 0.887 * r)) ≤ kap → l + kap < g + 0.225 →
      0 < (x - y) ^ 2 + (1 - a) / 2 - a / 0.884 * Q * (1.564 - 0.887 * q - 1.1 * b) + K * P - w / 2 := by
    intro Qr r Y zl c0 e l g kap hQ r0 r1 hr Y0 Y1 hY hg zl0 hzl c06 e0 hv hl hk fin
    have v6 : 0.6 ≤ c0 + e * w := le_add_of_le_of_nonneg c06 (mul_nonneg e0 w0)
    have G := gain Y Y0 Y1 (le_trans (by linarith only [hQ]) hY)
    have KP := KPz _ (Kpos _ v6).le (Kv' _ v6 hv)
    have KP' : min 0.8275 (1.0825 - 0.51 / (c0 + e * w)) * zl * w ≤ K * P :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzl (Kpos _ v6).le) w0) KP
    have m := r2_mono q0 (qle r r0 (hQ.trans hr)) r1 (by norm_num : (1.1:ℝ) ≤ 1.564)
    linarith only [G, hg, KP', hl, c, m, hk, fin, cost0, h2]
  have lossq : ∀ zl c0 e l : ℝ, 0 ≤ zl → 0.6 ≤ c0 → 0 ≤ e → 0 ≤ l →
      (0.5 - 0.8275 * zl) * w ≤ l →
      0 ≤ (l - w / 2 + 1.0825 * zl * w) * (c0 + e * w) - 0.51 * zl * w →
      w / 2 - min 0.8275 (1.0825 - 0.51 / (c0 + e * w)) * zl * w ≤ l := by
    intro zl c0 e l zl0 c06 e0 l0 cap main
    have V : 0 < c0 + e * w := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg e0 w0)
    rcases min_cases (0.8275:ℝ) (1.0825 - 0.51 / (c0 + e * w)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith only [cap]
    · have i : l - (w / 2 - (1.0825 - 0.51 / (c0 + e * w)) * zl * w)
          = ((l - w / 2 + 1.0825 * zl * w) * (c0 + e * w) - 0.51 * zl * w) / (c0 + e * w) := by
        have := V.ne'
        field_simp; ring
      have := div_nonneg main V.le
      linarith only [this, i]
  rcases le_or_gt Q 0.15 with Q4 | Q4
  · refine rows 0.15 0.3874 0.3681 0.464 0.86 1 0.126 0.032 0.12 Q4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) z46 (by norm_num) (by norm_num)
      (row 0.316 0 _ _ (by norm_num) (le_trans (by norm_num) Q1.le) le_rfl (by linarith) (by norm_num) (by norm_num))
      (lossq _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [w1, w0]) ?_)
      (by norm_num) (by norm_num)
    nlinarith only [w0, w1, mul_nonneg w0 (sub_nonneg.2 w1)]
  rcases le_or_gt Q 0.23 with Q5 | Q5
  · have z53 : 0.531 ≤ z := zge _ (le_trans (by norm_num) Q4.le)
    refine rows 0.23 0.4796 0.4558 0.531 1.028 0.925 0.066 0.008 0.165 Q5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z53 (by norm_num) (by norm_num)
      (row 0.387 0.075 _ _ (by norm_num) (le_trans (by norm_num) Q4.le) (by norm_num) (by linarith) (by norm_num) (by norm_num))
      (lossq _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [w1, w0]) ?_)
      (by norm_num) (by norm_num)
    nlinarith only [w0, w1, sq_nonneg (w - 0.96)]
  · have z61 : 0.612 ≤ z := zge _ (le_trans (by norm_num) Q5.le)
    have hv := row 0.4795 0.12 1.193 0.88 (by norm_num) (le_trans (by norm_num) Q5.le) (by norm_num) (by linarith)
      (by norm_num) (by norm_num)
    have V : (0.6:ℝ) ≤ 1.193 + 0.88 * w := by linarith
    have K1 := Kv _ V hv
    have loss : w / 2 - min 0.8275 (1.0825 - 0.51 / (1.193 + 0.88 * w)) * 0.612 * w ≤ 0.018 := by
      refine lossq _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [w1, w0]) ?_
      nlinarith only [w0, w1, sq_nonneg (w - 0.36)]
    obtain ⟨k, hk⟩ : ∃ x, x = min (0.8275:ℝ) (1.0825 - 0.51 / (1.193 + 0.88 * w)) := ⟨_, rfl⟩
    rw [← hk] at K1 loss
    have k0 : 0 < k := hk ▸ Kpos _ V
    have k1 : k ≤ 0.8275 := hk ▸ min_le_left _ _
    have KP : w / 2 - K * P ≤ 0.018 * (b / 0.15) := by
      have Kk : 0 ≤ 1 - b / 0.15 * (1 - k) := by
        have := mul_le_mul_of_nonneg_right β1 (show 0 ≤ 1 - k by linarith only [k1])
        linarith only [this, k0]
      have KP0 := KPz _ Kk K1
      have a1 : w / 2 - 0.612 * w ≤ 0 := by linarith only [w0]
      have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z61 w0)
        (show 0 ≤ 1 - b / 0.15 * (1 - k) from Kk)
      have s1 := mul_le_mul_of_nonneg_left loss β0
      have s2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 β1) a1
      nlinarith only [KP0, m, s1, s2]
    have G : 0.00988 - 0.1 * b ≤ (x - y) ^ 2 := by
      have t9 : 0.1 * x ^ 2 - y ^ 2 / 9 ≤ (x - y) ^ 2 := by nlinarith only [sq_nonneg (9 * x - 10 * y)]
      rw [ex, ey] at t9
      linarith only [t9, S1, Q3, ed, h1]
    have C3 : a / 0.884 * Q * (1.564 - 0.887 * q - 1.1 * b) ≤ 0.22637 - 0.2395 * b := by
      have q6 : q ≤ 0.5917 := qle _ (by norm_num) (Q3.trans (by norm_num))
      have m := r2_mono q0 q6 (by norm_num) (show 1.1 ≤ 1.564 - 1.1 * b by linarith)
      have c' := cost (1.564 - 1.1 * b) (by linarith)
      have e : 1.564 - 1.1 * b - 0.887 * q = 1.564 - 0.887 * q - 1.1 * b := by ring
      rw [e] at c' m
      have m2 : 0.62218 * ((0.5917:ℝ) ^ 2 * (1.564 - 1.1 * b - 0.887 * 0.5917)) ≤ 0.22637 - 0.2395 * b := by
        ring_nf; norm_num; linarith only [b0, b15]
      linarith only [c', mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 0.62218), m2]
    have eβ : 0.018 * (b / 0.15) = 0.12 * b := by ring
    linarith only [G, C3, KP, eβ, h2, b0]

lemma r2_loss {J d γ B : ℝ} (J0 : 0.573 ≤ J) (J1 : J ≤ 0.674) (d0 : 0.3 ≤ d) (d1 : d ≤ 0.55) (g0 : 0 ≤ γ) (g1 : γ ≤ 0.5)
    (hB : d ≤ 0.4 ∧ B = 0.87 - 0.36 * γ ∨ 0.4 ≤ d ∧ B = 0.87 + 0.96 * (d - 0.4) - 0.36 * γ) :
    PSD 0.50 0.62 0.56 γ ((1 - d - 0.50 - 0.56) / 2) ((-(J * (1 + d)) - 0.62 + 0.56) / 2) (B - 1 + J) := by
  have seg : ∀ d' B0 B5 : ℝ,
      PSD 0.50 0.62 0.56 0 ((1 - d' - 0.50 - 0.56) / 2) ((-(0.573 * (1 + d')) - 0.62 + 0.56) / 2) (B0 - 1 + 0.573) →
      PSD 0.50 0.62 0.56 0 ((1 - d' - 0.50 - 0.56) / 2) ((-(0.674 * (1 + d')) - 0.62 + 0.56) / 2) (B0 - 1 + 0.674) →
      PSD 0.50 0.62 0.56 0.5 ((1 - d' - 0.50 - 0.56) / 2) ((-(0.573 * (1 + d')) - 0.62 + 0.56) / 2) (B5 - 1 + 0.573) →
      PSD 0.50 0.62 0.56 0.5 ((1 - d' - 0.50 - 0.56) / 2) ((-(0.674 * (1 + d')) - 0.62 + 0.56) / 2) (B5 - 1 + 0.674) →
      PSD 0.50 0.62 0.56 γ ((1 - d' - 0.50 - 0.56) / 2) ((-(J * (1 + d')) - 0.62 + 0.56) / 2)
        (B0 + (B5 - B0) * (2 * γ) - 1 + J) := by
    intro d' B0 B5 p1 p2 p3 p4
    obtain ⟨s, hs⟩ : ∃ s, s = (J - 0.573) / 0.101 := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [J0]) (by norm_num)
    have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith only [J1]
    have eJ : J = 0.573 + 0.101 * s := by rw [hs]; ring
    have q0 : PSD 0.50 0.62 0.56 0 ((1 - d' - 0.50 - 0.56) / 2) ((-(J * (1 + d')) - 0.62 + 0.56) / 2) (B0 - 1 + J) :=
      PSD_seg s0 s1 p1 p2 (by ring) (by ring) (by rw [eJ]; ring) (by rw [eJ]; ring)
    have q5 : PSD 0.50 0.62 0.56 0.5 ((1 - d' - 0.50 - 0.56) / 2) ((-(J * (1 + d')) - 0.62 + 0.56) / 2) (B5 - 1 + J) :=
      PSD_seg s0 s1 p3 p4 (by ring) (by ring) (by rw [eJ]; ring) (by rw [eJ]; ring)
    exact PSD_seg (t := 2 * γ) (by linarith only [g0]) (by linarith only [g1]) q0 q5 (by ring) (by ring) (by ring) (by ring)
  have corner : ∀ γ' U V L : ℝ, 0 < 0.50 * (1 - γ') →
      0 < 0.50 * (1 - γ') * (0.62 * (1 + γ')) - (0.56 * γ') ^ 2 →
      0.62 * (1 + γ') * U ^ 2 + 0.50 * (1 - γ') * V ^ 2 - 2 * (0.56 * γ') * U * V
        ≤ L * (0.50 * (1 - γ') * (0.62 * (1 + γ')) - (0.56 * γ') ^ 2) → PSD 0.50 0.62 0.56 γ' U V L :=
    fun _ _ _ _ a b c => PSD_of_num a b c
  have c3 := seg 0.3 0.87 0.69 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have c4 := seg 0.4 0.87 0.69 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have c5 := seg 0.55 1.014 0.834 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  rcases hB with ⟨h, e⟩ | ⟨h, e⟩
  · obtain ⟨s, hs⟩ : ∃ s, s = (d - 0.3) / 0.1 := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [d0]) (by norm_num)
    have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith only [h]
    have ed : d = 0.3 + 0.1 * s := by rw [hs]; ring
    exact PSD_seg s0 s1 c3 c4 (by ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [e]; ring)
  · obtain ⟨s, hs⟩ : ∃ s, s = (d - 0.4) / 0.15 := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [h]) (by norm_num)
    have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith only [d1]
    have ed : d = 0.4 + 0.15 * s := by rw [hs]; ring
    exact PSD_seg s0 s1 c4 c5 (by ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [e, ed]; ring)

/-- first channel: the loss is at most `F_b` -/
lemma r2_Ka {a b d γ q : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (b0 : 0 < b) (b15 : b ≤ 0.15) (ed : d = a - b)
    (d0 : 0.3 ≤ d) (g0 : 0 ≤ γ) (g1 : γ ≤ 0.5) (q0 : 0 ≤ q) (q1 : q ≤ 0.735) (gl : 0.775 * d * q ^ 2 ≤ γ ^ 2) :
    1 - a ^ 2 - a * (1.564 - 0.887 * q - 1.1 * b) ≤ Kpar a d 0.50 0.62 0.56 (2 * γ - 2 * d) := by
  have a0 : 0 < a := by linarith only [h1]
  have a1 : a < 1 := by linarith only [h2]
  have d1 : d ≤ 0.55 := by linarith only [ed, h2, b0]
  have eγ : d + (2 * γ - 2 * d) / 2 = γ := by ring
  have e1 := hc_one a0.ne'
  have J0 : 0.573 ≤ hc a 1 / a := by
    rw [e1]; nlinarith only [pow_le_pow_left₀ a0.le h2 2, h2]
  have J1 : hc a 1 / a ≤ 0.674 := by
    rw [e1]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.45) h1 2, h1]
  obtain ⟨B, hB, eB⟩ : ∃ B, (d ≤ 0.4 ∧ B = 0.87 - 0.36 * γ ∨ 0.4 ≤ d ∧ B = 0.87 + 0.96 * (d - 0.4) - 0.36 * γ) ∧
      (B ≤ 0.87 - 0.36 * γ ∧ d ≤ 0.4 ∨ B ≤ 0.87 + 0.96 * (d - 0.4) - 0.36 * γ ∧ 0.4 ≤ d) := by
    rcases le_total d 0.4 with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩, Or.inl ⟨le_rfl, h⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩, Or.inr ⟨le_rfl, h⟩⟩
  have D : 0 < 0.50 * (1 - γ) * (0.62 * (1 + γ)) - (0.56 * γ) ^ 2 := by
    nlinarith only [pow_le_pow_left₀ g0 g1 2]
  have hl : loss a d γ 0.50 0.62 0.56 ≤ B - 1 + hc a 1 / a :=
    loss_le D (r2_loss J0 J1 d0 d1 g0 g1 hB)
  have tail : -(a * max (d - γ) 0) ≤ ∑' i : ℕ, hc a (i + 2) * ((2 * γ - 2 * d) / 2) / (i + 2 + d + (2 * γ - 2 * d) / 2) := by
    have e : (fun i : ℕ => hc a (i + 2) * ((2 * γ - 2 * d) / 2) / (i + 2 + d + (2 * γ - 2 * d) / 2))
        = fun i : ℕ => hc a (i + 2) * (γ - d) / (i + 2 + γ) := by
      funext i
      rw [show (2 * γ - 2 * d) / 2 = γ - d by ring, show (i:ℝ) + 2 + d + (γ - d) = i + 2 + γ by ring]
    rw [e]
    have S := r2_S2a h1 h2
    have m0 : 0 ≤ max (d - γ) 0 := le_max_right _ _
    rcases le_total d γ with h | h
    · refine le_trans (neg_nonpos.2 (mul_nonneg a0.le m0)) (tsum_nonneg fun i => ?_)
      have := hc_nonneg a0 a1.le (i+2)
      have : (0:ℝ) < i + 2 + γ := by linarith [i.cast_nonneg (α := ℝ)]
      have : 0 ≤ γ - d := by linarith only [h]
      positivity
    · have t := T2_neg (j := a) (x := γ - d) (γ := γ) (g := 0) a0 a1 (by linarith only [h]) le_rfl one_pos (by linarith only [g0])
      refine le_trans ?_ t
      rw [max_eq_left (by linarith only [h] : 0 ≤ d - γ)]
      have e2 : (hc a 2 / 2 / (1 - 0 / 2) + (S2 a - hc a 2 / 2) / (1 - 0 / 3)) * (γ - d) = -(S2 a * (d - γ)) := by ring
      rw [e2]
      exact neg_le_neg (mul_le_mul_of_nonneg_right S (by linarith only [h]))
  -- the scalar bound
  obtain ⟨g, hg⟩ : ∃ g, g = sqrt d := ⟨_, rfl⟩
  have g2 : g ^ 2 = d := by rw [hg]; exact sq_sqrt (by linarith only [d0])
  have gn : 0 ≤ g := by rw [hg]; exact sqrt_nonneg _
  have gγ : 0.8803 * g * q ≤ γ := by
    refine (sq_le_sq₀ (by positivity) g0).1 (le_trans ?_ gl)
    rw [mul_pow, mul_pow, g2]
    nlinarith only [mul_nonneg (show 0 ≤ d by linarith only [d0]) (sq_nonneg q)]
  have gl1 : 0.5477 ≤ g := le_of_pow_le_pow_left₀ two_ne_zero gn (by rw [g2]; linarith only [d0])
  have F : B + max (d - γ) 0 ≤ 1.564 - 0.887 * q - 1.1 * b := by
    have gq := mul_le_mul_of_nonneg_right gl1 q0
    have bd : B ≤ 0.87 - 0.36 * γ + 0.96 * max (d - 0.4) 0 := by
      rcases eB with ⟨h, -⟩ | ⟨h, k⟩
      · exact le_add_of_le_of_nonneg h (mul_nonneg (by norm_num) (le_max_right _ _))
      · rw [max_eq_left (by linarith only [k] : 0 ≤ d - 0.4)]; linarith only [h]
    have mx : max (d - 0.4) 0 ≤ 0.15 - b := max_le (by linarith only [ed, h2]) (by linarith only [b15])
    rcases le_total d γ with h | h
    · rw [max_eq_right (by linarith only [h] : d - γ ≤ 0)]
      linarith only [bd, mx, gq, gγ, q1, b15, q0]
    · rw [max_eq_left (by linarith only [h] : 0 ≤ d - γ)]
      have G : -(1.36 * γ) ≤ -(1.1972 * (g * q)) := by
        have := mul_nonneg gn q0
        linarith only [gγ, this]
      rcases eB with ⟨k, k'⟩ | ⟨k, k'⟩
      · have g7 : g ≤ 0.633 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [g2]; linarith only [k'])
        have m := mul_nonneg (sub_nonneg.2 g7) (show 0 ≤ g + 0.633 - 1.1972 * q by linarith only [gl1, q1])
        have m' : 0.3 * q ≤ q * (1.1972 * 0.633 - 0.887 + 0.43) := by
          have e : (1.1972:ℝ) * 0.633 - 0.887 + 0.43 = 0.3008276 := by norm_num
          rw [e]; linarith only [q0]
        nlinarith only [k, G, m, q0, q1, b15, g2]
      · obtain ⟨e, he⟩ : ∃ e, e = sqrt (0.55 - b) := ⟨_, rfl⟩
        have e2 : e ^ 2 = 0.55 - b := by rw [he]; exact sq_sqrt (by linarith only [b15])
        have en : 0 ≤ e := by rw [he]; exact sqrt_nonneg _
        have el : 0.74161 - 0.73 * b ≤ e := by
          refine (sq_le_sq₀ (by linarith only [b15]) en).1 ?_
          rw [e2]
          nlinarith only [mul_nonneg b0.le (sub_nonneg.2 b15), b0]
        have ge : g ≤ e := (sq_le_sq₀ gn en).1 (by rw [g2, e2]; linarith only [ed, h2])
        have m := mul_nonneg (sub_nonneg.2 ge) (show 0 ≤ 1.96 * (e + g) - 1.1972 * q by linarith only [gl1, q1, ge])
        have m2 := mul_le_mul_of_nonneg_right el q0
        have m3 := mul_le_mul_of_nonneg_left q1 b0.le
        nlinarith only [k, G, m, m2, m3, e2, g2, q0, b0]
  have e2 := mul_le_mul_of_nonneg_left (add_le_add_right hl (max (d - γ) 0)) a0.le
  have e3 := mul_le_mul_of_nonneg_left F a0.le
  unfold Kpar
  rw [eγ]
  nlinarith only [tail, e2, e3]

lemma r2_T0 {a b L Q : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (b0 : 0 < b) (b15 : b ≤ 0.15) (LQ0 : 0 < L * Q) (LQ1 : L * Q ≤ 1) :
    0.42 * (L * Q) ^ ((11:ℝ)/9) ≤ (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (L * Q) ^ ((a - b) / (1 - a)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  rw [← hd, ← hn, show 2 - a = 1 + n by rw [hn]; ring]
  have n0 : 0.45 ≤ n := by linarith only [hn, h2]
  have n1 : n ≤ 0.55 := by linarith only [hn, h1]
  have d0 : 0.3 ≤ d := by linarith only [hd, h1, b15]
  have d1 : d ≤ 0.55 := by linarith only [hd, h2, b0]
  have nd : d - n ≤ 0.1 := by linarith only [hd, hn, h2, b0]
  have np : 0 < n := by linarith only [n0]
  have dn0 : 0 ≤ d / n := div_nonneg (by linarith only [d0]) np.le
  have G1 : Gamma (2 - d) ≤ 1 := Gamma_le_one (by linarith only [d1]) (by linarith only [d0])
  have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith only [d1])
  have m0 : 0 < 1 - b := by linarith only [b15]
  have A : 0.45 ≤ n / ((1 - b) * Gamma (2 - d)) := by
    rw [le_div_iff₀ (mul_pos m0 G0)]
    have := mul_le_mul (show 1 - b ≤ 1 by linarith only [b0]) G1 G0.le zero_le_one
    linarith only [this, n0]
  have key : (1 + n) ^ (d / n) ≤ 1.038 * (1 + d) := by
    have s : -1 ≤ n := by linarith only [np]
    rcases le_total d n with h | h
    · have := rpow_one_add_le_one_add_mul_self s dn0 ((div_le_one np).2 h)
      rw [div_mul_cancel₀ _ np.ne'] at this
      linarith only [this, d0]
    · have p1 : (d - n) / n ≤ 1 := (div_le_one np).2 (by linarith only [nd, n0])
      have := rpow_one_add_le_one_add_mul_self s (div_nonneg (sub_nonneg.2 h) np.le) p1
      rw [div_mul_cancel₀ _ np.ne'] at this
      rw [show d / n = 1 + (d - n) / n by field_simp; ring, rpow_add (by linarith only [np]), rpow_one]
      refine (mul_le_mul_of_nonneg_left this (by linarith only [np])).trans ?_
      have := mul_le_mul n1 nd (by linarith only [h]) (by norm_num)
      nlinarith only [this, d0, h, n0]
  have B : 0.96 ≤ (1 + d) * (1 + n) ^ (-(d / n)) := by
    have p : 0 < (1 + n) ^ (d / n) := rpow_pos_of_pos (by linarith only [np]) _
    rw [rpow_neg (by linarith only [np]), ← div_eq_mul_inv, le_div_iff₀ p]
    linarith only [key, d0]
  have C : (L * Q) ^ ((11:ℝ)/9) ≤ (L * Q) ^ (d / n) :=
    rpow_le_rpow_of_exponent_ge LQ0 LQ1 (by rw [div_le_iff₀ np]; linarith only [d1, n0])
  have AB : 0.42 ≤ n / ((1 - b) * Gamma (2 - d)) * ((1 + d) * (1 + n) ^ (-(d / n))) :=
    le_trans (by norm_num) (mul_le_mul A B (by norm_num) (le_trans (by norm_num) A))
  refine (mul_le_mul AB C (rpow_nonneg LQ0.le _) (le_trans (by norm_num) AB)).trans (le_of_eq (by ring))

set_option maxHeartbeats 400000 in
lemma r2_point {a b P Q u w M : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55)
    (h3 : b ≤ 0.15) (A : Adm a b P Q u w M)
    (ch : (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
        (min (4 ^ a) 2 * Q) ^ ((a - b) / (1 - a)) ≤ P / Q) :
    let d := a - b
    let S := (1 - a ^ 2) * Q / Gamma (2 - a)
    let γ := sqrt d * sqrt S
    0 < γ ∧ γ ≤ 0.5 ∧ |d + (2 * γ - 2 * d) / 2| ≤ 1 - 0.1 ∧ |(0 + (2 * γ - d - (u - w)) / 2)| ≤ 1 - 0.1 ∧
    0.1 ≤ 0.50 * (1 - (d + (2 * γ - 2 * d) / 2)) * (0.62 * (1 + (d + (2 * γ - 2 * d) / 2)))
      - (0.56 * (d + (2 * γ - 2 * d) / 2)) ^ 2 ∧
    0 < Kpar a d 0.50 0.62 0.56 (2 * γ - 2 * d) * Q / Gamma (2 - a) + Kbas b 0 (2 * γ - d - (u - w)) * P / Gamma (2 - b)
      + d - 2 * γ + (1 - a - w) / 2 := by
  intro d S γ
  have ed : d = a - b := rfl
  have hS : S = (1 - a ^ 2) * Q / Gamma (2 - a) := rfl
  have hγ : γ = sqrt d * sqrt S := rfl
  clear_value d S γ
  have d0 : 0.3 ≤ d := by linarith only [ed, h1, h3]
  have d1 : d ≤ 0.55 := by linarith only [ed, h2, hb]
  have a0 : 0 < a := by linarith only [h1]
  have P0 := A.P0
  have Q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have Ga0 : 0.884 ≤ Gamma (2 - a) := Gamma_ge (by linarith only [h2]) (by linarith only [h1])
  have Ga1 : Gamma (2 - a) ≤ 0.9 := Gamma_le90 (by linarith only [h2]) (by linarith only [h1])
  have Gap : 0 < Gamma (2 - a) := by linarith only [Ga0]
  have Gbp : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith only [h3])
  have Gb1 : Gamma (2 - b) ≤ 1 := Gamma_le_one (by linarith only [h3]) (by linarith only [hb])
  have ca : 0.6975 ≤ 1 - a ^ 2 ∧ 1 - a ^ 2 ≤ 0.7975 := by
    have := pow_le_pow_left₀ a0.le h2 2
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.45) h1 2
    constructor <;> linarith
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
  have L2 : 0.5 ≤ a → L = 2 := fun h => by
    rw [hL]
    refine min_eq_right (le_trans (le_of_eq ?_) (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) h))
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  have L0 : 0 < L := by linarith only [L186]
  have QL : Q ≤ 1 / L := by rw [hL]; exact A.Q2
  have LQ : L * Q ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ L0).1 QL
  have Q54 : Q ≤ 0.5377 := by
    refine QL.trans ?_
    rw [div_le_iff₀ L0]; linarith only [L186]
  obtain ⟨x, hx⟩ : ∃ x, x = sqrt d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = sqrt S := ⟨_, rfl⟩
  have ex : x ^ 2 = d := by rw [hx]; exact sq_sqrt (by linarith only [d0])
  have ey : y ^ 2 = S := by rw [hy]; exact sq_sqrt S0.le
  have x0 : 0 < x := by rw [hx]; exact sqrt_pos.2 (by linarith only [d0])
  have y0 : 0 < y := by rw [hy]; exact sqrt_pos.2 S0
  rw [← hx, ← hy] at hγ
  have γ0 : 0 < γ := by rw [hγ]; exact mul_pos x0 y0
  have γ2 : γ ^ 2 = d * S := by rw [hγ, mul_pow, ex, ey]
  have γ5 : γ ≤ 0.5 := by
    refine (sq_le_sq₀ γ0.le (by norm_num)).1 ?_
    have S' : S ≤ (1 - a ^ 2) * 0.5377 / 0.884 := by
      rw [hS]; exact div_le_div₀ (by nlinarith only [ca.1])
        (mul_le_mul_of_nonneg_left Q54 (by linarith only [ca.1])) (by norm_num) Ga0
    have m := mul_le_mul (show d ≤ a by linarith only [ed, hb]) S' S0.le a0.le
    have c : a * (1 - a ^ 2) ≤ 0.384 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ 1 - a ^ 2 - 0.55 * a - 0.3025 by nlinarith only [ca.1, h2])]
    have e : a * ((1 - a ^ 2) * 0.5377 / 0.884) = a * (1 - a ^ 2) * (0.5377 / 0.884) := by ring
    have := mul_le_mul_of_nonneg_right c (by norm_num : (0:ℝ) ≤ 0.5377 / 0.884)
    rw [γ2]
    refine (m.trans (e ▸ this)).trans (by norm_num)
  have e1 : d + (2 * γ - 2 * d) / 2 = γ := by ring
  have k0 : 0 ≤ u - w := by linarith only [wu]
  have k1 : u - w < 1 := by linarith only [u1, w0]
  have hh : -2 < 2 * γ - d - (u - w) := by linarith only [γ0, d1, k1]
  refine ⟨γ0, γ5, ?_, ?_, ?_, ?_⟩
  · rw [e1, abs_of_pos γ0]; linarith only [γ5]
  · rw [abs_le]; constructor <;> linarith only [γ0, γ5, d1, d0, k0, k1]
  · rw [e1]
    nlinarith only [pow_le_pow_left₀ γ0.le γ5 2]
  have Qpos : 0 ≤ Q := Q0.le
  obtain ⟨t, ht⟩ : ∃ t, t = Q ^ ((1:ℝ)/6) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact rpow_pos_of_pos Q0 _
  have eQ : Q = t ^ 6 := by
    rw [ht, ← rpow_natCast (Q ^ ((1:ℝ)/6)) 6, ← rpow_mul Qpos]; norm_num
  obtain ⟨q, hq⟩ : ∃ q, q = t ^ 3 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact pow_nonneg t0.le 3
  have eq2 : q ^ 2 = Q := by rw [hq, eQ]; ring
  have q73 : q ≤ 0.735 := (sq_le_sq₀ q0 (by norm_num)).1 (by rw [eq2]; exact Q54.trans (by norm_num))
  have gl : 0.775 * d * q ^ 2 ≤ γ ^ 2 := by
    rw [eq2, γ2]
    have := mul_le_mul_of_nonneg_left S775 (show 0 ≤ d by linarith only [d0])
    linarith only [this]
  have KA := r2_Ka h1 h2 hb h3 ed d0 γ0.le γ5 q0 q73 gl
  -- profile facts
  have ba : b / a ≤ 1 / 3 := by rw [div_le_iff₀ a0]; linarith only [h1, h3]
  have Q1 : Q ≤ 1 := by linarith only [Q54]
  have Pa : w * Q ^ (b / a) ≤ P := by
    have u0 : 0 < u := lt_of_lt_of_le w0 wu
    have h := A.wP
    rw [div_rpow u0.le Qpos] at h
    have Qb : 0 < Q ^ (b / a) := rpow_pos_of_pos Q0 _
    have ub : u ^ (b / a) ≤ 1 := rpow_le_one u0.le u1.le (div_nonneg hb.le a0.le)
    rw [mul_div_assoc', le_div_iff₀ Qb] at h
    exact h.trans (mul_le_of_le_one_right P0.le ub)
  have Pz : w * t ^ 2 ≤ P := by
    have e : t ^ 2 = Q ^ ((1:ℝ)/3) := by
      rw [ht, ← rpow_natCast (Q ^ ((1:ℝ)/6)) 2, ← rpow_mul Qpos]; norm_num
    rw [e]
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge Q0 Q1 ba) w0.le).trans Pa
  have Pl : 0.42 * Q * (L * Q) ^ ((11:ℝ)/9) ≤ P := by
    have T := r2_T0 h1 h2 hb h3 (mul_pos L0 Q0) LQ
    rw [← hL] at ch
    have := mul_le_mul_of_nonneg_right (T.trans ch) Qpos
    rw [div_mul_cancel₀ _ Q0.ne'] at this
    linarith only [this]
  -- the second channel
  obtain ⟨h, hh'⟩ : ∃ h, h = 2 * γ - d - (u - w) := ⟨_, rfl⟩
  rw [← hh'] at hh ⊢
  have gq : 0.8803 * x * q ≤ γ := by
    refine (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) x0.le) q0) γ0.le).1 (le_trans ?_ gl)
    rw [mul_pow, mul_pow, ex]
    nlinarith only [mul_nonneg (show 0 ≤ d by linarith only [d0]) (sq_nonneg q)]
  have xl : 0.5477 ≤ x := le_of_pow_le_pow_left₀ two_ne_zero x0.le (by rw [ex]; linarith only [d0])
  have xr : x ≤ 0.7417 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [ex]; linarith only [d1])
  have C : 0.45 + 1.3 * q ≤ 1 - d + 2 * γ := by
    obtain ⟨e, he⟩ : ∃ e, e = sqrt 0.55 := ⟨_, rfl⟩
    have e2 : e ^ 2 = 0.55 := by rw [he]; exact sq_sqrt (by norm_num)
    have en : 0 ≤ e := by rw [he]; exact sqrt_nonneg _
    have el : 0.7416 ≤ e := le_of_pow_le_pow_left₀ two_ne_zero en (by rw [e2]; norm_num)
    have eu : e ≤ 0.7417 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [e2]; norm_num)
    have xe : x ≤ e := (sq_le_sq₀ x0.le en).1 (by rw [ex, e2]; exact d1)
    have f0 : 0.5477 ^ 2 - 1.7606 * 0.5477 * q + 1.3 * q - 0.55 ≤ 0 := by
      ring_nf; norm_num; linarith only [q73]
    have f1 : 1.3 * q - 1.7606 * e * q ≤ 0 := by
      have := mul_le_mul_of_nonneg_right el q0
      linarith only [this, q0]
    have : x ^ 2 - 1.7606 * x * q + 1.3 * q - 0.55 ≤ 0 := by
      have p := mul_nonneg (sub_nonneg.2 xl) (sub_nonneg.2 xe)
      have key : (e - 0.5477) * (x ^ 2 - 1.7606 * x * q + 1.3 * q - 0.55) ≤ 0 := by
        have i : (e - 0.5477) * (x ^ 2 - 1.7606 * x * q + 1.3 * q - 0.55)
            = (e - x) * (0.5477 ^ 2 - 1.7606 * 0.5477 * q + 1.3 * q - 0.55)
              + (x - 0.5477) * ((e ^ 2 - 0.55) + (1.3 * q - 1.7606 * e * q))
              - (e - 0.5477) * ((x - 0.5477) * (e - x)) := by ring
        rw [i, e2, sub_self, zero_add]
        have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 xe) f0
        have a2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 xl) f1
        have a3 := mul_nonneg (show 0 ≤ e - 0.5477 by linarith only [el]) p
        linarith only [a1, a2, a3]
      exact nonpos_of_mul_nonpos_right key (by linarith only [el])
    linarith only [this, gq, ex]
  have gk : Q / (2.144 - Q) * (1 - w) ≤ 1 - u := by
    have I := A.I1
    have D : 0 < 2.144 - Q := by linarith only [Q54]
    have e4 : M ^ (1 - a) ≤ 2.144 := by
      refine (rpow_le_rpow A.M0.le A.M4 (by linarith only [h2])).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.55 by linarith only [h1])).trans ?_
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← rpow_natCast (2:ℝ) 2, ← rpow_mul (by norm_num)]
      refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_
      rw [← rpow_natCast (_ ^ _) 10, ← rpow_mul (by norm_num)]
      norm_num
    have := mul_le_mul_of_nonneg_right e4 (show 0 ≤ 1 - u by linarith only [u1])
    rw [div_mul_eq_mul_div, div_le_iff₀ D]
    nlinarith only [I, this]
  have v1 : 0.45 + 1.3 * q + Q / (2.144 - Q) * (1 - w) + w ≤ 2 + h := by linarith only [C, gk, hh']
  have Ks : Q ≤ 0.1 → min 0.8275 (1.0825 - 0.51 / (0.6 + w)) ≤ Kbas b 0 h := fun _ =>
    r2_Ks hb h3 w0.le w1.le (by linarith only [hh', γ0, ed, h2, u1]) hh
  have Kv : ∀ v : ℝ, 0.6 ≤ v → v ≤ 0.45 + 1.3 * t ^ 3 + Q / (2.144 - Q) * (1 - w) + w →
      1 - b / 0.15 * (1 - min 0.8275 (1.0825 - 0.51 / v)) ≤ Kbas b 0 h := fun v v0 hv => by
    rw [← hq] at hv
    exact r2_Kv hb h3 v0 (hv.trans v1) hh
  have E := r2_E (a := a) (b := b) h1 h2 hb h3 t0 eQ ed w0.le w1.le P0.le x0.le y0.le ex ey S775 S903 L186 L2 LQ Pz Pa Pl Ks Kv
  rw [← hq] at E
  -- assemble
  have Kp : 0 ≤ Kbas b 0 h := by
    have k := r2_Ks (w := w) hb h3 w0.le w1.le (by linarith only [hh', γ0, ed, h2, u1]) hh
    refine le_trans (le_min (by norm_num) ?_) k
    have : 0.51 / (0.6 + w) ≤ 0.51 / 0.6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [w0])
    linarith only [this, show (0.51:ℝ) / 0.6 = 0.85 by norm_num]
  have KBP : Kbas b 0 h * P ≤ Kbas b 0 h * P / Gamma (2 - b) := by
    rw [le_div_iff₀ Gbp]; exact mul_le_of_le_one_right (mul_nonneg Kp P0.le) Gb1
  obtain ⟨F, hF⟩ : ∃ F, F = 1.564 - 0.887 * q - 1.1 * b := ⟨_, rfl⟩
  rw [← hF] at E KA
  have F0 : 0 ≤ F := by linarith only [hF, q73, h3]
  have KAQ : S - a / 0.884 * Q * F ≤ Kpar a d 0.50 0.62 0.56 (2 * γ - 2 * d) * Q / Gamma (2 - a) := by
    have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right KA Qpos) Gap.le
    refine le_trans ?_ m
    have e : (1 - a ^ 2 - a * F) * Q / Gamma (2 - a) = S - a * F * Q / Gamma (2 - a) := by rw [hS]; ring
    have l : a * F * Q / Gamma (2 - a) ≤ a * F * Q / 0.884 :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg a0.le F0) Qpos) (by norm_num) Ga0
    have e' : a / 0.884 * Q * F = a * F * Q / 0.884 := by ring
    linarith only [e, l, e']
  have sq : (x - y) ^ 2 = d - 2 * γ + S := by rw [hγ, ← ex, ← ey]; ring
  linarith only [E, sq, KBP, KAQ]

theorem R2 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.45 ≤ a) (h' : a ≤ 0.55) (h2 : b ≤ 0.15) :
    InjAt a b := by
  refine inj_future hb hab hs fun φ p => ?_
  have A := fun t => adm hb hab hs p t
  have a0 : 0 < a := by linarith
  have L0 : (0:ℝ) < min (4 ^ a) 2 := lt_min (by positivity) two_pos
  have pt := fun t => r2_point hb hab hs h h' h2 (A t) (chord hb hab hs p L0 (fun s => (A s).Q2) t).1
  have cQ : Continuous (Qp a b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.1.continuousAt
  have cw : Continuous (sl b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt
  have d0 : 0 < a - b := sub_pos.2 hab
  have d3 : 0.3 ≤ a - b := by linarith
  have d5 : a - b ≤ 0.55 := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  rw [← hd] at d0 d3 d5
  have ca : 0 < 1 - a ^ 2 := by nlinarith
  have Gap : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) := ⟨_, rfl⟩
  have S0 : ∀ t, 0 < S t := fun t => by rw [hS]; exact div_pos (mul_pos ca (A t).Q0) Gap
  have dS : ∀ t, HasDerivAt S (S t * (1 - a - sl b (dens φ) t)) t := fun t => by
    have := ((PQ_deriv hb hab hs p t).2.1.const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))
    rw [hS]; exact this.congr_deriv (by ring)
  have cS : Continuous S := continuous_iff_continuousAt.2 fun t => (dS t).continuousAt
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ, γ = fun t => sqrt d * sqrt (S t) := ⟨_, rfl⟩
  have cγ : Continuous γ := by rw [hγ]; fun_prop
  have pt' : ∀ t, 0 < γ t ∧ γ t ≤ 0.5 ∧ |d + (2 * γ t - 2 * d) / 2| ≤ 1 - 0.1 ∧
      |(0 + (2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t)) / 2)| ≤ 1 - 0.1 ∧
      0.1 ≤ 0.50 * (1 - (d + (2 * γ t - 2 * d) / 2)) * (0.62 * (1 + (d + (2 * γ t - 2 * d) / 2)))
        - (0.56 * (d + (2 * γ t - 2 * d) / 2)) ^ 2 ∧
      0 < Kpar a d 0.50 0.62 0.56 (2 * γ t - 2 * d) * Qp a b (dens φ) t / Gamma (2 - a)
        + Kbas b 0 (2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t)) * Pp a b (dens φ) t / Gamma (2 - b)
        + d - 2 * γ t + (1 - a - sl b (dens φ) t) / 2 := fun t => by
    simp only [hγ, hS, hd]; exact pt t
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun t => 2 * γ t - 2 * d - (1 - a - sl b (dens φ) t) := ⟨_, rfl⟩
  have w01 : ∀ t, 0 < sl b (dens φ) t ∧ sl b (dens φ) t < 1 := fun t => ⟨(A t).w0, lt_of_le_of_lt (A t).wu (A t).u1⟩
  have ea : ∀ t, W t + (1 - a - sl b (dens φ) t) = 2 * γ t - 2 * d := fun t => by simp only [hW]; ring
  have eb : ∀ t, W t + (1 - b - sl a (dens φ) t) = 2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t) := fun t => by
    simp only [hW, hd]; ring
  have eJ : ∀ t, 2 * (a - b) + W t + 2 * ((1 - a - sl b (dens φ) t) / 2) = 2 * γ t := fun t => by
    simp only [hW, hd]; ring
  have er : ∀ t, (a - b) * (sqrt (S t) / sqrt d) + S t / (sqrt (S t) / sqrt d) = 2 * γ t := fun t => by
    have x0 : 0 < sqrt d := sqrt_pos.2 d0
    have y0 : 0 < sqrt (S t) := sqrt_pos.2 (S0 t)
    have ex : sqrt d ^ 2 = d := sq_sqrt d0.le
    have ey : sqrt (S t) ^ 2 = S t := sq_sqrt (S0 t).le
    have g : γ t = sqrt d * sqrt (S t) := by rw [hγ]
    obtain ⟨x, hx⟩ : ∃ x, x = sqrt d := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = sqrt (S t) := ⟨_, rfl⟩
    rw [← hx] at x0 ex g ⊢
    rw [← hy] at y0 ey g ⊢
    rw [g, ← hd, ← ex, ← ey]; field_simp; ring
  refine
    ⟨
    { r := fun t => sqrt (S t) / sqrt d, r' := fun t => (1 - a - sl b (dens φ) t) / 2, W' := W,
      Ka := fun t => Kpar a d 0.50 0.62 0.56 (W t + (1 - a - sl b (dens φ) t)),
      Kb := fun t => Kbas b 0 (W t + (1 - b - sl a (dens φ) t)),
      C := 2, ε := 0.1, δ := 0.1, ε0 := by norm_num, δ0 := by norm_num,
      cW := by rw [hW]; fun_prop,
      r0 := fun t => ?_, dr := fun t => ?_, br := fun t => ?_,
      Wlo := fun t => ?_, Whi := fun t => ?_, J0 := fun t => ?_,
      ga := fun t => ?_, gb := fun t => ?_,
      Ha := ?_, Hb := Or.inl fun _ => ?_, sign := fun t => ?_ }⟩
  · have x0 : 0 < sqrt d := sqrt_pos.2 d0
    refine ⟨div_pos (sqrt_pos.2 (S0 t)) x0, ?_⟩
    rw [div_le_iff₀ x0]
    have Q1 : Qp a b (dens φ) t ≤ 1 := by
      refine (A t).Q2.trans ?_
      rw [div_le_one L0]
      exact le_min (one_le_rpow (by norm_num) a0.le) one_le_two
    have G : 0.884 ≤ Gamma (2 - a) := Gamma_ge (by linarith) (by linarith)
    have S2' : S t ≤ 1.2 := by
      rw [hS]; simp only
      rw [div_le_iff₀ Gap]
      have := mul_le_mul (show 1 - a ^ 2 ≤ 1 by nlinarith) Q1 (A t).Q0.le zero_le_one
      linarith
    have l : sqrt (S t) ≤ 2 * sqrt d := by
      have e : 2 * sqrt d = sqrt (4 * d) := by
        rw [sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      rw [e]; exact sqrt_le_sqrt (by linarith)
    exact l
  · have := ((dS t).sqrt (S0 t).ne').div_const (sqrt d)
    refine this.congr_deriv ?_
    have y0 : 0 < sqrt (S t) := sqrt_pos.2 (S0 t)
    have ey : sqrt (S t) ^ 2 = S t := sq_sqrt (S0 t).le
    obtain ⟨y, hy⟩ : ∃ y, y = sqrt (S t) := ⟨_, rfl⟩
    rw [← hy] at y0 ey ⊢
    rw [← ey]; field_simp
  · rw [abs_le]; have := w01 t; constructor <;> linarith
  · have g := (pt' t).1
    have := (w01 t).1
    simp only [hW]; linarith
  · have g := (pt' t).2.1
    have := (w01 t).2
    simp only [hW]; linarith
  · rw [eJ t]; linarith [(pt' t).1]
  · rw [ea t, ← hd]; exact (pt' t).2.2.1
  · have e : (W t + (1 - b - sl a (dens φ) t)) / 2 = 0 + (2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t)) / 2 := by
      rw [eb t, zero_add]
    rw [e]; exact (pt' t).2.2.2.1
  · rw [← hd]
    refine Or.inr ⟨0.50, 0.62, 0.56, 0.1, by norm_num, by norm_num, by norm_num, fun t => ?_, fun _ => rfl⟩
    have k := (pt' t).2.2.2.2.1
    rw [← ea t] at k; exact k
  · rfl
  · intro S' Js
    have eS : S' = S t := by rw [hS]
    have eJs : Js = 2 * γ t := by
      simp only [Js]; rw [eS]; exact er t
    rw [eJ t, eJs, sub_self, zero_pow two_ne_zero, zero_div, sub_zero, ea t, eb t, ← hd]
    have := (pt' t).2.2.2.2.2
    linarith only [this]
end
end Smol1
