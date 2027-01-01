import Pos.C80b
/-! C3, rows `[.70, .75]` (`b ≥ .18`) and `[.75, .80]` (`b ≥ .14`), weight `1.30`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma c80_log13 : (0.2623:ℝ) ≤ log 1.30 :=
  c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)

/-- `p q_c ≤ 1.4026` -/
lemma c80_pqc {p : ℝ} : p * (1.30:ℝ) ^ (-p) ≤ 1.4026 := by
  have l := c80_log13
  have L0 : 0 < log (1.30:ℝ) := by linarith only [l]
  have h1 : p * log 1.30 ≤ exp (p * log 1.30) * exp (-1) := by
    have := add_one_le_exp (p * log 1.30 - 1)
    rw [sub_eq_add_neg (p * log 1.30), exp_add] at this
    linarith only [this]
  have h2 : (1.30:ℝ) ^ (-p) = (exp (p * log 1.30))⁻¹ := by
    rw [rpow_def_of_pos (by norm_num), ← exp_neg]; congr 1; ring
  have h3 : p * (1.30:ℝ) ^ (-p) * log 1.30 ≤ exp (-1) := by
    rw [h2, show p * (exp (p * log 1.30))⁻¹ * log 1.30 = (p * log 1.30) / exp (p * log 1.30) by ring,
      div_le_iff₀ (exp_pos _)]
    linarith only [h1]
  have e1 := Real.exp_neg_one_lt_d9
  by_contra c
  have := mul_lt_mul_of_pos_right (not_le.1 c) L0
  linarith only [this, h3, e1, l]

/-- the bound on `L min(1/3, x/2)` -/
lemma c80_cost {a b q qc K3 kz h B U H : ℝ} (b0 : 0 < b) (a0 : 0 < a) (p2 : 2 ≤ a / b) (h0 : 0 < h)
    (kz0 : 0 ≤ kz) (kzU : kz ≤ U) (hqc : qc = (1.30:ℝ) ^ (-(a / b))) (H0 : 0 < H) (hH : H ≤ h)
    (a1 : K3 ≤ a) (K30 : 0 < K3) (key : U ^ 2 * 1.4026 * b ^ 2 ≤ 4 * B * K3 ^ 2 * H) (B0 : 0 ≤ B)
    {x c Q : ℝ} (x0 : 0 ≤ x) (hc' : c = kz ^ 2 / (4 * h) * (Q * (1 - q / Q) ^ 2))
    (KC : Q * (1 - q / Q) ^ 2 ≤ qc * min (1 / 3) (x / 2) / (a / b)) :
    c ≤ B * min (1 / 3) (x / 2) := by
  have p0 : 0 < a / b := by linarith only [p2]
  have qc0 : 0 ≤ qc := by rw [hqc]; exact rpow_nonneg (by norm_num) _
  have pq : a / b * qc ≤ 1.4026 := hqc ▸ c80_pqc
  have m0 : 0 ≤ min (1 / 3) (x / 2) := le_min (by norm_num) (by linarith only [x0])
  have KL : kz ^ 2 / (4 * h) * qc / (a / b) ≤ B := by
    have e : kz ^ 2 / (4 * h) * qc / (a / b) = kz ^ 2 * (a / b * qc) * b ^ 2 / (4 * a ^ 2 * h) := by
      have := h0.ne'; have := b0.ne'; have := a0.ne'; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have s1 := pow_le_pow_left₀ kz0 kzU 2
    have s2 : kz ^ 2 * (a / b * qc) ≤ U ^ 2 * 1.4026 :=
      mul_le_mul s1 pq (mul_nonneg p0.le qc0) (sq_nonneg _)
    have s3 := mul_le_mul_of_nonneg_right s2 (sq_nonneg b)
    have s4 : K3 ^ 2 * H ≤ a ^ 2 * h := mul_le_mul (pow_le_pow_left₀ K30.le a1 2) hH H0.le (sq_nonneg _)
    have s5 := mul_le_mul_of_nonneg_left s4 (show 0 ≤ 4 * B by linarith only [B0])
    linarith only [s3, s5, key]
  rw [hc']
  have K0 : 0 ≤ kz ^ 2 / (4 * h) := div_nonneg (sq_nonneg _) (by linarith only [h0])
  refine (mul_le_mul_of_nonneg_left KC K0).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right KL m0)
  ring

/-- the scalar inequality of row two -/
lemma c80_s2 {t r c x : ℝ} (tl : 0.27 ≤ t) (tu : t ≤ 5 / 12) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (c3 : c ≤ 0.064) (c2 : c ≤ 0.096 * x) (x0 : x ≤ 1 - (0.775 + 0.46 * t) * r) :
    c < t * (0.3094 - 0.60326 * r ^ 2) + 0.1428 * r - 0.2442 * r ^ 2 * (1 - (0.775 + 0.46 * t) * r) := by
  have tc : 0 ≤ t - 0.27 := by linarith only [tl]
  have lr : 0 ≤ 1 - (0.775 + 0.46 * t) * r := by
    have := mul_le_of_le_one_right (show 0 ≤ 0.775 + 0.46 * t by linarith only [tl]) r1
    linarith only [this, tu]
  rcases le_or_gt r (1 / 3) with rm | rm
  · have r2 : r ^ 2 ≤ 1 / 9 := (pow_le_pow_left₀ r0 rm 2).trans (le_of_eq (by norm_num))
    have pt := mul_nonneg tc (show 0 ≤ 0.3094 - 0.60326 * r ^ 2 by linarith only [r2])
    have h1 : 0 ≤ (0.775 + 0.46 * t) * r := mul_nonneg (by linarith only [tl]) r0
    have h2 : r ^ 2 * (1 - (0.775 + 0.46 * t) * r) ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h1])
    have h3 := mul_le_mul_of_nonneg_right rm r0
    linarith only [c3, pt, h2, r2, h3, r0]
  have a0 : 0 ≤ r - 1 / 3 := by linarith only [rm]
  have b0 : 0 ≤ 1 - r := by linarith only [r1]
  have c' : c ≤ 0.096 * (1 - (0.775 + 0.46 * t) * r) :=
    c2.trans (mul_le_mul_of_nonneg_left x0 (by norm_num))
  have B1 : 0 < 0.27 * (0.3094 - 0.60326 * r ^ 2) + 0.1428 * r - 0.2442 * r ^ 2 * (1 - (0.775 + 0.46 * 0.27) * r)
      - 0.096 * (1 - (0.775 + 0.46 * 0.27) * r) := by
    norm_num only at a0 b0 ⊢
    linarith only [mul_nonneg (mul_nonneg a0 a0) a0, mul_nonneg (mul_nonneg a0 a0) b0,
      mul_nonneg (mul_nonneg a0 b0) b0, mul_nonneg (mul_nonneg b0 b0) b0]
  have B2 : 0 < 5 / 12 * (0.3094 - 0.60326 * r ^ 2) + 0.1428 * r - 0.2442 * r ^ 2 * (1 - (0.775 + 0.46 * (5 / 12)) * r)
      - 0.096 * (1 - (0.775 + 0.46 * (5 / 12)) * r) := by
    norm_num only at a0 b0 ⊢
    linarith only [mul_nonneg (mul_nonneg a0 a0) a0, mul_nonneg (mul_nonneg a0 a0) b0,
      mul_nonneg (mul_nonneg a0 b0) b0, mul_nonneg (mul_nonneg b0 b0) b0]
  obtain ⟨l, hl⟩ : ∃ x, x = (t - 0.27) / (5 / 12 - 0.27) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg tc (by norm_num)
  have l1 : l ≤ 1 := by rw [hl, div_le_one (by norm_num)]; linarith only [tu]
  have et : t = (1 - l) * 0.27 + l * (5 / 12) := by rw [hl]; ring
  have m : 0 < (1 - l) * (0.27 * (0.3094 - 0.60326 * r ^ 2) + 0.1428 * r - 0.2442 * r ^ 2 * (1 - (0.775 + 0.46 * 0.27) * r)
        - 0.096 * (1 - (0.775 + 0.46 * 0.27) * r))
      + l * (5 / 12 * (0.3094 - 0.60326 * r ^ 2) + 0.1428 * r - 0.2442 * r ^ 2 * (1 - (0.775 + 0.46 * (5 / 12)) * r)
        - 0.096 * (1 - (0.775 + 0.46 * (5 / 12)) * r)) := by
    rcases lt_or_eq_of_le l1 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [h]) B1) (mul_nonneg l0 B2.le)
    · rw [h, sub_self, zero_mul, zero_add, one_mul]; exact B2
  refine lt_of_le_of_lt c' (sub_pos.1 (lt_of_lt_of_eq m ?_))
  rw [et]; ring

/-- the scalar inequality of row three -/
lemma c80_s3 {e r c x N : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 0.05) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (N0 : 0.128 * (1 - r) + (0.0005 + 0.43 * e) * r ^ 2 ≤ N) (x1 : x ≤ 1 - (1 - 0.50 * e) * r)
    (c3 : c ≤ 0.078) (c2 : c ≤ 0.117 * x) : c < N := by
  have c' : c ≤ 0.117 * (1 - r) + 0.0585 * (e * r) := by
    have := mul_le_mul_of_nonneg_left x1 (show (0:ℝ) ≤ 0.117 by norm_num)
    linarith only [c2, this]
  rcases le_or_gt 0.14 r with h | h
  · have k := mul_nonneg (mul_nonneg e0 r0) (show 0 ≤ 0.43 * r - 0.0585 by linarith only [h])
    rcases lt_or_eq_of_le r1 with h1 | h1
    · have : 0 ≤ 0.0005 * r ^ 2 := by positivity
      linarith only [c', N0, k, this, h1]
    · subst h1; linarith only [c', N0, k]
  · have k := mul_le_mul e1 h.le r0 (by norm_num)
    have : 0 ≤ (0.0005 + 0.43 * e) * r ^ 2 := mul_nonneg (by linarith only [e0]) (sq_nonneg _)
    linarith only [c', N0, k, this, h]

/-- `1.30 q^{b/a} ≥ l r` where `q = qm r²` -/
lemma c80_flr {q qm r β B l lg : ℝ} (qm0 : 0 < qm) (q0 : 0 < q) (hr : q = qm * r ^ 2) (r0 : 0 < r) (r1 : r ≤ 1)
    (β0 : 0 ≤ β) (βB : β ≤ B) (β5 : β ≤ 1 / 2) (lg0 : 0 ≤ lg) (hlg : qm⁻¹ ≤ exp lg)
    (hl : l ≤ 1 + 0.2623 - lg * B) : l * r ≤ 1.30 * q ^ β := by
  have L := c80_log13
  have h1 : exp (-lg) ≤ qm := c80_exp_neg qm0 hlg
  have h2 : l ≤ 1.30 * qm ^ β := by
    have a1 : l ≤ exp (log 1.30 - lg * β) := by
      refine le_trans ?_ (add_one_le_exp _)
      have := mul_le_mul_of_nonneg_left βB lg0
      linarith only [this, hl, L]
    have a2 : exp (-lg * β) ≤ qm ^ β := by
      rw [exp_mul]; exact rpow_le_rpow (exp_pos _).le h1 β0
    refine a1.trans ?_
    rw [sub_eq_add_neg, exp_add, exp_log (by norm_num), ← neg_mul]
    exact mul_le_mul_of_nonneg_left a2 (by norm_num)
  have h3 : r ≤ (r ^ 2) ^ β := by
    have e : (r ^ 2) ^ β = r ^ (2 * β) := by
      rw [← rpow_two, ← rpow_mul r0.le]
    rw [e]
    have := rpow_le_rpow_of_exponent_ge r0 r1 (show 2 * β ≤ 1 by linarith only [β5])
    rwa [rpow_one] at this
  rw [hr, mul_rpow qm0.le (sq_nonneg _), ← mul_assoc]
  exact mul_le_mul h2 h3 r0.le (mul_nonneg (by norm_num) (rpow_nonneg qm0.le _))

/-- tangent bound for the loss `H` -/
lemma c80_tn {q n0 β q0 β0 T s Hm : ℝ} (q00 : 0 < q0) (q0' : 0 < q) (q1 : q ≤ 1) (b0 : β0 ≤ β)
    (p0 : 0 ≤ β0) (p1 : β0 ≤ 1) (n00 : 0 ≤ n0) (hT : q0 ^ β0 ≤ T) (slope : 1.30 * n0 * T * β0 / q0 ≤ s)
    (s68 : s ≤ 0.68) (hH : 1.30 * n0 * T * (1 - β0) ≤ Hm) : 1.30 * n0 * q ^ β - 0.68 * q ≤ Hm := by
  have T0 : 0 ≤ T := (rpow_nonneg q00.le _).trans hT
  have h1 : q ^ β ≤ q ^ β0 := rpow_le_rpow_of_exponent_ge q0' q1 b0
  have h2 : q ^ β0 ≤ T * (1 + β0 * (q / q0 - 1)) := by
    have e : q = q0 * (1 + (q / q0 - 1)) := by field_simp; ring
    have s' : -1 ≤ q / q0 - 1 := by
      have : 0 ≤ q / q0 := (div_pos q0' q00).le
      linarith only [this]
    have B := rpow_one_add_le_one_add_mul_self s' p0 p1
    have nn : 0 ≤ 1 + (q / q0 - 1) := by linarith only [s']
    conv_lhs => rw [e]
    rw [mul_rpow q00.le nn]
    exact mul_le_mul hT B (rpow_nonneg nn _) T0
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 1.30 * n0 by linarith only [n00])
  have h4 := mul_le_mul_of_nonneg_right (slope.trans s68) q0'.le
  have e : 1.30 * n0 * (T * (1 + β0 * (q / q0 - 1)))
      = 1.30 * n0 * T * (1 - β0) + 1.30 * n0 * T * β0 / q0 * q := by
    have := q00.ne'
    field_simp; ring
  linarith only [h3, h4, e, hH]

set_option maxHeartbeats 400000 in
lemma c80_two2 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.70 ≤ a) (au : a ≤ 0.75)
    (bl : 0.18 ≤ b) (bu : a + b < 1) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.30 (z / (k + z)) Corr.zero (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b0 : 0 < b := by linarith only [bl]
  have b3 : b ≤ 0.30 := by linarith only [al, bu]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have p2 : 2 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, b3]
  have p0 : 0 < a / b := by linarith only [p2]
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := 1.30) b0 a0 (by norm_num) q0
  obtain ⟨d, hd⟩ : ∃ x, x = a - b := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ x, x = d * (1 - a ^ 2) / a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b 1.30 q := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ x, x = z / ((1 - d) + z) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x, x = d - s := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x, x = s + (1 - f) * ((1 - a) - w) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -((1 + d - 2 * s) - (1 - u) - f * w - (1 - f) * (1 - a)) / 2 := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  have dl : 0.40 ≤ d := by linarith only [hd, al, bu]
  have du : d ≤ 0.57 := by linarith only [hd, au, bl]
  have d0 : 0 < d := by linarith only [dl]
  have ca : 0 < 1 - a ^ 2 := by nlinarith only [a0, a1]
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos d0 ca) a0
  have tl : 0.27 ≤ t := by
    have : 1 / a ≤ 1.4286 := by rw [div_le_iff₀ a0]; linarith only [al]
    linarith only [ht, this, al]
  have tu : t ≤ 5 / 12 := by
    have : 4 / 3 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
    linarith only [ht, this, au]
  have ezt : z = d * (1 - t) := by rw [hz, ht]; field_simp; ring
  have ekz : (1 - d) + z = 1 - d * t := by rw [ezt]; ring
  have dt1 : 0.40 * 0.27 ≤ d * t := mul_le_mul dl tl (by norm_num) d0.le
  have kz0 : 0 < (1 - d) + z := by linarith only [du, z0]
  have kz1 : (1 - d) + z ≤ 0.892 := by linarith only [ekz, dt1]
  obtain ⟨h, hh⟩ : ∃ x, x = (1 - d) - z := ⟨_, rfl⟩
  have eh : h = b * (1 + 1 / a - a) - a * (1 - a) := by rw [hh, hz, hd]; field_simp; ring
  have hH : 19 / 12 * b - 3 / 16 ≤ h := by
    have e : h - (19 / 12 * b - 3 / 16) = (0.75 - a) * (b * (a + 4 / 3) / a - (a - 0.25)) := by
      rw [eh]; field_simp; ring
    have k : a - 0.25 ≤ b * (a + 4 / 3) / a := by
      rw [le_div_iff₀ a0]
      have := mul_le_mul_of_nonneg_right bl (show 0 ≤ a + 4 / 3 by linarith only [a0])
      nlinarith only [this, al, au, mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)]
    have := mul_nonneg (show 0 ≤ 0.75 - a by linarith only [au]) (sub_nonneg.2 k)
    linarith only [e, this]
  have H0' : 0 < 19 / 12 * b - 3 / 16 := by linarith only [bl]
  have h0 : 0 < h := H0'.trans_le hH
  have s2 : (d + 0.23) / 2 ≤ s := by
    have key : (d + 0.23) * ((1 - d) * a + d * (1 - a ^ 2)) ≤ 2 * (d * (1 - a ^ 2)) := by
      have v1 : 0 ≤ a - 0.70 := by linarith only [al]
      have v2 : 0 ≤ 0.75 - a := by linarith only [au]
      have v3 : 0 ≤ d - 0.40 := by linarith only [dl]
      have v4 : 0 ≤ 0.57 - d := by linarith only [du]
      have v5 : 0 ≤ d - (2 * a - 1) := by linarith only [hd, bu]
      rcases le_or_gt d 0.50 with c | c
      · have v6 : 0 ≤ 0.50 - d := by linarith only [c]
        have v7 : 0 ≤ (1 + d) / 2 - a := by linarith only [v5]
        nlinarith only [mul_nonneg v3 v6, mul_nonneg v7 v1, mul_nonneg (mul_nonneg v7 v1) d0.le, mul_nonneg v7 d0.le,
          mul_nonneg (mul_nonneg v3 v6) d0.le, v7, v3, v6, mul_nonneg v7 v3, mul_nonneg (mul_nonneg v7 v3) d0.le,
          mul_nonneg (mul_nonneg v7 v7) d0.le]
      · have v6 : 0 ≤ d - 0.50 := by linarith only [c]
        nlinarith only [v1, v2, v4, v6, mul_nonneg v2 v6, mul_nonneg v2 v4, mul_nonneg (mul_nonneg v2 v1) d0.le,
          mul_nonneg v6 v4, mul_nonneg (mul_nonneg v2 v6) d0.le, mul_nonneg (mul_nonneg v6 v4) v2]
    have e : s = d * (1 - a ^ 2) / ((1 - d) * a + d * (1 - a ^ 2)) := by
      rw [hs, hz]; have := a0.ne'; field_simp
    have den : 0 < (1 - d) * a + d * (1 - a ^ 2) := add_pos (mul_pos (by linarith only [du]) a0) (mul_pos d0 ca)
    rw [e, div_le_div_iff₀ two_pos den]
    linarith only [key]
  have s5 : s ≤ 0.5 := by rw [hs, div_le_iff₀ kz0]; linarith only [h0, hh]
  have eD : D = t * d * (1 - d) / (1 - d * t) := by
    have h' := (D_rank (a := a) (b := b) a0 (by rw [← hd, ← hz]; exact kz0.ne')).2
    simp only [← hd, ← hz, ← ht] at h'
    rw [hD, hs]; exact h'
  have Dt : 0.26 * t ≤ D := by
    have dk : 0.24 ≤ d * (1 - d) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 dl) (show 0 ≤ 0.60 - d by linarith only [du])]
    rw [eD, ← ekz, le_div_iff₀ kz0]
    have := mul_le_mul_of_nonneg_left (show 0.26 * ((1 - d) + z) ≤ d * (1 - d) by linarith only [dk, kz1])
      (show 0 ≤ t by linarith only [tl])
    linarith only [this]
  have D0 : 0.07 ≤ D := by linarith only [Dt, tl]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.75 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * 0.30 := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : -0.06 ≤ γ := by linarith only [hγ, m1, f0, s2, dl]
  have gu : γ ≤ 0.65 := by linarith only [hγ, m2, f0, s5]
  have qmax : q ≤ 0.434 := ((q_table pt).2.1 al au).1
  have g3 : 0.68 * (q * (1 - w)) ≤ 1 - u := by
    have R := R_ge A
    have M3 : M ≤ 3.4 := by
      refine M_le A b0.le (by linarith only [b3]) a0.le a1.le (by norm_num) ?_
      have h1 := mul_le_mul_of_nonneg_right (P_le A b0 (by linarith only [b3])) (rpow_nonneg (show (0:ℝ) ≤ 3.4 by norm_num) b)
      have h2 : (2:ℝ) ^ (-b) * 3.4 ^ b ≤ 1.7 ^ (0.30 : ℝ) := by
        rw [rpow_neg zero_le_two, ← div_eq_inv_mul, ← div_rpow (by norm_num) zero_le_two,
          show (3.4:ℝ) / 2 = 1.7 by norm_num]
        exact rpow_le_rpow_of_exponent_le (by norm_num) b3
      have c1 : (1.7:ℝ) ^ (0.30 : ℝ) ≤ 1.18 := c80_rpow_ub 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have c2 : (3.4:ℝ) ^ (0.75 : ℝ) ≤ 2.51 := c80_rpow_ub 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have c3 : q * 3.4 ^ a ≤ 0.434 * 2.51 :=
        mul_le_mul qmax ((rpow_le_rpow_of_exponent_le (by norm_num) au).trans c2) (rpow_nonneg (by norm_num) _) (by norm_num)
      linarith only [h1, h2, c1, c3]
    have Mn : M ^ (1 - a) ≤ 1.46 := by
      refine (rpow_le_rpow A.M0.le M3 (by linarith only [a1])).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.30 by linarith only [al])).trans ?_
      exact c80_rpow_ub 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := R.trans (mul_le_mul_of_nonneg_right (show M ^ (1 - a) - q ≤ 1.46 by linarith only [Mn, q0])
      (show 0 ≤ 1 - u by linarith only [u1]))
    linarith only [this, u1]
  have qf : q ≤ f := by
    rw [hf]
    refine le_min (by linarith only [qmax]) ?_
    have : q ^ (1:ℝ) ≤ q ^ (b / a) := rpow_le_rpow_of_exponent_ge q0 (by linarith only [qmax])
      (by rw [div_le_one a0]; linarith only [al, b3])
    rw [rpow_one] at this
    exact this.trans (le_mul_of_one_le_left (rpow_nonneg q0.le _) (by norm_num))
  have fw : 0.68 * (q * w) ≤ f * w := by
    have := mul_le_mul_of_nonneg_right qf w0.le
    have : 0 ≤ q * w := mul_nonneg q0.le w0.le
    linarith
  have eL : 1 + d - 2 * s = 1 - d + 2 * D := by rw [hD]; ring
  have Lam : 1 + d - 2 * s ≤ 0.77 := by linarith only [s2]
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have yl : -0.43 ≤ y := by
    have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
    linarith only [hy, this, fw0, u1, Lam]
  have yu : y ≤ 0.40 := by
    have k1 : 0 ≤ (1 - f) * w := mul_nonneg x0 w0.le
    have k2 : (1 - f) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith only [a1]) (by linarith only [f0])
    linarith only [hy, k1, k2, wu, eL, D0, hd, bl]
  -- the past channel
  have H1 : -2 * y ≤ 0.77 - (1 - f) * (1 - a) - 0.68 * q := by linarith only [hy, Lam, g3, fw]
  obtain ⟨e, he⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  have eta : 0.65 ≤ e := by
    have piece : ∀ (Hm Lm bm : ℝ), b ≤ bm → bm ≤ 0.30 → -2 * y ≤ Hm → 0 ≤ Hm →
        0.40 + 0.97 * Hm + 1.40 * max (Hm - 0.54) 0 ≤ Lm → 0.29 ≤ Lm → 0.65 ≤ (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * Lm) →
        0.65 ≤ e := by
      intro Hm Lm bm bb bm3 H Hm0 HL L29 val
      have bm0 : 0 < bm := b0.trans_le bb
      have mono : (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * Lm) ≤ (1 + 0.29 * b) * (1 - b ^ 2 - b * Lm) := by
        have e' : (1 + 0.29 * b) * (1 - b ^ 2 - b * Lm) - (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * Lm)
            = (bm - b) * ((Lm - 0.29) + (bm + b) * (1 + 0.29 * Lm) + 0.29 * (bm ^ 2 + bm * b + b ^ 2)) := by ring
        have n : 0 ≤ (bm - b) * ((Lm - 0.29) + (bm + b) * (1 + 0.29 * Lm) + 0.29 * (bm ^ 2 + bm * b + b ^ 2)) := by
          have L1 : 0 ≤ Lm - 0.29 := by linarith only [L29]
          have L2 : 0 ≤ 1 + 0.29 * Lm := by linarith only [L29]
          exact mul_nonneg (by linarith only [bb]) (by positivity)
        linarith only [e', n]
      have pos := val.trans mono
      have pos' : 0 ≤ 1 - b ^ 2 - b * Lm :=
        (pos_of_mul_pos_right (lt_of_lt_of_le (show (0:ℝ) < 0.65 by norm_num) pos) (by linarith only [b0])).le
      rw [he]
      exact pos.trans (c80_eta b0 (by linarith only [b3]) yl yu H Hm0 HL pos')
    have q1 : q ≤ 1 := by linarith only [qmax]
    rcases le_or_gt b 0.22 with c | c
    · have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
      exact piece 0.77 1.47 0.22 c (by norm_num) (by linarith only [H1, this, q0]) (by norm_num)
        (by norm_num [max_def]) (by norm_num) (by norm_num)
    have tanb : ∀ (n0 β0 q1' T sl Hm : ℝ), 0 ≤ n0 → n0 ≤ 1 - a → 0 ≤ β0 → β0 ≤ b / a → β0 ≤ 1 → 0 < q1' →
        q1' ^ β0 ≤ T → 1.30 * n0 * T * β0 / q1' ≤ sl → sl ≤ 0.68 → 1.30 * n0 * T * (1 - β0) ≤ Hm →
        -2 * y ≤ 0.77 - n0 + Hm := by
      intro n0 β0 q1' T sl Hm n00 nn p00 pb p1 q10 hT slope s68 hHm
      have k1 := mul_le_mul_of_nonneg_left nn x0
      have k2 := mul_le_mul_of_nonneg_left fF n00
      have k3 := c80_tn q10 q0 q1 pb p00 p1 n00 hT slope s68 hHm
      linarith only [H1, k1, k2, k3]
    have βl : ∀ c' : ℝ, 0 ≤ c' → c' * 0.75 ≤ b → c' ≤ b / a := fun c' c0 hc => by
      rw [le_div_iff₀ a0]
      have := mul_le_mul_of_nonneg_left au c0
      linarith only [this, hc]
    rcases le_or_gt b 0.26 with c' | c'
    · have := tanb 0.25 0.29 0.08 0.481 0.57 0.111 (by norm_num) (by linarith only [au]) (by norm_num)
        (βl _ (by norm_num) (by linarith only [c])) (by norm_num) (by norm_num)
        (c80_rpow_ub 29 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
      exact piece 0.631 1.14 0.26 c' (by norm_num) (by linarith only [this]) (by norm_num)
        (by norm_num [max_def]) (by norm_num) (by norm_num)
    rcases le_or_gt b 0.285 with c'' | c''
    · have := tanb 0.26 (1 / 3) 0.08 0.432 0.61 0.0975 (by norm_num) (by linarith only [c', bu]) (by norm_num)
        (βl _ (by norm_num) (by linarith only [c'])) (by norm_num) (by norm_num)
        (c80_rpow_ub 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
      exact piece 0.6075 1.09 0.285 c'' (by norm_num) (by linarith only [this]) (by norm_num)
        (by norm_num [max_def]) (by norm_num) (by norm_num)
    · have := tanb 0.285 0.375 0.08 0.389 0.68 0.0902 (by norm_num) (by linarith only [c'', bu]) (by norm_num)
        (βl _ (by norm_num) (by linarith only [c''])) (by norm_num) (by norm_num)
        (c80_rpow_ub 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
      exact piece 0.576 1.01 0.30 b3 (by norm_num) (by linarith only [this]) (by norm_num)
        (by norm_num [max_def]) (by norm_num) (by norm_num)
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have S0 : 0 ≤ e * P - f * w / 2 := by
    have s1 := mul_le_mul eta (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eta])
    have s2' := mul_le_mul_of_nonneg_right fF w0.le
    linarith only [s1, s2']
  -- the short coefficient
  have Ha : Hs a γ / a ≤ 1.50 := by
    have H0 := (Ha0_table (by linarith only [al]) (by linarith only [au])).2.1 al au
    rcases le_or_gt 0 γ with c | c
    · have h' := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0) (by norm_num) c) a0.le
      linarith only [h', H0]
    have J : hc a 1 / a ≤ 0.405 := by
      rw [c80_J1 a0]
      nlinarith only [mul_nonneg (sub_nonneg.2 al) (show 0 ≤ a + 1.7 by linarith only [a0])]
    have h' := c80_Ha_neg (y := γ) (y0 := -0.06) a0 a1 gl (by norm_num) (by norm_num) H0 J
    exact h'.trans (by norm_num)
  have HaN : 0 ≤ Hs a γ / a := c80_Ha_nn a0 a1 (by linarith only [gl])
  have prod : (d - γ) * (Hs a γ / a) ≤ (D + 0.375 * (1 - f)) * 1.50 := by
    have dg : d - γ ≤ D + 0.375 * (1 - f) := by linarith only [hD, hγ, m1]
    exact mul_le_mul dg Ha HaN (by linarith only [D0, x0])
  -- the cost
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.30 q := ⟨_, rfl⟩
  have KC := K_cost (a := a) (F := 1.30) b0 (by linarith only [al, b3]) (by norm_num) q0
  rw [← hQ, ← hf] at KC
  obtain ⟨c, hc'⟩ : ∃ x, x = ((1 - d) + z) ^ 2 / (4 * h) * (Q * (1 - q / Q) ^ 2) := ⟨_, rfl⟩
  have cm : c ≤ 0.192 * min (1 / 3) ((1 - f) / 2) := by
    refine c80_cost (K3 := 0.70) (B := 0.192) (U := 0.892) (H := 19 / 12 * b - 3 / 16) b0 a0 p2 h0 kz0.le kz1
      rfl H0' hH al (by norm_num) ?_ (by norm_num) x0 hc' KC.2.2
    have := mul_nonneg (show 0 ≤ b - 0.18 by linarith only [bl]) (show 0 ≤ 0.30 - b by linarith only [b3])
    nlinarith only [this, bl, b3]
  have c3 : c ≤ 0.064 := by
    have := min_le_left (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [cm, this]
  have c2 : c ≤ 0.096 * (1 - f) := by
    have := min_le_right (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [cm, this]
  -- `q = .434 r²`
  obtain ⟨r, hr⟩ : ∃ x, x = sqrt (q / 0.434) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (div_pos q0 (by norm_num))
  have r1 : r ≤ 1 := by
    rw [hr, sqrt_le_one, div_le_one (by norm_num)]; exact qmax
  have eq : q = 0.434 * r ^ 2 := by
    rw [hr, sq_sqrt (div_pos q0 (by norm_num)).le]; ring
  have lr : (0.775 + 0.46 * t) * r ≤ f := by
    rw [hf]
    refine le_min ((mul_le_of_le_one_right (by linarith only [tl]) r1).trans (by linarith only [tu])) ?_
    refine c80_flr (qm := 0.434) (β := b / a) (B := 1 / a - 1) (lg := 0.835) (by norm_num) q0 eq r0 r1
      (div_nonneg b0.le a0.le) ?_ ?_ (by norm_num) ?_ ?_
    · rw [div_le_iff₀ a0, sub_mul, div_mul_cancel₀ _ a0.ne']; linarith only [bu]
    · rw [div_le_iff₀ a0]; linarith only [al, b3]
    · exact c80_exp_le (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial])
    · have k : 0 ≤ 0.8623 - 0.375 * (1 / a) - 0.46 * a := by
        have e' : 0.8623 - 0.375 * (1 / a) - 0.46 * a = (0.8623 * a - 0.375 - 0.46 * a ^ 2) / a := by field_simp
        rw [e']
        refine div_nonneg ?_ a0.le
        nlinarith only [mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au), al, au]
      linarith only [k, ht]
  have nl : 0.24 ≤ (1 - a) * (0.775 + 0.46 * t) := by
    have e' : (1 - a) * (0.775 + 0.46 * t) = (1 - a) * (0.775 * a + 0.46 * (a ^ 2 + a - 1)) / a := by
      rw [ht]; field_simp; ring
    rw [e', le_div_iff₀ a0]
    have k := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
    nlinarith only [k, mul_nonneg k a0.le, al, au]
  -- assembly
  have main := c80_s2 (x := 1 - f) tl tu r0.le r1 c3 c2 (by linarith only [lr])
  have N : c < Aa a * (D + (1 - a) * f / 2 + (e * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
    have Ag := (Aa_table (a := a) (by linarith only [al])).2.1 au
    have X : D + (1 - a) * f / 2 ≤ D + (1 - a) * f / 2 + (e * P - f * w / 2) := by linarith only [S0]
    have nf : 0 ≤ (1 - a) * f := mul_nonneg (by linarith only [a1]) f0.le
    have h1 : 1.19 * (D + (1 - a) * f / 2) ≤ Aa a * (D + (1 - a) * f / 2 + (e * P - f * w / 2)) :=
      mul_le_mul Ag X (by linarith only [D0, nf]) (by linarith only [Ag])
    have h2 := mul_le_mul_of_nonneg_left prod q0.le
    have h3 := mul_le_mul_of_nonneg_left Dt (show 0 ≤ 1.19 - 1.50 * q by linarith only [qmax])
    have h4 : 0.24 * r ≤ (1 - a) * f := by
      have k1 := mul_le_mul_of_nonneg_right nl r0.le
      have k2 := mul_le_mul_of_nonneg_left lr (show 0 ≤ 1 - a by linarith only [a1])
      linarith only [k1, k2]
    have h5 : r ^ 2 * (1 - f) ≤ r ^ 2 * (1 - (0.775 + 0.46 * t) * r) :=
      mul_le_mul_of_nonneg_left (by linarith only [lr]) (sq_nonneg _)
    have h6 : 0 ≤ r ^ 2 * (1 - f) := mul_nonneg (sq_nonneg _) x0
    have h7 : 0 ≤ r ^ 2 * t := mul_nonneg (sq_nonneg _) (by linarith only [tl])
    rw [eq] at h2 h3 ⊢
    linarith only [main, h1, h2, h3, h4, h5, h6, h7]
  refine c80_rk hd hz ht hf hs hD hγ hy (by linarith only [gl]) (by linarith only [gu]) yl yu ?_
  rw [← hQ, ← hh, ← hc', ← he]; exact N
end
end Smol1
