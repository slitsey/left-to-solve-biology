import Pos.C67
/-! C6: the coefficients, (4), the shifts, `η > .79`, and the case `q ≤ q_c` (PAPER.md 3959-3999). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- basic facts on `d, k, z, t, J` -/
lemma c6_geom {a b d t z k : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (bl : 0.09 ≤ b) (bu : b ≤ 0.13) (hd : d = a - b)
    (ht : t = 1 - (1 / a - a)) (hk : k = 1 - d) (hz : z = d * (1 - a ^ 2) / a) :
    (0.60 ≤ t ∧ t ≤ 0.674) ∧ 0 < z ∧ 0 < k ∧ k + z = 1 - d * t ∧ k + z ≤ 0.586 ∧ z = d * (1 - t) ∧
    z - k = a * (1 - a) - b * (1 + 1 / a - a) ∧ z - k ≤ 0.022 := by
  have a0 : 0 < a := by linarith only [al]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have d0 : 0.69 ≤ d := by linarith only [hd, al, bu]
  have ca : 0 < 1 - a ^ 2 := by nlinarith only [a0, au]
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos (by linarith only [d0]) ca) a0
  have tl : 0.60 ≤ t := by
    have i : t - 0.60 = (a ^ 2 - 1 + a * 0.40) / a := by rw [ht]; field_simp; ring
    have : 0 ≤ (a ^ 2 - 1 + a * 0.40) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al]
    linarith only [i, this]
  have tu : t ≤ 0.674 := by
    have := (c67_a al au).2.1
    rw [← ht] at this
    linarith only [this, au]
  have ez : z = d * (1 - t) := by rw [hz, ht]; field_simp; ring
  have e : k + z = 1 - d * t := by rw [hk, ez]; ring
  have eh : z - k = a * (1 - a) - b * (1 + 1 / a - a) := by rw [hz, hk, hd]; field_simp; ring
  refine ⟨⟨tl, tu⟩, z0, by linarith only [hk, hd, au, bl], e, ?_, ez, eh, ?_⟩
  · have := mul_le_mul d0 tl (by norm_num) (le_trans (by norm_num) d0)
    linarith only [e, this]
  · have c0 : 0 ≤ 1 + 1 / a - a := by
      have : 1 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
      linarith only [this, au]
    have m := mul_le_mul_of_nonneg_right bl c0
    have i : 0.022 - (a * (1 - a) - 0.09 * (1 + 1 / a - a))
        = (0.022 * a - a ^ 2 * (1 - a) + 0.09 * (a + 1 - a ^ 2)) / a := by field_simp; ring
    have : 0 ≤ (0.022 * a - a ^ 2 * (1 - a) + 0.09 * (a + 1 - a ^ 2)) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al, au, al0, mul_nonneg al0 a0.le]
    linarith only [i, this, m, eh]

/-- on the half shift `b ≤ .11` -/
lemma c6_b11 {a b z k : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (eh : z - k = a * (1 - a) - b * (1 + 1 / a - a))
    (J : -0.002 ≤ z - k) : b ≤ 0.11 := by
  have a0 : 0 < a := by linarith only [al]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  by_contra h
  have c0 : 0 ≤ 1 + 1 / a - a := by
    have : 1 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
    linarith only [this, au]
  have m := mul_le_mul_of_nonneg_right (not_le.1 h).le c0
  have i : -0.002 - (a * (1 - a) - 0.11 * (1 + 1 / a - a))
      = (-0.002 * a - a ^ 2 * (1 - a) + 0.11 * (a + 1 - a ^ 2)) / a := by field_simp; ring
  have : 0 < (-0.002 * a - a ^ 2 * (1 - a) + 0.11 * (a + 1 - a ^ 2)) / a := by
    refine div_pos ?_ a0
    nlinarith only [al, au, al0, mul_nonneg al0 a0.le]
  linarith only [i, this, m, eh, J]

/-- (4) for the rank-one choice -/
lemma c6_rank4 {a b d t z k σ : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (bl : 0.09 ≤ b) (bu : b ≤ 0.13) (hd : d = a - b)
    (ht : t = 1 - (1 / a - a)) (hk : k = 1 - d) (hz : z = d * (1 - a ^ 2) / a) (J : z - k < 0)
    (hσ : σ = z / (k + z)) :
    (0.45 ≤ σ ∧ σ < 0.5) ∧ 1 + d - 2 * σ ≤ 0.82 ∧ 0.19 < d - σ ∧ d - σ ≤ 0.31 := by
  obtain ⟨⟨tl, tu⟩, z0, k0, e, _, ez, -, -⟩ := c6_geom al au bl bu hd ht hk hz
  have a0 : 0 < a := by linarith only [al]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have kz0 : 0 < k + z := add_pos k0 z0
  have dl : a - 0.13 ≤ d := by linarith only [hd, bu]
  have d69 : 0.69 ≤ d := by linarith only [hd, al, bu]
  have du : d ≤ 0.76 := by linarith only [hd, au, bl]
  obtain ⟨c, hc⟩ : ∃ x, x = 1 / a - a := ⟨_, rfl⟩
  have ec : t = 1 - c := by rw [ht, hc]
  have ez' : z = c * d := by rw [ez, ec]; ring
  have cl : 0.32 ≤ c := by linarith only [ec, tu]
  have cu : c ≤ 0.40 := by linarith only [ec, tl]
  have s5 : σ < 0.5 := by rw [hσ, div_lt_iff₀ kz0]; linarith only [J]
  have key1 : 0.45 ≤ (a - 0.13) * (0.55 * c + 0.45) := by
    have i : (a - 0.13) * (0.55 * c + 0.45) - 0.45
        = ((a - 0.13) * (0.55 * (1 - a ^ 2) + 0.45 * a) - 0.45 * a) / a := by rw [hc]; field_simp
    have : 0 ≤ ((a - 0.13) * (0.55 * (1 - a ^ 2) + 0.45 * a) - 0.45 * a) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al, au, al0, mul_nonneg al0 a0.le]
    linarith only [i, this]
  have s4 : 0.45 ≤ σ := by
    rw [hσ, le_div_iff₀ kz0]
    have m := mul_le_mul_of_nonneg_right dl (show 0 ≤ 0.55 * c + 0.45 by linarith only [cl])
    linarith only [m, key1, ez', hk]
  have key2 : (a - 0.13 + 0.18) * (1 - (a - 0.13) + c * (a - 0.13)) ≤ 2 * (c * (a - 0.13)) := by
    have i : 2 * (c * (a - 0.13)) - (a - 0.13 + 0.18) * (1 - (a - 0.13) + c * (a - 0.13))
        = (2 * ((1 - a ^ 2) * (a - 0.13)) - (a + 0.05) * (a * (1.13 - a) + (1 - a ^ 2) * (a - 0.13))) / a := by
      rw [hc]; field_simp; ring
    have : 0 ≤ (2 * ((1 - a ^ 2) * (a - 0.13))
        - (a + 0.05) * (a * (1.13 - a) + (1 - a ^ 2) * (a - 0.13))) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al, au, al0, mul_nonneg al0 a0.le, mul_nonneg al0 (mul_nonneg a0.le a0.le)]
    linarith only [i, this]
  have lam : 1 + d - 2 * σ ≤ 0.82 := by
    have h : (d + 0.18) * (k + z) ≤ 2 * z := by
      rw [hk, ez']
      have slope : 0.82 - 1.82 * c - (1 - c) * (d + (a - 0.13)) ≤ 0 := by
        have := mul_le_mul (show 0.6 ≤ 1 - c by linarith only [cu])
          (show 1.38 ≤ d + (a - 0.13) by linarith only [d69, al]) (by norm_num) (by linarith only [cu])
        linarith only [this, cl]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 dl) slope
      linarith only [this, key2]
    have : d + 0.18 ≤ 2 * σ := by
      rw [hσ, mul_div_assoc', le_div_iff₀ kz0]; exact h
    linarith only [this]
  exact ⟨⟨s4, s5⟩, lam, by linarith only [d69, s5], by linarith only [du, s4]⟩

/-- `η > .79` -/
lemma c6_eta {b y : ℝ} (b0 : 0 < b) (bu : b ≤ 0.13) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (H : -2 * y ≤ 0.82) :
    0.79 ≤ etaB b y := by
  have p := mul_nonneg b0.le (sub_nonneg.2 bu)
  have m := c80_eta (b := b) (y := y) (Hm := 0.82) (L := 1.5874) b0 (by linarith only [bu]) yl yu H (by norm_num)
    (by norm_num [max_def]) (by nlinarith only [p, b0, bu])
  refine le_trans ?_ m
  nlinarith only [p, b0, bu, mul_nonneg p b0.le]

/-- `S ≥ 0` -/
lemma c6_S0 {a b P q u w M f y : ℝ} (A : Adm a b P q u w M) (a0 : 0 < a) (b0 : 0 < b) (bu : b ≤ 0.13)
    (f0 : 0 ≤ f) (fF : f ≤ 1.55 * q ^ (b / a)) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (H : -2 * y ≤ 0.82) :
    0 ≤ etaB b y * P - f * w / 2 := by
  have w0 := A.w0
  have eta := c6_eta b0 bu yl yu H
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos A.Q0 _
  have s1 := mul_le_mul eta (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eta])
  have s2 := mul_le_mul_of_nonneg_right fF w0.le
  have n := mul_nonneg w0.le qb0.le
  linarith only [s1, s2, n]

/-- the difference is concave in `f`: checked at `f = 0, 1` -/
lemma c6_conc {f qc K : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (qc0 : 0 ≤ qc) (h0 : K < 1.096 * 0.19)
    (h1 : qc * (0.724 + 1.31 * 0.31) + K < 1.096 * 0.265) :
    qc * f ^ 6 * (0.724 + 1.31 * (0.31 + 0.425 * (1 - f))) + K < 1.096 * (0.19 + 0.075 * f) := by
  have p2 : f ^ 2 ≤ 1 := pow_le_one₀ f0 f1
  have p3 : f ^ 3 ≤ 1 := pow_le_one₀ f0 f1
  have p4 : f ^ 4 ≤ 1 := pow_le_one₀ f0 f1
  have p5 : f ^ 5 ≤ 1 := pow_le_one₀ f0 f1
  have n2 : 0 ≤ f ^ 2 := pow_nonneg f0 _
  have n3 : 0 ≤ f ^ 3 := pow_nonneg f0 _
  have n4 : 0 ≤ f ^ 4 := pow_nonneg f0 _
  have chord : f ^ 6 * (1.68685 - 0.55675 * f) ≤ f * 1.1301 := by
    have s : 0 ≤ 1.68685 * (1 + f + f ^ 2 + f ^ 3 + f ^ 4) - 0.55675 * (1 + f + f ^ 2 + f ^ 3 + f ^ 4 + f ^ 5) := by
      linarith only [f0, n2, n3, n4, p5]
    have k := mul_nonneg f0 (mul_nonneg (sub_nonneg.2 f1) s)
    linear_combination k
  have m := mul_le_mul_of_nonneg_left chord qc0
  have a0 := mul_le_mul_of_nonneg_left h0.le (sub_nonneg.2 f1)
  have e : qc * f ^ 6 * (0.724 + 1.31 * (0.31 + 0.425 * (1 - f))) = qc * (f ^ 6 * (1.68685 - 0.55675 * f)) := by ring
  rw [e]
  rcases eq_or_lt_of_le f0 with h | h
  · rw [← h]; norm_num; linarith only [h0]
  have a1 := mul_lt_mul_of_pos_left h1 h
  linarith only [m, a0, a1]

/-- the case `q ≤ q_c` -/
lemma c6_low {a b q f t g H C0 C1 X AA qc : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b) (bu : b ≤ 0.13)
    (hqc : qc = (1.55:ℝ) ^ (-(a / b))) (q0 : 0 < q) (f0 : 0 < f) (f1 : f ≤ 1) (qf : q = qc * f ^ (a / b))
    (A1 : 1.096 ≤ AA) (X1 : 0.19 + 0.075 * f ≤ X) (t1 : t ≤ 0.674) (g0 : 0 ≤ g)
    (g1 : g ≤ 0.31 + 0.425 * (1 - f)) (H0 : 0 ≤ H) (H1 : H ≤ 1.31) (C11 : C1 ≤ 0.05) (C00 : 0 ≤ C0)
    (hC : (C0 ≤ 90 ∧ b ≤ 0.11) ∨ C0 ≤ 43) :
    q * C1 + C0 * (qc / (3 * (a / b))) < AA * X - q * (t + g * H) := by
  have p63 : 6.3 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, bu]
  have p0 : 0 < a / b := by linarith only [p63]
  have qc0 : 0 < qc := by rw [hqc]; exact rpow_pos_of_pos (by norm_num) _
  have qf6 : q ≤ qc * f ^ 6 := by
    rw [qf]
    refine mul_le_mul_of_nonneg_left ?_ qc0.le
    have := rpow_le_rpow_of_exponent_ge f0 f1 (show (6:ℝ) ≤ a / b by linarith only [p63])
    rwa [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, rpow_natCast] at this
  have gH : g * H ≤ (0.31 + 0.425 * (1 - f)) * 1.31 := mul_le_mul g1 H1 H0 (g0.trans g1)
  have cost : t + g * H + C1 ≤ 0.724 + 1.31 * (0.31 + 0.425 * (1 - f)) := by linarith only [t1, gH, C11]
  have c0 : 0 ≤ 0.724 + 1.31 * (0.31 + 0.425 * (1 - f)) := by linarith only [f1]
  have m1 := mul_le_mul_of_nonneg_left cost q0.le
  have m2 := mul_le_mul_of_nonneg_right qf6 c0
  have mA := mul_le_mul A1 X1 (by linarith only [f0]) (le_trans (by norm_num) A1)
  have main : qc * f ^ 6 * (0.724 + 1.31 * (0.31 + 0.425 * (1 - f))) + C0 * (qc / (3 * (a / b)))
      < 1.096 * (0.19 + 0.075 * f) := by
    have K : ∀ Cm p1 qm : ℝ, C0 ≤ Cm → p1 ≤ a / b → 0 < p1 → qc ≤ qm → C0 * (qc / (3 * (a / b))) ≤ Cm * (qm / (3 * p1)) := by
      intro Cm p1 qm h1 h2 h3 h4
      refine mul_le_mul h1 ?_ (div_nonneg qc0.le (by linarith only [p0])) (C00.trans h1)
      exact div_le_div₀ (qc0.le.trans h4) h4 (by linarith only [h3]) (by linarith only [h2])
    have Q : ∀ (k m : ℕ) (e c : ℝ), 0 < m → e * m = k → 0 ≤ c → 1 ≤ c ^ m * 1.55 ^ k → e ≤ a / b → qc ≤ c := by
      intro k m e c m0 em c0' h he
      have h1 : qc ≤ (1.55:ℝ) ^ (-e) := by
        rw [hqc]; exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg he)
      refine h1.trans ?_
      rw [rpow_neg (by norm_num)]
      refine inv_le_of_inv_le₀ ?_ ?_
      · rcases eq_or_lt_of_le c0' with h' | h'
        · rw [← h', zero_pow m0.ne', zero_mul] at h; linarith only [h]
        · exact h'
      have c00 : 0 < c := by
        rcases eq_or_lt_of_le c0' with h' | h'
        · rw [← h', zero_pow m0.ne', zero_mul] at h; linarith only [h]
        · exact h'
      have i : c⁻¹ ^ m ≤ (1.55:ℝ) ^ k := by
        rw [inv_pow]
        exact (inv_le_iff_one_le_mul₀' (pow_pos c00 m)).2 h
      have := c80_rpow_lb (x := 1.55) (e := e) (c := c⁻¹) k m (by norm_num) m0 em i
      exact this
    rcases hC with ⟨C90, b11⟩ | C43
    · have p74 : 7.45 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, b11]
      have q39 : qc ≤ 0.039 := Q 149 20 7.45 0.039 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p74
      have k := K 90 7.45 0.039 C90 p74 (by norm_num) q39
      have h := c6_conc (f := f) (qc := qc) (K := 90 * (0.039 / (3 * 7.45))) f0.le f1 qc0.le (by norm_num)
        (by linarith only [q39])
      linarith only [h, k]
    · have q64 : qc ≤ 0.064 := Q 63 10 6.3 0.064 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p63
      have k := K 43 6.3 0.064 C43 p63 (by norm_num) q64
      have h := c6_conc (f := f) (qc := qc) (K := 43 * (0.064 / (3 * 6.3))) f0.le f1 qc0.le (by norm_num)
        (by linarith only [q64])
      linarith only [h, k]
  linarith only [main, m1, m2, mA]

end
end Smol1
