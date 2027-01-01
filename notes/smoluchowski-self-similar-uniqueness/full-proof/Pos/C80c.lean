import Pos.C80b
/-! C3, row `[2/3, .70]`, `b ≥ a/5`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the scalar inequality of row one -/
lemma c80_s1 {t f q c : ℝ} (tl : 1 / 6 ≤ t) (tu : t ≤ 0.272) (f0 : 0 ≤ f) (f1 : f ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 0.439) (q2 : q ≤ 0.611 * f ^ 2) (c3 : c ≤ 0.181 / 3) (c2 : c ≤ 0.0905 * (1 - f))
    (c1 : f ≤ 0.1 → c ≤ 0.049 * (1 + 2 * f + 2.5 * f ^ 2)) :
    c < 0.298 * t + 0.19 * f - q * (1.363 * t + 0.55 * (1 - f)) := by
  have K0 : 0 ≤ 1.363 * t + 0.55 * (1 - f) := by linarith only [tl, f1]
  rcases le_or_gt f 0.85 with fu | fu
  swap
  · have := mul_le_mul_of_nonneg_right q1 K0
    linarith only [this, c2, fu, f1, tu]
  refine lt_of_lt_of_le ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_right q2 K0) _)
  have tc : 0 ≤ 0.272 - t := by linarith only [tu]
  have tc' : 0 ≤ t - 1 / 6 := by linarith only [tl]
  rcases le_or_gt f (1 / 3) with fm | fm
  · have f2 : f ^ 2 ≤ 1 / 9 := (pow_le_pow_left₀ f0 fm 2).trans (le_of_eq (by norm_num))
    have pt := mul_nonneg tc' (show 0 ≤ 0.298 - 0.611 * 1.363 * f ^ 2 by linarith only [f2])
    rcases le_or_gt f 0.1 with fs | fs
    · have := c1 fs
      have s := mul_le_mul_of_nonneg_left fs f0
      have c : 0 ≤ f ^ 3 := pow_nonneg f0 3
      nlinarith only [this, s, pt, f0, fs, c, sq_nonneg f]
    · have a0 : 0 ≤ f - 0.1 := by linarith only [fs]
      have b0 : 0 ≤ 1 / 3 - f := by linarith only [fm]
      have k := mul_nonneg a0 b0
      have c : 0 ≤ f ^ 3 := pow_nonneg f0 3
      nlinarith only [c3, pt, k, a0, b0, c, mul_nonneg k f0, mul_nonneg a0 (sq_nonneg f)]
  · have a0 : 0 ≤ f - 1 / 3 := by linarith only [fm]
    have b0 : 0 ≤ 0.85 - f := by linarith only [fu]
    have B1 : 0 < 0.298 / 6 - 0.0905 * (1 - f) + 0.19 * f - 0.611 * f ^ 2 * (1.363 / 6 + 0.55 * (1 - f)) := by
      norm_num only at a0 b0 ⊢
      linarith only [mul_nonneg (mul_nonneg a0 a0) a0, mul_nonneg (mul_nonneg a0 a0) b0,
        mul_nonneg (mul_nonneg a0 b0) b0, mul_nonneg (mul_nonneg b0 b0) b0]
    have B2 : 0 < 0.298 * 0.272 - 0.0905 * (1 - f) + 0.19 * f - 0.611 * f ^ 2 * (1.363 * 0.272 + 0.55 * (1 - f)) := by
      norm_num only at a0 b0 ⊢
      linarith only [mul_nonneg (mul_nonneg a0 a0) a0, mul_nonneg (mul_nonneg a0 a0) b0,
        mul_nonneg (mul_nonneg a0 b0) b0, mul_nonneg (mul_nonneg b0 b0) b0]
    obtain ⟨l, hl⟩ : ∃ x, x = (t - 1 / 6) / (0.272 - 1 / 6) := ⟨_, rfl⟩
    have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg tc' (by norm_num)
    have l1 : l ≤ 1 := by rw [hl, div_le_one (by norm_num)]; linarith only [tu]
    have et : t = (1 - l) / 6 + l * 0.272 := by rw [hl]; ring
    have m : 0 < (1 - l) * (0.298 / 6 - 0.0905 * (1 - f) + 0.19 * f - 0.611 * f ^ 2 * (1.363 / 6 + 0.55 * (1 - f)))
        + l * (0.298 * 0.272 - 0.0905 * (1 - f) + 0.19 * f - 0.611 * f ^ 2 * (1.363 * 0.272 + 0.55 * (1 - f))) := by
      rcases lt_or_eq_of_le l1 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [h]) B1) (mul_nonneg l0 B2.le)
      · rw [h, sub_self, zero_mul, zero_add, one_mul]; exact B2
    refine lt_of_le_of_lt c2 (sub_pos.1 (lt_of_lt_of_eq m ?_))
    rw [et]; ring

set_option maxHeartbeats 400000 in
lemma c80_one {a b F P q u w M : ℝ} (pt : Pt a b P q u w M) (b0 : 0 < b) (al : 2 / 3 ≤ a) (au : a ≤ 0.70)
    (bl : a / 5 ≤ b) (bu : a + b < 1) (hF : C80F a b F) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b F (z / (k + z)) Corr.zero (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w := by
  obtain ⟨F1, FL, Hm, Lm, Hm0, HmL, Lpos, Feta, FH⟩ := hF
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b3 : b ≤ 1 / 3 := by linarith only [al, bu]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have F0 : 0 < F := by linarith only [F1]
  have p2 : 2 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, bu]
  have p0 : 0 < a / b := by linarith only [p2]
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := F) b0 a0 F0 q0
  obtain ⟨d, hd⟩ : ∃ x, x = a - b := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ x, x = d * (1 - a ^ 2) / a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b F q := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ x, x = z / ((1 - d) + z) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x, x = d - s := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x, x = s + (1 - f) * ((1 - a) - w) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -((1 + d - 2 * s) - (1 - u) - f * w - (1 - f) * (1 - a)) / 2 := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  have dl : 1 / 3 ≤ d := by linarith only [hd, al, bu]
  have du : d ≤ 0.56 := by linarith only [hd, au, bl]
  have d0 : 0 < d := by linarith only [dl]
  have ca : 0 < 1 - a ^ 2 := by nlinarith only [a0, a1]
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos d0 ca) a0
  have tl : 1 / 6 ≤ t := by
    have : 1 / a ≤ 1.5 := by rw [div_le_iff₀ a0]; linarith only [al]
    linarith only [ht, this, al]
  have tu : t ≤ 0.272 := by
    have : 1.428 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
    linarith only [ht, this, au]
  have ezt : z = d * (1 - t) := by rw [hz, ht]; field_simp; ring
  have ekz : (1 - d) + z = 1 - d * t := by rw [ezt]; ring
  have dt1 := mul_le_mul_of_nonneg_left tl d0.le
  have dt2 := mul_le_mul_of_nonneg_left tu d0.le
  have kz0 : 0 < (1 - d) + z := by linarith only [du, z0]
  have kz1 : (1 - d) + z ≤ 17 / 18 := by linarith only [ekz, dt1, dl]
  have ph : a / b * ((1 - d) - z) = 1 - a * (1 - a) * (a / b - 1) := by
    rw [hz, hd]; have := b0.ne'; have := a0.ne'; field_simp; ring
  have an : a * (1 - a) ≤ 2 / 9 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 al) (show 0 ≤ a - 1 / 3 by linarith only [al])]
  have p5 : a / b ≤ 5 := by rw [div_le_iff₀ b0]; linarith only [bl]
  have ph' : (11 - 2 * (a / b)) / 9 ≤ a / b * ((1 - d) - z) := by
    have := mul_le_mul_of_nonneg_right an (show 0 ≤ a / b - 1 by linarith only [p2])
    linarith only [this, ph]
  have h0 : 0 < (1 - d) - z := by
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ ph') p0.le
    linarith only [p5]
  have s2 : (d + 0.253) / 2 ≤ s := by
    have key : (d + 0.253) * ((1 - d) * a + d * (1 - a ^ 2)) ≤ 2 * (d * (1 - a ^ 2)) := by
      have v1 : 0 ≤ a - 2 / 3 := by linarith only [al]
      have v2 : 0 ≤ 0.70 - a := by linarith only [au]
      have v3 : 0 ≤ d - 1 / 3 := by linarith only [dl]
      have v4 : 0 ≤ 0.56 - d := by linarith only [du]
      have v5 : 0 ≤ d - (2 * a - 1) := by linarith only [hd, bu]
      rcases le_or_gt d 0.40 with c | c
      · have v6 : 0 ≤ 0.40 - d := by linarith only [c]
        have v7 : 0 ≤ (1 + d) / 2 - a := by linarith only [v5]
        nlinarith only [mul_nonneg v3 v6, mul_nonneg v7 v1, mul_nonneg (mul_nonneg v7 v1) d0.le, mul_nonneg v7 d0.le,
          mul_nonneg (mul_nonneg v3 v6) d0.le, v7, v3, v6, mul_nonneg v7 v3, mul_nonneg (mul_nonneg v7 v3) d0.le,
          mul_nonneg (mul_nonneg v7 v7) d0.le]
      · have v6 : 0 ≤ d - 0.40 := by linarith only [c]
        nlinarith only [v1, v2, v4, v6, mul_nonneg v2 v6, mul_nonneg v2 v4, mul_nonneg (mul_nonneg v2 v1) d0.le,
          mul_nonneg v6 v4, mul_nonneg (mul_nonneg v2 v6) d0.le, mul_nonneg (mul_nonneg v6 v4) v2]
    have e : s = d * (1 - a ^ 2) / ((1 - d) * a + d * (1 - a ^ 2)) := by
      rw [hs, hz]; have := a0.ne'; field_simp
    have den : 0 < (1 - d) * a + d * (1 - a ^ 2) := add_pos (mul_pos (by linarith only [du]) a0) (mul_pos d0 ca)
    rw [e, div_le_div_iff₀ two_pos den]
    linarith only [key]
  have s5 : s ≤ 0.5 := by rw [hs, div_le_iff₀ kz0]; linarith only [h0]
  have eD : D = t * d * (1 - d) / (1 - d * t) := by
    have h := (D_rank (a := a) (b := b) a0 (by rw [← hd, ← hz]; exact kz0.ne')).2
    simp only [← hd, ← hz, ← ht] at h
    rw [hD, hs]; exact h
  have Dt : 0.235 * t ≤ D := by
    have dk : 2 / 9 ≤ d * (1 - d) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 dl) (show 0 ≤ 2 / 3 - d by linarith only [du])]
    rw [eD, ← ekz, le_div_iff₀ kz0]
    have := mul_le_mul_of_nonneg_left (show 0.235 * ((1 - d) + z) ≤ d * (1 - d) by linarith only [dk, kz1])
      (show 0 ≤ t by linarith only [tl])
    linarith only [this]
  have D0 : 0.039 ≤ D := by linarith only [Dt, tl]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.70 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * (1 / 3) := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : -0.06 ≤ γ := by linarith only [hγ, m1, f0, s2, dl]
  have gu : γ ≤ 2 / 3 := by linarith only [hγ, m2, f0, s5]
  have g3 : 0.629 * (q * (1 - w)) ≤ 1 - u := by
    have R := R_ge A
    have M13 : M ^ (1 - a) ≤ 1.5875 := by
      refine (rpow_le_rpow A.M0.le A.M4 (by linarith only [a1])).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 1 / 3 by linarith only [al])).trans ?_
      exact c80_rpow_ub 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := R.trans (mul_le_mul_of_nonneg_right (show M ^ (1 - a) - q ≤ 1.5875 by linarith only [M13, q0])
      (show 0 ≤ 1 - u by linarith only [u1]))
    linarith only [this, u1]
  have qmax : q ≤ 0.439 := ((q_table pt).1 al au).1
  have qf : q ≤ f := by
    rw [hf]
    refine le_min (by linarith only [qmax]) ?_
    have : q ^ (1:ℝ) ≤ q ^ (b / a) := rpow_le_rpow_of_exponent_ge q0 (by linarith only [qmax])
      (by rw [div_le_one a0]; linarith only [al, b3])
    rw [rpow_one] at this
    exact this.trans (le_mul_of_one_le_left (rpow_nonneg q0.le _) (by linarith only [F1]))
  have fw : 0.629 * (q * w) ≤ f * w := by
    have := mul_le_mul_of_nonneg_right qf w0.le
    have : 0 ≤ q * w := mul_nonneg q0.le w0.le
    linarith
  have eL : 1 + d - 2 * s = 1 - d + 2 * D := by rw [hD]; ring
  have Lam : 1 + d - 2 * s ≤ 0.747 := by linarith only [s2]
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have yl : -0.43 ≤ y := by
    have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
    linarith only [hy, this, fw0, u1, Lam]
  have yu : y ≤ 0.40 := by
    have k1 : 0 ≤ (1 - f) * w := mul_nonneg x0 w0.le
    have k2 : (1 - f) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith only [a1]) (by linarith only [f0])
    linarith only [hy, k1, k2, wu, eL, D0, hd, bl, al]
  -- the past channel
  have H : -2 * y ≤ Hm := by
    refine le_trans ?_ (FH q q0 qmax)
    have k : 0.30 * (1 - f) ≤ (1 - f) * (1 - a) := by
      have := mul_le_mul_of_nonneg_left (show 0.30 ≤ 1 - a by linarith only [au]) x0
      linarith only [this]
    have fF' := mul_le_mul_of_nonneg_left fF (show (0:ℝ) ≤ 0.30 by norm_num)
    linarith only [hy, Lam, k, fF', g3, fw]
  have eta := c80_eta (L := Lm) b0 b3 yl yu H Hm0 HmL Lpos
  obtain ⟨e, he⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  rw [← he] at eta
  have eF : F / 2 ≤ e := Feta.trans eta
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have S0 : 0 ≤ e * P - f * w / 2 := by
    have s1 := mul_le_mul eF (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eF, F0])
    have s2' := mul_le_mul_of_nonneg_right fF w0.le
    linarith only [s1, s2']
  -- the short coefficient
  have Ha : Hs a γ / a ≤ 1.54 := by
    have H0 := (Ha0_table al (by linarith only [au])).1 au
    rcases le_or_gt 0 γ with c | c
    · have h := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0) (by norm_num) c) a0.le
      linarith only [h, H0]
    have J : hc a 1 / a ≤ 4 / 9 := by
      rw [c80_J1 a0]
      nlinarith only [mul_nonneg (sub_nonneg.2 al) (show 0 ≤ a + 5 / 3 by linarith only [a0])]
    have h := c80_Ha_neg (y := γ) (y0 := -0.06) a0 a1 gl (by norm_num) (by norm_num) H0 J
    exact h.trans (by norm_num)
  have HaN : 0 ≤ Hs a γ / a := c80_Ha_nn a0 a1 (by linarith only [gl])
  have prod : (d - γ) * (Hs a γ / a) ≤ (D + 0.35 * (1 - f)) * 1.54 := by
    have dg : d - γ ≤ D + 0.35 * (1 - f) := by linarith only [hD, hγ, m1]
    exact mul_le_mul dg Ha HaN (by linarith only [D0, x0])
  -- the cost
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b F q := ⟨_, rfl⟩
  have KC := K_cost (a := a) (F := F) b0 (by linarith only [al, b3]) F0 q0
  rw [← hQ, ← hf] at KC
  rw [← hQ] at fc
  have Q0' : 0 < Q := by linarith only [KC.1, q0]
  obtain ⟨qc, hqc⟩ : ∃ x, x = F ^ (-(a / b)) := ⟨_, rfl⟩
  rw [← hqc] at KC fc
  have qc0 : 0 < qc := hqc ▸ rpow_pos_of_pos F0 _
  obtain ⟨K, hK⟩ : ∃ x, x = ((1 - d) + z) ^ 2 / (4 * ((1 - d) - z)) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; exact div_nonneg (sq_nonneg _) (by linarith only [h0])
  have KL : K * qc / (a / b) ≤ 0.181 := by
    have e1 : K * qc / (a / b) = ((1 - d) + z) ^ 2 * qc / (4 * (a / b * ((1 - d) - z))) := by
      rw [hK]; have := h0.ne'; have := p0.ne'; field_simp
    rw [e1, div_le_iff₀ (mul_pos (by norm_num) (mul_pos p0 h0))]
    have k1 : (1 - d) + z ≤ (8 + b / a) / 9 := by
      have ed : d = a * (1 - b / a) := by rw [hd]; field_simp
      have ba : b / a ≤ 1 := by rw [div_le_one a0]; linarith only [al, b3]
      have : 2 / 3 * (1 - b / a) ≤ d := by
        rw [ed]; exact mul_le_mul_of_nonneg_right al (by linarith only [ba])
      linarith only [this, ekz, dt1]
    have k2 := pow_le_pow_left₀ kz0.le k1 2
    have FQ : F ^ (a / b) * qc = 1 := by
      rw [hqc, ← rpow_add F0, add_neg_cancel, rpow_zero]
    have k3 := mul_le_mul_of_nonneg_right FL qc0.le
    rw [mul_assoc, FQ, mul_one] at k3
    have k4 := mul_le_mul_of_nonneg_right k2 qc0.le
    linarith only [k3, k4, ph']
  obtain ⟨c, hc'⟩ : ∃ x, x = K * (Q * (1 - q / Q) ^ 2) := ⟨_, rfl⟩
  have cm : c ≤ 0.181 * min (1 / 3) ((1 - f) / 2) := by
    rw [hc']
    refine (mul_le_mul_of_nonneg_left KC.2.2 K0).trans ?_
    have m0 : 0 ≤ min (1 / 3) ((1 - f) / 2) := le_min (by norm_num) (by linarith only [x0])
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right KL m0)
    ring
  have c3 : c ≤ 0.181 / 3 := by
    have := min_le_left (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [cm, this]
  have c2 : c ≤ 0.0905 * (1 - f) := by
    have := min_le_right (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [cm, this]
  have c1 : f ≤ 0.1 → c ≤ 0.049 * (1 + 2 * f + 2.5 * f ^ 2) := by
    intro fs
    rcases fc with ⟨fl, -, eQ⟩ | ⟨fe, -⟩
    swap
    · linarith only [fe, fs]
    have r0 : 0 ≤ q / Q := div_nonneg q0.le Q0'.le
    have r1 : q / Q ≤ 1 := by rw [div_le_one Q0']; linarith only [KC.1]
    have h1 : c ≤ K * Q := by
      rw [hc']
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right Q0'.le ?_) K0
      exact pow_le_one₀ (by linarith only [r1]) (by linarith only [r0])
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at eQ p2 p0 KL
    have KL' : K * qc ≤ 0.181 * p := (div_le_iff₀ p0).1 KL
    have pe : p * exp (-(p * (1 - f))) ≤ 2 * exp (-(2 * (1 - f))) := by
      have e2 : exp (-(2 * (1 - f))) = exp (-(p * (1 - f))) * exp ((p - 2) * (1 - f)) := by
        rw [← exp_add]; congr 1; ring
      have : p ≤ 2 * exp ((p - 2) * (1 - f)) := by
        have h := add_one_le_exp ((p - 2) * (1 - f))
        have := mul_le_mul_of_nonneg_left (show 0.9 ≤ 1 - f by linarith only [fs]) (show 0 ≤ p - 2 by linarith only [p2])
        linarith only [h, this, p2]
      rw [e2]
      have := mul_le_mul_of_nonneg_right this (exp_pos (-(p * (1 - f)))).le
      linarith only [this]
    have ex : exp (-(2 * (1 - f))) ≤ 0.13534 * (1 + 2 * f + 2.5 * f ^ 2) := by
      rw [show -(2 * (1 - f)) = -1 + (-1) + 2 * f by ring, exp_add, exp_add]
      have e1 := Real.exp_neg_one_lt_d9
      have em : exp (-1) * exp (-1) ≤ 0.13534 :=
        (mul_le_mul e1.le e1.le (exp_pos _).le (by norm_num)).trans (by norm_num)
      have e2 : exp (2 * f) ≤ 1 + 2 * f + 2.5 * f ^ 2 := by
        have h := Real.exp_bound' (x := 2 * f) (by linarith only [f0]) (by linarith only [fs]) (n := 3) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        have c : f ^ 3 ≤ 0.1 * f ^ 2 := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right fs (sq_nonneg f)
        nlinarith only [h, c, sq_nonneg f]
      exact mul_le_mul em e2 (exp_pos _).le (by norm_num)
    have h2 : K * Q ≤ 0.181 * (p * exp (-(p * (1 - f)))) := by
      rw [eQ]
      have := mul_le_mul_of_nonneg_right KL' (exp_pos (-(p * (1 - f)))).le
      linarith only [this]
    have : 0 ≤ 1 + 2 * f + 2.5 * f ^ 2 := by positivity
    linarith only [h1, h2, pe, ex, this]
  have q611 : q ≤ 0.611 * f ^ 2 := by
    rcases fc with ⟨fl, eq, -⟩ | ⟨fe, -⟩
    swap
    · rw [fe]; linarith only [qmax]
    rw [eq]
    have h1 : qc ≤ 0.611 := by
      rw [hqc]
      refine (rpow_le_rpow_of_exponent_le (by linarith only [F1]) (neg_le_neg p2)).trans ?_
      rw [rpow_neg F0.le, rpow_two]
      refine le_trans (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) F1 2)) (by norm_num)
    have h2 : f ^ (a / b) ≤ f ^ 2 := by
      rw [← rpow_two]; exact rpow_le_rpow_of_exponent_ge f0 f1 p2
    exact mul_le_mul h1 h2 (rpow_nonneg f0.le _) (by norm_num)
  -- assembly
  have main := c80_s1 tl tu f0.le f1 q0.le qmax q611 c3 c2 c1
  have N : c < Aa a * (D + (1 - a) * f / 2 + (e * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
    have Ag := (Aa_table (a := a) (by linarith only [al])).1 au
    have nf : 0.30 * f ≤ (1 - a) * f := mul_le_mul_of_nonneg_right (by linarith only [au]) f0.le
    have X : D + 0.15 * f ≤ D + (1 - a) * f / 2 + (e * P - f * w / 2) := by linarith only [nf, S0]
    have h1 : 1.27 * (D + 0.15 * f) ≤ Aa a * (D + (1 - a) * f / 2 + (e * P - f * w / 2)) :=
      mul_le_mul Ag X (by linarith only [D0, f0]) (by linarith only [Ag])
    have h2 := mul_le_mul_of_nonneg_left prod q0.le
    have h3 := mul_le_mul_of_nonneg_left Dt (show 0 ≤ 1.27 - 1.54 * q by linarith only [qmax])
    have h4 : q * t ≤ 0.439 * t := mul_le_mul_of_nonneg_right qmax (by linarith only [tl])
    have h5 : 0 ≤ q * (1 - f) := mul_nonneg q0.le x0
    have h6 : 0 ≤ q * t := mul_nonneg q0.le (by linarith only [tl])
    linarith only [main, h1, h2, h3, h4, h5, h6, tl, f0]
  refine c80_rk hd hz ht hf hs hD hγ hy (by linarith only [gl]) (by linarith only [gu]) yl yu ?_
  rw [← hQ, ← hK, ← hc', ← he]; exact N

theorem c80_row1 {a b : ℝ} (b0 : 0 < b) (al : 2 / 3 ≤ a) (au : a ≤ 0.70) (bl : a / 5 ≤ b) (bu : a + b < 1) :
    InjAt a b := by
  obtain ⟨F, hF⟩ := c80_Fex b0 al au bl bu
  have a0 : 0 < a := by linarith only [al]
  have ab : b < a := by linarith only [al, bu]
  have F0 : 0 < F := by linarith only [hF.1]
  have d0 : 0 < a - b := by linarith only [ab]
  have ezt : (a - b) * (1 - a ^ 2) / a = (a - b) * (1 / a - a) := by field_simp
  have t1 : 1 / a - a < 1 := by
    have : 1 / a ≤ 1.5 := by rw [div_le_iff₀ a0]; linarith only [al]
    linarith only [this, al]
  have kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b) := by
    have e : (1 - (a - b)) - (a - b) * (1 - a ^ 2) / a = b * (1 + a - a ^ 2) / a - a * (1 - a) := by
      field_simp; ring
    have h : a * (1 - a) < b * (1 + a - a ^ 2) / a := by
      rw [lt_div_iff₀ a0]
      have c : 0 ≤ 1 + a - a ^ 2 := by nlinarith only [a0, au]
      have m := mul_le_mul_of_nonneg_right bl c
      nlinarith only [m, mul_pos a0 (mul_pos (show 0 < 2 * a - 1 by linarith only [al]) (show 0 < 2 * a - 1 by linarith only [al]))]
    linarith only [e, h]
  exact inj_rank (F := F) b0 ab bu (by linarith only [al, bu]) F0 Corr.zero kz t1 (fun P q u w M pt => c80_one pt b0 al au bl bu hF)
end
end Smol1
