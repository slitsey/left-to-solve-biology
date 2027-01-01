import Pos.C80a
/-! C3: common facts for the rank-one choice, and the row `[2/3, .70]`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- reduction of `Good` for the rank-one choice -/
lemma c80_rk {a b F P q u w d z t f s D γ y : ℝ} (hd : d = a - b) (hz : z = d * (1 - a ^ 2) / a)
    (ht : t = 1 - (1 / a - a)) (hf : f = fQ a b F q) (hs : s = z / ((1 - d) + z)) (hD : D = d - s)
    (hγ : γ = s + (1 - f) * ((1 - a) - w) / 2)
    (hy : y = -((1 + d - 2 * s) - (1 - u) - f * w - (1 - f) * (1 - a)) / 2)
    (g1 : -0.99 ≤ γ) (g2 : γ ≤ 0.99) (y1 : -0.43 ≤ y) (y2 : y ≤ 0.40)
    (N : ((1 - d) + z) ^ 2 / (4 * ((1 - d) - z)) * (Qst a b F q * (1 - q / Qst a b F q) ^ 2)
      < Aa a * (D + (1 - a) * f / 2 + (etaB b y * P - f * w / 2))
        - q * (t + (d - γ) * (Hs a γ / a))) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b F (z / (k + z)) Corr.zero (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w := by
  intro k z'
  have ez : z' = z := by simp only [z', hz, hd]
  have ek : k = 1 - d := by simp only [k, hd]
  have es : z' / (k + z') = s := by rw [ez, ek, hs]
  have eA : gmA a b F s Corr.zero P q u w = γ := by
    unfold gmA; rw [dlt_zero, ← hf, sub_zero, hγ]
  have eB : gmB a b F s Corr.zero P q u w = y := by
    unfold gmB; rw [dlt_zero, ← hf, ← hd, hy]; ring
  have eN : Ncost a b F s Corr.zero P q u w
      = Aa a * (D + (1 - a) * f / 2 + (etaB b y * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
    unfold Ncost Aa
    rw [dlt_zero, eA, eB, ← hf, ← hd, ← ht, hD, add_zero]
  rw [es]
  refine ⟨?_, ?_, ?_⟩
  · rw [eA]; exact ⟨g1, g2⟩
  · rw [eB]; exact ⟨y1, y2⟩
  · rw [Qtl_zero, eN, ez, ek]
    refine lt_of_eq_of_lt ?_ N
    ring

/-- `η ≥ (1+.29b)(1-b²-bL)` -/
lemma c80_eta {b y Hm L : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (H : -2 * y ≤ Hm) (H0 : 0 ≤ Hm) (hL : 0.40 + 0.97 * Hm + 1.40 * max (Hm - 0.54) 0 ≤ L)
    (pos : 0 ≤ 1 - b ^ 2 - b * L) : (1 + 0.29 * b) * (1 - b ^ 2 - b * L) ≤ etaB b y := by
  have h1 : max (-2 * y) 0 ≤ Hm := max_le H H0
  have h2 : max (max (-2 * y) 0 - 0.54) 0 ≤ max (Hm - 0.54) 0 := max_le_max (by linarith only [h1]) le_rfl
  have s := mul_le_mul_of_nonneg_left (show 0.40 + 0.97 * max (-2 * y) 0 + 1.40 * max (max (-2 * y) 0 - 0.54) 0 ≤ L by
    linarith only [h1, h2, hL]) b0.le
  have h := etaB_ge (G := 1 + 0.29 * b) b0 b1 yl yu (by linarith only [b0]) (Gb29 b0 b1) (by linarith only [s, pos])
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [s]) (by linarith only [b0])) h

/-- short shift below zero: separate the first term -/
lemma c80_Ha_neg {a y y0 H0 J : ℝ} (a0 : 0 < a) (a1 : a < 1) (l : y0 ≤ y) (y00 : y0 ≤ 0) (m : -0.5 ≤ y0)
    (h0 : Hs a 0 / a ≤ H0) (hJ : hc a 1 / a ≤ J) :
    Hs a y / a ≤ J / (1 + y0) + (H0 - J) / (1 + y0 / 2) := by
  have p1 : (0:ℝ) < 1 + y0 := by linarith only [m]
  have p2 : (0:ℝ) < 1 + y0 / 2 := by linarith only [m]
  have s := Hs_summable a0 a1 (y := y0) m
  have s0 := Hs_summable a0 a1 (y := 0) (by norm_num)
  refine (div_le_div_of_nonneg_right (Hs_anti a0 a1 m l) a0.le).trans ?_
  have key : Hs a y0 ≤ hc a 1 / (1 + y0) + (Hs a 0 - hc a 1) / (1 + y0 / 2) := by
    have e1 := s.tsum_eq_zero_add
    have e0 := s0.tsum_eq_zero_add
    rw [← c80_Ha_eq] at e1 e0
    have t1 := (summable_nat_add_iff 1).2 s
    have t0 := (summable_nat_add_iff 1).2 s0
    have le : ∑' i : ℕ, hc a (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + y0)
        ≤ (∑' i : ℕ, hc a (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + 0)) / (1 + y0 / 2) := by
      rw [← tsum_div_const]
      refine Summable.tsum_le_tsum (fun i => ?_) t1 (t0.div_const _)
      have i0 := i.cast_nonneg (α := ℝ)
      have h := (hc_pos a0 a1 (i + 1 + 1)).le
      push_cast
      rw [div_div]
      refine div_le_div_of_nonneg_left h (by positivity) ?_
      have := mul_nonpos_of_nonneg_of_nonpos i0 y00
      nlinarith only [this, i0, y00]
    have z0 : hc a (0 + 1) / (((0:ℕ):ℝ) + 1 + y0) = hc a 1 / (1 + y0) := by norm_num
    have z1 : hc a (0 + 1) / (((0:ℕ):ℝ) + 1 + 0) = hc a 1 := by norm_num
    rw [z0] at e1
    rw [z1] at e0
    have er : ∑' i : ℕ, hc a (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + 0) = Hs a 0 - hc a 1 := by linarith only [e0]
    rw [er] at le
    linarith only [e1, le]
  refine (div_le_div_of_nonneg_right key a0.le).trans ?_
  have c0 : 0 ≤ (1 + y0)⁻¹ - (1 + y0 / 2)⁻¹ := sub_nonneg.2 (inv_anti₀ p1 (by linarith only [y00]))
  have e : (hc a 1 / (1 + y0) + (Hs a 0 - hc a 1) / (1 + y0 / 2)) / a
      = hc a 1 / a * ((1 + y0)⁻¹ - (1 + y0 / 2)⁻¹) + Hs a 0 / a * (1 + y0 / 2)⁻¹ := by
    ring
  have er : J / (1 + y0) + (H0 - J) / (1 + y0 / 2) = J * ((1 + y0)⁻¹ - (1 + y0 / 2)⁻¹) + H0 * (1 + y0 / 2)⁻¹ := by
    ring
  rw [e, er]
  exact add_le_add (mul_le_mul_of_nonneg_right hJ c0) (mul_le_mul_of_nonneg_right h0 (inv_nonneg.2 p2.le))

lemma c80_J1 {a : ℝ} (a0 : 0 < a) : hc a 1 / a = (1 - a) * (1 + a / 2) := by
  rw [hc_eq, pf_succ, pf_zero]; push_cast; field_simp; ring

/-! ## row one -/
/-- `L ≤ .181` on a `p` interval with constant `F` -/
lemma c80_L1 {p F p0 B l : ℝ} (F0 : 0 < F) (l0 : 0 ≤ l) (hl : l ≤ log F) (B0 : 0 < B) (hB : B ≤ F ^ p0)
    (p00 : p0 ≤ p) (p5 : p ≤ 5) (p2 : 2 ≤ p)
    (poly : (8 * p + 1) ^ 2 ≤ 6.516 * (11 - 2 * p) * p ^ 2 * (B * (1 + (p - p0) * l + ((p - p0) * l) ^ 2 / 2))) :
    (8 + 1 / p) ^ 2 ≤ 6.516 * (11 - 2 * p) * F ^ p := by
  have x0 : 0 ≤ (p - p0) * l := mul_nonneg (by linarith only [p00]) l0
  have pw : B * (1 + (p - p0) * l + ((p - p0) * l) ^ 2 / 2) ≤ F ^ p := by
    have h1 : F ^ p = F ^ p0 * exp ((p - p0) * log F) := by
      rw [show (p - p0) * log F = log F * (p - p0) by ring, ← rpow_def_of_pos F0, ← rpow_add F0]; congr 1; ring
    rw [h1]
    refine mul_le_mul hB ?_ (by positivity) (rpow_nonneg F0.le _)
    exact (quadratic_le_exp_of_nonneg x0).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hl (by linarith only [p00])))
  have pp : 0 < p := by linarith only [p2]
  have e : (8 + 1 / p) ^ 2 = (8 * p + 1) ^ 2 / p ^ 2 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  refine poly.trans ?_
  have := mul_le_mul_of_nonneg_left pw (show 0 ≤ 6.516 * (11 - 2 * p) * p ^ 2 from
    mul_nonneg (mul_nonneg (by norm_num) (by linarith only [p5])) (sq_nonneg _))
  exact this.trans (le_of_eq (by ring))

lemma c80_rpow_lb {x e c : ℝ} (k m : ℕ) (x0 : 0 ≤ x) (m0 : 0 < m) (em : e * m = k) (h : c ^ m ≤ x ^ k) : c ≤ x ^ e := by
  refine le_of_pow_le_pow_left₀ m0.ne' (rpow_nonneg x0 _) (h.trans (le_of_eq ?_))
  rw [← rpow_natCast (x ^ e) m, ← rpow_mul x0, em, rpow_natCast]
lemma c80_rpow_ub {x e c : ℝ} (k m : ℕ) (x0 : 0 ≤ x) (c0 : 0 ≤ c) (m0 : 0 < m) (em : e * m = k) (h : x ^ k ≤ c ^ m) :
    x ^ e ≤ c := by
  refine le_of_pow_le_pow_left₀ m0.ne' c0 (le_trans (le_of_eq ?_) h)
  rw [← rpow_natCast (x ^ e) m, ← rpow_mul x0, em, rpow_natCast]
lemma c80_log {F l : ℝ} (F0 : 0 < F) (l0 : 0 ≤ l) (h : (∑ i ∈ Finset.range 7, l ^ i / i.factorial) + l ^ 7 * 8 / 35280 ≤ F)
    (l1 : l ≤ 1) : l ≤ log F := by
  rw [le_log_iff_exp_le F0]
  refine (exp_bound' l0 l1 (n := 7) (by norm_num)).trans (le_trans (le_of_eq ?_) h)
  norm_num [Nat.factorial]

/-- the loss `H` -/
lemma c80_tan {F q q0 β p1 T : ℝ} (F0 : 0 ≤ F) (q00 : 0 < q0) (q0' : 0 < q) (q1 : q ≤ 1) (b0 : 1 / p1 ≤ β)
    (p10 : 1 ≤ p1) (hT : q0 ^ (1 / p1) ≤ T) (slope : 0.30 * F * T / (p1 * q0) ≤ 0.629) :
    0.30 * F * q ^ β - 0.629 * q ≤ 0.30 * F * T * (1 - 1 / p1) := by
  have pp : 0 < p1 := by linarith only [p10]
  have T0 : 0 ≤ T := (rpow_nonneg q00.le _).trans hT
  have h1 : q ^ β ≤ q ^ (1 / p1) := rpow_le_rpow_of_exponent_ge q0' q1 b0
  have h2 : q ^ (1 / p1) ≤ T * (1 + 1 / p1 * (q / q0 - 1)) := by
    have e : q = q0 * (1 + (q / q0 - 1)) := by field_simp; ring
    have s : -1 ≤ q / q0 - 1 := by
      have : 0 ≤ q / q0 := (div_pos q0' q00).le
      linarith only [this]
    have B := rpow_one_add_le_one_add_mul_self s (p := 1 / p1) (by positivity) (by rw [div_le_one pp]; exact p10)
    have nn : 0 ≤ 1 + (q / q0 - 1) := by linarith only [s]
    conv_lhs => rw [e]
    rw [mul_rpow q00.le nn]
    exact mul_le_mul hT B (rpow_nonneg nn _) T0
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 0.30 * F by linarith only [F0])
  have h4 := mul_le_mul_of_nonneg_right slope q0'.le
  have e : 0.30 * F * (T * (1 + 1 / p1 * (q / q0 - 1)))
      = 0.30 * F * T * (1 - 1 / p1) + 0.30 * F * T / (p1 * q0) * q := by
    have := pp.ne'
    have := q00.ne'
    field_simp; ring
  linarith only [h3, h4, e]

/-- what is needed of `F` -/
def C80F (a b F : ℝ) : Prop := 1.28 ≤ F ∧ (8 + b / a) ^ 2 ≤ 6.516 * (11 - 2 * (a / b)) * F ^ (a / b) ∧
  ∃ Hm Lm : ℝ, 0 ≤ Hm ∧ 0.40 + 0.97 * Hm + 1.40 * max (Hm - 0.54) 0 ≤ Lm ∧ 0 ≤ 1 - b ^ 2 - b * Lm ∧
    F / 2 ≤ (1 + 0.29 * b) * (1 - b ^ 2 - b * Lm) ∧
    ∀ q : ℝ, 0 < q → q ≤ 0.439 → 0.447 + 0.30 * F * q ^ (b / a) - 0.629 * q ≤ Hm

/-- one piece `p0 ≤ a/b ≤ p1` -/
lemma c80_piece {a b F p0 p1 B l q0 T Hm Lm bm : ℝ} (b0 : 0 < b) (a0 : 0 < a) (p2 : 2 ≤ a / b) (p5 : a / b ≤ 5)
    (lo : p0 ≤ a / b) (hi : a / b ≤ p1) (p11 : 1 ≤ p1) (F1 : 1.28 ≤ F) (l0 : 0 ≤ l) (hl : l ≤ log F) (B0 : 0 < B)
    (hB : B ≤ F ^ p0)
    (poly : (8 * (a / b) + 1) ^ 2 ≤ 6.516 * (11 - 2 * (a / b)) * (a / b) ^ 2
      * (B * (1 + (a / b - p0) * l + ((a / b - p0) * l) ^ 2 / 2)))
    (q00 : 0 < q0) (hT : q0 ^ (1 / p1) ≤ T) (slope : 0.30 * F * T / (p1 * q0) ≤ 0.629)
    (hH : 0.447 + 0.30 * F * T * (1 - 1 / p1) ≤ Hm) (H0 : 0 ≤ Hm)
    (hL : 0.40 + 0.97 * Hm + 1.40 * max (Hm - 0.54) 0 ≤ Lm) (L0 : 0.29 ≤ Lm)
    (bbm : b ≤ bm) (eta : F / 2 ≤ (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * Lm)) : C80F a b F := by
  have F0 : 0 < F := by linarith only [F1]
  have L := c80_L1 F0 l0 hl B0 hB lo p5 p2 poly
  have bm0 : 0 < bm := b0.trans_le bbm
  have mono : (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * Lm) ≤ (1 + 0.29 * b) * (1 - b ^ 2 - b * Lm) := by
    have e : (1 + 0.29 * b) * (1 - b ^ 2 - b * Lm) - (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * Lm)
        = (bm - b) * ((Lm - 0.29) + (bm + b) * (1 + 0.29 * Lm) + 0.29 * (bm ^ 2 + bm * b + b ^ 2)) := by ring
    have n : 0 ≤ (bm - b) * ((Lm - 0.29) + (bm + b) * (1 + 0.29 * Lm) + 0.29 * (bm ^ 2 + bm * b + b ^ 2)) := by
      have L1 : 0 ≤ Lm - 0.29 := by linarith only [L0]
      have L2 : 0 ≤ 1 + 0.29 * Lm := by linarith only [L0]
      exact mul_nonneg (by linarith only [bbm]) (by positivity)
    linarith only [e, n]
  have pos := eta.trans mono
  have pos' : 0 ≤ 1 - b ^ 2 - b * Lm :=
    (pos_of_mul_pos_right (lt_of_lt_of_le (show 0 < F / 2 by linarith only [F0]) pos) (by linarith only [b0])).le
  refine ⟨F1, by rw [← one_div_div]; exact L, Hm, Lm, H0, hL, pos', pos, fun q q0' q1 => ?_⟩
  have t := c80_tan F0.le q00 q0' (by linarith only [q1]) (β := b / a) (p1 := p1)
    (by rw [show b / a = 1 / (a / b) by rw [one_div_div]]
        exact one_div_le_one_div_of_le (by linarith only [p2]) hi) p11 hT slope
  linarith only [t, hH]

lemma c80_Fex {a b : ℝ} (b0 : 0 < b) (al : 2 / 3 ≤ a) (au : a ≤ 0.70) (bl : a / 5 ≤ b) (bu : a + b < 1) :
    ∃ F, C80F a b F := by
  have a0 : 0 < a := by linarith only [al]
  have b3 : b ≤ 1 / 3 := by linarith only [al, bu]
  have p2 : 2 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, bu]
  have p5 : a / b ≤ 5 := by rw [div_le_iff₀ b0]; linarith only [bl]
  have bm : ∀ c : ℝ, c ≤ a / b → 0 < c → b ≤ 0.70 / c := fun c h c0 => by
    rw [le_div_iff₀ c0, mul_comm]
    exact ((le_div_iff₀ b0).1 h).trans au
  rcases le_or_gt (a / b) 2.3 with c1 | c1
  · refine ⟨1.28, c80_piece (p0 := 2) (p1 := 2.3) (B := 1.6384) (l := 0.2468) (q0 := 0.1) (T := 0.368)
      (Hm := 0.527) (Lm := 0.912) (bm := 1 / 3) b0 a0 p2 p5 p2 c1 (by norm_num) le_rfl (by norm_num)
      (c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (by norm_num) (by norm_num) ?_ (by norm_num)
      (c80_rpow_ub 10 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num) b3 (by norm_num)⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at p2 c1 ⊢
    have s0 : 0 ≤ p - 2 := by linarith only [p2]
    have r0 : 0 ≤ 2.3 - p := by linarith only [c1]
    norm_num only at s0 r0 ⊢
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) s0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 r0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg r0 r0) (mul_nonneg r0 r0)) r0]
  rcases le_or_gt (a / b) 2.8 with c2 | c2
  · refine ⟨1.28, c80_piece (p0 := 2) (p1 := 2.8) (B := 1.6384) (l := 0.2468) (q0 := 0.12) (T := 0.47)
      (Hm := 0.564) (Lm := 0.982) (bm := 0.70 / 2.3) b0 a0 p2 p5 p2 c2 (by norm_num) le_rfl (by norm_num)
      (c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (by norm_num) (by norm_num) ?_ (by norm_num)
      (c80_rpow_ub 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num)
      (bm _ c1.le (by norm_num)) (by norm_num)⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at p2 c1 c2 ⊢
    have s0 : 0 ≤ p - 2.3 := by linarith only [c1]
    have r0 : 0 ≤ 2.8 - p := by linarith only [c2]
    norm_num only at s0 r0 ⊢
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) s0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 r0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg r0 r0) (mul_nonneg r0 r0)) r0]
  rcases le_or_gt (a / b) 3.4 with c3 | c3
  · refine ⟨1.4, c80_piece (p0 := 2.8) (p1 := 3.4) (B := 2.56) (l := 0.336) (q0 := 0.15) (T := 0.573)
      (Hm := 0.618) (Lm := 1.109) (bm := 0.70 / 2.8) b0 a0 p2 p5 c2.le c3 (by norm_num) (by norm_num) (by norm_num)
      (c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (by norm_num) (c80_rpow_lb 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ (by norm_num)
      (c80_rpow_ub 5 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num)
      (bm _ c2.le (by norm_num)) (by norm_num)⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at c2 c3 ⊢
    have s0 : 0 ≤ p - 2.8 := by linarith only [c2]
    have r0 : 0 ≤ 3.4 - p := by linarith only [c3]
    norm_num only at s0 r0 ⊢
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) s0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 r0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg r0 r0) (mul_nonneg r0 r0)) r0]
  rcases le_or_gt (a / b) 4 with c4 | c4
  · refine ⟨1.4, c80_piece (p0 := 3.4) (p1 := 4) (B := 3.13) (l := 0.336) (q0 := 0.15) (T := 0.623)
      (Hm := 0.644) (Lm := 1.171) (bm := 0.70 / 3.4) b0 a0 p2 p5 c3.le c4 (by norm_num) (by norm_num) (by norm_num)
      (c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (by norm_num) (c80_rpow_lb 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ (by norm_num)
      (c80_rpow_ub 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num)
      (bm _ c3.le (by norm_num)) (by norm_num)⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at c3 c4 ⊢
    have s0 : 0 ≤ p - 3.4 := by linarith only [c3]
    have r0 : 0 ≤ 4 - p := by linarith only [c4]
    norm_num only at s0 r0 ⊢
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) s0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 r0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg r0 r0) (mul_nonneg r0 r0)) r0]
  rcases le_or_gt (a / b) 4.6 with c5 | c5
  · refine ⟨1.5, c80_piece (p0 := 4) (p1 := 4.6) (B := 5.0625) (l := 0.405) (q0 := 0.15) (T := 0.663)
      (Hm := 0.681) (Lm := 1.259) (bm := 0.70 / 4) b0 a0 p2 p5 c4.le c5 (by norm_num) (by norm_num) (by norm_num)
      (c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (by norm_num) (by norm_num) ?_ (by norm_num)
      (c80_rpow_ub 5 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num)
      (bm _ c4.le (by norm_num)) (by norm_num)⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at c4 c5 ⊢
    have s0 : 0 ≤ p - 4 := by linarith only [c4]
    have r0 : 0 ≤ 4.6 - p := by linarith only [c5]
    norm_num only at s0 r0 ⊢
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) s0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 r0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg r0 r0) (mul_nonneg r0 r0)) r0]
  · refine ⟨1.6, c80_piece (p0 := 4.6) (p1 := 5) (B := 8.68) (l := 0.4699) (q0 := 0.15) (T := 0.685)
      (Hm := 0.711) (Lm := 1.33) (bm := 0.70 / 4.6) b0 a0 p2 p5 c5.le p5 (by norm_num) (by norm_num) (by norm_num)
      (c80_log (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (by norm_num) (c80_rpow_lb 23 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ (by norm_num)
      (c80_rpow_ub 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [max_def]) (by norm_num)
      (bm _ c5.le (by norm_num)) (by norm_num)⟩
    obtain ⟨p, hp⟩ : ∃ p, p = a / b := ⟨_, rfl⟩
    rw [← hp] at p5 c5 ⊢
    have s0 : 0 ≤ p - 4.6 := by linarith only [c5]
    have r0 : 0 ≤ 5 - p := by linarith only [p5]
    norm_num only at s0 r0 ⊢
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) s0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 s0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg s0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 s0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg s0 r0) (mul_nonneg r0 r0)) r0,
      mul_nonneg (mul_nonneg (mul_nonneg r0 r0) (mul_nonneg r0 r0)) r0]
end
end Smol1
