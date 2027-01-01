import Pos.C80c
import Pos.C80d
/-! C3, row `[.75, .80]`, and the assembly of C2 and C3. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma c80_key {D cc f : ℝ} (D0 : 0.125 ≤ D) (D2 : D ≤ 0.20) (c1 : 1.24 ≤ cc) (c2 : cc ≤ 1.305) (f0 : 0 ≤ f)
    (f1 : f ≤ 1) : D * (1.46 - cc) + 0.40 * cc + (1 - f) * (0.584 - 0.40 * cc) ≤ 0.64 := by
  have k1 := mul_le_mul_of_nonneg_right D2 (show 0 ≤ 1.46 - cc by linarith only [c2])
  have k2 := mul_nonneg (sub_nonneg.2 f1) (sub_nonneg.2 c1)
  have k3 := mul_nonneg f0 (sub_nonneg.2 c2)
  linarith only [k1, k2, k3, f0, f1]

lemma c80_eta3 {a b q f y : ℝ} (al : 0.75 ≤ a) (au : a ≤ 0.80) (bl : 0.14 ≤ b) (bu : a + b < 1) (b3 : b ≤ 0.25)
    (q0 : 0 < q) (q1 : q ≤ 1) (x0 : 0 ≤ 1 - f) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (H1 : -2 * y ≤ 0.80 - (1 - f) * (1 - a) - 0.68 * q) (fF : f ≤ 1.30 * q ^ (b / a)) : 0.65 ≤ etaB b y := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b0 : 0 < b := by linarith only [bl]
  obtain ⟨e, he⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  rw [← he]
  have piece : ∀ (Hm Lm bm : ℝ), b ≤ bm → bm ≤ 0.25 → -2 * y ≤ Hm → 0 ≤ Hm →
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
  rcases le_or_gt b 0.22 with c | c
  · have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
    exact piece 0.80 1.54 0.22 c (by norm_num) (by linarith only [H1, this, q0]) (by norm_num)
      (by norm_num [max_def]) (by norm_num) (by norm_num)
  have k1 := mul_le_mul_of_nonneg_left (show 0.22 ≤ 1 - a by linarith only [c, bu]) x0
  have k2 := mul_le_mul_of_nonneg_left fF (show (0:ℝ) ≤ 0.22 by norm_num)
  have β0 : 0.27 ≤ b / a := by
    rw [le_div_iff₀ a0]; linarith only [au, c]
  have k3 := c80_tn (n0 := 0.22) (β0 := 0.27) (q0 := 0.08) (T := 0.506) (s := 0.49) (Hm := 0.106) (β := b / a)
    (by norm_num) q0 q1 β0 (by norm_num) (by norm_num) (by norm_num)
    (c80_rpow_ub 27 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
  exact piece 0.686 1.28 0.25 b3 (by norm_num) (by linarith only [H1, k1, k2, k3]) (by norm_num)
    (by norm_num [max_def]) (by norm_num) (by norm_num)

lemma c80_prod3 {a ε cc s d D f w γ : ℝ} (al : 0.75 ≤ a) (au : a ≤ 0.80) (hε : ε = 0.80 - a)
    (hcc : cc = 1.24 + 1.30 * ε) (e0 : 0 ≤ ε) (e5 : ε ≤ 0.05) (s36 : 0.36 ≤ s) (s5 : s ≤ 0.5) (gl : -0.04 ≤ γ)
    (f0 : 0 < f) (f1 : f ≤ 1) (w0 : 0 < w) (w1 : w < 1) (hD : D = d - s)
    (hγ : γ = s + (1 - f) * ((1 - a) - w) / 2) (D0 : 0.125 ≤ D) (D2 : D ≤ 0.20) :
    (d - γ) * (Hs a γ / a) ≤ cc * D + 0.64 * (1 - f) := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.80 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have Has : Hs a s / a ≤ cc := by
    have H0 := (Ha0_table (by linarith only [al]) (by linarith only [au])).2.2.1 al au
    have J : ∀ i < 5, L80.getD i 0 ≤ Jc a (i + 1) := fun i hi =>
      (Jc_table (a := a) (by linarith only [al]) (n := i)).2.2.1 hi au
    have h36 := Ha_le (a := a) (y := 0.36) a0 a1 (by norm_num) 5 (fun i => L80.getD i 0) J
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, L80, List.getD_cons_zero, List.getD_cons_succ] at h36
    norm_num at h36
    have an := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0.36) (by norm_num) s36) a0.le
    norm_num at an H0 hcc hε ⊢
    linarith only [an, h36, H0, hcc, hε]
  have Hal : Hs a (s - 0.40) / a ≤ 1.46 := by
    have H0 : Hs a 0 / a ≤ 1.396 := by
      have := (Ha0_table (by linarith only [al]) (by linarith only [au])).2.2.1 al au
      linarith only [this, al]
    have J : hc a 1 / a ≤ 0.344 := by
      rw [c80_J1 a0]
      have k := mul_nonneg (sub_nonneg.2 al) (show 0 ≤ a + 7 / 4 by linarith only [a0])
      nlinarith only [k]
    have h' := c80_Ha_neg (y := s - 0.40) (y0 := -0.04) a0 a1 (by linarith only [s36]) (by norm_num) (by norm_num) H0 J
    exact h'.trans (by norm_num)
  have Ha : Hs a γ / a ≤ cc * f + 1.46 * (1 - f) := by
    obtain ⟨μ, hμ⟩ : ∃ x, x = s + ((1 - a) - w) / 2 := ⟨_, rfl⟩
    have μl : s - 0.40 ≤ μ := by linarith only [hμ, w1, au]
    have m5 : s ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; linarith only [s36]
    have m6 : μ ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; linarith only [μl, s36]
    have cv := (Hs_convex a0 a1).2 m5 m6 f0.le x0 (by ring)
    simp only [smul_eq_mul] at cv
    rw [show f * s + (1 - f) * μ = γ by rw [hγ, hμ]; ring] at cv
    refine (div_le_div_of_nonneg_right cv a0.le).trans ?_
    rw [add_div, mul_div_assoc, mul_div_assoc]
    have an := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := s - 0.40) (by linarith only [s36]) μl) a0.le
    have p1 := mul_le_mul_of_nonneg_left Has f0.le
    have p2' := mul_le_mul_of_nonneg_left (an.trans Hal) x0
    linarith only [p1, p2']
  have HaN : 0 ≤ Hs a γ / a := c80_Ha_nn a0 a1 (by linarith only [gl])
  have prod : (d - γ) * (Hs a γ / a) ≤ cc * D + 0.64 * (1 - f) := by
    have dg : d - γ ≤ D + 0.40 * (1 - f) := by linarith only [hD, hγ, m1]
    refine (mul_le_mul dg Ha HaN (by linarith only [D0, x0])).trans ?_
    have c1 : 1.24 ≤ cc := by linarith only [hcc, e0]
    have c2 : cc ≤ 1.305 := by linarith only [hcc, e5]
    have key := c80_key (f := f) D0 D2 c1 c2 f0.le f1
    have := mul_le_mul_of_nonneg_right key x0
    linarith only [this]
  exact prod

set_option maxHeartbeats 400000 in
lemma c80_two3 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.75 ≤ a) (au : a ≤ 0.80)
    (bl : 0.14 ≤ b) (bu : a + b < 1) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.30 (z / (k + z)) Corr.zero (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b0 : 0 < b := by linarith only [bl]
  have b3 : b ≤ 0.25 := by linarith only [al, bu]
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
  obtain ⟨ε, hε⟩ : ∃ x, x = 0.80 - a := ⟨_, rfl⟩
  have e0 : 0 ≤ ε := by linarith only [hε, au]
  have e5 : ε ≤ 0.05 := by linarith only [hε, al]
  have dl : 0.50 ≤ d := by linarith only [hd, al, bu]
  have du : d ≤ 0.66 := by linarith only [hd, au, bl]
  have d0 : 0 < d := by linarith only [dl]
  have ca : 0 < 1 - a ^ 2 := by nlinarith only [a0, a1]
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos d0 ca) a0
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have tl : 0.55 - 8 / 3 * ε ≤ t := by
    have e : t - (0.55 - 8 / 3 * ε) = 5 / 3 * ((a - 0.75) * (0.80 - a)) / a := by
      rw [ht, hε]; field_simp; ring
    have : 0 ≤ 5 / 3 * ((a - 0.75) * (0.80 - a)) / a := div_nonneg (by linarith only [al0]) a0.le
    linarith only [e, this]
  have tu : t ≤ 0.55 - 2.5 * ε := by
    have e : (0.55 - 2.5 * ε) - t = (1.5 * a ^ 2 - 2.45 * a + 1) / a := by
      rw [ht, hε]; field_simp; ring
    have : 0 ≤ (1.5 * a ^ 2 - 2.45 * a + 1) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [au, al, mul_nonneg (sub_nonneg.2 au) (sub_nonneg.2 au)]
    linarith only [e, this]
  have tl' : 0.41 ≤ t := by linarith only [tl, e5]
  have tu' : t ≤ 0.55 := by linarith only [tu, e0]
  have ezt : z = d * (1 - t) := by rw [hz, ht]; field_simp; ring
  have ekz : (1 - d) + z = 1 - d * t := by rw [ezt]; ring
  have dt1 : 0.50 * (0.55 - 8 / 3 * 0.05) ≤ d * t := mul_le_mul dl (by linarith only [tl, e5]) (by norm_num) d0.le
  have kz0 : 0 < (1 - d) + z := by linarith only [du, z0]
  have kz1 : (1 - d) + z ≤ 19 / 24 := by linarith only [ekz, dt1]
  obtain ⟨h, hh⟩ : ∃ x, x = (1 - d) - z := ⟨_, rfl⟩
  have eh : h = b * (1 + 1 / a - a) - a * (1 - a) := by rw [hh, hz, hd]; field_simp; ring
  have hH : 0.034 + 1.45 * (b - 0.14) ≤ h := by
    have c1 : 1.45 ≤ 1 + 1 / a - a := by
      have : 1.25 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
      linarith only [this, au]
    have c2 : a * (1 - a) - 0.169 ≤ 0.14 * (1 + 1 / a - a - 1.45) := by
      have e : 0.14 * (1 + 1 / a - a - 1.45) - (a * (1 - a) - 0.169)
          = (0.14 * (1 - a ^ 2 - 0.45 * a) - a ^ 2 * (1 - a) + 0.169 * a) / a := by field_simp; ring
      have : 0 ≤ (0.14 * (1 - a ^ 2 - 0.45 * a) - a ^ 2 * (1 - a) + 0.169 * a) / a := by
        refine div_nonneg ?_ a0.le
        nlinarith only [al0, mul_nonneg al0 a0.le, al, au]
      linarith only [e, this]
    have := mul_le_mul_of_nonneg_right (sub_le_sub_right c1 1.45) (sub_nonneg.2 bl)
    nlinarith only [this, c1, c2, eh, bl]
  have H0' : 0 < 0.034 + 1.45 * (b - 0.14) := by linarith only [bl]
  have h0 : 0 < h := H0'.trans_le hH
  have s2 : (d + 0.20) / 2 ≤ s ∧ 0.36 ≤ s := by
    have key : (d + 0.20) * ((1 - d) * a + d * (1 - a ^ 2)) ≤ 2 * (d * (1 - a ^ 2)) := by
      have v1 : 0 ≤ a - 0.75 := by linarith only [al]
      have v2 : 0 ≤ 0.80 - a := by linarith only [au]
      have v3 : 0 ≤ d - 0.50 := by linarith only [dl]
      have v4 : 0 ≤ 0.66 - d := by linarith only [du]
      have v5 : 0 ≤ d - (2 * a - 1) := by linarith only [hd, bu]
      rcases le_or_gt d 0.60 with c | c
      · have v6 : 0 ≤ 0.60 - d := by linarith only [c]
        have v7 : 0 ≤ (1 + d) / 2 - a := by linarith only [v5]
        nlinarith only [mul_nonneg v3 v6, mul_nonneg v7 v1, mul_nonneg (mul_nonneg v7 v1) d0.le, mul_nonneg v7 d0.le,
          mul_nonneg (mul_nonneg v3 v6) d0.le, v7, v3, v6, mul_nonneg v7 v3, mul_nonneg (mul_nonneg v7 v3) d0.le,
          mul_nonneg (mul_nonneg v7 v7) d0.le]
      · have v6 : 0 ≤ d - 0.60 := by linarith only [c]
        nlinarith only [v1, v2, v4, v6, mul_nonneg v2 v6, mul_nonneg v2 v4, mul_nonneg (mul_nonneg v2 v1) d0.le,
          mul_nonneg v6 v4, mul_nonneg (mul_nonneg v2 v6) d0.le, mul_nonneg (mul_nonneg v6 v4) v2]
    have key2 : 9 * a * (1 - d) ≤ 16 * (d * (1 - a ^ 2)) := by
      have base : 9 * a * (1 - (2 * a - 1)) ≤ 16 * ((2 * a - 1) * (1 - a ^ 2)) := by
        have m : 0 ≤ 32 * a ^ 2 - 2 * a - 16 := by nlinarith only [al]
        nlinarith only [mul_nonneg (show 0 ≤ 1 - a by linarith only [a1]) m]
      have := mul_le_mul_of_nonneg_left (show 2 * a - 1 ≤ d by linarith only [hd, bu])
        (show 0 ≤ 16 * (1 - a ^ 2) + 9 * a by linarith only [ca, a0])
      linarith only [this, base]
    have e : s = d * (1 - a ^ 2) / ((1 - d) * a + d * (1 - a ^ 2)) := by
      rw [hs, hz]; have := a0.ne'; field_simp
    have den : 0 < (1 - d) * a + d * (1 - a ^ 2) := add_pos (mul_pos (by linarith only [du]) a0) (mul_pos d0 ca)
    constructor
    · rw [e, div_le_div_iff₀ two_pos den]; linarith only [key]
    · rw [e, le_div_iff₀ den]; linarith only [key2]
  have s5 : s ≤ 0.5 := by rw [hs, div_le_iff₀ kz0]; linarith only [h0, hh]
  have eD : D = t * d * (1 - d) / (1 - d * t) := by
    have h' := (D_rank (a := a) (b := b) a0 (by rw [← hd, ← hz]; exact kz0.ne')).2
    simp only [← hd, ← hz, ← ht] at h'
    rw [hD, hs]; exact h'
  have Dt : (0.35 - ε) * t ≤ D := by
    have dk : (0.35 - ε) * (1 - d * t) ≤ d * (1 - d) := by
      have m : (0.35 - ε) * (1 - d * t) ≤ (0.35 - ε) * (1 - d * (0.55 - 8 / 3 * ε)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left tl d0.le) 1) (by linarith only [e5])
      have E0 : 0 ≤ (0.6 - 2 * ε) * (1 - (0.6 - 2 * ε)) - (0.35 - ε) * (1 - (0.6 - 2 * ε) * (0.55 - 8 / 3 * ε)) := by
        have p := mul_nonneg e0 (sub_nonneg.2 e5)
        nlinarith only [p, mul_nonneg p e0, e0, e5]
      have E1 : 0 ≤ (0.66 - ε) * (1 - (0.66 - ε)) - (0.35 - ε) * (1 - (0.66 - ε) * (0.55 - 8 / 3 * ε)) := by
        have p := mul_nonneg e0 (sub_nonneg.2 e5)
        nlinarith only [p, mul_nonneg p e0, e0, e5]
      have l0 : 0 ≤ d - (0.6 - 2 * ε) := by linarith only [hd, bu, hε]
      have l1 : 0 ≤ (0.66 - ε) - d := by linarith only [hd, bl, hε]
      have w0' : 0 < 0.06 + ε := by linarith only [e0]
      have key : 0 ≤ (0.06 + ε) * (d * (1 - d) - (0.35 - ε) * (1 - d * (0.55 - 8 / 3 * ε))) := by
        have n1 := mul_nonneg l1 E0
        have n2 := mul_nonneg l0 E1
        have n3 := mul_nonneg (mul_nonneg l0 l1) (show 0 ≤ (0.06 + ε) * (1 + (0.35 - ε) * 0) from
          mul_nonneg w0'.le (by norm_num))
        linear_combination n1 + n2 + n3
      have := nonneg_of_mul_nonneg_right key w0'
      linarith only [m, this]
    rw [eD, ← ekz, le_div_iff₀ kz0]
    rw [← ekz] at dk
    have := mul_le_mul_of_nonneg_left dk (show 0 ≤ t by linarith only [tl'])
    linarith only [this]
  have D0 : 0.125 ≤ D := by
    have : 0.30 * (0.55 - 8 / 3 * 0.05) ≤ (0.35 - ε) * t :=
      mul_le_mul (by linarith only [e5]) (by linarith only [tl, e5]) (by norm_num) (by linarith only [e5])
    linarith only [this, Dt]
  have D2 : D ≤ 0.20 := by
    rw [eD, ← ekz, div_le_iff₀ kz0, ekz]
    have k1 : d * (1.2 - d) ≤ 0.36 := by nlinarith only [sq_nonneg (d - 0.6)]
    have k2 := mul_le_mul tu' k1 (mul_nonneg d0.le (by linarith only [du])) (by norm_num)
    linarith only [k2]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.80 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * 0.25 := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : -0.04 ≤ γ := by linarith only [hγ, m1, f0, s2.2]
  have gu : γ ≤ 0.625 := by linarith only [hγ, m2, f0, s5]
  have qmax : q ≤ 0.424 := ((q_table pt).2.2.1 al (by linarith only [au])).1
  have g3 : 0.68 * (q * (1 - w)) ≤ 1 - u := by
    have R := R_ge A
    have M3 : M ≤ 3.4 := by
      refine M_le A b0.le (by linarith only [b3]) a0.le a1.le (by norm_num) ?_
      have h1 := mul_le_mul_of_nonneg_right (P_le A b0 (by linarith only [b3])) (rpow_nonneg (show (0:ℝ) ≤ 3.4 by norm_num) b)
      have h2 : (2:ℝ) ^ (-b) * 3.4 ^ b ≤ 1.7 ^ (0.25 : ℝ) := by
        rw [rpow_neg zero_le_two, ← div_eq_inv_mul, ← div_rpow (by norm_num) zero_le_two,
          show (3.4:ℝ) / 2 = 1.7 by norm_num]
        exact rpow_le_rpow_of_exponent_le (by norm_num) b3
      have c1 : (1.7:ℝ) ^ (0.25 : ℝ) ≤ 1.15 := c80_rpow_ub 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have c2 : (3.4:ℝ) ^ (0.80 : ℝ) ≤ 2.67 := c80_rpow_ub 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have c3 : q * 3.4 ^ a ≤ 0.424 * 2.67 :=
        mul_le_mul qmax ((rpow_le_rpow_of_exponent_le (by norm_num) au).trans c2) (rpow_nonneg (by norm_num) _) (by norm_num)
      linarith only [h1, h2, c1, c3]
    have Mn : M ^ (1 - a) ≤ 1.36 := by
      refine (rpow_le_rpow A.M0.le M3 (by linarith only [a1])).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.25 by linarith only [al])).trans ?_
      exact c80_rpow_ub 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := R.trans (mul_le_mul_of_nonneg_right (show M ^ (1 - a) - q ≤ 1.36 by linarith only [Mn, q0])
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
  have Lam : 1 + d - 2 * s ≤ 0.80 := by linarith only [s2.1]
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have yl : -0.43 ≤ y := by
    have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
    linarith only [hy, this, fw0, u1, Lam]
  have yu : y ≤ 0.40 := by
    have k1 : 0 ≤ (1 - f) * w := mul_nonneg x0 w0.le
    have k2 : (1 - f) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith only [a1]) (by linarith only [f0])
    linarith only [hy, k1, k2, wu, eL, D0, hd, bl]
  -- the past channel
  have H1 : -2 * y ≤ 0.80 - (1 - f) * (1 - a) - 0.68 * q := by linarith only [hy, Lam, g3, fw]
  obtain ⟨e, he⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  have eta : 0.65 ≤ e := he ▸ c80_eta3 al au bl bu b3 q0 (by linarith only [qmax]) x0 yl yu H1 fF
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have S0 : 0 ≤ e * P - f * w / 2 := by
    have s1 := mul_le_mul eta (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eta])
    have s2' := mul_le_mul_of_nonneg_right fF w0.le
    linarith only [s1, s2']
  obtain ⟨cc, hcc⟩ : ∃ x, x = 1.24 + 1.30 * ε := ⟨_, rfl⟩
  have prod := c80_prod3 (γ := γ) al au hε hcc e0 e5 s2.2 s5 gl f0 f1 w0 w1 hD hγ D0 D2
  have HaN : 0 ≤ Hs a γ / a := c80_Ha_nn a0 a1 (by linarith only [gl])
  -- the cost
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.30 q := ⟨_, rfl⟩
  have KC := K_cost (a := a) (F := 1.30) b0 (by linarith only [al, b3]) (by norm_num) q0
  rw [← hQ, ← hf] at KC
  obtain ⟨c, hc'⟩ : ∃ x, x = ((1 - d) + z) ^ 2 / (4 * h) * (Q * (1 - q / Q) ^ 2) := ⟨_, rfl⟩
  have cm : c ≤ 0.234 * min (1 / 3) ((1 - f) / 2) := by
    refine c80_cost (K3 := 0.75) (B := 0.234) (U := 19 / 24) (H := 0.034 + 1.45 * (b - 0.14)) b0 a0 p2 h0 kz0.le kz1
      rfl H0' hH al (by norm_num) ?_ (by norm_num) x0 hc' KC.2.2
    have := mul_nonneg (show 0 ≤ b - 0.14 by linarith only [bl]) (show 0 ≤ 0.25 - b by linarith only [b3])
    nlinarith only [this, bl, b3]
  have c3 : c ≤ 0.078 := by
    have := min_le_left (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [cm, this]
  have c2 : c ≤ 0.117 * (1 - f) := by
    have := min_le_right (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [cm, this]
  -- `q = .424 r²`
  obtain ⟨r, hr⟩ : ∃ x, x = sqrt (q / 0.424) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (div_pos q0 (by norm_num))
  have r1 : r ≤ 1 := by
    rw [hr, sqrt_le_one, div_le_one (by norm_num)]; exact qmax
  have eq : q = 0.424 * r ^ 2 := by
    rw [hr, sq_sqrt (div_pos q0 (by norm_num)).le]; ring
  have lr : (1 - 0.50 * ε) * r ≤ f := by
    rw [hf]
    refine le_min ((mul_le_of_le_one_right (by linarith only [e5]) r1).trans (by linarith only [e0])) ?_
    refine c80_flr (qm := 0.424) (β := b / a) (B := 1 / a - 1) (lg := 0.8585) (by norm_num) q0 eq r0 r1
      (div_nonneg b0.le a0.le) ?_ ?_ (by norm_num) ?_ ?_
    · rw [div_le_iff₀ a0, sub_mul, div_mul_cancel₀ _ a0.ne']; linarith only [bu]
    · rw [div_le_iff₀ a0]; linarith only [al, b3]
    · exact c80_exp_le (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial])
    · have k : 0 ≤ 1.5208 - 0.8585 * (1 / a) - 0.5 * a := by
        have e' : 1.5208 - 0.8585 * (1 / a) - 0.5 * a = (1.5208 * a - 0.8585 - 0.5 * a ^ 2) / a := by field_simp
        rw [e']
        refine div_nonneg ?_ a0.le
        nlinarith only [al0, al, au]
      linarith only [k, hε]
  -- assembly
  obtain ⟨N1, hN1⟩ : ∃ x, x = 1.145 * D - 0.424 * r ^ 2 * (t + cc * D) + (0.1145 + 0.5 * ε) * r
      - 0.272 * r ^ 2 * (1 - r + 0.5 * ε * r) := ⟨_, rfl⟩
  have low : 0.128 * (1 - r) + (0.0005 + 0.43 * ε) * r ^ 2 ≤ N1 := by
    have Bb : 0.0005 + 0.43 * ε ≤ (0.61924 - 0.5512 * ε) * D - 0.424 * t + 0.1145 + 0.364 * ε := by
      have m1' := mul_le_mul_of_nonneg_left Dt (show 0 ≤ 0.61924 - 0.5512 * ε by linarith only [e5])
      have m2' : (-0.207266 - 0.81216 * ε) * (0.55 - 2.5 * ε) ≤ (-0.207266 - 0.81216 * ε) * t :=
        mul_le_mul_of_nonpos_left tu (by linarith only [e0])
      have p : 0 ≤ t * ε ^ 2 := mul_nonneg (by linarith only [tl']) (sq_nonneg _)
      have p2' := mul_nonneg e0 (sub_nonneg.2 e5)
      nlinarith only [m1', m2', p, p2', e0, e5]
    have D143 : 0.143 ≤ 1.145 * D := by linarith only [D0]
    have r2 : r ^ 2 ≤ 1 := pow_le_one₀ r0.le r1
    have k1 := mul_le_mul_of_nonneg_right D143 (sub_nonneg.2 r2)
    have k2 := mul_le_mul_of_nonneg_left Bb (sq_nonneg r)
    have k3 : 0 ≤ (1 - r) * (0.015 + 0.1295 * r + 0.128 * r * (1 - r) + 0.144 * r * (1 - r) - 0.143 * r * 0) := by
      refine mul_nonneg (by linarith only [r1]) ?_
      have := mul_nonneg r0.le (sub_nonneg.2 r1)
      linarith only [this, r0]
    have k4 : 0 ≤ ε * r * (0.5 - 0.364 * r - 0.136 * r ^ 2) :=
      mul_nonneg (mul_nonneg e0 r0.le) (by linarith only [r1, r2])
    have k5 : 0.128 * (1 - r) ≤ 0.143 * (1 - r ^ 2) + 0.1145 * r * (1 - r) - 0.272 * r ^ 2 * (1 - r) := by
      have : 0 ≤ (1 - r) * (0.015 + 0.2575 * r - 0.272 * r ^ 2) :=
        mul_nonneg (by linarith only [r1]) (by
          have := mul_le_mul_of_nonneg_left r1 r0.le
          linarith only [this, r0, r1])
      linarith only [this]
    have en : N1 = 1.145 * D * (1 - r ^ 2) + r ^ 2 * ((0.61924 - 0.5512 * ε) * D - 0.424 * t + 0.1145 + 0.364 * ε)
        + 0.1145 * r * (1 - r) - 0.272 * r ^ 2 * (1 - r) + ε * r * (0.5 - 0.364 * r - 0.136 * r ^ 2) := by
      rw [hN1, hcc]; ring
    linarith only [en, k1, k2, k4, k5]
  have main := c80_s3 (x := 1 - f) (N := N1) e0 e5 r0.le r1 low (by linarith only [lr]) c3 c2
  have N : c < Aa a * (D + (1 - a) * f / 2 + (e * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
    have Ag := (Aa_table (a := a) (by linarith only [al])).2.2.1 au
    have X : D + (1 - a) * f / 2 ≤ D + (1 - a) * f / 2 + (e * P - f * w / 2) := by linarith only [S0]
    have nf : 0 ≤ (1 - a) * f := mul_nonneg (by linarith only [a1]) f0.le
    have h1 : 1.145 * (D + (1 - a) * f / 2) ≤ Aa a * (D + (1 - a) * f / 2 + (e * P - f * w / 2)) :=
      mul_le_mul Ag X (by linarith only [D0, nf]) (by linarith only [Ag])
    have h2 := mul_le_mul_of_nonneg_left prod q0.le
    have h4 : (0.1145 + 0.5 * ε) * r ≤ 1.145 * ((1 - a) * f / 2) := by
      have en : 1 - a = 0.20 + ε := by linarith only [hε]
      have k1 : 0.1145 + 0.5 * ε ≤ 0.5725 * (0.20 + ε) * (1 - 0.50 * ε) := by
        have := mul_nonneg e0 (sub_nonneg.2 e5)
        nlinarith only [this, e0, e5]
      have k2 := mul_le_mul_of_nonneg_right k1 r0.le
      have k3 := mul_le_mul_of_nonneg_left lr (show 0 ≤ 0.5725 * (0.20 + ε) by linarith only [e0])
      rw [en]; linarith only [k2, k3]
    have h5 : r ^ 2 * (1 - f) ≤ r ^ 2 * (1 - r + 0.5 * ε * r) :=
      mul_le_mul_of_nonneg_left (by linarith only [lr]) (sq_nonneg _)
    have h6 : 0 ≤ r ^ 2 * (1 - f) := mul_nonneg (sq_nonneg _) x0
    rw [eq] at h2 ⊢
    linarith only [main, hN1, h1, h2, h4, h5, h6]
  refine c80_rk hd hz ht hf hs hD hγ hy (by linarith only [gl]) (by linarith only [gu]) yl yu ?_
  rw [← hQ, ← hh, ← hc', ← he]; exact N

/-- the rank-one choice with `F = 1.30` on the rows two and three -/
lemma c80_row23 {a b : ℝ} (al : 0.70 ≤ a) (au : a ≤ 0.80) (b0 : 0 < b) (bl : 1 / 8 ≤ b) (bu : a + b < 1)
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M → let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      Good a b 1.30 (z / (k + z)) Corr.zero (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w) :
    InjAt a b := by
  have a0 : 0 < a := by linarith only [al]
  have ab : b < a := by linarith only [al, bu]
  have d0 : 0 < a - b := by linarith only [ab]
  have ezt : (a - b) * (1 - a ^ 2) / a = (a - b) * (1 / a - a) := by field_simp
  have i1 : 1 / a ≤ 1.4286 := by rw [div_le_iff₀ a0]; linarith only [al]
  have t1 : 1 / a - a < 1 := by linarith only [i1, al]
  have kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b) := by
    have e : (1 - (a - b)) - (a - b) * (1 - a ^ 2) / a = b * (1 + a - a ^ 2) / a - a * (1 - a) := by
      field_simp; ring
    have h : a * (1 - a) < b * (1 + a - a ^ 2) / a := by
      rw [lt_div_iff₀ a0]
      have c : 0 ≤ 1 + a - a ^ 2 := by nlinarith only [a0, au]
      have m := mul_le_mul_of_nonneg_right bl c
      have k := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
      nlinarith only [m, k, mul_nonneg k a0.le, al, au]
    linarith only [e, h]
  exact inj_rank (F := 1.30) b0 ab bu (by linarith only [al, bu]) (by norm_num) Corr.zero kz t1 H

end
end Smol1
