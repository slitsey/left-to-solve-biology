import Pos.C4a
/-! `C85` on `[.80, .85]`, `b ≥ .13` (PAPER.md 3600-3738). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma c4_geom {a b d t z s e : ℝ} (al : 0.80 ≤ a) (au : a ≤ 0.85) (bl : 0.13 ≤ b) (bu : a + b < 1) (hd : d = a - b)
    (ht : t = 1 - (1 / a - a)) (hz : z = d * (1 - a ^ 2) / a) (hs : s = z / ((1 - d) + z)) (he : e = 0.85 - a) :
    z = d * (1 - t) ∧ (0.6 ≤ d ∧ d ≤ 0.72) ∧ (0.6735 - 2.5 * e ≤ t ∧ t ≤ 0.6736 - 2.38 * e) ∧
    (0.0285 + 1.32 * (b - 0.13) ≤ (1 - d) - z) ∧ 0 < z ∧ (0.40 ≤ s ∧ s ≤ 0.5) ∧ 1 + d - 2 * s ≤ 0.84 := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have dl : 0.6 ≤ d := by linarith only [hd, al, bu]
  have du : d ≤ 0.72 := by linarith only [hd, au, bl]
  have d0 : 0 < d := by linarith only [dl]
  have ca : 0 < 1 - a ^ 2 := by nlinarith only [a0, a1]
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos d0 ca) a0
  have ezt : z = d * (1 - t) := by rw [hz, ht]; field_simp; ring
  have tl : 0.6735 - 2.5 * e ≤ t := by
    have k : 0 ≤ t - (0.6735 - 2.5 * e) := by
      have i : t - (0.6735 - 2.5 * e) = (a ^ 2 - 1 + a * (1 - 0.6735 + 2.5 * (0.85 - a))) / a := by
        rw [ht, he]; field_simp; ring
      rw [i]; refine div_nonneg ?_ a0.le
      nlinarith only [al0, al, au]
    linarith only [k]
  have tu : t ≤ 0.6736 - 2.38 * e := by
    have k : 0 ≤ (0.6736 - 2.38 * e) - t := by
      have i : (0.6736 - 2.38 * e) - t = (a * (0.6736 - 2.38 * (0.85 - a) - 1 - a) + 1) / a := by
        rw [ht, he]; field_simp; ring
      rw [i]; refine div_nonneg ?_ a0.le
      nlinarith only [sq_nonneg (a - 0.85), au, al]
    linarith only [k]
  have eh : (1 - d) - z = b * (1 + 1 / a - a) - a * (1 - a) := by rw [hz, hd]; field_simp; ring
  have hH : 0.0285 + 1.32 * (b - 0.13) ≤ (1 - d) - z := by
    have c1 : 1.32 ≤ 1 + 1 / a - a := by
      have : 1.17 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
      linarith only [this, au]
    have c2 : 0.0285 ≤ 0.13 * (1 + 1 / a - a) - a * (1 - a) := by
      have i : 0.13 * (1 + 1 / a - a) - a * (1 - a) - 0.0285
          = (a - 0.80) * (a ^ 2 - 0.33 * a - 0.1625) / a := by field_simp; ring
      have : 0 ≤ (a - 0.80) * (a ^ 2 - 0.33 * a - 0.1625) / a := by
        refine div_nonneg (mul_nonneg (sub_nonneg.2 al) ?_) a0.le
        nlinarith only [al]
      linarith only [this, i]
    have := mul_le_mul_of_nonneg_right c1 (sub_nonneg.2 bl)
    linarith only [this, c2, eh]
  have kz0 : 0 < (1 - d) + z := by linarith only [du, z0]
  have key : 0.40 * ((1 - d) + z) ≤ z := by
    have m : 0 ≤ d - (2 * a - 1) := by linarith only [hd, bu]
    have base : 2 * (1 - (2 * a - 1)) * a ≤ 3 * ((2 * a - 1) * (1 - a ^ 2)) := by
      nlinarith only [al0, al, au, mul_nonneg al0 a0.le]
    have mono := mul_le_mul_of_nonneg_left (show 2 * a - 1 ≤ d by linarith only [m])
      (show 0 ≤ 3 * (1 - a ^ 2) + 2 * a by linarith only [ca, a0])
    have k : 2 * (1 - d) * a ≤ 3 * (d * (1 - a ^ 2)) := by linarith only [base, mono]
    have i : z - 0.40 * ((1 - d) + z) = 0.2 * (3 * (d * (1 - a ^ 2)) - 2 * (1 - d) * a) / a := by
      rw [hz]; field_simp; ring
    have : 0 ≤ 0.2 * (3 * (d * (1 - a ^ 2)) - 2 * (1 - d) * a) / a :=
      div_nonneg (by linarith only [k]) a0.le
    linarith only [i, this]
  have s4 : 0.40 ≤ s := by rw [hs, le_div_iff₀ kz0]; exact key
  have s5 : s ≤ 0.5 := by
    rw [hs, div_le_iff₀ kz0]; linarith only [hH, bl]
  have Lam : 1 + d - 2 * s ≤ 0.84 := by
    have k : (d + 0.16) * (1 - d) ≤ (1.84 - d) * z := by
      have i1 : 0.3264 + 2.38 * e ≤ 1 - t := by linarith only [tu]
      have m := mul_le_mul_of_nonneg_left i1 (show 0 ≤ (1.84 - d) * d from
        mul_nonneg (by linarith only [du]) d0.le)
      have main : (d + 0.16) * (1 - d) ≤ (1.84 - d) * d * (0.3264 + 2.38 * e) := by
        rcases le_or_gt d 0.70 with c | c
        · have ee : 0.35 - d / 2 ≤ e := by linarith only [he, hd, bu]
          have m' := mul_le_mul_of_nonneg_left (show 0.3264 + 2.38 * (0.35 - d / 2) ≤ 0.3264 + 2.38 * e by
            linarith only [ee]) (show 0 ≤ (1.84 - d) * d from mul_nonneg (by linarith only [du]) d0.le)
          refine le_trans ?_ m'
          nlinarith only [dl, c, mul_nonneg (sub_nonneg.2 dl) (sub_nonneg.2 c),
            mul_nonneg (mul_nonneg (sub_nonneg.2 dl) (sub_nonneg.2 c)) d0.le]
        · have e0 : 0 ≤ e := by linarith only [he, au]
          have m' := mul_le_mul_of_nonneg_left (show (0.3264:ℝ) ≤ 0.3264 + 2.38 * e by
            linarith only [e0]) (show 0 ≤ (1.84 - d) * d from mul_nonneg (by linarith only [du]) d0.le)
          refine le_trans ?_ m'
          nlinarith only [du, c, mul_nonneg (sub_nonneg.2 du) (sub_nonneg.2 c.le),
            mul_nonneg (mul_nonneg (sub_nonneg.2 du) (sub_nonneg.2 c.le)) d0.le]
      rw [ezt]
      linear_combination main + m
    have h2 : (1 + d - 0.84) / 2 ≤ s := by
      rw [hs, le_div_iff₀ kz0]; linear_combination (1/2 : ℝ) * k
    linarith only [h2]
  exact ⟨ezt, ⟨dl, du⟩, ⟨tl, tu⟩, hH, z0, ⟨s4, s5⟩, Lam⟩

lemma c4_D {d t D e : ℝ} (dl : 0.6 ≤ d) (du : d ≤ 0.72) (e0 : 0 ≤ e) (e5 : e ≤ 0.05) (l1 : 0.70 - 2 * e ≤ d)
    (l2 : d ≤ 0.72 - e) (tl : 0.6735 - 2.5 * e ≤ t) (tu : t ≤ 0.674) (eD : D = t * d * (1 - d) / (1 - d * t)) :
    0.263 - 1.8 * e ≤ D ∧ D ≤ 0.28 := by
  have d0 : 0 < d := by linarith only [dl]
  have t0 : 0 < t := by linarith only [tl, e5]
  have dt : d * t ≤ 0.72 * 0.674 := mul_le_mul du tu t0.le (by norm_num)
  have den : 0 < 1 - d * t := by linarith only [dt]
  constructor
  · rw [eD, le_div_iff₀ den]
    obtain ⟨T, hT⟩ : ∃ x, x = 0.6735 - 2.5 * e := ⟨_, rfl⟩
    obtain ⟨D0, hD0⟩ : ∃ x, x = 0.263 - 1.8 * e := ⟨_, rfl⟩
    rw [← hD0]
    have T0 : 0 ≤ T := by linarith only [hT, e5]
    have p2 := mul_nonneg e0 (sub_nonneg.2 e5)
    have p3 := mul_nonneg p2 e0
    have E1 : 0 ≤ T * (0.70 - 2 * e) * (1 + D0 - (0.70 - 2 * e)) - D0 := by
      rw [hT, hD0]; nlinarith only [e0, e5, p2, p3]
    have E2 : 0 ≤ T * (0.72 - e) * (1 + D0 - (0.72 - e)) - D0 := by
      rw [hT, hD0]; nlinarith only [e0, e5, p2, p3]
    have k : 0 ≤ T * d * (1 + D0 - d) - D0 := by
      have w0 : 0 < 0.02 + e := by linarith only [e0]
      have h : 0 ≤ (0.02 + e) * (T * d * (1 + D0 - d) - D0) := by
        have x1 : 0 ≤ d - (0.70 - 2 * e) := by linarith only [l1]
        have x2 : 0 ≤ (0.72 - e) - d := by linarith only [l2]
        have n1 := mul_nonneg x2 E1
        have n2 := mul_nonneg x1 E2
        have n3 := mul_nonneg (mul_nonneg x1 x2) (mul_nonneg T0 w0.le)
        linear_combination n1 + n2 + n3
      exact nonneg_of_mul_nonneg_right h w0
    have m := mul_le_mul_of_nonneg_right (show T ≤ t by linarith only [tl, hT])
      (show 0 ≤ d * (1 - d + D0) from mul_nonneg d0.le (by linarith only [du, hD0, e5]))
    linear_combination k + m
  · rw [eD, div_le_iff₀ den]
    have k1 : d * (1.28 - d) ≤ 0.4096 := by nlinarith only [sq_nonneg (d - 0.64)]
    have k2 := mul_le_mul tu k1 (mul_nonneg d0.le (by linarith only [du])) (by norm_num)
    linarith only [k2]

lemma c4_prod {a ε cc s d D f w γ : ℝ} (al : 0.80 ≤ a) (au : a ≤ 0.85) (hε : ε = 0.85 - a)
    (hcc : cc = 1.18 + 1.50 * ε) (s4 : 0.40 ≤ s) (s5 : s ≤ 0.5) (gl : -0.025 ≤ γ)
    (f0 : 0 < f) (f1 : f ≤ 1) (w0 : 0 < w) (w1 : w < 1) (hD : D = d - s)
    (hγ : γ = s + (1 - f) * ((1 - a) - w) / 2) (D0 : 0 ≤ D) (D2 : D ≤ 0.28) :
    (d - γ) * (Hs a γ / a) ≤ cc * D + 0.66 * (1 - f) := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have e0 : 0 ≤ ε := by linarith only [hε, au]
  have e5 : ε ≤ 0.05 := by linarith only [hε, al]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have H0 : Hs a 0 / a ≤ 1.262 + 1.50 * ε := by
    rw [hε]; exact (Ha0_table (by linarith only [al]) au).2.2.2.2 al
  have Has : Hs a s / a ≤ cc := by
    have J : ∀ i < 5, L85.getD i 0 ≤ Jc a (i + 1) := fun i hi =>
      (Jc_table (a := a) (by linarith only [al]) (n := i)).2.2.2.1 (by omega) au
    have h40 := Ha_le (a := a) (y := 0.40) a0 a1 (by norm_num) 5 (fun i => L85.getD i 0) J
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, L85, List.getD_cons_zero, List.getD_cons_succ] at h40
    norm_num at h40
    have an := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0.40) (by norm_num) s4) a0.le
    norm_num at an H0 hcc
    linarith only [an, h40, H0, hcc]
  have Hal : Hs a (-0.025) / a ≤ 1.40 := by
    have J : hc a 1 / a ≤ 0.28 := by
      rw [c80_J1 a0]
      have k := mul_nonneg (sub_nonneg.2 al) (show 0 ≤ a + 1.8 by linarith only [a0])
      nlinarith only [k]
    have h' := c80_Ha_neg (y := -0.025) (y0 := -0.025) (H0 := 1.337) a0 a1 le_rfl (by norm_num) (by norm_num)
      (by linarith only [H0, e5]) J
    exact h'.trans (by norm_num)
  have c1 : 1.18 ≤ cc := by linarith only [hcc, e0]
  have c2 : cc ≤ 1.255 := by linarith only [hcc, e5]
  have Ha : Hs a γ / a ≤ cc * f + 1.40 * (1 - f) := by
    obtain ⟨μ, hμ⟩ : ∃ x, x = s + ((1 - a) - w) / 2 := ⟨_, rfl⟩
    have μl : -0.025 ≤ μ := by linarith only [hμ, w1, au, s4]
    have m5 : s ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; linarith only [s4]
    have m6 : μ ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; linarith only [μl]
    have cv := (Hs_convex a0 a1).2 m5 m6 f0.le x0 (by ring)
    simp only [smul_eq_mul] at cv
    rw [show f * s + (1 - f) * μ = γ by rw [hγ, hμ]; ring] at cv
    refine (div_le_div_of_nonneg_right cv a0.le).trans ?_
    rw [add_div, mul_div_assoc, mul_div_assoc]
    have an := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := -0.025) (by norm_num) μl) a0.le
    have p1 := mul_le_mul_of_nonneg_left Has f0.le
    have p2 := mul_le_mul_of_nonneg_left (an.trans Hal) x0
    linarith only [p1, p2]
  have HaN : 0 ≤ Hs a γ / a := c80_Ha_nn a0 a1 (by linarith only [gl])
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.85 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have dg : d - γ ≤ D + 0.425 * (1 - f) := by linarith only [hD, hγ, m1]
  refine (mul_le_mul dg Ha HaN (by linarith only [D0, x0])).trans ?_
  have k1 := mul_le_mul_of_nonneg_right D2 (show 0 ≤ 1.40 - cc by linarith only [c2])
  have key : D * (1.40 - cc) + 0.425 * cc + (1 - f) * (0.425 * (1.40 - cc)) ≤ 0.66 := by
    have k2 := mul_le_mul_of_nonneg_right (show 1 - f ≤ 1 by linarith only [f0])
      (show 0 ≤ 0.425 * (1.40 - cc) by linarith only [c2])
    linarith only [k1, k2, c1]
  have := mul_le_mul_of_nonneg_right key x0
  linear_combination this

/-- the modified part, `f < 1` -/
lemma c4_mod {e f : ℝ} (e0 : 0 ≤ e) (e5 : e ≤ 0.05) (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    0 < 1.096 * ((0.263 - 1.8 * e) + (0.15 + e) * f / 2)
      - 0.351 * f ^ 4 * ((0.98435 - 4.1 * e) + 0.66 * (1 - f)) - 0.075 * (1 - f) := by
  have p := mul_nonneg f0 (sub_nonneg.2 f1)
  have f2 : 0 ≤ f ^ 2 := sq_nonneg f
  have f3 : 0 ≤ f ^ 3 := pow_nonneg f0 3
  have g3 : f ^ 3 ≤ 1 := pow_le_one₀ f0 f1
  have E0 : 0 < 1.096 * (0.263 + 0.15 * f / 2) - 0.351 * f ^ 4 * (0.98435 + 0.66 * (1 - f)) - 0.075 * (1 - f) := by
    have q : 0 ≤ f * (1 - f) * (0.577 * (1 + f + f ^ 2) - 0.2317 * (1 + f + f ^ 2 + f ^ 3)) :=
      mul_nonneg p (by linarith only [f0, f2, f3, g3])
    nlinarith only [q, f0, f1]
  have E5 : 0 < 1.096 * (0.173 + 0.2 * f / 2) - 0.351 * f ^ 4 * (0.77935 + 0.66 * (1 - f)) - 0.075 * (1 - f) := by
    have q : 0 ≤ f * (1 - f) * (0.505 * (1 + f + f ^ 2) - 0.2317 * (1 + f + f ^ 2 + f ^ 3)) :=
      mul_nonneg p (by linarith only [f0, f2, f3, g3])
    nlinarith only [q, f0, f1]
  have a := mul_nonneg (show 0 ≤ 0.05 - e by linarith only [e5]) E0.le
  have c := mul_nonneg e0 E5.le
  have h : 0 < 0.05 * (1.096 * ((0.263 - 1.8 * e) + (0.15 + e) * f / 2)
      - 0.351 * f ^ 4 * ((0.98435 - 4.1 * e) + 0.66 * (1 - f)) - 0.075 * (1 - f)) := by
    rcases le_or_gt e 0.025 with k | k
    · have a' := mul_pos (show 0 < 0.05 - e by linarith only [k]) E0
      linear_combination a' + c
    · have c' := mul_pos (show 0 < e by linarith only [k]) E5
      linear_combination c' + a
  exact pos_of_mul_pos_right h (by norm_num)

set_option maxHeartbeats 400000 in
lemma c4_two {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.85)
    (bl : 0.13 ≤ b) (bu : a + b < 1) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.30 (z / (k + z)) Corr.zero (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b0 : 0 < b := by linarith only [bl]
  have b2 : b ≤ 0.2 := by linarith only [al, bu]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have p4 : 4 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, b2]
  have p2 : 2 ≤ a / b := by linarith only [p4]
  have ab2 : 2 * b ≤ a := by linarith only [al, b2]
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
  obtain ⟨e, he⟩ : ∃ x, x = 0.85 - a := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith only [he, au]
  have e5 : e ≤ 0.05 := by linarith only [he, al]
  obtain ⟨ezt, ⟨dl, du⟩, ⟨tl, tu⟩, hH, z0, ⟨s4, s5⟩, Lam⟩ := c4_geom al au bl bu hd ht hz hs he
  have d0 : 0 < d := by linarith only [dl]
  have tl' : 0.55 ≤ t := by
    have i : t - 0.55 = (a ^ 2 - 1 + a * 0.45) / a := by rw [ht]; field_simp; ring
    have : 0 ≤ (a ^ 2 - 1 + a * 0.45) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al]
    linarith only [i, this]
  have tu' : t ≤ 0.674 := by linarith only [tu, e0]
  have ekz : (1 - d) + z = 1 - d * t := by rw [ezt]; ring
  have kz0 : 0 < (1 - d) + z := by linarith only [du, z0]
  have kz1 : (1 - d) + z ≤ 0.67 := by
    have := mul_le_mul dl tl' (by norm_num) d0.le
    linarith only [ekz, this]
  obtain ⟨h, hh⟩ : ∃ x, x = (1 - d) - z := ⟨_, rfl⟩
  have H0' : 0 < 0.0285 + 1.32 * (b - 0.13) := by linarith only [bl]
  rw [← hh] at hH
  have h0 : 0 < h := H0'.trans_le hH
  have eD : D = t * d * (1 - d) / (1 - d * t) := by
    have h' := (D_rank (a := a) (b := b) a0 (by rw [← hd, ← hz]; exact kz0.ne')).2
    simp only [← hd, ← hz, ← ht] at h'
    rw [hD, hs]; exact h'
  obtain ⟨Dl, Du⟩ := c4_D dl du e0 e5 (by linarith only [hd, bu, he]) (by linarith only [hd, bl, he]) tl tu' eD
  have D0 : 0 ≤ D := by linarith only [Dl, e5]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.85 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * 0.20 := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : -0.025 ≤ γ := by linarith only [hγ, m1, f0, s4]
  have gu : γ ≤ 0.625 := by linarith only [hγ, m2, f0, s5]
  obtain ⟨qmax, qW⟩ := (q_table pt).2.2.1 (by linarith only [al]) au
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have yl : -0.43 ≤ y := by
    have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
    linarith only [hy, this, fw0, u1, Lam]
  have yu : y ≤ 0.40 := by
    have k1 : 0 ≤ (1 - f) * w := mul_nonneg x0 w0.le
    have k2 : (1 - f) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith only [a1]) (by linarith only [f0])
    have k3 : d ≤ 1 + d - 2 * s := by linarith only [s5]
    linarith only [hy, k1, k2, wu, k3, dl, al]
  obtain ⟨η, hη⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  have eta : 0.65 ≤ η := by
    have H : -2 * y ≤ 0.84 := by
      have : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
      linarith only [hy, Lam, fw0, this, u1]
    have m := c80_eta (b := b) (y := y) (L := 1.64) b0 (by linarith only [b2]) yl yu H (by norm_num)
      (by norm_num [max_def]) (by nlinarith only [b0, b2])
    refine hη ▸ le_trans ?_ m
    have p := mul_nonneg b0.le (sub_nonneg.2 b2)
    have p' := mul_nonneg p b0.le
    nlinarith only [p, p', b0, b2]
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have S0 : 0 ≤ η * P - f * w / 2 := by
    have s1 := mul_le_mul eta (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eta])
    have s2' := mul_le_mul_of_nonneg_right fF w0.le
    linarith only [s1, s2']
  obtain ⟨cc, hcc⟩ : ∃ x, x = 1.18 + 1.50 * e := ⟨_, rfl⟩
  have prod := c4_prod (γ := γ) al au he hcc s4 s5 gl f0 f1 w0 w1 hD hγ D0 Du
  have An : 1.096 + 0.80 * e ≤ Aa a := he ▸ Aa_line al au
  have A1 : 1.096 ≤ Aa a := by linarith only [An, e0]
  have cc1 : cc ≤ 1.255 := by linarith only [hcc, e5]
  have cc0 : 0 ≤ cc := by linarith only [hcc, e0]
  have Kb : t + cc * (0.263 - 1.8 * e) ≤ 0.98435 - 4.1 * e := by
    have := sq_nonneg e
    rw [hcc]; nlinarith only [tu, this, e0]
  obtain ⟨AA, hAA⟩ : ∃ x, x = Aa a := ⟨_, rfl⟩
  rw [← hAA] at An A1
  have qcc : q * cc ≤ AA := by
    have := mul_le_mul qmax cc1 cc0 (by norm_num)
    linarith only [this, A1]
  -- the cost
  obtain ⟨Qs, hQs⟩ : ∃ x, x = Qst a b 1.30 q := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ x, x = ((1 - d) + z) ^ 2 / (4 * h) * (Qs * (1 - q / Qs) ^ 2) := ⟨_, rfl⟩
  have cost : c ≤ 0.15 * min (1 / 3) ((1 - f) / 2) := by
    refine c80_cost (K3 := 0.80) (U := 0.67) (B := 0.15) (qc := (1.30:ℝ) ^ (-(a / b)))
      (H := 0.0285 + 1.32 * (b - 0.13)) b0 a0 p2 h0 kz0.le kz1 rfl H0' hH al (by norm_num) ?_ (by norm_num)
      x0 hc' (hQs ▸ hf ▸ (K_cost (F := 1.30) b0 ab2 (by norm_num) q0).2.2)
    have k := mul_nonneg (sub_nonneg.2 bl) (sub_nonneg.2 b2)
    nlinarith only [k, bl, b2]
  have c2 : c ≤ 0.075 * (1 - f) := by
    have := min_le_right (1 / 3 : ℝ) ((1 - f) / 2)
    linarith only [this, cost]
  have main : c < AA * (D + (1 - a) * f / 2 + (η * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
    have na : (1 - a) = 0.15 + e := by linarith only [he]
    have mq := mul_le_mul_of_nonneg_left prod q0.le
    have mD := mul_le_mul_of_nonneg_left (show 0.263 - 1.8 * e ≤ D from Dl) (sub_nonneg.2 qcc)
    have nf : 0 ≤ (0.15 + e) * f := mul_nonneg (by linarith only [e0]) f0.le
    obtain ⟨X, hX⟩ : ∃ x, x = (0.263 - 1.8 * e) + (0.15 + e) * f / 2 := ⟨_, rfl⟩
    have X0 : 0 ≤ X := by linarith only [hX, nf, e5]
    have mK := mul_le_mul_of_nonneg_left Kb q0.le
    have red : AA * (X + (η * P - f * w / 2)) - q * ((0.98435 - 4.1 * e) + 0.66 * (1 - f))
        ≤ AA * (D + (1 - a) * f / 2 + (η * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
      rw [na, hX]
      linear_combination mq + mD + mK
    refine lt_of_lt_of_le ?_ red
    rcases fc with ⟨flt, eq, -⟩ | ⟨f1', eQ⟩
    · have qc : (1.30:ℝ) ^ (-(a / b)) ≤ 0.351 := by
        refine (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg p4)).trans ?_
        rw [rpow_neg (by norm_num), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      have fp : f ^ (a / b) ≤ f ^ 4 := by
        have := rpow_le_rpow_of_exponent_ge f0 f1 p4
        rwa [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast] at this
      have qf : q ≤ 0.351 * f ^ 4 := by
        have := mul_le_mul qc fp (rpow_nonneg f0.le _) (by norm_num)
        linarith only [this, eq]
      have md := c4_mod e0 e5 f0.le f1
      rw [← hX] at md
      have K0 : 0 ≤ (0.98435 - 4.1 * e) + 0.66 * (1 - f) := by linarith only [e5, x0]
      have m3 := mul_le_mul_of_nonneg_right qf K0
      have m4 := mul_le_mul A1 (show X ≤ X + (η * P - f * w / 2) by linarith only [S0]) X0
        (show (0:ℝ) ≤ AA by linarith only [A1])
      linarith only [md, m3, m4, c2]
    · have c0 : c ≤ 0 := by linarith only [c2, f1']
      refine lt_of_le_of_lt c0 ?_
      rw [show (1:ℝ) - f = 0 by linarith only [f1'], mul_zero, add_zero]
      -- the unmodified part
      have Xv : X = 0.338 - 1.3 * e := by rw [hX, f1']; ring
      have XS : ∀ q' S : ℝ, q ≤ q' → 0.375 ≤ q' → 0 ≤ S → 0.90 * q' - 0.338 ≤ S + 0.18 * e →
          0 < AA * (X + S) - q' * (0.98435 - 4.1 * e) := by
        intro q' S _ h1 h2 h3
        have m1 := mul_le_mul An (show 0.9 * q' - 1.48 * e ≤ 0.9 * q' - 1.48 * e from le_rfl)
        have l : 0 ≤ 0.9 * q' - 1.48 * e := by linarith only [h1, e5]
        have m2 := mul_le_mul An (show 0.9 * q' - 1.48 * e ≤ X + S by linarith only [h3, Xv]) l
          (by linarith only [A1])
        have k1 := mul_le_mul_of_nonneg_right h1 e0
        have k2 := mul_le_mul_of_nonneg_left e5 e0
        have key : 0 < (1.096 + 0.80 * e) * (0.9 * q' - 1.48 * e) - q' * (0.98435 - 4.1 * e) := by
          linarith only [k1, k2, h1, e0]
        linarith only [key, m2]
      have fin : 0 < AA * (X + (η * P - f * w / 2)) - q * (0.98435 - 4.1 * e) := by
        rcases le_or_gt q 0.375 with c3 | c3
        · have k := XS 0.375 (η * P - f * w / 2) c3 le_rfl S0 (by linarith only [S0, e0])
          have K0 : 0 ≤ 0.98435 - 4.1 * e := by linarith only [e5]
          have := mul_le_mul_of_nonneg_right c3 K0
          linarith only [k, this]
        · have g := c4_gain (L := 1 + d - 2 * s) (y := y) A al au bl bu Lam (by rw [hy, f1']; ring) yl yu c3.le
            qmax (fun hw => by
              have W := W_mono (w := w) (m := 0.15) (n := 1 - a) w0 hw (by linarith only [au])
              have := mul_le_mul_of_nonneg_left W (show (0:ℝ) ≤ 0.424 by norm_num)
              rw [← mul_assoc, ← mul_assoc] at this
              exact qW.trans this)
          rw [← hη, ← he] at g
          refine XS q _ le_rfl c3.le S0 ?_
          rw [f1', one_mul]; exact g
      exact fin
  refine c80_rk hd hz ht hf hs hD hγ hy (by linarith only [gl]) (by linarith only [gu]) yl yu ?_
  rw [← hh, ← hQs, ← hc', ← hη, ← hAA]
  exact main

theorem C4 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.80 ≤ a) (h' : a ≤ 0.85) (h2 : 0.13 ≤ b) :
    InjAt a b := by
  have a0 : 0 < a := by linarith only [h]
  have b13 : b ≤ 1 / 3 := by linarith only [h, hs]
  have i1 : 1 / a ≤ 1.25 := by rw [div_le_iff₀ a0]; linarith only [h]
  have t1 : 1 / a - a < 1 := by linarith only [i1, h]
  have kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b) := by
    obtain ⟨_, _, _, k, _⟩ := c4_geom h h' h2 hs rfl rfl rfl rfl rfl
    linarith only [k, h2]
  exact inj_rank (F := 1.30) hb hab hs b13 (by norm_num) Corr.zero kz t1
    (fun P q u w M pt => c4_two pt h h' h2 hs)

end
end Smol1
