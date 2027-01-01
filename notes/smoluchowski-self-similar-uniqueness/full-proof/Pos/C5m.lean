import Pos.C5a
/-! C5, the middle part `.08 ≤ b ≤ .13`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the past gain at `q ≥ .37` -/
lemma c5_gainm {a b P q u w M d y : ℝ} (A : Adm a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.82) (bl : 0.08 ≤ b)
    (bu : b ≤ 0.13) (dm : d ≤ 0.74) (hy : -2 * y = d - (1 - u) - w) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (ql : 0.37 ≤ q) (qu : q ≤ 0.424) :
    (w ≤ 0.14 → 0.38 * w ≤ etaB b y * P - w / 2) ∧ (0.14 ≤ w → 0.037 ≤ etaB b y * P - w / 2) := by
  have a0 : 0 < a := by linarith only [al]
  have b0 : 0 < b := by linarith only [bl]
  have w0 := A.w0
  have u1 := A.u1
  obtain ⟨M3, Mn, Mb⟩ := M_34 A b0 (by linarith only [au, bu]) al (by linarith only [au]) qu
  have ba : b / a ≤ 0.1625 := by rw [div_le_iff₀ a0]; linarith only [bu, al]
  have R0 : 0.406 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  rw [← hη]
  have hP : 0.85 * w ≤ P := by
    have P0 := P_ge A b0 a0
    have r1 : (0.85:ℝ) ≤ 0.37 ^ (0.1625 : ℝ) :=
      c80_rpow_lb 13 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have r2 : (0.37:ℝ) ^ (0.1625 : ℝ) ≤ 0.37 ^ (b / a) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ba
    have r3 : (0.37:ℝ) ^ (b / a) ≤ q ^ (b / a) := rpow_le_rpow (by norm_num) ql (div_pos b0 a0).le
    have := mul_le_mul_of_nonneg_left (r1.trans (r2.trans r3)) w0.le
    linarith only [this, P0]
  have G := mul_nonneg w0.le (show (0:ℝ) ≤ 0.594 by norm_num)
  have h91 : 0.91 ≤ η := hη ▸ c4_eta (Hm := 0.335) (bm := 0.13) b0 bu (by norm_num) yl yu
    (by linarith only [hy, dm, R0, G]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have low : w ≤ 0.14 → 0.38 * w ≤ η * P - w / 2 := by
    intro c14
    rcases le_or_gt (1.13 * w) P with h | h
    · have S := c4_S (w := w) h91 h (by positivity) (by norm_num)
      linarith only [S, w0]
    have cP : ∀ m c : ℝ, max 1 M ^ b ≤ m → 1.13 * 0.14 * m ≤ c → 0 ≤ m → P * max 1 M ^ b ≤ c := by
      intro m c h1 h2 m0
      have : P ≤ 1.13 * 0.14 := by linarith only [h, c14]
      exact (mul_le_mul this h1 (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (by norm_num)).trans h2
    have mb : max 1 M ^ b ≤ 1.32 := by
      rcases le_total M 1 with h | h
      · rw [max_eq_left h, one_rpow]; norm_num
      · rwa [max_eq_right h]
    have M1 := c4_M A R0 (cP 1.32 0.209 mb (by norm_num) (by norm_num)) c14 (by norm_num) (by norm_num)
    norm_num at M1
    have M2 : M ≤ 1.002 := by linarith only [M1]
    have Mn2 : M ^ (1 - a) ≤ 1.001 := by
      refine (rpow_le_rpow A.M0.le M2 (by linarith only [au])).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.2 by linarith only [al])).trans ?_
      exact c80_rpow_ub 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have R2 : 0.586 * (1 - w) ≤ 1 - u := c4_R A ql Mn2 (by norm_num) (by norm_num)
    have mb2 : max 1 M ^ b ≤ 1.002 := by
      refine (rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) M2) b0.le).trans ?_
      have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 1.002 by norm_num) (show b ≤ 1 by linarith only [bu])
      rwa [rpow_one] at this
    have M3' := c4_M A R2 (cP 1.002 0.159 mb2 (by norm_num) (by norm_num)) c14 (by norm_num) (by norm_num)
    norm_num at M3'
    have M4 : M ≤ 1 := by linarith only [M3']
    have Mn3 : M ^ (1 - a) ≤ 1 := rpow_le_one A.M0.le M4 (by linarith only [au])
    have R3 : 0.587 * (1 - w) ≤ 1 - u := c4_R A ql Mn3 (by norm_num) (by norm_num)
    have h93 : 0.93 ≤ η := hη ▸ c4_eta (Hm := 0.16) (bm := 0.13) b0 bu (by norm_num) yl yu
      (by linarith only [hy, dm, R3, w0]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have r : 0.95 * w ≤ P := by
      have u0 : 0 < u := lt_of_lt_of_le A.w0 A.wu
      have uu : u ≤ 0.496 := by linarith only [R3, c14]
      refine c4_P A.P0 A.wP ?_ (by norm_num)
      have s1 : u / q ≤ 0.496 / 0.37 := div_le_div₀ (by norm_num) uu (by norm_num) ql
      refine (rpow_le_rpow (div_pos u0 A.Q0).le s1 (div_pos b0 a0).le).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) ba).trans ?_
      exact c80_rpow_ub 13 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have S := c4_S (w := w) h93 r (by positivity) (by norm_num)
    linarith only [S, w0]
  refine ⟨low, fun c => ?_⟩
  have S := c4_S (w := w) h91 hP (by positivity) (by norm_num)
  linarith only [S, c]

lemma c5_prodm {a γ d D f w : ℝ} (al : 0.80 ≤ a) (au : a ≤ 0.82) (f0 : 0 ≤ f) (f1 : f ≤ 1) (w0 : 0 < w)
    (w1 : w < 1) (hD : D = d - 0.5) (hγ : γ = 0.5 + (1 - f) * ((1 - a) - w) / 2) (D0 : 0 ≤ D) (D2 : D ≤ 0.24) :
    (d - γ) * (Hs a γ / a) ≤ 1.2 * D + 0.62 * (1 - f) := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  obtain ⟨H0, H5⟩ := c5_Ha al au
  obtain ⟨μ, hμ⟩ : ∃ x, x = 0.5 + ((1 - a) - w) / 2 := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by linarith only [hμ, w1, au]
  have m6 : μ ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; linarith only [μ0]
  have cv := (Hs_convex a0 a1).2 (show (0.5:ℝ) ∈ Ici (-0.5 : ℝ) by rw [mem_Ici]; norm_num) m6 f0 x0 (by ring)
  simp only [smul_eq_mul] at cv
  rw [show f * 0.5 + (1 - f) * μ = γ by rw [hγ, hμ]; ring] at cv
  have Ha : Hs a γ / a ≤ 1.2 * f + 1.331 * (1 - f) := by
    refine (div_le_div_of_nonneg_right cv a0.le).trans ?_
    rw [add_div, mul_div_assoc, mul_div_assoc]
    have an := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0) (by norm_num) μ0) a0.le
    have p1 := mul_le_mul_of_nonneg_left (show Hs a 0.5 / a ≤ 1.2 by norm_num at H5 ⊢; exact H5) f0
    have p2 := mul_le_mul_of_nonneg_left (an.trans H0) x0
    linarith only [p1, p2]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.82 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have dg : d - γ ≤ D + 0.41 * (1 - f) := by linarith only [hD, hγ, m1]
  have γ1 : -0.5 ≤ γ := by linarith only [hγ, m1, f0]
  refine (mul_le_mul dg Ha (c80_Ha_nn a0 a1 γ1) (by linarith only [D0, x0])).trans ?_
  have key : 0.131 * D + 0.41 * 1.2 + (1 - f) * (0.41 * 0.131) ≤ 0.62 := by linarith only [D2, f0]
  have := mul_le_mul_of_nonneg_right key x0
  linear_combination this

set_option maxHeartbeats 400000 in
lemma c5_two_m {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.82)
    (bl : 0.08 ≤ b) (bu : b ≤ 0.13) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.30 (1 / 2) Corr.zero
      (fun ρ => (ρ * k - 0.014 - k) ^ 2 / (2 * 0.014) + (k - 0.04 - ρ * z) ^ 2 / (2 * 0.04)) P q u w := by
  intro k z
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b0 : 0 < b := by linarith only [bl]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have p6 : 6 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, bu]
  have ab2 : 2 * b ≤ a := by linarith only [al, bu]
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := 1.30) b0 a0 (by norm_num) q0
  obtain ⟨d, hd⟩ : ∃ x, x = a - b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = 0.82 - a := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b 1.30 q := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x, x = 0.5 + (1 - f) * ((1 - a) - w) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -(d - (1 - u) - f * w - (1 - f) * (1 - a)) / 2 := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  have hk : k = 1 - d := by simp only [k, hd]
  have hz : z = d * (1 - a ^ 2) / a := by simp only [z, hd]
  have E0 : 0 ≤ E := by linarith only [hE, au]
  have E2 : E ≤ 0.02 := by linarith only [hE, al]
  obtain ⟨⟨tl, tu⟩, JU, JL, kzU, z0, k0⟩ := c5_geom al au b0 bu hd ht hE hk hz
  have dl : 0.67 ≤ d := by linarith only [hd, al, bu]
  have du : d ≤ 0.74 := by linarith only [hd, au, bl]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.82 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * 0.20 := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : 0.09 ≤ γ := by linarith only [hγ, m1, f0]
  have gu : γ ≤ 0.61 := by linarith only [hγ, m2, f0]
  obtain ⟨qu, q41, -, -⟩ := c5_q pt al au
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have xn : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
  have yl : -0.43 ≤ y := by linarith only [hy, xn, fw0, u1, du]
  have yu : y ≤ 0.40 := by
    have k1 : 0 ≤ (1 - f) * w := mul_nonneg x0 w0.le
    have k2 : (1 - f) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith only [a1]) (by linarith only [f0])
    linarith only [hy, k1, k2, wu, dl, al]
  obtain ⟨η, hη⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  have S0 : 0 ≤ η * P - f * w / 2 := hη ▸ c5_S0 A a0 b0 bu f0.le fF yl yu (by linarith only [hy, xn, fw0, u1, du])
  obtain ⟨AA, hAA⟩ : ∃ x, x = Aa a := ⟨_, rfl⟩
  have A1 : 1.125 ≤ AA := hAA ▸ (Aa_table (a := a) (by linarith only [al])).2.2.2.1 au
  obtain ⟨D, hD⟩ : ∃ x, x = d - 0.5 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ x, x = z - k := ⟨_, rfl⟩
  rw [← hJ] at JU JL
  have Jl : -0.04 ≤ J := by
    have eh : J = a * (1 - a) - b * (1 + 1 / a - a) := by rw [hJ, hz, hk, hd]; field_simp; ring
    have i : J + 0.04 = (a * (a * (1 - a) + 0.04) - b * (a + 1 - a ^ 2)) / a := by rw [eh]; field_simp; ring
    have c3 : 0 ≤ a + 1 - a ^ 2 := by nlinarith only [a0, a1]
    have m := mul_le_mul_of_nonneg_right bu c3
    have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
    have : 0 ≤ (a * (a * (1 - a) + 0.04) - b * (a + 1 - a ^ 2)) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [m, al0, al, au, mul_nonneg al0 a0.le]
    linarith only [i, this]
  obtain ⟨K1, hK1⟩ : ∃ x, x = 0.007 + (J + 0.04) ^ 2 / 0.08 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x, x = t + 1.2 * D + K1 := ⟨_, rfl⟩
  have Kb : K ≤ 0.968 - 2 * E - 2.62 * (b - 0.08) := by
    have s : (J + 0.04) ^ 2 ≤ (0.1876 + 0.64 * E - 1.399 * b) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [Jl]) (by linarith only [JU]) 2
    have p1 := mul_nonneg (sub_nonneg.2 bl) (sub_nonneg.2 bu)
    have p2 := mul_nonneg E0 (sub_nonneg.2 E2)
    have p3 := mul_nonneg E0 (sub_nonneg.2 bl)
    have eD : D = 0.32 - E - b := by linarith only [hD, hd, hE]
    rw [hK, hK1, eD]
    have p4 := mul_nonneg E0 (sub_nonneg.2 bu)
    have p5 := mul_nonneg (sub_nonneg.2 E2) (sub_nonneg.2 bl)
    have p6 := mul_nonneg (sub_nonneg.2 E2) (sub_nonneg.2 bu)
    have g : 0.601 - 2.48 * E + 1.2 * (0.32 - E - b) + (0.007 + (0.1876 + 0.64 * E - 1.399 * b) ^ 2 / 0.08)
        ≤ 0.968 - 2 * E - 2.62 * (b - 0.08) := by
      ring_nf at p1 p2 p3 p4 p5 p6 ⊢
      linarith only [p1, p2, p3, p4, p5, p6]
    have s' := div_le_div_of_nonneg_right s (show (0:ℝ) ≤ 0.08 by norm_num)
    linarith only [g, s', tu]
  have K0 : 0 ≤ K := by
    have : 0 ≤ (J + 0.04) ^ 2 / 0.08 := div_nonneg (sq_nonneg _) (by norm_num)
    linarith only [hK, hK1, this, tl, hD, dl]
  have XE : d - 0.5 + (1 - a) * f / 2 = D + (0.18 + E) * f / 2 := by
    rw [hD, show (1:ℝ) - a = 0.18 + E by linarith only [hE]]
  have nf : 0 ≤ E * f := mul_nonneg E0 f0.le
  refine c5_rk (δ := 0) (f := f) (γ := γ) (y := y) hd ht hf (dlt_zero b P u).symm (by rw [hγ]; ring)
    (by rw [hy]; ring) (by linarith only [gl]) (by linarith only [gu]) yl yu ?_
  rw [Qtl_zero, ← hη, ← hAA, add_zero, XE]
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.30 q := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨C0, hC0⟩ : ∃ x, x = (k + 0.014) ^ 2 / 0.028 + (k - 0.04) ^ 2 / 0.08 := ⟨_, rfl⟩
  have KC := K_cost (F := 1.30) b0 ab2 (by norm_num) q0
  rw [← hQ, ← hf] at KC
  obtain ⟨Qq, QU, -⟩ := KC
  have qQ : q ≤ Q := by linarith only [Qq]
  have Q0 : 0 < Q := q0.trans_le qQ
  have cost : Q * ((q / Q * k - 0.014 - k) ^ 2 / (2 * 0.014) + (k - 0.04 - q / Q * z) ^ 2 / (2 * 0.04))
      ≤ q * K1 + (Q - q) * C0 := by
    have r0 : 0 ≤ q / Q := (div_pos q0 Q0).le
    have r1 : q / Q ≤ 1 := by rw [div_le_one Q0]; exact qQ
    have eq : q = q / Q * Q := by field_simp
    obtain ⟨r, hr⟩ : ∃ x, x = q / Q := ⟨_, rfl⟩
    rw [← hr] at r0 r1 eq ⊢
    have i : (r * k - 0.014 - k) ^ 2 / (2 * 0.014) + (k - 0.04 - r * z) ^ 2 / (2 * 0.04)
        = r * K1 + (1 - r) * C0 - r * (1 - r) * (k ^ 2 / 0.028 + z ^ 2 / 0.08) := by
      rw [hK1, hC0, hJ]; ring
    have n : 0 ≤ Q * (r * (1 - r) * (k ^ 2 / 0.028 + z ^ 2 / 0.08)) :=
      mul_nonneg Q0.le (mul_nonneg (mul_nonneg r0 (by linarith only [r1]))
        (add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) (by norm_num))))
    have e2 : Q * (r * K1 + (1 - r) * C0) = q * K1 + (Q - q) * C0 := by rw [eq]; ring
    rw [i, mul_sub, e2]
    linarith only [n]
  refine lt_of_le_of_lt cost ?_
  have D0 : 0.17 ≤ D := by linarith only [hD, dl]
  have D2 : D ≤ 0.24 := by linarith only [hD, du]
  have prod := c5_prodm (γ := γ) (d := d) al au f0.le f1 w0 w1 hD hγ (by linarith only [D0]) D2
  have mq := mul_le_mul_of_nonneg_left prod q0.le
  obtain ⟨X, hX⟩ : ∃ x, x = D + (0.18 + E) * f / 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by linarith only [hX, D0, nf, f0]
  rw [← hX]
  have mA := mul_le_mul_of_nonneg_right A1 (show 0 ≤ X + (η * P - f * w / 2) by linarith only [X0, S0])
  rcases fc with ⟨flt, eq, eQ⟩ | ⟨f1', eQ⟩
  · have qc : (1.30:ℝ) ^ (-(a / b)) ≤ 0.21 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg p6)).trans ?_
      rw [rpow_neg (by norm_num), show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    have qf : q ≤ 0.21 * f ^ 6 := by
      have fp : f ^ (a / b) ≤ f ^ 6 := by
        have := rpow_le_rpow_of_exponent_ge f0 f1 p6
        rwa [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, rpow_natCast] at this
      have := mul_le_mul qc fp (rpow_nonneg f0.le _) (by norm_num)
      linarith only [this, eq]
    have Qd : Q - q ≤ 0.21 / 18 := by
      refine QU.trans ?_
      rw [div_le_div_iff₀ (by linarith only [p6]) (by norm_num)]
      linarith only [qc, p6]
    have C05 : C0 ≤ 5.3 := by
      have k1 : k ≤ 0.33 := by linarith only [hk, dl]
      have s1 := pow_le_pow_left₀ (show 0 ≤ k + 0.014 by linarith only [k0]) (show k + 0.014 ≤ 0.344 by
        linarith only [k1]) 2
      have s2 : (k - 0.04) ^ 2 ≤ 0.29 ^ 2 := by
        have := mul_nonneg (sub_nonneg.2 k1) (show 0 ≤ k + 0.25 by linarith only [k0])
        linear_combination this
      rw [hC0]
      refine (add_le_add (div_le_div_of_nonneg_right s1 (by norm_num)) (div_le_div_of_nonneg_right s2 (by norm_num))).trans
        (by norm_num)
    have m3 := mul_le_mul Qd C05 (by
      rw [hC0]; exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (sq_nonneg _) (by norm_num)))
      (by norm_num)
    have Kq : K ≤ 0.968 := by linarith only [Kb, E0, bl]
    have m4 := mul_le_mul_of_nonneg_left Kq q0.le
    have m5 := mul_le_mul_of_nonneg_right qf (show 0 ≤ 0.968 + 0.62 * (1 - f) by linarith only [x0])
    have poly : 0.062 < 1.125 * (0.17 + 0.09 * f) - 0.21 * f ^ 6 * (0.968 + 0.62 * (1 - f)) := by
      have p : f ^ 6 ≤ f := by
        have := pow_le_pow_of_le_one f0.le f1 (show 1 ≤ 6 by norm_num)
        rwa [pow_one] at this
      have m := mul_le_mul_of_nonneg_right p (show 0 ≤ 0.968 + 0.62 * (1 - f) by linarith only [x0])
      nlinarith only [m, sq_nonneg (f - 0.89), f1]
    have Xl : 0.17 + 0.09 * f ≤ X := by linarith only [hX, D0, nf]
    have eK : q * K = q * t + 1.2 * (q * D) + q * K1 := by rw [hK]; ring
    linarith only [m3, m4, m5, mq, mA, poly, Xl, S0, eK]
  · have eγ : γ = 0.5 := by rw [hγ, f1']; ring
    rw [hQ, eQ, sub_self, zero_mul, add_zero]
    rw [show (1:ℝ) - f = 0 by linarith only [f1'], mul_zero, add_zero] at mq
    have Xv : X = 0.41 - E / 2 - b := by rw [hX, f1']; linarith only [hD, hd, hE]
    have main : q * K < 1.125 * (X + (η * P - f * w / 2)) := by
      have Kle := mul_le_mul_of_nonneg_left Kb q0.le
      have Kn : 0 ≤ 0.968 - 2 * E - 2.62 * (b - 0.08) := K0.trans Kb
      refine lt_of_le_of_lt Kle ?_
      rcases le_or_gt q 0.37 with c | c
      · have := mul_le_mul_of_nonneg_right c Kn
        linarith only [this, Xv, S0, E0, E2, bu, bl]
      have g := c5_gainm (d := d) (y := y) A al au bl bu du (by rw [hy, f1']; ring) yl yu c.le qu
      rw [← hη] at g
      rw [f1', one_mul] at S0 ⊢
      rcases le_or_gt w 0.14 with c' | c'
      · have S := g.1 c'
        have m := mul_le_mul_of_nonneg_right q41 Kn
        have p1 := mul_nonneg (sub_nonneg.2 bl) w0.le
        have p2 := mul_nonneg E0 w0.le
        nlinarith only [m, S, Xv, p1, p2, E0, bl, bu, w0]
      · have S := g.2 c'.le
        have m := mul_le_mul_of_nonneg_right qu Kn
        linarith only [m, S, Xv, E0, bl, bu]
    have eK : q * K = q * t + q * (1.2 * D) + q * K1 := by rw [hK]; ring
    linarith only [main, mq, mA, eK]

end
end Smol1
