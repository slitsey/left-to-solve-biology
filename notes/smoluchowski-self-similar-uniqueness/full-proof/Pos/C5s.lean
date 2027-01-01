import Pos.C5s1
/-! C5, small `b` (`b ≤ .08`). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- (6) -/
lemma c5_C2 {b s j τ : ℝ} (b0 : 0 < b) (b2 : b ≤ 0.08) (s0 : 0 ≤ s) (su : s ≤ 0.56 + 0.55 * b)
    (jl : 0.1476 - 1.45 * b ≤ j) (ht : τ = 1 - b / 0.08) : s ^ 2 / (2 * j) ≤ 6 ∧ s ^ 2 / (2 * j) * τ ≤ 1.07 := by
  have j0 : 0 < j := by linarith only [jl, b2]
  have s2 := pow_le_pow_left₀ s0 su 2
  have p := mul_nonneg b0.le (sub_nonneg.2 b2)
  have t0 : 0 ≤ τ := by
    have : b / 0.08 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
    linarith only [ht, this]
  constructor
  · rw [div_le_iff₀ (by linarith only [j0])]
    have : (0.56 + 0.55 * b) ^ 2 ≤ 12 * (0.1476 - 1.45 * b) := by nlinarith only [p, b0, b2]
    linarith only [this, s2, jl]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [j0])]
    have e : τ = 1 - 12.5 * b := by rw [ht]; ring
    have k : (0.56 + 0.55 * b) ^ 2 * (1 - 12.5 * b) ≤ 2.14 * (0.1476 - 1.45 * b) := by
      nlinarith only [p, b0, b2, mul_nonneg p b0.le]
    have m := mul_le_mul_of_nonneg_right s2 t0
    rw [e] at m ⊢
    linarith only [m, k, jl]

/-- the past gain at `q ≥ .35`, `f = 1` -/
lemma c5_gains {a b P q u w M d y δ τ : ℝ} (A : Adm a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.82) (b0 : 0 < b)
    (b2 : b ≤ 0.08) (dm : d ≤ 0.82) (hy : -2 * y = d - (1 - u) - w + 2 * δ) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (dl : δ ≤ 0.08 * (1 - u)) (ql : 0.35 ≤ q) (qu : q ≤ 0.424) :
    (0.5 - 2.04 * b) * w ≤ etaB b y * P - w / 2 ∧ 0.899 * w ≤ P ∧ 0.376 * (1 - w) ≤ 1 - u := by
  have a0 : 0 < a := by linarith only [al]
  have w0 := A.w0
  have u1 := A.u1
  have Mn := (M_34 A b0 (by linarith only [au, b2]) al (by linarith only [au]) qu).2.1
  have R0 : 0.376 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  have P0 := P_ge A b0 a0
  have r3 : (0.35:ℝ) ^ (b / a) ≤ q ^ (b / a) := rpow_le_rpow (by norm_num) ql (div_pos b0 a0).le
  have ba : b / a ≤ 1.25 * b := by rw [div_le_iff₀ a0]; have := mul_le_mul_of_nonneg_left al b0.le; linarith only [this]
  have low : (0.899:ℝ) ≤ 0.35 ^ (b / a) := by
    have r1 : (0.899:ℝ) ≤ 0.35 ^ (0.1 : ℝ) :=
      c80_rpow_lb 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact r1.trans (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [ba, b2]))
  have lg : -1.0504 ≤ log (0.35:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num), exp_neg]
    refine inv_le_of_inv_le₀ (by norm_num) ?_
    have e : exp (1.0504:ℝ) = exp 1 * exp 0.0504 := by rw [← exp_add]; norm_num
    have q' := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.0504 by norm_num)
    have m := mul_le_mul Real.exp_one_gt_d9.le q' (by norm_num) (exp_pos 1).le
    rw [e]; refine le_trans (by norm_num) m
  have lin : 1 - 1.313 * b ≤ 0.35 ^ (b / a) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ba)
    rw [rpow_def_of_pos (by norm_num)]
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_right lg (show 0 ≤ 1.25 * b by linarith only [b0])
    linarith only [this]
  have P1 : 0.899 * w ≤ P := by
    have := mul_le_mul_of_nonneg_left (low.trans r3) w0.le
    linarith only [this, P0]
  have P2 : (1 - 1.313 * b) * w ≤ P := by
    have := mul_le_mul_of_nonneg_left (lin.trans r3) w0.le
    linarith only [this, P0]
  refine ⟨?_, P1, R0⟩
  have G := mul_nonneg w0.le (show (0:ℝ) ≤ 1 - 0.84 * 0.376 by norm_num)
  have H : -2 * y ≤ 0.505 := by linarith only [hy, dm, dl, R0, G]
  have eta : 1 - 0.71 * b ≤ etaB b y := by
    have p := mul_nonneg b0.le (sub_nonneg.2 b2)
    have m := c80_eta (b := b) (y := y) (L := 0.89) b0 (by linarith only [b2]) yl yu H (by norm_num)
      (by norm_num [max_def]) (by nlinarith only [p, b0, b2])
    refine le_trans ?_ m
    nlinarith only [p, b0, b2, mul_nonneg p b0.le]
  have n1 : 0 ≤ (1 - 1.313 * b) * w := mul_nonneg (by linarith only [b2]) w0.le
  have s := mul_le_mul eta P2 n1 (le_trans (by linarith only [b2]) eta)
  have n2 := mul_nonneg (sq_nonneg b) w0.le
  have n3 := mul_nonneg b0.le w0.le
  linear_combination s + 0.93223 * n2 + 0.017 * n3

lemma c5_prods {a δ d D : ℝ} (al : 0.80 ≤ a) (au : a ≤ 0.82) (dl : -0.0064 ≤ δ) (du : δ ≤ 0.08) (hD : D = d - 0.5)
    (D0 : 0.22 ≤ D) (D2 : D ≤ 0.32) : (d - (0.5 - δ)) * (Hs a (0.5 - δ) / a) ≤ 1.2 * D + 1.34 * max 0 δ := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  obtain ⟨H0, H5⟩ := c5_Ha al au
  have e : d - (0.5 - δ) = D + δ := by rw [hD]; ring
  have n0 : 0 ≤ D + δ := by linarith only [D0, dl]
  rw [e]
  have H5' : Hs a 0.5 / a ≤ 1.2 := by norm_num at H5 ⊢; exact H5
  rcases le_or_gt δ 0 with c | c
  · have an := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0.5) (y' := 0.5 - δ) (by norm_num)
      (by linarith only [c])) a0.le
    have m := mul_le_mul_of_nonneg_left (an.trans H5') n0
    rw [max_eq_left c]
    linarith only [m, c]
  · rw [max_eq_right c.le]
    have m5 : (0.5:ℝ) ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; norm_num
    have m6 : (0:ℝ) ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; norm_num
    have cv := (Hs_convex a0 a1).2 m5 m6 (show 0 ≤ 1 - 2 * δ by linarith only [du])
      (show 0 ≤ 2 * δ by linarith only [c]) (by ring)
    simp only [smul_eq_mul] at cv
    rw [show (1 - 2 * δ) * 0.5 + 2 * δ * 0 = 0.5 - δ by ring] at cv
    have Ha : Hs a (0.5 - δ) / a ≤ 1.2 + 0.262 * δ := by
      refine (div_le_div_of_nonneg_right cv a0.le).trans ?_
      rw [add_div, mul_div_assoc, mul_div_assoc]
      have p1 := mul_le_mul_of_nonneg_left H5' (show 0 ≤ 1 - 2 * δ by linarith only [du])
      have p2 := mul_le_mul_of_nonneg_left H0 (show 0 ≤ 2 * δ by linarith only [c])
      linarith only [p1, p2]
    refine (mul_le_mul_of_nonneg_left Ha n0).trans ?_
    have k : 0.262 * (D + δ) + 1.2 ≤ 1.34 := by linarith only [D2, du]
    have := mul_le_mul_of_nonneg_left k c.le
    linear_combination this

set_option maxHeartbeats 400000 in
lemma c5_two_s {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.82)
    (b0 : 0 < b) (b2 : b ≤ 0.08) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.30 (1 / 2) (c5_corr (1 - b / 0.08))
      (fun ρ => (ρ * k - (z - k) * k / (k + z) - (k + (z - k) * k / (k + z))) ^ 2 / (2 * ((z - k) * k / (k + z)))
        + ((k + (z - k) * k / (k + z)) - (z - k) * z / (k + z) - ρ * z) ^ 2 / (2 * ((z - k) * z / (k + z))))
      P q u w := by
  intro k z
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have P0 := A.P0
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have p10 : 10 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, b2]
  have ab2 : 2 * b ≤ a := by linarith only [al, b2]
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := 1.30) b0 a0 (by norm_num) q0
  obtain ⟨d, hd⟩ : ∃ x, x = a - b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = 0.82 - a := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b 1.30 q := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ x, x = 1 - b / 0.08 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ x, x = dlt b (c5_corr τ) P u := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x, x = 0.5 + (1 - f) * ((1 - a) - w) / 2 - δ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -(d - (1 - u) - f * w - (1 - f) * (1 - a) + 2 * δ) / 2 := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  rw [← hτ]
  have hk : k = 1 - d := by simp only [k, hd]
  have hz : z = d * (1 - a ^ 2) / a := by simp only [z, hd]
  have E0 : 0 ≤ E := by linarith only [hE, au]
  have E2 : E ≤ 0.02 := by linarith only [hE, al]
  obtain ⟨⟨tl, tu⟩, JU, JL, kzU, z0, k0⟩ := c5_geom al au b0 (by linarith only [b2]) hd ht hE hk hz
  have dl : 0.72 ≤ d := by linarith only [hd, al, b2]
  have du : d ≤ 0.82 := by linarith only [hd, au, b0]
  obtain ⟨J, hJ⟩ : ∃ x, x = z - k := ⟨_, rfl⟩
  rw [← hJ] at JU JL ⊢
  have J0 : 0 < J := by linarith only [JL, b2]
  have Ju : J ≤ 0.161 := by linarith only [JU, E2, b0]
  have kz0 : 0 < k + z := by linarith only [k0, z0]
  have t0 : 0 ≤ τ := by
    have : b / 0.08 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
    linarith only [hτ, this]
  have t1 : τ ≤ 1 := by
    have : 0 ≤ b / 0.08 := div_nonneg b0.le (by norm_num)
    linarith only [hτ, this]
  have tb : τ * b ≤ b := mul_le_of_le_one_left b0.le t1
  have tb0 : 0 ≤ τ * b := mul_nonneg t0 b0.le
  have eδ : δ = (if log 0.08 - 1 < log P ∧ log P < log 0.08 + 1 then 0.16 * τ else 0) * (1 - u - b) / 2 := by
    rw [hδ]; unfold dlt; rw [c5_beta]
  have g0 : 0 ≤ 1 - u := by linarith only [u1]
  have tg : τ * (1 - u) ≤ 1 - u := mul_le_of_le_one_left g0 t1
  have δu : δ ≤ 0.08 * (1 - u) := by
    rw [eδ]; split_ifs
    · linarith only [tg, tb0]
    · linarith only [g0]
  have δl : -(0.08 * (τ * b)) ≤ δ := by
    rw [eδ]; split_ifs
    · have := mul_nonneg t0 g0
      linarith only [this]
    · linarith only [tb0]
  have δ1 : -0.0064 ≤ δ := by linarith only [δl, tb, b2]
  have δ2 : δ ≤ 0.08 := by
    have := A.w0
    linarith only [δu, wu, w0]
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.82 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * 0.20 := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : 0.01 ≤ γ := by linarith only [hγ, m1, f0, δ2]
  have gu : γ ≤ 0.61 := by linarith only [hγ, m2, f0, δ1]
  obtain ⟨qu, q41, q39, q35⟩ := c5_q pt al au
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have xn : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
  have H84 : -2 * y ≤ 0.84 := by linarith only [hy, xn, fw0, δu, g0, du]
  have yl : -0.43 ≤ y := by linarith only [H84]
  have yu : y ≤ 0.40 := by
    have k1 : 0 ≤ (1 - f) * w := mul_nonneg x0 w0.le
    have k2 : (1 - f) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith only [a1]) (by linarith only [f0])
    linarith only [hy, k1, k2, wu, dl, al, δ1]
  obtain ⟨η, hη⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  have S0 : 0 ≤ η * P - f * w / 2 :=
    hη ▸ c5_S0 A a0 b0 (by linarith only [b2]) f0.le fF yl yu H84
  obtain ⟨AA, hAA⟩ : ∃ x, x = Aa a := ⟨_, rfl⟩
  have A1 : 1.125 ≤ AA := hAA ▸ (Aa_table (a := a) (by linarith only [al])).2.2.2.1 au
  obtain ⟨D, hD⟩ : ∃ x, x = d - 0.5 := ⟨_, rfl⟩
  have D0 : 0.22 ≤ D := by linarith only [hD, dl]
  have D2 : D ≤ 0.32 := by linarith only [hD, du]
  have XE : d - 0.5 + (1 - a) * f / 2 = D + (0.18 + E) * f / 2 := by
    rw [hD, show (1:ℝ) - a = 0.18 + E by linarith only [hE]]
  have nf : 0 ≤ (0.18 + E) * f := mul_nonneg (by linarith only [E0]) f0.le
  refine c5_rk (δ := δ) (f := f) (γ := γ) (y := y) hd ht hf hδ hγ hy (by linarith only [gl]) (by linarith only [gu])
    yl yu ?_
  rw [← hη, ← hAA, XE]
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.30 q := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ x, x = 0.16 * max (-1) (min 1 (log P - log 0.08)) := ⟨_, rfl⟩
  have eQt : Qtl a b 1.30 (c5_corr τ) P q = Q * exp (τ * F0) := by
    unfold Qtl; rw [c5_B, ← hF0, ← hQ]
  rw [eQt]
  have F1 : |F0| ≤ 0.16 := by
    have c1 : -1 ≤ max (-1) (min 1 (log P - log 0.08)) := le_max_left _ _
    have c2 : max (-1) (min 1 (log P - log 0.08)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    rw [abs_le, hF0]; constructor <;> linarith only [c1, c2]
  obtain ⟨B, hB⟩ : ∃ x, x = τ * F0 := ⟨_, rfl⟩
  rw [← hB]
  have B1 : |B| ≤ 0.16 := by
    rw [hB, abs_mul, abs_of_nonneg t0]
    exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans F1
  have KC := K_cost (F := 1.30) b0 ab2 (by norm_num) q0
  rw [← hQ, ← hf] at KC
  obtain ⟨Qq, QU, -⟩ := KC
  have qQ : q ≤ Q := by linarith only [Qq]
  have Q0 : 0 < Q := q0.trans_le qQ
  obtain ⟨C2, hC2⟩ : ∃ x, x = (k + z) ^ 2 / (2 * J) := ⟨_, rfl⟩
  obtain ⟨c6, c7⟩ := c5_C2 b0 b2 kz0.le kzU JL hτ
  rw [← hC2] at c6 c7
  have C20 : 0 ≤ C2 := by rw [hC2]; exact div_nonneg (sq_nonneg _) (by linarith only [J0])
  have QB0 : 0 < Q * exp B := mul_pos Q0 (exp_pos _)
  obtain ⟨Z, hZ⟩ : ∃ x, x = Q * exp B * (1 - q / (Q * exp B)) ^ 2 := ⟨_, rfl⟩
  have eC : Q * exp B * ((q / (Q * exp B) * k - J * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (J * k / (k + z)))
        + (k + J * k / (k + z) - J * z / (k + z) - q / (Q * exp B) * z) ^ 2 / (2 * (J * z / (k + z))))
      = 2 * q * J + C2 * Z := by
    have i : ∀ r : ℝ, (r * k - J * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (J * k / (k + z)))
        + (k + J * k / (k + z) - J * z / (k + z) - r * z) ^ 2 / (2 * (J * z / (k + z)))
        = 2 * r * J + C2 * (1 - r) ^ 2 := by
      intro r
      have e : z = k + J := by linarith only [hJ]
      have n1 : k + (k + J) ≠ 0 := by rw [← e]; exact kz0.ne'
      have n2 := J0.ne'
      have n3 := k0.ne'
      have n4 : k + J ≠ 0 := by rw [← e]; exact z0.ne'
      rw [hC2, e]; field_simp; ring
    have e : Q * exp B * (q / (Q * exp B)) = q := by
      have := Q0.ne'; field_simp
    rw [i, hZ]; linear_combination (2 * J) * e
  rw [eC]
  have mq0 : 0 ≤ q := q0.le
  rcases fc with ⟨flt, eq, -⟩ | ⟨f1', eQ⟩
  · have qc : (1.30:ℝ) ^ (-(a / b)) ≤ 0.073 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg p10)).trans ?_
      rw [rpow_neg (by norm_num), show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    have q73 : q ≤ 0.073 := by
      have fp : f ^ (a / b) ≤ 1 := rpow_le_one f0.le f1 (by linarith only [p10])
      have := mul_le_mul qc fp (rpow_nonneg f0.le _) (by norm_num)
      linarith only [this, eq]
    have Qd : Q - q ≤ 0.073 / 30 := by
      refine QU.trans ?_
      rw [div_le_div_iff₀ (by linarith only [p10]) (by norm_num)]
      linarith only [qc, p10]
    have Z1 : Z ≤ 0.01 := by
      have s := B_split (q := q) (B := B) Q0
      rw [← hZ] at s
      have eB : exp B ≤ 1.1736 := by
        refine (exp_le_exp.2 (le_trans (le_abs_self _) B1)).trans ?_
        exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have ch : 2 * cosh B - 2 = exp B + exp (-B) - 2 := by rw [cosh_eq]; ring
      obtain ⟨c1, c2⟩ := c5_cosh B1
      have B2 : B ^ 2 ≤ 0.0256 := by
        have := pow_le_pow_left₀ (abs_nonneg B) B1 2
        rw [sq_abs] at this
        exact this.trans (by norm_num)
      have s1 : 2 * exp B * (Q - q) ^ 2 / Q ≤ 2 * 1.1736 * (0.073 / 30) := by
        rw [div_le_iff₀ Q0]
        have a1 : (Q - q) ^ 2 ≤ (0.073 / 30) * Q := by
          rw [sq]; exact mul_le_mul Qd (by linarith only [q0]) Qq (by norm_num)
        have a2 := mul_le_mul eB a1 (sq_nonneg _) (by norm_num)
        linarith only [a2]
      have s2 : 2 * (q ^ 2 / Q) * (2 * cosh B - 2) ≤ 2 * 0.073 * 0.0257 := by
        rw [ch]
        have a1 : q ^ 2 / Q ≤ 0.073 := by
          rw [div_le_iff₀ Q0, sq]; exact mul_le_mul q73 qQ q0.le (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) (by linarith only [c1, B2]) c2 (by norm_num)
      linarith only [s, s1, s2]
    have cost : 2 * q * J + C2 * Z ≤ 0.084 := by
      have a1 := mul_le_mul q73 Ju J0.le (by norm_num)
      have Zn : 0 ≤ Z := by rw [hZ]; exact mul_nonneg QB0.le (sq_nonneg _)
      have a2 := mul_le_mul c6 Z1 Zn (by norm_num)
      linarith only [a1, a2]
    have Hg : Hs a γ / a ≤ 1.331 :=
      (div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0) (by norm_num) (by linarith only [gl])) a0.le).trans
        (c5_Ha al au).1
    have pr : (d - γ) * (Hs a γ / a) ≤ 0.82 * 1.331 :=
      mul_le_mul (by linarith only [du, gl]) Hg (c80_Ha_nn a0 a1 (by linarith only [gl])) (by norm_num)
    have tpr : t + (d - γ) * (Hs a γ / a) ≤ 1.6925 := by linarith only [pr, tu, E0]
    have mt := mul_le_mul_of_nonneg_left tpr q0.le
    have X1 : 0.2136 ≤ D + (0.18 + E) * f / 2 + (η * P - f * w / 2) + δ := by linarith only [D0, nf, S0, δ1]
    have mA := mul_le_mul A1 X1 (by norm_num) (show (0:ℝ) ≤ AA by linarith only [A1])
    linarith only [cost, mt, mA, q73]
  · have eγ : γ = 0.5 - δ := by rw [hγ, f1']; ring
    have eQ' : Q = q := by rw [hQ, eQ]
    have F2 : F0 ^ 2 ≤ 0.0256 := by
      have := pow_le_pow_left₀ (abs_nonneg F0) F1 2
      rw [sq_abs] at this
      exact this.trans (by norm_num)
    have Z1 : C2 * Z ≤ q * (1.08 * τ * F0 ^ 2) := by
      have e : Z = q * (exp B + exp (-B) - 2) := by
        have i : q / (q * exp B) = exp (-B) := by
          rw [exp_neg]; have := q0.ne'; field_simp
        have c : exp B * exp (-B) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        rw [hZ, eQ', i]; linear_combination (q * (exp (-B) - 2)) * c
      obtain ⟨c1, c2⟩ := c5_cosh B1
      have m := mul_le_mul_of_nonneg_left c1 C20
      have n : 0 ≤ τ * F0 ^ 2 := mul_nonneg t0 (sq_nonneg _)
      have m2 := mul_le_mul_of_nonneg_right c7 n
      have eB : C2 * (1.003 * B ^ 2) = 1.003 * (C2 * τ * (τ * F0 ^ 2)) := by rw [hB]; ring
      have k : C2 * (exp B + exp (-B) - 2) ≤ 1.08 * τ * F0 ^ 2 := by linarith only [m, m2, eB, n]
      have := mul_le_mul_of_nonneg_left k q0.le
      rw [e]; linear_combination this
    have prod := c5_prods (d := d) al au δ1 δ2 hD D0 D2
    rw [← eγ] at prod
    have mq := mul_le_mul_of_nonneg_left prod q0.le
    have Xv : D + (0.18 + E) * f / 2 = 0.41 - E / 2 - b := by rw [f1']; linarith only [hD, hd, hE]
    rw [Xv]
    rw [f1', one_mul] at S0 ⊢
    have B0 : t + 1.2 * D + 2 * J ≤ 1.281 - 3.99 * b - 2.4 * E := by
      have eD : D = 0.32 - E - b := by linarith only [hD, hd, hE]
      linarith only [tu, eD, JU, E0, b0]
    have mB := mul_le_mul_of_nonneg_left B0 q0.le
    have X0 : 0 ≤ 0.41 - E / 2 - b + (η * P - w / 2) + δ := by linarith only [S0, δ1, E2, b2]
    have mA := mul_le_mul_of_nonneg_right A1 X0
    have main : q * (1.281 - 3.99 * b - 2.4 * E + 1.08 * τ * F0 ^ 2 + 1.34 * max 0 δ)
        < 1.125 * (0.41 - E / 2 - b + (η * P - w / 2) + δ) := by
      rcases le_or_gt q 0.35 with c | c
      · have dm : -(0.09 * (τ * b)) ≤ 1.125 * δ - 1.34 * q * max 0 δ := by
          rcases le_total δ 0 with h | h
          · rw [max_eq_left h]; linarith only [δl]
          · rw [max_eq_right h]
            have := mul_le_mul_of_nonneg_right (show 1.34 * q ≤ 1.125 by linarith only [c]) h
            linarith only [this, tb0]
        have n : 0 ≤ τ * F0 ^ 2 := mul_nonneg t0 (sq_nonneg _)
        have m := mul_le_mul_of_nonneg_left F2 t0
        have K0 : 0 ≤ 1.281 - 3.99 * b - 2.4 * E + 1.08 * τ * F0 ^ 2 := by linarith only [n, b2, E2]
        have eτ : τ = 1 - 12.5 * b := by rw [hτ]; ring
        have K1 : 1.281 - 3.99 * b - 2.4 * E + 1.08 * τ * F0 ^ 2
            ≤ 1.281 - 3.99 * b - 2.4 * E + 1.08 * 0.0256 * (1 - 12.5 * b) := by
          rw [← eτ]; linarith only [m]
        have mm := mul_le_mul c K1 K0 (by norm_num)
        linarith only [mm, dm, tb, S0, E0, b0, b2]
      · obtain ⟨S, P9, R⟩ := c5_gains (d := d) (y := y) (δ := δ) (τ := τ) A al au b0 b2 du
          (by rw [hy, f1']; ring) yl yu δu c.le qu
        rw [← hη] at S
        obtain ⟨I, hI⟩ : ∃ x : ℝ, x = if log 0.08 - 1 < log P ∧ log P < log 0.08 + 1 then 1 else 0 := ⟨_, rfl⟩
        have I0 : 0 ≤ I := by rw [hI]; split_ifs <;> norm_num
        have eI : δ = 0.08 * τ * I * (1 - u - b) := by
          rw [eδ, hI]; split_ifs <;> ring
        have gb : 0 ≤ I * (1 - u - b) := by
          rw [hI]; split_ifs with h
          · have e1 := Real.exp_one_lt_d9
            have Pu : P < 0.218 := by
              have := exp_lt_exp.2 h.2
              rw [exp_log P0, exp_add, exp_log (by norm_num)] at this
              linarith only [this, e1]
            have : b ≤ 1 - u := by linarith only [R, P9, Pu, b2]
            linarith only [this]
          · rw [zero_mul]
        have δ0 : 0 ≤ δ := by
          rw [eI, show 0.08 * τ * I * (1 - u - b) = 0.08 * τ * (I * (1 - u - b)) by ring]
          exact mul_nonneg (mul_nonneg (by norm_num) t0) gb
        have E00 := c5_E0 A al au b0 b2 c.le qu q41 q39 q35 P9 hF0
          (fun h1 h2 => by rw [hI, if_pos ⟨h1, h2⟩]) I0
        have E8 : 0 < 1.125 * (0.33 + 0.3368 * w) - 0.9618 * q - 0.00352 := by
          rcases le_or_gt w 0.14 with cw | cw
          · linarith only [q41, cw, w0]
          · linarith only [qu, cw]
        have comb : 0 < 1.125 * (0.41 - b + (0.5 - 2.04 * b) * w) + 0.044 * τ * I * (1 - u)
            - q * (1.281 - 3.99 * b + 1.08 * τ * F0 ^ 2) - 0.044 * b := by
          have eb : b = 0.08 * (1 - τ) := by rw [hτ]; ring
          have h1 : 0 < 0.46125 + 0.5625 * w - 1.281 * q + 0.044 * I * (1 - u) - 1.08 * q * F0 ^ 2 := by
            linarith only [E00]
          have e : 1.125 * (0.41 - b + (0.5 - 2.04 * b) * w) + 0.044 * τ * I * (1 - u)
              - q * (1.281 - 3.99 * b + 1.08 * τ * F0 ^ 2) - 0.044 * b
              = τ * (0.46125 + 0.5625 * w - 1.281 * q + 0.044 * I * (1 - u) - 1.08 * q * F0 ^ 2)
                + (1 - τ) * (1.125 * (0.33 + 0.3368 * w) - 0.9618 * q - 0.00352) := by
            rw [eb]; ring
          rw [e]
          rcases le_or_gt τ (1 / 2) with h | h
          · exact add_pos_of_nonneg_of_pos (mul_nonneg t0 h1.le) (mul_pos (by linarith only [h]) E8)
          · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [h]) h1)
              (mul_nonneg (by linarith only [t1]) E8.le)
        have gain : 0.044 * (τ * I * (1 - u - b)) ≤ (1.125 - 1.34 * q) * δ := by
          have k := mul_le_mul_of_nonneg_right (show 0.55 ≤ 1.125 - 1.34 * q by linarith only [qu]) δ0
          have e : τ * I * (1 - u - b) = 12.5 * δ := by rw [eI]; ring
          rw [e]; linarith only [k]
        have Ib : τ * I * b ≤ b := by
          have I1 : I ≤ 1 := by rw [hI]; split_ifs <;> norm_num
          have := mul_le_mul t1 I1 I0 zero_le_one
          have := mul_le_mul_of_nonneg_right this b0.le
          linarith only [this]
        have mE : 0 ≤ (2.4 * q - 0.5625) * E := mul_nonneg (by linarith only [c]) E0
        rw [max_eq_right δ0]
        have mS := mul_le_mul_of_nonneg_left S (show (0:ℝ) ≤ 1.125 by norm_num)
        linear_combination comb + mS + gain + 0.044 * Ib + mE
    linarith only [main, Z1, mq, mB, mA]

end
end Smol1
