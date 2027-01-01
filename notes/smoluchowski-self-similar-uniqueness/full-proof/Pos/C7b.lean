import Pos.C7a
/-! C7: the shifts, (F), the cost of the correction (2)(3), and the ranges `q ≤ q_c`, `q_c ≤ q ≤ .29`
(PAPER.md 4090-4148). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the shifts: `2δ ≤ .24 g`, `2δ ≥ -.0216` -/
lemma c7_dl {κ r u b δ : ℝ} (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 0.24) (u1 : u ≤ 1) (b0 : 0 ≤ b)
    (b2 : b ≤ 0.09) (hδ : δ = κ * r * (1 - u - b) / 2) : 2 * δ ≤ 0.24 * (1 - u) ∧ -0.0216 ≤ 2 * δ := by
  have m0 : 0 ≤ κ * r := mul_nonneg k0 r0
  have m1 : κ * r ≤ 0.24 := (mul_le_of_le_one_left r0 k1).trans r1
  have e : 2 * δ = κ * r * (1 - u) - κ * r * b := by rw [hδ]; ring
  have p1 := mul_le_mul_of_nonneg_right m1 (sub_nonneg.2 u1)
  have p2 := mul_le_mul m1 b2 b0 (by norm_num : (0:ℝ) ≤ 0.24)
  have p3 := mul_nonneg m0 b0
  have p4 := mul_nonneg m0 (sub_nonneg.2 u1)
  exact ⟨by linarith only [e, p1, p3], by linarith only [e, p2, p4]⟩

lemma c7_shifts {a b u w f δ γ y : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b) (b2 : b ≤ 0.09) (w0 : 0 < w)
    (wu : w ≤ u) (u1 : u < 1) (f0 : 0 < f) (f1 : f ≤ 1) (dl : 2 * δ ≤ 0.24 * (1 - u)) (du : -0.0216 ≤ 2 * δ)
    (hγ : γ = 0.5 + (1 - f) * ((1 - a) - w) / 2 - δ)
    (hy : y = -((a - b) - (1 - u) - f * w - (1 - f) * (1 - a) + 2 * δ) / 2) :
    (-0.045 ≤ γ ∧ γ ≤ 0.61) ∧ (-0.425 ≤ y ∧ y ≤ 0.25) ∧ -2 * y ≤ 0.85 := by
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have m1 : (1 - f) * (w - (1 - a)) ≤ 1 * 0.85 :=
    (mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0).trans
      (mul_le_mul_of_nonneg_right (by linarith only [f0]) (by norm_num))
  have m2 : (1 - f) * ((1 - a) - w) ≤ 1 * 0.18 :=
    (mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0).trans
      (mul_le_mul_of_nonneg_right (by linarith only [f0]) (by norm_num))
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have xn : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [au])
  have m3 : f * w + (1 - f) * (1 - a) ≤ u + 0.18 * (1 - u) + 0.18 * u := by
    have k1 := mul_le_mul_of_nonneg_left wu f0.le
    have k2 : (1 - f) * (1 - a) ≤ (1 - f) * 0.18 := mul_le_mul_of_nonneg_left (by linarith only [al]) x0
    have u0 : 0 < u := lt_of_lt_of_le w0 wu
    have k3 : f * u ≤ u := mul_le_of_le_one_left u0.le f1
    linarith only [k1, k2, k3, f0]
  have H85 : -2 * y ≤ 0.85 := by linarith only [hy, xn, fw0, dl, u1, au, b0]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, H85⟩
  · linarith only [hγ, m1, dl, wu, w0]
  · linarith only [hγ, m2, du]
  · linarith only [H85]
  · linarith only [hy, m3, du, al, b2]

/-- (F): `η > .84`, and `η ≥ 1 - 1.52 b` -/
lemma c7_eta {b y : ℝ} (b0 : 0 < b) (b2 : b ≤ 0.09) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (H : -2 * y ≤ 0.85) :
    0.84 ≤ etaB b y ∧ 1 - 1.52 * b ≤ etaB b y := by
  have pb := mul_nonneg b0.le (sub_nonneg.2 b2)
  have pb' := mul_nonneg pb b0.le
  have bb := pow_le_pow_left₀ b0.le b2 2
  have m := c80_eta (b := b) (y := y) (Hm := 0.85) (L := 1.6585) b0 (by linarith only [b2]) yl yu H (by norm_num)
    (by norm_num [max_def]) (by linarith only [bb, b2])
  have c : b ^ 3 ≤ 0.09 * b ^ 2 := by
    rw [pow_succ]; exact (mul_le_mul_of_nonneg_left b2 (sq_nonneg b)).trans_eq (mul_comm _ _)
  refine ⟨le_trans ?_ m, le_trans ?_ m⟩
  · linarith only [c, bb, b2, b0]
  · linarith only [c, bb, b2, b0, pb]

/-- `S ≥ 0` -/
lemma c7_S0 {a b P q u w M f η : ℝ} (A : Adm a b P q u w M) (a0 : 0 < a) (b0 : 0 < b)
    (fF : f ≤ 1.55 * q ^ (b / a)) (eta : 0.84 ≤ η) : 0 ≤ η * P - f * w / 2 := by
  have w0 := A.w0
  have q0 := A.Q0
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have s1 := mul_le_mul eta (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eta])
  have s2 := mul_le_mul_of_nonneg_right fF w0.le
  have p := mul_nonneg w0.le qb0.le
  linarith only [s1, s2, p]

/-- (2) -/
lemma c7_two {a b : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b) (b2 : b ≤ 0.09) :
    let J := (a - b) * (1 - a ^ 2) / a - (1 - (a - b))
    let kz := 1 - (a - b) + (a - b) * (1 - a ^ 2) / a
    (0.1275 - 1.327 * b + 0.40 * (0.85 - a) ≤ J ∧ 0 < J) ∧ 0 < kz ∧
    kz ^ 2 / (2 * J) ≤ 21 ∧ (1 - b / 0.09) * (kz ^ 2 / (2 * J)) ≤ 0.79 * (1 + 5 * (0.85 - a)) ^ 2 ∧
    1 - (1 / a - a) + (1.154 + 1.50 * (0.85 - a)) * (a - b - 0.5) + 2 * J
      ≤ 1.333 - 3.806 * b - 1.609 * (0.85 - a) := by
  intro J kz
  have a0 : 0 < a := by linarith only [al]
  obtain ⟨E, hE⟩ : ∃ x, x = 0.85 - a := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by linarith only [hE, au]
  have E3 : E ≤ 0.03 := by linarith only [hE, al]
  have ea : a = 0.85 - E := by linarith only [hE]
  rw [← hE]
  -- c = 1/a - a
  have c1 : 1.326 ≤ 1 + (1 / a - a) := by
    have : 0.326 + a ≤ 1 / a := by
      rw [le_div_iff₀ a0]
      have := mul_le_mul_of_nonneg_left au a0.le
      linarith only [this, au]
    linarith only [this]
  have c2 : 1 + (1 / a - a) ≤ 1.327 + 2.49 * E := by
    have : 1 / a ≤ 0.327 + 2.49 * E + a := by
      rw [div_le_iff₀ a0, ea]
      have p := mul_nonneg E0 (sub_nonneg.2 E3)
      linarith only [p, E0]
    linarith only [this]
  have eJ : J = a * (1 - a) - (1 + (1 / a - a)) * b := by
    simp only [J]; field_simp; ring
  have ekz : kz = 1 - (1 - (1 / a - a)) * (a - b) := by
    simp only [kz]; field_simp; ring
  have an : a * (1 - a) = 0.1275 + 0.70 * E - E ^ 2 := by rw [ea]; ring
  have E2 : E ^ 2 ≤ 0.03 * E := by rw [sq]; exact mul_le_mul_of_nonneg_right E3 E0
  have Jlo : 0.1275 - 1.327 * b + 0.40 * E ≤ J := by
    have p1 := mul_le_mul_of_nonneg_right c2 b0.le
    have p2 := mul_le_mul_of_nonneg_left b2 E0
    linarith only [eJ, an, p1, p2, E2, E0]
  have J2 : 2 * J ≤ 0.255 + 1.40 * E - 2.652 * b := by
    have p1 := mul_le_mul_of_nonneg_right c1 b0.le
    linarith only [eJ, an, p1, sq_nonneg E]
  have J0 : 0 < J := by linarith only [Jlo, b2, E0]
  have tu : 1 - (1 / a - a) ≤ 0.674 - 2.38 * E := by rw [hE]; exact (c67_a al au).2.1
  have kzu : kz ≤ 0.4275 + 0.674 * b + 2.70 * E := by
    have h : a * (1 - (1 - (1 / a - a)) * (a - b)) = a - (a - 1 + a ^ 2) * (a - b) := by field_simp; ring
    have : a * kz ≤ a * (0.4275 + 0.674 * b + 2.70 * E) := by
      rw [ekz, h, ea]
      have p1 := mul_nonneg E0 (sub_nonneg.2 E3)
      have p2 := mul_nonneg b0.le (sub_nonneg.2 E3)
      have p3 := mul_nonneg p1 E0
      have p4 := mul_nonneg b0.le E0
      have p5 := mul_nonneg p4 E0
      have p6 := mul_nonneg (sq_nonneg E) (show 0 ≤ 0.85 - E by linarith only [E3])
      have p7 := mul_nonneg p4 (show 0 ≤ 2.026 - E by linarith only [E3])
      linarith only [p6, p7, p4, b0]
    exact le_of_mul_le_mul_left this a0
  have kz0 : 0 < kz := by
    have k0 : 0 < 1 - (a - b) := by linarith only [au, b0]
    have z0 : 0 ≤ (a - b) * (1 - a ^ 2) / a := by
      refine div_nonneg (mul_nonneg (by linarith only [al, b2]) ?_) a0.le
      have := mul_le_mul au au a0.le (by norm_num : (0:ℝ) ≤ 0.85)
      linarith only [this, sq a]
    simp only [kz]; linarith only [k0, z0]
  have kz57 : kz ≤ 0.57 := by linarith only [kzu, b2, E3]
  have kzs : kz ^ 2 ≤ 0.57 ^ 2 := pow_le_pow_left₀ kz0.le kz57 2
  refine ⟨⟨Jlo, J0⟩, kz0, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith only [J0])]
    linarith only [kzs, Jlo, b2, E0]
  · rw [mul_div_assoc', div_le_iff₀ (by linarith only [J0])]
    obtain ⟨j, hj⟩ : ∃ x, x = 0.1275 - 1.327 * b := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ x, x = 1 - b / 0.09 := ⟨_, rfl⟩
    rw [← hl]
    have j0 : 0.00807 ≤ j := by linarith only [hj, b2]
    have ju : j ≤ 0.1275 := by linarith only [hj, b0]
    have l0 : 0 ≤ l := by
      have : b / 0.09 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
      linarith only [hl, this]
    have main : l * (0.4275 + 0.674 * b) ^ 2 ≤ 1.58 * j := by
      have el : l = 1 - b * (100 / 9) := by rw [hl]; ring
      have p := mul_nonneg b0.le (sub_nonneg.2 b2)
      have p' := mul_nonneg p b0.le
      have q : 0 ≤ 0.0186 - 0.643 * b + 5.94 * b ^ 2 := by nlinarith only [sq_nonneg (b - 0.054)]
      rw [el, hj]
      linarith only [q, p, p', b0, pow_nonneg b0.le 3]
    have s1 : kz ≤ (0.4275 + 0.674 * b) * (1 + 6.32 * E) := by
      have p1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.674 * 6.32) b0.le) E0
      linarith only [kzu, p1, E0]
    have s2 : kz ^ 2 ≤ (0.4275 + 0.674 * b) ^ 2 * (1 + 6.32 * E) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ kz0.le s1 2
    have s3 : (1 + 6.32 * E) ^ 2 ≤ (1 + 3.13 * E) * (1 + 5 * E) ^ 2 := by
      have p := mul_nonneg E0 (sub_nonneg.2 E3)
      have c := pow_nonneg E0 3
      nlinarith only [p, c, E0, sq_nonneg E]
    have s4 : j * (1 + 3.13 * E) ≤ J := by
      have p := mul_le_mul_of_nonneg_right ju E0
      linarith only [Jlo, hj, p, E0]
    have t1 : l * kz ^ 2 ≤ l * (0.4275 + 0.674 * b) ^ 2 * (1 + 6.32 * E) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s2 l0
    have t2 : l * (0.4275 + 0.674 * b) ^ 2 * (1 + 6.32 * E) ^ 2
        ≤ 1.58 * j * ((1 + 3.13 * E) * (1 + 5 * E) ^ 2) :=
      mul_le_mul main s3 (sq_nonneg _) (by linarith only [j0])
    have t3 := mul_le_mul_of_nonneg_right s4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.58) (sq_nonneg (1 + 5 * E)))
    linarith only [t1, t2, t3]
  · have D0 : 0 ≤ a - b - 0.5 := by linarith only [al, b2]
    have e : a - b - 0.5 = 0.35 - E - b := by rw [ea]; ring
    rw [e]
    have p1 := mul_nonneg E0 b0.le
    linarith only [tu, J2, p1, sq_nonneg E]

/-- `2 cosh v - 2 ≤ 1.020 v²` for `|v| ≤ .48` -/
lemma c7_cosh {x : ℝ} (h : |x| ≤ 0.48) : exp x + exp (-x) - 2 ≤ 1.020 * x ^ 2 ∧ 0 ≤ exp x + exp (-x) - 2 := by
  have h1 : |x| ≤ 1 := h.trans (by norm_num)
  have a := (abs_le.1 (exp_bound h1 (n := 6) (by norm_num))).2
  have b := (abs_le.1 (exp_bound (x := -x) (by rwa [abs_neg]) (n := 6) (by norm_num))).2
  rw [abs_neg] at b
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b
  have x2 : x ^ 2 ≤ 0.2304 := by
    have := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at this
    exact this.trans (by norm_num)
  have x6 : |x| ^ 6 = x ^ 2 * x ^ 2 * x ^ 2 := by
    rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs]; ring
  have k := mul_le_mul_of_nonneg_left x2 (sq_nonneg x)
  have k' := mul_le_mul k x2 (sq_nonneg x) (mul_nonneg (sq_nonneg x) (by norm_num))
  constructor
  · have n : (-x) ^ 2 = x ^ 2 := by ring
    have m : (-x) ^ 3 = -x ^ 3 := by ring
    have n4 : (-x) ^ 4 = x ^ 4 := by ring
    have n5 : (-x) ^ 5 = -x ^ 5 := by ring
    have e4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    linarith only [a, b, x6, k, k', sq_nonneg x, n, m, n4, n5, e4]
  · have e : exp x + exp (-x) - 2 = (exp (x / 2) - exp (-(x / 2))) ^ 2 := by
      have s : ∀ z : ℝ, exp z ^ 2 = exp (2 * z) := fun z => by rw [sq, ← exp_add, two_mul]
      have c : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      rw [sub_sq, s, s, mul_assoc, c, show 2 * (x / 2) = x by ring, show 2 * -(x / 2) = -x by ring]; ring
    rw [e]; exact sq_nonneg _

/-- (3): `C₂ (2 cosh B - 2) ≤ .81 λ L²` with `B = λ L/(1+5E)` -/
lemma c7_three {C2 l L E B : ℝ} (C20 : 0 ≤ C2) (l0 : 0 ≤ l) (l1 : l ≤ 1) (E0 : 0 ≤ E) (L1 : |L| ≤ 0.48)
    (hB : B = l / (1 + 5 * E) * L) (h : l * C2 ≤ 0.79 * (1 + 5 * E) ^ 2) :
    |B| ≤ 0.48 ∧ C2 * (exp B + exp (-B) - 2) ≤ 0.81 * l * L ^ 2 := by
  have d0 : 0 < 1 + 5 * E := by linarith only [E0]
  have k0 : 0 ≤ l / (1 + 5 * E) := div_nonneg l0 d0.le
  have k1 : l / (1 + 5 * E) ≤ 1 := by rw [div_le_one d0]; linarith only [l1, E0]
  have B1 : |B| ≤ 0.48 := by
    rw [hB, abs_mul, abs_of_nonneg k0]
    exact (mul_le_of_le_one_left (abs_nonneg _) k1).trans L1
  refine ⟨B1, ?_⟩
  have c := mul_le_mul_of_nonneg_left (c7_cosh B1).1 C20
  have e : C2 * B ^ 2 = (l * C2 / (1 + 5 * E) ^ 2) * (l * L ^ 2) := by
    rw [hB]; field_simp
  have f : l * C2 / (1 + 5 * E) ^ 2 ≤ 0.79 := by
    rw [div_le_iff₀ (pow_pos d0 2)]; exact h
  have lL : 0 ≤ l * L ^ 2 := mul_nonneg l0 (sq_nonneg _)
  have g := mul_le_mul_of_nonneg_right f lL
  linarith only [c, e, g, lL]

/-- `J_i(a) ≤ J_1(a) ≤ .254` -/
lemma c7_Jc {a : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) : ∀ n : ℕ, Jc a (n + 1) ≤ 0.254 := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have step : ∀ n : ℕ, Jc a (n + 2) ≤ Jc a (n + 1) := by
    intro n
    have h1 := Jc_succ a a0.ne' n
    have h2 := Jc_succ a a0.ne' (n + 1)
    rw [show n + 1 + 1 = n + 2 from rfl] at h2
    rw [h1, h2, Finset.prod_range_succ]
    obtain ⟨Pr, hPr⟩ : ∃ x, x = ∏ j ∈ Finset.range n, (1 + a / ((j:ℝ) + 1)) := ⟨_, rfl⟩
    rw [← hPr]
    have Pr0 : 0 ≤ Pr := by
      rw [hPr]
      refine Finset.prod_nonneg fun j _ => ?_
      have : 0 ≤ a / ((j:ℝ) + 1) := div_nonneg a0.le (by positivity)
      linarith only [this]
    have n0 : (0:ℝ) ≤ n := n.cast_nonneg
    push_cast
    rw [show (n:ℝ) + 1 + 2 = n + 3 by ring, show (n:ℝ) + 1 + 1 = n + 2 by ring]
    have key : (1 + a / ((n:ℝ) + 3)) * (1 + a / (n + 1)) / (n + 2) ≤ (1 + a / (n + 2)) / (n + 1) := by
      have e1 : (1 + a / (n + 1)) / ((n:ℝ) + 2) ≤ 1 / (n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul,
          div_mul_cancel₀ _ (by positivity : (n:ℝ) + 1 ≠ 0)]
        linarith only [a1]
      have e2 : 1 + a / ((n:ℝ) + 3) ≤ 1 + a / (n + 2) := by
        have := div_le_div_of_nonneg_left a0.le (show (0:ℝ) < n + 2 by positivity) (show (n:ℝ) + 2 ≤ n + 3 by linarith)
        linarith only [this]
      have e0 : 0 ≤ (1 + a / (n + 1)) / ((n:ℝ) + 2) := by
        have : 0 ≤ a / ((n:ℝ) + 1) := div_nonneg a0.le (by positivity)
        exact div_nonneg (by linarith only [this]) (by positivity)
      have e3 : 0 ≤ 1 + a / ((n:ℝ) + 2) := by
        have : 0 ≤ a / ((n:ℝ) + 2) := div_nonneg a0.le (by positivity)
        linarith only [this]
      have := mul_le_mul e2 e1 e0 e3
      rw [mul_one_div] at this
      rwa [mul_div_assoc]
    have m := mul_le_mul_of_nonneg_left key (mul_nonneg (show 0 ≤ 1 - a by linarith only [a1]) Pr0)
    refine le_trans (le_of_eq ?_) (m.trans (le_of_eq ?_))
    · ring
    · ring
  intro n
  induction n with
  | zero =>
    rw [Jc_succ a a0.ne' 0]
    norm_num
    have := mul_le_mul_of_nonneg_left al a0.le
    nlinarith only [al, au, this]
  | succ n ih => exact (step n).trans ih

lemma c7_Hs_sum {a y : ℝ} (a0 : 0 < a) (a1 : a < 1) (y0 : -0.5 ≤ y) :
    HasSum (fun i : ℕ => Jc a (i + 1) / (i + 1 + y)) (Hs a y / a) := by
  have s := (Hs_summable a0 a1 (y := y) y0).hasSum.div_const a
  have e : (fun i : ℕ => hc a (i + 1) / (i + 1 + y) / a) = fun i : ℕ => Jc a (i + 1) / (i + 1 + y) := by
    funext i; unfold Jc; push_cast; ring
  rw [e] at s
  exact s

/-- `H_a(γ) - H_a(.50) ≤ .27 δ` for `γ = .50 - δ ≥ .38` -/
lemma c7_Hder {a δ : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (d0 : 0 ≤ δ) (d1 : δ ≤ 0.12) :
    Hs a (0.5 - δ) / a ≤ Hs a 0.5 / a + 0.27 * δ := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have s1 := c7_Hs_sum a0 a1 (y := 0.5 - δ) (by linarith only [d1])
  have s2 := c7_Hs_sum a0 a1 (y := 0.5) (by norm_num)
  have d := s1.sub s2
  -- the telescoping majorant
  have tel : HasSum (fun i : ℕ => 1 / ((i:ℝ) + 1.88) - 1 / ((i:ℝ) + 2.88)) (1 / 1.88) := by
    have h : ∀ i : ℕ, 0 ≤ 1 / ((i:ℝ) + 1.88) - 1 / ((i:ℝ) + 2.88) := fun i => by
      have := one_div_le_one_div_of_le (show (0:ℝ) < i + 1.88 by positivity)
        (show (i:ℝ) + 1.88 ≤ i + 2.88 by linarith)
      linarith only [this]
    rw [hasSum_iff_tendsto_nat_of_nonneg h]
    have e : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1.88) - 1 / ((i:ℝ) + 2.88))
        = 1 / 1.88 - 1 / ((n:ℝ) + 1.88) := by
      intro n
      have := Finset.sum_range_sub' (fun i : ℕ => 1 / ((i:ℝ) + 1.88)) n
      simp only [Nat.cast_zero, zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    simp only [e]
    have t : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1.88)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have := (tendsto_const_nhds (x := (1:ℝ) / 1.88)).sub t
    rwa [sub_zero] at this
  -- the majorant of the differences
  have maj : HasSum (fun i : ℕ => 0.254 * δ * (if i = 0 then 1 / 1.38 ^ 2 else
      1 / (((i - 1 : ℕ) : ℝ) + 1.88) - 1 / (((i - 1 : ℕ) : ℝ) + 2.88))) (0.254 * δ * (1 / 1.38 ^ 2 + 1 / 1.88)) := by
    refine HasSum.mul_left _ ?_
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, if_true, add_sub_cancel_left]
    refine tel.congr_fun fun i => ?_
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have le := hasSum_le (fun i => ?_) d maj
  · have n : 0.254 * (1 / 1.38 ^ 2 + 1 / 1.88) ≤ (0.27:ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left n d0
    linarith only [le, this]
  have J := c7_Jc al au i
  have J0 : 0 ≤ Jc a (i + 1) := by
    unfold Jc; exact div_nonneg (hc_pos a0 a1 _).le a0.le
  have i0 : (0:ℝ) ≤ i := i.cast_nonneg
  have p1 : 0 < (i:ℝ) + 1 + (0.5 - δ) := by linarith only [i0, d1]
  have p2 : 0 < (i:ℝ) + 1 + 0.5 := by linarith only [i0]
  have p3 : 0 < (i:ℝ) + 1.38 := by linarith only [i0]
  have e : Jc a (i + 1) / (i + 1 + (0.5 - δ)) - Jc a (i + 1) / (i + 1 + 0.5)
      = Jc a (i + 1) * δ * (1 / ((i + 1 + (0.5 - δ)) * (i + 1 + 0.5))) := by
    have n1 := p1.ne'
    have n2 := p2.ne'
    field_simp
    ring
  have f : 1 / (((i:ℝ) + 1 + (0.5 - δ)) * (i + 1 + 0.5)) ≤ 1 / ((i:ℝ) + 1.38) ^ 2 := by
    refine one_div_le_one_div_of_le (pow_pos p3 2) ?_
    rw [sq]
    exact mul_le_mul (by linarith only [d1]) (by linarith only []) p3.le p1.le
  have g : 1 / ((i:ℝ) + 1.38) ^ 2 ≤ (if i = 0 then 1 / 1.38 ^ 2 else
      1 / (((i - 1 : ℕ) : ℝ) + 1.88) - 1 / (((i - 1 : ℕ) : ℝ) + 2.88)) := by
    split_ifs with h
    · subst h; norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      push_cast
      have m0 : (0:ℝ) ≤ m := m.cast_nonneg
      have n1 : (0:ℝ) < m + 1.88 := by linarith only [m0]
      have n2 : (0:ℝ) < m + 2.88 := by linarith only [m0]
      have e' : 1 / ((m:ℝ) + 1.88) - 1 / (m + 2.88) = 1 / ((m + 1.88) * (m + 2.88)) := by
        have := n1.ne'
        have := n2.ne'
        field_simp
        ring
      rw [e']
      refine one_div_le_one_div_of_le (mul_pos n1 n2) ?_
      nlinarith only [m0]
  rw [e]
  have h := mul_le_mul (mul_le_mul_of_nonneg_right J d0) (f.trans g)
    (one_div_nonneg.2 (mul_pos p1 p2).le) (mul_nonneg (by norm_num) d0)
  exact h

/-- `(d-γ) H_a(γ) ≤ D(1.154+1.50E) + (1.29+1.50E) δ₊` where `γ = .50 - δ`, `D = d - .50` -/
lemma c7_Hd {a d δ : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (dl : 0.73 ≤ d) (du : d ≤ 0.85) (δl : -0.0108 ≤ δ)
    (δu : δ ≤ 0.12) (dd : d - 0.5 + δ ≤ 0.47) :
    (d - (0.5 - δ)) * (Hs a (0.5 - δ) / a)
      ≤ (d - 0.5) * (1.154 + 1.50 * (0.85 - a)) + (1.29 + 1.50 * (0.85 - a)) * max δ 0 := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have H50 := (c67_a al au).2.2.2
  rw [show (0.50:ℝ) = 0.5 by norm_num] at H50
  have E0 : 0 ≤ 0.85 - a := by linarith only [au]
  have e : d - (0.5 - δ) = (d - 0.5) + δ := by ring
  have D0 : 0 ≤ d - 0.5 + δ := by linarith only [dl, δl]
  rw [e]
  rcases le_total δ 0 with h | h
  · have H : Hs a (0.5 - δ) / a ≤ 1.154 + 1.50 * (0.85 - a) :=
      (div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0.5) (by norm_num) (by linarith only [h])) a0.le).trans H50
    rw [max_eq_right h, mul_zero, add_zero]
    exact mul_le_mul (by linarith only [h]) H (c80_Ha_nn a0 a1 (by linarith only [δu])) (by linarith only [dl])
  · have H := c7_Hder al au h δu
    have H' : Hs a (0.5 - δ) / a ≤ 1.154 + 1.50 * (0.85 - a) + 0.27 * δ := by linarith only [H, H50]
    rw [max_eq_left h]
    refine (mul_le_mul_of_nonneg_left H' D0).trans ?_
    have p := mul_le_mul_of_nonneg_left dd h
    have q := mul_nonneg h E0
    linarith only [p, q, h]

/-- the range `q ≤ q_c` (PAPER.md 4126-4131) -/
lemma c7_low {q d t γ H J C2 Z A N X : ℝ} (q0 : 0 < q) (qc : q ≤ 0.019) (a1 : 1.096 ≤ A)
    (hX : d - 0.5 - 0.0108 ≤ X) (D0 : 0.23 ≤ d - 0.5) (du : d ≤ 0.85) (tu : t ≤ 0.674) (gl : -0.045 ≤ γ)
    (H0 : 0 ≤ H) (Hu : H ≤ 1.38) (Ju : 2 * J ≤ 0.30) (C : C2 * Z ≤ 0.056)
    (hN : N = A * X - q * (t + (d - γ) * H)) : 2 * q * J + C2 * Z < N := by
  have p1 := mul_le_mul a1 (show 0.2192 ≤ X by linarith only [hX, D0]) (by norm_num) (by linarith only [a1])
  have p2 : (d - γ) * H ≤ 0.90 * 1.38 := mul_le_mul (by linarith only [du, gl]) Hu H0 (by norm_num)
  have p3 := mul_le_mul_of_nonneg_left (show t + (d - γ) * H + 2 * J ≤ 2.216 by linarith only [tu, p2, Ju]) q0.le
  linarith only [p1, p3, hN, C, qc]

/-- the range `q_c ≤ q ≤ .29` (PAPER.md 4133-4147) -/
lemma c7_mid {b E q d t δ HH J L l A S : ℝ} (q0 : 0 < q) (qu : q ≤ 0.29) (b0 : 0 < b) (b2 : b ≤ 0.09)
    (E0 : 0 ≤ E) (E3 : E ≤ 0.03) (hl : l = 1 - b / 0.09) (A1 : 1.096 ≤ A) (S0 : 0 ≤ S)
    (hX : d - 0.5 + (0.15 + E) / 2 = 0.425 - b - E / 2) (δl : -0.0108 ≤ δ) (hA : q * (1.29 + 1.50 * E) ≤ A)
    (H : HH ≤ (d - 0.5) * (1.154 + 1.50 * E) + (1.29 + 1.50 * E) * max δ 0)
    (two : t + (1.154 + 1.50 * E) * (d - 0.5) + 2 * J ≤ 1.333 - 3.806 * b - 1.609 * E) (L1 : |L| ≤ 0.48) :
    2 * q * J + 0.81 * q * l * L ^ 2 < A * (d - 0.5 + (0.15 + E) / 2 + S + δ) - q * (t + HH) := by
  have l0 : 0 ≤ l := by
    have : b / 0.09 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
    linarith only [hl, this]
  have L2 : L ^ 2 ≤ 0.48 ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg L) L1 2
    rwa [sq_abs] at this
  have c := mul_le_mul_of_nonneg_left L2 (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 0.81 by norm_num) q0.le) l0)
  have key : 1.096 * (0.425 - b - E / 2 - 0.0108) + q * (1.29 + 1.50 * E) * max δ 0
      ≤ A * (d - 0.5 + (0.15 + E) / 2 + S + δ) := by
    rw [hX]
    have X0 : 0 ≤ 0.425 - b - E / 2 - 0.0108 := by linarith only [b2, E3]
    rcases le_total δ 0 with h | h
    · rw [max_eq_right h, mul_zero, add_zero]
      exact mul_le_mul A1 (by linarith only [S0, δl]) X0 (by linarith only [A1])
    · rw [max_eq_left h]
      have p1 := mul_le_mul A1 (show 0.425 - b - E / 2 - 0.0108 ≤ 0.425 - b - E / 2 + S by linarith only [S0]) X0
        (by linarith only [A1])
      have p2 := mul_le_mul_of_nonneg_right hA h
      linarith only [p1, p2]
  have strict : 0.29 * (1.333 - 3.806 * b - 1.609 * E + 0.81 * l * 0.48 ^ 2)
      < 1.096 * (0.425 - b - E / 2 - 0.0108) := by
    have el : l = 1 - b * (100 / 9) := by rw [hl]; ring
    rw [el]; linarith only [b0, b2, E0, E3]
  have br : 0 ≤ 1.333 - 3.806 * b - 1.609 * E + 0.81 * l * 0.48 ^ 2 := by
    linarith only [b2, E3, mul_nonneg (show (0:ℝ) ≤ 0.81 * 0.48 ^ 2 by norm_num) l0]
  have m1 := mul_le_mul_of_nonneg_right qu br
  have m2 := mul_le_mul_of_nonneg_left two q0.le
  have m3 := mul_le_mul_of_nonneg_left H q0.le
  linarith only [key, strict, m1, m2, m3, c]

end
end Smol1
