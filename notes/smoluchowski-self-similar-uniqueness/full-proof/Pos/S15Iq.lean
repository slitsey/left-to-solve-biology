import Pos.S15Ip
/-! S15 profile estimates, part q: contact facts and the price inequality on a visit. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `w < n` below the contact height once `q ≥ b` -/
lemma si_wn {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (b13 : b ≤ 0.13) (t : ℝ)
    (hP : Pp a b (dens φ) t ≤ 0.72 * (1 - a)) (hq : b ≤ Qp a b (dens φ) t) : sl b (dens φ) t < 1 - a := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have a85 : 0.85 ≤ a := by linarith
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have np : 0 < 1 - a := by linarith
  have h1 : sl a (dens φ) t / Qp a b (dens φ) t ≤ b⁻¹ := by
    rw [div_le_iff₀ H.Q0, inv_mul_eq_div, le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_right H.u1.le hb.le
    linarith
  have l13 : log (0.13:ℝ)⁻¹ ≤ 2.0403 := by
    have e : log (0.13:ℝ)⁻¹ = 3 * log 2 - log (104 / 100) := by
      rw [show (0.13:ℝ)⁻¹ = 100 / 13 by norm_num,
        show (100 / 13 : ℝ) = 2 ^ 3 / (104 / 100) by norm_num, log_div (by norm_num) (by norm_num), log_pow]
      norm_num
    have : 0.0392 ≤ log (104 / 100 : ℝ) := si_llb (by norm_num) (by norm_num)
    have := log_two_lt_d9
    linarith
  have l13' : 2 ≤ log (0.13:ℝ)⁻¹ := by
    have e : log (0.13:ℝ)⁻¹ = 3 * log 2 - log (104 / 100) := by
      rw [show (0.13:ℝ)⁻¹ = 100 / 13 by norm_num,
        show (100 / 13 : ℝ) = 2 ^ 3 / (104 / 100) by norm_num, log_div (by norm_num) (by norm_num), log_pow]
      norm_num
    have : log (104 / 100 : ℝ) ≤ 0.0393 := si_lub (by norm_num) (by norm_num)
    have := log_two_gt_d9
    linarith
  have bl : b * log b⁻¹ ≤ 0.26524 := by
    have e : log b⁻¹ = log (0.13:ℝ)⁻¹ + log (0.13 / b) := by
      rw [← log_mul (by norm_num) (ne_of_gt (div_pos (by norm_num) hb))]; congr 1; field_simp; try ring
    have h2 := log_le_sub_one_of_pos (show 0 < 0.13 / b from div_pos (by norm_num) hb)
    have h3 := mul_le_mul_of_nonneg_left h2 hb.le
    have := hb.ne'
    have e2 : b * (0.13 / b - 1) = 0.13 - b := by field_simp; try ring
    rw [e, mul_add]
    have h4 := mul_le_mul_of_nonneg_right b13 (show 0 ≤ log (0.13:ℝ)⁻¹ - 1 by linarith)
    linarith
  have h5 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ 1.38 := by
    refine (rpow_le_rpow (div_nonneg u0 H.Q0.le) h1 (div_nonneg hb.le a0.le)).trans ?_
    rw [rpow_def_of_pos (inv_pos.2 hb)]
    have k : log b⁻¹ * (b / a) ≤ 0.3121 := by
      rw [← mul_div_assoc, div_le_iff₀ a0, mul_comm]
      linarith
    refine (exp_le_exp.2 k).trans (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num)))
  have h6 := H.wP.trans (mul_le_mul hP h5 (rpow_nonneg (div_nonneg u0 H.Q0.le) _) (by linarith))
  linarith

/-- `q` increases on the visit once `q ≥ q₁ = b/(a+b)` -/
lemma si_qmono {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (b13 : b ≤ 0.13) {r s : ℝ} (rs : r ≤ s)
    (hP : ∀ x ∈ Icc r s, Pp a b (dens φ) x ≤ 0.72 * (1 - a)) (hq : b / (a + b) ≤ Qp a b (dens φ) r) :
    Qp a b (dens φ) r ≤ Qp a b (dens φ) s ∧ ∀ x ∈ Icc r s, b ≤ Qp a b (dens φ) x := by
  have ab : 0 < a + b := by linarith [hb.trans hab]
  have bq : b < b / (a + b) := by rw [lt_div_iff₀ ab]; have := mul_lt_mul_of_pos_left hs hb; linarith
  have dq : ∀ x, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) x * (1 - a - sl b (dens φ) x)) x :=
    fun x => (PQ_deriv hb hab hs p x).2.1
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x => (dq x).continuousAt
  have mono : ∀ σ ∈ Icc r s, (∀ x ∈ Icc r σ, b ≤ Qp a b (dens φ) x) → MonotoneOn (Qp a b (dens φ)) (Icc r σ) := by
    intro σ hσ h
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cq.continuousOn
      (fun x _ => (dq x).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have w := si_wn hb hab hs p n0 n1 b13 x (hP x ⟨hx'.1, hx'.2.trans hσ.2⟩) (h x hx')
    exact mul_nonneg (adm hb hab hs p x).Q0.le (by linarith)
  have all : ∀ x ∈ Icc r s, b ≤ Qp a b (dens φ) x := by
    intro x hx
    by_contra c
    push Not at c
    set m := max b (Qp a b (dens φ) x) with hm
    have mb : m < b / (a + b) := max_lt bq (c.trans bq)
    obtain ⟨σ, hσ, e, k⟩ := ps_first (f := fun y => - Qp a b (dens φ) y) cq.neg (x := r) (y := x) (M := -m) hx.1
      (by linarith) (neg_le_neg (le_max_right _ _))
    have σs : σ ∈ Icc r s := ⟨hσ.1, hσ.2.trans hx.2⟩
    have qm : ∀ y ∈ Icc r σ, b ≤ Qp a b (dens φ) y := fun y hy =>
      le_trans (le_max_left _ _) (neg_le_neg_iff.1 (k y hy))
    have := mono σ σs qm (left_mem_Icc.2 hσ.1) (right_mem_Icc.2 hσ.1) hσ.1
    have eσ : Qp a b (dens φ) σ = m := neg_inj.1 e
    linarith
  exact ⟨mono s (right_mem_Icc.2 rs) all (left_mem_Icc.2 rs) (right_mem_Icc.2 rs) rs, all⟩

/-- the gap of `u` from one when `q(1-w)` is small at the contact -/
lemma si_gs {n b q u w : ℝ} (np : 0 < n) (n1 : n ≤ 0.15) (b0 : 0 ≤ b) (b13 : b ≤ 0.13) (q0 : 0 < q) (q116 : q ≤ 0.0116)
    (u1 : u < 1) (w1 : w < 1) (hF : q * (1 - w) ≤ 0.009)
    (h : (1 - u) / (2 - u - w) ≤ q * ((1 - w) / (2 - u - w) / (0.72 * n)) ^ (n / (1 - b))) :
    1 - u ≤ 0.016 := by
  have l0 : 0 < 1 - w := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (1 - u) / (1 - w) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; exact div_pos (by linarith) l0
  have eR : R * (1 - w) = 1 - u := by rw [hR]; exact div_mul_cancel₀ _ l0.ne'
  have Rq : R * (0.61 - q) ≤ q := by
    by_contra c
    push Not at c
    have base : q * (1 + R) / R < 0.61 := by rw [div_lt_iff₀ R0]; linear_combination c
    have P0 : 0 < 0.72 * n := by linarith
    have R1' : 0 < 1 + R := by linarith
    have I : R * (0.72 * n) ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R) := by
      have d : 0 < 2 - u - w := by linarith
      have e1 : (1 - u) / (2 - u - w) = R / (1 + R) := by
        rw [div_eq_div_iff d.ne' R1'.ne']; linear_combination (-1 : ℝ) * eR
      have e2 : (1 - w) / (2 - u - w) / (0.72 * n) = ((0.72 * n) * (1 + R))⁻¹ := by
        have : (1 - w) / (2 - u - w) = (1 + R)⁻¹ := by
          rw [inv_eq_one_div, div_eq_div_iff d.ne' R1'.ne']; linear_combination eR
        rw [this, mul_inv]; ring
      rw [e1, e2, inv_rpow (mul_nonneg P0.le R1'.le), mul_rpow P0.le R1'.le, div_le_iff₀ R1'] at h
      have k : 0 < (0.72 * n) ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) :=
        mul_pos (rpow_pos_of_pos P0 _) (rpow_pos_of_pos R1' _)
      have h2 := mul_le_mul_of_nonneg_right h k.le
      have e3 : q * ((0.72 * n) ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)))⁻¹ * (1 + R)
          * ((0.72 * n) ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b))) = q * (1 + R) := by
        rw [mul_assoc (q * _), mul_comm (1 + R), ← mul_assoc, inv_mul_cancel_right₀ k.ne']
      rw [e3] at h2
      linear_combination h2
    have PN := si_Pn (n := n) (P := 0.72 * n) np n1 b0 b13 P0 q0 R0 I base.le
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = q * (1 + R) / R := ⟨_, rfl⟩
    have X0 : 0 < X := by rw [hX]; exact div_pos (mul_pos q0 R1') R0
    have Xu : X ≤ 0.61 := by rw [hX]; exact base.le
    have e : (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) * (1 + R) = X ^ (5.8:ℝ) := by
      have eX : X = (1 + R) * (q / R) := by rw [hX]; ring
      have e1 : (1 + R) ^ (4.8:ℝ) * (1 + R) = (1 + R) ^ (5.8:ℝ) := by
        conv_lhs => rw [show (1 + R) ^ (4.8:ℝ) * (1 + R) = (1 + R) ^ (4.8:ℝ) * (1 + R) ^ (1:ℝ) by rw [rpow_one]]
        rw [← rpow_add R1']; norm_num
      rw [eX, mul_rpow R1'.le (div_nonneg q0.le R0.le), ← e1]; ring
    have X5 : X ^ (5.8:ℝ) ≤ 0.085 := by
      refine (rpow_le_rpow_of_exponent_ge X0 (by linarith) (show ((5:ℕ):ℝ) ≤ 5.8 by norm_num)).trans ?_
      rw [rpow_natCast]
      exact (pow_le_pow_left₀ X0.le Xu 5).trans (by norm_num)
    have e4 : 0.72 * n / n = 0.72 := by have := np.ne'; field_simp; try ring
    rw [e4, le_div_iff₀ (by norm_num)] at PN
    have Y0 : 0 ≤ (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) :=
      mul_nonneg (rpow_nonneg R1'.le _) (rpow_nonneg (div_nonneg q0.le R0.le) _)
    have := le_mul_of_one_le_right Y0 (show 1 ≤ 1 + R by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_right Rq l0.le
  have h2 : (1 - u) * (0.61 - q) ≤ 0.009 := by rw [← eR]; linear_combination h1 + hF
  have h3 := mul_le_mul_of_nonneg_left (show 0.5984 ≤ 0.61 - q by linarith) (show 0 ≤ 1 - u by linarith)
  linarith

/-- the facts at the first contact -/
lemma si_contact {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (hP : Pp a b (dens φ) t = 0.72 * (1 - a)) (g : 1 - sl a (dens φ) t ≤ b) :
    Qp a b (dens φ) t < b * (2.2:ℝ) ^ (1 - a) / (a + b) ∧
    Qp a b (dens φ) t ≤ 0.150 ∧
    0.682 ≤ 1.135 * ps_Z a b (dens φ) t / (1 - a) ∧
    1.135 * ps_Z a b (dens φ) t / (1 - a) ≤ 1 ∧
    (Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ 0.009 → 0.8 ≤ 1.135 * ps_Z a b (dens φ) t / (1 - a)) := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have a85 : 0.85 ≤ a := by linarith
  have np : 0 < 1 - a := by linarith
  have ab : 0 < a + b := by linarith
  have C1 : 1 ≤ (2.2:ℝ) ^ (1 - a) := one_le_rpow (by norm_num) np.le
  have C2 : (2.2:ℝ) ^ (1 - a) ≤ 1.126 := (ps_C (a := a) np.le n1).2
  have q0 := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 := H.u1
  have w0 := H.w0
  have bq : b < b / (a + b) := by rw [lt_div_iff₀ ab]; have := mul_lt_mul_of_pos_left hs hb; linarith
  have q10 : b / (a + b) ≤ b * (2.2:ℝ) ^ (1 - a) / (a + b) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hb.le C1) ab.le
  have q00 : b * (2.2:ℝ) ^ (1 - a) / (a + b) ≤ 0.150 := by
    rw [div_le_iff₀ ab]
    have := mul_le_mul_of_nonneg_left C2 hb.le
    linarith
  have qlt : Qp a b (dens φ) t < b * (2.2:ℝ) ^ (1 - a) / (a + b) := by
    by_contra c
    push Not at c
    have wn := si_wn hb hab hs p n0 n1 b13 t hP.le (bq.le.trans (q10.trans c))
    have M22 : Mt (dens φ) 1 t ≤ 2.2 := by
      have h := ps_M1_le hb hab hs p t
      dsimp only at h
      have le := ps_Mb_le hb hab hs p t
      have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) := div_nonneg (by linarith) (by linarith)
      have n' : (Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1)
          * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) R0
      linarith
    have Mn : Mt (dens φ) 1 t ^ (1 - a) ≤ (2.2:ℝ) ^ (1 - a) := rpow_le_rpow H.M0.le M22 np.le
    have h1 := H.I1.trans (mul_le_mul_of_nonneg_right Mn (show 0 ≤ 1 - sl a (dens φ) t by linarith))
    have qC : Qp a b (dens φ) t ≤ (2.2:ℝ) ^ (1 - a) := by
      have h6 : Qp a b (dens φ) t * (1 - sl a (dens φ) t) ≤ (2.2:ℝ) ^ (1 - a) * (1 - sl a (dens φ) t) := by
        have := mul_nonneg q0.le (sub_nonneg.2 w1.le)
        linear_combination h1 + this
      exact le_of_mul_le_mul_right h6 (sub_pos.2 u1)
    have h2 := mul_le_mul_of_nonneg_left g (sub_nonneg.2 qC)
    have h3 := (div_le_iff₀ ab).1 c
    have h4 : Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ Qp a b (dens φ) t * a := by linarith
    have := le_of_mul_le_mul_left h4 q0
    linarith
  have q15 : Qp a b (dens φ) t ≤ 0.150 := qlt.le.trans q00
  obtain ⟨D0, D1⟩ := si_D n0 q0 q15
  have ba : b / a ≤ 13 / 85 := by rw [div_le_iff₀ a0]; linarith
  have ba0 : 0 ≤ b / a := div_nonneg hb.le a0.le
  have u0 : 0 ≤ sl a (dens φ) t := w0.le.trans H.wu
  have wq : sl b (dens φ) t ≤ 0.108 * (Qp a b (dens φ) t)⁻¹ ^ ((13:ℝ) / 85) := by
    refine H.wP.trans (mul_le_mul (by linarith) ?_ (rpow_nonneg (div_nonneg u0 q0.le) _) (by norm_num))
    have qi : 1 ≤ (Qp a b (dens φ) t)⁻¹ := (one_le_inv₀ q0).2 (by linarith)
    refine (rpow_le_rpow (div_nonneg u0 q0.le) ?_ ba0).trans (rpow_le_rpow_of_exponent_le qi ba)
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 q0.le) u1.le
  set q := Qp a b (dens φ) t with hq
  have qq : q * q⁻¹ ^ ((13:ℝ) / 85) = q ^ ((72:ℝ) / 85) := by
    rw [inv_rpow q0.le, ← rpow_neg q0.le]
    conv_lhs => rw [show q * q ^ (-((13:ℝ) / 85)) = q ^ (1:ℝ) * q ^ (-((13:ℝ) / 85)) by rw [rpow_one]]
    rw [← rpow_add q0]; norm_num
  have Dw : (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * sl b (dens φ) t ≤ 0.16956 * q ^ ((72:ℝ) / 85) := by
    have h := mul_le_mul D1 wq w0.le (by positivity)
    have e : 1.57 * q * (0.108 * q⁻¹ ^ ((13:ℝ) / 85)) = 0.16956 * (q * q⁻¹ ^ ((13:ℝ) / 85)) := by ring
    rwa [e, qq] at h
  have eZ : 1.135 * ps_Z a b (dens φ) t / (1 - a)
      = 0.8172 * (sl a (dens φ) t - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * sl b (dens φ) t) := by
    unfold ps_Z; rw [hP, ← hq, div_eq_iff np.ne']; ring
  have z8 : 0.682 ≤ 1.135 * ps_Z a b (dens φ) t / (1 - a) := by
    have h : q ^ ((72:ℝ) / 85) ≤ 0.201 :=
      (rpow_le_rpow q0.le q15 (by norm_num)).trans
        (si_pow (p := 72) (q := 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [eZ]; linarith
  have z1 : 1.135 * ps_Z a b (dens φ) t / (1 - a) ≤ 1 := by
    rw [eZ]
    have := mul_nonneg D0 w0.le
    linarith
  refine ⟨qlt, q15, z8, z1, fun hF => ?_⟩
  have q116 : q ≤ 0.0116 := by
    by_contra c
    push Not at c
    have k : q⁻¹ ^ ((13:ℝ) / 85) ≤ 1.98 :=
      (rpow_le_rpow (inv_nonneg.2 q0.le) (inv_anti₀ (by norm_num) c.le) (by norm_num)).trans
        (si_pow (p := 13) (q := 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have w2 : sl b (dens φ) t ≤ 0.215 := wq.trans (by linarith)
    have := mul_le_mul c.le (show 0.785 ≤ 1 - sl b (dens φ) t by linarith) (by norm_num) q0.le
    linarith
  have Dw2 : (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * sl b (dens φ) t ≤ 0.004 := by
    have h : q ^ ((72:ℝ) / 85) ≤ 0.023 :=
      (rpow_le_rpow q0.le q116 (by norm_num)).trans
        (si_pow (p := 72) (q := 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    linarith
  have gs : 1 - sl a (dens φ) t ≤ 0.016 := by
    have h : (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t)
        ≤ q * ((1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) / Pp a b (dens φ) t) ^ ((1 - a) / (1 - b)) := H.I2
    rw [hP] at h
    exact si_gs np n1 hb.le b13 q0 q116 u1 w1 hF h
  rw [eZ]; linarith

lemma si_Gpos {y : ℝ} (y0 : 0.18 ≤ y) (y1 : y ≤ 0.5) : 0 ≤ ps_G y := by
  refine intervalIntegral.integral_nonneg y0 fun q hq => ?_
  have q5 : q ≤ 0.5 := hq.2.trans y1
  have d : 0 < 2 - 2.67 * q := by linarith
  unfold ps_E
  refine mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.2 ?_)
  have h1 : 1.2 ≤ 2.2 * (1 - 0.89 * q) / (2 - 2.67 * q) := by
    rw [le_div_iff₀ d]; linarith [hq.1]
  have h2 : 0.18 ≤ log 1.2 := si_llb (by norm_num) (by norm_num)
  have h3 : 0.006 / (2 - 2.67 * q) ≤ 0.01 := by rw [div_le_iff₀ d]; linarith
  have h4 := log_le_log (by norm_num) h1
  linarith

set_option maxHeartbeats 400000 in
/-- **the price inequality on a visit** (ONE-FALL, RISE-TRANSFER, NEXT-GROWTH) -/
lemma si_price0 {a b L H : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (hH : 1.33 * (1 - a) ≤ H)
    {t1 t : ℝ} (v : Visit a b φ (0.72 * (1 - a)) t1 t)
    (hc : Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) < b / L →
      - b * log (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1)) + L * (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))
        ≤ H + b * (1 + log (L / b))) :
    0 < ps_Z a b (dens φ) t ∧
    (1 - a) * log ((1 - a) / 1.135) - H - (1 - a) - 0.024 * (1 - a) - b * log L
        + b * log (b / ((a + b) * max (Qp a b (dens φ) t) 0.25)) - log (1 + b / a)
        - log (1 - Qp a b (dens φ) t / (2.2:ℝ) ^ (1 - a)) + (1 - a) * ps_G (max 0.18 (Qp a b (dens φ) t))
      ≤ (1 - a) * log (ps_Z a b (dens φ) t) := by
  obtain ⟨tt, Pt1, gt1, below⟩ := v
  obtain ⟨qlt, q15, z8, z1, zF⟩ := si_contact hb hab hs p n0 n1 bn b13 t1 Pt1 gt1
  have a0 : 0 < a := hb.trans hab
  have a85 : 0.85 ≤ a := by linarith
  have np : 0 < 1 - a := by linarith
  have ab : 0 < a + b := by linarith
  set n := 1 - a with hnn
  set C := (2.2:ℝ) ^ n with hCd
  have C1 : 1.08 ≤ C := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n0)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C2 : C ≤ 1.126 := by
    have h := (ps_C (a := a) (by linarith) (by linarith)).2
    rwa [← hnn, ← hCd] at h
  have C0 : 0 < C := by linarith
  have L0 : 0 < L := by linarith
  set q0 := b * C / (a + b) with hq0
  have q00 : q0 ≤ 0.150 := by
    rw [hq0, div_le_iff₀ ab]
    have := mul_le_mul_of_nonneg_left C2 hb.le
    linarith
  have q10 : b / (a + b) ≤ q0 := div_le_div_of_nonneg_right (le_mul_of_one_le_right hb.le (by linarith)) ab.le
  have q0p : 0 < q0 := div_pos (mul_pos hb C0) ab
  have bq : b < b / (a + b) := by rw [lt_div_iff₀ ab]; have := mul_lt_mul_of_pos_left hs hb; linarith
  have dq : ∀ x, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) x * (1 - a - sl b (dens φ) x)) x :=
    fun x => (PQ_deriv hb hab hs p x).2.1
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x => (dq x).continuousAt
  set zs := exp (-((H + n + 0.024 * n + b * log (L * C)) / n)) with hzs
  have LC : 1 ≤ L * C := by
    have := mul_le_mul L1 C1 (by norm_num) L0.le
    linarith
  have blc : 0 ≤ b * log (L * C) := mul_nonneg hb.le (log_nonneg LC)
  have bar : ∀ τ, t1 ≤ τ → τ ≤ t → (∀ s ∈ Icc t1 τ, Qp a b (dens φ) s ≤ q0) → zs ≤ 1.135 * ps_Z a b (dens φ) τ / n := by
    intro τ h1 h2 hq
    refine si_bar (L := L) (H := H) hb hab hs p n0 n1 bn b13 L1 hH h1
      (fun s hs' => below s ⟨hs'.1, hs'.2.trans h2⟩) (fun s hs' => (hq s hs').trans q00) ?_ ?_
    · intro hF
      rw [← hnn, ← hCd] at hF ⊢
      set z := 1.135 * ps_Z a b (dens φ) t1 / n with hz
      set F := Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) with hFd
      have F0 : 0 < F := by
        have H := adm hb hab hs p t1
        exact mul_pos H.Q0 (sub_pos.2 (H.wu.trans_lt H.u1))
      have zp : 0 < z := by linarith
      have down : ∀ z0 : ℝ, 0 < z0 → z0 ≤ z → z - 1 - log z ≤ z0 - 1 - log z0 := by
        intro z0 z00 zz
        have h := one_sub_inv_le_log_of_pos (div_pos zp z00)
        rw [inv_div, log_div zp.ne' z00.ne'] at h
        have h3 : z - z0 ≤ 1 - z0 / z := by
          have := zp.ne'
          have e : 1 - z0 / z = (z - z0) / z := by field_simp
          rw [e, le_div_iff₀ zp]
          exact mul_le_of_le_one_right (by linarith) z1
        linarith
      have f66 : z - 1 - log z ≤ 0.066 := by
        refine (down 0.682 (by norm_num) z8).trans ?_
        have e : log (0.682:ℝ) = -log (500 / 341) := by rw [← log_inv]; norm_num
        have : log (500 / 341 : ℝ) ≤ 0.38280 := si_lub (by norm_num) (by norm_num)
        linarith
      rcases lt_or_ge F (b / L) with c | c
      · have hk := hc c
        have FC : F / C ≤ F * 0.926 := by
          rw [div_le_iff₀ C0]
          have := mul_le_mul_of_nonneg_left C1 (show 0 ≤ F * 0.926 by positivity)
          linarith
        have LF : 1.66 * F ≤ L * F := mul_le_mul_of_nonneg_right L1 F0.le
        have key : n * (z - 1 - log z) ≤ 0.024 * n + (L * F - F / C) := by
          rcases le_or_gt F 0.009 with c9 | c9
          · have h8 : z - 1 - log z ≤ 0.024 := by
              refine (down 0.8 (by norm_num) (zF c9)).trans ?_
              have e : log (0.8:ℝ) = -log (5 / 4) := by rw [← log_inv]; norm_num
              have : log (5 / 4 : ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
              linarith
            have := mul_le_mul_of_nonneg_left h8 np.le
            linarith
          · have := mul_le_mul_of_nonneg_left f66 np.le
            linarith
        linarith
      · have h1 : b * log (b / L) - b * log F ≤ -(F - b / L) / C := by
          have h2 := one_sub_inv_le_log_of_pos (div_pos F0 (div_pos hb L0))
          rw [inv_div, log_div F0.ne' (div_pos hb L0).ne'] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 hb.le
          have h4 : (F - b / L) / C ≤ b * (1 - b / L / F) := by
            have := F0.ne'
            have := L0.ne'
            have e1 : b * (1 - b / L / F) = (b / F) * (F - b / L) := by field_simp; try ring
            have e2 : (F - b / L) / C = (1 / C) * (F - b / L) := by ring
            rw [e1, e2]
            refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 c)
            rw [div_le_div_iff₀ C0 F0]; linarith
          rw [neg_div]; linarith
        have e : log (b / L) = -log (L / b) := by rw [← log_inv, inv_div]
        have h5 : b / L / C ≤ b := by
          rw [div_div, div_le_iff₀ (mul_pos L0 C0)]
          exact le_mul_of_one_le_right hb.le LC
        have h6 : -(F - b / L) / C = b / L / C - F / C := by ring
        rw [e, h6] at h1
        have := mul_le_mul_of_nonneg_left f66 np.le
        linarith
    · intro _
      rw [← hnn, ← hCd]
      refine le_trans ?_ z8
      have h : -((H + n + 0.024 * n + b * log (L * C)) / n) ≤ -2 := by
        rw [neg_le_neg_iff, le_div_iff₀ np]; linarith
      refine (exp_le_exp.2 h).trans ?_
      rw [exp_neg]
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      have := add_one_le_exp (1:ℝ)
      have e : exp (2:ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [e]
      have := mul_le_mul this this (by norm_num) (exp_pos _).le
      exact le_trans (by norm_num) this
  have at_ : ∀ τ, zs ≤ 1.135 * ps_Z a b (dens φ) τ / n →
      0 < ps_Z a b (dens φ) τ ∧ n * log (n / 1.135) - H - n - 0.024 * n - b * log (L * C)
        ≤ n * log (ps_Z a b (dens φ) τ) := by
    intro τ h
    have zp : 0 < 1.135 * ps_Z a b (dens φ) τ / n := (exp_pos _).trans_le h
    have Zp : 0 < ps_Z a b (dens φ) τ := by
      have := (div_pos_iff_of_pos_right np).1 zp
      linarith
    refine ⟨Zp, ?_⟩
    have h1 := log_le_log (exp_pos _) h
    have := np.ne'
    have e : 1.135 * ps_Z a b (dens φ) τ / n = ps_Z a b (dens φ) τ / (n / 1.135) := by field_simp; try ring
    rw [log_exp, e, log_div Zp.ne' (div_pos np (by norm_num : (0:ℝ) < 1.135)).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 np.le
    have e2 : n * -((H + n + 0.024 * n + b * log (L * C)) / n) = -(H + n + 0.024 * n + b * log (L * C)) := by have := np.ne'; field_simp; try ring
    linarith
  set q := Qp a b (dens φ) t with hqt
  have Ht := adm hb hab hs p t
  have qp : 0 < q := Ht.Q0
  have qh : ∀ s, Qp a b (dens φ) s ≤ 0.5 := fun s => by
    have H := adm hb hab hs p s
    have h2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rw [min_eq_right h4] at h2; linarith
  set q' := max q 0.25 with hq'
  have q'p : 0 < q' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have qC : ∀ s, 0 < 1 - Qp a b (dens φ) s / C := fun s => by
    have := qh s
    rw [sub_pos, div_lt_one C0]; linarith
  have G18 : ps_G 0.18 = 0 := intervalIntegral.integral_same
  have eL : log (L * C) = log L + log C := log_mul L0.ne' C0.ne'
  have eb : log (b / ((a + b) * q')) = log b - log (a + b) - log q' := by
    rw [log_div hb.ne' (mul_pos ab q'p).ne', log_mul ab.ne' q'p.ne']; ring
  have ea : log (1 + b / a) = log (a + b) - log a := by
    rw [← log_div ab.ne' a0.ne']; congr 1; have := a0.ne'; field_simp; try ring
  have e0 : log q0 = log b + log C - log (a + b) := by
    rw [hq0, log_div (mul_pos hb C0).ne' ab.ne', log_mul hb.ne' C0.ne']
  have e1 : log (1 - q0 / C) = log a - log (a + b) := by
    rw [← log_div a0.ne' ab.ne']; congr 1; rw [hq0]; have := ab.ne'; have := C0.ne'; field_simp; try ring
  have le_case : q ≤ q0 → (∀ s ∈ Icc t1 t, Qp a b (dens φ) s ≤ q0) →
      0 < ps_Z a b (dens φ) t ∧ n * log (n / 1.135) - H - n - 0.024 * n - b * log L
        + b * log (b / ((a + b) * q')) - log (1 + b / a) - log (1 - q / C) + n * ps_G (max 0.18 q)
      ≤ n * log (ps_Z a b (dens φ) t) := by
    intro c hq
    obtain ⟨Zp, h⟩ := at_ t (bar t tt le_rfl hq)
    refine ⟨Zp, ?_⟩
    have m : max 0.18 q = 0.18 := max_eq_left (by linarith)
    rw [m, G18]
    have h2 : log q0 ≤ log q' := log_le_log q0p (le_trans (by linarith) (le_max_right _ _))
    have h3 : log (1 - q0 / C) ≤ log (1 - q / C) := by
      refine log_le_log ?_ (sub_le_sub_left (div_le_div_of_nonneg_right c C0.le) _)
      rw [sub_pos, div_lt_one C0]; linarith
    have h4 := mul_le_mul_of_nonneg_left h2 hb.le
    rw [eb, ea]
    rw [e0] at h4
    rw [e1] at h3
    rw [eL] at h
    linarith
  rcases le_or_gt q q0 with c | c
  · refine le_case c fun s hs' => ?_
    by_contra k
    push Not at k
    have := (si_qmono hb hab hs p n0 n1 b13 hs'.2 (fun x hx => below x ⟨hs'.1.trans hx.1, hx.2⟩) (q10.trans k.le)).1
    linarith
  obtain ⟨τ, hτ, eτ, bτ⟩ := ps_first cq tt (M := q0) qlt.le c.le
  have Pτ : ∀ x ∈ Icc τ t, Pp a b (dens φ) x ≤ 0.72 * (1 - a) := fun x hx => below x ⟨hτ.1.trans hx.1, hx.2⟩
  have qτ : ∀ r s, τ ≤ r → r ≤ s → s ≤ t → q0 ≤ Qp a b (dens φ) r → Qp a b (dens φ) r ≤ Qp a b (dens φ) s :=
    fun r s h1 h2 h3 h4 => (si_qmono hb hab hs p n0 n1 b13 h2
      (fun x hx => Pτ x ⟨h1.trans hx.1, hx.2.trans h3⟩) (q10.trans h4)).1
  have q0τ : ∀ s ∈ Icc τ t, q0 ≤ Qp a b (dens φ) s := fun s hs' =>
    eτ.symm.le.trans (qτ τ s le_rfl hs'.1 hs'.2 eτ.symm.le)
  have qmon : MonotoneOn (Qp a b (dens φ)) (Icc τ t) := fun r hr s hs' rs => qτ r s hr.1 rs hs'.2 (q0τ r hr)
  obtain ⟨Zτ, hτZ⟩ := at_ τ (bar τ hτ.1 hτ.2 bτ)
  set M1 := fun s => n * log (ps_Z a b (dens φ) s) + b * log (Qp a b (dens φ) s)
    + log (1 - Qp a b (dens φ) s / C) with hM1
  set M := fun s => M1 s - n * ps_G (max 0.18 (Qp a b (dens φ) s)) with hM
  set cl := fun y => max τ (min t y) with hcl
  have clm : ∀ y, cl y ∈ Icc τ t := fun y => ⟨le_max_left _ _, max_le hτ.2 (min_le_left _ _)⟩
  have cle : ∀ y ∈ Icc τ t, cl y = y := fun y hy => by
    simp only [hcl]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have cZon : ContinuousOn (ps_Z a b (dens φ)) (Icc τ t) := fun x hx => by
    obtain ⟨d, hd, _⟩ := ps_comp hb hab hs p x (by linarith) n1 bn (by have := Pτ x hx; linarith)
    exact hd.continuousAt.continuousWithinAt
  have cZ : Continuous (fun y => ps_Z a b (dens φ) (cl y)) :=
    cZon.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clm
  have step : ∀ s ∈ Icc τ t, (∀ x ∈ Icc τ s, 0 < ps_Z a b (dens φ) x) → M τ ≤ M s := by
    intro s hs' Zp
    have mono1 : ∀ x y, τ ≤ x → x ≤ y → y ≤ s → M1 x ≤ M1 y := by
      intro x y h1 h2 h3
      have D : ∀ z ∈ Icc x y, ∃ d, HasDerivAt M1 d z ∧ 0 ≤ d := fun z hz => by
        have zs' : z ∈ Icc τ s := ⟨h1.trans hz.1, hz.2.trans h3⟩
        have zt : z ∈ Icc τ t := ⟨zs'.1, zs'.2.trans hs'.2⟩
        exact ps_comp_mono hb hab hs p z (by linarith) n1 bn (by have := Pτ z zt; linarith) (Zp z zs') (q0τ z zt)
      choose! d hd d0 using D
      exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
        (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) (fun z hz => d0 z (interior_subset hz))
        (left_mem_Icc.2 h2) (right_mem_Icc.2 h2) h2
    have qτ18 : Qp a b (dens φ) τ ≤ 0.18 := by rw [eτ]; linarith
    have Mτ : M τ = M1 τ := by
      simp only [hM]; rw [max_eq_left qτ18, G18]; ring
    rcases le_or_gt (Qp a b (dens φ) s) 0.18 with c1 | c1
    · have : M s = M1 s := by simp only [hM]; rw [max_eq_left c1, G18]; ring
      rw [Mτ, this]; exact mono1 τ s le_rfl hs'.1 le_rfl
    obtain ⟨σ, hσ, eσ⟩ := intermediate_value_Icc hs'.1 cq.continuousOn ⟨qτ18, c1.le⟩
    have h1 := mono1 τ σ le_rfl hσ.1 hσ.2
    have q18 : ∀ z ∈ Icc σ s, 0.18 ≤ Qp a b (dens φ) z := fun z hz =>
      eσ.symm.le.trans (qmon ⟨hσ.1, hσ.2.trans hs'.2⟩ ⟨hσ.1.trans hz.1, hz.2.trans hs'.2⟩ hz.1)
    have D : ∀ z ∈ Icc σ s, ∃ d, HasDerivAt (fun y => M1 y - n * ps_G (Qp a b (dens φ) y)) d z ∧ 0 ≤ d := fun z hz => by
      have zs' : z ∈ Icc τ s := ⟨hσ.1.trans hz.1, hz.2⟩
      have zt : z ∈ Icc τ t := ⟨zs'.1, zs'.2.trans hs'.2⟩
      exact (ps_growth hb hab hs p z n0 n1 bn b13 (Pτ z zt) (q18 z hz) (Zp z zs')).2
    choose! d hd d0 using D
    have h2 := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) (fun z hz => d0 z (interior_subset hz))
      (left_mem_Icc.2 hσ.2) (right_mem_Icc.2 hσ.2) hσ.2
    simp only at h2
    have Mσ : M1 σ - n * ps_G (Qp a b (dens φ) σ) = M1 σ := by rw [eσ, G18]; ring
    have Ms : M s = M1 s - n * ps_G (Qp a b (dens φ) s) := by simp only [hM]; rw [max_eq_right c1.le]
    rw [Mτ, Ms]; linarith
  have Gp : ∀ s, 0 ≤ ps_G (max 0.18 (Qp a b (dens φ) s)) := fun s =>
    si_Gpos (le_max_left _ _) (max_le (by norm_num) (qh s))
  have low : ∀ s ∈ Icc τ t, M τ ≤ M s → M τ ≤ n * log (ps_Z a b (dens φ) s) := by
    intro s _ h
    have H := adm hb hab hs p s
    have h1 : b * log (Qp a b (dens φ) s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb.le (log_nonpos H.Q0.le ((qh s).trans (by norm_num)))
    have h2 : log (1 - Qp a b (dens φ) s / C) ≤ 0 :=
      log_nonpos (qC s).le (sub_le_self _ (div_nonneg H.Q0.le C0.le))
    have h3 := mul_nonneg np.le (Gp s)
    simp only [hM, hM1] at h ⊢
    linarith
  set m := exp (M τ / n) with hm
  have m0 : 0 < m := exp_pos _
  have mlow : ∀ s ∈ Icc τ t, M τ ≤ n * log (ps_Z a b (dens φ) s) → 0 < ps_Z a b (dens φ) s → m ≤ ps_Z a b (dens φ) s := by
    intro s _ h Zp
    rw [hm, ← exp_log Zp, exp_le_exp, div_le_iff₀ np]
    linarith
  have Zall : ∀ s ∈ Icc τ t, 0 < ps_Z a b (dens φ) s := by
    intro s hs'
    by_contra k
    push Not at k
    have mτ : m ≤ ps_Z a b (dens φ) τ := by
      refine mlow τ (left_mem_Icc.2 hτ.2) (low τ (left_mem_Icc.2 hτ.2) le_rfl) Zτ
    have cτ := cle τ (left_mem_Icc.2 hτ.2)
    have cs := cle s hs'
    obtain ⟨σ, hσ, e, h⟩ := ps_first (f := fun y => - ps_Z a b (dens φ) (cl y)) cZ.neg (x := τ) (y := s) (M := -(m / 2))
      hs'.1 (by simp only [cτ]; linarith) (by simp only [cs]; linarith)
    have σt : σ ∈ Icc τ t := ⟨hσ.1, hσ.2.trans hs'.2⟩
    have Zp : ∀ x ∈ Icc τ σ, 0 < ps_Z a b (dens φ) x := fun x hx => by
      have := h x hx
      simp only [cle x ⟨hx.1, hx.2.trans σt.2⟩] at this
      linarith
    have := mlow σ σt (low σ σt (step σ σt Zp)) (Zp σ (right_mem_Icc.2 hσ.1))
    have : ps_Z a b (dens φ) σ = m / 2 := by
      have e' := neg_inj.1 e
      rwa [cle σ σt] at e'
    linarith
  have tm : t ∈ Icc τ t := right_mem_Icc.2 hτ.2
  refine ⟨Zall t tm, ?_⟩
  have h := step t tm Zall
  have Mτ : M τ = n * log (ps_Z a b (dens φ) τ) + b * log q0 + log (1 - q0 / C) := by
    simp only [hM, hM1]; rw [eτ, max_eq_left (show q0 ≤ 0.18 by linarith), G18]; ring
  have Mt' : M t = n * log (ps_Z a b (dens φ) t) + b * log q + log (1 - q / C) - n * ps_G (max 0.18 q) := by
    simp only [hM, hM1, ← hqt]
  have h2 : log q ≤ log q' := log_le_log qp (le_max_left _ _)
  have h4 := mul_le_mul_of_nonneg_left h2 hb.le
  rw [eb, ea]
  rw [Mτ, Mt', e0, e1] at h
  rw [eL] at hτZ
  linarith

end
end Smol1
