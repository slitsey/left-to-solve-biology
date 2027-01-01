import Pos.Pass8
/-! Passage lemmas, part 9: NEXT-GROWTH. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `E(q)` of NEXT-GROWTH -/
def ps_E (q : ℝ) : ℝ := 1.126 / (1.126 - q) ^ 2 * (log (2.2 * (1 - 0.89 * q) / (2 - 2.67 * q)) - 0.006 / (2 - 2.67 * q))
/-- `G(q) = ∫_{.18}^q E` -/
def ps_G (q : ℝ) : ℝ := ∫ x in (0.18:ℝ)..q, ps_E x

lemma ps_E_cont : ContinuousOn ps_E (Ioo 0 0.6) := by
  intro q hq
  have h1 : (1.126 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hq.2])
  have h2 : (2 - 2.67 * q) ≠ 0 := by have := hq.2; intro e; linarith
  have h3 : 2.2 * (1 - 0.89 * q) / (2 - 2.67 * q) ≠ 0 :=
    div_ne_zero (by have := hq.2; intro e; linarith) h2
  unfold ps_E
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

lemma ps_G_deriv {q : ℝ} (q0 : 0 < q) (q1 : q < 0.6) : HasDerivAt ps_G (ps_E q) q := by
  have m : q ∈ Ioo (0:ℝ) 0.6 := ⟨q0, q1⟩
  refine intervalIntegral.integral_hasDerivAt_right ((ps_E_cont.mono ?_).intervalIntegrable)
    (ps_E_cont.stronglyMeasurableAtFilter isOpen_Ioo q m) (ps_E_cont.continuousAt (isOpen_Ioo.mem_nhds m))
  exact ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ m

lemma ps_E_convex : ConvexOn ℝ (Icc 0.18 0.5) ps_E := by
  set h : ℝ → ℝ := fun q => log 2.2 + log (1 - 0.89 * q) - log (2 - 2.67 * q) - 0.006 / (2 - 2.67 * q) with hh
  set h' : ℝ → ℝ := fun q => -0.89 / (1 - 0.89 * q) + 2.67 / (2 - 2.67 * q) - 0.006 * 2.67 / (2 - 2.67 * q) ^ 2 with hh'
  set g : ℝ → ℝ := fun q => 1.126 / (1.126 - q) ^ 2 with hg
  set g' : ℝ → ℝ := fun q => 2.252 / (1.126 - q) ^ 3 with hg'
  have pos : ∀ q ∈ Icc (0.18:ℝ) 0.5, 0 < 1 - 0.89 * q ∧ 0 < 2 - 2.67 * q ∧ 0 < 1.126 - q := fun q hq =>
    ⟨by linarith [hq.2], by linarith [hq.2], by linarith [hq.2]⟩
  have eE : ∀ q ∈ Icc (0.18:ℝ) 0.5, ps_E q = g q * h q := by
    intro q hq
    obtain ⟨p1, p2, p3⟩ := pos q hq
    simp only [ps_E, hg, hh]
    rw [log_div (mul_ne_zero (by norm_num) p1.ne') p2.ne', log_mul (by norm_num) p1.ne']
  have dh : ∀ q ∈ Icc (0.18:ℝ) 0.5, HasDerivAt h (h' q) q := by
    intro q hq
    obtain ⟨p1, p2, p3⟩ := pos q hq
    have d1 := (((hasDerivAt_id q).const_mul 0.89).const_sub 1)
    have d2 := (((hasDerivAt_id q).const_mul 2.67).const_sub 2)
    refine ((((d1.log p1.ne').const_add (log 2.2)).sub (d2.log p2.ne')).sub
      ((hasDerivAt_const q (0.006:ℝ)).div d2 p2.ne')).congr_deriv ?_
    have := p1.ne'; have := p2.ne'
    simp only [id, hh']; field_simp; ring
  have dg : ∀ q ∈ Icc (0.18:ℝ) 0.5, HasDerivAt g (g' q) q := by
    intro q hq
    obtain ⟨p1, p2, p3⟩ := pos q hq
    refine ((hasDerivAt_const q (1.126:ℝ)).div (((hasDerivAt_id q).const_sub 1.126).pow 2) (pow_ne_zero 2 p3.ne')).congr_deriv ?_
    have := p3.ne'
    simp only [id, Pi.pow_apply, hg']; field_simp; ring
  have h'mono : MonotoneOn h' (Icc 0.18 0.5) := by
    have d : ∀ q ∈ Icc (0.18:ℝ) 0.5, HasDerivAt h' (-0.7921 / (1 - 0.89 * q) ^ 2 + 7.1289 / (2 - 2.67 * q) ^ 2
        - 0.006 * 14.2578 / (2 - 2.67 * q) ^ 3) q := by
      intro q hq
      obtain ⟨p1, p2, p3⟩ := pos q hq
      have d1 := (((hasDerivAt_id q).const_mul 0.89).const_sub 1)
      have d2 := (((hasDerivAt_id q).const_mul 2.67).const_sub 2)
      refine ((((hasDerivAt_const q (-0.89:ℝ)).div d1 p1.ne').add ((hasDerivAt_const q (2.67:ℝ)).div d2 p2.ne')).sub
        ((hasDerivAt_const q (0.006 * 2.67:ℝ)).div (d2.pow 2) (pow_ne_zero 2 p2.ne'))).congr_deriv ?_
      have n1 := p1.ne'; have n2 := p2.ne'
      simp only [id, Pi.pow_apply]
      generalize 1 - 0.89 * q = x at n1 ⊢
      generalize 2 - 2.67 * q = y at n2 ⊢
      field_simp; ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun q hq => (d q hq).continuousAt.continuousWithinAt)
      (fun q hq => (d q (interior_subset hq)).hasDerivWithinAt) fun q hq => ?_
    have hq' := interior_subset hq
    obtain ⟨p1, p2, p3⟩ := pos q hq'
    have s : (2 - 2.67 * q) ^ 2 ≤ 4 * (1 - 0.89 * q) ^ 2 := by
      have : 2 - 2.67 * q ≤ 2 * (1 - 0.89 * q) := by linarith [hq'.1]
      have := pow_le_pow_left₀ p2.le this 2
      linear_combination this
    have s1 : 7.1289 / (4 * (1 - 0.89 * q) ^ 2) ≤ 7.1289 / (2 - 2.67 * q) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos p2 2) s
    have s2 : 0.006 * 14.2578 / (2 - 2.67 * q) ^ 3 ≤ 0.3 := by
      have : (0.66:ℝ) ≤ 2 - 2.67 * q := by linarith [hq'.2]
      have := pow_le_pow_left₀ (by norm_num) this 3
      rw [div_le_iff₀ (pow_pos p2 3)]; norm_num at this ⊢; linarith
    have s3 : 0.99 ≤ (7.1289 / 4 - 0.7921) / (1 - 0.89 * q) ^ 2 := by
      rw [le_div_iff₀ (pow_pos p1 2)]
      have : (1 - 0.89 * q) ^ 2 ≤ 0.84 ^ 2 := pow_le_pow_left₀ p1.le (by linarith [hq'.1]) 2
      norm_num at this ⊢; linarith
    have e : (7.1289 / 4 - 0.7921) / (1 - 0.89 * q) ^ 2
        = -0.7921 / (1 - 0.89 * q) ^ 2 + 7.1289 / (4 * (1 - 0.89 * q) ^ 2) := by
      have := p1.ne'; field_simp; ring
    linarith
  have h'0 : ∀ q ∈ Icc (0.18:ℝ) 0.5, 0 ≤ h' q := by
    intro q hq
    refine le_trans ?_ (h'mono ⟨le_rfl, by norm_num⟩ hq hq.1)
    simp only [hh']; norm_num
  have hmono : MonotoneOn h (Icc 0.18 0.5) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun q hq => (dh q hq).continuousAt.continuousWithinAt) (fun q hq => (dh q (interior_subset hq)).hasDerivWithinAt)
    fun q hq => h'0 q (interior_subset hq)
  have h0 : ∀ q ∈ Icc (0.18:ℝ) 0.5, 0 ≤ h q := by
    intro q hq
    refine le_trans ?_ (hmono ⟨le_rfl, by norm_num⟩ hq hq.1)
    have e : h 0.18 = log (2.2 * 0.8398 / 1.5194) - 0.006 / 1.5194 := by
      simp only [hh]
      rw [show (1:ℝ) - 0.89 * 0.18 = 0.8398 by norm_num, show (2:ℝ) - 2.67 * 0.18 = 1.5194 by norm_num,
        log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    rw [e]
    have := one_sub_inv_le_log_of_pos (x := (2.2 * 0.8398 / 1.5194 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  have pw : ∀ n : ℕ, MonotoneOn (fun q : ℝ => 1 / (1.126 - q) ^ n) (Icc 0.18 0.5) := by
    intro n x hx y hy xy
    exact one_div_le_one_div_of_le (pow_pos (pos y hy).2.2 n) (pow_le_pow_left₀ (pos y hy).2.2.le (by linarith) n)
  have gmono : MonotoneOn g (Icc 0.18 0.5) := fun x hx y hy xy => by
    have := mul_le_mul_of_nonneg_left (pw 2 hx hy xy) (by norm_num : (0:ℝ) ≤ 1.126)
    simpa only [hg, mul_one_div] using this
  have g'mono : MonotoneOn g' (Icc 0.18 0.5) := fun x hx y hy xy => by
    have := mul_le_mul_of_nonneg_left (pw 3 hx hy xy) (by norm_num : (0:ℝ) ≤ 2.252)
    simpa only [hg', mul_one_div] using this
  have g0 : ∀ q ∈ Icc (0.18:ℝ) 0.5, 0 ≤ g q ∧ 0 ≤ g' q := fun q hq =>
    ⟨div_nonneg (by norm_num) (sq_nonneg _), div_nonneg (by norm_num) (pow_nonneg (pos q hq).2.2.le 3)⟩
  have dE : ∀ q ∈ Ioo (0.18:ℝ) 0.5, HasDerivAt ps_E (g' q * h q + g q * h' q) q := by
    intro q hq
    have m := Ioo_subset_Icc_self hq
    exact ((dg q m).mul (dh q m)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hq) fun x hx => eE x (Ioo_subset_Icc_self hx))
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (ps_E_cont.mono fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    (fun q hq => ?_) fun x hx y hy xy => ?_
  · rw [interior_Icc] at hq
    exact (dE q hq).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx hy
    have x' := Ioo_subset_Icc_self hx
    have y' := Ioo_subset_Icc_self hy
    rw [(dE x hx).deriv, (dE y hy).deriv]
    exact add_le_add (mul_le_mul (g'mono x' y' xy) (hmono x' y' xy) (h0 x x') (g0 y y').2)
      (mul_le_mul (gmono x' y' xy) (h'mono x' y' xy) (h'0 x x') (g0 y y').1)

/-- midpoint lower sum for the gain -/
theorem ps_G_mid {x y : ℝ} (x0 : 0.18 ≤ x) (xy : x ≤ y) (y1 : y ≤ 0.5) : (y - x) * ps_E ((x + y) / 2) ≤ ps_G y - ps_G x := by
  set m := (x + y) / 2 with hm
  have key : MonotoneOn (fun d => ps_G (m + d) - ps_G (m - d) - 2 * d * ps_E m) (Icc 0 ((y - x) / 2)) := by
    have d : ∀ d ∈ Icc (0:ℝ) ((y - x) / 2), HasDerivAt (fun d => ps_G (m + d) - ps_G (m - d) - 2 * d * ps_E m)
        (ps_E (m + d) + ps_E (m - d) - 2 * ps_E m) d := by
      intro d hd
      have a1 := (ps_G_deriv (q := m + d) (by linarith [hd.1]) (by linarith [hd.2])).comp d ((hasDerivAt_id d).const_add m)
      have a2 := (ps_G_deriv (q := m - d) (by linarith [hd.2]) (by linarith [hd.1])).comp d ((hasDerivAt_id d).const_sub m)
      refine ((a1.sub a2).sub (((hasDerivAt_id d).const_mul 2).mul_const (ps_E m))).congr_deriv ?_
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    have m1 : m + t ∈ Icc (0.18:ℝ) 0.5 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have m2 : m - t ∈ Icc (0.18:ℝ) 0.5 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have this := ps_E_convex.2 m1 m2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show (1:ℝ)/2 * (m + t) + 1/2 * (m - t) = m by ring] at this
    linarith
  have := key (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [add_zero, sub_zero, mul_zero, zero_mul, sub_self] at this
  rw [show m + (y - x) / 2 = y by rw [hm]; ring, show m - (y - x) / 2 = x by rw [hm]; ring,
    show 2 * ((y - x) / 2) = y - x by ring] at this
  linarith

lemma ps_pay {q n a b T w : ℝ} (hq : 0.18 ≤ q) (q5 : q ≤ 0.5) (w0 : 0 ≤ w) (wn : w ≤ n) (n1 : n ≤ 0.15)
    (a8 : 0.85 ≤ a) (b1 : b ≤ 0.13) (hT : q / (1.126 - q) ≤ T) :
    (n - w) * q * n * (1.126 / (1.126 - q) ^ 2) * ((1.65 + 2.67 * q) / (2 - 2.67 * q)) ≤ a * T - b := by
  have q0 : 0 < q := by linarith
  have gq : 0 < 1.126 - q := by linarith
  have p2 : 0 < 2 - 2.67 * q := by linarith
  have aT : 0.85 * (q / (1.126 - q)) ≤ a * T := mul_le_mul a8 hT (div_nonneg q0.le gq.le) (by linarith)
  have poly : 0.02535 * q * (1.65 + 2.67 * q) ≤ (0.85 * q - 0.13 * (1.126 - q)) * (1.126 - q) * (2 - 2.67 * q) := by
    have h3 : 0 ≤ (q - 0.18) * (0.5 - q) * (3.586 - 2.6166 * q) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hq) (by linarith)) (by linarith)
    nlinarith only [h3, hq, q5]
  have h1 : 0.02535 * q * (1.65 + 2.67 * q) / ((1.126 - q) ^ 2 * (2 - 2.67 * q)) ≤ 0.85 * (q / (1.126 - q)) - 0.13 := by
    rw [div_le_iff₀ (mul_pos (pow_pos gq 2) p2)]
    have e : (0.85 * (q / (1.126 - q)) - 0.13) * ((1.126 - q) ^ 2 * (2 - 2.67 * q))
        = (0.85 * q - 0.13 * (1.126 - q)) * (1.126 - q) * (2 - 2.67 * q) := by
      have := gq.ne'
      generalize 1.126 - q = x at this ⊢
      field_simp
    rw [e]; exact poly
  have h3 : (n - w) * n ≤ 0.02535 / 1.126 :=
    (mul_le_mul (by linarith) n1 (by linarith) (by norm_num : (0:ℝ) ≤ 0.15)).trans (by norm_num)
  have c0 : 0 ≤ (1.65 + 2.67 * q) / (2 - 2.67 * q) := div_nonneg (by linarith) p2.le
  have h2 : (n - w) * q * n * (1.126 / (1.126 - q) ^ 2) * ((1.65 + 2.67 * q) / (2 - 2.67 * q))
      ≤ 0.02535 * q * (1.65 + 2.67 * q) / ((1.126 - q) ^ 2 * (2 - 2.67 * q)) := by
    have e : 0.02535 * q * (1.65 + 2.67 * q) / ((1.126 - q) ^ 2 * (2 - 2.67 * q))
        = (0.02535 / 1.126 * q) * (1.126 / (1.126 - q) ^ 2) * ((1.65 + 2.67 * q) / (2 - 2.67 * q)) := by
      have n1' := gq.ne'
      have n2' := p2.ne'
      generalize 1.126 - q = x at n1' ⊢
      generalize 2 - 2.67 * q = y at n2' ⊢
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (div_nonneg (by norm_num) (sq_nonneg _))) c0
    have h4 := mul_le_mul_of_nonneg_right h3 q0.le
    linear_combination h4
  linarith

lemma ps_gfin {q n a b T w X L K h0 sh c D : ℝ} (hn : n = 1 - a) (w0 : 0 ≤ w) (wn : w ≤ n) (n1 : n ≤ 1) (q0 : 0 ≤ q)
    (K0 : 0 ≤ K) (L0 : 0 ≤ L) (d1 : -b + T * (1 - w) + (1 - w) * X ≤ D) (hX : q * n * L * K ≤ X)
    (Llow : h0 - (sh + w * c) ≤ L) (pay : (n - w) * q * n * K * c ≤ a * T - b) :
    0 ≤ n * D + b * (n - w) + -(T * (n - w)) - n * (K * (h0 - sh) * (q * (n - w))) := by
  have n0 : 0 ≤ n := w0.trans wn
  have nw : 0 ≤ n - w := sub_nonneg.2 wn
  have qnL : 0 ≤ q * n * L * K := mul_nonneg (mul_nonneg (mul_nonneg q0 n0) L0) K0
  have X0 : 0 ≤ X := qnL.trans hX
  have m1 := mul_le_mul_of_nonneg_left d1 n0
  have m2 : (n - w) * (q * n * L * K) ≤ n * (1 - w) * X :=
    mul_le_mul (by linarith [mul_le_mul_of_nonneg_right n1 w0]) hX qnL (mul_nonneg n0 (by linarith))
  have m3 := mul_le_mul_of_nonneg_left Llow (mul_nonneg (mul_nonneg (mul_nonneg nw q0) n0) K0)
  have m4 := mul_le_mul_of_nonneg_left pay w0
  have en : a = 1 - n := by linarith
  rw [en] at m4
  linear_combination m1 + m2 + m3 + m4

set_option maxHeartbeats 400000 in
/-- NEXT-GROWTH: the improved monotone product on the way up -/
theorem ps_growth {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (hP : Pp a b (dens φ) t ≤ 0.72 * (1 - a)) (hq : 0.18 ≤ Qp a b (dens φ) t) (Z0 : 0 < ps_Z a b (dens φ) t) :
    sl b (dens φ) t < 1 - a ∧
    ∃ d, HasDerivAt (fun y => (1 - a) * log (ps_Z a b (dens φ) y) + b * log (Qp a b (dens φ) y)
      + log (1 - Qp a b (dens φ) y / (2.2:ℝ) ^ (1 - a)) - (1 - a) * ps_G (Qp a b (dens φ) y)) d t ∧ 0 ≤ d := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have P12 : Pp a b (dens φ) t ≤ 0.12 := by linarith
  obtain ⟨V, V0, V2, hM, hV⟩ := ps_V22 hb hab hs p t (by linarith) n1 P12
  set C := (2.2:ℝ) ^ (1 - a) with hC
  obtain ⟨C1, C2⟩ := ps_C (a := a) (by linarith) n1
  rw [← hC] at C1 C2
  set q := Qp a b (dens φ) t with hqd
  set w := sl b (dens φ) t with hwd
  set u := sl a (dens φ) t with hud
  set P := Pp a b (dens φ) t with hPd
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have u1 : u < 1 := H.u1
  have wu : w ≤ u := H.wu
  have q5 : q ≤ 1 / 2 := by
    have h2 : q ≤ 1 / min (4 ^ a) 2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rwa [min_eq_right h4] at h2
  have q0 : 0 < q := H.Q0
  have wn : w ≤ 0.936 * (1 - a) := by
    have h2 : w ≤ P * (u / q) ^ (b / a) := H.wP
    have ba : b / a ≤ 13 / 85 := (div_le_iff₀ a0).2 (by linarith)
    have u0 : 0 ≤ u := w0.le.trans wu
    have h3 : (u / q) ^ (b / a) ≤ (0.18:ℝ)⁻¹ ^ ((13:ℝ) / 85) := by
      have h4 : u / q ≤ (0.18:ℝ)⁻¹ := by
        rw [div_le_iff₀ q0, inv_mul_eq_div, le_div_iff₀ (by norm_num)]; linarith
      exact (rpow_le_rpow (div_nonneg u0 q0.le) h4 (div_nonneg hb.le a0.le)).trans
        (rpow_le_rpow_of_exponent_le (by norm_num) ba)
    have h5 : (0.18:ℝ)⁻¹ ^ ((13:ℝ) / 85) ≤ 1.3 := by
      have h : ((0.18:ℝ)⁻¹ ^ ((13:ℝ) / 85)) ^ (85:ℕ) ≤ 1.3 ^ (85:ℕ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num), show (13:ℝ) / 85 * ((85:ℕ):ℝ) = ((13:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have := mul_le_mul hP (h3.trans h5) (rpow_nonneg (div_nonneg u0 q0.le) _) (by linarith : 0 ≤ 0.72 * (1 - a))
    linarith
  have wlt : w < 1 - a := by linarith
  refine ⟨wlt, ?_⟩
  have w14 : w ≤ 0.141 := by linarith
  -- bounds for `V`
  have vneg : V - 3 * (1 - w) ≤ 0 := by linarith
  have Pterm : P * (V - 3 * (1 - u)) * V ^ (-(1 - b)) ≤ P * V ^ b := by
    have e : V * V ^ (-(1 - b)) = V ^ b := by
      conv_lhs => lhs; rw [← rpow_one V]
      rw [← rpow_add V0]; ring_nf
    rw [← e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) P0.le) (rpow_nonneg V0.le _)
  have Vb : V ^ b ≤ 1.126 := by
    refine (rpow_le_rpow V0.le V2.le hb.le).trans ((rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : b ≤ 0.15)).trans ?_)
    have := (ps_C (a := 0.85) (by norm_num) (by norm_num)).2
    rwa [show (1:ℝ) - 0.85 = 0.15 by norm_num] at this
  have PVb : P * V ^ b ≤ P * 1.126 := mul_le_mul_of_nonneg_left Vb P0.le
  have low : ∀ c B : ℝ, 0 < B → V ≤ B → B ^ (1 - a) ≤ c⁻¹ → 0 < c →
      q * (V - 3 * (1 - w)) * V ^ (-(1 - a)) ≤ q * (V - 3 * (1 - w)) * c := by
    intro c B B0 VB h c0
    refine mul_le_mul_of_nonpos_left ?_ (mul_nonpos_of_nonneg_of_nonpos q0.le vneg)
    have h1 := (rpow_le_rpow V0.le VB (by linarith : 0 ≤ 1 - a)).trans h
    rw [rpow_neg V0.le]
    have := inv_anti₀ (rpow_pos_of_pos V0 (1 - a)) h1
    rwa [inv_inv] at this
  have V65 : V ≤ 2.065 := by
    have h1 := low 0.888 2.2 (by norm_num) V2.le (le_trans (show (2.2:ℝ) ^ (1 - a) ≤ 1.126 from C2) (by norm_num)) (by norm_num)
    have h2 : V * (1 - 0.888 * q) ≤ 2.065 * (1 - 0.888 * q) := by
      have m1 := mul_le_mul_of_nonneg_left (show (0.859:ℝ) ≤ 1 - w by linarith) q0.le
      have P7 : P ≤ 0.108 := by linarith
      linarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have Vup : V * (1 - 0.89 * q) ≤ 2 - 2.67 * q + 2.67 * q * w + 1.126 * P := by
    have h1 := low 0.89 2.065 (by norm_num) V65 (by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_
      have h : ((2.065:ℝ) ^ (0.15:ℝ)) ^ (20:ℕ) ≤ (0.89⁻¹) ^ (20:ℕ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num), show (0.15:ℝ) * ((20:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h) (by norm_num)
    linarith
  have P146 : 1.126 * P ≤ 0.006 + 1.65 * w := by
    have h1 : P * (2 * P) ^ (b / (1 - b)) ≤ w := H.Pw
    have m0 : 0 < 1 - b := by linarith
    have h2 : P * 2 ^ b ≤ w ^ (1 - b) := by
      have h3 := rpow_le_rpow (mul_nonneg P0.le (rpow_nonneg (by linarith) _)) h1 m0.le
      have e : (P * (2 * P) ^ (b / (1 - b))) ^ (1 - b) = P * 2 ^ b := by
        rw [mul_rpow P0.le (rpow_nonneg (by linarith) _), ← rpow_mul (by linarith),
          show b / (1 - b) * (1 - b) = b by field_simp, mul_rpow zero_le_two P0.le]
        rw [mul_left_comm, ← rpow_add P0, show 1 - b + b = 1 by ring, rpow_one, mul_comm]
      rwa [e] at h3
    have h4 : P ≤ w * (2 * w) ^ (-b) := by
      have e : w * (2 * w) ^ (-b) * 2 ^ b = w ^ (1 - b) := by
        rw [mul_rpow zero_le_two w0.le, rpow_neg zero_le_two, rpow_sub w0, rpow_one, rpow_neg w0.le]
        have := rpow_pos_of_pos (two_pos (α := ℝ)) b
        field_simp
      exact le_of_mul_le_mul_right (h2.trans_eq e.symm) (rpow_pos_of_pos two_pos b)
    have h5 : (2 * w) ^ (-b) ≤ (2 * w) ^ (-(0.13:ℝ)) :=
      rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (neg_le_neg b13)
    have h6 : w * (2 * w) ^ (-(0.13:ℝ)) = 2 ^ (-(0.13:ℝ)) * w ^ (0.87:ℝ) := by
      rw [mul_rpow zero_le_two w0.le, show (0.87:ℝ) = 1 + -0.13 by norm_num, rpow_add w0, rpow_one]; ring
    have c1 : (2:ℝ) ^ (-(0.13:ℝ)) ≤ 0.915 := by
      have h : ((2:ℝ) ^ (-(0.13:ℝ))) ^ (100:ℕ) ≤ 0.915 ^ (100:ℕ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num), show -(0.13:ℝ) * ((100:ℕ):ℝ) = -((13:ℕ):ℝ) by norm_num,
          rpow_neg zero_le_two, rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have c2 : (0.01:ℝ) ^ (0.87:ℝ) ≤ 0.0183 := by
      have h : ((0.01:ℝ) ^ (0.87:ℝ)) ^ (100:ℕ) ≤ 0.0183 ^ (100:ℕ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num), show (0.87:ℝ) * ((100:ℕ):ℝ) = ((87:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have t1 := ad_tan_le (y := w) (c := 0.01) (r := 0.87) w0 (by norm_num) (by norm_num) (by norm_num)
    have t2 : w ^ (0.87:ℝ) ≤ 0.0183 * (1 + 0.87 * (w / 0.01 - 1)) :=
      t1.trans (mul_le_mul_of_nonneg_right c2 (by
        have : 0 ≤ w / 0.01 := div_nonneg w0.le (by norm_num)
        linarith))
    have t3 := h4.trans ((mul_le_mul_of_nonneg_left h5 w0.le).trans (h6.le.trans
      (mul_le_mul c1 t2 (rpow_nonneg w0.le _) (by norm_num))))
    have e9 : (0.915:ℝ) * (0.0183 * (1 + 0.87 * (w / 0.01 - 1))) = 0.002176785 + 1.4567715 * w := by ring
    rw [e9] at t3
    linarith
  -- the size bias with `K = max(V,1)^n`
  set V' := max V 1 with hV'
  have V'1 : 1 ≤ V' := le_max_right _ _
  have V'0 : 0 < V' := zero_lt_one.trans_le V'1
  have V'2 : V' ≤ 2.2 := max_le V2.le (by norm_num)
  set K := V' ^ (1 - a) with hK
  have K1 : 1 ≤ K := one_le_rpow V'1 (by linarith)
  have KC : K ≤ C := rpow_le_rpow V'0.le V'2 (by linarith)
  have hM' : Mt (dens φ) 1 t ≤ K * Mt (dens φ) a t :=
    hM.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow V0.le (le_max_left _ _) (by linarith))
      (ps_Mj_pos hb hab hs p t (by linarith) (by linarith)).le)
  obtain ⟨d, hd, le⟩ := ps_dZ hb hab hs p t (by linarith) n1 bn P12 (K := K) (by linarith) KC hM'
  change (-b + ps_Tq a q * (1 - w)) * ps_Z a b (dens φ) t + 0.06 * ps_Tq a q * P * w
    + ps_Z a b (dens φ) t * (1 - w) * (q / (K - q) - ps_Tq a q) ≤ d at le
  -- the logarithm
  set V0' := (2 - 2.67 * q) / (1 - 0.89 * q) with hV0
  have p1 : 0 < 1 - 0.89 * q := by linarith
  have p2 : 0 < 2 - 2.67 * q := by linarith
  have V00 : 0 < V0' := div_pos p2 p1
  have V01 : 1 ≤ V0' := (one_le_div p1).2 (by linarith)
  set L := log (2.2 / V') with hL
  have L0 : 0 ≤ L := log_nonneg ((one_le_div V'0).2 V'2)
  set h0 := log (2.2 * (1 - 0.89 * q) / (2 - 2.67 * q)) with hh0
  have Llow : h0 - (0.006 + (1.65 + 2.67 * q) * w) / (2 - 2.67 * q) ≤ L := by
    have e : L = h0 - log (V' / V0') := by
      have : 2.2 * (1 - 0.89 * q) / (2 - 2.67 * q) = 2.2 / V0' := by rw [hV0, div_div_eq_mul_div]
      rw [hL, hh0, this, log_div (by norm_num) V'0.ne', log_div (by norm_num) V00.ne', log_div V'0.ne' V00.ne']; ring
    have le1 : log (V' / V0') ≤ (0.006 + (1.65 + 2.67 * q) * w) / (2 - 2.67 * q) := by
      have rhs0 : 0 ≤ (0.006 + (1.65 + 2.67 * q) * w) / (2 - 2.67 * q) :=
        div_nonneg (by have := mul_nonneg (show 0 ≤ 1.65 + 2.67 * q by linarith) w0.le; linarith) p2.le
      rcases le_total V 1 with h | h
      · rw [hV', max_eq_right h]
        exact (log_nonpos (div_nonneg zero_le_one V00.le) ((div_le_one V00).2 V01)).trans rhs0
      · rw [hV', max_eq_left h]
        refine (log_le_sub_one_of_pos (div_pos V0 V00)).trans ?_
        have e2 : V / V0' - 1 = (V * (1 - 0.89 * q) - (2 - 2.67 * q)) / (2 - 2.67 * q) := by
          have := p1.ne'; have := p2.ne'
          rw [hV0]; field_simp
        rw [e2]
        exact div_le_div_of_nonneg_right (by linarith) p2.le
    linarith
  set T := ps_Tq a q with hT
  have Cq : 0 < C - q := by linarith
  have T0 : 0 < T := div_pos q0 Cq
  have gq : 0 < 1.126 - q := by linarith
  set K1c := 1.126 / (1.126 - q) ^ 2 with hK1c
  have K1c0 : 0 ≤ K1c := div_nonneg (by norm_num) (sq_nonneg _)
  have X : q * (1 - a) * L * K1c ≤ q / (K - q) - T := by
    have Kq : 0 < K - q := by linarith
    have ck : (1 - a) * K * L ≤ C - K := by
      have e : C = K * exp ((1 - a) * L) := by
        rw [hC, hK, hL, rpow_def_of_pos (by norm_num : (0:ℝ) < 2.2), rpow_def_of_pos V'0, ← exp_add,
          log_div (by norm_num) V'0.ne']
        ring_nf
      have := mul_le_mul_of_nonneg_left (add_one_le_exp ((1 - a) * L)) (show 0 ≤ K by linarith)
      linear_combination this - e
    have e1 : q / (K - q) - T = q * (C - K) / ((K - q) * (C - q)) := by
      have := Kq.ne'; have := Cq.ne'
      change q / (K - q) - q / (C - q) = _
      field_simp; ring
    have h1 : C / (C - q) ≤ K / (K - q) := by
      rw [div_le_div_iff₀ Cq Kq]; linarith [mul_le_mul_of_nonneg_left KC q0.le]
    have h2 : K1c ≤ C / (C - q) ^ 2 := by
      rw [hK1c, div_le_div_iff₀ (pow_pos gq 2) (pow_pos Cq 2)]
      have : 0 ≤ (1.126 - C) * (1.126 * C - q ^ 2) := by
        refine mul_nonneg (sub_nonneg.2 C2) (sub_nonneg.2 ?_)
        have := pow_le_pow_left₀ q0.le q5 2
        norm_num at this; linarith
      linear_combination this
    have qnL : 0 ≤ q * (1 - a) * L := mul_nonneg (mul_nonneg q0.le (by linarith)) L0
    calc q * (1 - a) * L * K1c ≤ q * (1 - a) * L * (C / (C - q) ^ 2) := mul_le_mul_of_nonneg_left h2 qnL
      _ = q * (1 - a) * L / (C - q) * (C / (C - q)) := by field_simp
      _ ≤ q * (1 - a) * L / (C - q) * (K / (K - q)) := mul_le_mul_of_nonneg_left h1 (div_nonneg qnL Cq.le)
      _ = q * ((1 - a) * K * L) / ((K - q) * (C - q)) := by field_simp
      _ ≤ q * (C - K) / ((K - q) * (C - q)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ck q0.le) (mul_pos Kq Cq).le
      _ = q / (K - q) - T := e1.symm
  -- derivative
  have dq : HasDerivAt (Qp a b (dens φ)) (q * (1 - a - w)) t := (PQ_deriv hb hab hs p t).2.1
  have C0 : 0 < C := by linarith
  have e : 0 < 1 - q / C := sub_pos.2 ((div_lt_one C0).2 (by linarith))
  have dG := (ps_G_deriv (q := q) q0 (by linarith)).comp t dq
  have h := ((((hd.log Z0.ne').const_mul (1 - a)).add ((dq.log q0.ne').const_mul b)).add
    (((dq.div_const C).const_sub 1).log e.ne')).sub (dG.const_mul (1 - a))
  refine ⟨_, h, ?_⟩
  set Z := ps_Z a b (dens φ) t with hZ
  have d1 : -b + T * (1 - w) + (1 - w) * (q / (K - q) - T) ≤ d / Z := by
    rw [le_div_iff₀ Z0]
    have : 0 ≤ 0.06 * T * P * w := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) T0.le) P0.le) w0.le
    linear_combination le + this
  have e2 : -(q * (1 - a - w) / C) / (1 - q / C) = -(T * (1 - a - w)) := by
    have := Cq.ne'
    change _ = -(q / (C - q) * (1 - a - w))
    field_simp
  have e3 : q * (1 - a - w) / q = 1 - a - w := by have := q0.ne'; field_simp
  have eE : ps_E q = K1c * (h0 - 0.006 / (2 - 2.67 * q)) := rfl
  change 0 ≤ (1 - a) * (d / Z) + b * (q * (1 - a - w) / q) + -(q * (1 - a - w) / C) / (1 - q / C)
    - (1 - a) * (ps_E q * (q * (1 - a - w)))
  rw [e2, e3, eE]
  have aT : q / (1.126 - q) ≤ T := div_le_div_of_nonneg_left q0.le Cq (by linarith)
  have wn' : w ≤ 1 - a := wlt.le
  have pay := ps_pay (n := 1 - a) (a := a) (b := b) (T := T) hq (show q ≤ 0.5 by linarith) w0.le wn' n1 (by linarith) b13 aT
  refine ps_gfin (a := a) (X := q / (K - q) - T) (L := L) (c := (1.65 + 2.67 * q) / (2 - 2.67 * q)) rfl w0.le wn'
    (by linarith) q0.le K1c0 L0 d1 X (le_of_eq_of_le ?_ Llow) pay
  ring
end
end Smol1
