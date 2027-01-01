import Pos.S07j

/-! UPPER-EDGE-93, section 3: the turn and first passage (PAPER.md 7486-7562). -/
namespace Smol1
open Real Set MeasureTheory Filter Topology

noncomputable section

/-- `Psi_n(v)` -/
def s07_Ps (n v : ℝ) : ℝ := n * (log n - log v) + (1 - n) * (log (1 - n) - log (1 - v))

lemma s07_Ps_mono {m W v : ℝ} (m0 : 0 < m) (mW : m ≤ W) (Wv : W ≤ v) (v1 : v < 1) : s07_Ps m W ≤ s07_Ps m v := by
  have W0 : 0 < W := m0.trans_le mW
  have v0 : 0 < v := W0.trans_le Wv
  have W1 : 0 < 1 - W := by linarith
  have v1' : 0 < 1 - v := by linarith
  have a := log_le_sub_one_of_pos (div_pos v0 W0)
  have b := log_le_sub_one_of_pos (div_pos v1' W1)
  rw [log_div v0.ne' W0.ne'] at a
  rw [log_div v1'.ne' W1.ne'] at b
  have a' : m * (log v - log W) ≤ m * (v / W - 1) := mul_le_mul_of_nonneg_left a m0.le
  have b' : (1 - m) * (log (1 - v) - log (1 - W)) ≤ (1 - m) * ((1 - v) / (1 - W) - 1) :=
    mul_le_mul_of_nonneg_left b (by linarith)
  have key : (1 - m) * ((1 - v) / (1 - W) - 1) + m * (v / W - 1) ≤ 0 := by
    have e : (1 - m) * ((1 - v) / (1 - W) - 1) + m * (v / W - 1)
        = -((v - W) * (W - m) / (W * (1 - W))) := by
      have := W0.ne'; have := W1.ne'; field_simp; ring
    rw [e, neg_nonpos]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg W0.le W1.le)
  unfold s07_Ps
  linarith

lemma s07_Ps_n {n m v : ℝ} (n0 : 0 < n) (nm : n ≤ m) (mv : m ≤ v) (v1 : v < 1) : s07_Ps m v ≤ s07_Ps n v := by
  have m0 : 0 < m := n0.trans_le nm
  have v0 : 0 < v := m0.trans_le mv
  have v1' : 0 < 1 - v := by linarith
  have m1 : 0 < 1 - m := by linarith
  have n1 : 0 < 1 - n := by linarith
  have a := one_sub_inv_le_log_of_pos (div_pos n0 m0)
  have b := one_sub_inv_le_log_of_pos (div_pos n1 m1)
  rw [log_div n0.ne' m0.ne', inv_div] at a
  rw [log_div n1.ne' m1.ne', inv_div] at b
  have a' := mul_le_mul_of_nonneg_left a n0.le
  have b' := mul_le_mul_of_nonneg_left b n1.le
  have e1 : n * (1 - m / n) = n - m := by have := n0.ne'; field_simp
  have e2 : (1 - n) * (1 - (1 - m) / (1 - n)) = m - n := by have := n1.ne'; field_simp; ring
  have c1 : log m - log v ≤ 0 := sub_nonpos.2 (log_le_log m0 mv)
  have c2 : 0 ≤ log (1 - m) - log (1 - v) := sub_nonneg.2 (log_le_log v1' (by linarith))
  have d := mul_nonneg (sub_nonneg.2 nm) (show 0 ≤ (log (1 - m) - log (1 - v)) - (log m - log v) by linarith)
  unfold s07_Ps
  linarith

/-- COMMON-TURN (3): `q <= K exp(-Psi_n(w))` from the last crossing of `n` -/
lemma s07_psi {a b K : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t : ℝ) (wn : 1 - a < sl b (dens φ) t) (qK : ∀ x, Qp a b (dens φ) x ≤ K) :
    Qp a b (dens φ) t ≤ K * exp (-s07_Ps (1 - a) (sl b (dens φ) t)) := by
  set n := 1 - a with hn
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n' : 0 < n := by linarith
  set w := sl b (dens φ) with hw
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨d, hd, _⟩ := ps_dw hb hab hs p x
    exact hd.continuousAt
  have w1 : ∀ x, 0 < w x ∧ w x < 1 := fun x => by
    obtain ⟨_, _, _, h0, h1⟩ := ps_dw hb hab hs p x
    exact ⟨h0, h1⟩
  obtain ⟨_, left⟩ := ps_left hb hab hs p
  obtain ⟨s, st, Ps⟩ := left (n / 2) (by linarith) t
  have ws : w s ≤ n := by
    have := s07_w129 hb hab hs h h' p s
    rw [← hw] at this
    linarith
  set S := {x | x ∈ Icc s t ∧ w x ≤ n} with hS
  have ne : S.Nonempty := ⟨s, ⟨le_rfl, st⟩, ws⟩
  have bd : BddAbove S := ⟨t, fun x hx => hx.1.2⟩
  have cl : IsClosed S := isClosed_Icc.inter (isClosed_le cw continuous_const)
  have mem := cl.csSup_mem ne bd
  set x0 := sSup S with hx0
  have x0t : x0 < t := lt_of_le_of_ne mem.1.2 fun e => by
    have := mem.2; rw [e] at this; linarith
  have after : ∀ x ∈ Ioc x0 t, n < w x := by
    intro x hx
    by_contra c
    have : x ≤ x0 := le_csSup bd ⟨⟨mem.1.1.trans hx.1.le, hx.2⟩, not_lt.1 c⟩
    linarith [hx.1]
  have wx0 : w x0 = n := by
    refine le_antisymm mem.2 ?_
    have lim : Tendsto w (𝓝[>] x0) (𝓝 (w x0)) := (cw.tendsto x0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT x0t] with x hx using (after x hx).le
  have ge : ∀ x ∈ Icc x0 t, n ≤ w x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with e | c
    · rw [← e, wx0]
    · exact (after x ⟨c, hx.2⟩).le
  have anti : AntitoneOn (fun x => log (Qp a b (dens φ) x) + s07_Ps n (w x)) (Icc x0 t) := by
    have d : ∀ x, ∃ d, HasDerivAt (fun x => log (Qp a b (dens φ) x) + s07_Ps n (w x)) d x ∧ (x ∈ Icc x0 t → d ≤ 0) := by
      intro x
      obtain ⟨dw, hd, le, h0, h1⟩ := ps_dw hb hab hs p x
      rw [← hw] at hd le h0 h1
      have q0 := (adm hb hab hs p x).Q0
      have l1 := ((PQ_deriv hb hab hs p x).2.1).log q0.ne'
      have l2 := ((hd.log h0.ne').const_sub (log n)).const_mul n
      have l3 := (((hd.const_sub 1).log (sub_pos.2 h1).ne').const_sub (log (1 - n))).const_mul (1 - n)
      have key := l1.add (l2.add l3)
      refine ⟨_, key, fun hx => ?_⟩
      have nw := ge x hx
      have l0 : 0 < 1 - w x := sub_pos.2 h1
      have e : Qp a b (dens φ) x * (1 - a - sl b (dens φ) x) / Qp a b (dens φ) x = n - w x := by
        rw [mul_div_cancel_left₀ _ q0.ne', ← hn, ← hw]
      have e2 : n * -(dw / w x) + (1 - n) * -(-dw / (1 - w x)) = (w x - n) * (dw / (w x * (1 - w x))) := by
        have := h0.ne'; have := l0.ne'; field_simp <;> ring
      have e3 : dw / (w x * (1 - w x)) ≤ 1 := by
        rw [div_le_one (mul_pos h0 l0)]; exact le
      have := mul_le_mul_of_nonneg_left e3 (sub_nonneg.2 nw)
      rw [e, e2]
      linarith
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => ((d x).choose_spec.1).continuousAt.continuousWithinAt)
      (fun x _ => ((d x).choose_spec.1).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [((d x).choose_spec.1).deriv]
    exact (d x).choose_spec.2 (interior_subset hx)
  have key := anti ⟨le_rfl, x0t.le⟩ ⟨x0t.le, le_rfl⟩ x0t.le
  simp only at key
  have z : s07_Ps n (w x0) = 0 := by rw [wx0]; unfold s07_Ps; ring
  have q0 := (adm hb hab hs p x0).Q0
  have qt := (adm hb hab hs p t).Q0
  have K0 : 0 < K := q0.trans_le (qK x0)
  have lq := log_le_log q0 (qK x0)
  rw [← log_le_log_iff qt (mul_pos K0 (exp_pos _)), log_mul K0.ne' (exp_pos _).ne', log_exp]
  linarith

/-- `f(v) = .444 exp(-Psi_.07(v))` -/
def s07_f (v : ℝ) : ℝ := 0.444 * exp (-s07_Ps 0.07 v)

def s07_f' (v : ℝ) : ℝ := s07_f v * ((0.07 - v) / (v * (1 - v)))

lemma s07_f_d {v : ℝ} (v0 : 0 < v) (v1 : v < 1) : HasDerivAt s07_f (s07_f' v) v := by
  have l0 : (1:ℝ) - v ≠ 0 := by linarith
  have l2 := ((hasDerivAt_log v0.ne').const_sub (log 0.07)).const_mul 0.07
  have l3 := ((((hasDerivAt_id v).const_sub 1).log l0).const_sub (log (1 - 0.07))).const_mul (1 - 0.07)
  have := ((l2.add l3).neg.exp).const_mul 0.444
  refine this.congr_deriv ?_
  unfold s07_f' s07_f s07_Ps
  have := v0.ne'
  simp only [id, Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

lemma s07_f'_anti : AntitoneOn s07_f' (Icc 0.07 0.9) := by
  have d : ∀ v ∈ Icc (0.07:ℝ) 0.9, HasDerivAt s07_f' (-(s07_f v * (0.07 * 0.93)) / (v ^ 2 * (1 - v) ^ 2)) v := by
    intro v hv
    have v0 : 0 < v := by linarith [hv.1]
    have v1 : v < 1 := by linarith [hv.2]
    have l0 : (1:ℝ) - v ≠ 0 := by linarith
    have den := (hasDerivAt_id v).mul ((hasDerivAt_id v).const_sub 1)
    have := (s07_f_d v0 v1).mul (((hasDerivAt_id v).const_sub 0.07).div den (mul_ne_zero v0.ne' l0))
    refine this.congr_deriv ?_
    unfold s07_f'
    have := v0.ne'
    simp only [id, Pi.mul_apply, Pi.div_apply]
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun v hv => (d v hv).continuousAt.continuousWithinAt)
    (fun v hv => (d v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
  rw [(d v (interior_subset hv)).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have : 0 < s07_f v := mul_pos (by norm_num) (exp_pos _)
  linarith

/-- `W(P) = P (2P)^(7/93)` -/
def s07_Wc (P : ℝ) : ℝ := P * (2 * P) ^ ((7:ℝ) / 93)

lemma s07_Wc_mono {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) : s07_Wc x ≤ s07_Wc y :=
  mul_le_mul xy (rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (rpow_nonneg (by linarith) _) (by linarith)

/-- `.1866 < W(.20)` and the values at `.1866` -/
lemma s07_W2 : 0.1866 ≤ s07_Wc 0.2 ∧ s07_Wc 0.2 ≤ 0.2 ∧ 0.286 ≤ s07_Wc 0.3 ∧ s07_Wc 0.3 ≤ 0.3 := by
  have up : ∀ x : ℝ, 0 < x → x ≤ 0.5 → s07_Wc x ≤ x := fun x x0 x1 => by
    have := rpow_le_one (z := (7:ℝ) / 93) (show (0:ℝ) ≤ 2 * x by linarith) (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left this x0.le
    unfold s07_Wc; linarith
  have lo : ∀ x y c : ℝ, 0 < x → -(0.069:ℝ) ≤ (7 / 93) * log (2 * x) → c ≤ x * 0.933326 → 0 ≤ y → c ≤ s07_Wc x := by
    intro x y c x0 l hc _
    have e : (0.933326:ℝ) ≤ (2 * x) ^ ((7:ℝ) / 93) := by
      rw [rpow_def_of_pos (by linarith)]
      refine le_trans ?_ (exp_le_exp.2 (show -0.069 ≤ log (2 * x) * (7 / 93) by linarith))
      have := (abs_le.1 (exp_bound (x := -0.069) (by rw [abs_of_nonpos (by norm_num)]; norm_num) (n := 5) (by norm_num))).1
      rw [abs_of_nonpos (show (-0.069:ℝ) ≤ 0 by norm_num)] at this
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    exact hc.trans (mul_le_mul_of_nonneg_left e x0.le)
  have l4 : -(0.069:ℝ) ≤ (7 / 93) * log (2 * 0.2) := by
    have l : -0.9163 ≤ log (0.4:ℝ) := by
      have L := s07_logs
      have := (s07_log (x := 0.2) (by norm_num [abs_of_nonneg]) 10).1
      have e : (0.4:ℝ) = (1 - 0.2) * (1 / 2) := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num), one_div, log_inv]
      have := log_two_lt_d9
      norm_num [Finset.sum_range_succ, abs_of_nonneg] at *
      linarith
    rw [show (2:ℝ) * 0.2 = 0.4 by norm_num]; linarith
  have h3 : 0.286 ≤ s07_Wc 0.3 := by
    have L := s07_logs
    have l : -(0.51083:ℝ) ≤ log 0.6 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := L
      exact h13
    have e : (0.961:ℝ) ≤ (2 * 0.3) ^ ((7:ℝ) / 93) := by
      rw [show (2:ℝ) * 0.3 = 0.6 by norm_num, rpow_def_of_pos (by norm_num)]
      have := add_one_le_exp (log 0.6 * (7 / 93))
      linarith
    have := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 0.3 by norm_num)
    unfold s07_Wc; linarith
  exact ⟨lo 0.2 0 _ (by norm_num) l4 (by norm_num) le_rfl, up _ (by norm_num) (by norm_num),
    h3, up _ (by norm_num) (by norm_num)⟩

lemma s07_f1866 : 0.40 ≤ s07_f 0.1866 ∧ s07_f 0.1866 ≤ 0.421 := by
  have l1 : 0.98 ≤ log (0.1866 / 0.07) ∧ log (0.1866 / 0.07) ≤ 0.981 := by
    have e : (0.1866:ℝ) / 0.07 = (1 - (-(233 / 700))) * 2 := by norm_num
    rw [e, log_mul (by norm_num) two_ne_zero]
    have u := s07_log (x := -(233 / 700)) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 10
    have := log_two_lt_d9
    have := log_two_gt_d9
    rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 233 / 700 by norm_num)] at u
    norm_num [Finset.sum_range_succ] at u ⊢
    constructor <;> linarith [u.1, u.2]
  have l2 : 0.1339 ≤ log (0.93 / 0.8134) ∧ log (0.93 / 0.8134) ≤ 0.1340 := by
    have e : (0.93:ℝ) / 0.8134 = (8134 / 9300)⁻¹ := by norm_num
    have e2 : (8134:ℝ) / 9300 = 1 - 1166 / 9300 := by norm_num
    rw [e, log_inv, e2]
    have u := s07_log (x := 1166 / 9300) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 8
    rw [abs_of_nonneg (show (0:ℝ) ≤ 1166 / 9300 by norm_num)] at u
    norm_num [Finset.sum_range_succ] at u ⊢
    constructor <;> linarith [u.1, u.2]
  have ePs : -s07_Ps 0.07 0.1866 = 0.07 * log (0.1866 / 0.07) - 0.93 * log (0.93 / 0.8134) := by
    unfold s07_Ps
    rw [show (1:ℝ) - 0.07 = 0.93 by norm_num, show (1:ℝ) - 0.1866 = 0.8134 by norm_num,
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
    ring
  have lo : -0.085 ≤ -s07_Ps 0.07 0.1866 := by rw [ePs]; linarith [l1.1, l2.2]
  have hi : -s07_Ps 0.07 0.1866 ≤ -0.0543 := by rw [ePs]; linarith [l1.2, l2.1]
  unfold s07_f
  constructor
  · have := exp_le_exp.2 lo
    have := add_one_le_exp (-0.085:ℝ)
    linarith
  · have := exp_le_exp.2 hi
    have := (abs_le.1 (exp_bound (x := -0.0543) (by rw [abs_of_nonpos (by norm_num)]; norm_num) (n := 3) (by norm_num))).2
    rw [abs_of_nonpos (show (-0.0543:ℝ) ≤ 0 by norm_num)] at this
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith

/-- the tangent: `f(W(P)) <= .481 - .30 P` on `[.20, .30]` -/
lemma s07_tangent {P : ℝ} (P0 : 0.2 ≤ P) (P1 : P ≤ 0.3) : s07_f (s07_Wc P) ≤ 0.481 - 0.30 * P := by
  have W := s07_W2
  have rng : ∀ x ∈ Icc (0.2:ℝ) 0.3, 0.1866 ≤ s07_Wc x ∧ s07_Wc x ≤ 0.3 := fun x hx =>
    ⟨W.1.trans (s07_Wc_mono (by norm_num) hx.1), (s07_Wc_mono (by linarith [hx.1]) hx.2).trans W.2.2.2⟩
  have d : ∀ x ∈ Icc (0.2:ℝ) 0.3, HasDerivAt (fun x => s07_f (s07_Wc x) + 0.30 * x)
      (s07_f' (s07_Wc x) * ((100 / 93) * (2 * x) ^ ((7:ℝ) / 93)) + 0.30) x := by
    intro x hx
    have x0 : 0 < x := by linarith [hx.1]
    have x2 : (2:ℝ) * x ≠ 0 := by linarith
    have dW : HasDerivAt s07_Wc ((100 / 93) * (2 * x) ^ ((7:ℝ) / 93)) x := by
      have := (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul 2).rpow_const (p := (7:ℝ) / 93) (Or.inl x2))
      refine this.congr_deriv ?_
      simp only [id]
      rw [rpow_sub_one x2]
      have := x0.ne'
      field_simp
      ring
    have r := rng x hx
    have := ((s07_f_d (v := s07_Wc x) (by linarith [r.1]) (by linarith [r.2])).comp x dW).add
      ((hasDerivAt_id x).const_mul 0.30)
    refine this.congr_deriv ?_
    ring
  have anti : AntitoneOn (fun x => s07_f (s07_Wc x) + 0.30 * x) (Icc 0.2 0.3) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(d x hx').deriv]
    have r := rng x hx'
    have f'1 : s07_f' (s07_Wc x) ≤ s07_f' 0.1866 :=
      s07_f'_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith [r.1], by linarith [r.2]⟩ r.1
    have f'2 : s07_f' 0.1866 ≤ -0.30 := by
      have := s07_f1866.1
      unfold s07_f'
      have e : ((0.07:ℝ) - 0.1866) / (0.1866 * (1 - 0.1866)) ≤ -0.76 := by norm_num
      have f0 : 0 ≤ s07_f 0.1866 := by linarith
      have := mul_le_mul_of_nonneg_left e f0
      linarith
    have W1 : 1 ≤ (100 / 93) * (2 * x) ^ ((7:ℝ) / 93) := by
      have e : (0.933:ℝ) ≤ (2 * x) ^ ((7:ℝ) / 93) := by
        have a : (0.933:ℝ) ≤ (2 * 0.2) ^ ((7:ℝ) / 93) := by
          have h1 := W.1
          unfold s07_Wc at h1
          linarith
        exact a.trans (rpow_le_rpow (by norm_num) (by linarith [hx'.1]) (by norm_num))
      linarith
    have := mul_le_mul_of_nonpos_left W1 (show s07_f' (s07_Wc x) ≤ 0 by linarith)
    linarith
  have key := anti ⟨le_rfl, by norm_num⟩ ⟨P0, P1⟩ P0
  simp only at key
  have f2 : s07_f (s07_Wc 0.2) ≤ 0.421 := by
    have a : AntitoneOn s07_f (Icc 0.1 0.9) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun v hv => (s07_f_d (by linarith [hv.1]) (by linarith [hv.2])).continuousAt.continuousWithinAt)
        (fun v hv => by
          have hv' := interior_subset hv
          exact (s07_f_d (by linarith [hv'.1]) (by linarith [hv'.2])).differentiableAt.differentiableWithinAt)
        fun v hv => ?_
      have hv' := interior_subset hv
      rw [(s07_f_d (by linarith [hv'.1]) (by linarith [hv'.2])).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (exp_pos _).le)
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hv'.1]) (mul_nonneg (by linarith [hv'.1]) (by linarith [hv'.2])))
    exact (a ⟨by norm_num, by norm_num⟩ ⟨by linarith [W.1], by linarith [W.2.1]⟩ W.1).trans s07_f1866.2
  linarith

/-- `Q(2.058 + A(1 - 2Q/N))` increases in `Q` -/
lemma s07_mono {q Q A N : ℝ} (q0 : 0 ≤ q) (qQ : q ≤ Q) (Q1 : Q ≤ 0.444) (A0 : 0 ≤ A) (A1 : A ≤ 0.97)
    (N0 : 0.959 ≤ N) : q * (2.058 + A * (1 - 2 * q / N)) ≤ Q * (2.058 + A * (1 - 2 * Q / N)) := by
  have N' : 0 < N := by linarith
  have e : Q * (2.058 + A * (1 - 2 * Q / N)) - q * (2.058 + A * (1 - 2 * q / N))
      = (Q - q) * (2.058 + A - 2 * A * (Q + q) / N) := by
    have := N'.ne'; field_simp; ring
  have a : 2 * A * (Q + q) / N ≤ 2 * A := by
    rw [div_le_iff₀ N']
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have := mul_nonneg (sub_nonneg.2 qQ) (show 0 ≤ 2.058 + A - 2 * A * (Q + q) / N by linarith)
  linarith

/-- a concave quadratic is above `d` if it is at both ends -/
lemma s07_conc {c0 c1 d l r P : ℝ} (c : 0 ≤ c1) (l0 : l ≤ P) (r0 : P ≤ r) (hl : d < l * (c0 - c1 * l))
    (hr : d < r * (c0 - c1 * r)) : d < P * (c0 - c1 * P) := by
  rcases eq_or_lt_of_le (l0.trans r0) with e | lr
  · have : P = l := le_antisymm (by rw [e]; exact r0) l0
    rw [this]; exact hl
  have h : (r - l) * d < (r - l) * (P * (c0 - c1 * P)) := by
    have e : (r - l) * (P * (c0 - c1 * P))
        = (r - P) * (l * (c0 - c1 * l)) + (P - l) * (r * (c0 - c1 * r)) + c1 * (r - l) * (P - l) * (r - P) := by
      ring
    have t : 0 ≤ c1 * (r - l) * (P - l) * (r - P) :=
      mul_nonneg (mul_nonneg (mul_nonneg c (by linarith)) (by linarith)) (by linarith)
    rcases lt_or_eq_of_le l0 with s | s
    · have a := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.2 r0)
      have b := mul_lt_mul_of_pos_left hr (sub_pos.2 s)
      linarith
    · rw [← s]; exact mul_lt_mul_of_pos_left hl (by linarith)
  exact lt_of_mul_lt_mul_left h (by linarith)

/-- a row after contact: convex part `D_T min(1.23^2 P, .0049/P)` -/
lemma s07_row2 {B D P l r c0 e : ℝ} (B0 : B ≤ 0.245) (l0 : 0 < l) (lP : l ≤ P) (Pr : P ≤ r)
    (he : e ≤ D * (0.0049 / P)) (hl : D * 0.0049 < l * (c0 - (0.245 - B) * l))
    (hr : D * 0.0049 < r * (c0 - (0.245 - B) * r)) : e < c0 - (0.245 - B) * P := by
  have P0 : 0 < P := l0.trans_le lP
  have h := s07_conc (c0 := c0) (c1 := 0.245 - B) (d := D * 0.0049) (by linarith) lP Pr hl hr
  refine lt_of_le_of_lt he ?_
  rw [← mul_div_assoc, div_lt_iff₀ P0]
  linarith

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93 §3, `.20 <= P < .30`: the tangent -/
lemma s07_turn_mid {n q P w m R X e T : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (P0 : 0 < P) (w0 : 0 < w) (R0 : 0 ≤ R)
    (R1 : R ≤ 1) (P2 : 0.2 ≤ P) (P3 : P < 0.3) (wl : P - 0.014 ≤ w) (w79 : w ≤ 1.079 * P) (PMb : X ≤ 1.103 * P)
    (M1le : m ≤ 1 + X + (X + 2 * w - 1) * R) (wc : P ≤ 0.4 → s07_Wc P ≤ w)
    (psi : n < w → q ≤ 0.444 * exp (-s07_Ps n w))
    (mpow : ∀ x c l : ℝ, 1 ≤ x → m ≤ x → log x * 0.07 ≤ l → l ≤ log c → 0 < c → m ^ n ≤ c)
    (theta : ∀ N μ Q : ℝ, 0.959 ≤ N → m ^ n ≤ N → 1 - w ≤ μ → μ ≤ 1.02 → q ≤ Q → Q ≤ 0.444 →
      T ≤ Q * (2.058 + 0.928 * μ * (1 - 2 * Q / N)) + 0.245 * P)
    (eP : ∀ Q : ℝ, q ≤ Q → e = 0 ∨ (q < 0.43 ∧ e ≤ 3.57 * Q ^ 2 * (1.5129 * P) ∧ e ≤ 3.57 * Q ^ 2 * (0.0049 / P))) : T + e < 1 := by
  have n' : 0 < n := by linarith
  have M3 : m ≤ 1.331 := by
    have : m ≤ 1 + 1.103 * P + max 0 (1.103 * P + 2 * (1.079 * P) - 1) := by
      have a1 : (X + 2 * w - 1) * R ≤ max 0 (1.103 * P + 2 * (1.079 * P) - 1) := by
        rcases le_total (X + 2 * w - 1) 0 with c | c
        · exact (mul_nonpos_of_nonpos_of_nonneg c R0).trans (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          have := mul_le_mul_of_nonneg_left R1 c
          linarith
      linarith
    have a2 : max 0 (1.103 * P + 2 * (1.079 * P) - 1) ≤ 0 := max_le le_rfl (by linarith)
    linarith
  have N21 : m ^ n ≤ 1.021 := by
    refine mpow 1.331 1.021 0.0201 (by norm_num) M3 ?_ ?_ (by norm_num)
    · have l : log 1.331 ≤ 0.286 := by
        have e : (1.331:ℝ) = 1.1 ^ 3 := by norm_num
        have := (s07_log (x := -0.1) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 6).2
        rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.1 by norm_num), sub_neg_eq_add] at this
        norm_num [Finset.sum_range_succ] at this
        rw [e, log_pow, show (1.1:ℝ) = 11 / 10 by norm_num]
        push_cast; linarith
      linarith
    · have := (s07_log (x := -0.021) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 4).1
      rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.021 by norm_num), sub_neg_eq_add] at this
      norm_num [Finset.sum_range_succ] at this ⊢; linarith
  set Q := 0.481 - 0.30 * P with hQ
  have W := s07_W2
  have Ww : s07_Wc P ≤ w := wc (by linarith)
  have W1 : 0.1866 ≤ s07_Wc P := W.1.trans (s07_Wc_mono (by norm_num) P2)
  have qQ : q ≤ Q := by
    have wn : n < w := by linarith
    have c1 := psi wn
    have w1 : w < 1 := by linarith
    have c2 : s07_Ps 0.07 (s07_Wc P) ≤ s07_Ps n w :=
      (s07_Ps_mono (by norm_num) (by linarith) Ww w1).trans (s07_Ps_n n' n1 (by linarith) w1)
    have c3 : q ≤ s07_f (s07_Wc P) :=
      c1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg c2)) (by norm_num))
    exact c3.trans (s07_tangent P2 P3.le)
  have Q4 : Q ≤ 0.421 := by rw [hQ]; linarith
  have Q3 : 0.391 ≤ Q := by rw [hQ]; linarith
  have th := theta 1.021 (1.014 - P) Q (by norm_num) N21
    (by linarith) (by linarith) qQ (by linarith)
  have zb : (1.014 - P) * (1 - 2 * Q / 1.021) ≤ 0.170 := by
    have e : 1 - 2 * Q / 1.021 = (0.059 + 0.60 * P) / 1.021 := by rw [hQ]; ring
    rw [e, mul_div_assoc', div_le_iff₀ (by norm_num)]
    nlinarith only [P2, P3, sq_nonneg (P - 0.3)]
  have th' : T ≤ 2.21576 * Q + 0.245 * P := by
    refine th.trans (add_le_add ?_ le_rfl)
    have a1 : 2.058 + 0.928 * (1.014 - P) * (1 - 2 * Q / 1.021) ≤ 2.21576 := by
      have := mul_le_mul_of_nonneg_left zb (show (0:ℝ) ≤ 0.928 by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ Q by linarith)
    linarith
  have ee : e ≤ 3.57 * Q ^ 2 * (0.0049 / P) := by
    rcases eP Q qQ with c | ⟨_, _, c⟩
    · rw [c]; exact mul_nonneg (by positivity) (div_nonneg (by norm_num) P0.le)
    · exact c
  have key : 3.57 * Q ^ 2 * (0.0049 / P) < 1 - 2.21576 * Q - 0.245 * P := by
    rw [← mul_div_assoc, div_lt_iff₀ P0, hQ]
    nlinarith only [P2, P3, mul_nonneg (sub_nonneg.2 P2) (sub_nonneg.2 P2), sub_nonneg.2 P2]
  linarith

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93 §3, `P < .20` and `q > .37` -/
lemma s07_turn_low {n q P w m R X e T : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (q0 : 0 < q) (q444 : q ≤ 0.444) (P0 : 0 < P)
    (R0 : 0 ≤ R) (P2 : P < 0.2) (m0 : 0 < m) (wl : P - 0.014 ≤ w) (w79 : w ≤ 1.079 * P) (PMb : X ≤ 1.103 * P)
    (mb1 : m ≤ 1 → X ≤ P)
    (M2 : ∀ pm ww r : ℝ, X ≤ pm → w ≤ ww → r ≤ R → pm + 2 * ww - 1 ≤ 0 → m ≤ 1 + pm + (pm + 2 * ww - 1) * r)
    (wq : ∀ y c : ℝ, 0 < y → y ≤ q → y⁻¹ ^ ((7:ℝ) / 93) ≤ c → w ≤ c * P)
    (pw : ∀ y c l : ℝ, 0 < y → -log y * (7 / 93) ≤ l → l ≤ log c → 0 < c → y⁻¹ ^ ((7:ℝ) / 93) ≤ c)
    (RNq : ∀ N r : ℝ, q < N → m ^ n ≤ N → r * (N - q) ≤ q → r ≤ R)
    (mpow : ∀ x c l : ℝ, 1 ≤ x → m ≤ x → log x * 0.07 ≤ l → l ≤ log c → 0 < c → m ^ n ≤ c)
    (theta : ∀ N μ Q : ℝ, 0.959 ≤ N → m ^ n ≤ N → 1 - w ≤ μ → μ ≤ 1.02 → q ≤ Q → Q ≤ 0.444 →
      T ≤ Q * (2.058 + 0.928 * μ * (1 - 2 * Q / N)) + 0.245 * P)
    (eP : ∀ Q : ℝ, q ≤ Q → e = 0 ∨ (q < 0.43 ∧ e ≤ 3.57 * Q ^ 2 * (1.5129 * P) ∧ e ≤ 3.57 * Q ^ 2 * (0.0049 / P)))
    (he : e = 0 ∨ (q < 0.43 ∧ e ≤ 3.57 * q ^ 2 * (1.5129 * P) ∧ e ≤ 3.57 * q ^ 2 * (0.0049 / P))) : T + e < 1 := by
  have n' : 0 < n := by linarith
  have M3 : m ≤ 1.221 - 0.346 * R := by
    have := M2 (1.103 * P) (1.079 * P) R PMb w79 le_rfl (by linarith)
    have a1 : (1.103 * P + 2 * (1.079 * P) - 1) * R ≤ -0.346 * R :=
      mul_le_mul_of_nonneg_right (by linarith) R0
    linarith
  have N15 : m ^ n ≤ 1.015 := by
    refine mpow 1.221 1.015 0.0141 (by norm_num) (by linarith) ?_ ?_ (by norm_num)
    · have l : log 1.221 ≤ 0.201 := by
        have := (s07_log (x := -0.221) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 6).2
        rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.221 by norm_num), sub_neg_eq_add] at this
        norm_num [Finset.sum_range_succ] at this ⊢; linarith
      linarith
    · have := (s07_log (x := -0.015) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 4).1
      rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.015 by norm_num), sub_neg_eq_add] at this
      norm_num [Finset.sum_range_succ] at this ⊢; linarith
  rcases le_or_gt q 0.42 with q2 | q2
  · have th := theta 1.015 (1.014 - P) 0.42 (by norm_num) N15
      (by linarith) (by linarith) q2 (by norm_num)
    have th' : T ≤ 0.86436 + 0.0672 * (1.014 - P) + 0.245 * P := by
      refine th.trans (add_le_add ?_ le_rfl)
      have e : (0.42:ℝ) * (2.058 + 0.928 * (1.014 - P) * (1 - 2 * 0.42 / 1.015))
          = 0.86436 + (0.42 * 0.928 * (1 - 2 * 0.42 / 1.015)) * (1.014 - P) := by ring
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
    rcases eP 0.42 q2 with c | ⟨_, c1, c2⟩
    · rw [c]; linarith
    rcases le_or_gt P 0.0569 with c3 | c3
    · linarith
    · have := s07_row2 (B := 0.0672) (D := 3.57 * 0.42 ^ 2) (P := P) (l := 0.0569) (r := 0.2)
        (c0 := 1 - 0.86436 - 0.0672 * 1.014) (e := e) (by norm_num) (by norm_num) c3.le P2.le c2
        (by norm_num) (by norm_num)
      linarith
  -- `q > .42`
  have R7 : 0.70 ≤ R := RNq 1.015 0.70 (by linarith) N15 (by linarith)
  have m1 : m ≤ 1 := by linarith
  have N1 : m ^ n ≤ 1 := rpow_le_one m0.le m1 n'.le
  rcases he with ce | ⟨q43, ce1, ce2⟩
  swap
  · -- after contact, `.42 < q < .43`
    have PM1 : X ≤ P := mb1 m1
    have w7 : w ≤ 1.07 * P := by
      refine wq 0.42 1.07 (by norm_num) q2.le (pw 0.42 1.07 0.066 (by norm_num) ?_ ?_ (by norm_num))
      · have hl : (0.5187:ℝ) ≤ log 1.68 := s07_lg (x := 0.16) (k := 1) (N := 14) (by norm_num [abs_of_nonneg])
          (by norm_num) (by norm_num [Finset.sum_range_succ, abs_of_nonneg])
        have e : (0.42:ℝ) = 1.68 / 2 ^ 2 := by norm_num
        rw [e, log_div (by norm_num) (by norm_num), log_pow]
        have := log_two_lt_d9
        push_cast; linarith
      · have := (s07_log (x := -0.07) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 6).1
        rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.07 by norm_num), sub_neg_eq_add] at this
        norm_num [Finset.sum_range_succ] at this ⊢; linarith
    have R21 : 21 / 29 ≤ R := RNq 1 (21 / 29) (by linarith) N1 (by linarith)
    have M5 : m ≤ 1 + P + (3.14 * P - 1) * (21 / 29) := by
      have := M2 P (1.07 * P) (21 / 29) PM1 w7 R21 (by linarith)
      linarith
    have row : ∀ x N : ℝ, m ≤ x → x ≤ N ^ 17 → 0 ≤ N → N ≤ 1 → 0.959 ≤ N →
        T
          ≤ 0.88494 + (0.43 * 0.928 * (1 - 2 * 0.43 / N)) * (1.014 - P) + 0.245 * P := by
      intro x N mx xN N0 N1' N9
      have MN : m ^ n ≤ N := by
        exact s07_pow m0.le (mx.trans xN) N0 N1' n0
      have th := theta N (1.014 - P) 0.43 N9
        MN (by linarith) (by linarith) q43.le (by norm_num)
      refine th.trans (add_le_add (le_of_eq ?_) le_rfl)
      ring
    have c1' : e ≤ 3.57 * 0.43 ^ 2 * (1.5129 * P) := by
      refine ce1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le q43.le 2) (by norm_num)
    have c2' : e ≤ 3.57 * 0.43 ^ 2 * (0.0049 / P) := by
      refine ce2.trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (by norm_num) P0.le))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le q43.le 2) (by norm_num)
    have step : ∀ B N l r : ℝ, T ≤ 0.88494 + (0.43 * 0.928 * (1 - 2 * 0.43 / N)) * (1.014 - P) + 0.245 * P →
        0.43 * 0.928 * (1 - 2 * 0.43 / N) ≤ B → B ≤ 0.245 → 0 < l → l ≤ P → P ≤ r →
        3.57 * 0.43 ^ 2 * 0.0049 < l * (1 - 0.88494 - B * 1.014 - (0.245 - B) * l) →
        3.57 * 0.43 ^ 2 * 0.0049 < r * (1 - 0.88494 - B * 1.014 - (0.245 - B) * r) →
        T + e < 1 := by
      intro B N l r th hB B1 l0' lP Pr hl hr
      have := mul_le_mul_of_nonneg_right hB (show 0 ≤ 1.014 - P by linarith)
      have := s07_row2 (B := B) (D := 3.57 * 0.43 ^ 2) (P := P) (l := l) (r := r)
        (c0 := 1 - 0.88494 - B * 1.014) (e := e) B1 l0' lP Pr c2' hl hr
      linarith
    rcases le_or_gt P 0.065 with d | d
    · have th := row 0.489 0.959 (by linarith) (by norm_num) (by norm_num) (by norm_num) le_rfl
      rcases le_or_gt P 0.0569 with d2 | d2
      · have hB : 0.43 * 0.928 * (1 - 2 * 0.43 / 0.959) ≤ (0.0413:ℝ) := by norm_num
        have := mul_le_mul_of_nonneg_right hB (show 0 ≤ 1.014 - P by linarith)
        linarith
      · exact step 0.0413 0.959 0.0569 0.065 th (by norm_num) (by norm_num) (by norm_num) d2.le d (by norm_num)
          (by norm_num)
    rcases le_or_gt P 0.10 with d1 | d1
    · exact step 0.0458 0.971 0.065 0.10 (row 0.604 0.971 (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) (by norm_num) (by norm_num) (by norm_num) d.le d1 (by norm_num) (by norm_num)
    rcases le_or_gt P 0.16 with d2 | d2
    · exact step 0.0538 0.990 0.10 0.16 (row 0.800 0.990 (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) (by norm_num) (by norm_num) (by norm_num) d1.le d2 (by norm_num) (by norm_num)
    · exact step 0.0558 0.996 0.16 0.2 (row 0.931 0.996 (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) (by norm_num) (by norm_num) (by norm_num) d2.le P2.le (by norm_num) (by norm_num)
  · -- before contact, `q > .42`
    have N96 : m ^ n ≤ 0.996 := by
      have R72 : 21 / 29 ≤ R := RNq 1 (21 / 29) (by linarith) N1 (by linarith)
      have m931 : m ≤ 0.931 := by
        have PM1 : X ≤ P := mb1 m1
        have w7 : w ≤ 1.07 * P := by
          refine wq 0.42 1.07 (by norm_num) q2.le (pw 0.42 1.07 0.066 (by norm_num) ?_ ?_ (by norm_num))
          · have hl : (0.5187:ℝ) ≤ log 1.68 := s07_lg (x := 0.16) (k := 1) (N := 14) (by norm_num [abs_of_nonneg])
              (by norm_num) (by norm_num [Finset.sum_range_succ, abs_of_nonneg])
            have e : (0.42:ℝ) = 1.68 / 2 ^ 2 := by norm_num
            rw [e, log_div (by norm_num) (by norm_num), log_pow]
            have := log_two_lt_d9
            push_cast; linarith
          · have := (s07_log (x := -0.07) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 6).1
            rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.07 by norm_num), sub_neg_eq_add] at this
            norm_num [Finset.sum_range_succ] at this ⊢; linarith
        have := M2 P (1.07 * P) (21 / 29) PM1 w7 R72 (by linarith)
        linarith
      exact s07_pow m0.le (m931.trans (by norm_num)) (by norm_num) (by norm_num) n0
    have th := theta 0.996 (1.014 - P) 0.444 (by norm_num)
      N96 (by linarith) (by linarith) q444 le_rfl
    have th' : T ≤ 0.913752 + 0.0447 * (1.014 - P) + 0.245 * P := by
      refine th.trans (add_le_add ?_ le_rfl)
      have e : (0.444:ℝ) * (2.058 + 0.928 * (1.014 - P) * (1 - 2 * 0.444 / 0.996))
          = 0.913752 + (0.444 * 0.928 * (1 - 2 * 0.444 / 0.996)) * (1.014 - P) := by ring
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
    rw [ce]; linarith

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93 §3 -/
theorem s07_turn {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t e : ℝ) (e0 : 0 ≤ e)
    (he : e = 0 ∨ (Qp a b (dens φ) t < 0.43 ∧
      e ≤ 3.57 * Qp a b (dens φ) t ^ 2 * (1.5129 * Pp a b (dens φ) t) ∧
      e ≤ 3.57 * Qp a b (dens φ) t ^ 2 * (0.0049 / Pp a b (dens φ) t))) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) + e < 1 := by
  set n := 1 - a with hn
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have b7 : b < 0.07 := by linarith
  have n' : 0 < n := by linarith
  have ea : a = 1 - n := by rw [hn]; ring
  have Ad := adm hb hab hs p t
  have qK := s07_qK hb hab hs h h' p
  have W129 := s07_w129 hb hab hs h h' p t
  have wlow := ps_wlow hb hab hs p t
  have peak := s07_peak hb hab hs h h' p t
  have hq := s07_height hb hab hs h h' p t
  have M1le := ps_M1_le hb hab hs p t
  have Mble := ps_Mb_le hb hab hs p t
  have Mbj := (ad_L3 hb hab hs p t).2.2.2
  have psi : 1 - a < sl b (dens φ) t →
      Qp a b (dens φ) t ≤ 0.444 * exp (-s07_Ps (1 - a) (sl b (dens φ) t)) := fun c =>
    s07_psi hb hab hs h h' p t c fun x => (qK x).trans (by linarith)
  simp only at M1le
  set q := Qp a b (dens φ) t with hqd
  set P := Pp a b (dens φ) t with hPd
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  have q0 : 0 < q := Ad.Q0
  have P0 : 0 < P := Ad.P0
  have w0 : 0 < w := Ad.w0
  have wu : w ≤ u := Ad.wu
  have u1 : u < 1 := Ad.u1
  have q444 : q ≤ 0.444 := (qK t).trans (by rw [← hn]; linarith)
  have wl : P - 0.014 ≤ w := by
    have : b / (2 * exp 1 * (1 - b)) ≤ 0.014 := by
      have e1 := exp_one_gt_d9
      have m : 0 < 1 - b := by linarith
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos (exp_pos 1)) m)]
      have := mul_le_mul (show 2.718 ≤ exp 1 by linarith) (show 0.93 ≤ 1 - b by linarith) (by norm_num) (exp_pos 1).le
      linarith
    linarith
  have P64 : P < 0.6242 := by
    refine lt_of_lt_of_le peak ?_
    unfold s07_M
    linarith
  have Kb : Kj b (-(a - b)) ≤ 0.245 := by
    have := ps_Kb_common (n := n) (b := b) hb bn (by linarith)
    rw [← ea] at this
    refine this.trans ?_
    have a1 := mul_nonneg (show 0 ≤ 0.07 - n by linarith) (show 0 ≤ 3.6 - 1.6 * (n + 0.07) by linarith)
    linarith
  set k := u - w with hk
  have k0 : 0 ≤ k := by linarith
  have k1 : k ≤ 1 := by linarith
  set z := k / (2 - k) with hz
  have z0 : 0 ≤ z := div_nonneg k0 (by linarith)
  have z1 : z ≤ 1 := by rw [hz, div_le_one (by linarith)]; linarith
  have Ka : ∀ E : ℝ, E ≤ 0.42 + 1.04 * n + (2 - k) * ps_c k → Kj a k ≤ 2.058 + (1 - E * n) * z := by
    intro E hE
    have := s07_Ka (n := n) (k := k) (E := E) n0 n1 k0 (by linarith) hE
    rwa [← ea] at this
  have Mn0 : 0 < Mt (dens φ) 1 t := Ad.M0
  set m := Mt (dens φ) 1 t with hm
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  set R := (1 - u) / (1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg g0.le l0.le
  have R1 : R ≤ 1 := by rw [hR, div_le_one l0]; linarith
  have gR : 1 - u = R * (1 - w) := by rw [hR, div_mul_cancel₀ _ l0.ne']
  have I1 : q * (2 - u - w) ≤ m ^ (1 - a) * (1 - u) := Ad.I1
  -- `R >= q/(N-q)` and `z <= (1-w)(1-2q/N)`
  have RN : ∀ N : ℝ, q < N → m ^ (1 - a) ≤ N → q ≤ R * (N - q) ∧ z ≤ (1 - w) * (1 - 2 * q / N) := by
    intro N qN hN
    have N' : 0 < N := q0.trans qN
    have a1 := I1.trans (mul_le_mul_of_nonneg_right hN g0.le)
    have a2 : q * (R + 1) * (1 - w) ≤ N * R * (1 - w) := by
      have e1 : q * (2 - u - w) = q * (R + 1) * (1 - w) := by
        rw [show 2 - u - w = (1 - u) + (1 - w) by ring, gR]; ring
      have e2 : N * (1 - u) = N * R * (1 - w) := by rw [gR]; ring
      linarith
    have a3 := le_of_mul_le_mul_right a2 l0
    have a4 : q ≤ R * (N - q) := by linarith
    refine ⟨a4, ?_⟩
    have ek : k = (1 - w) * (1 - R) := by rw [hk, show u = 1 - R * (1 - w) by linarith]; ring
    have d : 0 < 2 - k := by linarith
    have z2 : z ≤ (1 - w) * ((1 - R) / (1 + R)) := by
      rw [hz, mul_div_assoc', div_le_div_iff₀ d (by linarith), ← ek]
      refine mul_le_mul_of_nonneg_left ?_ k0
      have := mul_nonneg (show 0 ≤ w by linarith) (show 0 ≤ 1 - R by linarith)
      rw [ek]; linarith
    refine z2.trans (mul_le_mul_of_nonneg_left ?_ l0.le)
    have e : 1 - 2 * q / N = (N - 2 * q) / N := by have := N'.ne'; field_simp <;> ring
    rw [e, div_le_div_iff₀ (by linarith) N']
    linarith
  have m4 : m ≤ 4 := Ad.M4
  have M4n : m ^ (1 - a) ≤ 1.103 := by
    rw [← hn]
    refine (rpow_le_rpow Mn0.le m4 n'.le).trans ((rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_)
    rw [rpow_def_of_pos (by norm_num)]
    have l : log 4 * 0.07 ≤ 0.09705 := by
      have e : (4:ℝ) = 2 ^ 2 := by norm_num
      rw [e, log_pow]
      have := log_two_lt_d9
      push_cast; linarith
    refine (exp_le_exp.2 l).trans ?_
    have := exp_bound' (x := 0.09705) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  -- the common step: `Theta_0 <= q (2.058 + c mu (1 - 2q/N))  + .245 P`
  have theta : ∀ c N μ Q : ℝ, Kj a k ≤ 2.058 + c * z → 0 ≤ c → c ≤ 0.949 → 0.959 ≤ N → m ^ (1 - a) ≤ N →
      1 - w ≤ μ → μ ≤ 1.02 → q ≤ Q → Q ≤ 0.444 →
      q * Kj a k + P * Kj b (-(a - b)) ≤ Q * (2.058 + c * μ * (1 - 2 * Q / N)) + 0.245 * P := by
    intro c N μ Q hK c0 c1 N0 MN wμ μ1 qQ Q4
    have N' : 0 < N := by linarith
    have zb := (RN N (by linarith) MN).2
    have f0 : 0 ≤ 1 - 2 * q / N := by
      rw [sub_nonneg, div_le_one N']; linarith
    have μ0 : 0 ≤ μ := by linarith
    have a1 : Kj a k ≤ 2.058 + c * μ * (1 - 2 * q / N) := by
      have := mul_le_mul_of_nonneg_left (zb.trans (mul_le_mul_of_nonneg_right wμ f0)) c0
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 q0.le
    have a3 := mul_le_mul_of_nonneg_left Kb P0.le
    have cμ : c * μ ≤ 0.97 := (mul_le_mul c1 μ1 μ0 (by norm_num)).trans (by norm_num)
    have a4 := s07_mono q0.le qQ Q4 (mul_nonneg c0 μ0) cμ N0
    linarith
  have Ka949 : Kj a k ≤ 2.058 + 0.949 * z := by
    have E := Ka 0.85 (by
      have c := ps_Cmono k0 k1 (by norm_num : (1:ℝ) < 2)
      have e : (2 - 1) * ps_c 1 = 1.21 / 3 + 1 / 10 + 0.87 / 21 := by unfold ps_c; norm_num
      rw [e] at c
      linarith)
    have := mul_le_mul_of_nonneg_right (show 1 - 0.85 * n ≤ 0.949 by linarith) z0
    linarith
  -- the added term
  have eP : ∀ Q : ℝ, q ≤ Q → e = 0 ∨ (q < 0.43 ∧ e ≤ 3.57 * Q ^ 2 * (1.5129 * P) ∧ e ≤ 3.57 * Q ^ 2 * (0.0049 / P)) := by
    intro Q qQ
    refine he.imp id fun ⟨c1, c2, c3⟩ => ?_
    have s : 3.57 * q ^ 2 ≤ 3.57 * Q ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le qQ 2) (by norm_num)
    exact ⟨c1, c2.trans (mul_le_mul_of_nonneg_right s (by linarith)),
      c3.trans (mul_le_mul_of_nonneg_right s (div_nonneg (by norm_num) P0.le))⟩
  rcases le_or_gt 0.4 P with P4 | P4
  · -- `P >= .40`
    have q3 : q ≤ 0.3065 := by
      refine (hq P4).trans ?_
      unfold s07_Q
      linarith
    have th := theta 0.949 (10 / 9) 1 0.322 Ka949 (by norm_num) le_rfl (by norm_num) (M4n.trans (by norm_num))
      (by linarith) (by norm_num) (q3.trans (by norm_num)) (by norm_num)
    have th' : q * Kj a k + P * Kj b (-(a - b)) ≤ 0.792 + 0.245 * P := by
      refine th.trans (add_le_add (by norm_num) le_rfl)
    have ee : e ≤ 0.0042 := by
      rcases eP 0.3065 q3 with c | ⟨_, _, c⟩
      · rw [c]; norm_num
      · have : 0.0049 / P ≤ 0.01225 := by rw [div_le_iff₀ P0]; linarith
        linarith
    linarith
  rcases le_or_gt q 0.37 with q7 | q7
  · -- `q <= .37`
    have th := theta 0.949 (10 / 9) 1 0.37 Ka949 (by norm_num) le_rfl (by norm_num) (M4n.trans (by norm_num))
      (by linarith) (by norm_num) q7 (by norm_num)
    have th' : q * Kj a k + P * Kj b (-(a - b)) ≤ 0.87874 + 0.245 * P := by
      refine th.trans (add_le_add (by norm_num) le_rfl)
    rcases eP 0.37 q7 with c | ⟨_, c1, c2⟩
    · rw [c]; linarith
    rcases le_or_gt P 0.0569 with c3 | c3
    · linarith
    · have := s07_row2 (B := 0) (D := 3.57 * 0.37 ^ 2) (P := P) (l := 0.0569) (r := 0.4) (c0 := 1 - 0.87874)
        (e := e) (by norm_num) (by norm_num) c3.le P4.le c2 (by norm_num) (by norm_num)
      linarith
  -- `q > .37`: the coefficient improves to `.928`
  have q37 : 0.37 ≤ q := q7.le
  have zq : z ≤ 1 - 1.8 * q := by
    have r1 := (RN (10 / 9) (by linarith) (M4n.trans (by norm_num))).2
    have f0 : 0 ≤ 1 - 2 * q / (10 / 9) := by
      rw [sub_nonneg, div_le_one (by norm_num)]; linarith
    have r2 := mul_le_mul_of_nonneg_right (show 1 - w ≤ 1 by linarith) f0
    have e : 1 - 2 * q / (10 / 9) = 1 - 1.8 * q := by ring
    rw [e] at r1 r2
    linarith
  have Ka928 : Kj a k ≤ 2.058 + 0.928 * z := by
    have z3 : z ≤ 0.334 := by linarith
    have k5 : k ≤ 0.501 := by
      have : k / (2 - k) ≤ 0.334 := z3
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    have E := Ka 1.2 (by
      have c := ps_Cmono k0 k5 (by norm_num : (0.501:ℝ) < 2)
      have e : (0.72:ℝ) ≤ (2 - 0.501) * ps_c 0.501 := by unfold ps_c; norm_num
      linarith)
    have := mul_le_mul_of_nonneg_right (show 1 - 1.2 * n ≤ 0.928 by linarith) z0
    linarith
  -- `w <= P q^(-b/a)`
  have wq : ∀ y c : ℝ, 0 < y → y ≤ q → y⁻¹ ^ ((7:ℝ) / 93) ≤ c → w ≤ c * P := by
    intro y c y0 yq hc
    have wP : w ≤ P * (u / q) ^ (b / a) := Ad.wP
    have ba : 0 ≤ b / a := div_nonneg hb.le (by linarith)
    have uq : u / q ≤ y⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ q0 y0]
      have := mul_le_mul_of_nonneg_right u1.le y0.le
      linarith
    have y1 : 1 ≤ y⁻¹ := (one_le_inv₀ y0).2 (by linarith)
    have ba7 : b / a ≤ 7 / 93 := by rw [div_le_iff₀ (by linarith)]; linarith
    have pw := (rpow_le_rpow (div_nonneg (by linarith) q0.le) uq ba).trans
      ((rpow_le_rpow_of_exponent_le y1 ba7).trans hc)
    have := mul_le_mul_of_nonneg_left pw P0.le
    linarith
  have pw : ∀ y c l : ℝ, 0 < y → -log y * (7 / 93) ≤ l → l ≤ log c → 0 < c → y⁻¹ ^ ((7:ℝ) / 93) ≤ c := by
    intro y c l y0 h1 h2 c0
    rw [rpow_def_of_pos (inv_pos.2 y0), log_inv]
    exact (exp_le_exp.2 (h1.trans h2)).trans_eq (exp_log c0)
  have w79 : w ≤ 1.079 * P := by
    refine wq 0.37 1.079 (by norm_num) q37 (pw 0.37 1.079 0.07484 (by norm_num) ?_ ?_ (by norm_num))
    · have hl : (0.39204:ℝ) ≤ log 1.48 := s07_lg (x := 0.26) (k := 1) (N := 14) (by norm_num [abs_of_nonneg])
        (by norm_num) (by norm_num [Finset.sum_range_succ, abs_of_nonneg])
      have e : (0.37:ℝ) = 1.48 / 2 ^ 2 := by norm_num
      rw [e, log_div (by norm_num) (by norm_num), log_pow]
      have := log_two_lt_d9
      push_cast; linarith
    · have := (s07_log (x := -0.079) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 6).1
      rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.079 by norm_num), sub_neg_eq_add] at this
      norm_num [Finset.sum_range_succ] at this ⊢; linarith
  have b4 : m ^ b ≤ 1.103 := by
    refine (rpow_le_rpow Mn0.le m4 hb.le).trans ((rpow_le_rpow_of_exponent_le (by norm_num) b7.le).trans ?_)
    rw [rpow_def_of_pos (by norm_num)]
    have l : log 4 * 0.07 ≤ 0.09705 := by
      have e : (4:ℝ) = 2 ^ 2 := by norm_num
      rw [e, log_pow]
      have := log_two_lt_d9
      push_cast; linarith
    refine (exp_le_exp.2 l).trans ?_
    have := exp_bound' (x := 0.09705) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have PMb : P * Mt (dens φ) b t ≤ 1.103 * P := by
    have := mul_le_mul_of_nonneg_left (Mbj.trans b4) P0.le
    linarith
  have M2 : ∀ pm ww r : ℝ, P * Mt (dens φ) b t ≤ pm → w ≤ ww → r ≤ R → pm + 2 * ww - 1 ≤ 0 →
      m ≤ 1 + pm + (pm + 2 * ww - 1) * r := by
    intro pm ww r h1 h2 h3 h4
    have a1 : (P * Mt (dens φ) b t + 2 * w - 1) * R ≤ (pm + 2 * ww - 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith) R0
    have a2 := mul_le_mul_of_nonpos_left h3 h4
    linarith
  -- powers of `M_1`
  have mpow : ∀ x c l : ℝ, 1 ≤ x → m ≤ x → log x * 0.07 ≤ l → l ≤ log c → 0 < c → m ^ (1 - a) ≤ c := by
    intro x c l x1 mx h1 h2 c0
    rw [← hn]
    refine (rpow_le_rpow Mn0.le mx n'.le).trans ((rpow_le_rpow_of_exponent_le x1 n1).trans ?_)
    rw [rpow_def_of_pos (by linarith)]
    exact (exp_le_exp.2 (h1.trans h2)).trans_eq (exp_log c0)
  have RNq : ∀ N r : ℝ, q < N → m ^ (1 - a) ≤ N → r * (N - q) ≤ q → r ≤ R := by
    intro N r qN MN hr
    exact le_of_mul_le_mul_right (hr.trans (RN N qN MN).1) (sub_pos.2 qN)
  have wc : P ≤ 0.4 → s07_Wc P ≤ w := by
    intro P4
    have cr := ps_cross hb hab hs p t
    simp only at cr
    rw [← hPd, ← hw] at cr
    refine le_trans ?_ cr
    have d : 0 < 1 - w / 3 := by linarith
    have e1 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
    have e7 : b / (1 - b) ≤ 7 / 93 := by rw [div_le_iff₀ (by linarith)]; linarith
    have base : 2 * P ≤ 2 * P / (1 - w / 3) := by
      rw [le_div_iff₀ d]
      have := mul_nonneg P0.le w0.le
      linarith
    have P5 : 2 * P ≤ 1 := by linarith
    unfold s07_Wc
    refine mul_le_mul_of_nonneg_left ?_ P0.le
    exact (rpow_le_rpow_of_exponent_ge (by linarith) P5 e7).trans (rpow_le_rpow (by linarith) base e1)
  rcases le_or_gt 0.3 P with P3 | P3
  · -- `.30 <= P <= .40`
    have W := s07_W2
    have Ww : s07_Wc 0.3 ≤ w := (s07_Wc_mono (by norm_num) P3).trans (wc P4.le)
    have q391 : q ≤ 0.391 := by
      have wn : 1 - a < w := by rw [← hn]; linarith
      have c1 := psi wn
      rw [← hn] at c1
      have w1 : w < 1 := by linarith
      have c2 : s07_Ps 0.07 (s07_Wc 0.3) ≤ s07_Ps n w :=
        (s07_Ps_mono (by norm_num) (by linarith) Ww w1).trans (s07_Ps_n n' n1 (by linarith) w1)
      have c3 : q ≤ s07_f (s07_Wc 0.3) :=
        c1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg c2)) (by norm_num))
      have := s07_tangent (P := 0.3) (by norm_num) le_rfl
      linarith
    have th := theta 0.928 1.103 0.714 0.391 Ka928 (by norm_num) (by norm_num) (by norm_num) M4n
      (by linarith) (by norm_num) q391 (by norm_num)
    have th' : q * Kj a k + P * Kj b (-(a - b)) ≤ 0.881 + 0.245 * P := by
      refine th.trans (add_le_add (by norm_num) le_rfl)
    have ee : e ≤ 0.009 := by
      rcases eP 0.391 q391 with c | ⟨_, _, c⟩
      · rw [c]; norm_num
      · have : 0.0049 / P ≤ 0.01634 := by rw [div_le_iff₀ P0]; linarith
        linarith
    linarith
  have th928 : ∀ N μ Q : ℝ, 0.959 ≤ N → m ^ (1 - a) ≤ N → 1 - w ≤ μ → μ ≤ 1.02 → q ≤ Q → Q ≤ 0.444 →
      q * Kj a k + P * Kj b (-(a - b)) ≤ Q * (2.058 + 0.928 * μ * (1 - 2 * Q / N)) + 0.245 * P :=
    fun N μ Q N0 MN wμ μ1 qQ Q4 => theta 0.928 N μ Q Ka928 (by norm_num) (by norm_num) N0 MN wμ μ1 qQ Q4
  rcases le_or_gt 0.2 P with P2 | P2
  · exact s07_turn_mid n0 n1 P0 w0 R0 R1 P2 P3 wl w79 PMb M1le wc psi mpow th928 eP
  · refine s07_turn_low n0 n1 q0 q444 P0 R0 P2 Mn0 wl w79 PMb (fun m1 => ?_) M2 wq pw RNq mpow th928 eP he
    have Mb1 : Mt (dens φ) b t ≤ 1 := Mbj.trans (rpow_le_one Mn0.le m1 hb.le)
    have := mul_le_mul_of_nonneg_left Mb1 P0.le
    linarith

end
end Smol1
