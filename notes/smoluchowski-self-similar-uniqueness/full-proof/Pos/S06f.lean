import Pos.S06e
import Pos.Pass8
import Pos.S06v
/-! S06, part f: ASCENT-END-FALL §2, below contact. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
/-- the gain of `Pu` above `q = .063` -/
lemma s06_gain {a b t₁ t B B0 : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t1t : t₁ ≤ t)
    (below : ∀ r ∈ Icc t₁ t, Pp a b (dens φ) r ≤ 0.80 * (1 - a))
    (q1t : Qp a b (dens φ) t₁ ≤ 0.063) (qmono : MonotoneOn (Qp a b (dens φ)) (Icc t₁ t))
    (hB0 : B0 = s06_D b - (1 - a) * log ((0.614 - 2.20 * b) / 0.49))
    (hB : B = B0 + b * log (0.37 / 0.063))
    (PuB : ∀ y ∈ Icc t₁ t, Qp a b (dens φ) y ≤ 0.063 →
      0.357 * exp (-(B0 / (1 - a))) ≤ Pp a b (dens φ) y * sl a (dens φ) y) :
    0.357 * exp ((log (0.982 / (1.045 - max (Qp a b (dens φ) t) 0.063)) - B) / (1 - a))
      * min 1 (0.37 / Qp a b (dens φ) t) ≤ Pp a b (dens φ) t * sl a (dens φ) t := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  set n : ℝ := 1 - a with hn
  have nn : 0 < n := by linarith
  set M : ℝ := 0.614 - 2.20 * b with hM
  have M0 : 0.482 ≤ M := by rw [hM]; linarith
  set ν := dens φ with hν
  set P := Pp a b ν with hP
  set q := Qp a b ν with hq
  set u := sl a ν with hu
  set w := sl b ν with hw
  have qpos : ∀ r, 0 < q r := fun r => (adm hb hab hs p r).Q0
  have Ppos : ∀ r, 0 < P r := fun r => (adm hb hab hs p r).P0
  have q4 : ∀ r, q r < 0.449 := fun r => by
    have := (s06_Kc hb hab hs p ha ha' r).2
    rw [← hν, ← hq] at this; linarith
  have dP : ∀ r, HasDerivAt P (P r * (1 - u r - b)) r := fun r => (PQ_deriv hb hab hs p r).1
  have dq : ∀ r, HasDerivAt q (q r * (n - w r)) r := fun r => (PQ_deriv hb hab hs p r).2.1
  have cP : Continuous P := continuous_iff_continuousAt.2 fun r => (dP r).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun r => (dq r).continuousAt
  have qt := qpos t
  have min0 : 0 ≤ min 1 (0.37 / q t) := le_min zero_le_one (div_nonneg (by norm_num) qt.le)
  have t1m : t₁ ∈ Icc t₁ t := left_mem_Icc.2 t1t
  have tm : t ∈ Icc t₁ t := right_mem_Icc.2 t1t
  rcases le_or_gt (q t) 0.063 with h | h
  · have e : (log (0.982 / (1.045 - max (q t) 0.063)) - B) / n = -(B / n) := by
      rw [max_eq_right h, show (0.982:ℝ) / (1.045 - 0.063) = 1 by norm_num, log_one]; ring
    rw [e]
    have k0 : 0 ≤ b * log (0.37 / 0.063) := mul_nonneg hb.le (log_nonneg (by norm_num))
    have k1 : exp (-(B / n)) ≤ exp (-(B0 / n)) :=
      exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (by rw [hB]; linarith) nn.le))
    refine (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans (le_trans ?_ (PuB t tm h))
    exact mul_le_mul_of_nonneg_left k1 (by norm_num)
  · have q1 : q t₁ ≤ 0.063 := q1t
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc t1t cq.continuousOn ⟨q1, h.le⟩
    have hY := PuB τ hτ e.le
    -- `log Y - (L(q) - b log (q/.063))/n` is nondecreasing
    have upos : ∀ y, 0 < u y := fun y => lt_of_lt_of_le (adm hb hab hs p y).w0 (adm hb hab hs p y).wu
    set G : ℝ → ℝ := fun y => log (P y) + log (u y)
      - (log 0.982 - log (1.045 - q y) - b * (log (q y) - log 0.063)) / n with hG
    have dG : ∀ y ∈ Icc τ t, ∃ d, HasDerivAt G d y ∧ 0 ≤ d := by
      intro y hy
      have hy1 : y ∈ Icc t₁ t := ⟨hτ.1.trans hy.1, hy.2⟩
      have du : HasDerivAt u (q y * Mt ν a y * (2 - u y - w y) - (1 - u y) * u y) y := (ps_du hb hab hs p y).1
      have qy : 0.063 ≤ q y := e.symm.le.trans (qmono hτ hy1 hy.1)
      have Cq : 0 < 1.045 - q y := by linarith [q4 y]
      have h := (((dP y).log (Ppos y).ne').add (du.log (upos y).ne')).sub
        ((((((dq y).const_sub 1.045).log Cq.ne').const_sub (log 0.982)).sub
          ((((dq y).log (qpos y).ne').sub_const (log 0.063)).const_mul b)).div_const n)
      refine ⟨_, h, ?_⟩
      -- `M₁ ≤ C M_a`
      have H := adm hb hab hs p y
      have sy := s06_small hb hab hs p ha ha' y (below y hy1)
      have wy : w y ≤ n := sy.1
      have Py : P y ≤ 0.048 := le_trans (below y hy1) (by linarith)
      have w0 : 0 < w y := H.w0
      have wu : w y ≤ u y := H.wu
      have u1 : u y < 1 := H.u1
      have M1 : Mt ν 1 y ≤ 1.045 * Mt ν a y := by
        obtain ⟨W, W0, _, h1, ha1, hb1⟩ := ps_V hb hab hs p y
        rw [← hν, ← hq, ← hP, ← hu, ← hw] at h1
        rw [← hν, ← hn] at ha1
        rw [← hν] at hb1
        have M0y := ps_Mj_pos hb hab hs p y (j := 1) (by norm_num) le_rfl
        rw [← hν] at M0y
        have Wn : W ^ n ≤ 1.045 := by
          rcases lt_or_ge W 1 with hW | hW
          · exact (rpow_le_one W0.le hW.le nn.le).trans (by norm_num)
          have ea : W ^ a = W * W ^ (-n) := by
            conv_rhs => lhs; rw [← rpow_one W]
            rw [← rpow_add W0, hn]; ring_nf
          have eb : W ^ b = W * W ^ (-(1 - b)) := by
            conv_rhs => lhs; rw [← rpow_one W]
            rw [← rpow_add W0]; ring_nf
          have key : W ≤ 2 + q y * (W - 3 * (1 - w y)) * W ^ (-n) + P y * (W - 3 * (1 - u y)) * W ^ (-(1 - b)) := by
            have m1 := mul_le_mul_of_nonneg_left ha1 (mul_nonneg (qpos y).le
              (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (show 0 ≤ 1 - w y by linarith)))
            have m2 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (Ppos y).le
              (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (show 0 ≤ 1 - u y by linarith)))
            refine h1.trans ?_
            rw [ea, eb]
            linear_combination m1 + m2
          have r0 : 0 ≤ W ^ (-n) := rpow_nonneg W0.le _
          have r1 : W ^ (-n) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hW (by linarith)
          have second : P y * (W - 3 * (1 - u y)) * W ^ (-(1 - b)) ≤ 0.048 * W ^ (0.06:ℝ) := by
            have h2 : P y * (W - 3 * (1 - u y)) * W ^ (-(1 - b)) ≤ P y * W ^ b := by
              rw [eb, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Ppos y).le)
                (rpow_nonneg W0.le _)
            exact h2.trans (mul_le_mul Py (rpow_le_rpow_of_exponent_le hW b1) (rpow_nonneg W0.le _) (by norm_num))
          have first : q y * (W - 3 * (1 - w y)) * W ^ (-n) ≤ q y * (W - 2.82) * W ^ (-n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (qpos y).le) r0
          have bern : W ^ (0.06:ℝ) ≤ 1 + 0.06 * (W - 1) := by
            have := rpow_one_add_le_one_add_mul_self (s := W - 1) (by linarith) (p := 0.06) (by norm_num) (by norm_num)
            simpa using this
          have lt282 : W < 2.82 := by
            by_contra hc
            push Not at hc
            have h2 : q y * (W - 2.82) * W ^ (-n) ≤ 0.4485 * (W - 2.82) := by
              have h3 : q y * (W - 2.82) ≤ 0.4485 * (W - 2.82) := by
                have := (s06_Kc hb hab hs p ha ha' y).1
                rw [← hν, ← hq, ← hn] at this
                exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              exact (mul_le_mul_of_nonneg_right h3 r0).trans (mul_le_of_le_one_right (by linarith) r1)
            linarith
          have neg : q y * (W - 2.82) * W ^ (-n) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (qpos y).le (by linarith)) r0
          have W206 : W ≤ 2.06 := by
            have h2 : W ^ (0.06:ℝ) ≤ 1.11 := by linarith
            linarith
          have h3 : W ^ n ≤ W ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le hW n1
          have h4 : W ^ (0.06:ℝ) ≤ (2.06:ℝ) ^ (0.06:ℝ) := rpow_le_rpow W0.le W206 (by norm_num)
          have h5 : (2.06:ℝ) ^ (0.06:ℝ) ≤ 1.045 := by
            have e : (2.06:ℝ) ^ (0.06:ℝ) = ((2.06:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
              rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
            have e2 : (1.045:ℝ) = ((1.045:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
              rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
            rw [e, e2]
            exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          exact h3.trans (h4.trans h5)
        have h2 := (le_div_iff₀ M0y).1 ha1
        have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg W0.le n)
        have e : W ^ n * W ^ (-n) = 1 := by rw [← rpow_add W0, add_neg_cancel, rpow_zero]
        rw [← mul_assoc, e, one_mul] at h3
        have Ma0 := ps_Mj_pos hb hab hs p y (j := a) (by linarith) (by linarith)
        rw [← hν] at Ma0
        exact h3.trans (mul_le_mul_of_nonneg_right Wn Ma0.le)
      -- the identity for `(g + l) M₁`
      have e1 := (ps_M1 hb hab hs p y).1
      rw [← hν, ← hu, ← hw, ← hP, ← hq] at e1
      set Mb := Mt ν b y with hMb
      set Ma := Mt ν a y with hMa
      set M1v := Mt ν 1 y with hM1v
      have Mb0 : 0 < Mb := by
        have h := ps_Mj_pos hb hab hs p y (j := b) (by linarith) (by linarith)
        rwa [← hν] at h
      set g : ℝ := 1 - u y with hg
      set l : ℝ := 1 - w y with hl
      set h0 : ℝ := 2 - u y - w y with hh0
      have g0 : 0 < g := by linarith
      have l0 : 0 < l := by linarith
      have hpos : 0 < h0 := by linarith
      set J : ℝ := P y * Mb * (h0 / l) with hJ
      have J0 : 0 ≤ J := by
        have := Ppos y
        positivity
      have idn : h0 * M1v = g * w y + l * u y + J * l + h0 * (q y * Ma) := by
        have eJ : J * l = P y * Mb * h0 := by rw [hJ]; field_simp
        have eg : g * w y + l * u y = h0 - 2 * g * l := by rw [hg, hl, hh0]; ring
        rw [eJ, eg, e1]
        field_simp
      have Ma0 : 0 < Ma := by
        have h := ps_Mj_pos hb hab hs p y (j := a) (by linarith) (by linarith)
        rwa [← hν] at h
      set T : ℝ := q y / (1.045 - q y) with hT
      have T0 : 0 < T := div_pos (qpos y) Cq
      set N : ℝ := g * w y + l * u y + J * l with hN
      have NA : T * N ≤ q y * Ma * h0 := by
        have h1 := mul_le_mul_of_nonneg_left M1 hpos.le
        have h2 : N ≤ h0 * Ma * (1.045 - q y) := by
          rw [idn] at h1
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (qpos y).le
        rw [hT, div_mul_eq_mul_div, div_le_iff₀ Cq]
        linarith
      have uy := upos y
      have aTb : 0 ≤ a * T - b := by
        have h1 : 0.063 / 0.982 ≤ T := by
          rw [hT, div_le_div_iff₀ (by norm_num) Cq]; linarith
        have h2 := mul_le_mul ha h1 (by norm_num) (by linarith)
        have : 0.06 ≤ (0.94:ℝ) * (0.063 / 0.982) := by norm_num
        linarith
      have goal : (P y * (1 - u y - b)) / P y + (q y * Ma * h0 - g * u y) / u y
          - (-(-(q y * (n - w y)) / (1.045 - q y)) - b * (q y * (n - w y) / q y)) / n
          = (g - b) + (q y * Ma * h0 / u y - g) - (T - b) * (n - w y) / n := by
        have := (Ppos y).ne'
        have := uy.ne'
        have := (qpos y).ne'
        have := Cq.ne'
        rw [hT]
        field_simp
        rw [hg]
        ring
      rw [goal]
      have h1 : T * N / u y ≤ q y * Ma * h0 / u y := div_le_div_of_nonneg_right NA uy.le
      have e2 : T * N / u y = T * l + T * ((g * w y + J * l) / u y) := by
        rw [hN]; field_simp; ring
      have e3 : (g - b) + (T * l + T * ((g * w y + J * l) / u y) - g) - (T - b) * (n - w y) / n
          = (a * T - b) * w y / n + T * ((g * w y + J * l) / u y) := by
        have ea : a = 1 - n := by rw [hn]; ring
        rw [hl, ea]
        field_simp
        ring
      have p1 : 0 ≤ (a * T - b) * w y / n := div_nonneg (mul_nonneg aTb w0.le) nn.le
      have p2 : 0 ≤ T * ((g * w y + J * l) / u y) :=
        mul_nonneg T0.le (div_nonneg (add_nonneg (mul_nonneg g0.le w0.le) (mul_nonneg J0 l0.le)) uy.le)
      linarith only [h1, e2, e3, p1, p2]
    have mo : MonotoneOn G (Icc τ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => by obtain ⟨d, hd, _⟩ := dG y hy; exact hd.continuousAt.continuousWithinAt)
        (fun y hy => by
          obtain ⟨d, hd, _⟩ := dG y (interior_subset hy); exact hd.differentiableAt.differentiableWithinAt)
        (fun y hy => ?_)
      obtain ⟨d, hd, d0⟩ := dG y (interior_subset hy)
      rw [hd.deriv]; exact d0
    have h6 := mo (left_mem_Icc.2 hτ.2) (right_mem_Icc.2 hτ.2) hτ.2
    have Cq : 0 < 1.045 - q t := by linarith [q4 t]
    set L : ℝ := log (0.982 / (1.045 - q t)) with hL
    have eL : log 0.982 - log (1.045 - q t) = L := by
      rw [hL, log_div (by norm_num) Cq.ne']
    have e0 : log 0.982 - log (1.045 - q τ) - b * (log (q τ) - log 0.063) = 0 := by
      rw [e, show (1.045 - 0.063 : ℝ) = 0.982 by norm_num]; ring
    simp only [hG] at h6
    rw [e0, eL, zero_div, sub_zero] at h6
    have lY : log 0.357 - B0 / n ≤ log (P τ) + log (u τ) := by
      have h := log_le_log (by positivity) hY
      rw [log_mul (by norm_num) (exp_pos _).ne', log_exp, log_mul (Ppos τ).ne' (upos τ).ne'] at h
      linarith
    have bq : b * (log (q t) - log 0.063) / n ≤ b * log (0.37 / 0.063) / n - log (min 1 (0.37 / q t)) := by
      have m0 : 0 < min 1 (0.37 / q t) := lt_min one_pos (div_pos (by norm_num) qt)
      have bn1 : b / n ≤ 1 := (div_le_one nn).2 bn.le
      have bn0 : 0 ≤ b / n := div_nonneg hb.le nn.le
      have e1 : b * (log (q t) - log 0.063) / n - b * log (0.37 / 0.063) / n = b / n * (log (q t) - log 0.37) := by
        rw [log_div (by norm_num) (by norm_num)]; ring
      have e2 : b / n * (log (q t) - log 0.37) ≤ -log (min 1 (0.37 / q t)) := by
        rcases le_total (q t) 0.37 with k | k
        · have l1 : log (q t) ≤ log 0.37 := log_le_log qt k
          have l2 : log (min 1 (0.37 / q t)) ≤ 0 := log_nonpos m0.le (min_le_left _ _)
          have := mul_nonpos_of_nonneg_of_nonpos bn0 (sub_nonpos.2 l1)
          linarith
        · have l1 : log 0.37 ≤ log (q t) := log_le_log (by norm_num) k
          have e3 : min 1 (0.37 / q t) = 0.37 / q t := min_eq_right ((div_le_one qt).2 k)
          rw [e3, log_div (by norm_num) qt.ne']
          have := mul_le_of_le_one_left (sub_nonneg.2 l1) bn1
          linarith
      linarith
    have fin : log 0.357 + (L - B) / n + log (min 1 (0.37 / q t)) ≤ log (P t) + log (u t) := by
      have e1 : (L - b * (log (q t) - log 0.063)) / n = L / n - b * (log (q t) - log 0.063) / n := by ring
      have e2 : (L - B) / n = L / n - B0 / n - b * log (0.37 / 0.063) / n := by
        rw [hB]; ring
      linarith
    have m0 : 0 < min 1 (0.37 / q t) := lt_min one_pos (div_pos (by norm_num) qt)
    have h7 := exp_le_exp.2 fin
    rw [exp_add, exp_add, exp_add, exp_log (by norm_num : (0:ℝ) < 0.357), exp_log m0, exp_log (Ppos t),
      exp_log (upos t)] at h7
    rw [max_eq_left h.le]
    exact h7

set_option maxHeartbeats 400000 in
lemma s06_visit {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (V : Visit a b φ (0.80 * (1 - a)) t₁ t) :
    0.864 * (0.614 - 2.20 * b) * exp (-(s06_D b / (1 - a))) ≤ Pp a b (dens φ) t ∧
    (Qp a b (dens φ) t ≤ 0.063 → 0.845 ≤ sl a (dens φ) t) ∧
    s06_V (1 - a) (Qp a b (dens φ) t) ≤ (0.06 / (1 - a)) ^ 3 * (Pp a b (dens φ) t * sl a (dens φ) t) := by
  obtain ⟨t1t, P1, g1, below⟩ := V
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  set n : ℝ := 1 - a with hn
  have nn : 0 < n := by linarith
  set M : ℝ := 0.614 - 2.20 * b with hM
  have M0 : 0.482 ≤ M := by rw [hM]; linarith
  set ν := dens φ with hν
  set P := Pp a b ν with hP
  set q := Qp a b ν with hq
  set u := sl a ν with hu
  set w := sl b ν with hw
  have arr := s06_arrive hb hab hs p ha ha' t₁ P1 g1
  rw [← hν, ← hq, ← hn, ← hM] at arr
  set q0 : ℝ := b * 1.004 / (a + b) with hq0
  have ab0 : 0 < a + b := by linarith
  have q063 : q0 < 0.063 := by rw [hq0, div_lt_iff₀ ab0]; linarith
  -- facts on the visit
  have sm : ∀ r ∈ Icc t₁ t, w r ≤ n ∧ a * q r / (1.004 - q r) < 1 - u r ∧ 0.94 * q r / (1.004 - q r) ≤ 1 - u r := by
    intro r hr
    have h := s06_small hb hab hs p ha ha' r (below r hr)
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  have qpos : ∀ r, 0 < q r := fun r => (adm hb hab hs p r).Q0
  have Ppos : ∀ r, 0 < P r := fun r => (adm hb hab hs p r).P0
  have q4 : ∀ r, q r < 0.449 := fun r => by
    have := (s06_Kc hb hab hs p ha ha' r).2
    rw [← hν, ← hq] at this; linarith
  have dP : ∀ r, HasDerivAt P (P r * (1 - u r - b)) r := fun r => (PQ_deriv hb hab hs p r).1
  have dq : ∀ r, HasDerivAt q (q r * (n - w r)) r := fun r => (PQ_deriv hb hab hs p r).2.1
  have cP : Continuous P := continuous_iff_continuousAt.2 fun r => (dP r).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun r => (dq r).continuousAt
  have qmono : MonotoneOn q (Icc t₁ t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cq.continuousOn
      (fun r _ => (dq r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
    have hr' := interior_subset hr
    rw [(dq r).deriv]
    exact mul_nonneg (qpos r).le (sub_nonneg.2 (sm r hr').1)
  have t1m : t₁ ∈ Icc t₁ t := left_mem_Icc.2 t1t
  -- above `q₀` the height increases
  have Pmono : ∀ τ ∈ Icc t₁ t, q0 ≤ q τ → P τ ≤ P t := by
    intro τ hτ h0
    have mo : MonotoneOn P (Icc τ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cP.continuousOn
        (fun r _ => (dP r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
      have hr' := interior_subset hr
      have hr1 : r ∈ Icc t₁ t := ⟨hτ.1.trans hr'.1, hr'.2⟩
      rw [(dP r).deriv]
      refine mul_nonneg (Ppos r).le ?_
      have qr : q0 ≤ q r := h0.trans (qmono hτ hr1 hr'.1)
      have den : 0 < 1.004 - q r := by linarith [q4 r]
      have h1 : b ≤ a * q r / (1.004 - q r) := by
        rw [le_div_iff₀ den]
        rw [hq0, div_le_iff₀ ab0] at qr
        linarith
      linarith [(sm r hr1).2.1]
    exact mo (left_mem_Icc.2 hτ.2) (right_mem_Icc.2 hτ.2) hτ.2
  -- the bound below `q₀`
  have low : ∀ r ∈ Icc t₁ t, q r ≤ q0 → 0.864 * M * exp (-(s06_D b / n)) ≤ P r := by
    intro r hr hrq
    set Φ : ℝ → ℝ := fun y => 1.25 * P y - n * log (P y) - b * log (q y) + 0.936 * q y with hΦ
    have dΦ : ∀ y, HasDerivAt Φ ((1.25 * P y - n) * (1 - u y - b) + (b - 0.936 * q y) * (w y - n)) y := by
      intro y
      have h := ((((dP y).const_mul 1.25).sub (((dP y).log (Ppos y).ne').const_mul n)).sub
        (((dq y).log (qpos y).ne').const_mul b)).add ((dq y).const_mul 0.936)
      refine h.congr_deriv ?_
      have := (Ppos y).ne'
      have := (qpos y).ne'
      field_simp
      ring
    have an : AntitoneOn Φ (Icc t₁ r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y _ => (dΦ y).continuousAt.continuousWithinAt)
        (fun y _ => (dΦ y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      have hy' := interior_subset hy
      have hy1 : y ∈ Icc t₁ t := ⟨hy'.1, hy'.2.trans hr.2⟩
      rw [(dΦ y).deriv]
      have qy : q y ≤ q0 := (qmono hy1 hr hy'.2).trans hrq
      have Py : P y ≤ 0.80 * n := below y hy1
      have den : 0 < 1.004 - q y := by linarith [q4 y]
      have jg : 0.936 * q y ≤ 1 - u y := by
        refine le_trans ?_ (sm y hy1).2.2
        rw [le_div_iff₀ den]
        have := mul_nonneg (qpos y).le (qpos y).le
        linarith [qpos y]
      have bj : 0 ≤ b - 0.936 * q y := by
        have h1 := qy
        rw [hq0, le_div_iff₀ ab0] at h1
        have h2 : 0.936 * 1.004 * b ≤ (a + b) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
        have h3 : q y * (a + b) * 0.936 ≤ b * (a + b) := by linarith
        have h4 : (0.936 * q y) * (a + b) ≤ b * (a + b) := by linarith
        linarith [le_of_mul_le_mul_right h4 ab0]
      have past := s06_past hb hab hs p ha ha' y
      rw [← hν, ← hw, ← hP] at past
      have e : (1.25 * P y - n) * (1 - u y - b) + (b - 0.936 * q y) * (w y - n)
          = (1.25 * P y - n) * (1 - u y - 0.936 * q y) + (b - 0.936 * q y) * (w y - 1.25 * P y) := by ring
      rw [e]
      have a1 := mul_nonpos_of_nonpos_of_nonneg (show 1.25 * P y - n ≤ 0 by linarith) (sub_nonneg.2 jg)
      have a2 := mul_nonpos_of_nonneg_of_nonpos bj (sub_nonpos.2 past)
      linarith
    have h := an (left_mem_Icc.2 hr.1) (right_mem_Icc.2 hr.1) hr.1
    simp only [hΦ, P1] at h
    -- the minimum of `-b log q + j q`
    have qr := qpos r
    have mn : b * (1 + log (0.936 / b)) ≤ -b * log (q r) + 0.936 * q r := by
      have l := log_le_sub_one_of_pos (show 0 < 0.936 * q r / b by positivity)
      have h1 := mul_le_mul_of_nonneg_left l hb.le
      rw [log_div (by positivity) hb.ne', log_mul (by norm_num) qr.ne'] at h1
      have e : b * (0.936 * q r / b - 1) = 0.936 * q r - b := by field_simp
      rw [log_div (by norm_num) hb.ne']
      linarith
    set x : ℝ := P r / (0.80 * n) with hx
    have x0 : 0 < x := div_pos (Ppos r) (by linarith)
    have Px : P r = 0.80 * n * x := by rw [hx]; field_simp
    have lx : log (P r) = log (0.80 * n) + log x := by rw [Px, log_mul (by positivity) x0.ne']
    have lj : log (1.43 / b) - log (0.936 / b) ≤ 0.425 := by
      have e : log (1.43 / b) - log (0.936 / b) = log (1.43 / 0.936) := by
        rw [log_div (by norm_num) hb.ne', log_div (by norm_num) hb.ne', log_div (by norm_num) (by norm_num)]; ring
      have a := s06_lg (y := 1.43 / 0.936) (by norm_num)
      norm_num only at a
      have e' : log (1.43 / 0.936 : ℝ) = log (55 / 36) := by norm_num
      rw [e, e']; linarith [a.2]
    have key : n * x - n - n * log x ≤ s06_S n b M + 0.425 * b := by
      have h1 := mul_le_mul_of_nonneg_left lj hb.le
      have e : 1.25 * P r = n * x := by rw [Px]; ring
      have a2 := arr.2
      rw [lx, e] at h
      have e2 : 1.25 * (0.80 * n) = n := by ring
      rw [e2] at h
      linarith only [h, a2, mn, h1]
    rw [s06_S_M n0 n1 (by linarith)] at key
    have Dn : s06_D b = 0.31464 + (1 + 0.70 * b) * (M - 0.30) + 0.425 * b := by rw [s06_D, hM]
    have lg : log (1.08 * M / n) - s06_D b / n ≤ log x := by
      have h1 : n * log (1.08 * M / n) - s06_D b ≤ n * log x := by
        have := mul_nonneg nn.le x0.le
        linarith
      have e : log (1.08 * M / n) - s06_D b / n = (n * log (1.08 * M / n) - s06_D b) / n := by
        field_simp
      rw [e, div_le_iff₀ nn]; linarith
    have Mp : 0 < 1.08 * M / n := div_pos (by linarith) nn
    have h2 := exp_le_exp.2 lg
    rw [exp_sub, exp_log Mp, exp_log x0] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 0.80 * n by linarith)
    have e : 0.80 * n * (1.08 * M / n / exp (s06_D b / n)) = 0.864 * M * exp (-(s06_D b / n)) := by
      rw [exp_neg]; field_simp; ring
    rw [e, ← Px] at h3
    exact h3
  have allP : ∀ y ∈ Icc t₁ t, 0.864 * M * exp (-(s06_D b / n)) ≤ P y → True := fun _ _ _ => trivial
  have PB : ∀ y ∈ Icc t₁ t, 0.864 * M * exp (-(s06_D b / n)) ≤ P y := by
    intro y hy
    rcases le_or_gt (q y) q0 with h | h
    · exact low y hy h
    · have q1 : q t₁ ≤ q0 := by
        have h := arr.1
        have h2 := (sm t₁ t1m).2.1
        have den : 0 < 1.004 - q t₁ := by linarith [q4 t₁]
        have h3 : a * q t₁ / (1.004 - q t₁) < b := lt_of_lt_of_le h2 g1
        rw [div_lt_iff₀ den] at h3
        rw [hq0, le_div_iff₀ ab0]; linarith
      obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc hy.1 cq.continuousOn ⟨q1, h.le⟩
      have hτ1 : τ ∈ Icc t₁ t := ⟨hτ.1, hτ.2.trans hy.2⟩
      have l := low τ hτ1 e.le
      have mo : MonotoneOn P (Icc τ y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cP.continuousOn
          (fun r _ => (dP r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
        have hr' := interior_subset hr
        have hr1 : r ∈ Icc t₁ t := ⟨hτ1.1.trans hr'.1, hr'.2.trans hy.2⟩
        rw [(dP r).deriv]
        refine mul_nonneg (Ppos r).le ?_
        have qr : q0 ≤ q r := e.symm.le.trans (qmono hτ1 hr1 hr'.1)
        have den : 0 < 1.004 - q r := by linarith [q4 r]
        have h1 : b ≤ a * q r / (1.004 - q r) := by
          rw [le_div_iff₀ den]
          rw [hq0, div_le_iff₀ ab0] at qr
          linarith
        linarith [(sm r hr1).2.1]
      exact l.trans (mo (left_mem_Icc.2 hτ.2) (right_mem_Icc.2 hτ.2) hτ.2)
  have tm : t ∈ Icc t₁ t := right_mem_Icc.2 t1t
  have D629 : s06_D b ≤ 0.62864 := by
    rw [s06_D]; nlinarith only [hb, b1]
  have D0 : 0 ≤ s06_D b := by
    rw [s06_D]
    have := mul_nonneg (show 0 ≤ 1 + 0.70 * b by linarith) (show 0 ≤ 0.614 - 2.20 * b - 0.30 by linarith)
    linarith
  -- `u > .845` through `q = .063`
  have uB : ∀ y ∈ Icc t₁ t, q y ≤ 0.063 → 0.845 ≤ u y := by
    intro y hy qy
    set r : ℝ := n / (1 - b) with hr
    have m0 : 0 < 1 - b := by linarith
    have r0 : 0 ≤ r := div_nonneg nn.le m0.le
    have Pr : 0.474 ≤ P y ^ r := by
      have h := PB y hy
      have M' : 0 < 0.864 * M := by linarith
      have l := log_le_log (mul_pos M' (exp_pos _)) h
      rw [log_mul M'.ne' (exp_pos _).ne', log_exp] at l
      have l416 : -0.8761 ≤ log (0.864 * M) := by
        have h1 : log (0.416448 : ℝ) ≤ log (0.864 * M) := log_le_log (by norm_num) (by linarith)
        have e : log (0.416448 : ℝ) = -(log 2 + log (31250 / 26028)) := by
          have e' : (0.416448:ℝ) = (2 * (31250 / 26028 : ℝ))⁻¹ := by norm_num
          rw [e', log_inv, log_mul (by norm_num) (by norm_num)]
        have a1 := s06_lg (y := 31250 / 26028) (by norm_num)
        norm_num only at a1
        have l2 := Real.log_two_lt_d9
        have e2 : log (31250 / 26028 : ℝ) = log (15625 / 13014) := by norm_num
        linarith [a1.2]
      have l0 : log (0.864 * M) ≤ 0 := log_nonpos M'.le (by rw [hM]; linarith)
      have h1 : -0.6815 ≤ n * log (P y) := by
        have h2 := mul_le_mul_of_nonneg_left l nn.le
        have e : n * (log (0.864 * M) + -(s06_D b / n)) = n * log (0.864 * M) - s06_D b := by
          field_simp; ring
        rw [e] at h2
        have h3 : 0.06 * log (0.864 * M) ≤ n * log (0.864 * M) := mul_le_mul_of_nonpos_right n1 l0
        linarith
      have h2 : -0.7251 ≤ log (P y) * r := by
        have e : log (P y) * r = n * log (P y) / (1 - b) := by rw [hr]; ring
        rw [e, le_div_iff₀ m0]; linarith
      rw [rpow_def_of_pos (Ppos y)]
      refine le_trans ?_ (exp_le_exp.2 h2)
      have e1 : exp (-0.7251) = (exp 0.7251)⁻¹ := exp_neg _
      have e2 := Real.exp_bound' (x := 0.7251) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e2
      norm_num at e2
      rw [e1, le_inv_comm₀ (by norm_num) (exp_pos _)]
      norm_num at e2 ⊢
      linarith
    have qp := qpos y
    have r1 : 1 - r ≤ 1 := by linarith
    have h4 : (1 - r) * q y ≤ 0.063 := le_trans (mul_le_of_le_one_left qp.le r1) qy
    have pos : 0 < P y ^ r - (1 - r) * q y := by linarith
    have gF := ps_gF hb hab hs p y
    dsimp only at gF
    have h := gF pos
    have H := adm hb hab hs p y
    have w0 : 0 < w y := H.w0
    have l0 : 0 < 1 - w y := by
      have h1 : u y < 1 := H.u1
      have h2 : w y ≤ u y := H.wu
      linarith
    have h5 : (1 - u y) / (1 - w y) / q y ≤ 1 / 0.411 :=
      h.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    rw [div_le_iff₀ qp, div_le_iff₀ l0] at h5
    have h6 : 1 / 0.411 * q y * (1 - w y) ≤ 1 / 0.411 * 0.063 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left qy (by norm_num)) (by linarith) l0.le (by norm_num)
    have : (1:ℝ) / 0.411 * 0.063 * 1 ≤ 0.155 := by norm_num
    linarith
  refine ⟨PB t tm, uB t tm, ?_⟩
  -- the cost
  have M' : 0 < M := by linarith
  have lL : log (0.37 / 0.063) ≤ 1.771 ∧ 0 ≤ log (0.37 / 0.063) := by
    refine ⟨?_, log_nonneg (by norm_num)⟩
    have e : log (0.37 / 0.063 : ℝ) = 2 * log 2 + log (185 / 126) := by
      have e' : (0.37 / 0.063 : ℝ) = 2 ^ 2 * (185 / 126) := by norm_num
      rw [e', log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have a1 := s06_lg (y := 185 / 126) (by norm_num)
    norm_num only at a1
    have l2 := Real.log_two_lt_d9
    rw [e]; linarith [a1.2]
  set B : ℝ := s06_D b - n * log (M / 0.49) + b * log (0.37 / 0.063) with hB
  have B6 : B ≤ 0.6371 := by
    have h1 : -(n * log (M / 0.49)) ≤ 0.06 * log (0.49 / 0.482) := by
      have e : -(n * log (M / 0.49)) = n * log (0.49 / M) := by
        rw [log_div M'.ne' (by norm_num), log_div (by norm_num) M'.ne']; ring
      rw [e]
      have h2 : log (0.49 / M) ≤ log (0.49 / 0.482) :=
        log_le_log (div_pos (by norm_num) M') (div_le_div_of_nonneg_left (by norm_num) (by norm_num) M0)
      have h3 : 0 ≤ log (0.49 / 0.482 : ℝ) := log_nonneg (by norm_num)
      exact (mul_le_mul_of_nonneg_left h2 nn.le).trans (mul_le_mul_of_nonneg_right n1 h3)
    have h4 : log (0.49 / 0.482 : ℝ) ≤ 0.01647 := by
      have e : log (0.49 / 0.482 : ℝ) = log (245 / 241) := by norm_num
      have a1 := s06_lg (y := 245 / 241) (by norm_num)
      norm_num only at a1
      rw [e]; linarith [a1.2]
    have h5 := mul_le_mul_of_nonneg_left lL.1 hb.le
    rw [hB, s06_D]
    nlinarith only [h1, h4, h5, hb, b1]
  have PuB : ∀ y ∈ Icc t₁ t, q y ≤ 0.063 → 0.357 * exp (-((s06_D b - n * log (M / 0.49)) / n)) ≤ P y * u y := by
    intro y hy qy
    have h1 := PB y hy
    have h2 := uB y hy qy
    have e : 0.864 * M * exp (-(s06_D b / n)) = 0.864 * 0.49 * exp (-((s06_D b - n * log (M / 0.49)) / n)) := by
      have e1 : -((s06_D b - n * log (M / 0.49)) / n) = -(s06_D b / n) + log (M / 0.49) := by
        field_simp; ring
      rw [e1, exp_add, exp_log (div_pos M' (by norm_num))]
      field_simp
    rw [e] at h1
    have h4 := mul_le_mul h1 h2 (by norm_num) (Ppos y).le
    have h5 := exp_pos (-((s06_D b - n * log (M / 0.49)) / n))
    linarith
  -- the gain above `.063`
  have q1t : q t₁ ≤ 0.063 := by linarith [arr.1]
  have main : 0.357 * exp ((log (0.982 / (1.045 - max (q t) 0.063)) - B) / n) * min 1 (0.37 / q t) ≤ P t * u t :=
    s06_gain hb hab hs p ha ha' t1t below q1t qmono rfl hB PuB
  rw [s06_V]
  have k0 : 0 ≤ (0.06 / n) ^ 3 := pow_nonneg (div_nonneg (by norm_num) nn.le) _
  have h1 := mul_le_mul_of_nonneg_left main k0
  refine le_trans ?_ h1
  have qt := qpos t
  have min0 : 0 ≤ min 1 (0.37 / q t) := le_min zero_le_one (div_nonneg (by norm_num) qt.le)
  have h2 : exp ((log (0.982 / (1.045 - max (q t) 0.063)) - 0.6371) / n)
      ≤ exp ((log (0.982 / (1.045 - max (q t) 0.063)) - B) / n) :=
    exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) nn.le)
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 0.357 * (0.06 / n) ^ 3 by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 min0
  refine h4.trans (le_of_eq ?_)
  ring
end
end Smol1
