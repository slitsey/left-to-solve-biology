import Pos.Pass13
import Pos.Pass14
import Pos.Pass12
import Pos.Contract

namespace Smol1
open Real MeasureTheory Set Filter Topology

/-! Part VI signs, pre-contact lemma (PAPER-C4-SWITCH.md). -/

/-- rational bound for a fractional power -/
lemma s15_rp_le {x c : ℝ} {p q : ℕ} (x0 : 0 ≤ x) (c0 : 0 ≤ c) (q0 : q ≠ 0) (h : x ^ p ≤ c ^ q) :
    x ^ ((p : ℝ) / q) ≤ c := by
  have e : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← rpow_natCast, ← rpow_mul x0, div_mul_cancel₀ _ (by exact_mod_cast q0), rpow_natCast]
  exact (pow_le_pow_iff_left₀ (rpow_nonneg x0 _) c0 q0).1 (e ▸ h)

lemma s15_le_rp {x c : ℝ} {p q : ℕ} (x0 : 0 ≤ x) (c0 : 0 ≤ c) (q0 : q ≠ 0) (h : c ^ q ≤ x ^ p) :
    c ≤ x ^ ((p : ℝ) / q) := by
  have e : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← rpow_natCast, ← rpow_mul x0, div_mul_cancel₀ _ (by exact_mod_cast q0), rpow_natCast]
  exact (pow_le_pow_iff_left₀ c0 (rpow_nonneg x0 _) q0).1 (e ▸ h)

/-- `log K(n) + log 2` is convex, so it is below its values at the ends -/
lemma s15_Kconv {n l r M : ℝ} (l0 : 0 < l) (ln : l ≤ n) (nr : n ≤ r) (r1 : r < 1)
    (hl : l * log (6 * l) + (1 - l) * log (1 - l) ≤ M)
    (hr : r * log (6 * r) + (1 - r) * log (1 - r) ≤ M) :
    n * log (6 * n) + (1 - n) * log (1 - n) ≤ M := by
  have e : ∀ x : ℝ, 0 < x → x * log (6 * x) + (1 - x) * log (1 - x)
      = x * log x + x * log 6 + (1 - x) * log (1 - x) := fun x x0 => by
    rw [log_mul (by norm_num) x0.ne']; ring
  have C : ConvexOn ℝ (Icc l r) (fun x : ℝ => x * log x + x * log 6 + (1 - x) * log (1 - x)) := by
    refine ((Real.convexOn_mul_log.subset (fun x hx => (l0.le.trans hx.1 : (0:ℝ) ≤ x)) (convex_Icc l r)).add
      ⟨convex_Icc l r, fun x _ y _ u v _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩).add
      ⟨convex_Icc l r, fun x hx y hy u v u0 v0 uv => ?_⟩
    have h := Real.convexOn_mul_log.2 (x := 1 - x) (show (0:ℝ) ≤ 1 - x by linarith [hx.2])
      (y := 1 - y) (show (0:ℝ) ≤ 1 - y by linarith [hy.2]) u0 v0 uv
    have ee : u • (1 - x) + v • (1 - y) = 1 - (u • x + v • y) := by
      simp only [smul_eq_mul]; linear_combination uv
    rwa [ee] at h
  have lr : l ≤ r := ln.trans nr
  have h := C.le_on_segment (left_mem_Icc.2 lr) (right_mem_Icc.2 lr)
    (show n ∈ segment ℝ l r by rw [segment_eq_Icc lr]; exact ⟨ln, nr⟩)
  try beta_reduce at h
  rw [← e l l0, ← e r (l0.trans_le lr), ← e n (l0.trans_le ln)] at h
  exact h.trans (max_le hl hr)

lemma s15_Kend {x y c : ℝ} {k m : ℕ} (x0 : 0 < x) (y0 : 0 < y) (m0 : (m:ℝ) ≠ 0)
    (h : x ^ k * y ^ (m - k) ≤ c ^ m) (km : k ≤ m) :
    (k:ℝ) / m * log x + (1 - (k:ℝ) / m) * log y ≤ log c := by
  have h1 := log_le_log (mul_pos (pow_pos x0 _) (pow_pos y0 _)) h
  rw [log_mul (pow_pos x0 _).ne' (pow_pos y0 _).ne', log_pow, log_pow, log_pow, Nat.cast_sub km] at h1
  have mp : (0:ℝ) < m := lt_of_le_of_ne (Nat.cast_nonneg m) m0.symm
  have e : (k:ℝ) / m * log x + (1 - (k:ℝ) / m) * log y = ((k:ℝ) * log x + ((m:ℝ) - k) * log y) / m := by
    field_simp
    
  rw [e, div_le_iff₀ mp]
  linarith

/-- the global ceiling `K(n)` on `.10 ≤ n ≤ .15` (PAPER prints `.429`; `K(.10) = .43212`) -/
lemma s15_qK {n q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15)
    (h : q ≤ (6 * n) ^ n * (1 - n) ^ (1 - n) / 2) : q ≤ 0.4322 ∧ (0.125 ≤ n → q ≤ 0.43) := by
  have x0 : (0:ℝ) < 6 * n := by linarith
  have y0 : (0:ℝ) < 1 - n := by linarith
  have key : ∀ c : ℝ, 0 < c → n * log (6 * n) + (1 - n) * log (1 - n) ≤ log c → q ≤ c / 2 := fun c c0 hc => by
    have e : (6 * n) ^ n * (1 - n) ^ (1 - n) ≤ c := by
      refine (log_le_log_iff (mul_pos (rpow_pos_of_pos x0 _) (rpow_pos_of_pos y0 _)) c0).1 ?_
      rwa [log_mul (rpow_pos_of_pos x0 _).ne' (rpow_pos_of_pos y0 _).ne', log_rpow x0, log_rpow y0]
    linarith
  have e15 : (0.15:ℝ) * log (6 * 0.15) + (1 - 0.15) * log (1 - 0.15) ≤ log 0.86 := by
    have := s15_Kend (x := 0.9) (y := 0.85) (c := 0.86) (k := 3) (m := 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  constructor
  · have e10 : (0.10:ℝ) * log (6 * 0.10) + (1 - 0.10) * log (1 - 0.10) ≤ log 0.8644 := by
      have := s15_Kend (x := 0.6) (y := 0.9) (c := 0.8644) (k := 1) (m := 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    have := key 0.8644 (by norm_num) (s15_Kconv (by norm_num) n0 n1 (by norm_num) e10
      (e15.trans (log_le_log (by norm_num) (by norm_num))))
    linarith
  · intro n2
    have e12 : (0.125:ℝ) * log (6 * 0.125) + (1 - 0.125) * log (1 - 0.125) ≤ log 0.86 := by
      have := s15_Kend (x := 0.75) (y := 0.875) (c := 0.86) (k := 1) (m := 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    have := key 0.86 (by norm_num) (s15_Kconv (by norm_num) n2 n1 (by norm_num) e12 e15)
    linarith

/-- `2^n ≤ 1.1097`, so `1.8 q ≤ 2q/2^n` -/
lemma s15_two {n : ℝ} (n1 : n ≤ 0.15) : (2:ℝ) ^ n ≤ 1.1097 := by
  refine (rpow_le_rpow_of_exponent_le one_le_two n1).trans ?_
  have := s15_rp_le (x := 2) (c := 1.1097) (p := 3) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- weighted tangent plane of the height bound at `w₀` -/
lemma s15_htan {n w w0 : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 1) (w00 : 0 < w0) (w01 : w0 < 1) (w' : 0 ≤ w) (w'' : w ≤ 1) :
    (6 * w) ^ n * (1 - w) ^ (1 - n) ≤
      (6 * w0) ^ n * (1 - w0) ^ (1 - n) * (n * (w / w0) + (1 - n) * ((1 - w) / (1 - w0))) := by
  have c1 : 0 < 1 - w0 := by linarith
  have h := geom_mean_le_arith_mean2_weighted n0 (show (0:ℝ) ≤ 1 - n by linarith)
    (div_nonneg w' w00.le) (div_nonneg (show 0 ≤ 1 - w by linarith) c1.le) (by ring)
  have e : (6 * w) ^ n * (1 - w) ^ (1 - n) =
      (6 * w0) ^ n * (1 - w0) ^ (1 - n) * ((w / w0) ^ n * ((1 - w) / (1 - w0)) ^ (1 - n)) := by
    have e1 : (6 * w) ^ n = (6 * w0) ^ n * (w / w0) ^ n := by
      rw [← mul_rpow (by positivity) (div_nonneg w' w00.le)]
      congr 1; field_simp
    have e2 : (1 - w) ^ (1 - n) = (1 - w0) ^ (1 - n) * ((1 - w) / (1 - w0)) ^ (1 - n) := by
      rw [← mul_rpow c1.le (div_nonneg (by linarith) c1.le), mul_div_cancel₀ _ c1.ne']
    rw [e1, e2]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg c1.le _))

/-- `q ≤ (6w)^n (1-w)^{1-n}/2` for `w ≥ n`: from the last hit of `n` the derivative of
`log q + n log(n/w) + (1-n) log((1-n)/(1-w))` is nonpositive -/
theorem s15_height {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (a0 : 0.85 ≤ a) (t : ℝ) (wn : 1 - a ≤ sl b (dens φ) t) :
    Qp a b (dens φ) t ≤ (6 * sl b (dens φ) t) ^ (1 - a) * (1 - sl b (dens φ) t) ^ (1 - (1 - a)) / 2 := by
  set n := 1 - a with hn
  have n0 : 0 < n := by rw [hn]; linarith
  have a1 : a < 1 := by rw [hn] at n0; linarith
  have na : 1 - n = a := by rw [hn]; ring
  have a00 : 0 < a := by linarith
  have Q0 : ∀ r, 0 < Qp a b (dens φ) r := fun r => (adm hb hab hs p r).Q0
  have Wd : ∀ r, ∃ d, HasDerivAt (sl b (dens φ)) d r ∧ d ≤ sl b (dens φ) r * (1 - sl b (dens φ) r) ∧
      0 < sl b (dens φ) r ∧ sl b (dens φ) r < 1 := fun r => ps_dw hb hab hs p r
  have wc : Continuous (sl b (dens φ)) := continuous_iff_continuousAt.2 fun r => by
    obtain ⟨d, hd, _⟩ := Wd r; exact hd.continuousAt
  have Qd : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (1 - a - sl b (dens φ) r)) r :=
    fun r => (PQ_deriv hb hab hs p r).2.1
  have Qc : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (Qd r).continuousAt
  -- some earlier time has `w ≤ n`
  have ex : ∃ s ≤ t, sl b (dens φ) s ≤ n := by
    by_contra h
    push Not at h
    have qm : ∀ r ≤ t, Qp a b (dens φ) t ≤ Qp a b (dens φ) r := by
      intro r rt
      have anti : AntitoneOn (Qp a b (dens φ)) (Iic t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic t) Qc.continuousOn
          (fun x _ => (Qd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Iic] at hx
        rw [(Qd x).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Q0 x).le (by have := h x (le_of_lt hx); linarith)
      exact anti rt self_mem_Iic rt
    set c := n * (Qp a b (dens φ) t) ^ (b / a) with hc
    have c0 : 0 < c := mul_pos n0 (rpow_pos_of_pos (Q0 t) _)
    obtain ⟨s, st, hsP⟩ := (ps_left hb hab hs p).2 c c0 t
    have H := adm hb hab hs p s
    have h1 : sl b (dens φ) s ≤ Pp a b (dens φ) s * (1 / Qp a b (dens φ) t) ^ (b / a) := by
      refine H.wP.trans (mul_le_mul_of_nonneg_left ?_ H.P0.le)
      refine rpow_le_rpow (div_nonneg (H.w0.le.trans H.wu) H.Q0.le) ?_ (div_nonneg hb.le a00.le)
      exact div_le_div₀ zero_le_one H.u1.le (Q0 t) (qm s st)
    have h2 : Pp a b (dens φ) s * (1 / Qp a b (dens φ) t) ^ (b / a) ≤ n := by
      have k0 : 0 < (Qp a b (dens φ) t) ^ (b / a) := rpow_pos_of_pos (Q0 t) _
      rw [div_rpow zero_le_one (Q0 t).le, one_rpow, mul_one_div, div_le_iff₀ k0]
      exact hsP
    linarith [h s st]
  obtain ⟨s0, s0t, s0n⟩ := ex
  -- the last time with `w ≤ n`
  set T := Icc s0 t ∩ sl b (dens φ) ⁻¹' Iic n with hT
  have Tc : IsClosed T := isClosed_Icc.inter (isClosed_Iic.preimage wc)
  have Tne : T.Nonempty := ⟨s0, ⟨le_rfl, s0t⟩, s0n⟩
  have Tb : BddAbove T := ⟨t, fun x hx => hx.1.2⟩
  have hm := Tc.csSup_mem Tne Tb
  set m := sSup T with hmd
  have mt : m ≤ t := hm.1.2
  have above : ∀ x ∈ Ioc m t, n < sl b (dens φ) x := fun x hx => by
    by_contra h
    have : x ≤ m := le_csSup Tb ⟨⟨hm.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h⟩
    linarith [hx.1]
  have wm : sl b (dens φ) m = n := by
    refine le_antisymm hm.2 ?_
    rcases mt.lt_or_eq with h | h
    · have ne : (𝓝[Ioo m t] m).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h.ne]; exact left_mem_Icc.2 h.le
      exact ge_of_tendsto (wc.continuousWithinAt (s := Ioo m t) (x := m))
        (eventually_nhdsWithin_of_forall fun x hx => (above x ⟨hx.1, hx.2.le⟩).le)
    · rw [h]; exact wn
  set f : ℝ → ℝ := fun r => log (Qp a b (dens φ) r) + (n * (log n - log (sl b (dens φ) r))
    + (1 - n) * (log (1 - n) - log (1 - sl b (dens φ) r))) with hf
  have fd : ∀ x, ∃ d, HasDerivAt f d x ∧ (n ≤ sl b (dens φ) x → d ≤ 0) := by
    intro x
    obtain ⟨d, hd, dle, w0, w1⟩ := Wd x
    have w1' : (1 - sl b (dens φ) x) ≠ 0 := by linarith
    have h1 := (Qd x).log (Q0 x).ne'
    have h2 := ((hd.log w0.ne').const_sub (log n)).const_mul n
    have h3 := (((hd.const_sub 1).log w1').const_sub (log (1 - n))).const_mul (1 - n)
    have h := h1.add (h2.add h3)
    refine ⟨_, h, fun nw => ?_⟩
    have hq : Qp a b (dens φ) x * (1 - a - sl b (dens φ) x) / Qp a b (dens φ) x = n - sl b (dens φ) x := by
      rw [hn, mul_div_cancel_left₀ _ (Q0 x).ne']
    have e : n * -(d / sl b (dens φ) x) + (1 - n) * -(-d / (1 - sl b (dens φ) x))
        = (sl b (dens φ) x - n) * (d / (sl b (dens φ) x * (1 - sl b (dens φ) x))) := by
      field_simp
      ring
    have dd : d / (sl b (dens φ) x * (1 - sl b (dens φ) x)) ≤ 1 := by
      rw [div_le_one (mul_pos w0 (by linarith))]; exact dle
    have := mul_le_mul_of_nonneg_left dd (sub_nonneg.2 nw)
    rw [hq, e]
    linarith
  have fm : f t ≤ f m := by
    have fc : Continuous f := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨d, hd, _⟩ := fd x; exact hd.continuousAt
    have anti : AntitoneOn f (Icc m t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc m t) fc.continuousOn
        (fun x _ => by obtain ⟨d, hd, _⟩ := fd x; exact hd.differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      obtain ⟨d, hd, h⟩ := fd x
      rw [hd.deriv]
      exact h (above x ⟨hx.1, hx.2.le⟩).le
    exact anti (left_mem_Icc.2 mt) (right_mem_Icc.2 mt) mt
  have fmv : f m = log (Qp a b (dens φ) m) := by
    simp only [hf, wm]; ring
  have qm : Qp a b (dens φ) m ≤ (6 * n) ^ n * (1 - n) ^ (1 - n) / 2 := by
    have := (adm hb hab hs p m).Q1
    rw [← hn] at this
    rwa [na]
  obtain ⟨_, _, _, w0, w1⟩ := Wd t
  set w := sl b (dens φ) t with hw
  have c1 : 0 < 1 - w := by linarith
  have c2 : 0 < 1 - n := by rw [na]; exact a00
  have R0 : 0 < (6 * w) ^ n * (1 - w) ^ (1 - n) / 2 := by
    have : 0 < 6 * w := by linarith
    exact div_pos (mul_pos (rpow_pos_of_pos this _) (rpow_pos_of_pos c1 _)) two_pos
  have K0 : 0 < (6 * n) ^ n * (1 - n) ^ (1 - n) / 2 := by
    have : 0 < 6 * n := by linarith
    exact div_pos (mul_pos (rpow_pos_of_pos this _) (rpow_pos_of_pos c2 _)) two_pos
  refine (log_le_log_iff (Q0 t) R0).1 ?_
  have eR : ∀ x : ℝ, 0 < x → x < 1 → log ((6 * x) ^ n * (1 - x) ^ (1 - n) / 2) =
      n * (log 6 + log x) + (1 - n) * log (1 - x) - log 2 := fun x x0 x1 => by
    have h6 : (0:ℝ) < 6 * x := by linarith
    have h1 : 0 < 1 - x := by linarith
    rw [log_div (mul_pos (rpow_pos_of_pos h6 _) (rpow_pos_of_pos h1 _)).ne' two_ne_zero,
      log_mul (rpow_pos_of_pos h6 _).ne' (rpow_pos_of_pos h1 _).ne', log_rpow h6, log_rpow h1,
      log_mul (by norm_num) x0.ne']
  have h1 := log_le_log (Q0 m) qm
  rw [eR n n0 (by linarith)] at h1
  rw [eR w w0 w1]
  have h2 : f t ≤ log (Qp a b (dens φ) m) := fm.trans_eq fmv
  simp only [hf, ← hw] at h2
  linarith

end Smol1
