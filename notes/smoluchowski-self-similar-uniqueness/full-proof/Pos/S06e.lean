import Pos.S06d
import Pos.Pass7
import Pos.Pass13
/-! S06, part e: ASCENT-END-FALL §1, above contact. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- facts for `P ≤ p* = .80 n` (ASCENT-END-FALL §2, first lines) -/
lemma s06_small {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t : ℝ) (hP : Pp a b (dens φ) t ≤ 0.80 * (1 - a)) :
    sl b (dens φ) t ≤ 1 - a ∧
    Mt (dens φ) 1 t ≤ 1.0522 - 0.8278 * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) ∧
    Mt (dens φ) 1 t ^ (1 - a) < 1.004 ∧
    a * Qp a b (dens φ) t / (1.004 - Qp a b (dens φ) t) < 1 - sl a (dens φ) t ∧
    0.94 * Qp a b (dens φ) t / (1.004 - Qp a b (dens φ) t) ≤ 1 - sl a (dens φ) t := by
  have H := adm hb hab hs p t
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have q4 := (s06_Kc hb hab hs p ha ha' t).2
  have past := s06_past hb hab hs p ha ha' t
  have main := ps_M1_le hb hab hs p t
  dsimp only at main
  have Mbd := ps_Mb_bd hb hab hs p t (by linarith)
  set P := Pp a b (dens φ) t with hPd
  set q := Qp a b (dens φ) t with hqd
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  set M := Mt (dens φ) 1 t with hM
  set Mb := Mt (dens φ) b t with hMb
  have wn : w ≤ 1 - a := by linarith
  have g0 : 0 < 1 - u := by linarith [H.u1]
  have l0 : 0 < 1 - w := by linarith
  have P0 := H.P0
  have q0 := H.Q0
  have P48 : P ≤ 0.048 := by linarith
  have q45 : q < 0.449 := by linarith
  set R := (1 - u) / (1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg g0.le l0.le
  have Mb0 : 0 ≤ Mb := by
    have h := mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
    rw [hMb]; unfold Mt
    refine div_nonneg (integral_nonneg_of_ae (p.wp.pos.mono fun x hx => ?_)) (integral_nonneg fun x => ?_)
    · exact mul_nonneg (rpow_nonneg (mul_nonneg (exp_pos _).le hx.le) _) (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    · exact mul_nonneg (sq_nonneg _) (exp_pos _).le
  have four : (4:ℝ) ^ b ≤ 1.087 := by
    have h : (4:ℝ) ^ b ≤ 4 ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4:ℝ) ^ (0.06:ℝ) ≤ 1.087 := by
      have e : (4:ℝ) ^ (0.06:ℝ) = ((4:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have e2 : (1.087:ℝ) = ((1.087:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [e, e2]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact h.trans h2
  have Mb1 : Mb ≤ 1.087 := by
    refine Mbd.trans ?_
    have base : (1 + 4 ^ b * P) / (1 - q) ≤ 1.91 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul four P48 P0.le (by norm_num)
      linarith
    have base0 : 0 ≤ (1 + 4 ^ b * P) / (1 - q) := by
      refine div_nonneg ?_ (by linarith)
      have := mul_pos (rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) b) P0
      linarith
    have h1 : ((1 + 4 ^ b * P) / (1 - q)) ^ b ≤ (1.91:ℝ) ^ b := rpow_le_rpow base0 base hb.le
    have h2 : (1.91:ℝ) ^ b ≤ (1.91:ℝ) ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (1.91:ℝ) ^ (0.06:ℝ) ≤ 1.087 := by
      have e : (1.91:ℝ) ^ (0.06:ℝ) = ((1.91:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have e2 : (1.087:ℝ) = ((1.087:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [e, e2]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (h2.trans h3)
  have PMb : P * Mb ≤ 0.0522 := by
    have := mul_le_mul P48 Mb1 Mb0 (by norm_num)
    linarith
  have M1 : M ≤ 1.0522 - 0.8278 * R := by
    have h : (P * Mb + 2 * w - 1) * R ≤ -0.8278 * R := mul_le_mul_of_nonneg_right (by linarith) R0
    linarith only [main, h, PMb]
  have M0 := H.M0
  have Mn : M ^ (1 - a) < 1.004 := by
    have h1 : M ^ (1 - a) ≤ (1.0522:ℝ) ^ (1 - a) := rpow_le_rpow M0.le (by linarith) (by linarith)
    have h2 : (1.0522:ℝ) ^ (1 - a) ≤ (1.0522:ℝ) ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) n1
    have h3 : (1.0522:ℝ) ^ (0.06:ℝ) < 1.004 := by
      have e : (1.0522:ℝ) ^ (0.06:ℝ) = ((1.0522:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have e2 : (1.004:ℝ) = ((1.004:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [e, e2]
      exact rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    exact (h1.trans h2).trans_lt h3
  have I1 := H.I1
  have Mn0 : 0 < M ^ (1 - a) := rpow_pos_of_pos M0 _
  have key : q * (1 - w) < (1 - u) * (1.004 - q) := by
    have h : M ^ (1 - a) * (1 - u) < 1.004 * (1 - u) := mul_lt_mul_of_pos_right Mn g0
    have e : q * (2 - u - w) = q * (1 - u) + q * (1 - w) := by ring
    linarith only [I1, h, e]
  have den : 0 < 1.004 - q := by linarith
  refine ⟨wn, M1, Mn, ?_, ?_⟩
  · rw [div_lt_iff₀ den]
    have : a * q ≤ q * (1 - w) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith
  · rw [div_le_iff₀ den]
    have : 0.94 * q ≤ q * (1 - w) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith

/-- `Z_+` above contact -/
def s06_Z (n b x : ℝ) : ℝ := if x ≤ 0.12 then max n (1.08 * x) else if x ≤ 0.30 then 1.028 * x else (1 + 0.70 * b) * x
/-- `S(P) = ∫_{p*}^P (Z_+ - n)/P` -/
def s06_S (n b x : ℝ) : ℝ :=
  if x ≤ n / 1.08 then 0
  else if x ≤ 0.12 then 1.08 * (x - n / 1.08) - n * log (x / (n / 1.08))
  else if x ≤ 0.30 then (1.08 * (0.12 - n / 1.08) - n * log (0.12 / (n / 1.08))) + (1.028 * (x - 0.12) - n * log (x / 0.12))
  else (1.08 * (0.12 - n / 1.08) - n * log (0.12 / (n / 1.08))) + (1.028 * (0.30 - 0.12) - n * log (0.30 / 0.12))
    + ((1 + 0.70 * b) * (x - 0.30) - n * log (x / 0.30))

lemma s06_S_M {n b M : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) (M0 : 0.30 < M) :
    s06_S n b M = 0.31464 + (1 + 0.70 * b) * (M - 0.30) - n - n * log (1.08 * M / n) := by
  have nn : 0 < n := by linarith
  have c : n / 1.08 < 0.056 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  rw [s06_S, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  have M' : 0 < M := by linarith
  have e : log (1.08 * M / n) = log (0.12 / (n / 1.08)) + log (0.30 / 0.12) + log (M / 0.30) := by
    rw [← log_mul (by positivity) (by norm_num), ← log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  rw [e]; ring

lemma s06_S_cont {n b : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) : ContinuousOn (s06_S n b) (Ioi 0) := by
  have nn : 0 < n := by linarith
  have c : n / 1.08 < 0.056 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have c0 : 0 < n / 1.08 := by positivity
  have lc : ∀ d : ℝ, 0 < d → ContinuousOn (fun x => log (x / d)) (Ioi 0) := fun d d0 =>
    ContinuousOn.log (by fun_prop) (fun x (hx : 0 < x) => (div_pos hx d0).ne')
  set f1 : ℝ → ℝ := fun x => 1.08 * (x - n / 1.08) - n * log (x / (n / 1.08)) with hf1
  set A : ℝ := 1.08 * (0.12 - n / 1.08) - n * log (0.12 / (n / 1.08)) with hA
  set f2 : ℝ → ℝ := fun x => A + (1.028 * (x - 0.12) - n * log (x / 0.12)) with hf2
  set B : ℝ := A + (1.028 * (0.30 - 0.12) - n * log (0.30 / 0.12)) with hB
  set f3 : ℝ → ℝ := fun x => B + ((1 + 0.70 * b) * (x - 0.30) - n * log (x / 0.30)) with hf3
  have c1 : ContinuousOn f1 (Ioi 0) := (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
    (continuousOn_const.mul (lc _ c0))
  have c2 : ContinuousOn f2 (Ioi 0) := continuousOn_const.add
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub (continuousOn_const.mul (lc _ (by norm_num))))
  have c3 : ContinuousOn f3 (Ioi 0) := continuousOn_const.add
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub (continuousOn_const.mul (lc _ (by norm_num))))
  have j2 : ContinuousOn (fun x => if x ≤ 0.30 then f2 x else f3 x) (Ioi 0) := by
    refine ContinuousOn.if (fun x hx => ?_) (c2.mono inter_subset_left) (c3.mono inter_subset_left)
    have e : x = 0.30 := by
      have h := hx.2
      rw [show {a : ℝ | a ≤ 0.30} = Iic 0.30 from rfl, frontier_Iic] at h
      exact h
    rw [e, hf2, hf3, hB]
    norm_num
  have j1 : ContinuousOn (fun x => if x ≤ 0.12 then f1 x else if x ≤ 0.30 then f2 x else f3 x) (Ioi 0) := by
    refine ContinuousOn.if (fun x hx => ?_) (c1.mono inter_subset_left) (j2.mono inter_subset_left)
    have e : x = 0.12 := by
      have h := hx.2
      rw [show {a : ℝ | a ≤ 0.12} = Iic 0.12 from rfl, frontier_Iic] at h
      exact h
    rw [e, if_pos (by norm_num : (0.12:ℝ) ≤ 0.30), hf1, hf2, hA]
    norm_num
  have j0 : ContinuousOn (fun x => if x ≤ n / 1.08 then 0 else if x ≤ 0.12 then f1 x else if x ≤ 0.30 then f2 x else f3 x) (Ioi 0) := by
    refine ContinuousOn.if (fun x hx => ?_) continuousOn_const (j1.mono inter_subset_left)
    have e : x = n / 1.08 := by
      have h := hx.2
      rw [show {a : ℝ | a ≤ n / 1.08} = Iic (n / 1.08) from rfl, frontier_Iic] at h
      exact h
    rw [e, if_pos (by linarith), hf1]
    simp only [sub_self, mul_zero, div_self c0.ne', log_one]
  exact j0

lemma s06_S_deriv {n b x : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) (x0 : 0.80 * n < x) :
    HasDerivWithinAt (s06_S n b) ((s06_Z n b x - n) / x) (Iic x) x := by
  have nn : 0 < n := by linarith
  have x00 : 0 < x := by linarith
  have c : n / 1.08 < 0.056 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have c0 : 0 < n / 1.08 := by positivity
  -- a formula on a left neighbourhood
  have key : ∀ (f : ℝ → ℝ) (l d : ℝ), l < x → HasDerivAt f d x → (∀ y ∈ Ioc l x, s06_S n b y = f y) →
      d = (s06_Z n b x - n) / x → HasDerivWithinAt (s06_S n b) ((s06_Z n b x - n) / x) (Iic x) x := by
    intro f l d lx hf eq ed
    rw [← ed]
    exact hf.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE lx) eq) (eq x ⟨lx, le_rfl⟩)
  have piece : ∀ (A k m : ℝ), 0 < m → HasDerivAt (fun y => A + (k * (y - m) - n * log (y / m))) (k - n / x) x := by
    intro A k m m0
    have h := ((((hasDerivAt_id x).sub_const m).const_mul k).sub
      ((((hasDerivAt_id x).div_const m).log (div_pos x00 m0).ne').const_mul n)).const_add A
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  rcases le_or_gt x (n / 1.08) with h1 | h1
  · refine key (fun _ => 0) (x - 1) 0 (by linarith) (hasDerivAt_const _ _)
      (fun y hy => by rw [s06_S, if_pos (hy.2.trans h1)]) ?_
    have : 1.08 * x ≤ n := by
      rw [le_div_iff₀ (by norm_num)] at h1; linarith
    rw [s06_Z, if_pos (by linarith), max_eq_left this, sub_self, zero_div]
  rcases le_or_gt x 0.12 with h2 | h2
  · refine key _ (n / 1.08) _ h1 (piece 0 1.08 (n / 1.08) c0) (fun y hy => ?_) ?_
    · rw [s06_S, if_neg (not_le.2 hy.1), if_pos (hy.2.trans h2), zero_add]
    · have : n ≤ 1.08 * x := by
        rw [div_lt_iff₀ (by norm_num)] at h1; linarith
      rw [s06_Z, if_pos h2, max_eq_right this]; field_simp
  rcases le_or_gt x 0.30 with h3 | h3
  · refine key _ 0.12 _ h2 (piece (1.08 * (0.12 - n / 1.08) - n * log (0.12 / (n / 1.08))) 1.028 0.12 (by norm_num))
      (fun y hy => ?_) ?_
    · have y0 : 0.12 < y := hy.1
      rw [s06_S, if_neg (by linarith), if_neg (not_le.2 y0), if_pos (hy.2.trans h3)]
    · rw [s06_Z, if_neg (not_le.2 h2), if_pos h3]; field_simp
  · refine key _ 0.30 _ h3 (piece ((1.08 * (0.12 - n / 1.08) - n * log (0.12 / (n / 1.08)))
      + (1.028 * (0.30 - 0.12) - n * log (0.30 / 0.12))) (1 + 0.70 * b) 0.30 (by norm_num)) (fun y hy => ?_) ?_
    · have y0 : 0.30 < y := hy.1
      rw [s06_S, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.2 y0)]
    · rw [s06_Z, if_neg (not_le.2 h2), if_neg (not_le.2 h3)]; field_simp

/-- the last row of the sign of FE (3) -/
lemma s06_t3 {b F : ℝ} (hb : 0 < b) (b1 : b ≤ 0.06) (F0 : 0 < F) :
    (b - 1.43 * F) * (1.28 * (F / (0.2325 + 2.75 * b)) - 0.05 * b) ≤ 0.15 * F := by
  set c : ℝ := 0.2325 + 2.75 * b with hc
  have c0 : 0 < c := by rw [hc]; linarith
  have e : (b - 1.43 * F) * (1.28 * (F / c) - 0.05 * b) = (b - 1.43 * F) * (1.28 * F - 0.05 * b * c) / c := by
    field_simp
  rw [e, div_le_iff₀ c0]
  set k : ℝ := 1.28 * b + 0.0715 * b * c - 0.15 * c with hk
  have goal : F * k ≤ 1.8304 * F ^ 2 + 0.05 * b ^ 2 * c := by
    rcases le_or_gt k 0 with h | h
    · have h1 := mul_nonpos_of_nonneg_of_nonpos F0.le h
      have h2 := mul_nonneg (sq_nonneg b) c0.le
      linarith [sq_nonneg F]
    have ku : k ≤ 0.896 * b - 0.034875 := by
      have := mul_le_mul_of_nonneg_left b1 hb.le
      rw [hk, hc]; linarith
    have b39 : 0.0389 ≤ b := by linarith
    have k1 : k ≤ 0.352 * b := by linarith
    have k2 : k ^ 2 ≤ (0.352 * b) ^ 2 := pow_le_pow_left₀ h.le k1 2
    have c1 : 0.3394 ≤ c := by rw [hc]; linarith
    have c2 := mul_le_mul_of_nonneg_left c1 (sq_nonneg b)
    have c3 := sq_nonneg b
    have d : k ^ 2 ≤ 7.3216 * (0.05 * b ^ 2 * c) := by
      have e : (0.352 * b) ^ 2 = 0.123904 * b ^ 2 := by ring
      linarith
    nlinarith only [d, sq_nonneg (3.6608 * F - k)]
  rw [hk] at goal
  linarith

/-- last row of FE (3), the assembly -/
lemma s06_end {n b P F y q Mb g : ℝ} (hb : 0 < b) (b1 : b ≤ 0.06) (n1 : n ≤ 0.06) (P0 : 0 < P)
    (F0 : 0 < F) (y0 : 0 ≤ y) (q0 : 0 ≤ q) (yy : y ≤ 1.225) (qc : q ≤ F / (0.2325 + 2.75 * b))
    (Mb3 : Mb ≤ 1 + 0.65 * b) (J : Mb ≥ 0) (gy : g = y * F) (bF : 0 < b - 1.43 * F) (h2 : 0.30 < P) :
    ((1 + 0.70 * b) * P - n) * (g - 1.43 * F) + (b - 1.43 * F) * (P * Mb * (1 + y * q) - (1 + 0.70 * b) * P) ≤ 0 := by
  set cM : ℝ := 0.2325 + 2.75 * b with hcM
  have cM0 : 0 < cM := by rw [hcM]; linarith
  have Jb : P * Mb * (1 + y * q) ≤ P * (1 + 0.65 * b + 1.28 * (F / cM)) := by
    have k1 : y * q ≤ 1.225 * (F / cM) := mul_le_mul yy qc q0 (by norm_num)
    have Fc : 0 ≤ F / cM := div_nonneg F0.le cM0.le
    have k2 : Mb * (1 + y * q) ≤ (1 + 0.65 * b) * (1 + 1.225 * (F / cM)) :=
      mul_le_mul Mb3 (by linarith) (by linarith [mul_nonneg y0 q0]) (by linarith)
    have e : P * Mb * (1 + y * q) = P * (Mb * (1 + y * q)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (k2.trans ?_) P0.le
    have k3 := mul_le_mul_of_nonneg_right (show (1 + 0.65 * b) * 1.225 ≤ 1.28 by linarith) Fc
    linarith
  have Zn : 0.80 * P ≤ (1 + 0.70 * b) * P - n := by
    have := mul_nonneg hb.le P0.le
    linarith
  have gl : g - 1.43 * F ≤ -(0.205 * F) := by
    have := mul_le_mul_of_nonneg_right yy F0.le
    linarith
  have t1 : ((1 + 0.70 * b) * P - n) * (g - 1.43 * F) ≤ -(0.80 * P * (0.205 * F)) := by
    have h3 := mul_le_mul_of_nonneg_left gl (le_trans (by linarith) Zn : 0 ≤ (1 + 0.70 * b) * P - n)
    have h4 := mul_le_mul_of_nonneg_right Zn (show 0 ≤ 0.205 * F by linarith)
    linarith
  have t2 : (b - 1.43 * F) * (P * Mb * (1 + y * q) - (1 + 0.70 * b) * P)
      ≤ P * ((b - 1.43 * F) * (1.28 * (F / cM) - 0.05 * b)) := by
    have h3 := mul_le_mul_of_nonneg_left
      (show P * Mb * (1 + y * q) - (1 + 0.70 * b) * P ≤ P * (1.28 * (F / cM) - 0.05 * b) by linarith) bF.le
    linarith
  have t3 : (b - 1.43 * F) * (1.28 * (F / cM) - 0.05 * b) ≤ 0.15 * F := by
    exact (hcM ▸ s06_t3 hb b1 F0)
  have t4 := mul_le_mul_of_nonneg_left t3 P0.le
  have := mul_nonneg P0.le F0.le
  linarith

set_option maxHeartbeats 400000 in
/-- the conditions on `F < b/L` above contact: `g < b` and the sign of FE (3) -/
lemma s06_sign {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t : ℝ) (hP : 0.80 * (1 - a) ≤ Pp a b (dens φ) t)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.43) :
    1 - sl a (dens φ) t < b ∧
    (s06_Z (1 - a) b (Pp a b (dens φ) t) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.43 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))
      + (b - 1.43 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))
        * (Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
          - s06_Z (1 - a) b (Pp a b (dens φ) t)) ≤ 0 := by
  have H := adm hb hab hs p t
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have past := s06_past hb hab hs p ha ha' t
  have peak := s06_peak hb hab hs p ha ha' t
  have gF := ps_gF hb hab hs p t
  dsimp only at gF
  have Mbd := ps_Mb_bd hb hab hs p t
  set P := Pp a b (dens φ) t with hPd
  set q := Qp a b (dens φ) t with hqd
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  set Mb := Mt (dens φ) b t with hMb
  set n : ℝ := 1 - a with hn
  have P0 := H.P0
  have q0 := H.Q0
  have g0 : 0 < 1 - u := by linarith [H.u1]
  have l0 : 0 < 1 - w := by linarith [H.u1, H.wu]
  set F := q * (1 - w) with hFd
  have F0 : 0 < F := mul_pos q0 l0
  have F42 : F ≤ 0.042 := by
    have : b / 1.43 ≤ 0.042 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have qF : ∀ c : ℝ, 0 < c → c ≤ 1 - w → q ≤ F / c := by
    intro c c0 h
    rw [le_div_iff₀ c0, hFd]
    exact mul_le_mul_of_nonneg_left h q0.le
  set r : ℝ := n / (1 - b) with hr
  have m0 : 0 < 1 - b := by linarith
  have r0 : 0 ≤ r := div_nonneg (by linarith) m0.le
  have r1 : r ≤ 6/94 := by rw [hr, div_le_iff₀ m0]; linarith
  have r1' : 1 - r ≤ 1 := by linarith
  have P1 : P < 1 := by linarith
  -- `y ≤ 1/(P^{n/m} - q)`
  have yb : ∀ c qm : ℝ, c ≤ P ^ r → q ≤ qm → 0 < c - qm → (1 - u) / F ≤ 1 / (c - qm) := by
    intro c qm h1 h2 h3
    have h4 : (1 - r) * q ≤ qm := le_trans (mul_le_of_le_one_left q0.le r1') h2
    have pos : 0 < P ^ r - (1 - r) * q := by linarith
    have h := gF pos
    have e : (1 - u) / (1 - w) / q = (1 - u) / F := by
      rw [hFd]; field_simp
    rw [e] at h
    exact h.trans (one_div_le_one_div_of_le h3 (by linarith))
  -- lower bounds for `P^r`
  have rp : ∀ x l : ℝ, 0 < x → x ≤ P → x ≤ 1 → l ≤ (3/47) * log x → exp l ≤ P ^ r := by
    intro x l x0 xP x1 h
    rw [rpow_def_of_pos P0]
    refine exp_le_exp.2 (h.trans ?_)
    have lx : log x ≤ 0 := log_nonpos x0.le x1
    have h1 : (3/47) * log x ≤ r * log x := mul_le_mul_of_nonpos_right (by linarith) lx
    have h2 : r * log x ≤ r * log P := mul_le_mul_of_nonneg_left (log_le_log x0 xP) r0
    linarith
  -- the bound on `M_b`
  have Mbb : ∀ Pm qm B : ℝ, P ≤ Pm → q ≤ qm → qm < 1 → (1 + 1.087 * Pm) / (1 - qm) ≤ B → 1 ≤ B →
      Mb ≤ B ^ b := by
    intro Pm qm B h1 h2 h3 h4 h5
    have four : (4:ℝ) ^ b ≤ 1.087 := by
      have h : (4:ℝ) ^ b ≤ 4 ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) b1
      have h2 : (4:ℝ) ^ (0.06:ℝ) ≤ 1.087 := by
        have e : (4:ℝ) ^ (0.06:ℝ) = ((4:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
        have e2 : (1.087:ℝ) = ((1.087:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
        rw [e, e2]
        exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      exact h.trans h2
    have q1 : q < 1 := h2.trans_lt h3
    refine (Mbd q1).trans (rpow_le_rpow ?_ (le_trans ?_ h4) hb.le)
    · refine div_nonneg ?_ (by linarith)
      have := mul_pos (rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) b) P0
      linarith
    · have h6 := mul_le_mul four h1 P0.le (by norm_num)
      exact div_le_div₀ (by linarith [mul_pos (rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) b) P0]) (by linarith) (by linarith) (by linarith)
  -- assemble
  have y0 : 0 < (1 - u) / F := div_pos g0 F0
  set y := (1 - u) / F with hy
  have gy : 1 - u = y * F := by rw [hy]; field_simp
  have R : (1 - u) / (1 - w) = y * q := by
    rw [hy, hFd]; field_simp
  have bF : 0 < b - 1.43 * F := by
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.43)).1 hF
    linarith
  have fin : y ≤ 1.43 → 1 - u < b := by
    intro h
    have := mul_le_mul_of_nonneg_right h F0.le
    linarith
  have J : Mb ≥ 0 := by
    rw [hMb]; unfold Mt
    refine div_nonneg (integral_nonneg_of_ae (p.wp.pos.mono fun x hx => ?_)) (integral_nonneg fun x => ?_)
    · exact mul_nonneg (rpow_nonneg (mul_nonneg (exp_pos _).le hx.le) _) (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    · exact mul_nonneg (sq_nonneg _) (exp_pos _).le
  have negcase : ∀ Z : ℝ, n ≤ Z → y ≤ 1.43 → P * Mb * (1 + y * q) ≤ Z →
      (Z - n) * ((1 - u) - 1.43 * F) + (b - 1.43 * F) * (P * Mb * (1 + y * q) - Z) ≤ 0 := by
    intro Z h1 h2 h3
    have e1 : (1 - u) - 1.43 * F ≤ 0 := by
      have := mul_le_mul_of_nonneg_right h2 F0.le
      linarith
    have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) e1
    have a2 := mul_nonpos_of_nonneg_of_nonpos bF.le (sub_nonpos.2 h3)
    linarith
  have Mpow : ∀ B c : ℝ, 1 ≤ B → B ≤ c ^ ((1:ℝ)/0.06) → 0 ≤ c → B ^ b ≤ c := by
    intro B c h1 h2 h3
    have h4 : B ^ b ≤ B ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le h1 b1
    have h5 := rpow_le_rpow (le_trans zero_le_one h1) h2 (show (0:ℝ) ≤ 0.06 by norm_num)
    rw [← rpow_mul h3] at h5
    norm_num at h5 h4 ⊢
    exact h4.trans h5
  have rootle : ∀ B c : ℝ, 0 ≤ c → B ^ (3:ℕ) ≤ c ^ (50:ℕ) → 0 ≤ B → B ≤ c ^ ((1:ℝ)/0.06) := by
    intro B c c0 h B0
    have e : c ^ ((1:ℝ)/0.06) = (c ^ (50:ℕ)) ^ ((1:ℝ)/3) := by
      rw [← rpow_natCast, ← rpow_mul c0]; norm_num
    have e2 : B = (B ^ (3:ℕ)) ^ ((1:ℝ)/3) := by
      rw [← rpow_natCast, ← rpow_mul B0]; norm_num
    rw [e]
    conv_lhs => rw [e2]
    exact rpow_le_rpow (pow_nonneg B0 _) h (by norm_num)
  rw [R]
  have Rsimp : 1 - u = y * F := gy
  rcases le_or_gt P 0.12 with h1 | h1
  · -- first row
    have q5 : q ≤ 0.050 := by
      have h := qF 0.85 (by norm_num) (by linarith)
      refine h.trans ?_
      rw [div_le_iff₀ (by norm_num)]; linarith
    have pr : 0.8237 ≤ P ^ r := by
      have e : log (0.048:ℝ) = -(4 * log 2 + log (125/96)) := by
        have e' : (0.048:ℝ) = (2 ^ 4 * (125/96 : ℝ))⁻¹ := by norm_num
        rw [e', log_inv, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
      have a1 := s06_lg (y := 125/96) (by norm_num)
      norm_num only at a1
      have l2 := Real.log_two_lt_d9
      have l48 : log (0.048:ℝ) ≤ -3 := by
        have := Real.log_two_gt_d9
        have : 0 ≤ log (125/96 : ℝ) := log_nonneg (by norm_num)
        rw [e]; linarith
      have key : 3 / 47 * log (0.048:ℝ) ≤ log P * r := by
        have k1 : 0.06 * log (0.048:ℝ) ≤ n * log (0.80 * n) := by
          have h8 : (0:ℝ) < 0.80 * n := by linarith
          have m1 : log (0.80 * n) ≤ log 0.048 := log_le_log h8 (by linarith)
          have m2 : log (0.048:ℝ) - log (0.80 * n) ≤ (0.06 - n) / n := by
            have h := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 0.048) h8)
            rw [log_div (by norm_num) h8.ne'] at h
            have e : 0.048 / (0.80 * n) - 1 = (0.06 - n) / n := by
              have : n ≠ 0 := by linarith
              field_simp; ring
            linarith
          have m3 : 0.06 * ((0.06 - n) / n) ≤ (0.06 - n) * 1.2 := by
            rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
            have := mul_nonneg (show 0 ≤ 0.06 - n by linarith) (show 0 ≤ n - 0.05 by linarith)
            linarith
          have m4 := mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ 0.06 by norm_num)
          have m5 := mul_le_mul_of_nonneg_left (m1.trans l48) (show 0 ≤ 0.06 - n by linarith)
          linarith
        have k2 : n * log (0.80 * n) ≤ n * log P :=
          mul_le_mul_of_nonneg_left (log_le_log (by linarith) hP) (by linarith)
        have e2 : log P * r = n * log P / (1 - b) := by rw [hr]; ring
        rw [e2, le_div_iff₀ m0]
        have m6 : 3 / 47 * log (0.048:ℝ) * (1 - b) ≤ 3 / 47 * log (0.048:ℝ) * 0.94 :=
          mul_le_mul_of_nonpos_left (by linarith) (by linarith)
        linarith
      have h : exp (-0.19386) ≤ P ^ r := by
        rw [rpow_def_of_pos P0]
        refine exp_le_exp.2 (le_trans ?_ key)
        rw [e]; linarith [a1.2]
      refine le_trans ?_ h
      have e1 : exp (-0.19386) = (exp 0.19386)⁻¹ := exp_neg _
      have e2 := Real.exp_bound' (x := 0.19386) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e2
      norm_num at e2
      rw [e1, le_inv_comm₀ (by norm_num) (exp_pos _)]
      norm_num at e2 ⊢
      linarith
    have yy : y ≤ 1.295 := by
      have h := yb 0.8237 0.050 pr q5 (by norm_num)
      refine h.trans ?_
      norm_num
    refine ⟨fin (by linarith), ?_⟩
    have Mb11 : Mb ≤ 1.011 := by
      have h := Mbb 0.12 0.050 1.19 h1 q5 (by norm_num) (by norm_num) (by norm_num)
      exact h.trans (Mpow 1.19 1.011 (by norm_num) (rootle _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num))
    have Z1 : s06_Z n b P = max n (1.08 * P) := by rw [s06_Z, if_pos h1]
    rw [Z1]
    refine negcase _ (le_max_left _ _) (by linarith) (le_trans ?_ (le_max_right _ _))
    have h2 : y * q ≤ 1.295 * 0.050 := mul_le_mul yy q5 q0.le (by norm_num)
    have h3 : Mb * (1 + y * q) ≤ 1.011 * (1 + 1.295 * 0.050) :=
      mul_le_mul Mb11 (by linarith) (by linarith [mul_nonneg y0.le q0.le]) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 P0.le
    have e : P * Mb * (1 + y * q) = P * (Mb * (1 + y * q)) := by ring
    rw [e]
    linarith
  rcases le_or_gt P 0.30 with h2 | h2
  · -- second row
    have q6 : q ≤ 1.6 * F := by
      have h := qF 0.625 (by norm_num) (by linarith)
      refine h.trans (le_of_eq ?_)
      ring
    have q67 : q ≤ 0.0672 := by linarith
    have pr : 0.8731 ≤ P ^ r := by
      have e : log (0.12:ℝ) = -(3 * log 2 + log (25/24)) := by
        have e' : (0.12:ℝ) = (2 ^ 3 * (25/24 : ℝ))⁻¹ := by norm_num
        rw [e', log_inv, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
      have a1 := s06_lg (y := 25/24) (by norm_num)
      norm_num only at a1
      have l2 := Real.log_two_lt_d9
      have h := rp 0.12 (-0.13545) (by norm_num) h1.le (by norm_num) (by rw [e]; linarith [a1.2])
      refine le_trans ?_ h
      have e1 : exp (-0.13545) = (exp 0.13545)⁻¹ := exp_neg _
      have e2 := Real.exp_bound' (x := 0.13545) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e2
      norm_num at e2
      rw [e1, le_inv_comm₀ (by norm_num) (exp_pos _)]
      norm_num at e2 ⊢
      linarith
    have yy : y ≤ 1.244 := by
      have h := yb 0.8731 0.0672 pr q67 (by norm_num)
      refine h.trans ?_
      norm_num
    refine ⟨fin (by linarith), ?_⟩
    have Mb22 : Mb ≤ 1.022 := by
      have h := Mbb 0.30 0.0672 1.43 h2 q67 (by norm_num) (by norm_num) (by norm_num)
      exact h.trans (Mpow 1.43 1.022 (by norm_num) (rootle _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num))
    have Z2 : s06_Z n b P = 1.028 * P := by rw [s06_Z, if_neg (not_le.2 h1), if_pos h2]
    rw [Z2]
    have Jb : P * Mb * (1 + y * q) ≤ P * (1.022 + 2.04 * F) := by
      have k1 : y * q ≤ 1.244 * (1.6 * F) := mul_le_mul yy q6 q0.le (by norm_num)
      have k2 : Mb * (1 + y * q) ≤ 1.022 * (1 + 1.244 * (1.6 * F)) :=
        mul_le_mul Mb22 (by linarith) (by linarith [mul_nonneg y0.le q0.le]) (by norm_num)
      have e : P * Mb * (1 + y * q) = P * (Mb * (1 + y * q)) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (k2.trans ?_) P0.le
      linarith
    -- the positive part
    have Zn : 0.528 * P ≤ 1.028 * P - n := by linarith
    have gl : (1 - u) - 1.43 * F ≤ -(0.186 * F) := by
      have := mul_le_mul_of_nonneg_right yy F0.le
      linarith
    have t1 : (1.028 * P - n) * ((1 - u) - 1.43 * F) ≤ -(0.528 * P * (0.186 * F)) := by
      have h3 := mul_le_mul_of_nonneg_left gl (le_trans (by linarith) Zn : 0 ≤ 1.028 * P - n)
      have h4 := mul_le_mul_of_nonneg_right Zn (show 0 ≤ 0.186 * F by linarith)
      linarith
    have t2 : (b - 1.43 * F) * (P * Mb * (1 + y * q) - 1.028 * P) ≤ P * ((b - 1.43 * F) * (2.04 * F - 0.006)) := by
      have h3 := mul_le_mul_of_nonneg_left (show P * Mb * (1 + y * q) - 1.028 * P ≤ P * (2.04 * F - 0.006) by linarith) bF.le
      linarith
    have t3 : (b - 1.43 * F) * (2.04 * F - 0.006) ≤ 0.07 * F := by
      rcases le_or_gt (2.04 * F - 0.006) 0 with k | k
      · have := mul_nonpos_of_nonneg_of_nonpos bF.le k
        linarith
      · have h3 := mul_le_mul_of_nonneg_right (show b - 1.43 * F ≤ 0.06 - 1.43 * F by linarith) k.le
        nlinarith only [h3, sq_nonneg (F - 0.0105)]
    have t4 := mul_le_mul_of_nonneg_left t3 P0.le
    have := mul_nonneg P0.le F0.le
    linarith
  · -- last row
    set cM : ℝ := 0.2325 + 2.75 * b with hcM
    have cM0 : 0 < cM := by rw [hcM]; linarith
    have cw : cM ≤ 1 - w := by rw [hcM]; linarith
    have qc := qF cM cM0 cw
    have q107 : q ≤ 0.107 := by
      refine qc.trans ?_
      rw [div_le_iff₀ cM0, hcM]
      have h := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.43)).1 hF
      linarith
    have pr : 0.926 ≤ P ^ r := by
      have e : log (0.30:ℝ) = -(log 2 + log (5/3)) := by
        have e' : (0.30:ℝ) = (2 * (5/3 : ℝ))⁻¹ := by norm_num
        rw [e', log_inv, log_mul (by norm_num) (by norm_num)]
      have a1 := s06_lg (y := 5/3) (by norm_num)
      norm_num only at a1
      have l2 := Real.log_two_lt_d9
      have h := rp 0.30 (-0.07687) (by norm_num) h2.le (by norm_num) (by rw [e]; linarith [a1.2])
      refine le_trans ?_ h
      have e1 : exp (-0.07687) = (exp 0.07687)⁻¹ := exp_neg _
      have e2 := Real.exp_bound' (x := 0.07687) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e2
      norm_num at e2
      rw [e1, le_inv_comm₀ (by norm_num) (exp_pos _)]
      norm_num at e2 ⊢
      linarith
    have yy : y ≤ 1.225 := by
      have h := yb 0.926 0.107 pr q107 (by norm_num)
      refine h.trans ?_
      norm_num
    refine ⟨fin (by linarith), ?_⟩
    have Mb3 : Mb ≤ 1 + 0.65 * b := by
      have h := Mbb 0.614 0.107 1.87 (by linarith) q107 (by norm_num) (by norm_num) (by norm_num)
      refine h.trans ?_
      have l : log (1.87:ℝ) ≤ 0.627 := by
        have e : log (1.87:ℝ) = log 2 - log (200/187) := by
          rw [← log_div (by norm_num) (by norm_num)]; norm_num
        have a1 := s06_lg (y := 200/187) (by norm_num)
        norm_num only at a1
        have l2 := Real.log_two_lt_d9
        rw [e]; linarith [a1.1]
      rw [rpow_def_of_pos (by norm_num)]
      have h1' : exp (log 1.87 * b) ≤ exp (0.627 * b) := exp_le_exp.2 (mul_le_mul_of_nonneg_right l hb.le)
      refine h1'.trans ?_
      have x0 : 0 ≤ 0.627 * b := by linarith
      have e2 := Real.exp_bound' x0 (show 0.627 * b ≤ 1 by linarith) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e2
      norm_num at e2 ⊢
      refine le_trans e2 ?_
      nlinarith only [hb, b1]
    have Z3 : s06_Z n b P = (1 + 0.70 * b) * P := by
      rw [s06_Z, if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
    rw [Z3]
    exact s06_end hb b1 n1 P0 F0 y0.le q0.le yy qc Mb3 J gy bF h2

/-- the arrival inequality `-b log q + j q ≤ H(M) + b [1 + log(L/b)]` -/
lemma s06_arrive {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t₁ : ℝ) (hP : Pp a b (dens φ) t₁ = 0.80 * (1 - a))
    (hg : 1 - sl a (dens φ) t₁ ≤ b) :
    Qp a b (dens φ) t₁ < 0.063 ∧
    -b * log (Qp a b (dens φ) t₁) + 0.936 * Qp a b (dens φ) t₁
      ≤ s06_S (1 - a) b (0.614 - 2.20 * b) + b * (1 + log (1.43 / b)) := by
  have H := adm hb hab hs p t₁
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have sm := s06_small hb hab hs p ha ha' t₁ hP.le
  set q := Qp a b (dens φ) t₁ with hq
  set u := sl a (dens φ) t₁ with hu
  set w := sl b (dens φ) t₁ with hw
  set n : ℝ := 1 - a with hn
  set M : ℝ := 0.614 - 2.20 * b with hM
  have M0 : 0.482 ≤ M := by rw [hM]; linarith
  have q0 : 0 < q := H.Q0
  have q4 := (s06_Kc hb hab hs p ha ha' t₁).2
  rw [← hq] at q4
  have den : 0 < 1.004 - q := by linarith
  have q063 : q < 0.063 := by
    have h : a * q / (1.004 - q) < b := lt_of_lt_of_le sm.2.2.2.1 hg
    rw [div_lt_iff₀ den] at h
    have h1 : q * (a + b) < 1.004 * b := by linarith
    have h2 : b * (1.004) < 0.063 * (a + b) := by linarith
    exact lt_of_mul_lt_mul_right (by linarith : q * (a + b) < 0.063 * (a + b)) (by linarith)
  refine ⟨q063, ?_⟩
  have H0 : 0 ≤ s06_S n b M := by
    rw [s06_S_M n0 n1 (by linarith)]
    have nn : 0 < n := by linarith
    have Mu : M ≤ 0.614 := by rw [hM]; linarith
    have l : log (1.08 * M / n) ≤ log (2 ^ 4) := by
      refine log_le_log (div_pos (by linarith) nn) ?_
      rw [div_le_iff₀ nn]; norm_num; linarith
    rw [log_pow] at l
    have l2 := Real.log_two_lt_d9
    have l' : log (1.08 * M / n) ≤ 2.773 := by norm_num at l ⊢; linarith
    have l0 : 0 ≤ log (1.08 * M / n) := log_nonneg (by rw [le_div_iff₀ nn]; linarith)
    have h1 := mul_le_mul n1 l' l0 (by norm_num)
    have h2 : 1 * (M - 0.30) ≤ (1 + 0.70 * b) * (M - 0.30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have wn := sm.1
  have l94 : 0.94 ≤ 1 - w := by linarith
  have lb0 : 0 ≤ log (1.43 / b) := log_nonneg (by rw [le_div_iff₀ hb]; linarith)
  rcases lt_or_ge (q * (1 - w)) (b / 1.43) with hF | hF
  · have peak := fun t => (s06_peak hb hab hs p ha ha' t).le
    have main := ps_transfer hb hab hs p (S := s06_S n b) (Z := s06_Z n b) (p0 := 0.80 * n) (M := M) (L := 1.43)
      (t1 := t₁) (by linarith) (by norm_num)
      ((s06_S_cont n0 n1).mono fun x hx => lt_of_lt_of_le (by linarith : (0:ℝ) < 0.80 * n) hx.1)
      (fun x hx => s06_S_deriv n0 n1 hx.1) (fun x hx => by
        rw [← hn]
        have x0 : 0.80 * n ≤ x := hx.1
        unfold s06_Z
        split_ifs with h1 h2
        · exact le_max_left _ _
        · linarith
        · have := mul_nonneg hb.le (show 0 ≤ x by linarith)
          linarith)
      peak hP
      (fun t h1 h2 => (s06_sign hb hab hs p ha ha' t h1 h2).1)
      (fun t h1 h2 _ => (s06_sign hb hab hs p ha ha' t h1 h2).2)
      hF
    have z : s06_S n b (0.80 * n) = 0 := by
      have : 0.80 * n ≤ n / 1.08 := by rw [le_div_iff₀ (by norm_num)]; linarith
      rw [s06_S, if_pos this]
    rw [z, ← hq, ← hw] at main
    have F0 : 0 < q * (1 - w) := mul_pos q0 (by linarith)
    have l1 : log (q * (1 - w)) ≤ log q :=
      log_le_log F0 (mul_le_of_le_one_right q0.le (by linarith [H.w0]))
    have l2 := mul_le_mul_of_nonneg_left l1 hb.le
    have l3 : 0.936 * q ≤ 1.43 * (q * (1 - w)) := by
      have := mul_le_mul_of_nonneg_left l94 q0.le
      linarith
    linarith
  · have Fq : q * (1 - w) ≤ q := mul_le_of_le_one_right q0.le (by linarith [H.w0])
    have c0 : 0 < b / 1.43 := div_pos hb (by norm_num)
    have cq : b / 1.43 ≤ q := hF.trans Fq
    -- `-b log q + j q` decreases from `b/L` to `q₀`
    have q0b : q < b * 1.004 / (a + b) := by
      have h : a * q / (1.004 - q) < b := lt_of_lt_of_le sm.2.2.2.1 hg
      rw [div_lt_iff₀ den] at h
      rw [lt_div_iff₀ (by linarith)]; linarith
    have qb : 0.936 * q ≤ b := by
      have h : b * 1.004 / (a + b) ≤ b / 0.936 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have := mul_le_mul_of_nonneg_left (show 1.004 * 0.936 ≤ a + b by linarith) hb.le
        linarith
      have := (q0b.trans_le h)
      rw [lt_div_iff₀ (by norm_num)] at this
      linarith
    have dec : -b * log q + 0.936 * q ≤ -b * log (b / 1.43) + 0.936 * (b / 1.43) := by
      have l := log_le_sub_one_of_pos (div_pos c0 q0)
      rw [log_div c0.ne' q0.ne'] at l
      have h1 := mul_le_mul_of_nonneg_left l hb.le
      have e : b * (b / 1.43 / q - 1) = (b / q) * (b / 1.43 - q) := by field_simp
      have h2 : (b / q) * (b / 1.43 - q) ≤ 0.936 * (b / 1.43 - q) := by
        refine mul_le_mul_of_nonpos_right ?_ (by linarith)
        rw [le_div_iff₀ q0]; exact qb
      linarith
    have e : -b * log (b / 1.43) = b * log (1.43 / b) := by
      rw [show 1.43 / b = (b / 1.43)⁻¹ by rw [inv_div], log_inv]; ring
    have : 0.936 * (b / 1.43) ≤ b := by linarith
    have := mul_nonneg hb.le lb0
    linarith
end
end Smol1
