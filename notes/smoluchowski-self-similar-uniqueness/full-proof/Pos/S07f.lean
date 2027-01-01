import Pos.S07e
import Pos.Pass8
import Pos.Pass13

/-! UPPER-EDGE-93-ENTRY, section 2: the transfer (PAPER.md 7307-7332). -/
namespace Smol1
open Real Set MeasureTheory Filter Topology

noncomputable section

/-- a level with positive derivative at its points is not crossed downwards -/
lemma s07_stay {f : ℝ → ℝ} (cf : Continuous f) {x y c : ℝ} (h0 : c ≤ f x)
    (d : ∀ s ∈ Ico x y, f s = c → ∃ d, 0 < d ∧ HasDerivAt f d s) : ∀ s ∈ Icc x y, c ≤ f s := by
  intro r hr
  by_contra hcon
  push Not at hcon
  set S := {s | s ∈ Icc x r ∧ c ≤ f s} with hS
  have ne : S.Nonempty := ⟨x, ⟨le_rfl, hr.1⟩, h0⟩
  have bd : BddAbove S := ⟨r, fun s hs => hs.1.2⟩
  have cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const cf)
  have mem := cl.csSup_mem ne bd
  set s0 := sSup S with hs0
  have s0r : s0 < r := lt_of_le_of_ne mem.1.2 fun e => by
    have := mem.2; rw [e] at this; linarith
  have above : ∀ s ∈ Ioc s0 r, f s < c := by
    intro s hs
    by_contra hc
    push Not at hc
    have : s ≤ s0 := le_csSup bd ⟨⟨mem.1.1.trans hs.1.le, hs.2⟩, hc⟩
    linarith [hs.1]
  have fe : f s0 = c := by
    refine le_antisymm ?_ mem.2
    have lim : Tendsto f (𝓝[>] s0) (𝓝 (f s0)) := (cf.tendsto s0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT s0r] with s hs using (above s hs).le
  obtain ⟨d1, d0, hd⟩ := d s0 ⟨mem.1.1, s0r.trans_le hr.2⟩ fe
  have sl := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono s0 (show Ioi s0 ⊆ {s0}ᶜ from fun s hs => ne_of_gt hs))
  have ev := sl.eventually (lt_mem_nhds d0)
  have : ∀ᶠ s in 𝓝[>] s0, False := by
    filter_upwards [ev, Ioc_mem_nhdsGT s0r] with s h1 h2
    have a := above s h2
    rw [slope_def_field] at h1
    have : (f s - f s0) / (s - s0) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith [h2.1])
    linarith
  obtain ⟨_, h⟩ := this.exists
  exact h

def s07_q0 (a b : ℝ) : ℝ := b * (2.2:ℝ) ^ (1 - a) / (a + b)

def s07_lB (a b : ℝ) : ℝ :=
  log (s07_Y a b) - log 1.28 - 0.003 - (s07_X a b + b * log (1.46 * (2.2:ℝ) ^ (1 - a))) / (1 - a)

lemma s07_C {a : ℝ} (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.07) : 1 ≤ (2.2:ℝ) ^ (1 - a) ∧ (2.2:ℝ) ^ (1 - a) ≤ 1.057 := by
  refine ⟨(ps_C (a := a) (by linarith) (by linarith)).1, ?_⟩
  have h22 : log 2.2 ≤ 0.7885 := by
    have e : (2.2:ℝ) = (1 - (-0.1)) * 2 := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num)]
    have := (s07_log (x := -0.1) (by norm_num [abs_of_nonpos]) 5).2
    have := log_two_lt_d9
    norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
  have l0 : 0 ≤ log 2.2 := log_nonneg (by norm_num)
  rw [rpow_def_of_pos (by norm_num)]
  have le : log 2.2 * (1 - a) ≤ 0.0552 := by
    have := mul_le_mul h22 n1 (by linarith) (by norm_num)
    linarith
  refine (exp_le_exp.2 le).trans ?_
  have := exp_bound' (x := 0.0552) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith

lemma s07_H0 {a b : ℝ} (b0 : 0 < b) (bn : b < 1 - a) (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.07) :
    0 ≤ s07_Hn a b ∧ 0 < s07_Y a b := by
  have b7 : b < 0.07 := by linarith
  have M0 : 0.487 ≤ s07_M a b := by rw [s07_M]; linarith
  have M1 : s07_M a b ≤ 0.63 := by rw [s07_M]; linarith
  have Y0 : 0 < s07_Y a b := by unfold s07_Y; exact mul_pos (by linarith) (by linarith)
  have Y1 : s07_Y a b ≤ 0.7 := by
    have := mul_le_mul (show 1 + 1.43 * b ≤ 1.1001 by linarith) M1 (by linarith) (by norm_num)
    unfold s07_Y; linarith
  have X0 : 0.487 ≤ s07_X a b := by
    have := mul_le_mul (show (1:ℝ) ≤ 1 + 0.72 * b by linarith) M0 (by norm_num) (by linarith)
    unfold s07_X; linarith
  refine ⟨?_, Y0⟩
  have n' : 0 < 1 - a := by linarith
  have l : log (s07_Y a b / (1 - a)) ≤ 2.5 := by
    rw [log_le_iff_le_exp (div_pos Y0 n'), div_le_iff₀ n']
    have e : (12:ℝ) ≤ exp 2.5 := by
      have e : exp 2.5 = exp 1 * exp 1 * exp 0.5 := by rw [← exp_add, ← exp_add]; norm_num
      have h1 := exp_one_gt_d9
      have h2 := quadratic_le_exp_of_nonneg (x := 0.5) (by norm_num)
      have := mul_le_mul (mul_le_mul h1.le h1.le (by norm_num) (exp_pos _).le) h2 (by norm_num)
        (mul_nonneg (exp_pos _).le (exp_pos _).le)
      rw [e]; norm_num at this ⊢; linarith
    have := mul_le_mul e n0 (by norm_num) (exp_pos _).le
    linarith
  have := mul_le_mul_of_nonneg_left l n'.le
  unfold s07_Hn
  linarith

/-- `-b log F + F/C` decreases up to `F = bC` -/
lemma s07_E {b C x y : ℝ} (b0 : 0 < b) (C0 : 0 < C) (x0 : 0 < x) (xy : x ≤ y) (yC : y ≤ b * C) :
    -(b * log y) + y / C ≤ -(b * log x) + x / C := by
  have y0 : 0 < y := x0.trans_le xy
  have h := one_sub_inv_le_log_of_pos (div_pos y0 x0)
  rw [log_div y0.ne' x0.ne', inv_div] at h
  have e : 1 - x / y = (y - x) / y := by field_simp
  have h2 : (y - x) / (b * C) ≤ (y - x) / y := div_le_div_of_nonneg_left (by linarith) y0 yC
  have := mul_le_mul_of_nonneg_left (h2.trans (e ▸ h)) b0.le
  have e2 : b * ((y - x) / (b * C)) = y / C - x / C := by
    have := b0.ne'; have := C0.ne'; field_simp
  linarith

set_option maxHeartbeats 400000 in
/-- the moment inequality on the side `R > .115` -/
lemma s07_pb {n b C q P u w : ℝ} (n1 : n ≤ 0.07) (n' : 0 < n) (bn : b < n) (b7 : b < 0.07) (C0 : 0 < C) (C2 : C ≤ 1.057)
    (q0 : 0 < q) (qnC : q ≤ n * C) (P0 : 0 < P) (wu : w ≤ u) (u1 : u < 1)
    (c : 0.115 < (1 - u) / (1 - w))
    (mom : (1 - u) / (2 - u - w) ≤ q * ((1 - (1 - u) / (2 - u - w)) / P) ^ (n / (1 - b))) :
    P ≤ 0.01091 * (q / (n * C)) ^ 4 * ((((1 - u) / (1 - w)) / 0.115) ^ 6)⁻¹ := by
  have l0 : 0 < 1 - w := by linarith
  set g := 1 - u with hg
  have g0 : 0 < g := sub_pos.2 u1
  set R := g / (1 - w) with hR
  have R0 : 0 < R := div_pos g0 l0
  have R1 : R ≤ 1 := by
    rw [hR, div_le_one l0]; linarith
  set y := q / (n * C) with hy
  have nC : 0 < n * C := mul_pos (by linarith) C0
  have y0 : 0 < y := div_pos q0 nC
  have y1 : y ≤ 1 := by rw [hy, div_le_one nC]; exact qnC
  have qy : q = n * C * y := by rw [hy, mul_div_cancel₀ _ nC.ne']
  set hh := R / 0.115 with hhh
  have h1 : 1 < hh := by rw [hhh, one_lt_div (by norm_num)]; exact c
  have Rh : R = 0.115 * hh := by rw [hhh]; ring
  have h8 : hh ≤ 8.7 := by rw [hhh, div_le_iff₀ (by norm_num)]; linarith
  set i : ℝ := 0.115 / 1.115 with hi
  set I := g / (2 - u - w) with hI
  have gl : 2 - u - w = g + (1 - w) := by rw [hg]; ring
  have gl0 : 0 < 2 - u - w := by rw [gl]; linarith
  have IR : I = R / (1 + R) := by
    rw [hI, gl, hR]
    have := l0.ne'
    have : (1 - w) + g ≠ 0 := by linarith
    field_simp
    ring
  have I0 : 0 < I := div_pos g0 gl0
  have i0 : 0 < i := by rw [hi]; norm_num
  -- `I >= i sqrt h`
  set sh := √hh with hsh
  have sh2 : sh ^ 2 = hh := sq_sqrt (by linarith)
  have sh1 : 1 ≤ sh := by rw [hsh, one_le_sqrt]; linarith
  have Ii : i * sh ≤ I := by
    rw [IR, le_div_iff₀ (by linarith), hi, Rh, ← sh2]
    have s3 : sh ≤ 2.96 := by
      rw [hsh, sqrt_le_left (by norm_num)]; linarith
    have := mul_nonneg (mul_nonneg (show 0 ≤ sh by linarith) (show 0 ≤ sh - 1 by linarith))
      (show 0 ≤ 1 - 0.115 * sh by linarith)
    linarith
  have Iu : i ≤ I := le_trans (le_mul_of_one_le_right i0.le sh1) Ii
  have I1 : 1 - I ≤ 1 - i := by linarith
  have mb : 0 < 1 - b := by linarith
  set r := n / (1 - b) with hr
  have r0 : 0 < r := div_pos (by linarith) mb
  have Il : I < 1 := by rw [IR, div_lt_one (by linarith)]; linarith
  have Pr : P ≤ (q / I) ^ (r⁻¹) * (1 - I) := by
    have x0 : 0 < (1 - I) / P := div_pos (by linarith) P0
    have h2 : I / q ≤ ((1 - I) / P) ^ r := by rw [div_le_iff₀ q0]; linarith
    have h3 := rpow_le_rpow (div_nonneg I0.le q0.le) h2 (inv_nonneg.2 r0.le)
    rw [← rpow_mul x0.le, mul_inv_cancel₀ r0.ne', rpow_one] at h3
    have e : (q / I) ^ r⁻¹ = ((I / q) ^ r⁻¹)⁻¹ := by
      rw [← inv_rpow (div_nonneg I0.le q0.le), inv_div I q]
    rw [e, inv_mul_eq_div, le_div_iff₀ (rpow_pos_of_pos (div_pos I0 q0) _)]
    rw [le_div_iff₀ P0] at h3
    linarith
  have rinv : 93 / 7 ≤ r⁻¹ := by
    rw [hr, inv_div, le_div_iff₀ (show 0 < n by linarith)]
    linarith
  have qI : q / I = (n * C / i) * y * (i / I) := by
    have e : n * C / i * y * (i / I) = n * C * y / I * (i / i) := by ring
    rw [qy, e, div_self i0.ne', mul_one]
  have a1 : n * C / i ≤ 0.7175 := by
    rw [div_le_iff₀ i0, hi]
    exact (mul_le_mul n1 C2 C0.le (by norm_num)).trans (by norm_num)
  have a0 : 0 < n * C / i := div_pos nC i0
  have iI : i / I ≤ sh⁻¹ := by
    rw [div_le_iff₀ I0, inv_mul_eq_div, le_div_iff₀ (by linarith)]; exact Ii
  have iI0 : 0 < i / I := div_pos i0 I0
  have p1 : (n * C / i) ^ r⁻¹ ≤ 0.01216 := by
    refine (rpow_le_rpow a0.le a1 (inv_nonneg.2 r0.le)).trans ?_
    refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) rinv).trans ?_
    have e : ((0.7175:ℝ) ^ (93 / 7 : ℝ)) ^ (7:ℝ) = 0.7175 ^ (93:ℕ) := by
      rw [← rpow_mul (by norm_num), ← rpow_natCast]; norm_num
    have := (rpow_le_rpow_iff (x := (0.7175:ℝ) ^ (93 / 7 : ℝ)) (y := 0.01216) (z := 7)
      (rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num)).1
    refine this ?_
    rw [e, show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  have p2 : y ^ r⁻¹ ≤ y ^ 13 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge y0 y1 (le_trans (by norm_num) rinv)
  have p3 : (i / I) ^ r⁻¹ ≤ (sh⁻¹) ^ 13 := by
    refine (rpow_le_rpow iI0.le iI (inv_nonneg.2 r0.le)).trans ?_
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge (inv_pos.2 (by linarith)) (inv_le_one_of_one_le₀ sh1)
      (le_trans (by norm_num) rinv)
  have Pb : P ≤ 0.01091 * y ^ 13 * (sh⁻¹) ^ 13 := by
    refine Pr.trans ?_
    rw [qI, mul_rpow (mul_nonneg a0.le y0.le) iI0.le, mul_rpow a0.le y0.le]
    have pr := mul_le_mul (mul_le_mul p1 p2 (rpow_nonneg y0.le _) (by norm_num)) p3 (rpow_nonneg iI0.le _)
      (mul_nonneg (by norm_num) (pow_nonneg y0.le _))
    have I2 : 1 - I ≤ 0.8969 := I1.trans (by rw [hi]; norm_num)
    have := mul_le_mul pr I2 (by linarith)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg y0.le _)) (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    refine this.trans ?_
    have : 0 ≤ y ^ 13 * (sh⁻¹) ^ 13 := mul_nonneg (pow_nonneg y0.le _) (pow_nonneg (inv_nonneg.2 (by linarith)) _)
    linarith
  -- `h^{-6.5} <= h^{-6}`
  have s13 : (sh⁻¹) ^ 13 ≤ (hh ^ 6)⁻¹ := by
    rw [inv_pow]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    rw [← sh2, ← pow_mul]
    exact pow_le_pow_right₀ sh1 (by norm_num)
  have y13 : y ^ 13 ≤ y ^ 4 := pow_le_pow_of_le_one y0.le y1 (by norm_num)
  have h6 : 0 < hh ^ 6 := pow_pos (by linarith) _
  have Pc : P ≤ 0.01091 * y ^ 4 * (hh ^ 6)⁻¹ := by
    refine Pb.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left y13 (by norm_num)) s13
      (pow_nonneg (inv_nonneg.2 (by linarith)) _) (mul_nonneg (by norm_num) (pow_nonneg y0.le _))
  exact Pc

set_option maxHeartbeats 400000 in
/-- the point data with `P <= p = n/1.23` and `q <= q0` -/
lemma s07_low {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1 - a) / 1.23) (hq : Qp a b (dens φ) t ≤ s07_q0 a b) :
    let n := 1 - a; let C := (2.2:ℝ) ^ (1 - a); let Z := ps_Z a b (dens φ) t
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t); let T := ps_Tq a (Qp a b (dens φ) t)
    let J := Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
    J < n ∧ (1.28 * Z ≤ n → F ≤ b * C → -(n - 1.28 * Z) * F * T / C + (b - F / C) * (J - 1.28 * Z) ≤ 0) := by
  intro n C Z F T J
  have n0 : 0.06 ≤ n := by show 0.06 ≤ 1 - a; linarith
  have n1 : n ≤ 0.07 := by show 1 - a ≤ 0.07; linarith
  have bn : b < n := by show b < 1 - a; linarith
  have b7 : b < 0.07 := by linarith
  have A := adm hb hab hs p t
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  set P := Pp a b (dens φ) t with hPd
  set q := Qp a b (dens φ) t with hqd
  set m := Mt (dens φ) b t with hm
  have P0 : 0 < P := A.P0
  have q0 : 0 < q := A.Q0
  have w0 : 0 < w := A.w0
  have wu : w ≤ u := A.wu
  have u1 : u < 1 := A.u1
  have C1 := (s07_C (a := a) n0 n1).1
  have C2 := (s07_C (a := a) n0 n1).2
  change 1 ≤ C at C1
  change C ≤ 1.057 at C2
  have C0 : 0 < C := by linarith
  have qnC : q ≤ n * C := by
    refine hq.trans ?_
    unfold s07_q0
    change b * C / (a + b) ≤ n * C
    have ab : 0 < a + b := by linarith
    rw [div_le_iff₀ ab]
    have : b ≤ n * (a + b) := by
      have e : n * (a + b) - b = (1 - a - b) * a := by show (1 - a) * (a + b) - b = _; ring
      have := mul_nonneg (show 0 ≤ 1 - a - b by linarith) (show 0 ≤ a by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right this C0.le
    linarith
  have qs : q ≤ 0.074 := by
    have := mul_le_mul n1 C2 C0.le (by norm_num)
    linarith
  have Pu : P ≤ 0.057 := by
    refine hP.trans ?_
    rw [div_le_iff₀ (by norm_num)]; change n ≤ _; linarith
  have Pn : 1.23 * P ≤ n := by
    rw [le_div_iff₀ (by norm_num)] at hP; change P * 1.23 ≤ n at hP; linarith
  have W : w ≤ 1.29 * P := s07_w129 hb hab hs h h' p t
  have ws : w ≤ 0.074 := by linarith
  have l0 : 0 < 1 - w := by linarith
  have mk : m ≤ 1.011 := by
    have b4 := (s07_4b hb.le b7.le).2
    have key : (1 + 4 ^ b * P) / (1 - q) ≤ 1.148 := by
      rw [div_le_iff₀ (show 0 < 1 - q by linarith)]
      have := mul_le_mul b4 Pu P0.le (by norm_num)
      linarith
    have := s07_Mbk hb hab hs p t b7.le (show q < 1 by linarith) key (by norm_num) (l := 0.1381) (k := 0.14)
      (by norm_num) (by norm_num) (by
        have e : (1.148:ℝ) = 1 - (-0.148) := by norm_num
        rw [e]
        have := (s07_log (x := -0.148) (by norm_num [abs_of_nonpos]) 5).2
        norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith) (by norm_num)
    change m ≤ 1 + 0.14 * b at this
    linarith
  have m0 : 0 ≤ m := (ps_Mj_pos hb hab hs p t (by linarith) (by linarith)).le
  -- `T`, `D`
  have Cq : 0 < C - q := by linarith
  have eT : T = q / (C - q) := rfl
  have T0 : 0 < T := div_pos q0 Cq
  have T1 : T ≤ 0.0753 := by
    rw [eT, div_le_iff₀ Cq]
    have := mul_le_mul_of_nonneg_right n1 C0.le
    linarith
  have Tq : q / C ≤ T := div_le_div_of_nonneg_left q0.le Cq (by show C - q ≤ C; linarith)
  set D := (1.35 + 0.60 * T) * T with hD
  have eZ : Z = P * (u - D * w) := rfl
  have D0 : 0 < D := mul_pos (by linarith) T0
  have D1 : D ≤ 0.106 := by
    have := mul_le_mul (show 1.35 + 0.60 * T ≤ 1.39518 by linarith) T1 T0.le (by norm_num)
    rw [hD]; linarith
  set g := 1 - u with hg
  have g0 : 0 < g := sub_pos.2 u1
  set R := g / (1 - w) with hR
  have R0 : 0 < R := div_pos g0 l0
  have gR : g = R * (1 - w) := by rw [hR, div_mul_cancel₀ _ l0.ne']
  have R1 : R ≤ 1 := by
    rw [hR, div_le_one l0]; linarith
  have eJ : J = P * m * (1 + R) := rfl
  have uDw : 0 < u - D * w := by
    have := mul_le_mul_of_nonneg_right (show D ≤ 0.106 from D1) w0.le
    linarith
  have Z0 : 0 ≤ Z := by rw [eZ]; exact mul_nonneg P0.le uDw.le
  have ZP : Z ≤ P := by
    rw [eZ]
    refine mul_le_of_le_one_right P0.le ?_
    have := mul_nonneg D0.le w0.le
    linarith
  rcases le_or_gt R 0.115 with c | c
  · have Jb : J ≤ 1.1273 * P := by
      rw [eJ, mul_comm 1.1273, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ P0.le
      exact (mul_le_mul mk (show 1 + R ≤ 1.115 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
    have Zl : 0.885 * P ≤ Z := by
      rw [eZ, mul_comm 0.885]
      refine mul_le_mul_of_nonneg_left ?_ P0.le
      have a1 := mul_le_mul_of_nonneg_right c l0.le
      have a2 := mul_le_mul_of_nonneg_right D1 w0.le
      have ue : u = 1 - R * (1 - w) := by rw [← gR, hg]; ring
      linarith
    have JZ : J ≤ 1.28 * Z := by linarith
    refine ⟨by linarith, fun Zn Fb => ?_⟩
    have F0 : 0 < F := mul_pos q0 l0
    have a1 : -(n - 1.28 * Z) * F * T / C ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ C0.le
      rw [neg_mul, neg_mul, neg_nonpos]
      exact mul_nonneg (mul_nonneg (by linarith) F0.le) T0.le
    have a2 : 0 ≤ b - F / C := by rw [sub_nonneg, div_le_iff₀ C0]; exact Fb
    have := mul_nonpos_of_nonneg_of_nonpos a2 (show J - 1.28 * Z ≤ 0 by linarith)
    linarith
  · -- the moment inequality
    set y := q / (n * C) with hy
    have nC : 0 < n * C := mul_pos (by linarith) C0
    have y0 : 0 < y := div_pos q0 nC
    have y1 : y ≤ 1 := by rw [hy, div_le_one nC]; exact qnC
    have qy : q = n * C * y := by rw [hy, mul_div_cancel₀ _ nC.ne']
    set hh := R / 0.115 with hhh
    have h1 : 1 < hh := by rw [hhh, one_lt_div (by norm_num)]; exact c
    have Rh : R = 0.115 * hh := by rw [hhh]; ring
    have gl0 : 0 < 2 - u - w := by linarith
    have mom : (1 - u) / (2 - u - w) ≤ q * ((1 - (1 - u) / (2 - u - w)) / P) ^ (n / (1 - b)) := by
      have := A.I2
      have e : (1 - w) / (2 - u - w) = 1 - (1 - u) / (2 - u - w) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq gl0.ne']; ring
      rw [e] at this
      exact this
    have Pc : P ≤ 0.01091 * y ^ 4 * (hh ^ 6)⁻¹ :=
      s07_pb n1 (by linarith) bn b7 C0 C2 q0 qnC P0 wu u1 c mom
    have h6 : 0 < hh ^ 6 := pow_pos (by linarith) _
    have h66 : hh ≤ hh ^ 6 := le_self_pow₀ h1.le (by norm_num)
    have y4 : y ^ 4 ≤ 1 := pow_le_one₀ y0.le y1
    have bern : 14.9 * (hh - 1) ≤ hh ^ 6 := by
      have b1 := one_add_mul_le_pow (a := 5 * hh / 6 - 1) (by linarith) 6
      have e : (1 + (5 * hh / 6 - 1)) ^ 6 = (5 / 6) ^ 6 * hh ^ 6 := by rw [← mul_pow]; congr 1; ring
      rw [e] at b1
      push_cast at b1
      norm_num at b1
      linarith
    have key : P * (hh - 1) ≤ 0.000733 * y ^ 4 := by
      have := mul_le_mul_of_nonneg_right Pc (show 0 ≤ hh - 1 by linarith)
      refine this.trans ?_
      have e : (hh ^ 6)⁻¹ * (hh - 1) ≤ 10 / 149 := by
        rw [inv_mul_le_iff₀ h6]; linarith
      have := mul_le_mul_of_nonneg_left e (show 0 ≤ 0.01091 * y ^ 4 from mul_nonneg (by norm_num) (pow_nonneg y0.le _))
      have y40 := pow_nonneg y0.le 4
      linarith
    have key2 : P * hh ≤ 0.01091 := by
      have := mul_le_mul_of_nonneg_right Pc (show 0 ≤ hh by linarith)
      refine this.trans ?_
      have e : (hh ^ 6)⁻¹ * hh ≤ 1 := by rw [inv_mul_le_iff₀ h6, mul_one]; exact h66
      have := mul_le_mul_of_nonneg_left e (show 0 ≤ 0.01091 * y ^ 4 from mul_nonneg (by norm_num) (pow_nonneg y0.le _))
      linarith
    have PP : P ≤ 0.01091 := le_trans (le_mul_of_one_le_right P0.le h1.le) key2
    have Jb : J < n := by
      have PR : P * R ≤ 0.115 * 0.01091 := by
        rw [Rh]
        have e : P * (0.115 * hh) = 0.115 * (P * hh) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left key2 (by norm_num)
      have : J ≤ 1.011 * (P + P * R) := by
        rw [eJ]
        have := mul_le_mul_of_nonneg_left mk (mul_nonneg P0.le (show 0 ≤ 1 + R by linarith))
        linarith
      linarith
    refine ⟨Jb, fun Zn Fb => ?_⟩
    have DR : D ≤ R := D1.trans (by linarith)
    have Zl : P * (1 - R) ≤ Z := by
      rw [eZ]
      refine mul_le_mul_of_nonneg_left ?_ P0.le
      have ue : u = 1 - R * (1 - w) := by rw [← gR, hg]; ring
      have := mul_le_mul_of_nonneg_right DR w0.le
      linarith
    have JZ : J - 1.28 * Z ≤ 0.000195 * y ^ 4 := by
      have a1 : J ≤ 1.011 * (P * (1 + R)) := by
        rw [eJ]
        have := mul_le_mul_of_nonneg_left mk (mul_nonneg P0.le (show 0 ≤ 1 + R by linarith))
        linarith
      have a2 : 1.011 * (P * (1 + R)) - 1.28 * (P * (1 - R)) ≤ 2.291 * 0.115 * (P * (hh - 1)) := by
        have e : 2.291 * 0.115 * (P * (hh - 1)) - (1.011 * (P * (1 + R)) - 1.28 * (P * (1 - R)))
            = P * (0.269 - 2.291 * 0.115) := by rw [Rh]; ring
        have : 0 ≤ P * (0.269 - 2.291 * 0.115) := mul_nonneg P0.le (by norm_num)
        linarith
      have y40 := pow_nonneg y0.le 4
      linarith
    have F0 : 0 < F := mul_pos q0 l0
    have FT : 0.926 * n ^ 2 * y ^ 2 ≤ F * T / C := by
      have a1 : q * 0.926 ≤ F := mul_le_mul_of_nonneg_left (by linarith) q0.le
      have a2 : q * 0.926 * (q / C) ≤ F * T :=
        mul_le_mul a1 Tq (div_nonneg q0.le C0.le) F0.le
      have e : q * 0.926 * (q / C) / C = 0.926 * n ^ 2 * y ^ 2 := by
        have e2 : n * C * y * 0.926 * (n * C * y / C) / C = 0.926 * n ^ 2 * y ^ 2 * (C * C / (C * C)) := by ring
        rw [qy, e2, div_self (mul_pos C0 C0).ne', mul_one]
      rw [← e]
      exact div_le_div_of_nonneg_right a2 C0.le
    have nz : 0.75 * n - 0 ≤ n - 1.28 * Z := by
      have : Z ≤ 0.01091 := ZP.trans PP
      linarith
    have a2 : 0 ≤ b - F / C := by rw [sub_nonneg, div_le_iff₀ C0]; exact Fb
    have a3 : b - F / C ≤ n := by
      have := div_nonneg F0.le C0.le
      linarith
    have R1' : (b - F / C) * (J - 1.28 * Z) ≤ n * (0.000195 * y ^ 4) :=
      (mul_le_mul_of_nonneg_left JZ a2).trans
        (mul_le_mul_of_nonneg_right a3 (mul_nonneg (by norm_num) (pow_nonneg y0.le _)))
    have R2 : 0.75 * n * (0.926 * n ^ 2 * y ^ 2) ≤ (n - 1.28 * Z) * (F * T / C) :=
      mul_le_mul (by linarith) FT (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (by linarith)
    have R3 : n * (0.000195 * y ^ 4) ≤ 0.75 * n * (0.926 * n ^ 2 * y ^ 2) := by
      have a : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one y0.le y1 (by norm_num)
      have n2 : 0.0036 ≤ n ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) n0 2
        linarith
      have c1 : 0.000195 * y ^ 4 ≤ 0.75 * (0.926 * n ^ 2 * y ^ 2) := by
        have := mul_le_mul_of_nonneg_right n2 (sq_nonneg y)
        have := sq_nonneg y
        linarith
      have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ n by linarith)
      linarith
    have e : -(n - 1.28 * Z) * F * T / C = -((n - 1.28 * Z) * (F * T / C)) := by ring
    rw [e]
    linarith

lemma s07_cu {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    Continuous (sl a (dens φ)) :=
  continuous_iff_continuousAt.2 fun t => (ps_du hb hab hs p t).1.continuousAt

lemma s07_q12 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (p : Pr a b φ)
    (r : ℝ) : Qp a b (dens φ) r ≤ 1 / 2 := by
  have H := adm hb hab hs p r
  have h2 : Qp a b (dens φ) r ≤ 1 / min (4 ^ a) 2 := H.Q2
  have h4 : (2:ℝ) ≤ 4 ^ a := by
    have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    linarith
  rwa [min_eq_right h4] at h2

/-- above `q0` with `P <= p`: `g > b` and `q` increases -/
lemma s07_high {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (r : ℝ) (Pu : Pp a b (dens φ) r ≤ (1 - a) / 1.23) (qr : s07_q0 a b ≤ Qp a b (dens φ) r) :
    b < 1 - sl a (dens φ) r ∧ 0 < Qp a b (dens φ) r * (1 - a - sl b (dens φ) r) := by
  set n := 1 - a with hn
  set C := (2.2:ℝ) ^ (1 - a) with hC
  set q0 := s07_q0 a b with hq0
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have b7 : b < 0.07 := by linarith
  have n' : 0 < n := by linarith
  have C1 := (s07_C (a := a) n0 n1).1
  have C2 := (s07_C (a := a) n0 n1).2
  rw [← hC] at C1 C2
  have C0 : 0 < C := by linarith
  have ab : 0 < a + b := by linarith
  have bq0 : b ≤ q0 := by
    rw [hq0, s07_q0, ← hC, le_div_iff₀ ab]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  set P := Pp a b (dens φ) with hPd
  set q := Qp a b (dens φ) with hqd
  have q12 : ∀ r, q r ≤ 1 / 2 := fun r => s07_q12 hb hab hs h p r
  have qpos : ∀ r, 0 < q r := fun r => (adm hb hab hs p r).Q0
  have A := adm hb hab hs p r
  have M := ps_M1_le hb hab hs p r
  have Mb := ps_Mb_le hb hab hs p r
  simp only at M
  set u := sl a (dens φ) r with hu
  set w := sl b (dens φ) r with hw
  have w0 : 0 < w := A.w0
  have u1 : u < 1 := A.u1
  have Pr0 : 0 < P r := A.P0
  -- `w < n`
  have wn : w < n := by
    have wP : w ≤ P r * (u / q r) ^ (b / a) := A.wP
    have bq : b ≤ q r := bq0.trans qr
    have ub : u / q r ≤ b⁻¹ := by
      rw [div_le_iff₀ (qpos r), inv_mul_eq_div, le_div_iff₀ hb]
      have := mul_le_mul_of_nonneg_right u1.le hb.le
      linarith
    have ba : 0 ≤ b / a := div_nonneg hb.le (by linarith)
    have pw : (u / q r) ^ (b / a) ≤ (b⁻¹) ^ (b / a) :=
      rpow_le_rpow (div_nonneg (A.w0.le.trans A.wu) (qpos r).le) ub ba
    have lt : (b⁻¹) ^ (b / a) < 1.23 := by
      rw [rpow_def_of_pos (inv_pos.2 hb), log_inv]
      have L := s07_logs
      have t' := s07_tan (x := b) (c := 0.07) hb (by norm_num)
      have bl : b * -log b ≤ 0.18616 := by
        have := mul_nonneg (show 0 ≤ 0.07 - b by linarith) (show 0 ≤ -log 0.07 - 1 by linarith [L.2.1])
        linarith [L.1]
      have e : -log b * (b / a) ≤ 0.2002 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        linarith
      refine lt_of_le_of_lt (exp_le_exp.2 e) ?_
      have := exp_bound' (x := 0.2002) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    refine lt_of_le_of_lt wP ?_
    have hPn : P r ≤ n / 1.23 := Pu
    have := mul_lt_mul' hPn (lt_of_le_of_lt pw lt) (rpow_nonneg (div_nonneg (A.w0.le.trans A.wu) (qpos r).le) _)
      (div_pos n' (by norm_num))
    exact this.trans_eq (div_mul_cancel₀ _ (by norm_num))
  have w3 : 3 * w < 1 := by linarith
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := sub_pos.2 u1
  have M2 : Mt (dens φ) 1 r ≤ 1 + w := by
    have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
    have R1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one l0]; linarith [A.wu]
    have a1 : (P r * Mt (dens φ) b r + 2 * w - 1) * ((1 - u) / (1 - w)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) R0
    linarith
  have M1 : 0 < Mt (dens φ) 1 r := A.M0
  have Mn : Mt (dens φ) 1 r ^ n < C := by
    rw [hC]
    exact rpow_lt_rpow M1.le (by linarith) n'
  have I1 : q r * (2 - u - w) ≤ Mt (dens φ) 1 r ^ (1 - a) * (1 - u) := A.I1
  rw [← hn] at I1
  have I2 : q r * (2 - u - w) < C * (1 - u) := I1.trans_lt (mul_lt_mul_of_pos_right Mn g0)
  have gb : b < 1 - u := by
    by_contra c
    push Not at c
    have a1 : q r * (1 - w) < (1 - u) * (C - q r) := by linarith
    have a2 : (1 - u) * (C - q r) ≤ b * (C - q r) :=
      mul_le_mul_of_nonneg_right c (by have := q12 r; linarith)
    have a3 : q r * (a + b) ≤ q r * (1 - w + b) :=
      mul_le_mul_of_nonneg_left (by rw [hn] at wn; linarith) (qpos r).le
    have a4 : q r * (a + b) < b * C := by linarith
    rw [hq0, s07_q0, ← hC, div_le_iff₀ ab] at qr
    linarith
  exact ⟨gb, mul_pos (qpos r) (by linarith)⟩

lemma s07_cZ {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) : Continuous (ps_Z a b (dens φ)) := by
  have c1 : Continuous (Pp a b (dens φ)) := continuous_iff_continuousAt.2 fun x => (PQ_deriv hb hab hs p x).1.continuousAt
  have c2 : Continuous (sl a (dens φ)) := s07_cu hb hab hs p
  have c3 : Continuous (sl b (dens φ)) := continuous_iff_continuousAt.2 fun x =>
    (PQ_deriv hb hab hs p x).2.2.continuousAt
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x =>
    (PQ_deriv hb hab hs p x).2.1.continuousAt
  have cT : Continuous fun x => ps_Tq a (Qp a b (dens φ) x) := by
    unfold ps_Tq
    refine cq.div (continuous_const.sub cq) fun x => ?_
    have := s07_q12 hb hab hs h p x
    have := (s07_C (a := a) (by linarith) (by linarith)).1
    exact (show 0 < (2.2:ℝ) ^ (1 - a) - Qp a b (dens φ) x by linarith).ne'
  have e : ps_Z a b (dens φ) = fun x => Pp a b (dens φ) x * (sl a (dens φ) x
      - (1.35 + 0.60 * ps_Tq a (Qp a b (dens φ) x)) * ps_Tq a (Qp a b (dens φ) x) * sl b (dens φ) x) := rfl
  rw [e]
  exact c1.mul (c2.sub (((continuous_const.add (continuous_const.mul cT)).mul cT).mul c3))

/-- the compensated slope carries the bound (1) upward above `q0` -/
lemma s07_carry {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (τ t : ℝ) (τt : τ ≤ t) (Pr12 : ∀ x ∈ Icc τ t, Pp a b (dens φ) x ≤ 0.12)
    (qup : ∀ x ∈ Icc τ t, s07_q0 a b ≤ Qp a b (dens φ) x) (Zτ : 0 < ps_Z a b (dens φ) τ)
    (Bτ : (1 - a) * s07_lB a b - b * log (max (Qp a b (dens φ) τ) (s07_q0 a b) / s07_q0 a b)
        + log (((2.2:ℝ) ^ (1 - a) - s07_q0 a b) / ((2.2:ℝ) ^ (1 - a) - max (Qp a b (dens φ) τ) (s07_q0 a b)))
      ≤ (1 - a) * log (ps_Z a b (dens φ) τ)) :
    0 < ps_Z a b (dens φ) t ∧
    (1 - a) * s07_lB a b - b * log (max (Qp a b (dens φ) t) (s07_q0 a b) / s07_q0 a b)
        + log (((2.2:ℝ) ^ (1 - a) - s07_q0 a b) / ((2.2:ℝ) ^ (1 - a) - max (Qp a b (dens φ) t) (s07_q0 a b)))
      ≤ (1 - a) * log (ps_Z a b (dens φ) t) := by
  set n := 1 - a with hn
  set C := (2.2:ℝ) ^ (1 - a) with hC
  set q0 := s07_q0 a b with hq0
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have n' : 0 < n := by linarith
  have n06 : 0.06 ≤ 1 - a := by rw [← hn]; exact n0
  have n15 : 1 - a ≤ 0.15 := by rw [← hn]; linarith
  have C1 := (s07_C (a := a) n0 n1).1
  rw [← hC] at C1
  have C0 : 0 < C := by linarith
  have ab : 0 < a + b := by linarith
  have q00 : 0 < q0 := div_pos (mul_pos hb C0) ab
  set P := Pp a b (dens φ) with hPd
  set q := Qp a b (dens φ) with hqd
  set Z := ps_Z a b (dens φ) with hZd
  have q12 : ∀ r, q r ≤ 1 / 2 := fun r => s07_q12 hb hab hs h p r
  have qpos : ∀ r, 0 < q r := fun r => (adm hb hab hs p r).Q0
  have cZ : Continuous Z := s07_cZ hb hab hs h h' p
  have Zpos : ∀ x ∈ Icc τ t, 0 < Z x := by
    intro x hx
    by_contra c1
    push Not at c1
    obtain ⟨σ, hσ, e, below⟩ := ps_first (f := fun y => -Z y) cZ.neg hx.1 (M := 0) (by linarith) (by linarith)
    have mono : MonotoneOn (fun y => Z y * exp (b * y)) (Icc τ σ) := by
      have dd : ∀ y ∈ Icc τ σ, ∃ d, HasDerivAt (fun y => Z y * exp (b * y)) d y ∧ 0 ≤ d := by
        intro y hy
        have ym : y ∈ Icc τ t := ⟨hy.1, hy.2.trans (hσ.2.trans hx.2)⟩
        obtain ⟨dz, hz, le⟩ := ps_comp hb hab hs p y n06 n15 bn (Pr12 y ym)
        have he : HasDerivAt (fun y => exp (b * y)) (exp (b * y) * b) y := by
          simpa using ((hasDerivAt_id y).const_mul b).exp
        refine ⟨_, hz.mul he, ?_⟩
        have Zy : 0 ≤ Z y := by have := below y hy; linarith
        have A := adm hb hab hs p y
        have Ty : 0 ≤ ps_Tq a (q y) := by
          refine div_nonneg (qpos y).le ?_
          have := q12 y
          rw [← hC]; linarith
        have w0 : 0 ≤ sl b (dens φ) y := A.w0.le
        have l0 : 0 ≤ 1 - sl b (dens φ) y := (sub_pos.2 (lt_of_le_of_lt A.wu A.u1)).le
        have P0 : 0 ≤ P y := A.P0.le
        have a1 := mul_nonneg (mul_nonneg Ty l0) Zy
        have a2 := mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 0.06 by norm_num) Ty) P0) w0
        have : 0 ≤ dz + b * Z y := by
          change (-b + ps_Tq a (q y) * (1 - sl b (dens φ) y)) * Z y
            + 0.06 * ps_Tq a (q y) * P y * sl b (dens φ) y ≤ dz at le
          linarith
        have := mul_nonneg this (exp_pos (b * y)).le
        linarith
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (dd y hy).choose_spec.1.continuousAt.continuousWithinAt)
        (fun y hy => (dd y (interior_subset hy)).choose_spec.1.differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have D := (dd y (interior_subset hy)).choose_spec
      rw [D.1.deriv]; exact D.2
    have := mono ⟨le_rfl, hσ.1⟩ ⟨hσ.1, le_rfl⟩ hσ.1
    simp only at this
    have Zσ : Z σ = 0 := by linarith
    rw [Zσ, zero_mul] at this
    linarith [mul_pos Zτ (exp_pos (b * τ))]
  refine ⟨Zpos t ⟨τt, le_rfl⟩, ?_⟩
  set Φ : ℝ → ℝ := fun y => (1 - a) * log (Z y) + b * log (q y) + log (1 - q y / C) with hΦ
  have dΦ : ∀ y ∈ Icc τ t, ∃ d, HasDerivAt Φ d y ∧ 0 ≤ d := fun y hy =>
    ps_comp_mono hb hab hs p y n06 n15 bn (Pr12 y hy) (Zpos y hy) (qup y hy)
  have mono : MonotoneOn Φ (Icc τ t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (dΦ y hy).choose_spec.1.continuousAt.continuousWithinAt)
      (fun y hy => (dΦ y (interior_subset hy)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have D := (dΦ y (interior_subset hy)).choose_spec
    rw [D.1.deriv]; exact D.2
  have m := mono ⟨le_rfl, τt⟩ ⟨τt, le_rfl⟩ τt
  simp only [hΦ, ← hn] at m
  have qτu := qup τ ⟨le_rfl, τt⟩
  have qtu := qup t ⟨τt, le_rfl⟩
  rw [max_eq_left qτu] at Bτ
  have Cqτ : 0 < C - q τ := by have := q12 τ; linarith
  have Cq0 : 0 < C - q0 := by linarith
  have Cqt : 0 < C - q t := by have := q12 t; linarith
  have eτ : log (1 - q τ / C) = log (C - q τ) - log C := by
    rw [← log_div Cqτ.ne' C0.ne']; congr 1; field_simp
  have et : log (1 - q t / C) = log (C - q t) - log C := by
    rw [← log_div Cqt.ne' C0.ne']; congr 1; field_simp
  rw [log_div (qpos τ).ne' q00.ne', log_div Cq0.ne' Cqτ.ne'] at Bτ
  rw [max_eq_left qtu, log_div (qpos t).ne' q00.ne', log_div Cq0.ne' Cqt.ne']
  rw [eτ, et] at m
  linarith

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93-ENTRY (1): the lower bound on a visit below `p` -/
theorem s07_transfer {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t1 t : ℝ) (v : Visit a b φ ((1 - a) / 1.23) t1 t) :
    0 < ps_Z a b (dens φ) t ∧
    (1 - a) * s07_lB a b - b * log (max (Qp a b (dens φ) t) (s07_q0 a b) / s07_q0 a b)
        + log (((2.2:ℝ) ^ (1 - a) - s07_q0 a b) / ((2.2:ℝ) ^ (1 - a) - max (Qp a b (dens φ) t) (s07_q0 a b)))
      ≤ (1 - a) * log (ps_Z a b (dens φ) t) := by
  obtain ⟨tt, Pt1, gt1, Pv⟩ := v
  set n := 1 - a with hn
  set C := (2.2:ℝ) ^ (1 - a) with hC
  set q0 := s07_q0 a b with hq0
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have b7 : b < 0.07 := by linarith
  have n' : 0 < n := by linarith
  have C1 := (s07_C (a := a) n0 n1).1
  have C2 := (s07_C (a := a) n0 n1).2
  rw [← hC] at C1 C2
  have C0 : 0 < C := by linarith
  have ab : 0 < a + b := by linarith
  have q00 : 0 < q0 := div_pos (mul_pos hb C0) ab
  have bq0 : b ≤ q0 := by
    rw [hq0, s07_q0, ← hC, le_div_iff₀ ab]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have p12 : (1 - a) / 1.23 ≤ 0.12 := by rw [div_le_iff₀ (by norm_num)]; linarith
  set P := Pp a b (dens φ) with hPd
  set q := Qp a b (dens φ) with hqd
  set Z := ps_Z a b (dens φ) with hZd
  set F : ℝ → ℝ := fun r => q r * (1 - sl b (dens φ) r) with hFd
  have Pr12 : ∀ r ∈ Icc t1 t, P r ≤ 0.12 := fun r hr => (Pv r hr).trans p12
  have q12 : ∀ r, q r ≤ 1 / 2 := by
    intro r
    have H := adm hb hab hs p r
    have h2 : q r ≤ 1 / min (4 ^ a) 2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rwa [min_eq_right h4] at h2
  have qpos : ∀ r, 0 < q r := fun r => (adm hb hab hs p r).Q0
  have cq : Continuous q := continuous_iff_continuousAt.2 fun r => (PQ_deriv hb hab hs p r).2.1.continuousAt
  have dF := ps_dF hb hab hs p
  have cF : Continuous F := continuous_iff_continuousAt.2 fun r => (dF r).continuousAt
  have F0 : ∀ r, 0 < F r := fun r => by
    have A := adm hb hab hs p r
    exact mul_pos A.Q0 (sub_pos.2 (lt_of_le_of_lt A.wu A.u1))
  have high : ∀ r ∈ Icc t1 t, q0 ≤ q r → b < 1 - sl a (dens φ) r ∧ 0 < q r * (1 - a - sl b (dens φ) r) :=
    fun r hr qr => s07_high hb hab hs h h' p r (Pv r hr) qr
  have qt1 : q t1 < q0 := by
    by_contra c
    push Not at c
    have := (high t1 ⟨le_rfl, tt⟩ c).1
    linarith
  have qmono : ∀ s ∈ Icc t1 t, ∀ r ∈ Icc s t, q0 < q s → q s ≤ q r := by
    intro s1 hs1 r hr qs
    refine s07_stay cq le_rfl (fun x hx e => ?_) r hr
    have xm : x ∈ Icc t1 t := ⟨hs1.1.trans hx.1, hx.2.le⟩
    exact ⟨_, (high x xm (by rw [e]; exact qs.le)).2, (PQ_deriv hb hab hs p x).2.1⟩
  have n06 : 0.06 ≤ 1 - a := by rw [← hn]; exact n0
  have n15 : 1 - a ≤ 0.15 := by rw [← hn]; linarith
  have q0n : q0 ≤ n * C := by
    rw [hq0, s07_q0, ← hC, div_le_iff₀ ab]
    have : b ≤ n * (a + b) := by
      have e : n * (a + b) - b = (1 - a - b) * a := by rw [hn]; ring
      have := mul_nonneg (show 0 ≤ 1 - a - b by linarith) (show 0 ≤ a by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right this C0.le
    linarith
  have q0u : q0 ≤ 0.074 := by
    have := mul_le_mul n1 C2 C0.le (by norm_num)
    linarith
  have cZ : Continuous Z := s07_cZ hb hab hs h h' p
  have hZpos : ∀ x, q x ≤ q0 → 0 < Z x := by
    intro x qx
    have A := adm hb hab hs p x
    have Cq : 0 < C - q x := by have := q12 x; linarith
    have T0 : 0 ≤ ps_Tq a (q x) := div_nonneg (qpos x).le (by rw [← hC]; linarith)
    have T1 : ps_Tq a (q x) ≤ 0.0753 := by
      unfold ps_Tq
      rw [← hC, div_le_iff₀ Cq]
      have := mul_le_mul_of_nonneg_right n1 C0.le
      linarith
    have D1 : (1.35 + 0.60 * ps_Tq a (q x)) * ps_Tq a (q x) ≤ 0.106 := by
      have := mul_le_mul (show 1.35 + 0.60 * ps_Tq a (q x) ≤ 1.39518 by linarith) T1 T0 (by norm_num)
      linarith
    show 0 < P x * (sl a (dens φ) x - (1.35 + 0.60 * ps_Tq a (q x)) * ps_Tq a (q x) * sl b (dens φ) x)
    refine mul_pos A.P0 ?_
    have := mul_le_mul_of_nonneg_right D1 A.w0.le
    have := A.wu
    have := A.w0
    linarith
  have hZ1 : 0.95 * n ≤ 1.28 * Z t1 := by
    have A := adm hb hab hs p t1
    have Cq : 0 < C - q t1 := by have := q12 t1; linarith
    have T0 : 0 ≤ ps_Tq a (q t1) := div_nonneg (qpos t1).le (by rw [← hC]; linarith)
    have T1 : ps_Tq a (q t1) ≤ 0.0753 := by
      unfold ps_Tq
      rw [← hC, div_le_iff₀ Cq]
      have := qt1
      have := mul_le_mul_of_nonneg_right n1 C0.le
      linarith
    have D1 : (1.35 + 0.60 * ps_Tq a (q t1)) * ps_Tq a (q t1) ≤ 0.106 := by
      have := mul_le_mul (show 1.35 + 0.60 * ps_Tq a (q t1) ≤ 1.39518 by linarith) T1 T0 (by norm_num)
      linarith
    have W : sl b (dens φ) t1 ≤ 1.29 * P t1 := s07_w129 hb hab hs h h' p t1
    have Pn : P t1 = n * (100 / 123) := by
      rw [show n * (100 / 123) = n / 1.23 by ring]; exact Pt1
    have w1 : sl b (dens φ) t1 ≤ 0.0735 := by
      rw [Pn] at W; linarith
    have uv : 0.9222 ≤ sl a (dens φ) t1 - (1.35 + 0.60 * ps_Tq a (q t1)) * ps_Tq a (q t1) * sl b (dens φ) t1 := by
      have := mul_le_mul D1 w1 A.w0.le (by norm_num)
      linarith
    have e : Z t1 = P t1 * (sl a (dens φ) t1 - (1.35 + 0.60 * ps_Tq a (q t1)) * ps_Tq a (q t1) * sl b (dens φ) t1) :=
      rfl
    have := mul_le_mul_of_nonneg_left uv (show 0 ≤ n * (100 / 123) by positivity)
    rw [e, Pn]
    linarith
  -- the bound below `q0`
  set lB := s07_lB a b with hlB
  have H0 := s07_H0 (a := a) (b := b) hb bn n0 n1
  set H := s07_Hn a b with hH
  set X := s07_X a b with hX
  set Y := s07_Y a b with hY
  have Y0 : 0 < Y := H0.2
  have Hge : 0 ≤ H := H0.1
  have lLC : 0 ≤ log (1.46 * C) := log_nonneg (by
    have := mul_le_mul (show (1:ℝ) ≤ 1.46 by norm_num) C1 zero_le_one (by norm_num)
    linarith)
  have eH : H = X - n - n * log (Y / n) := by rw [hH, s07_Hn, ← hX, ← hY, ← hn]
  have elB : n * lB = n * log Y - n * log 1.28 - 0.003 * n - (X + b * log (1.46 * C)) := by
    rw [hlB, s07_lB, ← hX, ← hY, ← hn, ← hC]
    have := n'.ne'
    field_simp
  -- `B <= n/(e c)`
  have lBz : lB ≤ log (n / 1.28) - 1 := by
    have e : n * lB = n * (log (n / 1.28) - 1) - H - 0.003 * n - b * log (1.46 * C) := by
      rw [elB, eH, log_div Y0.ne' n'.ne', log_div n'.ne' (by norm_num)]; ring
    have := mul_nonneg hb.le lLC
    have : n * lB ≤ n * (log (n / 1.28) - 1) := by linarith
    exact le_of_mul_le_mul_left this n'
  have low : ∀ r ∈ Icc t1 t, q r ≤ q0 → 0 < Z r ∧ lB ≤ log (Z r) := by
    intro r hr qr
    have hs' := hs
    have qs : ∀ s ∈ Icc t1 r, q s ≤ q0 := by
      intro s hs
      by_contra c
      push Not at c
      have := qmono s ⟨hs.1, hs.2.trans hr.2⟩ r ⟨hs.2, hr.2⟩ c
      linarith
    have sub : ∀ s ∈ Icc t1 r, s ∈ Icc t1 t := fun s hs => ⟨hs.1, hs.2.trans hr.2⟩
    have LOW := fun s (hs : s ∈ Icc t1 r) => s07_low hb hab hs' h h' p s (Pv s (sub s hs)) (qs s hs)
    have Zpos : ∀ s ∈ Icc t1 r, 0 < Z s := fun s hsr => hZpos s (qs s hsr)
    have Fm : MonotoneOn F (Icc t1 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cF.continuousOn
        (fun x _ => (dF x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(dF x).deriv]
      have := (LOW x ⟨hx.1.le, hx.2.le⟩).1
      exact mul_nonneg (F0 x).le (sub_nonneg.2 this.le)
    have t1r : t1 ∈ Icc t1 r := ⟨le_rfl, hr.1⟩
    -- contact
    set K0 := H + b * (1 + log (1.46 / b)) with hK0
    have E1 : F t1 ≤ b * C → -(b * log (F t1)) + F t1 / C ≤ K0 := by
      intro Fb
      rcases lt_or_ge (F t1) (b / 1.46) with c | c
      · have U : -(b * log (F t1)) + 1.46 * F t1 ≤ K0 := s07_upper hb hab hs' h h' p t1 Pt1 c
        have a1 : F t1 / C ≤ F t1 := div_le_self (F0 t1).le C1
        have := F0 t1
        linarith
      · have e := s07_E (b := b) (C := C) hb C0 (div_pos hb (by norm_num)) c Fb
        refine e.trans ?_
        rw [hK0, log_div hb.ne' (by norm_num), log_div (by norm_num) hb.ne']
        have : b / 1.46 / C ≤ b := by
          refine (div_le_self (by positivity) C1).trans ?_
          rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
    have Em : ∀ s ∈ Icc t1 r, F s ≤ b * C → -(b * log (F s)) + F s / C ≤ K0 := by
      intro s hs Fb
      have m := Fm t1r hs hs.1
      exact (s07_E hb C0 (F0 t1) m Fb).trans (E1 (m.trans Fb))
    have Z1 : 0.95 * n ≤ 1.28 * Z t1 := hZ1
    have lB1 : ∀ x : ℝ, 0.95 * n ≤ 1.28 * x → lB ≤ log x := by
      intro x hx
      have x0 : 0 < x := by linarith
      have m : log (n / 1.28 * 0.95) ≤ log x := by
        refine log_le_log (mul_pos (div_pos n' (by norm_num)) (by norm_num)) ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith
      rw [log_mul (div_pos n' (by norm_num)).ne' (by norm_num)] at m
      have : -1 ≤ log 0.95 := by
        have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.95 by norm_num)
        norm_num at this ⊢; linarith
      linarith
    have caseA : ∀ s ∈ Icc t1 r, F s ≤ b * C → lB ≤ log (Z s) := by
      intro s hsr Fs
      rcases le_or_gt n (1.28 * Z s) with c | c
      · exact lB1 _ (by linarith)
      set S := {x | x ∈ Icc t1 s ∧ n ≤ 1.28 * Z x} with hS
      have bd : BddAbove S := ⟨s, fun x hx => hx.1.2⟩
      have cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (cZ.const_mul _))
      have main : ∃ s1 ∈ Icc t1 s, (∀ x ∈ Ioo s1 s, 1.28 * Z x ≤ n) ∧
          n * (1.28 * Z s1 / n - 1 - log (1.28 * Z s1 / n)) - b * log (F s1) + F s1 / C ≤ K0 + 0.003 * n := by
        have sr : ∀ x ∈ Icc t1 s, x ∈ Icc t1 r := fun x hx => ⟨hx.1, hx.2.trans hsr.2⟩
        rcases S.eq_empty_or_nonempty with e | ne
        · have no : ∀ x ∈ Icc t1 s, 1.28 * Z x < n := by
            intro x hx
            by_contra h0
            have : x ∈ S := ⟨hx, not_lt.1 h0⟩
            rw [e] at this
            exact this
          refine ⟨t1, ⟨le_rfl, hsr.1⟩, fun x hx => (no x ⟨hx.1.le, hx.2.le⟩).le, ?_⟩
          have z1 := no t1 ⟨le_rfl, hsr.1⟩
          set z := 1.28 * Z t1 / n with hz
          have zl : 0.95 ≤ z := by rw [hz, le_div_iff₀ n']; exact Z1
          have zu : z ≤ 1 := by rw [hz, div_le_one n']; exact z1.le
          have z0 : 0 < z := by linarith
          have Hm : z - 1 - log z ≤ 0.003 := by
            have a := one_sub_inv_le_log_of_pos z0
            have c1 : z - 2 + z⁻¹ ≤ 0.003 := by
              have e : z - 2 + z⁻¹ = (1 - z) ^ 2 / z := by field_simp; ring
              rw [e, div_le_iff₀ z0]
              have := pow_le_pow_left₀ (show 0 ≤ 1 - z by linarith) (show 1 - z ≤ 0.05 by linarith) 2
              linarith
            linarith
          have Fb : F t1 ≤ b * C := (Fm t1r hsr hsr.1).trans Fs
          have := E1 Fb
          have := mul_le_mul_of_nonneg_left Hm n'.le
          linarith
        · have mem := cl.csSup_mem ne bd
          set s1 := sSup S with hs1
          have s1s : s1 < s := lt_of_le_of_ne mem.1.2 fun e => by
            have := mem.2; rw [e] at this; linarith
          have after : ∀ x ∈ Ioc s1 s, 1.28 * Z x < n := by
            intro x hx
            by_contra h0
            have : x ≤ s1 := le_csSup bd ⟨⟨mem.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h0⟩
            linarith [hx.1]
          have eq : 1.28 * Z s1 = n := by
            refine le_antisymm ?_ mem.2
            have lim : Tendsto (fun x => 1.28 * Z x) (𝓝[>] s1) (𝓝 (1.28 * Z s1)) :=
              ((cZ.const_mul _).tendsto s1).mono_left nhdsWithin_le_nhds
            refine le_of_tendsto lim ?_
            filter_upwards [Ioc_mem_nhdsGT s1s] with x hx using (after x hx).le
          refine ⟨s1, mem.1, fun x hx => (after x ⟨hx.1, hx.2.le⟩).le, ?_⟩
          rw [eq, div_self n'.ne', log_one]
          have Fb : F s1 ≤ b * C := (Fm (sr s1 mem.1) hsr mem.1.2).trans Fs
          have := Em s1 (sr s1 mem.1) Fb
          linarith
      obtain ⟨s1, s1m, below, Gs1⟩ := main
      set G : ℝ → ℝ := fun x => n * (1.28 * Z x / n - 1 - log (1.28 * Z x / n)) - b * log (F x) + F x / C with hG
      have sr : ∀ x ∈ Icc s1 s, x ∈ Icc t1 r := fun x hx => ⟨s1m.1.trans hx.1, hx.2.trans hsr.2⟩
      have dG : ∀ x ∈ Icc s1 s, ∃ d, HasDerivAt G d x ∧ (x ∈ Ioo s1 s → d ≤ 0) := by
        intro x hx
        have xm := sr x hx
        have Zx := Zpos x xm
        have zx : 0 < 1.28 * Z x / n := div_pos (mul_pos (by norm_num) Zx) n'
        by_cases c1 : x ∈ Ioo s1 s
        · have Zn : 1.28 * Z x ≤ n := below x c1
          have E := (ps_FE5 (c := 1.28) hb hab hs' p x n06 n15 bn (Pr12 x (sub x xm)) (by norm_num) Zx Zn).1
          obtain ⟨d, hd, le⟩ := E
          refine ⟨d, hd, fun _ => le.trans ?_⟩
          have Fb : F x ≤ b * C := (Fm xm hsr c1.2.le).trans Fs
          exact (LOW x xm).2 Zn Fb
        · obtain ⟨dz, hz, _⟩ := ps_comp hb hab hs' p x n06 n15 bn (Pr12 x (sub x xm))
          have h1 : HasDerivAt (fun y => 1.28 * Z y / n) (1.28 * dz / n) x := (hz.const_mul 1.28).div_const n
          have h2 := ((h1.sub_const 1).sub (h1.log zx.ne')).const_mul n
          have := (h2.sub (((dF x).log (F0 x).ne').const_mul b)).add ((dF x).div_const C)
          exact ⟨_, this, fun c2 => absurd c2 c1⟩
      have anti : AntitoneOn G (Icc s1 s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx => (dG x hx).choose_spec.1.continuousAt.continuousWithinAt)
          (fun x hx => (dG x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
          fun x hx => ?_
        have D := (dG x (interior_subset hx)).choose_spec
        rw [D.1.deriv]
        rw [interior_Icc] at hx
        exact D.2 hx
      have Gs : G s ≤ K0 + 0.003 * n :=
        (anti ⟨le_rfl, s1m.2⟩ ⟨s1m.2, le_rfl⟩ s1m.2).trans Gs1
      have Zs := Zpos s hsr
      set z := 1.28 * Z s / n with hz
      have z0 : 0 < z := div_pos (mul_pos (by norm_num) Zs) n'
      have Emin := s07_E (b := b) (C := C) hb C0 (F0 s) Fs le_rfl
      have bc : b * C / C = b := by field_simp
      rw [bc, log_mul hb.ne' C0.ne'] at Emin
      have Gs' : n * (z - 1 - log z) - b * log (F s) + F s / C ≤ K0 + 0.003 * n := Gs
      have lz : log z = log 1.28 + log (Z s) - log n := by
        rw [hz, log_div (mul_pos (by norm_num) Zs).ne' n'.ne', log_mul (by norm_num) Zs.ne']
      have eK : K0 = H + b + b * log 1.46 - b * log b := by
        rw [hK0, log_div (by norm_num) hb.ne']; ring
      have eY : log (Y / n) = log Y - log n := log_div Y0.ne' n'.ne'
      have eL : log (1.46 * C) = log 1.46 + log C := log_mul (by norm_num) C0.ne'
      have nz : 0 ≤ n * z := mul_nonneg n'.le z0.le
      have key : n * lB ≤ n * log (Z s) := by
        rw [elB, eL]
        rw [lz] at Gs'
        rw [eK, eH, eY] at Gs'
        linarith
      exact le_of_mul_le_mul_left key n'
    refine ⟨Zpos r ⟨hr.1, le_rfl⟩, ?_⟩
    have rr : r ∈ Icc t1 r := ⟨hr.1, le_rfl⟩
    rcases le_or_gt (F r) (b * C) with c | c
    · exact caseA r rr c
    have start : ∃ σ ∈ Icc t1 r, lB ≤ log (Z σ) ∧ b * C ≤ F σ := by
      rcases le_or_gt (F t1) (b * C) with c1 | c1
      · obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc hr.1 cF.continuousOn (show b * C ∈ Icc (F t1) (F r) from ⟨c1, c.le⟩)
        exact ⟨σ, hσ, caseA σ hσ e.le, e.ge⟩
      · exact ⟨t1, t1r, lB1 _ Z1, c1.le⟩
    obtain ⟨σ, σm, Bσ, Fσ⟩ := start
    set B := exp lB with hB
    have B0 : 0 < B := exp_pos _
    have Bz : B ≤ n / 1.28 := by
      have := exp_le_exp.2 (show lB ≤ log (n / 1.28) by linarith)
      rwa [exp_log (div_pos n' (by norm_num))] at this
    have Zσ : B ≤ Z σ := by
      have := exp_le_exp.2 Bσ
      rwa [exp_log (Zpos σ σm)] at this
    have bar := ps_barrier (f := fun x => -Z x) (x := σ) (y := r) (C := -B) cZ.neg.continuousOn (by linarith) (by
      intro x hx c1
      have xm : x ∈ Icc t1 r := ⟨σm.1.trans hx.1, hx.2.le⟩
      have Zx := Zpos x xm
      have Zn : 1.28 * Z x ≤ n := by
        rw [le_div_iff₀ (by norm_num)] at Bz; linarith
      have E := (ps_FE5 (c := 1.28) hb hab hs' p x n06 n15 bn (Pr12 x (sub x xm)) (by norm_num) Zx Zn).2
      obtain ⟨d, hd, d0⟩ := E (Fσ.trans (Fm σm xm hx.1))
      exact ⟨-d, by linarith, hd.neg.hasDerivWithinAt⟩)
    have := bar r ⟨σm.2, le_rfl⟩
    have := log_le_log B0 (show B ≤ Z r by linarith)
    rwa [hB, log_exp] at this
  -- the conclusion
  rcases le_or_gt (q t) q0 with c | c
  · obtain ⟨Z0, le⟩ := low t ⟨tt, le_rfl⟩ c
    refine ⟨Z0, ?_⟩
    have Cq : C - q0 ≠ 0 := by
      have := q0u
      linarith
    rw [max_eq_right c, div_self q00.ne', div_self Cq, log_one, mul_zero, sub_zero, add_zero]
    exact mul_le_mul_of_nonneg_left le n'.le
  obtain ⟨τ, hτ, qτ⟩ := intermediate_value_Icc tt cq.continuousOn (show q0 ∈ Icc (q t1) (q t) from ⟨qt1.le, c.le⟩)
  obtain ⟨Zτ, Bτ⟩ := low τ hτ qτ.le
  have qup : ∀ x ∈ Icc τ t, q0 ≤ q x := by
    refine s07_stay cq qτ.ge fun x hx e => ?_
    have xm : x ∈ Icc t1 t := ⟨hτ.1.trans hx.1, hx.2.le⟩
    exact ⟨_, (high x xm (by rw [e])).2, (PQ_deriv hb hab hs p x).2.1⟩
  refine s07_carry hb hab hs h h' p τ t hτ.2 (fun x hx => (Pr12 x ⟨hτ.1.trans hx.1, hx.2⟩)) qup Zτ ?_
  rw [show Qp a b (dens φ) τ = q0 from qτ, ← hq0, ← hC, max_self, div_self q00.ne', div_self (show C - q0 ≠ 0 by have := q0u; linarith), log_one,
    mul_zero, sub_zero, add_zero]
  exact mul_le_mul_of_nonneg_left Bτ n'.le

end
end Smol1
