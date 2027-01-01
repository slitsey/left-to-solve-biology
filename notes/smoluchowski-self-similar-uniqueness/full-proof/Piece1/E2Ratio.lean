import Piece1.E2Big
import Piece1.E2Comp

/-! Bounds (11) for the geometric mean `W` of the two ratios `B/A`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- Two values `w ≥ H`, `v ≥ K` with `(w-H)² ≤ wS`, `(v-K)² ≤ vS`: the same for the geometric means. -/
private lemma ra_comb {H K w v S c : ℝ} (H0 : 0 < H) (K0 : 0 < K) (Hw : H ≤ w) (Kv : K ≤ v)
  (x : (w - H) ^ 2 ≤ w * S) (y : (v - K) ^ 2 ≤ v * S) (l : |log H - log K| ≤ 4 * c) :
  (√(w * v) - √(H * K)) ^ 2 ≤ √(w * v) * (S * cosh c ^ 2) := by
 have S0 : 0 ≤ S := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans x) (H0.trans_le Hw)
 have one : ∀ H w : ℝ, 0 < H → H ≤ w → (w - H) ^ 2 ≤ w * S → ∃ a h : ℝ, 0 < h ∧ h ≤ a ∧
   a ^ 2 - h ^ 2 ≤ a * √S ∧ h ^ 2 = H ∧ a ^ 2 = w := by
  intro H w h Hw B
  have w0 := h.trans_le Hw
  refine ⟨√w, √H, sqrt_pos.2 h, sqrt_le_sqrt Hw, ?_, sq_sqrt h.le, sq_sqrt w0.le⟩
  rw [sq_sqrt w0.le, sq_sqrt h.le, ← sqrt_mul w0.le]
  exact le_sqrt_of_sq_le B
 obtain ⟨a, h, h0, ha, ea, rfl, rfl⟩ := one H w H0 Hw x
 obtain ⟨b, k, k0, hb, eb, rfl, rfl⟩ := one K v K0 Kv y
 have a0 := h0.trans_le ha
 have b0 := k0.trans_le hb
 have gap : (h + k) ^ 2 ≤ 4 * (h * k) * cosh c ^ 2 := by
  rw [log_pow, log_pow] at l
  push_cast at l
  have z := abs_le.1 l
  have c' := pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.2 ((abs_le.2 (⟨by linarith [z.1], by linarith [z.2]⟩ :
   -c ≤ (log h - log k) / 2 ∧ (log h - log k) / 2 ≤ c)).trans (le_abs_self c))) 2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c' (by positivity))
  have q : exp ((log h - log k) / 2) ^ 2 = h / k := by
   rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_sub, exp_log h0, exp_log k0]
  rw [cosh_eq, exp_neg]
  set x := exp ((log h - log k) / 2) with hx
  have x0 : 0 < x := exp_pos _
  rw [show h = x ^ 2 * k by rw [q]; field_simp]; field_simp; ring
 have key : (a * b - h * k) * (a * k + b * h) ≤ a * b * √S * (h + k) := by
  linear_combination b * k * ea + a * h * eb
 have le : h * k ≤ a * b := mul_le_mul ha hb k0.le a0.le
 have sq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 le) (by positivity)) key 2
 rw [mul_pow, mul_pow, mul_pow, sq_sqrt S0] at sq
 rw [← mul_pow, ← mul_pow, sqrt_sq (by positivity), sqrt_sq (by positivity)]
 refine le_of_mul_le_mul_right ?_ (show 0 < 4 * (a * b) * (h * k) by positivity)
 linear_combination (a * b - h * k) ^ 2 * sq_nonneg (a * k - b * h) + sq + (a * b) ^ 2 * S * gap

/-- (10), for one profile. -/
private lemma NP.one {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  (Tr μ β s / Tr μ α s - Mom μ (1 + β)) ^ 2 ≤ Tr μ β s / Tr μ α s * (s ^ (α - β) * R0 α β) := by
 unfold R0
 split_ifs with d
 · exact N.small d hs
 · exact N.big (not_lt.1 d) hs

private lemma NP.logH {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) :
  -((α - β) * log 2) ≤ (1 - β) * log (Mom μ (1 + β)) ∧
   (1 - β) * log (Mom μ (1 + β)) ≤ (1 - β) * ((1 - α) * log 3) - (α - β) * log 2 := by
 obtain ⟨a, _, c, d⟩ := N.logs
 exact ⟨by linarith, by linear_combination mul_le_mul_of_nonneg_left a (sub_nonneg.2 N.a1.le) + mul_le_mul_of_nonneg_left c (show 0 ≤ 1 - β by linarith [N.b0])⟩

theorem ratio_pos {α β s : ℝ} (ha : 0 ≤ α) {μ ν : Measure ℝ} (N : NP α β μ) (N' : NP α β ν) (hs : 0 < s) :
    (Wg α β μ ν s - √(Mom μ (1 + β) * Mom ν (1 + β))) ^ 2 ≤ Rp α β * (Wg α β μ ν s * s ^ (α - β)) := by
 have b : 0 < 1 - β := by linarith [N.b0]
 have a := N.logH
 have a' := N'.logH
 have l : |log (Mom μ (1 + β)) - log (Mom ν (1 + β))| ≤ 4 * ((1 - α) * (log 3 / 4)) :=
  abs_le.2 ⟨le_of_mul_le_mul_left (by linarith [a.1, a'.2]) b, le_of_mul_le_mul_left (by linarith [a.2, a'.1]) b⟩
 have S0 : 0 ≤ s ^ (α - β) * R0 α β := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (N.one hs)) (div_pos (N.B0 hs) (N.A0 hs))
 refine (ra_comb N.H0 N'.H0 (N.low.2 s hs) (N'.low.2 s hs) (N.one hs) (N'.one hs) l).trans ?_
 have c : cosh ((1 - α) * (log 3 / 4)) ^ 2 ≤ 1 + 2/25 * (1 - α) ^ 2 := by
  set c := log 3 / 4 with hc
  have c0 : 0 ≤ c := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have n0 : 0 ≤ 1 - α := by linarith [N.a1]
  have b : sinh c ^ 2 ≤ 2/25 := by
   have x0 := exp_pos c
   have e : (exp c ^ 2) ^ 2 = 3 := by
    rw [← pow_mul, ← exp_nat_mul, hc, show ((2 * 2 : ℕ) : ℝ) * (log 3 / 4) = log 3 by push_cast; ring, exp_log (by norm_num)]
   have u : exp c ^ 2 ≤ 1.74 := le_of_sq_le_sq (by rw [e]; norm_num) (by norm_num)
   have i : exp (-c) ^ 2 = exp c ^ 2 / 3 := by
    rw [← e, exp_neg]; field_simp
   have m : exp c * exp (-c) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
   rw [sinh_eq]
   linear_combination i / 4 - m / 2 + u / 3
  have d := pow_le_pow_left₀ (sinh_nonneg_iff.2 (mul_nonneg n0 c0)) (sinh_conv n0 (by linarith) c0) 2
  rw [cosh_sq]
  linear_combination d + (1 - α) ^ 2 * b
 refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c S0) (sqrt_nonneg _)).trans_eq ?_
 unfold Rp Wg; ring

/-- One profile with `α < 0`. The limit `s → ∞` of the transform equation gives `M_α M_β ≤ M_0`. -/
private lemma NP.neg {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (ha : α < 0) (hs : 0 < s) :
  (1 - β) * log (Tr μ β s / Tr μ α s) ≤ (1 - α) * log 2 ∧
   log (Tr μ β s / Tr μ α s) ≤ log 2 + log (Mom μ (1 + β)) ∧
   -(log 2 / 2) ≤ log (Mom μ (1 + β)) ∧ log (Mom μ (1 + β)) ≤ 0 ∧ (1 - α) * log (Tr μ β s) ≤ -α * log 2 := by
 have g := N.gap
 have b1 := N.b
 have := N.P.sfin
 have H0 := N.H0
 have I : ∀ p : ℝ, p ≤ 3 → HasMom μ p := fun p h => N.int (p := p) (.inl (by linarith)) h
 have ia := I α (by linarith)
 have ib := I β (by linarith)
 have i0 := I 0 (by norm_num)
 have A0 := mom_pos N.P ia
 have B0 := mom_pos N.P ib
 have top : ∀ p, HasMom μ p → Tendsto (Tr μ p) atTop (𝓝 (Mom μ p)) := fun p i =>
  lim_dom N.pos (f := fun t x => k0 (t * x) * x ^ p) (fun t => by unfold k0; fun_prop) i
   ((eventually_gt_atTop (0:ℝ)).mono fun t ht x hx => ⟨mul_nonneg (k0_nonneg (mul_pos ht hx).le) (by positivity),
    mul_le_of_le_one_left (by positivity) (k0_le_one _)⟩) fun x hx => by
   have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hx)).const_sub 1
   simpa only [sub_zero, one_mul, k0, Function.comp_def, id] using this.mul_const (x ^ p)
 have AB : Mom μ α * Mom μ β ≤ Mom μ 0 := by
  refine le_of_tendsto ((top α ia).mul (top β ib)) ((eventually_gt_atTop (0:ℝ)).mono fun t ht => ?_)
  obtain ⟨j, e⟩ := ed_int N.pos ht N.i0
  rw [← N.eq ht, ← e]
  refine integral_mono_ae j i0 (N.pos.mono fun x hx => mul_le_of_le_one_left (by positivity) ?_)
  exact sub_le_self _ (mul_nonneg (by have := mul_pos ht hx; linarith) (exp_pos _).le)
 have wt : Tr μ β s / Tr μ α s ≤ Mom μ β / Mom μ α :=
  ge_of_tendsto ((top β ib).div (top α ia) A0.ne') ((eventually_ge_atTop s).mono fun t ht => N.ratio hs ht)
 have w0 := div_pos (N.B0 hs) (N.A0 hs)
 have wl := log_le_log w0 wt
 rw [log_div B0.ne' A0.ne'] at wl
 have Hw := log_le_log H0 (N.low.2 s hs)
 have Bl : log (Tr μ β s) ≤ log (Mom μ β) := log_le_log (N.B0 hs) (integral_mono_ae
  (ra_tr_int N.pos hs.le N.iH) ib (N.pos.mono fun x hx => mul_le_of_le_one_left (by positivity) (k0_le_one _)))
 have c0 := log_le_log (mul_pos A0 B0) AB
 rw [log_mul A0.ne' B0.ne'] at c0
 have c1 := mom_log N.P (p := α) (r := 0) (q := 1 + α) ha.le (by linarith) ia N.iA
 have c2 := mom_log N.P (p := α) (r := 1 + α) (q := 2) (by linarith) (by linarith) ia (I 2 (by norm_num))
 have c3 := mom_log N.P (p := α) (r := 1 + β) (q := 1 + α) (by linarith) (by linarith) ia N.iA
 rw [N.n, log_one] at c1 c2 c3
 rw [← one_add_one_eq_two, N.M2, one_add_one_eq_two, log_mul two_ne_zero H0.ne'] at c2
 have lo := N.logH.1
 set a := log (Mom μ α)
 set L := log (Mom μ (1 + β))
 set w := log (Tr μ β s / Tr μ α s)
 have l2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
 have d0 : 0 ≤ α - β := by linarith
 have n0 : 0 ≤ 1 - α := by linarith
 have f1 : w ≤ log 2 + L := by linarith
 have key : (α - β) * (w - L) ≤ -((1 - β) * L) := by
  linear_combination (α - β) * wl + (α - β) * c0 + (α - β) * c1 + (1 - α) * c3
 have H1 : L ≤ 0 := by
  have := mul_nonneg d0 (sub_nonneg.2 Hw)
  exact nonpos_of_mul_nonpos_right (a := 1 - β) (by linarith) (by linarith)
 refine ⟨by linear_combination key + (1 - α) * f1, f1, ?_, H1, ?_⟩
 · refine le_of_mul_le_mul_left ?_ (show 0 < 1 - β by linarith)
   linear_combination lo + mul_nonneg (show 0 ≤ 1 + β - 2 * α by linarith) l2 / 2
 · linear_combination (1 - α) * Bl + (1 - α) * c0 + (1 - α) * c1 + mul_le_mul_of_nonneg_left c2 (neg_nonneg.2 ha.le)
     + mul_le_mul_of_nonneg_left H1 (neg_nonneg.2 ha.le)

theorem ratio_neg {α β s : ℝ} (ha : α < 0) {μ ν : Measure ℝ} (N : NP α β μ) (N' : NP α β ν) (hs : 0 < s) :
    (Wg α β μ ν s - √(Mom μ (1 + β) * Mom ν (1 + β))) ^ 2 * (s ^ (-α) * max (Tr μ β s) (Tr ν β s))
      ≤ 137/250 * (Wg α β μ ν s * s ^ (α - β)) := by
 have b1 := N.b
 have g := N.gap
 obtain ⟨p1, p2, p3, p4, p5⟩ := N.neg ha hs
 obtain ⟨q1, q2, q3, q4, q5⟩ := N'.neg ha hs
 have E := ra_comb N.H0 N'.H0 (N.low.2 s hs) (N'.low.2 s hs) (N.one hs) (N'.one hs)
  (abs_le.2 (⟨by linarith, by linarith⟩ : -(4 * (log 2 / 8)) ≤ _ ∧ _ ≤ 4 * (log 2 / 8)))
 have w0 := div_pos (N.B0 hs) (N.A0 hs)
 have v0 := div_pos (N'.B0 hs) (N'.A0 hs)
 have HK := mul_pos N.H0 N'.H0
 have Hw := mul_le_mul (N.low.2 s hs) (N'.low.2 s hs) N'.H0.le w0.le
 have lW : log √(Tr μ β s / Tr μ α s * (Tr ν β s / Tr ν α s)) = (log (Tr μ β s / Tr μ α s) + log (Tr ν β s / Tr ν α s)) / 2 := by
  rw [log_sqrt (mul_pos w0 v0).le, log_mul w0.ne' v0.ne']
 have lW0 : log √(Mom μ (1 + β) * Mom ν (1 + β)) = (log (Mom μ (1 + β)) + log (Mom ν (1 + β))) / 2 := by
  rw [log_sqrt HK.le, log_mul N.H0.ne' N'.H0.ne']
 unfold Wg
 have W1 := sqrt_le_sqrt Hw
 have Wp := sqrt_pos.2 (mul_pos w0 v0)
 have W0p := sqrt_pos.2 HK
 set W := √(Tr μ β s / Tr μ α s * (Tr ν β s / Tr ν α s))
 set W0 := √(Mom μ (1 + β) * Mom ν (1 + β))
 have l2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
 have sd := rpow_pos_of_pos hs (α - β)
 obtain ⟨X, hX⟩ : ∃ X, X = (W - W0) ^ 2 / W := ⟨_, rfl⟩
 have eX : (W - W0) ^ 2 = W * X := by rw [hX]; field_simp
 have X1 : X ≤ 51/100 * s ^ (α - β) := by
  have c : cosh (log 2 / 8) ^ 2 ≤ 101/100 := by
   refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) 2).trans ?_
   rw [← exp_nat_mul]
   have z := pow_le_pow_left₀ (by positivity) (show log 2 / 8 ≤ 87/1000 by linarith [log_two_lt_d9]) 2
   exact ((exp_le_exp.2 (show ((2:ℕ):ℝ) * ((log 2 / 8) ^ 2 / 2) ≤ 8/1000 by push_cast; linarith)).trans
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))).trans (by norm_num)
  have r : R0 α β ≤ 502/1000 := by
   have G := gamma_low (u := α - β + 1 / 2) (by linarith) (by linarith)
   have p : √π ≤ 17725/10000 := (sqrt_le_left (by norm_num)).2 (by linarith [pi_lt_d6])
   rw [R0, if_pos (by linarith), div_le_iff₀ (by linarith)]
   linarith
  rw [eX] at E
  refine (le_of_mul_le_mul_left E Wp).trans ?_
  linear_combination s ^ (α - β) * (mul_le_mul r c (sq_nonneg _) (by norm_num) |>.trans (by norm_num : (502/1000 * (101/100) : ℝ) ≤ 51/100))
 have X2 : X ≤ W / 4 := by
  have W2 : W ≤ 2 * W0 := by
   rw [← log_le_log_iff Wp (by positivity), log_mul two_ne_zero W0p.ne', lW, lW0]; linarith
  have := pow_le_pow_left₀ (sub_nonneg.2 W1) (show W - W0 ≤ W / 2 by linarith) 2
  refine le_of_mul_le_mul_left ?_ Wp
  linear_combination this - eX
 have main : ∀ T : ℝ, 0 < T → (1 - α) * log T ≤ -α * log 2 →
   (W - W0) ^ 2 * (s ^ (-α) * T) ≤ 137/250 * (W * s ^ (α - β)) := by
  intro T T0 hT
  have sa := rpow_pos_of_pos hs (-α)
  suffices X * (s ^ (-α) * T) ≤ 137/250 * s ^ (α - β) by rw [eX]; linear_combination W * this
  have X0 : 0 ≤ X := by rw [hX]; positivity
  rcases X0.eq_or_lt with z | Xp
  · rw [← z, zero_mul]; positivity
  have l1 := log_le_log Xp X1
  have l3 := log_le_log Xp X2
  rw [log_mul (by norm_num) sd.ne', log_rpow hs] at l1
  rw [log_div Wp.ne' four_ne_zero, lW, show (4:ℝ) = 2 ^ 2 by norm_num, log_pow] at l3
  push_cast at l3
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul Xp.ne' (by positivity), log_mul sa.ne' T0.ne',
   log_mul (by norm_num) sd.ne', log_rpow hs, log_rpow hs]
  have num : log (51/100) + 1 / 10 * log 2 ≤ log (137/250) := by
   have := log_le_log (by norm_num) (show (51/100 : ℝ) ^ 10 * 2 ≤ (137/250) ^ 10 by norm_num)
   rw [log_mul (by norm_num) two_ne_zero, log_pow, log_pow] at this
   push_cast at this
   linarith
  have small : 0 ≤ log (51/100) + log 2 := by
   rw [← log_mul (by norm_num) two_ne_zero]; exact log_nonneg (by norm_num)
  obtain ⟨δ, rfl⟩ : ∃ δ, α = -δ := ⟨-α, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, β = -δ - d := ⟨-δ - β, by ring⟩
  have d0 : 0 < d := by linarith
  have δ0 : 0 < δ := by linarith
  have a1 : (0:ℝ) < 1 + δ := by linarith
  have a2 : 0 < 1 + δ + d := by linarith
  have gap : 10 * (δ * d) ≤ (1 + δ) * (1 + δ + d) := by
   rcases le_total (10 * δ) (1 + δ) with c | c
   · nlinarith only [mul_nonneg d0.le (sub_nonneg.2 c), sq_nonneg (1 + δ)]
   · nlinarith only [mul_le_mul_of_nonneg_left (show d ≤ 1 - δ by linarith) (sub_nonneg.2 c), sq_nonneg (δ - 2 / 5)]
  -- the weights `1 - δ/d` and `δ/d`, cleared of denominators
  have z1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ (d - δ) * ((1 + δ) * (1 + δ + d)) from
   mul_nonneg (by linarith) (by positivity))
  have z2 := mul_le_mul_of_nonneg_left l3 (show 0 ≤ δ * ((1 + δ) * (1 + δ + d)) by positivity)
  have z3 := mul_le_mul_of_nonneg_left (add_le_add p1 q1) (show 0 ≤ δ * (1 + δ) / 2 by positivity)
  have z4 := mul_le_mul_of_nonneg_left hT (show 0 ≤ d * (1 + δ + d) by positivity)
  have z5 := mul_le_mul_of_nonneg_right gap (show 0 ≤ d * log 2 / 10 by positivity)
  have z6 := mul_nonneg (show 0 ≤ δ * ((1 + δ) * (1 + δ + d)) by positivity) small
  have z7 := mul_le_mul_of_nonneg_left num (show 0 ≤ d * ((1 + δ) * (1 + δ + d)) by positivity)
  refine le_of_mul_le_mul_left ?_ (show 0 < d * ((1 + δ) * (1 + δ + d)) by positivity)
  linear_combination z1 + z2 + z3 + z4 + z5 + z6 + z7
 rcases max_choice (Tr μ β s) (Tr ν β s) with e | e <;> rw [e]
 · exact main _ (N.B0 hs) p5
 · exact main _ (N'.B0 hs) q5

end
end Smol1
