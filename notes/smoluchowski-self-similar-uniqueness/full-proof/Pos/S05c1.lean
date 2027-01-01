import Pos.S05c
/-! S05, END-TURN §2: the return height after contact (PAPER.md 8032-8048). `n = 1 - a`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a right endpoint from above forces a nonpositive derivative -/
lemma s05_right_deriv {f : ℝ → ℝ} {τ r d : ℝ} (τr : τ < r) (hd : HasDerivAt f d τ) (h : ∀ x ∈ Icc τ r, f x ≤ f τ) : d ≤ 0 := by
  by_contra c
  push Not at c
  have sl := hasDerivAt_iff_tendsto_slope_left_right.1 hd
  have ev : ∀ᶠ x in 𝓝[>] τ, 0 < slope f τ x := sl.2.eventually (lt_mem_nhds c)
  obtain ⟨x, hx, hx'⟩ := (ev.and (Ioo_mem_nhdsGT τr)).exists
  have h1 := h x ⟨hx'.1.le, hx'.2.le⟩
  rw [slope_def_field] at hx
  have : (f x - f τ) / (x - τ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hx'.1])
  linarith

/-- below the level after contact one is in a visit -/
lemma s05_visit {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t)
    (hP : Pp a b (dens φ) t < (1 - a) / 1.17) : ∃ τ, Visit a b φ ((1 - a) / 1.17) τ t := by
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  by_cases c : ∀ r ∈ Icc t₁ t, Pp a b (dens φ) r ≤ (1 - a) / 1.17
  · exact ⟨t₁, ht, h1, h2, c⟩
  push Not at c
  obtain ⟨s, hs', ls⟩ := c
  obtain ⟨τ, τt, eτ, le⟩ := ps_last cP.neg (t := t) (c := -((1 - a) / 1.17))
    (by change -((1 - a) / 1.17) ≤ -Pp a b (dens φ) t; linarith)
    ⟨s, hs'.2, by change -Pp a b (dens φ) s ≤ -((1 - a) / 1.17); linarith⟩
  have Pτ : Pp a b (dens φ) τ = (1 - a) / 1.17 := neg_inj.1 eτ
  have Ple : ∀ r ∈ Icc τ t, Pp a b (dens φ) r ≤ (1 - a) / 1.17 := fun r hr => by
    have := le r hr
    change -((1 - a) / 1.17) ≤ -Pp a b (dens φ) r at this
    linarith
  have τt' : τ < t := lt_of_le_of_ne τt fun e => by rw [e] at Pτ; linarith
  have d := s05_right_deriv τt' (dP τ) (fun x hx => by rw [Pτ]; exact Ple x hx)
  have P0 := (adm hb hab hs p τ).P0
  have g : 1 - sl a (dens φ) τ ≤ b := by
    by_contra c
    have := mul_pos P0 (sub_pos.2 (not_le.1 c))
    linarith
  exact ⟨τ, τt, Pτ, g, Ple⟩

set_option maxHeartbeats 400000 in
/-- `q < q₁ = .442 - .16 n` below the level, after contact -/
lemma s05_q1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t)
    (hP : Pp a b (dens φ) t < (1 - a) / 1.17) : Qp a b (dens φ) t < 0.442 - 0.16 * (1 - a) := by
  obtain ⟨τ, V⟩ := s05_visit hb hab hs p h1 h2 ht hP
  have T := (s05_tilt hb hab hs ha p V).2.1
  have q5 := (s05_qK hb hab hs ha p t).2
  have Q0 := (adm hb hab hs p t).Q0
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  rw [← hn] at T hP ⊢
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  rw [← hq] at T Q0 q5 ⊢
  by_contra c
  rw [not_lt] at c
  have q4 : 0.434 ≤ q := by linarith
  have h := (T (by linarith)).2
  rw [max_eq_right (by linarith : (0.30:ℝ) ≤ q)] at h
  have h' := h.trans_lt hP
  have q40 : 0 < 40 * q := by linarith
  have l1 : 0 < 1 - q := by linarith
  rw [div_lt_iff₀ q40, ← log_lt_log_iff (exp_pos _) (mul_pos (by positivity) q40), log_exp,
    log_mul (by positivity) q40.ne'] at h'
  have h'' := mul_lt_mul_of_pos_right h' n0
  rw [div_mul_cancel₀ _ n0.ne'] at h''
  -- at `q₁`
  obtain ⟨q1, hq1⟩ : ∃ y, y = 0.442 - 0.16 * n := ⟨_, rfl⟩
  have q10 : 0.434 ≤ q1 := by linarith
  have q1q : q1 ≤ q := by linarith
  have lhs : 0.581 + log (1 - q1) < 0.287 * n := by
    have t := log_le_sub_one_of_pos (show 0 < (1 - q1) / 0.558 by apply div_pos <;> linarith)
    rw [log_div (by linarith) (by norm_num)] at t
    have l : log 0.558 ≤ -0.5833 := by
      have e : log (0.558:ℝ) = log (1 - 0.442) := by norm_num
      have h := (s05_lg (x := 0.442) (by norm_num) (by norm_num) 12).2
      norm_num [Finset.sum_range_succ] at h e ⊢; linarith
    have e : (1 - q1) / 0.558 - 1 = 0.16 / 0.558 * n := by rw [hq1]; ring
    have : 0.16 / 0.558 * n ≤ 0.2868 * n := mul_le_mul_of_nonneg_right (by norm_num) n0.le
    linarith
  have rhs : log (40 * q1 * n / 1.17) ≤ -0.29 := by
    have m : 40 * q1 * n / 1.17 ≤ 40 * 0.434 * 0.05 / 1.17 := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have := mul_nonneg (sub_nonneg.2 n1) (show 0 ≤ 0.434 - 0.16 * n by linarith)
      rw [hq1]; nlinarith
    have p0 : 0 < 40 * q1 * n / 1.17 := by
      have : 0 < q1 := by linarith
      positivity
    refine (log_le_log p0 m).trans ?_
    have e : log (40 * 0.434 * 0.05 / 1.17) = log (1 - 0.302 / 1.17) := by norm_num
    have h := (s05_lg (x := 0.302/1.17) (by norm_num) (by norm_num) 8).2
    norm_num [Finset.sum_range_succ] at h e ⊢; linarith
  -- from `q₁` to `q`
  have mono : log (1 - q) + n * log (40 * q) ≤ log (1 - q1) + n * log (40 * q1) := by
    have t1 := log_le_sub_one_of_pos (show 0 < (1 - q) / (1 - q1) by apply div_pos <;> linarith)
    rw [log_div l1.ne' (by linarith)] at t1
    have t2 := log_le_sub_one_of_pos (show 0 < q / q1 by apply div_pos <;> linarith)
    rw [log_div Q0.ne' (by linarith)] at t2
    have t3 := mul_le_mul_of_nonneg_left t2 n0.le
    have e1 : (1 - q) / (1 - q1) - 1 = -((q - q1) / (1 - q1)) := by
      have : 1 - q1 ≠ 0 := by linarith
      field_simp; ring
    have e2 : n * (q / q1 - 1) = n / q1 * (q - q1) := by
      have : q1 ≠ 0 := by linarith
      field_simp
    have c1 : n / q1 * (q - q1) ≤ (q - q1) / (1 - q1) := by
      rw [div_eq_mul_one_div (q - q1), mul_comm (q - q1)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 q1q)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ 1 - q1 by linarith)
      linarith
    rw [log_mul (by norm_num) Q0.ne', log_mul (by norm_num) (by linarith : q1 ≠ 0)]
    linarith
  have e : log (40 * q1 * n / 1.17) = log (40 * q1) + log (n / 1.17) := by
    rw [mul_div_assoc, log_mul (by linarith) (by positivity)]
  have t := mul_le_mul_of_nonneg_left rhs n0.le
  rw [e] at t
  linarith

set_option maxHeartbeats 400000 in
/-- `q < Z = .442 - .12 n` everywhere after contact -/
lemma s05_qZ {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t) :
    Qp a b (dens φ) t < 0.442 - 0.12 * (1 - a) := by
  have qa := (s05_arrive hb hab hs ha p h1 h2).1
  have asc := s05_ascent_end hb hab hs ha p
  have q1' := fun r (hr : t₁ ≤ r) (hP : Pp a b (dens φ) r < (1 - a) / 1.17) => s05_q1 hb hab hs ha p h1 h2 hr hP
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have dQ : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (n - sl b (dens φ) r)) r :=
    fun r => by rw [hn]; exact (PQ_deriv hb hab hs p r).2.1
  have cQ : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (dQ r).continuousAt
  rw [← hn] at h1 q1' ⊢
  obtain ⟨q1, hq1⟩ : ∃ y, y = 0.442 - 0.16 * n := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ y, y = 0.442 - 0.12 * n := ⟨_, rfl⟩
  rw [← hq1] at q1'
  rw [← hZ]
  have q1Z : q1 < Z := by linarith
  have qa6 : Qp a b (dens φ) t₁ < 0.06 := by
    refine lt_of_le_of_lt qa ?_
    rw [div_lt_iff₀ (by linarith)]; linarith
  by_contra hZt
  rw [not_lt] at hZt
  -- first hit of `Z`, then the last hit of `q₁`
  obtain ⟨σ, hσ, eσ, leσ⟩ := ps_first cQ ht (M := Z) (by linarith) hZt
  obtain ⟨τ, τσ, eτ, geτ⟩ := ps_last cQ (t := σ) (c := q1) (by linarith) ⟨t₁, hσ.1, by linarith⟩
  have t1τ : t₁ ≤ τ := by
    by_contra c
    have := geτ t₁ ⟨(not_le.1 c).le, hσ.1⟩
    linarith
  have τσ' : τ < σ := lt_of_le_of_ne τσ fun e => by rw [e] at eτ; linarith
  have Pge : ∀ r ∈ Icc τ σ, n / 1.17 ≤ Pp a b (dens φ) r := by
    intro r hr
    by_contra c
    have := q1' r (t1τ.trans hr.1) (not_le.1 c)
    have := geτ r hr
    linarith
  -- at `σ`, `w ≤ n`
  have wσ : sl b (dens φ) σ ≤ n := by
    have t1σ : t₁ < σ := lt_of_le_of_lt t1τ τσ'
    have d := s05_left_deriv t1σ (dQ σ) (fun x hx => by rw [eσ]; exact leσ x hx)
    have Q0 := (adm hb hab hs p σ).Q0
    by_contra c
    have := mul_neg_of_pos_of_neg Q0 (sub_neg.2 (not_le.1 c))
    linarith
  -- `W(P) = P (2P)^{b/m}`
  have m0 : 0 < 1 - b := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun x => x ^ (1 / (1 - b)) * 2 ^ (b / (1 - b)) := ⟨_, rfl⟩
  have Wpos : ∀ x : ℝ, 0 < x → 0 < W x := fun x x0 => by
    rw [hW]; exact mul_pos (rpow_pos_of_pos x0 _) (rpow_pos_of_pos two_pos _)
  have Wmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → W x ≤ W y := fun x y x0 xy => by
    rw [hW]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow x0 xy (div_nonneg zero_le_one m0.le)) (rpow_nonneg zero_le_two _)
  have Ww : ∀ r, W (Pp a b (dens φ) r) ≤ sl b (dens φ) r := fun r => by
    have A := adm hb hab hs p r
    have P0 := A.P0
    have h := A.Pw
    rw [mul_rpow zero_le_two P0.le] at h
    have e : Pp a b (dens φ) r ^ (1 / (1 - b)) = Pp a b (dens φ) r * Pp a b (dens φ) r ^ (b / (1 - b)) := by
      rw [show 1 / (1 - b) = 1 + b / (1 - b) by have := m0.ne'; field_simp; ring, rpow_add P0, rpow_one]
    have e2 : W (Pp a b (dens φ) r) = Pp a b (dens φ) r * (2 ^ (b / (1 - b)) * Pp a b (dens φ) r ^ (b / (1 - b))) := by
      rw [hW]; simp only []; rw [e]; ring
    rw [e2]; exact h
  -- `p_c`
  obtain ⟨pc, hpc⟩ : ∃ y, y = n ^ (1 - b) / 2 ^ b := ⟨_, rfl⟩
  have Pσ : Pp a b (dens φ) σ ≤ pc := by
    have A := adm hb hab hs p σ
    rw [hpc, le_div_iff₀ (rpow_pos_of_pos two_pos _)]
    have h := rpow_le_rpow (Wpos _ A.P0).le ((Ww σ).trans wσ) m0.le
    rw [hW] at h
    simp only [] at h
    rw [mul_rpow (rpow_nonneg A.P0.le _) (rpow_nonneg zero_le_two _), ← rpow_mul A.P0.le, ← rpow_mul zero_le_two,
      one_div_mul_cancel m0.ne', rpow_one, div_mul_cancel₀ _ m0.ne'] at h
    exact h
  have pc057 : pc ≤ 0.059 := by
    have e : n ^ (1 - b) = n * n ^ (-b) := by
      rw [show 1 - b = 1 + -b by ring, rpow_add n0, rpow_one]
    have nb : n ^ (-b) ≤ 20 ^ (0.05:ℝ) := by
      rw [rpow_neg n0.le, ← inv_rpow n0.le]
      have h : n⁻¹ ^ b ≤ n⁻¹ ^ n :=
        rpow_le_rpow_of_exponent_le ((one_le_inv₀ n0).2 (by linarith)) bn.le
      refine h.trans ?_
      rw [rpow_def_of_pos (inv_pos.2 n0), rpow_def_of_pos (by norm_num), exp_le_exp, log_inv]
      have x := s05_xlog (x := n) (y := 0.05) n0 (by norm_num)
      have l : log (0.05:ℝ) = -log 20 := by rw [← log_inv]; norm_num
      have l20 : 1 ≤ log 20 := by
        rw [le_log_iff_exp_le (by norm_num)]
        exact exp_one_lt_d9.le.trans (by norm_num)
      have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ log 20 - 1 by linarith)
      rw [l] at x
      linarith
    have n20 : (20:ℝ) ^ (0.05:ℝ) ≤ 1.17 := by
      have e : (0.05:ℝ) = ((20:ℕ):ℝ)⁻¹ := by norm_num
      rw [e, rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), rpow_natCast]
      norm_num
    have h1 : n ^ (1 - b) ≤ n * 1.17 := by
      rw [e]; exact mul_le_mul_of_nonneg_left (nb.trans n20) n0.le
    have h2 : (1:ℝ) ≤ 2 ^ b := one_le_rpow one_le_two hb.le
    rw [hpc, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 0.059 by norm_num)
    linarith
  -- `g - b > .58` where `P ≤ p_c`
  have gb : ∀ r ∈ Icc τ σ, Pp a b (dens φ) r ≤ pc → 0.58 < 1 - sl a (dens φ) r - b := by
    intro r hr Pr'
    have A := adm hb hab hs p r
    have qr : q1 ≤ Qp a b (dens φ) r := geτ r hr
    have t1r : t₁ ≤ r := t1τ.trans hr.1
    have qZ : Qp a b (dens φ) r ≤ Z := leσ r ⟨t1r, hr.2⟩
    have w : sl b (dens φ) r ≤ 0.07 := by
      have := (asc r).2
      linarith
    have Mn : Mt (dens φ) 1 r ^ (1 - a) ≤ 1.072 := by
      have h1' : Mt (dens φ) 1 r ^ (1 - a) ≤ (4:ℝ) ^ (1 - a) := rpow_le_rpow A.M0.le A.M4 (by linarith)
      refine h1'.trans ((rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.05 by linarith)).trans ?_)
      have e : (0.05:ℝ) = ((20:ℕ):ℝ)⁻¹ := by norm_num
      rw [e, rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), rpow_natCast]
      norm_num
    have I1 := A.I1
    have g0 : 0 ≤ 1 - sl a (dens φ) r := by linarith [A.u1]
    have h := I1.trans (mul_le_mul_of_nonneg_right Mn g0)
    by_contra c
    rw [not_lt] at c
    have gu : 1 - sl a (dens φ) r ≤ 0.63 := by linarith
    have q4 : 0.434 ≤ Qp a b (dens φ) r := by linarith
    have q2 : Qp a b (dens φ) r ≤ 0.442 := by linarith
    have l1 : Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1.072 - Qp a b (dens φ) r) := by
      linarith
    have l2 : 0.434 * 0.93 ≤ Qp a b (dens φ) r * (1 - sl b (dens φ) r) :=
      mul_le_mul q4 (by linarith) (by norm_num) A.Q0.le
    have l3 : (1 - sl a (dens φ) r) * (1.072 - Qp a b (dens φ) r) ≤ 0.63 * 0.638 :=
      mul_le_mul gu (by linarith) (by linarith) (by norm_num)
    linarith
  -- so `P ≤ p_c` throughout the passage
  have Pc : ∀ r ∈ Icc τ σ, Pp a b (dens φ) r ≤ pc := by
    intro r hr
    by_contra c
    rw [not_le] at c
    have rσ : r < σ := lt_of_le_of_ne hr.2 fun e => by rw [e] at c; linarith
    obtain ⟨x, hx, xpc⟩ : ∃ x ∈ Icc r σ, Pp a b (dens φ) x < pc := by
      rcases lt_or_eq_of_le Pσ with h | h
      · exact ⟨σ, ⟨rσ.le, le_rfl⟩, h⟩
      by_contra no
      push Not at no
      have d := s05_left_deriv (f := fun y => -Pp a b (dens φ) y) rσ (dP σ).neg
        (fun y hy => by have := no y hy; linarith)
      have := gb σ ⟨τσ, le_rfl⟩ Pσ
      have := mul_pos (adm hb hab hs p σ).P0 (show 0 < 1 - sl a (dens φ) σ - b by linarith)
      linarith
    have rx : r < x := lt_of_le_of_ne hx.1 fun e => by rw [← e] at xpc; linarith
    obtain ⟨s, sx, es, ge⟩ := ps_last cP.neg (t := x) (c := -pc)
      (by change -pc ≤ -Pp a b (dens φ) x; linarith)
      ⟨r, hx.1, by change -Pp a b (dens φ) r ≤ -pc; linarith⟩
    have Ps : Pp a b (dens φ) s = pc := neg_inj.1 es
    have rs : r < s := by
      by_contra c'
      have := ge r ⟨not_lt.1 c', hx.1⟩
      change -pc ≤ -Pp a b (dens φ) r at this
      linarith
    have sx' : s < x := lt_of_le_of_ne sx fun e => by rw [e] at Ps; linarith
    have d := s05_right_deriv sx' (dP s) (fun y hy => by
      have := ge y hy
      change -pc ≤ -Pp a b (dens φ) y at this
      rw [Ps]; linarith)
    have := gb s ⟨hr.1.trans rs.le, sx.trans hx.2⟩ Ps.le
    have := mul_pos (adm hb hab hs p s).P0 (show 0 < 1 - sl a (dens φ) s - b by linarith)
    linarith
  have Pm : ∀ r r' : ℝ, τ ≤ r → r ≤ r' → r' ≤ σ → Pp a b (dens φ) r ≤ Pp a b (dens φ) r' := by
    intro r r' h1 h2 h3
    have m : MonotoneOn (Pp a b (dens φ)) (Icc τ σ) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cP.continuousOn
        (fun y _ => (dP y).hasDerivWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      have := gb y hy' (Pc y hy')
      exact mul_nonneg (adm hb hab hs p y).P0.le (by linarith)
    exact m ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  -- `q` does not grow once `W ≥ n`
  have qdown : ∀ r ∈ Icc τ σ, n ≤ W (Pp a b (dens φ) r) → Qp a b (dens φ) σ ≤ Qp a b (dens φ) r := by
    intro r hr hW'
    have anti : AntitoneOn (Qp a b (dens φ)) (Icc r σ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cQ.continuousOn
        (fun y _ => (dQ y).hasDerivWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      have m := Pm r y hr.1 hy'.1 hy'.2
      have w := (Wmono _ _ (adm hb hab hs p r).P0.le m).trans (Ww y)
      exact mul_nonpos_of_nonneg_of_nonpos (adm hb hab hs p y).Q0.le (by linarith)
    exact anti ⟨le_rfl, hr.2⟩ ⟨hr.2, le_rfl⟩ hr.2
  have Wτ : W (Pp a b (dens φ) τ) ≤ n := by
    by_contra c
    have := qdown τ ⟨le_rfl, τσ⟩ (not_le.1 c).le
    linarith
  have cW : Continuous fun r => W (Pp a b (dens φ) r) := by
    rw [hW]
    exact (cP.rpow_const fun _ => Or.inr (div_nonneg zero_le_one m0.le)).mul continuous_const
  obtain ⟨s, hs', Ws, qs⟩ : ∃ s ∈ Icc τ σ, W (Pp a b (dens φ) s) ≤ n ∧ Qp a b (dens φ) σ ≤ Qp a b (dens φ) s := by
    rcases le_total (W (Pp a b (dens φ) σ)) n with h | h
    · exact ⟨σ, ⟨τσ, le_rfl⟩, h, le_rfl⟩
    obtain ⟨s, hs', es⟩ := intermediate_value_Icc τσ cW.continuousOn ⟨Wτ, h⟩
    exact ⟨s, hs', es.le, qdown s hs' es.ge⟩
  -- integrate `n - W(P)`
  have Wd : ∀ r, HasDerivAt (fun r => W (Pp a b (dens φ) r))
      (W (Pp a b (dens φ) r) * ((1 - sl a (dens φ) r - b) / (1 - b))) r := by
    intro r
    have P0 := (adm hb hab hs p r).P0
    have h := ((dP r).rpow_const (p := 1 / (1 - b)) (Or.inl P0.ne')).mul_const (2 ^ (b / (1 - b)))
    rw [hW]
    refine h.congr_deriv ?_
    rw [rpow_sub_one P0.ne']
    field_simp
  have anti : AntitoneOn (fun r => log (Qp a b (dens φ) r) - (n * log (Pp a b (dens φ) r)
      - (1 - b) * W (Pp a b (dens φ) r)) / 0.58) (Icc τ s) := by
    have d : ∀ r, HasDerivAt (fun r => log (Qp a b (dens φ) r) - (n * log (Pp a b (dens φ) r)
        - (1 - b) * W (Pp a b (dens φ) r)) / 0.58)
        ((n - sl b (dens φ) r) - (n - W (Pp a b (dens φ) r)) * (1 - sl a (dens φ) r - b) / 0.58) r := by
      intro r
      have P0 := (adm hb hab hs p r).P0
      have Q0 := (adm hb hab hs p r).Q0
      have h := ((dQ r).log Q0.ne').sub (((((dP r).log P0.ne').const_mul n).sub ((Wd r).const_mul (1 - b))).div_const 0.58)
      refine h.congr_deriv ?_
      have := P0.ne'
      have := Q0.ne'
      have := m0.ne'
      field_simp
      try ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => (d r).hasDerivWithinAt) fun r hr => ?_
    have hr' := interior_subset hr
    have rm : r ∈ Icc τ σ := ⟨hr'.1, hr'.2.trans hs'.2⟩
    have g := gb r rm (Pc r rm)
    have Wn : W (Pp a b (dens φ) r) ≤ n :=
      (Wmono _ _ (adm hb hab hs p r).P0.le (Pm r s hr'.1 hr'.2 hs'.2)).trans Ws
    have h1 : n - W (Pp a b (dens φ) r) ≤ (n - W (Pp a b (dens φ) r)) * (1 - sl a (dens φ) r - b) / 0.58 := by
      rw [le_div_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left g.le (by linarith)
    linarith [Ww r]
  have key := anti ⟨le_rfl, hs'.1⟩ ⟨hs'.1, le_rfl⟩ hs'.1
  -- the value of the integral
  have Pτ := Pge τ ⟨le_rfl, τσ⟩
  have p0 : 0 < n / 1.17 := by positivity
  obtain ⟨j, hj⟩ : ∃ j, j = W (Pp a b (dens φ) τ) / n := ⟨_, rfl⟩
  have j1 : j ≤ 1 := by rw [hj, div_le_one n0]; exact Wτ
  have Wp : 0.74 * n ≤ W (n / 1.17) := by
    have e : W (n / 1.17) = n / 1.17 * (2 * (n / 1.17)) ^ (b / (1 - b)) := by
      have e1 : 1 / (1 - b) = 1 + b / (1 - b) := by field_simp; ring
      rw [hW]
      simp only []
      rw [e1, rpow_add p0, rpow_one, mul_rpow zero_le_two p0.le]
      ring
    have h : 0.866 ≤ (2 * (n / 1.17)) ^ (b / (1 - b)) := by
      have x0 : 0 < 2 * (n / 1.17) := by positivity
      have x1 : 2 * (n / 1.17) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by norm_num)]; linarith
      have r1 : b / (1 - b) ≤ n / (1 - n) := by
        rw [div_le_div_iff₀ m0 (by linarith)]
        linarith
      refine le_trans ?_ (rpow_le_rpow_of_exponent_ge x0 x1 r1)
      rw [rpow_def_of_pos x0, ← log_le_iff_le_exp (by norm_num)]
      have L : -2.46 ≤ log (0.1 / 1.17) ∧ log (0.1 / 1.17) + 1 ≤ 0 := by
        have e : log (0.1 / 1.17 : ℝ) = log (1 - 1 / 5) - 3 * log 2 - log (1 - -0.17) := by
          rw [log_div (by norm_num) (by norm_num), show (0.1:ℝ) = (1 - 1 / 5) / 2 ^ 3 by norm_num,
            log_div (by norm_num) (by norm_num), log_pow]
          norm_num
        have l17 : 0.156 ≤ log (1 - -0.17) ∧ log (1 - -0.17) ≤ 0.1571 := by
          have e2 : log (1 - -0.17 : ℝ) = -log (1 - 17 / 117) := by rw [← log_inv]; norm_num
          have h := s05_lg (x := 17/117) (by norm_num) (by norm_num) 8
          norm_num [Finset.sum_range_succ] at h e2 ⊢; constructor <;> linarith [h.1, h.2]
        have l8 : -0.2232 ≤ log (1 - 1 / 5) ∧ log (1 - 1 / 5) ≤ -0.2231 := by
          have h := s05_lg (x := 1/5) (by norm_num) (by norm_num) 8
          norm_num [Finset.sum_range_succ] at h ⊢; constructor <;> linarith [h.1, h.2]
        have := s05_l2
        constructor <;> linarith
      have l3 : 0.05 * log (0.1 / 1.17) ≤ n * log (2 * (n / 1.17)) := by
        have t := s05_xlog (x := n) (y := 0.05) n0 (by norm_num)
        have e1 : log (2 * (n / 1.17)) = log n + log (2 / 1.17) := by
          rw [← log_mul n0.ne' (by norm_num)]; congr 1; ring
        have e2 : log (0.1 / 1.17 : ℝ) = log 0.05 + log (2 / 1.17) := by
          rw [← log_mul (by norm_num) (by norm_num)]; norm_num
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 n1) L.2
        rw [e1, e2]
        rw [e2] at this
        linarith
      have l4 : log (0.866:ℝ) ≤ -0.1438 := by
        have e : log (0.866:ℝ) = log (1 - 0.134) := by norm_num
        have h := (s05_lg (x := 0.134) (by norm_num) (by norm_num) 6).2
        norm_num [Finset.sum_range_succ] at h e ⊢; linarith
      have e : log (2 * (n / 1.17)) * (n / (1 - n)) = n * log (2 * (n / 1.17)) / (1 - n) := by ring
      rw [e, le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right l4 (show (0:ℝ) ≤ 1 - n by linarith)
      linarith [L.1]
    rw [e]
    have := mul_le_mul_of_nonneg_left h p0.le
    have e2 : n / 1.17 * 0.866 = n * (0.866 / 1.17) := by ring
    have : n * 0.74 ≤ n * (0.866 / 1.17) := mul_le_mul_of_nonneg_left (by norm_num) n0.le
    linarith
  have j74 : 0.74 ≤ j := by
    rw [hj, le_div_iff₀ n0]
    exact Wp.trans (Wmono _ _ p0.le Pτ)
  have Ps := Pm τ s le_rfl hs'.1 hs'.2
  have Pτ0 := (adm hb hab hs p τ).P0
  have Ps0 := (adm hb hab hs p s).P0
  have lW : ∀ x : ℝ, 0 < x → (1 - b) * log (W x) = log x + b * log 2 := fun x x0 => by
    rw [hW]
    simp only []
    rw [log_mul (rpow_pos_of_pos x0 _).ne' (rpow_pos_of_pos two_pos _).ne', log_rpow x0, log_rpow two_pos]
    have := m0.ne'
    field_simp
  have psi : (n * log (Pp a b (dens φ) s) - (1 - b) * W (Pp a b (dens φ) s))
      - (n * log (Pp a b (dens φ) τ) - (1 - b) * W (Pp a b (dens φ) τ)) ≤ 0.0412 * n := by
    have e1 := lW _ Ps0
    have e2 := lW _ Pτ0
    obtain ⟨u, hu⟩ : ∃ u, u = W (Pp a b (dens φ) s) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = W (Pp a b (dens φ) τ) := ⟨_, rfl⟩
    rw [← hu] at e1 Ws ⊢
    rw [← hv] at e2 hj ⊢
    have u0 : 0 < u := hu ▸ Wpos _ Ps0
    have v0 : 0 < v := hv ▸ Wpos _ Pτ0
    have ev : v = j * n := by rw [hj, div_mul_cancel₀ _ n0.ne']
    have j0 : 0 < j := by linarith
    have t := log_le_sub_one_of_pos (div_pos u0 n0)
    rw [log_div u0.ne' n0.ne'] at t
    have tn := mul_le_mul_of_nonneg_left t n0.le
    have e3 : n * (u / n - 1) = u - n := by field_simp
    have lv : log v = log j + log n := by rw [ev, log_mul j0.ne' n0.ne']
    have lj : -log j - 1 + j ≤ 0.0412 := by
      have h := one_sub_inv_le_log_of_pos (show 0 < j / 0.74 by positivity)
      rw [log_div j0.ne' (by norm_num), inv_div] at h
      have l : -0.3012 ≤ log (0.74:ℝ) := by
        have e : log (0.74:ℝ) = log (1 - 0.26) := by norm_num
        have h := (s05_lg (x := 0.26) (by norm_num) (by norm_num) 8).1
        norm_num [Finset.sum_range_succ] at h e ⊢; linarith
      have c : j - 0.74 ≤ 1 - 0.74 / j := by
        have e : 1 - 0.74 / j = (j - 0.74) / j := by field_simp
        rw [e, le_div_iff₀ j0]
        exact mul_le_of_le_one_right (by linarith) j1
      linarith
    have diff : n * log (Pp a b (dens φ) s) - n * log (Pp a b (dens φ) τ) = (1 - b) * (n * (log u - log v)) := by
      linear_combination (-n) * e1 + n * e2
    have m1 : n * (log u - log v) - (u - v) ≤ n * (-log j - 1 + j) := by
      rw [lv, ev]
      linarith
    have m2 := mul_le_mul_of_nonneg_left m1 m0.le
    have m3 := mul_le_mul_of_nonneg_left lj n0.le
    have m4 : 0 ≤ -log j - 1 + j := by
      have := log_le_sub_one_of_pos j0
      linarith
    have m5 : (1 - b) * (n * (-log j - 1 + j)) ≤ 1 * (n * (-log j - 1 + j)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg n0.le m4)
    linarith
  -- contradiction
  have Qσ0 := (adm hb hab hs p σ).Q0
  have Qs0 := (adm hb hab hs p s).Q0
  have l1 := log_le_log Qσ0 qs
  rw [eσ] at l1
  simp only [] at key
  rw [eτ] at key
  have q10 : 0 < q1 := by linarith
  have Z0 : 0 < Z := by linarith
  have low : 0.09 * n ≤ log Z - log q1 := by
    have h := one_sub_inv_le_log_of_pos (div_pos Z0 q10)
    rw [log_div Z0.ne' q10.ne', inv_div] at h
    have e : 1 - q1 / Z = 0.04 * n / Z := by
      have := Z0.ne'
      field_simp
      rw [hq1, hZ]; ring
    have : 0.09 * n ≤ 0.04 * n / Z := by
      rw [le_div_iff₀ Z0]
      have := mul_le_mul_of_nonneg_left (show Z ≤ 0.442 by linarith) (show 0 ≤ 0.09 * n by linarith)
      linarith
    linarith
  have psi' := div_le_div_of_nonneg_right psi (show (0:ℝ) ≤ 0.58 by norm_num)
  rw [sub_div] at psi'
  have e : 0.0412 * n / 0.58 = n * (0.0412 / 0.58) := by ring
  have : n * (0.0412 / 0.58) ≤ n * 0.072 := mul_le_mul_of_nonneg_left (by norm_num) n0.le
  linarith
end
end Smol1
