import Pos.S05b
/-! S05, UPPER-TILT: the profile below contact, §1 and the arrival comparison. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## the profile at or below contact -/
lemma s05_below {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    (r : ℝ) (hP : Pp a b (dens φ) r ≤ (1 - a) / 1.17) :
    sl b (dens φ) r ≤ 1 - a ∧
    Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1.003 - Qp a b (dens φ) r) ∧
    (0.06 ≤ Qp a b (dens φ) r →
      Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1 - Qp a b (dens φ) r)) := by
  have H := adm hb hab hs p r
  have w117 := (s05_ascent_end hb hab hs ha p r).2
  have Mle := (ps_M1_le hb hab hs p r)
  have Mbj := (ad_L3 hb hab hs p r).2.2.2
  have I1 := H.I1
  obtain ⟨P, hPd⟩ : ∃ z, z = Pp a b (dens φ) r := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z, z = sl a (dens φ) r := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) r := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ z, z = Mt (dens φ) 1 r := ⟨_, rfl⟩
  obtain ⟨Mb, hMb⟩ : ∃ z, z = Mt (dens φ) b r := ⟨_, rfl⟩
  have M0 := H.M0
  have M4 := H.M4
  have P0 := H.P0
  have Q0 := H.Q0
  have w0 := H.w0
  have u1 := H.u1
  have wu := H.wu
  simp only [] at Mle
  rw [← hPd] at hP w117 Mle P0
  rw [← hw] at w117 Mle I1 w0 wu
  rw [← hu] at Mle I1 u1 wu
  rw [← hM] at Mle Mbj I1 M0 M4
  rw [← hMb] at Mle Mbj
  rw [← hq] at I1 Q0
  rw [← hq, ← hu, ← hw]
  have b05 : b ≤ 0.05 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have P43 : P ≤ 0.05 / 1.17 := hP.trans (by rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith)
  have wn : w ≤ 1 - a := by
    rw [le_div_iff₀ (by norm_num)] at hP; linarith
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 ≤ 1 - u := by linarith
  have four : (4:ℝ) ^ b ≤ 1.072 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) b05).trans ?_
    rw [rpow_def_of_pos (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    have l := s05_l2.2
    have h : exp (((2:ℕ):ℝ) * log 2 * 0.05) ≤ exp 0.069315 := exp_le_exp.2 (by push_cast; linarith)
    refine h.trans ?_
    have h2 := exp_bound' (x := 0.069315) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢; linarith
  have Mb72 : Mb ≤ 1.072 := Mbj.trans ((rpow_le_rpow M0.le M4 hb.le).trans four)
  have Mb0 : 0 ≤ Mb := hMb ▸ (ps_Mj_pos hb hab hs p r (j := b) (by linarith) (by linarith)).le
  obtain ⟨R, hR⟩ : ∃ z, z = (1 - u) / (1 - w) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := hR ▸ div_nonneg g0 l0.le
  have R1 : R ≤ 1 := by rw [hR, div_le_one l0]; linarith
  rw [← hR] at Mle
  have PMb : P * Mb ≤ 1.072 * P := by
    have := mul_le_mul_of_nonneg_left Mb72 P0.le; linarith
  have M46 : M ≤ 1.046 - 0.854 * R := by
    have h1 := mul_le_mul_of_nonneg_right (show P * Mb + 2 * w - 1 ≤ -0.854 by linarith) R0
    linarith
  have Mn : M ^ (1 - a) ≤ 1.003 := by
    have h1 : M ^ (1 - a) ≤ (1.046:ℝ) ^ (1 - a) := rpow_le_rpow M0.le (by linarith) n0.le
    have h2 : (1.046:ℝ) ^ (1 - a) ≤ (1.046:ℝ) ^ (0.05:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine h1.trans (h2.trans ?_)
    have l : log (1.046:ℝ) ≤ 0.046 := by
      have := log_le_sub_one_of_pos (show (0:ℝ) < 1.046 by norm_num); linarith
    have h3 := s05_Mb (x := 1.046) (b := 0.05) (y := 0.046) (by norm_num) (by norm_num) l (by norm_num) (by norm_num)
    refine h3.trans (by norm_num)
  have d0 : 0 < 2 - u - w := by linarith
  have key : ∀ N : ℝ, M ^ (1 - a) ≤ N → q * (1 - w) ≤ (1 - u) * (N - q) := by
    intro N h
    have := I1.trans (mul_le_mul_of_nonneg_right h g0)
    linarith
  have k1 := key 1.003 Mn
  refine ⟨wn, k1, fun q6 => key 1 ?_⟩
  have R6 : 0.059 ≤ R := by
    rw [hR, le_div_iff₀ l0]
    have := mul_le_mul_of_nonneg_left (show (0:ℝ) ≤ q - 0.06 by linarith) g0
    have := mul_le_mul_of_nonneg_right q6 l0.le
    linarith
  exact rpow_le_one M0.le (by linarith) n0.le

/-- a left endpoint from below forces a nonnegative derivative -/
lemma s05_left_deriv {f : ℝ → ℝ} {r τ d : ℝ} (rτ : r < τ) (hd : HasDerivAt f d τ) (h : ∀ x ∈ Icc r τ, f x ≤ f τ) : 0 ≤ d := by
  by_contra c
  push Not at c
  have sl := hasDerivAt_iff_tendsto_slope_left_right.1 hd
  have ev : ∀ᶠ x in 𝓝[<] τ, slope f τ x < 0 := sl.1.eventually (gt_mem_nhds c)
  obtain ⟨x, hx, hx'⟩ := (ev.and (Ioo_mem_nhdsLT rτ)).exists
  have h1 := h x ⟨hx'.1.le, hx'.2.le⟩
  rw [slope_def_field] at hx
  have : 0 ≤ (f x - f τ) / (x - τ) := div_nonneg_of_nonpos (by linarith) (by linarith [hx'.2])
  linarith

set_option maxHeartbeats 400000 in
/-- §1 and the arrival comparison -/
lemma s05_arrive {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ : ℝ} (hP1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (hg1 : 1 - sl a (dens φ) t₁ ≤ b) :
    Qp a b (dens φ) t₁ ≤ 1.003 * b / (a + b) ∧
    -(b * log (Qp a b (dens φ) t₁)) + a / 1.003 * Qp a b (dens φ) t₁
      ≤ s05_H2 (1 - a) b (Mx (1 - a) b) + b * (1 + log (1.36 / b)) := by
  have asc := s05_ascent_end hb hab hs ha p
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have a0 : 0 < a := by linarith
  rw [← hn] at hP1 ⊢
  obtain ⟨M0, M1⟩ := s05_M n0 n1 hb bn.le
  obtain ⟨M, hM⟩ : ∃ z, z = Mx n b := ⟨_, rfl⟩
  rw [← hM] at M0 M1 ⊢
  have PM : ∀ r, Pp a b (dens φ) r < M := fun r => by
    have := (asc r).1
    rwa [← hn, ← hM] at this
  -- the arrival value of `q`
  have q0b : Qp a b (dens φ) t₁ ≤ 1.003 * b / (a + b) := by
    have B := s05_below hb hab hs ha p t₁ (by rw [hP1, hn])
    obtain ⟨wn, k, _⟩ := B
    have Q0 := (adm hb hab hs p t₁).Q0
    rw [le_div_iff₀ (by linarith)]
    have l : a ≤ 1 - sl b (dens φ) t₁ := by linarith
    have h1 := mul_le_mul_of_nonneg_left l Q0.le
    have h2 := mul_le_mul_of_nonneg_right hg1 (show 0 ≤ 1.003 - Qp a b (dens φ) t₁ by
      have := (adm hb hab hs p t₁).wu
      have := (adm hb hab hs p t₁).u1
      have := mul_nonneg Q0.le (show 0 ≤ 1 - sl b (dens φ) t₁ by linarith)
      by_contra c
      have u0 : 0 < 1 - sl a (dens φ) t₁ := by linarith
      have := mul_neg_of_pos_of_neg u0 (not_le.1 c)
      linarith)
    linarith
  refine ⟨q0b, ?_⟩
  obtain ⟨q1, hq1⟩ : ∃ z, z = Qp a b (dens φ) t₁ := ⟨_, rfl⟩
  rw [← hq1] at q0b ⊢
  have q10 : 0 < q1 := hq1 ▸ (adm hb hab hs p t₁).Q0
  have p0 : 0 < n / 1.17 := by positivity
  have p1 : n / 1.17 < 0.1 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have H2p : 0 < s05_H2 n b (n / 1.17) := by
    have h := s05_Hdiff n0 hb p0 p1
    rw [s05_Hlo0] at h
    have e : s05_Hlo n b 0.1 - s05_H2 n b 0.1 = 0 := by unfold s05_H2; ring
    linarith
  have H2M : 0 ≤ s05_Hlo n b 0.1 ∧ s05_Hlo n b 0.1 ≤ s05_H2 n b M := by
    have h0 := s05_Hmono (b := b) n0 p0 p1.le
    rw [s05_Hlo0] at h0
    refine ⟨h0, ?_⟩
    have h := s05_H2mono (x := 0.1) (y := M) n0.le n1 hb.le le_rfl (by linarith)
    have e : s05_H2 n b 0.1 = s05_Hlo n b 0.1 := by unfold s05_H2; ring
    linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun r => Qp a b (dens φ) r * (1 - sl b (dens φ) r) := ⟨_, rfl⟩
  have Fpos : ∀ r, 0 < F r := fun r => by
    have H := adm hb hab hs p r
    rw [hF]; exact mul_pos H.Q0 (by linarith [H.wu, H.u1])
  have F1q : F t₁ ≤ q1 := by
    rw [hF, hq1]
    have H := adm hb hab hs p t₁
    exact mul_le_of_le_one_right H.Q0.le (by linarith [H.w0])
  have j1 : a / 1.003 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  have j0 : 0 ≤ a / 1.003 := by positivity
  have eL : log (b / 1.36) = -log (1.36 / b) := by rw [← log_inv, inv_div]
  by_cases big : b / 1.36 ≤ F t₁
  · have q21 : b / 1.36 ≤ q1 := big.trans F1q
    have q20 : 0 < b / 1.36 := by positivity
    have jq : a / 1.003 * q1 ≤ b := by
      have h := mul_le_mul_of_nonneg_left q0b j0
      have e : a / 1.003 * (1.003 * b / (a + b)) = a * b / (a + b) := by field_simp
      have : a * b / (a + b) ≤ b := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_pos hb hb]
      linarith
    have dec : -(b * log q1) + a / 1.003 * q1 ≤ -(b * log (b / 1.36)) + a / 1.003 * (b / 1.36) := by
      have h := one_sub_inv_le_log_of_pos (div_pos q10 q20)
      rw [log_div q10.ne' q20.ne', inv_div] at h
      have h1 := mul_le_mul_of_nonneg_left h hb.le
      have h2 : a / 1.003 * (q1 - b / 1.36) ≤ b * (1 - b / 1.36 / q1) := by
        have e : b * (1 - b / 1.36 / q1) = b / q1 * (q1 - b / 1.36) := by field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ q10).2 jq) (by linarith)
      linarith
    have e2 : a / 1.003 * (b / 1.36) ≤ b := by
      have := mul_le_mul j1 (show b / 1.36 ≤ b from div_le_self hb.le (by norm_num)) q20.le (by norm_num : (0:ℝ) ≤ 1)
      linarith
    rw [eL] at dec
    linarith [H2M.1, H2M.2]
  push Not at big
  -- the rows on the part `F ≤ b/1.36`
  have rows : ∀ r, n / 1.17 ≤ Pp a b (dens φ) r → F r ≤ b / 1.36 →
      (Pp a b (dens φ) r ≤ 0.1 → s05_Row n b (Pp a b (dens φ) r) (Qp a b (dens φ) r) (sl b (dens φ) r)
        (Pp a b (dens φ) r * Mt (dens φ) b r * (1 + (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r)))
        (1 - sl a (dens φ) r) (max n ((1 + 1.21 * b) * Pp a b (dens φ) r))) ∧
      (0.1 ≤ Pp a b (dens φ) r → s05_Row n b (Pp a b (dens φ) r) (Qp a b (dens φ) r) (sl b (dens φ) r)
        (Pp a b (dens φ) r * Mt (dens φ) b r * (1 + (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r)))
        (1 - sl a (dens φ) r) ((1 + 0.54 * b) * Pp a b (dens φ) r)) := by
    intro r hP hFr
    have H := adm hb hab hs p r
    have l0 : 0 < 1 - sl b (dens φ) r := by linarith [H.wu, H.u1]
    have g0 : 0 ≤ 1 - sl a (dens φ) r := by linarith [H.u1]
    refine s05_rows (R := (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r))
      (y := (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r) / Qp a b (dens φ) r)
      (Mb := Mt (dens φ) b r) n0 n1 hb bn hP ((PM r).le.trans M1) H.Q0 H.w0 ((asc r).2) g0
      (by rw [hF] at hFr; exact hFr) (by linarith) ?_ ?_ rfl ?_ ?_ (div_nonneg (div_nonneg g0 l0.le) H.Q0.le)
      (ps_Mj_pos hb hab hs p r (j := b) (by linarith) (by linarith)).le
    · rw [div_mul_cancel₀ _ l0.ne']
    · rw [div_mul_cancel₀ _ H.Q0.ne']
    · intro c c0 hc
      have h := ps_gF hb hab hs p r
      simp only [] at h
      rw [← hn] at h
      have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le (by linarith)
      have r1 : n / (1 - b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hc' : c ≤ Pp a b (dens φ) r ^ (n / (1 - b)) - (1 - n / (1 - b)) * Qp a b (dens φ) r := by
        have := mul_le_of_le_one_left H.Q0.le (show 1 - n / (1 - b) ≤ 1 by linarith)
        linarith
      exact (h (by linarith)).trans (one_div_le_one_div_of_le c0 hc')
    · intro q1'
      have h := ps_Mb_bd hb hab hs p r q1'
      have four : (4:ℝ) ^ b ≤ 1.072 := by
        refine (rpow_le_rpow_of_exponent_le (by norm_num) b05).trans ?_
        rw [rpow_def_of_pos (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
        have l := s05_l2.2
        have h : exp (((2:ℕ):ℝ) * log 2 * 0.05) ≤ exp 0.069315 := exp_le_exp.2 (by push_cast; linarith)
        refine h.trans ?_
        have h2 := exp_bound' (x := 0.069315) (by norm_num) (by norm_num) (n := 3) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢; linarith
      refine h.trans (rpow_le_rpow ?_ ?_ hb.le)
      · exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (rpow_nonneg (by norm_num) _) H.P0.le)) (by linarith)
      · refine div_le_div_of_nonneg_right ?_ (by linarith)
        have := mul_le_mul_of_nonneg_right four H.P0.le
        linarith
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  have dF : ∀ r, HasDerivAt F (F r * (n - Pp a b (dens φ) r * Mt (dens φ) b r
      * (1 + (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r)))) r := fun r => by
    have := ps_dF hb hab hs p r
    rw [← hn] at this
    rw [hF]; exact this
  have cF : Continuous F := continuous_iff_continuousAt.2 fun r => (dF r).continuousAt
  have above : ∀ r0 ≤ t₁, (∀ r ∈ Icc r0 t₁, F r ≤ b / 1.36) → ∀ r ∈ Icc r0 t₁, n / 1.17 ≤ Pp a b (dens φ) r := by
    intro r0 _ hFr r hr
    by_contra c
    push Not at c
    obtain ⟨τ, hτ, eτ, le⟩ := ps_first cP hr.2 c.le (by rw [hP1])
    have rτ : r < τ := lt_of_le_of_ne hτ.1 fun e => by rw [e, eτ] at c; exact lt_irrefl _ c
    have d0 := s05_left_deriv rτ (dP τ) (fun x hx => by rw [eτ]; exact le x hx)
    have hFτ := hFr τ ⟨hr.1.trans hτ.1, hτ.2⟩
    have R := (rows τ (by rw [eτ]) hFτ).1 (by rw [eτ]; exact p1.le)
    have g := R.gF
    have e : F τ = Qp a b (dens φ) τ * (1 - sl b (dens φ) τ) := by rw [hF]
    rw [← e] at g
    have e136 : (1.36:ℝ) * (b / 1.36) = b := by field_simp
    have : 1 - sl a (dens φ) τ - b < 0 := by linarith
    have := mul_neg_of_pos_of_neg (adm hb hab hs p τ).P0 this
    linarith
  have some : ∃ s ≤ t₁, b / 1.36 ≤ F s := by
    by_contra c
    push Not at c
    obtain ⟨s, st, hs'⟩ := (ps_left hb hab hs p).2 (n / 1.17 / 2) (by positivity) t₁
    have := above s st (fun r hr => (c r hr.2).le) s ⟨le_rfl, st⟩
    linarith
  obtain ⟨τ, τt, eτ, le⟩ := ps_last cF.neg (t := t₁) (c := -(b / 1.36))
    (by change -(b / 1.36) ≤ -F t₁; linarith)
    (by obtain ⟨s, st, h⟩ := some; exact ⟨s, st, by change -F s ≤ -(b / 1.36); linarith⟩)
  have Fτ : F τ = b / 1.36 := neg_inj.1 eτ
  have Fle : ∀ r ∈ Icc τ t₁, F r ≤ b / 1.36 := fun r hr => by
    have := le r hr
    change -(b / 1.36) ≤ -F r at this
    linarith
  have Pge := above τ τt Fle
  -- the quantity of (3)
  have dL : ∀ r, HasDerivAt (fun x => -(b * log (F x)) + 1.36 * F x)
      (-(b * (n - Pp a b (dens φ) r * Mt (dens φ) b r * (1 + (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r))))
        + 1.36 * (F r * (n - Pp a b (dens φ) r * Mt (dens φ) b r
          * (1 + (1 - sl a (dens φ) r) / (1 - sl b (dens φ) r))))) r := fun r => by
    have h := (((dF r).log (Fpos r).ne').const_mul b).neg.add ((dF r).const_mul 1.36)
    refine h.congr_deriv ?_
    have := (Fpos r).ne'
    field_simp
  have mono := s05_min_anti (x := τ) (y := t₁)
    (f := fun r => s05_Hlo n b (Pp a b (dens φ) r) + (-(b * log (F r)) + 1.36 * F r))
    (g := fun r => s05_H2 n b (Pp a b (dens φ) r) + (-(b * log (F r)) + 1.36 * F r)) τt
    (fun r _ => ((s05_dHlo n0 (adm hb hab hs p r).P0).comp r (dP r)).add (dL r))
    (fun r _ => ((s05_dH2 (adm hb hab hs p r).P0).comp r (dP r)).add (dL r))
    (fun r hr hfg => by
      have hr' := Ico_subset_Icc_self hr
      have P0 := (adm hb hab hs p r).P0
      have P1 : Pp a b (dens φ) r ≤ 0.1 := by
        by_contra c
        have := s05_Hdiff n0 hb (by norm_num) (not_le.1 c)
        have e : s05_Hlo n b 0.1 - s05_H2 n b 0.1 = 0 := by unfold s05_H2; ring
        linarith
      have R := (rows r (Pge r hr') (Fle r hr')).1 P1
      have D := R.der
      have e : F r = Qp a b (dens φ) r * (1 - sl b (dens φ) r) := by rw [hF]
      rw [← e] at D
      have e2 : ∀ Z g P : ℝ, 0 < P → (Z - n) / P * (P * (g - b)) = (Z - n) * (g - b) := fun Z g P h => by
        field_simp
      rw [e2 _ _ _ P0]
      linear_combination D)
    (fun r hr hfg => by
      have hr' := Ico_subset_Icc_self hr
      have P0 := (adm hb hab hs p r).P0
      have P1 : 0.1 ≤ Pp a b (dens φ) r := by
        by_contra c
        have := s05_Hdiff n0 hb P0 (not_le.1 c)
        have e : s05_Hlo n b 0.1 - s05_H2 n b 0.1 = 0 := by unfold s05_H2; ring
        linarith
      have R := (rows r (Pge r hr') (Fle r hr')).2 P1
      have D := R.der
      have e : F r = Qp a b (dens φ) r * (1 - sl b (dens φ) r) := by rw [hF]
      rw [← e] at D
      have e2 : ∀ g P : ℝ, 0 < P → (1 + 0.54 * b - n / P) * (P * (g - b)) = ((1 + 0.54 * b) * P - n) * (g - b) :=
        fun g P h => by field_simp
      rw [e2 _ _ P0]
      linear_combination D)
  have low : -(b * log (F t₁)) + 1.36 * F t₁ ≤
      min (s05_Hlo n b (Pp a b (dens φ) t₁) + (-(b * log (F t₁)) + 1.36 * F t₁))
        (s05_H2 n b (Pp a b (dens φ) t₁) + (-(b * log (F t₁)) + 1.36 * F t₁)) := by
    rw [hP1, s05_Hlo0]
    exact le_min (by linarith) (by linarith)
  have up : min (s05_Hlo n b (Pp a b (dens φ) τ) + (-(b * log (F τ)) + 1.36 * F τ))
      (s05_H2 n b (Pp a b (dens φ) τ) + (-(b * log (F τ)) + 1.36 * F τ))
      ≤ s05_H2 n b M + (-(b * log (F τ)) + 1.36 * F τ) := by
    have Pτ := Pge τ ⟨le_rfl, τt⟩
    have P0 := (adm hb hab hs p τ).P0
    rcases le_total (Pp a b (dens φ) τ) 0.1 with c | c
    · refine (min_le_left _ _).trans (add_le_add ?_ le_rfl)
      exact (s05_Hmono n0 P0 c).trans H2M.2
    · refine (min_le_right _ _).trans (add_le_add ?_ le_rfl)
      exact s05_H2mono n0.le n1 hb.le c (PM τ).le
  have tot := low.trans (mono.trans up)
  rw [Fτ, eL] at tot
  have lF : log (F t₁) ≤ log q1 := log_le_log (Fpos t₁) F1q
  have m1 := mul_le_mul_of_nonneg_left lF hb.le
  have m2 : a / 1.003 * q1 ≤ 1.36 * F t₁ := by
    have B := s05_below hb hab hs ha p t₁ (by rw [hP1, hn])
    have e : F t₁ = q1 * (1 - sl b (dens φ) t₁) := by rw [hF, hq1]
    have l : 0.95 ≤ 1 - sl b (dens φ) t₁ := by linarith [B.1]
    have h1 := mul_le_mul_of_nonneg_left l q10.le
    have h2 := mul_le_mul_of_nonneg_right j1 q10.le
    rw [e]; linarith
  have e136 : (1.36:ℝ) * (b / 1.36) = b := by field_simp
  rw [e136] at tot
  linarith

end
end Smol1
