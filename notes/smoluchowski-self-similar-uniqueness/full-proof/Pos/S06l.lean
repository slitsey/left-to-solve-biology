import Pos.S06k
/-! S06, part l: return height and (4). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- after contact `q < .432` -/
lemma s06_return {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (P0 : Pp a b (dens φ) t₀ = 0.80 * (1 - a)) (g0 : 1 - sl a (dens φ) t₀ ≤ b)
    (tt : t₀ ≤ t) : Qp a b (dens φ) t < 0.432 := by
  by_contra hc
  push Not at hc
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have m0 : 0 < 1 - b := by linarith
  set ν := dens φ with hν
  set P := Pp a b ν with hP
  set q := Qp a b ν with hq
  set u := sl a ν with hu
  set w := sl b ν with hw
  have dP : ∀ r, HasDerivAt P (P r * (1 - u r - b)) r := fun r => (PQ_deriv hb hab hs p r).1
  have dq : ∀ r, HasDerivAt q (q r * (1 - a - w r)) r := fun r => (PQ_deriv hb hab hs p r).2.1
  have cP : Continuous P := continuous_iff_continuousAt.2 fun r => (dP r).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun r => (dq r).continuousAt
  have cw : Continuous w := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    obtain ⟨d, hd, _⟩ := ps_dw hb hab hs p r
    exact hd.continuousAt
  have H := fun r => adm hb hab hs p r
  have arr := (s06_arrive hb hab hs p ha ha' t₀ P0 g0).1
  rw [← hν, ← hq] at arr
  obtain ⟨τ2, hτ2, q2, le2⟩ := ps_first cq (M := 0.432) tt (by linarith) hc
  obtain ⟨τ1, h12, q1, ge1⟩ := ps_last cq (t := τ2) (c := 0.428) (by rw [q2]; norm_num)
    ⟨t₀, hτ2.1, by linarith⟩
  have t01 : t₀ < τ1 := by
    by_contra h
    push Not at h
    have := ge1 t₀ ⟨h, hτ2.1⟩
    linarith
  have t12 : τ1 < τ2 := lt_of_le_of_ne h12 (fun h => by rw [h] at q1; linarith)
  -- `P ≥ p_*` on the passage
  have Pge : ∀ r ∈ Icc τ1 τ2, 0.80 * (1 - a) ≤ P r := by
    intro r hr
    by_contra h
    push Not at h
    obtain ⟨t₁, _, V⟩ := ps_visit hb hab hs p (s := t₀) (t := r) (L := 0.80 * (1 - a))
      (le_trans t01.le hr.1) (by rw [← hν, ← hP, P0]) h
    have h1 := (s06_low hb hab hs p ha ha' V).1
    have h2 := ge1 r hr
    rw [← hν, ← hq] at h1
    linarith
  -- at the first hit, `w ≤ n`
  have wn : w τ2 ≤ 1 - a := by
    by_contra h
    push Not at h
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 cw.continuousAt (w τ2 - (1 - a)) (sub_pos.2 h)
    set l := max τ1 (τ2 - δ / 2) with hl
    have lt2 : l < τ2 := max_lt t12 (by linarith)
    have an : StrictAntiOn q (Icc l τ2) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cq.continuousOn (fun r hr => ?_)
      rw [interior_Icc] at hr
      rw [(dq r).deriv]
      refine mul_neg_of_pos_of_neg (H r).Q0 ?_
      have h1 : τ2 - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
      have h2 : dist r τ2 < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hr.2]
      have h3 := hδ h2
      rw [Real.dist_eq] at h3
      have h4 := (abs_lt.1 h3).1
      linarith
    have h1 := an (left_mem_Icc.2 lt2.le) (right_mem_Icc.2 lt2.le) lt2
    have h2 := le2 l ⟨le_trans t01.le (le_max_left _ _), lt2.le⟩
    linarith
  -- so `P < .069` there
  have bm : b / (1 - b) ≤ 0.064 := by rw [div_le_iff₀ m0]; linarith
  have bm0 : 0 ≤ b / (1 - b) := div_nonneg hb.le m0.le
  have P069 : P τ2 < 0.069 := by
    by_contra h
    push Not at h
    have h1 : (0.138:ℝ) ^ (0.064:ℝ) ≤ (2 * P τ2) ^ (b / (1 - b)) := by
      refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) bm).trans ?_
      exact rpow_le_rpow (by norm_num) (by linarith) bm0
    have h2 : 0.875 ≤ (0.138:ℝ) ^ (0.064:ℝ) := by
      have e : (0.138:ℝ) ^ (0.064:ℝ) = ((0.138:ℝ) ^ (8:ℕ)) ^ ((1:ℝ)/125) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have e2 : (0.875:ℝ) = ((0.875:ℝ) ^ (125:ℕ)) ^ ((1:ℝ)/125) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [e, e2]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h3 := mul_le_mul h (h2.trans h1) (by norm_num) (H τ2).P0.le
    have h4 : P τ2 * (2 * P τ2) ^ (b / (1 - b)) ≤ w τ2 := (H τ2).Pw
    linarith
  -- the slope bound on `P ≤ .069`
  have gb : ∀ r ∈ Icc τ1 τ2, P r ≤ 0.069 → 0.52 ≤ 1 - u r - b := by
    intro r hr hPr
    have past := s06_past hb hab hs p ha ha' r
    rw [← hν, ← hw, ← hP] at past
    have past' : w r ≤ 1.25 * P r := past
    have g0 : 0 < 1 - u r := sub_pos.2 (H r).u1
    have wu : w r ≤ u r := (H r).wu
    have slope := s06_slope (t := r) hb hab hs p
    rw [← hν, ← hq, ← hu, ← hw] at slope
    have M0 : 0 < Mt ν 1 r := (H r).M0
    set M := Mt ν 1 r with hM
    have l9 : 0.913 ≤ 1 - w r := by linarith
    have M219 : M ≤ 2.2 := by
      have h := slope.2
      have := mul_le_mul_of_nonneg_left (show 0.913 ≤ (1 - u r) + (1 - w r) by linarith) M0.le
      linarith
    have Mn : M ^ (1 - a) ≤ 1.06 := by
      have h1 : M ^ (1 - a) ≤ (2.2:ℝ) ^ (1 - a) := rpow_le_rpow M0.le M219 nn.le
      have h2 : (2.2:ℝ) ^ (1 - a) ≤ (2.2:ℝ) ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) n1
      have e : (2.2:ℝ) ^ (0.06:ℝ) = ((2.2:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have e2 : (1.06:ℝ) = ((1.06:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have h3 : (2.2:ℝ) ^ (0.06:ℝ) ≤ 1.06 := by
        rw [e, e2]; exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      exact h1.trans (h2.trans h3)
    have q428 := ge1 r hr
    have h := slope.1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
    have h1 : 0.428 * ((1 - u r) + (1 - w r)) ≤ q r * ((1 - u r) + (1 - w r)) :=
      mul_le_mul_of_nonneg_right q428 (by linarith)
    linarith
  -- `P ≤ P(τ₂)` on the passage
  have mono : ∀ s ∈ Icc τ1 τ2, (∀ r ∈ Icc s τ2, P r ≤ 0.069) → MonotoneOn P (Icc s τ2) := by
    intro s hs' h
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cP.continuousOn
      (fun r _ => (dP r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
    have hr' := interior_subset hr
    rw [(dP r).deriv]
    have := gb r ⟨hs'.1.trans hr'.1, hr'.2⟩ (h r hr')
    exact mul_nonneg (H r).P0.le (by linarith)
  have small : ∀ r ∈ Icc τ1 τ2, P r ≤ 0.069 := by
    intro r hr
    by_contra h
    push Not at h
    obtain ⟨τ, h1, h2, h3⟩ := ps_last (f := fun x => -P x) cP.neg (t := τ2) (c := -0.069)
      (by linarith) ⟨r, hr.2, by linarith⟩
    have rτ : r < τ := by
      by_contra c
      push Not at c
      have := h3 r ⟨c, hr.2⟩
      linarith
    have m := mono τ ⟨hr.1.trans rτ.le, h1⟩ (fun x hx => by have := h3 x hx; linarith)
    have := m (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) h1
    linarith
  have Ple : ∀ r ∈ Icc τ1 τ2, P r ≤ P τ2 := by
    intro r hr
    have m := mono τ1 (left_mem_Icc.2 h12) small
    exact m hr (right_mem_Icc.2 h12) hr.2
  -- integrate `q'/q ≤ n - W(P)`
  set W : ℝ → ℝ := fun y => y * (2 * y) ^ (b / (1 - b)) with hW
  have Wmono : ∀ x y : ℝ, 0 < x → x ≤ y → W x ≤ W y := by
    intro x y x0 xy
    exact mul_le_mul xy (rpow_le_rpow (by linarith) (by linarith) bm0) (rpow_nonneg (by linarith) _) (by linarith)
  have Wn : ∀ r ∈ Icc τ1 τ2, W (P r) ≤ 1 - a := fun r hr =>
    (Wmono _ _ (H r).P0 (Ple r hr)).trans (le_trans (H τ2).Pw wn)
  set F : ℝ → ℝ := fun r => log (q r) - ((1 - a) * log (P r) - (1 - b) * W (P r)) / 0.52 with hF
  have dF : ∀ r, HasDerivAt F ((1 - a - w r) - (1 - a - W (P r)) * (1 - u r - b) / 0.52) r := by
    intro r
    have Pr0 : 0 < P r := (H r).P0
    have qr0 : 0 < q r := (H r).Q0
    have d2P := (dP r).const_mul 2
    have dr := d2P.rpow_const (p := b / (1 - b)) (Or.inl (by linarith : (2 * P r) ≠ 0))
    have dW := (dP r).mul dr
    have h := ((dq r).log qr0.ne').sub
      (((((dP r).log Pr0.ne').const_mul (1 - a)).sub (dW.const_mul (1 - b))).div_const 0.52)
    refine h.congr_deriv ?_
    have e : (2 * P r) ^ (b / (1 - b) - 1) = (2 * P r) ^ (b / (1 - b)) / (2 * P r) := by
      rw [rpow_sub (by linarith), rpow_one]
    rw [e, hW]
    have := Pr0.ne'
    have := qr0.ne'
    have := m0.ne'
    simp only
    field_simp
    ring
  have an : AntitoneOn F (Icc τ1 τ2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun r _ => (dF r).continuousAt.continuousWithinAt)
      (fun r _ => (dF r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
    have hr' := interior_subset hr
    rw [(dF r).deriv]
    have h1 : W (P r) ≤ w r := (H r).Pw
    have h2 := Wn r hr'
    have h3 := gb r hr' (small r hr')
    have h4 : (1 - a - W (P r)) ≤ (1 - a - W (P r)) * (1 - u r - b) / 0.52 := by
      rw [le_div_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have key := an (left_mem_Icc.2 h12) (right_mem_Icc.2 h12) h12
  simp only [hF, q1, q2] at key
  set p0 : ℝ := 0.80 * (1 - a) with hp0
  have p00 : 0 < p0 := by rw [hp0]; linarith
  set n := 1 - a with hn
  have P1 : p0 ≤ P τ1 := Pge τ1 (left_mem_Icc.2 h12)
  have P12 : P τ1 ≤ P τ2 := Ple τ1 (left_mem_Icc.2 h12)
  have P20 : 0 < P τ2 := (H τ2).P0
  have P10 : 0 < P τ1 := (H τ1).P0
  have Wp0 : 0 < W p0 := mul_pos p00 (rpow_pos_of_pos (by linarith) _)
  have W20 : 0 < W (P τ2) := mul_pos P20 (rpow_pos_of_pos (by linarith) _)
  -- `H(y) = n log y - m W(y)` increases
  have Hm : n * log p0 - (1 - b) * W p0 ≤ n * log (P τ1) - (1 - b) * W (P τ1) := by
    have Wn1 := Wn τ1 (left_mem_Icc.2 h12)
    have eW : ∀ y : ℝ, 0 < y → log (W y) = (log y) / (1 - b) + b / (1 - b) * log 2 := by
      intro y y0
      have e : W y = y * (2 * y) ^ (b / (1 - b)) := rfl
      rw [e, log_mul y0.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
        log_mul (by norm_num) y0.ne']
      field_simp; ring
    have W10 : 0 < W (P τ1) := mul_pos P10 (rpow_pos_of_pos (by linarith) _)
    have h1 := log_le_sub_one_of_pos (div_pos Wp0 W10)
    rw [log_div Wp0.ne' W10.ne', eW _ p00, eW _ P10] at h1
    have e : log p0 / (1 - b) + b / (1 - b) * log 2 - (log (P τ1) / (1 - b) + b / (1 - b) * log 2)
        = (log p0 - log (P τ1)) / (1 - b) := by ring
    rw [e, div_le_iff₀ m0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 nn.le
    have h3 : n * ((W p0 / W (P τ1) - 1) * (1 - b)) ≤ (1 - b) * (W p0 - W (P τ1)) := by
      have c : n / W (P τ1) ≥ 1 := by rw [ge_iff_le, le_div_iff₀ W10]; linarith
      have d : W p0 - W (P τ1) ≤ 0 := sub_nonpos.2 (Wmono _ _ p00 P1)
      have e : n * ((W p0 / W (P τ1) - 1) * (1 - b)) = n / W (P τ1) * ((1 - b) * (W p0 - W (P τ1))) := by
        have := W10.ne'
        field_simp
      rw [e]
      have := mul_le_mul_of_nonpos_right c (mul_nonpos_of_nonneg_of_nonpos m0.le d)
      linarith
    linarith
  set j := W p0 / n with hj
  have j0 : 0 < j := div_pos Wp0 nn
  have j1 : j ≤ 1 := by
    rw [hj, div_le_one nn]
    exact (Wmono _ _ p00 P1).trans (Wn τ1 (left_mem_Icc.2 h12))
  have j68 : 0.68 ≤ j := by
    have e : j = 0.80 * (2 * p0) ^ (b / (1 - b)) := by
      have e : W p0 = p0 * (2 * p0) ^ (b / (1 - b)) := rfl
      rw [hj, e, hp0]
      have := nn.ne'
      field_simp
    have h1 : (0.08:ℝ) ^ (0.064:ℝ) ≤ (2 * p0) ^ (b / (1 - b)) := by
      refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) bm).trans ?_
      exact rpow_le_rpow (by norm_num) (by rw [hp0]; linarith) bm0
    have h2 : 0.85 ≤ (0.08:ℝ) ^ (0.064:ℝ) := by
      have e : (0.08:ℝ) ^ (0.064:ℝ) = ((0.08:ℝ) ^ (8:ℕ)) ^ ((1:ℝ)/125) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      have e2 : (0.85:ℝ) = ((0.85:ℝ) ^ (125:ℕ)) ^ ((1:ℝ)/125) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [e, e2]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [e]; linarith
  have Hd : (n * log (P τ2) - (1 - b) * W (P τ2)) - (n * log p0 - (1 - b) * W p0) ≤ n * (1 - b) * 0.066 := by
    have eW : ∀ y : ℝ, 0 < y → log (W y) = (log y) / (1 - b) + b / (1 - b) * log 2 := by
      intro y y0
      have e : W y = y * (2 * y) ^ (b / (1 - b)) := rfl
      rw [e, log_mul y0.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
        log_mul (by norm_num) y0.ne']
      field_simp; ring
    set J := W (P τ2) / n with hJ
    have J0 : 0 < J := div_pos W20 nn
    have e1 : log (P τ2) - log p0 = (1 - b) * (log J - log j) := by
      rw [hJ, hj, log_div W20.ne' nn.ne', log_div Wp0.ne' nn.ne', eW _ P20, eW _ p00]
      field_simp; ring
    have eJ : W (P τ2) = n * J := by rw [hJ]; field_simp
    have ej : W p0 = n * j := by rw [hj]; field_simp
    have e2 : (n * log (P τ2) - (1 - b) * W (P τ2)) - (n * log p0 - (1 - b) * W p0)
        = n * (1 - b) * ((log J - J) - (log j - j)) := by
      have : n * log (P τ2) - n * log p0 = n * ((1 - b) * (log J - log j)) := by rw [← e1]; ring
      rw [eJ, ej]; linear_combination this
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg nn.le m0.le)
    have hJ1 := log_le_sub_one_of_pos J0
    have l68 : -0.38567 ≤ log (0.68:ℝ) := by
      have e : log (0.68:ℝ) = -(log (25/17)) := by
        rw [← log_inv]; norm_num
      have a := s06_lg (y := 25/17) (by norm_num)
      norm_num only at a
      linarith [a.2]
    have h := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 0.68) j0)
    rw [log_div (by norm_num) j0.ne'] at h
    have h' : 0.68 / j - 1 ≤ 0.68 - j := by
      have e : 0.68 / j - 1 = (0.68 - j) / j := by field_simp
      rw [e, div_le_iff₀ j0]
      have := mul_nonneg (sub_nonneg.2 j68) (sub_nonneg.2 j1)
      linarith
    linarith
  have l432 : 0.00925 ≤ log (0.432:ℝ) - log 0.428 := by
    have h := one_sub_inv_le_log_of_pos (x := (0.432:ℝ) / 0.428) (by norm_num)
    rw [log_div (by norm_num) (by norm_num), inv_div] at h
    have n : (0.00925:ℝ) ≤ 1 - 0.428 / 0.432 := by norm_num
    linarith
  have fin : n * (1 - b) * 0.066 ≤ 0.004 := by
    have h1 : n * (1 - b) ≤ 0.06 * 1 := mul_le_mul n1 (by linarith) m0.le (by norm_num)
    linarith
  have e : ∀ x y : ℝ, x / 0.52 - y / 0.52 = (x - y) / 0.52 := fun x y => by ring
  have h1 : log (0.432:ℝ) - log 0.428 ≤ ((n * log (P τ2) - (1 - b) * W (P τ2))
      - (n * log (P τ1) - (1 - b) * W (P τ1))) / 0.52 := by
    rw [← e]; linarith
  have h2 : ((n * log (P τ2) - (1 - b) * W (P τ2))
      - (n * log (P τ1) - (1 - b) * W (P τ1))) / 0.52 ≤ 0.004 / 0.52 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have n3 : (0.004:ℝ) / 0.52 < 0.00925 := by norm_num
  linarith
end
end Smol1
