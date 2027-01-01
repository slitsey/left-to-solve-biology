import Pos.LeftLimit13
/-! The slope bound `f' / f ≤ 1 + (a+b)/4` (CONTINUATION-SHORT 3), in integrated form. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
/-- no solution has an extremal slope above `1 + (a+b)/4` -/
lemma Lpower {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ : ℝ} (δ0 : 0 < δ)
    (F : ℝ → ℝ) (σ : ℝ) (lF : LipschitzWith C F) (bF : ∀ v, δ ≤ F v ∧ F v ≤ C)
    (eF : ∀ v, F v = Lc q * LB q F v) (big : 1 + (q.1 + q.2) / 4 < σ)
    (cmp : ∀ v t : ℝ, 0 ≤ t → F (v + t) ≤ F v * exp (σ * t)) (dF : HasDerivAt F (σ * F 0) 0) : False := by
  obtain ⟨b0, ba, hl⟩ := h
  have h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1 := ⟨b0, ba, hl⟩
  set a := q.1 with ha
  set b := q.2 with hb
  have a0 : 0 < a := b0.trans ba
  have a1 : a < 1 := by linarith only [hl, b0]
  have b1 : b < 1 := by linarith only [hl, a0]
  set s := σ - (a + b) with hs
  have s0 : 1 - 3 * (a + b) / 4 < s := by linarith only [big, hs]
  have s00 : 0 < s := by linarith only [s0, hl]
  set c := Lc q with hc
  have c0 : 0 < c := Lc_pos h
  have C0 : (0:ℝ) ≤ C := C.2
  have mF : Measurable F := lF.continuous.measurable
  have Fp : ∀ v, 0 < F v := fun v => δ0.trans_le (bF v).1
  have aF : ∀ v, |F v| ≤ C := fun v => by rw [abs_of_pos (Fp v)]; exact (bF v).2
  set D0 := c * F 0 with hD0
  have D00 : 0 < D0 := mul_pos c0 (Fp 0)
  set φ : ℝ → ℝ := fun x => c * F (log x) * x ^ (-1 - (a + b)) with hφ
  have mφ : Measurable φ := by fun_prop
  set K := c * C with hK
  have K0 : 0 ≤ K := mul_nonneg c0.le C0
  have bφ : ∀ x, 0 < x → 0 ≤ φ x ∧ φ x ≤ K * x ^ (-1 - (a + b)) := by
    intro x x0
    have P := rpow_nonneg x0.le (-1 - (a + b))
    exact ⟨mul_nonneg (mul_nonneg c0.le (Fp _).le) P,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bF _).2 c0.le) P⟩
  -- the power barrier
  have pw : ∀ x : ℝ, 0 < x → D0 * x ^ (s - 1) = c * (F 0 * x ^ σ) * x ^ (-1 - (a + b)) := by
    intro x x0
    have : x ^ (s - 1) = x ^ σ * x ^ (-1 - (a + b)) := by
      rw [← rpow_add x0, hs]; ring_nf
    rw [this, hD0]; ring
  have low : ∀ x ∈ Ioo (0:ℝ) 1, D0 * x ^ (s - 1) ≤ φ x := by
    intro x hx
    have x0 : 0 < x := hx.1
    have := cmp (log x) (-log x) (by linarith only [log_nonpos x0.le hx.2.le])
    rw [add_neg_cancel] at this
    have e : x ^ σ = (exp (σ * -log x))⁻¹ := by
      rw [rpow_def_of_pos x0, ← exp_neg]; ring_nf
    have B : F 0 * x ^ σ ≤ F (log x) := by
      rw [e, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; exact this
    rw [pw x x0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B c0.le) (rpow_nonneg x0.le _)
  have high : ∀ x : ℝ, 1 < x → φ x ≤ D0 * x ^ (s - 1) := by
    intro x x1
    have x0 : 0 < x := by linarith only [x1]
    have := cmp 0 (log x) (log_nonneg x1.le)
    rw [zero_add] at this
    have e : x ^ σ = exp (σ * log x) := by rw [rpow_def_of_pos x0, mul_comm]
    rw [pw x x0, e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this c0.le) (rpow_nonneg x0.le _)
  -- moments
  have I1 : ∀ e : ℝ, e < a + b → IntegrableOn (fun x => x ^ e * φ x) (Ioi 1) := fun e he =>
    Lpow_int mφ bφ measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
      (integrableOn_Ioi_rpow_of_lt (by linarith only [he]) one_pos)
  have I0 : ∀ e : ℝ, a + b < e → IntegrableOn (fun x => x ^ e * φ x) (Ioo 0 1) := fun e he =>
    Lpow_int mφ bφ measurableSet_Ioo Ioo_subset_Ioi_self
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith only [he]))
  have i0 : IntegrableOn φ (Ioi 1) :=
    (I1 0 (by linarith only [a0, b0])).congr_fun (fun x _ => by simp only [rpow_zero, one_mul]) measurableSet_Ioi
  have ia := I1 a (by linarith only [b0])
  have ib := I1 b (by linarith only [a0])
  have ja := I0 (1 + a) (by linarith only [b1])
  have jb := I0 (1 + b) (by linarith only [a1])
  -- channels
  set η : ℝ → ℝ → ℝ := fun j y => c * F (log y) * y ^ (-j) with hη
  set τ : ℝ → ℝ → ℝ := fun i z => c * F (log z) * z ^ (-1 - i) with hτ
  have mη : ∀ j, Measurable (η j) := fun j => by simp only [hη]; fun_prop
  have mτ : ∀ i, Measurable (τ i) := fun i => by simp only [hτ]; fun_prop
  have bη : ∀ j y : ℝ, 0 < y → |η j y| ≤ K * y ^ (-j) := by
    intro j y y0
    have P := rpow_nonneg y0.le (-j)
    simp only [hη]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg c0.le (Fp _).le) P)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bF _).2 c0.le) P
  have τ0 : ∀ i z : ℝ, 0 < z → 0 ≤ τ i z ∧ τ i z ≤ K * z ^ (-1 - i) := by
    intro i z z0
    have P := rpow_nonneg z0.le (-1 - i)
    exact ⟨mul_nonneg (mul_nonneg c0.le (Fp _).le) P,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bF _).2 c0.le) P⟩
  have bτ : ∀ i z : ℝ, 0 < z → |τ i z| ≤ K * z ^ (-1 - i) := fun i z z0 => by
    rw [abs_of_nonneg (τ0 i z z0).1]; exact (τ0 i z z0).2
  have η0 : ∀ j y : ℝ, 0 < y → 0 ≤ η j y := fun j y y0 =>
    mul_nonneg (mul_nonneg c0.le (Fp _).le) (rpow_nonneg y0.le _)
  have τm : ∀ i j : ℝ, i + j = a + b → ∀ z : ℝ, 0 < z → τ i z = z ^ j * φ z := by
    intro i j ij z z0
    have : z ^ (-1 - i) = z ^ j * z ^ (-1 - (a + b)) := by
      rw [← rpow_add z0, ← ij]; ring_nf
    simp only [hτ, hφ, this]; ring
  have ηm : ∀ i j : ℝ, i + j = a + b → ∀ y : ℝ, 0 < y → η j y = y ^ (1 + i) * φ y := by
    intro i j ij y y0
    have : y ^ (-j) = y ^ (1 + i) * y ^ (-1 - (a + b)) := by
      rw [← rpow_add y0, ← ij]; ring_nf
    simp only [hη, hφ, this]; ring
  have im : ∀ i : ℝ, 0 < i → i < 1 → IntegrableOn (fun z => τ i z * min 1 z) (Ioi 0) := fun i i0' i1 =>
    Lmin_int (mτ i) i0' i1 (τ0 i)
  have ti : ∀ i : ℝ, 0 < i → ∀ w : ℝ, 0 < w → IntegrableOn (τ i) (Ioi w) := fun i i0' w w0 =>
    Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith only [i0']) w0).const_mul K)
      (mτ i).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun z hz => bτ i z (w0.trans hz)))
  have ite : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 → ∀ x : ℝ, 0 < x →
      IntegrableOn (fun y => η j y * Ltail (τ i) (x - y)) (Ioo 0 x) := fun i j i0' i1 j0 j1 x x0 =>
    (Lterm_int i0' i1 j0 j1 x0 (mη j) (mτ i) (bη j) (bτ i)).1
  -- the flux identity
  set T : ℝ → ℝ → ℝ → ℝ := fun i j x => ∫ y in Ioo 0 x, η j y * Ltail (τ i) (x - y) with hT
  have flux : ∀ x : ℝ, 0 < x → T a b x + T b a x = c * F (log x) * x ^ (1 - (a + b)) := by
    intro x x0
    have t1 : T a b x = c ^ 2 * x ^ (1 - a - b) * ∫ p in LS, Lm b a p * (F (log x + log p.1) * F (log x + log p.2)) :=
      Lterm a0 a1 b0 b1 mF aF x0
    have t2 : T b a x = c ^ 2 * x ^ (1 - b - a) * ∫ p in LS, Lm a b p * (F (log x + log p.1) * F (log x + log p.2)) :=
      Lterm b0 b1 a0 a1 mF aF x0
    have iL : ∀ i j : ℝ, 0 ≤ i → i < 1 → 0 < j → j < 1 →
        IntegrableOn (fun p => Lm i j p * (F (log x + log p.1) * F (log x + log p.2))) LS := by
      intro i j i0' i1 j0 j1
      refine Integrable.mul_bdd (c := C * C) (Lm_int i0' i1 j0 j1)
        (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
      rw [norm_mul]; exact mul_le_mul (aF _) (aF _) (norm_nonneg _) C0
    have sum : (∫ p in LS, Lm b a p * (F (log x + log p.1) * F (log x + log p.2)))
        + (∫ p in LS, Lm a b p * (F (log x + log p.1) * F (log x + log p.2))) = LB q F (log x) := by
      rw [← integral_add (iL b a b0.le b1 a0 a1) (iL a b a0.le a1 b0 b1)]
      unfold LB
      congr 1; funext p
      unfold Lwt Lm
      rw [← ha, ← hb]; ring
    have E := eF (log x)
    rw [t1, t2, show (1 - b - a) = 1 - (a + b) by ring, show (1 - a - b) = 1 - (a + b) by ring, ← mul_add, sum]
    linear_combination (-(c * x ^ (1 - (a + b)))) * E
  -- the inequality `α ≤ V`
  have V : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 → i + j = a + b →
      (∫ z in Ioi 0, τ i z * (1 - (max (1 - z) 0) ^ (s + i)))
        = (∫ z in Ioi 1, z ^ j * φ z) + ∫ z in Ioo 0 1, z ^ j * φ z * (1 - (1 - z) ^ (s + i)) := by
    intro i j i0' i1 j0 j1 ij
    have e0 : 0 < s + i := by linarith only [s00, i0']
    have iv : IntegrableOn (fun z => τ i z * (1 - (max (1 - z) 0) ^ (s + i))) (Ioi 0) := by
      refine ((im i i0' i1).const_mul (max 1 (s + i))).mono' (Measurable.aestronglyMeasurable (by
        have := mτ i; fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
      have z0 : (0:ℝ) < z := hz
      have m0 : 0 ≤ max (1 - z) 0 := le_max_right _ _
      have m1 : max (1 - z) 0 ≤ 1 := max_le (by linarith only [z0]) zero_le_one
      have p1 := rpow_le_one m0 m1 e0.le
      have B : 1 - (max (1 - z) 0) ^ (s + i) ≤ max 1 (s + i) * min 1 z := by
        rcases le_total z 1 with d | d
        · rw [min_eq_right d, max_eq_left (by linarith only [d])]
          rcases le_total 1 (s + i) with k | k
          · have := one_add_mul_self_le_rpow_one_add (show -1 ≤ -z by linarith only [d]) k
            rw [← sub_eq_add_neg] at this
            rw [max_eq_right k]; linarith only [this]
          · have := rpow_le_rpow_of_exponent_ge' (show 0 ≤ 1 - z by linarith only [d])
              (show 1 - z ≤ 1 by linarith only [z0]) e0.le k
            rw [rpow_one] at this
            rw [max_eq_left k]; linarith only [this]
        · rw [min_eq_left d, mul_one]
          have := rpow_nonneg m0 (s + i)
          exact le_trans (by linarith only [this]) (le_max_left _ _)
      rw [norm_mul, Real.norm_of_nonneg (τ0 i z z0).1, Real.norm_of_nonneg (by linarith only [p1])]
      exact (mul_le_mul_of_nonneg_left B (τ0 i z z0).1).trans_eq (by ring)
    have u : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    have d : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.2 fun y a b => absurd a.2 (not_le.2 b)
    rw [← u, setIntegral_union d measurableSet_Ioi (iv.mono_set (u ▸ subset_union_left))
      (iv.mono_set (u ▸ subset_union_right)), add_comm, integral_Ioc_eq_integral_Ioo]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have z1 : (1:ℝ) < z := hz
      show τ i z * _ = _
      rw [max_eq_right (by linarith only [z1]), zero_rpow e0.ne', sub_zero, mul_one,
        τm i j ij z (by linarith only [z1])]
    · refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      show τ i z * _ = _
      rw [max_eq_left (by linarith only [hz.2]), τm i j ij z hz.1]
  have Wlim : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 → i + j = a + b →
      ∀ h : ℝ, 0 < h → h ≤ 1 → T i j (1 + h) - T i j 1
        ≤ D0 * ((∫ z in Ioi 0, τ i z * LG (s + i) (1 + h) z) - ∫ z in Ioi 0, τ i z * LG (s + i) 1 z) := by
    intro i j i0' i1 j0 j1 ij k k0 k1
    have e0 : 0 < s + i := by linarith only [s00, i0']
    have iy : ∀ x : ℝ, 0 < x → IntegrableOn (fun y => y ^ (s + i) * Ltail (τ i) (x - y)) (Ioo 0 x) := by
      intro x x0
      set g : ℝ → ℝ := fun y => if y < x then y ^ (s + i) else 0 with hg
      have mg : Measurable g := Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
      set M := max K (x ^ (s + i + j)) with hM
      have bg : ∀ y, 0 < y → |g y| ≤ M * y ^ (-j) := by
        intro y y0
        have P := rpow_pos_of_pos y0 (-j)
        have M0 : 0 ≤ M := le_trans K0 (le_max_left _ _)
        simp only [hg]
        split_ifs with d
        · rw [abs_of_nonneg (rpow_nonneg y0.le _)]
          have e1 : y ^ (s + i) = y ^ (s + i + j) * y ^ (-j) := by rw [← rpow_add y0]; ring_nf
          rw [e1]
          exact mul_le_mul_of_nonneg_right ((rpow_le_rpow y0.le d.le (by linarith only [e0, j0])).trans
            (le_max_right _ _)) P.le
        · rw [abs_zero]; positivity
      have := (Lterm_int i0' i1 j0 j1 x0 mg (mτ i) bg (fun z z0 => (bτ i z z0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg z0.le _)))).1
      refine this.congr_fun (fun y hy => ?_) measurableSet_Ioo
      simp only [hg, if_pos hy.2]
    have k00 : (0:ℝ) < 1 + k := by linarith only [k0]
    have inc := Lincr (D0 := D0) (e := s + i) (h := k) (η := η j) (τ := τ i) k0 e0 D00.le
      (fun z z0 => (τ0 i z z0).1) (ti i i0') (ite i j i0' i1 j0 j1 1 one_pos) (ite i j i0' i1 j0 j1 _ k00)
      (iy 1 one_pos) (iy _ k00) (fun y hy => by
        have y0 : 0 < y := hy.1
        have := mul_le_mul_of_nonneg_left (low y hy) (rpow_nonneg y0.le (1 + i))
        rw [ηm i j ij y y0]
        refine le_trans (le_of_eq ?_) this
        have : y ^ (s + i) = y ^ (1 + i) * y ^ (s - 1) := by rw [← rpow_add y0]; ring_nf
        rw [this]; ring) (fun y y1 => by
        have y0 : 0 < y := by linarith only [y1]
        have := mul_le_mul_of_nonneg_left (high y y1) (rpow_nonneg y0.le (1 + i))
        rw [ηm i j ij y y0]
        refine this.trans (le_of_eq ?_)
        have : y ^ (s + i) = y ^ (1 + i) * y ^ (s - 1) := by rw [← rpow_add y0]; ring_nf
        rw [this]; ring)
    have iG := (LW_lim e0 (mτ i) (fun z z0 => (τ0 i z z0).1) (im i i0' i1)).1
    rw [LW_eq e0 k00 (mτ i) (fun z z0 => (τ0 i z z0).1) (ti i i0') (iG _ (by linarith only [k0])
      (by linarith only [k1])) (iy _ k00),
      LW_eq e0 one_pos (mτ i) (fun z z0 => (τ0 i z z0).1) (ti i i0') (iG 1 le_rfl one_le_two) (iy 1 one_pos)] at inc
    exact inc
  have ab : a + b = a + b := rfl
  have ba' : b + a = a + b := add_comm _ _
  have Vineq : 1 + s ≤ (∫ z in Ioi 0, τ a z * (1 - (max (1 - z) 0) ^ (s + a)))
      + ∫ z in Ioi 0, τ b z * (1 - (max (1 - z) 0) ^ (s + b)) := by
    set Φ : ℝ → ℝ := fun x => c * F (log x) * x ^ (1 - (a + b)) with hΦ
    have dΦ : HasDerivAt Φ (D0 * (1 + s)) 1 := by
      have d1 : HasDerivAt (fun x => F (log x)) (σ * F 0 * 1⁻¹) 1 := by
        have h0 : HasDerivAt F (σ * F 0) (log 1) := by rw [log_one]; exact dF
        exact h0.comp 1 (hasDerivAt_log one_ne_zero)
      have d2 := hasDerivAt_rpow_const (x := (1:ℝ)) (p := 1 - (a + b)) (Or.inl one_ne_zero)
      refine ((d1.const_mul c).mul d2).congr_deriv ?_
      rw [one_rpow, one_rpow, log_one, hD0, hs]; ring
    have lhs : Tendsto (fun k => k⁻¹ * (Φ (1 + k) - Φ 1)) (𝓝[>] 0) (𝓝 (D0 * (1 + s))) := by
      have := hasDerivAt_iff_tendsto_slope_zero.1 dΦ
      simpa only [smul_eq_mul] using this.mono_left (nhdsWithin_mono _ fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx)
    have La := (LW_lim (e := s + a) (by linarith only [s00, a0]) (mτ a) (fun z z0 => (τ0 a z z0).1) (im a a0 a1)).2
    have Lb := (LW_lim (e := s + b) (by linarith only [s00, b0]) (mτ b) (fun z z0 => (τ0 b z z0).1) (im b b0 b1)).2
    have rhs := (La.add Lb).const_mul D0
    have le : D0 * (1 + s) ≤ D0 * ((∫ z in Ioi 0, τ a z * (1 - (max (1 - z) 0) ^ (s + a)))
        + ∫ z in Ioi 0, τ b z * (1 - (max (1 - z) 0) ^ (s + b))) := by
      refine le_of_tendsto_of_tendsto lhs rhs ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with k k0 k1
      have k0' : (0:ℝ) < k := k0
      have A := Wlim a b a0 a1 b0 b1 ab k k0' (le_of_lt k1)
      have B := Wlim b a b0 b1 a0 a1 ba' k k0' (le_of_lt k1)
      have e1 : Φ (1 + k) = T a b (1 + k) + T b a (1 + k) := (flux _ (by linarith only [k0'])).symm
      have e2 : Φ 1 = T a b 1 + T b a 1 := (flux 1 one_pos).symm
      have := mul_le_mul_of_nonneg_left (add_le_add A B) (inv_nonneg.2 k0'.le)
      rw [e1, e2]
      linear_combination this
    exact le_of_mul_le_mul_left le D00
  rw [V a b a0 a1 b0 b1 ab, V b a b0 b1 a0 a1 ba'] at Vineq
  -- the mass identity
  set A : ℝ → ℝ := fun y => y ^ a * φ y with hA
  set B : ℝ → ℝ := fun y => y ^ b * φ y with hB
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 with hQ
  have mQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  have mass : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 → i + j = a + b →
      IntegrableOn (fun p : ℝ × ℝ => η j p.1 * τ i p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹)) Q ∧
      ∫ x in Ioi (1:ℝ), (x ^ 2)⁻¹ * T i j x
        = ∫ p in Q, η j p.1 * τ i p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹) := by
    intro i j i0' i1 j0 j1 ij
    refine Lmass (g := τ j) (mη j) (mτ i) (mτ j) (η0 j) (fun z z0 => (τ0 i z z0).1) (fun y y0 => ?_)
      (im j j0 j1) (im i i0' i1) (ti i i0') (fun x x1 => ite i j i0' i1 j0 j1 x (by linarith only [x1]))
    have : y ^ (-j) = y * y ^ (-1 - j) := by
      conv_rhs => arg 1; rw [← rpow_one y]
      rw [← rpow_add y0]; ring_nf
    simp only [hη, hτ, this]; ring
  obtain ⟨m1, e1⟩ := mass a b a0 a1 b0 b1 ab
  obtain ⟨m2, e2⟩ := mass b a b0 b1 a0 a1 ba'
  have Tnn : ∀ i j x : ℝ, 0 < x → 0 ≤ T i j x := by
    intro i j x _
    refine setIntegral_nonneg measurableSet_Ioo fun y hy => mul_nonneg (η0 j y hy.1) ?_
    have w0 : 0 < x - y := by linarith only [hy.2]
    exact setIntegral_nonneg measurableSet_Ioi fun z hz => (τ0 i z (w0.trans hz)).1
  have iTk : ∀ i j : ℝ, (∀ x, 0 < x → T i j x ≤ T a b x + T b a x) →
      IntegrableOn (fun x => (x ^ 2)⁻¹ * T i j x) (Ioi 1) := by
    intro i j hp
    have bT : ∀ x : ℝ, 1 < x → 0 ≤ T i j x ∧ T i j x ≤ x ^ 2 * φ x + 0 := by
      intro x x1
      have x0 : (0:ℝ) < x := by linarith only [x1]
      have e : x ^ 2 * φ x = c * F (log x) * x ^ (1 - (a + b)) := by
        have : x ^ (1 - (a + b)) = x ^ 2 * x ^ (-1 - (a + b)) := by
          rw [← rpow_natCast x 2, ← rpow_add x0]; push_cast; ring_nf
        simp only [hφ, this]; ring
      refine ⟨Tnn i j x x0, ?_⟩
      rw [add_zero, e, ← flux x x0]
      exact hp x x0
    refine i0.mono' (Measurable.aestronglyMeasurable (by
      have : Measurable (T i j) := by
        have m : StronglyMeasurable (fun p : ℝ × ℝ => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
            (fun p => η j p.2 * Ltail (τ i) (p.1 - p.2)) p) := by
          refine (Measurable.indicator ?_ ?_).stronglyMeasurable
          · exact ((mη j).comp measurable_snd).mul
              ((Ltail_meas (mτ i)).comp (measurable_fst.sub measurable_snd))
          · exact (measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_lt measurable_snd measurable_fst)
        have e : T i j = fun x => ∫ y, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
            (fun p => η j p.2 * Ltail (τ i) (p.1 - p.2)) (x, y) := by
          funext x
          simp only [hT]
          rw [← integral_indicator measurableSet_Ioo]
          rfl
        rw [e]
        exact (m.integral_prod_right' (ν := volume)).measurable
      fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
    have x1 : (1:ℝ) < x := hx
    have x0 : (0:ℝ) < x := by linarith only [x1]
    obtain ⟨t0', t1⟩ := bT x x1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) t0'), inv_mul_le_iff₀ (by positivity)]
    linarith only [t1]
  have T0eq : ∫ x in Ioi (1:ℝ), φ x
      = (∫ x in Ioi (1:ℝ), (x ^ 2)⁻¹ * T a b x) + ∫ x in Ioi (1:ℝ), (x ^ 2)⁻¹ * T b a x := by
    have h1 : ∀ x, 0 < x → T a b x ≤ T a b x + T b a x := fun x x0 => le_add_of_nonneg_right (Tnn b a x x0)
    have h2 : ∀ x, 0 < x → T b a x ≤ T a b x + T b a x := fun x x0 => le_add_of_nonneg_left (Tnn a b x x0)
    rw [← integral_add (iTk a b h1) (iTk b a h2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have x0 : (0:ℝ) < x := lt_trans one_pos hx
    have e : c * F (log x) * x ^ (1 - (a + b)) = x ^ 2 * φ x := by
      have : x ^ (1 - (a + b)) = x ^ 2 * x ^ (-1 - (a + b)) := by
        rw [← rpow_natCast x 2, ← rpow_add x0]; push_cast; ring_nf
      simp only [hφ, this]; ring
    have := flux x x0
    rw [e] at this
    show φ x = (x ^ 2)⁻¹ * T a b x + (x ^ 2)⁻¹ * T b a x
    rw [← mul_add, this, inv_mul_cancel_left₀ (pow_ne_zero 2 x0.ne')]
  rw [e1, e2] at T0eq
  -- symmetrise
  have m2' : IntegrableOn (fun p : ℝ × ℝ => η a p.2 * τ b p.1 * ((max 1 p.2)⁻¹ - (max 1 (p.2 + p.1))⁻¹)) Q := by
    have h := m2
    rw [IntegrableOn, hQ, Measure.volume_eq_prod, ← Measure.prod_restrict] at h ⊢
    exact h.swap
  have sw : ∫ p in Q, η a p.1 * τ b p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹)
      = ∫ p in Q, η a p.2 * τ b p.1 * ((max 1 p.2)⁻¹ - (max 1 (p.2 + p.1))⁻¹) := by
    rw [hQ, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_swap (μ := volume.restrict (Ioi (0:ℝ))) (ν := volume.restrict (Ioi (0:ℝ)))
      (fun p : ℝ × ℝ => η a p.1 * τ b p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹))).symm
  rw [sw, ← integral_add m1 m2'] at T0eq
  set I1f : ℝ → ℝ → ℝ := fun e y => (Ioi 1).indicator (fun y => y ^ e * φ y) y with hI1
  set I0f : ℝ → ℝ → ℝ := fun e y => (Ioo 0 1).indicator (fun y => y ^ e * φ y) y with hI0
  have j1 : ∀ e, e < a + b → IntegrableOn (I1f e) (Ioi 0) := fun e he =>
    (IntegrableOn.integrable_indicator (f := fun y => y ^ e * φ y) (I1 e he) measurableSet_Ioi).integrableOn
  have j0 : ∀ e, a + b < e → IntegrableOn (I0f e) (Ioi 0) := fun e he =>
    (IntegrableOn.integrable_indicator (f := fun y => y ^ e * φ y) (I0 e he) measurableSet_Ioo).integrableOn
  have prodi : ∀ u v : ℝ → ℝ, IntegrableOn u (Ioi 0) → IntegrableOn v (Ioi 0) →
      IntegrableOn (fun p : ℝ × ℝ => u p.1 * v p.2) Q := by
    intro u v iu iv
    rw [IntegrableOn, hQ, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact iu.mul_prod iv
  have prodv : ∀ u v : ℝ → ℝ, ∫ p in Q, u p.1 * v p.2 = (∫ y in Ioi 0, u y) * ∫ z in Ioi 0, v z := by
    intro u v
    rw [hQ, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_mul u v
  set S : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 with hS
  have mS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  set G : ℝ × ℝ → ℝ := fun p => p.1 ^ a * p.2 ^ b * (φ p.1 * φ p.2) * max (p.1 + p.2 - 1) 0 with hG
  have iG : IntegrableOn (S.indicator G) Q := by
    have maj : IntegrableOn (fun p : ℝ × ℝ => I0f (1 + a) p.1 * I0f (1 + b) p.2) Q :=
      prodi _ _ (j0 _ (by linarith only [b1])) (j0 _ (by linarith only [a1]))
    refine maj.mono' ((Measurable.indicator (by fun_prop) mS).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases d : p ∈ S
    · have y1 : p.1 ∈ Ioo (0:ℝ) 1 := d.1
      have z1 : p.2 ∈ Ioo (0:ℝ) 1 := d.2
      have f1 := (bφ _ y1.1).1
      have f2 := (bφ _ z1.1).1
      have := rpow_nonneg y1.1.le a
      have := rpow_nonneg z1.1.le b
      rw [indicator_of_mem d]
      simp only [hG, hI0, indicator_of_mem y1, indicator_of_mem z1]
      rw [Real.norm_of_nonneg (by positivity), rpow_add y1.1, rpow_add z1.1, rpow_one, rpow_one]
      have m : max (p.1 + p.2 - 1) 0 ≤ p.1 * p.2 :=
        max_le (by nlinarith only [mul_nonneg (sub_nonneg.2 y1.2.le) (sub_nonneg.2 z1.2.le)])
          (mul_nonneg y1.1.le z1.1.le)
      exact (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq (by ring)
    · rw [indicator_of_notMem d, norm_zero]
      have nn : ∀ e y, 0 ≤ I0f e y := fun e y => indicator_nonneg (fun w hw =>
        mul_nonneg (rpow_nonneg hw.1.le _) (bφ w hw.1).1) _
      exact mul_nonneg (nn _ _) (nn _ _)
  have split : ∫ p in Q, (η b p.1 * τ a p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹)
        + η a p.2 * τ b p.1 * ((max 1 p.2)⁻¹ - (max 1 (p.2 + p.1))⁻¹))
      = ∫ p in Q, (I1f a p.1 * I1f b p.2 + I0f (1 + a) p.1 * I1f b p.2 + I1f a p.1 * I0f (1 + b) p.2
          + S.indicator G p) := by
    refine integral_congr_ae ?_
    have n1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 1 := Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (1:ℝ))
    have n2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 1 := Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (1:ℝ))
    filter_upwards [ae_restrict_mem mQ, ae_restrict_of_ae n1, ae_restrict_of_ae n2] with p hp h1 h2
    obtain ⟨y, z⟩ := p
    have y0 : (0:ℝ) < y := hp.1
    have z0 : (0:ℝ) < z := hp.2
    have ea : η b y = y * (y ^ a * φ y) := by
      rw [ηm a b ab y y0, rpow_add y0, rpow_one]; ring
    have eb : η a z = z * (z ^ b * φ z) := by
      rw [ηm b a ba' z z0, rpow_add z0, rpow_one]; ring
    have ta : τ a z = z ^ b * φ z := τm a b ab z z0
    have tb : τ b y = y ^ a * φ y := τm b a ba' y y0
    have br : y * ((max 1 y)⁻¹ - (max 1 (y + z))⁻¹) + z * ((max 1 z)⁻¹ - (max 1 (z + y))⁻¹)
        = y / max 1 y + z / max 1 z - (y + z) / max 1 (y + z) := by
      rw [add_comm z y]; ring
    have red : η b y * τ a z * ((max 1 y)⁻¹ - (max 1 (y + z))⁻¹)
        + η a z * τ b y * ((max 1 z)⁻¹ - (max 1 (z + y))⁻¹)
        = (y ^ a * φ y) * (z ^ b * φ z) * (y / max 1 y + z / max 1 z - (y + z) / max 1 (y + z)) := by
      rw [ea, eb, ta, tb, ← br]; ring
    show η b y * τ a z * ((max 1 y)⁻¹ - (max 1 (y + z))⁻¹)
        + η a z * τ b y * ((max 1 z)⁻¹ - (max 1 (z + y))⁻¹)
      = I1f a y * I1f b z + I0f (1 + a) y * I1f b z + I1f a y * I0f (1 + b) z + S.indicator G (y, z)
    rw [red]
    have pa : y ^ (1 + a) = y * y ^ a := by rw [rpow_add y0, rpow_one]
    have pb : z ^ (1 + b) = z * z ^ b := by rw [rpow_add z0, rpow_one]
    rcases lt_or_gt_of_ne h1 with c1 | c1 <;> rcases lt_or_gt_of_ne h2 with c2 | c2
    · have m1 : y ∈ Ioo (0:ℝ) 1 := ⟨y0, c1⟩
      have m2 : z ∈ Ioo (0:ℝ) 1 := ⟨z0, c2⟩
      have n1' : y ∉ Ioi (1:ℝ) := fun h => lt_asymm c1 h
      have n2' : z ∉ Ioi (1:ℝ) := fun h => lt_asymm c2 h
      have k : y / max 1 y + z / max 1 z - (y + z) / max 1 (y + z) = max (y + z - 1) 0 := by
        rw [max_eq_left c1.le, max_eq_left c2.le, div_one, div_one]
        rcases le_total (y + z) 1 with d | d
        · rw [max_eq_left d, max_eq_right (by linarith only [d]), div_one, sub_self]
        · rw [max_eq_right d, max_eq_left (by linarith only [d]), div_self (by linarith only [d])]
      rw [k, indicator_of_mem (show (y, z) ∈ S from ⟨m1, m2⟩)]
      simp only [hI1, hI0, hG, indicator_of_notMem n1', indicator_of_notMem n2', mul_zero, zero_mul, add_zero,
        zero_add]
      ring
    · have m1 : y ∈ Ioo (0:ℝ) 1 := ⟨y0, c1⟩
      have m2 : z ∈ Ioi (1:ℝ) := c2
      have n1' : y ∉ Ioi (1:ℝ) := fun h => lt_asymm c1 h
      have n2' : z ∉ Ioo (0:ℝ) 1 := fun h => lt_asymm c2 h.2
      have k : y / max 1 y + z / max 1 z - (y + z) / max 1 (y + z) = y := by
        rw [max_eq_left c1.le, max_eq_right c2.le, max_eq_right (by linarith only [c2, y0]), div_one,
          div_self z0.ne', div_self (by linarith only [y0, z0])]
        ring
      rw [k, indicator_of_notMem (show (y, z) ∉ S from fun h => n2' h.2)]
      simp only [hI1, hI0, indicator_of_notMem n1', indicator_of_notMem n2', indicator_of_mem m1,
        indicator_of_mem m2, mul_zero, zero_mul, add_zero, zero_add, pa]
      ring
    · have m1 : y ∈ Ioi (1:ℝ) := c1
      have m2 : z ∈ Ioo (0:ℝ) 1 := ⟨z0, c2⟩
      have n1' : y ∉ Ioo (0:ℝ) 1 := fun h => lt_asymm c1 h.2
      have n2' : z ∉ Ioi (1:ℝ) := fun h => lt_asymm c2 h
      have k : y / max 1 y + z / max 1 z - (y + z) / max 1 (y + z) = z := by
        rw [max_eq_right c1.le, max_eq_left c2.le, max_eq_right (by linarith only [c1, z0]), div_one,
          div_self y0.ne', div_self (by linarith only [y0, z0])]
        ring
      rw [k, indicator_of_notMem (show (y, z) ∉ S from fun h => n1' h.1)]
      simp only [hI1, hI0, indicator_of_notMem n1', indicator_of_notMem n2', indicator_of_mem m1,
        indicator_of_mem m2, mul_zero, zero_mul, add_zero, zero_add, pb]
      ring
    · have m1 : y ∈ Ioi (1:ℝ) := c1
      have m2 : z ∈ Ioi (1:ℝ) := c2
      have n1' : y ∉ Ioo (0:ℝ) 1 := fun h => lt_asymm c1 h.2
      have n2' : z ∉ Ioo (0:ℝ) 1 := fun h => lt_asymm c2 h.2
      have k : y / max 1 y + z / max 1 z - (y + z) / max 1 (y + z) = 1 := by
        rw [max_eq_right c1.le, max_eq_right c2.le, max_eq_right (by linarith only [c1, z0]),
          div_self y0.ne', div_self z0.ne', div_self (by linarith only [y0, z0])]
        ring
      rw [k, indicator_of_notMem (show (y, z) ∉ S from fun h => n1' h.1)]
      simp only [hI1, hI0, indicator_of_notMem n1', indicator_of_notMem n2', indicator_of_mem m1,
        indicator_of_mem m2, mul_zero, zero_mul, add_zero, mul_one]
  have v1 : ∀ e, ∫ y in Ioi 0, I1f e y = ∫ y in Ioi 1, y ^ e * φ y := fun e => by
    simp only [hI1]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]
  have v0 : ∀ e, ∫ y in Ioi 0, I0f e y = ∫ y in Ioo 0 1, y ^ e * φ y := fun e => by
    simp only [hI0]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
  have vG : ∫ p in Q, S.indicator G p = ∫ p in S, G p := by
    rw [setIntegral_indicator mS, inter_eq_right.2 (show S ⊆ Q from
      prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self)]
  have p1 : IntegrableOn (fun p : ℝ × ℝ => I1f a p.1 * I1f b p.2) Q :=
    prodi _ _ (j1 a (by linarith only [b0])) (j1 b (by linarith only [a0]))
  have p2 : IntegrableOn (fun p : ℝ × ℝ => I0f (1 + a) p.1 * I1f b p.2) Q :=
    prodi _ _ (j0 _ (by linarith only [b1])) (j1 b (by linarith only [a0]))
  have p3 : IntegrableOn (fun p : ℝ × ℝ => I1f a p.1 * I0f (1 + b) p.2) Q :=
    prodi _ _ (j1 a (by linarith only [b0])) (j0 _ (by linarith only [a1]))
  have p12 : IntegrableOn (fun p : ℝ × ℝ => I1f a p.1 * I1f b p.2 + I0f (1 + a) p.1 * I1f b p.2) Q := p1.add p2
  have p123 : IntegrableOn (fun p : ℝ × ℝ => I1f a p.1 * I1f b p.2 + I0f (1 + a) p.1 * I1f b p.2
      + I1f a p.1 * I0f (1 + b) p.2) Q := p12.add p3
  rw [split, integral_add p123 iG, integral_add p12 p3, integral_add p1 p2, prodv (I1f a) (I1f b),
    prodv (I0f (1 + a)) (I1f b), prodv (I1f a) (I0f (1 + b)), v1, v1, v0, v0, vG] at T0eq
  refine pw_contra (φ := φ) b0 ba hl s0 D00 mφ low (fun x hx => ⟨(bφ x (lt_trans one_pos hx)).1, high x hx⟩)
    i0 ia ib ja jb (by have := Vineq; simp only [hA, hB] at this ⊢; linarith only [this]) ?_
  rw [T0eq]; ring

lemma left_slope {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ : ℝ} (δ0 : 0 < δ)
    {f : ℝ → ℝ} (lf : LipschitzWith C f) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C)
    (eq : ∀ v, f v = Lc q * LB q f v) (v t : ℝ) (t0 : 0 ≤ t) :
    f (v + t) ≤ f v * exp ((1 + (q.1 + q.2) / 4) * t) :=
  slope_of_power h δ0 (fun F σ lF bF eF big cmp dF => Lpower h δ0 F σ lF bF eF big cmp dF) lf bf eq v t t0

end
end Smol1
