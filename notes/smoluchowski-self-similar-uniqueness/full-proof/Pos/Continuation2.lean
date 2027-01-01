import Mathlib
/-! The symbol of the linear limit (CONTINUATION-SHORT 4) does not vanish. -/
open MeasureTheory Set Filter Topology Real Complex
namespace Smol1
noncomputable section

def cBh (i j : ℝ) (z w : ℂ) : ℂ := betaIntegral (z - i + 1) (w - j + 1) / (j - w)
def cBhat (a b : ℝ) (z w : ℂ) : ℂ := cBh a b z w + cBh b a z w
def cmu (a b : ℝ) (z : ℂ) : ℂ := (cBhat a b z 0 + cBhat a b 0 z) / cBhat a b 0 0
def cBc (α β : ℂ) : ℂ := (α + β) * (α + β + 1) / (α * β) * betaIntegral (α + 1) (β + 1)
def cP (j : ℝ) (z : ℂ) : ℂ := j * Complex.Gamma (1 - j + z) / ((j - z) * Complex.Gamma (1 - j))
def cZ (l : ℝ) (z : ℂ) : ℂ := l * Complex.Gamma (2 - l + z) / ((l - z) * Complex.Gamma (2 - l))

lemma cn_ne {s : ℝ} (s0 : 0 < s) (z : ℂ) (z0 : z.re = 0) : (s:ℂ) - z ≠ 0 ∧ (s:ℂ) + z ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> · have := congrArg Complex.re h; simp [z0] at this; linarith
lemma cn_gne {s : ℝ} (s0 : 0 < s) (z : ℂ) (z0 : z.re = 0) : Complex.Gamma ((s:ℂ) + z) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp [z0, s0])
lemma cn_beta {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    betaIntegral (s + z) (t + w) = Complex.Gamma (s + z) * Complex.Gamma (t + w) / Complex.Gamma (s + z + (t + w)) :=
  betaIntegral_eq_Gamma_mul_div _ _ (by simp [z0, s0]) (by simp [w0, t0])

/-- the Beta form of `B̂(z,w)` -/
lemma cn_Bh {a b : ℝ} (a1 : a < 1) (b1 : b < 1) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    cBh a b z w = Complex.Gamma ((1 - a : ℝ) + z) * Complex.Gamma ((1 - b : ℝ) + w) /
      Complex.Gamma ((2 - (a + b) : ℝ) + (z + w)) / (b - w) := by
  unfold cBh
  rw [show z - (a:ℂ) + 1 = ((1 - a : ℝ):ℂ) + z by push_cast; ring,
    show w - (b:ℂ) + 1 = ((1 - b : ℝ):ℂ) + w by push_cast; ring,
    cn_beta (by linarith) (by linarith) z w z0 w0,
    show ((1 - a : ℝ):ℂ) + z + (((1 - b : ℝ):ℂ) + w) = ((2 - (a + b) : ℝ):ℂ) + (z + w) by push_cast; ring]

lemma cn_B00 {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (a1 : a < 1) (b1 : b < 1) :
    cBhat a b 0 0 = Complex.Gamma (1 - a) * Complex.Gamma (1 - b) / Complex.Gamma (2 - (a + b)) * ((a + b) / (a * b)) := by
  unfold cBhat
  rw [cn_Bh a1 b1 0 0 rfl rfl, cn_Bh b1 a1 0 0 rfl rfl]
  have : (a:ℂ) ≠ 0 := ofReal_ne_zero.2 a0.ne'
  have : (b:ℂ) ≠ 0 := ofReal_ne_zero.2 b0.ne'
  push_cast
  simp only [add_zero, sub_zero, add_comm (b:ℂ)]
  field_simp

lemma cn_mu {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h : a + b < 1) (z : ℂ) (z0 : z.re = 0) :
    cmu a b z = (cP a z + cP b z) / cZ (a + b) z := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have l0 : 0 < a + b := by linarith
  have n1 := (cn_ne a0 z z0).1
  have n2 := (cn_ne b0 z z0).1
  have n3 := (cn_ne l0 z z0).1
  have g1 := cn_gne (s := 1 - a) (by linarith) z z0
  have g2 := cn_gne (s := 1 - b) (by linarith) z z0
  have g3 := cn_gne (s := 2 - (a + b)) (by linarith) z z0
  have g4 := cn_gne (s := 1 - a) (by linarith) 0 rfl
  have g5 := cn_gne (s := 1 - b) (by linarith) 0 rfl
  have g6 := cn_gne (s := 2 - (a + b)) (by linarith) 0 rfl
  have : (a:ℂ) ≠ 0 := ofReal_ne_zero.2 a0.ne'
  have : (b:ℂ) ≠ 0 := ofReal_ne_zero.2 b0.ne'
  unfold cmu
  rw [cn_B00 a0 b0 a1 b1]
  unfold cBhat cP cZ
  rw [cn_Bh a1 b1 z 0 z0 rfl, cn_Bh b1 a1 z 0 z0 rfl, cn_Bh a1 b1 0 z rfl z0, cn_Bh b1 a1 0 z rfl z0]
  push_cast at n3 g1 g2 g3 g4 g5 g6 ⊢
  simp only [add_zero, zero_add, sub_zero, add_comm (b:ℂ) a] at n3 g1 g2 g3 g4 g5 g6 ⊢
  have : (a:ℂ) + b ≠ 0 := by exact_mod_cast l0.ne'
  field_simp
  ring

lemma cn_conj_P (j : ℝ) (z : ℂ) (z0 : z.re = 0) : (starRingEnd ℂ) (cP j z) = cP j (-z) := by
  have c : (starRingEnd ℂ) z = -z := by
    apply Complex.ext <;> simp [z0]
  unfold cP
  rw [map_div₀, map_mul, map_mul, ← Gamma_conj, ← Gamma_conj]
  simp only [map_add, map_sub, map_one, conj_ofReal, c]

lemma cn_re_of_conj {x y : ℂ} (h : y = (starRingEnd ℂ) x) : y.re = x.re := by rw [h, conj_re]

lemma cn_conj_Bh {a b : ℝ} (a1 : a < 1) (b1 : b < 1) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    (starRingEnd ℂ) (cBh a b z w) = cBh a b (-z) (-w) := by
  have cz : (starRingEnd ℂ) z = -z := by apply Complex.ext <;> simp [z0]
  have cw : (starRingEnd ℂ) w = -w := by apply Complex.ext <;> simp [w0]
  rw [cn_Bh a1 b1 z w z0 w0, cn_Bh a1 b1 (-z) (-w) (by simp [z0]) (by simp [w0])]
  rw [map_div₀, map_div₀, map_mul, ← Gamma_conj, ← Gamma_conj, ← Gamma_conj]
  simp only [map_add, map_sub, conj_ofReal, cz, cw, neg_add]

/-- `Re (conj p_a p_b)` is the value of `B̂` on a conjugate pair -/
lemma cn_PP {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h : a + b < 1) (z : ℂ) (z0 : z.re = 0) :
    ((starRingEnd ℂ) (cP a z) * cP b z).re = (cBhat a b z (-z) / cBhat a b 0 0).re := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have l0 : 0 < a + b := by linarith
  have mz : (-z).re = 0 := by simp [z0]
  set G := Complex.Gamma ((1 - a : ℝ) + -z) * Complex.Gamma ((1 - b : ℝ) + z) /
    Complex.Gamma ((2 - (a + b) : ℝ) + 0) with hG
  set c := cBhat a b 0 0 with hc
  have g4 := cn_gne (s := 1 - a) (by linarith) 0 rfl
  have g5 := cn_gne (s := 1 - b) (by linarith) 0 rfl
  have g6 := cn_gne (s := 2 - (a + b)) (by linarith) 0 rfl
  simp only [add_zero] at g4 g5 g6
  have ha : (a:ℂ) ≠ 0 := ofReal_ne_zero.2 a0.ne'
  have hb : (b:ℂ) ≠ 0 := ofReal_ne_zero.2 b0.ne'
  have hl : (a:ℂ) + b ≠ 0 := by exact_mod_cast l0.ne'
  have e0 : c = ((Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - (a + b)) * ((a + b) / (a * b)) : ℝ) : ℂ) := by
    rw [hc, cn_B00 a0 b0 a1 b1]
    push_cast [← Complex.Gamma_ofReal]; ring
  have cr : (starRingEnd ℂ) c = c := by rw [e0, conj_ofReal]
  have t1 : (cBh a b z (-z)).re = (G / (b - z)).re := by
    refine cn_re_of_conj ?_
    have := cn_conj_Bh a1 b1 (-z) z mz z0
    rw [neg_neg] at this
    rw [← this]
    congr 1
    rw [cn_Bh a1 b1 (-z) z mz z0, hG, neg_add_cancel]
  have t2 : cBh b a z (-z) = G / (a + z) := by
    rw [cn_Bh b1 a1 z (-z) z0 mz, hG, add_neg_cancel, add_comm b a, sub_neg_eq_add,
      mul_comm (Complex.Gamma ((1 - a : ℝ) + -z))]
  have key : ((starRingEnd ℂ) (cP a z) * cP b z) = (G / (b - z) + G / (a + z)) / c := by
    rw [cn_conj_P a z z0, e0, hG]
    unfold cP
    have n1 := (cn_ne a0 z z0).2
    have n2 := (cn_ne b0 z z0).1
    push_cast [← Complex.Gamma_ofReal] at g4 g5 g6 ⊢
    simp only [add_zero, sub_neg_eq_add, ← sub_eq_add_neg] at g4 g5 g6 ⊢
    field_simp
    ring
  rw [key, cBhat, e0, div_ofReal_re, div_ofReal_re, add_re, add_re, t1, t2]

/-- the flux identity for exponentials -/
lemma cn_flux {a b : ℝ} (z w : ℂ) (h1 : z - a ≠ 0) (h2 : w - b ≠ 0) (h3 : z + w - (a + b) ≠ 0)
    (p : -1 < z.re - a) (q : -1 < w.re - b) :
    (1 - (a + b) + z + w) * (cBh a b z w + cBh b a w z) = -cBc (z - a) (w - b) := by
  unfold cBh cBc
  rw [betaIntegral_symm (z - a + 1)]
  have n1 : (b:ℂ) - w ≠ 0 := fun e => h2 (by linear_combination -e)
  have n2 : (a:ℂ) - z ≠ 0 := fun e => h1 (by linear_combination -e)
  rw [show z - (a:ℂ) + (w - b) = z + w - (a + b) by ring]
  field_simp
  ring

/-! ### cut-off integrals -/
def cF (α β : ℂ) (u : ℝ) : ℂ := (u:ℂ) ^ α * ((1 - u : ℝ):ℂ) ^ β * (β - (α + β) * u) / (α * β)
def cM (α β : ℂ) (u : ℝ) : ℂ := (u:ℂ) ^ (α - 1) * ((1 - u : ℝ):ℂ) ^ (β - 1)

lemma cn_M_cont (α β : ℂ) : ContinuousOn (cM α β) (Ioo 0 1) := by
  intro u hu
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact continuousAt_ofReal_cpow_const _ _ (Or.inr hu.1.ne')
  · exact (continuousAt_ofReal_cpow_const (1 - u) (β - 1) (Or.inr (by linarith [hu.2]))).comp
      (f := fun u : ℝ => 1 - u) (by fun_prop)

lemma cn_M_int (α β : ℂ) {d e : ℝ} (d0 : 0 < d) (d1 : d < 1) (e0 : 0 < e) (e1 : e < 1) :
    IntervalIntegrable (cM α β) volume d e := by
  refine ((cn_M_cont α β).mono fun u hu => ?_).intervalIntegrable
  exact ⟨(lt_min d0 e0).trans_le hu.1, hu.2.trans_lt (max_lt d1 e1)⟩

lemma cn_F_deriv {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {u : ℝ} (u0 : 0 < u) (u1 : u < 1) :
    HasDerivAt (cF α β) (cM α β u - (α + β) * (α + β + 1) / (α * β) * cM (α + 1) (β + 1) u) u := by
  have v0 : 0 < 1 - u := by linarith
  have U : (u:ℂ) ≠ 0 := ofReal_ne_zero.2 u0.ne'
  have V : ((1 - u : ℝ):ℂ) ≠ 0 := ofReal_ne_zero.2 v0.ne'
  have d1 : HasDerivAt (fun y : ℝ => (y:ℂ) ^ α) (α * (u:ℂ) ^ (α - 1)) u := by
    have := (hasDerivAt_ofReal_cpow_const' u0.ne' (r := α - 1) (fun e => hα (by linear_combination e))).const_mul α
    simp only [sub_add_cancel] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => (mul_div_cancel₀ _ hα).symm)
  have d2 : HasDerivAt (fun y : ℝ => ((1 - y : ℝ):ℂ) ^ β) (-(β * ((1 - u : ℝ):ℂ) ^ (β - 1))) u := by
    have h := (hasDerivAt_ofReal_cpow_const' v0.ne' (r := β - 1) (fun e => hβ (by linear_combination e))).const_mul β
    simp only [sub_add_cancel] at h
    have h' : HasDerivAt (fun y : ℝ => (y:ℂ) ^ β) (β * ((1 - u : ℝ):ℂ) ^ (β - 1)) (1 - u) :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun y => (mul_div_cancel₀ _ hβ).symm)
    exact h'.comp_const_sub 1 u
  have d3 : HasDerivAt (fun y : ℝ => β - (α + β) * (y:ℂ)) (-(α + β)) u := by
    have := (((hasDerivAt_id u).ofReal_comp).const_mul (α + β)).const_sub β
    simpa using this
  have D := ((d1.mul d2).mul d3).div_const (α * β)
  refine D.congr_deriv ?_
  unfold cM
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [show (u:ℂ) ^ α = (u:ℂ) ^ (α - 1) * u by
      rw [cpow_sub _ _ U, cpow_one]; field_simp,
    show ((1 - u : ℝ):ℂ) ^ β = ((1 - u : ℝ):ℂ) ^ (β - 1) * ((1 - u : ℝ):ℂ) by
      rw [cpow_sub _ _ V, cpow_one]; field_simp]
  push_cast
  field_simp
  ring

lemma cn_small {α : ℂ} (h : -1 < α.re) : Tendsto (fun d : ℝ => (d:ℂ) ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
  have p : 0 < (α + 1).re := by simp; linarith
  have c := (continuousAt_ofReal_cpow_const 0 (α + 1) (Or.inl p)).tendsto
  rw [ofReal_zero, zero_cpow (fun e => by rw [e] at p; simp at p)] at c
  exact c.mono_left nhdsWithin_le_nhds

lemma cn_slope (β : ℂ) : Tendsto (fun d : ℝ => (((1 - d : ℝ):ℂ) ^ β - 1) / (d:ℂ)) (𝓝[>] 0) (𝓝 (-β)) := by
  have h : HasDerivAt (fun y : ℝ => (y:ℂ) ^ β) β 1 := by
    rcases eq_or_ne β 0 with rfl | hβ
    · simpa using hasDerivAt_const (1:ℝ) (1:ℂ)
    have h := (hasDerivAt_ofReal_cpow_const' one_ne_zero (r := β - 1) (fun e => hβ (by linear_combination e))).const_mul β
    simp only [sub_add_cancel, ofReal_one, one_cpow, mul_one] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (mul_div_cancel₀ _ hβ).symm)
  have h'' : HasDerivAt (fun y : ℝ => (y:ℂ) ^ β) β (1 - 0) := by rwa [sub_zero]
  have h' : HasDerivAt (fun y : ℝ => ((1 - y : ℝ):ℂ) ^ β) (-β) 0 := h''.comp_const_sub 1 0
  refine h'.tendsto_slope_zero_right.congr fun d => ?_
  simp only [zero_add, sub_zero, ofReal_one, one_cpow, Complex.real_smul, ofReal_inv]
  ring

lemma cn_cut {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (a1 : -1 < α.re) (b1 : -1 < β.re) :
    Tendsto (fun d : ℝ => (∫ u in d..(1 - d), cM α β u) + (d:ℂ) ^ α / α + (d:ℂ) ^ β / β) (𝓝[>] 0) (𝓝 (cBc α β)) := by
  set K := (α + β) * (α + β + 1) / (α * β) with hK
  have I : IntervalIntegrable (cM (α + 1) (β + 1)) volume 0 1 := by
    have := betaIntegral_convergent (u := α + 1) (v := β + 1) (by simp; linarith) (by simp; linarith)
    refine this.congr fun u _ => ?_
    simp [cM]
  have bulk : Tendsto (fun d : ℝ => K * ∫ u in d..(1 - d), cM (α + 1) (β + 1) u) (𝓝[>] 0) (𝓝 (cBc α β)) := by
    have e : cBc α β = K * ∫ u in (0:ℝ)..1, cM (α + 1) (β + 1) u := by
      unfold cBc betaIntegral
      rw [← hK]; congr 2; funext u; simp [cM]
    rw [e]
    refine Tendsto.const_mul _ ?_
    have c := intervalIntegral.continuousOn_primitive_interval' I (left_mem_uIcc)
    rw [uIcc_of_le zero_le_one] at c
    have m : ∀ x : ℝ, Tendsto (fun d : ℝ => x) (𝓝[>] 0) (𝓝 x) := fun x => tendsto_const_nhds
    have i01 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with d hd using ⟨hd.1.le, hd.2.le⟩
    have i11 : Tendsto (fun d : ℝ => 1 - d) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0:ℝ))))
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with d hd using ⟨by linarith [hd.2], by linarith [hd.1]⟩
    have l0 := (c 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp i01
    have l1 := (c 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp i11
    have := l1.sub l0
    simp only [intervalIntegral.integral_same, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with d hd
    have J : ∀ x ∈ Icc (0:ℝ) 1, IntervalIntegrable (cM (α + 1) (β + 1)) volume 0 x := fun x hx =>
      I.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2)
    simp only [Function.comp]
    exact intervalIntegral.integral_interval_sub_left (J _ ⟨by linarith [hd.2], by linarith [hd.1]⟩) (J _ ⟨hd.1.le, hd.2.le⟩)
  -- boundary terms
  have pw : ∀ (γ : ℂ) (d : ℝ), 0 < d → (d:ℂ) ^ (γ + 1) = (d:ℂ) ^ γ * d := fun γ d d0 => by
    rw [cpow_add _ _ (ofReal_ne_zero.2 d0.ne'), cpow_one]
  have id0 : Tendsto (fun d : ℝ => (d:ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  have od : Tendsto (fun d : ℝ => ((1 - d : ℝ):ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun d : ℝ => ((1 - d : ℝ):ℂ)) := by fun_prop
    exact (this.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have pow1 : ∀ γ : ℂ, Tendsto (fun d : ℝ => ((1 - d : ℝ):ℂ) ^ γ) (𝓝[>] 0) (𝓝 1) := fun γ => by
    have := od.cpow (tendsto_const_nhds (x := γ)) (by simp)
    rwa [one_cpow] at this
  have E0 : Tendsto (fun d : ℝ => cF α β d - (d:ℂ) ^ α / α) (𝓝[>] 0) (𝓝 0) := by
    have t1 := (cn_small a1).mul (((cn_slope β).const_mul β).sub ((pow1 β).const_mul (α + β)))
    rw [zero_mul] at t1
    have t2 := t1.div_const (α * β)
    rw [zero_div] at t2
    refine t2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (d0 : 0 < d)
    have : (d:ℂ) ≠ 0 := ofReal_ne_zero.2 d0.ne'
    unfold cF
    rw [pw α d d0]
    field_simp
    ring
  have E1 : Tendsto (fun d : ℝ => cF α β (1 - d) + (d:ℂ) ^ β / β) (𝓝[>] 0) (𝓝 0) := by
    have t1 := (cn_small b1).mul (((pow1 α).const_mul (α + β)).sub ((cn_slope α).const_mul α |>.neg) |>.sub_const 0)
    have t1' := (cn_small b1).mul (((pow1 α).const_mul (α + β)).add ((cn_slope α).const_mul (-α)))
    rw [zero_mul] at t1'
    have t2 := t1'.div_const (α * β)
    rw [zero_div] at t2
    refine t2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (d0 : 0 < d)
    have : (d:ℂ) ≠ 0 := ofReal_ne_zero.2 d0.ne'
    unfold cF
    rw [sub_sub_cancel, pw β d d0]
    push_cast
    field_simp
    ring
  have := (bulk.add E1).sub E0
  rw [add_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with d hd
  have d0 := hd.1
  have d2 := hd.2
  have sub : uIcc d (1 - d) ⊆ Ioo 0 1 := by
    rw [uIcc_of_le (by linarith)]
    exact fun u hu => ⟨d0.trans_le hu.1, hu.2.trans_lt (by linarith)⟩
  have i1 := cn_M_int α β (e := 1 - d) d0 (by linarith) (by linarith) (by linarith)
  have i2 := (cn_M_int (α + 1) (β + 1) (e := 1 - d) d0 (by linarith) (by linarith) (by linarith)).const_mul K
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => cn_F_deriv hα hβ (sub hu).1 (sub hu).2) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at ftc
  linear_combination -ftc

end
end Smol1
