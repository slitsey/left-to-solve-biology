import Pos.inf1_Sym
/-! The symbol of the linear limit does not vanish: its value in terms of `Γ`, one disc bound, and `sym_pos`. -/
open MeasureTheory Set Filter Topology Real Complex
namespace Smol1
noncomputable section

def cBh (i j : ℝ) (z w : ℂ) : ℂ := betaIntegral (1 - (i - z)) (1 - (j - w)) / (j - w)
def cBhat (a b : ℝ) (z w : ℂ) : ℂ := cBh a b z w + cBh b a z w
def cP (j : ℝ) (z : ℂ) : ℂ := j * Complex.Gamma (1 - j + z) / ((j - z) * Complex.Gamma (1 - j))
def cZ (l : ℝ) (z : ℂ) : ℂ := l * Complex.Gamma (2 - l + z) / ((l - z) * Complex.Gamma (2 - l))

lemma cn_ne {s : ℝ} (s0 : 0 < s) (z : ℂ) (z0 : z.re = 0) : (s:ℂ) - z ≠ 0 ∧ (s:ℂ) + z ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> · have := congrArg Complex.re h; simp [z0] at this; linarith
lemma cn_gne {s : ℝ} (s0 : 0 < s) (z : ℂ) (z0 : z.re = 0) : Complex.Gamma ((s:ℂ) + z) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp [z0, s0])
lemma cn_beta {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    betaIntegral (s + z) (t + w) = Complex.Gamma (s + z) * Complex.Gamma (t + w) / Complex.Gamma (s + z + (t + w)) :=
  betaIntegral_eq_Gamma_mul_div _ _ (by simp [z0, s0]) (by simp [w0, t0])

/-- the Beta form of the moments of the kernel -/
lemma cn_LS {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    ∫ p in LS, (Lwt q p : ℂ) * ((p.1:ℂ) ^ z * (p.2:ℂ) ^ w) = cBhat q.1 q.2 z w := by
  obtain ⟨b0, hab, h⟩ := h
  obtain ⟨i1, v1⟩ := LS_beta (z := q.1 - z) (w := q.2 - w) (by simp [z0]; linarith) (by simpa [w0] using b0) (by simp [w0]; linarith)
  obtain ⟨i2, v2⟩ := LS_beta (z := q.2 - z) (w := q.1 - w) (by simp [z0]; linarith) (by simp [w0]; linarith) (by simp [w0]; linarith)
  rw [cBhat, cBh, cBh, ← v1, ← v2, ← integral_add i1 i2]
  refine setIntegral_congr_fun LS_meas fun p hp => ?_
  obtain ⟨p1, p2⟩ := LS_pos hp
  have r : ∀ (x : ℝ), 0 < x → ∀ (u : ℂ) (e : ℝ), (x:ℂ) ^ (u + e) = ((x ^ e : ℝ) : ℂ) * (x:ℂ) ^ u := fun x x0 u e => by
    rw [ofReal_cpow x0.le, mul_comm, ← cpow_add _ _ (ofReal_ne_zero.2 x0.ne')]
  simp only [Lwt]
  rw [show -((q.1:ℂ) - z) = z + ((-q.1 : ℝ) : ℂ) by push_cast; ring, show -((q.2:ℂ) - z) = z + ((-q.2 : ℝ) : ℂ) by push_cast; ring,
    show -1 - ((q.1:ℂ) - w) = w + ((-1 - q.1 : ℝ) : ℂ) by push_cast; ring, show -1 - ((q.2:ℂ) - w) = w + ((-1 - q.2 : ℝ) : ℂ) by push_cast; ring,
    r _ p1, r _ p1, r _ p2, r _ p2]
  push_cast; ring

/-- the Beta form of `B̂(z,w)` -/
lemma cn_Bh {a b : ℝ} (a1 : a < 1) (b1 : b < 1) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    cBh a b z w = Complex.Gamma ((1 - a : ℝ) + z) * Complex.Gamma ((1 - b : ℝ) + w) /
      Complex.Gamma ((2 - (a + b) : ℝ) + (z + w)) / (b - w) := by
  unfold cBh
  rw [show 1 - ((a:ℂ) - z) = ((1 - a : ℝ):ℂ) + z by push_cast; ring,
    show 1 - ((b:ℂ) - w) = ((1 - b : ℝ):ℂ) + w by push_cast; ring,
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
    cBhat a b z 0 + cBhat a b 0 z = cBhat a b 0 0 * ((cP a z + cP b z) / cZ (a + b) z) := by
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

/-- `Re (conj p_a p_b)` is the value of `B̂` on a conjugate pair -/
lemma cn_PP {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h : a + b < 1) (z : ℂ) (z0 : z.re = 0) :
    (cBhat a b 0 0 * ((starRingEnd ℂ) (cP a z) * cP b z)).re = (cBhat a b z (-z)).re := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have mz : (-z).re = 0 := by simp [z0]
  have cz : (starRingEnd ℂ) z = -z := by apply Complex.ext <;> simp [z0]
  have hl : (a:ℂ) + b ≠ 0 := by exact_mod_cast (add_pos a0 b0).ne'
  have ha : (a:ℂ) ≠ 0 := ofReal_ne_zero.2 a0.ne'
  have hb : (b:ℂ) ≠ 0 := ofReal_ne_zero.2 b0.ne'
  have g4 := cn_gne (s := 1 - a) (by linarith) 0 rfl
  have g5 := cn_gne (s := 1 - b) (by linarith) 0 rfl
  have g6 := cn_gne (s := 2 - (a + b)) (by linarith) 0 rfl
  have n1 := (cn_ne a0 z z0).2
  have n2 := (cn_ne b0 z z0).1
  have t1 : (cBh a b z (-z)).re = ((starRingEnd ℂ) (cBh a b z (-z))).re := (conj_re _).symm
  rw [show cBhat a b z (-z) = cBh a b z (-z) + cBh b a z (-z) from rfl, add_re, t1, ← add_re, cn_Bh a1 b1 z (-z) z0 mz, cn_Bh b1 a1 z (-z) z0 mz, cn_conj_P a z z0, cn_B00 a0 b0 a1 b1,
    map_div₀, map_div₀, map_mul, ← Gamma_conj, ← Gamma_conj, ← Gamma_conj]
  simp only [map_add, map_sub, map_neg, conj_ofReal, cz, neg_neg, neg_add_cancel, add_neg_cancel, sub_neg_eq_add, add_comm b a,
    map_zero, add_zero]
  congr 1
  unfold cP
  push_cast at g4 g5 g6 ⊢
  simp only [add_zero, sub_neg_eq_add, ← sub_eq_add_neg] at g4 g5 g6 ⊢
  have g7 : Complex.Gamma (2 - (a:ℂ) - b) ≠ 0 := by rwa [sub_sub]
  field_simp
  ring

/-! ### the disc bound -/
lemma cn_coef0 {k : ℝ} (k0 : 0 < k) (i : ℕ) : 0 ≤ Ring.choose (k + i - 1) i := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer k i
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have p := ascPochhammer_pos i k k0
  rw [← h] at p
  exact (pos_of_mul_pos_right p (Nat.cast_nonneg _)).le

lemma cn_coef {k x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    HasSum (fun i : ℕ => Ring.choose (k + i - 1) i * x ^ i) ((1 - x) ^ (-k)) := by
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero k).hasSum (y := x)
    (by rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_pos x0, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 x1)
  rw [zero_add, one_div, ← rpow_neg (by linarith : 0 ≤ 1 - x)] at h
  have h' : HasSum (fun i : ℕ => x ^ i * Ring.choose (k + i - 1) i) ((1 - x) ^ (-k)) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h
  exact h'.congr_fun fun i => mul_comm _ _

lemma cn_series {j k : ℝ} (j1 : j < 1) (k0 : 0 < k) (k1 : k < 1) (z : ℂ) (z0 : z.re = 0) :
    HasSum (fun i : ℕ => ((Ring.choose (k + i - 1) i : ℝ) : ℂ) / (((1 - j + i : ℝ)) + z))
      (betaIntegral ((1 - j : ℝ) + z) (1 - k : ℝ)) := by
  set c : ℕ → ℝ := fun i => Ring.choose (k + i - 1) i with hc
  have c0 : ∀ i, 0 ≤ c i := fun i => cn_coef0 k0 i
  set μ := volume.restrict (Ioo (0:ℝ) 1) with hμ
  set F : ℕ → ℝ → ℂ := fun i x => (c i : ℂ) * (x:ℂ) ^ ((i:ℂ) - j + z) with hF
  have re : ∀ i : ℕ, ((i:ℂ) - j + z).re = i - j := fun i => by simp [z0]
  have gt : ∀ i : ℕ, -1 < ((i:ℂ) - j + z).re := fun i => by
    rw [re]; have : (0:ℝ) ≤ i := Nat.cast_nonneg _; linarith
  have val : ∀ i, ∫ x, F i x ∂μ = (c i : ℂ) / (((1 - j + i : ℝ)) + z) := fun i => by
    simp only [hF, hμ]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (gt i))]
    have : (i:ℂ) - j + z + 1 ≠ 0 := fun e => by
      have := congrArg Complex.re e; rw [add_re, re] at this; simp at this
      have : (0:ℝ) ≤ i := Nat.cast_nonneg _; linarith
    rw [ofReal_one, one_cpow, ofReal_zero, zero_cpow this, sub_zero, mul_one_div]
    push_cast; ring
  have nF : ∀ i, ∀ x ∈ Ioo (0:ℝ) 1, ‖F i x‖ = c i * x ^ ((i:ℝ) - j) := fun i x hx => by
    simp only [hF]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, re, Complex.norm_of_nonneg (c0 i)]
  have sum : ∀ x ∈ Ioo (0:ℝ) 1, HasSum (fun i : ℕ => c i * x ^ ((i:ℝ) - j)) (x ^ (-j) * (1 - x) ^ (-k)) := by
    intro x hx
    refine ((cn_coef (k := k) hx.1 hx.2).mul_left (x ^ (-j))).congr_fun fun i => ?_
    rw [sub_eq_neg_add, rpow_add hx.1, rpow_natCast]; simp only [hc]; ring
  have lim : ∀ x ∈ Ioo (0:ℝ) 1, HasSum (fun i => F i x) ((x:ℂ) ^ (z - j) * (((1 - x) ^ (-k) : ℝ) : ℂ)) := fun x hx => by
    refine (((cn_coef (k := k) hx.1 hx.2).mapL ofRealCLM).mul_left ((x:ℂ) ^ (z - j))).congr_fun fun i => ?_
    simp only [hF, hc, ofRealCLM_apply]
    rw [show (i:ℂ) - j + z = (z - j) + i by ring, cpow_add _ _ (ofReal_ne_zero.2 hx.1.ne'), cpow_natCast]
    push_cast; ring
  have H := hasSum_integral_of_dominated_convergence (μ := μ) (fun i x => c i * x ^ ((i:ℝ) - j))
    (fun i => (by simp only [hF]; fun_prop : Measurable (F i)).aestronglyMeasurable)
    (fun i => ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (nF i x hx).le)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (sum x hx).summable)
    ((beta_int j1 k1).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (sum x hx).tsum_eq.symm))
    (ae_restrict_of_forall_mem measurableSet_Ioo lim)
  simp only [val] at H
  have e : betaIntegral ((1 - j : ℝ) + z) (1 - k : ℝ) = ∫ x, (x:ℂ) ^ (z - j) * (((1 - x) ^ (-k) : ℝ) : ℂ) ∂μ := by
    unfold betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hμ]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have y : 0 ≤ 1 - x := by linarith [hx.2]
    beta_reduce
    rw [ofReal_cpow y]
    congr 2 <;> push_cast <;> ring
  rw [e]
  exact H

lemma cn_Z_norm {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (z : ℂ) (z0 : z.re = 0) : ‖cZ l z‖ ≤ 1 := by
  have re : (2 - (l:ℂ) + z).re = 2 - l := by simp [z0]
  have G : ‖Complex.Gamma (2 - l + z)‖ ≤ Real.Gamma (2 - l) := by
    rw [Complex.Gamma_eq_integral (by rw [re]; linarith), Real.Gamma_eq_integral (by linarith)]
    unfold Complex.GammaIntegral
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    try dsimp only
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hx, sub_re, re, one_re]
  have d : l ≤ ‖(l:ℂ) - z‖ := by
    have := Complex.re_le_norm ((l:ℂ) - z)
    simpa [z0] using this
  have Gp : 0 < Real.Gamma (2 - l) := Real.Gamma_pos_of_pos (by linarith)
  have e : ‖Complex.Gamma (2 - l)‖ = Real.Gamma (2 - l) := by
    rw [show (2:ℂ) - l = ((2 - l : ℝ):ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.norm_of_nonneg Gp.le]
  unfold cZ
  rw [norm_div, norm_mul, norm_mul, e, Complex.norm_of_nonneg l0.le]
  refine div_le_one_of_le₀ ?_ (mul_nonneg (norm_nonneg _) Gp.le)
  exact mul_le_mul d G (norm_nonneg _) (norm_nonneg _)

lemma cZ_ne {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (z : ℂ) (z0 : z.re = 0) : cZ l z ≠ 0 := by
  have g1 := cn_gne (s := 2 - l) (by linarith) z z0
  have g2 := cn_gne (s := 2 - l) (by linarith) 0 rfl
  push_cast at g1 g2
  rw [add_zero] at g2
  exact div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 l0.ne') g1) (mul_ne_zero (cn_ne l0 z z0).1 g2)

lemma cn_half {r : ℝ} (r0 : 0 < r) (z : ℂ) (z0 : z.re = 0) : ‖(r:ℂ) / (r + z) - 1/2‖ ≤ 1/2 := by
  have n := (cn_ne r0 z z0).2
  have e : (r:ℂ) / (r + z) - 1/2 = (r - z) / (r + z) / 2 := by field_simp; ring
  have m : ‖(r:ℂ) - z‖ = ‖(r:ℂ) + z‖ := by
    have : (starRingEnd ℂ) ((r:ℂ) + z) = r - z := by apply Complex.ext <;> simp [z0]
    rw [← this, RCLike.norm_conj]
  rw [e, norm_div, norm_div, m, div_self (norm_ne_zero_iff.2 n)]
  norm_num

lemma cn_disk {j k : ℝ} (j0 : 0 < j) (k0 : 0 < k) (h : j + k < 1) (z : ℂ) (z0 : z.re = 0) :
    ‖cP j z / cZ (j + k) z - 1/2‖ ≤ 1/2 := by
  have j1 : j < 1 := by linarith
  have k1 : k < 1 := by linarith
  set l := j + k with hl
  have l0 : 0 < l := by positivity
  set c : ℕ → ℝ := fun i => Ring.choose (k + i - 1) i with hc
  have c0 : ∀ i, 0 ≤ c i := fun i => cn_coef0 k0 i
  set I0 := Real.Gamma (1 - j) * Real.Gamma (1 - k) / Real.Gamma (2 - l) with hI
  have g1 := Real.Gamma_pos_of_pos (show 0 < 1 - j by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < 1 - k by linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < 2 - l by linarith)
  have I00 : 0 < I0 := by positivity
  set K := j / (l * I0) with hK
  have K0 : 0 < K := by positivity
  set r : ℕ → ℝ := fun i => 1 - j + i with hr
  have r0 : ∀ i, 0 < r i := fun i => by
    have : (0:ℝ) ≤ i := Nat.cast_nonneg _
    simp only [hr]; linarith
  have beta : ∀ w : ℂ, w.re = 0 → betaIntegral ((1 - j : ℝ) + w) (1 - k : ℝ)
      = Complex.Gamma ((1 - j : ℝ) + w) * Complex.Gamma (1 - k : ℝ) / Complex.Gamma ((2 - l : ℝ) + w) := fun w w0 => by
    have := cn_beta (s := 1 - j) (t := 1 - k) (by linarith) (by linarith) w 0 w0 rfl
    rw [add_zero] at this
    rw [this]
    congr 2
    simp only [hl]; push_cast; ring
  have S0 : HasSum (fun i => c i / r i) I0 := by
    have := cn_series (j := j) j1 k0 k1 0 rfl
    rw [beta 0 rfl] at this
    simp only [add_zero, Complex.Gamma_ofReal, ← ofReal_mul, ← ofReal_div, ← hI] at this
    exact_mod_cast this
  have S1 : HasSum (fun i => K * c i * (l / (j * r i))) 1 := by
    have := S0.mul_left (K * l / j)
    have e : K * l / j * I0 = 1 := by
      simp only [hK]; field_simp
    rw [e] at this
    exact this.congr_fun fun i => by
      have := (r0 i).ne'
      field_simp
  set w := cP j z / cZ l z with hw
  have n1 := (cn_ne j0 z z0).1
  have n2 := (cn_ne l0 z z0).1
  have e : w = K * ((l - z) / (j - z)) * betaIntegral ((1 - j : ℝ) + z) (1 - k : ℝ) := by
    have a1 := cn_gne (s := 1 - j) (by linarith) z z0
    have a2 := cn_gne (s := 2 - l) (by linarith) z z0
    rw [beta z z0, hw]
    unfold cP cZ
    simp only [hK, hI]
    have b1 : (Real.Gamma (1 - j) : ℂ) ≠ 0 := ofReal_ne_zero.2 g1.ne'
    have b2 : (Real.Gamma (1 - k) : ℂ) ≠ 0 := ofReal_ne_zero.2 g2.ne'
    have b3 : (Real.Gamma (2 - l) : ℂ) ≠ 0 := ofReal_ne_zero.2 g3.ne'
    rw [show (1:ℂ) - j = ((1 - j : ℝ):ℂ) by push_cast; ring,
      show (2:ℂ) - l = ((2 - l : ℝ):ℂ) by push_cast; ring]
    simp only [Complex.Gamma_ofReal]
    have : (j:ℂ) ≠ 0 := ofReal_ne_zero.2 j0.ne'
    have : (l:ℂ) ≠ 0 := ofReal_ne_zero.2 l0.ne'
    push_cast at a1 a2 ⊢
    field_simp
  have S2 : HasSum (fun i => (K:ℂ) * ((l - z) / (j - z)) * ((c i : ℂ) / ((r i : ℂ) + z))) w := by
    rw [e]
    exact (cn_series (j := j) j1 k0 k1 z z0).mul_left _
  have S3 := S2.sub ((ofRealCLM.hasSum S1).div_const 2)
  simp only [ofRealCLM_apply, ofReal_one] at S3
  rw [← S3.tsum_eq]
  refine tsum_of_norm_bounded (S1.div_const 2) fun i => ?_
  have ri := r0 i
  have i1 : (0:ℝ) < 1 + i := by positivity
  have n3 := (cn_ne ri z z0).2
  set α := k / (1 + i) with hα
  set γ := (1 + k + i) / (1 + i) with hγ
  have sum : α / j + γ / r i = l / (j * r i) := by
    have : 1 - j + (i:ℝ) ≠ 0 := by simpa only [hr] using ri.ne'
    simp only [hα, hγ, hr, hl]; field_simp; ring
  have pf : (l - z) / (j - z) / ((r i : ℂ) + z) = α / (j - z) + γ / ((r i : ℂ) + z) := by
    have : (1:ℂ) + i ≠ 0 := by exact_mod_cast i1.ne'
    rw [div_div, div_add_div _ _ n1 n3, eq_div_iff (mul_ne_zero n1 n3), div_mul_cancel₀ _ (mul_ne_zero n1 n3)]
    simp only [hα, hγ, hr, hl]
    push_cast
    field_simp
    ring
  have split : (K:ℂ) * ((l - z) / (j - z)) * ((c i : ℂ) / ((r i : ℂ) + z)) - ((K * c i * (l / (j * r i)) : ℝ) : ℂ) / 2
      = (K * c i : ℝ) * ((α / j : ℝ) * ((j:ℂ) / (j - z) - 1/2) + (γ / r i : ℝ) * ((r i : ℂ) / (r i + z) - 1/2)) := by
    have : (j:ℂ) ≠ 0 := ofReal_ne_zero.2 j0.ne'
    have : (r i : ℂ) ≠ 0 := ofReal_ne_zero.2 ri.ne'
    rw [← sum]
    have : (K:ℂ) * ((l - z) / (j - z)) * ((c i : ℂ) / ((r i : ℂ) + z))
        = (K * c i : ℝ) * ((l - z) / (j - z) / ((r i : ℂ) + z)) := by push_cast; ring
    rw [this, pf]
    push_cast
    field_simp
    ring
  have hj : ‖(j:ℂ) / (j - z) - 1/2‖ ≤ 1/2 := by
    have := cn_half j0 (-z) (by simp [z0])
    rwa [← sub_eq_add_neg] at this
  have α0 : 0 ≤ α / j := by positivity
  have γ0 : 0 ≤ γ / r i := by positivity
  rw [split, norm_mul, Complex.norm_of_nonneg (mul_nonneg K0.le (c0 i)), ← sum,
    show K * c i * (α / j + γ / r i) / 2 = K * c i * (α / j * (1/2) + γ / r i * (1/2)) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (mul_nonneg K0.le (c0 i))
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg α0, Complex.norm_of_nonneg γ0]
  exact add_le_add (mul_le_mul_of_nonneg_left hj α0) (mul_le_mul_of_nonneg_left (cn_half ri z z0) γ0)

/-- the symbol of the homotopy is never `1` -/
theorem cn_symbol {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ξ : ℝ) :
    t * Lc q * (cBhat q.1 q.2 (ξ * I) 0 + cBhat q.1 q.2 0 (ξ * I)) +
      (1 - t) * (2 * (1 - (q.1 + q.2) : ℝ)) * (1 / ((1 - (q.1 + q.2) : ℝ) + ξ * I)) ≠ 1 := by
  intro E
  have hb := h.1
  have ha := hb.trans_le h.2.1
  have l0 := add_pos ha hb
  have h0 : 0 < 1 - (q.1 + q.2) := by linarith only [h.2.2]
  set k := 1 - (q.1 + q.2) with hk
  set z : ℂ := ξ * I with hz
  have z0 : z.re = 0 := by simp [hz]
  have mz : (-z).re = 0 := by simp [z0]
  have n := (cn_ne h0 z z0).2
  set c := LB q (fun _ => 1) 0 with hc
  have c0 : 0 < c := LB_one_pos h
  have cn : (c:ℂ) ≠ 0 := ofReal_ne_zero.2 c0.ne'
  have B0 : cBhat q.1 q.2 0 0 = c := by
    rw [← cn_LS h 0 0 rfl rfl, hc, LB, ← integral_complex_ofReal]; simp
  set M := cBhat q.1 q.2 z 0 + cBhat q.1 q.2 0 z with hM
  have E1 : t * M = c * (t - (1 - t) * ((k - z) / (k + z))) := by
    rw [Lc, ← hc] at E
    push_cast at E
    field_simp at E ⊢
    linear_combination E
  rcases eq_or_ne ξ 0 with x0 | x0
  · have zz : z = 0 := by simp [hz, x0]
    have hh : (k:ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
    rw [hM, zz, B0, sub_zero, add_zero, div_self hh] at E1
    have : (c:ℂ) = 0 := by linear_combination E1
    exact cn this
  -- the real form of `sym_pos`
  have iW : IntegrableOn (fun p => (Lwt q p : ℂ)) LS := (Lwt_int h).ofReal
  have pw : ∀ (s : ℝ) (x : ℝ), 0 < x → (x:ℂ) ^ ((s:ℂ) * I) = Complex.exp ((s * Real.log x : ℝ) * I) := fun s x x0 => by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 x0.ne'), ← ofReal_log x0.le]; congr 1; push_cast; ring
  have J : ∀ s r : ℝ, cBhat q.1 q.2 (s * I) (r * I) =
      ∫ p in LS, (Lwt q p : ℂ) * Complex.exp ((s * Real.log p.1 + r * Real.log p.2 : ℝ) * I) := fun s r => by
    rw [← cn_LS h _ _ (by simp) (by simp)]
    refine setIntegral_congr_fun LS_meas fun p hp => ?_
    simp only [pw _ _ (LS_pos hp).1, pw _ _ (LS_pos hp).2, ← Complex.exp_add]
    congr 2; push_cast; ring
  have iJ : ∀ s r : ℝ, IntegrableOn (fun p : ℝ × ℝ => (Lwt q p : ℂ) * Complex.exp ((s * Real.log p.1 + r * Real.log p.2 : ℝ) * I)) LS :=
    fun s r => iW.mul_bdd (c := 1) (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun p => (norm_exp_ofReal_mul_I _).le)
  have re : ∀ s r : ℝ, (cBhat q.1 q.2 (s * I) (r * I)).re = ∫ p in LS, Lwt q p * Real.cos (s * Real.log p.1 + r * Real.log p.2) := fun s r => by
    rw [J, ← reCLM_apply, ← reCLM.integral_comp_comm (iJ s r)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [reCLM_apply, re_ofReal_mul, exp_ofReal_mul_I_re])
  have im : ∀ s r : ℝ, (cBhat q.1 q.2 (s * I) (r * I)).im = ∫ p in LS, Lwt q p * Real.sin (s * Real.log p.1 + r * Real.log p.2) := fun s r => by
    rw [J, ← imCLM_apply, ← imCLM.integral_comp_comm (iJ s r)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [imCLM_apply, im_ofReal_mul, exp_ofReal_mul_I_im])
  have S := sym_pos h x0
  have z' : (0:ℂ) = ((0:ℝ):ℂ) * I := by simp
  have mz' : -z = ((-ξ : ℝ):ℂ) * I := by rw [hz]; push_cast; ring
  have i1 : ∀ s r : ℝ, IntegrableOn (fun p : ℝ × ℝ => Lwt q p * Real.cos (s * Real.log p.1 + r * Real.log p.2)) LS := fun s r =>
    (iJ s r).re.congr (ae_of_all _ fun p => by simp only [RCLike.re_to_complex, re_ofReal_mul, exp_ofReal_mul_I_re])
  have i2 : ∀ s r : ℝ, IntegrableOn (fun p : ℝ × ℝ => Lwt q p * Real.sin (s * Real.log p.1 + r * Real.log p.2)) LS := fun s r =>
    (iJ s r).im.congr (ae_of_all _ fun p => by simp only [RCLike.im_to_complex, im_ofReal_mul, exp_ofReal_mul_I_im])
  have c1 : c = ∫ p in LS, Lwt q p * Real.cos (0 * Real.log p.1 + 0 * Real.log p.2) := by
    rw [← re 0 0, ← z', B0, ofReal_re]
  have S1 : ∫ p in LS, Lwt q p * (1 + Real.cos (ξ * Real.log p.1 - ξ * Real.log p.2)) = c + (cBhat q.1 q.2 z (-z)).re := by
    rw [mz', hz, re, c1, ← integral_add (i1 _ _) (i1 _ _)]
    exact integral_congr_ae (ae_of_all _ fun p => by
      simp only [neg_mul, ← sub_eq_add_neg, zero_mul, add_zero, Real.cos_zero]; ring)
  have S2 : ∫ p in LS, Lwt q p * (Real.cos (ξ * Real.log p.1) + Real.cos (ξ * Real.log p.2)) = M.re := by
    rw [hM, add_re, hz, z', re, re, ← integral_add (i1 _ _) (i1 _ _)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [zero_mul, add_zero, zero_add]; ring)
  have S3 : ∫ p in LS, Lwt q p * (Real.sin (ξ * Real.log p.1) + Real.sin (ξ * Real.log p.2)) = M.im := by
    rw [hM, add_im, hz, z', im, im, ← integral_add (i2 _ _) (i2 _ _)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [zero_mul, add_zero, zero_add]; ring)
  rw [S1, S2, S3, ← hk, ← cn_PP ha hb h.2.2 z z0, B0, re_ofReal_mul] at S
  -- the two bounds on `p_a` and `Z`
  have mu := cn_mu ha hb h.2.2 z z0
  rw [B0, ← hM] at mu
  have Zn := cn_Z_norm l0 h.2.2 z z0
  have nz := cZ_ne l0 h.2.2 z z0
  have disk := cn_disk ha hb h.2.2 z z0
  generalize cP q.1 z = p at S mu disk
  generalize cP q.2 z = r at S mu
  generalize cZ (q.1 + q.2) z = Z at mu Zn nz disk
  have pZ : p / Z * Z = p := div_mul_cancel₀ p nz
  set w := p / Z with hw
  have wd : normSq w ≤ w.re := by
    have := pow_le_pow_left₀ (norm_nonneg _) disk 2
    rw [Complex.sq_norm, normSq_apply] at this
    rw [normSq_apply]
    simp at this
    nlinarith only [this]
  have w1 : ‖w‖ ≤ 1 := by
    have := norm_le_insert' w (1/2)
    have h2 : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    linarith only [this, h2, disk]
  have pn : ‖p‖ ≤ 1 := by rw [← pZ, norm_mul]; exact mul_le_one₀ w1 (norm_nonneg _) Zn
  have G : normSq p ≤ ((starRingEnd ℂ) p * Z).re := by
    have e : (starRingEnd ℂ) p * Z = (starRingEnd ℂ) w * (normSq Z : ℂ) := by
      rw [← pZ, map_mul, mul_assoc, ← normSq_eq_conj_mul_self]
    rw [e, mul_comm, re_ofReal_mul, conj_re, ← pZ, map_mul, mul_comm (normSq w)]
    exact mul_le_mul_of_nonneg_left wd (normSq_nonneg _)
  set D := (k - z) / (k + z) with hD
  have Dn : ‖D‖ = 1 := by
    have : (starRingEnd ℂ) ((k:ℂ) + z) = k - z := by apply Complex.ext <;> simp [z0]
    rw [hD, norm_div, ← this, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 n)]
  have bnd : ((starRingEnd ℂ) p * Z * D).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, Dn, mul_one]
    exact mul_le_one₀ pn (norm_nonneg _) Zn
  -- the equation, multiplied by `k + z` and by `conj p Z`
  have R1 : t * (k * M.re - ξ * M.im - k * c) = -(c * k * (1 - t)) := by
    have e : ((t:ℂ) * ((k + z) * M)) = c * (t * (k + z) - (1 - t) * (k - z)) := by
      rw [hD] at E1; field_simp at E1; linear_combination E1
    have := congrArg Complex.re e
    simp only [hz, mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im] at this
    linear_combination this
  have R2 : t * ((starRingEnd ℂ) p * r).re = t * (((starRingEnd ℂ) p * Z).re - normSq p) - (1 - t) * ((starRingEnd ℂ) p * Z * D).re := by
    have e : (t:ℂ) * r = (t - (1 - t) * D) * Z - t * p := by
      have mZ : M * Z = c * (p + r) := by rw [mu]; field_simp
      have : (c:ℂ) * (t * r) = c * ((t - (1 - t) * D) * Z - t * p) := by linear_combination Z * E1 - t * mZ
      exact mul_left_cancel₀ cn this
    have := congrArg (fun x => ((starRingEnd ℂ) p * x).re) e
    rw [show (starRingEnd ℂ) p * (t * r) = t * ((starRingEnd ℂ) p * r) by ring, re_ofReal_mul,
      show (starRingEnd ℂ) p * ((t - (1 - t) * D) * Z - t * p) = ((t:ℝ):ℂ) * ((starRingEnd ℂ) p * Z) - ((1 - t : ℝ):ℂ) *
        ((starRingEnd ℂ) p * Z * D) - ((t:ℝ):ℂ) * ((starRingEnd ℂ) p * p) by push_cast; ring, sub_re, sub_re, re_ofReal_mul,
      re_ofReal_mul, re_ofReal_mul, ← normSq_eq_conj_mul_self, ofReal_re] at this
    rw [this]; ring
  have ck := mul_pos c0 h0
  rcases t0.eq_or_lt with e | tp
  · rw [← e] at R1; linarith only [R1, ck]
  have S' := mul_lt_mul_of_pos_left S tp
  have X : 0 ≤ c * k * (t * ((starRingEnd ℂ) p * r).re + (1 - t)) := mul_nonneg ck.le (by
    rw [R2]
    linarith only [mul_nonneg t0 (sub_nonneg.2 G), mul_le_mul_of_nonneg_left bnd (sub_nonneg.2 t1)])
  linarith only [S', R1, X]

end
end Smol1
