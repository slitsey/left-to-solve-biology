import Pos.LeftLimit17
import Pos.LeftLimit18
import Pos.LeftLimit19
/-! CONTINUATION-SHORT 3, identity (3). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- swapping a weighted translation difference with `∫ dv` -/
lemma Lswap {f : ℝ → ℝ} {C : ℝ} {L : NNReal} (lf : LipschitzWith L f) (bf : ∀ x, |f x| ≤ C) {S : Set ℝ}
    (mS : MeasurableSet S) {w l : ℝ → ℝ} (mw : Measurable w) (ml : Measurable l)
    (wl : IntegrableOn (fun u => w u * l u) S) :
    Continuous (fun v => ∫ u in S, w u * (f (v + l u) - f v)) ∧
    GoodL f (fun N => ∫ v in (-N)..N, ∫ u in S, w u * (f (v + l u) - f v)) := by
  have cf := lf.continuous
  have mf := cf.measurable
  have bd : ∀ v u, ‖w u * (f (v + l u) - f v)‖ ≤ L * ‖w u * l u‖ := by
    intro v u
    have h := lf.dist_le_mul (v + l u) v
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h
    rw [norm_mul, norm_mul, Real.norm_eq_abs (f _ - _), Real.norm_eq_abs (l u)]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have m2 : ∀ v, AEStronglyMeasurable (fun u => w u * (f (v + l u) - f v)) (volume.restrict S) := fun v =>
    Measurable.aestronglyMeasurable (by fun_prop)
  have c : Continuous (fun v => ∫ u in S, w u * (f (v + l u) - f v)) :=
    continuous_of_dominated m2 (fun v => ae_of_all _ fun u => bd v u) (wl.norm.const_mul _)
      (ae_of_all _ fun u => by fun_prop)
  have sw : ∀ N : ℝ, (∫ v in (-N)..N, ∫ u in S, w u * (f (v + l u) - f v))
        = (∫ u in S, w u * ∫ v in (-N)..N, (f (v + l u) - f v)) ∧
      AEStronglyMeasurable (fun u => w u * ∫ v in (-N)..N, (f (v + l u) - f v)) (volume.restrict S) := by
    intro N
    have I : Integrable (Function.uncurry fun v u => w u * (f (v + l u) - f v))
        ((volume.restrict (uIoc (-N) N)).prod (volume.restrict S)) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (-N) N)) := by
        unfold uIoc; infer_instance
      have m : Measurable (Function.uncurry fun v u => w u * (f (v + l u) - f v)) := by
        unfold Function.uncurry; fun_prop
      refine ((wl.norm.const_mul (L:ℝ)).comp_snd (volume.restrict (uIoc (-N) N))).mono' m.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      exact bd p.1 p.2
    have e : ∀ u, ∫ v in uIoc (-N) N, w u * (f (v + l u) - f v)
        = w u * ∫ v in uIoc (-N) N, (f (v + l u) - f v) := fun u => integral_const_mul _ _
    have key : ∀ u, w u * (∫ v in (-N)..N, (f (v + l u) - f v))
        = (if -N ≤ N then (1:ℝ) else -1) * ∫ v in uIoc (-N) N, w u * (f (v + l u) - f v) := by
      intro u
      rw [e, intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_integral_swap I]
      simp only [key]
      rw [integral_const_mul, smul_eq_mul]
    · simp only [key]
      exact I.integral_prod_right.aestronglyMeasurable.const_mul _
  refine ⟨c, ?_⟩
  have G := GoodL.shift (f := f) (S := S) mS (w := w) (l := l) (L := fun _ => 1) (g := fun _ => f)
    (fun _ _ => cf) (M := C) (fun _ _ => bf) wl (fun N => (sw N).2) (fun t1 t2 _ _ => ⟨t1, t2⟩)
  simpa only [(sw _).1] using G

lemma log_le_pow {z e : ℝ} (z1 : 1/2 < z) (e0 : 0 < e) (e1 : e ≤ 1) : |log z| ≤ (2 / e) * z ^ e := by
  have z0 : 0 < z := by linarith only [z1]
  have P := rpow_pos_of_pos z0 e
  rcases le_total 1 z with c | c
  · rw [abs_of_nonneg (log_nonneg c)]
    refine (log_le_rpow_div z0.le e0).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [P]) e0.le
  · rw [abs_of_nonpos (log_nonpos z0.le c)]
    have h1 : -log z ≤ 1 := by
      have h := one_sub_inv_le_log_of_pos z0
      have : z⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ z0 two_pos]; linarith only [z1]
      linarith only [h, this]
    have h2 : 1/2 ≤ z ^ e := by
      have h := rpow_le_rpow_of_exponent_ge z0 c e1
      rw [rpow_one] at h; linarith only [h, z1]
    have h3 : 1 ≤ 2 / e * z ^ e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ e0]; linarith only [h2, e1]
    exact h1.trans h3

/-- weights of the upper tail -/
lemma wA {i : ℝ} (i0 : 0 < i) (i1 : i < 1) :
    IntegrableOn (fun z : ℝ => z ^ (-1 - i)) (Ioi (1/2)) ∧
    IntegrableOn (fun z : ℝ => z ^ (-1 - i) * log z) (Ioi (1/2)) := by
  have h2 : (0:ℝ) < 1/2 := by norm_num
  refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith only [i0]) h2, ?_⟩
  refine ((integrableOn_Ioi_rpow_of_lt (show -1 - i/2 < -1 by linarith only [i0]) h2).const_mul (2 / (i/2))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
  have z1 : (1/2 : ℝ) < z := hz
  have z0 : 0 < z := by linarith only [z1]
  have P := rpow_nonneg z0.le (-1 - i)
  rw [norm_mul, Real.norm_of_nonneg P, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (log_le_pow (e := i / 2) z1 (by linarith only [i0]) (by linarith only [i1])) P).trans_eq ?_
  have : z ^ (-1 - i/2) = z ^ (-1 - i) * z ^ (i/2) := by rw [← rpow_add z0]; ring_nf
  rw [this]; ring

lemma qb {j u : ℝ} (j0 : 0 < j) (j1 : j < 1) (u0 : 0 < u) (u1 : u < 1/2) :
    1 ≤ (1 - u) ^ (-1 - j) ∧ (1 - u) ^ (-1 - j) ≤ 4 ∧ |1 - (1 - u) ^ (-1 - j)| ≤ 8 * u ∧
    |log (1 - u)| ≤ 2 * u := by
  have r0 : 0 < 1 - u := by linarith only [u1]
  have r1 : 1 - u ≤ 1 := by linarith only [u0]
  have h1 : 1 ≤ (1 - u) ^ (-1 - j) := one_le_rpow_of_pos_of_le_one_of_nonpos r0 r1 (by linarith only [j0])
  have h2 : (1 - u) ^ (-1 - j) ≤ ((1 - u) ^ 2)⁻¹ := by
    have := rpow_le_rpow_of_exponent_ge r0 r1 (show -2 ≤ -1 - j by linarith only [j1])
    rwa [rpow_neg r0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast] at this
  have r2 : 1/4 ≤ (1 - u) ^ 2 := by nlinarith only [u1, r0]
  have h3 : ((1 - u) ^ 2)⁻¹ ≤ 1 + 8 * u := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : 0 ≤ u * ((1 - 2 * u) * (6 - 4 * u)) :=
      mul_nonneg u0.le (mul_nonneg (by linarith only [u1]) (by linarith only [u1]))
    nlinarith only [this, sq_nonneg u]
  have h4 : ((1 - u) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [r2]
  refine ⟨h1, h2.trans h4, ?_, ?_⟩
  · rw [abs_of_nonpos (by linarith only [h1])]; linarith only [h2, h3]
  · rw [abs_of_nonpos (log_nonpos r0.le r1)]
    have h := one_sub_inv_le_log_of_pos r0
    have : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      have e : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      rw [e, div_le_iff₀ r0]; nlinarith only [u0, u1]
    linarith only [h, this]

/-- weights on the lower half -/
lemma wB {i j : ℝ} (i0 : 0 < i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1) :
    IntegrableOn (fun u : ℝ => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j))) (Ioo 0 (1/2)) ∧
    IntegrableOn (fun u : ℝ => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * log u) (Ioo 0 (1/2)) ∧
    IntegrableOn (fun u : ℝ => u ^ (-1 - i) * (1 - u) ^ (-1 - j) * log (1 - u)) (Ioo 0 (1/2)) := by
  have h2 : (0:ℝ) < 1/2 := by norm_num
  have I : ∀ e : ℝ, -1 < e → IntegrableOn (fun u : ℝ => u ^ e) (Ioo 0 (1/2)) := fun e e1 =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h2.le).1 (intervalIntegral.intervalIntegrable_rpow' e1)
  have pw : ∀ u : ℝ, 0 < u → u ^ (-1 - i) * u = u ^ (-i) := fun u u0 => by
    conv_lhs => arg 2; rw [← rpow_one u]
    rw [← rpow_add u0]; ring_nf
  have m : ∀ (F G : ℝ → ℝ), Measurable F → IntegrableOn G (Ioo 0 (1/2)) →
      (∀ u, 0 < u → u < 1/2 → |F u| ≤ G u) → IntegrableOn F (Ioo 0 (1/2)) := by
    intro F G mF iG h
    exact iG.mono' mF.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => by
      rw [Real.norm_eq_abs]; exact h u hu.1 hu.2))
  have b1 : ∀ u : ℝ, 0 < u → u < 1/2 → |u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j))| ≤ 8 * u ^ (-i) := by
    intro u u0 u1
    have P := rpow_nonneg u0.le (-1 - i)
    rw [abs_mul, abs_of_nonneg P, ← pw u u0]
    exact (mul_le_mul_of_nonneg_left (qb j0 j1 u0 u1).2.2.1 P).trans_eq (by ring)
  refine ⟨m _ _ (by fun_prop) ((I (-i) (by linarith only [i1])).const_mul 8) b1, ?_, ?_⟩
  · set e : ℝ := (1 - i) / 2 with he
    have e0 : 0 < e := by simp only [he]; linarith only [i1]
    refine m _ _ (by fun_prop) ((I (-i - e) (by simp only [he]; linarith only [i1])).const_mul (8 / e)) fun u u0 u1 => ?_
    have l : |log u| ≤ u ^ (-e) / e := by
      have h := log_le_rpow_div (inv_nonneg.2 u0.le) e0
      rw [log_inv, inv_rpow u0.le, ← rpow_neg u0.le] at h
      rwa [abs_of_nonpos (log_nonpos u0.le (by linarith only [u1]))]
    have P := rpow_nonneg u0.le (-i)
    rw [abs_mul]
    refine (mul_le_mul (b1 u u0 u1) l (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show -i - e = -i + -e by ring, rpow_add u0]; ring
  · refine m _ _ (by fun_prop) ((I (-i) (by linarith only [i1])).const_mul 8) fun u u0 u1 => ?_
    have q := qb j0 j1 u0 u1
    have P := rpow_nonneg u0.le (-1 - i)
    have Q : 0 ≤ (1 - u) ^ (-1 - j) := zero_le_one.trans q.1
    rw [abs_mul, abs_mul, abs_of_nonneg P, abs_of_nonneg Q, ← pw u u0]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left q.2.1 P) q.2.2.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- bounds for the two integrands on the lower half -/
lemma KE_bounds {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {f : ℝ → ℝ} {δ C : ℝ} {L : NNReal}
    (lf : LipschitzWith L f) (δ0 : 0 < δ) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C) :
    ∃ B : ℝ, ∀ v u : ℝ, 0 < u → u < 1/2 →
      |Lk q u * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v)| ≤ B * u ^ (-q.1) ∧
      |Lk q u * f v * Lbrk q u (f (v + log u) / f v) (f (v + log (1 - u)) / f v)| ≤ B * u ^ (-q.1) := by
  obtain ⟨b0, ba, hl⟩ := h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have C0 : 0 < C := δ0.trans_le ((bf 0).1.trans (bf 0).2)
  have L0 : (0:ℝ) ≤ L := L.2
  set R : ℝ := C / δ with hR
  have R0 : 0 < R := div_pos C0 δ0
  set M : ℝ := 2 * L / δ with hM
  have M0 : 0 ≤ M := by positivity
  set Y : ℝ := (R + 1) ^ 2 with hY
  refine ⟨8 * (2 * C) * M + (16 * C * Y + 8 * C * R * (M ^ 2 * R) + 8 * C * M ^ 2), fun v u u0 u1 => ?_⟩
  set F := f v with hF
  set A := f (v + log u) with hA
  set B := f (v + log (1 - u)) with hB
  have F0 : 0 < F := δ0.trans_le (bf v).1
  have A0 : 0 < A := δ0.trans_le (bf _).1
  have B0 : 0 < B := δ0.trans_le (bf _).1
  obtain ⟨_, k1, k2, k3, k4⟩ := Lk_facts ⟨b0, ba, hl⟩ u0 u1
  have k0 := (Lk_facts ⟨b0, ba, hl⟩ u0 u1).1
  have P := rpow_nonneg u0.le (-q.1)
  have dB : |B - F| ≤ L * (2 * u) := by
    have h := lf.dist_le_mul (v + log (1 - u)) v
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (qb a0 a1 u0 u1).2.2.2 L0)
  have pw : u ^ (-1 - q.1) * u = u ^ (-q.1) := by
    conv_lhs => arg 2; rw [← rpow_one u]
    rw [← rpow_add u0]; ring_nf
  have dz : |B / F - 1| ≤ M * u := by
    have e : B / F - 1 = (B - F) / F := by field_simp
    rw [e, abs_div, abs_of_pos F0]
    refine (div_le_div₀ (by positivity) dB δ0 (bf v).1).trans_eq ?_
    simp only [hM]; ring
  have zR : ∀ x : ℝ, δ ≤ x → x ≤ C → x / F ≤ R ∧ (x / F)⁻¹ ≤ R := fun x x1 x2 => by
    refine ⟨div_le_div₀ C0.le x2 δ0 (bf v).1, ?_⟩
    rw [inv_div]; exact div_le_div₀ C0.le (bf v).2 δ0 x1
  have W : |Lk q u * ((A - F) * (B - F) / F)| ≤ 8 * (2 * C) * M * u ^ (-q.1) := by
    have e : (A - F) * (B - F) / F = (A - F) * (B / F - 1) := by field_simp
    have dA : |A - F| ≤ 2 * C := (abs_sub _ _).trans (by
      rw [abs_of_pos A0, abs_of_pos F0]; linarith only [(bf v).2, (bf (v + log u)).2, hA, hF])
    rw [e, abs_mul, abs_mul, abs_of_pos k0]
    refine (mul_le_mul k3 (mul_le_mul dA dz (abs_nonneg _) (by positivity)) (by positivity)
      (mul_nonneg (by norm_num) (rpow_nonneg u0.le _))).trans_eq ?_
    rw [← pw]; ring
  refine ⟨W.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) P), ?_⟩
  set y := A / F with hy
  set z := B / F with hz
  have y0 : 0 < y := div_pos A0 F0
  have z0 : 0 < z := div_pos B0 F0
  have yR := zR A (bf _).1 (bf _).2
  have zz := zR B (bf _).1 (bf _).2
  have ey : |Le y| ≤ Y := by
    rw [abs_of_nonneg (Le_nn y0)]
    refine (Le_le y0).trans ?_
    simp only [hY]
    exact sq_le_sq' (by linarith only [y0, R0]) (by linarith only [yR.1])
  have z2 : (z - 1) ^ 2 ≤ (M * u) ^ 2 := by
    have := abs_le.1 dz
    exact sq_le_sq' this.1 this.2
  have ez : |Le z| ≤ (M * u) ^ 2 := by rw [abs_of_nonneg (Le_nn z0)]; exact (Le_le z0).trans z2
  have dzz : |Ld z| ≤ (M * u) ^ 2 * R := by
    rw [abs_of_nonneg (Ld_nn z0)]
    refine (Ld_le z0).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul z2 zz.2 (inv_nonneg.2 z0.le) (sq_nonneg _)
  set N := Lk q u * Lq q u with hN
  set N' := Lk q u * Lq q (1 - u) with hN'
  have NN : N = LN q u := by simp only [hN, Lq]; rw [mul_div_cancel₀ _ k0.ne']
  have N'0 : 0 ≤ N' := mul_nonneg k0.le (Lq_nn (by linarith only [u1]) (by linarith only [u0]))
  have e : Lk q u * F * Lbrk q u y z = F * ((Lk q u - N) * Le y) + F * (Lk q u * y * Ld z) - F * (N' * Le z) := by
    simp only [Lbrk, hN, hN']; ring
  have F1 : |F| ≤ C := by rw [abs_of_pos F0]; exact (bf v).2
  have u2 : u ^ (-1 - q.1) * u ^ 2 ≤ u ^ (-q.1) := by
    rw [sq, ← mul_assoc, pw]; exact mul_le_of_le_one_right P (by linarith only [u1])
  have T1 : |F * ((Lk q u - N) * Le y)| ≤ 16 * C * Y * u ^ (-q.1) := by
    have h0 : 0 ≤ Lk q u - N := by rw [NN]; exact k1.le
    have h1 : Lk q u - N ≤ 16 * u ^ (-q.1) := by rw [NN]; exact k2
    have h2 : 0 ≤ 16 * u ^ (-q.1) := h0.trans h1
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul F1 (mul_le_mul h1 ey (abs_nonneg _) h2) (mul_nonneg h0 (abs_nonneg _)) C0.le).trans_eq
      (by ring)
  have T2 : |F * (Lk q u * y * Ld z)| ≤ 8 * C * R * (M ^ 2 * R) * u ^ (-q.1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos k0, abs_of_pos y0]
    refine (mul_le_mul F1 (mul_le_mul (mul_le_mul k3 yR.1 y0.le (mul_nonneg (by norm_num) (rpow_nonneg u0.le _)))
      dzz (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg u0.le _)) R0.le))
      (mul_nonneg (mul_nonneg k0.le y0.le) (abs_nonneg _)) C0.le).trans ?_
    refine (le_of_eq (show _ = 8 * C * R * (M ^ 2 * R) * (u ^ (-1 - q.1) * u ^ 2) by ring)).trans ?_
    exact mul_le_mul_of_nonneg_left u2 (by positivity)
  have T3 : |F * (N' * Le z)| ≤ 8 * C * M ^ 2 * u ^ (-q.1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg N'0]
    refine (mul_le_mul F1 (mul_le_mul (k4.trans k3) ez (abs_nonneg _)
      (mul_nonneg (by norm_num) (rpow_nonneg u0.le _))) (mul_nonneg N'0 (abs_nonneg _)) C0.le).trans ?_
    refine (le_of_eq (show _ = 8 * C * M ^ 2 * (u ^ (-1 - q.1) * u ^ 2) by ring)).trans ?_
    exact mul_le_mul_of_nonneg_left u2 (by positivity)
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add T1 T2)) T3).trans ?_)
  have : 0 ≤ 8 * (2 * C) * M * u ^ (-q.1) := mul_nonneg (by positivity) P
  linarith only [this]

set_option maxHeartbeats 400000 in
/-- `∫K - ∫E(f)` is an end error -/
lemma K_LEn {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {f : ℝ → ℝ} {δ C : ℝ} {L : NNReal}
    (lf : LipschitzWith L f) (δ0 : 0 < δ) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C) :
    ∃ G : ℝ → ℝ, GoodL f G ∧ (∀ N : ℝ, 0 ≤ N →
      ∫ v in (-N)..N, LEn q f v = (∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2),
        Lk q u * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v)) - G N) := by
  obtain ⟨b0, ba, hl⟩ := h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have cf := lf.continuous
  have mf := cf.measurable
  have f0 : ∀ v, 0 < f v := fun v => δ0.trans_le (bf v).1
  have C0 : 0 < C := (f0 0).trans_le (bf 0).2
  have L0 : (0:ℝ) ≤ L := L.2
  set R : ℝ := C / δ with hR
  set ME : ℝ := C * (R + 1) ^ 2 with hME
  set E : ℝ → ℝ → ℝ := fun w v => f v * Le (f (v + log w) / f v) with hE
  have ceq : ∀ w : ℝ, Continuous (E w) := by
    intro w
    have c1 : Continuous (fun v => f (v + log w) / f v) :=
      (cf.comp (continuous_id.add continuous_const)).div cf fun v => (f0 v).ne'
    have c2 : Continuous (fun v => Le (f (v + log w) / f v)) := by
      unfold Le
      exact ((c1.mul (c1.log fun v => (div_pos (f0 _) (f0 v)).ne')).sub c1).add continuous_const
    exact cf.mul c2
  have bE : ∀ w v, |E w v| ≤ ME := by
    intro w v
    have y0 : 0 < f (v + log w) / f v := div_pos (f0 _) (f0 v)
    have yR : f (v + log w) / f v ≤ R := div_le_div₀ C0.le (bf _).2 δ0 (bf v).1
    have R0 : 0 < R := div_pos C0 δ0
    simp only [hE, hME]
    rw [abs_mul, abs_of_pos (f0 v), abs_of_nonneg (Le_nn y0)]
    exact mul_le_mul (bf v).2 ((Le_le y0).trans (sq_le_sq' (by linarith only [y0, R0]) (by linarith only [yR])))
      (Le_nn y0) C0.le
  have ME0 : 0 ≤ ME := (abs_nonneg _).trans (bE 0 0)
  set l : ℝ → ℝ := fun w => -log (1 + w) with hl'
  have lb : ∀ w : ℝ, 0 < w → |l w| ≤ w := by
    intro w w0
    simp only [hl']
    rw [abs_neg, abs_of_nonneg (log_nonneg (by linarith only [w0]))]
    have := log_le_sub_one_of_pos (show 0 < 1 + w by linarith only [w0])
    linarith only [this]
  have mLN : Measurable (LN q) := by unfold LN; fun_prop
  have LNb : ∀ w : ℝ, 0 < w → w ≤ 1 → 0 ≤ LN q w ∧ LN q w ≤ 4 * w ^ (-1 - q.1) := by
    intro w w0 w1
    have p1 := rpow_nonneg w0.le (-1 - q.1)
    have p2 := rpow_nonneg w0.le (-1 - q.2)
    have p12 : w ^ (-1 - q.2) ≤ w ^ (-1 - q.1) := rpow_le_rpow_of_exponent_ge w0 w1 (by linarith only [ba])
    have s1 : (1 + w) ^ (q.1 + q.2) ≤ 2 := by
      refine (rpow_le_rpow (by linarith only [w0]) (by linarith only [w1] : 1 + w ≤ 2)
        (by linarith only [a0, b0])).trans ?_
      exact (rpow_le_rpow_of_exponent_le one_le_two hl.le).trans_eq (rpow_one 2)
    have s0 := rpow_nonneg (show 0 ≤ 1 + w by linarith only [w0]) (q.1 + q.2)
    refine ⟨mul_nonneg s0 (add_nonneg p1 p2), ?_⟩
    unfold LN
    exact (mul_le_mul s1 (show _ ≤ 2 * w ^ (-1 - q.1) by linarith only [p12]) (add_nonneg p1 p2)
      zero_le_two).trans_eq (by ring)
  have pw : ∀ w : ℝ, 0 < w → w ^ (-1 - q.1) * w = w ^ (-q.1) := fun w w0 => by
    conv_lhs => arg 2; rw [← rpow_one w]
    rw [← rpow_add w0]; ring_nf
  have I1 : IntegrableOn (fun w : ℝ => w ^ (-q.1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith only [a1]))
  have wl : IntegrableOn (fun w => LN q w * l w) (Ioo 0 1) := by
    refine (I1.const_mul 4).mono' (Measurable.aestronglyMeasurable (by simp only [hl']; fun_prop))
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun w hw => ?_))
    obtain ⟨n0, n1⟩ := LNb w hw.1 hw.2.le
    rw [norm_mul, Real.norm_of_nonneg n0, Real.norm_eq_abs, ← pw w hw.1]
    exact (mul_le_mul n1 (lb w hw.1) (abs_nonneg _) (mul_nonneg (by norm_num)
      (rpow_nonneg hw.1.le _))).trans_eq (by ring)
  -- continuity in both variables
  have jE : ∀ {X : Type} [TopologicalSpace X] (v w : X → ℝ), Continuous v → Continuous w → (∀ x, 0 < w x) →
      Continuous (fun x => E (w x) (v x)) := by
    intro X _ v w cv cw w0
    have c1 : Continuous (fun x => f (v x + log (w x)) / f (v x)) :=
      (cf.comp (cv.add (cw.log fun x => (w0 x).ne'))).div (cf.comp cv) fun x => (f0 _).ne'
    have c2 : Continuous (fun x => Le (f (v x + log (w x)) / f (v x))) := by
      unfold Le
      exact ((c1.mul (c1.log fun x => (div_pos (f0 _) (f0 _)).ne')).sub c1).add continuous_const
    exact (cf.comp cv).mul c2
  have G := fun N : ℝ => shift_bound (g := E 0) (ceq 0) (bE 0) N 0
  set P : ℝ → ℝ → ℝ := fun N w => ∫ v in (-N)..N, E w v with hP
  set Q : ℝ → ℝ → ℝ := fun N w => ∫ v in (-N)..N, E w (v + l w) with hQ
  set D : ℝ → ℝ := fun N => ∫ w in Ioo (0:ℝ) 1, LN q w * ∫ v in (-N)..N, (E w (v + l w) - E w v) with hD
  have PQ : ∀ N w, ∫ v in (-N)..N, (E w (v + l w) - E w v) = Q N w - P N w := fun N w =>
    intervalIntegral.integral_sub (((ceq w).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      ((ceq w).intervalIntegrable _ _)
  -- measurability in `w`
  have mPQ : ∀ N, AEStronglyMeasurable (fun w => LN q w * ∫ v in (-N)..N, (E w (v + l w) - E w v))
      (volume.restrict (Ioo 0 1)) := by
    intro N
    have m : Measurable (fun p : ℝ × ℝ => E p.1 (p.2 + l p.1) - E p.1 p.2) := by
      simp only [hE, Le, hl']; fun_prop
    have s : StronglyMeasurable (fun w => ∫ v in uIoc (-N) N, (E w (v + l w) - E w v)) :=
      m.stronglyMeasurable.integral_prod_right'
    have e : (fun w => ∫ v in (-N)..N, (E w (v + l w) - E w v))
        = fun w => (if -N ≤ N then (1:ℝ) else -1) • ∫ v in uIoc (-N) N, (E w (v + l w) - E w v) :=
      funext fun w => intervalIntegral.intervalIntegral_eq_integral_uIoc _ _ _ _
    refine mLN.aestronglyMeasurable.mul ?_
    rw [e]
    simp only [smul_eq_mul]
    exact (s.measurable.const_mul _).aestronglyMeasurable
  have gD : GoodL f D := by
    refine GoodL.shift (f := f) (S := Ioo 0 1) measurableSet_Ioo (w := LN q) (l := l) (L := fun _ => 0) (g := E)
      (fun w _ => ceq w) (M := ME) (fun w _ => bE w) wl mPQ (fun t1 t2 w _ => ?_)
    have lim : ∀ F : Filter ℝ, Tendsto (fun v => v + log w) F F → Tendsto f F (𝓝 1) → Tendsto (E w) F (𝓝 0) := by
      intro F tr tf
      have y := (tf.comp tr).div tf one_ne_zero
      rw [div_one] at y
      have e := ((y.mul (y.log one_ne_zero)).sub y).add_const 1
      simp only [log_one, mul_zero, zero_sub, neg_add_cancel] at e
      have := tf.mul e
      rw [mul_zero] at this
      exact this
    exact ⟨lim _ (tendsto_atTop_add_const_right _ _ tendsto_id) t1,
      lim _ (tendsto_atBot_add_const_right _ _ tendsto_id) t2⟩
  refine ⟨fun N => -D N, ?_, fun N N0 => ?_⟩
  · have := gD.mul (-1)
    simpa only [neg_one_mul] using this
  have NN : -N ≤ N := by linarith only [N0]
  set K : ℝ → ℝ → ℝ := fun v u => Lk q u * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v) with hK
  set En : ℝ → ℝ → ℝ := fun v u =>
    Lk q u * f v * Lbrk q u (f (v + log u) / f v) (f (v + log (1 - u)) / f v) with hEn
  obtain ⟨B, Bd⟩ := KE_bounds ⟨b0, ba, hl⟩ lf δ0 bf
  have mK : Measurable (fun p : ℝ × ℝ => K p.1 p.2 - En p.1 p.2) := by
    simp only [hK, hEn, Lk, Lbrk, Lq, LN, Le, Ld]; fun_prop
  have B0 : 0 ≤ B := by
    have h := (abs_nonneg _).trans (Bd 0 (1/4) (by norm_num) (by norm_num)).1
    exact nonneg_of_mul_nonneg_left h (rpow_pos_of_pos (by norm_num) _)
  have mKv : ∀ v, Measurable (fun u => K v u - En v u) := fun v => mK.comp measurable_prodMk_left
  have maj : IntegrableOn (fun u : ℝ => 2 * B * u ^ (-q.1)) (Ioo 0 (1/2)) :=
    (I1.mono_set (Ioo_subset_Ioo_right (by norm_num))).const_mul _
  have KEb : ∀ v u : ℝ, u ∈ Ioo (0:ℝ) (1/2) → ‖K v u - En v u‖ ≤ 2 * B * u ^ (-q.1) := by
    intro v u hu
    have h := Bd v u hu.1 hu.2
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))
  -- the value of the truncated double integral
  set Φ : ℝ → ℝ := fun d => ∫ v in (-N)..N, ∫ u in d..(1/2), (K v u - En v u) with hΦ
  have Pc : ∀ d : ℝ, 0 < d → ContinuousOn (fun w => LN q w * P N w) (Ici d) ∧
      ContinuousOn (fun w => LN q w * Q N w) (Ici d) := by
    intro d d0
    have cLN : ContinuousOn (LN q) (Ici d) := by
      unfold LN
      refine ContinuousOn.mul ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr
        (by linarith only [a0, b0])) (ContinuousOn.add ?_ ?_) <;>
        exact continuousOn_id.rpow_const fun x (hx : d ≤ x) => Or.inl (d0.trans_le hx).ne'
    have cm : Continuous (fun w : ℝ => max w d) := continuous_id.max continuous_const
    have m0 : ∀ w : ℝ, 0 < max w d := fun w => d0.trans_le (le_max_right _ _)
    have cP : Continuous (fun w => ∫ v in (-N)..N, E (max w d) v) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (jE (fun p : ℝ × ℝ => p.2) (fun p => max p.1 d) continuous_snd (cm.comp continuous_fst) fun p => m0 _) _ _
    have cl : Continuous (fun w : ℝ => l (max w d)) := by
      simp only [hl']
      exact ((continuous_const.add cm).log fun w =>
        (by have := m0 w; linarith only [this] : (0:ℝ) < 1 + max w d).ne').neg
    have cQ : Continuous (fun w => ∫ v in (-N)..N, E (max w d) (v + l (max w d))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (jE (fun p : ℝ × ℝ => p.2 + l (max p.1 d)) (fun p => max p.1 d)
          (continuous_snd.add (cl.comp continuous_fst)) (cm.comp continuous_fst) fun p => m0 _) _ _
    refine ⟨cLN.mul (cP.continuousOn.congr fun w (hw : d ≤ w) => ?_),
      cLN.mul (cQ.continuousOn.congr fun w (hw : d ≤ w) => ?_)⟩
    · simp only [hP, max_eq_left hw]
    · simp only [hQ, max_eq_left hw]
  have val : ∀ d : ℝ, 0 < d → d < 1/4 → Φ d = (∫ w in d..(1 - d), LN q w * P N w)
      - ∫ w in (d / (1 - d))..1, LN q w * Q N w := by
    intro d d0 d4
    have d2 : d ≤ 1/2 := by linarith only [d4]
    have mem : ∀ u ∈ uIcc d (1/2 : ℝ), 0 < u ∧ u ≤ 1/2 := fun u hu => by
      rw [uIcc_of_le d2] at hu; exact ⟨d0.trans_le hu.1, hu.2⟩
    obtain ⟨cP, cQ⟩ := Pc d d0
    have d' : d ≤ d / (1 - d) := by
      rw [le_div_iff₀ (by linarith only [d4])]; nlinarith only [d0]
    have dp : 0 < d / (1 - d) := d0.trans_le d'
    -- clamp
    set c : ℝ → ℝ := fun u => max d (min u (1/2)) with hc
    have cc : Continuous c := by simp only [hc]; fun_prop
    have c1 : ∀ u, 0 < c u ∧ c u ≤ 1/2 := fun u =>
      ⟨d0.trans_le (le_max_left _ _), max_le d2 (min_le_right _ _)⟩
    have ceqc : ∀ u ∈ uIcc d (1/2 : ℝ), c u = u := fun u hu => by
      rw [uIcc_of_le d2] at hu; simp only [hc, min_eq_left hu.2, max_eq_right hu.1]
    set H : ℝ → ℝ → ℝ := fun v u => LN q (c u) * E (c u) v + Lk q (c u) * Lq q (1 - c u) * E (1 - c u) v
      - Lk q (c u) * E (c u / (1 - c u)) (v + log (1 - c u)) with hH
    have r0 : ∀ u, 0 < 1 - c u := fun u => by linarith only [(c1 u).2]
    have pt : ∀ v u : ℝ, u ∈ uIcc d (1/2 : ℝ) → K v u - En v u = H v u := by
      intro v u hu
      obtain ⟨u0, u1⟩ := mem u hu
      have u1' : 0 < 1 - u := by linarith only [u1]
      have kp : 0 < Lk q u := by
        unfold Lk
        have := rpow_pos_of_pos u0 (-1 - q.1)
        have := rpow_pos_of_pos u0 (-1 - q.2)
        have := rpow_pos_of_pos u1' (-1 - q.1)
        have := rpow_pos_of_pos u1' (-1 - q.2)
        positivity
      have NN : LN q u = Lk q u * Lq q u := by unfold Lq; rw [mul_div_cancel₀ _ kp.ne']
      have e1 : log (u / (1 - u)) = log u - log (1 - u) := log_div u0.ne' u1'.ne'
      have e2 : v + log (1 - u) + (log u - log (1 - u)) = v + log u := by ring
      simp only [hH, ceqc u hu, hK, hEn, hE, e1, e2, NN, Lbrk, Le, Ld]
      have F := (f0 v).ne'
      have A := (f0 (v + log u)).ne'
      have Bn := (f0 (v + log (1 - u))).ne'
      rw [log_div A F, log_div Bn F, log_div A Bn]
      field_simp
      ring
    have cH : Continuous (Function.uncurry H) := by
      have s : Continuous (fun p : ℝ × ℝ => c p.2) := cc.comp continuous_snd
      have s1 : Continuous (fun p : ℝ × ℝ => 1 - c p.2) := continuous_const.sub s
      have sp : ∀ p : ℝ × ℝ, 0 < c p.2 := fun p => (c1 _).1
      have sq : ∀ p : ℝ × ℝ, 0 < 1 - c p.2 := fun p => r0 _
      have p1 : ∀ e : ℝ, Continuous (fun p : ℝ × ℝ => c p.2 ^ e) := fun e =>
        s.rpow_const fun p => Or.inl (sp p).ne'
      have p2 : ∀ e : ℝ, Continuous (fun p : ℝ × ℝ => (1 - c p.2) ^ e) := fun e =>
        s1.rpow_const fun p => Or.inl (sq p).ne'
      have cN : Continuous (fun p : ℝ × ℝ => LN q (c p.2)) := by
        unfold LN
        exact ((continuous_const.add s).rpow_const fun p => Or.inr (by linarith only [a0, b0])).mul
          ((p1 _).add (p1 _))
      have cN' : Continuous (fun p : ℝ × ℝ => LN q (1 - c p.2)) := by
        unfold LN
        exact ((continuous_const.add s1).rpow_const fun p => Or.inr (by linarith only [a0, b0])).mul
          ((p2 _).add (p2 _))
      have ck : Continuous (fun p : ℝ × ℝ => Lk q (c p.2)) := by
        unfold Lk
        exact ((p1 _).mul (p2 _)).add ((p1 _).mul (p2 _))
      have ksym : ∀ x : ℝ, Lk q (1 - x) = Lk q x := fun x => by
        unfold Lk; rw [sub_sub_cancel]; ring
      have kne : ∀ p : ℝ × ℝ, Lk q (c p.2) ≠ 0 := fun p => by
        unfold Lk
        have := rpow_pos_of_pos (sp p) (-1 - q.1)
        have := rpow_pos_of_pos (sp p) (-1 - q.2)
        have := rpow_pos_of_pos (sq p) (-1 - q.1)
        have := rpow_pos_of_pos (sq p) (-1 - q.2)
        positivity
      have cq : Continuous (fun p : ℝ × ℝ => Lq q (1 - c p.2)) := by
        simp only [Lq, ksym]
        exact cN'.div ck kne
      have e1 := jE (fun p : ℝ × ℝ => p.1) (fun p => c p.2) continuous_fst s sp
      have e2 := jE (fun p : ℝ × ℝ => p.1) (fun p => 1 - c p.2) continuous_fst s1 sq
      have e3 := jE (fun p : ℝ × ℝ => p.1 + log (1 - c p.2)) (fun p => c p.2 / (1 - c p.2))
        (continuous_fst.add (s1.log fun p => (sq p).ne')) (s.div s1 fun p => (sq p).ne')
        (fun p => div_pos (sp p) (sq p))
      exact ((cN.mul e1).add ((ck.mul cq).mul e2)).sub (ck.mul e3)
    have s1 : Φ d = ∫ u in d..(1/2), ∫ v in (-N)..N, H v u := by
      have I : Integrable (Function.uncurry H)
          ((volume.restrict (uIoc (-N) N)).prod (volume.restrict (Ioc d (1/2)))) := by
        have h : IntegrableOn (Function.uncurry H) (uIoc (-N) N ×ˢ Ioc d (1/2)) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          refine (cH.continuousOn.integrableOn_compact ((isCompact_uIcc (a := -N) (b := N)).prod
            (isCompact_Icc (a := d) (b := (1/2 : ℝ))))).mono_set (prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)
        rwa [IntegrableOn, ← Measure.prod_restrict] at h
      simp only [hΦ]
      rw [intervalIntegral.integral_of_le d2, ← intervalIntegral_integral_swap I]
      refine intervalIntegral.integral_congr fun v _ => ?_
      try dsimp only
      rw [intervalIntegral.integral_of_le d2]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => pt v u ?_
      rw [uIcc_of_le d2]; exact Ioc_subset_Icc_self hu
    have ksym : ∀ x : ℝ, Lk q (1 - x) = Lk q x := fun x => by
      unfold Lk; rw [sub_sub_cancel]; ring
    set X : ℝ → ℝ := fun w => LN q w * P N w with hX
    set Yf : ℝ → ℝ := fun w => LN q w * Q N w with hYf
    set Z : ℝ → ℝ := fun u => Lk q u * Q N (u / (1 - u)) with hZ
    have s2 : ∀ u ∈ uIcc d (1/2 : ℝ), ∫ v in (-N)..N, H v u = X u + X (1 - u) - Z u := by
      intro u hu
      obtain ⟨u0, u1⟩ := mem u hu
      have u1' : 0 < 1 - u := by linarith only [u1]
      have kp : Lk q u ≠ 0 := by
        unfold Lk
        have := rpow_pos_of_pos u0 (-1 - q.1)
        have := rpow_pos_of_pos u0 (-1 - q.2)
        have := rpow_pos_of_pos u1' (-1 - q.1)
        have := rpow_pos_of_pos u1' (-1 - q.2)
        positivity
      have e1 : Lk q u * Lq q (1 - u) = LN q (1 - u) := by
        unfold Lq; rw [ksym, mul_div_cancel₀ _ kp]
      have e2 : l (u / (1 - u)) = log (1 - u) := by
        have : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp; ring
        simp only [hl']; rw [this, log_inv, neg_neg]
      have i1 : IntervalIntegrable (fun v => LN q u * E u v) volume (-N) N :=
        (continuous_const.mul (ceq u)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun v => LN q (1 - u) * E (1 - u) v) volume (-N) N :=
        (continuous_const.mul (ceq _)).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun v => Lk q u * E (u / (1 - u)) (v + log (1 - u))) volume (-N) N :=
        (continuous_const.mul ((ceq _).comp (continuous_id.add continuous_const))).intervalIntegrable _ _
      simp only [hH, ceqc u hu, e1]
      rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [hX, hZ, hP, hQ, e2]
    have sub1 : uIcc d (1/2 : ℝ) ⊆ Ici d := by rw [uIcc_of_le d2]; exact Icc_subset_Ici_self
    have iX : ∀ a b : ℝ, d ≤ a → d ≤ b → IntervalIntegrable X volume a b := fun a b ha hb =>
      (cP.mono fun x hx => (le_min ha hb).trans hx.1).intervalIntegrable
    have iY : ∀ a b : ℝ, d ≤ a → d ≤ b → IntervalIntegrable Yf volume a b := fun a b ha hb =>
      (cQ.mono fun x hx => (le_min ha hb).trans hx.1).intervalIntegrable
    have iX1 : IntervalIntegrable X volume d (1/2) := iX _ _ le_rfl d2
    have iX2 : IntervalIntegrable (fun u => X (1 - u)) volume d (1/2) := by
      refine (cP.comp (continuousOn_const.sub continuousOn_id) fun x hx => ?_).intervalIntegrable
      have := (mem x hx).2
      show d ≤ 1 - x
      linarith only [this, d4]
    have phi : ∀ x ∈ uIcc d (1/2 : ℝ), HasDerivAt (fun u => u / (1 - u)) (((1 - x) ^ 2)⁻¹) x := by
      intro x hx
      have x1 : 1 - x ≠ 0 := by have := (mem x hx).2; intro h; linarith only [this, h]
      refine ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) x1).congr_deriv ?_
      simp only [id_eq]; field_simp; ring
    have Zk : ∀ x ∈ uIcc d (1/2 : ℝ), Z x = (Yf ∘ fun u => u / (1 - u)) x * ((1 - x) ^ 2)⁻¹ := by
      intro x hx
      obtain ⟨u0, u1⟩ := mem x hx
      have r : 0 < 1 - x := by linarith only [u1]
      have key : Lk q x = LN q (x / (1 - x)) * ((1 - x) ^ 2)⁻¹ := by
        have e0 : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
        have e1 : ∀ i : ℝ, (x / (1 - x)) ^ (-1 - i) = x ^ (-1 - i) * (1 - x) ^ (1 + i) := by
          intro i
          rw [div_rpow u0.le r.le, div_eq_mul_inv, ← rpow_neg r.le]; ring_nf
        have e2 : ∀ i j : ℝ, i + j = q.1 + q.2 →
            ((1 - x)⁻¹) ^ (q.1 + q.2) * (1 - x) ^ (1 + i) * ((1 - x) ^ 2)⁻¹ = (1 - x) ^ (-1 - j) := by
          intro i j ij
          rw [inv_rpow r.le, ← rpow_neg r.le, ← rpow_natCast (1 - x) 2, ← rpow_neg r.le,
            ← rpow_add r, ← rpow_add r, ← ij]
          congr 1; push_cast; ring
        unfold Lk LN
        rw [e0, e1, e1]
        linear_combination (-(x ^ (-1 - q.1))) * e2 q.1 q.2 rfl - x ^ (-1 - q.2) * e2 q.2 q.1 (add_comm _ _)
      simp only [hZ, hYf, Function.comp_apply]
      rw [key]; ring
    have cphi : ContinuousOn (fun u : ℝ => u / (1 - u)) (uIcc d (1/2)) := fun x hx =>
      (phi x hx).continuousAt.continuousWithinAt
    have cpow : ContinuousOn (fun x : ℝ => ((1 - x) ^ 2)⁻¹) (uIcc d (1/2)) :=
      ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun x hx => by
        have := (mem x hx).2
        exact pow_ne_zero 2 (by intro h; simp only [Pi.sub_apply, id_eq] at h; linarith only [this, h])
    have img : (fun u : ℝ => u / (1 - u)) '' uIcc d (1/2) ⊆ Ici d := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨u0, u1⟩ := mem x hx
      have r : 0 < 1 - x := by linarith only [u1]
      have dx : d ≤ x := sub1 hx
      show d ≤ x / (1 - x)
      rw [le_div_iff₀ r]; nlinarith only [dx, d0, u0]
    have cZ : ContinuousOn Z (uIcc d (1/2)) :=
      ((cQ.comp cphi fun x hx => img ⟨x, hx, rfl⟩).mul cpow).congr Zk
    have sZ : ∫ u in d..(1/2), Z u = ∫ w in (d / (1 - d))..1, Yf w := by
      have h := intervalIntegral.integral_comp_mul_deriv' (g := Yf) phi cpow (cQ.mono img)
      have e : (1/2 : ℝ) / (1 - 1/2) = 1 := by norm_num
      rw [e] at h
      rw [← h]
      exact intervalIntegral.integral_congr Zk
    have sX : ∫ u in d..(1/2), X (1 - u) = ∫ w in (1/2)..(1 - d), X w := by
      rw [intervalIntegral.integral_comp_sub_left, show (1:ℝ) - 1/2 = 1/2 by norm_num]
    have h2 : d ≤ 1 - d := by linarith only [d4]
    have h3 : d ≤ (1/2 : ℝ) := d2
    rw [s1, intervalIntegral.integral_congr s2, intervalIntegral.integral_sub (iX1.add iX2) cZ.intervalIntegrable,
      intervalIntegral.integral_add iX1 iX2, sZ, sX,
      intervalIntegral.integral_add_adjacent_intervals iX1 (iX _ _ h3 h2)]
  -- the limit `d → 0`
  have ev : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < 1/4 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with d hd using ⟨hd.1, hd.2⟩
  have L1 : Tendsto Φ (𝓝[>] 0) (𝓝 (∫ v in (-N)..N, ∫ u in (0:ℝ)..(1/2), (K v u - En v u))) := by
    have ii : ∀ v, IntervalIntegrable (fun u => K v u - En v u) volume 0 (1/2) := fun v =>
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
        (maj.mono' (mKv v).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ (KEb v))))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∫ u in Ioo (0:ℝ) (1/2), 2 * B * u ^ (-q.1)) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun v _ => ?_)
    · refine Eventually.of_forall fun d => ?_
      have s : StronglyMeasurable (fun v => ∫ u in uIoc d (1/2), (K v u - En v u)) :=
        mK.stronglyMeasurable.integral_prod_right'
      have e : (fun v => ∫ u in d..(1/2), (K v u - En v u))
          = fun v => (if d ≤ 1/2 then (1:ℝ) else -1) • ∫ u in uIoc d (1/2), (K v u - En v u) :=
        funext fun v => intervalIntegral.intervalIntegral_eq_integral_uIoc _ _ _ _
      rw [e]; simp only [smul_eq_mul]; exact (s.measurable.const_mul _).aestronglyMeasurable
    · filter_upwards [ev] with d hd
      refine ae_of_all _ fun v _ => ?_
      have d2 : d ≤ 1/2 := by linarith only [hd.2]
      have sub : Ioo d (1/2) ⊆ Ioo (0:ℝ) (1/2) := Ioo_subset_Ioo_left hd.1.le
      rw [intervalIntegral.integral_of_le d2, integral_Ioc_eq_integral_Ioo]
      refine (norm_integral_le_of_norm_le (maj.mono_set sub)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => KEb v u (sub hu)))).trans ?_
      exact setIntegral_mono_set maj ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu =>
        mul_nonneg (by positivity) (rpow_nonneg hu.1.le _))) (HasSubset.Subset.eventuallyLE sub)
    · have c := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := fun u => K v u - En v u)
        (a := 0) (b := 1/2) (by rw [← intervalIntegrable_iff']; exact ii v)
      have h := c 0 left_mem_uIcc
      refine h.tendsto.mono_left (nhdsWithin_le_of_mem ?_)
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      exact mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)) Ioo_subset_Icc_self
  have L2 : Tendsto Φ (𝓝[>] 0) (𝓝 (-D N)) := by
    have Pb : ∀ w, |P N w| ≤ 2 * N * ME := by
      intro w
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -N) (b := N) (C := ME) (f := E w)
        (fun x _ => by rw [Real.norm_eq_abs]; exact bE w x)
      rw [Real.norm_eq_abs, show N - -N = 2 * N by ring, abs_of_nonneg (by linarith only [N0] : 0 ≤ 2 * N)] at h
      exact h.trans_eq (by ring)
    set W : ℝ → ℝ := fun w => LN q w * (P N w - Q N w) with hW
    have iW : IntervalIntegrable W volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
      have m : AEStronglyMeasurable W (volume.restrict (Ioo 0 1)) := by
        refine (mPQ N).neg.congr (ae_of_all _ fun w => ?_)
        simp only [Pi.neg_apply, PQ, hW]; ring
      refine (I1.const_mul (8 * ME)).mono' m ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun w hw => ?_))
      obtain ⟨n0, n1⟩ := LNb w hw.1 hw.2.le
      have h := (shift_bound (ceq w) (bE w) N (l w)).2
      rw [PQ, abs_sub_comm] at h
      have h := h.trans (mul_le_mul_of_nonneg_left (lb w hw.1) (by positivity))
      simp only [hW]
      rw [norm_mul, Real.norm_of_nonneg n0, Real.norm_eq_abs, ← pw w hw.1]
      exact (mul_le_mul n1 h (abs_nonneg _) (mul_nonneg (by norm_num) (rpow_nonneg hw.1.le _))).trans_eq (by ring)
    have vD : -D N = ∫ w in (0:ℝ)..1, W w := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      simp only [hD]
      rw [← integral_neg]
      congr 1; funext w
      rw [PQ]; simp only [hW]; ring
    have dp : Tendsto (fun d : ℝ => d / (1 - d)) (𝓝[>] 0) (𝓝[uIcc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun d : ℝ => d / (1 - d)) 0 :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
        have h := this.tendsto
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [ev] with d hd
        have r : 0 < 1 - d := by linarith only [hd.2]
        rw [uIcc_of_le zero_le_one]
        exact ⟨(div_pos hd.1 r).le, (div_le_one r).2 (by linarith only [hd.2])⟩
    have T0 : Tendsto (fun d : ℝ => ∫ w in (d / (1 - d))..1, W w) (𝓝[>] 0) (𝓝 (-D N)) := by
      have c := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := W) (a := 0) (b := 1)
        (by rw [← intervalIntegrable_iff']; exact iW)
      rw [vD]
      exact (c 0 left_mem_uIcc).tendsto.comp dp
    set Rem : ℝ → ℝ := fun d => (∫ w in d..(d / (1 - d)), LN q w * P N w) - ∫ w in (1 - d)..1, LN q w * P N w with hRem
    have e : ∀ᶠ d in 𝓝[>] (0:ℝ), Φ d = (∫ w in (d / (1 - d))..1, W w) + Rem d := by
      filter_upwards [ev] with d hd
      obtain ⟨d0, d4⟩ := hd
      obtain ⟨cP, cQ⟩ := Pc d d0
      have d' : d ≤ d / (1 - d) := by
        rw [le_div_iff₀ (by linarith only [d4])]; nlinarith only [d0]
      have iX : ∀ a b : ℝ, d ≤ a → d ≤ b → IntervalIntegrable (fun w => LN q w * P N w) volume a b :=
        fun a b ha hb => (cP.mono fun x hx => (le_min ha hb).trans hx.1).intervalIntegrable
      have iY : IntervalIntegrable (fun w => LN q w * Q N w) volume (d / (1 - d)) 1 :=
        (cQ.mono fun x hx => (le_min d' (by linarith only [d4] : d ≤ 1)).trans hx.1).intervalIntegrable
      have h1 : d ≤ 1 := by linarith only [d4]
      have h2 : d ≤ 1 - d := by linarith only [d4]
      have eW : ∫ w in (d / (1 - d))..1, W w = (∫ w in (d / (1 - d))..1, LN q w * P N w)
          - ∫ w in (d / (1 - d))..1, LN q w * Q N w := by
        rw [← intervalIntegral.integral_sub (iX _ _ d' h1) iY]
        congr 1; funext w; simp only [hW]; ring
      have a := intervalIntegral.integral_add_adjacent_intervals (iX _ _ le_rfl d') (iX _ _ d' h1)
      have b := intervalIntegral.integral_add_adjacent_intervals (iX _ _ le_rfl h2) (iX _ _ h2 h1)
      rw [val d d0 d4, eW]
      simp only [hRem]
      linear_combination b - a
    have R0 : Tendsto Rem (𝓝[>] 0) (𝓝 0) := by
      have p : Tendsto (fun d : ℝ => 8 * (2 * N * ME) * d ^ (1 - q.1) + 16 * (2 * N * ME) * d) (𝓝[>] 0) (𝓝 0) := by
        have c : Continuous (fun d : ℝ => 8 * (2 * N * ME) * d ^ (1 - q.1) + 16 * (2 * N * ME) * d) :=
          (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith only [a1]))).add
            (continuous_const.mul continuous_id)
        have h := c.tendsto 0
        rw [zero_rpow (by linarith only [a1]), mul_zero, mul_zero, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ p
      filter_upwards [ev] with d hd
      obtain ⟨d0, d4⟩ := hd
      have r : 0 < 1 - d := by linarith only [d4]
      have M0 : 0 ≤ 2 * N * ME := by positivity
      have d' : d ≤ d / (1 - d) := by rw [le_div_iff₀ r]; nlinarith only [d0]
      have d'' : d / (1 - d) - d ≤ 2 * d ^ 2 := by
        have e : d / (1 - d) - d = d ^ 2 / (1 - d) := by field_simp; ring
        rw [e, div_le_iff₀ r]; nlinarith only [d4, sq_nonneg d]
      have d1 : d / (1 - d) ≤ 1 := (div_le_one r).2 (by linarith only [d4])
      have bnd : ∀ w c : ℝ, 0 < c → c ≤ w → w ≤ 1 → ‖LN q w * P N w‖ ≤ 4 * c ^ (-1 - q.1) * (2 * N * ME) := by
        intro w c c0 cw w1
        have w0 := c0.trans_le cw
        obtain ⟨n0, n1⟩ := LNb w w0 w1
        rw [norm_mul, Real.norm_of_nonneg n0, Real.norm_eq_abs]
        refine mul_le_mul (n1.trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos c0 cw (by linarith only [a0])) (by norm_num))) (Pb w) (abs_nonneg _)
          (mul_nonneg (by norm_num) (rpow_nonneg c0.le _))
      have A : ‖∫ w in d..(d / (1 - d)), LN q w * P N w‖ ≤ 8 * (2 * N * ME) * d ^ (1 - q.1) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := d) (b := d / (1 - d))
          (C := 4 * d ^ (-1 - q.1) * (2 * N * ME)) (f := fun w => LN q w * P N w) (fun w hw => by
            rw [uIoc_of_le d'] at hw
            exact bnd w d d0 hw.1.le (hw.2.trans d1))
        rw [abs_of_nonneg (by linarith only [d'])] at h
        have e : d ^ (-1 - q.1) * d ^ 2 = d ^ (1 - q.1) := by
          rw [← rpow_natCast d 2, ← rpow_add d0]; push_cast; ring_nf
        have k : 0 ≤ 4 * d ^ (-1 - q.1) * (2 * N * ME) := mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg d0.le _)) M0
        refine h.trans ((mul_le_mul_of_nonneg_left d'' k).trans_eq ?_)
        rw [← e]; ring
      have Bb : ‖∫ w in (1 - d)..1, LN q w * P N w‖ ≤ 16 * (2 * N * ME) * d := by
        have h34 : (1/2 : ℝ) ≤ 1 - d := by linarith only [d4]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - d) (b := 1)
          (C := 4 * (1/2 : ℝ) ^ (-1 - q.1) * (2 * N * ME)) (f := fun w => LN q w * P N w) (fun w hw => by
            rw [uIoc_of_le (by linarith only [d0])] at hw
            exact bnd w (1/2) (by norm_num) (h34.trans hw.1.le) hw.2)
        rw [show (1:ℝ) - (1 - d) = d by ring, abs_of_pos d0] at h
        have p4 : (1/2 : ℝ) ^ (-1 - q.1) ≤ 4 := by
          have := rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
            (show -2 ≤ -1 - q.1 by linarith only [a1])
          refine this.trans_eq ?_
          rw [rpow_neg (by norm_num), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast]; norm_num
        refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show 4 * (1/2 : ℝ) ^ (-1 - q.1) ≤ 16 by linarith only [p4]) M0) d0.le)
      simp only [hRem]
      exact (norm_sub_le _ _).trans (add_le_add A Bb)
    have h := T0.add R0
    rw [add_zero] at h
    exact h.congr' (e.mono fun d hd => hd.symm)
  have U := tendsto_nhds_unique L1 L2
  have toI : ∀ g : ℝ → ℝ, ∫ u in (0:ℝ)..(1/2), g u = ∫ u in Ioo (0:ℝ) (1/2), g u := fun g => by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have iK : ∀ v, IntegrableOn (K v) (Ioo 0 (1/2)) ∧ IntegrableOn (En v) (Ioo 0 (1/2)) := by
    intro v
    have half := maj
    have mk : Measurable (K v) := by simp only [hK, Lk]; fun_prop
    have me : Measurable (En v) := by simp only [hEn, Lk, Lbrk, Lq, LN, Le, Ld]; fun_prop
    have k : ∀ g : ℝ → ℝ, Measurable g → (∀ u ∈ Ioo (0:ℝ) (1/2), |g u| ≤ B * u ^ (-q.1)) →
        IntegrableOn g (Ioo 0 (1/2)) := fun g mg h => by
      refine half.mono' mg.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => ?_))
      rw [Real.norm_eq_abs]
      have := mul_nonneg B0 (rpow_nonneg hu.1.le (-q.1))
      linarith only [h u hu, this]
    exact ⟨k _ mk fun u hu => (Bd v u hu.1 hu.2).1, k _ me fun u hu => (Bd v u hu.1 hu.2).2⟩
  have cInt : ∀ g : ℝ → ℝ → ℝ, Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
      (∀ u ∈ Ioo (0:ℝ) (1/2), Continuous (fun v => g v u)) →
      (∀ v u : ℝ, u ∈ Ioo (0:ℝ) (1/2) → |g v u| ≤ B * u ^ (-q.1)) →
      Continuous (fun v => ∫ u in Ioo (0:ℝ) (1/2), g v u) := by
    intro g mg cg bg
    refine continuous_of_dominated (bound := fun u => B * u ^ (-q.1))
      (fun v => (mg.comp measurable_prodMk_left).aestronglyMeasurable)
      (fun v => (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => by
        rw [Real.norm_eq_abs]; exact bg v u hu))
      ((I1.mono_set (Ioo_subset_Ioo_right (by norm_num))).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ cg))
  have cK : Continuous (fun v => ∫ u in Ioo (0:ℝ) (1/2), K v u) := by
    refine cInt K (by simp only [hK, Lk]; fun_prop) (fun u _ => ?_) fun v u hu => (Bd v u hu.1 hu.2).1
    simp only [hK]
    refine continuous_const.mul (Continuous.div ?_ cf fun v => (f0 v).ne')
    exact ((cf.comp (continuous_add_right _)).sub cf).mul ((cf.comp (continuous_add_right _)).sub cf)
  have cE : Continuous (fun v => ∫ u in Ioo (0:ℝ) (1/2), En v u) := by
    refine cInt En (by simp only [hEn, Lk, Lbrk, Lq, LN, Le, Ld]; fun_prop) (fun u _ => ?_)
      fun v u hu => (Bd v u hu.1 hu.2).2
    have cy : ∀ t : ℝ, Continuous (fun v => f (v + t) / f v) := fun t =>
      (cf.comp (continuous_add_right t)).div cf fun v => (f0 v).ne'
    have ly : ∀ t : ℝ, Continuous (fun v => log (f (v + t) / f v)) := fun t =>
      (cy t).log fun v => (div_pos (f0 _) (f0 v)).ne'
    simp only [hEn, Lbrk, Le, Ld]
    refine (continuous_const.mul cf).mul (((continuous_const.mul ((((cy _).mul (ly _)).sub (cy _)).add
      continuous_const)).add ((cy _).mul (((cy _).sub continuous_const).sub (ly _)))).sub
      (continuous_const.mul ((((cy _).mul (ly _)).sub (cy _)).add continuous_const)))
  have split : (∫ v in (-N)..N, ∫ u in (0:ℝ)..(1/2), (K v u - En v u))
      = (∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), K v u) - ∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), En v u := by
    rw [← intervalIntegral.integral_sub (cK.intervalIntegrable _ _) (cE.intervalIntegrable _ _)]
    congr 1; funext v
    rw [toI, integral_sub (iK v).1 (iK v).2]
  rw [split] at U
  change ∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), En v u
    = (∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), K v u) - -D N
  linarith only [U]

set_option maxHeartbeats 400000 in
lemma left_identity {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ : ℝ} (δ0 : 0 < δ)
    {f : ℝ → ℝ} (lf : LipschitzWith C f) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C)
    (eq : ∀ v, f v = Lc q * LB q f v) :
    (∃ M : ℝ, ∀ N : ℝ, 0 ≤ N → ∫ v in (-N)..N, LEn q f v ≤ M) ∧
    (Tendsto f atTop (𝓝 1) → Tendsto f atBot (𝓝 1) →
      ∀ η > (0:ℝ), ∀ᶠ N in atTop, ∫ v in (-N)..N, LEn q f v ≤ η) := by
  have s : LSol q f δ C := ⟨h, lf.continuous, δ0, bf, eq⟩
  obtain ⟨b0, ba, hl⟩ := h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b1 : q.2 < 1 := by linarith only [hl, a0]
  have c0 := Lc_pos s.h
  set c := Lc q with hc
  set a := q.1 with ha
  set b := q.2 with hb
  have cf := lf.continuous
  have f0 : ∀ v, 0 < f v := s.pos
  have h0 : (0:ℝ) < 1/2 := by norm_num
  -- the pieces of `Y`
  set Aw : ℝ → ℝ → ℝ := fun i v => ∫ z in Ioi (1/2 : ℝ), z ^ (-1 - i) * (f (v + log z) - f v) with hAw
  set Bw : ℝ → ℝ → ℝ → ℝ := fun i j v =>
    ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * (f (v + log u) - f v) with hBw
  set Dw : ℝ → ℝ → ℝ → ℝ := fun i j v =>
    ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * (1 - u) ^ (-1 - j) * (f (v + log (1 - u)) - f v) with hDw
  set W : ℝ → ℝ → ℝ := fun v u =>
    Lk q u * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v) with hW
  set α : ℝ → ℝ := fun i => ∫ z in Ioi (1/2 : ℝ), z ^ (-1 - i) with hα
  set β : ℝ → ℝ → ℝ := fun i j => ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) with hβ
  -- decomposition of `Y`
  have dec : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 → ∀ v,
      IntegrableOn (fun u => u ^ (-1 - i) * (1 - u) ^ (-1 - j)
        * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v)) (Ioo 0 (1/2)) ∧
      LY i j f v = Aw i v + Bw i j v - Dw i j v + (α i + β i j)
        + α i * (f v - 1) + β i j * (f v - 1)
        - ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * (1 - u) ^ (-1 - j)
            * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v) := by
    intro i j i0 i1 j0 j1 v
    have mf := cf.measurable
    have F := (f0 v).ne'
    have bd : ∀ x, |f x - f v| ≤ 2 * C := fun x =>
      (abs_sub _ _).trans (by linarith only [s.abs x, s.abs v])
    have lip : ∀ t, |f (v + t) - f v| ≤ C * |t| := fun t => by
      have h := lf.dist_le_mul (v + t) v
      rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h
    have iA : IntegrableOn (fun z => z ^ (-1 - i) * (f (v + log z) - f v)) (Ioi (1/2)) :=
      (wA i0 i1).1.mul_bdd (c := 2 * C) (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bd _)
    have iB : IntegrableOn (fun u => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * (f (v + log u) - f v))
        (Ioo 0 (1/2)) :=
      (wB i0 i1 j0 j1).1.mul_bdd (c := 2 * C) (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bd _)
    have iD : IntegrableOn (fun u => u ^ (-1 - i) * (1 - u) ^ (-1 - j) * (f (v + log (1 - u)) - f v))
        (Ioo 0 (1/2)) := by
      refine ((wB i0 i1 j0 j1).2.2.norm.const_mul (C:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun u => ?_)
      rw [norm_mul, norm_mul (u ^ (-1 - i) * (1 - u) ^ (-1 - j)) (log (1 - u)),
        Real.norm_eq_abs (f _ - _), Real.norm_eq_abs (log _)]
      exact (mul_le_mul_of_nonneg_left (lip _) (norm_nonneg _)).trans_eq (by ring)
    have iW : IntegrableOn (fun u => u ^ (-1 - i) * (1 - u) ^ (-1 - j)
        * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v)) (Ioo 0 (1/2)) := by
      have e : (fun u => u ^ (-1 - i) * (1 - u) ^ (-1 - j)
          * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v))
          = fun u => (u ^ (-1 - i) * (1 - u) ^ (-1 - j) * (f (v + log (1 - u)) - f v))
            * ((f (v + log u) - f v) / f v) := by funext u; ring
      rw [e]
      refine iD.mul_bdd (c := 2 * C / f v) (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (f0 v)]
      exact div_le_div_of_nonneg_right (bd _) (f0 v).le
    refine ⟨iW, ?_⟩
    have U1 : ∫ z in Ioi (1/2 : ℝ), z ^ (-1 - i) * f (v + log z) = Aw i v + α i * f v := by
      have e : (fun z => z ^ (-1 - i) * f (v + log z))
          = fun z => z ^ (-1 - i) * (f (v + log z) - f v) + z ^ (-1 - i) * f v := by funext z; ring
      rw [e, integral_add iA ((wA i0 i1).1.mul_const _), integral_mul_const]
    have U2 : ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * f (v + log u)
          * (1 - (1 - u) ^ (-1 - j) * f (v + log (1 - u)) / f v)
        = Bw i j v + β i j * f v - Dw i j v - ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * (1 - u) ^ (-1 - j)
            * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v) := by
      have e : (fun u => u ^ (-1 - i) * f (v + log u) * (1 - (1 - u) ^ (-1 - j) * f (v + log (1 - u)) / f v))
          = fun u => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * (f (v + log u) - f v)
            + u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * f v
            - u ^ (-1 - i) * (1 - u) ^ (-1 - j) * (f (v + log (1 - u)) - f v)
            - u ^ (-1 - i) * (1 - u) ^ (-1 - j)
              * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v) := by
        funext u; field_simp; ring
      have j2 := (wB i0 i1 j0 j1).1.mul_const (f v)
      have s1 : IntegrableOn (fun u => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * (f (v + log u) - f v)
          + u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * f v) (Ioo 0 (1/2)) := iB.add j2
      have s2 : IntegrableOn (fun u => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * (f (v + log u) - f v)
          + u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j)) * f v
          - u ^ (-1 - i) * (1 - u) ^ (-1 - j) * (f (v + log (1 - u)) - f v)) (Ioo 0 (1/2)) := s1.sub iD
      rw [e, integral_sub s2 iW, integral_sub s1 iD, integral_add iB j2, integral_mul_const]
    unfold LY
    rw [U1, U2]
    ring
  -- the constant solution
  have one : 1 - (a + b) = c * ((α a + β a b) + (α b + β b a)) := by
    have h := (s.one.deriv_id (LipschitzWith.const (1:ℝ)) 0).1
    have y : ∀ i j : ℝ, LY i j (fun _ => 1) 0 = α i + β i j := fun i j => by
      unfold LY; simp only [mul_one, div_one, hα, hβ]
    rw [deriv_const, zero_div, add_zero, y, y, ← ha, ← hb, ← hc] at h
    exact h
  -- the pointwise identity
  have pt : ∀ v, c * (∫ u in Ioo (0:ℝ) (1/2), W v u)
      = c * ((Aw a v + Bw a b v - Dw a b v) + (Aw b v + Bw b a v - Dw b a v))
        + (1 - (a + b)) * (f v - 1) - deriv f v / f v := by
    intro v
    have h := (s.deriv_id lf v).1
    rw [← ha, ← hb, ← hc] at h
    obtain ⟨i1, e1⟩ := dec a b a0 a1 b0 b1 v
    obtain ⟨i2, e2⟩ := dec b a b0 b1 a0 a1 v
    have sum : ∫ u in Ioo (0:ℝ) (1/2), W v u
        = (∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - a) * (1 - u) ^ (-1 - b)
            * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v))
          + ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - b) * (1 - u) ^ (-1 - a)
            * ((f (v + log u) - f v) * (f (v + log (1 - u)) - f v) / f v) := by
      rw [← integral_add i1 i2]
      congr 1; funext u
      simp only [hW, Lk, ← ha, ← hb]; ring
    rw [e1, e2] at h
    rw [sum]
    linear_combination h - f v * one
  have cd := (s.deriv_id lf 0).2
  have dA : ∀ v, HasDerivAt f (deriv f v) v := by
    have S := sol_C1 s.h lf (fun x => s.abs x) s.eq
    exact S.1
  have gl : GoodL f (fun N => ∫ v in (-N)..N, deriv f v / f v) := by
    have cr : Continuous (fun v => deriv f v / f v) := cd.div cf fun v => (f0 v).ne'
    have e : ∀ N : ℝ, ∫ v in (-N)..N, deriv f v / f v = log (f N) - log (f (-N)) := fun N =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => (dA v).log (f0 v).ne') (cr.intervalIntegrable _ _)
    refine ⟨⟨2 * (|log δ| + |log C|), fun N _ => ?_⟩, fun t1 t2 => ?_⟩
    · have lb : ∀ v, |log (f v)| ≤ |log δ| + |log C| := by
        intro v
        have l1 := log_le_log δ0 (bf v).1
        have l2 := log_le_log (f0 v) (bf v).2
        have := neg_abs_le (log δ)
        have := le_abs_self (log C)
        have := abs_nonneg (log δ)
        have := abs_nonneg (log (C:ℝ))
        exact abs_le.2 ⟨by linarith, by linarith⟩
      dsimp only
      rw [e]
      exact (abs_sub _ _).trans (by linarith only [lb N, lb (-N)])
    · simp only [e]
      have h := (t1.log one_ne_zero).sub ((t2.comp tendsto_neg_atTop_atBot).log one_ne_zero)
      rwa [sub_self] at h
  have mf := cf.measurable
  have sA : ∀ i : ℝ, 0 < i → i < 1 → Continuous (Aw i) ∧ GoodL f (fun N => ∫ v in (-N)..N, Aw i v) := fun i i0 i1 =>
    Lswap lf s.abs measurableSet_Ioi (w := fun z => z ^ (-1 - i)) (l := log) (by fun_prop) measurable_log (wA i0 i1).2
  have sB : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 →
      Continuous (Bw i j) ∧ GoodL f (fun N => ∫ v in (-N)..N, Bw i j v) := fun i j i0 i1 j0 j1 =>
    Lswap lf s.abs measurableSet_Ioo (w := fun u => u ^ (-1 - i) * (1 - (1 - u) ^ (-1 - j))) (l := log)
      (by fun_prop) measurable_log (wB i0 i1 j0 j1).2.1
  have sD : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 →
      Continuous (Dw i j) ∧ GoodL f (fun N => ∫ v in (-N)..N, Dw i j v) := fun i j i0 i1 j0 j1 =>
    Lswap lf s.abs measurableSet_Ioo (w := fun u => u ^ (-1 - i) * (1 - u) ^ (-1 - j)) (l := fun u => log (1 - u))
      (by fun_prop) (by fun_prop) (wB i0 i1 j0 j1).2.2
  obtain ⟨G0, g0, hG0⟩ := s.excess
  obtain ⟨G1, g1, hG1⟩ := K_LEn s.h lf δ0 bf
  set Gs : ℝ → ℝ := fun N =>
    ((∫ v in (-N)..N, Aw a v) + (∫ v in (-N)..N, Bw a b v) + -1 * ∫ v in (-N)..N, Dw a b v)
    + ((∫ v in (-N)..N, Aw b v) + (∫ v in (-N)..N, Bw b a v) + -1 * ∫ v in (-N)..N, Dw b a v) with hGs
  have gs : GoodL f Gs :=
    (((sA a a0 a1).2.add (sB a b a0 a1 b0 b1).2).add ((sD a b a0 a1 b0 b1).2.mul (-1))).add
      (((sA b b0 b1).2.add (sB b a b0 b1 a0 a1).2).add ((sD b a b0 b1 a0 a1).2.mul (-1)))
  have h1 : 0 ≤ 1 - (a + b) := by linarith only [hl]
  set Gf : ℝ → ℝ := fun N => ((1 - (a + b)) / c) * G0 N + Gs N + -(c⁻¹) * (∫ v in (-N)..N, deriv f v / f v)
    + -1 * G1 N with hGf
  have gf : GoodL f Gf := (((g0.mul _).add gs).add (gl.mul _)).add (g1.mul _)
  have main : ∀ N, 0 ≤ N → ∫ v in (-N)..N, LEn q f v ≤ Gf N := by
    intro N N0
    have ii : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume (-N) N := fun h => h.intervalIntegrable _ _
    have cr : Continuous (fun v => deriv f v / f v) := cd.div cf fun v => (f0 v).ne'
    have cA := (sA a a0 a1).1
    have cA' := (sA b b0 b1).1
    have cB := (sB a b a0 a1 b0 b1).1
    have cB' := (sB b a b0 b1 a0 a1).1
    have cD := (sD a b a0 a1 b0 b1).1
    have cD' := (sD b a b0 b1 a0 a1).1
    have cT : Continuous (fun v => (Aw a v + Bw a b v - Dw a b v) + (Aw b v + Bw b a v - Dw b a v)) :=
      ((cA.add cB).sub cD).add ((cA'.add cB').sub cD')
    have cf1 : Continuous (fun v => f v - 1) := cf.sub continuous_const
    have I : c * (∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), W v u)
        = c * Gs N + (1 - (a + b)) * (∫ v in (-N)..N, (f v - 1)) - ∫ v in (-N)..N, deriv f v / f v := by
      have i1 : IntervalIntegrable (fun v => c * ((Aw a v + Bw a b v - Dw a b v)
          + (Aw b v + Bw b a v - Dw b a v))) volume (-N) N := ii (continuous_const.mul cT)
      have i2 : IntervalIntegrable (fun v => (1 - (a + b)) * (f v - 1)) volume (-N) N :=
        ii (continuous_const.mul cf1)
      rw [← intervalIntegral.integral_const_mul]
      simp only [pt]
      rw [intervalIntegral.integral_sub (i1.add i2) (ii cr), intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have e : ∫ v in (-N)..N, ((Aw a v + Bw a b v - Dw a b v) + (Aw b v + Bw b a v - Dw b a v)) = Gs N := by
        have j1 : IntervalIntegrable (fun v => Aw a v + Bw a b v) volume (-N) N := ii (cA.add cB)
        have j2 : IntervalIntegrable (fun v => Aw b v + Bw b a v) volume (-N) N := ii (cA'.add cB')
        have j3 : IntervalIntegrable (fun v => Aw a v + Bw a b v - Dw a b v) volume (-N) N :=
          ii ((cA.add cB).sub cD)
        have j4 : IntervalIntegrable (fun v => Aw b v + Bw b a v - Dw b a v) volume (-N) N :=
          ii ((cA'.add cB').sub cD')
        rw [intervalIntegral.integral_add j3 j4, intervalIntegral.integral_sub j1 (ii cD),
          intervalIntegral.integral_sub j2 (ii cD'), intervalIntegral.integral_add (ii cA) (ii cB),
          intervalIntegral.integral_add (ii cA') (ii cB')]
        simp only [hGs]; ring
      rw [e]
    have E := hG1 N N0
    have le := mul_le_mul_of_nonneg_left (hG0 N N0) (div_nonneg h1 c0.le)
    have K : ∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), W v u
        = Gs N + ((1 - (a + b)) / c) * (∫ v in (-N)..N, (f v - 1))
          - c⁻¹ * ∫ v in (-N)..N, deriv f v / f v := by
      have cne := c0.ne'
      refine mul_left_cancel₀ cne (I.trans ?_)
      field_simp
    change _ = (∫ v in (-N)..N, ∫ u in Ioo (0:ℝ) (1/2), W v u) - G1 N at E
    rw [E, K]
    simp only [hGf]
    linarith only [le]
  obtain ⟨M, hM⟩ := gf.1
  refine ⟨⟨M, fun N N0 => (main N N0).trans ((le_abs_self _).trans (hM N N0))⟩, fun t1 t2 η η0 => ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), (gf.2 t1 t2).eventually (eventually_le_nhds η0)] with N N0 hN
  exact (main N N0).trans hN

end
end Smol1
