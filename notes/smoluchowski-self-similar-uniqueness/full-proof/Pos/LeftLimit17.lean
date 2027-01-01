import Pos.LeftLimit16
/-! The Jensen bound: `∫(f-1)` is at most an end error. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma Av_one {p : ℝ} {K : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p) : Av K (fun _ => 1) = fun _ => 1 := by
  funext v; simp only [Av, mul_one]; exact div_self (Nk_pos k p0).ne'

lemma UU_one {r : ℝ} (r0 : 0 < r) (σ v : ℝ) : UU r σ (fun _ => 1) v = 1 := by
  simp only [UU, mul_one, (exp_r r0).2]; exact mul_inv_cancel₀ r0.ne'

lemma rr_le {b : ℝ} (b0 : 0 < b) (b2 : b < 1 / 2) (n : ℕ) : b ≤ rr b n := by
  match n with
  | 0 => exact le_rfl
  | 1 => simp only [rr]; linarith only [b2]
  | (k+2) => simp only [rr]; have : (0:ℝ) ≤ k := Nat.cast_nonneg _; linarith only [b0, b2, this]

lemma sg_or (n : ℕ) : sg n = 1 ∨ sg n = -1 := by
  match n with
  | 0 => exact Or.inl rfl
  | (k+1) => exact Or.inr rfl

lemma mm_nn {a : ℝ} (a0 : 0 < a) (a1 : a < 1) (n : ℕ) : 0 ≤ mm a n := by
  match n with
  | 0 => exact a0.le
  | 1 => simp only [mm]; nlinarith only [a0, a1]
  | (k+2) =>
    simp only [mm, hc]
    refine mul_nonneg (mul_nonneg (by linarith only [a1]) ?_) (Finset.prod_nonneg fun i _ => ?_)
    · exact add_nonneg zero_le_one (div_nonneg a0.le (by positivity))
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) a0.le) (by positivity)

lemma LSol.excess {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) :
    ∃ G : ℝ → ℝ, GoodL f G ∧ ∀ N, 0 ≤ N → ∫ v in (-N)..N, (f v - 1) ≤ G N := by
  have s1 := s.one
  obtain ⟨b0, ba, hl⟩ := s.h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b2 : q.2 < 1 / 2 := by linarith only [hl, ba]
  have c0 := Lc_pos s.h
  have kA := Lkk_ker (i := q.1) (p := q.2) ba.le (by linarith only [hl])
  have kB := Lkk_ker (i := q.2) (p := q.2) le_rfl (by linarith only [hl, ba])
  have kZ := LKZ_ker (l := q.1 + q.2) (p := q.2) (by linarith only [a0]) (by linarith only [hl, ba])
  set Z := Av (LKZ (q.1 + q.2)) f with hZ
  obtain ⟨cZ, bZ⟩ := Av_bounds kZ b0 s.cont s.d0.le s.b
  obtain ⟨cP, bP⟩ := Av_bounds kB b0 s.cont s.d0.le s.b
  obtain ⟨cQ, bQ⟩ := Av_bounds kA b0 s.cont s.d0.le s.b
  rw [← hZ] at cZ bZ
  have C0 : 0 ≤ C := (abs_nonneg _).trans (s.abs 0)
  have r0 : ∀ n, 0 < rr q.2 n := fun n => b0.trans_le (rr_le b0 b2 n)
  set w := ww q with hw
  have w0 : ∀ n, 0 ≤ w n := fun n => by
    have h1 := mm_nn a0 a1 n
    have h2 : 0 < NZ (q.1 + q.2) := Nk_pos kZ b0
    have h3 : 0 < Nk q.2 := Nk_pos kB b0
    have h4 : 0 < Gamma (2 - q.1) := Gamma_pos_of_pos (by linarith only [a1])
    have h5 := r0 n
    simp only [hw, ww]; positivity
  have w1 : HasSum w 1 := by
    have h := s1.mixture 0
    rw [Av_one kZ b0, Av_one kB b0] at h
    simpa only [UU_one (r0 _), mul_one] using h
  set U : ℕ → ℝ → ℝ := fun n => UU (rr q.2 n) (sg n) Z with hU
  have Ub : ∀ n v, δ ≤ U n v ∧ U n v ≤ C := fun n v => UU_bounds (r0 n) cZ s.d0.le bZ v
  have U0 : ∀ n v, 0 < U n v := fun n v => s.d0.trans_le (Ub n v).1
  have cU : ∀ n, Continuous (U n) := fun n => continuous_iff_continuousAt.2 fun v =>
    (UU_deriv (r0 n) (sg_or n) cZ (M := C) (fun x => by
      rw [abs_of_nonneg (s.d0.le.trans (bZ x).1)]; exact (bZ x).2) v).continuousAt
  set D : ℕ → ℝ → ℝ := fun n N => -(sg n / rr q.2 n) * (log (U n N) - log (U n (-N))) with hD
  set L : ℝ := |log δ| + |log C| with hL
  have lb : ∀ n v, |log (U n v)| ≤ L := by
    intro n v
    have l1 := log_le_log s.d0 (Ub n v).1
    have l2 := log_le_log (U0 n v) (Ub n v).2
    have := neg_abs_le (log δ)
    have := le_abs_self (log C)
    have := abs_nonneg (log δ)
    have := abs_nonneg (log C)
    exact abs_le.2 ⟨by simp only [hL]; linarith, by simp only [hL]; linarith⟩
  have Db : ∀ n N, |w n * D n N| ≤ w n * (2 * L / q.2) := by
    intro n N
    rw [abs_mul, abs_of_nonneg (w0 n)]
    refine mul_le_mul_of_nonneg_left ?_ (w0 n)
    have h1 : |sg n / rr q.2 n| ≤ q.2⁻¹ := by
      have : |sg n| = 1 := by rcases sg_or n with h | h <;> rw [h] <;> simp
      rw [abs_div, this, abs_of_pos (r0 n), one_div]
      exact inv_anti₀ b0 (rr_le b0 b2 n)
    have h2 : |log (U n N) - log (U n (-N))| ≤ 2 * L := by
      refine (abs_sub _ _).trans ?_
      linarith only [lb n N, lb n (-N)]
    simp only [hD]
    rw [abs_mul, abs_neg]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.2 b0.le)).trans_eq (by ring)
  have Sb : Summable (fun n => w n * (2 * L / q.2)) := w1.summable.mul_right _
  have gD : GoodL f (fun N => ∑' n, w n * D n N) := by
    refine ⟨⟨∑' n, w n * (2 * L / q.2), fun N _ => ?_⟩, fun t1 t2 => ?_⟩
    · rw [← Real.norm_eq_abs]
      exact tsum_of_norm_bounded Sb.hasSum fun n => by rw [Real.norm_eq_abs]; exact Db n N
    · have Zt : ∀ F : Filter ℝ, F.IsCountablyGenerated → (∀ c : ℝ, Tendsto (fun v => v + c) F F) →
          Tendsto f F (𝓝 1) → ∀ c : ℝ, Tendsto (fun v => Z (v + c)) F (𝓝 1) := by
        intro F _ tr tf c
        have key : Tendsto (fun v => ∫ u, LKZ (q.1 + q.2) u * f (v + u)) F
            (𝓝 (∫ u, LKZ (q.1 + q.2) u * 1)) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun u => LKZ (q.1 + q.2) u * C)
            (Eventually.of_forall fun v => (s.Kint kZ b0 v).aestronglyMeasurable)
            (Eventually.of_forall fun v => ae_of_all _ fun u => ?_) ((kZ.int b0).1.mul_const C)
            (ae_of_all _ fun u => (tf.comp (tr u)).const_mul _)
          rw [norm_mul, Real.norm_of_nonneg (kZ.pos u).le]
          exact mul_le_mul_of_nonneg_left (s.abs _) (kZ.pos u).le
        simp only [mul_one] at key
        have h := key.div_const (∫ u, LKZ (q.1 + q.2) u)
        rw [div_self (Nk_pos kZ b0).ne'] at h
        exact h.comp (tr c)
      have Tp := Zt atTop inferInstance (fun c => tendsto_atTop_add_const_right _ c tendsto_id) t1
      have Tm := Zt atBot inferInstance (fun c => tendsto_atBot_add_const_right _ c tendsto_id) t2
      have each : ∀ n, Tendsto (fun N => w n * D n N) atTop (𝓝 0) := by
        intro n
        have bz : ∀ x, |Z x| ≤ C := fun x => by
          rw [abs_of_nonneg (s.d0.le.trans (bZ x).1)]; exact (bZ x).2
        have h1 := (UU_lim (σ := sg n) (r0 n) cZ bz Tp).log one_ne_zero
        have h2 := ((UU_lim (σ := sg n) (r0 n) cZ bz Tm).comp tendsto_neg_atTop_atBot).log one_ne_zero
        have h := ((h1.sub h2).const_mul (-(sg n / rr q.2 n))).const_mul (w n)
        simp only [log_one, sub_self, mul_zero] at h
        exact h
      have h := tendsto_tsum_of_dominated_convergence Sb each
        (Eventually.of_forall fun N n => by rw [Real.norm_eq_abs]; exact Db n N)
      rwa [tsum_zero] at h
  have gA : GoodL f (fun N => ∫ v in (-N)..N, (Av (Lkk q.1) f v - f v)) := GoodL.av kA b0 s.cont s.abs
  refine ⟨_, gD.add (gA.mul (-1)), fun N N0 => ?_⟩
  have le : -N ≤ N := by linarith only [N0]
  -- product identity for the averages
  have prod : ∀ v, Av (Lkk q.2) f v * Av (Lkk q.1) f v = Z v := by
    intro v
    have e1 := s.product v
    have e2 := s1.product v
    simp only [mul_one] at e2
    have n1 : Nk q.2 ≠ 0 := (Nk_pos kB b0).ne'
    have n2 : Nk q.1 ≠ 0 := (Nk_pos kA b0).ne'
    have n3 : NZ (q.1 + q.2) ≠ 0 := (Nk_pos kZ b0).ne'
    have e2' : Lc q * Nk q.2 * Nk q.1 = NZ (q.1 + q.2) := e2
    have g : Z v = (∫ u, LKZ (q.1 + q.2) u * f (v + u)) / NZ (q.1 + q.2) := rfl
    have g2 : Av (Lkk q.2) f v = (∫ u, Lkk q.2 u * f (v + u)) / Nk q.2 := rfl
    have g1 : Av (Lkk q.1) f v = (∫ u, Lkk q.1 u * f (v + u)) / Nk q.1 := rfl
    rw [g, g1, g2, ← e1, ← e2']
    have := c0.ne'
    field_simp
  -- Jensen
  have rat : ∀ n v, |Z v / U n v| ≤ C / δ := by
    intro n v
    have z0 := s.d0.le.trans (bZ v).1
    rw [abs_of_nonneg (div_nonneg z0 (U0 n v).le)]
    exact div_le_div₀ C0 (bZ v).2 s.d0 (Ub n v).1
  have Sr : ∀ v, Summable (fun n => w n * (Z v / U n v)) := by
    intro v
    refine Summable.of_norm_bounded (w1.summable.mul_right (C / δ)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n)]
    exact mul_le_mul_of_nonneg_left (rat n v) (w0 n)
  have jen : ∀ v, Av (Lkk q.1) f v - 1 ≤ ∑' n, w n * (Z v / U n v - 1) := by
    intro v
    set P := Av (Lkk q.2) f v with hP
    have P0 : 0 < P := s.d0.trans_le (bP v).1
    have Z0 : 0 ≤ Z v := s.d0.le.trans (bZ v).1
    have M : HasSum (fun n => w n * U n v) P := s.mixture v
    have H : HasSum (fun n => w n * (2 / P) - w n * U n v / P ^ 2) (1 * (2 / P) - P / P ^ 2) :=
      (w1.mul_right _).sub (M.div_const _)
    have e : 1 * (2 / P) - P / P ^ 2 = 1 / P := by have := P0.ne'; field_simp; ring
    rw [e] at H
    have K := hasSum_le (fun n => ?_) (H.mul_left (Z v)) (Sr v).hasSum
    · have Q : Av (Lkk q.1) f v = Z v * (1 / P) := by
        have := prod v
        rw [← hP] at this
        rw [← this]; field_simp
      have e2 : (fun n => w n * (Z v / U n v - 1)) = fun n => w n * (Z v / U n v) - w n := by funext n; ring
      rw [e2, ((Sr v).hasSum.sub w1).tsum_eq, Q]
      linarith only [K]
    · have u0 := U0 n v
      have key : 2 / P - U n v / P ^ 2 ≤ 1 / U n v := by
        have : 1 / U n v - (2 / P - U n v / P ^ 2) = (P - U n v) ^ 2 / (P ^ 2 * U n v) := by
          have := P0.ne'; have := u0.ne'; field_simp; ring
        have h : 0 ≤ (P - U n v) ^ 2 / (P ^ 2 * U n v) := by positivity
        linarith only [this, h]
      refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left key (mul_nonneg (w0 n) Z0)).trans_eq (by ring))
      ring
  -- integrate
  have crat : ∀ n, Continuous (fun v => w n * (Z v / U n v - 1)) := fun n =>
    continuous_const.mul ((cZ.div (cU n) fun v => (U0 n v).ne').sub continuous_const)
  have I : HasSum (fun n => ∫ v in (-N)..N, w n * (Z v / U n v - 1))
      (∫ v in (-N)..N, ∑' n, w n * (Z v / U n v - 1)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => w n * (C / δ + 1))
      (fun n => (crat n).aestronglyMeasurable) (fun n => ae_of_all _ fun v _ => ?_)
      (ae_of_all _ fun _ _ => w1.summable.mul_right _) intervalIntegrable_const (ae_of_all _ fun v _ => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (w0 n)
      rw [abs_one]; linarith only [rat n v]
    · have e2 : (fun n => w n * (Z v / U n v - 1)) = fun n => w n * (Z v / U n v) - w n := by funext n; ring
      rw [e2]; exact ((Sr v).sub w1.summable).hasSum
  have E : ∀ n, ∫ v in (-N)..N, w n * (Z v / U n v - 1) = w n * D n N := by
    intro n
    rw [intervalIntegral.integral_const_mul, UU_ratio (r0 n) (sg_or n) cZ s.d0 bZ N]
  simp only [E] at I
  rw [I.tsum_eq]
  have iQ : IntervalIntegrable (fun v => Av (Lkk q.1) f v - 1) volume (-N) N :=
    (cQ.sub continuous_const).intervalIntegrable _ _
  have iD : IntervalIntegrable (fun v => Av (Lkk q.1) f v - f v) volume (-N) N :=
    (cQ.sub s.cont).intervalIntegrable _ _
  have iS : IntervalIntegrable (fun v => ∑' n, w n * (Z v / U n v - 1)) volume (-N) N := by
    have e : (fun v => ∑' n, w n * (Z v / U n v - 1)) = fun v => (∑' n, w n * (Z v / U n v)) - 1 := by
      funext v
      have e2 : (fun n => w n * (Z v / U n v - 1)) = fun n => w n * (Z v / U n v) - w n := by funext n; ring
      rw [e2, ((Sr v).hasSum.sub w1).tsum_eq]
    rw [e]
    refine IntervalIntegrable.sub ?_ intervalIntegrable_const
    have : Continuous (fun v => ∑' n, w n * (Z v / U n v)) := by
      refine continuous_tsum (fun n => continuous_const.mul (cZ.div (cU n) fun v => (U0 n v).ne'))
        (w1.summable.mul_right (C / δ)) fun n v => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n)]
      exact mul_le_mul_of_nonneg_left (rat n v) (w0 n)
    exact this.intervalIntegrable _ _
  have m := intervalIntegral.integral_mono_on le iQ iS fun v _ => jen v
  have e : (fun v => f v - 1) = fun v => (Av (Lkk q.1) f v - 1) - (Av (Lkk q.1) f v - f v) := by funext v; ring
  rw [e, intervalIntegral.integral_sub iQ iD]
  linarith only [m]

end
end Smol1
