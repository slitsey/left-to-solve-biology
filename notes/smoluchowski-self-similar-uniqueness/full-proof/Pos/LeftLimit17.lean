import Pos.LeftLimit16
/-! The Jensen bound: `∫(f-1)` is at most an end error. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma Av_one {K : ℝ → ℝ} (k : Ker K) : Av K (fun _ => 1) = fun _ => 1 := by
  funext v; simp only [Av, mul_one]; exact div_self k.pos.ne'

/-- logarithms of a function pinched between `δ` and `C` have bounded oscillation -/
lemma log_osc {δ C x y : ℝ} (δ0 : 0 < δ) (x1 : δ ≤ x) (x2 : x ≤ C) (y1 : δ ≤ y) (y2 : y ≤ C) :
    |log x - log y| ≤ log C - log δ := by
  have a := log_le_log δ0 x1
  have b := log_le_log (δ0.trans_le x1) x2
  have c := log_le_log δ0 y1
  have d := log_le_log (δ0.trans_le y1) y2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `∫ (Z/U - 1)` over a symmetric interval, for an exponential average `U` of `Z` -/
lemma ru_ratio {r σ : ℝ} (r0 : 0 < r) (s : σ = 1 ∨ σ = -1) {Z : ℝ → ℝ} (cZ : Continuous Z) {l u : ℝ} (l0 : 0 < l)
    (b : ∀ x, l ≤ Z x ∧ Z x ≤ u) (N : ℝ) : Continuous (Av (ru r σ) Z) ∧
    ∫ v in (-N)..N, (Z v / Av (ru r σ) Z v - 1) = -(σ / r) * (log (Av (ru r σ) Z N) - log (Av (ru r σ) Z (-N))) := by
  have D := ru_deriv r0 s cZ (M := u) fun x => by rw [abs_of_pos (l0.trans_le (b x).1)]; exact (b x).2
  obtain ⟨cU, bU⟩ := Av_bounds (ru_ker r0 s).2 cZ l0.le b
  have pos := fun v => (l0.trans_le (bU v).1).ne'
  have s2 : σ * σ = 1 := by rcases s with rfl | rfl <;> norm_num
  have F : ∀ v, HasDerivAt (fun v => -(σ / r) * log (Av (ru r σ) Z v)) (Z v / Av (ru r σ) Z v - 1) v := fun v => by
    have := pos v
    refine (((D v).log this).const_mul (-(σ / r))).congr_deriv ?_
    field_simp
    linear_combination (Z v - Av (ru r σ) Z v) * s2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => F v)
    (((cZ.div cU pos).sub continuous_const).intervalIntegrable _ _)]
  exact ⟨cU, by ring⟩

lemma LSol.excess {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) :
    ∃ G : ℝ → ℝ, GoodL f G ∧ ∀ N, 0 ≤ N → ∫ v in (-N)..N, (f v - 1) ≤ G N := by
  have s1 := s.one
  obtain ⟨b0, ba, hl⟩ := s.h
  have a0 : 0 < q.1 := b0.trans_le ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b2 : q.2 < 1 / 2 := by linarith only [hl, ba]
  have kA := (kP a0 a1).2
  have kB := (kP b0 (by linarith)).2
  have kC := (kZ (show 0 < q.1 + q.2 by linarith) (by linarith)).2
  have fC := fun x => And.intro (s.pos x).le (s.b x).2
  set Z := Av (kg (q.1 + q.2) Jf) f with hZ
  obtain ⟨cZ, bZ⟩ := Av_bounds kC s.cont s.d0.le s.b
  obtain ⟨-, bP⟩ := Av_bounds kB s.cont s.d0.le s.b
  obtain ⟨cQ, -⟩ := Av_bounds kA s.cont s.d0.le s.b
  rw [← hZ] at cZ bZ
  have r0 : ∀ n, 0 < rr q.2 n := fun n => b0.trans_le (rr_le b2 n)
  have kU := fun n => (ru_ker (r0 n) (sg_or n)).2
  set w := ww q.1 q.2 with hw
  have w0 : ∀ n, 0 ≤ w n := fun n => by
    have := mm_nn a0 a1 n
    have := (kU n).pos
    have := kC.pos
    have := kB.pos
    have : 0 < Gamma (2 - q.1) := Gamma_pos_of_pos (by linarith only [a1])
    simp only [hw, ww]; positivity
  have w1 : HasSum w 1 := by
    have h := mixture b0 ba hl continuous_const (f := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 0
    simpa only [Av_one kC, Av_one kB, Av_one (kU _), mul_one] using h
  set U : ℕ → ℝ → ℝ := fun n => Av (ru (rr q.2 n) (sg n)) Z with hU
  have Ub : ∀ n v, δ ≤ U n v ∧ U n v ≤ C := fun n => (Av_bounds (kU n) cZ s.d0.le bZ).2
  have U0 : ∀ n v, 0 < U n v := fun n v => s.d0.trans_le (Ub n v).1
  have Rt := fun n N => ru_ratio (r0 n) (sg_or n) cZ s.d0 bZ N
  set D : ℕ → ℝ → ℝ := fun n N => w n * (-(sg n / rr q.2 n) * (log (U n N) - log (U n (-N)))) with hD
  set L : ℝ := log C - log δ with hL
  have Db : ∀ n N, ‖D n N‖ ≤ w n * (q.2⁻¹ * L) := fun n N => by
    have h1 : |sg n / rr q.2 n| ≤ q.2⁻¹ := by
      have : |sg n| = 1 := by rcases sg_or n with h | h <;> rw [h] <;> simp
      rw [abs_div, this, abs_of_pos (r0 n), one_div]
      exact inv_anti₀ b0 (rr_le b2 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n), abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (log_osc s.d0 (Ub n _).1 (Ub n _).2 (Ub n _).1 (Ub n _).2)
      (abs_nonneg _) (inv_nonneg.2 b0.le)) (w0 n)
  have Sb : Summable (fun n => w n * (q.2⁻¹ * L)) := w1.summable.mul_right _
  have gD : GoodL f (fun N => ∑' n, D n N) := by
    refine ⟨⟨_, fun N _ => tsum_of_norm_bounded Sb.hasSum fun n => Db n N⟩, fun t1 t2 => ?_⟩
    have lim : ∀ {F : Filter ℝ} [F.IsCountablyGenerated], (∀ c : ℝ, Tendsto (fun v => v + c) F F) →
        Tendsto f F (𝓝 1) → ∀ n, Tendsto (fun v => log (U n v)) F (𝓝 0) := fun tr tf n => by
      have h := Av_lim (kU n) cZ (fun x => (abs_of_nonneg (s.d0.le.trans (bZ x).1)).le.trans (bZ x).2)
        (Av_lim kC s.cont s.abs fun c => tf.comp (tr c)) 0
      simpa only [add_zero, log_one] using h.log one_ne_zero
    have h : Tendsto (fun N => ∑' n, D n N) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) :=
      tendsto_tsum_of_dominated_convergence Sb (fun n => by
        have h := (((lim (fun c => tendsto_atTop_add_const_right _ c tendsto_id) t1 n).sub
          ((lim (fun c => tendsto_atBot_add_const_right _ c tendsto_id) t2 n).comp tendsto_neg_atTop_atBot)).const_mul
            (-(sg n / rr q.2 n))).const_mul (w n)
        rw [sub_zero, mul_zero, mul_zero] at h
        exact h) (.of_forall fun N n => Db n N)
    rwa [tsum_zero] at h
  refine ⟨_, gD.add ((GoodL.av kA s.lf s.abs).mul (-1)), fun N N0 => ?_⟩
  have le : -N ≤ N := by linarith only [N0]
  -- the product identity for the averages
  have prod : ∀ v, Av (kg q.2 G0) f v * Av (kg q.1 G0) f v = Z v := fun v => by
    have e1 := s.product v
    have e2 := s1.product v
    simp only [mul_one] at e2
    have := (Lc_pos s.h).ne'
    have := kB.pos.ne'
    have := kA.pos.ne'
    simp only [hZ, Av, ← e1, ← e2]
    field_simp
  -- Jensen, by the tangent of `1/x` at `P`
  have rat : ∀ n v, ‖w n * (Z v / U n v - 1)‖ ≤ w n * (C / δ + 1) := fun n v => by
    have z0 := s.d0.le.trans (bZ v).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (w0 n)
    rw [abs_one, abs_of_nonneg (div_nonneg z0 (U0 n v).le)]
    exact add_le_add_left (div_le_div₀ C.2 (bZ v).2 s.d0 (Ub n v).1) 1
  have Sr : Summable fun n => w n * (C / δ + 1) := w1.summable.mul_right _
  have jen : ∀ v, Av (kg q.1 G0) f v - 1 ≤ ∑' n, w n * (Z v / U n v - 1) := fun v => by
    set P := Av (kg q.2 G0) f v with hP
    have P0 : 0 < P := s.d0.trans_le (bP v).1
    have M : HasSum (fun n => w n * U n v) P := mixture b0 ba hl s.cont fC v
    have H := ((w1.mul_right (2 * Z v / P - 1)).sub (M.mul_right (Z v / P ^ 2)))
    refine (le_of_eq ?_).trans (hasSum_le (fun n => ?_) H (Summable.of_norm_bounded Sr fun n => rat n v).hasSum)
    · rw [← prod v, ← hP]; field_simp; ring
    · have u0 := U0 n v
      have e : Z v / U n v - 1 - (2 * Z v / P - 1 - U n v * (Z v / P ^ 2)) = Z v * (P - U n v) ^ 2 / (P ^ 2 * U n v) := by
        field_simp; ring
      have h : 0 ≤ Z v * (P - U n v) ^ 2 / (P ^ 2 * U n v) := by have := s.d0.trans_le (bZ v).1; positivity
      nlinarith only [mul_nonneg (w0 n) (h.trans_eq e.symm)]
  -- integrate
  have crat : ∀ n, Continuous (fun v => w n * (Z v / U n v - 1)) := fun n =>
    continuous_const.mul ((cZ.div (Rt n 0).1 fun v => (U0 n v).ne').sub continuous_const)
  have I := intervalIntegral.hasSum_integral_of_dominated_convergence (a := -N) (b := N) (μ := volume)
    (fun n _ => w n * (C / δ + 1)) (fun n => (crat n).aestronglyMeasurable) (fun n => ae_of_all _ fun v _ => rat n v)
    (ae_of_all _ fun _ _ => Sr) intervalIntegrable_const
    (ae_of_all _ fun v _ => (Summable.of_norm_bounded Sr fun n => rat n v).hasSum)
  have E : ∀ n, ∫ v in (-N)..N, w n * (Z v / U n v - 1) = D n N := fun n => by
    rw [intervalIntegral.integral_const_mul, (Rt n N).2]
  simp only [E] at I
  rw [I.tsum_eq]
  have cQ1 : Continuous fun v => Av (kg q.1 G0) f v - 1 := cQ.sub continuous_const
  have m : ∫ v in (-N)..N, (Av (kg q.1 G0) f v - 1) ≤ ∫ v in (-N)..N, ∑' n, w n * (Z v / U n v - 1) :=
    intervalIntegral.integral_mono_on le (cQ1.intervalIntegrable _ _)
    ((continuous_tsum crat Sr rat).intervalIntegrable _ _) fun v _ => jen v
  have e : (fun v => f v - 1) = fun v => (Av (kg q.1 G0) f v - 1) - (Av (kg q.1 G0) f v - f v) := by funext v; ring
  have cD : Continuous fun v => Av (kg q.1 G0) f v - f v := cQ.sub s.cont
  rw [e, intervalIntegral.integral_sub (cQ1.intervalIntegrable _ _) (cD.intervalIntegrable _ _)]
  linarith only [m]

end
end Smol1
