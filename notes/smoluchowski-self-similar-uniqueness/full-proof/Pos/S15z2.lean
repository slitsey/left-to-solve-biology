import Pos.S15z1
import Pos.S15u

namespace Smol1
open Real

/-! FOUR-RISE: the generic forms of the two sides. -/

/-- `1 - Θ` from bounds on `K_a (k+v)` and `K_b` -/
lemma s15_theta {n b P q u w v H D K β zv : ℝ} (hH : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ H)
    (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13) (q0 : 0 ≤ q) (P0 : 0 ≤ P)
    (v0 : 0 ≤ v) (v1 : v ≤ 0.2) (k0 : 0 ≤ u - w) (kK : u - w + v ≤ K) (K2 : K < 2)
    (hD : D ≤ 0.524 + 1.048 * ((2 - K) * s15_c10 K)) (D0 : 0 ≤ D) (D2 : D ≤ 2)
    (hz : (u - w + v) / (2 - (u - w + v)) ≤ zv)
    (hβ : (n ≤ 0.125 ∧ β = 0.406) ∨ (0.125 ≤ n ∧ β = 0.422)) :
    1 - β * P - q * (H + (1 - D * n) * zv)
      ≤ 1 - q * Kj (1 - n) (u - w + v) - P * Kj b (v - (1 - n - b)) := by
  have Ka := s15_Ka_H hH n0 n1 (show 0 ≤ u - w + v by linarith) kK K2 hD
  have Dn : 0 ≤ 1 - D * n := by
    have := mul_le_mul D2 n1 (by linarith) (by norm_num)
    linarith
  have Ka' : Kj (1 - n) (u - w + v) ≤ H + (1 - D * n) * zv :=
    Ka.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz Dn))
  have Kb : Kj b (v - (1 - n - b)) ≤ β := by
    rcases hβ with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (ps_Kb_next (v := v) (B := 0.125) (r0 := 0.406) (r1 := 0.427) b0 bn n0 n1
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by linarith) v1).1 v0
    · exact (ps_Kb_next (v := v) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn n0 n1
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 v1).1 v0
  have m1 := mul_le_mul_of_nonneg_left Ka' q0
  have m2 := mul_le_mul_of_nonneg_left Kb P0
  linarith

/-- `z ≤ (1 - W)(1 - 2q/N)` -/
lemma s15_kz {u w q N W : ℝ} (u1 : u < 1) (wu : w ≤ u) (W0 : 0 ≤ W) (Ww : W ≤ w) (q0 : 0 < q) (N2 : 2 * q ≤ N)
    (I : q * (2 - u - w) ≤ N * (1 - u)) :
    (u - w) / (2 - (u - w)) ≤ (1 - W) * (1 - 2 * q / N) ∧ u - w ≤ (N - 2 * q) / (N - q) := by
  have N0 : 0 < N := by linarith
  have Nq : 0 < N - q := by linarith
  have w1 : 0 < 1 - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have k1 : (u - w) * (N - q) ≤ (1 - w) * (N - 2 * q) := by linarith
  have k2 : (u - w) * (N - q) ≤ (1 - W) * (N - 2 * q) :=
    k1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  refine ⟨?_, ?_⟩
  · have e : (1 - W) * (1 - 2 * q / N) = (1 - W) * (N - 2 * q) / N := by
      rw [mul_div_assoc (1 - W), sub_div, div_self N0.ne']
    rw [e, div_le_div_iff₀ (by linarith) N0]
    have m := mul_le_mul_of_nonneg_left (show (1 - W) * (N - 2 * q) ≤ N - 2 * q by
      exact mul_le_of_le_one_left (by linarith) (by linarith)) k0
    have t : (u - w) * N + (u - w) * ((1 - W) * (N - 2 * q)) ≤ 2 * ((1 - W) * (N - 2 * q)) := by
      have a : (u - w) * N + (u - w) * (N - 2 * q) = 2 * ((u - w) * (N - q)) := by ring
      linarith
    linarith
  · rw [le_div_iff₀ Nq]
    exact k1.trans (mul_le_of_le_one_left (by linarith) (by linarith))

/-- `M₁ ≤ 1` and the mean bound with `M_b ≤ 1` -/
lemma s15_rmean {n b P q u w M p ρ : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (H : Adm (1 - n) b P q u w M)
    (q2 : 0.28 ≤ q) (Pp : P ≤ p) (p1 : p ≤ 0.108) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1.22) (wr : w ≤ ρ * P)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    M ≤ 1 ∧ M ≤ 1 + p - (1 - (1 + 2 * ρ) * p) * ((1 - u) / (1 - w)) := by
  have P0 := H.P0
  have wu := H.wu
  have u1 := H.u1
  have w0 := H.w0
  have w13 : w ≤ 0.1383 := by
    have := mul_le_mul ρ1 (Pp.trans p1) P0.le (by norm_num)
    linarith
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  have M1 : M ≤ 1 := s15_low_M1 (by linarith) n1 (by linarith) wu u1 w0 w13 H.M0 H.M4 I1 hM
  refine ⟨M1, ?_⟩
  have M3 := H.M3
  rw [max_eq_left M1, one_rpow, mul_one] at M3
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg (by linarith) (by linarith)
  have R1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set R := (1 - u) / (1 - w) with hR
  have m1 := mul_le_mul_of_nonneg_right (show P + 2 * w - 1 ≤ (1 + 2 * ρ) * P - 1 by linarith) R0
  have c : 0 ≤ (1 + (1 + 2 * ρ) * R) * (p - P) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) R0)) (by linarith)
  have e : 1 + P - 2 * (1 - w) = P + 2 * w - 1 := by ring
  rw [e] at M3
  linarith

/-- `R ≥ q/(μ - q)` from `I₁` -/
lemma s15_RI {q u w μ : ℝ} (u1 : u < 1) (wu : w ≤ u) (q0 : 0 < q) (I : q * (2 - u - w) ≤ μ * (1 - u)) :
    0 < μ - q ∧ q / (μ - q) ≤ (1 - u) / (1 - w) := by
  have g : 0 < 1 - u := by linarith
  have l : 0 < 1 - w := by linarith
  have e : q * (1 - w) ≤ (μ - q) * (1 - u) := by linarith
  have p : 0 < μ - q := by
    have := lt_of_lt_of_le (mul_pos q0 l) e
    exact pos_of_mul_pos_left this g.le
  refine ⟨p, ?_⟩
  rw [div_le_div_iff₀ p l]
  linarith

/-- the smaller side: the mean `M₁^n < N₀ - s (q - x)` -/
lemma s15_smean {n q u w M x N0 s T ρ : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (u1 : u < 1) (wu : w ≤ u) (M0 : 0 < M)
    (x0 : 0.28 ≤ x) (xq : x ≤ q) (q1 : q ≤ 0.411) (T0 : 0 ≤ T) (c0 : 0 ≤ 1 - (1 + 2 * ρ) * (T * n ^ 2))
    (ρ0 : 0 ≤ ρ) (Nl : 0.9 ≤ N0 - s * (q - x)) (s0 : 0 ≤ s) (N01 : N0 ≤ 1)
    (I1 : q * (2 - u - w) ≤ M ^ n * (1 - u))
    (hM : M ≤ 1 + T * n ^ 2 - (1 - (1 + 2 * ρ) * (T * n ^ 2)) * ((1 - u) / (1 - w)))
    (mm : (1 + T * n ^ 2 - (1 - (1 + 2 * ρ) * (T * n ^ 2)) * (x / (N0 - x))) ^ n < N0)
    (mp : 0 < 1 + T * n ^ 2 - (1 - (1 + 2 * ρ) * (T * n ^ 2)) * (x / (N0 - x)))
    (md : s * (1 + T * n ^ 2 - (1 - (1 + 2 * ρ) * (T * n ^ 2)) * (x / (N0 - x)))
      ≤ n * (1 - (1 + 2 * ρ) * (T * n ^ 2)) * ((N0 + s * x) / (N0 - x) ^ 2) * N0) :
    M ^ n < N0 - s * (q - x) := by
  have np : 0 < n := by linarith
  have q0 : 0 < q := by linarith
  by_contra hc
  rw [not_lt] at hc
  set μ := M ^ n with hμ
  set N := N0 - s * (q - x) with hN
  set c := 1 - (1 + 2 * ρ) * (T * n ^ 2) with hcd
  set m := 1 + T * n ^ 2 - c * (x / (N0 - x)) with hm
  have Np : 0 < N := by linarith
  have sh : 0 ≤ s * (q - x) := mul_nonneg s0 (by linarith)
  have NN : N ≤ N0 := by rw [hN]; linarith
  have N00 : 0 < N0 := by linarith
  have Nx : 0 < N0 - x := by linarith
  obtain ⟨μq, R⟩ := s15_RI u1 wu q0 I1
  have e1n : μ ^ (1 / n) = M := by
    rw [hμ, ← rpow_mul M0.le, mul_one_div_cancel np.ne', rpow_one]
  have c1 : c ≤ 1 := by
    have := mul_nonneg (show 0 ≤ 1 + 2 * ρ by linarith) (mul_nonneg T0 (sq_nonneg n))
    rw [hcd]; linarith
  have hμq : μ ^ (1 / n) ≤ 1 + T * n ^ 2 - c * (q / (μ - q)) := by
    rw [e1n]
    exact hM.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left R c0))
  have e0 : 6.6 ≤ 1 / n := by rw [le_div_iff₀ np]; linarith
  have e10 : 1 / n ≤ 10 := by rw [div_le_iff₀ np]; linarith
  refine s15_mean (e := 1 / n) (N := N) (μ := μ) (x := q) (c := c) (p := T * n ^ 2) e0 e10 Nl hc q0.le q1 c0 c1 hμq ?_
  -- the comparison at `N`
  set h := q - x with hh
  have h0 : 0 ≤ h := by rw [hh]; linarith
  set k := (N0 + s * x) / (N0 - x) ^ 2 with hk
  have Nq : 0 < N - q := by linarith
  have inc : k * h ≤ q / (N - q) - x / (N0 - x) := by
    have d : N - q = (N0 - x) - (1 + s) * h := by rw [hN, hh]; ring
    have dle : N - q ≤ N0 - x := by
      have := mul_nonneg (show 0 ≤ 1 + s by linarith) h0
      linarith
    have e : q / (N - q) - x / (N0 - x) = h * (N0 + s * x) / ((N0 - x) * (N - q)) := by
      rw [div_sub_div _ _ Nq.ne' Nx.ne', mul_comm (N - q) (N0 - x)]
      congr 1
      rw [d, hh]; ring
    have e' : k * h = h * (N0 + s * x) / ((N0 - x) * (N0 - x)) := by rw [hk]; ring
    rw [e, e']
    have sx : 0 ≤ s * x := mul_nonneg s0 (by linarith)
    exact div_le_div_of_nonneg_left (mul_nonneg h0 (by linarith)) (mul_pos Nx Nq)
      (mul_le_mul_of_nonneg_left dle Nx.le)
  have k0 : 0 ≤ k := by
    have sx : 0 ≤ s * x := mul_nonneg s0 (by linarith)
    rw [hk]; exact div_nonneg (by linarith) (sq_nonneg _)
  set a := c * k * h with ha
  have a0 : 0 ≤ a := mul_nonneg (mul_nonneg c0 k0) h0
  have mq : 1 + T * n ^ 2 - c * (q / (N - q)) ≤ m - a := by
    have := mul_le_mul_of_nonneg_left inc c0
    have e : c * (k * h) = a := by rw [ha]; ring
    rw [hm]; linarith
  have key : 1 + T * n ^ 2 - c * (q / (N - q)) < N ^ (1 / n) := by
    rcases le_or_gt (m - a) 0 with d | d
    · exact lt_of_le_of_lt (mq.trans d) (rpow_pos_of_pos Np _)
    refine lt_of_le_of_lt mq ?_
    have am : a / m ≤ 1 := by rw [div_le_one mp]; linarith
    have am0 : 0 ≤ a / m := div_nonneg a0 mp.le
    have B := rpow_one_add_le_one_add_mul_self (s := -(a / m)) (by linarith) (p := n) np.le (by linarith)
    have em : m - a = m * (1 + -(a / m)) := by
      rw [mul_add, mul_one, mul_neg, mul_div_cancel₀ _ mp.ne', sub_eq_add_neg]
    have t : s * h / N0 ≤ n * (a / m) := by
      rw [mul_div_assoc', div_le_div_iff₀ N00 mp]
      have := mul_le_mul_of_nonneg_right md h0
      have e : n * a * N0 = n * c * k * N0 * h := by rw [ha]; ring
      linarith
    have pw : (m - a) ^ n < N := by
      rw [em, mul_rpow mp.le (by linarith)]
      have mn : 0 < m ^ n := rpow_pos_of_pos mp _
      have B' : (1 + -(a / m)) ^ n ≤ 1 - s * h / N0 := B.trans (by linarith)
      have pos : 0 < 1 - s * h / N0 := by
        rw [sub_pos, div_lt_one N00]; linarith
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left B' mn.le) ?_
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right mm pos) (le_of_eq ?_)
      rw [mul_sub, mul_one, mul_div_cancel₀ _ N00.ne', hN]
    have r := rpow_lt_rpow (rpow_nonneg d.le n) pw (show 0 < 1 / n by positivity)
    rwa [← rpow_mul d.le, mul_one_div_cancel np.ne', rpow_one] at r
  linarith

/-- the smaller side, `P ≤ T n²`: the price and one comparison -/
lemma s15_small {n b P q u w σ G ε α F J N Wk δ Tp t L lam h : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b)
    (bn : b < n) (b1 : b ≤ 0.13) (q0 : 0 < q) (P0 : 0 < P) (u1 : u < 1) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (ε0 : 0 ≤ ε)
    (be : n + b ≤ ε) (G0 : 0 < G)
    (GJ : G ≤ n + (1 - u) + σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))))
    (F0 : 0 < F)
    (FD : F ≤ 1 - q * Kj (1 - n) (u - w + σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))))
      - P * Kj b (σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) - (1 - n - b)))
    (c10 : 0 ≤ 2 - σ - 2 * ε * (1 - σ) / G) (c20 : 0 ≤ 1 - ε ^ 2 / G)
    (hα : (α + (2 - σ - 2 * ε * (1 - σ) / G) * (n * q) + (1 - ε ^ 2 / G) * P) * P
      ≤ 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4
        + (2 - σ - 2 * ε * (1 - σ) / G) * (2 * (1 + 0.22 * b) * P * (n * q)) / 2
        + (1 - ε ^ 2 / G) * (4 * ((1 + 0.22 * b) * P) ^ 2) / 4)
    (J0 : 0 ≤ J)
    (Jle : P ≥ t * n ^ 2 → J ≤ α + (2 - σ - 2 * ε * (1 - σ) / G) * (n * q) + (1 - ε ^ 2 / G) * P)
    (N0 : 0 < N) (Nq : 0 < N - q) (Kp : 0 < N - 2 * q - δ * Wk * (N - q))
    (Lp : L ≤ P * ((N - 2 * q - δ * Wk * (N - q)) / (N - q)))
    (price : n ^ 2 * (1 + lam * h) ≤ Tp * L) (Tp0 : 0 < Tp) (lh : 0 ≤ lam * h) (t0 : 0 ≤ t)
    (tK : Tp * t * ((N - 2 * q - δ * Wk * (N - q)) / (N - q)) ≤ 1)
    (num : Tp * q ^ 2 * (N - 2 * q - δ * Wk * (N - q)) * (N - (1 - (1 - σ) ^ 2 / G) * (F * N))
      < J * (F * N) * (1 + lam * h) * (N - q)) :
    s15_R n b P q u w (σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
  set K := (N - 2 * q - δ * Wk * (N - q)) / (N - q) with hK
  have K0 : 0 < K := div_pos Kp Nq
  have np : 0 < n := by linarith
  have n2 : 0 < n ^ 2 := pow_pos np 2
  have p1 : n ^ 2 * (1 + lam * h) ≤ Tp * (P * K) := price.trans (mul_le_mul_of_nonneg_left Lp Tp0.le)
  have Pt : P ≥ t * n ^ 2 := by
    by_contra c
    rw [ge_iff_le, not_le] at c
    have a : n ^ 2 ≤ n ^ 2 * (1 + lam * h) := le_mul_of_one_le_right n2.le (by linarith)
    have b' : Tp * (P * K) < Tp * (t * n ^ 2 * K) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right c K0) Tp0
    have c' := mul_le_mul_of_nonneg_right tK n2.le
    have e : Tp * t * K * n ^ 2 = Tp * (t * n ^ 2 * K) := by ring
    linarith
  refine s15_riseR n0 n1 b0 bn b1 q0 P0 u1 σ0 σ1 ε0 be G0 GJ F0 FD c10 c20 hα ?_
  have XJ := Jle Pt
  set X := α + (2 - σ - 2 * ε * (1 - σ) / G) * (n * q) + (1 - ε ^ 2 / G) * P with hX
  set c0 := 1 - (1 - σ) ^ 2 / G with hc0
  have eK : K * (N - q) = N - 2 * q - δ * Wk * (N - q) := div_mul_cancel₀ _ Nq.ne'
  have num' : Tp * q ^ 2 * K * (1 - c0 * F) < J * F * (1 + lam * h) := by
    have e1 : Tp * q ^ 2 * (N - 2 * q - δ * Wk * (N - q)) * (N - c0 * (F * N))
        = (Tp * q ^ 2 * K * (1 - c0 * F)) * (N * (N - q)) := by rw [← eK]; ring
    have e2 : J * (F * N) * (1 + lam * h) * (N - q) = (J * F * (1 + lam * h)) * (N * (N - q)) := by ring
    rw [e1, e2] at num
    exact lt_of_mul_lt_mul_right num (mul_nonneg N0.le Nq.le)
  have q2 : 0 < q ^ 2 := pow_pos q0 2
  have D : 0 < Tp * q ^ 2 * K := mul_pos (mul_pos Tp0 q2) K0
  have e : P / (n * q) ^ 2 = P / (n ^ 2 * q ^ 2) := by rw [mul_pow]
  have lo : (1 + lam * h) / (Tp * q ^ 2 * K) ≤ P / (n * q) ^ 2 := by
    rw [e, div_le_div_iff₀ D (mul_pos n2 q2)]
    have m := mul_le_mul_of_nonneg_right p1 q2.le
    have e1 : (1 + lam * h) * (n ^ 2 * q ^ 2) = n ^ 2 * (1 + lam * h) * q ^ 2 := by ring
    have e2 : Tp * (P * K) * q ^ 2 = P * (Tp * q ^ 2 * K) := by ring
    linarith
  have lp : 0 ≤ (1 + lam * h) / (Tp * q ^ 2 * K) := div_nonneg (by linarith) D.le
  have m : J * ((1 + lam * h) / (Tp * q ^ 2 * K)) ≤ X * (P / (n * q) ^ 2) :=
    mul_le_mul XJ lo lp (J0.trans XJ)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl m) F0.le)
  have e3 : F * (c0 + J * ((1 + lam * h) / (Tp * q ^ 2 * K)))
      = (F * c0 * (Tp * q ^ 2 * K) + J * F * (1 + lam * h)) / (Tp * q ^ 2 * K) := by
    rw [eq_div_iff D.ne', mul_assoc, add_mul, mul_assoc J, div_mul_cancel₀ _ D.ne']
    ring
  rw [e3, lt_div_iff₀ D]
  linarith

/-- the correction `g(z, v) = (z + (1+z) v/2) / (1 - (1+z) v/2)` -/
noncomputable def s15_g (z v : ℝ) : ℝ := (z + (1 + z) / 2 * v) / (1 - (1 + z) / 2 * v)

lemma s15_g_mono {z v V : ℝ} (z0 : 0 ≤ z) (v0 : 0 ≤ v) (vV : v ≤ V) (d : 0 < 1 - (1 + z) / 2 * V) :
    s15_g z v ≤ s15_g z V := by
  have a : 0 ≤ (1 + z) / 2 := by linarith
  have m := mul_le_mul_of_nonneg_left vV a
  have m0 := mul_nonneg a v0
  unfold s15_g
  exact div_le_div₀ (add_nonneg z0 (mul_nonneg a (v0.trans vV))) (add_le_add le_rfl m) d (sub_le_sub le_rfl m)

/-- `g` grows at most `1.2` times as fast as `z` -/
lemma s15_g_lip {z1 z2 V : ℝ} (z20 : 0 ≤ z2) (z12 : z2 ≤ z1) (z11 : z1 ≤ 1) (V0 : 0 ≤ V) (V1 : V ≤ 0.08) :
    s15_g z1 V - s15_g z2 V ≤ 1.2 * (z1 - z2) := by
  have d : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → 0.92 ≤ 1 - (1 + z) / 2 * V := fun z z0 z1' => by
    have := mul_le_mul (show (1 + z) / 2 ≤ 1 by linarith) V1 V0 (by norm_num)
    linarith
  have d1 := d z1 (z20.trans z12) z11
  have d2 := d z2 z20 (z12.trans z11)
  have e : ∀ z : ℝ, 0 < 1 - (1 + z) / 2 * V → s15_g z V = (1 + z) / (1 - (1 + z) / 2 * V) - 1 - 0 := fun z dz => by
    unfold s15_g
    rw [sub_zero, eq_sub_iff_add_eq, div_add_one dz.ne']
    congr 1
    ring
  have p1 : 0 < 1 - (1 + z1) / 2 * V := by linarith
  have p2 : 0 < 1 - (1 + z2) / 2 * V := by linarith
  have e12 : (1 + z1) / (1 - (1 + z1) / 2 * V) - (1 + z2) / (1 - (1 + z2) / 2 * V)
      = (z1 - z2) / ((1 - (1 + z1) / 2 * V) * (1 - (1 + z2) / 2 * V)) := by
    rw [div_sub_div _ _ p1.ne' p2.ne']
    congr 1
    ring
  have m : 0.92 * 0.92 ≤ (1 - (1 + z1) / 2 * V) * (1 - (1 + z2) / 2 * V) := mul_le_mul d1 d2 (by norm_num) p1.le
  have b : (z1 - z2) / ((1 - (1 + z1) / 2 * V) * (1 - (1 + z2) / 2 * V)) ≤ 1.2 * (z1 - z2) := by
    rw [div_le_iff₀ (mul_pos p1 p2)]
    have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ 1.2 * (z1 - z2) by linarith)
    linarith
  rw [e z1 p1, e z2 p2]
  linarith

/-- the height term increases with `q` up to `Q` -/
lemma s15_qmono {q Q H E V W N : ℝ} (q0 : 0 ≤ q) (qQ : q ≤ Q) (Q1 : Q ≤ 0.411) (H2 : 2 ≤ H) (E0 : 0 ≤ E)
    (E1 : E ≤ 1) (V0 : 0 ≤ V) (V1 : V ≤ 0.08) (W0 : 0 ≤ W) (W1 : W ≤ 1) (N0 : 0.9 ≤ N) (N2 : 2 * Q ≤ N) :
    q * (H + E * s15_g ((1 - W) * (1 - 2 * q / N)) V) ≤ Q * (H + E * s15_g ((1 - W) * (1 - 2 * Q / N)) V) := by
  have Np : 0 < N := by linarith
  have Q0 : 0 ≤ Q := q0.trans qQ
  have W' : 0 ≤ 1 - W := by linarith
  have J : 0 ≤ 1 - 2 * Q / N := by
    rw [sub_nonneg, div_le_one Np]; exact N2
  have Jm : 1 - 2 * Q / N ≤ 1 - 2 * q / N := by
    have := div_le_div_of_nonneg_right (show 2 * q ≤ 2 * Q by linarith) Np.le
    linarith
  have J1 : 1 - 2 * q / N ≤ 1 := by
    have := div_nonneg (show 0 ≤ 2 * q by linarith) Np.le
    linarith
  set z1 := (1 - W) * (1 - 2 * q / N) with h1
  set z2 := (1 - W) * (1 - 2 * Q / N) with h2
  have z20 : 0 ≤ z2 := mul_nonneg W' J
  have z12 : z2 ≤ z1 := mul_le_mul_of_nonneg_left Jm W'
  have z11 : z1 ≤ 1 := by
    have := mul_le_mul (show 1 - W ≤ 1 by linarith) J1 (J.trans Jm) (by norm_num)
    linarith
  have L := s15_g_lip z20 z12 z11 V0 V1
  have dz : z1 - z2 ≤ 2.23 * (Q - q) := by
    have e : z1 - z2 = (1 - W) * (2 * (Q - q) / N) := by rw [h1, h2]; ring
    have a : 2 * (Q - q) / N ≤ 2.23 * (Q - q) := by
      rw [div_le_iff₀ Np]
      have := mul_le_mul_of_nonneg_left N0 (show 0 ≤ 2.23 * (Q - q) by linarith)
      linarith
    rw [e]
    have b : 0 ≤ 2 * (Q - q) / N := div_nonneg (by linarith) Np.le
    exact (mul_le_of_le_one_left b (by linarith)).trans a
  have g2 : 0 ≤ s15_g z1 V := by
    have z10 : 0 ≤ z1 := z20.trans z12
    have a : 0 ≤ (1 + z1) / 2 := by linarith
    have := mul_le_mul (show (1 + z1) / 2 ≤ 1 by linarith) V1 V0 (by norm_num)
    unfold s15_g
    exact div_nonneg (add_nonneg z10 (mul_nonneg a V0)) (by linarith)
  -- `E Q (g(z₁) - g(z₂)) ≤ (Q - q)(H + E g(z₁))`
  have A : s15_g z1 V - s15_g z2 V ≤ 2.7 * (Q - q) := by linarith
  have B : E * Q ≤ 0.411 := by
    have := mul_le_mul E1 Q1 Q0 (by norm_num)
    linarith
  have C : E * Q * (s15_g z1 V - s15_g z2 V) ≤ 0.411 * (2.7 * (Q - q)) := by
    have t1 := mul_le_mul_of_nonneg_left A (mul_nonneg E0 Q0)
    have t2 := mul_le_mul_of_nonneg_right B (show 0 ≤ 2.7 * (Q - q) by linarith)
    linarith
  have D : 2 * (Q - q) ≤ (Q - q) * (H + E * s15_g z1 V) := by
    have := mul_le_mul_of_nonneg_left (show 2 ≤ H + E * s15_g z1 V by
      have := mul_nonneg E0 g2
      linarith) (show 0 ≤ Q - q by linarith)
    linarith
  linarith

/-- the direct side, `P ≥ T n²`: one lower line for `F` and the three endpoint tests -/
lemma s15_direct {n b P q u w σ G ε α F0 D T l r P0 p1 Q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b)
    (bn : b < n) (b1 : b ≤ 0.13) (q0 : 0 < q) (qQ : q ≤ Q) (u1 : u < 1) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (ε0 : 0 ≤ ε)
    (be : n + b ≤ ε) (G0 : 0 < G)
    (GJ : G ≤ n + (1 - u) + σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))))
    (FD : F0 - D * (P - P0) ≤ 1 - q * Kj (1 - n) (u - w + σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))))
      - P * Kj b (σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) - (1 - n - b)))
    (c10 : 0 ≤ 2 - σ - 2 * ε * (1 - σ) / G) (c20 : 0 ≤ 1 - ε ^ 2 / G)
    (hα : (α + (2 - σ - 2 * ε * (1 - σ) / G) * (n * q) + (1 - ε ^ 2 / G) * P) * P
      ≤ 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4
        + (2 - σ - 2 * ε * (1 - σ) / G) * (2 * (1 + 0.22 * b) * P * (n * q)) / 2
        + (1 - ε ^ 2 / G) * (4 * ((1 + 0.22 * b) * P) ^ 2) / 4)
    (α0 : 0 ≤ α) (T0 : 0 < T) (l0 : 0 < l) (ln : l ≤ n) (nr : n ≤ r) (PT : T * n ^ 2 ≤ P) (Pp : P ≤ p1)
    (eP : P0 = T * r ^ 2) (D0 : 0 ≤ D) (Fpos : 0 < F0 - D * (p1 - P0)) (P01 : P0 ≤ p1)
    (t1 : ∀ ν : ℝ, l ≤ ν → ν ≤ r → 1 < (F0 + D * T * (r ^ 2 - ν ^ 2))
      * ((1 - (1 - σ) ^ 2 / G) + (α + (2 - σ - 2 * ε * (1 - σ) / G) * (ν * Q)
        + (1 - ε ^ 2 / G) * (T * ν ^ 2)) * (T / Q ^ 2)))
    (t2 : 1 < (F0 - D * (p1 - P0)) * ((1 - (1 - σ) ^ 2 / G)
      + (α + (2 - σ - 2 * ε * (1 - σ) / G) * (r * Q) + (1 - ε ^ 2 / G) * P0) * (p1 / (r * Q) ^ 2))) :
    s15_R n b P q u w (σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
  have np : 0 < n := by linarith
  have Q0 : 0 < Q := q0.trans_le qQ
  have rp : 0 < r := np.trans_le nr
  have P00 : 0 < P := lt_of_lt_of_le (mul_pos T0 (pow_pos np 2)) PT
  have F0' : 0 < F0 - D * (P - P0) := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right Pp P0) D0
    linarith
  refine s15_riseR n0 n1 b0 bn b1 q0 P00 u1 σ0 σ1 ε0 be G0 GJ F0' FD c10 c20 hα ?_
  set c0 := 1 - (1 - σ) ^ 2 / G with hc0
  set c1 := 2 - σ - 2 * ε * (1 - σ) / G with hc1
  set c2 := 1 - ε ^ 2 / G with hc2
  have Pn : 0 ≤ P0 := by rw [eP]; exact mul_nonneg T0.le (sq_nonneg _)
  rcases le_total P P0 with d | d
  · -- `ν = √(P/T)`
    set ν := sqrt (P / T) with hν
    have PT0 : 0 ≤ P / T := div_nonneg P00.le T0.le
    have ν2 : ν ^ 2 = P / T := sq_sqrt PT0
    have eT : T * ν ^ 2 = P := by rw [ν2, mul_div_cancel₀ _ T0.ne']
    have nν : n ≤ ν := by
      have a : n ^ 2 ≤ P / T := by rw [le_div_iff₀ T0, mul_comm]; exact PT
      have := sqrt_le_sqrt a
      rwa [sqrt_sq np.le] at this
    have νr : ν ≤ r := by
      have a : P / T ≤ r ^ 2 := by rw [div_le_iff₀ T0, mul_comm, ← eP]; exact d
      have := sqrt_le_sqrt a
      rwa [sqrt_sq rp.le] at this
    have νp : 0 < ν := np.trans_le nν
    have h := t1 ν (ln.trans nν) νr
    have eF : F0 + D * T * (r ^ 2 - ν ^ 2) = F0 - D * (P - P0) := by
      have e1 : D * T * (r ^ 2 - ν ^ 2) = D * (T * r ^ 2) - D * (T * ν ^ 2) := by ring
      rw [e1, ← eP, eT]; ring
    rw [eF] at h
    refine h.trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) F0'.le)
    have e1 : (α + c1 * (ν * Q) + c2 * (T * ν ^ 2)) * (T / Q ^ 2)
        = α * (T / Q ^ 2) + c1 * (ν * T / Q) + c2 * (P * (T / Q ^ 2)) := by
      rw [eT]
      have := Q0.ne'
      field_simp
      try ring
    have e2 : (α + c1 * (n * q) + c2 * P) * (P / (n * q) ^ 2)
        = α * (P / (n * q) ^ 2) + c1 * (P / (n * q)) + c2 * (P * (P / (n * q) ^ 2)) := by
      have := q0.ne'
      have := np.ne'
      field_simp
      try ring
    rw [e1, e2]
    have nq : 0 < n * q := mul_pos np q0
    have x1 : T / Q ^ 2 ≤ P / (n * q) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos Q0 2) (pow_pos nq 2)]
      have a : (n * q) ^ 2 ≤ n ^ 2 * Q ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le qQ 2) (sq_nonneg n)
      have m := mul_le_mul_of_nonneg_left a T0.le
      have m' := mul_le_mul_of_nonneg_right PT (sq_nonneg Q)
      linarith
    have x2 : ν * T / Q ≤ P / (n * q) := by
      rw [div_le_div_iff₀ Q0 nq, ← eT]
      have a : n * q ≤ ν * Q := mul_le_mul nν qQ q0.le νp.le
      have m := mul_le_mul_of_nonneg_left a (mul_nonneg νp.le T0.le)
      linarith
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left x1 α0) (mul_le_mul_of_nonneg_left x2 c10))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x1 P00.le) c20)
  · -- `P ≥ P₀`: concave in `P`
    have rQ : 0 < r * Q := mul_pos rp Q0
    set s := 1 / (r * Q) ^ 2 with hs
    have s0 : 0 ≤ s := one_div_nonneg.2 (sq_nonneg _)
    set Y := α + c1 * (r * Q) + c2 * P0 with hY
    have Y0 : 0 ≤ Y := add_nonneg (add_nonneg α0 (mul_nonneg c10 rQ.le)) (mul_nonneg c20 Pn)
    have e1 : p1 / (r * Q) ^ 2 = p1 * s := by rw [hs]; ring
    rw [e1] at t2
    have h := t1 r (ln.trans nr) le_rfl
    have e2 : F0 + D * T * (r ^ 2 - r ^ 2) = F0 := by ring
    have e3 : T / Q ^ 2 = P0 * s := by
      rw [hs, eP]
      have := Q0.ne'
      have := rp.ne'
      field_simp
      try ring
    rw [e2, e3, show T * r ^ 2 = P0 from eP.symm] at h
    have low : 1 < (F0 - D * (P - P0)) * (c0 + Y * (P * s)) := by
      rcases eq_or_lt_of_le P01 with c | c
      · have e : P = P0 := le_antisymm (by linarith) d
        rw [e, sub_self, mul_zero, sub_zero]
        exact h
      -- the quadratic in `P` is concave
      set lam := (P - P0) / (p1 - P0) with hl
      have w0 : 0 < p1 - P0 := by linarith
      have l0' : 0 ≤ lam := div_nonneg (by linarith) w0.le
      have l1' : lam ≤ 1 := by rw [hl, div_le_one w0]; linarith
      have eP' : P = P0 + lam * (p1 - P0) := by rw [hl, div_mul_cancel₀ _ w0.ne']; ring
      have conc : (1 - lam) * (F0 * (c0 + Y * (P0 * s)))
            + lam * ((F0 - D * (p1 - P0)) * (c0 + Y * (p1 * s)))
          ≤ (F0 - D * (P - P0)) * (c0 + Y * (P * s)) := by
        have e : (F0 - D * (P - P0)) * (c0 + Y * (P * s))
            - ((1 - lam) * (F0 * (c0 + Y * (P0 * s))) + lam * ((F0 - D * (p1 - P0)) * (c0 + Y * (p1 * s))))
            = lam * (1 - lam) * (D * (Y * s) * (p1 - P0) ^ 2) := by
          rw [eP']; ring
        have := mul_nonneg (mul_nonneg l0' (sub_nonneg.2 l1'))
          (mul_nonneg (mul_nonneg D0 (mul_nonneg Y0 s0)) (sq_nonneg (p1 - P0)))
        linarith
      refine lt_of_lt_of_le ?_ conc
      rcases eq_or_lt_of_le l0' with z | z
      · rw [← z]; linarith
      have a := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 l1')
      have b' := mul_lt_mul_of_pos_left t2 z
      linarith
    refine low.trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) F0'.le)
    have nq : 0 < n * q := mul_pos np q0
    have x1 : P * s ≤ P / (n * q) ^ 2 := by
      rw [hs, mul_one_div]
      exact div_le_div_of_nonneg_left P00.le (pow_pos nq 2)
        (pow_le_pow_left₀ nq.le (mul_le_mul nr qQ q0.le rp.le) 2)
    have x2 : r * Q * (P * s) ≤ n * q * (P / (n * q) ^ 2) := by
      have a1 : r * Q * (P * s) = P / (r * Q) := by
        rw [hs]
        have := Q0.ne'
        have := rp.ne'
        field_simp
        try ring
      have a2 : n * q * (P / (n * q) ^ 2) = P / (n * q) := by
        have := q0.ne'
        have := np.ne'
        field_simp
        try ring
      rw [a1, a2]
      exact div_le_div_of_nonneg_left P00.le nq (mul_le_mul nr qQ q0.le rp.le)
    have e4 : Y * (P * s) = α * (P * s) + c1 * (r * Q * (P * s)) + c2 * (P0 * (P * s)) := by rw [hY]; ring
    have e5 : (α + c1 * (n * q) + c2 * P) * (P / (n * q) ^ 2)
        = α * (P / (n * q) ^ 2) + c1 * (n * q * (P / (n * q) ^ 2)) + c2 * (P * (P / (n * q) ^ 2)) := by ring
    rw [e4, e5]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left x1 α0) (mul_le_mul_of_nonneg_left x2 c10))
      (mul_le_mul_of_nonneg_left ?_ c20)
    exact mul_le_mul d x1 (mul_nonneg P00.le s0) P00.le

end Smol1
