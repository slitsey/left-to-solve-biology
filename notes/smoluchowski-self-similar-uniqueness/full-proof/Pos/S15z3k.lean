import Pos.S15z3

namespace Smol1
open Real

/-! FOUR-RISE: the steps of a row, once, with the row numbers as variables. -/

/-- smaller side: `M₁ ≤ 1` and `M₁ⁿ < N(q)` -/
lemma s15_bMean {n b P q u w M N N0 sl x y T ρ l r : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15)
    (H : Adm (1 - n) b P q u w M) (x0 : 0.28 ≤ x) (qx : x ≤ q) (qQ : q ≤ 0.411) (T0 : 0 ≤ T) (ρ0 : 0 ≤ ρ)
    (ρ1 : ρ ≤ 1.22) (p1 : T * r ^ 2 ≤ 0.108) (c0 : (1 + 2 * ρ) * (T * r ^ 2) ≤ 1) (wr : w ≤ ρ * P)
    (PT : P ≤ T * n ^ 2) (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (l0 : 0 < l) (ln : l ≤ n) (nr : n ≤ r) (hy : y = x / (N0 - x)) (y0 : 0 < y) (y1 : y < 1)
    (sl0 : 0 ≤ sl) (N01 : N0 ≤ 1) (hN : N = N0 - sl * (q - x)) (Nl : 0.9 ≤ N)
    (hl : ((1 - y) + (T * (1 + (1 + 2 * ρ) * y)) * l ^ 2) ^ l ≤ N0 - 0.0001)
    (hr : ((1 - y) + (T * (1 + (1 + 2 * ρ) * y)) * r ^ 2) ^ r ≤ N0 - 0.0001)
    (md : sl * (1 + T * n ^ 2 - (1 - (1 + 2 * ρ) * (T * n ^ 2)) * (x / (N0 - x)))
      ≤ n * (1 - (1 + 2 * ρ) * (T * n ^ 2)) * ((N0 + sl * x) / (N0 - x) ^ 2) * N0) :
    M ≤ 1 ∧ M ^ n < N := by
  have n01 : 0.1 ≤ n := by linarith only [n0]
  have np : 0 < n := by linarith only [n0]
  have Tn : T * n ^ 2 ≤ T * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le nr 2) T0
  obtain ⟨M1, hmR⟩ := s15_rmean (p := T * n ^ 2) (ρ := ρ) n01 n1 H (le_trans x0 qx) PT (Tn.trans p1) ρ0 ρ1 wr hM
  refine ⟨M1, ?_⟩
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  have cρ : (1 + 2 * ρ) * (T * n ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left Tn (by linarith only [ρ0])).trans c0
  have Tn0 : 0 ≤ T * n ^ 2 := mul_nonneg T0 (sq_nonneg n)
  have sq : 0 ≤ sl * (q - x) := mul_nonneg sl0 (sub_nonneg.2 qx)
  rw [hN]
  refine s15_smean (T := T) (ρ := ρ) n01 n1 H.u1 H.wu H.M0 x0 qx qQ T0 (by linarith only [cρ]) ρ0
    (by linarith only [hN, Nl]) sl0 N01 I1 hmR ?_ ?_ md
  · have e : ∀ v : ℝ, 1 + T * v ^ 2 - (1 - (1 + 2 * ρ) * (T * v ^ 2)) * y
        = (1 - y) + (T * (1 + (1 + 2 * ρ) * y)) * v ^ 2 := fun v => by ring
    rw [← hy, e]
    have d0 : 0 ≤ T * (1 + (1 + 2 * ρ) * y) :=
      mul_nonneg T0 (add_nonneg zero_le_one (mul_nonneg (by linarith only [ρ0]) y0.le))
    have L0 : 0 < N0 - 0.0001 := by linarith only [hN, Nl, sq]
    exact (s15_mmax (by linarith only [y1]) d0 l0 ln nr L0 hl hr).trans_lt (sub_lt_self _ (by norm_num))
  · rw [← hy]
    have t : 0 ≤ (1 + 2 * ρ) * (T * n ^ 2) := mul_nonneg (by linarith only [ρ0]) Tn0
    have m := mul_le_mul_of_nonneg_right (show 1 - (1 + 2 * ρ) * (T * n ^ 2) ≤ 1 by linarith only [t]) y0.le
    linarith only [m, y1, Tn0]

/-- smaller side: the ratio `(1-u)/(1-w)` from the mean -/
lemma s15_bR {q u w M n N N0 sl x y : ℝ} (x0 : 0 < x) (xq : x ≤ q) (u1 : u < 1) (wu : w ≤ u) (sl0 : 0 ≤ sl)
    (hN : N = N0 - sl * (q - x)) (Nq : 0 < N - q) (hy : y = x / (N0 - x)) (mu : M ^ n < N)
    (I1 : q * (2 - u - w) ≤ M ^ n * (1 - u)) :
    y ≤ q / (N - q) ∧ q * (2 - u - w) ≤ N * (1 - u) ∧ q / (N - q) ≤ (1 - u) / (1 - w) := by
  have q0 : 0 < q := lt_of_lt_of_le x0 xq
  have IN : q * (2 - u - w) ≤ N * (1 - u) :=
    I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith only [u1]))
  refine ⟨?_, IN, (s15_RI u1 wu q0 IN).2⟩
  have sq : 0 ≤ sl * (q - x) := mul_nonneg sl0 (sub_nonneg.2 xq)
  rw [hy]
  exact div_le_div₀ q0.le xq Nq (by linarith only [hN, sq, xq])

/-- smaller side: `P ≥ t n²` from the price -/
lemma s15_bPt {n P t q N Kn lam h L Tp : ℝ} (Kp : 0 < Kn) (Nq : 0 < N - q)
    (price : n ^ 2 * (1 + lam * h) ≤ Tp * L) (Lp : L ≤ P * (Kn / (N - q)))
    (tK : Tp * t * (Kn / (N - q)) ≤ 1) (Tp0 : 0 < Tp) (lh : 0 ≤ lam * h) : t * n ^ 2 ≤ P := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Kn / (N - q) := ⟨_, rfl⟩
  rw [← hK] at Lp tK
  have K0 : 0 < K := hK ▸ div_pos Kp Nq
  by_contra c
  rw [not_le] at c
  have a : n ^ 2 ≤ n ^ 2 * (1 + lam * h) := le_mul_of_one_le_right (sq_nonneg n) (by linarith only [lh])
  have p1 : n ^ 2 * (1 + lam * h) ≤ Tp * (P * K) := price.trans (mul_le_mul_of_nonneg_left Lp Tp0.le)
  have b' : Tp * (P * K) < Tp * (t * n ^ 2 * K) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right c K0) Tp0
  have c' := mul_le_mul_of_nonneg_right tK (sq_nonneg n)
  have e : Tp * t * K * n ^ 2 = Tp * (t * n ^ 2 * K) := by ring
  linarith only [a, p1, b', c', e]

/-- `G ≤ n + (1-u) + v` -/
lemma s15_bGJ {n u w A σ l x G y Wm : ℝ} (ln : l ≤ n) (w1 : w ≤ Wm) (Wm1 : Wm < 1) (y0 : 0 ≤ y)
    (R : y ≤ (1 - u) / (1 - w)) (σ0 : 0 ≤ σ) (hA : 1.97 * (l * x) ≤ A)
    (hG : G ≤ l + (1 - Wm) * y + 1.97 * σ * l * x) : G ≤ n + (1 - u) + σ * A := by
  have l1 : 0 < 1 - w := by linarith only [w1, Wm1]
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l1.ne'
  have m := mul_le_mul R (show 1 - Wm ≤ 1 - w by linarith only [w1]) (by linarith only [Wm1]) (y0.trans R)
  rw [eR] at m
  have s1 := mul_le_mul_of_nonneg_left hA σ0
  linarith only [hG, m, s1, ln]

/-- smaller side: `z` and the bound for `(k+v)/(2-k-v)` -/
lemma s15_bhz {q u w N N0 W x v vm V B y2 y E : ℝ} (q0 : 0 < q) (u1 : u < 1) (wu : w ≤ u) (W0 : 0 ≤ W)
    (W1 : W ≤ 1) (Ww : W ≤ w) (N2 : 2 * q ≤ N) (Np : 0 < N) (NN : N ≤ N0) (xq : x ≤ q) (Nq : 0 < N - q)
    (IN : q * (2 - u - w) ≤ N * (1 - u)) (yq : y ≤ q / (N - q)) (v0 : 0 ≤ v) (vm1 : v ≤ vm) (vmV : vm ≤ V)
    (V1 : V ≤ 0.08) (y2e : y2 = 2 * (1 - x / N0)) (dy : y2 * V < 2) (hB : y2 ^ 2 ≤ B * (2 - y2 * V))
    (B0 : 0 ≤ B) (hE : B * vm ≤ E) (y0 : 0 < y) :
    0 ≤ (1 - W) * (1 - 2 * q / N) ∧ (1 - W) * (1 - 2 * q / N) ≤ 1 - 2 * x / N0 ∧ u - w ≤ 1 - y ∧
      (u - w + v) / (2 - (u - w + v)) ≤ (1 - W) * (1 - 2 * q / N) + E := by
  obtain ⟨kz, kk⟩ := s15_kz (W := W) u1 wu W0 Ww q0 N2 IN
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (1 - W) * (1 - 2 * q / N) := ⟨_, rfl⟩
  rw [← hz] at kz ⊢
  have kq : u - w ≤ 1 - y := by
    have e : (N - 2 * q) / (N - q) = 1 - q / (N - q) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq Nq.ne']
      ring
    linarith only [kk, e, yq]
  have c : 0 ≤ 1 - 2 * q / N := by
    rw [sub_nonneg, div_le_one Np]
    exact N2
  have z0 : 0 ≤ z := hz ▸ mul_nonneg (by linarith only [W1]) c
  have a : x / N0 ≤ q / N := div_le_div₀ q0.le xq Np NN
  have m := mul_le_of_le_one_left c (show 1 - W ≤ 1 by linarith only [W0])
  have e1 : 2 * q / N = 2 * (q / N) := by ring
  have e2 : 2 * x / N0 = 2 * (x / N0) := by ring
  have zm : z ≤ 1 - 2 * x / N0 := by linarith only [hz, m, a, e1, e2]
  have zx : 1 + z ≤ y2 := by linarith only [zm, e2, y2e]
  refine ⟨z0, zm, kq, ?_⟩
  have zle : z ≤ 1 := by
    have t : 0 ≤ 2 * q / N := div_nonneg (by linarith only [q0]) Np.le
    linarith only [hz, m, t]
  have kq1 : u - w < 1 := by linarith only [kq, y0]
  have d : 0 < 1 - (1 + z) / 2 * v := by
    have := mul_le_mul (show (1 + z) / 2 ≤ 1 by linarith only [zle]) (show v ≤ 0.08 by linarith only [vm1, vmV, V1])
      v0 zero_le_one
    linarith only [this]
  have za := s15_zadd kq1 z0 kz v0 d (by linarith only [kq1, vm1, vmV, V1])
  have gl := s15_glin (y := y2) (V := V) (B := B) (w := vm) z0 zx v0 (vm1.trans vmV) dy vm1 hB B0
  unfold s15_g at gl
  exact za.trans (gl.trans (by linarith only [hE]))

/-- smaller side, row 1: `k + v ≤ K` -/
lemma s15_bkv {q u w N v vq K : ℝ} (w0 : 0 ≤ w) (wu : w ≤ u) (u1 : u < 1) (Nq : 0 < N - q)
    (RI : q / (N - q) ≤ (1 - u) / (1 - w)) (d1 : q ≤ N - q) (a : (1 - K) + vq ≤ q / (N - q)) (v1 : v ≤ vq) :
    u - w + v ≤ K := by
  have l1 : 0 < 1 - w := by linarith only [wu, u1]
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l1.ne'
  have m := mul_le_mul_of_nonneg_right RI l1.le
  rw [eR] at m
  have d : q / (N - q) ≤ 1 := by
    rw [div_le_one Nq]
    exact d1
  have dw := mul_le_mul_of_nonneg_right d w0
  linarith only [m, dw, a, v1]

/-- smaller side: the lower bound `F` for `1 - q K_a - P K_b` -/
lemma s15_bFD {n b P q u w v H D K β z E T F : ℝ} (hH : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ H)
    (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13) (q0 : 0 ≤ q) (P0 : 0 ≤ P)
    (v0 : 0 ≤ v) (v1 : v ≤ 0.2) (k0 : 0 ≤ u - w) (kK : u - w + v ≤ K) (K2 : K < 2)
    (hD : D ≤ 0.524 + 1.048 * ((2 - K) * s15_c10 K)) (D0 : 0 ≤ D) (D2 : D ≤ 2)
    (hz : (u - w + v) / (2 - (u - w + v)) ≤ z + E)
    (hβ : (n ≤ 0.125 ∧ β = 0.406) ∨ (0.125 ≤ n ∧ β = 0.422)) (PT : P ≤ T * n ^ 2) (β0 : 0 ≤ β)
    (hF : F = 1 - β * T * n ^ 2 - q * (H + (1 - D * n) * (z + E))) :
    F ≤ 1 - q * Kj (1 - n) (u - w + v) - P * Kj b (v - (1 - n - b)) := by
  have th := s15_theta (n := n) (b := b) (P := P) (q := q) (u := u) (w := w) (v := v) (H := H) (D := D) (K := K)
    (β := β) (zv := z + E) hH n0 n1 b0 bn b1 q0 P0 v0 v1 k0 kK K2 hD D0 D2 hz hβ
  have m := mul_le_mul_of_nonneg_left PT β0
  linarith only [th, m, hF]

/-- smaller side: `F > 0` from its value at the ends -/
lemma s15_bF0 {q n T r l Q β H D z zm E Em F : ℝ} (q0 : 0 ≤ q) (qQ : q ≤ Q) (n0 : 0 ≤ n) (ln : l ≤ n)
    (nr : n ≤ r) (H0 : 0 ≤ H) (Dr : D * r ≤ 1) (D0 : 0 ≤ D) (β0 : 0 ≤ β) (T0 : 0 ≤ T) (z0 : 0 ≤ z) (zle : z ≤ zm)
    (E0 : 0 ≤ E) (Ele : E ≤ Em) (pos : 0 < 1 - β * T * r ^ 2 - Q * (H + (1 - D * l) * (zm + Em)))
    (hF : F = 1 - β * T * n ^ 2 - q * (H + (1 - D * n) * (z + E))) : 0 < F := by
  have br0 : 0 ≤ z + E := add_nonneg z0 E0
  have br : z + E ≤ zm + Em := add_le_add zle Ele
  have Dnr := mul_le_mul_of_nonneg_left nr D0
  have Dlr := mul_le_mul_of_nonneg_left (ln.trans nr) D0
  have Dln := mul_le_mul_of_nonneg_left ln D0
  have Dn : 1 - D * n ≤ 1 - D * l := by linarith only [Dln]
  have Dn0 : 0 ≤ 1 - D * n := by linarith only [Dnr, Dr]
  have Dl0 : 0 ≤ 1 - D * l := by linarith only [Dlr, Dr]
  have m1 := mul_le_mul Dn br br0 Dl0
  have m2 := mul_le_mul qQ (add_le_add (le_refl H) m1) (add_nonneg H0 (mul_nonneg Dn0 br0)) (q0.trans qQ)
  have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n0 nr 2) (mul_nonneg β0 T0)
  linarith only [m2, m3, pos, hF]

/-- direct side: the mean and the ratio -/
lemma s15_bdMean {n b P q u w M x ρ p Rs Ns e : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15)
    (H : Adm (1 - n) b P q u w M) (x0 : 0.28 ≤ x) (x4 : x ≤ 0.411) (qx : x ≤ q) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1.22)
    (p1 : p ≤ 0.108) (Pp : P ≤ p) (wr : w ≤ ρ * P) (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (c0 : (1 + 2 * ρ) * p ≤ 1) (pp : 0 ≤ p) (e0 : 6.6 ≤ e) (e1 : e ≤ 10) (ne : 1 ≤ n * e) (Rs0 : 0 < Rs)
    (hNs : Ns = x + x / Rs) (N0 : 0.9 ≤ Ns)
    (num : 1 + p < Ns ^ e + (1 - (1 + 2 * ρ) * p) * (x / (Ns - x))) :
    M ≤ 1 ∧ Rs ≤ (1 - u) / (1 - w) ∧ M ≤ 1 + P - (1 - (1 + 2 * ρ) * P) * Rs ∧ 0 ≤ 1 - (1 + 2 * ρ) * P := by
  have n01 : 0.1 ≤ n := by linarith only [n0]
  have np : 0 < n := by linarith only [n0]
  have q2 : 0.28 ≤ q := le_trans x0 qx
  have q0 : 0 < q := H.Q0
  have M0 := H.M0
  obtain ⟨M1, hmR⟩ := s15_rmean (p := p) (ρ := ρ) n01 n1 H q2 Pp p1 ρ0 ρ1 wr hM
  obtain ⟨_, hmP⟩ := s15_rmean (p := P) (ρ := ρ) n01 n1 H q2 le_rfl (Pp.trans p1) ρ0 ρ1 wr hM
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  obtain ⟨μq, Rμ⟩ := s15_RI H.u1 H.wu q0 I1
  have x00 : 0 < x := by linarith only [x0]
  have h2 : 0 ≤ 1 + 2 * ρ := by linarith only [ρ0]
  have c00 : 0 ≤ 1 - (1 + 2 * ρ) * p := by linarith only [c0]
  have c11 : 1 - (1 + 2 * ρ) * p ≤ 1 := by
    have := mul_nonneg h2 pp
    linarith only [this]
  have mu : M ^ n < Ns := by
    by_contra hc
    rw [not_lt] at hc
    refine s15_mean (e := e) (N := Ns) (μ := M ^ n) (x := x) (c := 1 - (1 + 2 * ρ) * p) (p := p) e0 e1 N0 hc
      x00.le x4 c00 c11 ?_ num
    have a : (M ^ n) ^ e ≤ M := by
      rw [← rpow_mul M0.le]
      refine (rpow_le_rpow_of_exponent_ge M0 M1 ne).trans ?_
      rw [rpow_one]
    have c : x / (M ^ n - x) ≤ (1 - u) / (1 - w) :=
      (div_le_div₀ q0.le qx μq (sub_le_sub_left qx _)).trans Rμ
    have m := mul_le_mul_of_nonneg_left c c00
    exact a.trans (hmR.trans (sub_le_sub_left m _))
  have xq : 0 < x / Rs := div_pos x00 Rs0
  have μx : 0 < M ^ n - x := by linarith only [μq, qx]
  have R : Rs ≤ (1 - u) / (1 - w) := by
    have e : x / (Ns - x) = Rs := by
      rw [hNs, add_sub_cancel_left]
      have := x00.ne'
      have := Rs0.ne'
      field_simp
    have t : x / (Ns - x) ≤ x / (M ^ n - x) :=
      div_le_div_of_nonneg_left x00.le μx (sub_le_sub_right mu.le _)
    rw [e] at t
    exact t.trans ((div_le_div₀ q0.le qx μq (sub_le_sub_left qx _)).trans Rμ)
  have cP : 0 ≤ 1 - (1 + 2 * ρ) * P := by
    have := mul_le_mul_of_nonneg_left Pp h2
    linarith only [this, c0]
  exact ⟨M1, R, hmP.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left R cP) _), cP⟩

/-- direct side: `M₁ⁿ` below the tangent -/
lemma s15_bdtan {n M mP m0 u0 l Nv : ℝ} (M0 : 0 < M) (M1 : M ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ln : l ≤ n)
    (Mm : M ≤ mP) (m00 : 0 < m0) (h : m0 ^ l ≤ u0) (hNv : Nv = u0 * (1 + l * (mP / m0 - 1))) : M ^ n ≤ Nv := by
  rw [hNv]
  exact (rpow_le_rpow_of_exponent_ge M0 M1 ln).trans
    ((rpow_le_rpow M0.le Mm l0).trans (s15_tanL m00 (M0.le.trans Mm) l0 l1 h))

/-- direct side: `z` and the bound for `(k+v)/(2-k-v)` -/
lemma s15_bdz {q u w N W Rs v V : ℝ} (q0 : 0 < q) (u1 : u < 1) (wu : w ≤ u) (w0 : 0 ≤ w) (W0 : 0 ≤ W)
    (W1 : W ≤ 1) (Ww : W ≤ w) (N2 : 2 * q ≤ N) (Np : 0 < N) (IN : q * (2 - u - w) ≤ N * (1 - u))
    (Rsq : Rs ≤ (1 - u) / (1 - w)) (Rs0 : 0 < Rs) (Rs1 : Rs ≤ 1) (v0 : 0 ≤ v) (vV : v ≤ V) (V1 : V ≤ 0.08) :
    u - w ≤ 1 - Rs ∧ (u - w + v) / (2 - (u - w + v)) ≤ s15_g ((1 - W) * (1 - 2 * q / N)) V ∧
      0 ≤ s15_g ((1 - W) * (1 - 2 * q / N)) V := by
  obtain ⟨kz, _⟩ := s15_kz (W := W) u1 wu W0 Ww q0 N2 IN
  have l1 : 0 < 1 - w := by linarith only [wu, u1]
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l1.ne'
  have m := mul_le_mul_of_nonneg_right Rsq l1.le
  rw [eR] at m
  have wR := mul_nonneg w0 (sub_nonneg.2 Rs1)
  have kq : u - w ≤ 1 - Rs := by linarith only [m, wR]
  have J0 : 0 ≤ 1 - 2 * q / N := by
    rw [sub_nonneg, div_le_one Np]
    exact N2
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (1 - W) * (1 - 2 * q / N) := ⟨_, rfl⟩
  rw [← hz] at kz ⊢
  have z0 : 0 ≤ z := hz ▸ mul_nonneg (by linarith only [W1]) J0
  have zle : z ≤ 1 := by
    have a : 0 ≤ 2 * q / N := div_nonneg (by linarith only [q0]) Np.le
    have := mul_le_of_le_one_left J0 (show 1 - W ≤ 1 by linarith only [W0])
    linarith only [hz, a, this]
  have half : (1 + z) / 2 ≤ 1 := by linarith only [zle]
  have V0 : 0 ≤ V := v0.trans vV
  have dV : 0 < 1 - (1 + z) / 2 * V := by
    have := mul_le_mul half V1 V0 zero_le_one
    linarith only [this]
  have d : 0 < 1 - (1 + z) / 2 * v := by
    have := mul_le_mul half (vV.trans V1) v0 zero_le_one
    linarith only [this]
  have kq1 : u - w < 1 := by linarith only [kq, Rs0]
  have za := s15_zadd kq1 z0 kz v0 d (by linarith only [kq1, vV, V1])
  refine ⟨kq, za.trans (s15_g_mono z0 v0 vV dV), ?_⟩
  unfold s15_g
  exact div_nonneg (add_nonneg z0 (mul_nonneg (by linarith only [z0]) V0)) dV.le

/-- direct side: the affine lower bound for `1 - q K_a - P K_b` -/
lemma s15_bdFD {n b P q u w v H Dd K β E V W N Q F0 D P0 : ℝ}
    (hH : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ H)
    (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13) (q0 : 0 ≤ q) (P00 : 0 ≤ P)
    (v0 : 0 ≤ v) (v1 : v ≤ 0.2) (k0 : 0 ≤ u - w) (kK : u - w + v ≤ K) (K2 : K < 2)
    (hD : Dd ≤ 0.524 + 1.048 * ((2 - K) * s15_c10 K)) (D0 : 0 ≤ Dd) (D2 : Dd ≤ 2)
    (hz : (u - w + v) / (2 - (u - w + v)) ≤ s15_g ((1 - W) * (1 - 2 * q / N)) V)
    (hβ : (n ≤ 0.125 ∧ β = 0.406) ∨ (0.125 ≤ n ∧ β = 0.422)) (Dn : 1 - Dd * n ≤ E) (qQ : q ≤ Q)
    (Q1 : Q ≤ 0.411) (H2 : 2 ≤ H) (E0 : 0 ≤ E) (E1 : E ≤ 1) (V0 : 0 ≤ V) (V1 : V ≤ 0.08) (W0 : 0 ≤ W)
    (W1 : W ≤ 1) (N0 : 0.9 ≤ N) (N2 : 2 * Q ≤ N) (g0 : 0 ≤ s15_g ((1 - W) * (1 - 2 * q / N)) V)
    (hF : Q * E * s15_g ((1 - W) * (1 - 2 * Q / N)) V ≤ 1 - β * P - Q * H - (F0 - D * (P - P0))) :
    F0 - D * (P - P0) ≤ 1 - q * Kj (1 - n) (u - w + v) - P * Kj b (v - (1 - n - b)) := by
  have th := s15_theta (n := n) (b := b) (P := P) (q := q) (u := u) (w := w) (v := v) (H := H) (D := Dd) (K := K)
    (β := β) (zv := s15_g ((1 - W) * (1 - 2 * q / N)) V) hH n0 n1 b0 bn b1 q0 P00 v0 v1 k0 kK K2 hD D0 D2 hz hβ
  have m1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl H) (mul_le_mul_of_nonneg_right Dn g0)) q0
  have qm := s15_qmono (q := q) (Q := Q) (H := H) (E := E) (V := V) (W := W) (N := N)
    q0 qQ Q1 H2 E0 E1 V0 V1 W0 W1 N0 N2
  linarith only [th, m1, qm, hF]

end Smol1
