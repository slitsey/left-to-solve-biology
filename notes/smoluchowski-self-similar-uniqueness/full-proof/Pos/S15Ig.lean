import Pos.S15If
/-! S15 profile estimates, part g: the rows of NEXT-ENTRY, NEXT-FALL, ASCENT-LOWER-FALL §1
and the two comparisons from `P = .72 n`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### numerics -/
lemma si_lg2 {x y : ℝ} (k : ℕ) (e : x = 2 ^ k * y) (hy : 0 < y) : log x = k * log 2 + log y := by
  rw [e, log_mul (pow_ne_zero _ two_ne_zero) hy.ne', log_pow]

lemma si_root {x l r : ℝ} {p q : ℕ} (x0 : 0 ≤ x) (l0 : 0 ≤ l) (q0 : q ≠ 0) (h : x ^ q ≤ l ^ p)
    (e : r = (p:ℝ) / q) : x ≤ l ^ r := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast q0
  have h1 : (x ^ q) ^ ((q:ℝ)⁻¹) ≤ (l ^ p) ^ ((q:ℝ)⁻¹) :=
    rpow_le_rpow (pow_nonneg x0 _) h (by positivity)
  rw [pow_rpow_inv_natCast x0 q0, ← rpow_natCast l p, ← rpow_mul l0] at h1
  rw [e, div_eq_mul_inv]; exact h1

/-- `f - 1 - log f` decreases on `(0,1]` -/
lemma si_fdec {f g : ℝ} (f0 : 0 < f) (fg : f ≤ g) (g1 : g ≤ 1) : g - 1 - log g ≤ f - 1 - log f := by
  have g0 : 0 < g := f0.trans_le fg
  have h := log_le_sub_one_of_pos (div_pos g0 f0)
  rw [log_div g0.ne' f0.ne'] at h
  have h2 : g / f - 1 ≤ (g - f) / (f * 1) := by rw [mul_one, sub_div, div_self f0.ne']
  have h3 : g - f ≤ log g - log f := by
    have := log_le_sub_one_of_pos (div_pos f0 g0)
    rw [log_div f0.ne' g0.ne'] at this
    have e : g - f ≤ 1 - f / g := by
      rw [one_sub_div g0.ne', le_div_iff₀ g0]
      exact mul_le_of_le_one_right (by linarith) g1
    linarith
  linarith

/-- the threshold: `f < g` on a row -/
lemma si_thr {b B f g D G : ℝ} (b0 : 0 < b) (bB : b ≤ B) (f1 : f ≤ 1) (g0 : 0 < g) (g1 : g ≤ 1)
    (h : D < b * (f - 1 - log f)) (f0 : 0 < f) (hD : G ≤ D) (num : B * (g - 1 - log g) ≤ G) : f < g := by
  by_contra c
  push Not at c
  have h1 := si_fdec g0 c f1
  have h2 : 0 ≤ g - 1 - log g := by have := log_le_sub_one_of_pos g0; linarith
  have h3 := mul_le_mul_of_nonneg_left h1 b0.le
  have h4 := mul_le_mul_of_nonneg_right bB h2
  linarith

/-- the gap `M - v - n log (M/v)` is smallest at the smallest peak and the largest `n` -/
lemma si_gapM {n N M M0 v : ℝ} (n0 : 0 ≤ n) (nN : n ≤ N) (NM : N ≤ M0) (v0 : 0 < v) (vM : v ≤ M0) (MM : M0 ≤ M) :
    M0 - v - N * log (M0 / v) ≤ M - v - n * log (M / v) := by
  have M00 : 0 < M0 := v0.trans_le vM
  have M0' : 0 < M := M00.trans_le MM
  have e : log (M / v) = log (M0 / v) + log (M / M0) := by
    rw [log_div M0'.ne' v0.ne', log_div M00.ne' v0.ne', log_div M0'.ne' M00.ne']; ring
  have l0 : 0 ≤ log (M0 / v) := log_nonneg ((one_le_div v0).2 vM)
  have h1 := mul_le_mul_of_nonneg_right nN l0
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos M0' M00)) n0
  have h3 : n * (M / M0 - 1) ≤ M - M0 := by
    have e2 : n * (M / M0 - 1) = n / M0 * (M - M0) := by field_simp
    rw [e2]
    exact mul_le_of_le_one_left (by linarith) ((div_le_one M00).2 (nN.trans NM))
  rw [e, mul_add]; linarith

/-- `z ≤ (Z - n)/(P b)` -/
lemma si_z0 {lam b P N B l n : ℝ} (b0 : 0 < b) (bB : b ≤ B) (l0 : 0 < l) (lP : l ≤ P) (Nl : N ≤ l) (n0 : 0 ≤ n)
    (nN : n ≤ N) : (lam + (1 - N / l) / B) * (P * b) ≤ (1 + lam * b) * P - n := by
  have B0 : 0 < B := b0.trans_le bB
  have P0 : 0 < P := l0.trans_le lP
  have c0 : 0 ≤ 1 - N / l := sub_nonneg.2 ((div_le_one l0).2 Nl)
  have h1 : (1 - N / l) / B * b ≤ 1 - N / l := by
    rw [div_mul_eq_mul_div, div_le_iff₀ B0]
    exact mul_le_mul_of_nonneg_left bB c0
  have h2 := mul_le_mul_of_nonneg_right h1 P0.le
  have h3 : N ≤ N / l * P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l0]
    exact mul_le_mul_of_nonneg_left lP (n0.trans nN)
  nlinarith only [h2, h3, nN]

/-- the quadratic of NEXT-ENTRY in the form used by `si_sign_quad` -/
lemma si_quadE {i e z U D L f : ℝ} (e0 : 0 ≤ e) (z0 : 0 ≤ z * (U - D - 1 / L)) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (h : (i - z * D) - e - z * (U - D - 1 / L) ≤ 0 ∨
      ((i - z * D) - e - z * (U - D - 1 / L)) ^ 2 ≤ 4 * e * (z * (U - D - 1 / L))) :
    (1 - f) * (i * f - e) ≤ z * f * (U - D * f - 1 / L) := by
  have := si_quad e0 z0 f0 f1 h
  nlinarith only [this]

/-! ### one time on one row -/
/-- `q ≤ b (j + s f)` and `y ≤ 1/(U - D f)` -/
lemma si_row {a b U D L j s v lr B n0 α β : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (t : ℝ) (bB : b ≤ B) (hn : n0 ≤ 1 - a) (n01 : n0 ≤ 1)
    (tan : Qp a b (dens φ) t * (1 - β * Pp a b (dens φ) t) - α * b * Pp a b (dens φ) t
      ≤ Qp a b (dens φ) t * (1 - sl b (dens φ) t))
    (Pv : Pp a b (dens φ) t ≤ v) (hX : lr ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b)))
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / L) (L0 : 0 < L) (β0 : 0 ≤ β) (α0 : 0 ≤ α)
    (βv : β * v < 1) (hj : α * v ≤ j * (1 - β * v)) (hs' : 1 ≤ s * (L * (1 - β * v)))
    (hU : U ≤ lr - (1 - n0) * (B * j)) (hD : (1 - n0) * (B * s) ≤ D) (UD : 0 < U - D) (j0 : 0 ≤ j) (s0 : 0 ≤ s)
    (D0 : 0 ≤ D) :
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
    0 < L * F / b ∧ L * F / b < 1 ∧ L * F = b * (L * F / b) ∧
    Qp a b (dens φ) t ≤ b * (j + s * (L * F / b)) ∧
    (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t * (U - D * (L * F / b)) ≤ 1 := by
  intro F
  have H := adm hb hab hs p t
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  set f := L * F / b with hf
  have f0 : 0 < f := div_pos (mul_pos L0 F0) hb
  have f1 : f < 1 := by
    rw [hf, div_lt_one hb]
    have := (lt_div_iff₀ L0).1 hF
    linarith
  have eF : L * F = b * f := by rw [hf]; field_simp
  have qb : Qp a b (dens φ) t ≤ b * (j + s * f) :=
    si_qb hb.le q0.le f0.le Pv β0 α0 tan eF L0 βv hj hs'
  refine ⟨f0, f1, eF, qb, ?_⟩
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  set r := (1 - a) / (1 - b) with hr
  have rn : 1 - a ≤ r := by
    rw [hr, le_div_iff₀ (by linarith)]
    have := mul_le_of_le_one_right (show 0 ≤ 1 - a by linarith) (show 1 - b ≤ 1 by linarith)
    linarith
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  have jf : 0 ≤ j + s * f := add_nonneg j0 (mul_nonneg s0 f0.le)
  have h1 : (1 - r) * Qp a b (dens φ) t ≤ (1 - n0) * (B * (j + s * f)) :=
    mul_le_mul (by linarith) (qb.trans (mul_le_mul_of_nonneg_right bB jf)) q0.le (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hD f0.le
  have Y : U - D * f ≤ Pp a b (dens φ) t ^ r - (1 - r) * Qp a b (dens φ) t := by nlinarith only [h1, h2, hU, hX]
  have Y0 : 0 < U - D * f := by
    have := mul_le_mul_of_nonneg_left f1.le D0
    linarith
  exact si_y hb hab hs p t Y0 Y

/-- `J = P M_b (1 + y q)` and `g = y F` -/
lemma si_gJ {g w q P Mb : ℝ} (q0 : 0 < q) (w1 : w < 1) :
    g = g / (1 - w) / q * (q * (1 - w)) ∧ P * Mb * (1 + g / (1 - w)) = P * Mb * (1 + g / (1 - w) / q * q) := by
  have : 1 - w ≠ 0 := by linarith
  have := q0.ne'
  exact ⟨by field_simp, by rw [div_mul_cancel₀ _ q0.ne']⟩

lemma si_c_ge {v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 x : ℝ} (h : ∀ c ∈ [c1, c2, c3, c4, c5, c6], 1 ≤ c ∧ c ≤ 2) :
    1 ≤ si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 x ∧ |si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 x| ≤ 2 := by
  have k : ∀ c ∈ [c1, c2, c3, c4, c5, c6], 1 ≤ c ∧ |c| ≤ 2 := fun c hc =>
    ⟨(h c hc).1, abs_le.2 ⟨by linarith [(h c hc).1], (h c hc).2⟩⟩
  unfold si_c
  split_ifs <;> exact k _ (by simp)

/-- the derivative of `S` on the six intervals -/
lemma si_dS {n p0 M v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 : ℝ} (p00 : 0 < p0)
    (h : ∀ c ∈ [c1, c2, c3, c4, c5, c6], 1 ≤ c ∧ c ≤ 2) (l1 : p0 ≤ v1) (l2 : v1 ≤ v2) (l3 : v2 ≤ v3) (l4 : v3 ≤ v4)
    (l5 : v4 ≤ v5) :
    ∀ x ∈ Ioc p0 M, HasDerivWithinAt (si_S n p0 (si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6))
      ((max n (si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 x * x) - n) / x) (Iic x) x := by
  intro x hx
  have mc := si_c_meas v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6
  have hC : ∀ z, |si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 z| ≤ 2 := fun z => (si_c_ge h).2
  have key : ∀ l k : ℝ, p0 ≤ l → l < x → (∀ z ∈ Ioc l x, si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 z = k) →
      HasDerivWithinAt (si_S n p0 (si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6))
        ((max n (si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 x * x) - n) / x) (Iic x) x := by
    intro l k pl lx hk
    rw [hk x ⟨lx, le_rfl⟩]
    exact si_S_deriv mc hC p00 pl lx hk
  rcases le_or_gt x v1 with a1 | a1
  · refine key p0 c1 le_rfl hx.1 fun z hz => ?_
    simp only [si_c, if_pos (hz.2.trans a1)]
  rcases le_or_gt x v2 with a2 | a2
  · refine key v1 c2 l1 a1 fun z hz => ?_
    simp only [si_c, if_neg (not_le.2 hz.1), if_pos (hz.2.trans a2)]
  rcases le_or_gt x v3 with a3 | a3
  · refine key v2 c3 (l1.trans l2) a2 fun z hz => ?_
    have h1 : ¬ z ≤ v1 := by have := hz.1; exact not_le.2 (by linarith)
    simp only [si_c, if_neg h1, if_neg (not_le.2 hz.1), if_pos (hz.2.trans a3)]
  rcases le_or_gt x v4 with a4 | a4
  · refine key v3 c4 (by linarith) a3 fun z hz => ?_
    have h1 : ¬ z ≤ v1 := by have := hz.1; exact not_le.2 (by linarith)
    have h2 : ¬ z ≤ v2 := by have := hz.1; exact not_le.2 (by linarith)
    simp only [si_c, if_neg h1, if_neg h2, if_neg (not_le.2 hz.1), if_pos (hz.2.trans a4)]
  rcases le_or_gt x v5 with a5 | a5
  · refine key v4 c5 (by linarith) a4 fun z hz => ?_
    have h1 : ¬ z ≤ v1 := by have := hz.1; exact not_le.2 (by linarith)
    have h2 : ¬ z ≤ v2 := by have := hz.1; exact not_le.2 (by linarith)
    have h3 : ¬ z ≤ v3 := by have := hz.1; exact not_le.2 (by linarith)
    simp only [si_c, if_neg h1, if_neg h2, if_neg h3, if_neg (not_le.2 hz.1), if_pos (hz.2.trans a5)]
  · refine key v5 c6 (by linarith) a5 fun z hz => ?_
    have h1 : ¬ z ≤ v1 := by have := hz.1; exact not_le.2 (by linarith)
    have h2 : ¬ z ≤ v2 := by have := hz.1; exact not_le.2 (by linarith)
    have h3 : ¬ z ≤ v3 := by have := hz.1; exact not_le.2 (by linarith)
    have h4 : ¬ z ≤ v4 := by have := hz.1; exact not_le.2 (by linarith)
    simp only [si_c, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg (not_le.2 hz.1)]

/-- one time on a row with a direct sign (`q` and `y` from the tangent at `.012`) -/
lemma si_direct {b q g w P Mb F L f n B ν lam qc yc : ℝ} (b0 : 0 < b) (bB : b ≤ B) (q0 : 0 < q)
    (w1 : w < 1) (hF : F = q * (1 - w)) (f1 : f ≤ 1) (eF : L * F = b * f) (F0 : 0 < F) (Mb0 : 0 ≤ Mb)
    (hq : q ≤ qc * b) (hy : g / (1 - w) / q ≤ yc) (y0 : 0 ≤ g / (1 - w) / q) (yL : yc ≤ L) (hMb : Mb ≤ 1 + ν * b)
    (ν0 : 0 ≤ ν) (qc0 : 0 ≤ qc) (num : ν + yc * qc + ν * (yc * qc) * B ≤ lam)
    (P0 : 0 < P) :
    (max n ((1 + lam * b) * P) - n) * (g - L * F) + (b - L * F) * (P * Mb * (1 + g / (1 - w)) - max n ((1 + lam * b) * P))
      ≤ 0 := by
  obtain ⟨gy, Je⟩ := si_gJ (g := g) (P := P) (Mb := Mb) q0 w1
  rw [← hF] at gy
  refine si_sign_direct (y := g / (1 - w) / q) F0 gy (hy.trans yL) eF b0 f1 (le_max_left _ _)
    (le_trans ?_ (le_max_right _ _))
  rw [Je]
  have yc0 : 0 ≤ yc := y0.trans hy
  have h1 : g / (1 - w) / q * q ≤ yc * (qc * b) := mul_le_mul hy hq q0.le yc0
  have h2 : Mb * (1 + g / (1 - w) / q * q) ≤ (1 + ν * b) * (1 + yc * (qc * b)) :=
    mul_le_mul hMb (by linarith) (add_nonneg zero_le_one (mul_nonneg y0 q0.le))
      (add_nonneg zero_le_one (mul_nonneg ν0 b0.le))
  have h3 : (1 + ν * b) * (1 + yc * (qc * b)) ≤ 1 + lam * b := by
    have e1 := mul_le_mul_of_nonneg_left bB (mul_nonneg ν0 (mul_nonneg yc0 qc0))
    have e2 := mul_le_mul_of_nonneg_right ((show ν + yc * qc + ν * (yc * qc) * b ≤ lam by linarith)) b0.le
    nlinarith only [e2]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) P0.le
  linarith

lemma si_pow {m c r : ℝ} {p q : ℕ} (m0 : 0 ≤ m) (c0 : 0 ≤ c) (q0 : q ≠ 0) (h : m ^ p ≤ c ^ q)
    (e : r = (p:ℝ) / q) : m ^ r ≤ c := by
  have h1 : (m ^ p) ^ ((q:ℝ)⁻¹) ≤ (c ^ q) ^ ((q:ℝ)⁻¹) :=
    rpow_le_rpow (pow_nonneg m0 _) h (by positivity)
  rw [pow_rpow_inv_natCast c0 q0, ← rpow_natCast m p, ← rpow_mul m0] at h1
  rw [e, div_eq_mul_inv]; exact h1

/-- `P^r - (1-r) q` decreases in `r` while `q ≤ P^{r1} (-log P)` -/
lemma si_den2 {P r r1 q : ℝ} (P0 : 0 < P) (rr : r ≤ r1) (h : q ≤ P ^ r1 * -log P) :
    P ^ r1 - (1 - r1) * q ≤ P ^ r - (1 - r) * q := by
  have e : P ^ r = P ^ r1 * exp ((r1 - r) * -log P) := by
    rw [rpow_def_of_pos P0, rpow_def_of_pos P0, ← exp_add]; ring_nf
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp ((r1 - r) * -log P)) (rpow_pos_of_pos P0 r1).le
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ r1 - r by linarith)
  rw [e]
  nlinarith only [h1, h2]

/-- the lower bound for `P^{n/(1-b)}` on a row -/
lemma si_Xr {P l lr r r1 : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (lP : l ≤ P) (r0 : 0 ≤ r) (rr : r ≤ r1) (h : lr ≤ l ^ r1) :
    lr ≤ P ^ r :=
  h.trans ((rpow_le_rpow_of_exponent_ge l0 l1 rr).trans (rpow_le_rpow l0.le lP r0))

/-- the first row starts at `P = .72 n`: `(.72 n)^n` decreases -/
lemma si_Xr1 {P n N r r1 k lr : ℝ} (n0 : 0 < n) (nN : n ≤ N) (N1 : 0.72 * N ≤ 1 / 8) (P0 : 0.72 * n ≤ P)
    (r0 : 0 ≤ r) (rr : r ≤ n * k) (k0 : 0 ≤ k) (e : r1 = N * k) (h : lr ≤ (0.72 * N) ^ r1) : lr ≤ P ^ r := by
  have m0 : 0 < 0.72 * n := by linarith
  have N0 : 0 < N := n0.trans_le nN
  have M0 : 0 < 0.72 * N := by linarith
  have m1 : 0.72 * n ≤ 1 := by linarith
  refine h.trans (le_trans ?_ (si_Xr m0 m1 P0 r0 rr le_rfl))
  rw [rpow_def_of_pos M0, rpow_def_of_pos m0, e]
  refine exp_le_exp.2 ?_
  have l1 : log (0.72 * N) ≤ -1 := by
    have h1 : log (0.72 * N) ≤ log (1 / 8) := log_le_log M0 N1
    rw [one_div, log_inv, show (8:ℝ) = 2 ^ 3 by norm_num, log_pow] at h1
    have := log_two_gt_d9
    push_cast at h1; linarith
  have e2 : log (0.72 * N) = log (0.72 * n) + log (N / n) := by
    rw [← log_mul m0.ne' (div_pos N0 n0).ne']; congr 1; field_simp
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos N0 n0)) n0.le
  have e3 : n * (N / n - 1) = N - n := by field_simp
  have h3 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ N - n by linarith)
  have key : N * log (0.72 * N) ≤ n * log (0.72 * n) := by
    have e4 : n * log (0.72 * n) = n * log (0.72 * N) - n * log (N / n) := by rw [e2]; ring
    nlinarith only [e4, h2, h3, e3]
  have := mul_le_mul_of_nonneg_right key k0
  linarith

/-- `4^b (M - k b) ≤ M - m b`, the tangent at zero -/
lemma si_4 {b M k m : ℝ} (b0 : 0 ≤ b) (M0 : 0 ≤ M) (Mb : 0 ≤ M - k * b) (h : 1.3862944 * M - k ≤ -m) (m0 : 0 ≤ m) :
    (4:ℝ) ^ b * (M - k * b) ≤ M - m * b := by
  have e4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have c1 : log 4 ≤ 1.3862944 := by rw [e4]; have := log_two_lt_d9; linarith
  have c0 : 0 ≤ log 4 := log_nonneg (by norm_num)
  set c := log 4 with hc
  have cM : c * M ≤ 1.3862944 * M := mul_le_mul_of_nonneg_right c1 M0
  have k1 : c * M - k ≤ 0 := by linarith
  have h1 : M - k * b ≤ (M + (c * M - k) * b) * (1 - c * b) := by
    have e : (M + (c * M - k) * b) * (1 - c * b) = M - k * b + -(c * (c * M - k)) * b ^ 2 := by ring
    have : 0 ≤ -(c * (c * M - k)) * b ^ 2 :=
      mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos c0 k1)) (sq_nonneg b)
    linarith
  have pos : 0 ≤ M + (c * M - k) * b := by
    have := mul_nonneg (mul_nonneg c0 M0) b0
    nlinarith only [this, Mb]
  have h2 : M - k * b ≤ (M + (c * M - k) * b) * exp (-(c * b)) :=
    h1.trans (mul_le_mul_of_nonneg_left (by have := add_one_le_exp (-(c * b)); linarith) pos)
  have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (c * b)).le
  have e5 : exp (c * b) * ((M + (c * M - k) * b) * exp (-(c * b))) = M + (c * M - k) * b := by
    rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [rpow_def_of_pos (by norm_num), ← hc]
  rw [e5] at h3
  refine h3.trans ?_
  have := mul_le_mul_of_nonneg_right (show c * M - k ≤ -m by linarith) b0
  linarith

/-- `M_b ≤ 4^b` -/
lemma si_Mb4 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Mt (dens φ) b t ≤ 4 ^ b := by
  have H := adm hb hab hs p t
  exact (si_Mbpow hb hab hs p t).trans (rpow_le_rpow H.M0.le H.M4 hb.le)

/-- `y ≤ c` from `1/c ≤ P^r - (1-r) q` -/
lemma si_yc {a b c n0 lr Q : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (c0 : 0 < c) (hn : n0 ≤ 1 - a) (n01 : n0 ≤ 1) (hq : Qp a b (dens φ) t ≤ Q)
    (hX : lr ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b))) (num : 1 / c ≤ lr - (1 - n0) * Q) :
    (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t ≤ c := by
  have H := adm hb hab hs p t
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have rn : 1 - a ≤ (1 - a) / (1 - b) := by
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_of_le_one_right (show 0 ≤ 1 - a by linarith) (show 1 - b ≤ 1 by linarith)
    linarith
  have r1 : (1 - a) / (1 - b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : (1 - (1 - a) / (1 - b)) * Qp a b (dens φ) t ≤ (1 - n0) * Q :=
    mul_le_mul (by linarith) hq H.Q0.le (by linarith)
  have h := si_y hb hab hs p t (U := 1 / c) (by positivity) (by linarith)
  rw [mul_one_div, div_le_one c0] at h
  exact h

end
end Smol1
