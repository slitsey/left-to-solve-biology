import Pos.S07i
import Pos.Pass12

/-! UPPER-EDGE-93, section 2: small `P` after contact (PAPER.md 7420-7500). -/
namespace Smol1
open Real Set MeasureTheory

noncomputable section

/-- `K_a(0) <= 2.058` -/
lemma s07_K0 {n : ℝ} (n0 : 0.06 ≤ n) (n7 : n ≤ 0.07) : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ 2.058 := by
  have n1 : n ≤ 0.15 := by linarith
  have e := (ps_GK0 n0 n1).1
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have S := ps_Sl_ge (by linarith : 0 < n) (by linarith)
  have le : 1 - n + ps_T (1 - n) 0 ≤ 2 - n ^ 2 * (1 + (2 - n) * (1.6449 - 1.203 * n)) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left S (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ 2 - n))
    linarith
  have pos : 0 ≤ 2 - n ^ 2 * (1 + (2 - n) * (1.6449 - 1.203 * n)) := by
    have a : (2 - n) * (1.6449 - 1.203 * n) ≤ 2 * 1.6449 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have b : n ^ 2 ≤ 0.07 ^ 2 := pow_le_pow_left₀ (by linarith) n7 2
    have c := mul_le_mul b (show 1 + (2 - n) * (1.6449 - 1.203 * n) ≤ 5 by linarith)
      (add_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))) (by norm_num)
    linarith
  rw [div_eq_mul_one_div]
  refine (mul_le_mul le G (one_div_nonneg.2 G0.le) pos).trans ?_
  have h1 := mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n7)
  have c3 : 0.000216 ≤ n ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) n0 3)
  nlinarith only [h1, n0, n7, c3, mul_nonneg h1 (by linarith : 0 ≤ n), mul_nonneg h1 (sq_nonneg n),
    mul_nonneg (mul_nonneg h1 (by linarith : 0 ≤ n)) (sq_nonneg n)]

/-- `K_a(k)` with `K_a(0) <= 2.058` -/
lemma s07_Ka {n k E : ℝ} (n0 : 0.06 ≤ n) (n7 : n ≤ 0.07) (k0 : 0 ≤ k) (k1 : k < 2)
    (hE : E ≤ 0.42 + 1.04 * n + (2 - k) * ps_c k) :
    Kj (1 - n) k ≤ 2.058 + (1 - E * n) * (k / (2 - k)) := by
  have n1 : n ≤ 0.15 := by linarith
  have l0 : 0 < 1 - n := by linarith
  have l1 : 1 - n < 1 := by linarith
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have G1 : Gamma (1 + n) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have K0 := s07_K0 n0 n7
  have s0 := ps_Tsum l0 l1 (x := 0) (by norm_num)
  have sk := ps_Tsum l0 l1 (x := k) (by linarith)
  set z := k / (2 - k) with hz
  have z0 : 0 ≤ z := div_nonneg k0 (by linarith)
  have d := s0.sub sk
  have dterm : ∀ i : ℕ, hc (1 - n) (i + 1) / (i + 1 + 0 / 2) - hc (1 - n) (i + 1) / (i + 1 + k / 2)
      = z * ((2 - k) * (hc (1 - n) (i + 1) / (((i:ℝ) + 1) * (2 * ((i:ℝ) + 1) + k)))) := by
    intro i
    have i1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
    rw [hz]
    generalize (i:ℝ) + 1 = m at i1 ⊢
    have a : 2 * m + k ≠ 0 := by linarith
    have b : m + k / 2 ≠ 0 := by linarith
    have c : 2 - k ≠ 0 := by linarith
    have := i1.ne'
    rw [zero_div, add_zero]; field_simp; ring
  have three := d.sum_le_tsum (Finset.range 3) (fun i _ => by
    rw [dterm]
    have i0 := Nat.cast_nonneg (α := ℝ) i
    refine mul_nonneg z0 (mul_nonneg (by linarith) (div_nonneg (hc_nonneg l0 l1.le _) (mul_nonneg (by linarith) (by linarith))))
    )
  rw [s0.tsum_sub sk] at three
  simp only [dterm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at three
  change _ ≤ ps_T (1 - n) 0 - ps_T (1 - n) k at three
  have h2 : hc (1 - n) 2 = n * (1 + (1 - n) / 3) * ((1 - n) * (2 - n) / 2) := by
    rw [hc_eq, pf_succ, pf_succ, pf_zero]; push_cast; ring
  have h3 : hc (1 - n) 3 = n * (1 + (1 - n) / 4) * ((1 - n) * (2 - n) * (3 - n) / 6) := by
    rw [hc_eq, pf_succ, pf_succ, pf_succ, pf_zero]; push_cast; ring
  have b1 : 1.21 * n ≤ hc (1 - n) 1 := by
    rw [ps_hc1]
    have : 1.21 ≤ (1 - n) * (1 + (1 - n) / 2) := by
      have := mul_le_mul (show 0.85 ≤ 1 - n by linarith) (show 1.425 ≤ 1 + (1 - n) / 2 by linarith)
        (by norm_num) l0.le
      linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n)
    linarith
  have b2 : n ≤ hc (1 - n) 2 := by
    rw [h2]
    have p : 1.57 ≤ (1 - n) * (2 - n) := by
      have := mul_le_mul (show 0.85 ≤ 1 - n by linarith) (show 1.85 ≤ 2 - n by linarith) (by norm_num) l0.le
      linarith
    have : 1 ≤ (1 + (1 - n) / 3) * ((1 - n) * (2 - n) / 2) := by
      have := mul_le_mul (show 1.28 ≤ 1 + (1 - n) / 3 by linarith) (show 0.785 ≤ (1 - n) * (2 - n) / 2 by linarith)
        (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n)
    linarith
  have b3 : 0.87 * n ≤ hc (1 - n) 3 := by
    rw [h3]
    have p : 4.47 ≤ (1 - n) * (2 - n) * (3 - n) := by
      have a := mul_le_mul (show 0.85 ≤ 1 - n by linarith) (show 1.85 ≤ 2 - n by linarith) (by norm_num) l0.le
      have := mul_le_mul a (show 2.85 ≤ 3 - n by linarith) (by norm_num) (mul_nonneg l0.le (by linarith))
      linarith
    have : 0.87 ≤ (1 + (1 - n) / 4) * ((1 - n) * (2 - n) * (3 - n) / 6) := by
      have := mul_le_mul (show 1.21 ≤ 1 + (1 - n) / 4 by linarith)
        (show 0.745 ≤ (1 - n) * (2 - n) * (3 - n) / 6 by linarith) (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n)
    linarith
  have c3 : n * ps_c k ≤ hc (1 - n) 1 / (1 * (2 * 1 + k)) + hc (1 - n) 2 / ((1 + 1) * (2 * (1 + 1) + k))
      + hc (1 - n) 3 / ((2 + 1) * (2 * (2 + 1) + k)) := by
    have e : n * ps_c k = 1.21 * n / (1 * (2 * 1 + k)) + n / ((1 + 1) * (2 * (1 + 1) + k))
        + 0.87 * n / ((2 + 1) * (2 * (2 + 1) + k)) := by
      have a : 2 + k ≠ 0 := by linarith
      have b : 4 + k ≠ 0 := by linarith
      have c : 6 + k ≠ 0 := by linarith
      rw [ps_c, show 1 * (2 * 1 + k) = 2 + k by ring, show (1 + 1) * (2 * (1 + 1) + k) = 2 * (4 + k) by ring,
        show (2 + 1) * (2 * (2 + 1) + k) = 3 * (6 + k) by ring]
      ring
    rw [e]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right b1 (by linarith))
      (div_le_div_of_nonneg_right b2 (by linarith))) (div_le_div_of_nonneg_right b3 (by linarith))
  have main : ps_T (1 - n) k ≤ ps_T (1 - n) 0 - z * ((2 - k) * (n * ps_c k)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c3 (by linarith : (0:ℝ) ≤ 2 - k)) z0
    linarith
  have ez : (1 - n) / (1 - k / 2) = (1 - n) + (1 - n) * z := by
    have : 2 - k ≠ 0 := by linarith
    have : 1 - k / 2 ≠ 0 := by linarith
    rw [hz]; field_simp; ring
  have aG : (1 - n) / Gamma (1 + n) ≤ 1 - 0.42 * n - 1.04 * n ^ 2 := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left G l0.le).trans ?_
    nlinarith only [n0, n1, mul_nonneg (sq_nonneg n) (sub_nonneg.2 n1)]
  set C := (2 - k) * ps_c k with hC
  have C0 : 0 ≤ C := by
    refine mul_nonneg (by linarith) ?_
    unfold ps_c
    exact add_nonneg (add_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by norm_num) (by linarith)))
      (div_nonneg (by norm_num) (by linarith))
  have nC : n * C ≤ n * C / Gamma (1 + n) :=
    le_div_self (mul_nonneg (by linarith) C0) G0 G1
  have eK : Kj (1 - n) k = ((1 - n) / (1 - k / 2) + ps_T (1 - n) k) / Gamma (1 + n) := by
    rw [Kj, show 2 - (1 - n) = 1 + n by ring]; rfl
  have le : Kj (1 - n) k ≤ (1 - n + ps_T (1 - n) 0) / Gamma (1 + n)
      + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n)) := by
    rw [eK, ez]
    have e : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n))
        = (1 - n + ps_T (1 - n) 0 + z * (1 - n - n * C)) / Gamma (1 + n) := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ G0.le
    have : z * ((2 - k) * (n * ps_c k)) = z * (n * C) := by rw [hC]; ring
    linarith
  refine le.trans (add_le_add K0 ?_)
  rw [mul_comm (1 - E * n)]
  refine mul_le_mul_of_nonneg_left ?_ z0
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n)
  linarith

/-- `q (ratio)` rows (3): log convexity in `q` with loss `67 w^2/8` -/
lemma s07_phi {n C N f l r q : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (C0 : 1.048 ≤ C) (N0 : 0.96 ≤ N) (N1 : N ≤ 0.97)
    (f0 : 0.986 ≤ f) (f1 : f ≤ 0.992) (l0 : 0.37 ≤ l) (r1 : r ≤ 0.43) (lr : l < r) (wr : r - l ≤ 0.015)
    (Fr : 0 < f - 3.007 * r + 1.898 / N * r ^ 2) (ql : l ≤ q) (qr : q ≤ r) {M : ℝ} (fN : f ≤ 1.029 * N)
    (hl : 3 * log l + log (1 - l / C) / n + log (N - 2 * l) - log (N - l) - log (f - 3.007 * l + 1.898 / N * l ^ 2) ≤ M)
    (hr : 3 * log r + log (1 - r / C) / n + log (N - 2 * r) - log (N - r) - log (f - 3.007 * r + 1.898 / N * r ^ 2) ≤ M) :
    3 * log q + log (1 - q / C) / n + log (N - 2 * q) - log (N - q) - log (f - 3.007 * q + 1.898 / N * q ^ 2)
      ≤ M + 0.002 := by
  have N' : 0 < N := by linarith
  have n' : 0 < n := by linarith
  set be := 2.058 - 2 * f / N with hbe
  have be0 : 0 ≤ be := by
    have : 2 * f / N ≤ 2.058 := by rw [div_le_iff₀ N']; linarith
    rw [hbe]; linarith
  set H : ℝ → ℝ := fun x => f - 0.949 * x - be * (x * N / (N - 2 * x)) with hH
  have FH : ∀ x, x ∈ Icc l r → (f - 3.007 * x + 1.898 / N * x ^ 2) * (N - x) = H x * (N - 2 * x) * (1 - x / N) * N / N * 1
      ∧ (f - 3.007 * x + 1.898 / N * x ^ 2) = H x * ((N - 2 * x) / N) := by
    intro x hx
    have d : N - 2 * x ≠ 0 := by have := hx.2; exact (show 0 < N - 2 * x by linarith).ne'
    have e : (f - 3.007 * x + 1.898 / N * x ^ 2) = H x * ((N - 2 * x) / N) := by
      simp only [hH]
      have e1 : (f - 0.949 * x - be * (x * N / (N - 2 * x))) * ((N - 2 * x) / N)
          = (f - 0.949 * x) * ((N - 2 * x) / N) - be * x := by
        have := N'.ne'
        have d' : N - x * 2 ≠ 0 := by rwa [mul_comm]
        field_simp
      rw [e1, hbe]
      field_simp
      ring
    refine ⟨?_, e⟩
    rw [e]
    have := N'.ne'
    field_simp
  have Fpos : ∀ x, x ∈ Icc l r → 0 < f - 3.007 * x + 1.898 / N * x ^ 2 := by
    intro x hx
    refine lt_of_lt_of_le Fr ?_
    have e : f - 3.007 * x + 1.898 / N * x ^ 2 - (f - 3.007 * r + 1.898 / N * r ^ 2)
        = (r - x) * (3.007 - 1.898 / N * (r + x)) := by ring
    have c : 1.898 / N ≤ 1.978 := by rw [div_le_iff₀ N']; linarith
    have := mul_le_mul c (show r + x ≤ 0.86 by linarith [hx.2]) (by linarith [hx.1]) (by norm_num)
    have := mul_nonneg (show 0 ≤ r - x by linarith [hx.2])
      (show 0 ≤ 3.007 - 1.898 / N * (r + x) by linarith)
    linarith
  have Hpos : ∀ x, x ∈ Icc l r → 0 < H x := by
    intro x hx
    have d : 0 < (N - 2 * x) / N := div_pos (by linarith [hx.2]) N'
    have := Fpos x hx
    rw [(FH x hx).2] at this
    exact pos_of_mul_pos_left this d.le
  set ph : ℝ → ℝ := fun x => 3 * log x + log (1 - x / C) / n - log (1 - x / N) - log (H x) with hph
  have eph : ∀ x, x ∈ Icc l r → 3 * log x + log (1 - x / C) / n + log (N - 2 * x) - log (N - x)
      - log (f - 3.007 * x + 1.898 / N * x ^ 2) = ph x := by
    intro x hx
    have a : N - 2 * x ≠ 0 := (show 0 < N - 2 * x by linarith [hx.2]).ne'
    have b : N - x ≠ 0 := (show 0 < N - x by linarith [hx.2, hx.1]).ne'
    rw [(FH x hx).2, log_mul (Hpos x hx).ne' (div_ne_zero a N'.ne'), log_div a N'.ne']
    have e : 1 - x / N = (N - x) / N := by field_simp
    simp only [hph, e, log_div b N'.ne']
    ring
  set H1 : ℝ → ℝ := fun x => -0.949 - be * (N ^ 2 / (N - 2 * x) ^ 2) with hH1
  set ps : ℝ → ℝ := fun x => ph x + 33.5 * x ^ 2 with hps
  have d1 : ∀ x ∈ Icc l r, HasDerivAt ps (3 / x - 1 / (n * (C - x)) + 1 / (N - x) - H1 x / H x + 67 * x) x ∧
      HasDerivAt (fun x => 3 / x - 1 / (n * (C - x)) + 1 / (N - x) - H1 x / H x + 67 * x)
        (-3 / x ^ 2 - 1 / (n * (C - x) ^ 2) + 1 / (N - x) ^ 2
          + (H1 x ^ 2 + be * (4 * N ^ 2 / (N - 2 * x) ^ 3) * H x) / H x ^ 2 + 67) x := by
    intro x hx
    have x0 : 0 < x := by linarith [hx.1]
    have x4 : x ≤ 0.43 := hx.2.trans r1
    have a : 0 < N - 2 * x := by linarith [hx.2]
    have b : 0 < N - x := by linarith
    have c : 0 < C - x := by linarith
    have Hx := Hpos x hx
    have C' : 0 < C := by linarith
    have xC : 0 < 1 - x / C := by rw [sub_pos, div_lt_one C']; linarith
    have xN : 0 < 1 - x / N := by rw [sub_pos, div_lt_one N']; linarith
    have eC : 1 - x / C = (C - x) / C := by field_simp
    have eN : 1 - x / N = (N - x) / N := by field_simp
    have hd : HasDerivAt (fun x => N - 2 * x) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_sub N
    have dH : HasDerivAt H (H1 x) x := by
      have h1 : HasDerivAt (fun x => x * N) N x := by simpa using (hasDerivAt_id x).mul_const N
      have h2 := (h1.div hd a.ne').const_mul be
      have h3 : HasDerivAt (fun x => f - 0.949 * x) (-0.949) x := by
        simpa using ((hasDerivAt_id x).const_mul 0.949).const_sub f
      refine (h3.sub h2).congr_deriv ?_
      simp only [hH1]
      have := a.ne'
      field_simp
      ring
    have dH1 : HasDerivAt H1 (-(be * (4 * N ^ 2 / (N - 2 * x) ^ 3))) x := by
      have h2 := (hd.pow 2)
      have h3 := ((hasDerivAt_const x (N ^ 2)).div h2 (pow_ne_zero 2 a.ne')).const_mul be
      refine (h3.const_sub (-0.949)).congr_deriv ?_
      have := a.ne'
      simp only [Pi.pow_apply]
      field_simp
      ring
    constructor
    · have t1 := (hasDerivAt_log x0.ne').const_mul 3
      have t2 := ((((hasDerivAt_id x).div_const C).const_sub 1).log xC.ne').div_const n
      have t3 := (((hasDerivAt_id x).div_const N).const_sub 1).log xN.ne'
      have t4 := dH.log Hx.ne'
      have t5 := (hasDerivAt_pow 2 x).const_mul 33.5
      have := (((t1.add t2).sub t3).sub t4).add t5
      refine this.congr_deriv ?_
      have := x0.ne'; have := n'.ne'; have := b.ne'; have := c.ne'; have := C'.ne'; have := N'.ne'; have := Hx.ne'
      simp only [id, eC, eN]
      field_simp
      ring
    · have t1 := (hasDerivAt_const x (3:ℝ)).div (hasDerivAt_id x) x0.ne'
      have t2 := (hasDerivAt_const x (1:ℝ)).div (((hasDerivAt_id x).const_sub C).const_mul n)
        (mul_pos n' c).ne'
      have t3 := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_sub N) b.ne'
      have t4 := dH1.div dH Hx.ne'
      have t5 := (hasDerivAt_id x).const_mul 67
      have := (((t1.sub t2).add t3).sub t4).add t5
      refine this.congr_deriv ?_
      have := x0.ne'; have := n'.ne'; have := b.ne'; have := c.ne'; have := Hx.ne'; have := a.ne'
      simp only [id]
      generalize H x = h0 at *
      generalize H1 x = h1 at *
      field_simp
      ring
  have conv : ConvexOn ℝ (Icc l r) ps := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (d1 x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (d1 x (interior_subset hx)).1.hasDerivWithinAt)
      (fun x hx => (d1 x (interior_subset hx)).2.hasDerivWithinAt) fun x hx0 => ?_
    have hx := interior_subset hx0
    have x0 : 0.37 ≤ x := l0.trans hx.1
    have x4 : x ≤ 0.43 := hx.2.trans r1
    have a : 0 < N - 2 * x := by linarith [hx.2]
    have b : 0 < N - x := by linarith
    have c : 0.618 ≤ C - x := by linarith
    have Hx := Hpos x hx
    have e1 : 3 / x ^ 2 ≤ 21.92 := by
      rw [div_le_iff₀ (pow_pos (by linarith) 2)]
      have := pow_le_pow_left₀ (by norm_num) x0 2
      linarith
    have e2 : 1 / (n * (C - x) ^ 2) ≤ 43.7 := by
      have s := pow_le_pow_left₀ (by norm_num) c 2
      have := mul_le_mul n0 s (by norm_num) n'.le
      rw [div_le_iff₀ (mul_pos n' (pow_pos (by linarith) 2))]
      linarith
    have e3 : 0 ≤ 1 / (N - x) ^ 2 := by positivity
    have e4 : 0 ≤ (H1 x ^ 2 + be * (4 * N ^ 2 / (N - 2 * x) ^ 3) * H x) / H x ^ 2 := by
      refine div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg be0 ?_) Hx.le)) (sq_nonneg _)
      exact div_nonneg (by positivity) (pow_nonneg a.le _)
    have : -3 / x ^ 2 = -(3 / x ^ 2) := by ring
    linarith
  have qm : q ∈ Icc l r := ⟨ql, qr⟩
  have lm : l ∈ Icc l r := ⟨le_rfl, lr.le⟩
  have rm : r ∈ Icc l r := ⟨lr.le, le_rfl⟩
  rw [eph l lm] at hl
  rw [eph r rm] at hr
  rw [eph q qm]
  have w : 0 < r - l := by linarith
  set t := (q - l) / (r - l) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) w.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one w]; linarith
  have qe : q = l + t * (r - l) := by rw [ht, div_mul_cancel₀ _ w.ne']; ring
  have J := conv.2 lm rm (show 0 ≤ 1 - t by linarith) t0 (by ring)
  have e : (1 - t) • l + t • r = q := by simp only [smul_eq_mul]; rw [qe]; ring
  rw [e] at J
  simp only [smul_eq_mul, hps] at J
  have id1 : (1 - t) * (33.5 * l ^ 2) + t * (33.5 * r ^ 2) - 33.5 * q ^ 2 = 33.5 * (r - l) ^ 2 * (t * (1 - t)) := by
    rw [qe]; ring
  have tt : t * (1 - t) ≤ 1 / 4 := by have := sq_nonneg (t - 1 / 2); linarith
  have w2 : (r - l) ^ 2 ≤ 0.015 ^ 2 := pow_le_pow_left₀ w.le wr 2
  have loss : 33.5 * (r - l) ^ 2 * (t * (1 - t)) ≤ 0.002 := by
    have := mul_le_mul (show 33.5 * (r - l) ^ 2 ≤ 0.0076 by linarith) tt (mul_nonneg t0 (by linarith)) (by norm_num)
    linarith
  have a1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - t by linarith)
  have a2 := mul_le_mul_of_nonneg_left hr t0
  linarith

end
end Smol1
