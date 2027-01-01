import Pos.S05b1
/-! S05, UPPER-TILT: §3 removing b and the tilted estimate. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## §3 removing `b` -/
def s05_E (n b qb x : ℝ) : ℝ := Mx n x * (1 + 0.54 * x) + 0.067 * x - n * log (Mx n x) + n * log 1.17
  - n * log (1 + 1.21 * x) + x + x * log (1.36 / x) + x * log qb + 0.081 * x

lemma s05_dMx {n x : ℝ} (x0 : 0 < x) : HasDerivAt (Mx n) (-0.63 - log (0.106 / x)) x := by
  have h := ((hasDerivAt_const x (0.106:ℝ)).div (hasDerivAt_id x) x0.ne').log (by positivity : (0.106:ℝ) / id x ≠ 0)
  have h2 := (((hasDerivAt_const x (0.606:ℝ)).sub ((hasDerivAt_id x).const_mul 1.63)).sub
    ((hasDerivAt_id x).mul h)).sub_const (0.52 * (0.05 - n))
  refine h2.congr_deriv ?_
  simp only [id, Pi.div_apply]
  field_simp
  ring

/-- the one-variable function of `n` increases -/
lemma s05_Rn {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    -1.11 + 0.54 * Mx n n + 0.067 + log 1.17 - log (1 + 1.21 * n) - log (Mx n n) + 1.081 ≤ log (40 * 0.106 / 1.36) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun x => -1.11 + 0.54 * (0.58 - 1.11 * x - x * log (0.106 / x)) + 0.067 + log 1.17
      - log (1 + 1.21 * x) - log (0.58 - 1.11 * x - x * log (0.106 / x)) + 1.081 := ⟨_, rfl⟩
  have eM : ∀ x, Mx x x = 0.58 - 1.11 * x - x * log (0.106 / x) := fun x => by unfold Mx; ring
  have facts : ∀ x ∈ Icc n 0.05, 0 < x ∧ 0.48 < Mx x x ∧ Mx x x ≤ 0.58 - 1.86 * x ∧ 0.7514 ≤ log (0.106 / x)
      ∧ 1.86 - 20 * x ≤ 0.11 + log (0.106 / x) := by
    intro x hx
    have x0 : 0 < x := n0.trans_le hx.1
    have l : log (0.106 / 0.05) ≤ log (0.106 / x) :=
      log_le_log (by norm_num) (div_le_div_of_nonneg_left (by norm_num) x0 hx.2)
    have l2 := s05_l212.1
    have M := (s05_M (n := x) (b := x) x0 hx.2 x0 le_rfl).1
    refine ⟨x0, M, ?_, by linarith, ?_⟩
    · rw [eM]
      have := mul_le_mul_of_nonneg_left (l2.trans l) x0.le
      linarith
    · have t : 1 - x / 0.05 ≤ log (0.05 / x) := by
        have h := one_sub_inv_le_log_of_pos (show 0 < 0.05 / x by positivity)
        rwa [inv_div] at h
      have e : log (0.106 / x) = log (0.106 / 0.05) + log (0.05 / x) := by
        rw [← log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have : x / 0.05 = 20 * x := by ring
      linarith
  have d : ∀ x ∈ Icc n 0.05, HasDerivAt R
      (0.54 * (-0.11 - log (0.106 / x)) - 1.21 / (1 + 1.21 * x)
        - (-0.11 - log (0.106 / x)) / (0.58 - 1.11 * x - x * log (0.106 / x))) x := by
    intro x hx
    obtain ⟨x0, M, _, _, _⟩ := facts x hx
    rw [eM] at M
    have h := ((hasDerivAt_const x (0.106:ℝ)).div (hasDerivAt_id x) x0.ne').log (by positivity : (0.106:ℝ) / id x ≠ 0)
    have dm := ((hasDerivAt_const x (0.58:ℝ)).sub ((hasDerivAt_id x).const_mul 1.11)).sub ((hasDerivAt_id x).mul h)
    have dm' : HasDerivAt (fun x => 0.58 - 1.11 * x - x * log (0.106 / x)) (-0.11 - log (0.106 / x)) x := by
      refine dm.congr_deriv ?_
      simp only [id, Pi.div_apply]
      field_simp
      ring
    have l1 := (((hasDerivAt_id x).const_mul 1.21).const_add 1).log (show 1 + 1.21 * id x ≠ 0 by simp only [id]; positivity)
    have l2 := dm'.log (show 0.58 - 1.11 * x - x * log (0.106 / x) ≠ 0 by linarith)
    rw [hR]
    have := ((((((dm'.const_mul 0.54).const_add (-1.11)).add_const 0.067).add_const (log 1.17)).sub l1).sub l2).add_const 1.081
    refine this.congr_deriv ?_
    simp only [id, mul_one]
  have mono : MonotoneOn R (Icc n 0.05) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    obtain ⟨x0, M, Mu, l, lt⟩ := facts x hx'
    have x5 := hx'.2
    rw [eM] at M Mu
    obtain ⟨m, hm⟩ : ∃ z, z = 0.58 - 1.11 * x - x * log (0.106 / x) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ z, z = 0.11 + log (0.106 / x) := ⟨_, rfl⟩
    rw [← hm] at M Mu ⊢
    have m0 : 0 < m := by linarith
    have e : 0.54 * (-0.11 - log (0.106 / x)) - 1.21 / (1 + 1.21 * x) - (-0.11 - log (0.106 / x)) / m
        = (1 - 0.54 * m) * D / m - 1.21 / (1 + 1.21 * x) := by
      rw [hD]; field_simp; ring
    rw [e, sub_nonneg]
    have h1 : 1.21 / (1 + 1.21 * x) ≤ 1.21 := div_le_self (by norm_num) (by linarith)
    refine h1.trans ?_
    rw [le_div_iff₀ m0]
    have D1 : 1.86 - 20 * x ≤ D := by rw [hD]; exact lt
    have h2 : 1.21 * (0.58 - 1.86 * x) ≤ (1 - 0.54 * (0.58 - 1.86 * x)) * (1.86 - 20 * x) := by
      nlinarith [mul_le_mul_of_nonneg_left x5 x0.le]
    have h3 : (1 - 0.54 * (0.58 - 1.86 * x)) * (1.86 - 20 * x) ≤ (1 - 0.54 * m) * D :=
      mul_le_mul (by linarith) D1 (by linarith) (by linarith)
    linarith
  have h := mono (left_mem_Icc.2 n1) (right_mem_Icc.2 n1) n1
  have e1 : ∀ x, R x = -1.11 + 0.54 * Mx x x + 0.067 + log 1.17 - log (1 + 1.21 * x) - log (Mx x x) + 1.081 := fun x => by
    rw [hR, eM]
  rw [e1, e1] at h
  refine h.trans ?_
  have M5 : 0.486 ≤ Mx 0.05 0.05 ∧ Mx 0.05 0.05 ≤ 0.487 := by
    rw [eM]
    have l := s05_l212
    constructor <;> linarith
  obtain ⟨m, hm⟩ : ∃ z, z = Mx 0.05 0.05 := ⟨_, rfl⟩
  have M6 : 0.48692 ≤ m := by
    rw [hm, eM]; have l := s05_l212; linarith
  rw [← hm] at M5 ⊢
  have e2 : log 1.17 - log (1 + 1.21 * 0.05) - log m = log (1.17 / (1.0605 * m)) := by
    rw [show (1:ℝ) + 1.21 * 0.05 = 1.0605 by norm_num, log_div (by norm_num) (by linarith : (1.0605 * m) ≠ 0),
      log_mul (by norm_num) (by linarith : m ≠ 0)]; ring
  have l3 : log (1.17 / (1.0605 * m)) ≤ 0.819 := by
    have h1 : 1.17 / (1.0605 * m) ≤ 2.267 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine (log_le_log (div_pos (by norm_num) (by linarith)) h1).trans ?_
    have e : log (2.267:ℝ) = log 2 - log (1 - 267 / 2267) := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := (s05_lg (x := 267/2267) (by norm_num) (by norm_num) 5).1
    norm_num [Finset.sum_range_succ] at h e
    linarith [s05_l2.2]
  have l4 : 1.13 ≤ log (40 * 0.106 / 1.36) := by
    have e : log (40 * 0.106 / 1.36 : ℝ) = log 2 - log (1 - 19 / 53) := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := (s05_lg (x := 19/53) (by norm_num) (by norm_num) 10).2
    norm_num [Finset.sum_range_succ] at h e ⊢
    linarith [s05_l2.1]
  linarith [M5.2]

/-- `H_* + b log q̄ + .081 b ≤ .58 + n log (40 q̄)` -/
lemma s05_star {n b qb : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b ≤ n) (q3 : 0.3 ≤ qb) :
    s05_E n b qb b ≤ 0.58 + n * log (40 * qb) := by
  have q0 : 0 < qb := by linarith
  have d : ∀ x ∈ Icc b n, HasDerivAt (s05_E n b qb) (0) x → True := fun _ _ _ => trivial
  have dE : ∀ x ∈ Icc b n, HasDerivAt (s05_E n b qb)
      ((-0.63 - log (0.106 / x)) * (1 + 0.54 * x - n / Mx n x) + 0.54 * Mx n x + 0.067 - n * (1.21 / (1 + 1.21 * x))
        + log (1.36 / x) + log qb + 0.081) x := by
    intro x hx
    have x0 : 0 < x := b0.trans_le hx.1
    have M := s05_dMx (n := n) x0
    have M48 := (s05_M n0 n1 x0 hx.2).1
    have M0 : 0 < Mx n x := by linarith
    have h1 := M.mul (((hasDerivAt_id x).const_mul 0.54).const_add 1)
    have h2 := (hasDerivAt_id x).const_mul 0.067
    have h3 := (M.log M0.ne').const_mul n
    have h4 := (((hasDerivAt_id x).const_mul 1.21).const_add 1).log (show 1 + 1.21 * id x ≠ 0 by simp only [id]; positivity)
    have h5 := (hasDerivAt_id x).mul (((hasDerivAt_const x (1.36:ℝ)).div (hasDerivAt_id x) x0.ne').log
      (by positivity : (1.36:ℝ) / id x ≠ 0))
    have h6 := (hasDerivAt_id x).mul_const (log qb)
    have h7 := (hasDerivAt_id x).const_mul 0.081
    have := (((((((h1.add h2).sub h3).add_const (n * log 1.17)).sub (h4.const_mul n)).add (hasDerivAt_id x)).add h5).add h6).add h7
    refine this.congr_deriv ?_
    simp only [id, Pi.div_apply, mul_one]
    field_simp
    ring
  have mono : MonotoneOn (s05_E n b qb) (Icc b n) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => (dE x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dE x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have x0 : 0 < x := b0.trans_le hx'.1
    have M := s05_M n0 n1 x0 hx'.2
    have M0 : 0 < Mx n x := by linarith [M.1]
    have lM : 0.7 ≤ log (0.106 / x) := by
      have : log (0.106 / 0.05) ≤ log (0.106 / x) :=
        log_le_log (by norm_num) (div_le_div_of_nonneg_left (by norm_num) x0 (hx'.2.trans n1))
      linarith [s05_l212.1]
    have c1 : 1 + 0.54 * x - n / Mx n x ≤ 1 := by
      have : 0.54 * x ≤ n / Mx n x := by
        rw [le_div_iff₀ M0]
        have h := mul_le_mul_of_nonneg_left (show Mx n x ≤ 0.606 by linarith [M.2]) (show 0 ≤ 0.54 * x by positivity)
        linarith [hx'.2]
      linarith
    have m1 := mul_le_mul_of_nonpos_left c1 (show -0.63 - log (0.106 / x) ≤ 0 by linarith)
    have e : log (1.36 / x) + log qb - log (0.106 / x) = log (1.36 * qb / 0.106) := by
      rw [log_div (by norm_num) x0.ne', log_div (by norm_num) x0.ne', log_div (by positivity) (by norm_num),
        log_mul (by norm_num) q0.ne']; ring
    have l1 : 1 ≤ log (1.36 * qb / 0.106) := by
      rw [le_log_iff_exp_le (by positivity)]
      refine exp_one_lt_d9.le.trans ?_
      rw [le_div_iff₀ (by norm_num)]; linarith
    have t : n * (1.21 / (1 + 1.21 * x)) ≤ 0.05 * 1.21 :=
      mul_le_mul n1 (div_le_self (by norm_num) (by linarith)) (by positivity) (by norm_num)
    linarith [M.1]
  have h := mono (left_mem_Icc.2 bn) (right_mem_Icc.2 bn) bn
  refine h.trans ?_
  have Rn := s05_Rn n0 n1
  have m := mul_le_mul_of_nonneg_left Rn n0.le
  have eM : Mx n n = 0.58 - 1.11 * n - n * log (0.106 / n) := by unfold Mx; ring
  have e1 : log (1.36 / n) - log (0.106 / n) = log 40 - log (40 * 0.106 / 1.36) := by
    rw [log_div (by norm_num) n0.ne', log_div (by norm_num) n0.ne', log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]; ring
  have e2 : log (40 * qb) = log 40 + log qb := log_mul (by norm_num) q0.ne'
  have e3 : s05_E n b qb n = 0.58 + n * log (40 * qb) + n * (-1.11 + 0.54 * Mx n n + 0.067 + log 1.17
      - log (1 + 1.21 * n) - log (Mx n n) + 1.081 - log (40 * 0.106 / 1.36)) := by
    have key : s05_E n b qb n - (0.58 + n * log (40 * qb)) - n * (-1.11 + 0.54 * Mx n n + 0.067 + log 1.17
        - log (1 + 1.21 * n) - log (Mx n n) + 1.081 - log (40 * 0.106 / 1.36)) = 0 := by
      unfold s05_E
      rw [e2]
      linear_combination eM + n * e1
    linarith
  rw [e3]
  linarith

/-- `H_* < .90` -/
lemma s05_H90 {n b M : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n) (M0 : 0.48 < M) (M1 : M ≤ 0.606) :
    M * (1 + 0.54 * b) + 0.067 * b - n * log M + n * log (1.17 / (1 + 1.21 * b)) + b * (1 + log (1.36 / b)) < 0.9 := by
  have b05 : b ≤ 0.05 := by linarith
  have h1 : M * (1 + 0.54 * b) ≤ 0.606 * 1.027 := mul_le_mul M1 (by linarith) (by linarith) (by norm_num)
  have l48 : -0.735 ≤ log (0.48:ℝ) := by
    have e : log (0.48:ℝ) = log (1 - 0.04) - log 2 := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := (s05_lg (x := 0.04) (by norm_num) (by norm_num) 4).1
    norm_num [Finset.sum_range_succ] at h e ⊢
    linarith [s05_l2.2]
  have h2 : -(n * log M) ≤ 0.05 * 0.735 := by
    have : -log M ≤ 0.735 := by linarith [log_le_log (by norm_num) M0.le]
    have h := mul_le_mul_of_nonneg_left this n0.le
    linarith
  have h3 : n * log (1.17 / (1 + 1.21 * b)) ≤ 0.05 * 0.17 := by
    have l : log (1.17 / (1 + 1.21 * b)) ≤ 0.17 := by
      have h := log_le_sub_one_of_pos (show 0 < 1.17 / (1 + 1.21 * b) by positivity)
      have : 1.17 / (1 + 1.21 * b) ≤ 1.17 := div_le_self (by norm_num) (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_left l n0.le).trans (mul_le_mul_of_nonneg_right n1 (by norm_num))
  have h4 : b * (1 + log (1.36 / b)) ≤ 0.05 * (1 + log 27.2) := by
    have e : log (1.36 / b) = log 27.2 + log (0.05 / b) := by
      rw [← log_mul (by norm_num) (by positivity)]; congr 1; field_simp; norm_num
    have t := log_le_sub_one_of_pos (show 0 < 0.05 / b by positivity)
    have m := mul_le_mul_of_nonneg_left t b0.le
    have e2 : b * (0.05 / b - 1) = 0.05 - b := by field_simp
    have l0 : 0 ≤ log (27.2:ℝ) := log_nonneg (by norm_num)
    have := mul_le_mul_of_nonneg_right b05 l0
    rw [e]; linarith
  have l27 : log (27.2:ℝ) ≤ 3.31 := by
    have e : log (27.2:ℝ) = 5 * log 2 + log (1 - 0.15) := by
      have : log (27.2:ℝ) = log (2 ^ 5 * (1 - 0.15)) := by norm_num
      rw [this, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have h := (s05_lg (x := 0.15) (by norm_num) (by norm_num) 6).2
    norm_num [Finset.sum_range_succ] at h e ⊢
    linarith [s05_l2.2]
  linarith

/-! ## the tilted estimate -/
set_option maxHeartbeats 400000 in
lemma s05_tfirst {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {n t₁ t q0 : ℝ} (hn : n = 1 - a) (hq0 : q0 = 1.003 * b / (a + b))
    (below : (∀ r ∈ Icc t₁ t, sl b (dens φ) r ≤ n ∧
      Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1.003 - Qp a b (dens φ) r) ∧
      (0.06 ≤ Qp a b (dens φ) r →
        Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1 - Qp a b (dens φ) r))))
    (qm : MonotoneOn (Qp a b (dens φ)) (Icc t₁ t))
    {Hs : ℝ} (hvis : ∀ r ∈ Icc t₁ t, Pp a b (dens φ) r ≤ n / 1.17) (hP1 : Pp a b (dens φ) t₁ = n / 1.17)
    (hHs : Hs = s05_H2 n b (Mx n b) + n - n * log (n / 1.17) + b * (1 + log (1.36 / b)))
    (arr2 : -(b * log (Qp a b (dens φ) t₁)) + a / 1.003 * Qp a b (dens φ) t₁
      ≤ s05_H2 n b (Mx n b) + b * (1 + log (1.36 / b))) :
    ∀ r ∈ Icc t₁ t, Qp a b (dens φ) r ≤ q0 →
      -(n * log (Pp a b (dens φ) r)) ≤ Hs - 1.17 * Pp a b (dens φ) r + b * log (Qp a b (dens φ) r)
        - a / 1.003 * Qp a b (dens φ) r := by
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have a0 : 0 < a := by linarith
  have ab0 : 0 < a + b := by linarith
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  have dQ : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (n - sl b (dens φ) r)) r :=
    fun r => by rw [hn]; exact (PQ_deriv hb hab hs p r).2.1
  have cQ : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (dQ r).continuousAt
  have asc := s05_ascent_end hb hab hs ha p
  intro r hr qr
  have d : ∀ x, HasDerivAt (fun x => 1.17 * Pp a b (dens φ) x - n * log (Pp a b (dens φ) x)
      - b * log (Qp a b (dens φ) x) + a / 1.003 * Qp a b (dens φ) x)
      ((1.17 * Pp a b (dens φ) x - n) * (1 - sl a (dens φ) x - b)
        - (b - a / 1.003 * Qp a b (dens φ) x) * (n - sl b (dens φ) x)) x := by
    intro x
    have P0 := (adm hb hab hs p x).P0
    have Q0 := (adm hb hab hs p x).Q0
    have hd := ((((dP x).const_mul 1.17).sub (((dP x).log P0.ne').const_mul n)).sub (((dQ x).log Q0.ne').const_mul b)).add
      ((dQ x).const_mul (a / 1.003))
    refine hd.congr_deriv ?_
    have := P0.ne'
    have := Q0.ne'
    field_simp
    ring
  have anti : AntitoneOn (fun x => 1.17 * Pp a b (dens φ) x - n * log (Pp a b (dens φ) x)
      - b * log (Qp a b (dens φ) x) + a / 1.003 * Qp a b (dens φ) x) (Icc t₁ r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have hx2 : x ∈ Icc t₁ t := ⟨hx'.1, hx'.2.trans hr.2⟩
    have qx : Qp a b (dens φ) x ≤ q0 := (qm hx2 hr hx'.2).trans qr
    have B := below x hx2
    have H := adm hb hab hs p x
    have w117 := (asc x).2
    have A1 : 1.17 * Pp a b (dens φ) x ≤ n := by
      have := hvis x hx2
      rw [le_div_iff₀ (by norm_num)] at this; linarith
    have A2 : a / 1.003 * Qp a b (dens φ) x ≤ 1 - sl a (dens φ) x := by
      have e : a / 1.003 * Qp a b (dens φ) x = a * Qp a b (dens φ) x / 1.003 := by ring
      rw [e, div_le_iff₀ (by norm_num)]
      have l : a ≤ 1 - sl b (dens φ) x := by linarith [B.1]
      have h1 := mul_le_mul_of_nonneg_left l H.Q0.le
      have g0 : 0 ≤ 1 - sl a (dens φ) x := by linarith [H.u1]
      have h2 := mul_le_mul_of_nonneg_left (show 1.003 - Qp a b (dens φ) x ≤ 1.003 by linarith [H.Q0]) g0
      linarith [B.2.1]
    have A3 : a / 1.003 * Qp a b (dens φ) x ≤ b := by
      have h := mul_le_mul_of_nonneg_left qx (show 0 ≤ a / 1.003 by positivity)
      have e : a / 1.003 * q0 = a * b / (a + b) := by rw [hq0]; field_simp
      have : a * b / (a + b) ≤ b := by
        rw [div_le_iff₀ ab0]; nlinarith [mul_pos hb hb]
      linarith
    have m1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 A1)
      (show 0 ≤ (1 - sl a (dens φ) x) - a / 1.003 * Qp a b (dens φ) x by linarith)
    have m2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 A3) (sub_nonpos.2 w117)
    linear_combination m1 + m2
  have hm := anti (left_mem_Icc.2 hr.1) (right_mem_Icc.2 hr.1) hr.1
  have Q1 : Qp a b (dens φ) t₁ = Qp a b (dens φ) t₁ := rfl
  have e1 : 1.17 * (n / 1.17) = n := by ring
  simp only [] at hm
  rw [hP1, e1] at hm
  linarith

set_option maxHeartbeats 400000 in
lemma s05_tpiece {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {n t₁ t q0 : ℝ} (hn : n = 1 - a) (hq0 : q0 = 1.003 * b / (a + b))
    (below : (∀ r ∈ Icc t₁ t, sl b (dens φ) r ≤ n ∧
      Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1.003 - Qp a b (dens φ) r) ∧
      (0.06 ≤ Qp a b (dens φ) r →
        Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1 - Qp a b (dens φ) r))))
    (qm : MonotoneOn (Qp a b (dens φ)) (Icc t₁ t)) :
    ∀ N x y : ℝ, 1 ≤ N → N ≤ 1.003 → t₁ ≤ x → x ≤ y → y ≤ t → q0 ≤ Qp a b (dens φ) x →
        Qp a b (dens φ) y < N →
        (∀ z ∈ Icc x y, Qp a b (dens φ) z * (1 - sl b (dens φ) z) ≤ (1 - sl a (dens φ) z) * (N - Qp a b (dens φ) z)) →
        (N = 1.003 ∨ ∀ z ∈ Icc x y, 0.06 ≤ Qp a b (dens φ) z) →
        n * log (Pp a b (dens φ) x) + b * log (Qp a b (dens φ) x) + log (1 - Qp a b (dens φ) x / N)
          ≤ n * log (Pp a b (dens φ) y) + b * log (Qp a b (dens φ) y) + log (1 - Qp a b (dens φ) y / N) := by
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have a0 : 0 < a := by linarith
  have ab0 : 0 < a + b := by linarith
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  have dQ : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (n - sl b (dens φ) r)) r :=
    fun r => by rw [hn]; exact (PQ_deriv hb hab hs p r).2.1
  have cQ : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (dQ r).continuousAt
  intro N x y N1 N3 hx xy yt qx qy hg hN
  have N0 : 0 < N := by linarith
  have xm : x ∈ Icc t₁ t := ⟨hx, xy.trans yt⟩
  have ym : y ∈ Icc t₁ t := ⟨hx.trans xy, yt⟩
  have zm : ∀ z ∈ Icc x y, z ∈ Icc t₁ t := fun z hz => ⟨hx.trans hz.1, hz.2.trans yt⟩
  have qN : ∀ z ∈ Icc x y, Qp a b (dens φ) z < N := fun z hz => (qm (zm z hz) ym hz.2).trans_lt qy
  have d : ∀ z ∈ Icc x y, HasDerivAt (fun z => n * log (Pp a b (dens φ) z) + b * log (Qp a b (dens φ) z)
      + log (1 - Qp a b (dens φ) z / N))
      (n * (1 - sl a (dens φ) z - b) + b * (n - sl b (dens φ) z)
        - Qp a b (dens φ) z * (n - sl b (dens φ) z) / (N - Qp a b (dens φ) z)) z := by
    intro z hz
    have P0 := (adm hb hab hs p z).P0
    have Q0 := (adm hb hab hs p z).Q0
    have l : 0 < 1 - Qp a b (dens φ) z / N := by
      rw [sub_pos, div_lt_one N0]; exact qN z hz
    have hd := ((((dP z).log P0.ne').const_mul n).add (((dQ z).log Q0.ne').const_mul b)).add
      ((((dQ z).div_const N).const_sub 1).log l.ne')
    refine hd.congr_deriv ?_
    have := P0.ne'
    have := Q0.ne'
    have := (sub_pos.2 (qN z hz)).ne'
    have := N0.ne'
    field_simp
    ring
  have m : MonotoneOn (fun z => n * log (Pp a b (dens φ) z) + b * log (Qp a b (dens φ) z)
      + log (1 - Qp a b (dens φ) z / N)) (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (interior_subset hz)).hasDerivWithinAt) fun z hz => ?_
    have hz' := interior_subset hz
    have B := below z (zm z hz')
    have H := adm hb hab hs p z
    have qz : q0 ≤ Qp a b (dens φ) z := qx.trans (qm xm (zm z hz') hz'.1)
    have Nq : 0 < N - Qp a b (dens φ) z := sub_pos.2 (qN z hz')
    have aq : b * (N - Qp a b (dens φ) z) ≤ a * Qp a b (dens φ) z := by
      rcases hN with e | e
      · have := mul_le_mul_of_nonneg_right qz ab0.le
        rw [hq0, div_mul_cancel₀ _ ab0.ne'] at this
        rw [e]; linarith
      · have q6 := e z hz'
        have h1 := mul_le_mul_of_nonneg_left (show N - Qp a b (dens φ) z ≤ 0.943 by linarith) hb.le
        have h2 := mul_le_mul ha q6 (by norm_num) a0.le
        linarith
    have e : n * (1 - sl a (dens φ) z - b) + b * (n - sl b (dens φ) z)
        - Qp a b (dens φ) z * (n - sl b (dens φ) z) / (N - Qp a b (dens φ) z)
        = (n * ((1 - sl a (dens φ) z) * (N - Qp a b (dens φ) z) - Qp a b (dens φ) z * (1 - sl b (dens φ) z))
          + sl b (dens φ) z * ((1 - n) * Qp a b (dens φ) z - b * (N - Qp a b (dens φ) z)))
          / (N - Qp a b (dens φ) z) := by
      have := Nq.ne'
      field_simp
      ring
    rw [e]
    refine div_nonneg (add_nonneg (mul_nonneg n0.le (sub_nonneg.2 (hg z hz'))) (mul_nonneg H.w0.le ?_)) Nq.le
    have en : 1 - n = a := by linarith
    rw [en]; linarith
  exact m (left_mem_Icc.2 xy) (right_mem_Icc.2 xy) xy

set_option maxHeartbeats 400000 in
lemma s05_tP38 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {n t₁ t q0 : ℝ} (hn : n = 1 - a) (hq0 : q0 = 1.003 * b / (a + b))
    (below : (∀ r ∈ Icc t₁ t, sl b (dens φ) r ≤ n ∧
      Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1.003 - Qp a b (dens φ) r) ∧
      (0.06 ≤ Qp a b (dens φ) r →
        Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1 - Qp a b (dens φ) r))))
    (qm : MonotoneOn (Qp a b (dens φ)) (Icc t₁ t))
    {Hs : ℝ} (first : ∀ r ∈ Icc t₁ t, Qp a b (dens φ) r ≤ q0 →
      -(n * log (Pp a b (dens φ) r)) ≤ Hs - 1.17 * Pp a b (dens φ) r + b * log (Qp a b (dens φ) r)
        - a / 1.003 * Qp a b (dens φ) r)
    (arr1 : Qp a b (dens φ) t₁ ≤ q0) (q00 : 0 < q0) (q06 : q0 < 0.06) (Hs90 : Hs < 0.9) :
    ∀ r ∈ Icc t₁ t, 0.38 ≤ Pp a b (dens φ) r ^ (n / (1 - b)) := by
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have a0 : 0 < a := by linarith
  have ab0 : 0 < a + b := by linarith
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  have dQ : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (n - sl b (dens φ) r)) r :=
    fun r => by rw [hn]; exact (PQ_deriv hb hab hs p r).2.1
  have cQ : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (dQ r).continuousAt
  have qt1 : ∀ c, q0 ≤ c → ∀ r ∈ Icc t₁ t, c ≤ Qp a b (dens φ) r → ∃ s ∈ Icc t₁ r, Qp a b (dens φ) s = c := by
    intro c c0 r hr hc
    obtain ⟨s, hs', e⟩ := intermediate_value_Icc hr.1 cQ.continuousOn ⟨arr1.trans c0, hc⟩
    exact ⟨s, hs', e⟩
  -- `g ≥ b` above `q₀`
  have gb : ∀ x ∈ Icc t₁ t, q0 ≤ Qp a b (dens φ) x → b ≤ 1 - sl a (dens φ) x := by
    intro x hx qx
    have B := below x hx
    have H := adm hb hab hs p x
    have l : a ≤ 1 - sl b (dens φ) x := by linarith [B.1]
    have h1 := mul_le_mul_of_nonneg_left l H.Q0.le
    have h2 := h1.trans B.2.1
    have Q1 : Qp a b (dens φ) x < 1.003 := by
      by_contra c
      have g0 : 0 ≤ 1 - sl a (dens φ) x := by linarith [H.u1]
      have := mul_nonpos_of_nonneg_of_nonpos g0 (sub_nonpos.2 (not_lt.1 c))
      have := mul_pos H.Q0 a0
      linarith
    have qa : 1.003 * b ≤ Qp a b (dens φ) x * (a + b) := by
      have := mul_le_mul_of_nonneg_right qx ab0.le
      rwa [hq0, div_mul_cancel₀ _ ab0.ne'] at this
    refine le_of_mul_le_mul_right (a := 1.003 - Qp a b (dens φ) x) ?_ (by linarith)
    linarith
  have Pm : ∀ x y : ℝ, t₁ ≤ x → x ≤ y → y ≤ t → q0 ≤ Qp a b (dens φ) x → Pp a b (dens φ) x ≤ Pp a b (dens φ) y := by
    intro x y hx xy yt qx
    have m : MonotoneOn (Pp a b (dens φ)) (Icc x y) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cP.continuousOn
        (fun r _ => (dP r).hasDerivWithinAt) fun r hr => ?_
      have hr' := interior_subset hr
      have hr2 : r ∈ Icc t₁ t := ⟨hx.trans hr'.1, hr'.2.trans yt⟩
      have xm : x ∈ Icc t₁ t := ⟨hx, xy.trans yt⟩
      have qr := qx.trans (qm xm hr2 hr'.1)
      exact mul_nonneg (adm hb hab hs p r).P0.le (sub_nonneg.2 (gb r hr2 qr))
    exact m (left_mem_Icc.2 xy) (right_mem_Icc.2 xy) xy
  have P38 : ∀ r ∈ Icc t₁ t, 0.38 ≤ Pp a b (dens φ) r ^ (n / (1 - b)) := by
    have base : ∀ r ∈ Icc t₁ t, Qp a b (dens φ) r ≤ q0 → 0.38 ≤ Pp a b (dens φ) r ^ (n / (1 - b)) := by
      intro r hr qr
      have h1 := first r hr qr
      have H := adm hb hab hs p r
      have lq : log (Qp a b (dens φ) r) ≤ 0 := log_nonpos H.Q0.le (by linarith)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb.le lq
      have h3 : 0 ≤ a / 1.003 * Qp a b (dens φ) r := mul_nonneg (by positivity) H.Q0.le
      have h4 : -0.9 ≤ n * log (Pp a b (dens φ) r) := by linarith [H.P0]
      rw [rpow_def_of_pos H.P0, ← log_le_iff_le_exp (by norm_num)]
      have e : log (Pp a b (dens φ) r) * (n / (1 - b)) = n * log (Pp a b (dens φ) r) / (1 - b) := by ring
      rw [e, le_div_iff₀ (by linarith)]
      have l38 : log (0.38:ℝ) ≤ -0.96 := by
        have e : log (0.38:ℝ) = log (1 - 0.24) - log 2 := by
          rw [← log_div (by norm_num) (by norm_num)]; norm_num
        have h := (s05_lg (x := 0.24) (by norm_num) (by norm_num) 6).2
        norm_num [Finset.sum_range_succ] at h e ⊢
        linarith [s05_l2.1]
      have := mul_le_mul_of_nonneg_right l38 (show (0:ℝ) ≤ 1 - b by linarith)
      linarith
    intro r hr
    rcases le_total (Qp a b (dens φ) r) q0 with c | c
    · exact base r hr c
    obtain ⟨s, hs', e⟩ := qt1 q0 le_rfl r hr c
    have sm : s ∈ Icc t₁ t := ⟨hs'.1, hs'.2.trans hr.2⟩
    have := Pm s r hs'.1 hs'.2 hr.2 e.ge
    exact (base s sm e.le).trans (rpow_le_rpow (adm hb hab hs p s).P0.le this (div_nonneg n0.le (by linarith)))
  exact P38

set_option maxHeartbeats 400000 in
lemma s05_ttot {a b n q P P0 P6 Hs q0 : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a)
    (hn : n = 1 - a) (hq0 : q0 = 1.003 * b / (a + b)) (Q6 : 0.06 ≤ q) (q1 : q < 1) (H0 : 0 < P0)
    (hHs : Hs = s05_H2 n b (Mx n b) + n - n * log (n / 1.17) + b * (1 + log (1.36 / b)))
    (f : -(n * log P0) ≤ Hs - 1.17 * P0 + b * log q0 - a / 1.003 * q0)
    (mid : n * log P0 + b * log q0 + log (1 - q0 / 1.003) ≤ n * log P6 + b * log 0.06 + log (1 - 0.06 / 1.003))
    (top : n * log P6 + b * log 0.06 + log (1 - 0.06) ≤ n * log P + b * log q + log (1 - q)) :
    -(n * log P) ≤ 0.581 + log (1 - q) + n * log (40 * max 0.30 q) := by
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have a0 : 0 < a := by linarith
  have ab0 : 0 < a + b := by linarith
  have Q0 : 0 < q := by linarith
  obtain ⟨M0, M1⟩ := s05_M n0 n1 hb bn.le
  have Hv := s05_Hval n0 n1 hb b05 (show 0 < Mx n b by linarith)
  have jq : a / 1.003 * q0 = a * b / (a + b) := by rw [hq0]; field_simp
  have lq0 : log (1 - q0 / 1.003) = -log (1 + b / a) := by
    have e : 1 - q0 / 1.003 = (1 + b / a)⁻¹ := by
      rw [hq0]; field_simp; ring
    rw [e, log_inv]
  have l94 : log (1 - 0.06 / 1.003) - log (1 - 0.06) ≤ 0.001 := by
    rw [← log_div (by norm_num) (by norm_num)]
    refine (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have lb : log (1 + b / a) - a * b / (a + b) ≤ 0.081 * b := by
    have x0 : 0 ≤ b / a := div_nonneg hb.le a0.le
    have c3 := log_cub (x := b / a) (by linarith)
    have q2 : b ^ 2 / 2 ≤ (b / a) ^ 2 / 2 - (b / a) ^ 3 / 3 := by
      have e : (b / a) ^ 2 / 2 - (b / a) ^ 3 / 3 - b ^ 2 / 2 = b ^ 2 * (3 * a - 2 * b - 3 * a ^ 3) / (6 * a ^ 3) := by
        field_simp; ring
      have h : 0 ≤ 3 * a - 2 * b - 3 * a ^ 3 := by
        have h1 : b ≤ 1 - a := by linarith
        have h2 : 0 ≤ (1 - a) * (3 * a * (1 + a) - 2) := by
          refine mul_nonneg (by linarith) ?_
          nlinarith
        linarith
      have : 0 ≤ b ^ 2 * (3 * a - 2 * b - 3 * a ^ 3) / (6 * a ^ 3) :=
        div_nonneg (mul_nonneg (sq_nonneg _) h) (by positivity)
      linarith
    have e1 : b / a - a * b / (a + b) = b * ((1 / a - 1) + b / (a + b)) := by field_simp; ring
    have a1 : 1 / a - 1 ≤ 0.05264 := by
      have : 1 / a ≤ 1 / 0.95 := one_div_le_one_div_of_le (by norm_num) ha
      have e : (1:ℝ) / 0.95 ≤ 1.05264 := by norm_num
      linarith
    have a2 : b / (a + b) ≤ b / 0.95 := div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
    have a3 : (1 / a - 1) + b / (a + b) - b / 2 ≤ 0.081 := by
      have : b / 0.95 ≤ 1.053 * b := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith
    have := mul_le_mul_of_nonneg_left a3 hb.le
    linarith
  have tot : -(n * log P) ≤ Hs + b * log q + (log (1 + b / a) - a * b / (a + b))
      + (log (1 - 0.06 / 1.003) - log (1 - 0.06)) + log (1 - q) := by
        linarith
  -- §3
  have qb3 : (0.30:ℝ) ≤ max 0.30 q := le_max_left _ _
  have st := s05_star n0 n1 hb bn.le (qb := max 0.30 q) (le_trans (by norm_num) qb3)
  have lqq : b * log q ≤ b * log (max 0.30 q) :=
    mul_le_mul_of_nonneg_left (log_le_log Q0 (le_max_right _ _)) hb.le
  have eE : s05_E n b (max 0.30 q) b = Hs + b * log (max 0.30 q) + 0.081 * b := by
    have e117 : log (1.17 / (1 + 1.21 * b)) = log 1.17 - log (1 + 1.21 * b) :=
      log_div (by norm_num) (by positivity)
    rw [hHs, Hv, e117]
    unfold s05_E
    ring
  linarith

set_option maxHeartbeats 400000 in
lemma s05_ttail {n b q I P : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n) (P0 : 0 < P) (Q0 : 0 < q)
    (I0 : 0 < I) (I12 : I ≤ 1 / 2) (I2 : I ≤ q * ((1 - I) / P) ^ (n / (1 - b))) (low : q < 0.06 → I < 0.16)
    (main : 0.06 ≤ q → q ≤ I ∧ -(n * log P) ≤ 0.581 + log (1 - q) + n * log (40 * max 0.30 q) ∧ q < 1) :
    (q ≤ 0.30 → I < 0.425) ∧
    (0.06 ≤ q → q ≤ I ∧ exp (-(0.581 + log (1 - q)) / n) / (40 * max 0.30 q) ≤ P) ∧
    (0.30 ≤ q → I ≤ exp 0.581 * (10 : ℝ) ^ n * q * (1 - q)) := by
  have hb := b0
  have b1 : 0 < 1 - b := by linarith
  have Pn : 0.06 ≤ q → -(n * log P) ≤ 0.581 + log (1 - q) + n * log (40 * max 0.30 q) := fun c => (main c).2.1
  have slope : 0.06 ≤ q → log I ≤ log q + (0.581 + log (1 - q)) + n * log (10 * max 0.30 q / q) := by
    intro c
    obtain ⟨qI, hPn, q1⟩ := main c
    have mx : 0 < max 0.30 q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have I1' : 0 < 1 - I := by linarith
    have h1 : log I ≤ log q + n / (1 - b) * (log (1 - I) - log P) := by
      have h := log_le_log I0 I2
      rwa [log_mul Q0.ne' (rpow_pos_of_pos (div_pos I1' P0) _).ne', log_rpow (div_pos I1' P0),
        log_div I1'.ne' P0.ne'] at h
    have h2 : (1 - b) * log I ≤ (1 - b) * log q + n * (log (1 - I) - log P) := by
      have := mul_le_mul_of_nonneg_left h1 b1.le
      have e : (1 - b) * (log q + n / (1 - b) * (log (1 - I) - log P)) = (1 - b) * log q + n * (log (1 - I) - log P) := by
        field_simp
      linarith
    have h3 : b * (log I - log q) ≤ n * (log I - log q) :=
      mul_le_mul_of_nonneg_right bn.le (sub_nonneg.2 (log_le_log Q0 qI))
    have h4 : n * (log (1 - I) + log I + log (40 * max 0.30 q) - log q) ≤ n * log (10 * max 0.30 q / q) := by
      refine mul_le_mul_of_nonneg_left ?_ n0.le
      rw [← log_mul I1'.ne' I0.ne', ← log_mul (mul_ne_zero I1'.ne' I0.ne') (mul_ne_zero (by norm_num) mx.ne'),
        ← log_div (mul_ne_zero (mul_ne_zero I1'.ne' I0.ne') (mul_ne_zero (by norm_num) mx.ne')) Q0.ne']
      refine log_le_log (div_pos (mul_pos (mul_pos I1' I0) (by positivity)) Q0) (div_le_div_of_nonneg_right ?_ Q0.le)
      have : (1 - I) * I ≤ 1 / 4 := by nlinarith [sq_nonneg (I - 1 / 2)]
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 40 * max 0.30 q by positivity)
      linarith
    linarith
  refine ⟨fun c => ?_, fun c => ⟨(main c).1, ?_⟩, fun c => ?_⟩
  · rcases lt_or_ge q 0.06 with k | k
    · linarith [low k]
    have h := slope k
    rw [max_eq_left c] at h
    have q1 : q < 1 := by linarith
    have l1 : 0 < 1 - q := by linarith
    -- the bound increases in `q` up to `.30`
    have inc : (1 - n) * log q + log (1 - q) ≤ (1 - n) * log 0.3 + log 0.7 := by
      have h1 := log_le_sub_one_of_pos (show 0 < q / 0.3 by positivity)
      have h2 := log_le_sub_one_of_pos (show 0 < (1 - q) / 0.7 by positivity)
      rw [log_div Q0.ne' (by norm_num)] at h1
      rw [log_div l1.ne' (by norm_num)] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - n by linarith)
      have h4 : (1 - n) * (q / 0.3 - 1) + ((1 - q) / 0.7 - 1) ≤ 0 := by
        have e : (1 - n) * (q / 0.3 - 1) + ((1 - q) / 0.7 - 1) = (0.3 - q) * (1 / 0.7 - (1 - n) / 0.3) := by ring
        rw [e]
        refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
        have : (1:ℝ) / 0.7 ≤ 0.95 / 0.3 := by norm_num
        have : 0.95 / 0.3 ≤ (1 - n) / 0.3 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        linarith
      linarith
    have e : log (10 * 0.30 / q) = log 10 + log 0.3 - log q := by
      rw [log_div (by norm_num) Q0.ne', log_mul (by norm_num) (by norm_num)]; norm_num
    have h10 : n * log 10 ≤ 0.05 * log 10 := mul_le_mul_of_nonneg_right n1 (log_nonneg (by norm_num))
    have lI : log I ≤ log 0.3 + log 0.7 + 0.581 + 0.05 * log 10 := by
      rw [e] at h; linarith
    have l21 : log 0.3 + log 0.7 + 0.581 + 0.05 * log 10 < log 0.425 := by
      have a1 : log (0.3:ℝ) + log 0.7 = log (1 - 0.58) - log 2 + log 2 - log 2 := by
        have : log (0.3:ℝ) + log 0.7 = log (0.42 / 2) := by
          rw [← log_mul (by norm_num) (by norm_num)]; norm_num
        rw [this, log_div (by norm_num) (by norm_num)]; norm_num
      have a2 : log (10:ℝ) = 4 * log 2 + log (1 - 0.375) := by
        have : log (10:ℝ) = log (2 ^ 4 * (1 - 0.375)) := by norm_num
        rw [this, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
      have a3 : log (0.425:ℝ) = log (1 - 0.15) - log 2 := by
        rw [← log_div (by norm_num) (by norm_num)]; norm_num
      have h1 := (s05_lg (x := 0.58) (by norm_num) (by norm_num) 20).2
      have h2 := (s05_lg (x := 0.375) (by norm_num) (by norm_num) 10).2
      have h3 := (s05_lg (x := 0.15) (by norm_num) (by norm_num) 8).1
      norm_num [Finset.sum_range_succ] at h1 h2 h3 a1 a2 a3 ⊢
      linarith [s05_l2.1, s05_l2.2]
    exact (log_lt_log_iff I0 (by norm_num)).1 (lt_of_le_of_lt lI l21)
  · obtain ⟨_, hPn, q1⟩ := main c
    have mx : 0 < 40 * max 0.30 q := by
      have : (0.30:ℝ) ≤ max 0.30 q := le_max_left _ _
      linarith
    rw [div_le_iff₀ mx, ← log_le_log_iff (exp_pos _) (mul_pos P0 mx), log_exp, log_mul P0.ne' mx.ne',
      div_le_iff₀ n0]
    linarith
  · have k : 0.06 ≤ q := by linarith
    have h := slope k
    obtain ⟨_, _, q1⟩ := main k
    rw [max_eq_right c, mul_div_assoc, div_self Q0.ne', mul_one] at h
    have l1 : 0 < 1 - q := by linarith
    rw [← log_le_log_iff I0 (mul_pos (mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos (by norm_num) _)) Q0) l1),
      log_mul (mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos (by norm_num) _)) Q0).ne' l1.ne',
      log_mul (mul_pos (exp_pos _) (rpow_pos_of_pos (by norm_num) _)).ne' Q0.ne',
      log_mul (exp_pos _).ne' (rpow_pos_of_pos (by norm_num) _).ne', log_exp, log_rpow (by norm_num)]
    linarith

set_option maxHeartbeats 400000 in
theorem s05_tilt {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t : ℝ} (h : Visit a b φ ((1 - a) / 1.17) t₁ t) :
    (Qp a b (dens φ) t ≤ 0.30 → (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) < 0.425) ∧
    (0.06 ≤ Qp a b (dens φ) t →
      Qp a b (dens φ) t ≤ (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) ∧
      exp (-(0.581 + log (1 - Qp a b (dens φ) t)) / (1 - a)) / (40 * max 0.30 (Qp a b (dens φ) t)) ≤ Pp a b (dens φ) t) ∧
    (0.30 ≤ Qp a b (dens φ) t → (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) ≤
      exp 0.581 * (10 : ℝ) ^ (1 - a) * Qp a b (dens φ) t * (1 - Qp a b (dens φ) t)) := by
  obtain ⟨tt, hP1, hg1, hvis⟩ := h
  obtain ⟨arr1, arr2⟩ := s05_arrive hb hab hs ha p hP1 hg1
  have asc := s05_ascent_end hb hab hs ha p
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have a0 : 0 < a := by linarith
  have ab0 : 0 < a + b := by linarith
  rw [← hn] at hP1 arr2 hvis ⊢
  obtain ⟨M0, M1⟩ := s05_M n0 n1 hb bn.le
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
    fun r => (PQ_deriv hb hab hs p r).1
  have dQ : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (n - sl b (dens φ) r)) r :=
    fun r => by rw [hn]; exact (PQ_deriv hb hab hs p r).2.1
  have cQ : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (dQ r).continuousAt
  have below : ∀ r ∈ Icc t₁ t, sl b (dens φ) r ≤ n ∧
      Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1.003 - Qp a b (dens φ) r) ∧
      (0.06 ≤ Qp a b (dens φ) r →
        Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ (1 - sl a (dens φ) r) * (1 - Qp a b (dens φ) r)) := fun r hr => by
    have := s05_below hb hab hs ha p r (by rw [← hn]; exact hvis r hr)
    rwa [← hn] at this
  have qm : MonotoneOn (Qp a b (dens φ)) (Icc t₁ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cQ.continuousOn
      (fun r _ => (dQ r).hasDerivWithinAt) fun r hr => ?_
    have hr' := interior_subset hr
    exact mul_nonneg (adm hb hab hs p r).Q0.le (sub_nonneg.2 (below r hr').1)
  obtain ⟨q0, hq0⟩ : ∃ z, z = 1.003 * b / (a + b) := ⟨_, rfl⟩
  rw [← hq0] at arr1
  have q00 : 0 < q0 := hq0 ▸ div_pos (by positivity) ab0
  have q06 : q0 < 0.06 := by rw [hq0, div_lt_iff₀ ab0]; linarith
  obtain ⟨Hs, hHs⟩ : ∃ z, z = s05_H2 n b (Mx n b) + n - n * log (n / 1.17) + b * (1 + log (1.36 / b)) := ⟨_, rfl⟩
  have Hv := s05_Hval n0 n1 hb b05 (show 0 < Mx n b by linarith)
  have Hs90 : Hs < 0.9 := by
    rw [hHs, Hv]
    exact s05_H90 n0 n1 hb bn M0 (by linarith)
  -- until `q₀`
  have first := s05_tfirst hb hab hs ha p hn hq0 below qm hvis hP1 hHs arr2
  have qt1 : ∀ c, q0 ≤ c → ∀ r ∈ Icc t₁ t, c ≤ Qp a b (dens φ) r → ∃ s ∈ Icc t₁ r, Qp a b (dens φ) s = c := by
    intro c c0 r hr hc
    obtain ⟨s, hs', e⟩ := intermediate_value_Icc hr.1 cQ.continuousOn ⟨arr1.trans c0, hc⟩
    exact ⟨s, hs', e⟩
  -- at the observation
  have tm : t ∈ Icc t₁ t := right_mem_Icc.2 tt
  have H := adm hb hab hs p t
  have I2 := H.I2
  have I38 := s05_tP38 hb hab hs ha p hn hq0 below qm first arr1 q00 q06 Hs90 t tm
  obtain ⟨P, hP⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z, z = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) t := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ H.P0
  have Q0 : 0 < q := hq ▸ H.Q0
  have u1 : u < 1 := hu ▸ H.u1
  have wu : w ≤ u := by rw [hu, hw]; exact H.wu
  rw [← hn, ← hP, ← hq, ← hu, ← hw] at I2
  rw [← hP] at I38 ⊢
  rw [← hq, ← hu, ← hw]
  have d0 : 0 < 2 - u - w := by linarith
  obtain ⟨I, hI⟩ : ∃ z, z = (1 - u) / (2 - u - w) := ⟨_, rfl⟩
  have eI : (1 - w) / (2 - u - w) = 1 - I := by rw [hI]; field_simp; ring
  rw [← hI, eI] at I2
  rw [← hI]
  have I0 : 0 < I := hI ▸ div_pos (by linarith) d0
  have I12 : I ≤ 1 / 2 := by rw [hI, div_le_iff₀ d0]; linarith
  have b1 : 0 < 1 - b := by linarith
  have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le b1.le
  have low : q < 0.06 → I < 0.16 := by
    intro c
    have h1 : ((1 - I) / P) ^ (n / (1 - b)) ≤ (1 / P) ^ (n / (1 - b)) :=
      rpow_le_rpow (div_nonneg (by linarith) P0.le) (div_le_div_of_nonneg_right (by linarith) P0.le) r0
    rw [div_rpow zero_le_one P0.le, one_rpow] at h1
    have h2 : 1 / P ^ (n / (1 - b)) ≤ 1 / 0.38 := one_div_le_one_div_of_le (by norm_num) I38
    have h3 := I2.trans (mul_le_mul_of_nonneg_left (h1.trans h2) Q0.le)
    linarith
  have main : 0.06 ≤ q → q ≤ I ∧ -(n * log P) ≤ 0.581 + log (1 - q) + n * log (40 * max 0.30 q) ∧ q < 1 := by
    intro c
    have q1 : q < 1 := by
      have B := (below t tm).2.2
      rw [← hq, ← hu, ← hw] at B
      have h := B c
      by_contra k
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - u by linarith) (sub_nonpos.2 (not_lt.1 k))
      have := mul_pos Q0 (show 0 < 1 - w by linarith)
      linarith
    have qI : q ≤ I := by
      have B := (below t tm).2.2
      rw [← hq, ← hu, ← hw] at B
      rw [hI, le_div_iff₀ d0]
      linear_combination B c
    refine ⟨qI, ?_, q1⟩
    obtain ⟨r0', hr0, e0⟩ := qt1 q0 le_rfl t tm (by rw [← hq]; linarith)
    obtain ⟨r6, hr6, e6⟩ := qt1 0.06 q06.le t tm (by rw [← hq]; exact c)
    have r0t : r0' ∈ Icc t₁ t := ⟨hr0.1, hr0.2⟩
    have r6t : r6 ∈ Icc t₁ t := ⟨hr6.1, hr6.2⟩
    have r06 : r0' ≤ r6 := by
      by_contra k
      have := qm r6t r0t (le_of_lt (not_le.1 k))
      rw [e0, e6] at this; linarith
    have mid := s05_tpiece hb hab hs ha p hn hq0 below qm 1.003 r0' r6 (by norm_num) le_rfl hr0.1 r06 hr6.2 e0.ge (by rw [e6]; norm_num)
      (fun z hz => (below z ⟨hr0.1.trans hz.1, hz.2.trans hr6.2⟩).2.1) (Or.inl rfl)
    have top := s05_tpiece hb hab hs ha p hn hq0 below qm 1 r6 t le_rfl (by norm_num) hr6.1 hr6.2 le_rfl (by rw [e6]; exact q06.le) (by rw [← hq]; exact q1)
      (fun z hz => by
        have zm : z ∈ Icc t₁ t := ⟨hr6.1.trans hz.1, hz.2⟩
        refine (below z zm).2.2 ?_
        have := qm r6t zm hz.1
        rwa [e6] at this)
      (Or.inr fun z hz => by
        have := qm r6t ⟨hr6.1.trans hz.1, hz.2⟩ hz.1
        rwa [e6] at this)
    have f := first r0' r0t e0.le
    rw [e0] at f mid
    rw [e6] at mid top
    rw [div_one, div_one, ← hP, ← hq] at top
    exact s05_ttot hb hab hs ha hn hq0 c q1 (adm hb hab hs p r0').P0 hHs f mid top
  have res := s05_ttail n0 n1 hb bn P0 Q0 I0 I12 I2 low main
  exact res

end
end Smol1
