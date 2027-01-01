import Pos.S05b2
import Pos.Pair
import Piece1.Dilate
/-! S05, END-TURN coefficients and the estimates before the switch (PAPER.md 7987-8031). `n = 1 - a`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## coefficients -/
lemma s05_AG {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    0 < Gamma (1 + n) ∧ 1 / Gamma (1 + n) ≤ 1 + 0.58 * n - 0.60 * n ^ 2 ∧ 1 ≤ 1 / Gamma (1 + n) := by
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have G := ps_Ga (n := n) n0.le (by linarith)
  refine ⟨G0, G.2.trans ?_, le_trans ?_ G.1⟩
  · have := mul_nonneg n0.le (show 0 ≤ 0.002 - 0.025 * n by linarith)
    nlinarith
  · have := mul_nonneg n0.le (show 0 ≤ 0.57 - 0.834 * n by linarith)
    nlinarith

lemma s05_A {a q : ℝ} (ha : 0.95 ≤ a) (a1 : a < 1) (q0 : 0 < q) :
    0 < (1 - a ^ 2) * q / Gamma (2 - a) ∧ (1 - a ^ 2) * q / Gamma (2 - a) ≤ 2.004 * (1 - a) * q := by
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  obtain ⟨G0, _, _⟩ := s05_AG n0 n1
  have G := (ps_Ga (n := n) n0.le (by linarith)).2
  have e2 : 2 - a = 1 + n := by rw [hn]; ring
  have e1 : (1 - a ^ 2) * q / Gamma (2 - a) = n * q * ((2 - n) * (1 / Gamma (1 + n))) := by
    rw [e2, show 1 - a ^ 2 = n * (2 - n) by rw [hn]; ring]; ring
  rw [e1, ← hn]
  have p : (2 - n) * (1 / Gamma (1 + n)) ≤ 2.004 := by
    refine (mul_le_mul_of_nonneg_left G (by linarith)).trans ?_
    have := mul_nonneg (sub_nonneg.2 n1) n0.le
    nlinarith [mul_nonneg n0.le n0.le, mul_nonneg (mul_nonneg n0.le n0.le) (sub_nonneg.2 n1)]
  constructor
  · exact mul_pos (mul_pos n0 q0) (mul_pos (by linarith) (one_div_pos.2 G0))
  · have := mul_le_mul_of_nonneg_left p (mul_nonneg n0.le q0.le)
    linarith

lemma s05_Bc {b P : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.05) (P0 : 0 ≤ P) : P ≤ (1 - b ^ 2) * P / Gamma (2 - b) := by
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have h := (ps_Gb (b := b) b0.le (by linarith)).1
  rw [lG] at h
  have G : Gamma (2 - b) ≤ 1 - b ^ 2 := by
    have p : 0 < 1 - b ^ 2 := by nlinarith
    have h1 : log (Gamma (2 - b)) ≤ -(0.42 * b - 0.371 * b ^ 2) := by linarith
    have h2 : -(0.42 * b - 0.371 * b ^ 2) ≤ log (1 - b ^ 2) := by
      have := one_sub_inv_le_log_of_pos p
      refine le_trans ?_ this
      have e : 1 - (1 - b ^ 2)⁻¹ = -(b ^ 2 / (1 - b ^ 2)) := by
        have := p.ne'
        field_simp; ring
      rw [e, neg_le_neg_iff, div_le_iff₀ p]
      have := mul_nonneg b0.le (show 0 ≤ 0.42 - 1.371 * b - 0.42 * b ^ 2 by nlinarith)
      nlinarith [mul_nonneg (mul_nonneg b0.le b0.le) (mul_nonneg b0.le b0.le)]
    exact (log_le_log_iff G0 p).1 (h1.trans h2)
  rw [le_div_iff₀ G0]
  have := mul_le_mul_of_nonneg_right G P0
  linarith

/-- the `K_a` bound, both forms -/
lemma s05_Ka {n k : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (k0 : 0 ≤ k) (k2 : k < 2) :
    Kj (1 - n) k ≤ (2 - 3.9 * n ^ 2) * (1 / Gamma (1 + n))
      + (1 - n) * (1 - 1.47 * n * ((2 - k) / (2 + k))) * (1 / Gamma (1 + n)) * (k / (2 - k)) := by
  have l0 : 0 < 1 - n := by linarith
  have l1 : 1 - n < 1 := by linarith
  obtain ⟨G0, _, _⟩ := s05_AG n0 n1
  have s0 := ps_Tsum l0 l1 (x := 0) (by norm_num)
  have sk := ps_Tsum l0 l1 (x := k) (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = k / (2 - k) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := hz ▸ div_nonneg k0 (by linarith)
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
  have one := d.sum_le_tsum (Finset.range 1) (fun i _ => by
    rw [dterm]
    have i0 := Nat.cast_nonneg (α := ℝ) i
    exact mul_nonneg z0 (mul_nonneg (by linarith) (div_nonneg (hc_nonneg l0 l1.le _) (mul_nonneg (by linarith) (by linarith)))))
  rw [s0.tsum_sub sk] at one
  simp only [dterm, Finset.sum_range_one, Nat.cast_zero, zero_add] at one
  change _ ≤ ps_T (1 - n) 0 - ps_T (1 - n) k at one
  have b1 : 1.47 * (1 - n) * n ≤ hc (1 - n) 1 := by
    rw [ps_hc1]
    have := mul_le_mul_of_nonneg_left (show 1.47 ≤ 1 + (1 - n) / 2 by linarith) (mul_nonneg l0.le n0.le)
    nlinarith
  have e0 : 1 - n + ps_T (1 - n) 0 = 2 - n ^ 2 * (1 + (2 - n) * Sl (1 - n)) := by
    rw [ps_T0 (by linarith) (by linarith)]; ring
  have S := ps_Sl_ge (n := n) n0 (by linarith)
  have T0 : 1 - n + ps_T (1 - n) 0 ≤ 2 - 3.9 * n ^ 2 := by
    rw [e0]
    have h : 2.9 ≤ (2 - n) * Sl (1 - n) := by
      have := mul_le_mul (show 1.95 ≤ 2 - n by linarith) (show 1.5847 ≤ Sl (1 - n) by linarith)
        (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h (sq_nonneg n)
    linarith
  have main : ps_T (1 - n) k ≤ ps_T (1 - n) 0 - z * ((1 - n) * (1.47 * n * ((2 - k) / (2 + k)))) := by
    have e : (2 - k) * (hc (1 - n) 1 / (1 * (2 * 1 + k))) = hc (1 - n) 1 * ((2 - k) / (2 + k)) := by
      rw [one_mul, mul_one]; ring
    have h := mul_le_mul_of_nonneg_right b1 (show 0 ≤ (2 - k) / (2 + k) from div_nonneg (by linarith) (by linarith))
    have h' : z * ((1 - n) * (1.47 * n * ((2 - k) / (2 + k)))) ≤ z * ((2 - k) * (hc (1 - n) 1 / (1 * (2 * 1 + k)))) := by
      refine mul_le_mul_of_nonneg_left ?_ z0
      rw [e]; linarith
    linarith
  have ez : (1 - n) / (1 - k / 2) = (1 - n) + (1 - n) * z := by
    have : 2 - k ≠ 0 := by linarith
    have : 1 - k / 2 ≠ 0 := by linarith
    rw [hz]; field_simp; ring
  have eK : Kj (1 - n) k = ((1 - n) / (1 - k / 2) + ps_T (1 - n) k) * (1 / Gamma (1 + n)) := by
    rw [Kj, show 2 - (1 - n) = 1 + n by ring, mul_one_div]; rfl
  rw [eK, ez, ← hz]
  have G1 : 0 ≤ 1 / Gamma (1 + n) := (one_div_pos.2 G0).le
  have h : (1 - n) + (1 - n) * z + ps_T (1 - n) k ≤ (2 - 3.9 * n ^ 2)
      + (1 - n) * (1 - 1.47 * n * ((2 - k) / (2 + k))) * z := by linarith
  refine (mul_le_mul_of_nonneg_right h G1).trans_eq ?_
  ring

/-- the constant part and the coefficient of `k/(2-k)` -/
lemma s05_Ka2 {n k : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (k0 : 0 ≤ k) (k2 : k < 2) :
    Kj (1 - n) k ≤ 2 + 1.16 * n - 5 * n ^ 2 + k / (2 - k) ∧
    (k ≤ 4 / 7 → Kj (1 - n) k ≤ 2 + 1.16 * n - 5 * n ^ 2 + (1 - 1.19 * n) * (k / (2 - k))) := by
  have h := s05_Ka n0 n1 k0 k2
  obtain ⟨G0, Gu, G1⟩ := s05_AG n0 n1
  obtain ⟨g, hg⟩ : ∃ g, g = 1 / Gamma (1 + n) := ⟨_, rfl⟩
  rw [← hg] at h Gu G1
  obtain ⟨z, hz⟩ : ∃ z, z = k / (2 - k) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := hz ▸ div_nonneg k0 (by linarith)
  rw [← hz] at h ⊢
  have n2 := mul_nonneg n0.le n0.le
  have n3 := mul_nonneg n2 n0.le
  have c : (2 - 3.9 * n ^ 2) * g ≤ 2 + 1.16 * n - 5 * n ^ 2 := by
    have p : 0 ≤ 2 - 3.9 * n ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left Gu p).trans ?_
    have := mul_nonneg n2 (sub_nonneg.2 n1)
    have := mul_nonneg n2 n2
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = (2 - k) / (2 + k) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ div_nonneg (by linarith) (by linarith)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  rw [← hr] at h
  have f : 0 ≤ 1 - 1.47 * n * r := by
    have := mul_le_mul n1 r1 r0 (by norm_num : (0:ℝ) ≤ 0.05)
    nlinarith
  have gn0 : 0 ≤ (1 - n) * g := mul_nonneg (by linarith) (by linarith)
  have gm : (1 - n) * g ≤ 1 - 0.42 * n := by
    refine (mul_le_mul_of_nonneg_left Gu (by linarith)).trans ?_
    nlinarith
  constructor
  · have h1 : (1 - n) * (1 - 1.47 * n * r) * g ≤ 1 := by
      have e : (1 - n) * (1 - 1.47 * n * r) * g = (1 - n) * g * (1 - 1.47 * n * r) := by ring
      rw [e]
      have := mul_nonneg n0.le r0
      exact mul_le_one₀ (gm.trans (by linarith)) f (by linarith)
    have := mul_le_mul_of_nonneg_right h1 z0
    linarith
  · intro k4
    have r5 : 5 / 9 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; linarith
    have h1 : (1 - n) * (1 - 1.47 * n * r) * g ≤ 1 - 1.19 * n := by
      have e : (1 - n) * (1 - 1.47 * n * r) * g = (1 - n) * g * (1 - 1.47 * n * r) := by ring
      rw [e]
      have q : 1 - 1.47 * n * r ≤ 1 - 0.8166 * n := by
        have := mul_le_mul_of_nonneg_left r5 n0.le
        linarith
      refine (mul_le_mul gm q f (by linarith)).trans ?_
      nlinarith [mul_nonneg n0.le (sub_nonneg.2 n1)]
    have := mul_le_mul_of_nonneg_right h1 z0
    linarith

/-! ## the slope inequality -/
lemma s05_kz {u w x : ℝ} (u1 : u < 1) (wu : w ≤ u) (w0 : 0 ≤ w) (h : x ≤ (1 - u) / (2 - u - w)) :
    (u - w) / (2 - (u - w)) ≤ 1 - 2 * x := by
  have d0 : 0 < 2 - u - w := by linarith
  have h1 : (u - w) / (2 - (u - w)) ≤ (u - w) / (2 - u - w) :=
    div_le_div_of_nonneg_left (by linarith) d0 (by linarith)
  have e : (u - w) / (2 - u - w) = 1 - 2 * ((1 - u) / (2 - u - w)) := by
    have := d0.ne'
    field_simp; ring
  linarith

/-- `I ≥ q/N` for `N = 2^n` -/
lemma s05_I2 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) (t : ℝ) :
    (sl a (dens φ) t - sl b (dens φ) t) / (2 - (sl a (dens φ) t - sl b (dens φ) t))
      ≤ 1 - 2 * (Qp a b (dens φ) t / 2 ^ (1 - a)) := by
  have H := adm hb hab hs p t
  have Q1 := H.Q1
  have I1 := H.I1
  have M1 := H.M1
  have M0 := H.M0
  have Q0 := H.Q0
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z, z = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ z, z = Mt (dens φ) 1 t := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  rw [← hq] at Q1 I1 Q0 ⊢
  rw [← hu] at I1 M1 u1 wu ⊢
  rw [← hw] at I1 M1 wu w0 ⊢
  rw [← hM] at I1 M1 M0
  rw [← hn] at Q1 I1 ⊢
  have ea : a = 1 - n := by linarith
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have N0 : (0:ℝ) < 2 ^ n := rpow_pos_of_pos two_pos _
  -- `q ≤ a/2`
  have qa : q ≤ (1 - n) / 2 := by
    refine Q1.trans ?_
    rw [ea, s05_Kexp n0 (by linarith)]
    have h : s05_g n ≤ log (1 - n) := by
      have e : s05_g n - log (1 - n) = n * (log (6 * n) - log (1 - n)) := by
        unfold s05_g; rw [log_mul (by norm_num) n0.ne']; ring
      have : log (6 * n) ≤ log (1 - n) := log_le_log (by positivity) (by linarith)
      have := mul_nonpos_of_nonneg_of_nonpos n0.le (sub_nonpos.2 this)
      linarith
    have := exp_le_exp.2 h
    rw [exp_log (by linarith)] at this
    linarith
  have d0 : 0 < 2 - u - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  obtain ⟨t0, ht⟩ : ∃ z, z = q / 2 ^ n := ⟨_, rfl⟩
  have t00 : 0 < t0 := ht ▸ div_pos Q0 N0
  have t0q : t0 ≤ q := by
    rw [ht]; exact div_le_self Q0.le (one_le_rpow one_le_two n0.le)
  -- `I ≥ t0 ℓ^n`
  have Il : t0 * (1 - w) ^ n ≤ (1 - u) / (2 - u - w) := by
    have Mb : M ≤ 2 / (1 - w) := by
      rw [le_div_iff₀ l0]
      have := mul_le_mul_of_nonneg_left (show 1 - w ≤ 2 - u - w by linarith) M0.le
      linarith
    have Mn : M ^ n ≤ 2 ^ n / (1 - w) ^ n := by
      rw [← div_rpow zero_le_two l0.le]
      exact rpow_le_rpow M0.le Mb n0.le
    rw [le_div_iff₀ d0]
    have ln : 0 < (1 - w) ^ n := rpow_pos_of_pos l0 _
    have h1 := I1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ ln] at h1
    have e : t0 * (1 - w) ^ n * (2 - u - w) = q * (2 - u - w) * (1 - w) ^ n / 2 ^ n := by rw [ht]; ring
    rw [e, div_le_iff₀ N0]
    linarith
  have z1 : (u - w) / (2 - (u - w)) ≤ (1 - w) * (1 - 2 * ((1 - u) / (2 - u - w))) := by
    have e : (1 - w) * (1 - 2 * ((1 - u) / (2 - u - w))) = (1 - w) * (u - w) / (2 - u - w) := by
      have := d0.ne'
      field_simp; ring
    rw [e, div_le_div_iff₀ (by linarith) d0]
    have k0 : 0 ≤ u - w := by linarith
    have : 2 - u - w ≤ (1 - w) * (2 - (u - w)) := by
      have := mul_nonneg w0.le (show 0 ≤ 1 - u by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_left this k0
    linarith
  have z2 : (1 - w) * (1 - 2 * ((1 - u) / (2 - u - w))) ≤ (1 - w) * (1 - 2 * (t0 * (1 - w) ^ n)) :=
    mul_le_mul_of_nonneg_left (by linarith) l0.le
  have bern : 1 - (1 + n) * w ≤ (1 - w) * (1 - w) ^ n := by
    have h := one_add_mul_self_le_rpow_one_add (s := -w) (by linarith) (p := 1 + n) (by linarith)
    rw [show 1 + -w = 1 - w by ring, rpow_add l0, rpow_one] at h
    linarith
  have z3 := mul_le_mul_of_nonneg_left bern (show 0 ≤ 2 * t0 by linarith)
  have fin : 0 ≤ w * (1 - 2 * (1 + n) * t0) := by
    refine mul_nonneg w0.le ?_
    have h := mul_le_mul_of_nonneg_left (t0q.trans qa) (show 0 ≤ 2 * (1 + n) by linarith)
    nlinarith [mul_nonneg n0.le n0.le]
  rw [← ht]
  linarith

/-! ## before the switch -/
lemma s05_K {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    exp (s05_g n) / 2 ≤ 0.5 - 1.25 * n + 4.4 * n ^ 2 ∧ 0.448 ≤ exp (s05_g n) / 2 := by
  have K4 : ∀ x : ℝ, x ≤ 0.05 → 0 < x → 0.448 ≤ exp (s05_g x) / 2 := by
    intro x x1 x0
    have := (s05_Kn x0 x1).2.1
    linarith [s05_g05']
  refine ⟨?_, K4 n n1 n0⟩
  have cg : ContinuousOn s05_g (Icc 0 0.05) := by
    unfold s05_g
    refine ContinuousOn.add (ContinuousOn.add (by fun_prop) Real.continuous_mul_log.continuousOn) ?_
    exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
  have dg : ∀ x ∈ Ioo (0:ℝ) 0.05, HasDerivAt s05_g (log 6 + log x - log (1 - x)) x := by
    intro x hx
    have x0 : x ≠ 0 := hx.1.ne'
    have y0 : 1 - x ≠ 0 := by linarith [hx.2]
    have h := (((hasDerivAt_id x).mul_const (log 6)).add (hasDerivAt_mul_log x0)).add
      ((hasDerivAt_mul_log y0).comp x ((hasDerivAt_id x).const_sub 1))
    refine h.congr_deriv ?_
    ring
  have cv : ConvexOn ℝ (Icc (0:ℝ) 0.05) fun x => exp (s05_g x) / 2 - 4.4 * x ^ 2 := by
    have c : ContinuousOn (fun x => exp (s05_g x) / 2 - 4.4 * x ^ 2) (Icc (0:ℝ) 0.05) :=
      (cg.rexp.div_const 2).sub (by fun_prop)
    have d1 : ∀ x ∈ Ioo (0:ℝ) 0.05, HasDerivAt (fun x => exp (s05_g x) / 2 - 4.4 * x ^ 2)
        (exp (s05_g x) / 2 * (log 6 + log x - log (1 - x)) - 8.8 * x) x := by
      intro x hx
      have h := ((dg x hx).exp.div_const 2).sub (((hasDerivAt_id x).pow 2).const_mul 4.4)
      refine h.congr_deriv ?_
      simp only [id]; push_cast; ring
    have d2 : ∀ x ∈ Ioo (0:ℝ) 0.05, HasDerivAt (fun x => exp (s05_g x) / 2 * (log 6 + log x - log (1 - x)) - 8.8 * x)
        (exp (s05_g x) / 2 * ((log 6 + log x - log (1 - x)) ^ 2 + (1 / x + 1 / (1 - x))) - 8.8) x := by
      intro x hx
      have x0 : x ≠ 0 := hx.1.ne'
      have y0 : 1 - x ≠ 0 := by linarith [hx.2]
      have L := ((hasDerivAt_log x0).const_add (log 6)).sub (((hasDerivAt_id x).const_sub 1).log y0)
      have h := (((dg x hx).exp.div_const 2).mul L).sub ((hasDerivAt_id x).const_mul 8.8)
      refine h.congr_deriv ?_
      simp only [id, Pi.sub_apply]; field_simp; ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => exp (s05_g x) / 2 * (log 6 + log x - log (1 - x)) - 8.8 * x)
      (f'' := fun x => exp (s05_g x) / 2 * ((log 6 + log x - log (1 - x)) ^ 2 + (1 / x + 1 / (1 - x))) - 8.8)
      (convex_Icc _ _) c (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢; exact (d1 x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx ⊢; exact (d2 x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have x0 := hx.1
      have x1 := hx.2
      have h1 : 20 ≤ 1 / x := by rw [le_div_iff₀ x0]; linarith
      have h2 : 1 ≤ 1 / (1 - x) := by rw [le_div_iff₀ (by linarith)]; linarith
      have h3 : 21 ≤ (log 6 + log x - log (1 - x)) ^ 2 + (1 / x + 1 / (1 - x)) := by
        linarith [sq_nonneg (log 6 + log x - log (1 - x))]
      have := mul_le_mul (K4 x x1.le x0) h3 (by norm_num) (by positivity)
      linarith
  have w1 : 0 ≤ 1 - n / 0.05 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact n1
  have w2 : 0 ≤ n / 0.05 := div_nonneg n0.le (by norm_num)
  have w3 : 1 - n / 0.05 + n / 0.05 = 1 := by ring
  have h := cv.2 (show (0:ℝ) ∈ Icc (0:ℝ) 0.05 from ⟨le_rfl, by norm_num⟩)
    (show (0.05:ℝ) ∈ Icc (0:ℝ) 0.05 from ⟨by norm_num, le_rfl⟩) w1 w2 w3
  simp only [smul_eq_mul] at h
  have e : (1 - n / 0.05) * 0 + n / 0.05 * 0.05 = n := by ring
  have e0 : exp (s05_g 0) = 1 := by
    unfold s05_g; simp
  rw [e, e0] at h
  have K5 : exp (s05_g 0.05) / 2 - 4.4 * 0.05 ^ 2 ≤ 0.4375 := by linarith [s05_g05]
  have := mul_le_mul_of_nonneg_left K5 w2
  have e2 : n / 0.05 * 0.4375 = 8.75 * n := by ring
  have e3 : (1 - n / 0.05) * (1 / 2 - 4.4 * 0 ^ 2) = 0.5 - 10 * n := by ring
  linarith

def s05_f (n N q : ℝ) : ℝ := q * (3 + 1.16 * n - 5 * n ^ 2 - 2 * q / N)

/-- `f` increases with slope at least `c` -/
lemma s05_fm {n N x y : ℝ} (N1 : 0 < N) (xy : x ≤ y) {c : ℝ}
    (h : c ≤ 3 + 1.16 * n - 5 * n ^ 2 - 4 * y / N) : c * (y - x) ≤ s05_f n N y - s05_f n N x := by
  have e : s05_f n N y - s05_f n N x = (y - x) * (3 + 1.16 * n - 5 * n ^ 2 - 2 * (x + y) / N) := by
    unfold s05_f; ring
  have h2 : 2 * (x + y) / N ≤ 4 * y / N := div_le_div_of_nonneg_right (by linarith) N1.le
  rw [e, mul_comm c]
  exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 xy)

lemma s05_2n {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    1 ≤ (2:ℝ) ^ n ∧ (2:ℝ) ^ n ≤ 1.036 ∧ 1 - 0.694 * n ≤ 1 / (2:ℝ) ^ n := by
  have l := s05_l2
  refine ⟨one_le_rpow one_le_two n0.le, ?_, ?_⟩
  · rw [rpow_def_of_pos two_pos]
    have h : exp (log 2 * n) ≤ exp 0.03466 := by
      refine exp_le_exp.2 ?_
      have := mul_le_mul l.2.le n1 n0.le (by norm_num : (0:ℝ) ≤ 0.6931472)
      linarith
    refine h.trans ?_
    have h2 := exp_bound' (x := 0.03466) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢; linarith
  · rw [one_div, ← rpow_neg zero_le_two, rpow_def_of_pos two_pos]
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_right l.2.le n0.le
    linarith

/-- `f_{2^n}(K(n)) < 1 - .32 n` -/
lemma s05_fK {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    s05_f n (2 ^ n) (exp (s05_g n) / 2) < 1 - 0.32 * n := by
  obtain ⟨K1, K2⟩ := s05_K n0 n1
  obtain ⟨N1, N2, N3⟩ := s05_2n n0 n1
  have N0 : (0:ℝ) < 2 ^ n := by linarith
  obtain ⟨K, hK⟩ : ∃ y, y = exp (s05_g n) / 2 := ⟨_, rfl⟩
  rw [← hK] at K1 K2 ⊢
  obtain ⟨q1, hq⟩ : ∃ y, y = 0.5 - 1.03 * n := ⟨_, rfl⟩
  have Kq : K ≤ q1 - 4.4 * n * (0.05 - n) := by rw [hq]; linarith
  have Kq1 : K ≤ q1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4.4) n0.le) (sub_nonneg.2 n1)
    linarith
  have slope : 1 ≤ 3 + 1.16 * n - 5 * n ^ 2 - 4 * q1 / 2 ^ n := by
    have h : 4 * q1 / 2 ^ n ≤ 4 * q1 := div_le_self (by linarith) N1
    have := mul_le_mul_of_nonneg_left n1 n0.le
    linarith
  have m := s05_fm (n := n) (x := K) N0 Kq1 slope
  have v : s05_f n (2 ^ n) q1 ≤ 1 - 0.103 * n - 7.24 * n ^ 2 + 6.63 * n ^ 3 := by
    have e : s05_f n (2 ^ n) q1 = q1 * (3 + 1.16 * n - 5 * n ^ 2) - 2 * q1 ^ 2 * (1 / 2 ^ n) := by
      unfold s05_f; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left N3 (show 0 ≤ 2 * q1 ^ 2 by positivity)
    rw [hq] at this ⊢
    nlinarith [mul_nonneg (mul_nonneg n0.le n0.le) n0.le, mul_nonneg n0.le n0.le]
  have n2 := mul_pos n0 n0
  have n3 := mul_le_mul_of_nonneg_left n1 n2.le
  linarith

/-- `Θ` through the coefficient bounds -/
lemma s05_Th {a b q P u w N : ℝ} (hb : 0 < b) (ha : 0.95 ≤ a) (a1 : a < 1) (bn : b < 1 - a) (q0 : 0 < q) (P0 : 0 ≤ P)
    (u1 : u < 1) (wu : w ≤ u) (w0 : 0 < w) (z : (u - w) / (2 - (u - w)) ≤ 1 - 2 * (q / N)) :
    q * Kj a (u - w) + P * Kj b (-(a - b)) ≤ s05_f (1 - a) N q + (3.6 * (1 - a) - 1.6 * (1 - a) ^ 2) * P := by
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have ea : a = 1 - n := by linarith
  have Ka := (s05_Ka2 (k := u - w) n0 n1 (by linarith) (by linarith)).1
  have Kb := ps_Kb_common (n := n) (b := b) hb (by linarith) (by linarith)
  rw [← ea] at Ka
  rw [show -(1 - n - b) = -(a - b) by rw [ea]] at Kb
  rw [← hn]
  have h1 := mul_le_mul_of_nonneg_left (Ka.trans (add_le_add le_rfl z)) q0.le
  have h2 := mul_le_mul_of_nonneg_left Kb P0
  have e : s05_f n N q = q * (2 + 1.16 * n - 5 * n ^ 2 + (1 - 2 * (q / N))) := by unfold s05_f; ring
  rw [e]
  linarith

/-- the ceiling `q ≤ K(n)` -/
lemma s05_qK {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) (t : ℝ) :
    Qp a b (dens φ) t ≤ exp (s05_g (1 - a)) / 2 ∧ Qp a b (dens φ) t ≤ 0.5 := by
  have Q1 := (adm hb hab hs p t).Q1
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have ea : a = 1 - n := by linarith
  have eK : (6 * n) ^ n * a ^ a / 2 = exp (s05_g n) / 2 := by rw [ea, s05_Kexp n0 (by linarith)]
  rw [← hn] at Q1 ⊢
  rw [eK] at Q1
  refine ⟨Q1, Q1.trans ((s05_K n0 n1).1.trans ?_)⟩
  have := mul_le_mul_of_nonneg_left n1 n0.le
  linarith

set_option maxHeartbeats 400000 in
/-- `Θ < 1` on every profile point -/
lemma s05_theta {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) (t : ℝ) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) < 1 := by
  have H := adm hb hab hs p t
  have asc := s05_ascent_end hb hab hs ha p t
  have wl := ps_wlow hb hab hs p t
  have z := s05_I2 hb hab hs ha p t
  have Kc := fun x => (s05_qK hb hab hs ha p x).1
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have a1 : a < 1 := by linarith
  have M := (s05_M n0 n1 hb bn.le).2
  rw [← hn] at z asc Kc
  have Th := s05_Th hb ha a1 (by linarith : b < 1 - a) H.Q0 H.P0.le H.u1 H.wu H.w0 z
  rw [← hn] at Th
  have Q0 := H.Q0
  have P0 := H.P0
  obtain ⟨P, hP⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ z, z = exp (s05_g n) / 2 := ⟨_, rfl⟩
  obtain ⟨N1, N2, _⟩ := s05_2n n0 n1
  have N0 : (0:ℝ) < 2 ^ n := by linarith
  obtain ⟨KK1, KK2⟩ := s05_K n0 n1
  rw [← hK] at KK1 KK2 Kc
  rw [← hP, ← hq] at Th ⊢
  rw [← hP] at P0 wl asc
  rw [← hq] at Q0
  rw [← hw] at wl
  have qK : q ≤ K := hq ▸ Kc t
  have P606 : P < 0.606 := lt_of_lt_of_le asc.1 (by linarith)
  have K5 : K ≤ 0.5 := by
    have := mul_le_mul_of_nonneg_left n1 n0.le
    linarith
  have fK := s05_fK n0 n1
  rw [← hK] at fK
  have Kb : (3.6 * n - 1.6 * n ^ 2) * P ≤ 3.71 * n * P :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg n]) P0.le
  have slope : ∀ y, y ≤ K → 1 ≤ 3 + 1.16 * n - 5 * n ^ 2 - 4 * y / 2 ^ n := by
    intro y yK
    have h : 4 * y / 2 ^ n ≤ 4 * K / 2 ^ n := div_le_div_of_nonneg_right (by linarith) N0.le
    have h2 : 4 * K / 2 ^ n ≤ 4 * K := div_le_self (by linarith) N1
    have := mul_le_mul_of_nonneg_left n1 n0.le
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = P - 0.20 * n := ⟨_, rfl⟩
  have zw : z ≤ w := by
    have h : b / (2 * exp 1 * (1 - b)) ≤ 0.20 * n := by
      have e1 := exp_one_gt_d9
      have m : 5 ≤ 2 * exp 1 * (1 - b) := by
        have := mul_le_mul (show 5.4 ≤ 2 * exp 1 by linarith) (show 0.95 ≤ 1 - b by linarith) (by norm_num)
          (by positivity : (0:ℝ) ≤ 2 * exp 1)
        linarith
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 0.20 * n by positivity)
      linarith
    linarith
  rcases le_or_gt z n with c | c
  · have m := s05_fm (n := n) (x := q) N0 qK (slope K le_rfl)
    have h : 3.71 * n * P ≤ 3.71 * n * (1.2 * n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left n1 n0.le
    linarith
  obtain ⟨D, hD⟩ : ∃ y, y = z - n - n * log (z / n) := ⟨_, rfl⟩
  have z0 : 0 < z := n0.trans c
  have nlz : 0 ≤ n * log (z / n) := mul_nonneg n0.le (log_nonneg (by rw [le_div_iff₀ n0]; linarith))
  have D0 : 0 ≤ D := by
    have h := log_le_sub_one_of_pos (div_pos z0 n0)
    have := mul_le_mul_of_nonneg_left h n0.le
    have e : n * (z / n - 1) = z - n := by field_simp
    linarith
  have D6 : D ≤ 0.606 := by linarith
  have qD : q ≤ K * exp (-D) := by
    have wn : n < w := c.trans_le zw
    have h := ps_ceiling (K := K) hb hab hs p t (by rw [← hn, ← hw]; exact wn) (Kc _)
    rw [← hn, ← hw, ← hq] at h
    refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith))
    have w00 : 0 < w := n0.trans wn
    have l := log_le_sub_one_of_pos (div_pos w00 z0)
    rw [log_div w00.ne' z0.ne'] at l
    have e1 : log (w / n) = log w - log n := log_div w00.ne' n0.ne'
    have e2 : log (z / n) = log z - log n := log_div z0.ne' n0.ne'
    have h2 := mul_le_mul_of_nonneg_left l n0.le
    have h3 : n * (w / z - 1) ≤ w - z := by
      have e : n * (w / z - 1) = n / z * (w - z) := by field_simp
      rw [e]
      exact mul_le_of_le_one_left (by linarith) ((div_le_one z0).2 c.le)
    rw [hD, e1, e2]
    linarith
  have ex : 0.74 * D ≤ 1 - exp (-D) := by
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-0.606:ℝ)) (show 0 ≤ 1 - D / 0.606 by
      rw [sub_nonneg, div_le_one (by norm_num)]; exact D6) (show 0 ≤ D / 0.606 from div_nonneg D0 (by norm_num))
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    have e : D / 0.606 * -0.606 = -D := by ring
    rw [e] at h
    have e6 : exp (-0.606) ≤ 0.5515 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have h2 := sum_le_exp_of_nonneg (x := 0.606) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢; linarith
    have := mul_le_mul_of_nonneg_left e6 (show 0 ≤ D / 0.606 from div_nonneg D0 (by norm_num))
    have e2 : D / 0.606 * 0.5515 = D * (0.5515 / 0.606) := by ring
    have : D * (0.5515 / 0.606) ≤ D * 0.91007 := mul_le_mul_of_nonneg_left (by norm_num) D0
    have e3 : D / 0.606 = D * (1 / 0.606) := by ring
    have : D * 1.65 ≤ D * (1 / 0.606) := mul_le_mul_of_nonneg_left (by norm_num) D0
    linarith
  have fq : s05_f n (2 ^ n) q ≤ s05_f n (2 ^ n) K - 0.33 * D := by
    have qe : K * exp (-D) ≤ K :=
      mul_le_of_le_one_right (by linarith) (exp_le_one_iff.2 (by linarith))
    have m1 := s05_fm (n := n) (x := q) N0 qD (slope _ qe)
    have m2 := s05_fm (n := n) (x := K * exp (-D)) N0 qe (slope K le_rfl)
    have h := mul_le_mul KK2 ex (by positivity) (by linarith : 0 ≤ K)
    linarith
  -- the maximum in `P`
  have last : 3.71 * n * P - 0.33 * D ≤ 0.312 * n := by
    obtain ⟨c', hc⟩ : ∃ y, y = 3.71 * n := ⟨_, rfl⟩
    have c0 : 0 ≤ c' := by linarith
    have c1 : c' ≤ 0.1855 := by linarith
    have d0 : 0 < 0.33 - c' := by linarith
    have l := log_le_sub_one_of_pos (show 0 < z * (0.33 - c') / (0.33 * n) by positivity)
    have e : log (z * (0.33 - c') / (0.33 * n)) = log (z / n) - log (0.33 / (0.33 - c')) := by
      rw [← log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have L : log (0.33 / (0.33 - c')) ≤ 0.83 := by
      have h : 0.33 / (0.33 - c') ≤ 2.29 := by rw [div_le_iff₀ d0]; linarith
      refine (log_le_log (div_pos (by norm_num) d0) h).trans ?_
      rw [log_le_iff_le_exp (by norm_num)]
      have h2 := sum_le_exp_of_nonneg (x := 0.83) (by norm_num) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢; linarith
    rw [e] at l
    have h2 := mul_le_mul_of_nonneg_left l (show 0 ≤ 0.33 * n by positivity)
    have e2 : 0.33 * n * (z * (0.33 - c') / (0.33 * n) - 1) = z * (0.33 - c') - 0.33 * n := by field_simp
    have h3 := mul_le_mul_of_nonneg_left L (show 0 ≤ 0.33 * n by positivity)
    have eP : P = z + 0.20 * n := by linarith
    rw [← hc, eP, hD]
    have h4 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 0.2 * n by positivity)
    nlinarith
  linarith

/-! ## SECOND-MOMENT-START -/
set_option maxHeartbeats 400000 in
lemma s05_start {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) :
    ∃ T0, 0.048 < Pp a b (dens φ) T0 ∧ ∀ t ≤ T0, sl a (dens φ) t - sl b (dens φ) t ≤ 2 * Pp a b (dens φ) t := by
  have b05 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have P := p.wp
  have i1 : HasMom (dens φ) (1 + a) := ad_mom hb hab hs P (by linarith) (by linarith)
  have M0 : 0 < Mom (dens φ) (1 + a) := by
    unfold Mom
    rw [integral_pos_iff_support_of_nonneg_ae (P.pos.mono fun x hx => (rpow_pos_of_pos hx _).le) i1]
    refine pos_iff_ne_zero.2 fun h => P.ne (Measure.measure_univ_eq_zero.1 ?_)
    refine measure_mono_null (fun x _ => ?_) (measure_union_null h (ae_iff.1 P.pos))
    by_cases hx : 0 < x
    · exact Or.inl (rpow_pos_of_pos hx _).ne'
    · exact Or.inr hx
  obtain ⟨κ, hκ⟩ : ∃ y, y = Mom (dens φ) (1 + a) ^ (1 - b)⁻¹ := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ rpow_pos_of_pos M0 _
  obtain ⟨c, hc'⟩ : ∃ y, y = log κ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ f : ℝ → ℝ, f = fun x => κ ^ (a + b + 1) * φ (κ * x) := ⟨_, rfl⟩
  have e : dil a b κ (dens φ) = dens ψ := by rw [hψ]; exact pair_dil_dens κ0 p.meas
  have mψ : Measurable ψ := by
    rw [hψ]; exact measurable_const.mul (p.meas.comp (measurable_const_mul κ))
  have wpψ : WP a b (dens ψ) := e ▸ dil_wp κ0 P
  have nrm : Mom (dens ψ) (1 + a) = 1 := by
    rw [← e, dil_mom κ0 P, show a + b - (1 + a) = -(1 - b) by ring, rpow_neg κ0.le, hκ,
      rpow_inv_rpow M0.le m0.ne', inv_mul_cancel₀ M0.ne']
  have ex : ∀ t, exp (t + c) / κ = exp t := fun t => by
    rw [exp_add, hc', exp_log κ0, mul_div_cancel_right₀ _ κ0.ne']
  have kk : ∀ t i j : ℝ, i + j = a + b → exp (-(i * (t + c))) * κ ^ (a + b - j) = exp (-(i * t)) := fun t i j h => by
    rw [rpow_def_of_pos κ0, ← hc', ← exp_add, ← h]; congr 1; ring
  have P1 : ∀ t, Pp a b (dens φ) t = Pp a b (dens ψ) (t + c) := fun t => by
    unfold Pp; rw [← e, pair_Tr_dil κ0 P.pos, ex, ← mul_assoc, kk t b a (by ring)]
  have S : ∀ j t, sl j (dens φ) t = sl j (dens ψ) (t + c) := fun j t => by
    unfold sl
    rw [← e, pair_Tr_dil κ0 P.pos, pair_Td_dil κ0 P.pos, ex]
    have h : exp (t + c) = exp t * κ := by rw [exp_add, hc', exp_log κ0]
    have := (rpow_pos_of_pos κ0 (a + b - j)).ne'
    have := κ0.ne'
    rw [h]
    congr 1
    field_simp
  -- `6^{1/m} < 7`
  obtain ⟨X, hX⟩ : ∃ y, y = (6:ℝ) ^ (1 / (1 - b)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ rpow_pos_of_pos (by norm_num) _
  have X7 : X ≤ 7 := by
    have h : X ≤ (6:ℝ) ^ (20 / 19 : ℝ) := by
      rw [hX]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [div_le_iff₀ m0]; linarith
    refine h.trans ?_
    have e6 : (6:ℝ) ^ (20 / 19 : ℝ) = ((6:ℝ) ^ (20:ℕ)) ^ ((19:ℕ):ℝ)⁻¹ := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    rw [e6, rpow_inv_le_iff_of_pos (by positivity) (by norm_num) (by norm_num), rpow_natCast]
    norm_num
  have l07 : exp (log 0.07) = 0.07 := exp_log (by norm_num)
  refine ⟨log 0.07 - c, ?_, fun t ht => ?_⟩
  · rw [P1, sub_add_cancel]
    have h := (start hb hab hs mψ wpψ nrm (log 0.07)).1
    rw [l07, ← hX] at h
    obtain ⟨Q, hQ⟩ : ∃ y, y = Pp a b (dens ψ) (log 0.07) := ⟨_, rfl⟩
    rw [← hQ] at h ⊢
    have eb : exp (b * log 0.07) ≤ 1 := by
      rw [exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hb.le (log_nonpos (by norm_num) (by norm_num))
    have x0 : 0 ≤ 0.07 * X := by positivity
    have x1 : 0.07 * X ≤ 0.49 := by linarith
    have ch : 0.07 * X - (0.07 * X) ^ 2 / 2 ≤ 1 - exp (-(0.07 * X)) := by
      have h3 : exp (-(0.07 * X)) ≤ 1 - 0.07 * X + (0.07 * X) ^ 2 / 2 := by
        have q := quadratic_le_exp_of_nonneg x0
        have p0 : 0 < 1 - 0.07 * X + (0.07 * X) ^ 2 / 2 := by nlinarith
        rw [exp_neg, inv_le_comm₀ (exp_pos _) p0]
        refine le_trans ?_ q
        rw [inv_eq_one_div, div_le_iff₀ p0]
        nlinarith [pow_nonneg x0 4]
      linarith
    have Q0 : 0 < Q := by rw [hQ]; exact mul_pos (exp_pos _) (ra_tr_pos wpψ (exp_pos _) (ad_mom hb hab hs wpψ (by linarith) (by linarith)))
    have h4 : Q * exp (b * log 0.07) * X ≤ Q * X := by
      have := mul_le_mul_of_nonneg_left eb (mul_nonneg Q0.le X0.le)
      linarith
    have h5 := ch.trans (h.trans h4)
    have h6 : (0.07 - 0.0049 * X / 2) * X ≤ Q * X := by linarith
    have h7 := le_of_mul_le_mul_right h6 X0
    linarith
  · have tc : t + c ≤ log 0.07 := by linarith
    rw [S, S, P1]
    have h := (start hb hab hs mψ wpψ nrm (t + c)).2
    have A := adm hb hab hs p t
    have w0 : 0 < sl b (dens ψ) (t + c) := S b t ▸ A.w0
    have w1 : sl b (dens ψ) (t + c) ≤ 1 := by
      have := A.wu
      have := A.u1
      rw [← S]; linarith
    have Q0 : 0 < Pp a b (dens ψ) (t + c) := P1 t ▸ A.P0
    have le : 6 ^ (b / (1 - b)) * exp (b * (t + c)) ≤ 1 := by
      have e1 : (6:ℝ) ^ (b / (1 - b)) = X ^ b := by
        rw [hX, ← rpow_mul (by norm_num)]; congr 1; ring
      have e2 : exp (b * (t + c)) = exp (t + c) ^ b := by rw [mul_comm, exp_mul]
      rw [e1, e2, ← mul_rpow X0.le (exp_pos _).le]
      refine rpow_le_one (mul_nonneg X0.le (exp_pos _).le) ?_ hb.le
      have : exp (t + c) ≤ 0.07 := l07 ▸ exp_le_exp.2 tc
      have := mul_le_mul X7 this (exp_pos _).le (by norm_num)
      linarith
    refine h.trans ?_
    obtain ⟨Q, hQ⟩ : ∃ y, y = Pp a b (dens ψ) (t + c) := ⟨_, rfl⟩
    rw [← hQ] at Q0 ⊢
    have h1 := mul_le_mul_of_nonneg_right le Q0.le
    have h2 : 2 * (1 - sl b (dens ψ) (t + c)) ≤ 2 := by linarith
    refine (mul_le_mul h2 h1 (mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) (exp_pos _).le) Q0.le)
      (by norm_num)).trans_eq (by ring)

/-! ## before the switch -/
lemma s05_before {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {T0 t₁ : ℝ} (st : ∀ t ≤ T0, sl a (dens φ) t - sl b (dens φ) t ≤ 2 * Pp a b (dens φ) t)
    (h : ∀ r ∈ Icc T0 t₁, (1 - a) / 1.17 ≤ Pp a b (dens φ) r) (t : ℝ) (ht : t ≤ t₁) :
    0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
    (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a) * (sl a (dens φ) t - sl b (dens φ) t) <
      (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)) := by
  have Th := s05_theta hb hab hs ha p t
  refine ⟨by linarith, ?_⟩
  have H := adm hb hab hs p t
  have a1 : a < 1 := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have A := s05_A ha a1 H.Q0
  have B := s05_Bc hb b05 H.P0.le
  have z := s05_I2 hb hab hs ha p t
  have q5 := (s05_qK hb hab hs ha p t).2
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have st' := st t
  have h' := h t
  rw [← hn] at A z h'
  have Q0 := H.Q0
  have P0 := H.P0
  have k0 : 0 ≤ sl a (dens φ) t - sl b (dens φ) t := by linarith [H.wu]
  have k2 : sl a (dens φ) t - sl b (dens φ) t < 2 := by linarith [H.u1, H.w0]
  obtain ⟨P, hP⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ z, z = sl a (dens φ) t - sl b (dens φ) t := ⟨_, rfl⟩
  rw [← hk] at k0 k2 z st' ⊢
  rw [← hq] at A Q0 z q5
  rw [← hP] at B P0 st' h' ⊢
  rw [← hq]
  obtain ⟨A0, Au⟩ := A
  obtain ⟨Aa, hA⟩ : ∃ z, z = (1 - a ^ 2) * q / Gamma (2 - a) := ⟨_, rfl⟩
  obtain ⟨Bb, hB⟩ : ∃ z, z = (1 - b ^ 2) * P / Gamma (2 - b) := ⟨_, rfl⟩
  rw [← hA] at A0 Au ⊢
  rw [← hB] at B ⊢
  have d9 : 0.9 ≤ a - b := by linarith
  have dB : 0.9 * P ≤ (a - b) * Bb := mul_le_mul d9 B P0.le (by linarith)
  rcases le_total t T0 with c | c
  · have kP := st' c
    have As : Aa ≤ 0.0502 := by
      have := mul_le_mul (show 2.004 * n ≤ 0.1002 by linarith) q5 Q0.le (by norm_num)
      linarith
    have h1 := mul_le_mul As kP k0 (by norm_num : (0:ℝ) ≤ 0.0502)
    linarith
  · have Pp' := h' ⟨c, ht⟩
    obtain ⟨N1, N2, _⟩ := s05_2n n0 n1
    have N0 : (0:ℝ) < 2 ^ n := by linarith
    obtain ⟨x, hx⟩ : ∃ y, y = q / 2 ^ n := ⟨_, rfl⟩
    rw [← hx] at z
    have x0 : 0 < x := hx ▸ div_pos Q0 N0
    have kx : k ≤ 1 - x := by
      rw [div_le_iff₀ (by linarith)] at z
      have x1 : x ≤ 0.5 := by
        rw [hx, div_le_iff₀ N0]
        linarith
      by_contra c'
      have := mul_le_mul_of_nonneg_right (not_le.1 c').le (show 0 ≤ 2 - 2 * x by linarith)
      have := mul_nonneg x0.le x0.le
      nlinarith
    have qx : q = x * 2 ^ n := by rw [hx, div_mul_cancel₀ _ N0.ne']
    have qk : q * k ≤ 0.259 := by
      have h1 := mul_le_mul_of_nonneg_left kx Q0.le
      have h2 : q * (1 - x) = x * (1 - x) * 2 ^ n := by rw [qx]; ring
      have h3 : x * (1 - x) ≤ 0.25 := by nlinarith [sq_nonneg (x - 0.5)]
      have h4 := mul_le_mul h3 N2 N0.le (by norm_num : (0:ℝ) ≤ 0.25)
      linarith
    have h1 := mul_le_mul_of_nonneg_right Au k0
    have h2 := mul_le_mul_of_nonneg_left qk (show 0 ≤ 2.004 * n by positivity)
    have h3 : n / 1.17 ≤ P := Pp'
    rw [div_le_iff₀ (by norm_num)] at h3
    linarith
end
end Smol1
