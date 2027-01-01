import Pos.R7P6
/-! R7, paper section 3: the pieces in `q`, and the sign for `z ≥ .40`. -/
open Real Set
namespace Smol1
noncomputable section

/-- tangent and chord lower bounds on one piece, `j = .40` -/
lemma r7_pc4 {q q0 q1 σ tp K T0 T1 H0 H1 : ℝ} (qp : 0 < q) (x1 : q ≤ 0.48) (a0 : 0 ≤ q0) (a1 : 0 ≤ q1)
    (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (e : q = (1 - σ) * q0 + σ * q1) (tp2 : 0.2 ≤ tp) (K0 : 0 ≤ K)
    (hK : K ^ 5 * tp ^ 2 ≤ 1) (h0 : T0 ≤ K * (1 - 0.4 * (q0 - tp) / tp)) (h1 : T1 ≤ K * (1 - 0.4 * (q1 - tp) / tp))
    (H00 : 0 ≤ H0) (H10 : 0 ≤ H1) (k0 : H0 ^ 5 ≤ q0 ^ 3) (k1 : H1 ^ 5 ≤ q1 ^ 3) :
    (1 - σ) * T0 + σ * T1 ≤ q ^ (-0.4 : ℝ) ∧ (1 - σ) * H0 + σ * H1 ≤ q ^ (1 - 0.4 : ℝ) := by
  have tp0 : 0 < tp := by linarith
  refine ⟨r7_Tpc qp tp0 (by norm_num) (r7_K tp0 K0 5 2 (by norm_num) (by norm_num) hK) ?_ s0 s1 e h0 h1,
    r7_chordH (by norm_num) (by norm_num) a0 a1 s0 s1 e (r7_H4 a0 H00 k0) (r7_H4 a1 H10 k1)⟩
  rw [sub_nonneg, div_le_one tp0]; linarith

lemma r7_pc5 {q q0 q1 σ tp K T0 T1 H0 H1 : ℝ} (qp : 0 < q) (x1 : q ≤ 0.48) (a0 : 0 ≤ q0) (a1 : 0 ≤ q1)
    (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (e : q = (1 - σ) * q0 + σ * q1) (tp2 : 0.2 ≤ tp) (K0 : 0 ≤ K)
    (hK : K ^ 2 * tp ^ 1 ≤ 1) (h0 : T0 ≤ K * (1 - 0.5 * (q0 - tp) / tp)) (h1 : T1 ≤ K * (1 - 0.5 * (q1 - tp) / tp))
    (H00 : 0 ≤ H0) (H10 : 0 ≤ H1) (k0 : H0 ^ 2 ≤ q0) (k1 : H1 ^ 2 ≤ q1) :
    (1 - σ) * T0 + σ * T1 ≤ q ^ (-0.5 : ℝ) ∧ (1 - σ) * H0 + σ * H1 ≤ q ^ (1 - 0.5 : ℝ) := by
  have tp0 : 0 < tp := by linarith
  refine ⟨r7_Tpc qp tp0 (by norm_num) (r7_K tp0 K0 2 1 (by norm_num) (by norm_num) hK) ?_ s0 s1 e h0 h1,
    r7_chordH (by norm_num) (by norm_num) a0 a1 s0 s1 e (r7_H5 a0 H00 k0) (r7_H5 a1 H10 k1)⟩
  rw [sub_nonneg, div_le_one tp0]; linarith

/-- the two lower bounds for `t` used for `z ≤ .50` -/
lemma r7_tlin {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ) (z0 : 0.4 ≤ d / a) (z1 : d / a ≤ 0.5) :
    1.24 * q ≤ r7T a d q := by
  have a0 : 0 < a := by linarith [h.a0]
  have d2 : 0.22 ≤ d := by rw [le_div_iff₀ a0] at z0; linarith [h.a0]
  have d3 : d ≤ 0.3 := by rw [div_le_iff₀ a0] at z1; linarith [h.a1]
  have n0 : 0 < 1 - a := by linarith [h.a1]
  refine r7_Tlin (c := 4 / 7) h ?_ (by linarith) (by norm_num)
  rw [le_div_iff₀ (by linarith)]; linarith [h.a1]

lemma r7_tlin' {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ) (z0 : 0.5 ≤ d / a) :
    1.11 * q ≤ r7T a d q := by
  have a0 : 0 < a := by linarith [h.a0]
  have d2 : 0.275 ≤ d := by rw [le_div_iff₀ a0] at z0; linarith [h.a0]
  have n0 : 0 < 1 - a := by linarith [h.a1]
  refine r7_Tlin (c := 0.5) h ?_ (by linarith) (by norm_num)
  rw [le_div_iff₀ (by linarith [h.d0])]; linarith [h.dn]

/-- section 3 and 2, `.40 ≤ z ≤ .50`, `ξ = .20` -/
theorem r7_sign_lo20 {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.4 ≤ d / a) (z1 : d / a ≤ 0.5) :
    ∀ η : ℝ, η = 0 ∨ η = 1.19 → 0 < r7E 0.7 a d q S M G r w g τ 0.2 η := by
  have q0 := h.q0
  have w0 := h.w0
  have lin := r7_tlin h z0 z1
  rcases le_total q 0.1 with c1 | c1
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0) (q1 := 0.1) (by norm_num) q0.le c1
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.2) (K := 1.9036) (T0 := 2.66) (T1 := 2.28) (H0 := 0) (H1 := 0.19) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
    have c4 := r7_t34 (t0 := 0) (t1 := 0.183) (by norm_num) (by norm_num) s0 s1 e le_rfl (by norm_num)
      (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0 + σ * 0.183 := by linarith
    have tT := r7_T34 h z1 z0 t0 c4
    have L := r7_z1 w0
    have R := r7_r1 w0
    exact r7_lo (qm := 0.2) (N := 0.229) h hM z0 z1 (by norm_num) (by norm_num) (by linarith) (by norm_num)
      (fun s a b => r7_N2 q0 (by linarith) a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.52) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1.1) (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.75)
      (r7_s2_1 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)
  rcases le_total q 0.2 with c2 | c2
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.1) (q1 := 0.2) (by norm_num) c1 c2
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.2) (K := 1.9036) (T0 := 2.28) (T1 := 1.9) (H0 := 0.19) (H1 := 0.38) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c4 := r7_t34 (t0 := 0.183) (t1 := 0.308) (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.183 + σ * 0.308 := by linarith
    have tT := r7_T34 h z1 z0 t0 c4
    have L := r7_r2 w0
    have R := r7_r3 w0
    exact r7_lo (qm := 0.2) (N := 0.229) h hM z0 z1 (by norm_num) (by norm_num) c2 (by norm_num)
      (fun s a b => r7_N2 q0 c2 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.52) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.85) (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.75)
      (r7_s2_1 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)
  rcases le_total q 0.32 with c3 | c3
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.2) (q1 := 0.32) (by norm_num) c2 c3
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.25) (K := 1.741) (T0 := 1.88) (T1 := 1.545) (H0 := 0.38) (H1 := 0.504) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c4 := r7_t34 (t0 := 0.308) (t1 := 0.438) (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.308 + σ * 0.438 := by linarith
    have tT := r7_T34 h z1 z0 t0 c4
    have L := r7_r4 w0
    have R := r7_r5 w0
    exact r7_lo (qm := 0.32) (N := 0.304) h hM z0 z1 (by norm_num) (by norm_num) c3 (by norm_num)
      (fun s a b => r7_N3 q0 c3 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.45) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.32) (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.75)
      (r7_s2_1 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.32) (q1 := 0.48) (by norm_num) c3 h.q1
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.36) (K := 1.5047) (T0 := 1.57) (T1 := 1.3) (H0 := 0.504) (H1 := 0.643) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.3968 + σ * 0.5952 := by linarith
    have tT : (1 - σ) * 0.3968 + σ * 0.5952 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_r6 w0
    have R := r7_r7 w0
    exact r7_lo (qm := 0.48) (N := 0.39) h hM z0 z1 (by norm_num) (by norm_num) h.q1 le_rfl
      (fun s a b => r7_N4 q0 h.q1 a b) (by norm_num) le_rfl (by norm_num : (0:ℝ) < 0.1) (by norm_num)
      le_rfl (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.75)
      (r7_s2_1 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith [h.q1]) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)

/-- `.40 ≤ z ≤ .50`, `ξ = .99` -/
theorem r7_sign_lo99 {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.4 ≤ d / a) (z1 : d / a ≤ 0.5) :
    ∀ η : ℝ, η = 0 ∨ η = 1.19 → 0 < r7E 0.7 a d q S M G r w g τ 0.99 η := by
  have q0 := h.q0
  have w0 := h.w0
  have lin := r7_tlin h z0 z1
  rcases le_total q 0.2 with c2 | c2
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0) (q1 := 0.2) (by norm_num) q0.le c2
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.2) (K := 1.9036) (T0 := 2.66) (T1 := 1.9) (H0 := 0) (H1 := 0.38) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
    have c4 := r7_t34 (t0 := 0) (t1 := 0.308) (by norm_num) (by norm_num) s0 s1 e le_rfl (by norm_num)
      (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0 + σ * 0.308 := by linarith
    have tT := r7_T34 h z1 z0 t0 c4
    have L := r7_z2 w0
    have R := r7_r8 w0
    exact r7_lo (qm := 0.2) (N := 0.229) h hM z0 z1 (by norm_num) le_rfl c2 (by norm_num)
      (fun s a b => r7_N2 q0 c2 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.44) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.75) (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.94)
      (r7_s2_2 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)
  rcases le_total q 0.32 with c3 | c3
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.2) (q1 := 0.32) (by norm_num) c2 c3
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.25) (K := 1.741) (T0 := 1.88) (T1 := 1.545) (H0 := 0.38) (H1 := 0.504) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c4 := r7_t34 (t0 := 0.308) (t1 := 0.438) (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.308 + σ * 0.438 := by linarith
    have tT := r7_T34 h z1 z0 t0 c4
    have L := r7_r9 w0
    have R := r7_r10 w0
    exact r7_lo (qm := 0.32) (N := 0.304) h hM z0 z1 (by norm_num) le_rfl c3 (by norm_num)
      (fun s a b => r7_N3 q0 c3 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.34) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.15) (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.94)
      (r7_s2_2 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.32) (q1 := 0.48) (by norm_num) c3 h.q1
    obtain ⟨hT, hH⟩ := r7_pc4 (tp := 0.36) (K := 1.5047) (T0 := 1.57) (T1 := 1.3) (H0 := 0.504) (H1 := 0.643) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.3968 + σ * 0.5952 := by linarith
    have tT : (1 - σ) * 0.3968 + σ * 0.5952 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_r11 w0
    have R := r7_r12 w0
    exact r7_lo (qm := 0.48) (N := 0.39) h hM z0 z1 (by norm_num) le_rfl h.q1 le_rfl
      (fun s a b => r7_N4 q0 h.q1 a b) (by norm_num) le_rfl (by norm_num : (0:ℝ) < 0.1) (by norm_num)
      le_rfl (by norm_num) (by norm_num) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.94)
      (r7_s2_2 z1 w0 t0 (rpow_le_rpow_of_exponent_ge q0 (by linarith [h.q1]) (by linarith)))
      (r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl) (r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl)

lemma r7_d0 {s ξ : ℝ} (h : s - 0.36 - ξ ≤ 0) : 0.125 * max (s - 0.36 - ξ) 0 = 0 := by
  rw [max_eq_right h, mul_zero]

/-- `z ≥ .50`, `ξ = .20` -/
theorem r7_sign_hi20 {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.5 ≤ d / a) :
    ∀ η : ℝ, η = 0 ∨ η = 1.19 → 0 < r7E 0.7 a d q S M G r w g τ 0.2 η := by
  have q0 := h.q0
  have w0 := h.w0
  have w1 := h.w1
  have lin := r7_tlin' h z0
  rcases le_total q 0.2 with c2 | c2
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0) (q1 := 0.2) (by norm_num) q0.le c2
    obtain ⟨hT, hH⟩ := r7_pc5 (tp := 0.2) (K := 2.236) (T0 := 3.35) (T1 := 2.23) (H0 := 0) (H1 := 0.447) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0 + σ * 0.222 := by linarith
    have tT : (1 - σ) * 0 + σ * 0.222 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_z3 w0
    have R := r7_r13 w0
    have ed : (0.125:ℝ) * max (0.85 - 0.36 - 0.2) 0 = 0.125 * (0.85 - 0.36 - 0.2) := by
      rw [max_eq_left (by norm_num)]
    have P0 := r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl
    have P1 := r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl
    rw [← ed] at P0 P1
    exact r7_hi (qm := 0.2) (N := 0.229) h hM z0 (by norm_num) (by norm_num) c2 (by norm_num)
      (fun s a b => r7_N2 q0 c2 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.52) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.85) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.72)
      (fun y ez y0 y1 hX => r7_s2_4 ez y0 y1 w0 w1 t0 (rpow_nonneg q0.le _) hX) P0 P1
  rcases le_total q 0.32 with c3 | c3
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.2) (q1 := 0.32) (by norm_num) c2 c3
    obtain ⟨hT, hH⟩ := r7_pc5 (tp := 0.25) (K := 2) (T0 := 2.2) (T1 := 1.72) (H0 := 0.447) (H1 := 0.565) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.222 + σ * 0.3552 := by linarith
    have tT : (1 - σ) * 0.222 + σ * 0.3552 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_r14 w0
    have R := r7_r15 w0
    have P0 := r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl
    have P1 := r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl
    exact r7_hi (qm := 0.32) (N := 0.304) h hM z0 (by norm_num) (by norm_num) c3 (by norm_num)
      (fun s a b => r7_N3 q0 c3 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.45) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.56) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.72)
      (fun y ez y0 y1 hX => r7_s2_4 ez y0 y1 w0 w1 t0 (rpow_nonneg q0.le _) hX) (by rw [r7_d0 (by norm_num)]; exact P0) (by rw [r7_d0 (by norm_num)]; exact P1)
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.32) (q1 := 0.48) (by norm_num) c3 h.q1
    obtain ⟨hT, hH⟩ := r7_pc5 (tp := 0.36) (K := 1.6666) (T0 := 1.75) (T1 := 1.388) (H0 := 0.565) (H1 := 0.692) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.3552 + σ * 0.5328 := by linarith
    have tT : (1 - σ) * 0.3552 + σ * 0.5328 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_r16 w0
    have R := r7_r17 w0
    have P0 := r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl
    have P1 := r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl
    exact r7_hi (qm := 0.48) (N := 0.39) h hM z0 (by norm_num) (by norm_num) h.q1 le_rfl
      (fun s a b => r7_N4 q0 h.q1 a b) (by norm_num) le_rfl (by norm_num : (0:ℝ) < 0.1) (by norm_num)
      le_rfl t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.72)
      (fun y ez y0 y1 hX => r7_s2_4 ez y0 y1 w0 w1 t0 (rpow_nonneg q0.le _) hX) (by rw [r7_d0 (by norm_num)]; exact P0) (by rw [r7_d0 (by norm_num)]; exact P1)

/-- `z ≥ .50`, `ξ = .99` -/
theorem r7_sign_hi99 {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.5 ≤ d / a) :
    ∀ η : ℝ, η = 0 ∨ η = 1.19 → 0 < r7E 0.7 a d q S M G r w g τ 0.99 η := by
  have q0 := h.q0
  have w0 := h.w0
  have w1 := h.w1
  have lin := r7_tlin' h z0
  rcases le_total q 0.2 with c2 | c2
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0) (q1 := 0.2) (by norm_num) q0.le c2
    obtain ⟨hT, hH⟩ := r7_pc5 (tp := 0.2) (K := 2.236) (T0 := 3.35) (T1 := 2.23) (H0 := 0) (H1 := 0.447) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0 + σ * 0.222 := by linarith
    have tT : (1 - σ) * 0 + σ * 0.222 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_z4 w0
    have R := r7_r18 w0
    have P0 := r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl
    have P1 := r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl
    exact r7_hi (qm := 0.2) (N := 0.229) h hM z0 (by norm_num) le_rfl c2 (by norm_num)
      (fun s a b => r7_N2 q0 c2 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.44) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.78) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.93)
      (fun y ez y0 y1 hX => r7_s2_5 ez y0 y1 w0 w1 t0 (rpow_nonneg q0.le _) hX) (by rw [r7_d0 (by norm_num)]; exact P0) (by rw [r7_d0 (by norm_num)]; exact P1)
  rcases le_total q 0.32 with c3 | c3
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.2) (q1 := 0.32) (by norm_num) c2 c3
    obtain ⟨hT, hH⟩ := r7_pc5 (tp := 0.25) (K := 2) (T0 := 2.2) (T1 := 1.72) (H0 := 0.447) (H1 := 0.565) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.222 + σ * 0.3552 := by linarith
    have tT : (1 - σ) * 0.222 + σ * 0.3552 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_r19 w0
    have R := r7_r20 w0
    have P0 := r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl
    have P1 := r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl
    exact r7_hi (qm := 0.32) (N := 0.304) h hM z0 (by norm_num) le_rfl c3 (by norm_num)
      (fun s a b => r7_N3 q0 c3 a b) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 0.34) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 0.38) t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.93)
      (fun y ez y0 y1 hX => r7_s2_5 ez y0 y1 w0 w1 t0 (rpow_nonneg q0.le _) hX) (by rw [r7_d0 (by norm_num)]; exact P0) (by rw [r7_d0 (by norm_num)]; exact P1)
  · obtain ⟨σ, s0, s1, e⟩ := r7_sig (q0 := 0.32) (q1 := 0.48) (by norm_num) c3 h.q1
    obtain ⟨hT, hH⟩ := r7_pc5 (tp := 0.36) (K := 1.6666) (T0 := 1.75) (T1 := 1.388) (H0 := 0.565) (H1 := 0.692) q0 h.q1
      (by norm_num) (by norm_num) s0 s1 e (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t0 : 0 ≤ (1 - σ) * 0.3552 + σ * 0.5328 := by linarith
    have tT : (1 - σ) * 0.3552 + σ * 0.5328 ≤ r7T a d q := le_trans (le_of_eq (by rw [e]; ring)) lin
    have L := r7_r21 w0
    have R := r7_r22 w0
    have P0 := r7_pmix s0 s1 L.1 R.1 e rfl rfl rfl
    have P1 := r7_pmix s0 s1 L.2 R.2 e rfl rfl rfl
    exact r7_hi (qm := 0.48) (N := 0.39) h hM z0 (by norm_num) le_rfl h.q1 le_rfl
      (fun s a b => r7_N4 q0 h.q1 a b) (by norm_num) le_rfl (by norm_num : (0:ℝ) < 0.1) (by norm_num)
      le_rfl t0 (by linarith) tT hT hH (by norm_num : (0:ℝ) ≤ 0.93)
      (fun y ez y0 y1 hX => r7_s2_5 ez y0 y1 w0 w1 t0 (rpow_nonneg q0.le _) hX) (by rw [r7_d0 (by norm_num)]; exact P0) (by rw [r7_d0 (by norm_num)]; exact P1)

/-- paper sections 2 and 3 -/
theorem r7_sign_big {a d q S M G r w g τ ξ η : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.4 ≤ d / a) (hξ : ξ = 0.2 ∨ ξ = 0.99) (hη : η = 0 ∨ η = 1.19) : 0 < r7E 0.7 a d q S M G r w g τ ξ η := by
  rcases le_total (d / a) 0.5 with c | c
  · rcases hξ with rfl | rfl
    · exact r7_sign_lo20 h hM z0 c η hη
    · exact r7_sign_lo99 h hM z0 c η hη
  · rcases hξ with rfl | rfl
    · exact r7_sign_hi20 h hM c η hη
    · exact r7_sign_hi99 h hM c η hη

end
end Smol1
