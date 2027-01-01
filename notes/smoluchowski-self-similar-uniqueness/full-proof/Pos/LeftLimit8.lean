import Pos.LeftLimit5
/-! The pointwise inequalities (5) and the positivity of the entropy bracket. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma Lz_big {z : ℝ} (z1 : 1 ≤ z) : Le z ≤ z * Ld z := by
  have z0 : 0 < z := by linarith
  have h := self_le_sinh_iff.2 (log_nonneg z1)
  rw [sinh_eq, exp_neg, exp_log z0] at h
  have := mul_le_mul_of_nonneg_left h z0.le
  have e : z * ((z - z⁻¹) / 2) = (z ^ 2 - 1) / 2 := by field_simp
  unfold Le Ld; nlinarith

lemma Lz_small {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) : Le z ≤ Ld z := by
  have x0 : 0 ≤ z⁻¹ - 1 := by
    have := (one_le_inv₀ z0).2 z1; linarith
  have h := le_log_one_add_of_nonneg x0
  rw [add_sub_cancel, log_inv] at h
  have e : 2 * (z⁻¹ - 1) / (z⁻¹ - 1 + 2) = 2 * (1 - z) / (1 + z) := by
    have : (1 : ℝ) + z ≠ 0 := by positivity
    have : z⁻¹ - 1 + 2 ≠ 0 := by linarith
    field_simp
    ring_nf
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)] at h
  unfold Le Ld; nlinarith

lemma Lz_third {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) : (1 + t / 3) * Le (1 - t) ≤ Ld (1 - t) := by
  set h : ℝ → ℝ := fun s => Ld (1 - s) - (1 + s / 3) * Le (1 - s) with hh
  have d : ∀ s < 1, HasDerivAt h (s / (1 - s) - s / 3 + 2 / 3 * (1 + s) * log (1 - s)) s := by
    intro s s1
    have r : 1 - s ≠ 0 := by linarith
    have a : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have l := a.log r
    have D : HasDerivAt (fun s => Ld (1 - s)) (-1 - -1 / (1 - s)) s := (a.sub_const 1).sub l
    have E : HasDerivAt (fun s => Le (1 - s)) (-1 * log (1 - s) + (1 - s) * (-1 / (1 - s)) - -1) s :=
      ((a.mul l).sub a).add_const 1
    have F : HasDerivAt (fun s : ℝ => 1 + s / 3) (1 / 3) s := ((hasDerivAt_id s).div_const 3).const_add 1
    refine (D.sub (F.mul E)).congr_deriv ?_
    unfold Le
    field_simp
    ring
  have mono : MonotoneOn h (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs => (d s hs.2).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs).2).hasDerivWithinAt) (fun s hs => ?_)
    obtain ⟨s0, s1⟩ := interior_subset hs
    have r : 0 < 1 - s := by linarith
    have k := self_le_sinh_iff.2 (show 0 ≤ -log (1 - s) by
      have := log_nonpos r.le (by linarith); linarith)
    rw [sinh_eq, neg_neg, exp_neg, exp_log r] at k
    have m := mul_le_mul_of_nonneg_left k (show 0 ≤ 2 / 3 * (1 + s) by positivity)
    have e : s / (1 - s) - s / 3 - 2 / 3 * (1 + s) * (((1 - s)⁻¹ - (1 - s)) / 2)
        = s ^ 2 * s / (3 * (1 - s)) + s ^ 2 * 0 := by
      field_simp
      ring
    have : 0 ≤ s ^ 2 * s / (3 * (1 - s)) := by positivity
    nlinarith
  have := mono ⟨le_rfl, one_pos⟩ ⟨t0, t1⟩ t0
  have z : h 0 = 0 := by simp [hh, Ld, Le]
  rw [z] at this
  simp only [hh] at this
  linarith

lemma Lz_half {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1) : (1 - y) ^ 2 / 2 ≤ Le y := by
  have h := self_le_sinh_iff.2 (show 0 ≤ -log y by
    have := log_nonpos y0.le y1; linarith)
  rw [sinh_eq, neg_neg, exp_neg, exp_log y0] at h
  have := mul_le_mul_of_nonneg_left h y0.le
  have e : y * ((y⁻¹ - y) / 2) = (1 - y ^ 2) / 2 := by field_simp
  unfold Le; nlinarith

lemma Lcosh {α β d l : ℝ} (β0 : 0 ≤ β) (ab : β ≤ α) (d0 : 0 ≤ d) (dl : d ≤ l) :
    cosh (d * α) * cosh (l * β) ≤ cosh (l * α) * cosh (d * β) := by
  have P : ∀ x y : ℝ, cosh x * cosh y = (cosh (x + y) + cosh (x - y)) / 2 := fun x y => by
    rw [cosh_add, cosh_sub]; ring
  rw [P, P]
  have α0 : 0 ≤ α := β0.trans ab
  have l0 : 0 ≤ l := d0.trans dl
  have A : cosh (d * α + l * β) ≤ cosh (l * α + d * β) := by
    rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 dl) (sub_nonneg.2 ab)]
  have B : cosh (d * α - l * β) ≤ cosh (l * α - d * β) := by
    rw [cosh_le_cosh]
    refine le_trans ?_ (le_abs_self _)
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (add_nonneg l0 d0) (sub_nonneg.2 ab)]
    · nlinarith [mul_nonneg (sub_nonneg.2 dl) (add_nonneg α0 β0)]
  linarith

/-- `q(x)/(1-x)` as base to the power `λ` times a ratio of hyperbolic cosines -/
lemma Lq_cosh {q : ℝ × ℝ} {x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    Lq q x = (1 - x) * ((1 + x) * (1 - x) ^ (1/2 : ℝ)) ^ (q.1 + q.2) *
      (cosh ((q.1 - q.2) * (log x / 2)) / cosh ((q.1 - q.2) * ((log x - log (1 - x)) / 2))) := by
  have r0 : 0 < 1 - x := by linarith
  have p0 : 0 < 1 + x := by linarith
  set L := log x with hL
  set R := log (1 - x) with hR
  have e1 : ∀ c : ℝ, x ^ c = exp (L * c) := fun c => rpow_def_of_pos x0 c
  have e2 : ∀ c : ℝ, (1 - x) ^ c = exp (R * c) := fun c => rpow_def_of_pos r0 c
  set l := q.1 + q.2 with hl
  set d := q.1 - q.2 with hd
  have a : q.1 = (l + d) / 2 := by rw [hl, hd]; ring
  have b : q.2 = (l - d) / 2 := by rw [hl, hd]; ring
  have N : LN q x = (1 + x) ^ l * exp (L * (-1 - l / 2)) * (2 * cosh (d * (L / 2))) := by
    unfold LN
    rw [← hl, e1, e1, cosh_eq]
    have s1 : exp (L * (-1 - q.1)) = exp (L * (-1 - l / 2)) * exp (-(d * (L / 2))) := by
      rw [← exp_add, a]; ring_nf
    have s2 : exp (L * (-1 - q.2)) = exp (L * (-1 - l / 2)) * exp (d * (L / 2)) := by
      rw [← exp_add, b]; ring_nf
    rw [s1, s2]; ring
  have K : Lk q x = exp ((L + R) * (-1 - l / 2)) * (2 * cosh (d * ((L - R) / 2))) := by
    unfold Lk
    rw [e1, e1, e2, e2, cosh_eq, ← exp_add, ← exp_add]
    have s1 : exp (L * (-1 - q.1) + R * (-1 - q.2))
        = exp ((L + R) * (-1 - l / 2)) * exp (-(d * ((L - R) / 2))) := by
      rw [← exp_add, a, b]; ring_nf
    have s2 : exp (L * (-1 - q.2) + R * (-1 - q.1))
        = exp ((L + R) * (-1 - l / 2)) * exp (d * ((L - R) / 2)) := by
      rw [← exp_add, a, b]; ring_nf
    rw [s1, s2]; ring
  have B : (1 - x) * ((1 + x) * (1 - x) ^ (1/2 : ℝ)) ^ l = (1 + x) ^ l * exp (R * (1 + l / 2)) := by
    rw [mul_rpow p0.le (rpow_nonneg r0.le _), ← rpow_mul r0.le, e2]
    have : exp R = 1 - x := exp_log r0
    rw [← this]
    rw [show exp R * ((1 + x) ^ l * exp (R * (1 / 2 * l))) = (1 + x) ^ l * (exp R * exp (R * (1 / 2 * l))) by
      rw [this]; ring, ← exp_add]
    ring_nf
  have E : exp (L * (-1 - l / 2)) = exp ((L + R) * (-1 - l / 2)) * exp (R * (1 + l / 2)) := by
    rw [← exp_add]; ring_nf
  have c1 := cosh_pos (d * ((L - R) / 2))
  unfold Lq
  rw [N, K, B, E]
  field_simp

lemma Lbase {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ((1 + x) * (1 - x) ^ (1/2 : ℝ)) ^ 2 = (1 + x) ^ 2 * (1 - x) := by
  rw [mul_pow, ← sqrt_eq_rpow, sq_sqrt (by linarith)]

/-- below the golden ratio -/
lemma Lq_low {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {x : ℝ} (x0 : 0 < x) (x1 : x < 1)
    (g : x ^ 2 + x ≤ 1) : Lq q x ≤ (1 - x ^ 2) ^ 2 := by
  obtain ⟨b0, ba, s⟩ := h
  have r0 : 0 < 1 - x := by linarith
  set B := (1 + x) * (1 - x) ^ (1/2 : ℝ) with hB
  have B0 : 0 ≤ B := by have := rpow_nonneg r0.le (1/2); positivity
  have B1 : 1 ≤ B := by
    have : 1 ≤ B ^ 2 := by
      rw [hB, Lbase x0.le x1.le]
      nlinarith [mul_nonneg x0.le (show 0 ≤ 1 - x - x ^ 2 by linarith)]
    nlinarith
  have Lx : log x < 0 := log_neg x0 x1
  set α := -(log x / 2) with hα
  set β := |(log x - log (1 - x)) / 2| with hβ
  have β0 : 0 ≤ β := abs_nonneg _
  have βα : β ≤ α := by
    have lr : log (1 - x) ≤ 0 := log_nonpos r0.le (by linarith)
    have : 2 * log x ≤ log (1 - x) := by
      have := log_le_log (pow_pos x0 2) (show x ^ 2 ≤ 1 - x by linarith)
      rwa [log_pow] at this
    rw [hβ, hα]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have C1 : cosh ((q.1 - q.2) * (log x / 2)) = cosh ((q.1 - q.2) * α) := by
    rw [hα, mul_neg, cosh_neg]
  have C2 : ∀ c : ℝ, 0 ≤ c → cosh (c * ((log x - log (1 - x)) / 2)) = cosh (c * β) := fun c c0 => by
    rw [← cosh_abs, abs_mul, abs_of_nonneg c0]
  have R1 : cosh ((q.1 - q.2) * α) / cosh ((q.1 - q.2) * β) ≤ cosh α / cosh β := by
    rw [div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
    have := Lcosh β0 βα (d := q.1 - q.2) (l := 1) (by linarith) (by linarith)
    simpa only [one_mul] using this
  have R2 : cosh α / cosh β = B := by
    have c1 : cosh α = (1 + x) * exp (-(log x / 2)) / 2 := by
      have e : exp (log x / 2) = x * exp (-(log x / 2)) := by
        conv_rhs => arg 1; rw [← exp_log x0]
        rw [← exp_add]; ring_nf
      rw [cosh_eq, hα, neg_neg, e]; ring
    have c2 : cosh β = exp (-(log x / 2) - log (1 - x) / 2) / 2 := by
      rw [hβ, cosh_abs, cosh_eq]
      have e : exp ((log x - log (1 - x)) / 2) = x * exp (-(log x / 2) - log (1 - x) / 2) := by
        conv_rhs => arg 1; rw [← exp_log x0]
        rw [← exp_add]; ring_nf
      have e' : exp (-((log x - log (1 - x)) / 2)) = (1 - x) * exp (-(log x / 2) - log (1 - x) / 2) := by
        conv_rhs => arg 1; rw [← exp_log r0]
        rw [← exp_add]; ring_nf
      rw [e, e']; ring
    have c3 : (1 - x) ^ (1/2 : ℝ) = exp (log (1 - x) / 2) := by
      rw [rpow_def_of_pos r0]; ring_nf
    have e : exp (-(log x / 2)) = exp (-(log x / 2) - log (1 - x) / 2) * exp (log (1 - x) / 2) := by
      rw [← exp_add]; ring_nf
    rw [c1, c2, hB, c3, e]
    field_simp
  have P : B ^ (q.1 + q.2) ≤ B := by
    have := rpow_le_rpow_of_exponent_le B1 s.le
    rwa [rpow_one] at this
  rw [Lq_cosh x0 x1, ← hB, C1, C2 _ (by linarith)]
  have := mul_le_mul P (R1.trans_eq R2) (div_nonneg (cosh_pos _).le (cosh_pos _).le) B0
  have := mul_le_mul_of_nonneg_left this r0.le
  rw [← mul_assoc] at this
  refine this.trans_eq ?_
  rw [show B * B = B ^ 2 by ring, hB, Lbase x0.le x1.le]; ring

/-- above the golden ratio -/
lemma Lq_high {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {x : ℝ} (x0 : 0 < x) (x1 : x < 1)
    (g : 1 ≤ x ^ 2 + x) : (1 + x) * (1 - x) ^ (1/2 : ℝ) ≤ 1 ∧
    Lq q x ≤ (1 - x) * ((1 + x) * (1 - x) ^ (1/2 : ℝ)) ^ (q.1 + q.2) := by
  obtain ⟨b0, ba, s⟩ := h
  have r0 : 0 < 1 - x := by linarith
  have B0 : 0 ≤ (1 + x) * (1 - x) ^ (1/2 : ℝ) := by have := rpow_nonneg r0.le (1/2); positivity
  have B1 : (1 + x) * (1 - x) ^ (1/2 : ℝ) ≤ 1 := by
    have : ((1 + x) * (1 - x) ^ (1/2 : ℝ)) ^ 2 ≤ 1 := by
      rw [Lbase x0.le x1.le]
      nlinarith [mul_nonneg x0.le (show 0 ≤ x ^ 2 + x - 1 by linarith)]
    nlinarith
  refine ⟨B1, ?_⟩
  rw [Lq_cosh x0 x1]
  refine mul_le_of_le_one_right (mul_nonneg r0.le (rpow_nonneg B0 _)) ?_
  rw [div_le_one (cosh_pos _), cosh_le_cosh, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have Lx : log x ≤ 0 := log_nonpos x0.le x1.le
  have : log (1 - x) ≤ 2 * log x := by
    have := log_le_log r0 (show 1 - x ≤ x ^ 2 by linarith)
    rwa [log_pow] at this
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  linarith

lemma Lpoly {r : ℝ} (r0 : 2/3 ≤ r) (r1 : r ≤ 1) : r ^ 5 * (1 + r) ^ 4 * (1 - r) ≤ 1 := by
  have I : ∀ l h : ℝ, l ≤ r → r ≤ h → h ^ 5 * (1 + h) ^ 4 * (1 - l) ≤ 1 → r ^ 5 * (1 + r) ^ 4 * (1 - r) ≤ 1 := by
    intro l h a b c
    have r0' : 0 ≤ r := by linarith
    have h0 : 0 ≤ h := r0'.trans b
    refine le_trans ?_ c
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ r0' b 5) (pow_le_pow_left₀ (by linarith) (by linarith) 4)
      (by positivity) (by positivity)) (by linarith) (by linarith) (by positivity)
  rcases le_total r 0.75 with a | a
  · rcases le_total r 0.7 with b | b
    · exact I (2/3) 0.7 r0 b (by norm_num)
    · exact I 0.7 0.75 b a (by norm_num)
  rcases le_total r 0.83 with b | b
  · rcases le_total r 0.8 with c | c
    · exact I 0.75 0.8 a c (by norm_num)
    · exact I 0.8 0.83 c b (by norm_num)
  rcases le_total r 0.875 with c | c
  · rcases le_total r 0.86 with d | d
    · exact I 0.83 0.86 b d (by norm_num)
    · exact I 0.86 0.875 d c (by norm_num)
  rcases le_total r 0.915 with d | d
  · rcases le_total r 0.9 with e | e
    · exact I 0.875 0.9 c e (by norm_num)
    · exact I 0.9 0.915 e d (by norm_num)
  rcases le_total r 0.95 with e | e
  · rcases le_total r 0.93 with f | f
    · exact I 0.915 0.93 d f (by norm_num)
    · exact I 0.93 0.95 f e (by norm_num)
  exact I 0.95 1 e r1 (by norm_num)

lemma L4 {x c : ℝ} (x0 : 0 ≤ x) (h : x ^ 4 ≤ c ^ 4) (c0 : 0 ≤ c) : x ≤ c :=
  le_of_pow_le_pow_left₀ (by norm_num) c0 h

set_option maxHeartbeats 400000 in
/-- the four bounds (5) -/
lemma L5 {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {u : ℝ} (u0 : 0 < u) (u1 : u < 1/2) :
    7 * u ^ 2 / 4 ≤ 1 - Lq q u ∧ Lq q (1 - u) ≤ 9 * u / 8 ∧
    Lq q (1 - u) ≤ (u / (1 - u)) ^ (1 + (q.1 + q.2) / 4) ∧
    0.745 * Lq q (1 - u) ≤ u ^ (1 + (q.1 + q.2) / 4) ∧
    (u ≤ 1/16 → Lq q (1 - u) ≤ u ^ (1 + (q.1 + q.2) / 4)) := by
  have l0 : 0 < q.1 + q.2 := by linarith [h.1, h.2.1]
  have l1 : q.1 + q.2 < 1 := h.2.2
  set l := q.1 + q.2 with hl
  set r := 1 - u with hr
  have r0 : 0 < r := by linarith
  have r1 : r < 1 := by linarith
  have ur : u = 1 - r := by rw [hr]; ring
  have um : u ^ (1 + l / 4) = u * u ^ (l / 4) := by rw [rpow_add u0, rpow_one]
  have ul : u ≤ u ^ (l / 4) := by
    have := rpow_le_rpow_of_exponent_ge u0 (by linarith : u ≤ 1) (show l / 4 ≤ 1 by linarith)
    rwa [rpow_one] at this
  have u4 : 0 < u ^ (l / 4) := rpow_pos_of_pos u0 _
  have first : 7 * u ^ 2 / 4 ≤ 1 - Lq q u := by
    have := Lq_low h u0 (by linarith) (by nlinarith)
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1/4 - u ^ 2 by nlinarith)]
  have second : Lq q r ≤ 9 * u / 8 := by
    rcases le_total (r ^ 2 + r) 1 with g | g
    · have := Lq_low h r0 r1 g
      have e : (1 - r ^ 2) ^ 2 = u * ((1 + r) ^ 2 * (1 - r)) := by rw [ur]; ring
      have b : (1 + r) ^ 2 * (1 - r) ≤ 9 / 8 := by
        have rh : 1/2 ≤ r := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 rh) (sq_nonneg (r - 1/2)), sq_nonneg (r - 1/2)]
      have := mul_le_mul_of_nonneg_left b u0.le
      linarith
    · obtain ⟨B1, c⟩ := Lq_high h r0 r1 g
      rw [← hl, ← ur] at c
      rw [← ur] at B1
      have B0 : 0 ≤ (1 + r) * u ^ (1/2 : ℝ) := by have := rpow_nonneg u0.le (1/2); positivity
      have := rpow_le_one B0 B1 l0.le
      have := mul_le_of_le_one_right u0.le this
      linarith
  have key : (0.745 * Lq q r ≤ u ^ (1 + l / 4)) ∧ (u ≤ 1/16 → Lq q r ≤ u ^ (1 + l / 4)) := by
    rcases le_total (r ^ 2 + r) 1 with g | g
    · have r62 : r ≤ 0.62 := by nlinarith
      refine ⟨?_, fun c => by linarith⟩
      have le := Lq_low h r0 r1 g
      have e : (1 - r ^ 2) ^ 2 = u * (u * (1 + r) ^ 2) := by rw [ur]; ring
      have u34 : u * u ^ (-(1/4 : ℝ)) = u ^ (3/4 : ℝ) := by
        conv_lhs => arg 1; rw [← rpow_one u]
        rw [← rpow_add u0]; norm_num
      have b : 0.745 * (u ^ (3/4 : ℝ) * (1 + r) ^ 2) ≤ 1 := by
        refine L4 (by have := rpow_nonneg u0.le (3/4); positivity) ?_ zero_le_one
        have e4 : (u ^ (3/4 : ℝ)) ^ 4 = u ^ 3 := by
          rw [← rpow_natCast _ 4, ← rpow_mul u0.le, ← rpow_natCast u 3]; norm_num
        rw [mul_pow, mul_pow, e4]
        set s := r - 1/2 with hs
        have s0 : 0 ≤ s := by linarith
        have A : (1 + 2 * s / 3) ^ 8 * (1 - 2 * s) ^ 3 ≤ 1 := by
          have a1 : 1 + 2 * s / 3 ≤ exp (2 * s / 3) := by
            have := add_one_le_exp (2 * s / 3); linarith
          have a2 : 1 - 2 * s ≤ exp (-(2 * s)) := by
            have := add_one_le_exp (-(2 * s)); linarith
          have z : 0 ≤ 1 - 2 * s := by linarith
          have := mul_le_mul (pow_le_pow_left₀ (by positivity) a1 8) (pow_le_pow_left₀ z a2 3)
            (pow_nonneg z 3) (by positivity)
          refine this.trans ?_
          rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
          exact exp_le_one_iff.2 (by push_cast; ring_nf; norm_num; try linarith)
        have er : (1 + r) = 3/2 * (1 + 2 * s / 3) := by rw [hs]; ring
        have eu : u = 1/2 * (1 - 2 * s) := by rw [ur, hs]; ring
        have e8 : ((1 + r) ^ 2) ^ 4 = (1 + r) ^ 8 := by ring
        rw [e8, er, eu, mul_pow, mul_pow]
        have := mul_le_mul_of_nonneg_left A (show (0:ℝ) ≤ 0.745 ^ 4 * ((1/2) ^ 3 * (3/2) ^ 8) by positivity)
        have n : (0.745:ℝ) ^ 4 * ((1/2) ^ 3 * (3/2) ^ 8) ≤ 1 := by norm_num
        nlinarith
      have m : u ^ (3/4 : ℝ) ≥ 0 := rpow_nonneg u0.le _
      have q4 : u ^ (3/4 : ℝ) * u ^ (l / 4) ≥ u := by
        rw [← rpow_add u0]
        have := rpow_le_rpow_of_exponent_ge u0 (by linarith : u ≤ 1) (show 3/4 + l/4 ≤ 1 by linarith)
        rwa [rpow_one] at this
      -- `u ≤ u^(3/4) u^(l/4)`
      rw [um]
      have c1 := mul_le_mul_of_nonneg_left b (mul_nonneg u0.le u4.le)
      have c2 : u * (u * (1 + r) ^ 2) ≤ u * (u ^ (l / 4) * (u ^ (3/4 : ℝ) * (1 + r) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ u0.le
        have := mul_le_mul_of_nonneg_right q4 (sq_nonneg (1 + r))
        linarith
      linarith
    · obtain ⟨B1, c⟩ := Lq_high h r0 r1 g
      rw [← hl, ← ur] at c
      set T := (1 + r) * u ^ (1/4 : ℝ) with hT
      have T0 : 0 ≤ T := by have := rpow_nonneg u0.le (1/4); positivity
      have T4 : T ^ 4 = (2 - u) ^ 4 * u := by
        have : (u ^ (1/4 : ℝ)) ^ 4 = u := by
          rw [← rpow_natCast _ 4, ← rpow_mul u0.le]; norm_num
        rw [hT, mul_pow, this, ur]; ring
      have split : (1 + r) * u ^ (1/2 : ℝ) = T * u ^ (1/4 : ℝ) := by
        rw [hT, mul_assoc, ← rpow_add u0]; norm_num
      have c' : Lq q r ≤ u ^ (1 + l / 4) * T ^ l := by
        refine c.trans_eq ?_
        rw [split, mul_rpow T0 (rpow_nonneg u0.le _), ← rpow_mul u0.le, um,
          show (1/4 : ℝ) * l = l / 4 by ring]
        ring
      have um0 : 0 ≤ u ^ (1 + l / 4) := rpow_nonneg u0.le _
      have Tl : ∀ c : ℝ, 1 ≤ c → T ≤ c → T ^ l ≤ c := fun c c1 Tc => by
        have := rpow_le_rpow_of_exponent_le c1 l1.le
        rw [rpow_one] at this
        exact (rpow_le_rpow T0 Tc l0.le).trans this
      constructor
      · have T134 : T ≤ 1.342 := by
          refine L4 T0 ?_ (by norm_num)
          rw [T4]
          set t := u - 0.4 with ht
          have A : (1 - t / 1.6) ^ 4 * (1 + t / 0.4) ≤ 1 := by
            have a1 : 1 - t / 1.6 ≤ exp (-(t / 1.6)) := by
              have := add_one_le_exp (-(t / 1.6)); linarith
            have a2 : 1 + t / 0.4 ≤ exp (t / 0.4) := by
              have := add_one_le_exp (t / 0.4); linarith
            have z1 : 0 ≤ 1 - t / 1.6 := by rw [ht]; norm_num; linarith
            have z2 : 0 ≤ 1 + t / 0.4 := by rw [ht]; norm_num; linarith
            have := mul_le_mul (pow_le_pow_left₀ z1 a1 4) a2 z2 (by positivity)
            refine this.trans ?_
            rw [← exp_nat_mul, ← exp_add]
            exact exp_le_one_iff.2 (by push_cast; ring_nf; norm_num; try linarith)
          have e : (2 - u) ^ 4 * u = (1.6 ^ 4 * 0.4) * ((1 - t / 1.6) ^ 4 * (1 + t / 0.4)) := by
            rw [ht]; ring
          rw [e]
          have := mul_le_mul_of_nonneg_left A (show (0:ℝ) ≤ 1.6 ^ 4 * 0.4 by norm_num)
          refine this.trans (by norm_num)
        have := mul_le_mul_of_nonneg_left (Tl 1.342 (by norm_num) T134) um0
        nlinarith
      · intro c16
        have T1 : T ≤ 1 := by
          refine L4 T0 ?_ zero_le_one
          rw [T4, one_pow]
          have : (2 - u) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          have := mul_le_mul this c16 u0.le (by norm_num)
          norm_num at this ⊢
          linarith
        exact c'.trans (mul_le_of_le_one_right um0 (Tl 1 le_rfl T1))
  refine ⟨first, second, ?_, key⟩
  -- the third bound
  have m0 : 0 < 1 + l / 4 := by linarith
  have ru : 1 ≤ r / u := by rw [le_div_iff₀ u0]; linarith
  have ru0 : 0 < r / u := div_pos r0 u0
  have um1 : (u / r) ^ (1 + l / 4) = ((r / u) ^ (1 + l / 4))⁻¹ := by
    rw [← inv_rpow ru0.le, inv_div]
  have split : (r / u) ^ (1 + l / 4) = r / u * (r / u) ^ (l / 4) := by rw [rpow_add ru0, rpow_one]
  have P0 : 0 < (r / u) ^ (1 + l / 4) := rpow_pos_of_pos ru0 _
  rw [um1, inv_eq_one_div, le_div_iff₀ P0, split]
  have X0 : 0 ≤ r / u * (r / u) ^ (l / 4) := mul_nonneg ru0.le (rpow_nonneg ru0.le _)
  rcases le_total r (2/3) with c | c
  · have a := mul_le_mul_of_nonneg_right second X0
    have b : (r / u) ^ (l / 4) ≤ (2:ℝ) ^ (1/4 : ℝ) := by
      have r2 : r / u ≤ 2 := by rw [div_le_iff₀ u0]; linarith
      refine (rpow_le_rpow_of_exponent_le ru (by linarith : l / 4 ≤ 1/4)).trans ?_
      exact rpow_le_rpow ru0.le r2 (by norm_num)
    have t : (2:ℝ) ^ (1/4 : ℝ) ≤ 1.2 := by
      refine L4 (rpow_nonneg zero_le_two _) ?_ (by norm_num)
      rw [← rpow_natCast _ 4, ← rpow_mul zero_le_two]; norm_num
    have e : 9 * u / 8 * (r / u * (r / u) ^ (l / 4)) = 9 / 8 * r * (r / u) ^ (l / 4) := by
      field_simp
    have := mul_le_mul_of_nonneg_left (b.trans t) (show 0 ≤ 9 / 8 * r by positivity)
    linarith
  · have g : 1 ≤ r ^ 2 + r := by nlinarith only [c]
    obtain ⟨_, c1⟩ := Lq_high h r0 r1 g
    rw [← hl, ← ur] at c1
    set T := (1 + r) * (r * u) ^ (1/4 : ℝ) with hT
    have T0 : 0 ≤ T := by have := rpow_nonneg (mul_nonneg r0.le u0.le) (1/4); positivity
    have a := mul_le_mul_of_nonneg_right c1 X0
    have e : u * ((1 + r) * u ^ (1/2 : ℝ)) ^ l * (r / u * (r / u) ^ (l / 4)) = r * T ^ l := by
      have h1 : ((1 + r) * u ^ (1/2 : ℝ)) ^ l * (r / u) ^ (l / 4) = T ^ l := by
        have e4 : (r / u) ^ (l / 4) = ((r / u) ^ (1/4 : ℝ)) ^ l := by
          rw [← rpow_mul ru0.le]; ring_nf
        have e5 : u ^ (1/2 : ℝ) * (r / u) ^ (1/4 : ℝ) = (r * u) ^ (1/4 : ℝ) := by
          rw [div_rpow r0.le u0.le, mul_rpow r0.le u0.le,
            show (1/2 : ℝ) = 1/4 + 1/4 by norm_num, rpow_add u0]
          have := (rpow_pos_of_pos u0 (1/4)).ne'
          field_simp
        rw [e4, ← mul_rpow (by have := rpow_nonneg u0.le (1/2); positivity) (rpow_nonneg ru0.le _),
          mul_assoc, e5]
      rw [← h1]; field_simp
    have T4 : T ^ 4 = (1 + r) ^ 4 * (r * u) := by
      have : ((r * u) ^ (1/4 : ℝ)) ^ 4 = r * u := by
        rw [← rpow_natCast _ 4, ← rpow_mul (mul_nonneg r0.le u0.le)]; norm_num
      rw [hT, mul_pow, this]
    have fin : r * T ^ l ≤ 1 := by
      rcases le_total T 1 with t1 | t1
      · have := rpow_le_one T0 t1 l0.le
        exact (mul_le_of_le_one_right r0.le this).trans r1.le
      · have tl : T ^ l ≤ T := by
          have := rpow_le_rpow_of_exponent_le t1 l1.le
          rwa [rpow_one] at this
        refine (mul_le_mul_of_nonneg_left tl r0.le).trans ?_
        refine L4 (mul_nonneg r0.le T0) ?_ zero_le_one
        rw [mul_pow, T4, one_pow]
        refine le_trans (le_of_eq ?_) (Lpoly c r1.le)
        rw [ur]; ring
    linarith

set_option maxHeartbeats 400000 in
lemma left_entropy {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {u y z : ℝ} (u0 : 0 < u) (u1 : u < 1/2)
    (z0 : 0 < z) (y1 : u ^ (1 + (q.1 + q.2) / 4) ≤ y)
    (y2 : u ^ (1 + (q.1 + q.2) / 4) * (z / (1 - u) ^ (1 + (q.1 + q.2) / 4)) ≤ y) :
    0.02 * (1 - Lq q u) * Le y ≤ Lbrk q u y z := by
  obtain ⟨F1, F2, F3, F4, F5⟩ := L5 h u0 u1
  set m := 1 + (q.1 + q.2) / 4 with hm
  set Q := Lq q (1 - u) with hQ
  have r0 : 0 < 1 - u := by linarith
  have Q0 : 0 ≤ Q := by
    have : 0 ≤ 1 - (1 - u) := by linarith
    have : 0 ≤ Lk q (1 - u) := by
      unfold Lk
      have := rpow_nonneg r0.le (-1 - q.1)
      have := rpow_nonneg r0.le (-1 - q.2)
      have := rpow_nonneg ‹0 ≤ 1 - (1 - u)› (-1 - q.1)
      have := rpow_nonneg ‹0 ≤ 1 - (1 - u)› (-1 - q.2)
      positivity
    have : 0 ≤ LN q (1 - u) := by
      unfold LN
      have := rpow_nonneg r0.le (-1 - q.1)
      have := rpow_nonneg r0.le (-1 - q.2)
      have := rpow_nonneg (show 0 ≤ 1 + (1 - u) by linarith) (q.1 + q.2)
      positivity
    exact div_nonneg this ‹0 ≤ Lk q (1 - u)›
  have y0 : 0 < y := lt_of_lt_of_le (rpow_pos_of_pos u0 _) y1
  have Ey : 0 ≤ Le y := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 y0)) y0.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ y0.ne'] at h
    unfold Le; linarith
  have Dz : 0 ≤ Ld z := by
    have := log_le_sub_one_of_pos z0; unfold Ld; linarith
  have Pq : 0 ≤ 1 - Lq q u := le_trans (by positivity) F1
  have Ez : Le z ≤ (z - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos z0) z0.le
    unfold Le; nlinarith
  suffices Q * Le z ≤ 0.98 * (1 - Lq q u) * Le y + y * Ld z by
    unfold Lbrk
    rw [← hQ]
    linarith
  have P0 : 0 ≤ 0.98 * (1 - Lq q u) * Le y := by positivity
  have P1 : 0 ≤ y * Ld z := mul_nonneg y0.le Dz
  rcases le_total 1 z with z1 | z1
  · have rm := rpow_pos_of_pos r0 m
    have Qz : Q * z ≤ y := by
      have := mul_le_mul_of_nonneg_right F3 z0.le
      rw [div_rpow u0.le r0.le] at this
      exact this.trans (le_of_eq_of_le (by ring) y2)
    have a := mul_le_mul_of_nonneg_left (Lz_big z1) Q0
    have b := mul_le_mul_of_nonneg_right Qz Dz
    linarith
  have Ez0 : 0 ≤ Le z := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 z0)) z0.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ z0.ne'] at h
    unfold Le; linarith
  rcases le_total Q y with c | c
  · have a := mul_le_mul c (Lz_small z0 z1) Ez0 y0.le
    linarith
  rcases c.eq_or_lt with c | c
  · have a := mul_le_mul c.ge (Lz_small z0 z1) Ez0 y0.le
    linarith
  have u16 : 1/16 < u := by
    by_contra k
    have := F5 (not_lt.1 k)
    linarith
  set t := 1 - z with ht
  have t0 : 0 ≤ t := by linarith
  have t1 : t < 1 := by linarith
  have zt : z = 1 - t := by rw [ht]; ring
  have third := Lz_third t0 t1
  rw [← zt] at third
  have ey : 0.745 * Q ≤ y := F4.trans y1
  have Et : Le z ≤ t ^ 2 := Ez.trans_eq (by rw [ht]; ring)
  have s1 : Q * Le z - y * Ld z ≤ 0.040 * Q := by
    have a := mul_le_mul ey third (mul_nonneg (by linarith) Ez0) y0.le
    rcases le_total (0.255 - 0.745 * t / 3) 0 with w | w
    · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg Q0 Ez0) w
      nlinarith
    · have b := mul_le_mul_of_nonneg_left Et (mul_nonneg Q0 w)
      have poly : t ^ 2 * (0.255 - 0.745 * t / 3) ≤ 0.040 := by
        nlinarith [mul_nonneg (sq_nonneg (t - 0.684)) (show 0 ≤ t + 0.35 by linarith)]
      have d := mul_le_mul_of_nonneg_left poly Q0
      nlinarith
  have Q1 : Q ≤ 9/16 := by linarith
  have y1' : y ≤ 1 := by linarith
  have eyl : (1 - 9 * u / 8) ^ 2 / 2 ≤ Le y := by
    refine le_trans ?_ (Lz_half y0 y1')
    have : 0 ≤ 1 - 9 * u / 8 := by linarith
    have := pow_le_pow_left₀ this (show 1 - 9 * u / 8 ≤ 1 - y by linarith) 2
    linarith
  have s2 : 0.040 * Q ≤ 0.98 * (1 - Lq q u) * Le y := by
    have a := mul_le_mul F1 eyl (by positivity) Pq
    have cub : 0.040 * (9 * u / 8) ≤ 0.98 * (7 * u ^ 2 / 4 * ((1 - 9 * u / 8) ^ 2 / 2)) := by
      have k : 0.041 ≤ 7 / 9 * u * (1 - 9 * u / 8) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 u16.le) (sub_nonneg.2 u1.le))
          (show 0 ≤ 1.2 - u by linarith)]
      have := mul_le_mul_of_nonneg_left k u0.le
      nlinarith
    linarith
  linarith

end
end Smol1
