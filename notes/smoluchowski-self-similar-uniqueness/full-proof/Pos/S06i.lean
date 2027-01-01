import Pos.S06f
import Pos.S06g
import Pos.S06h
/-! S06, part i: ONE-STRIP §1 (2), §2 after contact below `p_*`, and §3. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `k/(2-k)` and `R` from `q h ≤ N g` -/
lemma s06_I {g l q N : ℝ} (g0 : 0 < g) (gl : g ≤ l) (l1 : l ≤ 1) (q0 : 0 < q) (N0 : 0 < N)
    (h : q * (g + l) ≤ N * g) :
    q / N ≤ g / (g + l) ∧ (l - g) / (2 - (l - g)) ≤ 1 - 2 * q / N ∧ q * l ≤ g * (N - q) := by
  have h0 : 0 < g + l := by linarith
  have I : q / N ≤ g / (g + l) := by rw [div_le_div_iff₀ N0 h0]; linarith
  have Ih : g / (g + l) ≤ 1 / 2 := by rw [div_le_iff₀ h0]; linarith
  have d : 0 < 2 - (l - g) := by linarith
  have x : (l - g) / (2 - (l - g)) ≤ l * (1 - 2 * (g / (g + l))) := by
    have e : l * (1 - 2 * (g / (g + l))) = l * (l - g) / (g + l) := by field_simp; ring
    rw [e, div_le_div_iff₀ d h0]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 gl) (sub_nonneg.2 l1)) (sub_nonneg.2 gl)
    have := mul_nonneg (sub_nonneg.2 gl) (mul_nonneg (sub_nonneg.2 l1) (show (0:ℝ) ≤ l - g by linarith))
    nlinarith only [gl, l1, g0, mul_nonneg (mul_nonneg (sub_nonneg.2 gl) (sub_nonneg.2 l1)) g0.le,
      mul_nonneg (sub_nonneg.2 gl) (sub_nonneg.2 l1)]
  refine ⟨I, x.trans ?_, by linarith⟩
  have m : 0 ≤ 1 - 2 * (g / (g + l)) := by linarith
  have h1 := mul_le_of_le_one_left m l1
  have e : 2 * q / N = 2 * (q / N) := by ring
  rw [e]; linarith

section facts
lemma s06_slope {a b t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    Qp a b (dens φ) t * ((1 - sl a (dens φ) t) + (1 - sl b (dens φ) t))
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) ∧
    Mt (dens φ) 1 t * ((1 - sl a (dens φ) t) + (1 - sl b (dens φ) t)) ≤ 2 := by
  have H := adm hb hab hs p t
  have e : (1 - sl a (dens φ) t) + (1 - sl b (dens φ) t) = 2 - sl a (dens φ) t - sl b (dens φ) t := by ring
  rw [e]
  exact ⟨H.I1, H.M1⟩

/-- the refined slope inequality of ONE-STRIP §3 -/
lemma s06_x {a b t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) :
    let k := sl a (dens φ) t - sl b (dens φ) t
    let q := Qp a b (dens φ) t
    k / (2 - k) ≤ 1 - 2 * q / 1.043 - (1 - 2 * (1 + (1 - a)) * q / 1.043) * sl b (dens φ) t := by
  intro k q
  have H := adm hb hab hs p t
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  set n := 1 - a with hn
  set g := 1 - sl a (dens φ) t with hg
  set l := 1 - sl b (dens φ) t with hl
  have g0 : 0 < g := by have := H.u1; linarith
  have gl : g ≤ l := by have := H.wu; linarith
  have l1 : l ≤ 1 := by have := H.w0; linarith
  have l0 : 0 < l := by linarith
  have h0 : 0 < g + l := by linarith
  have q0 : 0 < q := H.Q0
  have q4 : q < 0.449 := by
    have := (s06_Kc hb hab hs p ha ha' t).2
    change q < 0.4485 + 0.000001 at this
    linarith
  obtain ⟨s1, s2⟩ := s06_slope (t := t) hb hab hs p
  rw [← hg, ← hl, ← hn] at s1
  rw [← hg, ← hl] at s2
  change q * (g + l) ≤ _ at s1
  have M0 : 0 < Mt (dens φ) 1 t := H.M0
  set M := Mt (dens φ) 1 t with hM
  -- `I ≥ t₀ ℓⁿ`
  have two : (2:ℝ) ^ n ≤ 1.043 := by
    have h1 : (2:ℝ) ^ n ≤ 2 ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) n1
    have e : (2:ℝ) ^ (0.06:ℝ) = ((2:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    have e2 : (1.043:ℝ) = ((1.043:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    refine h1.trans ?_
    rw [e, e2]
    exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have I : q / 1.043 * l ^ n ≤ g / (g + l) := by
    have h1 : M ^ n ≤ (2 / (g + l)) ^ n := by
      refine rpow_le_rpow M0.le ?_ (by linarith)
      rw [le_div_iff₀ h0]; exact s2
    have h2 : q * (g + l) ≤ 1.043 / (g + l) ^ n * g := by
      refine s1.trans (mul_le_mul_of_nonneg_right ?_ g0.le)
      refine h1.trans ?_
      rw [div_rpow (by norm_num) h0.le]
      exact div_le_div_of_nonneg_right two (rpow_nonneg h0.le _)
    have h3 : l ^ n ≤ (g + l) ^ n := rpow_le_rpow l0.le (by linarith) (by linarith)
    have hp : 0 < (g + l) ^ n := rpow_pos_of_pos h0 _
    rw [div_mul_eq_mul_div, le_div_iff₀ hp] at h2
    have h4 : q * l ^ n * (g + l) ≤ q * (g + l) * (g + l) ^ n := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg q0.le h0.le)
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) h0]
    linarith
  have Ih : g / (g + l) ≤ 1 / 2 := by rw [div_le_iff₀ h0]; linarith
  have d : 0 < 2 - (l - g) := by linarith
  have ek : k = l - g := by rw [hg, hl]; ring
  have x : k / (2 - k) ≤ l * (1 - 2 * (g / (g + l))) := by
    have e : l * (1 - 2 * (g / (g + l))) = l * (l - g) / (g + l) := by field_simp; ring
    rw [ek, e, div_le_div_iff₀ d h0]
    nlinarith only [gl, l1, g0, mul_nonneg (mul_nonneg (sub_nonneg.2 gl) (sub_nonneg.2 l1)) g0.le,
      mul_nonneg (sub_nonneg.2 gl) (sub_nonneg.2 l1)]
  have bern : 1 - (1 + n) * sl b (dens φ) t ≤ l ^ (1 + n) := by
    have w0 := H.w0
    have h := one_add_mul_self_le_rpow_one_add (s := -sl b (dens φ) t) (by linarith) (p := 1 + n) (by linarith)
    rw [show 1 + -sl b (dens φ) t = l by rw [hl]; ring] at h
    linarith
  have e : l ^ (1 + n) = l * l ^ n := by rw [rpow_add l0, rpow_one]
  have h1 := mul_le_mul_of_nonneg_left I l0.le
  have h2 := mul_le_mul_of_nonneg_left bern (show 0 ≤ 2 * q / 1.043 by positivity)
  rw [e] at h2
  have ew : sl b (dens φ) t = 1 - l := by rw [hl]; ring
  rw [ew] at h2 ⊢
  have h3 : l * (1 - 2 * (g / (g + l))) = l - 2 * (l * (g / (g + l))) := by ring
  have h4 : 2 * q / 1.043 * (l * l ^ n) = 2 * (l * (q / 1.043 * l ^ n)) := by ring
  have h5 : 1 - 2 * q / 1.043 - (1 - 2 * (1 + n) * q / 1.043) * (1 - l) = l - 2 * q / 1.043 * (1 - (1 + n) * (1 - l)) := by
    ring
  linarith only [x, h1, h2, h3, h4, h5]

lemma s06_coef {k c K : ℝ} (k0 : 0 ≤ k) (kK : k ≤ K) (K2 : K < 2) (h : 0.95 - 0.069825 * ((2 - K) / (2 + K)) ≤ c) :
    0.95 - 0.069825 * ((2 - k) / (2 + k)) ≤ c := by
  have : (2 - K) / (2 + K) ≤ (2 - k) / (2 + k) :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- `Θ ≤ q (1.991 + c X)/.968 + .21 P` -/
lemma s06_Th {a b q P k c K X : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (hb : 0 < b) (b1 : b ≤ 0.06)
    (hs : a + b < 1) (q0 : 0 < q) (P0 : 0 ≤ P) (k0 : 0 ≤ k) (kK : k ≤ K) (K2 : K < 2)
    (hc : 0.95 - 0.069825 * ((2 - K) / (2 + K)) ≤ c) (c0 : 0 ≤ c) (hx : k / (2 - k) ≤ X) :
    q * Kj a k + P * Kj b (-(a - b)) ≤ q * (1.991 + c * X) / 0.968 + 0.21 * P := by
  have k2 : k < 2 := lt_of_le_of_lt kK K2
  have x0 : 0 ≤ k / (2 - k) := div_nonneg k0 (by linarith)
  have X0 : 0 ≤ X := x0.trans hx
  have G := (s06_Ga ha ha').1
  have h := s06_Ka ha ha' k0 k2
  have co := s06_coef k0 kK K2 hc
  have m1 := mul_le_mul_of_nonneg_left co x0
  have m2 := mul_le_mul_of_nonneg_right hx c0
  have n2 : 0.0025 ≤ (1 - a) ^ 2 := by nlinarith only [ha']
  have GK : Gamma (2 - a) * Kj a k ≤ 1.991 + c * X := by linarith only [h, m1, m2, n2]
  have R0 : 0 ≤ 1.991 + c * X := by have := mul_nonneg c0 X0; linarith
  have Ka : Kj a k ≤ (1.991 + c * X) / 0.968 := by
    rcases le_or_gt (Kj a k) 0 with z | z
    · exact z.trans (div_nonneg R0 (by norm_num))
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left G.le z.le
    linarith
  have Kb := s06_Kb ha ha' hb b1 hs
  have h1 := mul_le_mul_of_nonneg_left Ka q0.le
  have h2 := mul_le_mul_of_nonneg_left Kb P0
  have e : q * (1.991 + c * X) / 0.968 = q * ((1.991 + c * X) / 0.968) := by ring
  rw [e]; linarith

set_option maxHeartbeats 400000 in
/-- `S ≥ 16.45/q - 34.13 - c₂ k/(2-k)` on `P ≤ p_*` -/
lemma s06_S2 {a b q P k c c2 K X : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (hb : 0 < b) (b1 : b ≤ 0.06)
    (hs : a + b < 1) (q0 : 0 < q) (P0 : 0 ≤ P) (P1 : P ≤ 0.048) (k0 : 0 ≤ k) (kK : k ≤ K) (K2 : K < 2)
    (hc : 0.95 - 0.069825 * ((2 - K) / (2 + K)) ≤ c) (c0 : 0 ≤ c) (c22 : 17.183 * c ≤ c2) (hx : k / (2 - k) ≤ X) :
    16.45 / q - 34.13 - c2 * X
      ≤ 2 * (1 - (q * Kj a k + P * Kj b (-(a - b)))) / (0.06 / (1 - a) * ((1 - a ^ 2) * q / Gamma (2 - a))) := by
  have k2 : k < 2 := lt_of_le_of_lt kK K2
  have x0 : 0 ≤ k / (2 - k) := div_nonneg k0 (by linarith)
  have X0 : 0 ≤ X := x0.trans hx
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  obtain ⟨G, _⟩ := s06_Ga ha ha'
  have G0 : 0 < Gamma (2 - a) := by linarith
  have G1 : Gamma (2 - a) ≤ 1 := by
    have h := (ps_Ga (n := 1 - a) (by linarith) (by linarith)).1
    rw [show 1 + (1 - a) = 2 - a by ring] at h
    rw [le_div_iff₀ G0] at h
    have f : 1 ≤ 1 + 0.57 * (1 - a) - 0.834 * (1 - a) ^ 2 := by
      nlinarith only [n0, mul_nonneg nn.le (sub_nonneg.2 n1)]
    have := mul_le_mul_of_nonneg_right f G0.le
    linarith only [this, h]
  have A := (s06_AB ha ha' hb b1 q0 P0).2.1
  set rA : ℝ := 0.06 / (1 - a) * ((1 - a ^ 2) * q / Gamma (2 - a)) with hrA
  have er : rA = 0.06 * (2 - (1 - a)) * q / Gamma (2 - a) := by
    rw [hrA]
    have := nn.ne'
    have := G0.ne'
    field_simp
    ring
  have rl : 0.1164 * q ≤ rA := by
    rw [er, le_div_iff₀ G0]
    have h1 := mul_le_mul_of_nonneg_left G1 (show 0 ≤ 0.1164 * q by linarith)
    have h2 : 0.1164 * q ≤ 0.06 * (2 - (1 - a)) * q := mul_le_mul_of_nonneg_right (by linarith) q0.le
    linarith
  have r0 : 0 < rA := lt_of_lt_of_le (by linarith) rl
  have h := s06_Ka ha ha' k0 k2
  have co := s06_coef k0 kK K2 hc
  have m1 := mul_le_mul_of_nonneg_left co x0
  have m2 := mul_le_mul_of_nonneg_right hx c0
  have GK : Gamma (2 - a) * Kj a k ≤ 2 - 3.9 * (1 - a) ^ 2 + c * X := by linarith only [h, m1, m2]
  have Kb := s06_Kb ha ha' hb b1 hs
  -- the three terms
  have t1 : 2 / (0.12025 * q) ≤ 2 / rA := div_le_div_of_nonneg_left (by norm_num) r0 A
  have t3 : 2 * (P * Kj b (-(a - b))) / rA ≤ 2 * (0.048 * 0.21) / (0.1164 * q) := by
    have h1 : P * Kj b (-(a - b)) ≤ 0.048 * 0.21 :=
      (mul_le_mul_of_nonneg_left Kb P0).trans (mul_le_mul_of_nonneg_right P1 (by norm_num))
    exact div_le_div₀ (by norm_num) (by linarith) (by linarith) rl
  have t2 : 2 * (q * Kj a k) / rA ≤ 34.13 + c2 * X := by
    have e : 2 * (q * Kj a k) / rA = 2 * (Gamma (2 - a) * Kj a k) / (0.06 * (2 - (1 - a))) := by
      rw [er]
      have := G0.ne'
      have := q0.ne'
      have : (2 - (1 - a)) ≠ 0 := by intro h; linarith
      field_simp
    have d : 0 < 0.06 * (2 - (1 - a)) := mul_pos (by norm_num) (by linarith)
    rw [e, div_le_iff₀ d]
    have h1 : 2 * (2 - 3.9 * (1 - a) ^ 2) ≤ 34.13 * (0.06 * (2 - (1 - a))) := by
      set n := 1 - a
      nlinarith only [n0, n1, mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1)]
    have h2 : 2 * (c * X) ≤ c2 * X * (0.06 * (2 - (1 - a))) := by
      have h3 : 2 * c ≤ c2 * (0.06 * (2 - (1 - a))) := by
        have h4 := mul_le_mul c22 (show (0.1164:ℝ) ≤ 0.06 * (2 - (1 - a)) by linarith) (by norm_num)
          (le_trans (by linarith) c22)
        linarith
      have := mul_le_mul_of_nonneg_right h3 X0
      linarith
    linarith only [GK, h1, h2]
  have e : 2 * (1 - (q * Kj a k + P * Kj b (-(a - b)))) / rA
      = 2 / rA - 2 * (q * Kj a k) / rA - 2 * (P * Kj b (-(a - b))) / rA := by ring
  have v : 16.45 / q ≤ 2 / (0.12025 * q) - 2 * (0.048 * 0.21) / (0.1164 * q) := by
    have e : 2 / (0.12025 * q) - 2 * (0.048 * 0.21) / (0.1164 * q)
        = (2 / 0.12025 - 2 * (0.048 * 0.21) / 0.1164) / q := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) q0.le
  rw [e]; linarith
end facts

set_option maxHeartbeats 400000 in
lemma s06_XR {a g l q M k : ℝ} (g0 : 0 < g) (gl : g ≤ l) (l1 : l ≤ 1) (l0 : 0 < l) (q0 : 0 < q) (ek : k = l - g)
    (slope : q * (g + l) ≤ M ^ (1 - a) * g) :
    ∀ N : ℝ, M ^ (1 - a) ≤ N → q < N → k / (2 - k) ≤ 1 - 2 * q / N ∧ q / (N - q) ≤ g / l ∧ k ≤ 1 - g / l := by
  intro N hN qN
  have h : q * (g + l) ≤ N * g := slope.trans (mul_le_mul_of_nonneg_right hN g0.le)
  obtain ⟨_, x, r⟩ := s06_I g0 gl l1 q0 (q0.trans qN) h
  refine ⟨by rw [ek]; exact x, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) l0]; linarith
  · have e : g / l * l = g := by field_simp
    have R1 : g / l ≤ 1 := (div_le_one l0).2 gl
    have := mul_le_of_le_one_right (sub_nonneg.2 R1) l1
    have e2 : (1 - g / l) * l = l - g := by rw [sub_mul, one_mul, e]
    rw [ek]; linarith

set_option maxHeartbeats 400000 in
lemma s06_pow05 {a M : ℝ} (M0 : 0 < M) (n0 : 0.05 ≤ 1 - a) :
    ∀ c d : ℝ, M ≤ c → c ≤ 1 → c ≤ d ^ 20 → 0 ≤ d → M ^ (1 - a) ≤ d := by
  intro c d h c1 cd d0
  have M1 : M ≤ 1 := h.trans c1
  have h1 : M ^ (1 - a) ≤ M ^ (0.05:ℝ) := rpow_le_rpow_of_exponent_ge M0 M1 n0
  have h2 : M ^ (0.05:ℝ) ≤ (d ^ 20) ^ (0.05:ℝ) := rpow_le_rpow M0.le (h.trans cd) (by norm_num)
  have e : (d ^ 20) ^ (0.05:ℝ) = d := by
    rw [← rpow_natCast, ← rpow_mul d0]; norm_num
  linarith

set_option maxHeartbeats 400000 in
/-- above `.40`: `u < .33` -/
lemma s06_up {a b q P u w g l M : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (hb : 0 < b) (b1 : b ≤ 0.06)
    (q0 : 0 < q) (q4 : q ≤ 0.4485) (P0 : 0 < P) (P48 : P ≤ 0.048) (w0 : 0 < w) (wu : w ≤ u) (u1 : u < 1)
    (past' : w ≤ 1.25 * P) (hg : g = 1 - u) (hl : l = 1 - w) (g0 : 0 < g) (gl : g ≤ l) (l1 : l ≤ 1) (l0 : 0 < l)
    (M0 : 0 < M) (Mn : M ^ (1 - a) < 1.004)
    (XR : ∀ N : ℝ, M ^ (1 - a) ≤ N → q < N → (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / N ∧ q / (N - q) ≤ g / l ∧ u - w ≤ 1 - g / l)
    (pow05 : ∀ c d : ℝ, M ≤ c → c ≤ 1 → c ≤ d ^ 20 → 0 ≤ d → M ^ (1 - a) ≤ d)
    (Mbd : ∀ r : ℝ, r ≤ g / l → M ≤ 1.0522 - 0.8278 * r)
    (hwP : w ≤ P * (u / q) ^ (b / a))
    (hM3 : M ≤ 1 + P * max 1 M ^ b + (1 + P * max 1 M ^ b - 2 * (1 - w)) * ((1 - u) / (1 - w)))
    (q40 : 0.40 ≤ q) : M ^ (1 - a) ≤ 0.961 ∧ u < 0.33 ∧ (0.428 ≤ q → u < 0.222) := by
  have h1 := (XR 1.004 Mn.le (by linarith)).2.1
  have R57 : 0.66 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h1
  have M05 : M ≤ 0.51 := le_trans (Mbd _ R57) (by norm_num)
  have Mn97 : M ^ (1 - a) ≤ 0.97 := pow05 _ _ M05 (by norm_num) (by norm_num) (by norm_num)
  have h2 := (XR 0.97 Mn97 (by linarith)).2.1
  have R70 : 0.70 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h2
  have lg : 0.94 ≤ l := by linarith
  have e : g / l * l = g := by field_simp
  have uq : u ≤ q := by
    have := mul_le_mul R70 lg (by norm_num) (div_nonneg g0.le l0.le)
    linarith
  have wP : w ≤ P := by
    have h := hwP
    have a0 : 0 < a := by linarith
    have : (u / q) ^ (b / a) ≤ 1 :=
      rpow_le_one (div_nonneg (by linarith) q0.le) ((div_le_one q0).2 uq) (div_nonneg hb.le a0.le)
    exact h.trans (mul_le_of_le_one_right P0.le this)
  have l952 : 0.952 ≤ l := by linarith
  have Mlt : M ≤ 1 := by linarith
  have Mr : M ≤ 1.048 - 0.856 * (g / l) := by
    have h := hM3
    rw [max_eq_left Mlt, one_rpow, mul_one, ← hg, ← hl] at h
    have c : 1 + P - 2 * l ≤ -0.856 := by linarith
    have := mul_le_mul_of_nonneg_right c (div_nonneg g0.le l0.le)
    linarith
  have M45 : M ≤ 0.449 := le_trans Mr (by linarith)
  have Mn961 : M ^ (1 - a) ≤ 0.961 := pow05 _ _ M45 (by norm_num) (by norm_num) (by norm_num)
  have h3 := (XR 0.961 Mn961 (by linarith)).2.1
  have R713 : 0.71 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h3
  refine ⟨Mn961, ?_, fun q428 => ?_⟩
  · have := mul_le_mul R713 l952 (by norm_num) (div_nonneg g0.le l0.le)
    linarith
  · have R80 : 0.80 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h3
    have M37 : M ≤ 0.3632 := le_trans Mr (by linarith)
    have Mn951 : M ^ (1 - a) ≤ 0.951 := pow05 _ _ M37 (by norm_num) (by norm_num) (by norm_num)
    have h4 := (XR 0.951 Mn951 (by linarith)).2.1
    have R818 : 0.818 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h4
    have := mul_le_mul R818 l952 (by norm_num) (div_nonneg g0.le l0.le)
    linarith

set_option maxHeartbeats 400000 in
/-- `q < .428`: `V(q)/q` increases above `.428` -/
lemma s06_qlt {a q P u ρ : ℝ} (n0 : 0.05 ≤ 1 - a) (n1 : 1 - a ≤ 0.06) (nn : 0 < 1 - a) (q0 : 0 < q) (q4 : q ≤ 0.4485)
    (P0 : 0 < P) (hρ : ρ = 0.06 / (1 - a)) (ρ0 : 0 < ρ) (ρ2 : ρ ≤ 1.2) (ρP : ρ ^ 2 * P ≤ 0.048 * ρ) (u0 : 0 < u)
    (vV : s06_V (1 - a) q ≤ ρ ^ 3 * (P * u)) (u222' : 0.428 ≤ q → u < 0.222) : q < 0.428 := by
  by_contra hc
  push Not at hc
  have u222 := u222' hc
  -- `V(q)/q` increases above `.428`
  have v0 := (s06_VW (q := 0.428) (by norm_num) le_rfl).trans (s06_Vn n0 n1 le_rfl (by norm_num))
  have tv : 0.03708 < 1.8025e-6 * s06_r (max 0.428 0.063) ^ 20 * min 1 (0.37 / 0.428) / 0.428 := by
    rw [max_eq_left (by norm_num), min_eq_right (by norm_num)]
    unfold s06_r; norm_num
  have mono : s06_V (1 - a) 0.428 / 0.428 ≤ s06_V (1 - a) q / q := by
    have Cq : 0 < 1.045 - q := by linarith
    have e : ∀ z : ℝ, 0.428 ≤ z → z ≤ 0.4485 → s06_V (1 - a) z / z
        = 0.357 * (0.06 / (1 - a)) ^ 3 * 0.37 * (exp ((log (0.982 / (1.045 - z)) - 0.6371) / (1 - a)) / z ^ 2) := by
      intro z z0 z1
      have zp : 0 < z := by linarith
      rw [s06_V, max_eq_left (by linarith), min_eq_right ((div_le_one zp).2 (by linarith))]
      field_simp
    rw [e _ le_rfl (by norm_num), e q hc q4]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg (by norm_num) nn.le) 3)) (by norm_num))
    rw [div_le_div_iff₀ (by norm_num) (pow_pos q0 2)]
    have Lq : (q - 0.428) / 0.617 ≤ log (0.982 / (1.045 - q)) - log (0.982 / (1.045 - 0.428)) := by
      rw [log_div (by norm_num) Cq.ne', log_div (by norm_num) (by norm_num)]
      have h := one_sub_inv_le_log_of_pos (x := (1.045 - 0.428) / (1.045 - q)) (div_pos (by norm_num) Cq)
      rw [log_div (by norm_num) Cq.ne', inv_div] at h
      have e : 1 - (1.045 - q) / (1.045 - 0.428) = (q - 0.428) / 0.617 := by ring
      linarith
    have lq : log q - log 0.428 ≤ (q - 0.428) / 0.428 := by
      have h := log_le_sub_one_of_pos (x := q / 0.428) (div_pos q0 (by norm_num))
      rw [log_div q0.ne' (by norm_num)] at h
      have e : q / 0.428 - 1 = (q - 0.428) / 0.428 := by ring
      linarith
    have key : 2 * (log q - log 0.428) ≤ (log (0.982 / (1.045 - q)) - 0.6371) / (1 - a)
        - (log (0.982 / (1.045 - 0.428)) - 0.6371) / (1 - a) := by
      have e : (log (0.982 / (1.045 - q)) - 0.6371) / (1 - a) - (log (0.982 / (1.045 - 0.428)) - 0.6371) / (1 - a)
          = (log (0.982 / (1.045 - q)) - log (0.982 / (1.045 - 0.428))) / (1 - a) := by ring
      rw [e, le_div_iff₀ nn]
      have h1 : 2 * (log q - log 0.428) * (1 - a) ≤ 2 * ((q - 0.428) / 0.428) * 0.06 := by
        refine mul_le_mul (by linarith) n1 nn.le ?_
        exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by norm_num))
      have x0 : 0 ≤ q - 0.428 := by linarith
      generalize log (0.982 / (1.045 - q)) - log (0.982 / (1.045 - 0.428)) = D at Lq ⊢
      generalize log q - log 0.428 = L at h1 ⊢
      have t1 : (q - 0.428) / 0.617 = (q - 0.428) * (1000 / 617) := by ring
      have t2 : 2 * ((q - 0.428) / 0.428) * 0.06 = (q - 0.428) * (30 / 107) := by ring
      linarith only [Lq, h1, x0, t1, t2]
    have h := exp_le_exp.2 (show (log (0.982 / (1.045 - 0.428)) - 0.6371) / (1 - a) + 2 * log q
      ≤ (log (0.982 / (1.045 - q)) - 0.6371) / (1 - a) + 2 * log 0.428 by linarith)
    have e2 : ∀ z : ℝ, 0 < z → exp (2 * log z) = z ^ 2 := by
      intro z z0
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log z0]
    rw [exp_add, exp_add, e2 q q0, e2 _ (by norm_num : (0:ℝ) < 0.428)] at h
    exact h
  have h1 : 0.03708 < s06_V (1 - a) q / q :=
    lt_of_lt_of_le tv (le_trans (div_le_div_of_nonneg_right v0 (by norm_num)) mono)
  rw [lt_div_iff₀ q0] at h1
  have h2 : ρ ^ 3 * (P * u) ≤ 1.44 * 0.048 * 0.222 := by
    have e : ρ ^ 3 * (P * u) = (ρ ^ 2 * P) * (ρ * u) := by ring
    rw [e]
    have m1 : ρ ^ 2 * P ≤ 0.048 * 1.2 := ρP.trans (by linarith)
    have m2 : ρ * u ≤ 1.2 * 0.222 := mul_le_mul ρ2 u222.le (by linarith) (by norm_num)
    have := mul_le_mul m1 m2 (mul_nonneg ρ0.le (by linarith)) (by norm_num)
    linarith
  have := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 0.03708 by norm_num)
  linarith

lemma s06_r1 : ∀ z : ℝ, 0.063 ≤ z → z ≤ 0.428 → 1 ≤ s06_r z := by
  intro z z0 z1
  rw [s06_r, le_div_iff₀ (by linarith)]; linarith

set_option maxHeartbeats 400000 in
/-- ONE-STRIP (1) through `q = .40` -/
lemma s06_mid {a b q k g l M A B Θ S X Y ρ P u : ℝ} (q0 : 0 < q) (qlt : q < 0.428) (q40 : q ≤ 0.40)
    (k0 : 0 ≤ k) (k1 : k ≤ 1) (ρ1 : 1 ≤ ρ) (ρ0 : 0 < ρ) (A0 : 0 < A) (B0 : 0 < B) (d0 : 0.88 ≤ a - b)
    (nn : 0 < 1 - a) (X0 : 0 < X) (Y0 : 0 < Y) (hY : Y = ρ * ((a - b) * B / A + k / 3))
    (g0 : 0 < g) (gl : g ≤ l) (l0 : 0 < l) (M0 : 0 < M) (Mn : M ^ (1 - a) < 1.004)
    (three : ∀ V' : ℝ, V' ≤ ρ ^ 3 * (P * u) → 7.1 * X / q + V' / (3 * X) ≤ Y)
    (close : 0 < S → 16 / 9 < S * Y → q < 0.428 →
      q < 0.428 ∧ Θ < 1 ∧ (4/3 : ℝ) ^ 2 * A ^ 2 / (1 - Θ) < 2 * ((a - b) * B + ((4/3 : ℝ) - 1) * k * A))
    (Sge : ∀ c c2 K x : ℝ, k ≤ K → K < 2 → 0.95 - 0.069825 * ((2 - K) / (2 + K)) ≤ c → 0 ≤ c →
      17.183 * c ≤ c2 → k / (2 - k) ≤ x → 16.45 / q - 34.13 - c2 * x ≤ S)
    (XR : ∀ N : ℝ, M ^ (1 - a) ≤ N → q < N → k / (2 - k) ≤ 1 - 2 * q / N ∧ q / (N - q) ≤ g / l ∧ k ≤ 1 - g / l)
    (pow05 : ∀ c d : ℝ, M ≤ c → c ≤ 1 → c ≤ d ^ 20 → 0 ≤ d → M ^ (1 - a) ≤ d)
    (Mbd : ∀ r : ℝ, r ≤ g / l → M ≤ 1.0522 - 0.8278 * r)
    (Vt : 1.8025e-6 * s06_r (max q 0.063) ^ 20 * min 1 (0.37 / q) ≤ ρ ^ 3 * (P * u)) :
    q < 0.428 ∧ Θ < 1 ∧ (4/3 : ℝ) ^ 2 * A ^ 2 / (1 - Θ) < 2 * ((a - b) * B + ((4/3 : ℝ) - 1) * k * A) := by
  have r1 := s06_r1
  set V' : ℝ := 1.8025e-6 * s06_r (max q 0.063) ^ 20 * min 1 (0.37 / q) with hV'
  have V'0 : 0 < V' := by
    have h := r1 (max q 0.063) (le_max_right _ _) (max_le qlt.le (by norm_num))
    have : 0 < min 1 (0.37 / q) := lt_min one_pos (div_pos (by norm_num) q0)
    have : 0 < s06_r (max q 0.063) := by linarith
    positivity
  have am : 0 < S → 0.335 < S ^ 2 * (V' / q) → 16 / 9 < S * Y := fun S0 h =>
    s06_amgm S0 q0 V'0 X0 (three V' Vt) h
  have fin : 0 < S → 0.335 < S ^ 2 * (V' / q) →
      q < 0.428 ∧ Θ < 1 ∧ (4/3 : ℝ) ^ 2 * A ^ 2 / (1 - Θ) < 2 * ((a - b) * B + ((4/3 : ℝ) - 1) * k * A) :=
    fun S0 h => close S0 (am S0 h) qlt
  -- a row: a positive lower bound `z ≤ S`
  have row : ∀ z : ℝ, 0 < z → z ≤ S → 0.335 < z ^ 2 * (V' / q) →
      q < 0.428 ∧ Θ < 1 ∧ (4/3 : ℝ) ^ 2 * A ^ 2 / (1 - Θ) < 2 * ((a - b) * B + ((4/3 : ℝ) - 1) * k * A) := by
    intro z z0 zS h
    refine fin (lt_of_lt_of_le z0 zS) (lt_of_lt_of_le h ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z0.le zS 2) (div_nonneg V'0.le q0.le)
  have x1 : k / (2 - k) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rcases lt_or_ge q 0.07 with q07 | q07
  · have Sl := Sge 0.927 15.94 1 1 k1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x1
    have h16 : 235 ≤ 16.45 / q := by rw [le_div_iff₀ q0]; linarith
    refine row 184 (by norm_num) (by linarith) ?_
    have m1 : min 1 (0.37 / q) = 1 := min_eq_left (by rw [le_div_iff₀ q0]; linarith)
    have rr := r1 (max q 0.063) (le_max_right _ _) (max_le qlt.le (by norm_num))
    have V18 : 1.8025e-6 ≤ V' := by
      rw [hV', m1, mul_one]
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ rr)
    have : 1.8025e-6 / 0.07 ≤ V' / q := div_le_div₀ V'0.le V18 q0 q07.le
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 184 ^ 2 by norm_num)
    have n : (0.335:ℝ) < 184 ^ 2 * (1.8025e-6 / 0.07) := by norm_num
    linarith
  have mq : max q 0.063 = q := max_eq_left (by linarith)
  have R075 : 0.07 ≤ g / l :=
    le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (XR 1.004 Mn.le (by linarith)).2.1
  have M099 : M ≤ 0.995 := le_trans (Mbd _ R075) (by norm_num)
  have Mn1 : M ^ (1 - a) ≤ 1 := rpow_le_one M0.le (by linarith) nn.le
  rcases le_or_gt q 0.325 with q325 | q325
  · have x2 : k / (2 - k) ≤ 1 - 2 * q := by
      have h := (XR 1 Mn1 (by linarith)).1
      rwa [div_one] at h
    have Sl := Sge 0.927 15.94 1 _ k1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x2
    have h16 : 50.6 ≤ 16.45 / q := by rw [le_div_iff₀ q0]; linarith
    have S1090 : 10.90 ≤ S := by
      have e : 16.45 / q - 34.13 - 15.94 * (1 - 2 * q) = 16.45 / q - 50.07 + 31.88 * q := by ring
      have h : 60.97 ≤ 16.45 / q + 31.88 * q + 0.0 := by
        have : 60.97 - 31.88 * q ≤ 16.45 / q := by
          rw [le_div_iff₀ q0]
          nlinarith only [q325, q0]
        linarith
      linarith
    have S0 : 0 < S := by linarith
    by_cases ok : 16 / 9 < S * Y
    · exact close S0 ok qlt
    push Not at ok
    have kS : S * (k / 3) < 16 / 9 := by
      have h1 : k / 3 < Y := by
        have e : Y = ρ * ((a - b) * B / A) + ρ * (k / 3) := by rw [hY]; ring
        have p1 : 0 < ρ * ((a - b) * B / A) := mul_pos ρ0 (div_pos (mul_pos (by linarith) B0) A0)
        have p2 := mul_le_mul_of_nonneg_right ρ1 (show 0 ≤ k / 3 by linarith)
        linarith
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 S0) ok
    have k49 : k ≤ 0.49 := by
      have := mul_le_mul_of_nonneg_right S1090 k0
      linarith
    have x49 : k / (2 - k) ≤ 0.49 / 1.51 := div_le_div₀ (by norm_num) k49 (by norm_num) (by linarith)
    have S1140 : 11.40 ≤ S := by
      have h := Sge 0.909 15.62 0.51 _ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x49
      have h16' : 50.6 ≤ 16.45 / q := h16
      have : (15.62:ℝ) * (0.49 / 1.51) ≤ 5.07 := by norm_num
      linarith
    have k47 : k ≤ 0.47 := by
      have := mul_le_mul_of_nonneg_right S1140 k0
      linarith
    have x47 : k / (2 - k) ≤ 0.47 / 1.53 := div_le_div₀ (by norm_num) k47 (by norm_num) (by linarith)
    have S39 : (16.45 - 39 * q) / q ≤ S := by
      have h := Sge 0.909 15.62 0.51 _ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x47
      have : (15.62:ℝ) * (0.47 / 1.53) ≤ 4.8 := by norm_num
      have e : (16.45 - 39 * q) / q = 16.45 / q - 39 := by field_simp
      linarith
    refine row _ (div_pos (by linarith) q0) S39 ?_
    have m1 : min 1 (0.37 / q) = 1 := min_eq_left (by rw [le_div_iff₀ q0]; linarith)
    have h := s06_row1 q07 q325
    rw [hV', mq, m1, mul_one]
    exact h
  rcases le_or_gt q 0.37 with q37 | q37
  · have R47 : 0.47 ≤ g / l :=
      le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (XR 1.004 Mn.le (by linarith)).2.1
    have M66 : M ≤ 0.665 := le_trans (Mbd _ R47) (by norm_num)
    have Mn98 : M ^ (1 - a) ≤ 0.98 := pow05 _ _ M66 (by norm_num) (by norm_num) (by norm_num)
    have xr := XR 0.98 Mn98 (by linarith)
    have R49 : 0.49 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) xr.2.1
    have Sl := Sge 0.909 15.62 0.51 _ (by linarith [xr.2.2]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) xr.1
    have Sr : (16.45 - 49.75 * q + 31.87 * q ^ 2) / q ≤ S := by
      have e : (16.45 - 49.75 * q + 31.87 * q ^ 2) / q = 16.45 / q - 49.75 + 31.87 * q := by field_simp
      have e2 : 16.45 / q - 34.13 - 15.62 * (1 - 2 * q / 0.98) = 16.45 / q - 49.75 + 31.24 / 0.98 * q := by ring
      have c : 31.87 * q ≤ 31.24 / 0.98 * q := mul_le_mul_of_nonneg_right (by norm_num) q0.le
      linarith
    refine row _ (div_pos (by nlinarith only [q325, q37]) q0) Sr ?_
    have m1 : min 1 (0.37 / q) = 1 := min_eq_left (by rw [le_div_iff₀ q0]; linarith)
    rw [hV', mq, m1, mul_one]
    exact s06_row2 q325.le q37
  · have R60 : 0.58 ≤ g / l :=
      le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (XR 1.004 Mn.le (by linarith)).2.1
    have M58 : M ≤ 0.575 := le_trans (Mbd _ R60) (by norm_num)
    have Mn98 : M ^ (1 - a) ≤ 0.973 := pow05 _ _ M58 (by norm_num) (by norm_num) (by norm_num)
    have R61 : 0.61 ≤ g / l :=
      le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (XR 0.973 Mn98 (by linarith)).2.1
    have M55 : M ≤ 0.548 := le_trans (Mbd _ R61) (by norm_num)
    have Mn971 : M ^ (1 - a) ≤ 0.9704 := pow05 _ _ M55 (by norm_num) (by norm_num) (by norm_num)
    have R615 : 0.615 ≤ g / l :=
      le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (XR 0.9704 Mn971 (by linarith)).2.1
    have M543 : M ≤ 0.5432 := le_trans (Mbd _ R615) (by norm_num)
    have Mn970 : M ^ (1 - a) ≤ 0.97 := pow05 _ _ M543 (by norm_num) (by norm_num) (by norm_num)
    have xr := XR 0.97 Mn970 (by linarith)
    have R616 : 0.61 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) xr.2.1
    have Sl := Sge 0.903 15.52 0.39 _ (by linarith [xr.2.2]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) xr.1
    have Sr : (16.45 - 49.65 * q + 32 * q ^ 2) / q ≤ S := by
      have e : (16.45 - 49.65 * q + 32 * q ^ 2) / q = 16.45 / q - 49.65 + 32 * q := by field_simp
      have e2 : 16.45 / q - 34.13 - 15.52 * (1 - 2 * q / 0.97) = 16.45 / q - 49.65 + 31.04 / 0.97 * q := by ring
      have c : 32 * q ≤ 31.04 / 0.97 * q := mul_le_mul_of_nonneg_right (by norm_num) q0.le
      linarith
    refine row _ (div_pos (by nlinarith only [q37, q40]) q0) Sr ?_
    have m1 : min 1 (0.37 / q) = 0.37 / q := min_eq_right ((div_le_one q0).2 q37.le)
    rw [hV', mq, m1]
    exact s06_row3 q37.le q40

set_option maxHeartbeats 400000 in
/-- ONE-STRIP (1) on `P ≤ p_*` after contact, and `q < .428` there -/
lemma s06_low {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (V : Visit a b φ (0.80 * (1 - a)) t₁ t) :
    let q := Qp a b (dens φ) t; let P := Pp a b (dens φ) t; let u := sl a (dens φ) t; let w := sl b (dens φ) t
    let A := (1 - a ^ 2) * q / Gamma (2 - a); let B := (1 - b ^ 2) * P / Gamma (2 - b)
    let Θ := q * Kj a (u - w) + P * Kj b (-(a - b))
    q < 0.428 ∧ Θ < 1 ∧ (4/3 : ℝ) ^ 2 * A ^ 2 / (1 - Θ) < 2 * ((a - b) * B + ((4/3 : ℝ) - 1) * (u - w) * A) := by
  intro q P u w A B Θ
  have below : P ≤ 0.80 * (1 - a) := V.2.2.2 t (right_mem_Icc.2 V.1)
  have vis := s06_visit hb hab hs p ha ha' V
  have sm := s06_small hb hab hs p ha ha' t below
  have H := adm hb hab hs p t
  have past := s06_past hb hab hs p ha ha' t
  have kc := (s06_Kc hb hab hs p ha ha' t).1
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have q4 : q ≤ 0.4485 := by
    change q ≤ _ at kc; linarith
  have P48 : P ≤ 0.048 := by linarith
  have wn : w ≤ 1 - a := sm.1
  have past' : w ≤ 1.25 * P := past
  have M18 : Mt (dens φ) 1 t ≤ 1.0522 - 0.8278 * ((1 - u) / (1 - w)) := sm.2.1
  have Mn : Mt (dens φ) 1 t ^ (1 - a) < 1.004 := sm.2.2.1
  have M0 : 0 < Mt (dens φ) 1 t := H.M0
  set M := Mt (dens φ) 1 t with hM
  have vV : s06_V (1 - a) q ≤ (0.06 / (1 - a)) ^ 3 * (P * u) := vis.2.2
  set ρ : ℝ := 0.06 / (1 - a) with hρ
  have ρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ nn]; linarith
  have ρ2 : ρ ≤ 1.2 := by rw [hρ, div_le_iff₀ nn]; linarith
  have ρ0 : 0 < ρ := by linarith
  have ρP : ρ ^ 2 * P ≤ 0.048 * ρ := by
    have h1 : ρ * P ≤ 0.048 := by
      have : ρ * P ≤ ρ * (0.80 * (1 - a)) := mul_le_mul_of_nonneg_left below ρ0.le
      have e : ρ * (0.80 * (1 - a)) = 0.048 := by
        rw [hρ]; field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 ρ0.le
    linarith
  set g : ℝ := 1 - u with hg
  set l : ℝ := 1 - w with hl
  have g0 : 0 < g := by linarith
  have gl : g ≤ l := by linarith
  have l1 : l ≤ 1 := by linarith
  have l0 : 0 < l := by linarith
  set k : ℝ := u - w with hk
  have ek : k = l - g := by rw [hk, hg, hl]; ring
  have k0 : 0 ≤ k := by linarith
  have k1 : k ≤ 1 := by linarith
  have slope : q * (g + l) ≤ M ^ (1 - a) * g := (s06_slope (t := t) hb hab hs p).1
  -- `x` and `R` from a bound on `M₁ⁿ`
  have XR : ∀ N : ℝ, M ^ (1 - a) ≤ N → q < N → k / (2 - k) ≤ 1 - 2 * q / N ∧ q / (N - q) ≤ g / l ∧ k ≤ 1 - g / l :=
    s06_XR g0 gl l1 l0 q0 ek slope
  -- powers of `M₁ < 1`
  have pow05 : ∀ c d : ℝ, M ≤ c → c ≤ 1 → c ≤ d ^ 20 → 0 ≤ d → M ^ (1 - a) ≤ d := s06_pow05 M0 n0
  have Mbd : ∀ r : ℝ, r ≤ g / l → M ≤ 1.0522 - 0.8278 * r := by
    intro r hr
    linarith
  have AB := s06_AB ha ha' hb b1 q0 P0.le
  have A0 : 0 < A := AB.1
  have ρA : ρ * A ≤ 0.12025 * q := AB.2.1
  have BP : P ≤ B := AB.2.2
  have B0 : 0 < B := lt_of_lt_of_le P0 BP
  set S : ℝ := 2 * (1 - Θ) / (ρ * A) with hS
  set Y : ℝ := ρ * ((a - b) * B / A + k / 3) with hY
  have d0 : 0.88 ≤ a - b := by linarith
  have ρA0 : 0 < ρ * A := mul_pos ρ0 A0
  have Y0 : 0 < Y := by
    refine mul_pos ρ0 (add_pos_of_pos_of_nonneg (div_pos (mul_pos (by linarith) B0) A0) (by linarith))
  -- (3)
  set X : ℝ := ρ ^ 2 * P with hX
  have X0 : 0 < X := mul_pos (pow_pos ρ0 2) P0
  have three : ∀ V' : ℝ, V' ≤ ρ ^ 3 * (P * u) → 7.1 * X / q + V' / (3 * X) ≤ Y := by
    intro V' hV
    have h1 : 7.31 * X / q ≤ ρ * ((a - b) * B / A) := by
      have e : ρ * ((a - b) * B / A) = ρ ^ 2 * ((a - b) * B) / (ρ * A) := by field_simp
      rw [e, div_le_div_iff₀ q0 ρA0]
      have m1 : 7.31 * X * (ρ * A) ≤ 7.31 * X * (0.12025 * q) := mul_le_mul_of_nonneg_left ρA (by linarith)
      have m2 : 0.88 * P ≤ (a - b) * B := mul_le_mul d0 BP P0.le (by linarith)
      have m3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ ρ ^ 2 * q from mul_nonneg (sq_nonneg _) q0.le)
      have Xq : 0 ≤ X * q := mul_nonneg X0.le q0.le
      have e2 : ρ ^ 2 * q * (0.88 * P) = 0.88 * (X * q) := by rw [hX]; ring
      linarith
    have h2 : V' / (3 * X) ≤ ρ * u / 3 := by
      rw [div_le_iff₀ (by linarith)]
      have e : ρ * u / 3 * (3 * X) = ρ ^ 3 * (P * u) := by rw [hX]; ring
      linarith
    have h3 : ρ * k / 3 ≥ ρ * u / 3 - 1.25 * X / 3 := by
      have m1 : ρ * w ≤ ρ * (1.25 * P) := mul_le_mul_of_nonneg_left past' ρ0.le
      have m2 : ρ * P ≤ ρ ^ 2 * P := by
        have := mul_le_mul_of_nonneg_left ρ1 (mul_nonneg ρ0.le P0.le)
        linarith
      have e : ρ * k = ρ * u - ρ * w := by rw [hk]; ring
      rw [hX]; linarith
    have h4 : 1.25 * X / 3 ≤ 0.1869 * X / q := by
      rw [le_div_iff₀ q0]
      have := mul_le_mul_of_nonneg_left q4 X0.le
      linarith
    have e : Y = ρ * ((a - b) * B / A) + ρ * k / 3 := by rw [hY]; ring
    have e2 : 7.31 * X / q - 0.1869 * X / q = 7.1231 * (X / q) := by ring
    have e3 : 7.1 * X / q = 7.1 * (X / q) := by ring
    have := div_nonneg X0.le q0.le
    linarith
  have close : 0 < S → 16 / 9 < S * Y → q < 0.428 →
      q < 0.428 ∧ Θ < 1 ∧ (4/3 : ℝ) ^ 2 * A ^ 2 / (1 - Θ) < 2 * ((a - b) * B + ((4/3 : ℝ) - 1) * k * A) := by
    intro S0 SY qq
    have Θ1 : Θ < 1 := by
      have := (div_pos_iff_of_pos_right ρA0).1 S0
      linarith
    refine ⟨qq, Θ1, ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    have e : S * Y = 2 * (1 - Θ) * ((a - b) * B + k * A / 3) / A ^ 2 := by
      rw [hS, hY]
      have := A0.ne'
      have := ρ0.ne'
      field_simp
    rw [e, lt_div_iff₀ (pow_pos A0 2)] at SY
    linarith
  -- the `S` bound
  have Sge : ∀ c c2 K x : ℝ, k ≤ K → K < 2 → 0.95 - 0.069825 * ((2 - K) / (2 + K)) ≤ c → 0 ≤ c →
      17.183 * c ≤ c2 → k / (2 - k) ≤ x → 16.45 / q - 34.13 - c2 * x ≤ S := by
    intro c c2 K x kK K2 hc c0 c22 hx
    exact s06_S2 ha ha' hb b1 hs q0 P0.le P48 k0 kK K2 hc c0 c22 hx
  have qM : q < M ^ (1 - a) ∨ M ^ (1 - a) ≤ q := lt_or_ge _ _
  -- the table function is below `ρ³ P u`
  have tab : q ≤ 0.428 → 1.8025e-6 * s06_r (max q 0.063) ^ 20 * min 1 (0.37 / q) ≤ ρ ^ 3 * (P * u) := fun h =>
    ((s06_VW q0 h).trans (s06_Vn n0 n1 h q0)).trans vV
  have up : 0.40 ≤ q → M ^ (1 - a) ≤ 0.961 ∧ u < 0.33 ∧ (0.428 ≤ q → u < 0.222) := by
    have hwP : w ≤ P * (u / q) ^ (b / a) := H.wP
    have hM3 : M ≤ 1 + P * max 1 M ^ b + (1 + P * max 1 M ^ b - 2 * (1 - w)) * ((1 - u) / (1 - w)) := H.M3
    exact s06_up ha ha' hb b1 q0 q4 P0 P48 w0 wu u1 past' hg hl g0 gl l1 l0 M0 Mn XR pow05 Mbd hwP hM3
  have qlt : q < 0.428 :=
    s06_qlt n0 n1 nn q0 q4 P0 hρ ρ0 ρ2 ρP (lt_of_lt_of_le w0 wu) vV (fun h => (up (by linarith)).2.2 h)
  have Vt := tab qlt.le
  rcases le_or_gt q 0.40 with q40 | q40
  swap
  · -- from `.40` up
    obtain ⟨Mn961, u33, _⟩ := up q40.le
    have xr := XR 0.961 Mn961 (by linarith)
    have R70 : 0.70 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) xr.2.1
    have k39 : k ≤ 0.39 := by linarith [xr.2.2]
    have Sl := Sge 0.903 15.52 0.39 _ k39 (by norm_num) (by norm_num) (by norm_num) (by norm_num) xr.1
    have Sl' : 16.45 / q - 49.65 + 32.29 * q ≤ S := by
      have e : 16.45 / q - 34.13 - 15.52 * (1 - 2 * q / 0.961) = 16.45 / q - 49.65 + 31.04 / 0.961 * q := by ring
      have c : 32.29 * q ≤ 31.04 / 0.961 * q := mul_le_mul_of_nonneg_right (by norm_num) q0.le
      linarith
    have V0 : 1.8025e-6 * s06_r q ^ 20 * (0.37 / q) ≤ ρ ^ 3 * (P * u) := by
      rw [max_eq_left (by linarith), min_eq_right ((div_le_one q0).2 (by linarith))] at Vt
      exact Vt
    have XV : ρ ^ 3 * (P * u) / 0.396 ≤ X := by
      rw [div_le_iff₀ (by norm_num)]
      have e : ρ ^ 3 * (P * u) = X * (ρ * u) := by rw [hX]; ring
      rw [e]
      have : ρ * u ≤ 0.396 := by
        have := mul_le_mul ρ2 u33.le (by linarith) (by norm_num)
        linarith
      exact mul_le_mul_of_nonneg_left this X0.le
    have T := s06_top (q := q) (V := ρ ^ 3 * (P * u)) (Y := Y) q40.le qlt.le V0 XV (three _ le_rfl)
    refine close (lt_of_lt_of_le T.2 Sl') (lt_of_lt_of_le T.1 (mul_le_mul_of_nonneg_right Sl' Y0.le)) qlt
  -- through `.40`
  exact s06_mid q0 qlt q40 k0 k1 ρ1 ρ0 A0 B0 d0 nn X0 Y0 hY g0 gl l0 M0 Mn three close Sge XR pow05 Mbd Vt
end
end Smol1
