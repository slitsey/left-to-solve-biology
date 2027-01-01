import Pos.S10d2
import Pos.S10c
import Pos.Pass8
/-! S10, EXCURSION-RISE (PAPER.md 7105-7249): `s10_low`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s10t_D {a q : ℝ} (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (q0 : 0 ≤ q) (q4 : q < 0.418) :
    let D := (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q
    0 ≤ D ∧ 1.35 * (q/(1.083 - q)) ≤ D ∧ (0.30 ≤ q → 1.57 * (q/(1.083 - q)) ≤ D) := by
  intro D
  have C := s10t_C (n := 1-a) (by linarith) (by linarith)
  have d1 : 0 < (2.2:ℝ)^(1-a) - q := by linarith [C.1]
  have d2 : 0 < 1.083 - q := by linarith
  set t := q/(1.083 - q) with ht
  have t0 : 0 ≤ t := div_nonneg q0 d2.le
  have tT : t ≤ ps_Tq a q := div_le_div_of_nonneg_left q0 d1 (by linarith [C.2])
  have T0 : 0 ≤ ps_Tq a q := t0.trans tT
  have sq' : t^2 ≤ (ps_Tq a q)^2 := pow_le_pow_left₀ t0 tT 2
  have eD : D = 1.35 * ps_Tq a q + 0.60 * (ps_Tq a q)^2 := by simp only [D]; ring
  have D0 : 0 ≤ D := by
    rw [eD]; exact add_nonneg (mul_nonneg (by norm_num) T0) (mul_nonneg (by norm_num) (sq_nonneg _))
  refine ⟨D0, by rw [eD]; linarith [sq_nonneg (ps_Tq a q)], fun c => ?_⟩
  have t3 : 0.383 ≤ t := by rw [ht, le_div_iff₀ d2]; linarith
  have h := mul_le_mul_of_nonneg_right t3 t0
  rw [eD]
  have e : t^2 = t*t := sq t
  linarith

lemma s10t_FD {q P F Ka Kb κa κb : ℝ} (q0 : 0 ≤ q) (P0 : 0 ≤ P) (h1 : Ka ≤ κa) (h2 : Kb ≤ κb) (h : F ≤ 1 - q*κa - P*κb) :
    F ≤ 1 - q*Ka - P*Kb := by
  have := mul_le_mul_of_nonneg_left h1 q0
  have := mul_le_mul_of_nonneg_left h2 P0
  linarith

/-- the shift `.60 A` -/
lemma s10t_v6 {a q v : ℝ} (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (q0 : 0 ≤ q) (q4 : q < 0.418)
    (vA : v = 0.6 * ((1 - a^2) * q / Real.Gamma (2 - a))) :
    0 ≤ v ∧ v ≤ 0.1206 * q ∧ v ≤ 0.0505 := by
  have AB := s10t_AB (b := (1-a)/2) (q := q) (P := 0) ha ha' (by linarith) (by linarith) q0 le_rfl
  simp only [] at AB
  obtain ⟨A1, A2, -, -, -⟩ := AB
  set A := (1 - a^2) * q / Real.Gamma (2 - a) with hA
  have A0 : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) q0) A1
  have h := mul_le_mul_of_nonneg_right (show 1 - a ≤ 0.1 by linarith) q0
  refine ⟨by rw [vA]; linarith, by rw [vA]; linarith, by rw [vA]; linarith⟩

set_option maxHeartbeats 400000 in
/-- rows one and two of (3): `q ≤ .30` -/
lemma s10t_low12 {a b q P u w M Mb α j F : ℝ} (H : s10t_Pt a b q P u w M Mb) (c : q ≤ 0.30) (F0 : 0 < F)
    (Fq : F = s10t_F12 q)
    (price : ∀ X, 0 < X → s10_U (1-a) q ≤ P*X → 1.261 * ((1-a)*q)^2 / F < α*P + 0.12*((1-a)*q)*X + j*((1-a)*q)^2)
    (hm : ∀ v A B X G : ℝ, 1.97 * ((1-a)*q) ≤ A → A ≤ 2.01 * ((1-a)*q) → P ≤ B → B ≤ 1.042 * P →
      0 ≤ v → G = 1 - a + (1 - u) + v → 0.07 ≤ G → (0.22 ≤ q → 0.32 ≤ G) → X - (u - w) ≤ w →
      α*P + 0.12*((1-a)*q)*X + j*((1-a)*q)^2 ≤ 0.4089*P + 0.12*((1-a)*q)*(u-w) + (0.6 - 0.6^2/2)*A*((1-a)*q)
        + (0.6 + 2*(0.88-0.6)*(1-0.2/G))*B*((1-a)*q) - (0.88-0.6)^2/2*(1/G-1)*A*((1-a)*q)
        + 2*((1-a)*q)/A*(1-0.04/G)*B^2)
    (PX : s10_U (1-a) q ≤ P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w)) :
    s10_sign a b q P u w 1.12 (0.6 * ((1 - a^2) * q / Real.Gamma (2 - a))) True := by
  have ha := H.ha
  have ha' := H.ha'
  have q0 := H.q0
  have q4 := H.q4
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have Pm := s10t_Pmax H
  have D := s10t_D ha ha' q0.le q4
  simp only [] at D
  set Dv := (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q with hDv
  set v := 0.6 * ((1 - a^2) * q / Real.Gamma (2 - a)) with hv
  obtain ⟨v0, v1, v2⟩ := s10t_v6 ha ha' q0.le q4 hv
  set X := u - Dv * w with hX
  have U0 : 0 < s10_U (1-a) q := by
    unfold s10_U
    refine mul_pos (mul_pos (by norm_num) (exp_pos _)) ?_
    split_ifs
    · exact exp_pos _
    · exact one_pos
  have X0 : 0 < X := pos_of_mul_pos_right (lt_of_lt_of_le U0 PX) H.P0.le
  -- the slope
  set i := q/1.016 with hi
  have ei : i = q * (125/127) := by rw [hi]; ring
  have i00 : 0 ≤ i := div_nonneg q0.le (by norm_num)
  have i1 : i < 1/2 := by linarith
  have I := s10t_I H (i := i) (N := 1.016) (by norm_num) (s10t_M_all H) (by rw [hi, div_mul_cancel₀]; norm_num)
  have Di : i/(1-i) ≤ Dv := by
    refine le_trans ?_ D.2.1
    rw [show 1.35 * (q/(1.083 - q)) = 1.35 * q/(1.083 - q) by ring,
      div_le_div_iff₀ (by linarith) (by linarith), ei]
    have h := mul_nonneg q0.le (show 0 ≤ 1.35 * (1 - q * (125/127)) - (125/127) * (1.083 - q) by linarith)
    linarith
  obtain ⟨-, kK⟩ := s10t_X wu u1 w0 i00 i1 I Di
  have k0 : 0 ≤ u - w := by linarith
  set K := (1 - 2*i)/(1 - i) with hK
  have i9 : 0 < 1 - i := by linarith
  have Kb : K ≤ 1 - i := by
    rw [hK, div_le_iff₀ i9]
    have e : (1 - i) * (1 - i) = 1 - 2*i + i^2 := by ring
    linarith [sq_nonneg i]
  set vb := 0.1206 * q with hvb
  have vb0 : 0 ≤ vb := mul_nonneg (by norm_num) q0.le
  have Kv1 : K + vb < 1 := by linarith
  have vi : vb * (1 - i) ≤ 0.0362 := by
    have := mul_le_mul_of_nonneg_left (show 1 - i ≤ 1 by linarith) vb0
    linarith
  have z := s10t_z (i := i) (v := vb) (j := u - w + v) i1.le i00 vb0 (by linarith) (by rw [← hK]; linarith)
    (by rw [← hK]; linarith)
  have cost : 0.941 * (2*vb*(1-i)^2/(1 - vb*(1-i))) ≤ 0.26 * q := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have h1 : (1-i)^2 ≤ 1 := by
      have := pow_le_pow_left₀ i9.le (show 1 - i ≤ 1 by linarith) 2
      simpa using this
    have h2 := mul_le_mul_of_nonneg_left h1 vb0
    have h3 := mul_le_mul_of_nonneg_left (show 0.9638 ≤ 1 - vb*(1-i) by linarith) (show 0 ≤ 0.26 * q from mul_nonneg (by norm_num) q0.le)
    linarith
  have Ka : Kj a (u - w + v) ≤ 2.066 + 0.941 * (1 - 2*i) + 0.26 * q := by
    have h := s10t_Ka1 (n := 1-a) (j := u - w + v) n0 n1 (by linarith) (by linarith)
    rw [show (1:ℝ) - (1-a) = a by ring] at h
    have c1 : 0 ≤ 1 - 0.85 * (1-a) := by linarith
    have h2 := mul_le_mul (show 1 - 0.85 * (1-a) ≤ 0.941 by linarith) z (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 0.941)
    linarith
  have Kbb : Kj b (v - (a - b)) ≤ 0.329 := by
    have h := (s10t_Kb (n := 1-a) (v := v) H.b0 H.bn n1 (by linarith)).1 v0
    rwa [show (1:ℝ) - (1-a) - b = a - b by ring] at h
  have FD : F ≤ 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) := by
    refine s10t_FD q0.le H.P0.le Ka Kbb ?_
    rw [Fq, s10t_F12]
    have e : q * (2.066 + 0.941 * (1 - 2*i) + 0.26 * q) = 3.007 * q - (0.941 * 2 * (125/127) - 0.26) * q^2 := by
      rw [ei]; ring
    rw [e]
    have := sq_nonneg q
    linarith
  set G := 1 - a + (1 - u) + v with hG
  have G7 : 0.07 ≤ G := by linarith
  have G32 : 0.22 ≤ q → 0.32 ≤ G := by
    intro c2
    have wl : w ≤ 1.19 * P := by
      have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.19) (le_trans (by norm_num : (1:ℝ) ≤ 0.22 * 1.19^9)
        (mul_le_mul_of_nonneg_right c2 (by norm_num)))
      have := mul_le_mul_of_nonneg_left r H.P0.le
      linarith [H.wP]
    have r : 0.276 * (1 - i) ≤ i := by rw [ei]; linarith
    have g := s10t_R u1 wu (by linarith) I r
    linarith
  have Xk : X - (u - w) ≤ w := by
    have := mul_nonneg D.1 w0.le
    rw [hX]; linarith
  have G0 : 0 < G := by linarith
  exact s10t_core (v := v) (σ := 0.6) (S := (1-a)*q) (α := α) (j := j) (F := F) (X := X) (G := G)
    ha ha' H.b0 H.bn q0 H.P0 k0 rfl F0 FD hv (by norm_num) hG G0 (price X X0 PX)
    (fun A B h1 h2 h3 h4 => hm v A B X G h1 h2 h3 h4 v0 hG G7 G32 Xk)

set_option maxHeartbeats 400000 in
lemma s10t_row1 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c : q ≤ 0.22)
    (PX : s10_U (1-a) q ≤ P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w)) :
    s10_sign a b q P u w 1.12 (0.6 * ((1 - a^2) * q / Real.Gamma (2 - a))) True := by
  have q0 := H.q0
  have n0 : 0.07 ≤ 1 - a := by linarith [H.ha']
  have n1 : 1 - a ≤ 0.10 := by linarith [H.ha]
  have np : 0 < 1 - a := by linarith
  have Fp : 0 < s10t_F12 q := by unfold s10t_F12; linarith [sq_nonneg q]
  have F1 : s10t_F12 q ≤ 1 := by
    unfold s10t_F12; nlinarith only [q0, c, mul_nonneg (sub_nonneg.2 c) q0.le]
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S1 : S ≤ 0.022 := by
    have := mul_le_mul n1 c q0.le (by norm_num : (0:ℝ) ≤ 0.10); linarith
  have wq : q * w ≤ 0.2604 * P := by
    have h : q * q ^ (-(1/9) : ℝ) ≤ 0.2604 := by
      have e : q * q ^ (-(1/9) : ℝ) = q ^ ((8:ℝ)/9) := by
        rw [show (8:ℝ)/9 = 1 + -(1/9) by norm_num, rpow_add q0, rpow_one]
      rw [e]
      refine (rpow_le_rpow q0.le c (by norm_num)).trans ?_
      have k : (0.22:ℝ)^8 ≤ 0.2604^9 := by norm_num
      have m := rpow_le_rpow (by positivity) k (by norm_num : (0:ℝ) ≤ 1/9)
      rw [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast (by norm_num) (by norm_num)] at m
      have e2 : ((0.22:ℝ)^8) ^ (((9:ℕ):ℝ)⁻¹) = (0.22:ℝ) ^ ((8:ℝ)/9) := by
        rw [← rpow_natCast (0.22:ℝ) 8, ← rpow_mul (by norm_num)]; norm_num
      rwa [e2] at m
    have h1 := mul_le_mul_of_nonneg_left H.wP q0.le
    have h2 := mul_le_mul_of_nonneg_left h H.P0.le
    linarith
  refine s10t_low12 (α := 0.395) (j := -0.23) H (by linarith) Fp rfl ?_ ?_ PX
  · intro X X0 hPX
    refine s10t_six S0 H.P0 X0 (by norm_num) Fp (by linarith) hPX ?_
    have e : 1.261 - (-0.23) * s10t_F12 q ≤ 1.491 := by linarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) e 2) (pow_nonneg S0.le 3)) ?_
    exact s10t_w1 n0 n1 q0 c
  · intro v A B X G A1 A2 B1 B2 v0 hG G7 _ Xk
    rw [← hS]
    have A0 : 0 < A := by linarith
    have B0 : 0 ≤ B := le_trans H.P0.le B1
    have G0 : 0 < G := by linarith
    have iG : 1/G ≤ 100/7 := by rw [div_le_iff₀ G0]; linarith
    have iG0 : 0 ≤ 1/G := (one_div_pos.2 G0).le
    have e2 : 0.2/G = 0.2 * (1/G) := by ring
    have e4 : 0.04/G = 0.04 * (1/G) := by ring
    refine s10t_main (β := -0.4585) (γ := 0) (κ := 0.00313) S0.le H.P0.le ?_ ?_ ?_ ?_ ?_
    · have h := mul_le_mul_of_nonneg_right (show -0.101 ≤ (0.6 - 0.6^2/2) - (0.88-0.6)^2/2*(1/G-1) by
        linarith) A0.le
      linarith
    · have h := mul_le_mul_of_nonneg_right (show -0.44 ≤ 0.6 + 2*(0.88-0.6)*(1-0.2/G) by rw [e2]; linarith) B0
      linarith
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) A0.le) (by rw [e4]; linarith)) (sq_nonneg _)
    · have h1 := mul_le_mul_of_nonneg_left Xk (show 0 ≤ 0.12 * S from mul_nonneg (by norm_num) S0.le)
      have h2 := mul_le_mul n1 wq (mul_nonneg q0.le H.w0.le) (by norm_num : (0:ℝ) ≤ 0.10)
      have e : 0.12 * S * w = 0.12 * ((1-a) * (q*w)) := by rw [hS]; ring
      have := H.P0
      linarith
    · linarith

set_option maxHeartbeats 400000 in
lemma s10t_row2 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c0 : 0.22 ≤ q) (c : q ≤ 0.30)
    (PX : s10_U (1-a) q ≤ P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w)) :
    s10_sign a b q P u w 1.12 (0.6 * ((1 - a^2) * q / Real.Gamma (2 - a))) True := by
  have q0 := H.q0
  have n0 : 0.07 ≤ 1 - a := by linarith [H.ha']
  have n1 : 1 - a ≤ 0.10 := by linarith [H.ha]
  have np : 0 < 1 - a := by linarith
  have Fp : 0 < s10t_F12 q := by
    unfold s10t_F12; nlinarith only [c0, c, mul_nonneg (sub_nonneg.2 c) (show (0:ℝ) ≤ 2.531 - 1.59*(q+0.30) by linarith)]
  have F1 : s10t_F12 q ≤ 1 := by
    unfold s10t_F12; nlinarith only [q0, c, mul_nonneg (sub_nonneg.2 c) q0.le]
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S1 : S ≤ 0.03 := by
    have := mul_le_mul n1 c q0.le (by norm_num : (0:ℝ) ≤ 0.10); linarith
  have S2 : 0.0154 ≤ S := by
    have := mul_le_mul n0 c0 (by norm_num) np.le; linarith
  have wl : w ≤ 1.19 * P := by
    have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.19) (le_trans (by norm_num : (1:ℝ) ≤ 0.22 * 1.19^9)
      (mul_le_mul_of_nonneg_right c0 (by norm_num)))
    have := mul_le_mul_of_nonneg_left r H.P0.le
    linarith [H.wP]
  refine s10t_low12 (α := 0.408) (j := 0.65) H c Fp rfl ?_ ?_ PX
  · intro X X0 hPX
    refine s10t_six S0 H.P0 X0 (by norm_num) Fp (by linarith) hPX ?_
    exact s10t_w2 n0 n1 c0 c
  · intro v A B X G A1 A2 B1 B2 v0 hG _ G32' Xk
    rw [← hS]
    have G32 := G32' c0
    have A0 : 0 < A := by linarith
    have B0 : 0 ≤ B := le_trans H.P0.le B1
    have G0 : 0 < G := by linarith
    have iG : 1/G ≤ 3.125 := by rw [div_le_iff₀ G0]; linarith
    have e2 : 0.2/G = 0.2 * (1/G) := by ring
    have e4 : 0.04/G = 0.04 * (1/G) := by ring
    refine s10t_main (β := 0.81) (γ := 0) (κ := 0.0043) S0.le H.P0.le ?_ ?_ ?_ ?_ ?_
    · have h := mul_le_mul_of_nonneg_right (show 0.3367 ≤ (0.6 - 0.6^2/2) - (0.88-0.6)^2/2*(1/G-1) by
        linarith) A0.le
      linarith
    · have h := mul_le_mul_of_nonneg_right (show 0.81 ≤ 0.6 + 2*(0.88-0.6)*(1-0.2/G) by rw [e2]; linarith) B0
      linarith
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) A0.le) (by rw [e4]; linarith)) (sq_nonneg _)
    · have h1 := mul_le_mul_of_nonneg_left Xk (show 0 ≤ 0.12 * S from mul_nonneg (by norm_num) S0.le)
      have h2 := mul_le_mul S1 wl H.w0.le (by norm_num : (0:ℝ) ≤ 0.03)
      have := H.P0
      linarith
    · linarith

set_option maxHeartbeats 400000 in
/-- row three: `D ≥ F₃` -/
lemma s10t_FD3 {a b q P u w v : ℝ} (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (b0 : 0 < b) (bn : b < 1 - a) (q0 : 0 < q) (c0 : 0.30 ≤ q)
    (q4 : q < 0.418) (P0 : 0 < P) (P4 : P ≤ 0.04) (u1 : u < 1) (wu : w ≤ u) (w0 : 0 < w)
    (kK : u - w ≤ (1 - 2*(1.12*q - 0.030))/(1 - (1.12*q - 0.030))) (v0 : 0 ≤ v) (v1 : v ≤ 0.1206 * q) (v2 : v ≤ 0.0505) :
    s10t_F3 q ≤ 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) := by
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  set i := 1.12*q - 0.030 with hi
  have i00 : 0 ≤ i := by linarith
  have i1 : i < 1/2 := by linarith
  have i9 : 0 < 1 - i := by linarith
  have k0 : 0 ≤ u - w := by linarith
  set K := (1 - 2*i)/(1 - i) with hK
  have Kb : K ≤ 0.5592 := by
    rw [hK, div_le_iff₀ i9]; linarith
  have K0 : 0 ≤ K := div_nonneg (by linarith) i9.le
  set vb := 0.1206 * q with hvb
  have vb0 : 0 ≤ vb := mul_nonneg (by norm_num) q0.le
  have vb1 : vb ≤ 0.05042 := by linarith
  have vi : vb * (1 - i) ≤ 0.0351 := by
    have := mul_le_mul vb1 (show 1 - i ≤ 0.694 by linarith) i9.le (by norm_num : (0:ℝ) ≤ 0.05042)
    linarith
  have z := s10t_z (i := i) (v := vb) (j := u - w + v) i1.le i00 vb0 (by linarith) (by rw [← hK]; linarith)
    (by rw [← hK]; linarith)
  have cost : 0.91 * (2*vb*(1-i)^2/(1 - vb*(1-i))) ≤ 0.23 * q * (1-i)^2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have h3 := mul_le_mul_of_nonneg_left (show 0.9649 ≤ 1 - vb*(1-i) by linarith)
      (show 0 ≤ 0.23 * q * (1-i)^2 from mul_nonneg (mul_nonneg (by norm_num) q0.le) (sq_nonneg _))
    have h4 := mul_nonneg q0.le (sq_nonneg (1-i))
    have e : 0.91 * (2*vb*(1-i)^2) = 0.2194920 * (q * (1-i)^2) := by rw [hvb]; ring
    rw [e]; linarith
  have Ka : Kj a (u - w + v) ≤ 2.066 + 0.91 * (1 - 2*i) + 0.23 * q * (1-i)^2 := by
    have j0 : 0 ≤ u - w + v := by linarith
    have j1 : u - w + v ≤ 0.61 := by linarith
    have h := s10t_Ka (n := 1-a) (j := u - w + v) (k0 := 0.61) (E := 1.29) n0 n1 j0 j1 (by norm_num)
      (by norm_num [ps_c])
    rw [show (1:ℝ) - (1-a) = a by ring] at h
    have zz : 0 ≤ (u - w + v)/(2 - (u - w + v)) := div_nonneg j0 (by linarith)
    have h2 := mul_le_mul (show 1 - 1.29 * (1-a) ≤ 0.91 by linarith) ((le_max_left _ _).trans z) zz (by norm_num : (0:ℝ) ≤ 0.91)
    linarith
  have Kbb : Kj b (v - (a - b)) ≤ 0.329 := by
    have h := (s10t_Kb (n := 1-a) (v := v) b0 bn n1 (by linarith)).1 v0
    rwa [show (1:ℝ) - (1-a) - b = a - b by ring] at h
  set F := s10t_F3 q with hF
  have Fp : 0 < F := by
    rw [hF]; unfold s10t_F3
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 q4.le) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.418) by linarith)]
  have F1 : F ≤ 0.251 := by
    rw [hF]; unfold s10t_F3
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 c0) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.30) by linarith)]
  have FD : F ≤ 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) := by
    have Ka' : Kj a (u - w + v) ≤ 2.066 + 0.91 * (1.06 - 2.24*q) + (0.0444 - 0.0296*q) := by
      refine Ka.trans ?_
      have e : 1 - 2*i = 1.06 - 2.24*q := by rw [hi]; ring
      have e2 : 1 - i = 1.030 - 1.12*q := by rw [hi]; ring
      have cub : 0.23 * q * (1.030 - 1.12*q)^2 ≤ 0.0444 - 0.0296*q := by
        nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 c0) (sq_nonneg (q - 0.37)), sq_nonneg (q - 0.37)]
      rw [e, e2]; linarith
    refine s10t_FD q0.le P0.le Ka' Kbb ?_
    rw [hF]; unfold s10t_F3
    have e : q * (2.066 + 0.91 * (1.06 - 2.24*q) + (0.0444 - 0.0296*q)) = 3.0750 * q - 2.0680 * q^2 := by ring
    have := mul_le_mul_of_nonneg_left P4 (show (0:ℝ) ≤ 0.329 by norm_num)
    rw [e]; linarith
  exact FD

set_option maxHeartbeats 400000 in
/-- row three: the price -/
lemma s10t_price3 {a q P X : ℝ} (n0 : 0.07 ≤ 1 - a) (n1 : 1 - a ≤ 0.10) (c0 : 0.30 ≤ q) (q4 : q < 0.418) (P0 : 0 < P)
    (X0 : 0 < X) (XK : X ≤ (1 - 2*(1.12*q - 0.030))/(1 - (1.12*q - 0.030))) (PX : s10_U (1-a) q ≤ P * X) :
    1.261 * ((1-a)*q)^2 / s10t_F3 q < 0.426*P + 0.12*((1-a)*q)*X + 0.74*((1-a)*q)^2 := by
  have q0 : 0 < q := by linarith
  have np : 0 < 1 - a := by linarith
  set F := s10t_F3 q with hF
  have Fp : 0 < F := by
    rw [hF]; unfold s10t_F3
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 q4.le) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.418) by linarith)]
  have F1 : F ≤ 0.251 := by
    rw [hF]; unfold s10t_F3
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 c0) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.30) by linarith)]
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S2 : 0.021 ≤ S := by
    have := mul_le_mul n0 c0 (by norm_num) np.le; linarith
  set K := (1 - 2*(1.12*q - 0.030))/(1 - (1.12*q - 0.030)) with hK
  have K0 : 0 ≤ K := le_trans X0.le XK
  have price : 1.261 * S^2 / F < 0.426*P + 0.12*S*X + 0.74*S^2 := by
    rcases le_or_gt q 0.33 with c3 | c3
    · refine s10t_six S0 P0 X0 (by norm_num) Fp (by linarith) PX ?_
      exact s10t_w3 n0 n1 c0 c3
    · have qm : q ∈ Icc (0.33:ℝ) 0.418 := ⟨c3.le, q4.le⟩
      have R := s10t_Row3
      have eF : (0.9868:ℝ) - 3.076*q + 2.068*q^2 = F := rfl
      have F197 : F ≤ 0.197 := R.F1 q qm
      have eK : s10t_K 1.12 0.03 q = K := by
        unfold s10t_K; rw [hK, show (0.03:ℝ) = 0.030 by norm_num]
      have K486 : K ≤ 0.486 := eK ▸ R.K1 q qm
      have K00 : 0 ≤ K := K0
      have S3 : 0.0231 ≤ S := by
        have := mul_le_mul n0 c3.le (by norm_num) np.le; linarith
      refine s10t_seven (K := K) S0 P0 X0 XK (by norm_num) Fp ?_ PX ?_
      · have h1 := mul_le_mul K486 F197 Fp.le (by norm_num : (0:ℝ) ≤ 0.486)
        have h2 := mul_le_mul (show 1.115 ≤ 1.261 - 0.74*F by linarith) S3 (by norm_num) (by linarith)
        linarith
      · have h := s10t_v3 (n := 1-a) (q := q) n0 n1 qm
        rw [eK, ← hF, ← hS] at h
        exact h
  exact price

set_option maxHeartbeats 400000 in
/-- row three of (3): `.30 < q`, `P ≤ .04` -/
lemma s10t_row3 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c0 : 0.30 ≤ q) (P4 : P ≤ 0.04)
    (PX : s10_U (1-a) q ≤ P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w)) :
    s10_sign a b q P u w 1.12 (0.6 * ((1 - a^2) * q / Real.Gamma (2 - a))) True := by
  have ha := H.ha
  have ha' := H.ha'
  have q0 := H.q0
  have q4 := H.q4
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have np : 0 < 1 - a := by linarith
  have D := s10t_D ha ha' q0.le q4
  simp only [] at D
  set Dv := (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q with hDv
  set v := 0.6 * ((1 - a^2) * q / Real.Gamma (2 - a)) with hv
  obtain ⟨v0, v1, v2⟩ := s10t_v6 ha ha' q0.le q4 hv
  set X := u - Dv * w with hX
  have U0 : 0 < s10_U (1-a) q := by
    unfold s10_U
    refine mul_pos (mul_pos (by norm_num) (exp_pos _)) ?_
    split_ifs
    · exact exp_pos _
    · exact one_pos
  have X0 : 0 < X := pos_of_mul_pos_right (lt_of_lt_of_le U0 PX) H.P0.le
  set i := 1.12*q - 0.030 with hi
  have i00 : 0 ≤ i := by linarith
  have i1 : i < 1/2 := by linarith
  have i9 : 0 < 1 - i := by linarith
  have I := s10t_I H (i := i) (N := M ^ (1-a)) (rpow_pos_of_pos H.M0 _) le_rfl (s10t_M5 H c0 P4)
  have Dq : 1.57 * q/(1.083 - q) ≤ Dv := le_trans (le_of_eq (by ring)) (D.2.2 c0)
  have D6 : 0.6 ≤ Dv := by
    refine le_trans ?_ Dq
    rw [le_div_iff₀ (by linarith)]; linarith
  have Di : i/(1-i) ≤ Dv := by
    refine le_trans ?_ Dq
    rw [div_le_div_iff₀ i9 (by linarith), hi]
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 q4.le)]
  obtain ⟨XK, kK⟩ := s10t_X wu u1 w0 i00 i1 I Di
  have k0 : 0 ≤ u - w := by linarith
  set K := (1 - 2*i)/(1 - i) with hK
  have Kb : K ≤ 0.5592 := by
    rw [hK, div_le_iff₀ i9]; linarith
  have K0 : 0 ≤ K := div_nonneg (by linarith) i9.le
  set F := s10t_F3 q with hF
  have Fp : 0 < F := by
    rw [hF]; unfold s10t_F3
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 q4.le) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.418) by linarith)]
  have FD : F ≤ 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) :=
    s10t_FD3 ha ha' H.b0 H.bn q0 c0 q4 H.P0 P4 u1 wu w0 kK v0 v1 v2
  set G := 1 - a + (1 - u) + v with hG
  have G47 : 0.478 ≤ G := by
    have wl : w ≤ 1.144 * P := by
      have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.144) (le_trans (by norm_num : (1:ℝ) ≤ 0.30 * 1.144^9)
        (mul_le_mul_of_nonneg_right c0 (by norm_num)))
      have := mul_le_mul_of_nonneg_left r H.P0.le
      linarith [H.wP]
    have M1 := (s10t_M30 H c0).1
    have I2 := s10t_I H (i := q) (N := 1) one_pos (rpow_le_one H.M0.le M1 (by linarith)) (by linarith)
    have r : 0.428 * (1 - q) ≤ q := by linarith
    have g := s10t_R u1 wu (by linarith) I2 r
    linarith
  have G0 : 0 < G := by linarith
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S2 : 0.021 ≤ S := by
    have := mul_le_mul n0 c0 (by norm_num) np.le; linarith
  have price : 1.261 * S^2 / F < 0.426*P + 0.12*S*X + 0.74*S^2 :=
    s10t_price3 (a := a) (q := q) (P := P) (X := X) n0 n1 c0 q4 H.P0 X0 XK PX
  have Xk : X - (u - w) ≤ 0.4 * (1.144 * P) := by
    have wl : w ≤ 1.144 * P := by
      have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.144) (le_trans (by norm_num : (1:ℝ) ≤ 0.30 * 1.144^9)
        (mul_le_mul_of_nonneg_right c0 (by norm_num)))
      have := mul_le_mul_of_nonneg_left r H.P0.le
      linarith [H.wP]
    have e : X - (u - w) = (1 - Dv) * w := by rw [hX]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right (show 1 - Dv ≤ 0.4 by linarith) w0.le
    linarith
  refine s10t_core (v := v) (σ := 0.6) (S := S) (α := 0.426) (j := 0.74) (F := F) (X := X) (G := G)
    ha ha' H.b0 H.bn q0 H.P0 k0 hS Fp FD hv (by norm_num) hG G0 price (fun A B A1 A2 B1 B2 => ?_)
  have A0 : 0 < A := by linarith
  have B0 : 0 ≤ B := le_trans H.P0.le B1
  have iG : 1/G ≤ 2.0921 := by rw [div_le_iff₀ G0]; linarith
  have e2 : 0.2/G = 0.2 * (1/G) := by ring
  have e4 : 0.04/G = 0.04 * (1/G) := by ring
  refine s10t_main (β := 0.925) (γ := 0) (κ := 0.055 * S) S0.le H.P0.le ?_ ?_ ?_ ?_ ?_
  · have h := mul_le_mul_of_nonneg_right (show 0.3771 ≤ (0.6 - 0.6^2/2) - (0.88-0.6)^2/2*(1/G-1) by
      linarith) A0.le
    linarith
  · have h := mul_le_mul_of_nonneg_right (show 0.925 ≤ 0.6 + 2*(0.88-0.6)*(1-0.2/G) by rw [e2]; linarith) B0
    linarith
  · rw [zero_mul]
    exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) A0.le) (by rw [e4]; linarith)) (sq_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_left Xk (show 0 ≤ 0.12 * S from mul_nonneg (by norm_num) S0.le)
    have := mul_nonneg S0.le H.P0.le
    linarith
  · linarith

set_option maxHeartbeats 400000 in
/-- row four: `D ≥ F₄` -/
lemma s10t_FD4 {a b q P u w : ℝ} (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (b0 : 0 < b) (bn : b < 1 - a) (q0 : 0 < q) (c0 : 0.38 ≤ q)
    (q4 : q < 0.418) (P0 : 0 < P) (Pm : P ≤ 0.07693) (u1 : u < 1) (wu : w ≤ u) (w0 : 0 < w)
    (I : q/0.966 * (2 - u - w) ≤ 1 - u) (w3 : 0.03 ≤ w) (k5 : u - w ≤ 0.36) :
    s10t_F4 q ≤ 1 - q * Kj a (u - w + 0) - P * Kj b (0 - (a - b)) := by
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  set i := q/0.966 with hi
  have i00 : 0 ≤ i := div_nonneg q0.le (by norm_num)
  have i1 : i < 1/2 := by rw [hi, div_lt_iff₀ (by norm_num)]; linarith
  have i9 : 0 < 1 - i := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have zb : (u - w)/(2 - (u - w)) ≤ (1 - w) * (1 - 2*i) := by
    have e1 : i * (2 - u - w) ≤ 1 - u := I
    have k1 : u - w ≤ (1 - 2*i) * (2 - u - w) := by nlinarith only [e1]
    have den : 0 < 2 - (u - w) := by linarith
    rw [div_le_iff₀ den]
    have l0 : 0 ≤ 1 - w := by linarith
    have key : 2 - u - w ≤ (1 - w) * (2 - (u - w)) := by
      have h := mul_nonneg w0.le (show 0 ≤ 1 - w - (1 - u) by linarith)
      nlinarith only [h]
    have h1 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 - 2*i by linarith)
    linarith
  have z0 : 0 ≤ (u - w)/(2 - (u - w)) := div_nonneg k0 (by linarith)
  have Ka : Kj a (u - w) ≤ 2.066 + 0.889 * (1 - 2*i) := by
    have h := s10t_Ka (n := 1-a) (j := u - w) (k0 := 0.501) (E := 1.2) n0 n1 k0 (by linarith) (by norm_num)
      (by norm_num [ps_c])
    rw [show (1:ℝ) - (1-a) = a by ring] at h
    have zz : (u - w)/(2 - (u - w)) ≤ 0.97 * (1 - 2*i) :=
      zb.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h2 := mul_le_mul (show 1 - 1.2 * (1-a) ≤ 0.916 by linarith) zz z0 (by norm_num : (0:ℝ) ≤ 0.916)
    have : 0 ≤ 1 - 2*i := by linarith
    linarith
  have Kbb : Kj b (0 - (a - b)) ≤ 0.329 := by
    have h := (s10t_Kb (n := 1-a) (v := 0) b0 bn n1 (by norm_num)).1 le_rfl
    rwa [show (1:ℝ) - (1-a) - b = a - b by ring] at h
  set F := s10t_F4 q with hF
  have Fp : 0 < F := by
    rw [hF]; unfold s10t_F4
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 q4.le) (show (0:ℝ) ≤ 2.956 - 1.84*(q+0.418) by linarith)]
  have FD : F ≤ 1 - q * Kj a (u - w + 0) - P * Kj b (0 - (a - b)) := by
    rw [add_zero]
    refine s10t_FD q0.le P0.le Ka Kbb ?_
    rw [hF]; unfold s10t_F4
    have e : q * (2.066 + 0.889 * (1 - 2*i)) = 2.955 * q - (1.778 * (1000/966)) * q^2 := by rw [hi]; ring
    have := sq_nonneg q
    rw [e]; linarith
  exact FD

set_option maxHeartbeats 400000 in
/-- row four: the price -/
lemma s10t_price4 {a q P X : ℝ} (n0 : 0.07 ≤ 1 - a) (n1 : 1 - a ≤ 0.10) (c0 : 0.38 ≤ q) (q4 : q < 0.418) (P0 : 0 < P)
    (X0 : 0 < X) (XK : X ≤ (1 - 2*(q/0.966))/(1 - q/0.966)) (Kb : (1 - 2*(q/0.966))/(1 - q/0.966) ≤ 0.36)
    (PX : s10_U (1-a) q ≤ P * X) :
    1.261 * ((1-a)*q)^2 / s10t_F4 q < 0.474*P + 0.12*((1-a)*q)*X + (-0.47)*((1-a)*q)^2 := by
  have q0 : 0 < q := by linarith
  have np : 0 < 1 - a := by linarith
  set F := s10t_F4 q with hF
  have Fp : 0 < F := by
    rw [hF]; unfold s10t_F4
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 q4.le) (show (0:ℝ) ≤ 2.956 - 1.84*(q+0.418) by linarith)]
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S2 : 0.0266 ≤ S := by
    have := mul_le_mul n0 c0 (by norm_num) np.le; linarith
  set i := q/0.966 with hi
  set K := (1 - 2*i)/(1 - i) with hK
  have K0 : 0 ≤ K := le_trans X0.le XK
  have price : 1.261 * S^2 / F < 0.474*P + 0.12*S*X + (-0.47)*S^2 := by
    have qm : q ∈ Icc (0.38:ℝ) 0.418 := ⟨c0, q4.le⟩
    have R := s10t_Row4
    have eF : (0.9746:ℝ) - 2.956*q + 1.840*q^2 = F := rfl
    have F197 : F ≤ 0.197 := R.F1 q qm
    have eK : s10t_K (1/0.966) 0 q = K := by
      have e : 1/0.966 * q - 0 = i := by rw [hi]; ring
      unfold s10t_K; rw [e]
    refine s10t_seven (K := K) S0 P0 X0 XK (by norm_num) Fp ?_ PX ?_
    · have h1 := mul_le_mul Kb F197 Fp.le (by norm_num : (0:ℝ) ≤ 0.36)
      have h2 := mul_le_mul (show 1.261 ≤ 1.261 - (-0.47)*F by linarith) S2 (by norm_num) (by linarith)
      linarith
    · have h := s10t_v4 (n := 1-a) (q := q) n0 n1 qm
      rw [eK, ← hF, ← hS] at h
      exact h
  exact price

set_option maxHeartbeats 400000 in
/-- the last row of (3): `.38 ≤ q`, `.04 ≤ P` -/
lemma s10t_row4 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c0 : 0.38 ≤ q) (P4 : 0.04 ≤ P)
    (PX : s10_U (1-a) q ≤ P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w)) :
    s10_sign a b q P u w 1.12 0 True := by
  have ha := H.ha
  have ha' := H.ha'
  have q0 := H.q0
  have q4 := H.q4
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have np : 0 < 1 - a := by linarith
  have Pm := s10t_Pmax H
  have D := s10t_D ha ha' q0.le q4
  simp only [] at D
  set Dv := (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q with hDv
  set X := u - Dv * w with hX
  have U0 : 0 < s10_U (1-a) q := by
    unfold s10_U
    refine mul_pos (mul_pos (by norm_num) (exp_pos _)) ?_
    split_ifs
    · exact exp_pos _
    · exact one_pos
  have X0 : 0 < X := pos_of_mul_pos_right (lt_of_lt_of_le U0 PX) H.P0.le
  set i := q/0.966 with hi
  have i00 : 0 ≤ i := div_nonneg q0.le (by norm_num)
  have i1 : i < 1/2 := by rw [hi, div_lt_iff₀ (by norm_num)]; linarith
  have i9 : 0 < 1 - i := by linarith
  have il : 0.3933 ≤ i := by rw [hi, le_div_iff₀ (by norm_num)]; linarith
  have I := s10t_I H (i := i) (N := 0.966) (by norm_num) (s10t_M966 H c0) (by rw [hi, div_mul_cancel₀]; norm_num)
  have Dq : 1.57 * q/(1.083 - q) ≤ Dv := le_trans (le_of_eq (by ring)) (D.2.2 (by linarith))
  have D8 : 0.8 ≤ Dv := by
    refine le_trans ?_ Dq
    rw [le_div_iff₀ (by linarith)]; linarith
  have Di : i/(1-i) ≤ Dv := by
    refine le_trans ?_ Dq
    have e : i/(1-i) = q/(0.966 - q) := by
      have : (0.966:ℝ) - q ≠ 0 := by intro h; linarith
      rw [hi]; field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
    have h := mul_nonneg q0.le (show 0 ≤ 1.57 * (0.966 - q) - (1.083 - q) by linarith)
    linarith
  obtain ⟨XK, kK⟩ := s10t_X wu u1 w0 i00 i1 I Di
  have k0 : 0 ≤ u - w := by linarith
  set K := (1 - 2*i)/(1 - i) with hK
  have K0 : 0 ≤ K := div_nonneg (by linarith) i9.le
  have Kb : K ≤ 0.36 := by rw [hK, div_le_iff₀ i9]; linarith
  have w3 : 0.03 ≤ w := by
    refine le_trans ?_ H.Pw
    have e1 : b/(1-b) ≤ 1/9 := by
      have := s10t_b1 H
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (0.08:ℝ)^((1:ℝ)/9) ≤ (2*P)^(b/(1-b)) :=
      (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) e1).trans
        (rpow_le_rpow (by norm_num) (by linarith) (div_nonneg H.b0.le (by have := s10t_b1 H; linarith)))
    have h3 : (0.75:ℝ) ≤ (0.08:ℝ)^((1:ℝ)/9) := by
      have k : (0.75:ℝ)^9 ≤ 0.08 := by norm_num
      have m := rpow_le_rpow (by positivity) k (by norm_num : (0:ℝ) ≤ 1/9)
      rwa [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast (by norm_num) (by norm_num),
        show ((9:ℕ):ℝ)⁻¹ = (1:ℝ)/9 by norm_num] at m
    have h4 := mul_le_mul P4 (h3.trans h2) (by norm_num) H.P0.le
    linarith
  set F := s10t_F4 q with hF
  have Fp : 0 < F := by
    rw [hF]; unfold s10t_F4
    nlinarith only [c0, q4, mul_nonneg (sub_nonneg.2 q4.le) (show (0:ℝ) ≤ 2.956 - 1.84*(q+0.418) by linarith)]
  have FD : F ≤ 1 - q * Kj a (u - w + 0) - P * Kj b (0 - (a - b)) :=
    s10t_FD4 ha ha' H.b0 H.bn q0 c0 q4 H.P0 Pm u1 wu w0 I w3 (kK.trans Kb)
  set G := 1 - a + (1 - u) + 0 with hG
  have wl : w ≤ 1.144 * P := by
    have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.144) (le_trans (by norm_num : (1:ℝ) ≤ 0.30 * 1.144^9)
      (mul_le_mul_of_nonneg_right (show 0.30 ≤ q by linarith) (by norm_num)))
    have := mul_le_mul_of_nonneg_left r H.P0.le
    linarith [H.wP]
  have G6 : 0.628 ≤ G := by
    have M1 := (s10t_M30 H (by linarith)).1
    have I2 := s10t_I H (i := q) (N := 1) one_pos (rpow_le_one H.M0.le M1 (by linarith)) (by linarith)
    have r : 0.6129 * (1 - q) ≤ q := by linarith
    have g := s10t_R u1 wu (by linarith) I2 r
    linarith
  have G0 : 0 < G := by linarith
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S2 : 0.0266 ≤ S := by
    have := mul_le_mul n0 c0 (by norm_num) np.le; linarith
  have price : 1.261 * S^2 / F < 0.474*P + 0.12*S*X + (-0.47)*S^2 :=
    s10t_price4 (a := a) (q := q) (P := P) (X := X) n0 n1 c0 q4 H.P0 X0 XK Kb PX
  have Xk : X - (u - w) ≤ 0.2 * (1.144 * P) := by
    have e : X - (u - w) = (1 - Dv) * w := by rw [hX]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right (show 1 - Dv ≤ 0.2 by linarith) w0.le
    linarith
  refine s10t_core (v := 0) (σ := 0) (S := S) (α := 0.474) (j := -0.47) (F := F) (X := X) (G := G)
    ha ha' H.b0 H.bn q0 H.P0 k0 hS Fp FD (by rw [zero_mul]) (by norm_num) hG G0 price (fun A B A1 A2 B1 B2 => ?_)
  have A0 : 0 < A := by linarith
  have B0 : 0 ≤ B := le_trans H.P0.le B1
  have iG : 1/G ≤ 1.59236 := by rw [div_le_iff₀ G0]; linarith
  have e2 : 0.2/G = 0.2 * (1/G) := by ring
  have e4 : 0.04/G = 0.04 * (1/G) := by ring
  refine s10t_main (β := 1.19) (γ := 0.9) (κ := 0.028 * S) S0.le H.P0.le ?_ ?_ ?_ ?_ ?_
  · have h := mul_le_mul_of_nonneg_right (show -0.2294 ≤ (0 - 0^2/2) - (0.88-0)^2/2*(1/G-1) by
      linarith) A0.le
    linarith
  · have h := mul_le_mul_of_nonneg_right (show 1.19 ≤ 0 + 2*(0.88-0)*(1-0.2/G) by rw [e2]; linarith) B0
    linarith
  · have h1 : 0.995 ≤ 2*S/A := by rw [le_div_iff₀ A0]; linarith
    have h2 : 0.936 ≤ 1 - 0.04/G := by rw [e4]; linarith
    have h3 : P^2 ≤ B^2 := pow_le_pow_left₀ H.P0.le B1 2
    have h4 := mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)
    have h5 := mul_le_mul (show 0.9 ≤ 2*S/A*(1-0.04/G) by linarith) h3 (sq_nonneg _)
      (le_trans (by norm_num) (show 0.9 ≤ 2*S/A*(1-0.04/G) by linarith))
    exact h5
  · have h1 := mul_le_mul_of_nonneg_left Xk (show 0 ≤ 0.12 * S from mul_nonneg (by norm_num) S0.le)
    have := mul_nonneg S0.le H.P0.le
    linarith
  · linarith

set_option maxHeartbeats 400000 in
/-- the remaining rectangle `.30 < q ≤ .38`, `P > .04` -/
lemma s10t_rect {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c0 : 0.30 ≤ q) (c1 : q ≤ 0.38) (P4 : 0.04 ≤ P) :
    s10_sign a b q P u w 1.12 0 True := by
  have ha := H.ha
  have ha' := H.ha'
  have q0 := H.q0
  have q4 := H.q4
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have np : 0 < 1 - a := by linarith
  have Pm := s10t_Pmax H
  set i := q/0.986 with hi
  have i00 : 0 ≤ i := div_nonneg q0.le (by norm_num)
  have i1 : i < 1/2 := by rw [hi, div_lt_iff₀ (by norm_num)]; linarith
  have I := s10t_I H (i := i) (N := 0.986) (by norm_num) (s10t_M986 H c0) (by rw [hi, div_mul_cancel₀]; norm_num)
  have k0 : 0 ≤ u - w := by linarith
  have w3 : 0.03 ≤ w := by
    refine le_trans ?_ H.Pw
    have e1 : b/(1-b) ≤ 1/9 := by
      have := s10t_b1 H
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (0.08:ℝ)^((1:ℝ)/9) ≤ (2*P)^(b/(1-b)) :=
      (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) e1).trans
        (rpow_le_rpow (by norm_num) (by linarith) (div_nonneg H.b0.le (by have := s10t_b1 H; linarith)))
    have h3 : (0.75:ℝ) ≤ (0.08:ℝ)^((1:ℝ)/9) := by
      have k : (0.75:ℝ)^9 ≤ 0.08 := by norm_num
      have m := rpow_le_rpow (by positivity) k (by norm_num : (0:ℝ) ≤ 1/9)
      rwa [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast (by norm_num) (by norm_num),
        show ((9:ℕ):ℝ)⁻¹ = (1:ℝ)/9 by norm_num] at m
    have h4 := mul_le_mul P4 (h3.trans h2) (by norm_num) H.P0.le
    linarith
  have zb : (u - w)/(2 - (u - w)) ≤ (1 - w) * (1 - 2*i) := by
    have e1 : i * (2 - u - w) ≤ 1 - u := I
    have k1 : u - w ≤ (1 - 2*i) * (2 - u - w) := by nlinarith only [e1]
    have den : 0 < 2 - (u - w) := by linarith
    rw [div_le_iff₀ den]
    have l0 : 0 ≤ 1 - w := by linarith
    have key : 2 - u - w ≤ (1 - w) * (2 - (u - w)) := by
      have h := mul_nonneg w0.le (show 0 ≤ 1 - w - (1 - u) by linarith)
      nlinarith only [h]
    have h1 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 - 2*i by linarith)
    linarith
  have z0 : 0 ≤ (u - w)/(2 - (u - w)) := div_nonneg k0 (by linarith)
  have Ka : Kj a (u - w) ≤ 2.066 + 0.913 * (1 - 2*i) := by
    have h := s10t_Ka1 (n := 1-a) (j := u - w) n0 n1 (by linarith) (by linarith)
    rw [show (1:ℝ) - (1-a) = a by ring, max_eq_left z0] at h
    have zz : (u - w)/(2 - (u - w)) ≤ 0.97 * (1 - 2*i) :=
      zb.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h2 := mul_le_mul (show 1 - 0.85 * (1-a) ≤ 0.941 by linarith) zz z0 (by norm_num : (0:ℝ) ≤ 0.941)
    have : 0 ≤ 1 - 2*i := by linarith
    linarith
  have Kbb : Kj b (0 - (a - b)) ≤ 0.329 := by
    have h := (s10t_Kb (n := 1-a) (v := 0) H.b0 H.bn n1 (by norm_num)).1 le_rfl
    rwa [show (1:ℝ) - (1-a) - b = a - b by ring] at h
  have FD : (0.108:ℝ) ≤ 1 - q * Kj a (u - w + 0) - P * Kj b (0 - (a - b)) := by
    rw [add_zero]
    refine s10t_FD q0.le H.P0.le Ka Kbb ?_
    have e : q * (2.066 + 0.913 * (1 - 2*i)) = 2.979 * q - (1.826 * (1000/986)) * q^2 := by rw [hi]; ring
    rw [e]
    nlinarith only [c0, c1, Pm, mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 c1)]
  set G := 1 - a + (1 - u) + 0 with hG
  have wl : w ≤ 1.144 * P := by
    have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.144) (le_trans (by norm_num : (1:ℝ) ≤ 0.30 * 1.144^9)
      (mul_le_mul_of_nonneg_right c0 (by norm_num)))
    have := mul_le_mul_of_nonneg_left r H.P0.le
    linarith [H.wP]
  have G6 : 0.46 ≤ G := by
    have M1 := (s10t_M30 H c0).1
    have I2 := s10t_I H (i := q) (N := 1) one_pos (rpow_le_one H.M0.le M1 (by linarith)) (by linarith)
    have r : 0.428 * (1 - q) ≤ q := by linarith
    have g := s10t_R u1 wu (by linarith) I2 r
    linarith
  have G0 : 0 < G := by linarith
  set S := (1-a)*q with hS
  have S0 : 0 < S := mul_pos np q0
  have S1 : S ≤ 0.038 := by
    have := mul_le_mul n1 c1 q0.le (by norm_num : (0:ℝ) ≤ 0.10); linarith
  have S2 : 0.021 ≤ S := by
    have := mul_le_mul n0 c0 (by norm_num) np.le; linarith
  have price : 1.261 * S^2 / (0.108:ℝ) < 0.465*P + 0.12*S*0 + (-0.92)*S^2 := by
    have h := pow_le_pow_left₀ S0.le S1 2
    have e : 1.261 * S^2 / (0.108:ℝ) = (1.261/0.108) * S^2 := by ring
    rw [e]; norm_num at h ⊢; linarith
  refine s10t_core (v := 0) (σ := 0) (S := S) (α := 0.465) (j := -0.92) (F := 0.108) (X := 0) (G := G)
    ha ha' H.b0 H.bn q0 H.P0 k0 hS (by norm_num) FD (by rw [zero_mul]) (by norm_num) hG G0 price (fun A B A1 A2 B1 B2 => ?_)
  have A0 : 0 < A := by linarith
  have B0 : 0 ≤ B := le_trans H.P0.le B1
  have iG : 1/G ≤ 2.17392 := by rw [div_le_iff₀ G0]; linarith
  have e2 : 0.2/G = 0.2 * (1/G) := by ring
  have e4 : 0.04/G = 0.04 * (1/G) := by ring
  refine s10t_main (β := 0.99) (γ := 0.9) (κ := 0) S0.le H.P0.le ?_ ?_ ?_ ?_ ?_
  · have h := mul_le_mul_of_nonneg_right (show -0.4546 ≤ (0 - 0^2/2) - (0.88-0)^2/2*(1/G-1) by
      linarith) A0.le
    linarith
  · have h := mul_le_mul_of_nonneg_right (show 0.99 ≤ 0 + 2*(0.88-0)*(1-0.2/G) by rw [e2]; linarith) B0
    linarith
  · have h1 : 0.995 ≤ 2*S/A := by rw [le_div_iff₀ A0]; linarith
    have h2 : 0.913 ≤ 1 - 0.04/G := by rw [e4]; linarith
    have h3 : P^2 ≤ B^2 := pow_le_pow_left₀ H.P0.le B1 2
    have h4 := mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)
    have h5 := mul_le_mul (show 0.9 ≤ 2*S/A*(1-0.04/G) by linarith) h3 (sq_nonneg _)
      (le_trans (by norm_num) (show 0.9 ≤ 2*S/A*(1-0.04/G) by linarith))
    exact h5
  · have := mul_nonneg S0.le k0
    linarith
  · linarith

lemma s10t_rise {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb)
    (PX : s10_U (1-a) q ≤ P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w)) :
    s10_sign a b q P u w 1.12 (if q ≤ 0.30 ∨ P ≤ 0.040 then 0.60 * ((1 - a^2) * q / Real.Gamma (2 - a)) else 0) True := by
  rw [show (0.60:ℝ) = 0.6 by norm_num]
  by_cases c : q ≤ 0.30 ∨ P ≤ 0.040
  · rw [if_pos c]
    rcases le_or_gt q 0.22 with c1 | c1
    · exact s10t_row1 H c1 PX
    rcases le_or_gt q 0.30 with c2 | c2
    · exact s10t_row2 H c1.le c2 PX
    · exact s10t_row3 H c2.le (le_trans (c.resolve_left (not_le.2 c2)) (by norm_num)) PX
  · rw [if_neg c]
    rw [not_or, not_le, not_le] at c
    have P4 : (0.04:ℝ) ≤ P := by linarith [c.2]
    rcases le_or_gt q 0.38 with c1 | c1
    · exact s10t_rect H c.1.le c1 P4
    · exact s10t_row4 H c1.le P4 PX

/-- the facts of a point from the profile -/
lemma s10t_Pt_of {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (q4 : Qp a b (dens φ) t < 0.418) (low : Pp a b (dens φ) t < (1-a)/1.30) :
    s10t_Pt a b (Qp a b (dens φ) t) (Pp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t)
      (Mt (dens φ) b t) := by
  have A := adm hb hab hs p t
  have L3 := (ad_L3 hb hab hs p t).2.2.2
  have u0 : 0 < sl a (dens φ) t := lt_of_lt_of_le A.w0 A.wu
  exact
    { ha := ha, ha' := ha', b0 := hb, bn := by linarith, q0 := A.Q0, q4 := q4, P0 := A.P0, Pp := low.le
      w0 := A.w0, wu := A.wu, u1 := A.u1, Pw := A.Pw
      wP := s10t_wP ha hb (by linarith) A.P0 A.Q0 (by linarith) u0 A.u1.le A.wP
      M0 := A.M0, M4 := A.M4, Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le, Mbl := L3, M2 := A.M2, I1 := A.I1
      Ml := ps_M1_le hb hab hs p t }

/-- EXCURSION-RISE, visits to `P < p` after the arrival -/
theorem s10_low {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {τ t₀ t : ℝ} (hτ : 0.13 < Pp a b (dens φ) (τ + log 0.44))
    (h0 : τ + log 0.44 ≤ t₀) (hP : Pp a b (dens φ) t₀ ≤ (1-a)/1.30)
    (ht : t₀ ≤ t) (low : Pp a b (dens φ) t < (1-a)/1.30) :
    s10_sign a b (Qp a b (dens φ) t) (Pp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) 1.12
      (if Qp a b (dens φ) t ≤ 0.30 ∨ Pp a b (dens φ) t ≤ 0.040 then
        0.60 * ((1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a)) else 0) True := by
  have q4 := s10t_height hb hab hs p ha ha' hτ h0 hP ht
  have pp : (1-a)/1.30 ≤ 0.13 := by rw [div_le_iff₀ (by norm_num)]; linarith
  obtain ⟨t₁, -, V⟩ := ps_visit hb hab hs p (L := (1-a)/1.30) (t := t) (s := τ + log 0.44) (h0.trans ht)
    (pp.trans hτ.le) low
  have E := s10_entry hb hab hs p ha ha' (t₁ := t₁) (t := t) V (by linarith)
  exact s10t_rise (s10t_Pt_of hb hab hs p ha ha' t q4 low) E

end
end Smol1
