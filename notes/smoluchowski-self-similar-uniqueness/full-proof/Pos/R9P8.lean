import Pos.R9P7
/-! R9.5 and R9.7 assembled: `R9S2`. -/
open Set Real
namespace Smol1
noncomputable section
set_option linter.unusedVariables false

set_option maxHeartbeats 400000 in
theorem r9p_S2 : R9S2 := by
  intro a b q τ u w ha ha' b0 hb q0 qZ τ0 w0 wu u1 hT1 hg2 hw hmom
  have q46 : q ≤ 0.46 := qZ.trans (r6_Z46 ha ha')
  have a0 : 0 < a := by linarith
  have n0 : 0 < 1 - a := by linarith
  have d0 : 0 < a - b := by linarith
  have w1 : w ≤ 1 := (wu.trans_lt u1).le
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have Gl : 0.884 ≤ Gamma (2 - a) := r9p_Gl (by linarith) (by linarith)
  have Gu : Gamma (2 - a) ≤ 0.90 := by
    have := r9_Gch (d := a) (by linarith) ha'
    linarith
  obtain ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩ := r9_facts ha ha' b0 hb q0 q46
  obtain ⟨_, Xl, ku⟩ := r9p_SX ha ha' q0
  have eX : r9X a q = (1 + a) * q / Gamma (2 - a) := by
    unfold r9X r9S
    have := n0.ne'; have := G0.ne'
    field_simp; ring
  have Xu : r9X a q ≤ 1.886 * q - 1.13 * q * (2/3 - a) := by
    rw [eX, div_le_iff₀ G0]
    have c : 0 ≤ 1.886 * q - 1.13 * q * (2/3 - a) := by
      have := mul_le_mul_of_nonneg_left (show 2/3 - a ≤ 1/15 by linarith) (show 0 ≤ 1.13 * q by linarith)
      linarith
    have m := mul_le_mul_of_nonneg_left Gl c
    have m2 : 0 ≤ q * (2/3 - a) := mul_nonneg q0.le (by linarith)
    nlinarith only [m, m2, q0]
  have X177 : 1.77 * q ≤ r9X a q := by
    rw [eX, le_div_iff₀ G0]
    have := mul_le_mul_of_nonneg_left Gu (show 0 ≤ 1.77 * q by linarith)
    have := mul_le_mul_of_nonneg_right (show 1.6 ≤ 1 + a by linarith) q0.le
    linarith
  obtain ⟨Js606, Jsam⟩ := r9p_Js (a := a) (b := b) (q := q) n0 d0 X0 (by linarith only [X1])
  have M3 := r9_M (d := a - b) (n := 1 - a) (X := r9X a q) n0 (by linarith) X0 (by linarith)
  have eM : (a - b) + r9X a q * (1 - a) - ((a - b) * (sqrt ((1 - a) / (a - b)) * exp ((r9X a q - 1) / 2))
      + r9X a q * (1 - a) / (sqrt ((1 - a) / (a - b)) * exp ((r9X a q - 1) / 2)))
        = (a - b) + r9S a q - r9Js a b q := by
    unfold r9Js r9r; rw [eS]
  rw [eM] at M3
  -- the variables of the paper
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * ((a - b) / a) - 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2/3 - a := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have e1 : e ≤ 1/15 := by norm_num at ha ⊢; linarith
  have z1 : (a - b) / a ≤ 1 := (div_le_one a0).2 (by linarith)
  have z2 : 1/2 ≤ (a - b) / a := by rw [le_div_iff₀ a0]; linarith
  have za : (a - b) / a * a = a - b := div_mul_cancel₀ _ a0.ne'
  have x0 : 0 ≤ x := by rw [hx]; linarith
  have x1 : x ≤ 1 := by rw [hx]; linarith
  set v := 3 * (a - b) - 1 with hv
  clear_value v
  have v0 : 0 ≤ v := by linarith
  have xv : x - v = 3 * ((a - b) / a) * e := by
    have : 3 * ((a - b) / a) * e = 2 * ((a - b) / a) - 3 * (a - b) := by
      rw [he]; field_simp
    rw [this, hx, hv]; ring
  have vx : v ≤ x := by
    have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (show 0 ≤ (a - b) / a by linarith)) e0
    linarith
  have Tτ : r9Tx q x ≤ τ := by
    refine (r9p_Tx_anti q0 q46 v0 vx x1).trans ?_
    rw [hv, ← r9p_T1Tx]; exact hT1
  have T0 : 0 ≤ r9Tx q x := (r9p_Tx_pos q0 q46 x0 x1).le
  have dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * e := by
    rw [hx, he]; field_simp; ring
  have ez : (a - b) / a = (1 + x) / 2 := by rw [hx]; ring
  have d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e) := by
    rw [← za, ez, he]; ring
  have n3 : 3 * (1 - a) = 1 + 3 * e := by rw [he]; ring
  -- the quantities of (5)
  set X := r9X a q with hXdef
  clear_value X
  set Js := r9Js a b q with hJs
  clear_value Js
  set M := (a - b) + r9S a q - Js with hM
  clear_value M
  set D := r9D2 a b q with hD
  clear_value D
  have eD : D = 0.6 * q * ((a - b) - (1 - a)) := by rw [hD]; unfold r9D2; norm_num
  set ha2 := r9W2 a b q w + (1 - a - w) with hha
  clear_value ha2
  set hb2 := r9W2 a b q w + (1 - b - u) with hhb
  clear_value hb2
  have eW : r9W2 a b q w = -(a - b) - M + D + X * w := by
    unfold r9W2; rw [← hD, ← hJs, ← hXdef, hM, eS]; ring
  have eha : ha2 = (1 - a) - (a - b) - M + D - (1 - X) * w := by rw [hha, eW]; ring
  have ehb : hb2 = -a + (1 - u) - M + D + X * w := by rw [hhb, eW]; ring
  set ell := min (0.505 + 0.25 * v) (0.54 + 0.14 * v) with hell
  clear_value ell
  have ell' : r9l (a - b) = ell := by rw [hell, hv]; rfl
  set k := (1 + a) / (2 * a) with hk
  clear_value k
  set A := Gamma (2 - a) / a with hA
  clear_value A
  have A0 : 1.326 ≤ A := by rw [hA, le_div_iff₀ a0]; linarith
  have A1 : A ≤ 1.5 := by rw [hA, div_le_iff₀ a0]; linarith
  set B := Gamma (2 - a) / a * (1 - b ^ 2 - b * r9Lb (hb2 / 2)) / Gamma (2 - b) with hB
  clear_value B
  set J := Js + D with hJ
  clear_value J
  have Jp : 0 < J := by
    have : 0 ≤ D := by
      rw [eD]; exact mul_nonneg (by linarith only [q0]) (by linarith only [hb])
    rw [hJ]; linarith only [this, Js0]
  set γ := (a - b) + ha2 / 2 with hγ
  clear_value γ
  set E := B * τ - (k + 0.74 * (1 - X)) * w - 2 * max (0.06 - γ) 0 with hE
  clear_value E
  set F := (A / q - 0.74) * M + (0.74 * D - A * D ^ 2 / (2 * q * J)) - 0.74 * ((a - b) - (1 - a))
    + k * (1 - a) - ell + E with hF
  clear_value F
  -- it suffices that `F > 0`
  suffices Fpos : 0 < F by
    have Gb0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
    have goal : r9Ka a (a - b) ha2 * q / Gamma (2 - a) + r9Kb b hb2 * (q * τ) / Gamma (2 - b) + (a - b) - Js
        + X * (1 - a - w) / 2 - D ^ 2 / (2 * J) = F * (a * q / Gamma (2 - a)) := by
      have La : r9La (a - b) (a - b + ha2 / 2) = ell - 0.74 * ha2 + 2 * max (0.06 - γ) 0 := by
        unfold r9La; rw [ell', ← hγ, hγ]; ring
      have Kb : r9Kb b hb2 = 1 - b ^ 2 - b * r9Lb (hb2 / 2) := rfl
      have eS' : r9S a q = (1 - a ^ 2) * q / Gamma (2 - a) := rfl
      have eXn : X * (1 - a) = (1 - a ^ 2) * q / Gamma (2 - a) := by rw [← eS, eS']
      have eXk : X = 2 * a * k * q / Gamma (2 - a) := by
        rw [eX, hk]; field_simp
        try ring
      have eMS : Js = (a - b) + (1 - a ^ 2) * q / Gamma (2 - a) - M := by rw [hM, eS']; ring
      have := G0.ne'; have := Gb0.ne'; have := a0.ne'; have := q0.ne'
      have := Jp.ne'
      unfold r9Ka
      rw [La, Kb, hF, hE, hB, hA, eha]
      have t1 : X * (1 - a - w) / 2 = (a * q / Gamma (2 - a)) * (k * (1 - a - w)) := by
        conv_lhs => rw [eXk]
        ring
      rw [t1, eMS]
      field_simp
      ring
    rw [goal]
    exact mul_pos Fpos (div_pos (mul_pos a0 q0) G0)
  -- common facts
  have kn : 5/12 + 1.625 * e ≤ k * (1 - a) := by
    have : k * (1 - a) = (1 - a ^ 2) / (2 * a) := by rw [hk]; ring
    rw [this, le_div_iff₀ (by linarith), he]
    nlinarith only [sq_nonneg (1.5 * a - 1)]
  have ellv : ell ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.42 * ((a - b) / a) * e := by
    have z0 : 0 ≤ 0.42 * ((a - b) / a) * e := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) e0
    have h : 0.42 * ((a - b) / a) * e = 0.14 * (x - v) := by rw [xv]; ring
    have h1 := min_le_left (0.505 + 0.25 * v) (0.54 + 0.14 * v)
    have h2 := min_le_right (0.505 + 0.25 * v) (0.54 + 0.14 * v)
    rw [← hell] at h1 h2
    have : ell + 0.42 * ((a - b) / a) * e ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) :=
      le_min (by linarith) (by linarith)
    linarith
  have dn0 : 0 ≤ (a - b) - (1 - a) := by linarith
  have qk : k + 0.74 * (1 - X) ≤ 1.99 - 1.365 * q + 1.64 * e := by
    rw [← he] at ku Xl
    have := mul_le_mul_of_nonneg_right q46 e0
    linarith
  have kk0 : 0 ≤ k + 0.74 * (1 - X) := by
    have : 0 ≤ k := by rw [hk]; exact div_nonneg (by linarith) (by linarith)
    linarith
  -- the second channel
  set P := max (-hb2) 0 with hP
  clear_value P
  have P0 : 0 ≤ P := by rw [hP]; exact le_max_right _ _
  have u0 : 0 < u := w0.trans_le wu
  have Xw0 : 0 ≤ X * w := mul_nonneg X0 w0.le
  have Dnn : 0 ≤ D := by rw [eD]; exact mul_nonneg (by linarith only [q0]) dn0
  have P106 : P ≤ 1.06 := by
    rw [hP]
    refine max_le ?_ (by norm_num)
    rw [ehb]; linarith
  have Lb : r9Lb (hb2 / 2) = 0.38 + 0.95 * P + 1.60 * max (P - 0.54) 0 := by
    have e2 : -(2 * (hb2 / 2)) = -hb2 := by ring
    have e3 : max (P - 0.54) 0 = max (-hb2 - 0.54) 0 := by
      rw [hP]
      rcases le_total (-hb2) 0 with c | c
      · rw [max_eq_right c, max_eq_right (show (0:ℝ) - 0.54 ≤ 0 by norm_num),
          max_eq_right (show -hb2 - 0.54 ≤ 0 by linarith only [c])]
      · rw [max_eq_left c]
    unfold r9Lb; rw [e2, e3, ← hP]
  have eight := r9p_eight (a := a) (b := b) (P := P) ha ha' b0 hb P0 P106
  rw [← hx, ← he, ← Lb, ← hB] at eight
  set M00 := (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 with hM00
  clear_value M00
  set N := 0.334 - 0.375 * sqrt q - 0.20 * q with hN
  clear_value N
  have seven := r9p_seven (a := a) (b := b) (q := q) (x := x) ha ha' b0 hb q0 q46 hx
  rw [← hJs, ← hM, ← hD, ← hM00, ← hN, ← he] at seven
  have g1 : 0 ≤ 1 - u := by linarith
  have g2 : 1 - u ≤ 1 := by linarith
  have hw' : w ≤ q ^ ((1 + x) / 2) * (τ - (1 - x) / 2 * ((1 - u) * τ)) := by
    rw [← ez, show (1 - x) / 2 = 1 - (a - b) / a by rw [hx]; ring]; exact hw
  have d149 : 0 < 1.49 - q := by linarith
  -- `-h_b`
  have hbneg : ∀ K : ℝ, (q / (1.49 - q) - K * e) * (1 - w) ≤ 1 - u →
      -hb2 ≤ 2/3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w
        + e * (-1 + 1.2 * q + K * (1 - w) + 1.12 * q * w) := by
    intro K hg
    have Xl' := mul_le_mul_of_nonneg_right (show 1.85 * q - 1.12 * q * e ≤ X by rw [he]; exact Xl) w0.le
    have ea : a = 2/3 - e := by rw [he]; ring
    rw [ehb]
    linarith only [seven, hg, Xl', ea]
  rcases le_or_gt 0.30 q with q3 | q3
  · exact r9p_hi ha ha' b0 hb q0 qZ τ0 w0 wu u1 hT1 hg2 hw hmom q46 a0 n0 d0 w1 G0 Gl Gu r0 r1 D0 D1 hx he e0 e1 z1 z2 za x0 x1 hv v0 xv vx Tτ T0 dn ez d3 n3 X0 X1 eS Xl eX Xu X177 hXdef Js0 J1 Js606 Jsam hJs M0 DM Ma M3 eM hM hD eD hha hhb eW eha ehb hell ell' ku hk hA A0 A1 hB hJ Jp hγ hE hF kn ellv dn0 qk kk0 hP P0 u0 Xw0 P106 Lb eight hM00 hN seven g1 g2 hw' d149 hbneg q3
  · exact r9p_lo ha ha' b0 hb q0 qZ τ0 w0 wu u1 hT1 hg2 hw hmom q46 a0 n0 d0 w1 G0 Gl Gu r0 r1 D0 D1 hx he e0 e1 z1 z2 za x0 x1 hv v0 xv vx Tτ T0 dn ez d3 n3 X0 X1 eS Xl eX Xu X177 hXdef Js0 J1 Js606 Jsam hJs M0 DM Ma M3 eM hM hD eD hha hhb eW eha ehb hell ell' ku hk hA A0 A1 hB hJ Jp hγ hE hF kn ellv dn0 qk kk0 hP P0 u0 Xw0 P106 Lb eight hM00 hN seven g1 g2 hw' d149 hbneg q3
end
end Smol1
