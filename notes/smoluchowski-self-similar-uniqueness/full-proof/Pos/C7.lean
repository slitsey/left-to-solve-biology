import Pos.C7c
import Pos.C7f
/-! C7: `.82 ≤ a ≤ .85`, `b ≤ .09` (PAPER.md 4073-4345): the half shift with the correction. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `H_a(γ) ≤ H_a(0)/.955` for `γ ≥ -.045` -/
lemma c7_Hlow {a γ : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (gl : -0.045 ≤ γ) : Hs a γ / a ≤ 1.38 := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have s1 := c7_Hs_sum a0 a1 (y := -0.045) (by norm_num)
  have s2 := (c7_Hs_sum a0 a1 (y := 0) (by norm_num)).div_const 0.955
  have le := hasSum_le (fun i => ?_) s1 s2
  · have H0 := (c67_a al au).2.2.1
    have m : Hs a 0 / a / 0.955 ≤ 1.38 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [H0, al]
    exact (div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := -0.045) (by norm_num) gl) a0.le).trans (le.trans m)
  have J0 : 0 ≤ Jc a (i + 1) := by
    unfold Jc; exact div_nonneg (hc_pos a0 a1 _).le a0.le
  have i0 : (0:ℝ) ≤ i := i.cast_nonneg
  rw [div_div]
  refine div_le_div_of_nonneg_left J0 (mul_pos (by linarith only [i0]) (by norm_num)) ?_
  linarith only [i0]

/-- the scalar obligation -/
lemma c7_good {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.55 (1 / 2) (c7_corr ((1 - b / 0.09) / (1 + 5 * (0.85 - a))))
      (fun ρ => (ρ * k - (z - k) * k / (k + z) - (k + (z - k) * k / (k + z))) ^ 2 / (2 * ((z - k) * k / (k + z)))
        + ((k + (z - k) * k / (k + z)) - (z - k) * z / (k + z) - ρ * z) ^ 2 / (2 * ((z - k) * z / (k + z))))
      P q u w := by
  intro k z
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have P0 := A.P0
  have ab2 : 2 * b ≤ a := by linarith only [al, b2]
  have p91 : 9.1 ≤ a / b := by rw [le_div_iff₀ b0]; linarith only [al, b2]
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := 1.55) b0 a0 (by norm_num) q0
  obtain ⟨d, hd⟩ : ∃ x, x = a - b := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = 0.85 - a := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ x, x = 1 - b / 0.09 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b 1.55 q := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  rw [← hl, ← hE]
  obtain ⟨κ, hκ⟩ : ∃ x, x = l / (1 + 5 * E) := ⟨_, rfl⟩
  rw [← hκ]
  obtain ⟨δ, hδ⟩ : ∃ x, x = dlt b (c7_corr κ) P u := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x, x = 0.5 + (1 - f) * ((1 - a) - w) / 2 - δ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -(d - (1 - u) - f * w - (1 - f) * (1 - a) + 2 * δ) / 2 := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by linarith only [hE, au]
  have E3 : E ≤ 0.03 := by linarith only [hE, al]
  have dl73 : 0.73 ≤ d := by linarith only [hd, al, b2]
  have du85 : d ≤ 0.85 := by linarith only [hd, au, b0]
  have l0 : 0 ≤ l := by
    have : b / 0.09 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
    linarith only [hl, this]
  have l1 : l ≤ 1 := by
    have : 0 ≤ b / 0.09 := div_nonneg b0.le (by norm_num)
    linarith only [hl, this]
  have d5 : 0 < 1 + 5 * E := by linarith only [E0]
  have κ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg l0 d5.le
  have κ1 : κ ≤ 1 := by rw [hκ, div_le_one d5]; linarith only [l1, E0]
  have eδ : δ = κ * c7_r P * (1 - u - b) / 2 := by rw [hδ, c7_dlt]
  obtain ⟨r0, r1⟩ := c7_r_bd P
  obtain ⟨dlu, dll⟩ := c7_dl κ0 κ1 r0 r1 u1.le b0.le b2 eδ
  obtain ⟨⟨gl, gu⟩, ⟨yl, yu⟩, H85⟩ := c7_shifts al au b0 b2 w0 wu u1 f0 f1 dlu dll hγ (hd ▸ hy)
  have yl' : -0.43 ≤ y := by linarith only [yl]
  have yu' : y ≤ 0.40 := by linarith only [yu]
  have eta := (c7_eta b0 b2 yl' yu' H85).1
  have S0 := c7_S0 A a0 b0 fF eta
  obtain ⟨η, hη⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  rw [← hη] at eta S0
  -- the three conditions of `Good`
  have eA : gmA a b 1.55 (1 / 2) (c7_corr κ) P q u w = γ := by
    unfold gmA; rw [← hf, ← hδ, hγ]; norm_num
  have eB : gmB a b 1.55 (1 / 2) (c7_corr κ) P q u w = y := by
    unfold gmB; rw [← hf, ← hδ, ← hd, hy]; ring
  have eN : Ncost a b 1.55 (1 / 2) (c7_corr κ) P q u w
      = Aa a * (d - 0.5 + (1 - a) * f / 2 + (η * P - f * w / 2) + δ)
        - q * ((1 - (1 / a - a)) + (d - γ) * (Hs a γ / a)) := by
    unfold Ncost Aa
    rw [eA, eB, ← hf, ← hd, ← hδ, ← hη, show d - 1 / 2 = d - 0.5 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · rw [eA]; exact ⟨by linarith only [gl], by linarith only [gu]⟩
  · rw [eB]; exact ⟨yl', yu'⟩
  rw [eN]
  -- (2)
  obtain ⟨J, hJ⟩ : ∃ x, x = z - k := ⟨_, rfl⟩
  rw [← hJ]
  have two := c7_two al au b0 b2
  dsimp only at two
  have ez : (a - b) * (1 - a ^ 2) / a = z := rfl
  have ek : 1 - (a - b) = k := rfl
  rw [ez, ek, ← hJ, ← hd, ← hE, ← hl] at two
  obtain ⟨⟨JL, J0⟩, kz0, C21, Cl, two⟩ := two
  have k0 : 0 < k := by
    have : k = 1 - d := by simp only [k, hd]
    linarith only [this, du85]
  have z0 : 0 < z := by linarith only [hJ, J0, k0]
  obtain ⟨C2, hC2⟩ : ∃ x, x = (k + z) ^ 2 / (2 * J) := ⟨_, rfl⟩
  rw [← hC2] at C21 Cl
  have C20 : 0 ≤ C2 := by rw [hC2]; exact div_nonneg (sq_nonneg _) (by linarith only [J0])
  -- (3)
  obtain ⟨B, hB⟩ : ∃ x, x = κ * c7_L P := ⟨_, rfl⟩
  have L1 := c7_L_abs P
  obtain ⟨B1, three⟩ := c7_three C20 l0 l1 E0 L1 (show B = l / (1 + 5 * E) * c7_L P by rw [hB, hκ]) Cl
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.55 q := ⟨_, rfl⟩
  have eQt : Qtl a b 1.55 (c7_corr κ) P q = Q * exp B := by rw [c7_Qtl, ← hQ, ← hB]
  rw [eQt]
  have KC := K_cost (F := 1.55) b0 ab2 (by norm_num) q0
  rw [← hQ, ← hf] at KC
  obtain ⟨Qq, QU, -⟩ := KC
  have qQ : q ≤ Q := by linarith only [Qq]
  have Q0 : 0 < Q := q0.trans_le qQ
  have QB0 : 0 < Q * exp B := mul_pos Q0 (exp_pos _)
  obtain ⟨Z, hZ⟩ : ∃ x, x = Q * exp B * (1 - q / (Q * exp B)) ^ 2 := ⟨_, rfl⟩
  have eC : Q * exp B * ((q / (Q * exp B) * k - J * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (J * k / (k + z)))
        + (k + J * k / (k + z) - J * z / (k + z) - q / (Q * exp B) * z) ^ 2 / (2 * (J * z / (k + z))))
      = 2 * q * J + C2 * Z := by
    have i : ∀ r : ℝ, (r * k - J * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (J * k / (k + z)))
        + (k + J * k / (k + z) - J * z / (k + z) - r * z) ^ 2 / (2 * (J * z / (k + z)))
        = 2 * r * J + C2 * (1 - r) ^ 2 := by
      intro r
      have e : z = k + J := by linarith only [hJ]
      have n1 : k + (k + J) ≠ 0 := by rw [← e]; exact kz0.ne'
      have n2 := J0.ne'
      have n3 := k0.ne'
      have n4 : k + J ≠ 0 := by rw [← e]; exact z0.ne'
      rw [hC2, e]; field_simp; ring
    have e : Q * exp B * (q / (Q * exp B)) = q := by
      have := Q0.ne'; field_simp
    rw [i, hZ]; linear_combination (2 * J) * e
  rw [eC]
  have A1 : 1.096 + 0.80 * E ≤ Aa a := hE ▸ (c67_a al au).1
  have A1' : 1.096 ≤ Aa a := by linarith only [A1, E0]
  have tu : 1 - (1 / a - a) ≤ 0.674 - 2.38 * E := hE ▸ (c67_a al au).2.1
  rcases fc with ⟨flt, eq, -⟩ | ⟨f1', eQ⟩
  · -- `q ≤ q_c`
    have qc : (1.55:ℝ) ^ (-(a / b)) ≤ 0.019 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg p91)).trans ?_
      rw [rpow_neg (by norm_num)]
      have h : (53:ℝ) ≤ 1.55 ^ (9.1 : ℝ) :=
        c80_rpow_lb 91 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact (inv_anti₀ (by norm_num) h).trans (by norm_num)
    have q19 : q ≤ 0.019 := by
      have fp : f ^ (a / b) ≤ 1 := rpow_le_one f0.le f1 (by linarith only [p91])
      have := mul_le_mul qc fp (rpow_nonneg f0.le _) (by norm_num)
      linarith only [this, eq]
    have Qd : Q - q ≤ 0.019 / 27 := by
      refine QU.trans ?_
      rw [div_le_div_iff₀ (by linarith only [p91]) (by norm_num)]
      linarith only [qc, p91]
    have Z1 : C2 * Z ≤ 0.056 := by
      have s := B_split (q := q) (B := B) Q0
      rw [← hZ] at s
      have eB : exp B ≤ 1.617 := by
        refine (exp_le_exp.2 (le_trans (le_abs_self _) B1)).trans ?_
        exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have ch : 2 * cosh B - 2 = exp B + exp (-B) - 2 := by rw [cosh_eq]; ring
      rw [ch] at s
      have c2 := (c7_cosh B1).2
      have s1 : 2 * exp B * (Q - q) ^ 2 / Q ≤ 2 * 1.617 * (0.019 / 27) := by
        rw [div_le_iff₀ Q0]
        have a1 : (Q - q) ^ 2 ≤ (0.019 / 27) * Q := by
          rw [sq]; exact mul_le_mul Qd (by linarith only [q0]) Qq (by norm_num)
        have a2 := mul_le_mul eB a1 (sq_nonneg _) (by norm_num)
        linarith only [a2]
      have a1 : q ^ 2 / Q ≤ 0.019 := by
        rw [div_le_iff₀ Q0, sq]; exact mul_le_mul q19 qQ q0.le (by norm_num)
      have a10 : 0 ≤ q ^ 2 / Q := div_nonneg (sq_nonneg _) Q0.le
      have L2 : c7_L P ^ 2 ≤ 0.48 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) L1 2
        rwa [sq_abs] at this
      have t3 : C2 * (exp B + exp (-B) - 2) ≤ 0.187 := by
        refine three.trans ?_
        have := mul_le_mul l1 L2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
        linarith only [this]
      have t30 : 0 ≤ C2 * (exp B + exp (-B) - 2) := mul_nonneg C20 c2
      have m1 := mul_le_mul_of_nonneg_left s C20
      have m2 := mul_le_mul C21 s1 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le)
        (sq_nonneg _)) Q0.le) (by norm_num)
      have m3 := mul_le_mul a1 t3 t30 (by norm_num)
      linarith only [m1, m2, m3]
    have nf : 0 ≤ (1 - a) * f := mul_nonneg (by linarith only [a1]) f0.le
    refine c7_low (X := d - 0.5 + (1 - a) * f / 2 + (η * P - f * w / 2) + δ) (d := d) (γ := γ)
      (t := 1 - (1 / a - a)) (H := Hs a γ / a) (A := Aa a) q0 q19 A1' (by linarith only [nf, S0, dll])
      (by linarith only [dl73]) du85 (by linarith only [tu, E0]) gl (c80_Ha_nn a0 a1 (by linarith only [gl]))
      (c7_Hlow al au gl) ?_ Z1 rfl
    have p1 := mul_le_mul_of_nonneg_right
      (show 1.326 ≤ 1 + (1 / a - a) by
        have : 0.326 + a ≤ 1 / a := by
          rw [le_div_iff₀ a0]
          have := mul_le_mul_of_nonneg_left au a0.le
          linarith only [this, au]
        linarith only [this]) b0.le
    have eJ : J = a * (1 - a) - (1 + (1 / a - a)) * b := by
      rw [hJ]; simp only [z, k]; field_simp; ring
    have an : a * (1 - a) ≤ 0.15 := by
      have := mul_nonneg (show 0 ≤ a - 0.82 by linarith only [al]) (show 0 ≤ a - 0.18 by linarith only [al])
      linarith only [this]
    linarith only [eJ, p1, an, b0]
  · -- `q ≥ q_c`, `f = 1`
    have eQq : Q = q := hQ.trans eQ
    have eγ : γ = 0.5 - δ := by rw [hγ, f1']; ring
    have ey : -2 * y = d - (1 - u) - w + 2 * δ := by rw [hy, f1']; ring
    have cost : C2 * Z ≤ 0.81 * q * l * c7_L P ^ 2 := by
      have e : Z = q * (exp B + exp (-B) - 2) := by
        rw [hZ, eQq, exp_neg]
        have := q0.ne'
        have := (exp_pos B).ne'
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left three q0.le
      rw [e]; linarith only [this]
    have Hd := c7_Hd (a := a) (d := d) (δ := δ) al au dl73 du85 (by linarith only [dll])
      (by linarith only [dlu, A.w0, wu]) (by linarith only [du85, dlu, A.w0, wu])
    rw [← eγ, ← hE] at Hd
    have eX : d - 0.5 + (1 - a) * f / 2 + (η * P - f * w / 2) + δ
        = d - 0.5 + (0.15 + E) / 2 + (η * P - w / 2) + δ := by
      rw [f1', show (1:ℝ) - a = 0.15 + E by linarith only [hE]]; ring
    rw [eX]
    have hX : d - 0.5 + (0.15 + E) / 2 = 0.425 - b - E / 2 := by linarith only [hd, hE]
    suffices h : 2 * q * J + 0.81 * q * l * c7_L P ^ 2
        < Aa a * (d - 0.5 + (0.15 + E) / 2 + (η * P - w / 2) + δ)
          - q * ((1 - (1 / a - a)) + (d - γ) * (Hs a γ / a)) by linarith only [h, cost]
    rcases le_or_gt q 0.29 with q29 | q29
    · have Sw : 0 ≤ η * P - w / 2 := by rw [f1', one_mul] at S0; exact S0
      have hA : q * (1.29 + 1.50 * E) ≤ Aa a := by
        have := mul_le_mul q29 (show 1.29 + 1.50 * E ≤ 1.335 by linarith only [E3])
          (by linarith only [E0]) (by norm_num)
        linarith only [this, A1']
      exact c7_mid q0 q29 b0 b2 E0 E3 hl A1' Sw hX (by linarith only [dll]) hA Hd two L1
    · have q29' : 0.29 ≤ q := q29.le
      have qu : q ≤ 0.4204 := (c67_q pt al au).1
      have H76 : -2 * y ≤ 0.85 - b - 0.76 * (1 - u) - w := by linarith only [ey, dlu, hd, au]
      have four := c7_four pt al au b0 b2 yl' yu' H85 H76 q29'
      rw [← hl, ← hη] at four
      have five := c7_five pt al au b0 b2 q29'
      unfold c7_Five at five
      exact c7_suff (g := 1 - u) (r := c7_r P) (L := c7_L P) q29' qu b0 b2 E0 E3 hl A1 w0.le four hX r0 r1
        (by linarith only [A.w0, wu]) (c7_g pt al au b0 b2 q29') (by rw [eδ, hκ]) Hd two five

theorem C7 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.82 ≤ a) (h' : a ≤ 0.85) (h2 : b ≤ 0.09) :
    InjAt a b := by
  have b13 : b ≤ 1 / 3 := by linarith only [h2]
  have d2 : 1 / 2 < a - b := by linarith only [h, h2]
  have two := c7_two h h' hb h2
  dsimp only at two
  obtain ⟨⟨-, J0⟩, kz0, -⟩ := two
  have k0 : 0 < 1 - (a - b) := by linarith only [h', hb]
  have z0 : 0 < (a - b) * (1 - a ^ 2) / a := by linarith only [J0, k0]
  exact inj_half (F := 1.55) hb hab hs b13 (by norm_num) (c7_corr ((1 - b / 0.09) / (1 + 5 * (0.85 - a)))) d2
    (div_pos (mul_pos J0 k0) kz0) (div_pos (mul_pos J0 z0) kz0)
    (fun P q u w M pt => c7_good pt h h' hb h2)

end
end Smol1
