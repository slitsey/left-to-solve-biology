import Pos.C4a
/-! C5 (PAPER.md 3739-3918): common facts. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a line above the height bound `q ≤ .424 (w/.18)^.18 e^{.18-w}` -/
lemma c5_line {q w w0 c ex V : ℝ} (w00 : 0 < w0) (w01 : w0 ≤ 0.18) (hw : 0 < w) (hq : q ≤ 0.424)
    (hW : w ≤ 0.18 → q ≤ 0.424 * (w / 0.18) ^ (0.18 : ℝ) * exp (0.18 - w))
    (hc : (w0 / 0.18) ^ (0.18 : ℝ) ≤ c) (hex : exp (0.18 - w0) ≤ ex) (hV : 0.424 * c * ex ≤ V) (V0 : 0 ≤ V)
    (top : 0.424 ≤ V * (1 + (0.18 / w0 - 1) * (0.18 - w0))) : q ≤ V * (1 + (0.18 / w0 - 1) * (w - w0)) := by
  rcases le_or_gt w 0.18 with h | h
  · have T := c4_tang (α := 0.18) w00 w01 (by norm_num) hw
    refine (hW h).trans ?_
    have a0 : 0 ≤ (w0 / 0.18) ^ (0.18 : ℝ) := rpow_nonneg (div_nonneg w00.le (by norm_num)) _
    have a1 : 0 ≤ (w / w0) ^ (0.18 : ℝ) := rpow_nonneg (div_pos hw w00).le _
    have e : 0.424 * (w / 0.18) ^ (0.18 : ℝ) * exp (0.18 - w)
        = (0.424 * (w0 / 0.18) ^ (0.18 : ℝ) * exp (0.18 - w0)) * ((w / w0) ^ (0.18 : ℝ) * exp (w0 - w)) := by
      have m : (w / 0.18) ^ (0.18 : ℝ) = (w0 / 0.18) ^ (0.18 : ℝ) * (w / w0) ^ (0.18 : ℝ) := by
        rw [← mul_rpow (div_nonneg w00.le (by norm_num)) (div_pos hw w00).le]
        congr 1; field_simp
      have n : exp (0.18 - w) = exp (0.18 - w0) * exp (w0 - w) := by rw [← exp_add]; congr 1; ring
      rw [m, n]; ring
    rw [e]
    have k : 0.424 * (w0 / 0.18) ^ (0.18 : ℝ) * exp (0.18 - w0) ≤ V := by
      refine le_trans ?_ hV
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hex (exp_pos _).le
        (mul_nonneg (by norm_num) (a0.trans hc))
    exact mul_le_mul k T (mul_nonneg a1 (exp_pos _).le) V0
  · refine hq.trans (top.trans (mul_le_mul_of_nonneg_left ?_ V0))
    have s : 0 ≤ 0.18 / w0 - 1 := by
      rw [sub_nonneg, le_div_iff₀ w00]; linarith only [w01]
    have := mul_le_mul_of_nonneg_left (show 0.18 - w0 ≤ w - w0 by linarith only [h]) s
    linarith only [this]

/-- the height ceilings (3), (4) -/
lemma c5_q {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.82) :
    q ≤ 0.424 ∧ q ≤ 0.41 * (0.91 + w) ∧ q ≤ 0.394 * (0.88 + 2 * w) ∧ q ≤ 0.358 * (0.85 + 5 * w) := by
  have w0 := pt.adm.w0
  obtain ⟨qu, qW⟩ := (q_table pt).2.2.1 (by linarith only [al]) (by linarith only [au])
  have hW : w ≤ 0.18 → q ≤ 0.424 * (w / 0.18) ^ (0.18 : ℝ) * exp (0.18 - w) := fun hw => by
    have W := W_mono (w := w) (m := 0.18) (n := 1 - a) w0 hw (by linarith only [au])
    have := mul_le_mul_of_nonneg_left W (show (0:ℝ) ≤ 0.424 by norm_num)
    rw [← mul_assoc, ← mul_assoc] at this
    exact qW.trans this
  have l1 := c5_line (w0 := 0.09) (c := 0.88271) (ex := 1.09418) (V := 0.41) (by norm_num) (by norm_num) w0 qu hW
    (c80_rpow_ub 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
  have l2 := c5_line (w0 := 0.06) (c := 0.82058) (ex := 1.1275) (V := 0.394) (by norm_num) (by norm_num) w0 qu hW
    (c80_rpow_ub 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
  have l3 := c5_line (w0 := 0.03) (c := 0.72433) (ex := 1.16184) (V := 0.358) (by norm_num) (by norm_num) w0 qu hW
    (c80_rpow_ub 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at l1 l2 l3
  exact ⟨qu, by linarith only [l1], by linarith only [l2], by linarith only [l3]⟩

lemma c5_Ha {a : ℝ} (al : 0.80 ≤ a) (au : a ≤ 0.82) : Hs a 0 / a ≤ 1.331 ∧ Hs a 0.50 / a ≤ 1.20 := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have H0 := Ha0_le a0 a1 (Sl133 (by linarith only [al]) a1)
  constructor
  · refine H0.trans ?_
    rw [div_le_iff₀ a0]
    nlinarith only [al, au, al0, mul_nonneg al0 a0.le]
  have J : ∀ (n : ℕ) (K : ℝ), K ≤ (1 + 0.8 / (n + 2)) * ((∏ j ∈ Finset.range n, (1 + 0.8 / ((j:ℝ) + 1))) / (n + 1)) →
      (1 - a) * K ≤ Jc a (n + 1) := by
    intro n K hK
    rw [Jc_succ a a0.ne', mul_assoc]
    refine mul_le_mul_of_nonneg_left (hK.trans ?_) (by linarith only [a1])
    have a8 : (0.8:ℝ) ≤ a := by linarith only [al]
    refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
    refine div_le_div_of_nonneg_right (Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)) (by positivity)
    gcongr
  have H := Ha_le (a := a) (y := 0.50) a0 a1 (by norm_num) 5 (fun i => Jc a (i + 1)) (fun i _ => le_rfl)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at H
  have j1 := J 0 1.4 (by norm_num [Finset.prod_range_succ])
  have j2 := J 1 1.14 (by norm_num [Finset.prod_range_succ])
  have j3 := J 2 1.008 (by norm_num [Finset.prod_range_succ])
  have j4 := J 3 0.925 (by norm_num [Finset.prod_range_succ])
  have j5 := J 4 0.868 (by norm_num [Finset.prod_range_succ])
  norm_num at H j1 j2 j3 j4 j5
  have H0' : (2 - a - (1 - a) ^ 2 * (1 + (1 + a) * 1.33)) / a ≤ 1.2 + 0.669 * (1 - a) := by
    rw [div_le_iff₀ a0]
    nlinarith only [al, au, al0, mul_nonneg al0 a0.le]
  norm_num at H0 H0' ⊢
  linarith only [H, H0, H0', j1, j2, j3, j4, j5, a1]

lemma c5_geom {a b d t E z k : ℝ} (al : 0.80 ≤ a) (au : a ≤ 0.82) (b0 : 0 < b) (bl : b ≤ 0.13) (hd : d = a - b)
    (ht : t = 1 - (1 / a - a)) (hE : E = 0.82 - a) (hk : k = 1 - d) (hz : z = d * (1 - a ^ 2) / a) :
    (0.55 ≤ t ∧ t ≤ 0.601 - 2.48 * E) ∧ z - k ≤ 0.1476 + 0.64 * E - 1.399 * b ∧ 0.1476 - 1.45 * b ≤ z - k ∧
    k + z ≤ 0.56 + 0.55 * b ∧ 0 < z ∧ 0 < k := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have d0 : 0 < d := by linarith only [hd, al, bl]
  have ca : 0 < 1 - a ^ 2 := by nlinarith only [a0, a1]
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos d0 ca) a0
  have tl : 0.55 ≤ t := by
    have i : t - 0.55 = (a ^ 2 - 1 + a * 0.45) / a := by rw [ht]; field_simp; ring
    have : 0 ≤ (a ^ 2 - 1 + a * 0.45) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al]
    linarith only [i, this]
  have tu : t ≤ 0.601 - 2.48 * E := by
    have i : (0.601 - 2.48 * E) - t = (a * (0.601 - 2.48 * (0.82 - a) - 1 - a) + 1) / a := by
      rw [ht, hE]; field_simp; ring
    have : 0 ≤ (a * (0.601 - 2.48 * (0.82 - a) - 1 - a) + 1) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [sq_nonneg (a - 0.82), al, au]
    linarith only [i, this]
  have eh : z - k = a * (1 - a) - b * (1 + 1 / a - a) := by rw [hz, hk, hd]; field_simp; ring
  have c1 : 1.399 ≤ 1 + 1 / a - a := by
    have : 1.219 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
    linarith only [this, au]
  have c2 : 1 + 1 / a - a ≤ 1.45 := by
    have : 1 / a ≤ 1.25 := by rw [div_le_iff₀ a0]; linarith only [al]
    linarith only [this, al]
  have m1 := mul_le_mul_of_nonneg_right c1 b0.le
  have m2 := mul_le_mul_of_nonneg_right c2 b0.le
  have JU : z - k ≤ 0.1476 + 0.64 * E - 1.399 * b := by
    have : a * (1 - a) ≤ 0.1476 + 0.64 * (0.82 - a) := by nlinarith only [sq_nonneg (a - 0.82)]
    rw [hE]; linarith only [this, m1, eh]
  have JL : 0.1476 - 1.45 * b ≤ z - k := by
    have : 0.1476 ≤ a * (1 - a) := by nlinarith only [al0, au, al]
    linarith only [this, m2, eh]
  refine ⟨⟨tl, tu⟩, JU, JL, ?_, z0, by linarith only [hk, hd, au, b0]⟩
  have e : k + z = 1 - d * t := by rw [hk, hz, ht]; field_simp; ring
  have := mul_le_mul (show 0.8 - b ≤ d by linarith only [hd, al]) tl (by norm_num) d0.le
  linarith only [e, this]

/-- the reduction of `Good` at the half shift -/
lemma c5_rk {a b P q u w d t f δ γ y : ℝ} {c : Corr} {C : ℝ → ℝ} (hd : d = a - b)
    (ht : t = 1 - (1 / a - a)) (hf : f = fQ a b 1.30 q) (hδ : δ = dlt b c P u)
    (hγ : γ = 0.5 + (1 - f) * ((1 - a) - w) / 2 - δ)
    (hy : y = -(d - (1 - u) - f * w - (1 - f) * (1 - a) + 2 * δ) / 2)
    (g1 : -0.99 ≤ γ) (g2 : γ ≤ 0.99) (y1 : -0.43 ≤ y) (y2 : y ≤ 0.40)
    (N : Qtl a b 1.30 c P q * C (q / Qtl a b 1.30 c P q)
      < Aa a * (d - 0.5 + (1 - a) * f / 2 + (etaB b y * P - f * w / 2) + δ)
        - q * (t + (d - γ) * (Hs a γ / a))) :
    Good a b 1.30 (1 / 2) c C P q u w := by
  have eA : gmA a b 1.30 (1 / 2) c P q u w = γ := by
    unfold gmA; rw [← hf, ← hδ, hγ]; norm_num
  have eB : gmB a b 1.30 (1 / 2) c P q u w = y := by
    unfold gmB; rw [← hf, ← hδ, ← hd, hy]; ring
  have eN : Ncost a b 1.30 (1 / 2) c P q u w
      = Aa a * (d - 0.5 + (1 - a) * f / 2 + (etaB b y * P - f * w / 2) + δ) - q * (t + (d - γ) * (Hs a γ / a)) := by
    unfold Ncost Aa
    rw [eA, eB, ← hf, ← hd, ← ht, ← hδ, show d - 1 / 2 = d - 0.5 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · rw [eA]; exact ⟨g1, g2⟩
  · rw [eB]; exact ⟨y1, y2⟩
  · rw [eN]; exact N

/-- `S ≥ 0` -/
lemma c5_S0 {a b P q u w M f y : ℝ} (A : Adm a b P q u w M) (a0 : 0 < a) (b0 : 0 < b) (b2 : b ≤ 0.13)
    (f0 : 0 ≤ f) (fF : f ≤ 1.30 * q ^ (b / a)) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (H : -2 * y ≤ 0.84) :
    0 ≤ etaB b y * P - f * w / 2 := by
  have w0 := A.w0
  have q0 := A.Q0
  have eta : 0.65 ≤ etaB b y := by
    have m := c80_eta (b := b) (y := y) (L := 1.64) b0 (by linarith only [b2]) yl yu H (by norm_num)
      (by norm_num [max_def]) (by nlinarith only [b0, b2])
    refine le_trans ?_ m
    have p := mul_nonneg b0.le (sub_nonneg.2 b2)
    have p' := mul_nonneg p b0.le
    nlinarith only [p, p', b0, b2]
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have s1 := mul_le_mul eta (P_ge A b0 a0) (mul_nonneg w0.le qb0.le) (by linarith only [eta])
  have s2 := mul_le_mul_of_nonneg_right fF w0.le
  linarith only [s1, s2]

end
end Smol1
