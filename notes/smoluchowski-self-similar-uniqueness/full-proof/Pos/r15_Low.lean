import Pos.r15_Core
/-! Injectivity for `0 < b ≤ a ≤ 1/2`: the constants of the two cases `a ≤ 0.45` and `0.45 ≤ a`. Every polynomial inequality is a
sum of products of `d`, `a - d`, `1/2 - a`, ... -/
open Set Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

/-! ### `0 ≤ a ≤ 0.45` -/
lemma r15_Aa {a d : ℝ} (a0 : 0 < a) (d0 : 0 ≤ d) (y0 : 0 ≤ a - d) (h1 : a ≤ 0.45) :
    Row a d (-0.225 + 0.174375 * ((20/9) * d)) (0.597 + 0.087 * ((20/9) * d)) fun h => 0.5367 + 0.8102 * d - 0.7649 * d ^ 2 + 0.1044 * (0.45 - a) - 0.3097 * ((0.45 - a) * d) - (0.516 + 0.157 * ((20/9) * d)) * h := by
  have z0 := sub_nonneg.2 h1
  have p := r15_mon d0 y0 z0 le_rfl le_rfl
  exact r15_row (s := (20/9) * d) (p := ⟨0.485, 0.58, 0.611, 0.267, 0.637, 0⟩) (q := ⟨0.663, 0.863, 0.435, 0.238, 0.422, 0.45⟩)
    (l0 := -0.225) (l1 := -0.050625) (r0 := 0.597) (r1 := 0.684) (D0 := 0.571) (D1 := 0.8047) (D2 := 1.027) (H0 := 0.2218) (H1 := 0.3973) (H2 := 0.5369)
    (f0 := 0.67) (f1 := 0.458) a0 (by linarith) (by linarith) (by linarith) (by rw [J1]; nlinarith only [a0, z0]) (by rw [J2]; nlinarith only [a0, z0, sq_nonneg a])
    (by dsimp only; ring) d0 (by ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK])
    ⟨1.2904 - 0.237 * ((20/9) * d), 0.5634 - 0.0504 * ((20/9) * d), 1.0811 - 0.0639 * ((20/9) * d), by nlinarith only [d0, y0, z0], by nlinarith only [d0, y0, z0], by nlinarith only [d0, y0, z0],
      by rw [J1, J2]; nlinarith only [d0, y0, p 2 0 0 0 0, p 1 1 0 0 0, p 0 0 2 0 0, p 0 0 3 0 0]⟩
    ⟨0.6252 - 0.032 * ((20/9) * d), 0.3842 - 0.012 * ((20/9) * d), 0.8337 - 0.02 * ((20/9) * d), by linarith only [sq_nonneg (d - 0.27), d0], by linarith only [sq_nonneg (d - 0.49), d0], by linarith only [sq_nonneg (d - 0.08), d0],
      by rw [J1, J2]; nlinarith only [d0, y0, p 2 0 0 0 0, p 1 0 1 0 0, p 0 1 1 0 0, p 0 0 3 0 0]⟩

lemma r15_Ab {b : ℝ} (hb : 0 < b) (h1 : b ≤ 0.45) :
    Row b 0 (-0.225 - 0.050625 * (1 - (20/9) * b)) 0.583 fun h => 0.9103 - 0.2358 * b - 0.1713 * b ^ 2 - 0 * h := by
  have u0 := sub_nonneg.2 h1
  have q := r15_mon hb.le u0 le_rfl le_rfl le_rfl
  exact r15_row (s := 1 - (20/9) * b) (p := ⟨0.362, 0.475, 0.495, 0.248, 0.573, 0⟩) (q := ⟨0.362, 0.475, 0.495, 0.248, 0.573, 0⟩)
    (l0 := -0.225) (l1 := -0.275625) (r0 := 0.583) (r1 := 0.583) (D0 := 0.5895) (D1 := 0.6171) (D2 := 0.6479) (H0 := 0.5648) (H1 := 0.5648) (H2 := 0.5648)
    (f0 := 0.67) (f1 := 0.458) hb (by linarith) (by linarith) (by linarith) (by rw [J1]; nlinarith only [hb, u0]) (by rw [J2]; nlinarith only [hb, u0, q 1 1 0 0 0])
    (by dsimp only; ring) le_rfl (by ring) (by ring) (by linarith) (by linarith) (by norm_num) (by linarith) (by norm_num)
    (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK])
    ⟨1.2904 + 0.0902 * (1 - (20/9) * b), 0.5634 + 0.0166 * (1 - (20/9) * b), 1.0811 + 0.0201 * (1 - (20/9) * b), by nlinarith only [hb, u0], by nlinarith only [hb, u0], by nlinarith only [hb, u0],
      by rw [J1, J2]; nlinarith only [u0, q 2 0 0 0 0, q 3 0 0 0 0]⟩
    ⟨0.6317, 0.3871, 0.8372, by norm_num, by norm_num, by norm_num,
      by rw [J1, J2]; nlinarith only [u0, q 1 1 0 0 0]⟩

lemma r15_At {a b d P Q u w : ℝ} (hb : 0 < b) (hab : b ≤ a) (h1 : a ≤ 0.45) (hd : d = a - b) (F : R15 a b P Q u w) :
    (1 - a ^ 2) * Q / Gamma (2 - a) / (1 - d / 2) - w ≤ 0.165 + 0.62 * d := by
  have d0 : 0 ≤ d := by linarith
  have a0 : 0 < a := hb.trans_le hab
  have y0 : 0 ≤ a - d := by linarith
  have hb' : b = a - d := by linarith
  have h2 : a ≤ 1/2 := by linarith
  have z0 := sub_nonneg.2 h1
  have p := r15_mon d0 y0 z0 le_rfl le_rfl
  have hL : 0.9239 + 1.96 * a ≤ (4:ℝ) ^ a := r15_LA a0.le
  have E0 : 1 - 3/2 * b + 0.84 * b ^ 2 ≤ exp (-(3/2 * b)) :=
    le_trans (by nlinarith only [mul_nonneg (sq_nonneg b) (show 0 ≤ 1/2 - b by linarith), sq_nonneg b]) (r15_E (show 0 ≤ 3/2 * b by linarith) (by linarith))
  have E1 : 0 ≤ 1 - 3/2 * b + 0.84 * b ^ 2 := by nlinarith only [sq_nonneg b, hab, h2]
  have t0 : 2 * (1 - 3/2 * b + 0.84 * b ^ 2) * (1 + 0.2274 * d) * d ≤ (2 * (1 - b) * (0.165 + 0.62 * d) - b * 0.2232) * (1 - b) * (0.9239 + 1.96 * a) := by
    rw [hb']; nlinarith only [d0, z0, p 1 1 0 0 0, p 0 2 0 0 0, p 0 1 1 0 0]
  rcases le_total a 0.26 with c | c
  · have z0 := sub_nonneg.2 c
    have p := r15_mon d0 y0 z0 le_rfl le_rfl
    exact r15_top hb hab h2 hd F (by linarith) (r15_Gamma_ge' a0.le h2) E1 E0 (by linarith) hL t0 (by
      rw [hb']; nlinarith only [z0, p 2 0 0 0 0, p 1 1 0 0 0, p 0 2 0 0 0, p 1 2 0 0 0, p 1 1 1 0 0, p 1 0 2 0 0, p 0 2 2 0 0])
  · have z0 := sub_nonneg.2 h1
    have w0 := sub_nonneg.2 c
    have p := r15_mon d0 y0 z0 w0 le_rfl
    exact r15_top hb hab h2 hd F (by norm_num) (r15_Gamma_ge (by linarith)) E1 E0 (by linarith) hL t0 (by
      rw [hb']; nlinarith only [d0, y0, w0, p 2 0 0 0 0, p 1 1 0 0 0, p 2 0 1 0 0, p 1 2 0 0 0, p 0 2 1 0 0, p 0 0 0 3 0, p 2 1 0 1 0])

lemma r15_A {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (h1 : a ≤ 0.45) : InjAt a b := by
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  have a0 : 0 < a := hb.trans_le hab
  have y0 : 0 ≤ a - d := by linarith
  have hb' : b = a - d := by linarith
  have h2 : a ≤ 1/2 := by linarith
  have z0 := sub_nonneg.2 h1
  have p := r15_mon d0 y0 z0 le_rfl le_rfl
  have u0 : 0 ≤ 0.45 - b := by linarith
  have q := r15_mon hb.le u0 le_rfl le_rfl le_rfl
  have Ra := r15_Aa a0 d0 y0 h1
  have hL : 0.9239 + 1.96 * a ≤ (4:ℝ) ^ a := r15_LA a0.le
  have hK : 0.8842 - 0.6006 * b - 0.8432 * b ^ 2 ≤ 0.886 * (1 - b ^ 2 - b * (0.9103 - 0.2358 * b - 0.1713 * b ^ 2)) * (1 + 0.2274 * b + 0.05 * b ^ 2) := by
    nlinarith only [u0, q 2 0 0 0 0, q 1 2 0 0 0]
  refine r15_core hb hab h2 (by linarith) hd (N := 0.8842 - 0.6006 * (0.45 - d) - 0.8432 * (0.45 - d) ^ 2 - 0.45 * (0.516 + 0.157 * ((20/9) * d)) * (1 - d) - 0.3 * (0.45 - a)) (φ := 0.4197) (by linarith) Ra (r15_Ab hb (by linarith)) (fun _ _ _ _ => r15_At hb hab h1 hd)
    (by nlinarith only [d0, y0, z0]) (by linarith only [sq_nonneg (d - 0.23), y0, z0])
    (by rw [hb']; nlinarith only [d0, y0, z0]) (by rw [hb']; nlinarith only [d0, y0])
    (by nlinarith only [d0, y0, z0])
    (le_trans (by rw [hb']; nlinarith only [y0, z0, p 1 0 1 0 0]) (sub_le_sub_right hK _)) (by norm_num) (by nlinarith only [d0, y0, z0]) hL ?_
  rcases le_total d 0.12 with c | c
  · have v0 := sub_nonneg.2 c
    have p := r15_mon d0 y0 z0 le_rfl v0
    exact r15_piece (κ := 1.35) (q := 2.51) (r := 0.3) (ε := 0.0813) (ρ := 0.7405) hb hab h2 hd (by norm_num) (r15_eu (by norm_num) (by norm_num) 16 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (le_trans (by norm_num) (r15_E (by norm_num) (by norm_num))) (by linarith)
      (by nlinarith only [z0, p 1 1 0 0 0, p 1 0 1 0 0, p 0 0 0 0 2])
      (by nlinarith only [y0, z0, v0, p 2 0 0 0 0, p 1 1 0 0 0, p 1 0 1 0 1])
  · have x0 := sub_nonneg.2 c
    have p := r15_mon x0 y0 z0 le_rfl le_rfl
    exact r15_piece (κ := 1.24) (q := 1.09) (r := 0.59) (ε := 0.3363) (ρ := 0.5498) hb hab h2 hd (by norm_num) (r15_eu (by norm_num) (by norm_num) 16 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (le_trans (by norm_num) (r15_E (by norm_num) (by norm_num))) (by linarith)
      (by nlinarith only [y0, z0, p 2 0 0 0 0, p 1 1 0 0 0, p 1 0 1 0 0])
      (by nlinarith only [x0, y0, z0, p 2 0 0 0 0, p 1 0 1 0 0, p 2 0 1 0 0])

/-! ### `0.45 ≤ a ≤ 0.5` -/
lemma r15_Ba {a d : ℝ} (a0 : 0 < a) (d0 : 0 ≤ d) (y0 : 0 ≤ a - d) (h0 : 0.45 ≤ a) (h1 : a ≤ 0.5) :
    Row a d (-0.25 + 0.1875 * (2 * d)) (0.349 + 0.308 * (2 * d)) fun h => 0.4482 + 0.5622 * d - 0.0019 * d ^ 2 + 0.1976 * (0.5 - a) + 0.2672 * ((0.5 - a) * d) - (0.596 + 0.12 * (2 * d)) * h := by
  have z0 := sub_nonneg.2 h1
  have w0 := sub_nonneg.2 h0
  have p := r15_mon d0 y0 z0 w0 le_rfl
  exact r15_row (s := 2 * d) (p := ⟨0.431, 0.661, 0.698, 0.386, 0.414, 0⟩) (q := ⟨0.496, 0.702, 0.409, 0.242, 0.437, 0.5⟩)
    (l0 := -0.25) (l1 := -0.0625) (r0 := 0.349) (r1 := 0.657) (D0 := 0.5359) (D1 := 0.7705) (D2 := 1.0962) (H0 := 0.2338) (H1 := 0.3819) (H2 := 0.5853)
    (f0 := 0.625) (f1 := 0.4375) a0 (by linarith) (by linarith) (by linarith) (by rw [J1]; nlinarith only [a0, z0]) (by rw [J2]; nlinarith only [mul_nonneg z0 (show 0 ≤ 2.75 - 4.5 * (0.5 - a) by linarith only [h0]), pow_nonneg z0 3])
    (by dsimp only; ring) d0 (by ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK])
    ⟨1.3334 - 0.2667 * (2 * d), 0.5715 - 0.0553 * (2 * d), 1.091 - 0.0697 * (2 * d), by nlinarith only [d0, y0, z0], by nlinarith only [d0, y0, z0], by nlinarith only [d0, y0, z0],
      by rw [J1, J2]; nlinarith only [d0, y0, p 0 1 1 0 0, p 0 0 0 2 0, p 2 0 1 0 0]⟩
    ⟨0.733 - 0.136 * (2 * d), 0.4237 - 0.049 * (2 * d), 0.8936 - 0.075 * (2 * d), by linarith only [sq_nonneg (d - 0.25), y0, z0], by linarith only [sq_nonneg (d - 0.26), d0], by linarith only [sq_nonneg (d - 0.26), y0, z0],
      by rw [J1, J2]; nlinarith only [d0, y0, z0, p 0 1 1 0 0, p 0 0 0 2 0, p 2 0 1 0 0]⟩

lemma r15_Bb {b : ℝ} (hb : 0 < b) (h1 : b ≤ 0.5) :
    Row b 0 (-0.25 - 0.0625 * (1 - 2 * b)) 0.39 fun h => 0.9412 - 0.436 * b - 0.1087 * b ^ 2 - 0 * h := by
  have u0 := sub_nonneg.2 h1
  have q := r15_mon hb.le u0 le_rfl le_rfl le_rfl
  exact r15_row (s := 1 - 2 * b) (p := ⟨0.259, 0.539, 0.668, 0.248, 0.403, 0⟩) (q := ⟨0.259, 0.539, 0.668, 0.248, 0.403, 0⟩)
    (l0 := -0.25) (l1 := -0.3125) (r0 := 0.39) (r1 := 0.39) (D0 := 0.4866) (D1 := 0.5368) (D2 := 0.6098) (H0 := 0.2766) (H1 := 0.2766) (H2 := 0.2766)
    (f0 := 0.625) (f1 := 0.4375) hb (by linarith) (by linarith) (by linarith) (by rw [J1]; nlinarith only [hb, u0]) (by rw [J2]; nlinarith only [hb, u0, q 2 0 0 0 0])
    (by dsimp only; ring) le_rfl (by ring) (by ring) (by linarith) (by linarith) (by norm_num) (by linarith) (by norm_num)
    (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK]) (by norm_num [FilOK])
    ⟨1.3334 + 0.1212 * (1 - 2 * b), 0.5715 + 0.0211 * (1 - 2 * b), 1.091 + 0.0253 * (1 - 2 * b), by nlinarith only [hb, u0], by nlinarith only [hb, u0], by nlinarith only [hb, u0],
      by rw [J1, J2]; nlinarith only [q 1 1 0 0 0, q 0 2 0 0 0, q 3 0 0 0 0]⟩
    ⟨0.7194, 0.4184, 0.8849, by norm_num, by norm_num, by norm_num,
      by rw [J1, J2]; nlinarith only [u0, q 1 1 0 0 0]⟩

lemma r15_Bt {a b d P Q u w : ℝ} (hb : 0 < b) (hab : b ≤ a) (h0 : 0.45 ≤ a) (h1 : a ≤ 0.5) (hd : d = a - b) (F : R15 a b P Q u w) :
    (1 - a ^ 2) * Q / Gamma (2 - a) / (1 - d / 2) - w ≤ 0.115 + 0.48 * d := by
  have d0 : 0 ≤ d := by linarith
  have a0 : 0 < a := hb.trans_le hab
  have y0 : 0 ≤ a - d := by linarith
  have hb' : b = a - d := by linarith
  have h2 : a ≤ 1/2 := by linarith
  have z0 := sub_nonneg.2 h1
  have w0 := sub_nonneg.2 h0
  have p := r15_mon d0 y0 z0 w0 le_rfl
  have hL : 0.6137 + 2.7726 * a ≤ (4:ℝ) ^ a := r15_LB h2
  have E0 : 1 - 3/2 * b + 0.84 * b ^ 2 ≤ exp (-(3/2 * b)) :=
    le_trans (by nlinarith only [mul_nonneg (sq_nonneg b) (show 0 ≤ 1/2 - b by linarith), sq_nonneg b]) (r15_E (show 0 ≤ 3/2 * b by linarith) (by linarith))
  have E1 : 0 ≤ 1 - 3/2 * b + 0.84 * b ^ 2 := by nlinarith only [sq_nonneg b, hab, h2]
  have t0 : 2 * (1 - 3/2 * b + 0.84 * b ^ 2) * (1 + 0.2274 * d) * d ≤ (2 * (1 - b) * (0.115 + 0.48 * d) - b * 0.2232) * (1 - b) * (0.6137 + 2.7726 * a) := by
    rw [hb']; nlinarith only [y0, p 2 0 0 0 0, p 1 1 0 0 0, p 0 0 2 0 0, p 0 0 1 1 0]
  exact r15_top hb hab h2 hd F (by norm_num) (r15_Gamma_ge (by linarith)) E1 E0 (by linarith) hL t0 (by
    rw [hb']; nlinarith only [y0, z0, w0, p 1 0 0 1 0, p 3 0 0 0 0, p 0 3 0 0 0, p 0 2 1 0 0, p 0 1 2 0 0, p 0 0 1 2 0, p 2 0 0 2 0])

lemma r15_B {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (h0 : 0.45 ≤ a) (h1 : a ≤ 0.5) (hs : a + b < 1) : InjAt a b := by
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  have a0 : 0 < a := hb.trans_le hab
  have y0 : 0 ≤ a - d := by linarith
  have hb' : b = a - d := by linarith
  have h2 : a ≤ 1/2 := by linarith
  have z0 := sub_nonneg.2 h1
  have w0 := sub_nonneg.2 h0
  have p := r15_mon d0 y0 z0 w0 le_rfl
  have u0 : 0 ≤ 0.5 - b := by linarith
  have q := r15_mon hb.le u0 le_rfl le_rfl le_rfl
  have Ra := r15_Ba a0 d0 y0 h0 h1
  have hL : 0.6137 + 2.7726 * a ≤ (4:ℝ) ^ a := r15_LB h2
  have hK : 0.884 - 0.6241 * b - 0.6895 * b ^ 2 ≤ 0.886 * (1 - b ^ 2 - b * (0.9412 - 0.436 * b - 0.1087 * b ^ 2)) * (1 + 0.2274 * b + 0.05 * b ^ 2) := by
    nlinarith only [hb.le, q 1 1 0 0 0, q 0 3 0 0 0]
  refine r15_core hb hab h2 hs hd (N := 0.884 - 0.6241 * (0.5 - d) - 0.6895 * (0.5 - d) ^ 2 - 0.5 * (0.596 + 0.12 * (2 * d)) * (1 - d)) (φ := 0.375) (by linarith) Ra (r15_Bb hb (by linarith)) (fun _ _ _ _ => r15_Bt hb hab h0 h1 hd)
    (by nlinarith only [d0, y0, z0]) (by linarith only [sq_nonneg (d - 0.24), y0, w0])
    (by rw [hb']; nlinarith only [d0, y0, z0]) (by rw [hb']; nlinarith only [d0, y0, z0, w0])
    (by nlinarith only [d0, y0, z0])
    (le_trans (by rw [hb']; nlinarith only [d0, z0, p 0 1 1 0 0, p 0 0 2 0 0]) (sub_le_sub_right hK _)) (by norm_num) (by nlinarith only [z0, w0]) hL ?_
  rcases le_total d 0.08 with c | c
  · have v0 := sub_nonneg.2 c
    have p := r15_mon d0 y0 z0 w0 v0
    exact r15_piece (κ := 1.63) (q := 3.59) (r := 0.12) (ε := 0.0276) (ρ := 0.8869) hb hab h2 hd (by norm_num) (r15_eu (by norm_num) (by norm_num) 16 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (le_trans (by norm_num) (r15_E (by norm_num) (by norm_num))) (by linarith)
      (by nlinarith only [w0, p 1 1 0 0 0, p 1 0 0 0 1, p 0 0 0 0 2])
      (by nlinarith only [d0, z0, w0, v0, p 2 0 0 0 0, p 1 0 0 1 0, p 2 0 0 1 0])
  rcases le_total d 0.24 with e | e
  · have x0 := sub_nonneg.2 c
    have v0 := sub_nonneg.2 e
    have p := r15_mon x0 y0 z0 w0 v0
    exact r15_piece (κ := 1.51) (q := 1.49) (r := 0.44) (ε := 0.2254) (ρ := 0.6426) hb hab h2 hd (by norm_num) (r15_eu (by norm_num) (by norm_num) 16 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (le_trans (by norm_num) (r15_E (by norm_num) (by norm_num))) (by linarith)
      (by nlinarith only [w0, v0, p 2 0 0 0 0, p 1 1 0 0 0, p 1 0 1 0 0])
      (by nlinarith only [x0, z0, w0, v0, p 0 0 0 1 1, p 0 0 0 0 2, p 2 0 1 0 0])
  · have x0 := sub_nonneg.2 e
    have p := r15_mon x0 y0 z0 w0 le_rfl
    exact r15_piece (κ := 1.29) (q := 0.85) (r := 0.56) (ε := 0.4275) (ρ := 0.5675) hb hab h2 hd (by norm_num) (r15_eu (by norm_num) (by norm_num) 16 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (le_trans (by norm_num) (r15_E (by norm_num) (by norm_num))) (by linarith)
      (by nlinarith only [x0, y0, z0, p 2 0 0 0 0, p 1 0 1 0 0])
      (by nlinarith only [x0, z0, w0, p 2 0 0 0 0, p 1 1 0 0 0, p 2 0 0 1 0])

theorem r15_low {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (h : a ≤ 1/2) (hs : a + b < 1) : InjAt a b :=
  (le_total a 0.45).elim (r15_A hb hab) fun h0 => r15_B hb hab h0 (by linarith) hs
end Smol1
