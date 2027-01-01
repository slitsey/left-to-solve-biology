import Pos.C6a
import Pos.C6b
import Pos.C6c
/-! C6 (PAPER.md 3959-4072): `.82 ≤ a ≤ .85`, `.09 ≤ b ≤ .13`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the inequality (5), for a half-shift or rank-one cost `C` -/
lemma c6_main {a b P q u w M σ C0 J : ℝ} {C : ℝ → ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85)
    (bl : 0.09 ≤ b) (bu : b ≤ 0.13) (hJ : J = a * (1 - a) - b * (1 + 1 / a - a)) (sl : 0.45 ≤ σ) (su : σ ≤ 0.5)
    (lam : 1 + (a - b) - 2 * σ ≤ 0.82) (D1 : 0.19 < a - b - σ) (D2 : a - b - σ ≤ 0.31)
    (C10 : 0 ≤ C 1) (C11 : C 1 ≤ 0.05) (C00 : 0 ≤ C0) (hC : (C0 ≤ 90 ∧ b ≤ 0.11) ∨ C0 ≤ 43)
    (low : ∀ x Q : ℝ, 0 < x → x ≤ Q → Q - x ≤ (1.55:ℝ) ^ (-(a / b)) / (3 * (a / b)) →
      Q * C (x / Q) ≤ x * C 1 + C0 * ((1.55:ℝ) ^ (-(a / b)) / (3 * (a / b))))
    (high : (0 ≤ J ∧ σ = 1 / 2 ∧ C 1 ≤ 2 * J + 0.001) ∨
      (J ≤ 0 ∧ C 1 ≤ 0.001 ∧ 0.2522 - 1.70 * (0.85 - a) + 0.18 * (0.5 - σ) ≤ a - b - σ)) :
    Good a b 1.55 σ Corr.zero C P q u w := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have b0 : 0 < b := by linarith only [bl]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have ab2 : 2 * b ≤ a := by linarith only [al, bu]
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := 1.55) b0 a0 (by norm_num) q0
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b 1.55 q := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  obtain ⟨γ, hγ⟩ : ∃ x, x = σ + (1 - f) * ((1 - a) - w) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -((1 + (a - b) - 2 * σ) - (1 - u) - f * w - (1 - f) * (1 - a)) / 2 := ⟨_, rfl⟩
  have eA : gmA a b 1.55 σ Corr.zero P q u w = γ := by
    unfold gmA; rw [← hf, dlt_zero, hγ]; ring
  have eB : gmB a b 1.55 σ Corr.zero P q u w = y := by
    unfold gmB; rw [← hf, dlt_zero, hy]; ring
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - (1 - a)) ≤ (1 - f) * 0.85 := mul_le_mul_of_nonneg_left (by linarith only [w1, au]) x0
  have m2 : (1 - f) * ((1 - a) - w) ≤ (1 - f) * 0.18 := mul_le_mul_of_nonneg_left (by linarith only [w0, al]) x0
  have gl : 0.025 ≤ γ := by linarith only [hγ, m1, sl, f0]
  have gu : γ ≤ 0.59 := by linarith only [hγ, m2, su, f0]
  have fw0 : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have xn : 0 ≤ (1 - f) * (1 - a) := mul_nonneg x0 (by linarith only [a1])
  have H82 : -2 * y ≤ 0.82 := by linarith only [hy, lam, fw0, xn, u1]
  have yl : -0.43 ≤ y := by linarith only [H82]
  have yu : y ≤ 0.40 := by
    have k1 : (1 - f) * (w + (a - 1)) ≤ (1 - f) * w := mul_le_mul_of_nonneg_left (by linarith only [a1]) x0
    have k2 : (1 - f) * (1 - a) ≤ (1 - f) * 0.18 := mul_le_mul_of_nonneg_left (by linarith only [al]) x0
    have k3 : f * w ≤ f * u := mul_le_mul_of_nonneg_left wu f0.le
    have k4 : (1 - f) * (1 - u) ≥ 0 := mul_nonneg x0 (by linarith only [u1])
    have k5 : 0 ≤ (1 - f) * u := mul_nonneg x0 (by linarith only [w0, wu])
    have k6 : (1 - f) * 0.18 ≤ 0.18 := by linarith only [f0]
    linarith only [hy, k2, k3, k5, k6, su, al, bu]
  have S0 : 0 ≤ etaB b y * P - f * w / 2 := c6_S0 A a0 b0 bu f0.le fF yl yu H82
  obtain ⟨AA, hAA⟩ : ∃ x, x = Aa a := ⟨_, rfl⟩
  obtain ⟨cA, ct, cH0, cH5⟩ := c67_a al au
  have A1 : 1.096 ≤ AA := by rw [hAA]; linarith only [cA, au]
  obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
  rw [← ht] at ct
  obtain ⟨H, hH⟩ : ∃ x, x = Hs a γ / a := ⟨_, rfl⟩
  have eN : Ncost a b 1.55 σ Corr.zero P q u w
      = AA * (a - b - σ + (1 - a) * f / 2 + (etaB b y * P - f * w / 2)) - q * (t + (a - b - γ) * H) := by
    unfold Ncost
    rw [eA, eB, ← hf, dlt_zero, hAA, ht, hH]
    unfold Aa; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eA]; exact ⟨by linarith only [gl], by linarith only [gu]⟩
  · rw [eB]; exact ⟨yl, yu⟩
  rw [Qtl_zero, eN]
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.55 q := ⟨_, rfl⟩
  rw [← hQ]
  have KC := K_cost (F := 1.55) b0 ab2 (by norm_num) q0
  rw [← hQ] at KC
  obtain ⟨Qq, QU, -⟩ := KC
  have qQ : q ≤ Q := by linarith only [Qq]
  rcases fc with ⟨_, eq, -⟩ | ⟨f1', eQ⟩
  · -- `q ≤ q_c`
    have cost := low q Q q0 qQ QU
    have X1 : 0.19 + 0.075 * f ≤ a - b - σ + (1 - a) * f / 2 + (etaB b y * P - f * w / 2) := by
      have := mul_le_mul_of_nonneg_right (show 0.15 ≤ 1 - a by linarith only [au]) f0.le
      linarith only [this, D1, S0]
    have egd : a - b - γ = (a - b - σ) + (1 - f) * (w - (1 - a)) / 2 := by rw [hγ]; ring
    have g0 : 0 ≤ a - b - γ := by linarith only [hγ, m2, f0, D1]
    have g1 : a - b - γ ≤ 0.31 + 0.425 * (1 - f) := by linarith only [egd, D2, m1]
    have H0 : 0 ≤ H := by rw [hH]; exact c80_Ha_nn a0 a1 (by linarith only [gl])
    have H1 : H ≤ 1.31 := by
      have := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0) (y' := γ) (by norm_num) (by linarith only [gl])) a0.le
      rw [hH]; linarith only [this, cH0, al]
    have L := c6_low (q := q) (f := f) (t := t) (g := a - b - γ) (H := H) (C0 := C0) (C1 := C 1)
      (X := a - b - σ + (1 - a) * f / 2 + (etaB b y * P - f * w / 2)) (AA := AA) al au b0 bu rfl q0 f0 f1 eq A1 X1
      (by linarith only [ct, au]) g0 g1 H0 H1 C11 C00 hC
    linarith only [cost, L]
  · -- the upper part of the weight, `ρ = f = 1`
    have eQ' : Q = q := by rw [hQ, eQ]
    have eγ : γ = σ := by rw [hγ, f1']; ring
    have ey : -2 * y = (1 + (a - b) - 2 * σ) - (1 - u) - w := by rw [hy, f1']; ring
    rw [eQ', div_self q0.ne']
    rw [f1'] at S0 ⊢
    rw [eγ] at hH ⊢
    rw [one_mul] at S0 ⊢
    rw [mul_one]
    obtain ⟨qm, hqm⟩ : ∃ x, x = max q 0.37 := ⟨_, rfl⟩
    have qql : q ≤ qm := by rw [hqm]; exact le_max_left _ _
    have qml : 0.37 ≤ qm := by rw [hqm]; exact le_max_right _ _
    have qmu : qm ≤ 0.4204 := by rw [hqm]; exact max_le (c67_q pt al au).1 (by norm_num)
    have S1 : 0.90 * qm - 0.333 ≤ etaB b y * P - w / 2 := by
      rcases le_total 0.37 q with h | h
      · rw [hqm, max_eq_left h]
        exact c6_gain pt al au bl bu h ey lam yl yu
      · rw [hqm, max_eq_right h]
        norm_num at S0 ⊢; linarith only [S0]
    have E0 : 0 ≤ 0.85 - a := by linarith only [au]
    have E1 : 0.85 - a ≤ 0.03 := by linarith only [al]
    have H0 : 0 ≤ H := by rw [hH]; exact c80_Ha_nn a0 a1 (by linarith only [sl])
    have t0 : 0 ≤ t := by
      have : 1 / a ≤ 1.25 := by rw [div_le_iff₀ a0]; linarith only [al]
      linarith only [ht, this, al]
    have main : qm * C 1 < AA * (a - b - σ + (1 - a) / 2 + (etaB b y * P - w / 2))
        - qm * (t + (a - b - σ) * H) := by
      rcases high with ⟨J0, σh, CJ⟩ | ⟨J0, CJ, DJ⟩
      · have H1 : H ≤ 1.154 + 1.50 * (0.85 - a) := by
          rw [hH, σh, show (1:ℝ) / 2 = 0.50 by norm_num]; exact cH5
        have Ju : 2 * J ≤ 0.255 + 1.40 * (0.85 - a) - 2.652 * b := by
          have c1 : 1.326 ≤ 1 + 1 / a - a := by
            have : 1.176 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
            linarith only [this, au]
          have := mul_le_mul_of_nonneg_right c1 b0.le
          have sq0 := sq_nonneg (0.85 - a)
          linarith only [hJ, this, sq0]
        have h := c6_pos (E := 0.85 - a) (q := qm) (t := t) (H := H) (C1 := C 1) (J := J) bl bu E0 E1 qml qmu ct H1
          CJ Ju S1 A1
        have e1 : 0.35 - (0.85 - a) - b = a - b - σ := by rw [σh]; ring
        have e2 : (0.15 + (0.85 - a)) / 2 = (1 - a) / 2 := by ring
        rwa [e1, e2] at h
      · have H1 : H ≤ 1.154 + 1.50 * (0.85 - a) + 0.26 * (0.5 - σ) := by
          have := c6_Hdiff al au sl su
          rw [hH]; norm_num at this cH5 ⊢; linarith only [this, cH5]
        have h := c6_neg (E := 0.85 - a) (q := qm) (t := t) (H := H) (C1 := C 1) (D := a - b - σ)
          (Δ := 0.5 - σ) E0 E1 (by linarith only [su]) qml qmu ct H1 CJ S1 A1 DJ D2
        have e2 : (0.15 + (0.85 - a)) / 2 = (1 - a) / 2 := by ring
        rwa [e2] at h
    have K0 : 0 ≤ C 1 + (t + (a - b - σ) * H) := by
      have := mul_nonneg (show 0 ≤ a - b - σ by linarith only [D1]) H0
      linarith only [this, C10, t0]
    have := mul_le_mul_of_nonneg_right qql K0
    linarith only [main, this]

theorem C6 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.82 ≤ a) (h' : a ≤ 0.85) (h1 : 0.09 ≤ b)
    (h2 : b ≤ 0.13) : InjAt a b := by
  have b13 : b ≤ 1 / 3 := by linarith only [h2]
  have a0 : 0 < a := by linarith only [h]
  have d2 : 1 / 2 < a - b := by linarith only [h, h2]
  obtain ⟨⟨tl, tu⟩, z0, k0, e, kz6, ez, eh, Ju⟩ := c6_geom h h' h1 h2 rfl rfl rfl rfl
  obtain ⟨k, hk⟩ : ∃ x, x = 1 - (a - b) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ x, x = (a - b) * (1 - a ^ 2) / a := ⟨_, rfl⟩
  rw [← hz] at z0
  rw [← hk] at k0
  rw [← hk, ← hz] at kz6 eh Ju
  obtain ⟨J, hJz⟩ : ∃ x, x = z - k := ⟨_, rfl⟩
  have hJ : J = a * (1 - a) - b * (1 + 1 / a - a) := hJz.trans eh
  rw [← hJz] at Ju
  have kz0 : 0 < k + z := add_pos k0 z0
  have ezJ : z = k + J := by linarith only [hJz]
  rcases le_or_gt (-0.002) J with c | c
  · -- the half shift
    obtain ⟨V, hV⟩ : ∃ x, x = max J 0.002 := ⟨_, rfl⟩
    have V2 : 0.002 ≤ V := by rw [hV]; exact le_max_right _ _
    have VJ : J ≤ V := by rw [hV]; exact le_max_left _ _
    have V0 : 0 < V := by linarith only [V2]
    have VJ4 : V - J ≤ 0.004 := by
      have : V ≤ J + 0.004 := by rw [hV]; exact max_le (by linarith only []) (by linarith only [c])
      linarith only [this]
    have b11 : b ≤ 0.11 := c6_b11 h h' eh (by rw [← hJz]; exact c)
    obtain ⟨-, -, D1, D2⟩ : (0.45 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 0.5) ∧ 1 + (a - b) - 2 * (1 / 2) ≤ 0.82 ∧
        0.19 < a - b - 1 / 2 ∧ a - b - 1 / 2 ≤ 0.31 := by
      have Dh := c6_Dhalf h h' hk hz (by rw [← hJz]; exact c)
      refine ⟨by norm_num, by linarith only [h', h1], by linarith only [Dh, h], by linarith only [h', h1]⟩
    refine inj_half (F := 1.55) (v := V * k / (k + z)) (l := V * z / (k + z)) (s₀ := k + J * k / (k + z))
      hb hab hs b13 (by norm_num) Corr.zero d2 (div_pos (mul_pos V0 k0) kz0) (div_pos (mul_pos V0 z0) kz0)
      (fun P q u w M pt => ?_)
    intro k' z'
    have ek : k' = k := by simp only [k', hk]
    have ez' : z' = z := by simp only [z', hz]
    rw [ek, ez']
    have n1 : k + z ≠ 0 := kz0.ne'
    have n2 := V0.ne'
    have n3 := k0.ne'
    have n4 := z0.ne'
    have C1e : (1 * k - V * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (V * k / (k + z)))
        + (k + J * k / (k + z) - V * z / (k + z) - 1 * z) ^ 2 / (2 * (V * z / (k + z))) = (V + J) ^ 2 / (2 * V) := by
      have n5 : k + (k + J) ≠ 0 := by rw [← ezJ]; exact n1
      have n6 : k + J ≠ 0 := by rw [← ezJ]; exact n4
      rw [ezJ]; field_simp; ring
    have C0e : (0 * k - V * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (V * k / (k + z)))
        + (k + J * k / (k + z) - V * z / (k + z) - 0 * z) ^ 2 / (2 * (V * z / (k + z)))
        = ((k + z) ^ 2 + V ^ 2 - J ^ 2) / (2 * V) := by
      have n5 : k + (k + J) ≠ 0 := by rw [← ezJ]; exact n1
      have n6 : k + J ≠ 0 := by rw [← ezJ]; exact n4
      rw [ezJ]; field_simp; ring
    have xJ : J ≤ k + z := by linarith only [ezJ, k0]
    have C0b : ((k + z) ^ 2 + V ^ 2 - J ^ 2) / (2 * V) ≤ (k + z + V - J) ^ 2 / (2 * V) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith only [V0])
      have := mul_nonneg (sub_nonneg.2 VJ) (show 0 ≤ k + z - J by linarith only [xJ])
      linarith only [this]
    have C090 : (k + z + V - J) ^ 2 / (2 * V) ≤ 90 := by
      rw [div_le_iff₀ (by linarith only [V0])]
      rcases le_total 0.002 J with c' | c'
      · have eV : V = J := by rw [hV]; exact max_eq_left c'
        have := pow_le_pow_left₀ kz0.le kz6 2
        rw [eV, show k + z + J - J = k + z by ring]
        norm_num at this
        linarith only [this, c']
      · have eV : V = 0.002 := by rw [hV]; exact max_eq_right c'
        have := pow_le_pow_left₀ (show 0 ≤ k + z + V - J by linarith only [kz0, VJ])
          (show k + z + V - J ≤ 0.590 by linarith only [kz6, VJ4]) 2
        norm_num at this
        linarith only [this, eV]
    have C1J : 0 ≤ J → (V + J) ^ 2 / (2 * V) ≤ 2 * J + 0.001 := by
      intro J00
      rw [div_le_iff₀ (by linarith only [V0])]
      rcases le_total 0.002 J with c' | c'
      · have eV : V = J := by rw [hV]; exact max_eq_left c'
        rw [eV]
        have := mul_nonneg (show (0:ℝ) ≤ 0.002 by norm_num) (show 0 ≤ J by linarith only [c'])
        linarith only [this]
      · have eV : V = 0.002 := by rw [hV]; exact max_eq_right c'
        have := mul_nonneg (sub_nonneg.2 c') J00
        rw [eV]; linarith only [this, J00]
    have C11' : (V + J) ^ 2 / (2 * V) ≤ 0.05 := by
      rcases le_total 0 J with c' | c'
      · linarith only [C1J c', Ju]
      · rw [div_le_iff₀ (by linarith only [V0])]
        have eV : V = 0.002 := by rw [hV]; exact max_eq_right (by linarith only [c'])
        have := mul_nonpos_of_nonpos_of_nonneg c' (show 0 ≤ J + 0.004 by linarith only [c])
        rw [eV]; linarith only [this]
    refine c6_main (J := J) (σ := 1 / 2) (C0 := 90) pt h h' h1 h2 hJ (by norm_num) (by norm_num)
      (by linarith only [h', h1]) D1 D2 ?_ ?_ (by norm_num) (Or.inl ⟨le_rfl, b11⟩) ?_ ?_
    · rw [C1e]; exact div_nonneg (sq_nonneg _) (by linarith only [V0])
    · rw [C1e]; exact C11'
    · intro x Q x0 xQ QU
      have Q0 : 0 < Q := x0.trans_le xQ
      have H := H_convex (α := k) (β := V * k / (k + z) + (k + J * k / (k + z)))
        (γ := k + J * k / (k + z) - V * z / (k + z)) (δ := z) (q := x) (Q := Q) (v := V * k / (k + z))
        (l := V * z / (k + z)) (div_pos (mul_pos V0 k0) kz0) (div_pos (mul_pos V0 z0) kz0) x0.le xQ Q0
      have c0 : (0 * k - V * k / (k + z) - (k + J * k / (k + z))) ^ 2 / (2 * (V * k / (k + z)))
          + (k + J * k / (k + z) - V * z / (k + z) - 0 * z) ^ 2 / (2 * (V * z / (k + z))) ≤ 90 := by
        rw [C0e]; exact C0b.trans C090
      simp only [sub_sub] at H c0 ⊢
      refine H.trans ?_
      have m := mul_le_mul_of_nonneg_left c0 (sub_nonneg.2 xQ)
      have m2 := mul_le_mul_of_nonneg_left QU (show (0:ℝ) ≤ 90 by norm_num)
      linarith only [m, m2]
    · rcases le_total 0 J with c' | c'
      · exact Or.inl ⟨c', rfl, by rw [C1e]; exact C1J c'⟩
      · refine Or.inr ⟨c', ?_, ?_⟩
        · rw [C1e, div_le_iff₀ (by linarith only [V0])]
          have eV : V = 0.002 := by rw [hV]; exact max_eq_right (by linarith only [c'])
          have := mul_nonpos_of_nonpos_of_nonneg c' (show 0 ≤ J + 0.004 by linarith only [c])
          rw [eV]; linarith only [this]
        · have Dh := c6_Dhalf h h' hk hz (by rw [← hJz]; exact c)
          linarith only [Dh]
  · -- the rank-one choice
    have J0 : J < 0 := by linarith only [c]
    have kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b) := by rw [← hz, ← hk]; linarith only [hJz, J0]
    have t1 : 1 / a - a < 1 := by linarith only [tl]
    refine inj_rank (F := 1.55) hb hab hs b13 (by norm_num) Corr.zero kz t1 (fun P q u w M pt => ?_)
    intro k' z'
    have ek : k' = k := by simp only [k', hk]
    have ez' : z' = z := by simp only [z', hz]
    rw [ek, ez']
    obtain ⟨σ, hσ⟩ : ∃ x, x = z / (k + z) := ⟨_, rfl⟩
    rw [← hσ]
    obtain ⟨⟨sl, su⟩, lam, D1, D2⟩ := c6_rank4 (σ := σ) h h' h1 h2 rfl rfl hk hz (by rw [← hJz]; exact J0) hσ
    have kmz : 0 < k - z := by linarith only [hJz, J0]
    have Kn : 0 ≤ (k + z) ^ 2 / (4 * (k - z)) := div_nonneg (sq_nonneg _) (by linarith only [kmz])
    have K43 : (k + z) ^ 2 / (4 * (k - z)) ≤ 43 := by
      rw [div_le_iff₀ (by linarith only [kmz])]
      have := pow_le_pow_left₀ kz0.le kz6 2
      norm_num at this
      linarith only [this, c, hJz]
    refine c6_main (J := J) (σ := σ) (C0 := 43) pt h h' h1 h2 hJ sl su.le lam D1 D2 ?_ ?_ (by norm_num)
      (Or.inr le_rfl) ?_ (Or.inr ⟨J0.le, ?_, ?_⟩)
    · simp
    · norm_num
    · intro x Q x0 xQ QU
      have Q0 : 0 < Q := x0.trans_le xQ
      have i : Q * (1 - x / Q) ^ 2 ≤ Q - x := by
        have e : Q * (1 - x / Q) ^ 2 = (Q - x) * (Q - x) / Q := by
          have := Q0.ne'; field_simp
        rw [e, div_le_iff₀ Q0]
        exact mul_le_mul_of_nonneg_left (by linarith only [x0]) (sub_nonneg.2 xQ)
      have m := mul_le_mul K43 (i.trans QU) (mul_nonneg Q0.le (sq_nonneg _)) (by norm_num)
      have e : x * ((k + z) ^ 2 / (4 * (k - z)) * (1 - 1) ^ 2) = 0 := by ring
      rw [e, zero_add]
      linear_combination m
    · norm_num
    · have tl' : 0.60 ≤ 1 - (1 / a - a) := tl
      have n1 : 1 - (a - b) * (1 - (1 / a - a)) ≠ 0 := by
        rw [← e, ← hk, ← hz]; exact kz0.ne'
      have eσ : σ * (1 - (a - b) * (1 - (1 / a - a))) = (a - b) * (1 - (1 - (1 / a - a))) := by
        rw [← e, ← ez, ← hk, ← hz, hσ, div_mul_cancel₀ _ kz0.ne']
      have hD : (a - b - σ) * (1 - (1 - (1 / a - a)) * (1 - σ)) = (1 - (1 / a - a)) * σ * (1 - σ) := by
        obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
        rw [← ht] at eσ ⊢
        linear_combination (-(1 : ℝ)) * eσ
      exact c6_Drank h h' rfl tl tu sl su.le hD

end
end Smol1
