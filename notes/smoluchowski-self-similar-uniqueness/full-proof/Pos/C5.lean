import Pos.C5m
import Pos.C5s
/-! `C85` on `[.80, .82]`, `b ≤ .13` (PAPER.md 3739-3918). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

theorem C5 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.80 ≤ a) (h' : a ≤ 0.82) (h2 : b ≤ 0.13) :
    InjAt a b := by
  have b13 : b ≤ 1 / 3 := by linarith only [h2]
  have d2 : 1 / 2 < a - b := by linarith only [h, h2]
  obtain ⟨_, _, JL, _, z0, k0⟩ := c5_geom h h' hb h2 rfl rfl rfl rfl rfl
  rcases le_or_gt b 0.08 with c | c
  · have J0 : 0 < (a - b) * (1 - a ^ 2) / a - (1 - (a - b)) := by linarith only [JL, c]
    have kz0 := add_pos k0 z0
    exact inj_half (F := 1.30) hb hab hs b13 (by norm_num) (c5_corr (1 - b / 0.08)) d2
      (div_pos (mul_pos J0 k0) kz0) (div_pos (mul_pos J0 z0) kz0)
      (fun P q u w M pt => c5_two_s pt h h' hb c)
  · exact inj_half (F := 1.30) (v := 0.014) (l := 0.04) (s₀ := 1 - (a - b)) hb hab hs b13 (by norm_num) Corr.zero d2
      (by norm_num) (by norm_num) (fun P q u w M pt => c5_two_m pt h h' c.le h2)

end
end Smol1
