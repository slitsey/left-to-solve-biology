import Pos.R9P8
/-! R9: `0.60 ≤ a ≤ 2/3`, `b ≤ 2a - 1`, by the paper's proof (R9.1–R9.7). -/
namespace Smol1

theorem R9 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.60 ≤ a) (h' : a ≤ 2 / 3) (h2 : b ≤ 2 * a - 1) : InjAt a b :=
  r9p_of_sign r9p_S2 hb hab hs (by norm_num at h ⊢; linarith only [h]) h' h2

end Smol1
