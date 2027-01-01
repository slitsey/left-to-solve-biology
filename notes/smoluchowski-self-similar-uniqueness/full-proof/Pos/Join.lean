import Pos.R2
import Pos.R3
import Pos.R4
import Pos.R5
import Pos.R6
import Pos.R7
import Pos.R8p
import Pos.R9
import Pos.C80
import Pos.C4
import Pos.C5
import Pos.C6
import Pos.C7
import Pos.C8
import Pos.S05
import Pos.S06
import Pos.S10
import Pos.S07
import Pos.S15
import Pos.r15_Path
/-! Joining the regions. -/
namespace Smol1
theorem C85 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 2 / 3 ≤ a) (h' : a ≤ 0.85) : InjAt a b := by
  rcases le_total a 0.80 with c | c
  · exact C80 hb hab hs h c
  rcases le_total b 0.13 with d | d
  swap
  · exact C4 hb hab hs c h' d
  rcases le_total a 0.82 with e | e
  · exact C5 hb hab hs c e d
  rcases le_total b 0.09 with f | f
  exacts [C7 hb hab hs e h' f, C6 hb hab hs e h' f d]
theorem inj_of {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
    (h : 0.45 ≤ a) : InjAt a b := by
  rcases le_total a 0.55 with h1 | h1
  · rcases le_total b 0.15 with c | c
    · exact R2 hb hab hs h h1 c
    rcases le_total (a - b) 0.10 with d | d
    · exact R3 hb hab hs h h1 d
    rcases le_total (a - b) 0.20 with e | e
    exacts [R4 hb hab hs h h1 d e, R5 hb hab hs h h1 c e]
  rcases le_total a 0.60 with h2 | h2
  · rcases le_total b (2 * a - 1) with c | c
    exacts [R8 hb hab hs h1 h2 c, R7 hb hab hs h1 h2 c]
  rcases le_total (2 / 3) a with h3 | h3
  swap
  · rcases le_total b (2 * a - 1) with c | c
    · exact R9 hb hab hs h2 h3 c
    rcases h3.lt_or_eq with d | d
    exacts [R6 hb hab hs h2 d c, by linarith]
  rcases le_total a 0.85 with h4 | h4
  · exact C85 hb hab hs h3 h4
  rcases le_total a 0.90 with h5 | h5
  · rcases le_total a 0.87 with d | d
    · rcases le_total b 0.118 with c | c
      exacts [S15 hb hab hs h4 h5 (by linarith) fun _ => c, C8 hb hab hs h4 d c]
    · exact S15 hb hab hs h4 h5 (by linarith) fun e => absurd e (not_lt.2 d)
  rcases le_total a 0.93 with h6 | h6
  · exact S10 hb hab hs h5 h6
  rcases le_total a 0.94 with h7 | h7
  · exact S07 hb hab hs h6 h7
  rcases le_total a 0.95 with h8 | h8
  exacts [S06 hb hab hs h7 h8, S05 hb hab hs h8]
/-- uniqueness for `0 < b < a`, `a + b < 1` -/
theorem h4 : H4 := r15_h4_of fun _ _ hb hab hs h => inj_of hb hab hs (by linarith)
end Smol1
