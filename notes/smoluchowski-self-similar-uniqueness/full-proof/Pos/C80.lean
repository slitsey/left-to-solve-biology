import Pos.C80e
/-! `C85` of the contract on `[2/3, .80]` (PAPER.md 3248-3599). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

theorem C80 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 2 / 3 ≤ a) (h' : a ≤ 0.80) : InjAt a b := by
  rcases le_or_gt a 0.70 with c | c
  · rcases le_or_gt b (a / 5) with c' | c'
    · exact c80_C2 hb hab hs ⟨hb, h, h', fun _ => c', fun x => absurd x (by linarith only [c]),
        fun x => absurd x (by linarith only [c])⟩
    · exact c80_row1 hb h c c'.le hs
  rcases le_or_gt a 0.75 with c' | c'
  · rcases le_or_gt b 0.18 with d | d
    · exact c80_C2 hb hab hs ⟨hb, h, h', fun x => absurd x (by linarith only [c]), fun _ => d,
        fun x => absurd x (by linarith only [c'])⟩
    · exact c80_row23 c.le h' hb (by linarith only [d]) hs
        (fun P q u w M pt => c80_two2 pt c.le c' d.le hs)
  rcases le_or_gt b 0.14 with d | d
  · exact c80_C2 hb hab hs ⟨hb, h, h', fun x => absurd x (by linarith only [c]), fun _ => by linarith only [d],
      fun _ => d⟩
  · exact c80_row23 (by linarith only [c']) h' hb (by linarith only [d]) hs
      (fun P q u w M pt => c80_two3 pt c'.le h' d.le hs)
end
end Smol1
