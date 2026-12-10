import Submission.E713.PartialLatinChart

/-! # Robust order rounding for partial Latin rectangles

* `partialLatinComplete` and `partialLatinCompleteQuant`: complete occupied rows and
  retain an almost-full subset satisfying all five hypotheses of `roundRows`.
* `partialLatinRound` and `partialLatinRoundScale`: round the exact padded degree
  to `BinWindow`, or the original real scale to any prescribed relative binary window.
* `partialLatinTendsto`: order rounding for a varying family of partial Latin charts.
* `partialLatinChartSupportOrder`: geometry-facing inverse on the scale `√m`, using
  only an almost-full supply of good ordered rectangles across the eligible pencils.

Definitions and theorems are in namespace `E713.Latin`. -/
