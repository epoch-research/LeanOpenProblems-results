import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 0 through 95. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass0 : testBox 0 := by decide +kernel
private theorem pass1 : testBox 1 := by decide +kernel
private theorem pass2 : testBox 2 := by decide +kernel
private theorem pass3 : testBox 3 := by decide +kernel
private theorem pass4 : testBox 4 := by decide +kernel
private theorem pass5 : testBox 5 := by decide +kernel
private theorem pass6 : testBox 6 := by decide +kernel
private theorem pass7 : testBox 7 := by decide +kernel
private theorem pass8 : testBox 8 := by decide +kernel
private theorem pass9 : testBox 9 := by decide +kernel
private theorem pass10 : testBox 10 := by decide +kernel
private theorem pass11 : testBox 11 := by decide +kernel
private theorem pass12 : testBox 12 := by decide +kernel
private theorem pass13 : testBox 13 := by decide +kernel
private theorem pass14 : testBox 14 := by decide +kernel
private theorem pass15 : testBox 15 := by decide +kernel
private theorem pass16 : testBox 16 := by decide +kernel
private theorem pass17 : testBox 17 := by decide +kernel
private theorem pass18 : testBox 18 := by decide +kernel
private theorem pass19 : testBox 19 := by decide +kernel
private theorem pass20 : testBox 20 := by decide +kernel
private theorem pass21 : testBox 21 := by decide +kernel
private theorem pass22 : testBox 22 := by decide +kernel
private theorem pass23 : testBox 23 := by decide +kernel
private theorem pass24 : testBox 24 := by decide +kernel
private theorem pass25 : testBox 25 := by decide +kernel
private theorem pass26 : testBox 26 := by decide +kernel
private theorem pass27 : testBox 27 := by decide +kernel
private theorem pass28 : testBox 28 := by decide +kernel
private theorem pass29 : testBox 29 := by decide +kernel
private theorem pass30 : testBox 30 := by decide +kernel
private theorem pass31 : testBox 31 := by decide +kernel
private theorem pass32 : testBox 32 := by decide +kernel
private theorem pass33 : testBox 33 := by decide +kernel
private theorem pass34 : testBox 34 := by decide +kernel
private theorem pass35 : testBox 35 := by decide +kernel
private theorem pass36 : testBox 36 := by decide +kernel
private theorem pass37 : testBox 37 := by decide +kernel
private theorem pass38 : testBox 38 := by decide +kernel
private theorem pass39 : testBox 39 := by decide +kernel
private theorem pass40 : testBox 40 := by decide +kernel
private theorem pass41 : testBox 41 := by decide +kernel
private theorem pass42 : testBox 42 := by decide +kernel
private theorem pass43 : testBox 43 := by decide +kernel
private theorem pass44 : testBox 44 := by decide +kernel
private theorem pass45 : testBox 45 := by decide +kernel
private theorem pass46 : testBox 46 := by decide +kernel
private theorem pass47 : testBox 47 := by decide +kernel
private theorem pass48 : testBox 48 := by decide +kernel
private theorem pass49 : testBox 49 := by decide +kernel
private theorem pass50 : testBox 50 := by decide +kernel
private theorem pass51 : testBox 51 := by decide +kernel
private theorem pass52 : testBox 52 := by decide +kernel
private theorem pass53 : testBox 53 := by decide +kernel
private theorem pass54 : testBox 54 := by decide +kernel
private theorem pass55 : testBox 55 := by decide +kernel
private theorem pass56 : testBox 56 := by decide +kernel
private theorem pass57 : testBox 57 := by decide +kernel
private theorem pass58 : testBox 58 := by decide +kernel
private theorem pass59 : testBox 59 := by decide +kernel
private theorem pass60 : testBox 60 := by decide +kernel
private theorem pass61 : testBox 61 := by decide +kernel
private theorem pass62 : testBox 62 := by decide +kernel
private theorem pass63 : testBox 63 := by decide +kernel
private theorem pass64 : testBox 64 := by decide +kernel
private theorem pass65 : testBox 65 := by decide +kernel
private theorem pass66 : testBox 66 := by decide +kernel
private theorem pass67 : testBox 67 := by decide +kernel
private theorem pass68 : testBox 68 := by decide +kernel
private theorem pass69 : testBox 69 := by decide +kernel
private theorem pass70 : testBox 70 := by decide +kernel
private theorem pass71 : testBox 71 := by decide +kernel
private theorem pass72 : testBox 72 := by decide +kernel
private theorem pass73 : testBox 73 := by decide +kernel
private theorem pass74 : testBox 74 := by decide +kernel
private theorem pass75 : testBox 75 := by decide +kernel
private theorem pass76 : testBox 76 := by decide +kernel
private theorem pass77 : testBox 77 := by decide +kernel
private theorem pass78 : testBox 78 := by decide +kernel
private theorem pass79 : testBox 79 := by decide +kernel
private theorem pass80 : testBox 80 := by decide +kernel
private theorem pass81 : testBox 81 := by decide +kernel
private theorem pass82 : testBox 82 := by decide +kernel
private theorem pass83 : testBox 83 := by decide +kernel
private theorem pass84 : testBox 84 := by decide +kernel
private theorem pass85 : testBox 85 := by decide +kernel
private theorem pass86 : testBox 86 := by decide +kernel
private theorem pass87 : testBox 87 := by decide +kernel
private theorem pass88 : testBox 88 := by decide +kernel
private theorem pass89 : testBox 89 := by decide +kernel
private theorem pass90 : testBox 90 := by decide +kernel
private theorem pass91 : testBox 91 := by decide +kernel
private theorem pass92 : testBox 92 := by decide +kernel
private theorem pass93 : testBox 93 := by decide +kernel
private theorem pass94 : testBox 94 := by decide +kernel
private theorem pass95 : testBox 95 := by decide +kernel

theorem sheet0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 96) : testBox i := by
  interval_cases i
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39
  · exact pass40
  · exact pass41
  · exact pass42
  · exact pass43
  · exact pass44
  · exact pass45
  · exact pass46
  · exact pass47
  · exact pass48
  · exact pass49
  · exact pass50
  · exact pass51
  · exact pass52
  · exact pass53
  · exact pass54
  · exact pass55
  · exact pass56
  · exact pass57
  · exact pass58
  · exact pass59
  · exact pass60
  · exact pass61
  · exact pass62
  · exact pass63
  · exact pass64
  · exact pass65
  · exact pass66
  · exact pass67
  · exact pass68
  · exact pass69
  · exact pass70
  · exact pass71
  · exact pass72
  · exact pass73
  · exact pass74
  · exact pass75
  · exact pass76
  · exact pass77
  · exact pass78
  · exact pass79
  · exact pass80
  · exact pass81
  · exact pass82
  · exact pass83
  · exact pass84
  · exact pass85
  · exact pass86
  · exact pass87
  · exact pass88
  · exact pass89
  · exact pass90
  · exact pass91
  · exact pass92
  · exact pass93
  · exact pass94
  · exact pass95

end Erdos1020.Blocks.Mixed
