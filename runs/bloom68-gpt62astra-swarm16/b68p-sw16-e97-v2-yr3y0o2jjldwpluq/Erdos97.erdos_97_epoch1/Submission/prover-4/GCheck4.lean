import Submission.GData4

/-! Kernel-checked integer comparisons: exposure margins, neighbor and linear-form data. -/
namespace G4
open E97Cert
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def eb (i : Site) (k : Fin 4) : Prop :=
  (∀ j : I, 2 * (X i j - X (edge i k) j) = Aa i k * H (rwid i k) j + Bb i k * L (rwid i k) j ∧
    2 * (Y i j - Y (edge i k) j) = Cc i k * H (rwid i k) j + Dd i k * L (rwid i k) j) ∧
  (Aa i k)^2 + 3 * (Cc i k)^2 = 4 ∧
  (Bb i k)^2 + 3 * (Dd i k)^2 = 12 ∧
  (Aa i k) * (Bb i k) + 3 * (Cc i k) * (Dd i k) = 0
instance (i : Site) (k : Fin 4) : Decidable (eb i k) := by unfold eb; infer_instance

def checked (i : Site) : Prop := (∑ j, |X i j|) ≤ 4 ∧ (∑ j, |Y i j|) ≤ 4 ∧
  (∑ j, X i j * C j) = CX i ∧ (∑ j, Y i j * C j) = CY i ∧
  (∀ j : Site, i ≠ j → (|NX i| + |NY i|) * 8 * 2^48 <
   NX i * (CX i - CX j) + NY i * (CY i - CY j)) ∧
  (∀ k l : Fin 4, edge i k = edge i l → k = l) ∧ ∀ k : Fin 4, eb i k
instance (i : Site) : Decidable (checked i) := by unfold checked; infer_instance

private theorem checked0 : checked 0 := by decide +kernel
private theorem checked1 : checked 1 := by decide +kernel
private theorem checked2 : checked 2 := by decide +kernel
private theorem checked3 : checked 3 := by decide +kernel
private theorem checked4 : checked 4 := by decide +kernel
private theorem checked5 : checked 5 := by decide +kernel
private theorem checked6 : checked 6 := by decide +kernel
private theorem checked7 : checked 7 := by decide +kernel
private theorem checked8 : checked 8 := by decide +kernel
private theorem checked9 : checked 9 := by decide +kernel
private theorem checked10 : checked 10 := by decide +kernel
private theorem checked11 : checked 11 := by decide +kernel
private theorem checked12 : checked 12 := by decide +kernel
private theorem checked13 : checked 13 := by decide +kernel
private theorem checked14 : checked 14 := by decide +kernel
private theorem checked15 : checked 15 := by decide +kernel
private theorem checked16 : checked 16 := by decide +kernel
private theorem checked17 : checked 17 := by decide +kernel
private theorem checked18 : checked 18 := by decide +kernel
private theorem checked19 : checked 19 := by decide +kernel
private theorem checked20 : checked 20 := by decide +kernel
private theorem checked21 : checked 21 := by decide +kernel
private theorem checked22 : checked 22 := by decide +kernel
private theorem checked23 : checked 23 := by decide +kernel
private theorem checked24 : checked 24 := by decide +kernel
private theorem checked25 : checked 25 := by decide +kernel
private theorem checked26 : checked 26 := by decide +kernel
private theorem checked27 : checked 27 := by decide +kernel
private theorem checked28 : checked 28 := by decide +kernel
private theorem checked29 : checked 29 := by decide +kernel
private theorem checked30 : checked 30 := by decide +kernel
private theorem checked31 : checked 31 := by decide +kernel
private theorem checked32 : checked 32 := by decide +kernel
private theorem checked33 : checked 33 := by decide +kernel
private theorem checked34 : checked 34 := by decide +kernel
private theorem checked35 : checked 35 := by decide +kernel
private theorem checked36 : checked 36 := by decide +kernel
private theorem checked37 : checked 37 := by decide +kernel
private theorem checked38 : checked 38 := by decide +kernel
private theorem checked39 : checked 39 := by decide +kernel
private theorem checked40 : checked 40 := by decide +kernel
private theorem checked41 : checked 41 := by decide +kernel
private theorem checked42 : checked 42 := by decide +kernel
private theorem checked43 : checked 43 := by decide +kernel
private theorem checked44 : checked 44 := by decide +kernel
private theorem checked45 : checked 45 := by decide +kernel
private theorem checked46 : checked 46 := by decide +kernel
private theorem checked47 : checked 47 := by decide +kernel
private theorem checked48 : checked 48 := by decide +kernel
private theorem checked49 : checked 49 := by decide +kernel
private theorem checked50 : checked 50 := by decide +kernel
private theorem checked51 : checked 51 := by decide +kernel
private theorem checked52 : checked 52 := by decide +kernel
private theorem checked53 : checked 53 := by decide +kernel
private theorem checked54 : checked 54 := by decide +kernel
private theorem checked55 : checked 55 := by decide +kernel
private theorem checked56 : checked 56 := by decide +kernel
private theorem checked57 : checked 57 := by decide +kernel
private theorem checked58 : checked 58 := by decide +kernel
private theorem checked59 : checked 59 := by decide +kernel
private theorem checked60 : checked 60 := by decide +kernel
private theorem checked61 : checked 61 := by decide +kernel
private theorem checked62 : checked 62 := by decide +kernel
private theorem checked63 : checked 63 := by decide +kernel
private theorem checked64 : checked 64 := by decide +kernel
private theorem checked65 : checked 65 := by decide +kernel
private theorem checked66 : checked 66 := by decide +kernel
private theorem checked67 : checked 67 := by decide +kernel
private theorem checked68 : checked 68 := by decide +kernel
private theorem checked69 : checked 69 := by decide +kernel
private theorem checked70 : checked 70 := by decide +kernel
private theorem checked71 : checked 71 := by decide +kernel
private theorem checked72 : checked 72 := by decide +kernel
private theorem checked73 : checked 73 := by decide +kernel
private theorem checked74 : checked 74 := by decide +kernel
private theorem checked75 : checked 75 := by decide +kernel
private theorem checked76 : checked 76 := by decide +kernel
private theorem checked77 : checked 77 := by decide +kernel
private theorem checked78 : checked 78 := by decide +kernel
private theorem checked79 : checked 79 := by decide +kernel
private theorem checked80 : checked 80 := by decide +kernel
private theorem checked81 : checked 81 := by decide +kernel
private theorem checked82 : checked 82 := by decide +kernel
private theorem checked83 : checked 83 := by decide +kernel
private theorem checked84 : checked 84 := by decide +kernel
private theorem checked85 : checked 85 := by decide +kernel
private theorem checked86 : checked 86 := by decide +kernel
private theorem checked87 : checked 87 := by decide +kernel
private theorem checked88 : checked 88 := by decide +kernel
private theorem checked89 : checked 89 := by decide +kernel
private theorem checked90 : checked 90 := by decide +kernel
private theorem checked91 : checked 91 := by decide +kernel
private theorem checked92 : checked 92 := by decide +kernel
private theorem checked93 : checked 93 := by decide +kernel
private theorem checked94 : checked 94 := by decide +kernel
private theorem checked95 : checked 95 := by decide +kernel
private theorem checked96 : checked 96 := by decide +kernel
private theorem checked97 : checked 97 := by decide +kernel
private theorem checked98 : checked 98 := by decide +kernel
private theorem checked99 : checked 99 := by decide +kernel
private theorem checked100 : checked 100 := by decide +kernel
private theorem checked101 : checked 101 := by decide +kernel
private theorem checked102 : checked 102 := by decide +kernel
private theorem checked103 : checked 103 := by decide +kernel
private theorem checked104 : checked 104 := by decide +kernel
private theorem checked105 : checked 105 := by decide +kernel
private theorem checked106 : checked 106 := by decide +kernel
private theorem checked107 : checked 107 := by decide +kernel
private theorem checked108 : checked 108 := by decide +kernel
private theorem checked109 : checked 109 := by decide +kernel
private theorem checked110 : checked 110 := by decide +kernel
private theorem checked111 : checked 111 := by decide +kernel
private theorem checked112 : checked 112 := by decide +kernel
private theorem checked113 : checked 113 := by decide +kernel
private theorem checked114 : checked 114 := by decide +kernel
private theorem checked115 : checked 115 := by decide +kernel
private theorem checked116 : checked 116 := by decide +kernel
private theorem checked117 : checked 117 := by decide +kernel
private theorem checked118 : checked 118 := by decide +kernel
private theorem checked119 : checked 119 := by decide +kernel
private theorem checked120 : checked 120 := by decide +kernel
private theorem checked121 : checked 121 := by decide +kernel
private theorem checked122 : checked 122 := by decide +kernel
private theorem checked123 : checked 123 := by decide +kernel
private theorem checked124 : checked 124 := by decide +kernel
private theorem checked125 : checked 125 := by decide +kernel
private theorem checked126 : checked 126 := by decide +kernel
private theorem checked127 : checked 127 := by decide +kernel
private theorem checked128 : checked 128 := by decide +kernel
private theorem checked129 : checked 129 := by decide +kernel
private theorem checked130 : checked 130 := by decide +kernel
private theorem checked131 : checked 131 := by decide +kernel
private theorem checked132 : checked 132 := by decide +kernel
private theorem checked133 : checked 133 := by decide +kernel
private theorem checked134 : checked 134 := by decide +kernel
private theorem checked135 : checked 135 := by decide +kernel
private theorem checked136 : checked 136 := by decide +kernel
private theorem checked137 : checked 137 := by decide +kernel
private theorem checked138 : checked 138 := by decide +kernel
private theorem checked139 : checked 139 := by decide +kernel
private theorem checked140 : checked 140 := by decide +kernel
private theorem checked141 : checked 141 := by decide +kernel
private theorem checked142 : checked 142 := by decide +kernel
private theorem checked143 : checked 143 := by decide +kernel
private theorem checked144 : checked 144 := by decide +kernel
private theorem checked145 : checked 145 := by decide +kernel
private theorem checked146 : checked 146 := by decide +kernel
private theorem checked147 : checked 147 := by decide +kernel
private theorem checked148 : checked 148 := by decide +kernel
private theorem checked149 : checked 149 := by decide +kernel
private theorem checked150 : checked 150 := by decide +kernel
private theorem checked151 : checked 151 := by decide +kernel
private theorem checked152 : checked 152 := by decide +kernel
private theorem checked153 : checked 153 := by decide +kernel
private theorem checked154 : checked 154 := by decide +kernel
private theorem checked155 : checked 155 := by decide +kernel
private theorem checked156 : checked 156 := by decide +kernel
private theorem checked157 : checked 157 := by decide +kernel
private theorem checked158 : checked 158 := by decide +kernel
private theorem checked159 : checked 159 := by decide +kernel
private theorem checked160 : checked 160 := by decide +kernel
private theorem checked161 : checked 161 := by decide +kernel
private theorem checked162 : checked 162 := by decide +kernel
private theorem checked163 : checked 163 := by decide +kernel
private theorem checked164 : checked 164 := by decide +kernel
private theorem checked165 : checked 165 := by decide +kernel
private theorem checked166 : checked 166 := by decide +kernel
private theorem checked167 : checked 167 := by decide +kernel
theorem check (i : Site) : checked i := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132
  · exact checked133
  · exact checked134
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143
  · exact checked144
  · exact checked145
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155
  · exact checked156
  · exact checked157
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164
  · exact checked165
  · exact checked166
  · exact checked167
end G4
