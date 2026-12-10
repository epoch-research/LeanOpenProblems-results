import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 96 through 191. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass96 : testBox 96 := by decide +kernel
private theorem pass97 : testBox 97 := by decide +kernel
private theorem pass98 : testBox 98 := by decide +kernel
private theorem pass99 : testBox 99 := by decide +kernel
private theorem pass100 : testBox 100 := by decide +kernel
private theorem pass101 : testBox 101 := by decide +kernel
private theorem pass102 : testBox 102 := by decide +kernel
private theorem pass103 : testBox 103 := by decide +kernel
private theorem pass104 : testBox 104 := by decide +kernel
private theorem pass105 : testBox 105 := by decide +kernel
private theorem pass106 : testBox 106 := by decide +kernel
private theorem pass107 : testBox 107 := by decide +kernel
private theorem pass108 : testBox 108 := by decide +kernel
private theorem pass109 : testBox 109 := by decide +kernel
private theorem pass110 : testBox 110 := by decide +kernel
private theorem pass111 : testBox 111 := by decide +kernel
private theorem pass112 : testBox 112 := by decide +kernel
private theorem pass113 : testBox 113 := by decide +kernel
private theorem pass114 : testBox 114 := by decide +kernel
private theorem pass115 : testBox 115 := by decide +kernel
private theorem pass116 : testBox 116 := by decide +kernel
private theorem pass117 : testBox 117 := by decide +kernel
private theorem pass118 : testBox 118 := by decide +kernel
private theorem pass119 : testBox 119 := by decide +kernel
private theorem pass120 : testBox 120 := by decide +kernel
private theorem pass121 : testBox 121 := by decide +kernel
private theorem pass122 : testBox 122 := by decide +kernel
private theorem pass123 : testBox 123 := by decide +kernel
private theorem pass124 : testBox 124 := by decide +kernel
private theorem pass125 : testBox 125 := by decide +kernel
private theorem pass126 : testBox 126 := by decide +kernel
private theorem pass127 : testBox 127 := by decide +kernel
private theorem pass128 : testBox 128 := by decide +kernel
private theorem pass129 : testBox 129 := by decide +kernel
private theorem pass130 : testBox 130 := by decide +kernel
private theorem pass131 : testBox 131 := by decide +kernel
private theorem pass132 : testBox 132 := by decide +kernel
private theorem pass133 : testBox 133 := by decide +kernel
private theorem pass134 : testBox 134 := by decide +kernel
private theorem pass135 : testBox 135 := by decide +kernel
private theorem pass136 : testBox 136 := by decide +kernel
private theorem pass137 : testBox 137 := by decide +kernel
private theorem pass138 : testBox 138 := by decide +kernel
private theorem pass139 : testBox 139 := by decide +kernel
private theorem pass140 : testBox 140 := by decide +kernel
private theorem pass141 : testBox 141 := by decide +kernel
private theorem pass142 : testBox 142 := by decide +kernel
private theorem pass143 : testBox 143 := by decide +kernel
private theorem pass144 : testBox 144 := by decide +kernel
private theorem pass145 : testBox 145 := by decide +kernel
private theorem pass146 : testBox 146 := by decide +kernel
private theorem pass147 : testBox 147 := by decide +kernel
private theorem pass148 : testBox 148 := by decide +kernel
private theorem pass149 : testBox 149 := by decide +kernel
private theorem pass150 : testBox 150 := by decide +kernel
private theorem pass151 : testBox 151 := by decide +kernel
private theorem pass152 : testBox 152 := by decide +kernel
private theorem pass153 : testBox 153 := by decide +kernel
private theorem pass154 : testBox 154 := by decide +kernel
private theorem pass155 : testBox 155 := by decide +kernel
private theorem pass156 : testBox 156 := by decide +kernel
private theorem pass157 : testBox 157 := by decide +kernel
private theorem pass158 : testBox 158 := by decide +kernel
private theorem pass159 : testBox 159 := by decide +kernel
private theorem pass160 : testBox 160 := by decide +kernel
private theorem pass161 : testBox 161 := by decide +kernel
private theorem pass162 : testBox 162 := by decide +kernel
private theorem pass163 : testBox 163 := by decide +kernel
private theorem pass164 : testBox 164 := by decide +kernel
private theorem pass165 : testBox 165 := by decide +kernel
private theorem pass166 : testBox 166 := by decide +kernel
private theorem pass167 : testBox 167 := by decide +kernel
private theorem pass168 : testBox 168 := by decide +kernel
private theorem pass169 : testBox 169 := by decide +kernel
private theorem pass170 : testBox 170 := by decide +kernel
private theorem pass171 : testBox 171 := by decide +kernel
private theorem pass172 : testBox 172 := by decide +kernel
private theorem pass173 : testBox 173 := by decide +kernel
private theorem pass174 : testBox 174 := by decide +kernel
private theorem pass175 : testBox 175 := by decide +kernel
private theorem pass176 : testBox 176 := by decide +kernel
private theorem pass177 : testBox 177 := by decide +kernel
private theorem pass178 : testBox 178 := by decide +kernel
private theorem pass179 : testBox 179 := by decide +kernel
private theorem pass180 : testBox 180 := by decide +kernel
private theorem pass181 : testBox 181 := by decide +kernel
private theorem pass182 : testBox 182 := by decide +kernel
private theorem pass183 : testBox 183 := by decide +kernel
private theorem pass184 : testBox 184 := by decide +kernel
private theorem pass185 : testBox 185 := by decide +kernel
private theorem pass186 : testBox 186 := by decide +kernel
private theorem pass187 : testBox 187 := by decide +kernel
private theorem pass188 : testBox 188 := by decide +kernel
private theorem pass189 : testBox 189 := by decide +kernel
private theorem pass190 : testBox 190 := by decide +kernel
private theorem pass191 : testBox 191 := by decide +kernel

theorem sheet1 (i : ℕ) (lo : 96 ≤ i) (hi : i < 192) : testBox i := by
  interval_cases i
  · exact pass96
  · exact pass97
  · exact pass98
  · exact pass99
  · exact pass100
  · exact pass101
  · exact pass102
  · exact pass103
  · exact pass104
  · exact pass105
  · exact pass106
  · exact pass107
  · exact pass108
  · exact pass109
  · exact pass110
  · exact pass111
  · exact pass112
  · exact pass113
  · exact pass114
  · exact pass115
  · exact pass116
  · exact pass117
  · exact pass118
  · exact pass119
  · exact pass120
  · exact pass121
  · exact pass122
  · exact pass123
  · exact pass124
  · exact pass125
  · exact pass126
  · exact pass127
  · exact pass128
  · exact pass129
  · exact pass130
  · exact pass131
  · exact pass132
  · exact pass133
  · exact pass134
  · exact pass135
  · exact pass136
  · exact pass137
  · exact pass138
  · exact pass139
  · exact pass140
  · exact pass141
  · exact pass142
  · exact pass143
  · exact pass144
  · exact pass145
  · exact pass146
  · exact pass147
  · exact pass148
  · exact pass149
  · exact pass150
  · exact pass151
  · exact pass152
  · exact pass153
  · exact pass154
  · exact pass155
  · exact pass156
  · exact pass157
  · exact pass158
  · exact pass159
  · exact pass160
  · exact pass161
  · exact pass162
  · exact pass163
  · exact pass164
  · exact pass165
  · exact pass166
  · exact pass167
  · exact pass168
  · exact pass169
  · exact pass170
  · exact pass171
  · exact pass172
  · exact pass173
  · exact pass174
  · exact pass175
  · exact pass176
  · exact pass177
  · exact pass178
  · exact pass179
  · exact pass180
  · exact pass181
  · exact pass182
  · exact pass183
  · exact pass184
  · exact pass185
  · exact pass186
  · exact pass187
  · exact pass188
  · exact pass189
  · exact pass190
  · exact pass191

end Erdos1020.Blocks.Mixed
