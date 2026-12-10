import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 192 through 287. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass192 : testBox 192 := by decide +kernel
private theorem pass193 : testBox 193 := by decide +kernel
private theorem pass194 : testBox 194 := by decide +kernel
private theorem pass195 : testBox 195 := by decide +kernel
private theorem pass196 : testBox 196 := by decide +kernel
private theorem pass197 : testBox 197 := by decide +kernel
private theorem pass198 : testBox 198 := by decide +kernel
private theorem pass199 : testBox 199 := by decide +kernel
private theorem pass200 : testBox 200 := by decide +kernel
private theorem pass201 : testBox 201 := by decide +kernel
private theorem pass202 : testBox 202 := by decide +kernel
private theorem pass203 : testBox 203 := by decide +kernel
private theorem pass204 : testBox 204 := by decide +kernel
private theorem pass205 : testBox 205 := by decide +kernel
private theorem pass206 : testBox 206 := by decide +kernel
private theorem pass207 : testBox 207 := by decide +kernel
private theorem pass208 : testBox 208 := by decide +kernel
private theorem pass209 : testBox 209 := by decide +kernel
private theorem pass210 : testBox 210 := by decide +kernel
private theorem pass211 : testBox 211 := by decide +kernel
private theorem pass212 : testBox 212 := by decide +kernel
private theorem pass213 : testBox 213 := by decide +kernel
private theorem pass214 : testBox 214 := by decide +kernel
private theorem pass215 : testBox 215 := by decide +kernel
private theorem pass216 : testBox 216 := by decide +kernel
private theorem pass217 : testBox 217 := by decide +kernel
private theorem pass218 : testBox 218 := by decide +kernel
private theorem pass219 : testBox 219 := by decide +kernel
private theorem pass220 : testBox 220 := by decide +kernel
private theorem pass221 : testBox 221 := by decide +kernel
private theorem pass222 : testBox 222 := by decide +kernel
private theorem pass223 : testBox 223 := by decide +kernel
private theorem pass224 : testBox 224 := by decide +kernel
private theorem pass225 : testBox 225 := by decide +kernel
private theorem pass226 : testBox 226 := by decide +kernel
private theorem pass227 : testBox 227 := by decide +kernel
private theorem pass228 : testBox 228 := by decide +kernel
private theorem pass229 : testBox 229 := by decide +kernel
private theorem pass230 : testBox 230 := by decide +kernel
private theorem pass231 : testBox 231 := by decide +kernel
private theorem pass232 : testBox 232 := by decide +kernel
private theorem pass233 : testBox 233 := by decide +kernel
private theorem pass234 : testBox 234 := by decide +kernel
private theorem pass235 : testBox 235 := by decide +kernel
private theorem pass236 : testBox 236 := by decide +kernel
private theorem pass237 : testBox 237 := by decide +kernel
private theorem pass238 : testBox 238 := by decide +kernel
private theorem pass239 : testBox 239 := by decide +kernel
private theorem pass240 : testBox 240 := by decide +kernel
private theorem pass241 : testBox 241 := by decide +kernel
private theorem pass242 : testBox 242 := by decide +kernel
private theorem pass243 : testBox 243 := by decide +kernel
private theorem pass244 : testBox 244 := by decide +kernel
private theorem pass245 : testBox 245 := by decide +kernel
private theorem pass246 : testBox 246 := by decide +kernel
private theorem pass247 : testBox 247 := by decide +kernel
private theorem pass248 : testBox 248 := by decide +kernel
private theorem pass249 : testBox 249 := by decide +kernel
private theorem pass250 : testBox 250 := by decide +kernel
private theorem pass251 : testBox 251 := by decide +kernel
private theorem pass252 : testBox 252 := by decide +kernel
private theorem pass253 : testBox 253 := by decide +kernel
private theorem pass254 : testBox 254 := by decide +kernel
private theorem pass255 : testBox 255 := by decide +kernel
private theorem pass256 : testBox 256 := by decide +kernel
private theorem pass257 : testBox 257 := by decide +kernel
private theorem pass258 : testBox 258 := by decide +kernel
private theorem pass259 : testBox 259 := by decide +kernel
private theorem pass260 : testBox 260 := by decide +kernel
private theorem pass261 : testBox 261 := by decide +kernel
private theorem pass262 : testBox 262 := by decide +kernel
private theorem pass263 : testBox 263 := by decide +kernel
private theorem pass264 : testBox 264 := by decide +kernel
private theorem pass265 : testBox 265 := by decide +kernel
private theorem pass266 : testBox 266 := by decide +kernel
private theorem pass267 : testBox 267 := by decide +kernel
private theorem pass268 : testBox 268 := by decide +kernel
private theorem pass269 : testBox 269 := by decide +kernel
private theorem pass270 : testBox 270 := by decide +kernel
private theorem pass271 : testBox 271 := by decide +kernel
private theorem pass272 : testBox 272 := by decide +kernel
private theorem pass273 : testBox 273 := by decide +kernel
private theorem pass274 : testBox 274 := by decide +kernel
private theorem pass275 : testBox 275 := by decide +kernel
private theorem pass276 : testBox 276 := by decide +kernel
private theorem pass277 : testBox 277 := by decide +kernel
private theorem pass278 : testBox 278 := by decide +kernel
private theorem pass279 : testBox 279 := by decide +kernel
private theorem pass280 : testBox 280 := by decide +kernel
private theorem pass281 : testBox 281 := by decide +kernel
private theorem pass282 : testBox 282 := by decide +kernel
private theorem pass283 : testBox 283 := by decide +kernel
private theorem pass284 : testBox 284 := by decide +kernel
private theorem pass285 : testBox 285 := by decide +kernel
private theorem pass286 : testBox 286 := by decide +kernel
private theorem pass287 : testBox 287 := by decide +kernel

theorem sheet2 (i : ℕ) (lo : 192 ≤ i) (hi : i < 288) : testBox i := by
  interval_cases i
  · exact pass192
  · exact pass193
  · exact pass194
  · exact pass195
  · exact pass196
  · exact pass197
  · exact pass198
  · exact pass199
  · exact pass200
  · exact pass201
  · exact pass202
  · exact pass203
  · exact pass204
  · exact pass205
  · exact pass206
  · exact pass207
  · exact pass208
  · exact pass209
  · exact pass210
  · exact pass211
  · exact pass212
  · exact pass213
  · exact pass214
  · exact pass215
  · exact pass216
  · exact pass217
  · exact pass218
  · exact pass219
  · exact pass220
  · exact pass221
  · exact pass222
  · exact pass223
  · exact pass224
  · exact pass225
  · exact pass226
  · exact pass227
  · exact pass228
  · exact pass229
  · exact pass230
  · exact pass231
  · exact pass232
  · exact pass233
  · exact pass234
  · exact pass235
  · exact pass236
  · exact pass237
  · exact pass238
  · exact pass239
  · exact pass240
  · exact pass241
  · exact pass242
  · exact pass243
  · exact pass244
  · exact pass245
  · exact pass246
  · exact pass247
  · exact pass248
  · exact pass249
  · exact pass250
  · exact pass251
  · exact pass252
  · exact pass253
  · exact pass254
  · exact pass255
  · exact pass256
  · exact pass257
  · exact pass258
  · exact pass259
  · exact pass260
  · exact pass261
  · exact pass262
  · exact pass263
  · exact pass264
  · exact pass265
  · exact pass266
  · exact pass267
  · exact pass268
  · exact pass269
  · exact pass270
  · exact pass271
  · exact pass272
  · exact pass273
  · exact pass274
  · exact pass275
  · exact pass276
  · exact pass277
  · exact pass278
  · exact pass279
  · exact pass280
  · exact pass281
  · exact pass282
  · exact pass283
  · exact pass284
  · exact pass285
  · exact pass286
  · exact pass287

end Erdos1020.Blocks.Mixed
