import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 288 through 383. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass288 : testBox 288 := by decide +kernel
private theorem pass289 : testBox 289 := by decide +kernel
private theorem pass290 : testBox 290 := by decide +kernel
private theorem pass291 : testBox 291 := by decide +kernel
private theorem pass292 : testBox 292 := by decide +kernel
private theorem pass293 : testBox 293 := by decide +kernel
private theorem pass294 : testBox 294 := by decide +kernel
private theorem pass295 : testBox 295 := by decide +kernel
private theorem pass296 : testBox 296 := by decide +kernel
private theorem pass297 : testBox 297 := by decide +kernel
private theorem pass298 : testBox 298 := by decide +kernel
private theorem pass299 : testBox 299 := by decide +kernel
private theorem pass300 : testBox 300 := by decide +kernel
private theorem pass301 : testBox 301 := by decide +kernel
private theorem pass302 : testBox 302 := by decide +kernel
private theorem pass303 : testBox 303 := by decide +kernel
private theorem pass304 : testBox 304 := by decide +kernel
private theorem pass305 : testBox 305 := by decide +kernel
private theorem pass306 : testBox 306 := by decide +kernel
private theorem pass307 : testBox 307 := by decide +kernel
private theorem pass308 : testBox 308 := by decide +kernel
private theorem pass309 : testBox 309 := by decide +kernel
private theorem pass310 : testBox 310 := by decide +kernel
private theorem pass311 : testBox 311 := by decide +kernel
private theorem pass312 : testBox 312 := by decide +kernel
private theorem pass313 : testBox 313 := by decide +kernel
private theorem pass314 : testBox 314 := by decide +kernel
private theorem pass315 : testBox 315 := by decide +kernel
private theorem pass316 : testBox 316 := by decide +kernel
private theorem pass317 : testBox 317 := by decide +kernel
private theorem pass318 : testBox 318 := by decide +kernel
private theorem pass319 : testBox 319 := by decide +kernel
private theorem pass320 : testBox 320 := by decide +kernel
private theorem pass321 : testBox 321 := by decide +kernel
private theorem pass322 : testBox 322 := by decide +kernel
private theorem pass323 : testBox 323 := by decide +kernel
private theorem pass324 : testBox 324 := by decide +kernel
private theorem pass325 : testBox 325 := by decide +kernel
private theorem pass326 : testBox 326 := by decide +kernel
private theorem pass327 : testBox 327 := by decide +kernel
private theorem pass328 : testBox 328 := by decide +kernel
private theorem pass329 : testBox 329 := by decide +kernel
private theorem pass330 : testBox 330 := by decide +kernel
private theorem pass331 : testBox 331 := by decide +kernel
private theorem pass332 : testBox 332 := by decide +kernel
private theorem pass333 : testBox 333 := by decide +kernel
private theorem pass334 : testBox 334 := by decide +kernel
private theorem pass335 : testBox 335 := by decide +kernel
private theorem pass336 : testBox 336 := by decide +kernel
private theorem pass337 : testBox 337 := by decide +kernel
private theorem pass338 : testBox 338 := by decide +kernel
private theorem pass339 : testBox 339 := by decide +kernel
private theorem pass340 : testBox 340 := by decide +kernel
private theorem pass341 : testBox 341 := by decide +kernel
private theorem pass342 : testBox 342 := by decide +kernel
private theorem pass343 : testBox 343 := by decide +kernel
private theorem pass344 : testBox 344 := by decide +kernel
private theorem pass345 : testBox 345 := by decide +kernel
private theorem pass346 : testBox 346 := by decide +kernel
private theorem pass347 : testBox 347 := by decide +kernel
private theorem pass348 : testBox 348 := by decide +kernel
private theorem pass349 : testBox 349 := by decide +kernel
private theorem pass350 : testBox 350 := by decide +kernel
private theorem pass351 : testBox 351 := by decide +kernel
private theorem pass352 : testBox 352 := by decide +kernel
private theorem pass353 : testBox 353 := by decide +kernel
private theorem pass354 : testBox 354 := by decide +kernel
private theorem pass355 : testBox 355 := by decide +kernel
private theorem pass356 : testBox 356 := by decide +kernel
private theorem pass357 : testBox 357 := by decide +kernel
private theorem pass358 : testBox 358 := by decide +kernel
private theorem pass359 : testBox 359 := by decide +kernel
private theorem pass360 : testBox 360 := by decide +kernel
private theorem pass361 : testBox 361 := by decide +kernel
private theorem pass362 : testBox 362 := by decide +kernel
private theorem pass363 : testBox 363 := by decide +kernel
private theorem pass364 : testBox 364 := by decide +kernel
private theorem pass365 : testBox 365 := by decide +kernel
private theorem pass366 : testBox 366 := by decide +kernel
private theorem pass367 : testBox 367 := by decide +kernel
private theorem pass368 : testBox 368 := by decide +kernel
private theorem pass369 : testBox 369 := by decide +kernel
private theorem pass370 : testBox 370 := by decide +kernel
private theorem pass371 : testBox 371 := by decide +kernel
private theorem pass372 : testBox 372 := by decide +kernel
private theorem pass373 : testBox 373 := by decide +kernel
private theorem pass374 : testBox 374 := by decide +kernel
private theorem pass375 : testBox 375 := by decide +kernel
private theorem pass376 : testBox 376 := by decide +kernel
private theorem pass377 : testBox 377 := by decide +kernel
private theorem pass378 : testBox 378 := by decide +kernel
private theorem pass379 : testBox 379 := by decide +kernel
private theorem pass380 : testBox 380 := by decide +kernel
private theorem pass381 : testBox 381 := by decide +kernel
private theorem pass382 : testBox 382 := by decide +kernel
private theorem pass383 : testBox 383 := by decide +kernel

theorem sheet3 (i : ℕ) (lo : 288 ≤ i) (hi : i < 384) : testBox i := by
  interval_cases i
  · exact pass288
  · exact pass289
  · exact pass290
  · exact pass291
  · exact pass292
  · exact pass293
  · exact pass294
  · exact pass295
  · exact pass296
  · exact pass297
  · exact pass298
  · exact pass299
  · exact pass300
  · exact pass301
  · exact pass302
  · exact pass303
  · exact pass304
  · exact pass305
  · exact pass306
  · exact pass307
  · exact pass308
  · exact pass309
  · exact pass310
  · exact pass311
  · exact pass312
  · exact pass313
  · exact pass314
  · exact pass315
  · exact pass316
  · exact pass317
  · exact pass318
  · exact pass319
  · exact pass320
  · exact pass321
  · exact pass322
  · exact pass323
  · exact pass324
  · exact pass325
  · exact pass326
  · exact pass327
  · exact pass328
  · exact pass329
  · exact pass330
  · exact pass331
  · exact pass332
  · exact pass333
  · exact pass334
  · exact pass335
  · exact pass336
  · exact pass337
  · exact pass338
  · exact pass339
  · exact pass340
  · exact pass341
  · exact pass342
  · exact pass343
  · exact pass344
  · exact pass345
  · exact pass346
  · exact pass347
  · exact pass348
  · exact pass349
  · exact pass350
  · exact pass351
  · exact pass352
  · exact pass353
  · exact pass354
  · exact pass355
  · exact pass356
  · exact pass357
  · exact pass358
  · exact pass359
  · exact pass360
  · exact pass361
  · exact pass362
  · exact pass363
  · exact pass364
  · exact pass365
  · exact pass366
  · exact pass367
  · exact pass368
  · exact pass369
  · exact pass370
  · exact pass371
  · exact pass372
  · exact pass373
  · exact pass374
  · exact pass375
  · exact pass376
  · exact pass377
  · exact pass378
  · exact pass379
  · exact pass380
  · exact pass381
  · exact pass382
  · exact pass383

end Erdos1020.Blocks.Mixed
