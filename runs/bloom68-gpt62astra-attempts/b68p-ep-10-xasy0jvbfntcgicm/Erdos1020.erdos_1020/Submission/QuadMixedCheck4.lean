import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 384 through 479. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass384 : testBox 384 := by decide +kernel
private theorem pass385 : testBox 385 := by decide +kernel
private theorem pass386 : testBox 386 := by decide +kernel
private theorem pass387 : testBox 387 := by decide +kernel
private theorem pass388 : testBox 388 := by decide +kernel
private theorem pass389 : testBox 389 := by decide +kernel
private theorem pass390 : testBox 390 := by decide +kernel
private theorem pass391 : testBox 391 := by decide +kernel
private theorem pass392 : testBox 392 := by decide +kernel
private theorem pass393 : testBox 393 := by decide +kernel
private theorem pass394 : testBox 394 := by decide +kernel
private theorem pass395 : testBox 395 := by decide +kernel
private theorem pass396 : testBox 396 := by decide +kernel
private theorem pass397 : testBox 397 := by decide +kernel
private theorem pass398 : testBox 398 := by decide +kernel
private theorem pass399 : testBox 399 := by decide +kernel
private theorem pass400 : testBox 400 := by decide +kernel
private theorem pass401 : testBox 401 := by decide +kernel
private theorem pass402 : testBox 402 := by decide +kernel
private theorem pass403 : testBox 403 := by decide +kernel
private theorem pass404 : testBox 404 := by decide +kernel
private theorem pass405 : testBox 405 := by decide +kernel
private theorem pass406 : testBox 406 := by decide +kernel
private theorem pass407 : testBox 407 := by decide +kernel
private theorem pass408 : testBox 408 := by decide +kernel
private theorem pass409 : testBox 409 := by decide +kernel
private theorem pass410 : testBox 410 := by decide +kernel
private theorem pass411 : testBox 411 := by decide +kernel
private theorem pass412 : testBox 412 := by decide +kernel
private theorem pass413 : testBox 413 := by decide +kernel
private theorem pass414 : testBox 414 := by decide +kernel
private theorem pass415 : testBox 415 := by decide +kernel
private theorem pass416 : testBox 416 := by decide +kernel
private theorem pass417 : testBox 417 := by decide +kernel
private theorem pass418 : testBox 418 := by decide +kernel
private theorem pass419 : testBox 419 := by decide +kernel
private theorem pass420 : testBox 420 := by decide +kernel
private theorem pass421 : testBox 421 := by decide +kernel
private theorem pass422 : testBox 422 := by decide +kernel
private theorem pass423 : testBox 423 := by decide +kernel
private theorem pass424 : testBox 424 := by decide +kernel
private theorem pass425 : testBox 425 := by decide +kernel
private theorem pass426 : testBox 426 := by decide +kernel
private theorem pass427 : testBox 427 := by decide +kernel
private theorem pass428 : testBox 428 := by decide +kernel
private theorem pass429 : testBox 429 := by decide +kernel
private theorem pass430 : testBox 430 := by decide +kernel
private theorem pass431 : testBox 431 := by decide +kernel
private theorem pass432 : testBox 432 := by decide +kernel
private theorem pass433 : testBox 433 := by decide +kernel
private theorem pass434 : testBox 434 := by decide +kernel
private theorem pass435 : testBox 435 := by decide +kernel
private theorem pass436 : testBox 436 := by decide +kernel
private theorem pass437 : testBox 437 := by decide +kernel
private theorem pass438 : testBox 438 := by decide +kernel
private theorem pass439 : testBox 439 := by decide +kernel
private theorem pass440 : testBox 440 := by decide +kernel
private theorem pass441 : testBox 441 := by decide +kernel
private theorem pass442 : testBox 442 := by decide +kernel
private theorem pass443 : testBox 443 := by decide +kernel
private theorem pass444 : testBox 444 := by decide +kernel
private theorem pass445 : testBox 445 := by decide +kernel
private theorem pass446 : testBox 446 := by decide +kernel
private theorem pass447 : testBox 447 := by decide +kernel
private theorem pass448 : testBox 448 := by decide +kernel
private theorem pass449 : testBox 449 := by decide +kernel
private theorem pass450 : testBox 450 := by decide +kernel
private theorem pass451 : testBox 451 := by decide +kernel
private theorem pass452 : testBox 452 := by decide +kernel
private theorem pass453 : testBox 453 := by decide +kernel
private theorem pass454 : testBox 454 := by decide +kernel
private theorem pass455 : testBox 455 := by decide +kernel
private theorem pass456 : testBox 456 := by decide +kernel
private theorem pass457 : testBox 457 := by decide +kernel
private theorem pass458 : testBox 458 := by decide +kernel
private theorem pass459 : testBox 459 := by decide +kernel
private theorem pass460 : testBox 460 := by decide +kernel
private theorem pass461 : testBox 461 := by decide +kernel
private theorem pass462 : testBox 462 := by decide +kernel
private theorem pass463 : testBox 463 := by decide +kernel
private theorem pass464 : testBox 464 := by decide +kernel
private theorem pass465 : testBox 465 := by decide +kernel
private theorem pass466 : testBox 466 := by decide +kernel
private theorem pass467 : testBox 467 := by decide +kernel
private theorem pass468 : testBox 468 := by decide +kernel
private theorem pass469 : testBox 469 := by decide +kernel
private theorem pass470 : testBox 470 := by decide +kernel
private theorem pass471 : testBox 471 := by decide +kernel
private theorem pass472 : testBox 472 := by decide +kernel
private theorem pass473 : testBox 473 := by decide +kernel
private theorem pass474 : testBox 474 := by decide +kernel
private theorem pass475 : testBox 475 := by decide +kernel
private theorem pass476 : testBox 476 := by decide +kernel
private theorem pass477 : testBox 477 := by decide +kernel
private theorem pass478 : testBox 478 := by decide +kernel
private theorem pass479 : testBox 479 := by decide +kernel

theorem sheet4 (i : ℕ) (lo : 384 ≤ i) (hi : i < 480) : testBox i := by
  interval_cases i
  · exact pass384
  · exact pass385
  · exact pass386
  · exact pass387
  · exact pass388
  · exact pass389
  · exact pass390
  · exact pass391
  · exact pass392
  · exact pass393
  · exact pass394
  · exact pass395
  · exact pass396
  · exact pass397
  · exact pass398
  · exact pass399
  · exact pass400
  · exact pass401
  · exact pass402
  · exact pass403
  · exact pass404
  · exact pass405
  · exact pass406
  · exact pass407
  · exact pass408
  · exact pass409
  · exact pass410
  · exact pass411
  · exact pass412
  · exact pass413
  · exact pass414
  · exact pass415
  · exact pass416
  · exact pass417
  · exact pass418
  · exact pass419
  · exact pass420
  · exact pass421
  · exact pass422
  · exact pass423
  · exact pass424
  · exact pass425
  · exact pass426
  · exact pass427
  · exact pass428
  · exact pass429
  · exact pass430
  · exact pass431
  · exact pass432
  · exact pass433
  · exact pass434
  · exact pass435
  · exact pass436
  · exact pass437
  · exact pass438
  · exact pass439
  · exact pass440
  · exact pass441
  · exact pass442
  · exact pass443
  · exact pass444
  · exact pass445
  · exact pass446
  · exact pass447
  · exact pass448
  · exact pass449
  · exact pass450
  · exact pass451
  · exact pass452
  · exact pass453
  · exact pass454
  · exact pass455
  · exact pass456
  · exact pass457
  · exact pass458
  · exact pass459
  · exact pass460
  · exact pass461
  · exact pass462
  · exact pass463
  · exact pass464
  · exact pass465
  · exact pass466
  · exact pass467
  · exact pass468
  · exact pass469
  · exact pass470
  · exact pass471
  · exact pass472
  · exact pass473
  · exact pass474
  · exact pass475
  · exact pass476
  · exact pass477
  · exact pass478
  · exact pass479

end Erdos1020.Blocks.Mixed
