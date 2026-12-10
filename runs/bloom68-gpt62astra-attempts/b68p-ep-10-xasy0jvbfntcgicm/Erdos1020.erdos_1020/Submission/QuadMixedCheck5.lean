import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 480 through 575. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass480 : testBox 480 := by decide +kernel
private theorem pass481 : testBox 481 := by decide +kernel
private theorem pass482 : testBox 482 := by decide +kernel
private theorem pass483 : testBox 483 := by decide +kernel
private theorem pass484 : testBox 484 := by decide +kernel
private theorem pass485 : testBox 485 := by decide +kernel
private theorem pass486 : testBox 486 := by decide +kernel
private theorem pass487 : testBox 487 := by decide +kernel
private theorem pass488 : testBox 488 := by decide +kernel
private theorem pass489 : testBox 489 := by decide +kernel
private theorem pass490 : testBox 490 := by decide +kernel
private theorem pass491 : testBox 491 := by decide +kernel
private theorem pass492 : testBox 492 := by decide +kernel
private theorem pass493 : testBox 493 := by decide +kernel
private theorem pass494 : testBox 494 := by decide +kernel
private theorem pass495 : testBox 495 := by decide +kernel
private theorem pass496 : testBox 496 := by decide +kernel
private theorem pass497 : testBox 497 := by decide +kernel
private theorem pass498 : testBox 498 := by decide +kernel
private theorem pass499 : testBox 499 := by decide +kernel
private theorem pass500 : testBox 500 := by decide +kernel
private theorem pass501 : testBox 501 := by decide +kernel
private theorem pass502 : testBox 502 := by decide +kernel
private theorem pass503 : testBox 503 := by decide +kernel
private theorem pass504 : testBox 504 := by decide +kernel
private theorem pass505 : testBox 505 := by decide +kernel
private theorem pass506 : testBox 506 := by decide +kernel
private theorem pass507 : testBox 507 := by decide +kernel
private theorem pass508 : testBox 508 := by decide +kernel
private theorem pass509 : testBox 509 := by decide +kernel
private theorem pass510 : testBox 510 := by decide +kernel
private theorem pass511 : testBox 511 := by decide +kernel
private theorem pass512 : testBox 512 := by decide +kernel
private theorem pass513 : testBox 513 := by decide +kernel
private theorem pass514 : testBox 514 := by decide +kernel
private theorem pass515 : testBox 515 := by decide +kernel
private theorem pass516 : testBox 516 := by decide +kernel
private theorem pass517 : testBox 517 := by decide +kernel
private theorem pass518 : testBox 518 := by decide +kernel
private theorem pass519 : testBox 519 := by decide +kernel
private theorem pass520 : testBox 520 := by decide +kernel
private theorem pass521 : testBox 521 := by decide +kernel
private theorem pass522 : testBox 522 := by decide +kernel
private theorem pass523 : testBox 523 := by decide +kernel
private theorem pass524 : testBox 524 := by decide +kernel
private theorem pass525 : testBox 525 := by decide +kernel
private theorem pass526 : testBox 526 := by decide +kernel
private theorem pass527 : testBox 527 := by decide +kernel
private theorem pass528 : testBox 528 := by decide +kernel
private theorem pass529 : testBox 529 := by decide +kernel
private theorem pass530 : testBox 530 := by decide +kernel
private theorem pass531 : testBox 531 := by decide +kernel
private theorem pass532 : testBox 532 := by decide +kernel
private theorem pass533 : testBox 533 := by decide +kernel
private theorem pass534 : testBox 534 := by decide +kernel
private theorem pass535 : testBox 535 := by decide +kernel
private theorem pass536 : testBox 536 := by decide +kernel
private theorem pass537 : testBox 537 := by decide +kernel
private theorem pass538 : testBox 538 := by decide +kernel
private theorem pass539 : testBox 539 := by decide +kernel
private theorem pass540 : testBox 540 := by decide +kernel
private theorem pass541 : testBox 541 := by decide +kernel
private theorem pass542 : testBox 542 := by decide +kernel
private theorem pass543 : testBox 543 := by decide +kernel
private theorem pass544 : testBox 544 := by decide +kernel
private theorem pass545 : testBox 545 := by decide +kernel
private theorem pass546 : testBox 546 := by decide +kernel
private theorem pass547 : testBox 547 := by decide +kernel
private theorem pass548 : testBox 548 := by decide +kernel
private theorem pass549 : testBox 549 := by decide +kernel
private theorem pass550 : testBox 550 := by decide +kernel
private theorem pass551 : testBox 551 := by decide +kernel
private theorem pass552 : testBox 552 := by decide +kernel
private theorem pass553 : testBox 553 := by decide +kernel
private theorem pass554 : testBox 554 := by decide +kernel
private theorem pass555 : testBox 555 := by decide +kernel
private theorem pass556 : testBox 556 := by decide +kernel
private theorem pass557 : testBox 557 := by decide +kernel
private theorem pass558 : testBox 558 := by decide +kernel
private theorem pass559 : testBox 559 := by decide +kernel
private theorem pass560 : testBox 560 := by decide +kernel
private theorem pass561 : testBox 561 := by decide +kernel
private theorem pass562 : testBox 562 := by decide +kernel
private theorem pass563 : testBox 563 := by decide +kernel
private theorem pass564 : testBox 564 := by decide +kernel
private theorem pass565 : testBox 565 := by decide +kernel
private theorem pass566 : testBox 566 := by decide +kernel
private theorem pass567 : testBox 567 := by decide +kernel
private theorem pass568 : testBox 568 := by decide +kernel
private theorem pass569 : testBox 569 := by decide +kernel
private theorem pass570 : testBox 570 := by decide +kernel
private theorem pass571 : testBox 571 := by decide +kernel
private theorem pass572 : testBox 572 := by decide +kernel
private theorem pass573 : testBox 573 := by decide +kernel
private theorem pass574 : testBox 574 := by decide +kernel
private theorem pass575 : testBox 575 := by decide +kernel

theorem sheet5 (i : ℕ) (lo : 480 ≤ i) (hi : i < 576) : testBox i := by
  interval_cases i
  · exact pass480
  · exact pass481
  · exact pass482
  · exact pass483
  · exact pass484
  · exact pass485
  · exact pass486
  · exact pass487
  · exact pass488
  · exact pass489
  · exact pass490
  · exact pass491
  · exact pass492
  · exact pass493
  · exact pass494
  · exact pass495
  · exact pass496
  · exact pass497
  · exact pass498
  · exact pass499
  · exact pass500
  · exact pass501
  · exact pass502
  · exact pass503
  · exact pass504
  · exact pass505
  · exact pass506
  · exact pass507
  · exact pass508
  · exact pass509
  · exact pass510
  · exact pass511
  · exact pass512
  · exact pass513
  · exact pass514
  · exact pass515
  · exact pass516
  · exact pass517
  · exact pass518
  · exact pass519
  · exact pass520
  · exact pass521
  · exact pass522
  · exact pass523
  · exact pass524
  · exact pass525
  · exact pass526
  · exact pass527
  · exact pass528
  · exact pass529
  · exact pass530
  · exact pass531
  · exact pass532
  · exact pass533
  · exact pass534
  · exact pass535
  · exact pass536
  · exact pass537
  · exact pass538
  · exact pass539
  · exact pass540
  · exact pass541
  · exact pass542
  · exact pass543
  · exact pass544
  · exact pass545
  · exact pass546
  · exact pass547
  · exact pass548
  · exact pass549
  · exact pass550
  · exact pass551
  · exact pass552
  · exact pass553
  · exact pass554
  · exact pass555
  · exact pass556
  · exact pass557
  · exact pass558
  · exact pass559
  · exact pass560
  · exact pass561
  · exact pass562
  · exact pass563
  · exact pass564
  · exact pass565
  · exact pass566
  · exact pass567
  · exact pass568
  · exact pass569
  · exact pass570
  · exact pass571
  · exact pass572
  · exact pass573
  · exact pass574
  · exact pass575

end Erdos1020.Blocks.Mixed
