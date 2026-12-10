import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 576 through 671. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass576 : testBox 576 := by decide +kernel
private theorem pass577 : testBox 577 := by decide +kernel
private theorem pass578 : testBox 578 := by decide +kernel
private theorem pass579 : testBox 579 := by decide +kernel
private theorem pass580 : testBox 580 := by decide +kernel
private theorem pass581 : testBox 581 := by decide +kernel
private theorem pass582 : testBox 582 := by decide +kernel
private theorem pass583 : testBox 583 := by decide +kernel
private theorem pass584 : testBox 584 := by decide +kernel
private theorem pass585 : testBox 585 := by decide +kernel
private theorem pass586 : testBox 586 := by decide +kernel
private theorem pass587 : testBox 587 := by decide +kernel
private theorem pass588 : testBox 588 := by decide +kernel
private theorem pass589 : testBox 589 := by decide +kernel
private theorem pass590 : testBox 590 := by decide +kernel
private theorem pass591 : testBox 591 := by decide +kernel
private theorem pass592 : testBox 592 := by decide +kernel
private theorem pass593 : testBox 593 := by decide +kernel
private theorem pass594 : testBox 594 := by decide +kernel
private theorem pass595 : testBox 595 := by decide +kernel
private theorem pass596 : testBox 596 := by decide +kernel
private theorem pass597 : testBox 597 := by decide +kernel
private theorem pass598 : testBox 598 := by decide +kernel
private theorem pass599 : testBox 599 := by decide +kernel
private theorem pass600 : testBox 600 := by decide +kernel
private theorem pass601 : testBox 601 := by decide +kernel
private theorem pass602 : testBox 602 := by decide +kernel
private theorem pass603 : testBox 603 := by decide +kernel
private theorem pass604 : testBox 604 := by decide +kernel
private theorem pass605 : testBox 605 := by decide +kernel
private theorem pass606 : testBox 606 := by decide +kernel
private theorem pass607 : testBox 607 := by decide +kernel
private theorem pass608 : testBox 608 := by decide +kernel
private theorem pass609 : testBox 609 := by decide +kernel
private theorem pass610 : testBox 610 := by decide +kernel
private theorem pass611 : testBox 611 := by decide +kernel
private theorem pass612 : testBox 612 := by decide +kernel
private theorem pass613 : testBox 613 := by decide +kernel
private theorem pass614 : testBox 614 := by decide +kernel
private theorem pass615 : testBox 615 := by decide +kernel
private theorem pass616 : testBox 616 := by decide +kernel
private theorem pass617 : testBox 617 := by decide +kernel
private theorem pass618 : testBox 618 := by decide +kernel
private theorem pass619 : testBox 619 := by decide +kernel
private theorem pass620 : testBox 620 := by decide +kernel
private theorem pass621 : testBox 621 := by decide +kernel
private theorem pass622 : testBox 622 := by decide +kernel
private theorem pass623 : testBox 623 := by decide +kernel
private theorem pass624 : testBox 624 := by decide +kernel
private theorem pass625 : testBox 625 := by decide +kernel
private theorem pass626 : testBox 626 := by decide +kernel
private theorem pass627 : testBox 627 := by decide +kernel
private theorem pass628 : testBox 628 := by decide +kernel
private theorem pass629 : testBox 629 := by decide +kernel
private theorem pass630 : testBox 630 := by decide +kernel
private theorem pass631 : testBox 631 := by decide +kernel
private theorem pass632 : testBox 632 := by decide +kernel
private theorem pass633 : testBox 633 := by decide +kernel
private theorem pass634 : testBox 634 := by decide +kernel
private theorem pass635 : testBox 635 := by decide +kernel
private theorem pass636 : testBox 636 := by decide +kernel
private theorem pass637 : testBox 637 := by decide +kernel
private theorem pass638 : testBox 638 := by decide +kernel
private theorem pass639 : testBox 639 := by decide +kernel
private theorem pass640 : testBox 640 := by decide +kernel
private theorem pass641 : testBox 641 := by decide +kernel
private theorem pass642 : testBox 642 := by decide +kernel
private theorem pass643 : testBox 643 := by decide +kernel
private theorem pass644 : testBox 644 := by decide +kernel
private theorem pass645 : testBox 645 := by decide +kernel
private theorem pass646 : testBox 646 := by decide +kernel
private theorem pass647 : testBox 647 := by decide +kernel
private theorem pass648 : testBox 648 := by decide +kernel
private theorem pass649 : testBox 649 := by decide +kernel
private theorem pass650 : testBox 650 := by decide +kernel
private theorem pass651 : testBox 651 := by decide +kernel
private theorem pass652 : testBox 652 := by decide +kernel
private theorem pass653 : testBox 653 := by decide +kernel
private theorem pass654 : testBox 654 := by decide +kernel
private theorem pass655 : testBox 655 := by decide +kernel
private theorem pass656 : testBox 656 := by decide +kernel
private theorem pass657 : testBox 657 := by decide +kernel
private theorem pass658 : testBox 658 := by decide +kernel
private theorem pass659 : testBox 659 := by decide +kernel
private theorem pass660 : testBox 660 := by decide +kernel
private theorem pass661 : testBox 661 := by decide +kernel
private theorem pass662 : testBox 662 := by decide +kernel
private theorem pass663 : testBox 663 := by decide +kernel
private theorem pass664 : testBox 664 := by decide +kernel
private theorem pass665 : testBox 665 := by decide +kernel
private theorem pass666 : testBox 666 := by decide +kernel
private theorem pass667 : testBox 667 := by decide +kernel
private theorem pass668 : testBox 668 := by decide +kernel
private theorem pass669 : testBox 669 := by decide +kernel
private theorem pass670 : testBox 670 := by decide +kernel
private theorem pass671 : testBox 671 := by decide +kernel

theorem sheet6 (i : ℕ) (lo : 576 ≤ i) (hi : i < 672) : testBox i := by
  interval_cases i
  · exact pass576
  · exact pass577
  · exact pass578
  · exact pass579
  · exact pass580
  · exact pass581
  · exact pass582
  · exact pass583
  · exact pass584
  · exact pass585
  · exact pass586
  · exact pass587
  · exact pass588
  · exact pass589
  · exact pass590
  · exact pass591
  · exact pass592
  · exact pass593
  · exact pass594
  · exact pass595
  · exact pass596
  · exact pass597
  · exact pass598
  · exact pass599
  · exact pass600
  · exact pass601
  · exact pass602
  · exact pass603
  · exact pass604
  · exact pass605
  · exact pass606
  · exact pass607
  · exact pass608
  · exact pass609
  · exact pass610
  · exact pass611
  · exact pass612
  · exact pass613
  · exact pass614
  · exact pass615
  · exact pass616
  · exact pass617
  · exact pass618
  · exact pass619
  · exact pass620
  · exact pass621
  · exact pass622
  · exact pass623
  · exact pass624
  · exact pass625
  · exact pass626
  · exact pass627
  · exact pass628
  · exact pass629
  · exact pass630
  · exact pass631
  · exact pass632
  · exact pass633
  · exact pass634
  · exact pass635
  · exact pass636
  · exact pass637
  · exact pass638
  · exact pass639
  · exact pass640
  · exact pass641
  · exact pass642
  · exact pass643
  · exact pass644
  · exact pass645
  · exact pass646
  · exact pass647
  · exact pass648
  · exact pass649
  · exact pass650
  · exact pass651
  · exact pass652
  · exact pass653
  · exact pass654
  · exact pass655
  · exact pass656
  · exact pass657
  · exact pass658
  · exact pass659
  · exact pass660
  · exact pass661
  · exact pass662
  · exact pass663
  · exact pass664
  · exact pass665
  · exact pass666
  · exact pass667
  · exact pass668
  · exact pass669
  · exact pass670
  · exact pass671

end Erdos1020.Blocks.Mixed
