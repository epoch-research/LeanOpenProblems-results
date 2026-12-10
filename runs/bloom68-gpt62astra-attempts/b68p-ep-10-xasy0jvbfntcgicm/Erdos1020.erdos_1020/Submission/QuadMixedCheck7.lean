import Submission.QuadMixedPrices

/-! Kernel checks for terminal envelopes 672 through 750. -/

namespace Erdos1020.Blocks.Mixed

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
set_option Elab.async false

private theorem pass672 : testBox 672 := by decide +kernel
private theorem pass673 : testBox 673 := by decide +kernel
private theorem pass674 : testBox 674 := by decide +kernel
private theorem pass675 : testBox 675 := by decide +kernel
private theorem pass676 : testBox 676 := by decide +kernel
private theorem pass677 : testBox 677 := by decide +kernel
private theorem pass678 : testBox 678 := by decide +kernel
private theorem pass679 : testBox 679 := by decide +kernel
private theorem pass680 : testBox 680 := by decide +kernel
private theorem pass681 : testBox 681 := by decide +kernel
private theorem pass682 : testBox 682 := by decide +kernel
private theorem pass683 : testBox 683 := by decide +kernel
private theorem pass684 : testBox 684 := by decide +kernel
private theorem pass685 : testBox 685 := by decide +kernel
private theorem pass686 : testBox 686 := by decide +kernel
private theorem pass687 : testBox 687 := by decide +kernel
private theorem pass688 : testBox 688 := by decide +kernel
private theorem pass689 : testBox 689 := by decide +kernel
private theorem pass690 : testBox 690 := by decide +kernel
private theorem pass691 : testBox 691 := by decide +kernel
private theorem pass692 : testBox 692 := by decide +kernel
private theorem pass693 : testBox 693 := by decide +kernel
private theorem pass694 : testBox 694 := by decide +kernel
private theorem pass695 : testBox 695 := by decide +kernel
private theorem pass696 : testBox 696 := by decide +kernel
private theorem pass697 : testBox 697 := by decide +kernel
private theorem pass698 : testBox 698 := by decide +kernel
private theorem pass699 : testBox 699 := by decide +kernel
private theorem pass700 : testBox 700 := by decide +kernel
private theorem pass701 : testBox 701 := by decide +kernel
private theorem pass702 : testBox 702 := by decide +kernel
private theorem pass703 : testBox 703 := by decide +kernel
private theorem pass704 : testBox 704 := by decide +kernel
private theorem pass705 : testBox 705 := by decide +kernel
private theorem pass706 : testBox 706 := by decide +kernel
private theorem pass707 : testBox 707 := by decide +kernel
private theorem pass708 : testBox 708 := by decide +kernel
private theorem pass709 : testBox 709 := by decide +kernel
private theorem pass710 : testBox 710 := by decide +kernel
private theorem pass711 : testBox 711 := by decide +kernel
private theorem pass712 : testBox 712 := by decide +kernel
private theorem pass713 : testBox 713 := by decide +kernel
private theorem pass714 : testBox 714 := by decide +kernel
private theorem pass715 : testBox 715 := by decide +kernel
private theorem pass716 : testBox 716 := by decide +kernel
private theorem pass717 : testBox 717 := by decide +kernel
private theorem pass718 : testBox 718 := by decide +kernel
private theorem pass719 : testBox 719 := by decide +kernel
private theorem pass720 : testBox 720 := by decide +kernel
private theorem pass721 : testBox 721 := by decide +kernel
private theorem pass722 : testBox 722 := by decide +kernel
private theorem pass723 : testBox 723 := by decide +kernel
private theorem pass724 : testBox 724 := by decide +kernel
private theorem pass725 : testBox 725 := by decide +kernel
private theorem pass726 : testBox 726 := by decide +kernel
private theorem pass727 : testBox 727 := by decide +kernel
private theorem pass728 : testBox 728 := by decide +kernel
private theorem pass729 : testBox 729 := by decide +kernel
private theorem pass730 : testBox 730 := by decide +kernel
private theorem pass731 : testBox 731 := by decide +kernel
private theorem pass732 : testBox 732 := by decide +kernel
private theorem pass733 : testBox 733 := by decide +kernel
private theorem pass734 : testBox 734 := by decide +kernel
private theorem pass735 : testBox 735 := by decide +kernel
private theorem pass736 : testBox 736 := by decide +kernel
private theorem pass737 : testBox 737 := by decide +kernel
private theorem pass738 : testBox 738 := by decide +kernel
private theorem pass739 : testBox 739 := by decide +kernel
private theorem pass740 : testBox 740 := by decide +kernel
private theorem pass741 : testBox 741 := by decide +kernel
private theorem pass742 : testBox 742 := by decide +kernel
private theorem pass743 : testBox 743 := by decide +kernel
private theorem pass744 : testBox 744 := by decide +kernel
private theorem pass745 : testBox 745 := by decide +kernel
private theorem pass746 : testBox 746 := by decide +kernel
private theorem pass747 : testBox 747 := by decide +kernel
private theorem pass748 : testBox 748 := by decide +kernel
private theorem pass749 : testBox 749 := by decide +kernel
private theorem pass750 : testBox 750 := by decide +kernel

theorem sheet7 (i : ℕ) (lo : 672 ≤ i) (hi : i < 751) : testBox i := by
  interval_cases i
  · exact pass672
  · exact pass673
  · exact pass674
  · exact pass675
  · exact pass676
  · exact pass677
  · exact pass678
  · exact pass679
  · exact pass680
  · exact pass681
  · exact pass682
  · exact pass683
  · exact pass684
  · exact pass685
  · exact pass686
  · exact pass687
  · exact pass688
  · exact pass689
  · exact pass690
  · exact pass691
  · exact pass692
  · exact pass693
  · exact pass694
  · exact pass695
  · exact pass696
  · exact pass697
  · exact pass698
  · exact pass699
  · exact pass700
  · exact pass701
  · exact pass702
  · exact pass703
  · exact pass704
  · exact pass705
  · exact pass706
  · exact pass707
  · exact pass708
  · exact pass709
  · exact pass710
  · exact pass711
  · exact pass712
  · exact pass713
  · exact pass714
  · exact pass715
  · exact pass716
  · exact pass717
  · exact pass718
  · exact pass719
  · exact pass720
  · exact pass721
  · exact pass722
  · exact pass723
  · exact pass724
  · exact pass725
  · exact pass726
  · exact pass727
  · exact pass728
  · exact pass729
  · exact pass730
  · exact pass731
  · exact pass732
  · exact pass733
  · exact pass734
  · exact pass735
  · exact pass736
  · exact pass737
  · exact pass738
  · exact pass739
  · exact pass740
  · exact pass741
  · exact pass742
  · exact pass743
  · exact pass744
  · exact pass745
  · exact pass746
  · exact pass747
  · exact pass748
  · exact pass749
  · exact pass750

end Erdos1020.Blocks.Mixed
