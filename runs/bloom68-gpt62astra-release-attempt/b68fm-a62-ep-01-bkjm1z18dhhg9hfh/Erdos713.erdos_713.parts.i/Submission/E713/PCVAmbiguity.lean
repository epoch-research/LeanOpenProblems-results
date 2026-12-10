import Submission.E713.PCVFibers
import Submission.E713.PCVRadius
import Submission.E713.PCVScale

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The constant-fraction cut loses no asymptotic power. Together with the
edge charge for spoiled triples this rules out repeated completions almost everywhere. -/
noncomputable section
open Filter Topology SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV

lemma ua_not_usable (pb : PairedBound) (cut : CutLemma) (hs : Hosts) (ht : Thin hs) :
    UA (fun i p ↦ ¬Usable (hs.G i) p) := by
  obtain ⟨K,hK,paired⟩ := pb
  have lim := (PBD.power_over_square hs (r := 19/10) (by norm_num)).const_mul ((5:ℝ)^8*K*15)
  apply UA.of_rate_le (by simpa only [mul_zero] using lim)
  filter_upwards [ht,hs.grows.eventually_ge_atTop 1] with i hi hn
  obtain ⟨c,hcut,cap⟩ := cut_entries cut (hs.G i)
  have pos : 0 < Nat.card (Fin (hs.n i)) := by rw [Nat.card_fin]; omega
  have m := paired (hs.G i) (entries (hs.G i) c) pos (by decide) (by decide)
    (Nat.zero_lt_succ _) (hs.free i) cap
  simp only [Nat.card_fin,Nat.cast_ofNat,Nat.cast_succ,Nat.cast_zero,zero_add,Nat.cast_mul] at m
  have sc := scale (D := (Dmax (hs.G i) : ℝ)) (by exact_mod_cast hn : (1 : ℝ) ≤ hs.n i) hi
  have cm : (num (Usable (hs.G i)) : ℝ) ≤ (5:ℝ)^8*Nat.card (Kept (hs.G i) c) := by exact_mod_cast hcut
  have bound := cm.trans (mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left sc hK.le)) (by positivity))
  simp only [not_not,square_rate]
  exact (div_le_div_of_nonneg_right bound (sq_nonneg _)).trans_eq (by ring)

theorem ua_unambiguous (pb : PairedBound) (cut : CutLemma) (hs : Hosts) (ht : Thin hs) :
    UA (fun i p ↦ ¬Amb (hs.G i) p) := by
  have hu := ua_not_usable pb cut hs ht
  have he := ua_nonadj hs ht
  simp only [UA,not_not] at hu he
  apply UA.of_rate_le (by simpa only [mul_zero,add_zero] using hu.add (he.const_mul 18))
  apply Filter.Eventually.of_forall; intro i
  simp only [not_not,square_rate]
  have h : (num (Amb (hs.G i)) : ℝ) ≤ num (Usable (hs.G i)) +
      18*(num (fun p : Fin (hs.n i) × Fin (hs.n i) ↦ (hs.G i).Adj p.1 p.2) : ℝ) := by
    exact_mod_cast ambiguous_count (hs.G i)
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by rw [add_div,mul_div_assoc])

end Erdos713Partial.Prism.PCV
