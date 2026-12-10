import Submission.FarCounts
import Submission.FarBounds
import Submission.ChartLimit

/-! # Free and conditioned endpoint intensities on a far slab

The opposite endpoint on a far slab is at least the integer half-target.
These inequalities bind the actual activation probabilities to digit saturation
with a common stage-pair cost, before summing over the far slabs. -/

open Finset Real
namespace Erdos66.Roll.FarProfile
open Erdos66.Roll.FarSlices Erdos66.Roll.FarBounds

/-- Exact assumptions at one fixed stage/target. `K` is a single-slot cap while `X`
controls their product only over the union of two active windows. -/
structure Profile (c : Chart) (k n : ℕ) (K X : ℝ) : Prop where
  kpos : 0 < k
  nge : 3 ≤ n
  target : n ∈ c.window k
  cap : 2 ≤ K
  localCap : ∀ l ≤ k, FarLocal.Caps (c.slot l) K
  cost : ∀ i ≤ k, ∀ j ≤ k, FarCounts.cost c K i j ≤ X
  live : ∀ i, FarActivity.EnoughLive c i

variable {c : Chart} {k n i h j : ℕ} {S : Finset ℕ} {K X : ℝ}

lemma recent_le (hj : j∈recent k) : j≤k := by
  rcases (by simpa only [recent,mem_insert,mem_singleton] using hj : j=k-1 ∨ j=k) with rfl|rfl <;> omega

lemma prev_le (hi : i∈range (k-1)) : i≤k := (mem_range.mp hi).le.trans (Nat.sub_le ..)

lemma twice_prior (H : Profile c k n K X) : 2*c.place (k-1) ≤ n := by
  have hs : k-1+1=k := by have := H.kpos; omega
  calc
    _ ≤ c.place (k-1) * (c.slot (k-1)).r := by rw [mul_comm]; gcongr; exact (c.slot _).hr
    _ = c.place (k-1+1) := (c.place_succ _).symm
    _ ≤ n := hs ▸ (mem_Ico.mp H.target).1

lemma loc {a : ℕ} (H : Profile c k n K X) (hs : Domain c k n S) (ha : a∈S) :
    a≤n ∧ n/2≤n-a := by
  have h := (mem_Ico.mp (hs.small ha)).2
  have := twice_prior H
  omega

lemma pow_le_rad (hh : h∈admissible c n i) : 2^h≤FarCounts.rad c i := by
  have hi : h ≤ (c.slot i).r.log2 := (Nat.le_of_lt_succ (mem_range.mp hh)).trans (min_le_right ..)
  exact (Nat.le_log2 (c.slot i).pos.ne').mp hi

lemma log_nonneg (H : Profile c k n K X) : 0 ≤ log n := Real.log_nonneg <|
  Nat.one_le_cast.mpr (by have := H.nge; omega)

lemma valid₁ (hs : Domain c k n S) {a : ℕ} (ha : a∈S) (hi : c.stage a=i) : c.validAt i a :=
  hi ▸ (hs.live₁ _ ha).2
lemma valid₂ (hs : Domain c k n S) {a : ℕ} (ha : a∈S) (hj : c.stage (n-a)=j) : c.validAt j (n-a) :=
  hj ▸ (hs.live₂ _ ha).2

lemma sat_eq {a : ℕ} (hs : c.support a) (hi : c.stage a=i) :
    FarActivity.sat c a = FarCounts.sat c i := by
  rw [FarActivity.sat,FarActivity.satAt,if_pos hs.2,hi]; rfl

/-- Uniform small endpoint weight upper estimate in the piece, for the true activation
probability and the exact power-of-two starting point. -/
lemma small_w (H : Profile c k n K X) (hs : Domain c k n S) {a : ℕ}
    (ha : a∈piece c S n i h j) : w c a ≤ 2*√(log n/(start c i h:ℝ))*FarCounts.sat c i := by
  obtain ⟨ha',his,hh,_⟩ := mem_piece c ha
  have hM : 0 < start c i h := Nat.mul_pos (by positivity) (c.place_pos i)
  have hm := (slab_bounds c (hs.live₁ a ha').1 his hh).1
  simpa only [sat_eq (hs.live₁ a ha') his] using
    (FarActivity.model_small_endpoint (le_trans (by decide) H.nge) le_rfl hM hm (loc H hs ha').1 (H.live _))

lemma large_w (H : Profile c k n K X) (hs : Domain c k n S) {a : ℕ} (ha : a∈S)
    (hj : c.stage (n-a)=j) : w c (n-a) ≤ 4*√(log n/(n:ℝ))*FarCounts.sat c j := by
  simpa only [sat_eq (hs.live₂ a ha) hj] using
    (FarActivity.model_large_endpoint H.nge le_rfl (loc H hs ha).2 (H.live _))

lemma mem_segment {a : ℕ} (ha : a∈FarSlices.segment c S n i j) :
    a∈S ∧ c.stage a=i ∧ c.stage (n-a)=j := by
  simpa only [FarSlices.segment,block,mem_filter,and_assoc] using ha

lemma hbound (hs : Domain c k n S) {a : ℕ} (ha : a∈piece c S n i h j) :
    a < (2*(2^h))*c.place i := by
  obtain ⟨ha',his,hh,_⟩ := mem_piece c ha
  simpa only [start,Nat.mul_assoc] using (slab_bounds c (hs.live₁ a ha').1 his hh).2.1

lemma maxPlace_le (H : Profile c k n K X) (hi : i≤k) (hj : j≤k) :
    c.place (max (c.hi i) (c.hi j)) ≤ n :=
  (c.strictMono_place.monotone (max_le ((c.hhi i).trans hi) ((c.hhi j).trans hj))).trans (mem_Ico.mp H.target).1

end Erdos66.Roll.FarProfile
