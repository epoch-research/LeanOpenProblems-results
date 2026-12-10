import Submission.PathCapFamily

/-! # Orientation-free recursive admissibility on actual contiguous subpaths

Every proper test of length at least two must avoid its admissible-heavy
population. This is equivalent to requiring every such restriction to be
admissible and light: windows of windows are windows. The one-pin bound uses
only thresholds of *strictly* smaller lengths, including when one side of
the cut at the pin is a single edge.
-/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j : ℕ} {H : Host n}

lemma Path.window_window (p : Path H j) {a b k m : ℕ} (hab : a+k ≤ j) (hbk : b+m ≤ k) :
    Path.window b m hbk (Path.window a k hab p) = Path.window (a+b) m (by omega) p := by
  apply Path.ext_pt; intro i hi
  simp only [Path.window_pt _ hbk hi,Path.window_pt _ hab (show b+i ≤ k by omega),
    Path.window_pt _ (show a+b+m ≤ j by omega) hi,Nat.add_assoc]

open scoped Classical in
def admissible (H : Host n) (T : ℕ → ℕ) (j : ℕ) : Finset (Path H j) :=
  univ.filter fun p => ∀ k, 2 ≤ k → ∀ _ : k < j, ∀ a, ∀ h : a+k ≤ j,
    Path.window a k h p ∉ heavyPart (admissible H T k) (T k)
termination_by j

lemma mem_admissible {T : ℕ → ℕ} {p : Path H j} : p ∈ admissible H T j ↔
    ∀ k, 2 ≤ k → k < j → ∀ a, ∀ h : a+k ≤ j, Path.window a k h p ∉ heavyPart (admissible H T k) (T k) := by
  classical rw [admissible]; simp only [mem_filter,mem_univ,true_and]

lemma admissible_window {T : ℕ → ℕ} {p : Path H j} (hp : p ∈ admissible H T j) {a k : ℕ} (h : a+k ≤ j) :
    Path.window a k h p ∈ admissible H T k := by
  apply mem_admissible.mpr; intro m hm hm' b hb
  rw [Path.window_window p h hb]; apply mem_admissible.mp hp m hm (by omega)

lemma short_fiber (F : Finset (Path H j)) (hj : j ≤ 1) (v : Fin n × Fin n) : #(fiber F Path.ends v) ≤ 1 := by
  apply card_le_one_iff.mpr; intro p q hp hq
  have e := (mem_fiber.mp hp).2.trans (mem_fiber.mp hq).2.symm
  apply Path.ext_pt; intro i hi; rcases (show i=0 ∨ i=j by omega) with rfl|rfl
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

/-- Every specified proper restriction, with both its ends fixed, is light. -/
lemma window_light {T : ℕ → ℕ} {p : Path H j} (hp : p ∈ admissible H T j) {a k : ℕ} (h : a+k ≤ j) (hk : k < j) :
    #(fiber (admissible H T k) Path.ends (Path.window a k h p).ends) ≤ (if 2 ≤ k then T k else 1) := by
  classical
  split_ifs with hk₂
  · by_contra! large; exact mem_admissible.mp hp k hk₂ hk a h (mem_filter.mpr ⟨admissible_window hp h,large⟩)
  · exact short_fiber _ (by omega) _

def pinBudget (T : ℕ → ℕ) (j : ℕ) := (1 + ∑ k ∈ range j, T k)^2

/-- Cutting at one named internal vertex determines two light windows.
The ordered pair of actual windows determines the original path. -/
theorem admissible_onePin (H : Host n) (T : ℕ → ℕ) (j : ℕ) : OnePin (admissible H T j) (pinBudget T j) := by
  classical
  intro p hp i hi hj x
  let Q := fiber (fiber (admissible H T j) Path.ends p.ends) (·.pt i) x
  change #Q ≤ _
  rcases Q.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  have facts {r : Path H j} (hr : r ∈ Q) : r ∈ admissible H T j ∧ r.ends = p.ends ∧ r.pt i = x := by
    obtain ⟨h₁,h₂⟩ := mem_fiber.mp hr; exact ⟨(mem_fiber.mp h₁).1,(mem_fiber.mp h₁).2,h₂⟩
  let l := Path.window (H := H) 0 i (by omega : 0+i ≤ j)
  let u := Path.window (H := H) i (j-i) (by omega : i+(j-i) ≤ j)
  have eql {r : Path H j} (hr : r ∈ Q) : (l r).ends = (l q).ends := by
    apply Prod.ext
    · simpa only [l,Path.ends,Path.window_pt _ _ (Nat.zero_le _),Nat.zero_add] using
        (congrArg Prod.fst ((facts hr).2.1.trans (facts hq).2.1.symm) : r.pt 0 = q.pt 0)
    · simpa only [l,Path.ends,Path.window_pt _ _ le_rfl,Nat.zero_add] using (facts hr).2.2.trans (facts hq).2.2.symm
  have equ {r : Path H j} (hr : r ∈ Q) : (u r).ends = (u q).ends := by
    apply Prod.ext
    · simpa only [u,Path.ends,Path.window_pt _ _ (Nat.zero_le _),Nat.add_zero] using (facts hr).2.2.trans (facts hq).2.2.symm
    · simpa only [u,Path.ends,Path.window_pt _ _ le_rfl,show i+(j-i)=j by omega] using
        (congrArg Prod.snd ((facts hr).2.1.trans (facts hq).2.1.symm) : r.pt j = q.pt j)
  let N := 1 + ∑ k ∈ range j, T k
  have bound (k : ℕ) (hk : k < j) : (if 2 ≤ k then T k else 1) ≤ N := by
    split_ifs
    · exact (single_le_sum_of_canonicallyOrdered (f := T) (mem_range.mpr hk)).trans (Nat.le_add_left ..)
    · exact Nat.le_add_right ..
  have small {a k : ℕ} (h : a+k ≤ j) (hk : k < j) (fixed : ∀ r ∈ Q, (Path.window a k h r).ends = (Path.window a k h q).ends) :
      #(Q.image (Path.window a k h)) ≤ N := by
    apply le_trans _ ((window_light (facts hq).1 h hk).trans (bound k hk)); apply card_le_card
    rintro _ hv; obtain ⟨r,hr,rfl⟩ := mem_image.mp hv; exact mem_fiber.mpr ⟨admissible_window (facts hr).1 h,fixed r hr⟩
  have size := card_le_card_of_injOn (fun r => (l r,u r)) (s := Q) (t := Q.image l ×ˢ Q.image u)
    (fun _ hr => mem_product.mpr ⟨mem_image_of_mem _ hr,mem_image_of_mem _ hr⟩) (by
      intro r _ s _ he; have e₁ := (Path.window_eq_iff (by omega : 0+i ≤ j)).mp (congrArg Prod.fst he : l r = l s)
      have e₂ := (Path.window_eq_iff (by omega : i+(j-i) ≤ j)).mp (congrArg Prod.snd he : u r = u s)
      apply Path.ext_pt; intro k hk
      by_cases h : k ≤ i
      · exact e₁ k (by omega) (by omega)
      · exact e₂ k (by omega) (by omega))
  rw [card_product] at size
  simpa only [pinBudget,N,pow_two] using size.trans (Nat.mul_le_mul
    (small (by omega : 0+i ≤ j) hj (fun _ hr => eql hr)) (small (by omega : i+(j-i) ≤ j) (by omega) (fun _ hr => equ hr)))

end
end E571.PathCap
