import Submission.TagFineDefs

/-! A coarse colouring for a small catalogue of tagged progressions.
Each occurrence of a tag is numbered by the number of its earlier occurrences.
Occurrences with the same number never have the same tag. -/

namespace Erdos138.ShortCoarse
open Finset Erdos138.TagFine

universe u v
variable {T : Type u} {E : Type v}

noncomputable def shortSlots (k s : ℕ) (w : ℕ → T) : Finset ℕ := by
  classical exact (range k).filter fun i => (fiber k w (w i)).card ≤ s

private noncomputable def idx (w : ℕ → T) (i : ℕ) : ℕ := (fiber i w (w i)).card

private lemma strict_of_eq {w : ℕ → T} {i j : ℕ} (h : i < j) (he : w i = w j) :
    idx w i < idx w j := by
  classical
  unfold idx fiber
  rw [he]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset_filter _ (range_mono h.le),?_⟩
  intro h'
  have hp : i ∈ (range j).filter (fun x => w x = w j) := mem_filter.mpr ⟨mem_range.mpr h,he⟩
  rw [← h'] at hp
  exact Nat.lt_irrefl i (mem_range.mp (mem_filter.mp hp).1)

private lemma idx_lt_of_short {k s i : ℕ} {w : ℕ → T} (hi : i ∈ shortSlots k s w) :
    idx w i < s := by
  classical
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  apply lt_of_lt_of_le _ h₂
  unfold idx fiber
  apply card_lt_card
  have hik : i < k := mem_range.mp h₁
  apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset_filter _ (range_mono hik.le),?_⟩
  intro h'
  have hp : i ∈ (range k).filter (fun x => w x = w i) := mem_filter.mpr ⟨h₁,rfl⟩
  rw [← h'] at hp
  exact Nat.lt_irrefl i (mem_range.mp (mem_filter.mp hp).1)

private noncomputable def bucket (k s : ℕ) (w : ℕ → T) (j : ℕ) : Finset ℕ :=
  (shortSlots k s w).filter fun i => idx w i = j

private lemma bucket_two (k s : ℕ) (w : ℕ → T) (j : ℕ) (x : T) :
    open scoped Classical in #((bucket k s w j).filter fun i => w i = x) ≤ 2 := by
  classical
  apply le_trans (b := 1) _ (by decide)
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,hax⟩ := mem_filter.mp ha
  obtain ⟨hb,hbx⟩ := mem_filter.mp hb
  have hid : idx w a = idx w b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have he := hax.trans hbx.symm
  rcases lt_trichotomy a b with h | h | h
  · exact (ne_of_lt (strict_of_eq h he) hid).elim
  · exact h
  · exact (ne_of_lt (strict_of_eq h he.symm) hid.symm).elim

/-- `JointTable` (with density `1/2`) simultaneously balances the *mass* of short
fibres, apart from at most `s*r` short positions. The inputs may be chosen from
any catalogue `W`, with no injectivity assumption on its word map. -/
theorem exists_bits (hJ : JointTable.{u,v,0}) (k s r : ℕ) (W : Finset E) (word : E → ℕ → T)
    (hcost : (W.card : ℝ) * s * 2 * Real.exp (-(r:ℝ)/16) < 1) :
    ∃ b : T → Bool, ∀ e ∈ W, ∀ z : Bool,
      (shortSlots k s (word e)).card ≤ s*r + 16 * bitcount k (fun i => b (word e i)) z := by
  classical
  let I := E × ℕ × Bool
  let τ (h : I) : Test T := ⟨bucket k s (word h.1) h.2.1, word h.1, fun _ => h.2.2⟩
  let W' : Finset I := (W ×ˢ (range s ×ˢ univ)).filter (fun h => r ≤ (τ h).s.card)
  have hcnt : (W'.card : ℝ) ≤ (W.card : ℝ)*s*2 := by
    exact_mod_cast (calc W'.card ≤ _ := card_filter_le ..
                         _ = W.card*s*2 := by dsimp only [I]; simp only [card_product, card_range, card_univ, Fintype.card_bool, Nat.mul_assoc])
  have hecost : (∑ h ∈ W', Real.exp (-((τ h).s.card : ℝ)/(8*(2:ℝ)))) < 1 := by
    refine lt_of_le_of_lt ?_ hcost
    calc
      _ ≤ ∑ _h ∈ W', Real.exp (-(r:ℝ)/16) := sum_le_sum fun i hi => by
        have he : r ≤ (τ i).s.card := (mem_filter.mp hi).2
        have hrer : (r:ℝ) ≤ (τ i).s.card := by exact_mod_cast he
        exact Real.exp_le_exp.mpr (by linarith)
      _ = W'.card * Real.exp (-(r:ℝ)/16) := by simp
      _ ≤ _ := by gcongr
  let dummy : Empty → Test T := fun h => nomatch h
  obtain ⟨b,hb,-⟩ := hJ 2 (by decide) τ dummy W' ∅ 0
    (fun i _ => bucket_two k s (word i.1) i.2.1) (by simp) (by simpa using hecost)
  refine ⟨b,?_⟩
  intro e he z
  let S := shortSlots k s (word e)
  let f := idx (word e)
  let P i := b (word e i) = z
  have ha (j : ℕ) (hj : j < s) : ((S.filter fun i => f i = j).card) ≤
      r + 16 * ((S.filter P).filter (fun i => f i = j)).card := by
    by_cases hc : r ≤ (bucket k s (word e) j).card
    · have hw : (e,j,z) ∈ W' := mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_product.mpr ⟨mem_range.mpr hj,mem_univ _⟩⟩,hc⟩
      have hh := hb (e,j,z) hw
      have eq : (τ (e,j,z)).matches b = ((S.filter P).filter (fun i => f i = j)).card := by
        unfold Test.matches
        congr 1; ext i; simp [τ,bucket,P,S,f,and_comm,and_assoc]
      rw [eq] at hh
      change ((S.filter fun i => f i = j).card : ℝ) / (8*2) ≤ _ at hh
      have H : ((S.filter fun i => f i = j).card) ≤ 16 * ((S.filter P).filter fun i => f i = j).card := by
        exact_mod_cast (show ((S.filter fun i => f i = j).card : ℝ) ≤
          16*((S.filter P).filter fun i => f i = j).card from by linarith)
      omega
    · change ¬ r ≤ ((S.filter fun i => f i = j).card) at hc
      omega
  have hs : ∑ j ∈ range s, #({i ∈ S | f i = j}) = S.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1; ext t
    simp only [mem_filter,mem_range,and_iff_left_iff_imp]
    exact fun ht => idx_lt_of_short ht
  have hm : ∑ j ∈ range s, #({i ∈ S.filter P | f i = j}) ≤ bitcount k (fun i => b (word e i)) z := by
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro i hi
    have hip := mem_filter.mp (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨(mem_filter.mp hip.1).1,hip.2⟩
  calc
    _ = ∑ j ∈ range s, #({i ∈ S | f i = j}) := hs.symm
    _ ≤ ∑ j ∈ range s, (r + 16 * #({i ∈ S.filter P | f i = j})) :=
      sum_le_sum fun j hj => ha j (mem_range.mp hj)
    _ = s*r + 16 * ∑ j ∈ range s, #({i ∈ S.filter P | f i = j}) := by
      simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by omega

/-- In particular the coarse words are balanced by at least a factor of `1/128`
whenever at least a quarter of the positions lie on short fibres. -/
theorem exists_bits_balanced (hJ : JointTable.{u,v,0}) (k s r : ℕ) (W : Finset E)
    (word : E → ℕ → T) (hsize : 8*(s*r) ≤ k)
    (hcost : (W.card : ℝ) * s * 2 * Real.exp (-(r:ℝ)/16) < 1) :
    ∃ b : T → Bool, ∀ e ∈ W,
      k ≤ 4 * (shortSlots k s (word e)).card → ∀ z : Bool,
      k ≤ 128 * bitcount k (fun i => b (word e i)) z := by
  obtain ⟨b,hb⟩ := exists_bits hJ k s r W word hcost
  exact ⟨b, fun e he h z => by have := hb e he z; omega⟩

end Erdos138.ShortCoarse
