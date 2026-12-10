import Submission.BipExtract
import Submission.BipOrbit

/-! # Packing the edges of a bipartite transition system -/

namespace EG184

open scoped Classical
open SimpleGraph

/-- Count the indices satisfying `d` on the orbit `S` and on its complementary subtype. -/
private theorem card_filter_partition {I : Type*} [Fintype I] (S : Finset I)
    (d : I → Prop) [DecidablePred d] :
    (S.filter d).card + (Finset.univ.filter (fun j : {i : I // i ∉ S} => d j.1)).card =
      (Finset.univ.filter d).card := by
  let D := Finset.univ.filter d
  have hs : D.filter (· ∈ S) = S.filter d := by ext i; simp [D, and_comm]
  have hj : D.subtype (· ∉ S) = Finset.univ.filter (fun j : {i : I // i ∉ S} => d j.1) := by
    ext j; simp [D]
  have h := Finset.card_filter_add_card_filter_not (s := D) (· ∈ S)
  rwa [hs, ← Finset.card_subtype (· ∉ S) D, hj] at h

/-- Pack all transition edges, using at most one piece per descent of the original permutation. -/
theorem transition_pack {I V : Type*} [Fintype I] [LinearOrder V]
    (G : SimpleGraph V) (a b : I → V) (ha : ∀ i, G.Adj (a i) (b i))
    (hi : Function.Injective (fun i => s(a i, b i)))
    (col : V → Bool) (hc : ∀ i, col (a i) ≠ col (b i))
    (p : Equiv.Perm I) (ht : ∀ i, a (p i) = b i) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = Finset.univ.image (fun i => s(a i, b i)) ∧
      L.length ≤ (Finset.univ.filter (fun i => b (p i) < a i)).card := by
  induction hcard : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with hempty | hnonempty
    · exact ⟨[], by simp⟩
    obtain ⟨S, q, hn, hcy, hin, hq, hcost⟩ := extract_transition a b p ht
    obtain ⟨⟨P, hP⟩, htwo⟩ := transition_piece G a b ha hi col hc q hq S hn hcy hin
    let J := {i : I // i ∉ S}
    let r : Equiv.Perm J := q.subtypePerm (fun _ => not_congr hcy.apply_mem_iff)
    have hlt : Fintype.card J < n := by
      rw [← hcard]
      obtain ⟨i, hiS⟩ := hn
      exact Fintype.card_subtype_lt (p := fun j => j ∉ S) (x := i) (fun h => h hiS)
    obtain ⟨L, hL, hcov, hlen⟩ := ih (Fintype.card J) hlt (I := J)
      (fun j => a j.1) (fun j => b j.1) (fun j => ha j.1)
      (fun _ _ he => Subtype.ext (hi he)) (fun j => hc j.1) r (fun j => hq j.1) rfl
    refine ⟨P :: L, isPack_cons.mpr ⟨?_, hL⟩, ?_, ?_⟩
    · rw [hP, hcov, Finset.disjoint_left]
      intro e heS heJ
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp heS
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp heJ
      exact j.property ((hi he).symm ▸ hiS)
    · rw [covered_cons, hP, hcov]
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, _, he⟩ | ⟨j, he⟩)
        · exact ⟨i, he⟩
        · exact ⟨j.1, he⟩
      · rintro ⟨i, he⟩
        by_cases hiS : i ∈ S
        · exact Or.inl ⟨i, hiS, he⟩
        · exact Or.inr ⟨⟨i, hiS⟩, he⟩
    · -- Extraction adds at most one descent, but the removed orbit consumes at least two.
      have hsplit := card_filter_partition S (fun i => b (q i) < a i)
      change L.length ≤ (Finset.univ.filter
        (fun j : {i : I // i ∉ S} => b (q j) < a j)).card at hlen
      rw [List.length_cons]
      omega

end EG184
