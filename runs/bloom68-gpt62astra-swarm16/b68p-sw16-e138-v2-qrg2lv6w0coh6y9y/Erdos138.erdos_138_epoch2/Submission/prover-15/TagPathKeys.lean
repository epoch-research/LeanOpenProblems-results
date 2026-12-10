import Submission.TagQuad
import Submission.TagFineDefs

/-! Multiplicity of the actual measurement keys on any certified quadratic path. -/
namespace Erdos138.TagFine
open Finset

variable {T : Type*} [DecidableEq T] {k X : ℕ} {w : ℕ → T} {qval : ℕ → ℤ}

private theorem QuadPath.project_bound (F : QuadPath k w qval X) (s : Finset ℕ)
    (hs : s ⊆ range k) (encode : T → ℤ → ℤ) (x : T × ℤ)
    (h : ∀ (n : ℕ) (_ : n ≤ k) (d e : ℤ),
       ((range n).filter fun j => encode x.1 (Tag.quadWord (F.A:ℤ) d e j) = x.2).card ≤ 2) :
    (s.filter fun i => (w i, encode (w i) (qval i)) = x).card ≤ 2 := by
  classical
  obtain ⟨a,g,d,e,_,_,_,hsf,hq⟩ := F.enum x.1
  let n := (fiber k w x.1).card
  have hn : n ≤ k := by
    have hsub : fiber k w x.1 ⊆ range k := by
      intro i hi; simp only [fiber,mem_filter] at hi; exact hi.1
    exact (card_le_card hsub).trans_eq (card_range _)
  let qgood := (range n).filter fun j => encode x.1 (Tag.quadWord (F.A:ℤ) d e j) = x.2
  calc
    _ ≤ (qgood.image fun j => a+g*j).card := card_le_card (by
      intro i hi
      obtain ⟨his,hkey⟩ := mem_filter.mp hi
      have hfst : w i = x.1 := congrArg Prod.fst hkey
      have hh : encode x.1 (qval i) = x.2 := by simpa only [← hfst] using congrArg Prod.snd hkey
      have hmem : i ∈ fiber k w x.1 := by simp [fiber,hfst,mem_range.mp (hs his)]
      rw [hsf] at hmem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,rfl⟩
      rw [hq j (mem_range.mp hj)] at hh; exact hh)
    _ ≤ qgood.card := card_image_le
    _ ≤ 2 := h _ hn d e

/-- No `(tag, integer norm)` key has more than two occurrences on an interval path. -/
theorem QuadPath.key_two (F : QuadPath k w qval X) (x : T × ℤ) :
    ((range k).filter fun i => (w i, qval i) = x).card ≤ 2 :=
  F.project_bound (range k) (fun _ => id) (fun _ z => z) x
    (fun n _ d e => Tag.intQuad_fiber_le_two n (by exact_mod_cast F.Apos.ne') d e x.2)

/-- On the nonexceptional slots of any path, even reducing norms mod the prime depending on
that slot's own tag preserves the multiplicity bound two. -/
theorem QuadPath.modKey_two (F : QuadPath k w qval X) (p : T → ℕ)
    (hp : ∀ t, (p t).Prime) (hk : ∀ t, k ≤ p t) (s : Finset ℕ) (hs : s ⊆ range k)
    (hnondvd : ∀ i ∈ s, ¬p (w i) ∣ F.A) (x : T × ℤ) :
    (s.filter fun i => (w i, qval i % (p (w i):ℤ)) = x).card ≤ 2 := by
  classical
  by_cases ha : p x.1 ∣ F.A
  · suffices he : (s.filter fun i => (w i, qval i % (p (w i):ℤ)) = x) = ∅ by simp [he]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hm,hkey⟩ := mem_filter.mp hi
    apply hnondvd i hm
    have hv : w i = x.1 := congrArg Prod.fst hkey
    rwa [hv]
  · refine F.project_bound s hs (fun t z => z % (p t : ℤ)) x ?_
    intro n hn d e
    let _ : Fact (p x.1).Prime := ⟨hp _⟩
    apply Tag.intQuad_emod_fiber_le_two (hn.trans (hk _)) _ d e x.2
    intro he; exact ha (by exact_mod_cast Int.dvd_of_emod_eq_zero he)

end Erdos138.TagFine
