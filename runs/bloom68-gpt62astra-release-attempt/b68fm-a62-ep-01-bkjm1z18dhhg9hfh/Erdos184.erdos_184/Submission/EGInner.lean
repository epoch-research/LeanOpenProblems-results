import Submission.EGPacking
import Submission.EGInnerPhase
import Submission.EGInnerBounds

/-!
# Packing the graph on the terminals

Book full batches of long paths until a small vertex set blocks all remaining
long paths. Off that set and the saturated vertices the graph is sparse, so
full batches of single edges suffice. Both phases draw on the same endpoint
allowance. Their blockers and the final saturated set cover all unbooked edges.
-/

namespace EG
namespace Inner

open Finset

private theorem flatten_bound (bs : Batches) (r : ℕ) (h : ∀ ls ∈ bs, ls.length ≤ r) :
    bs.flatten.length ≤ bs.length*r := by
  induction bs with
  | nil => simp
  | cons ls bs ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp h
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hl (ih ht)

private theorem ends_length (ls : List Leg) : (ls.flatMap Leg.ends).length = 2*ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [Leg.ends, ih, Nat.mul_succ]

private def saturated (W : Finset ℕ) (bs : Batches) (D : ℕ) : Finset ℕ :=
  W.filter fun x => D ≤ (jobEnds bs).count x

private theorem saturated_mass (W : Finset ℕ) (bs : Batches) (D : ℕ) :
    (saturated W bs D).card * D ≤ 2*bs.flatten.length := by
  classical
  let Z := saturated W bs D
  let m : Multiset ℕ := ↑(jobEnds bs)
  calc
    _ = ∑ _x ∈ Z, D := by simp [Z]
    _ ≤ ∑ x ∈ Z, m.count x := sum_le_sum fun x hx => by
      simpa only [m, Multiset.coe_count] using (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ Z ∪ m.toFinset, m.count x := sum_le_sum_of_subset subset_union_left
    _ = m.card := Multiset.sum_count_eq_card fun _ hx => mem_union_right _ (Multiset.mem_toFinset.mpr hx)
    _ = _ := ends_length _

end Inner

open Finset EG.Inner in
/-- Pack internal edges into closable batches, apart from edges incident to
at most one hundredth of the terminals. -/
theorem inner_jobs (V W P : Finset ℕ) (J : Edges) (q : ℕ) (hW : W ⊆ V)
    (hv : Valid W J) (hd : Disjoint P W) (hq : 10^6 ≤ q) (hn : q^1000 ≤ V.card)
    (hbig : V.card ≤ q*W.card) :
    ∃ (j : Jobs V J P W q) (Z : Finset ℕ), Z ⊆ W ∧ 100*Z.card ≤ W.card ∧
      ∀ x y, s(x,y) ∈ J → s(x,y) ∈ jobEdges j.bs ∨ x ∈ Z ∨ y ∈ Z := by
  classical
  let r := W.card.sqrt
  let k := r/1000
  let D := V.card/(1000*q)
  have H : Estimates V.card W.card q r k D := estimates (card_le_card hW) hq hn hbig
  obtain ⟨p, R, A, h₁⟩ := run_phase W J [] r k D H.rpos H.kpos (by simp [jobEnds])
  let U := available W p D \ A
  let F := restrict R U
  have hU : U ⊆ W := sdiff_subset.trans (filter_subset ..)
  have hF : F ⊆ R := restrict_subset ..
  have sparse : F.card ≤ r*W.card := by
    have stop : ¬∃ l, PathIn U R r l := by simpa [U] using h₁.stop
    have hv' := (hv.mono_edges h₁.rest_sub).restrict U
    exact (path_free_card H.rpos hv' (fun ⟨l, hl⟩ => stop ⟨l, hl.mono le_rfl hF⟩)).trans
      (Nat.mul_le_mul_left _ (card_le_card hU))
  obtain ⟨m, T, B, h₂⟩ := run_phase U F p 1 r D (by decide) H.rpos (by simpa using h₁.cap)
  let bs := m ++ p
  have batches : bs.length ≤ 100000*W.card := by
    have hlong := H.long_batches p.length (h₁.paid.trans (valid_card hv))
    have hshort : m.length ≤ W.card := Nat.le_of_mul_le_mul_right
      (by simpa [Nat.mul_comm] using h₂.paid.trans sparse : m.length*r ≤ W.card*r) H.rpos
    change (m ++ p).length ≤ _
    rw [List.length_append]; omega
  have width (ls : List Leg) (hl : ls ∈ bs) : ls.length ≤ r := by
    rcases List.mem_append.mp hl with hm | hp
    · exact (h₂.uniform ls hm).2.le
    · exact (h₁.uniform ls hp).2.le.trans H.kle
  have total := (flatten_bound bs r width).trans (Nat.mul_le_mul_right r batches)
  let j : Jobs V J P W q := {
    bs := bs
    ok := by
      intro ls hl
      rcases List.mem_append.mp hl with hm | hp
      · exact (h₂.uniform ls hm).1.ok hU hd
      · exact (h₁.uniform ls hp).1.ok le_rfl hd
    sub := calc
      jobEdges bs = jobEdges m + jobEdges p := edges_append ..
      _ ≤ R.val + jobEdges p := add_le_add_left (h₂.used_le.trans (val_le_iff.mpr hF)) _
      _ = J.val := h₁.split
    batches := batches
    width := fun ls hl => (width ls hl).trans H.width
    total := total.trans H.total
    load := h₂.cap }
  let S := saturated W bs D
  let Z := (A ∪ B) ∪ S
  refine ⟨j, Z, union_subset (union_subset h₁.block_sub (h₂.block_sub.trans hU)) (filter_subset ..), ?_, ?_⟩
  · have hA := (Nat.mul_le_mul_left 500 h₁.block_size).trans H.long_marks
    have hB := (Nat.mul_le_mul_left 1000 h₂.block_size).trans H.short_marks
    have hS : 1000*S.card ≤ W.card := sat_bound H.rpos H.cap_room
      ((saturated_mass W bs D).trans (Nat.mul_le_mul_left 2 total))
    have hz : Z.card ≤ A.card + B.card + S.card :=
      (card_union_le (A ∪ B) S).trans (Nat.add_le_add_right (card_union_le A B) _)
    omega
  · intro x y he
    change s(x,y) ∈ jobEdges bs ∨ x ∈ Z ∨ y ∈ Z
    refine or_iff_not_imp_left.mpr fun hu => or_iff_not_imp_left.mpr fun hx => ?_
    by_contra hy
    have clean (v : ℕ) (hw : v ∈ W) (hz : v ∉ Z) : v ∈ U ∧ v ∈ available U bs D \ B := by
      have ha : v ∉ A := fun hv => hz (mem_union_left _ (mem_union_left _ hv))
      have hb : v ∉ B := fun hv => hz (mem_union_left _ (mem_union_right _ hv))
      have hf : (jobEnds bs).count v < D := lt_of_not_ge fun hc =>
        hz (mem_union_right _ (show v ∈ S from mem_filter.mpr ⟨hw, hc⟩))
      have hle : (jobEnds p).count v ≤ (jobEnds bs).count v := by simp [bs, ends_append]
      have hvU : v ∈ U := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw, hle.trans_lt hf⟩, ha⟩
      exact ⟨hvU, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvU, hf⟩, hb⟩⟩
    obtain ⟨hxW, hyW, hne⟩ := hv x y he
    obtain ⟨hxU, hx'⟩ := clean x hxW hx
    obtain ⟨hyU, hy'⟩ := clean y hyW hy
    rw [show jobEdges bs = _ from edges_append m p, Multiset.mem_add] at hu
    have heF : s(x,y) ∈ F := mk_mem_restrict.mpr ⟨h₁.rest_mem he (fun h => hu (Or.inr h)), hxU, hyU⟩
    exact h₂.stop ⟨_, one_edge hx' hy' hne (h₂.rest_mem heF (fun h => hu (Or.inl h)))⟩

end EG
