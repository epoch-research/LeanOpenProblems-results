import Submission.Erdos713.Reroute
import Submission.Erdos713.Tallies

/-! # Excluding dangerous gates and rerouting a certified root book -/
open Finset SimpleGraph
namespace E713
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
noncomputable def highCodes (h : ℕ) (a : V) : Finset V :=
  univ.filter (fun w => h ≤ (commonF G a w).card)

@[simp] lemma mem_highCodes {h : ℕ} {a w : V} :
    w ∈ highCodes G h a ↔ h ≤ (commonF G a w).card := by classical simp [highCodes]

open scoped Classical in
/-- Even away from the neighborhood of `a`, the number of vertices at very large
codegree from `a` is limited. The `+1` allows `a` itself. -/
theorem highCodes_bound {s h : ℕ} (hf : LinkFree G s) (hh : 2*s+2 ≤ h) (a : V) :
    (highCodes G h a).card ≤ 1 + s * G.degree a / h := by
  let A := (highCodes G h a).erase a
  have hrow {x : V} (hx : x ∈ G.neighborFinset a) : (A ∩ G.neighborFinset x).card ≤ s := by
    have hax := (G.mem_neighborFinset _ _).mp hx
    have hlim : (anchors G h x a ∪ anchors G h a x).card < s :=
      Nat.lt_of_not_ge fun hc => hf x a hax.symm (hasLink_of_anchors G hh hc)
    refine (card_le_card ?_).trans hlim.le
    intro w hw
    obtain ⟨hwA,hwx⟩ := mem_inter.mp hw
    obtain ⟨hwa,hwc⟩ := mem_erase.mp hwA
    exact mem_union_left _ ((mem_anchors _).mpr ⟨(G.mem_neighborFinset _ _).mp hwx,hwa,
      (mem_highCodes _).mp hwc⟩)
  have hprod : A.card * h ≤ s * G.degree a := by
    calc A.card * h = ∑ _w ∈ A, h := by simp
         _ ≤ ∑ w ∈ A, (commonF G a w).card := sum_le_sum fun w hw =>
           (mem_highCodes _).mp (mem_erase.mp hw).2
         _ = ∑ x ∈ G.neighborFinset a, (A ∩ G.neighborFinset x).card := sum_inter_adj G A _
         _ ≤ ∑ _x ∈ G.neighborFinset a, s := sum_le_sum fun _ hx => hrow hx
         _ = _ := by simp [Nat.mul_comm]
  have hA := (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr hprod
  exact le_trans (card_le_card <| show highCodes G h a ⊆ insert a A by
    intro w hw; rcases eq_or_ne w a with rfl | hne
    · exact mem_insert_self ..
    · exact mem_insert_of_mem <| mem_erase.mpr ⟨hne,hw⟩) <|
    (card_insert_le _ _).trans (by omega)

open scoped Classical in
/-- If all old marks are light to `a`, a mate drawn from a sufficiently large pool
can simultaneously satisfy the reroute condition, avoid `U`, and miss every old mark. -/
theorem exists_safe_far_mate {s K h : ℕ} (hf : LinkFree G s) (S U : Finset V) (a : V)
    (pool : Finset V) (hpool : pool ⊆ G.neighborFinset a)
    (hlight : ∀ w ∈ S, (commonF G a w).card ≤ h)
    (hlen : S.card*(1+2*s*(K+1)+h)+U.card < pool.card) :
    ∃ z ∈ pool, z ∉ U ∧ MateSafe G K S a z ∧ ∀ w ∈ S, ¬G.Adj z w := by
  let B := S.biUnion (commonF G a)
  have hB : B.card ≤ S.card*h := by
    calc B.card ≤ ∑ w ∈ S, (commonF G a w).card := card_biUnion_le
         _ ≤ ∑ _w ∈ S, h := sum_le_sum hlight
         _ = _ := by simp
  obtain ⟨z,hz,hn,hsafe⟩ := exists_safe_mate G hf S (U ∪ B) a pool hpool (lt_of_le_of_lt
      (calc S.card*(1+2*s*(K+1)) + (U ∪ B).card ≤
            S.card*(1+2*s*(K+1)) + (U.card + S.card*h) := by
              have := card_union_le U B; omega
            _ = _ := by ring) hlen)
  have haz := (G.mem_neighborFinset _ _).mp (hpool hz)
  exact ⟨z,hz,fun hu => hn (mem_union_left _ hu),hsafe,fun w hw hzw =>
    hn (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,(mem_commonF G).mpr ⟨haz,hzw.symm⟩⟩))⟩

namespace LinkConfig
variable {G : SimpleGraph V} {a z : V} {m k : ℕ}

/-- Both internal vertices of every branch avoid the blockers. -/
def Avoids (Q : LinkConfig G m a z) (U : Finset V) := ∀ i, Q.left i ∉ U ∧ Q.right i ∉ U

/-- Take an arbitrarily labelled submatching. -/
def restrict (Q : LinkConfig G m a z) (e : Fin k ↪ Fin m) : LinkConfig G k a z where
  left := Q.left ∘ e
  right := Q.right ∘ e
  injLeft := Q.injLeft.comp e.injective
  injRight := Q.injRight.comp e.injective
  disj := fun i j => Q.disj (e i) (e j)
  ax := fun i => Q.ax (e i)
  edge := fun i => Q.edge (e i)
  ay := fun i => Q.ay (e i)
  notY := fun i => Q.notY (e i)
  notX := fun i => Q.notX (e i)

omit [Fintype V] in
theorem Avoids.restrict {Q : LinkConfig G m a z} {U : Finset V}
    (hU : Q.Avoids U) (e : Fin k ↪ Fin m) : (Q.restrict e).Avoids U := fun i => hU (e i)

omit [Fintype V] in
/-- At most `|U|` branches of a matching intersect `U`. -/
theorem trim (Q : LinkConfig G m a z) (U : Finset V) :
    ∃ e : Fin (m-U.card) ↪ Fin m, (Q.restrict e).Avoids U := by
  classical
  let first (i : Fin m) := if Q.left i ∈ U then Q.left i else Q.right i
  have hinj : Function.Injective first := by
    intro i j hij
    simp only [first] at hij
    split_ifs at hij with hi hj hj
    · exact Q.injLeft hij
    · exact (Q.disj i j hij).elim
    · exact (Q.disj j i hij.symm).elim
    · exact Q.injRight hij
  let H := univ.filter (fun i => first i ∈ U)
  let N := univ.filter (fun i => first i ∉ U)
  have hH : H.card ≤ U.card := by
    rw [← card_image_of_injective H hinj]
    exact card_le_card <| image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2
  have hsum : H.card + N.card = m := by
    simpa [N,H] using (card_filter_add_card_filter_not (s := univ) (fun i => first i ∈ U))
  obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq (by omega : m-U.card ≤ N.card)
  let φ := (I.equivFinOfCardEq hcard).symm
  let e : Fin (m-U.card) ↪ Fin m := ⟨fun i => (φ i).1, Subtype.val_injective.comp φ.injective⟩
  refine ⟨e,fun i => ?_⟩
  change Q.left (e i) ∉ U ∧ Q.right (e i) ∉ U
  have hi : first (e i) ∉ U := (mem_filter.mp (hI (φ i).2)).2
  have hL : Q.left (e i) ∉ U := fun h => hi (by simp [first,h])
  exact ⟨hL, fun h => hi (by simpa [first,hL] using h)⟩

end LinkConfig

open scoped Classical in
/-- Repair every branch whose left internal vertex is an old mark, without changing
any right internal vertex. The old right-hand vertices miss the marks since they
are adjacent to the far mate `z`. -/
theorem reroute_left {m K : ℕ} {a z : V} (Q : LinkConfig G m a z) (S B : Finset V)
    (hB : Q.Avoids B) (hsafe : MateSafe G K S a z) (hfar : ∀ w ∈ S, ¬G.Adj z w)
    (hK : S.card+B.card+2*m ≤ K) :
    ∃ M : LinkConfig G m a z, M.right = Q.right ∧ M.Avoids (S ∪ B) := by
  let R := univ.image Q.right
  let ban := insert z (S ∪ B ∪ R)
  let A (i : Fin m) := if Q.left i ∈ S then commonF G a (Q.right i) \ ban else {Q.left i}
  have hsize : ban.card ≤ S.card+B.card+m+1 := by
    have hR : R.card = m := by simp [R,card_image_of_injective _ Q.injRight]
    have := card_insert_le z (S∪B∪R); have := card_union_le (S ∪ B) R; have := card_union_le S B
    dsimp [ban]; omega
  obtain ⟨f,hinj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp (by
    intro J
    by_cases hd : ∃ i ∈ J, Q.left i ∈ S
    · obtain ⟨i,hi,hS⟩ := hd
      have hc := hsafe _ hS (Q.ax i) _ (Q.edge i) (Q.ay i) (Q.notX i)
      have hlarge : m ≤ (A i).card := by
        rw [show A i = commonF G a (Q.right i) \ ban by simp [A,hS]]
        have := card_le_card_sdiff_add_card (s := commonF G a (Q.right i)) (t := ban)
        omega
      exact le_trans (by simpa using J.card_le_univ : J.card ≤ m) (hlarge.trans <|
        card_le_card (subset_biUnion_of_mem A hi))
    · rw [← card_image_of_injective J Q.injLeft]
      apply card_le_card; refine image_subset_iff.mpr fun i hi => mem_biUnion.mpr ⟨i,hi,?_⟩
      have hn : Q.left i ∉ S := fun h => hd ⟨i,hi,h⟩
      simp [A,hn])
  have hprops (i : Fin m) : G.Adj a (f i) ∧ G.Adj (f i) (Q.right i) ∧ f i ≠ z ∧
      (∀ j, f i ≠ Q.right j) ∧ f i ∉ S ∪ B := by
    have hm := hf i
    by_cases hi : Q.left i ∈ S
    · simp only [A,if_pos hi,mem_sdiff,mem_commonF] at hm
      refine ⟨hm.1.1,hm.1.2.symm,(fun he => hm.2 (by simp [ban,he])),fun j he => ?_,
        fun hb => hm.2 (mem_insert_of_mem <| mem_union_left _ hb)⟩
      exact hm.2 <| mem_insert_of_mem <| mem_union_right _ <| mem_image.mpr ⟨j,mem_univ _,he.symm⟩
    · simp only [A,if_neg hi,mem_singleton] at hm
      rw [hm]
      exact ⟨Q.ax i,Q.edge i,Q.notY i,Q.disj i,fun h => (mem_union.mp h).elim hi (hB i).1⟩
  let M : LinkConfig G m a z := ⟨f,Q.right,hinj,Q.injRight,fun i => (hprops i).2.2.2.1,
    fun i => (hprops i).1,fun i => (hprops i).2.1,Q.ay,fun i => (hprops i).2.2.1,Q.notX⟩
  exact ⟨M,rfl,fun i => ⟨(hprops i).2.2.2.2,fun h =>
    (mem_union.mp h).elim (fun hr => hfar _ hr (Q.ay i)) (hB i).2⟩⟩

open scoped Classical in
/-- From a certificate already avoiding `T`, clean away all previous finite marks:
loss of at most one branch per unrestricted blocker in `U`, and no loss whatsoever
from the marks screened by `MateSafe`. -/
theorem reroute_certificate {m K : ℕ} {a z : V} (Q : LinkConfig G m a z) (S T U : Finset V)
    (hT : Q.Avoids T) (hsafe : MateSafe G K S a z) (hfar : ∀ w ∈ S, ¬G.Adj z w)
    (hK : S.card+T.card+U.card+2*m ≤ K) :
    ∃ M : LinkConfig G (m-U.card) a z, M.Avoids (S ∪ T ∪ U) := by
  obtain ⟨e,he⟩ := Q.trim U
  have hT' := hT.restrict e
  have hTU : (Q.restrict e).Avoids (T ∪ U) := fun i =>
    ⟨fun hu => (mem_union.mp hu).elim (hT' i).1 (he i).1,
     fun hu => (mem_union.mp hu).elim (hT' i).2 (he i).2⟩
  obtain ⟨M,_,hM⟩ := reroute_left G (Q.restrict e) S (T∪U) hTU hsafe hfar (by
    have := card_union_le T U; omega)
  exact ⟨M,by simpa [union_assoc] using hM⟩

end E713
