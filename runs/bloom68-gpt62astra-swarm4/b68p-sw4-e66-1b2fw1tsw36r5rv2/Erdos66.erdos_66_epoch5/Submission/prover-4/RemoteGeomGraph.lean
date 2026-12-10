import Submission.RemoteGeomCount
import Submission.SeamRemoteAll

/-! Deterministic inputs to the all-target star/matching inequality. The endpoint
maps and the one free neighbor per key are global (independent of the dyad). -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout Erdos66.Seam
open scoped unitInterval
abbrev left (A : Layout) (z : Pair) := A.key z.1
abbrev right (A : Layout) (z : Pair) := A.key z.2

/-- This same choice works across bins and old stages at n. A non-neighbor in
the singleton causes no problem: the probability lemma subtracts the free set. -/
def free (A : Layout) (n : ℕ) (v : Key) : Finset Key := {A.key ((n-v.bottom%D A v.stage)%D A v.stage)}

variable {A : Layout} {s t n S : ℕ} {X : Finset Pair} {U V B : ℕ → ℕ}
lemma keys {z : Pair} (hz : z ∈ A.edges s t n) : left A z = A.keyAt s z.1 ∧ right A z = A.keyAt t z.2 := by
  obtain ⟨_,hs,ht,_,_⟩ := A.mem_edges.mp hz; simp only [left,right,key,hs,ht,and_self]

lemma tiny_free {z : Pair} (hz : z ∈ A.edges s t n) (ht : A.lo t ≤ A.hi t) (ha : z.1 < D A t) :
    left A z ∈ free A n (right A z) := by
  rw [(keys hz).2]; apply mem_singleton.mpr; apply congrArg A.key
  let d := D A t
  have hd : d ∣ P A.M (A.lowEd t) := P_dvd (le_min ht (by omega))
  change z.1 = (n-z.2%P A.M (A.lowEd t)%d)%d
  rw [Nat.mod_mod_of_dvd _ hd, ←(A.mem_edges.mp hz).1]
  have e : z.1+z.2-z.2%d = z.1 + d*(z.2/d) := by have := Nat.mod_add_div z.2 d; omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

open Classical in
section

theorem parallel_read (h : Windows A s t) (hb : LocalBounds A U V B) (he : X ⊆ A.edges s t n)
    (hd : P A.K (A.hi s) ∣ D A t) (v u : Key) : parallelCount (left A) (right A) X v u ≤ ov A s t B :=
  two_keys_read h hb (filter_subset _ _ |>.trans he) hd v u
    (fun _ hz => (keys (he (mem_filter.mp hz).1)).1.symm.trans (mem_filter.mp hz).2.1)
    (fun _ hz => (keys (he (mem_filter.mp hz).1)).2.symm.trans (mem_filter.mp hz).2.2)

theorem vertices_le (hn : Sums X n) : (X.biUnion (endsOf (left A) (right A))).card ≤ 2*(n+1) := by
  have hc : X.card ≤ n+1 := by
    apply (card_le_card (t:=antidiagonal n) (fun z hz => mem_antidiagonal.mpr (hn z hz))).trans_eq
    exact Nat.card_antidiagonal n
  apply card_biUnion_le.trans
  calc _ ≤ ∑ _z ∈ X, 2 := sum_le_sum (fun _ _ => (card_insert_le ..).trans (by simp))
       _ ≤ _ := by simp; omega

lemma sum_bound (p : Key → I) {Y : Finset Key} {N : ℕ} {x : ℝ} (hx : 0 ≤ x) (hc : Y.card ≤ N)
    (hp : ∀ v ∈ Y, (p v : ℝ) ≤ x) : ∑ v ∈ Y, (p v : ℝ) ≤ N*x :=
  (Y.sum_le_card_nsmul _ _ hp).trans (by simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hx)

theorem mass_count (p : Key → I) (hne : s ≠ t) (he : X ⊆ A.edges s t n) (N : ℕ) (hc : X.card ≤ N)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : ∀ z ∈ X, (p (left A z) : ℝ) ≤ x ∧ (p (right A z) : ℝ) ≤ y) :
    mass p (endsOf (left A) (right A)) X ≤ N*(x*y) := by
  apply (X.sum_le_card_nsmul _ (x*y) ?_).trans
  · simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mul_nonneg hx hy)
  · intro z hz
    have H := keys (he hz)
    have h : left A z ≠ right A z := fun e => hne (congrArg Key.stage (H.1.symm.trans (e.trans H.2)))
    simpa [endsOf,h] using mul_le_mul (hp z hz).1 (hp z hz).2 (p _).2.1 hx

theorem mass_dyad (p : Key → I) (hne : s ≠ t) (h : Windows A s t) (hb : LocalBounds A U V B)
    (hd : X ⊆ dyad A s t n S) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : ∀ z ∈ X, (p (left A z) : ℝ) ≤ x ∧ (p (right A z) : ℝ) ≤ y) :
    mass p (endsOf (left A) (right A)) X ≤ (min (rawBound A s t S U V) (headBound A s S U):ℕ)*(x*y) :=
  mass_count p hne (to_edges hd) _ (le_min (raw_count h hb hd) (head_count h hb hd)) hx hy hp

/-- For a right center the nonfree neighborhood vanishes entirely if the dyad is
tiny. We do not charge the weight of a possibly deterministic tiny partner. -/
theorem neighbor_dyad (p : Key → I) (hne : s ≠ t) (h : Windows A s t) (hb : LocalBounds A U V B)
    (hd : X ⊆ dyad A s t n S) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : ∀ z ∈ X, (p (left A z) : ℝ) ≤ x ∧ (p (right A z) : ℝ) ≤ y) (v : Key) :
    ∑ w ∈ nbrs (left A) (right A) X v \ free A n v, (p w : ℝ) ≤
      if v.stage=s then (oldBound A s t U B : ℝ)*y
      else if D A t < 2*S then (bigBound A s t S V : ℝ)*x else 0 := by
  let N := nbrs (left A) (right A) X v \ free A n v
  have he := to_edges hd
  by_cases hs : v.stage=s
  · rw [if_pos hs]
    let Q := X.filter (fun z => left A z=v)
    have hq : Q ⊆ X := filter_subset _ _
    have sub : N ⊆ Q.image (right A) := by
      intro w hw; rcases mem_union.mp (mem_sdiff.mp hw).1 with hw|hw
      · exact hw
      obtain ⟨z,hz,_⟩ := mem_image.mp hw
      have e := (keys (he (mem_filter.mp hz).1)).2.symm.trans (mem_filter.mp hz).2
      exact (hne (hs.symm.trans (congrArg Key.stage e).symm)).elim
    apply sum_bound p hy ((card_le_card sub).trans (card_image_le.trans (old_key h hb (hq.trans he) v
      (fun z hz => (keys (he (hq hz))).1.symm.trans (mem_filter.mp hz).2))))
    intro w hw; obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hw); exact (hp z (hq hz)).2
  · rw [if_neg hs]
    let Q := X.filter (fun z => right A z=v ∧ D A t ≤ z.1)
    have hq : Q ⊆ X := filter_subset _ _
    have sub : N ⊆ Q.image (left A) := by
      intro w hw; obtain ⟨hn,hf⟩ := mem_sdiff.mp hw
      rcases mem_union.mp hn with hw|hw
      · obtain ⟨z,hz,_⟩ := mem_image.mp hw
        have e := (keys (he (mem_filter.mp hz).1)).1.symm.trans (mem_filter.mp hz).2
        exact (hs (congrArg Key.stage e).symm).elim
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,?_⟩,rfl⟩
      by_contra! hsmall
      apply hf; rw [← (mem_filter.mp hz).2]; exact tiny_free (he (mem_filter.mp hz).1) h.wt hsmall
    split_ifs with ha
    · apply sum_bound p hx ((card_le_card sub).trans (card_image_le.trans (big_key h hb (hq.trans hd) v
        (fun z hz => (keys (he (hq hz))).2.symm.trans (mem_filter.mp hz).2.1))))
      intro w hw; obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hw); exact (hp z (hq hz)).1
    · have emp : N=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro w hw; obtain ⟨z,hz,_⟩ := mem_image.mp (sub hw)
        have := (mem_filter.mp hz).2.2; have := (mem_dyad.mp (hd (hq hz))).2.2; omega
      change ∑ w ∈ N, (p w : ℝ) ≤ 0; simp [emp]

end
end Erdos66.Geom.Remote
