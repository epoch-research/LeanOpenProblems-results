import Submission.ReservoirOne
import Submission.ReservoirMid
import Submission.ReservoirLink
import Submission.ReservoirBatch

/-!
# A robust supply of short routed connectors

In each host we grow a reserve in rounds, putting down a fresh channel in each round.
A forbidden set meeting the new channel loses at least one element on restriction to
the older reserve, which suffices for the induction without indexing disjoint channels.
-/

open SimpleGraph Finset
namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

open scoped Classical in
private theorem grow_channels (J : SimpleGraph V) (C : Finset V) (k : ℕ)
    (hk : 10 ^ 7 ≤ k) (hV : 0 < Fintype.card V) (hcard : Fintype.card V ≤ 2 * k ^ 1000)
    (hlog : Nat.log2 (Fintype.card V * Fintype.card V + 1) + 1 ≤ k)
    (hC : C.Nonempty) (hdeg : ∀ x ∈ C, k ^ 997 ≤ (J.neighborFinset x ∩ C).card)
    (hconn : ∀ Y : Finset V, Y ⊆ C → Y.card < k ^ 960 →
      (J.induce (↑(C \ Y) : Set V)).Preconnected) (t : ℕ) (ht : t ≤ k ^ 930) :
    ∃ A : Finset V, A ⊆ C ∧ A.card ≤ t * k ^ 8 ∧
      ∀ W : Finset V, W.card < t → ∃ D : Finset V, D ⊆ A ∧ Disjoint D W ∧ Channel J C D k := by
  classical
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    obtain ⟨A, hAC, hA, hW⟩ := ih ((Nat.le_succ t).trans ht)
    have hscale : t * k ^ 8 ≤ k ^ 938 := calc
      _ ≤ k ^ 930 * k ^ 8 := Nat.mul_le_mul_right _ ((Nat.le_succ t).trans ht)
      _ = _ := (pow_add k 930 8).symm
    have hsmall := hA.trans hscale
    have hlt : k ^ 938 < k ^ 960 := Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide) hk) (by decide)
    obtain ⟨D, hDCA, hDsize, hroute⟩ := channel_step J C A k hk hV hcard hlog hC hAC hsmall
      hdeg (hconn A hAC (hsmall.trans_lt hlt))
    refine ⟨A ∪ D, union_subset hAC (hDCA.trans sdiff_subset), ?_, ?_⟩
    · simpa only [Nat.succ_mul] using (card_union_le A D).trans (Nat.add_le_add hA hDsize)
    · intro W hcardW
      by_cases hdis : Disjoint D W
      · exact ⟨D, subset_union_right, hdis, hroute⟩
      · obtain ⟨w, hwD, hwW⟩ := not_disjoint_iff.mp hdis
        have hwA : w ∉ A := (mem_sdiff.mp (hDCA hwD)).2
        have hWA : W ∩ A ⊂ W := (ssubset_iff_of_subset inter_subset_left).mpr
          ⟨w, hwW, fun hw => hwA (mem_inter.mp hw).2⟩
        obtain ⟨B, hBA, hd, hpath⟩ := hW (W ∩ A) ((card_lt_card hWA).trans_le (by omega))
        refine ⟨B, hBA.trans subset_union_left, disjoint_left.mpr ?_, hpath⟩
        intro z hzB hzW
        exact (disjoint_left.mp hd hzB) (mem_inter.mpr ⟨hzW, hBA hzB⟩)

open scoped Classical in
/-- A uniform reservoir provides safe short connectors for all sufficiently large integer scales. -/
theorem exists_router_pool : ∃ K : ℕ, ∀ {V : Type*} [Fintype V]
    (G J : SimpleGraph V) (Cs : Finset (Finset V)) (k : ℕ), K ≤ k →
    0 < Fintype.card V → Fintype.card V ≤ 2 * k ^ 1000 →
    Cs.card ≤ k ^ 3 → (∀ C ∈ Cs, C.Nonempty) →
    (∀ C ∈ Cs, ∀ v ∈ C, k ^ 997 ≤ (J.neighborFinset v ∩ C).card) →
    (∀ C ∈ Cs, ∀ Y : Finset V, Y ⊆ C → Y.card < k ^ 960 →
      (J.induce (↑(C \ Y) : Set V)).Preconnected) →
    (∀ x y, J.Adj x y → k ^ 100 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card) →
    ∃ U, RouterPool G J Cs U k := by
  classical
  obtain ⟨K1, hK1⟩ := midpool
  obtain ⟨K2, hK2⟩ := log_scale
  refine ⟨max (10^7) (max K1 K2), ?_⟩
  intro V _ G J Cs k hk hV hn hCs hne hdegree hconn hcommon
  obtain ⟨hk0, hk'⟩ := max_le_iff.mp hk
  obtain ⟨hk1, hk2⟩ := max_le_iff.mp hk'
  obtain ⟨Z, hZ, hhop⟩ := hK1 G J k hk1 hV hn hcommon
  have hlog := hK2 k hk2 (Fintype.card V) hn
  choose A hAC hA hW using fun C : Cs => grow_channels J C.val k hk0 hV hn hlog
    (hne _ C.property) (hdegree _ C.property) (hconn _ C.property) (k^930) le_rfl
  let R := Cs.attach.biUnion A
  have hR : R.card ≤ k ^ 941 := calc
    R.card ≤ Cs.attach.card * (k^930 * k^8) := card_biUnion_le_card_mul _ _ _ (fun C _ => hA C)
    _ ≤ k^3 * (k^930 * k^8) := Nat.mul_le_mul_right _ ((card_attach ..).le.trans hCs)
    _ = _ := by ring
  let U := R ∪ Z
  have hRZ : R.card ≤ k ^ 990 := hR.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hk0) (by decide))
  refine ⟨U, ⟨?_, ?_, ?_⟩⟩
  · calc
      U.card ≤ R.card + Z.card := card_union_le _ _
      _ ≤ 2 * k ^ 990 := by omega
      _ ≤ k * k ^ 990 := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 991 := (pow_succ' k 990).symm
  · intro x y hxy
    exact (hhop x y hxy).trans (card_le_card (inter_subset_inter_left subset_union_right))
  · intro C hC x hx y hy _ _ W hcardW
    obtain ⟨D, hDA, hDW, hchan⟩ := hW ⟨C,hC⟩ W hcardW
    obtain ⟨p, hl, hs⟩ := hchan x hx y hy
    refine ⟨p.toPath.val, p.toPath.property, p.length_bypass_le_length.trans hl, ?_⟩
    intro z hz
    rcases hs z (p.support_toPath_subset_support hz) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr <| Or.inr <| mem_sdiff.mpr ⟨mem_union_left Z <|
        mem_biUnion.mpr ⟨⟨C,hC⟩, mem_attach .., hDA h⟩, disjoint_left.mp hDW h⟩

end Erdos184.Highmin
