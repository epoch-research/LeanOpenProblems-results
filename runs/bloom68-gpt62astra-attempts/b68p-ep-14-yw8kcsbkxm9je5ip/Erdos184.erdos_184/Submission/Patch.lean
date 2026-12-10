import Submission.MainBody
import Submission.Fringe
import Submission.Serve

/-!
# Paying for the body of one color

Prepare the homogeneous and fringe requests separately but serve them together:
their loads add, and no edge of the closing reservoir is spent twice.
-/

namespace EG184.Local

private theorem prepared_append {V T : Finset ℕ} {tag : ℕ → ℕ} {B F : Edges}
    {J L : List Job} {b₁ b₂ d₁ d₂ k₁ k₂ : ℕ}
    (P : Prepared V T tag B J b₁ d₁ k₁) (Q : Prepared V T tag F L b₂ d₂ k₂)
    (hd : Disjoint B F) : Prepared V T tag (B ∪ F) (J ++ L) (b₁+b₂) (d₁+d₂) (k₁+k₂) := by
  have hdis : Disjoint (jobEdges J) (jobEdges L) := hd.mono P.sub Q.sub
  have hwords : jobWords (J ++ L) = jobWords J ++ jobWords L := List.flatMap_append
  have hlist : jobList (J ++ L) = jobList J ++ jobList L := by
    simp only [jobList,hwords,List.flatMap_append]
  have hedges : jobEdges (J ++ L) = jobEdges J ∪ jobEdges L := by
    simp only [jobEdges,hlist,List.toFinset_append]
  refine ⟨fun j hj => (List.mem_append.mp hj).elim (P.good j) (Q.good j), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlist,List.nodup_append]
    exact ⟨P.nodup,Q.nodup,List.disjoint_iff_ne.mp (List.disjoint_toFinset_iff_disjoint.mp hdis)⟩
  · rw [hedges]; exact Finset.union_subset_union P.sub Q.sub
  · simpa only [hwords,List.length_append] using Nat.add_le_add P.count Q.count
  · intro v
    simpa only [jobLoad,hwords,List.flatMap_append,List.count_append] using Nat.add_le_add (P.load v) (Q.load v)
  · have heq : (B ∪ F) \ jobEdges (J ++ L) = (B \ jobEdges J) ∪ (F \ jobEdges L) := by
      rw [hedges]; ext e
      have h₁ := @P.sub e; have h₂ := @Q.sub e
      have h₃ : e ∈ B → e ∈ F → False := fun hb hf => Finset.disjoint_left.mp hd hb hf
      simp only [Finset.mem_sdiff,Finset.mem_union] at *; tauto
    rw [heq]
    exact (cost_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)).trans (Nat.add_le_add P.waste Q.waste)

set_option exponentiation.threshold 1100 in
/-- The body `B` is off the channel `l`. Its edges outside `F` stay in a tag
component; its remaining edges need not. The conclusion includes *all* of
`B` and exactly the edges of the reservoir that have actually been used. -/
theorem patch_color {t : ℕ} (ht : 1000 ≤ t) {A T : Finset ℕ} {col : ℕ → Hue} {tag idx : ℕ → ℕ}
    {R : Hue → Edges} {B F : Edges} (l : Hue)
    (hlo : t^1000 ≤ A.card) (hhi : A.card ≤ 2*t^1000) (hTA : T ⊆ A)
    (hs : Supported (A.filter fun v => col v ≠ l) B) (hl : Loopless B) (hc : Covers T B)
    (hFR : F.card ≤ t^1030) (hBR : Disjoint B (R l))
    (htag : ∀ x y, s(x,y) ∈ B \ F → tag x = tag y)
    (hidx : ∀ x ∈ T, idx x < t^2) (hsame : ∀ x ∈ T, ∀ y ∈ T, idx x = idx y → tag x = tag y)
    (route : Routes t A T tag col R) :
    ∃ U ⊆ R l, cost (B ∪ U) ≤ 67*A.card := by
  let V := A.filter fun v => col v ≠ l
  have hVA : V ⊆ A := Finset.filter_subset ..
  obtain ⟨J,hJ⟩ := prepare_main_body ht hlo hhi hVA (Supported.mono hs Finset.Subset.rfl (Finset.sdiff_subset (t := F)))
    (Loopless.mono hl Finset.sdiff_subset) (fun e he => hc e (Finset.mem_sdiff.mp he).1) htag
  have hFB : B ∩ F ⊆ B := Finset.inter_subset_left
  obtain ⟨L,hL⟩ := prepare_fringe ht hlo hhi hVA hTA (Supported.mono hs Finset.Subset.rfl hFB) (Loopless.mono hl hFB)
    (fun e he => hc e (hFB he)) ((Finset.card_le_card (Finset.inter_subset_right : B ∩ F ⊆ F)).trans hFR) hidx hsame
  have hpart : (B \ F) ∪ (B ∩ F) = B := by ext; simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]; tauto
  have P := prepared_append hJ hL (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2)
  rw [hpart] at P
  have hcnt : (jobWords (J ++ L)).length ≤ 7*A.card := by have := P.count; omega
  have h845 : t^845 ≤ t^950 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨U,hUR,hcost⟩ := serve_jobs ht hhi hTA route l (V := V) rfl hBR _ P.good P.nodup P.sub hcnt
    (fun v => by have := P.load v; omega)
  refine ⟨U,hUR,?_⟩
  let X := jobEdges (J ++ L)
  have hXB : X ⊆ B := P.sub
  have heq : B ∪ U = (X ∪ U) ∪ (B \ X) := by
    rw [Finset.union_right_comm,Finset.union_sdiff_of_subset hXB]
  have hd : Disjoint (X ∪ U) (B \ X) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_sdiff,(hBR.mono Finset.sdiff_subset hUR).symm⟩
  rw [heq]; exact (cost_union hd).trans (by have := P.waste; dsimp [X]; omega)

end EG184.Local
