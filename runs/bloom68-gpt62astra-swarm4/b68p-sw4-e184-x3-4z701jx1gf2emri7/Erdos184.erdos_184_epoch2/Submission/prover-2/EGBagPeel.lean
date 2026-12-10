import Submission.EGCost
import Submission.EGExtractDefs

/-! # Partitioning short-circumference edge sets using a vertex separator -/
namespace Erdos184.BagPeel
open EG Finset
variable {V : Type*}

/-- A separator exposes a nonempty vertex set `A`; all edges incident to it can be
paid for using a bag `X` with at most three vertices per removed vertex. -/
def HasSeparator (V : Type*) : Prop := ∀ (E : Edges V) (S : Finset V) (k : ℕ),
    Loopless E → Supported E S → 2 ≤ k → Short E k → S.Nonempty →
    ∃ A X : Finset V, A ⊆ S ∧ A.Nonempty ∧ A.card ≤ 2*k ∧ A ⊆ X ∧ X ⊆ S ∧
      (∀ x ∈ A, ∀ y : V, s(x,y) ∈ E → y ∈ X) ∧ X.card ≤ 4*k ∧ X.card ≤ 3*A.card

/-- Turn a reusable separator into an exact bag edge partition. -/
theorem bag_of_separator (sep : HasSeparator V) (E : Edges V) (S : Finset V)
    (k : ℕ) (hℓ : Loopless E) (hs : Supported E S) (hk : 2 ≤ k) (hshort : Short E k) :
    Nonempty (BagData E S (4*k)) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨A,X,ha,hA,_,haX,hXS,hn,hx,hxA⟩ := sep E S k hℓ hs hk hshort hS
    let F := E.filter (fun e => ∃ v ∈ A, v ∈ e)
    have hFE : F ⊆ E := filter_subset ..
    have hFX : Supported F X := by
      intro e
      induction e using Sym2.ind with
      | h u v =>
        rintro he w hw
        obtain ⟨huv,z,hz,hz'⟩ := mem_filter.mp he
        rcases Sym2.mem_iff.mp hz' with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact haX hz
        · exact hn _ hz _ huv
        · exact hn _ hz _ (Sym2.eq_swap ▸ huv)
        · exact haX hz
    have hR : Supported (E \ F) (S \ A) := by
      intro e he v hv
      obtain ⟨heE,heF⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨hs e heE v hv, fun hvA => heF (mem_filter.mpr ⟨heE,v,hvA,hv⟩)⟩
    have hsub := sdiff_subset (s := E) (t := F)
    obtain ⟨b⟩ := bag_of_separator sep (E \ F) (S \ A) k (hℓ.mono hsub) hR hk
      (fun p hp hh hd => hshort p hp hh (hd.trans hsub))
    refine ⟨⟨⟨X,F⟩ :: b.bags, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro B h
      rcases List.mem_cons.mp h with rfl | h
      · exact hXS
      · exact (b.domains _ h).trans sdiff_subset
    · intro B h
      rcases List.mem_cons.mp h with rfl | h
      · exact hFX
      · exact b.supports _ h
    · intro B h
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact b.bounded _ h
    · refine List.pairwise_cons.mpr ⟨?_,b.disjoint⟩
      intro B h
      apply Finset.disjoint_left.mpr
      intro e heF heB
      have he : e ∈ bankEdges b.bags := edges_subset_bankEdges h heB
      rw [b.edges_eq] at he
      exact (Finset.mem_sdiff.mp he).2 heF
    · rw [bankEdges_cons, b.edges_eq, Finset.union_sdiff_of_subset hFE]
    · rw [bankMass_cons]
      change X.card + bankMass b.bags ≤ 3*S.card
      have hsize := b.mass_le
      rw [card_sdiff_of_subset ha] at hsize
      have := card_le_card ha
      omega
  · have hE : E = ∅ := eq_empty_iff_forall_notMem.mpr (fun e he => by
      induction e using Sym2.ind with
      | h u v => exact hS ⟨u, hs _ he _ (Sym2.mem_mk_left u v)⟩)
    exact ⟨⟨[], by simp, by simp, by simp, by simp, by simp [hE], by simp⟩⟩
termination_by S.card
decreasing_by
  classical
  rw [Finset.card_sdiff_of_subset ha]
  have := Finset.card_le_card ha
  have := Finset.card_pos.mpr hA
  omega
end Erdos184.BagPeel
