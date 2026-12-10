import Submission.Proof.RectangleIncidenceSparse

/-! # A blocked two-neighbor incidence inequality
The codegree assumptions are needed only for pairs not marked bad. No
pseudoline or crossing assumption, nor genericity of the finite data. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Finset
open scoped Classical

variable {α β γ : Type*}

def incidences (P : Finset α) (Q : Finset β) (E : α → β → Prop) : Finset (α × β) :=
  (P ×ˢ Q).filter fun e ↦ E e.1 e.2

theorem blocked_incidence [DecidableEq α] [DecidableEq β] [DecidableEq γ] (P : Finset α) (Q : Finset β) (E : α → β → Prop) (bad : β → β → Prop) (box : β → γ)
    {L K V M : ℕ} (hb : ∀ q ∈ Q, (Q.filter (bad q)).card ≤ L)
    (hc : ∀ q ∈ Q, ∀ r ∈ Q, ¬bad q r → (P.filter fun p ↦ E p q ∧ E p r).card ≤ K)
    (hv : ∀ p ∈ P, ((Q.filter (E p)).image box).card ≤ V) (hm : ∀ j, (Q.filter fun q ↦ box q=j).card ≤ M) :
    (incidences P Q E).card ≤ P.card*(V*L) + Q.card*(M*K) := by
  let I := incidences P Q E
  have mem {e : α × β} (h : e ∈ I) : e.1 ∈ P ∧ e.2 ∈ Q ∧ E e.1 e.2 := by
    obtain ⟨a,b⟩ := mem_filter.mp h; exact ⟨(mem_product.mp a).1,(mem_product.mp a).2,b⟩
  let N (p) := Q.filter (E p)
  let hit (e : α × β) := ∃ r ∈ N e.1, box r=box e.2 ∧ ¬bad e.2 r
  let H := I.filter hit; let G := I.filter fun e ↦ ¬hit e
  have hw : G.card ≤ P.card*(V*L) := by
    apply bucket_bound Prod.fst (fun e h ↦ (mem (mem_filter.mp h).1).1); intro p hp
    let R := G.filter fun e ↦ e.1=p
    have hR {e} (h : e ∈ R) : e.1=p ∧ e.2 ∈ N p ∧ ¬hit e := by
      obtain ⟨hG,he⟩ := mem_filter.mp h; obtain ⟨hI,hh⟩ := mem_filter.mp hG
      exact ⟨he,mem_filter.mpr ⟨(mem hI).2.1,he ▸ (mem hI).2.2⟩,hh⟩
    apply le_trans (bucket_bound (s := R) (t := (N p).image box) (fun e ↦ box e.2) (fun e h ↦ mem_image_of_mem _ (hR h).2.1) (N := L) ?_)
      (Nat.mul_le_mul_right _ (hv p hp))
    intro j _; let F := R.filter fun e ↦ box e.2=j
    by_cases hF : F.Nonempty
    · obtain ⟨e,he⟩ := hF
      have er := hR (mem_filter.mp he).1
      apply le_trans (card_le_card_of_injOn (s := F) (t := Q.filter (bad e.2)) Prod.snd ?_ ?_) (hb _ (mem_filter.mp er.2.1).1)
      · intro g hg; have gr := hR (mem_filter.mp hg).1
        refine mem_filter.mpr ⟨(mem_filter.mp gr.2.1).1,?_⟩; by_contra no
        exact er.2.2 ⟨g.2,er.1.symm ▸ gr.2.1,(mem_filter.mp hg).2.trans (mem_filter.mp he).2.symm,no⟩
      · intro u hu v hv e; exact Prod.ext ((hR (mem_filter.mp hu).1).1.trans (hR (mem_filter.mp hv).1).1.symm) e
    · change F.card ≤ L; rw [not_nonempty_iff_eq_empty.mp hF]; exact Nat.zero_le _
  have hs : H.card ≤ Q.card*(M*K) := by
    apply bucket_bound Prod.snd (fun e h ↦ (mem (mem_filter.mp h).1).2.1); intro q hq
    let T := Q.filter fun r ↦ box r=box q
    let U r := if bad q r then ∅ else P.filter fun p ↦ E p q ∧ E p r
    have hu (r) (hr : r ∈ T) : (U r).card ≤ K := by
      by_cases h : bad q r
      · simp [U,h]
      · simpa [U,h] using hc q hq r (mem_filter.mp hr).1 h
    have bound : (T.biUnion U).card ≤ M*K := card_biUnion_le.trans ((sum_le_sum hu).trans (by simpa using Nat.mul_le_mul_right K (hm (box q))))
    apply le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) bound
    · rintro e he; obtain ⟨hH,eq⟩ := mem_filter.mp he; obtain ⟨hI,r,hr,hb,hn⟩ := mem_filter.mp hH
      have he := mem hI
      exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨(mem_filter.mp hr).1,hb.trans (congrArg box eq)⟩,
        by simpa only [U,← eq,if_neg hn,mem_filter] using And.intro he.1 ⟨he.2.2,(mem_filter.mp hr).2⟩⟩
    · intro u hu v hv e; exact Prod.ext e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have eq : H.card+G.card=I.card := card_filter_add_card_filter_not ..
  exact (show I.card=G.card+H.card by omega).le.trans (Nat.add_le_add hw hs)

end
end Audit104.RectangleIncidence
