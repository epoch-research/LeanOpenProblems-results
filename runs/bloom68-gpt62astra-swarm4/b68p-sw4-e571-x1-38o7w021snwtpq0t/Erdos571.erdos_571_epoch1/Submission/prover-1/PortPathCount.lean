import Submission.PortTopo
import Submission.PortGlue

/-! # Ample path obstructions charge injectively to rich host paths -/
namespace Erdos571.Port
open SimpleGraph Finset Function
variable {X V : Type*} {T : SimpleGraph X} {Q : Part X} {s : X → Bool} {c : V → Bool}
variable {j : ℕ} (P : PathCert T Q j) {H G : SimpleGraph V}

def PathCert.path (hHG : H ≤ G) (f : Placement T Q H s c) : SP.Path G j :=
  ⟨P.seq.toEmbedding.trans f.val.toEmbedding,fun i ↦ hHG (f.val.toHom.map_adj (v := P.seq i.castSucc) (w := P.seq i.succ) (P.edge i))⟩

@[simp] lemma PathCert.path_val (hHG : H ≤ G) (f : Placement T Q H s c) (i) :
  (P.path hHG f).val i = f.val (P.seq i) := rfl

include P in
lemma PathCert.count_le [Fintype V] (hHG : H ≤ G) {A B : ℕ} (hAB : B < A) : open Classical in
    #{f : Placement T Q H s c | Ample A f} ≤ Nat.card {p : SP.Path G j // SP.Rich G j B p.start p.finish} := by
  classical
  let F := univ.filter (Ample (T := T) (P := Q) (G := H) (s := s) (c := c) A)
  have hr (f : F) : SP.Rich G j B (P.path hHG f.val).start (P.path hHG f.val).finish := by
    intro S hS
    have ha : Ample A f.val := (mem_filter.mp f.prop).2
    obtain ⟨g,hfix,hoff⟩ := ha.exists_avoiding S (lt_of_le_of_lt hS hAB)
    use P.path hHG g
    refine ⟨hfix (P.seq 0) ((P.ends _).mpr (.inl rfl)), hfix (P.seq (Fin.last j)) ((P.ends _).mpr (.inr rfl)), ?_⟩
    intro i h0 hj
    apply hoff
    intro h
    obtain he| he := (P.ends i).mp h
    · exact (ne_of_gt h0) (congrArg Fin.val he)
    · exact (ne_of_lt hj) (congrArg Fin.val he)
  let f : F → {p : SP.Path G j // SP.Rich G j B p.start p.finish} := fun x ↦ ⟨P.path hHG x.val,hr x⟩
  rw [Nat.card_eq_fintype_card]
  change F.card ≤ _
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro u v he
  apply Subtype.ext; apply Subtype.ext; apply Copy.ext
  intro x
  obtain ⟨i,rfl⟩ := P.seq.surjective x
  exact congrArg (fun p : {p : SP.Path G j // SP.Rich G j B p.start p.finish} ↦ p.val.val i) he

end Erdos571.Port
