import Submission.BatchPaths
import Submission.BatchColor
import Submission.BatchTrim

/-! # Preparing the parked edges for routing

At each effective index we first trim the joint job, then pack and color its
ordinary segments. The only edges paid for in this stage are the odd spokes
at the mouths. The disjointness of the mouth sets makes this a single bill
over the ambient vertex set. -/
namespace EG184.Batching
open Finset Kernel

private lemma joint_ends {l b : ℕ} {s : Scales l b} {m : Marks l} {a : Park l}
    {E : ES} {A : Block} {C K : ℕ} (park : ParkOK s m a E A C K) (i : Fin l) :
    JobEnds (joint a i) (m.Z i) (a.mouth i) := by
  intro e he
  rcases mem_union.mp he with hn | hf
  · induction e using Sym2.ind with | _ x y =>
      exact ⟨x, park.nearEnds i (left_v hn), y, mem_union_left _ (park.nearEnds i (right_v hn)), rfl⟩
  · obtain ⟨x,hx,y,hy,he⟩ := park.farEnds i e hf
    exact ⟨x,hx,y,mem_union_right _ hy,he⟩

private lemma mouth_bill {l b : ℕ} {s : Scales l b} {m : Marks l} {a : Park l}
    {E : ES} {A : Block} {C K : ℕ} (park : ParkOK s m a E A C K) :
    ∑ i, (a.mouth i).card ≤ A.card := by
  rw [← card_biUnion (s := univ) (by simpa only [coe_univ] using park.mouthDis)]
  exact card_le_card (biUnion_subset.mpr fun i _ => park.mouthSub i)

end EG184.Batching

namespace EG184
open Finset Batching

/-- The batch stage, needing only separation of the scale prices. -/
theorem makeBatch_of_sep : ScaleSep → MakeBatch := by
  classical
  intro sep l b s m a E A C K hb hs hA hm park
  let X := cutSet s m a A
  let H (i : Fin l) := ordinary (joint a i) (X i)
  let D (i : Fin l) := deferred (joint a i) (X i)
  have hjE (i : Fin l) : joint a i ⊆ E := ((joint_subset_all a i).trans park.strip.1).trans sdiff_subset
  have hH (i : Fin l) : H i ⊆ joint a i := ordinary_sub ..
  have hD (i : Fin l) : D i ⊆ joint a i := deferred_sub ..
  have hdeg (i : Fin l) : ∀ x ∈ verts (H i), (nb (H i) x).card ≤ (s.p i)^4 / 32 :=
    ordinary_degree ((verts_mono (hjE i)).trans hA) subset_union_right
  choose P pack odd using fun i : Fin l => pack_job (H i) (m.Z i) (a.mouth i)
    (hs.mono ((hH i).trans (hjE i))) (park.sidesDis i) (fun e he => joint_ends park i e (hH i he))
  have colors (i : Fin l) : 3*((s.p i)^4 / 32) < (s.p i)^4 := by
    have := Nat.pow_pos ((by omega : 0 < b).trans_le (s.low i)) (n := 4); omega
  choose f col using fun i : Fin l => color_paths (colors i) (pack i).sub (pack i).dis
    (fun q hq => ((pack i).shape q hq).short) (hdeg i)
  let d : Batch s := {cls := fun u => f u.1 u.2, defer := D, cover := X}
  have bsub (i : Fin l) (j : Fin ((s.p i)^4)) : d.body ⟨i,j⟩ ⊆ pathBody (P i) :=
    biUnion_subset.mpr fun q hq => subset_biUnion_of_mem Path.edges ((col i).sub j hq)
  have pbsub (i : Fin l) : pathBody (P i) ⊆ joint a i := (pack i).sub.trans (hH i)
  have body_eq : d.allBody = univ.biUnion (fun i => pathBody (P i)) := by
    ext e; constructor
    · intro he; obtain ⟨⟨i,j⟩, _, he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨i,mem_univ _,bsub i j he⟩
    · intro he; obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      rw [← (col i).union_eq] at hi
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨⟨i,j⟩, mem_univ _, hj⟩
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cutSet_sub hm, ?_, cutSet_size sep hb hm park, ?_⟩
  · have localStrip (i : Fin l) : Strip (joint a i) (pathBody (P i) ∪ D i) (a.mouth i).card := by
      refine ⟨union_subset (pbsub i) (hD i), ?_⟩
      have eq : joint a i \ (pathBody (P i) ∪ D i) = H i \ pathBody (P i) := by
        ext e; simp only [H, ordinary, D, mem_sdiff, mem_union]; tauto
      rw [eq]; exact (Pay.singles _).mono (odd i)
    have strips := Thin.strip_union_family (J := univ) (by simpa only [coe_univ] using joint_dis park)
      (fun i _ => localStrip i)
    rw [joint_union, biUnion_union, ← body_eq] at strips
    exact Thin.strip_le strips (mouth_bill park)
  · rw [body_eq]
    apply disjoint_left.mpr; intro e he he'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he; obtain ⟨j,_,hj⟩ := mem_biUnion.mp he'
    by_cases hij : i = j
    · subst j; exact (mem_sdiff.mp ((pack i).sub hi)).2 hj
    · exact disjoint_left.mp (joint_dis park (Set.mem_univ _) (Set.mem_univ _) hij) (pbsub i hi) (hD j hj)
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ hne
    by_cases hij : i = j
    · subst j
      exact (col i).distinct (Set.mem_univ _) (Set.mem_univ _) (fun eq => hne (congrArg (Sigma.mk i) eq))
    · exact (joint_dis park (Set.mem_univ _) (Set.mem_univ _) hij).mono
        ((bsub i u).trans (pbsub i)) ((bsub j v).trans (pbsub j))
  · intro i; change (∑ j, (f i j).card) ≤ _
    rw [(col i).total]
    exact ((pack i).card_le.trans (card_le_card (hH i))).trans (joint_size park i)
  · intro u q hq; exact ((pack u.1).shape q ((col u.1).sub u.2 hq)).short
  · intro u; exact (col u.1).separate u.2
  · intro u; exact biUnion_subset.mpr (fun q hq => ((pack u.1).shape q ((col u.1).sub u.2 hq)).ends)
  · intro u
    apply (ordinary_avoids (joint a u.1) (X u.1)).mono _ subset_union_left
    intro x hx
    obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
    exact verts_mono ((subset_biUnion_of_mem Path.edges ((col u.1).sub u.2 hq)).trans (pack u.1).sub)
      (Kernel.verts_on_path q (List.mem_toFinset.mp hx))
  · intro i; exact deferred_cover (joint a i) (X i)
  · intro i; exact (card_le_card (hD i)).trans (joint_size park i)

end EG184
