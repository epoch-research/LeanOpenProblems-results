import Submission.EG.PathPartition
import Submission.EG.PeelingCycles
import Submission.EG.PeelingSpokes

/-! A single pass of the peel: partition the base edges, assign their ends to
reserved spokes, and route the arrivals inside the palette. The output contains
all base edges and spends no edges outside the three specified pools. -/

namespace EG.Peeling
open Finset Selector

theorem disjoint_inside_of_on {U H : Vs} {F E : Ed} (hon : On U F) (hd : Disjoint U H) :
    Disjoint F (inside E H) := by
  refine disjoint_left.mpr fun e he hin => ?_
  obtain ⟨_,x,hx,y,_,rfl⟩ := mem_filter.mp hin
  exact disjoint_left.mp hd (hon x y he).1 hx

/-- Within two disjoint pools `F,G`, only the within-pool comparisons are needed. -/
theorem glue_apart {F G f₁ f₂ g₁ g₂ : Ed} (hd : Disjoint F G)
    (hf₁ : f₁ ⊆ F) (hf₂ : f₂ ⊆ F) (hg₁ : g₁ ⊆ G) (hg₂ : g₂ ⊆ G)
    (hf : Disjoint f₁ f₂) (hg : Disjoint g₁ g₂) : Disjoint (f₁ ∪ g₁) (f₂ ∪ g₂) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hf,hd.mono hf₁ hg₂⟩,
    disjoint_union_right.mpr ⟨hd.symm.mono hg₁ hf₂,hg⟩⟩

/-- Join corresponding members of two edge packings in disjoint pools. -/
private theorem glue_disjoint {I : Finset ℕ} {f g : ℕ → Ed} {F G : Ed}
    (hf : (I : Set ℕ).PairwiseDisjoint f) (hg : (I : Set ℕ).PairwiseDisjoint g)
    (hfsub : ∀ i ∈ I, f i ⊆ F) (hgsub : ∀ i ∈ I, g i ⊆ G) (hd : Disjoint F G) :
    (I : Set ℕ).PairwiseDisjoint (fun i => f i ∪ g i) := by
  intro i hi j hj hij
  exact glue_apart hd (hfsub i hi) (hfsub j hj) (hgsub i hi) (hgsub j hj) (hf hi hj hij) (hg hi hj hij)

/-- Close all edges of `F` via palette `H`. Only the *actually used* spokes
and palette edges are included in `T`, so any unused edges remain available. -/
theorem close_with_palette {V H : Vs} {E F : Ed} {L : ℕ → Vs} {r : ℕ}
    (hon : On (V \ H) F) (hsel : IsSelection (V \ H) H (nbr E V) (fun _ => 2) r L)
    (hroute : Routable H (inside E H) r) (hFS : Disjoint F (selectedEdges (V \ H) L)) :
    ∃ T : Ed, F ⊆ T ∧ T ⊆ F ∪ selectedEdges (V \ H) L ∪ inside E H ∧ Covers T (V \ H).card := by
  obtain ⟨I,x,y,p,hp,hpd,hunion,hcount,hload⟩ := pathPartition_of_on hon
  have ends (i) (hi : i ∈ I) : x i ∈ V \ H ∧ y i ∈ V \ H := by
    obtain ⟨⟨hh,hl,_,hv,_⟩,_⟩ := hp i hi
    exact ⟨hv (List.mem_toFinset.mpr (List.mem_of_head? hh)),
      hv (List.mem_toFinset.mpr (List.mem_of_getLast? hl))⟩
  obtain ⟨a,b,hab,hcap,hsp,hspd⟩ := assign_spokes hsel ends hload
  obtain ⟨q,hq,hqd⟩ := hroute I b a (fun i hi => (hab i hi).symm) (fun v _ => hcap v)
  let S := selectedEdges (V \ H) L
  let sp (i) : Ed := {s(x i,a i), s(y i,b i)}
  let cycle (i) := pedges (p i) ∪ sp i ∪ pedges (q i)
  have hps (i) (hi : i ∈ I) : pedges (p i) ⊆ F := (hp i hi).1.2.2.2.2
  have hqs (i) (hi : i ∈ I) : pedges (q i) ⊆ inside E H := (hq i hi).2.2.2.2
  have hpsp (i) (hi : i ∈ I) : pedges (p i) ∪ sp i ⊆ F ∪ S :=
    union_subset_union (hps i hi) (hsp i hi)
  have hFK : Disjoint F (inside E H) := disjoint_inside_of_on hon sdiff_disjoint
  have hSK : Disjoint S (inside E H) :=
    (hsel.disjoint_inside_palettes (C := ∅) (by simp)).mono_right subset_union_left
  have hdisj : (I : Set ℕ).PairwiseDisjoint cycle := glue_disjoint
    (glue_disjoint hpd hspd hps hsp hFS) hqd hpsp hqs (disjoint_union_left.mpr ⟨hFK,hSK⟩)
  have hpieces (i) (hi : i ∈ I) : Piece (cycle i) :=
    closed_piece sdiff_disjoint (hp i hi).1 (hp i hi).2 (hq i hi)
  refine ⟨I.biUnion cycle,?_,?_,(covers_of_pieces I cycle hpieces hdisj).mono hcount⟩
  · rw [← hunion]
    intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_union_left _ he)⟩
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact union_subset_union (hpsp i hi) (hqs i hi) he

end EG.Peeling
