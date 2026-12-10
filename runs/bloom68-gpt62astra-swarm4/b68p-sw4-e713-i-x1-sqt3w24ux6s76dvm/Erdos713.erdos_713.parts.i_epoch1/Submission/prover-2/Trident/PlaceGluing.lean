import Submission.Trident.PlacePack
import Submission.Trident.PlaceBlocks

/-!
# From fresh local placements to an ordinary copy

`PoolCopy` remembers both the preselected red labels and the pool used for blue labels.
No bipartition of the host is assumed. The forbidden set in `copy_of_blocks` counts old
points and old lines together, in the same vertex type of the host.
-/

namespace Trident.Place
open SimpleGraph Finset

variable {V : Type*} {r b p : ℕ} (T : Fan r b p) (G : SimpleGraph V)

/-- A labeled ordinary copy, extending `red` and placing every blue label in `U`. -/
def PoolCopy (red : Fin r ↪ V) (U : Finset V) : Prop :=
  ∃ e : T.graph.Copy G, (∀ i, e (.inl (.inl i)) = red i) ∧ ∀ j, e (.inl (.inr j)) ∈ U

theorem PoolCopy.contains {T : Fan r b p} {G : SimpleGraph V} {red : Fin r ↪ V} {U : Finset V}
    (h : PoolCopy T G red U) : T.graph ⊑ G := ⟨h.choose⟩

variable [Fintype V]

/-- The required incidences within a block and to the fixed reds. -/
structure Fits (red : Fin r ↪ V) (U : Finset V) (q : Block T) (f : Piece T q → V) : Prop where
  blue_mem (j : Blue T q) : f (.inl j) ∈ U
  high_red (z : Center T q) : G.Adj (red (T.owner z.1)) (f (.inr (.inl z)))
  high_blue (z : Center T q) (j : Blue T q) : G.Adj (f (.inl j)) (f (.inr (.inl z)))
  low_mem (a : Lows T q) : f (.inr (.inr a)) ∈ cn G (red a.1) (f (.inl a.2.1))

/-- All non-red incidences are local. There are precisely `card T.Vertex` original labels
available to contribute to the forbidden set throughout the packing induction. -/
theorem copy_of_blocks (red : Fin r ↪ V) (U : Finset V)
    (step : ∀ q (F : Finset V), F.card ≤ Fintype.card T.Vertex →
      ∃ e : Piece T q ↪ V, Fits T G red U q e ∧ ∀ a, e a ∉ F) : PoolCopy T G red U := by
  classical
  let R := univ.map red
  have hc : R.card + Fintype.card (Σ q, Piece T q) = Fintype.card T.Vertex := by
    simpa only [R,card_map,card_univ,Fintype.card_fin] using card_address T
  obtain ⟨e,he,hred⟩ := pack (Piece T) R (Fits T G red U) (fun q F hF => step q F (hc ▸ hF))
  let g : (Fin r ⊕ (Σ q, Piece T q)) ↪ V := ⟨Sum.elim red e,red.injective.sumElim e.injective (by
    intro i a h
    exact hred a (h ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩))⟩
  let f := (address T).toEmbedding.trans g
  have loc (q : Block T) (a : Piece T q) :
      f ((address T).symm (.inr ⟨q,a⟩)) = e ⟨q,a⟩ := by
    change g ((address T) ((address T).symm _)) = _
    rw [Equiv.apply_symm_apply]; rfl
  have blue (q : Block T) (j : Blue T q) : f (.inl (.inr j.1)) = e ⟨q,.inl j⟩ := loc q (.inl j)
  have high (q : Block T) (z : Center T q) : f (.inr (.inl z.1)) = e ⟨q,.inr (.inl z)⟩ := loc q (.inr (.inl z))
  have low (q : Block T) (a : Lows T q) :
      f (.inr (.inr ⟨a.1,a.2.1.1,a.2.2⟩)) = e ⟨q,.inr (.inr a)⟩ := loc q (.inr (.inr a))
  have inc (pt : T.Point) (l : T.Line) (h : T.Inc pt l) : G.Adj (f (.inl pt)) (f (.inr l)) := by
    rcases l with z|⟨i,j,t⟩
    · let c : Center T (.inl z) := ⟨z,rfl⟩
      rw [high _ c]
      rcases pt with i|j
      · change i = T.owner z at h; subst i
        exact (he _).high_red c
      · change j = T.leaf (z,0) ∨ j = T.leaf (z,1) at h
        have hj : group T j = .inl z := by rcases h with rfl|rfl <;> apply group_leaf
        let u : Blue T (.inl z) := ⟨j,hj⟩
        rw [blue _ u]; exact (he _).high_blue c u
    · let u : Blue T (group T j) := ⟨j,rfl⟩
      let a : Lows T (group T j) := ⟨i,u,t⟩
      rw [low _ a]
      have hcn := mem_cn.mp ((he _).low_mem a)
      rcases pt with i'|j'
      · change i' = i at h; subst i'; exact hcn.1
      · change j' = j at h; subst j'; rw [blue _ u]; exact hcn.2
  let c : T.graph.Copy G := ⟨⟨f,by
    rintro (i|j) (i'|j') h
    · exact False.elim h
    · exact inc i j' h
    · exact (inc i' j h).symm
    · exact False.elim h⟩,f.injective⟩
  refine ⟨c,fun _ => rfl,?_⟩
  intro j
  change f (.inl (.inr j)) ∈ U
  let u : Blue T (group T j) := ⟨j,rfl⟩
  rw [blue _ u]; exact (he _).blue_mem u

end Trident.Place
