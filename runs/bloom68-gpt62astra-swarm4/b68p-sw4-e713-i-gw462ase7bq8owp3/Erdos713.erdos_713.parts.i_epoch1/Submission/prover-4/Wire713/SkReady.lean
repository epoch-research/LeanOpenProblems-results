import Submission.Wire713.Pattern
import Submission.Wire713.CoreReady
import Submission.Wire713.SkReadyAssign
import Submission.Wire713.SkReadyIndex

/-! Embedding the skeleton in a ready pair, with every wire middle on the point shore. -/

namespace Wire713
namespace SkBuild

open Finset SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {r : ℕ}

/-- The original seven tabs, their flag ports, and all middles of flag-to-flag wires. -/
structure Seed (G : SimpleGraph V) (A B : Finset V) (r : ℕ) where
  e : Core r ↪ V
  pt : ∀ i, e (.inl (.inl i)) ∈ A
  star : ∀ p : Flag, e (.inr p) ∈ B ∧ G.Adj (e (.inl (.inl p.1.1))) (e (.inr p))
  wire : ∀ w : OldWire r, ∀ k : Fin r, e (.inl (.inr (w,k))) ∈ A ∧
    G.Adj (e (.inl (.inr (w,k)))) (e (.inr (firstFlag (tip w).1.2))) ∧
    G.Adj (e (.inl (.inr (w,k)))) (e (.inr (tip w)))

theorem seedExists (ready : Clean.Ready G A B r (budget r)) : Nonempty (Seed G A B r) := by
  classical
  obtain ⟨c,l,hc,hl,rich⟩ := ready.stars
  let _ : Nonempty V := ⟨c 0⟩
  let Q (w : OldWire r) (u : Fin r → V) := ∀ k, u k ∈ A ∧
    G.Adj (u k) (l (leaf (firstFlag (tip w).1.2))) ∧ G.Adj (u k) (l (leaf (tip w)))
  have cost : Fintype.card (Points r) ≤ 7 + 16 * r := by
    simp only [Points, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right r (card_old_le r)) 7
  obtain ⟨u,hu,hQ⟩ := extendBlocks c Q (7 + 16*r) cost (by
    intro w S hS
    let p := leaf (firstFlag (tip w).1.2)
    let q := leaf (tip w)
    have hpq : p ≠ q := fun h ↦ tip_ne_first w (leaf.injective h.symm)
    let T := (A ∩ G.neighborFinset (l p)) ∩ G.neighborFinset (l q)
    have hT : 100 + 20*r ≤ T.card := rich p q hpq
    have hdiff := card_le_card_sdiff_add_card (s := T) (t := S)
    have hsize : Fintype.card (Fin r) ≤ (T \ S).card := by rw [Fintype.card_fin]; omega
    obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset hsize
    have hfk (k) := mem_sdiff.mp (hf (Set.mem_range_self k))
    refine ⟨f, fun k ↦ (hfk k).2, ?_⟩
    intro k
    obtain ⟨ht,hq⟩ := mem_inter.mp (hfk k).1
    obtain ⟨ha,hp⟩ := mem_inter.mp ht
    exact ⟨ha, ((G.mem_neighborFinset _ _).mp hp).symm, ((G.mem_neighborFinset _ _).mp hq).symm⟩)
  have huA (z : Points r) : u z ∈ A := by
    rcases z with i | ⟨w,k⟩
    · rw [hu]; exact hc _
    · exact (hQ w k).1
  let e := join u (leaf.trans l) (fun z p h ↦
    Finset.disjoint_left.mp ready.disj (huA z) (h ▸ (hl (leaf p)).1))
  refine ⟨⟨e, fun i ↦ huA (.inl i), ?_, hQ⟩⟩
  intro p
  change l (leaf p) ∈ B ∧ G.Adj (u (.inl p.1.1)) (l (leaf p))
  rw [hu]
  exact hl _

/-- In a fork block, `none` is the new endpoint, and `some k` is the k-th common neighbor. -/
def ForkAt {n : ℕ} (G : SimpleGraph V) (A B : Finset V) (x : V)
    (v : Option (Fin n) → V) : Prop :=
  v none ∈ A ∧ ∀ k, v (some k) ∈ B ∧ G.Adj x (v (some k)) ∧ G.Adj (v none) (v (some k))

omit [Fintype V] in
theorem extendForks {D I : Type*} [Fintype D] [Fintype I] [Nonempty V] {n b : ℕ}
    (seed : D ↪ V) (root : I → V) (hroot : ∀ i, root i ∈ A)
    (cost : Fintype.card (D ⊕ (I × Option (Fin n))) ≤ b)
    (hd : Disjoint A B) (fork : Clean.Forks G A B n b) :
    ∃ e : D ⊕ (I × Option (Fin n)) ↪ V, (∀ d, e (.inl d) = seed d) ∧
      ∀ i, ForkAt G A B (root i) (fun k ↦ e (.inr (i,k))) := by
  apply extendBlocks seed (fun i ↦ ForkAt G A B (root i)) b cost
  intro i S hs
  obtain ⟨y,hy,hyS,_,f,hf⟩ := fork (root i) (hroot i) S hs
  have apart (k) : y ≠ f k := fun h ↦ Finset.disjoint_left.mp hd (h ▸ hy) (hf k).1
  let g : Option (Fin n) ↪ V := ⟨fun o ↦ o.elim y f, by
    rintro (_ | j) (_ | k) he
    · rfl
    · exact (apart k he).elim
    · exact (apart j he.symm).elim
    · exact congrArg some (f.injective he)⟩
  refine ⟨g, ?_, hy, fun k ↦ ⟨(hf k).1, (hf k).2.2⟩⟩
  rintro (_ | k)
  · exact hyS
  · exact (hf k).2.1

end SkBuild

open SkBuild SimpleGraph

/-- A ready pair contains a copy of the entire skeleton; every middle of that
copy lies on the point shore `A`. -/
theorem skReady {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {r : ℕ}
    (hr : 10 ≤ r) (ready : Clean.Ready G A B r (budget r)) :
    ∃ f : (Sk r).Copy G, ∀ m : Mid r, f (.mid m) ∈ A := by
  classical
  obtain ⟨seed⟩ := seedExists ready
  let _ : Nonempty V := ⟨seed.e (.inl (.inl 0))⟩
  -- The point forks grow the remaining tabs and the two guard references of each tab.
  have costRows : Fintype.card (Rows r) ≤ budget r :=
    (Fintype.card_le_of_embedding (Function.Embedding.inl : Rows r ↪ Done r)).trans (cost_done hr)
  obtain ⟨u,hu,row⟩ := extendForks seed.e (fun q : Row r ↦ seed.e (.inl (.inl q.1)))
    (fun q ↦ seed.pt q.1) costRows ready.disj ready.pt
  have href (g : Group r) : u (refName g) ∈ B := by
    rcases g with j | ⟨i,k,z⟩
    · change u (.inl (.inr (firstFlag j))) ∈ B
      rw [hu]; exact (seed.star _).1
    · exact ((row (i,k)).2 z).1
  -- Every reference is now placed. One line fork pays for a remaining port
  -- and all r middles between that port and its reference.
  obtain ⟨v,hv,line⟩ := extendForks u (fun w : NewWire r ↦ u (refName w.1.1))
    (fun w ↦ href w.1.1) (cost_done hr) ready.disj.symm ready.ln
  have wire (m : Mid r) : v (midName m) ∈ A ∧
      G.Adj (v (midName m)) (v (.inl (refName m.1.1))) ∧
      G.Adj (v (midName m)) (v (nextName m.1)) := by
    obtain ⟨w,k⟩ := m
    by_cases ho : IsOld w
    · let a : OldWire r := ⟨w,ho⟩
      simp only [midName, nextName, dif_pos ho, hv]
      rw [old_group a]
      simp only [refName, flagName, oldName, hu]
      exact seed.wire a k
    · simp only [midName, nextName, dif_neg ho, hv]
      have hh := ((line ⟨w,ho⟩).2 k)
      exact ⟨hh.1, hh.2.1.symm, hh.2.2.symm⟩
  let e := (naming hr).toEmbedding.trans v
  refine ⟨skCopy e ?_, fun m ↦ (wire m).1⟩
  intro x y h
  change G.Adj (v (name x)) (v (name y))
  cases h with
  | flag i j hf =>
    let p : Flag := ⟨(i,j),hf⟩
    change G.Adj (v (name (.tab (i,0)))) (v (name (.port (slot r p))))
    rw [name_point, name_slot hr, hv, hv]
    simp only [pointName, flagName, hu]
    exact (seed.star p).2
  | guard0 g =>
    rw [name_point, name_ref, hv, hv]
    simp only [pointName, hu]
    exact ((row (g.1,g.2.1)).2 g.2.2).2.1
  | guardS g =>
    change G.Adj (v (.inl (rowName (g.1,g.2.1)))) (v (.inl (guardName g)))
    simp only [hv]
    exact ((row (g.1,g.2.1)).2 g.2.2).2.2
  | wire0 m => exact (wire m).2.1
  | wireS m => exact (wire m).2.2

end Wire713
