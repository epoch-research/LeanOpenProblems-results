import FormalConjecturesUtil
import Submission.PathPartition.Exchange

/-!
# Filling two path slots at each vertex

Follow unused edges with one active path, using `RootedPath.augment` to move
its root while preserving one reserve path at every vertex. If there is no
unused edge at the current root `x`, finish the active path in a second slot
at `x`. That slot is never needed again: there are no remaining edges at `x`.
-/

namespace ErdosGallaiPathPartition

open SimpleGraph RootedPath

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- `E` is the set of remaining edges, all with endpoints in `S`. In addition
 to the reserve slots at all vertices, only the finishing slots in `S` are
 needed. An insertion decreases `E`; finishing decreases `S`. -/
private theorem consume (E : Finset (Sym2 V)) (S : Finset V) {x : V} (hx : x ∈ S)
    (p : RootedPath G x) (R : ∀ v, RootedPath G v)
    (ha : ∀ u v, s(u,v) ∈ E → G.Adj u v) (hs : ∀ u v, s(u,v) ∈ E → u ∈ S)
    (hd : (p.bag + bags Finset.univ R + E.val).Nodup) :
    ∃ (R' F : ∀ v, RootedPath G v),
      bags Finset.univ R' + bags S F = p.bag + bags Finset.univ R + E.val := by
  classical
  by_cases hstep : ∃ y, s(x,y) ∈ E
  · obtain ⟨y, he⟩ := hstep
    have he' : s(y,x) ∈ E := Sym2.eq_swap ▸ he
    obtain ⟨q, R', hq⟩ := augment (ha y x he') Finset.univ p R (Multiset.nodup_add.mp hd).1
      (fun _ _ ↦ Finset.mem_univ _)
    have hsplit : {s(y,x)} + (E.erase s(y,x)).val = E.val :=
      Multiset.cons_erase he'
    have htotal : q.bag + bags Finset.univ R' + (E.erase s(y,x)).val =
        p.bag + bags Finset.univ R + E.val := by
      rw [hq, add_comm {s(y,x)}, add_assoc, hsplit]
    obtain ⟨R'', F, hF⟩ := consume (E.erase s(y,x)) S (hs y x he') q R'
      (fun u v h ↦ ha u v (Finset.mem_of_mem_erase h))
      (fun u v h ↦ hs u v (Finset.mem_of_mem_erase h)) (htotal.symm ▸ hd)
    exact ⟨R'', F, hF.trans htotal⟩
  · rcases E.eq_empty_or_nonempty with rfl | hE
    · exact ⟨R, Function.update (trivial G) x p, by simp [bags_update hx, add_comm]⟩
    · obtain ⟨y, z, he⟩ := Sym2.exists.mp hE
      have hs' (u v : V) (huv : s(u,v) ∈ E) : u ∈ S.erase x :=
        Finset.mem_erase.mpr ⟨fun h ↦ hstep ⟨v, h ▸ huv⟩, hs u v huv⟩
      rw [add_assoc] at hd
      obtain ⟨R', F, hF⟩ := consume E (S.erase x) (hs' y z he) (trivial G y) R ha hs'
        (by simpa using (Multiset.nodup_add.mp hd).2.1)
      simp only [bag_trivial, zero_add] at hF
      exact ⟨R', Function.update F x p, by rw [bags_update hx, add_left_comm, hF, add_assoc]⟩
termination_by E.card + S.card
decreasing_by
  all_goals
    classical
    first
    | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem he') _
    | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hx) _

open scoped Classical in
/-- Two simple paths rooted at each vertex (possibly trivial), containing
exactly the edges of `G` with no multiplicities. -/
theorem exists_two_rooted_families (G : SimpleGraph V) :
    ∃ (R F : ∀ v, RootedPath G v), bags Finset.univ R + bags Finset.univ F = G.edgeFinset.val := by
  classical
  rcases G.edgeFinset.eq_empty_or_nonempty with he | he
  · exact ⟨trivial G, trivial G, by simp [he]⟩
  · obtain ⟨x, y, hxy⟩ := Sym2.exists.mp he
    obtain ⟨R, F, h⟩ := consume G.edgeFinset Finset.univ (Finset.mem_univ x) (trivial G x)
      (trivial G) (fun _ _ h ↦ (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp h))
      (fun _ _ _ ↦ Finset.mem_univ _) (by simpa using G.edgeFinset.nodup)
    exact ⟨R, F, by simpa using h⟩

end ErdosGallaiPathPartition
