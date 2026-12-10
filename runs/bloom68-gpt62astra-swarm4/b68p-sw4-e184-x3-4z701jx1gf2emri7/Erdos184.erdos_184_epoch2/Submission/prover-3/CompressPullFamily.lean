import Submission.CompressPullCycle

/-! Assemble the one-cycle lifts and pull back the singleton parts. -/

namespace Erdos184.Local
open Finset
variable {V I : Type*}

namespace Pull

/-- Common bookkeeping for a family of lifted cycles. The incidence charges are
multiset inequalities, so they do not presume that the virtual edges are distinct. -/
structure LiftedCycles (E : Edges V) (W : I → Finset V) (f : V → V) (vss : List (List V)) where
  circuits : List (List (Arc V I))
  isCircuit : ∀ c ∈ circuits, Circuit c
  count_circuits : circuits.length = vss.length
  cycle_projection : circuits.map (fun c => (realTokens c).map (fun a => a.edge.map f)) =
    vss.map cycEdges
  projected : (realTokens circuits.flatten).map (fun a => a.edge.map f) = vss.flatMap cycEdges
  real_mem : ∀ a ∈ realTokens circuits.flatten, a.edge ∈ E
  owned : ∀ a ∈ linkTokens circuits.flatten, OwnedLink W f a
  src_charge : ((linkTokens circuits.flatten).map Arc.src : Multiset V) ≤
    (realTokens circuits.flatten).map Arc.dst
  dst_charge : ((linkTokens circuits.flatten).map Arc.dst : Multiset V) ≤
    (realTokens circuits.flatten).map Arc.src

private theorem liftMany [DecidableEq V] {E : Edges V} {S : Finset V} {W : I → Finset V} {f : V → V}
    (supp : Supported E S) (owner : CommonOwner S W f) (vss : List (List V))
    (proper : ∀ vs ∈ vss, vs.Nodup ∧ 3 ≤ vs.length)
    (edges : ∀ vs ∈ vss, ∀ e ∈ cycEdges vs, e ∈ E.image (Sym2.map f)) :
    Nonempty (LiftedCycles E W f vss) := by
  induction vss with
  | nil => exact ⟨⟨[],by simp,rfl,rfl,rfl,by simp [realTokens],by simp [linkTokens],le_rfl,le_rfl⟩⟩
  | cons vs vss ih =>
    obtain ⟨tail⟩ := ih (fun l h => proper l (.tail _ h)) (fun l h => edges l (.tail _ h))
    obtain ⟨hv,hn⟩ := proper vs (.head _)
    obtain ⟨c,hc,hp,hr,ho,hs,hd⟩ := liftCycle supp owner (fun h => by simp [h] at hn) hv
      (edges vs (.head _))
    refine ⟨⟨c :: tail.circuits, ?_, by simp [tail.count_circuits], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro d h
      exact (List.mem_cons.mp h).elim (fun eq => eq ▸ hc) (tail.isCircuit d)
    · exact congrArg₂ List.cons hp tail.cycle_projection
    · simpa [realTokens] using congrArg₂ (· ++ ·) hp tail.projected
    · intro a ha
      exact (List.mem_append.mp (by simpa [realTokens] using ha :
        a ∈ realTokens c ++ realTokens tail.circuits.flatten)).elim (hr a) (tail.real_mem a)
    · intro a ha
      exact (List.mem_append.mp (by simpa [linkTokens] using ha :
        a ∈ linkTokens c ++ linkTokens tail.circuits.flatten)).elim (ho a) (tail.owned a)
    · simpa [linkTokens,realTokens] using add_le_add hs tail.src_charge
    · simpa [linkTokens,realTokens] using add_le_add hd tail.dst_charge

private theorem sides_mem {α : Type*} {A : Finset α} {m n : Multiset α}
    (h : m + n = A.val) : (∀ e ∈ m, e ∈ A) ∧ ∀ e ∈ n, e ∈ A :=
  ⟨fun _ he => Multiset.mem_of_le (h ▸ Multiset.le_add_right m n) he,
   fun _ he => Multiset.mem_of_le (h ▸ Multiset.le_add_left n m) he⟩

noncomputable def liftCycles [DecidableEq V] {E : Edges V} {S : Finset V} {W : I → Finset V} {f : V → V}
    (supp : Supported E S) (owner : CommonOwner S W f) (p : Packing (E.image (Sym2.map f))) :
    LiftedCycles E W f p.cycles := Classical.choice <|
  liftMany supp owner p.cycles p.proper fun vs h e he =>
    (sides_mem p.eq_edges).1 e (Multiset.mem_coe.mpr <| List.mem_flatMap.mpr ⟨vs,h,he⟩)

/-- Pull back singleton edges by filtering the original edge set. In particular,
this requires neither a distinguished default edge nor a nonempty vertex type. -/
noncomputable def pullSingles [DecidableEq V] (E : Edges V) (f : V → V) (J : Edges V) : Edges V :=
  E.filter (fun e => e.map f ∈ J)

theorem pullSingles_spec [DecidableEq V] {E : Edges V} {f : V → V} {W : I → Finset V}
    (inj : Set.InjOn (Sym2.map f) E) (p : Packing (E.image (Sym2.map f)))
    (q : LiftedCycles E W f p.cycles) :
    (pullSingles E f p.singles).image (Sym2.map f) = p.singles ∧
    (pullSingles E f p.singles).card = p.singles.card ∧
    ((realTokens q.circuits.flatten).map Arc.edge : Multiset _) +
        (pullSingles E f p.singles).val = E.val := by
  classical
  let g := Sym2.map f
  let J := pullSingles E f p.singles
  have sub : J ⊆ E := filter_subset ..
  have injJ : Set.InjOn g J := inj.mono sub
  have hJ : J.image g = p.singles := by
    ext b
    constructor
    · rintro hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp he).2
    · intro hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp ((sides_mem p.eq_edges).2 b hb)
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hb⟩,rfl⟩
  refine ⟨hJ, (card_image_of_injOn injJ).symm.trans (congrArg Finset.card hJ), ?_⟩
  let R : Multiset (Sym2 V) := (realTokens q.circuits.flatten).map Arc.edge
  have proj : R.map g = (p.cycles.flatMap cycEdges : Multiset _) := by
    simpa [R,g,Function.comp_def] using congrArg Multiset.ofList q.projected
  have eq : (R + J.val).map g = (E.image g).val := by
    rw [Multiset.map_add, proj, ← image_val_of_injOn injJ, hJ, p.eq_edges]
  have hn : (R + J.val).Nodup := Multiset.Nodup.of_map g (eq ▸ (E.image g).nodup)
  have le : R + J.val ≤ E.val := (Multiset.le_iff_subset hn).2 <| by
    intro e he
    rcases Multiset.mem_add.mp he with hr | hj
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hr)
      exact q.real_mem a ha
    · exact sub hj
  exact Multiset.eq_of_le_of_card_le le <| by
    have hc := congrArg Multiset.card eq
    rw [Multiset.card_map, ← Finset.card_def, card_image_of_injOn inj] at hc
    exact hc.ge

end Pull
end Erdos184.Local
