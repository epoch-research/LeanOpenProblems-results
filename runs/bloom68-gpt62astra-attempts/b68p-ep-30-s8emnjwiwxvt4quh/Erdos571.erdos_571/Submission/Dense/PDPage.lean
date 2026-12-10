import Submission.Algebraic.BCRoots

/-! Root labelling for the trimmed attachment. Each old nonroot gains one
edge to a specified new root. The old nonroot type is *unchanged*. -/
namespace PP.PD
open SimpleGraph BC Finset
noncomputable section
open Classical
variable {r R a : ℕ} {Z : Type} (e : Fin r ⊕ Z ≃ Fin R)

/-- Old vertices and new roots, reindexed in the actual `BC.Vertex` type. -/
def old {m : ℕ} : Vertex r m ↪ Vertex R m :=
  (Function.Embedding.inl.trans e.toEmbedding).sumMap (Function.Embedding.refl _)

def fresh {m : ℕ} : Z ↪ Vertex R m := (Function.Embedding.inr.trans e.toEmbedding).trans Function.Embedding.inl

@[simp] theorem old_nonroot (n : Fin a) : old e (.inr n) = .inr n := rfl

theorem old_ne_fresh (v : Vertex r a) (w : Z) : old e v ≠ fresh e w := by
  cases v with
  | inr => exact Sum.inr_ne_inl
  | inl i => exact fun h => Sum.inl_ne_inr (e.injective (Sum.inl.inj h))

def decode {m : ℕ} : Vertex R m → Vertex r m ⊕ Z
  | .inr n => .inl (.inr n)
  | .inl k => (e.symm k).map Sum.inl id

@[simp] theorem decode_old (v : Vertex r a) : decode e (old e v) = .inl v := by
  cases v with
  | inr => rfl
  | inl i => change (e.symm (e (.inl i))).map _ _ = _; simp

@[simp] theorem decode_fresh (z : Z) : decode e (fresh (m:=a) e z) = .inr z := by
  change (e.symm (e (.inr z))).map _ _ = _; simp

theorem cases_vertex (w : Vertex R a) : (∃ v, old e v=w) ∨ ∃ z, fresh e z=w := by
  cases w with
  | inr n => exact Or.inl ⟨.inr n,rfl⟩
  | inl k =>
    obtain ⟨i|z,rfl⟩ := e.surjective k
    exacts [Or.inl ⟨.inl i,rfl⟩,Or.inr ⟨z,rfl⟩]

theorem decode_injective : Function.Injective (decode (m:=a) e) := by
  have inv (w : Vertex R a) : Sum.elim (old e) (fresh e) (decode e w) = w := by
    rcases cases_vertex e w with ⟨v,rfl⟩|⟨z,rfl⟩ <;> simp
  exact Function.LeftInverse.injective inv

variable (z : Fin a → Z)

def extra (n : Fin a) : Sym2 (Vertex R a) := s(.inr n, fresh e (z n))

def step (T : SimpleGraph (Vertex r a)) : SimpleGraph (Vertex R a) :=
  T.map (old e) ⊔ fromEdgeSet (↑(univ.image (extra e z)) : Set _)

theorem extra_injective : Function.Injective (extra e z) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h|h
  · exact Sum.inr.inj h.1
  · exact (Sum.inr_ne_inl h.1).elim

variable (T : SimpleGraph (Vertex r a))

theorem step_edges : (step e z T).edgeFinset = T.edgeFinset.image (Sym2.map (old e)) ∪ univ.image (extra e z) := by
  unfold step
  rw [← Finset.coe_inj]
  simp only [coe_edgeFinset, edgeSet_sup, edgeSet_map, edgeSet_fromEdgeSet, coe_union, coe_image]
  congr 1; ext p
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨n,_,rfl⟩ := h
  exact Sym2.mk_isDiag_iff.not.mpr Sum.inr_ne_inl

theorem step_old {v w : Vertex r a} (h : T.Adj v w) : (step e z T).Adj (old e v) (old e w) :=
  Or.inl (map_adj_apply.mpr h)

theorem step_extra (n : Fin a) : (step e z T).Adj (.inr n) (fresh e (z n)) :=
  Or.inr ⟨mem_image_of_mem _ (mem_univ n),Sum.inr_ne_inl⟩

theorem step_cases {u v : Vertex R a} (h : (step e z T).Adj u v) :
    (∃ x y, T.Adj x y ∧ old e x=u ∧ old e y=v) ∨
    ∃ n : Fin a, (.inr n=u ∧ fresh e (z n)=v) ∨ (.inr n=v ∧ fresh e (z n)=u) := by
  rcases h with h|h
  · exact Or.inl ((map_adj _ _ _ _).mp h)
  · obtain ⟨n,_,hn⟩ := mem_image.mp h.1
    exact Or.inr ⟨n,Sym2.eq_iff.mp hn⟩

/-- Old incident edges are carried injectively. There is exactly one
additional incident edge per tested nonroot, not per old root. -/
theorem incident_step (S : Finset (Fin a)) : incident (step e z T) S =
    (incident T S).image (Sym2.map (old e)) ∪ S.image (extra e z) := by
  have ho (p : Sym2 (Vertex r a)) : (∃ n ∈ S, Sum.inr n ∈ Sym2.map (old e) p) ↔ ∃ n ∈ S, Sum.inr n ∈ p := by
    constructor
    · rintro ⟨n,hn,h⟩; obtain ⟨v,hv,eq⟩ := Sym2.mem_map.mp h
      have hh : old e v=old e (.inr n) := eq
      exact ⟨n,hn,(old e).injective hh ▸ hv⟩
    · rintro ⟨n,hn,h⟩; exact ⟨n,hn,Sym2.mem_map.mpr ⟨_,h,rfl⟩⟩
  have hn (i : Fin a) : (∃ n ∈ S, Sum.inr n ∈ extra e z i) ↔ i ∈ S := by simp [extra,fresh,Sym2.mem_iff]
  simp only [incident,step_edges,filter_union,filter_image,ho,hn,filter_mem_eq_inter,univ_inter]

theorem step_disjoint (A : Finset (Sym2 (Vertex r a))) (S : Finset (Fin a)) :
    Disjoint (A.image (Sym2.map (old e))) (S.image (extra e z)) := by
  rw [Finset.disjoint_left]; intro p hp hs
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp; obtain ⟨n,_,eq⟩ := mem_image.mp hs
  have hm : fresh e (z n) ∈ extra e z n := Sym2.mem_iff.mpr (Or.inr rfl)
  obtain ⟨v,_,hv⟩ := Sym2.mem_map.mp (eq ▸ hm : fresh e (z n) ∈ Sym2.map (old e) q)
  exact old_ne_fresh e v _ hv

theorem step_edge_count : (step e z T).edgeFinset.card=T.edgeFinset.card+a := by
  rw [step_edges,card_union_of_disjoint (step_disjoint ..),card_image_of_injective _ (Sym2.map.injective (old e).injective),
    card_image_of_injective _ (extra_injective ..),card_univ,Fintype.card_fin]

theorem incident_count (S : Finset (Fin a)) : (incident (step e z T) S).card=(incident T S).card+S.card := by
  rw [incident_step,card_union_of_disjoint (step_disjoint ..),card_image_of_injective _ (Sym2.map.injective (old e).injective),
    card_image_of_injective _ (extra_injective ..)]

theorem step_balanced {b : ℕ} (hb : Balanced T b) : Balanced (step e z T) (b+a) := by
  intro S; rw [incident_count,Nat.add_mul,Nat.mul_add]; exact Nat.add_le_add_right (hb S) _

theorem step_connected (hz : Function.Surjective z) (h : T.Connected) : (step e z T).Connected := by
  let f : T →g step e z T := ⟨old e,fun {_ _} => step_old e z T⟩
  obtain ⟨u⟩ := h.nonempty
  apply (connected_iff_exists_forall_reachable _).mpr; refine ⟨old e u,fun w => ?_⟩
  rcases cases_vertex e w with ⟨v,rfl⟩|⟨b,rfl⟩
  · exact (h u v).map f
  · obtain ⟨n,rfl⟩ := hz b
    exact ((h u (.inr n)).map f).trans (step_extra e z T n).reachable

end
end PP.PD
