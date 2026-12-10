import Submission.Graph.FoldData
import Submission.Graph.ExpanderFamily

/-! # Pulling apart a quotient partition

A visit has an arrival port and a departure port. `spans x vs y` retains just
forward edges: the gaps at the visits are *not* edges. Cutting the cycle at
one visit lets us lift an ordinary list by induction, without cyclic indices.
-/

namespace CyclePartition.FoldLift

open Finset Routes Expander

structure Visit where
  x : ℕ
  y : ℕ
  deriving DecidableEq

def Visit.label (f : ℕ → ℕ) (v : Visit) := f v.x

def spans (x : ℕ) : List Visit → ℕ → Edges
  | [], y => {s(x,y)}
  | v :: vs, y => insert s(x,v.x) (spans v.y vs y)

/-- An original edge or a cyclic list of pairs of ports. -/
inductive Piece
  | single (e : Sym2 ℕ)
  | cycle (first : Visit) (rest : List Visit)

def Piece.edges : Piece → Edges
  | .single e => {e}
  | .cycle a vs => spans a.y vs a.x

def Piece.turns : Piece → List Visit
  | .single _ => []
  | .cycle a vs => a :: vs

structure Good (f : ℕ → ℕ) (c : Piece) : Prop where
  distinct : (c.turns.map (Visit.label f)).Nodup
  same : ∀ v ∈ c.turns, f v.x = f v.y
  long : match c with | .single _ => True | .cycle _ vs => 2 ≤ vs.length

private theorem orient {f : ℕ → ℕ} {F : Edges} {a b : ℕ}
    (h : s(a,b) ∈ F.image (Sym2.map f)) : ∃ x y, s(x,y) ∈ F ∧ f x = a ∧ f y = b := by
  obtain ⟨x, y, he, hxy⟩ := Sym2.exists.mp (mem_image.mp h)
  rcases Sym2.eq_iff.mp hxy with h | h
  · exact ⟨x,y,he,h⟩
  · exact ⟨y,x,Sym2.eq_swap ▸ he,h.2,h.1⟩

/-- Pull the directed links back to real edges. There is no port equality
assumption at a turn, only equality of the two images. -/
private theorem lift_chain {f : ℕ → ℕ} {F : Edges} (a : ℕ) (l : List ℕ) (b : ℕ)
    (hs : pathEdges (a :: (l ++ [b])) ⊆ F.image (Sym2.map f)) :
    ∃ x vs y, f x = a ∧ f y = b ∧ vs.map (Visit.label f) = l ∧
      (∀ v ∈ vs, f v.x = f v.y) ∧ spans x vs y ⊆ F ∧
      (spans x vs y).image (Sym2.map f) = pathEdges (a :: (l ++ [b])) := by
  induction l generalizing a with
  | nil =>
    obtain ⟨x,y,hxy,hx,hy⟩ := orient (hs (show s(a,b) ∈ _ by simp [pathEdges]))
    exact ⟨x,[],y,hx,hy,rfl,by simp, singleton_subset_iff.mpr hxy, by simp [spans,pathEdges,hx,hy]⟩
  | cons q l ih =>
    have he : pathEdges (a :: ((q :: l) ++ [b])) = insert s(a,q) (pathEdges (q :: (l ++ [b]))) := by
      simp [pathEdges]
    rw [he] at hs
    obtain ⟨x,u,hxu,hx,hu⟩ := orient (hs (mem_insert_self ..))
    obtain ⟨w,vs,y,hw,hy,hl,hv,hF,hE⟩ := ih q ((subset_insert ..).trans hs)
    refine ⟨x,⟨u,w⟩ :: vs,y,hx,hy,by simp [Visit.label, hu, ← hl], ?_,
      insert_subset hxu hF, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨hu.trans hw.symm, hv⟩
    · simp only [spans, image_insert, Sym2.map_mk, hx, hu, he, hE]

private theorem lift_piece {f : ℕ → ℕ} {F P : Edges} (h : Legal P)
    (hs : P ⊆ F.image (Sym2.map f)) :
    ∃ c, Good f c ∧ c.edges ⊆ F ∧ c.edges.image (Sym2.map f) = P := by
  rcases h with h | ⟨a,l,hn,hlen,rfl⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp h
    obtain ⟨r,hr,he⟩ := mem_image.mp (hs (mem_singleton_self e))
    exact ⟨.single r, ⟨.nil,by simp [Piece.turns], trivial⟩,
      singleton_subset_iff.mpr hr, by simp [Piece.edges, he]⟩
  · obtain ⟨x,vs,y,hx,hy,hl,hv,hF,hE⟩ := lift_chain a l a hs
    refine ⟨.cycle ⟨y,x⟩ vs, ⟨?_, List.forall_mem_cons.mpr ⟨hy.trans hx.symm, hv⟩, ?_⟩, hF, hE⟩
    · change (f y :: vs.map (Visit.label f)).Nodup
      rwa [hy, hl]
    · change 2 ≤ vs.length
      simpa only [← hl, List.length_map] using hlen

private theorem lift_list {f : ℕ → ℕ} {F : Edges} (ps : List Edges)
    (hl : ∀ P ∈ ps, Legal P) (hs : ∀ P ∈ ps, P ⊆ F.image (Sym2.map f)) :
    ∃ cs : List Piece, (∀ c ∈ cs, Good f c ∧ c.edges ⊆ F) ∧
      cs.map (fun c => c.edges.image (Sym2.map f)) = ps := by
  induction ps with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons P ps ih =>
    obtain ⟨c,hc,hs',he⟩ := lift_piece (hl P (.head _)) (hs P (.head _))
    obtain ⟨cs,hcs,hmap⟩ := ih (fun p hp => hl p (.tail _ hp)) (fun p hp => hs p (.tail _ hp))
    exact ⟨c :: cs, List.forall_mem_cons.mpr ⟨⟨hc,hs'⟩,hcs⟩, by simp [he,hmap]⟩

/-- Edge injectivity ensures that pulling back the quotient partition uses
*all* of `F`, not merely one representative for each occurrence. -/
theorem prepare {S Q F f d j} (fold : FoldMap S Q F f d) (h : Bound (F.image (Sym2.map f)) j) :
    ∃ cs : List Piece, (∀ c ∈ cs, Good f c ∧ c.edges ⊆ F) ∧
      (cs.Pairwise fun a b => Disjoint a.edges b.edges) ∧ gather Piece.edges cs = F ∧ cs.length ≤ j := by
  obtain ⟨ps,hsp,hleg,hlen⟩ := h
  obtain ⟨cs,hcs,he⟩ := lift_list ps hleg fun P hP e hep => (hsp.2 e).mpr ⟨P,hP,hep⟩
  rw [← he] at hsp hlen
  refine ⟨cs,hcs,?_,?_,by simpa only [List.length_map] using hlen⟩
  · apply (List.pairwise_map.mp hsp.1).imp
    exact fun {a b} hd => disjoint_left.mpr fun {e} ha hb =>
      disjoint_left.mp hd (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  · apply Subset.antisymm
    · intro e he'
      obtain ⟨c,hc,hmem⟩ := mem_gather.mp he'
      exact (hcs c hc).2 hmem
    · intro e hF
      obtain ⟨_,hP,hmem⟩ := (hsp.2 _).mp (mem_image_of_mem (Sym2.map f) hF)
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hP
      obtain ⟨r,hr,he'⟩ := mem_image.mp hmem
      have hEq : r = e := fold.edgeInj ((hcs c hc).2 hr) hF he'
      exact mem_gather.mpr ⟨c,hc,hEq ▸ hr⟩

/-- An incidence witness, used for charging each split port. -/
def HitsEdge (E : Edges) (x : ℕ) := ∃ e ∈ E, x ∈ e

private theorem HitsEdge.mono {A B : Edges} {x : ℕ} (h : HitsEdge A x) (hs : A ⊆ B) : HitsEdge B x :=
  let ⟨e,he,hx⟩ := h; ⟨e,hs he,hx⟩

private theorem spans_hits (x : ℕ) (vs : List Visit) (y : ℕ) :
    HitsEdge (spans x vs y) x ∧ HitsEdge (spans x vs y) y ∧
      ∀ v ∈ vs, HitsEdge (spans x vs y) v.x ∧ HitsEdge (spans x vs y) v.y := by
  induction vs generalizing x with
  | nil => exact ⟨⟨_, mem_singleton_self _, Sym2.mem_mk_left ..⟩,
      ⟨_, mem_singleton_self _, Sym2.mem_mk_right ..⟩, by simp⟩
  | cons v vs ih =>
    obtain ⟨h₁,h₂,hvs⟩ := ih v.y
    have sub : spans v.y vs y ⊆ spans x (v :: vs) y := subset_insert ..
    exact ⟨⟨_,mem_insert_self ..,Sym2.mem_mk_left ..⟩, h₂.mono sub, List.forall_mem_cons.mpr
      ⟨⟨⟨_,mem_insert_self ..,Sym2.mem_mk_right ..⟩, h₁.mono sub⟩,
       fun c hc => ⟨((hvs c hc).1).mono sub, ((hvs c hc).2).mono sub⟩⟩⟩

theorem Piece.hits (c : Piece) (v : Visit) (hv : v ∈ c.turns) : HitsEdge c.edges v.x ∧ HitsEdge c.edges v.y := by
  cases c with
  | single => simp [Piece.turns] at hv
  | cycle a vs =>
    obtain ⟨hx,hy,hrest⟩ := spans_hits a.y vs a.x
    exact List.forall_mem_cons.mpr ⟨⟨hy,hx⟩,hrest⟩ v hv

/-- Both ports are in the host; if a splice is needed both are in the part. -/
theorem Good.ports {S Q F f d c} (h : Good f c) (fold : FoldMap S Q F f d) (sub : c.edges ⊆ F)
    {v : Visit} (hv : v ∈ c.turns) :
    v.x ∈ S ∧ v.y ∈ S ∧ (v.x ≠ v.y → v.x ∈ Q ∧ v.y ∈ Q) := by
  have host {x} (hh : HitsEdge c.edges x) : x ∈ S := by
    obtain ⟨e,he,hm⟩ := hh
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hm
    exact (fold.host (sub he)).2.1
  obtain ⟨ha,hb⟩ := c.hits v hv
  exact ⟨host ha, host hb, fold.fibers _ (host ha) _ (host hb) (h.same v hv)⟩

end CyclePartition.FoldLift
