import Submission.Light.PLGraft
import Submission.Light.PLPositions
import Submission.Light.PLPorts

/-! # Restored interval-piece assembly, including the zero-cut case -/
namespace PP.PL
open Finset
noncomputable section
open Classical

/-- Geometry of the *restored* interval. `X` uses true T positions, not the
possibly shifted reference positions from which their images are prescribed. -/
structure Middle (T : Page) where
  O : Finset Pos
  M : Finset Pos
  X : Finset Pos
  inside : Finset (Pos×Pos)
  outside : Finset (Pos×Pos)
  apart : Disjoint O X
  rootX : ∀ p∈X, p.Root
  pin : Pos
  pinX : pin∈X
  pinT : pin∈T.vertices
  cover : T.vertices⊆O∪M
  allRoot : ∀ p∈T.vertices, p.Root → p∈O∪X
  edges : T.edges⊆outside∪inside
  outer : ∀ e∈outside, e.1∈O ∧ e.2∈O
  inner : ∀ e∈inside, e.1∈M ∧ e.2∈M

variable {T : Page} (D : Middle T) {V : Type} {G : SimpleGraph V} {t : ℕ} {col : V→Bool} {b : Bool}

def Middle.budget (t : ℕ) := t*((D.O∪D.X).card+T.vertices.card)+(D.O∪D.X).card

/-- Outside already realized. `bd` is the value at each actual connector.
Calling Restore only requires internally avoiding a fixed-size list, not
realizing any of the old reference interiors. -/
def Middle.Restores (G : SimpleGraph V) (t : ℕ) (bd xs : Pos→V) :=
  ∀ F : Finset V, F.card ≤ D.budget t → ∃ g : Pos→V, Set.InjOn g D.M ∧
    (∀ x∈D.M, x∈D.O → g x=bd x) ∧ (∀ x∈D.M, x∈D.X → g x=xs x) ∧
    (∀ x∈D.M, x∉D.O → x∉D.X → g x∉F) ∧ ∀ e∈D.inside, G.Adj (g e.1) (g e.2)

/-- The only exterior hypothesis involving more than its own edges and
position-wise honesty is avoidance of the interior root list. -/
theorem Middle.complete (hk : 0<T.k) (hc : Proper G col)
    (xs : Pos→V) (hs : Set.InjOn xs D.X) (hp : col (xs D.pin)=flipN (depth T D.pin) b)
    (f : Fin t→Pos→V) (hf : Honest D.O f)
    (hav : ∀ i x, x∈D.O → f i x ∉ D.X.image xs)
    (ho : ∀ i, ∀ e∈D.outside, G.Adj (f i e.1) (f i e.2))
    (re : ∀ i, D.Restores G t (f i) xs) : Oriented T t G col b := by
  let A := D.O∪D.X
  let val := join D.O f (fun _ => xs)
  have old i x (hx : x∈D.O) : val i x=f i x := if_pos hx
  have newV i x (hx : x∈D.X) : val i x=xs x := if_neg (fun h => disjoint_left.mp D.apart h hx)
  have om (x) (hx : x∈D.O) : x∈A := mem_union_left _ hx
  apply graft hk hc A D.M val
  · exact honest_join hf (honest_roots D.rootX hs) D.apart (fun i _ x hx y hy h => hav i x hx (h ▸ mem_image_of_mem xs hy))
  · intro x hx; rcases mem_union.mp (D.cover hx) with h|h
    · exact mem_union_left _ (om _ h)
    · exact mem_union_right _ h
  · exact D.allRoot
  · exact ⟨D.pin,D.pinT,mem_union_right _ D.pinX,fun i => (congrArg col (newV i _ D.pinX)).trans hp⟩
  intro i F hF
  obtain ⟨g,hinj,hg,hx,hn,he⟩ := re i F hF
  refine ⟨g,hinj,?_,?_,?_⟩
  · intro x hM ha; rcases mem_union.mp ha with h|h
    · exact (hg x hM h).trans (old i x h).symm
    · exact (hx x hM h).trans (newV i x h).symm
  · intro x hM ha; exact hn x hM (fun h => ha (om x h)) (fun h => ha (mem_union_right _ h))
  · intro e hh; rcases mem_union.mp (D.edges hh) with h|h
    · obtain ⟨ha,hb⟩ := D.outer _ h; exact Or.inl ⟨om _ ha,om _ hb,by rw [old _ _ ha,old _ _ hb]; exact ho i e h⟩
    · exact Or.inr ⟨(D.inner _ h).1,(D.inner _ h).2,he e h⟩

/-- A dense no-cut core needs just one reference. The exterior need not be
(or invoke induction at) the whole page. -/
theorem Middle.no_cut (hk : 0<T.k) (hc : Proper G col) (no : D.O=∅) (xs : Pos→V)
    (hs : Set.InjOn xs D.X) (hp : col (xs D.pin)=flipN (depth T D.pin) b)
    (re : D.Restores G t xs xs) : Oriented T t G col b := by
  apply D.complete hk hc xs hs hp (fun _ => xs) (by simp [Honest,no]) (by simp [no]) _ (fun _ => re)
  intro _ e he; have := (D.outer e he).1; simp [no] at this

def Middle.Pair (D : Middle T) (U W : Page) (u v : ℕ) : Prop :=
  D.O=U.vertices∪W.vertices ∧ Disjoint U.vertices W.vertices ∧ D.outside⊆U.edges∪W.edges ∧
    (∀ x∈D.M, x∈D.O → x=.hub u ∨ x=.hub v) ∧ u∈U.hubs ∧ v∈W.hubs

/-- Joined exterior packs selected at a dense relation. Only actual, paired
coordinates are used, not a complete rectangle of arbitrary candidates. -/
theorem Middle.two_cut (hk : 0<T.k) (hc : Proper G col) {U W : Page} {u v : ℕ} (layout : D.Pair U W u v)
    (xs : Pos→V) (hs : Set.InjOn xs D.X) (hp : col (xs D.pin)=flipN (depth T D.pin) b)
    (f g : Fin t→Pos→V) (hf : Fits U t G f) (hg : Fits W t G g)
    (fu : ∀ i x, x∈U.vertices → f i x∉D.X.image xs) (gw : ∀ i x, x∈W.vertices → g i x∉D.X.image xs)
    (fg : ∀ i j, ∀ x∈U.vertices, ∀ y∈W.vertices, f i x≠g j y)
    (re : ∀ i, D.Restores G t (fun p => if p=.hub u then f i (.hub u) else g i (.hub v)) xs) : Oriented T t G col b := by
  obtain ⟨hO,hd,hE,hM,hu,hv⟩ := layout
  let val := join U.vertices f g
  have left i x (hx : x∈U.vertices) : val i x=f i x := if_pos hx
  have right i x (hx : x∈W.vertices) : val i x=g i x := if_neg (fun h => disjoint_left.mp hd h hx)
  have huv : Pos.hub v ≠ .hub u := fun e => disjoint_left.mp hd ((has_hub ..).mpr hu) (e ▸ (has_hub ..).mpr hv)
  apply D.complete hk hc xs hs hp val (hO ▸ honest_join hf.2 hg.2 hd fg)
  · intro i x hx; rw [hO] at hx; rcases mem_union.mp hx with h|h
    · rw [left i x h]; exact fu i x h
    · rw [right i x h]; exact gw i x h
  · intro i e he; rcases mem_union.mp (hE he) with h|h
    · rw [left _ _ (edge_ends h).1,left _ _ (edge_ends h).2]; exact hf.1 i _ h
    · rw [right _ _ (edge_ends h).1,right _ _ (edge_ends h).2]; exact hg.1 i _ h
  · intro i F hF; obtain ⟨a,ha,hcut,hx,hn,he⟩ := re i F hF
    refine ⟨a,ha,?_,hx,hn,he⟩; intro x hh ho; have eq := hcut x hh ho
    rcases hM x hh ho with rfl|rfl
    · simpa [left i _ ((has_hub ..).mpr hu)] using eq
    · simpa [huv,right i _ ((has_hub ..).mpr hv)] using eq

end
end PP.PL
