import Submission.Light.PLGlue
import Submission.Light.PLTint

/-! # Joining a restored branch to disjoint exterior pages at actual connectors -/
namespace PP.PL
open Finset
noncomputable section
open Classical

variable {V : Type} {t : ℕ}

def Honest (A : Finset Pos) (f : Fin t → Pos → V) := ∀ i j, ∀ x∈A, ∀ y∈A,
  f i x=f j y ↔ x=y ∧ (i=j ∨ x.Root)

def join (A : Finset Pos) (f g : Fin t → Pos → V) (i : Fin t) (x : Pos) := if x∈A then f i x else g i x

/-- Gluing disjoint outside subpages, or adjoining the shared interior-root list X.
Cross-lane as well as same-lane disjointness of the two image sets is required. -/
theorem honest_join {A B : Finset Pos} {f g : Fin t → Pos → V}
    (ha : Honest A f) (hb : Honest B g) (hd : Disjoint A B)
    (hne : ∀ i j, ∀ x∈A, ∀ y∈B, f i x≠g j y) : Honest (A∪B) (join A f g) := by
  have nr x (hx : x∈B) : x∉A := fun h => disjoint_left.mp hd h hx
  intro i j x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · simpa only [join,if_pos hx,if_pos hy] using ha i j x hx y hy
  · have h : x≠y := fun he => nr y hy (he ▸ hx)
    simp [join,hx,nr y hy,h,hne i j x hx y hy]
  · have h : x≠y := fun he => nr x hx (he ▸ hy)
    simp [join,nr x hx,hy,h,(hne j i y hy x hx).symm]
  · simpa only [join,if_neg (nr x hx),if_neg (nr y hy)] using hb i j x hx y hy

theorem honest_roots {X : Finset Pos} {v : Pos → V} (hx : ∀ x∈X, x.Root)
    (h : Set.InjOn v X) : Honest X (fun (_ : Fin t) => v) :=
  fun _ _ x hp _ hq => ⟨fun e => ⟨h hp hq e,Or.inr (hx _ hp)⟩,fun hh => congrArg v hh.1⟩

/-- `A` contains all exterior vertices and the list X of true branch roots.
`M` is the *restored* branch, so A∩M consists only of the intended
junctions and roots. The arbitrary avoiding realization only has to describe M,
not an already glued full page. -/
theorem graft {T : Page} (hk : 0<T.k) {G : SimpleGraph V} {col : V → Bool} {b : Bool}
    (hc : Proper G col) (A M : Finset Pos) (val : Fin t → Pos → V) (hA : Honest A val)
    (cover : T.vertices ⊆ A∪M) (root : ∀ p∈T.vertices, p.Root → p∈A)
    (pin : ∃ p∈T.vertices, p∈A ∧ ∀ i, col (val i p)=flipN (depth T p) b)
    (restore : ∀ (i : Fin t) (F : Finset V), F.card ≤ t*(A.card+T.vertices.card)+A.card →
      ∃ g : Pos → V, Set.InjOn g M ∧ (∀ x∈M, x∈A → g x=val i x) ∧
      (∀ x∈M, x∉A → g x∉F) ∧ ∀ e∈T.edges,
        (e.1∈A ∧ e.2∈A ∧ G.Adj (val i e.1) (val i e.2)) ∨ (e.1∈M ∧ e.2∈M ∧ G.Adj (g e.1) (g e.2))) :
    Oriented T t G col b := by
  apply assemble A val root hA
  intro i F hF
  obtain ⟨g,hg,agree,fresh,edges⟩ := restore i (F ∪ A.image (val i))
    ((card_union_le ..).trans (Nat.add_le_add hF card_image_le))
  let f x := if x∈A then val i x else g x
  have hfix (x) (hx : x∈A) : f x=val i x := if_pos hx
  have hmid (x) (hx : x∈M) : f x=g x := by by_cases ha : x∈A <;> simp [f,ha,agree x hx]
  have hfree (x) (hx : x∈T.vertices) (hn : x∉A) : x∈M := (mem_union.mp (cover hx)).resolve_left hn
  have hfresh (x) (hx : x∈T.vertices) (hn : x∉A) : g x∉F ∧ g x∉A.image (val i) :=
    not_or.mp ((not_congr mem_union).mp (fresh x (hfree _ hx hn) hn))
  have he (e) (hh : e∈T.edges) : G.Adj (f e.1) (f e.2) := by
    rcases edges e hh with ⟨ha,hb,h⟩|⟨ha,hb,h⟩
    · rwa [hfix _ ha,hfix _ hb]
    · rwa [hmid _ ha,hmid _ hb]
  obtain ⟨p,hp,hpA,side⟩ := pin
  refine ⟨f,he,orient_at_pin hk hc he hp ((congrArg col (hfix p hpA)).trans (side i)),?_,hfix,?_⟩
  · intro x hx y hy eq
    by_cases a : x∈A <;> by_cases d : y∈A
    · rw [hfix _ a,hfix _ d] at eq; exact ((hA i i _ a _ d).mp eq).1
    · rw [hfix _ a,hmid _ (hfree _ hy d)] at eq
      exact ((hfresh _ hy d).2 (eq ▸ mem_image_of_mem (val i) a)).elim
    · rw [hmid _ (hfree _ hx a),hfix _ d] at eq
      exact ((hfresh _ hx a).2 (eq ▸ mem_image_of_mem (val i) d)).elim
    · rw [hmid _ (hfree _ hx a),hmid _ (hfree _ hy d)] at eq
      exact hg (hfree _ hx a) (hfree _ hy d) eq
  · intro x hx hn; rw [hmid _ (hfree _ hx hn)]; exact (hfresh _ hx hn).1

end
end PP.PL
