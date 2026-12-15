import Submission.FromGrid
import Submission.Packing

/-!
# From bundles to copies

The middle paths form the edges of an auxiliary graph. A copy of the
unstretched power there lifts to a copy of the stretched power.
-/

namespace Erdos571.Bundle
open Finset SimpleGraph Function
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {a b : V} {s : Finset (ℕ → V)} {k : ℕ}

def hubs (k : ℕ) (s : Finset (ℕ → V)) : Finset V :=
  (s.image (fun p => p 1)) ∪ (s.image (fun p => p (k+1)))

lemma at_hub {x : V} (hx : x ∈ hubs k s) :
    ∃ p ∈ s, x = p 1 ∨ x = p (k+1) := by
  rcases mem_union.mp hx with h|h <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  · exact ⟨p,hp,Or.inl rfl⟩
  · exact ⟨p,hp,Or.inr rfl⟩

lemma card_hubs [Fintype V] (r : Bundle G k a b s) (D : ℕ) (hd : ∀ x, #(ng G x) ≤ D) :
    Fintype.card (hubs k s) ≤ 2*D := by
  rw [Fintype.card_coe,hubs,two_mul]
  refine (card_union_le ..).trans (Nat.add_le_add ((ng_mono_to a ?_).trans (hd a))
    ((ng_mono_to b ?_).trans (hd b)))
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [← r.first p hp]
    exact (r.line _ hp).edge 0 (by omega)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [← r.last p hp]
    exact ((r.line _ hp).edge (k+1) (by omega)).symm

def aux (r : Bundle G k a b s) (hk : 0 < k) : SimpleGraph (hubs k s) where
  Adj x y := ∃ p ∈ s, Same x.val y.val (p 1) (p (k+1))
  symm := ⟨by
    rintro x y ⟨p,hp,h⟩
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨p,hp,Or.inr ⟨h2,h1⟩⟩
    · exact ⟨p,hp,Or.inl ⟨h2,h1⟩⟩⟩
  loopless := ⟨by
    rintro x ⟨p,hp,h⟩
    apply (r.line _ hp).ne (show 1 < k+1 by omega) (by omega)
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact h1.symm.trans h2
    · exact h2.symm.trans h1⟩

lemma card_aux (r : Bundle G k a b s) (hk : 0 < k) : #s ≤ ec (r.aux hk) := by
  let f (p : s) : hubs k s := ⟨p.val 1,mem_union.mpr (.inl (mem_image_of_mem _ p.property))⟩
  let g (p : s) : hubs k s := ⟨p.val (k+1),mem_union.mpr (.inr (mem_image_of_mem _ p.property))⟩
  rw [← card_attach]
  apply le_ec _ f g
  · exact fun p _ => ⟨p.val,p.property,.inl ⟨rfl,rfl⟩⟩
  · intro p _ q _ ef eg
    exact Subtype.ext (r.unique _ p.property _ q.property (congrArg Subtype.val ef)
      (congrArg Subtype.val eg))

def side {k : ℕ} {s : Finset (ℕ → V)} (x : hubs k s) : Bool :=
  if x.val ∈ s.image (fun p => p 1) then false else true

lemma sideL {x : hubs k s} {p : ℕ → V} (hp : p ∈ s) (he : x.val = p 1) : side x = false :=
  if_pos (mem_image.mpr ⟨p,hp,he.symm⟩)

lemma sideR (r : Bundle G k a b s) (hk : 0 < k) {x : hubs k s} {p : ℕ → V}
    (hp : p ∈ s) (he : x.val = p (k+1)) : side x = true := by
  apply if_neg
  intro h
  obtain ⟨q,hq,he'⟩ := mem_image.mp h
  have := r.separate _ hq _ hp 1 (k+1) (by omega) (by omega) (he'.trans he)
  omega

lemma diff (r : Bundle G k a b s) {hk : 0 < k} {x y : hubs k s}
    (h : (r.aux hk).Adj x y) : side x ≠ side y := by
  obtain ⟨p,hp,⟨e,f⟩|⟨e,f⟩⟩ := h
  · rw [sideL hp e,r.sideR hk hp f]; decide
  · rw [sideL hp f,r.sideR hk hp e]; decide

lemma join (r : Bundle G k a b s) (hk : 0 < k) (x : hubs k s) :
    G.Adj (poles a b (side x)) x.val := by
  obtain ⟨p,hp,e|e⟩ := at_hub x.property
  · rw [sideL hp e,e]
    change G.Adj a (p 1)
    rw [← r.first _ hp]
    exact (r.line _ hp).edge 0 (by omega)
  · rw [r.sideR hk hp e,e]
    change G.Adj b (p (k+1))
    rw [← r.last _ hp]
    exact ((r.line _ hp).edge (k+1) (by omega)).symm

lemma misses (r : Bundle G k a b s) (c : Bool) (x : hubs k s) : poles a b c ≠ x.val := by
  obtain ⟨p,hp,e|e⟩ := at_hub x.property <;> rw [e, ← r.first p hp, ← r.last p hp] <;>
    cases c
  · exact (r.line _ hp).ne (by omega) (by omega)
  · exact ((r.line _ hp).ne (by omega) (by omega)).symm
  · exact (r.line _ hp).ne (by omega) (by omega)
  · exact ((r.line _ hp).ne (by omega) (by omega)).symm

/-- Interior indices of a middle path in the original row, in either direction. -/
def offset (k : ℕ) (c : Bool) (i : ℕ) := if c then k-i+1 else i+1

lemma offset_inner (c : Bool) {i : ℕ} (hi : 0 < i) (hit : i < k) :
    2 ≤ offset k c i ∧ offset k c i ≤ k := by
  unfold offset
  split <;> omega

lemma routed (r : Bundle G k a b s) {p : ℕ → V} (hp : p ∈ s) (c : Bool) :
    Line G k (p ∘ offset k c) := by
  have h : Line G k (fun i => p (i+1)) := by
    constructor
    · intro i hi
      exact (r.line _ hp).edge (i+1) (by omega)
    · intro i j hi hj e
      exact Nat.succ.inj ((r.line _ hp).inj (i+1) (j+1) (by omega) (by omega) e)
  cases c
  · exact h
  · exact h.rev

lemma route_ends {x y : V} {p : ℕ → V} (h : Same x y (p 1) (p (k+1))) :
    ∃ c : Bool, p (offset k c 0) = x ∧ p (offset k c k) = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨false,rfl,rfl⟩
  · exact ⟨true,by simp [offset]⟩

lemma interior_poles (r : Bundle G k a b s) {p : ℕ → V} (hp : p ∈ s) {i : ℕ}
    (hi : 2 ≤ i) (hie : i ≤ k) (c : Bool) : p i ≠ poles a b c := by
  rw [← r.first _ hp, ← r.last _ hp]
  cases c
  · exact ((r.line _ hp).ne (show 0 < i by omega) (by omega)).symm
  · exact (r.line _ hp).ne (show i < k+2 by omega) le_rfl

lemma interior_hubs (r : Bundle G k a b s) {p : ℕ → V} (hp : p ∈ s) {i : ℕ}
    (hi : 2 ≤ i) (hie : i ≤ k) (x : hubs k s) : p i ≠ x.val := by
  intro e
  obtain ⟨q,hq,e'|e'⟩ := at_hub x.property
  · have := r.separate _ hp _ hq i 1 (by omega) (by omega) (e.trans e')
    omega
  · have := r.separate _ hp _ hq i (k+1) (by omega) (by omega) (e.trans e')
    omega

/-- Equality of rows for two auxiliary edges implies equality of the underlying
unordered edges. -/
lemma same_of_same {x y v w u t : V} (h : Same x y u t) (g : Same v w u t) : Same x y v w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Same]

theorem copy {P : Tile} {p l : ℕ} (r : Bundle G (l+1) a b s) (hp : 0 < p)
    (ho : P.Occurs p (r.aux (Nat.succ_pos _))) : (P.stretch l).Occurs p G := by
  obtain ⟨g,hg,had⟩ := ho
  let f (x : P.Vert p) := (g x).val
  have hf : Injective f := fun _ _ h => hg (Subtype.ext h)
  have hab : a ≠ b := by
    obtain ⟨q,hq,_⟩ := at_hub (g (.inl P.root)).property
    rw [← r.first q hq, ← r.last q hq]
    exact (r.line _ hq).ne (by omega) le_rfl
  obtain ⟨σ,hσ,hmatch⟩ := P.color_match hp (side ∘ g) (fun d => r.diff (had d))
  have sites : Sites P p G (poles a b ∘ σ) f := by
    refine ⟨(poles_inj hab).comp hσ,hf,fun c x => r.misses (σ c) (g x),?_⟩
    intro x
    change G.Adj (poles a b (σ (P.color x))) (g x).val
    rw [← hmatch]
    exact r.join (Nat.succ_pos _) (g x)
  change ∀ d, ∃ q ∈ s, Same (f (P.src d)) (f (P.dst d)) (q 1) (q (l+1+1)) at had
  choose row hrow hr using had
  choose c hc using fun d => route_ends (k := l+1) (hr d)
  let w (d : P.Edge p) := row d ∘ offset (l+1) (c d)
  apply Drawing.occurs (w := w) (a := poles a b ∘ σ) (f := f)
  refine ⟨sites,fun d => r.routed (hrow d) (c d),fun d => (hc d).1,fun d => (hc d).2,
    ?_,?_,?_⟩
  · intro d i hi hil u
    obtain ⟨h1,h2⟩ := offset_inner (c d) hi hil
    exact r.interior_poles (hrow d) h1 h2 (σ u)
  · intro d i hi hil x
    obtain ⟨h1,h2⟩ := offset_inner (c d) hi hil
    exact r.interior_hubs (hrow d) h1 h2 (g x)
  · intro d e i j hi hil hj hjl eq
    obtain ⟨h1,h2⟩ := offset_inner (c d) hi hil
    obtain ⟨h3,h4⟩ := offset_inner (c e) hj hjl
    let v := offset (l+1) (c d) i
    let u := offset (l+1) (c e) j
    have eq' : row d v = row e u := eq
    have epos := r.separate _ (hrow d) _ (hrow e) v u (h2.trans (by omega)) (h4.trans (by omega)) eq'
    rw [← epos] at eq'
    have er := r.privateV _ (hrow d) _ (hrow e) v h1 h2 eq'
    have ed := hr d
    rw [er] at ed
    exact P.edge_uniq d e (Same.of_map hf (same_of_same ed (hr e)))

end
end Erdos571.Bundle
