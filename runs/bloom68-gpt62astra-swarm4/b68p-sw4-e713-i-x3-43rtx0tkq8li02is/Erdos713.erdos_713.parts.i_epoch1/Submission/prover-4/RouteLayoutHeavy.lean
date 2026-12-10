import Submission.RouteLayoutBasic

/-! Large intersections: any dense pivot-star graph of rich pairs supplies an
entire layout. Thus layout-freeness controls rich mass, uniformly in the pivot. -/
namespace Erdos713.Routing.LayoutProof
open Finset
set_option backward.isDefEq.respectTransparency false

structure Env (W : Type*) [Fintype W] [DecidableEq W] where
  H : SimpleGraph W
  X : Finset W
  p : W → W
  U : W → Finset W
  anc : ∀ x ∈ X, H.Adj x (p x)
  near : ∀ x ∈ X, U x ⊆ Nbh H x
  exc : ∀ x ∈ X, p x ∉ U x
  sep : (X : Set W).PairwiseDisjoint (fun x ↦ {x,p x} : W → Finset W)

open Classical in
/-- Pairs in an induced directed relation; loops are included when related. -/
noncomputable def pairs {W : Type*} (S : Finset W) (r : W → W → Prop) :=
  (S ×ˢ S).filter fun e ↦ r e.1 e.2

open Classical in
lemma pair_count {W : Type*} (S : Finset W) (r : W → W → Prop) :
    (pairs S r).card = ∑ y ∈ S, (S.filter fun x ↦ r x y).card := by
  classical
  simp only [pairs, card_eq_sum_ones, sum_filter, sum_product_right]

lemma pairs_mono {W : Type*} {S T : Finset W} (hs : S ⊆ T) (r : W → W → Prop) :
    pairs S r ⊆ pairs T r := by classical exact filter_subset_filter _ (product_subset_product hs hs)

private def encode {A B : Type*} : Spot A B → ((A ⊕ B) × Bool) ⊕ ((A × B) ⊕ Unit)
  | .crow i => .inl (.inl i,false)
  | .arow i => .inl (.inl i,true)
  | .ccol j => .inl (.inr j,false)
  | .acol j => .inl (.inr j,true)
  | .port i j => .inr (.inl (i,j))
  | .pivot => .inr (.inr ())

private lemma encode_inj {A B : Type*} : Function.Injective (@encode A B) := by
  intro s t; cases s <;> cases t <;> simp [encode]

def cutoff (A B : Type*) [Fintype A] [Fintype B] :=
  Fintype.card (A × B) + (2*(Fintype.card A + Fintype.card B)+1)

namespace Env
variable {W : Type*} [Fintype W] [DecidableEq W] (L : Env W)

abbrev Goal (A B : Type*) := Nonempty (Layout A B L.X L.p L.U)
def duo (x : W) : Finset W := {x,L.p x}
def k (x y : W) := (L.U x ∩ L.U y).card
noncomputable def star (S : Finset W) (v : W) := S.filter fun x ↦ v ∈ L.U x

lemma not_duo {x z : W} (hx : x ∈ L.X) (hz : z ∈ L.U x) : z ∉ L.duo x := by
  have h₁ := (mem_Nbh.mp (L.near _ hx hz)).ne.symm
  have h₂ : z ≠ L.p x := fun h ↦ L.exc x hx (h ▸ hz)
  simp [duo,h₁,h₂]

lemma star_sub {S : Finset W} (hS : S ⊆ L.X) (v : W) : L.star S v ⊆ Nbh L.H v := by
  intro x hx
  obtain ⟨hxS,hv⟩ := mem_filter.mp hx
  exact mem_Nbh.mpr (mem_Nbh.mp (L.near _ (hS hxS) hv)).symm

/-- Codegree mass is exactly the number of ordered pairs seen in all pivot stars. -/
lemma stars_mass (S : Finset W) (r : W → W → Prop) :
    (∑ v : W, (pairs (L.star S v) r).card) = ∑ e ∈ pairs S r, L.k e.1 e.2 := by
  classical
  let rel := fun (v : W) (e : W × W) ↦ v ∈ L.U e.1 ∩ L.U e.2
  have above (v : W) : (pairs S r).bipartiteAbove rel v = pairs (L.star S v) r := by
    ext e; simp [pairs,star,bipartiteAbove,rel,and_assoc,and_left_comm,and_comm]
  have below (e : W × W) : univ.bipartiteBelow rel e = L.U e.1 ∩ L.U e.2 := by
    ext v; simp [bipartiteBelow,rel]
  simpa only [above,below,k] using (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := pairs S r) rel)

/-- Count arbitrary collisions by separating bounded codegrees and rich mass. -/
lemma mass_split {S : Finset W} (hS : S ⊆ L.X) (r : W → W → Prop) (K : ℕ) :
    (∑ v : W, (pairs (L.star S v) r).card) ≤ K*(pairs S r).card +
      ∑ v : W, (pairs (L.star L.X v) (fun x y ↦ K ≤ L.k x y)).card := by
  classical
  rw [L.stars_mass,L.stars_mass]
  let rich := fun e : W × W ↦ K ≤ L.k e.1 e.2
  have hs : (pairs S r).filter rich ⊆ pairs L.X (fun x y ↦ K ≤ L.k x y) := by
    intro e he
    obtain ⟨hm,hr⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hm).1
    simpa only [pairs,mem_filter,mem_product] using And.intro (And.intro (hS hx) (hS hy)) hr
  calc
    _ ≤ ∑ e ∈ pairs S r, (K + if rich e then L.k e.1 e.2 else 0) := by
      apply sum_le_sum; intro e _; split_ifs with h
      · omega
      · simpa using le_of_not_ge h
    _ = K*(pairs S r).card + ∑ e ∈ (pairs S r).filter rich, L.k e.1 e.2 := by
      rw [sum_add_distrib,← sum_filter]; simp [mul_comm]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)) _

def name (x : W) (b : Bool) := if b then L.p x else x
lemma name_mem (x : W) (b : Bool) : L.name x b ∈ L.duo x := by cases b <;> simp [duo,name]

/-- Combine two indexed collections of distinct centers. -/
def centers {A B : Type*} (r : A ↪ W) (s : B ↪ W) (h : ∀ i j, r i ≠ s j) : (A ⊕ B) ↪ W :=
  ⟨Sum.elim r s,r.injective.sumElim s.injective h⟩

/-- Common assembler for the two cases. Ports are indexed injectively and avoid
all static pairs; the last separately reserved label is the pivot. -/
lemma assemble {A B : Type*} (q : A ⊕ B ↪ W) (hq : ∀ i, q i ∈ L.X)
    (b : A × B ↪ W) (pivot : W) (left : ∀ i j, b (i,j) ∈ L.U (q (.inl i)))
    (right : ∀ i j, b (i,j) ∈ L.U (q (.inr j))) (pv : ∀ j, pivot ∈ L.U (q (.inr j)))
    (fresh : ∀ ij s, b ij ∉ L.duo (q s)) (pvD : ∀ s, pivot ∉ L.duo (q s))
    (pvB : ∀ ij, b ij ≠ pivot) : L.Goal A B := by
  let f := fun s : (A ⊕ B) × Bool ↦ L.name (q s.1) s.2
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ (eq : L.name (q i) u = L.name (q j) v)
    have hij : i = j := by
      by_contra hn
      exact disjoint_iff_ne.mp (L.sep (hq i) (hq j) (q.injective.ne hn)) _ (L.name_mem ..) _ (L.name_mem ..) eq
    subst j
    have hn := (L.anc _ (hq i)).ne
    cases u <;> cases v <;> simp_all [name,ne_comm]
  let g := Sum.elim (b : A × B → W) (fun _ : Unit ↦ pivot)
  have hg : Function.Injective g := b.injective.sumElim (Function.injective_of_subsingleton _) (fun ij _ ↦ pvB ij)
  have hs : Function.Injective (Sum.elim f g) := hf.sumElim hg (by
    rintro ⟨i,v⟩ (ij|z) h
    · change L.name (q i) v = b ij at h
      exact fresh ij i (h ▸ L.name_mem (q i) v)
    · change L.name (q i) v = pivot at h
      exact pvD i (h ▸ L.name_mem (q i) v))
  let out : Spot A B ↪ W := ⟨(Sum.elim f g) ∘ encode,hs.comp encode_inj⟩
  exact ⟨⟨out,fun i ↦ hq (.inl i),fun j ↦ hq (.inr j),fun _ ↦ rfl,fun _ ↦ rfl,left,right,pv⟩⟩

lemma heavy_rect (A B : Type*) [Fintype A] [Fintype B] {v : W} (q : A ⊕ B ↪ W)
    (hq : ∀ s, q s ∈ L.star L.X v)
    (rich : ∀ i j, cutoff A B ≤ L.k (q (.inl i)) (q (.inr j))) : L.Goal A B := by
  classical
  let Z := insert v (univ.biUnion (fun s : A ⊕ B ↦ L.duo (q s)))
  have hz : Z.card ≤ 2*(Fintype.card A + Fintype.card B)+1 := by
    apply (card_insert_le ..).trans (Nat.add_le_add_right _ 1)
    simpa [mul_comm] using card_biUnion_le_card_mul (univ : Finset (A ⊕ B)) (fun s ↦ L.duo (q s)) 2 (fun _ _ ↦ card_le_two)
  let V := fun ij : A × B ↦ (L.U (q (.inl ij.1)) ∩ L.U (q (.inr ij.2))) \ Z
  have hv (ij : A × B) : Fintype.card (A × B) ≤ (V ij).card := by
    have hc : L.k (q (.inl ij.1)) (q (.inr ij.2)) ≤ (V ij).card + Z.card := card_le_card_sdiff_add_card
    have h := (rich ij.1 ij.2).trans hc
    unfold cutoff at h; omega
  obtain ⟨b,hb,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' V).mp (fun S ↦ by
    rcases S.eq_empty_or_nonempty with h | ⟨ij,hij⟩
    · simp [h]
    · exact (card_le_univ S).trans ((hv ij).trans (card_le_card (fun z hz ↦ mem_biUnion.mpr ⟨ij,hij,hz⟩))))
  refine L.assemble q (fun s ↦ (mem_filter.mp (hq s)).1) ⟨b,hb⟩ v
    (fun i j ↦ (mem_inter.mp (mem_sdiff.mp (mem (i,j))).1).1) (fun i j ↦ (mem_inter.mp (mem_sdiff.mp (mem (i,j))).1).2)
    (fun j ↦ (mem_filter.mp (hq (.inr j))).2) ?_ ?_ ?_
  · intro ij s hh; exact (mem_sdiff.mp (mem ij)).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨s,mem_univ _,hh⟩))
  · intro s; exact L.not_duo (mem_filter.mp (hq s)).1 (mem_filter.mp (hq s)).2
  · intro ij h; change b ij = v at h
    exact (mem_sdiff.mp (mem ij)).2 (h.symm ▸ mem_insert_self ..)

/-- Finite rich-star alternative, with an arbitrary fixed inverse density `E`. -/
lemma heavy_star (A B : Type*) [Fintype A] [Fintype B] {t E : ℕ} (v : W) (ht : 0 < t) (he : 0 < E)
    (hs : (L.star L.X v).card ≤ t) (hR : 4*E*(Fintype.card A + 1) ≤ t)
    (hC : keep E (Fintype.card A)*Fintype.card B ≤ t)
    (edges : t^2 ≤ E*(pairs (L.star L.X v) (fun x y ↦ cutoff A B ≤ L.k x y)).card) : L.Goal A B := by
  classical
  let T := L.star L.X v
  let r := fun x y ↦ cutoff A B ≤ L.k x y
  let N := fun y ↦ T.filter fun x ↦ r x y
  let Good := fun (S : Finset W) y ↦ y ∉ S ∧ ∀ x ∈ S, r x y
  have edge : t^2 ≤ E*∑ y ∈ T, (N y).card := by
    rw [pair_count] at edges
    convert! edges using 1; congr!
  obtain ⟨S,hS,hcard,C,hCT,hsize,hgood⟩ := common_rows T T N Good (Fintype.card A) ht he hs hs
    (fun _ _ ↦ filter_subset ..) edge (by simp [Good]) (by
      intro S _ hSk y _ hg
      refine ⟨insert y S,(Nat.mul_le_mul_left _ ((card_insert_le ..).trans (by omega))).trans hR,?_⟩
      intro x hx hf
      obtain ⟨hxy,hxs⟩ : x ≠ y ∧ x ∉ S := by simpa using hf
      exact ⟨hxs,by simpa [Good,hxy.symm,hg.1] using And.intro (mem_filter.mp hx).2 hg.2⟩)
  obtain ⟨row,hr⟩ := index_set A hcard.ge
  obtain ⟨col,hc⟩ := index_set B (Nat.le_of_mul_le_mul_left (hC.trans hsize) (by unfold keep; positivity))
  let q := centers row col (fun i j h ↦ (hgood _ (hc j)).1 (h ▸ hr i))
  exact L.heavy_rect A B q (by rintro (i|j); exacts [hS (hr i),hCT (hc j)]) (fun i j ↦ (hgood _ (hc j)).2 _ (hr i))

/-- For any requested saving, absence of a layout makes the total rich mass
small at all sufficiently large scales. The threshold is host-independent. -/
lemma rich_bound (A B : Type*) [Fintype A] [Fintype B] (D M : ℕ) :
    ∃ n : ℕ, ∀ d ≥ n, ∀ {W : Type*} [Fintype W] [DecidableEq W] (L : Env W),
      Fintype.card W ≤ 4*d^2 → (∀ x, (Nbh L.H x).card ≤ D*d) → ¬L.Goal A B →
      M * (∑ v : W, (pairs (L.star L.X v) (fun x y ↦ cutoff A B ≤ L.k x y)).card) ≤ d^4 := by
  let G := 4*(D+1)^2
  let E := G*(M+1)
  let a := Fintype.card A
  let b := Fintype.card B
  refine ⟨1+4*E*(a+1)+keep E a*b,?_⟩
  intro d hd W _ _ L hW cap free
  let t := (D+1)*d
  have hd' : 0 < d := by omega
  have hdt : d ≤ t := Nat.le_mul_of_pos_left _ (by omega)
  have ht := hd'.trans_le hdt
  have hG : 0 < G := by dsimp [G]; positivity
  have he : 0 < E := by dsimp [E]; positivity
  let wt := fun v ↦ (pairs (L.star L.X v) (fun x y ↦ cutoff A B ≤ L.k x y)).card
  have small (v : W) : E*wt v ≤ t^2 := by
    apply le_of_not_ge
    intro h
    exact free (L.heavy_star A B v ht he ((card_le_card (L.star_sub Subset.rfl v)).trans ((cap v).trans (by dsimp [t]; gcongr; omega))) (by change 4*E*(a+1) ≤ t; omega) (by change keep E a*b ≤ t; omega) h)
  have total : E*(∑ v, wt v) ≤ G*d^4 := calc
    _ = ∑ v, E*wt v := mul_sum ..
    _ ≤ ∑ _v : W, t^2 := sum_le_sum fun v _ ↦ small v
    _ = Fintype.card W*t^2 := by simp
    _ ≤ (4*d^2)*t^2 := Nat.mul_le_mul_right _ hW
    _ = _ := by dsimp [G,t]; ring
  have h := Nat.le_of_mul_le_mul_left (show G*((M+1)*∑ v, wt v) ≤ G*d^4 by simpa only [E,mul_assoc] using total) hG
  exact (Nat.mul_le_mul_right _ (Nat.le_succ M)).trans h

end Env
end Erdos713.Routing.LayoutProof
