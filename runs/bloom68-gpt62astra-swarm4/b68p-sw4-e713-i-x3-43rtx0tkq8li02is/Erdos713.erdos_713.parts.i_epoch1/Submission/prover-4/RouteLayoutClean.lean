import Submission.RouteLayoutMass

/-! The small-intersection construction: keep fixed representatives for related
pairs, grow clean row records, then separate column payloads inside a pool star. -/
namespace Erdos713.Routing.LayoutProof.Env
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [Fintype W] [DecidableEq W] (L : Env W)

noncomputable def hood (x : W) := insert x (Nbh L.H x)
noncomputable def avoid (Z : Finset W) := Z.biUnion L.hood

lemma hood_symm {x z : W} (h : x ∈ L.hood z) : z ∈ L.hood x := by
  rcases mem_insert.mp h with rfl | h
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_Nbh.mpr (mem_Nbh.mp h).symm)

lemma avoid_card {D d : ℕ} (hd : 0 < d) (cap : ∀ x, (Nbh L.H x).card ≤ D*d) (Z : Finset W) :
    (L.avoid Z).card ≤ Z.card*((D+1)*d) :=
  card_biUnion_le_card_mul _ _ _ fun z _ ↦ (card_insert_le ..).trans (by nlinarith only [cap z,hd])

lemma hood_disjoint {x : W} {Z : Finset W} (h : x ∉ L.avoid Z) : Disjoint (L.hood x) Z :=
  disjoint_left.mpr fun _ hz hzZ ↦ h (mem_biUnion.mpr ⟨_,hzZ,L.hood_symm hz⟩)

lemma duo_hood {x : W} (hx : x ∈ L.X) : L.duo x ⊆ L.hood x := by
  apply insert_subset (mem_insert_self ..)
  exact singleton_subset_iff.mpr (mem_insert_of_mem (mem_Nbh.mpr (L.anc _ hx)))

noncomputable def rep (x y : W) : W :=
  if h : (L.U x ∩ L.U y).Nonempty then h.choose else x
lemma rep_mem {x y : W} (h : 0 < L.k x y) : L.rep x y ∈ L.U x ∩ L.U y := by
  have hn := card_pos.mp h
  simpa only [rep,dif_pos hn] using hn.choose_spec

noncomputable def block (x y : W) := insert (L.rep x y) (L.duo x)
noncomputable def bag (S : Finset W) (y : W) := L.duo y ∪ S.image (fun x ↦ L.rep x y)

lemma block_hood {x y : W} (hx : x ∈ L.X) (hr : 0 < L.k x y) : L.block x y ⊆ L.hood x :=
  insert_subset (mem_insert_of_mem (L.near _ hx (mem_inter.mp (L.rep_mem hr)).1)) (L.duo_hood hx)

/-- Cleanness in the records at a single column. -/
structure Clean (S : Finset W) (y : W) : Prop where
  meet : ∀ x ∈ S, 0 < L.k x y
  sep : (S : Set W).PairwiseDisjoint (fun x ↦ L.block x y)
  away : ∀ x ∈ S, Disjoint (L.block x y) (L.duo y)

lemma bag_card (S : Finset W) (y : W) : (L.bag S y).card ≤ 2+S.card :=
  (card_union_le ..).trans (Nat.add_le_add card_le_two card_image_le)

lemma bag_hood {S : Finset W} {y : W} (hy : y ∈ L.X) (cl : L.Clean S y) : L.bag S y ⊆ L.hood y := by
  apply union_subset (L.duo_hood hy)
  rintro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_insert_of_mem (L.near _ hy (mem_inter.mp (L.rep_mem (cl.meet _ hx))).2)

lemma rep_bag {S : Finset W} {x y : W} (hx : x ∈ S) : L.rep x y ∈ L.bag S y :=
  mem_union_right _ (mem_image_of_mem _ hx)

noncomputable def used (S : Finset W) (y : W) := L.duo y ∪ S.biUnion (fun x ↦ L.block x y)

lemma used_card (S : Finset W) (y : W) : (L.used S y).card ≤ 2+S.card*3 :=
  (card_union_le ..).trans (Nat.add_le_add card_le_two (card_biUnion_le_card_mul _ _ 3
    (fun _ _ ↦ (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1))))

lemma extend_clean {S : Finset W} {x y : W} (cl : L.Clean S y) (hx : x ∈ L.X)
    (hr : 0 < L.k x y) (h : x ∉ L.avoid (L.used S y)) : x ∉ S ∧ L.Clean (insert x S) y := by
  have hd := (L.hood_disjoint h).mono_left (L.block_hood hx hr)
  have sub {u : W} (hu : u ∈ S) : L.block u y ⊆ L.used S y := fun _ hz ↦ mem_union_right _ (mem_biUnion.mpr ⟨_,hu,hz⟩)
  have hxs : x ∉ S := fun hs ↦ disjoint_left.mp hd (mem_insert_self ..) (sub hs (mem_insert_self ..))
  refine ⟨hxs,⟨?_,?_,?_⟩⟩
  · intro u hu; rcases mem_insert.mp hu with rfl | hh; exacts [hr,cl.meet u hh]
  · rw [coe_insert]; exact cl.sep.insert (fun u hu _ ↦ hd.mono_right (sub hu))
  · intro u hu; rcases mem_insert.mp hu with rfl | hh; exacts [hd.mono_right subset_union_left,cl.away u hh]

/-- Fix all rows, leaving a positive fraction of the ambient vertex scale as
simultaneously clean common columns. -/
lemma clean_rows {d D E : ℕ} (a : ℕ) (hd : 0 < d) (he : 0 < E) (hW : Fintype.card W ≤ 4*d^2)
    (cap : ∀ x, (Nbh L.H x).card ≤ D*d) (hedge : (4*d^2)^2 ≤ E*(pairs L.X (fun x y ↦ 0 < L.k x y)).card)
    (large : 4*E*(2+a*3)*(D+1) ≤ d) :
    ∃ S ⊆ L.X, S.card = a ∧ ∃ C ⊆ L.X, d^2 ≤ keep E a*C.card ∧ ∀ y ∈ C, L.Clean S y := by
  classical
  cases Subsingleton.elim ‹DecidableEq W› (Classical.decEq W)
  let t := 4*d^2
  let r := fun x y ↦ 0 < L.k x y
  let N := fun y ↦ L.X.filter fun x ↦ r x y
  have edges : t^2 ≤ E*∑ y ∈ L.X, (N y).card := by
    rw [pair_count] at hedge; convert! hedge using 1; congr!
  have hX := (card_le_univ L.X).trans hW
  obtain ⟨S,hS,hc,C,hC,hcount,all⟩ := common_rows L.X L.X N L.Clean a (by positivity) he hX hX
    (fun _ _ ↦ filter_subset ..) edges (fun _ _ ↦ ⟨by simp,by simp,by simp⟩) (by
      intro S _ hSk y _ cl
      refine ⟨L.avoid (L.used S y),?_,fun x hx h ↦ L.extend_clean cl (mem_filter.mp hx).1 (mem_filter.mp hx).2 h⟩
      have hb := (L.avoid_card hd cap (L.used S y)).trans (Nat.mul_le_mul_right _ ((L.used_card S y).trans (Nat.add_le_add_left (Nat.mul_le_mul_right 3 hSk.le) 2)))
      calc
        _ ≤ 4*E*((2+a*3)*((D+1)*d)) := Nat.mul_le_mul_left _ hb
        _ = (4*E*(2+a*3)*(D+1))*d := by ring
        _ ≤ d*d := Nat.mul_le_mul_right _ large
        _ ≤ t := by dsimp [t]; nlinarith only [Nat.zero_le (d^2)])
  exact ⟨S,hS,hc,C,hC,(Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hcount,all⟩

/-- An unweighted collision has only `O(d)` possible first columns for a given
second column, because every element of a payload is in its closed neighborhood. -/
lemma collision_bound {d D : ℕ} (hd : 0 < d) (hW : Fintype.card W ≤ 4*d^2) (cap : ∀ x, (Nbh L.H x).card ≤ D*d)
    {S C : Finset W} (hC : C ⊆ L.X) (all : ∀ y ∈ C, L.Clean S y) :
    (pairs C (fun x y ↦ ¬Disjoint (L.bag S x) (L.bag S y))).card ≤ (4*(2+S.card)*(D+1))*d^3 := by
  classical
  rw [pair_count]
  have ht (y : W) (hy : y ∈ C) : (C.filter fun x ↦ ¬Disjoint (L.bag S x) (L.bag S y)).card ≤ (2+S.card)*((D+1)*d) := by
    have hs : (C.filter fun x ↦ ¬Disjoint (L.bag S x) (L.bag S y)) ⊆ L.avoid (L.bag S y) := by
      intro x hx; obtain ⟨hxC,hn⟩ := mem_filter.mp hx
      by_contra hh
      exact hn ((L.hood_disjoint hh).mono_left (L.bag_hood (hC hxC) (all _ hxC)))
    exact (card_le_card hs).trans ((L.avoid_card hd cap _).trans (Nat.mul_le_mul_right _ (L.bag_card ..)))
  calc
    _ ≤ C.card*((2+S.card)*((D+1)*d)) := by apply sum_le_card_nsmul; intro y hy; convert! ht y hy using 1; congr!
    _ ≤ (4*d^2)*((2+S.card)*((D+1)*d)) := Nat.mul_le_mul_right _ ((card_le_univ C).trans hW)
    _ = _ := by ring

/-- A packed star of clean column payloads is a layout: its pivot cannot hit a
row label or port, since it was chosen outside the rows' closed neighborhoods. -/
lemma finish_clean (A B : Type*) [Fintype A] [Fintype B] {S C T : Finset W} {v : W}
    (hS : S ⊆ L.X) (hC : C ⊆ L.X) (rows : Fintype.card A ≤ S.card) (cols : Fintype.card B ≤ T.card)
    (star : T ⊆ L.star C v) (avoid : v ∉ L.avoid S) (all : ∀ y ∈ C, L.Clean S y)
    (sep : (T : Set W).PairwiseDisjoint (L.bag S)) : L.Goal A B := by
  classical
  obtain ⟨r,hr⟩ := index_set A rows
  obtain ⟨s,hs⟩ := index_set B cols
  have prop (j : B) := mem_filter.mp (star (hs j))
  have cl (j : B) := all _ (prop j).1
  have meet (i : A) (j : B) := L.rep_mem ((cl j).meet (r i) (hr i))
  have rc (i : A) (j : B) : r i ≠ s j := disjoint_iff_ne.mp ((cl j).away _ (hr i)) _ (mem_insert_of_mem (mem_insert_self ..)) _ (mem_insert_self ..)
  let q := centers r s rc
  have hq : ∀ u, q u ∈ L.X := by rintro (i|j); exacts [hS (hr i),hC (prop j).1]
  let f := fun ij : A × B ↦ L.rep (r ij.1) (s ij.2)
  have fbag (ij : A × B) : f ij ∈ L.bag S (s ij.2) := L.rep_bag (hr _)
  have fb (i : A) (j : B) : f (i,j) ∈ L.block (r i) (s j) := mem_insert_self ..
  have fi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hj : j = j' := by
      by_contra hn
      exact disjoint_iff_ne.mp (sep (hs j) (hs j') (s.injective.ne hn)) _ (fbag (i,j)) _ (fbag (i',j')) h
    subst j'
    have hi : i = i' := by
      by_contra hn
      exact disjoint_iff_ne.mp ((cl j).sep (hr i) (hr i') (r.injective.ne hn)) _ (fb i j) _ (fb i' j) h
    exact Prod.ext hi rfl
  have pv (i : A) : v ∉ L.hood (r i) := fun hz ↦ avoid (mem_biUnion.mpr ⟨r i,hr i,hz⟩)
  refine L.assemble q hq ⟨f,fi⟩ v (fun i j ↦ (mem_inter.mp (meet i j)).1) (fun i j ↦ (mem_inter.mp (meet i j)).2)
    (fun j ↦ (prop j).2) ?_ ?_ ?_
  · rintro ⟨i,j⟩ (k|l) h
    · by_cases he : i = k
      · subst k; exact L.not_duo (hS (hr i)) (mem_inter.mp (meet i j)).1 h
      · exact disjoint_left.mp ((cl j).sep (hr i) (hr k) (r.injective.ne he)) (fb i j) (mem_insert_of_mem h)
    · by_cases he : j = l
      · subst l; exact L.not_duo (hC (prop j).1) (mem_inter.mp (meet i j)).2 h
      · exact disjoint_left.mp (sep (hs j) (hs l) (s.injective.ne he)) (fbag (i,j)) (mem_union_left _ h)
  · rintro (i|j)
    · exact fun h ↦ pv i (L.duo_hood (hS (hr i)) h)
    · exact L.not_duo (hC (prop j).1) (prop j).2
  · rintro ⟨i,j⟩ heq
    change L.rep (r i) (s j) = v at heq
    exact pv i (heq ▸ mem_insert_of_mem (L.near _ (hS (hr i)) (mem_inter.mp (meet i j)).1))

/-- Inverse density cost of packing the final column records. -/
def packDen (q c a b : ℕ) := massDen q c * (b*(2+a))^2

/-- If no layout exists, every eligible star spends a definite fraction of its
pair mass on collisions. Bounded-codegree collisions only cost `O(d^3)`, and
the remaining, rich mass is already controlled by the dense-star case. -/
lemma pack_clean (A B : Type*) [Fintype A] [Fintype B] {d c D q : ℕ} (hd : 0 < d)
    (hW : Fintype.card W ≤ 4*d^2) (cap : ∀ x, (Nbh L.H x).card ≤ D*d)
    (big : ∀ x ∈ L.X, d ≤ c*(L.U x).card) {S C : Finset W} (hS : S ⊆ L.X) (hC : C ⊆ L.X)
    (hA : S.card = Fintype.card A) (hsize : d^2 ≤ q*C.card) (all : ∀ y ∈ C, L.Clean S y)
    (large₁ : 2*q*c*(S.card*(D+1))*D ≤ d)
    (large₂ : 2*packDen q c S.card (Fintype.card B)*cutoff A B*(4*(2+S.card)*(D+1)) < d)
    (small : 2*packDen q c S.card (Fintype.card B) *
      (∑ v : W, (pairs (L.star L.X v) (fun x y ↦ cutoff A B ≤ L.k x y)).card) ≤ d^4) : L.Goal A B := by
  classical
  by_contra free
  let Z := L.avoid S
  let b := Fintype.card B
  let R := fun x y ↦ ¬Disjoint (L.bag S x) (L.bag S y)
  let g := (b*(2+S.card))^2
  let K := cutoff A B
  let T := 4*(2+S.card)*(D+1)
  let m := packDen q c S.card b
  let wt := ∑ v : W, (pairs (L.star L.X v) (fun x y ↦ K ≤ L.k x y)).card
  have one (v : W) (hv : v ∈ univ \ Z) : (L.star C v).card^2 ≤ g*(pairs (L.star C v) R).card := by
    rcases pack_or_collide (L.star C v) (L.bag S) b (2+S.card) (fun y _ ↦ ⟨y,mem_union_left _ (mem_insert_self ..)⟩)
      (fun y _ ↦ L.bag_card S y) with ⟨M,hM,hb,sep⟩ | h
    · exact False.elim (free (L.finish_clean A B hS hC hA.ge hb hM (mem_sdiff.mp hv).2 all sep))
    · exact h
  have htotal : (∑ v ∈ univ \ Z, (L.star C v).card^2) ≤ g*(∑ v : W, (pairs (L.star C v) R).card) := calc
    _ ≤ ∑ v ∈ univ \ Z, g*(pairs (L.star C v) R).card := sum_le_sum one
    _ ≤ ∑ v : W, g*(pairs (L.star C v) R).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = _ := (mul_sum ..).symm
  have hz : Z.card ≤ (S.card*(D+1))*d := (L.avoid_card hd cap _).trans_eq (mul_assoc ..).symm
  have lower := L.lower_mass hd hW cap big hC hsize Z hz large₁
  have hsplit : (∑ v : W, (pairs (L.star C v) R).card) ≤ K*(T*d^3)+wt := (L.mass_split hC R K).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left K (L.collision_bound hd hW cap hC all)) _)
  have hh : d^4 ≤ m*(K*(T*d^3)+wt) := by
    apply (lower.trans (Nat.mul_le_mul_left _ (htotal.trans (Nat.mul_le_mul_left _ hsplit)))).trans_eq
    dsimp [m,packDen,g]; ring
  change 2*m*wt ≤ d^4 at small
  change 2*m*K*T < d at large₂
  have hle : d*d^3 ≤ (2*m*K*T)*d^3 := by nlinarith only [hh,small]
  exact large₂.not_ge (Nat.le_of_mul_le_mul_right hle (pow_pos hd 3))

end Erdos713.Routing.LayoutProof.Env
