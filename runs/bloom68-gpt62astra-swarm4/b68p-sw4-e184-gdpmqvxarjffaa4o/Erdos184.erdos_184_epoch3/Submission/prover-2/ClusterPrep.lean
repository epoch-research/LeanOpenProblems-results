import Mathlib

/-! # Sparse cut clusters and capped intercluster links

All edge counts below are on finite sets of ordered pairs. A cut between disjoint
shores is counted in one direction. The exceptional set in the recursive
partition records ordered pairs in *both* directions. -/

namespace Erdos184
noncomputable section
open scoped Classical
open Finset
variable {V : Type*}

/-- All oriented links with first endpoint in `A`, second in `B`. -/
def clusterLinks (G : SimpleGraph V) (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun e => G.Adj e.1 e.2

@[simp] theorem mem_clusterLinks {G : SimpleGraph V} {A B : Finset V} {x y : V} :
    (x,y) ∈ clusterLinks G A B ↔ x ∈ A ∧ y ∈ B ∧ G.Adj x y := by
  simp [clusterLinks, and_assoc]

/-- Cardinality edge expansion, in the ambient graph but using only internal links. -/
def ClusterSturdy (G : SimpleGraph V) (s : ℕ) (X : Finset V) : Prop :=
  ∀ A ⊆ X, s * min A.card (X \ A).card ≤ (clusterLinks G A (X \ A)).card

structure SparseClusterCert (G : SimpleGraph V) (s : ℕ) (U : Finset V)
    (P : Finset (Finset V)) (L : Finset (V × V)) : Prop where
  block : ∀ X ∈ P, X.Nonempty ∧ X ⊆ U ∧ ClusterSturdy G s X
  cover : ∀ x ∈ U, ∃ X ∈ P, x ∈ X
  unique : ∀ X ∈ P, ∀ Y ∈ P, ∀ x ∈ X, x ∈ Y → X = Y
  links : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (x,y) ∈ L ∨ ∃ X ∈ P, x ∈ X ∧ y ∈ X
  cost : L.card ≤ 2 * s * (U.card * U.card.log2)

private theorem lg_add_small {a b : ℕ} (ha : a ≠ 0) (hab : a ≤ b) :
    a * a.log2 + b * b.log2 + a ≤ (a+b) * (a+b).log2 := by
  have mon : ∀ {u v : ℕ}, u ≤ v → u.log2 ≤ v.log2 := by
    intro u v h
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) h)
  have h := mon (show 2*a ≤ a+b by omega)
  rw [Nat.log2_two_mul ha] at h
  have h₁ := Nat.mul_le_mul_left a h
  have h₂ := Nat.mul_le_mul_left b (mon (show b ≤ a+b by omega))
  nlinarith

private theorem lg_add_min {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * a.log2 + b * b.log2 + min a b ≤ (a+b) * (a+b).log2 := by
  rcases le_total a b with h|h
  · simpa [min_eq_left h] using lg_add_small ha h
  · rw [min_eq_right h]; simpa only [Nat.add_comm b a, add_comm (b * b.log2) _] using lg_add_small hb h

private theorem combine_blocks {G : SimpleGraph V} {s : ℕ} {U A : Finset V}
    (hA : A ⊆ U) (hp : A.Nonempty) (hq : (U \ A).Nonempty)
    (hcut : (clusterLinks G A (U \ A)).card ≤ s * min A.card (U \ A).card)
    {P Q : Finset (Finset V)} {L M : Finset (V×V)}
    (H : SparseClusterCert G s A P L) (K : SparseClusterCert G s (U \ A) Q M) :
    ∃ P' L', SparseClusterCert G s U P' L' := by
  classical
  let B := U \ A
  let C := clusterLinks G A B
  let C' := C.image Prod.swap
  have hB : B ⊆ U := sdiff_subset
  have hpart (x : V) (hx : x ∈ U) : x ∈ A ∨ x ∈ B := by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨hx,h⟩)
  refine ⟨P∪Q, (L∪M) ∪ (C∪C'), ?_⟩
  constructor
  · intro X hx; rcases mem_union.mp hx with h|h
    · obtain ⟨he,hs,hr⟩ := H.block X h; exact ⟨he, hs.trans hA,hr⟩
    · obtain ⟨he,hs,hr⟩ := K.block X h; exact ⟨he, hs.trans hB,hr⟩
  · intro x hx; rcases hpart x hx with ha|hb
    · obtain ⟨X,hx',hx⟩ := H.cover x ha; exact ⟨X,mem_union_left _ hx',hx⟩
    · obtain ⟨X,hx',hx⟩ := K.cover x hb; exact ⟨X,mem_union_right _ hx',hx⟩
  · intro X hX Y hY x hxx hxy
    rcases mem_union.mp hX with h|h <;> rcases mem_union.mp hY with j|j
    · exact H.unique X h Y j x hxx hxy
    · exact False.elim ((mem_sdiff.mp ((K.block Y j).2.1 hxy)).2 ((H.block X h).2.1 hxx))
    · exact False.elim ((mem_sdiff.mp ((K.block X h).2.1 hxx)).2 ((H.block Y j).2.1 hxy))
    · exact K.unique X h Y j x hxx hxy
  · intro x hx y hy hxy
    rcases hpart x hx with ha|hb <;> rcases hpart y hy with hc|hd
    · rcases H.links x ha y hc hxy with h|⟨X,h,hx',hy'⟩
      · exact Or.inl (mem_union_left _ (mem_union_left _ h))
      · exact Or.inr ⟨X,mem_union_left _ h,hx',hy'⟩
    · exact Or.inl (mem_union_right _ (mem_union_left _ (mem_clusterLinks.mpr ⟨ha,hd,hxy⟩)))
    · have h : (y,x) ∈ C := mem_clusterLinks.mpr ⟨hc,hb,hxy.symm⟩
      exact Or.inl (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y,x),h,rfl⟩)))
    · rcases K.links x hb y hd hxy with h|⟨X,h,hx',hy'⟩
      · exact Or.inl (mem_union_left _ (mem_union_right _ h))
      · exact Or.inr ⟨X,mem_union_right _ h,hx',hy'⟩
  · have hs : A.card + B.card = U.card := by simpa only [add_comm] using card_sdiff_add_card_eq_card hA
    have ar := lg_add_min (Finset.card_pos.mpr hp).ne' (Finset.card_pos.mpr hq).ne'
    change A.card * A.card.log2 + B.card * B.card.log2 + min A.card B.card ≤ _ at ar
    change A.card * A.card.log2 + B.card * B.card.log2 + min A.card B.card ≤ (A.card+B.card)*(A.card+B.card).log2 at ar
    rw [hs] at ar
    have hnum := Nat.mul_le_mul_left (2*s) ar
    have hcut' : C.card ≤ s * min A.card B.card := hcut
    have hcut'' := Nat.mul_le_mul_left 2 hcut'
    have hc' : C'.card ≤ C.card := card_image_le
    have hK : M.card ≤ 2*s*(B.card*B.card.log2) := K.cost
    calc
      ((L ∪ M) ∪ (C ∪ C')).card ≤ (L.card+M.card) + (C.card+C'.card) :=
        (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
      _ ≤ 2*s*(U.card*U.card.log2) := by nlinarith [H.cost]

/-- Partition into sturdy clusters with at most `2s |U| log₂ |U|` exceptional ordered links. -/
theorem sparseCut_partition (G : SimpleGraph V) (s : ℕ) (U : Finset V) :
    ∃ P L, SparseClusterCert G s U P L := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hr : ClusterSturdy G s U
    · by_cases he : U.Nonempty
      · refine ⟨{U},∅,?_⟩
        constructor
        · intro X hx; simp only [mem_singleton] at hx; subst X; exact ⟨he,Subset.rfl,hr⟩
        · intro x hx; exact ⟨U,mem_singleton_self _,hx⟩
        · intro X h Y j; simp only [mem_singleton] at h j; subst X; subst Y; simp
        · intro x hx y hy _; exact Or.inr ⟨U,mem_singleton_self _,hx,hy⟩
        · simp
      · have : U = ∅ := not_nonempty_iff_eq_empty.mp he
        subst U; exact ⟨∅,∅,by constructor <;> simp⟩
    · unfold ClusterSturdy at hr; push Not at hr
      obtain ⟨A,hA,hcut⟩ := hr
      have ha : A.Nonempty := by
        by_contra! h; simp [h] at hcut
      have hb : (U \ A).Nonempty := by
        by_contra! h; simp [h] at hcut
      have sa : A ⊂ U := (Finset.ssubset_iff_of_subset hA).mpr (by simpa only [Finset.Nonempty, mem_sdiff] using hb)
      have sb : U \ A ⊂ U := (Finset.ssubset_iff_of_subset sdiff_subset).mpr (by
        obtain ⟨z,hz⟩ := ha; exact ⟨z,hA hz,by simp [hz]⟩)
      obtain ⟨P,L,H⟩ := ih A sa
      obtain ⟨Q,M,K⟩ := ih (U \ A) sb
      exact combine_blocks hA ha hb hcut.le H K

/-- A nontrivial sturdy cluster has minimum internal degree at least its expansion parameter. -/
theorem sturdy_degree {G : SimpleGraph V} {s : ℕ} {X : Finset V}
    (H : ClusterSturdy G s X) (hX : 2 ≤ X.card) {x : V} (hx : x ∈ X) :
    s ≤ (X.filter (G.Adj x)).card := by
  classical
  have hsub : ({x} : Finset V) ⊆ X := singleton_subset_iff.mpr hx
  have n := card_sdiff_add_card_eq_card hsub
  simp only [card_singleton] at n
  have n' : 1 ≤ (X \ {x}).card := by omega
  have hh := H {x} hsub
  simp only [card_singleton, min_eq_left n', mul_one] at hh
  refine hh.trans (card_le_card_of_injOn Prod.snd ?_ ?_)
  · intro e he; obtain ⟨u,v⟩ := e
    obtain ⟨hu,hv,hadj⟩ := mem_clusterLinks.mp he
    simp only [mem_singleton] at hu; subst u
    exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hadj⟩
  · intro a ha b hb hab
    have a' := (mem_clusterLinks.mp (show (a.1,a.2) ∈ _ from ha)).1
    have b' := (mem_clusterLinks.mp (show (b.1,b.2) ∈ _ from hb)).1
    simp only [mem_singleton] at a' b'; exact Prod.ext (a'.trans b'.symm) hab

theorem active_cluster_count {G : SimpleGraph V} {s : ℕ} {U P L}
    (H : SparseClusterCert G s U P L) :
    s * (P.filter fun X => 2 ≤ X.card).card ≤ U.card := by
  classical
  let A := P.filter fun X => 2 ≤ X.card
  have sub (X) (hx : X ∈ A) : X ∈ P := (mem_filter.mp hx).1
  have dis : (A : Set (Finset V)).PairwiseDisjoint id := by
    rw [Finset.pairwiseDisjoint_iff]
    intro X hX Y hY hi
    obtain ⟨x,hx⟩ := hi; obtain ⟨x1,x2⟩ := mem_inter.mp hx
    exact H.unique X (sub _ hX) Y (sub _ hY) x x1 x2
  have hs : A.biUnion id ⊆ U := by
    intro x hx; obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hx
    exact (H.block X (sub X hX)).2.1 hm
  calc
    s * A.card = ∑ _X ∈ A, s := by simp [Nat.mul_comm]
    _ ≤ ∑ X ∈ A, X.card := by
      apply sum_le_sum; intro X hX
      obtain ⟨h₁,_,h₂⟩ := H.block X (sub X hX)
      obtain ⟨x,hx⟩ := h₁
      exact (sturdy_degree h₂ (mem_filter.mp hX).2 hx).trans (card_filter_le _ _)
    _ = (A.biUnion id).card := (card_biUnion dis).symm
    _ ≤ U.card := card_le_card hs

/-- When all vertices have original degree at least `d` in `U`, the singleton
blocks have total degree paid for by the ordered lost links. -/
theorem singleton_cluster_count {G : SimpleGraph V} {s d : ℕ} {U P L}
    (H : SparseClusterCert G s U P L) (hd : ∀ x ∈ U, d ≤ (U.filter (G.Adj x)).card) :
    d * (U.filter fun x => {x} ∈ P).card ≤ 2 * s * (U.card * U.card.log2) := by
  classical
  let A := U.filter fun x => {x} ∈ P
  have lost (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ U) (ha : G.Adj x y) : (x,y) ∈ L := by
    obtain ⟨hxU,hs⟩ := mem_filter.mp hx
    rcases H.links x hxU y hy ha with h|⟨X,hX,hxX,hyX⟩
    · exact h
    · have e := H.unique X hX {x} hs x hxX (mem_singleton_self _)
      rw [e,mem_singleton] at hyX
      exact False.elim (ha.ne hyX.symm)
  calc
    d * A.card = ∑ _x ∈ A, d := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ A, (L.filter fun e => e.1=x).card := by
      apply sum_le_sum; intro x hx
      refine (hd x (mem_filter.mp hx).1).trans (card_le_card_of_injOn (fun y => (x,y)) ?_ ?_)
      · intro y hy; obtain ⟨hy',ha⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨lost x hx y hy' ha,rfl⟩
      · intro a _ b _ h; exact congrArg Prod.snd h
    _ = (L.filter fun e => e.1 ∈ A).card := sum_card_fiberwise_eq_card_filter L A Prod.fst
    _ ≤ L.card := card_filter_le _ _
    _ ≤ _ := H.cost

/-- Number of links in F incident to a fixed endpoint in a specified role. -/
def linkLoad {E W : Type*} (f : E → W) (F : Finset E) (w : W) : ℕ :=
  (F.filter fun e => f e = w).card

private theorem load_insert {E W : Type*} [DecidableEq E] (f : E → W) (F : Finset E) (w : W) (e : E)
    (h : e ∉ F) : linkLoad f (insert e F) w = linkLoad f F w + if f e=w then 1 else 0 := by
  classical
  by_cases hh : f e = w
  · simp [linkLoad,filter_insert,hh,card_insert_of_notMem,show e ∉ F.filter (fun u => f u=w) by simp [h]]
  · simp [linkLoad,filter_insert,hh]

private theorem load_insert_le {A B : Type*} [DecidableEq A] (f : A → B) (F : Finset A)
    (e : A) (hne : e ∉ F) {L : ℕ} (hf : ∀ z, linkLoad f F z ≤ L) (hfl : linkLoad f F (f e) < L) :
    ∀ z, linkLoad f (insert e F) z ≤ L := by
  classical
  intro z; rw [load_insert f F z e hne]; split_ifs with h
  · subst z; omega
  · simpa using hf z

/-- `F` is a capped supply. In a poor pair all uncaptured edges meet a
saturated endpoint. Their cardinalities are bounded *without division*. -/
structure CapSupply {W : Type*} (E F : Finset (V×W)) (M L : ℕ) (Z₁ : Finset V) (Z₂ : Finset W) : Prop where
  sub : F ⊆ E
  size : F.card ≤ M
  leftBound : ∀ x, linkLoad Prod.fst F x ≤ L
  rightBound : ∀ y, linkLoad Prod.snd F y ≤ L
  smallLeft : L * Z₁.card ≤ F.card
  smallRight : L * Z₂.card ≤ F.card
  poorCover : F.card < M → ∀ e ∈ E, e ∉ F → e.1 ∈ Z₁ ∨ e.2 ∈ Z₂

private theorem load_sat_bound {E W : Type*} (f : E → W) (F S : Finset E) (L : ℕ) :
    L * ((S.image f).filter (fun x => linkLoad f F x = L)).card ≤ F.card := by
  classical
  let Z := (S.image f).filter fun x => linkLoad f F x = L
  calc
    L * Z.card = ∑ _x ∈ Z, L := by simp [Nat.mul_comm]
    _ = ∑ x ∈ Z, linkLoad f F x := by
      apply sum_congr rfl; intro x hx; exact (mem_filter.mp hx).2.symm
    _ = (F.filter fun e => f e ∈ Z).card := sum_card_fiberwise_eq_card_filter F Z f
    _ ≤ F.card := card_filter_le _ _

theorem capped_links {W : Type*} (E : Finset (V×W)) (M L : ℕ) :
    ∃ F Z₁ Z₂, CapSupply E F M L Z₁ Z₂ := by
  classical
  let ok (F : Finset (V×W)) := F.card ≤ M ∧ (∀ x, linkLoad Prod.fst F x ≤ L) ∧ (∀ y, linkLoad Prod.snd F y ≤ L)
  let K := E.powerset.filter ok
  have he : (∅ : Finset (V×W)) ∈ K := by
    apply mem_filter.mpr; refine ⟨mem_powerset.mpr (empty_subset _), ?_⟩; simp [ok,linkLoad]
  obtain ⟨F,hF,hm⟩ := exists_max_image K Finset.card ⟨∅,he⟩
  obtain ⟨hsub,hc,hx,hy⟩ := mem_filter.mp hF
  have hs : F ⊆ E := mem_powerset.mp hsub
  let Z₁ := (E.image Prod.fst).filter fun x => linkLoad Prod.fst F x = L
  let Z₂ := (E.image Prod.snd).filter fun y => linkLoad Prod.snd F y = L
  refine ⟨F,Z₁,Z₂, hs,hc,hx,hy,load_sat_bound _ _ _ _,load_sat_bound _ _ _ _,?_⟩
  intro poor e heE hne
  by_contra! h
  have hl : linkLoad Prod.fst F e.1 < L := by
    have hmem : e.1 ∈ E.image Prod.fst := mem_image_of_mem _ heE
    have hnot := h.1; simp [Z₁,hmem] at hnot
    exact lt_of_le_of_ne (hx _) hnot
  have hr : linkLoad Prod.snd F e.2 < L := by
    have hmem : e.2 ∈ E.image Prod.snd := mem_image_of_mem _ heE
    have hnot := h.2; simp [Z₂,hmem] at hnot
    exact lt_of_le_of_ne (hy _) hnot
  have hg : insert e F ∈ K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heE hs),?_,load_insert_le _ _ _ hne hx hl,load_insert_le _ _ _ hne hy hr⟩
    rw [card_insert_of_notMem hne]; omega
  have := hm _ hg
  rw [card_insert_of_notMem hne] at this
  omega

end
end Erdos184
