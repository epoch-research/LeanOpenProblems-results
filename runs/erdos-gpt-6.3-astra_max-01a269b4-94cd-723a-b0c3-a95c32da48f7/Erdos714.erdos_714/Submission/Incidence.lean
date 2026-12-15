import FormalConjecturesUtil

/-!
# Counting common neighbourhoods

Elementary inequalities for counting complete bipartite graphs, used in the link reduction.
-/

open Finset SimpleGraph

namespace Erdos714

section Arithmetic

variable {ι : Type*}

private theorem choose_tangent (k d n : ℕ) :
    d.choose (k+1) + n * d.choose k ≤ n.choose (k+1) + d * d.choose k := by
  rcases le_total d n with h | h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih =>
      rw [Nat.choose_succ_succ', Nat.succ_mul]
      have := Nat.choose_le_choose k h
      omega
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    suffices hs : ∀ b ≤ a, (n+b).choose (k+1) ≤ n.choose (k+1) + b * (n+a).choose k by
      specialize hs a le_rfl
      rw [add_mul n a]
      omega
    intro b hb
    induction b with
    | zero => simp
    | succ b ih =>
      specialize ih (by omega)
      rw [← add_assoc, Nat.choose_succ_succ', Nat.succ_mul]
      have := Nat.choose_le_choose k (show n+b ≤ n+a by omega)
      omega

/-- Jensen's inequality for binomial coefficients; allow padding with zeros. -/
theorem choose_jensen (S : Finset ι) (f : ι → ℕ) {N D m : ℕ} (hm : 0 < m)
    (hS : #S ≤ N) (h : N * D ≤ ∑ x ∈ S, f x) :
    N * D.choose m ≤ ∑ x ∈ S, (f x).choose m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_eq_add_one]
  have hs := sum_le_sum (s := S) (fun x _ => choose_tangent k D (f x))
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      ← sum_mul] at hs
  have hz := choose_tangent k D 0
  simp at hz
  have ht := Nat.mul_le_mul_left (N - #S) hz
  rw [Nat.sub_mul, Nat.sub_mul, Nat.sub_le_iff_le_add] at ht
  have he := Nat.mul_le_mul_right (D.choose k) h
  rw [mul_assoc] at he
  have hm' := Nat.mul_le_mul_right (D * D.choose k) hS
  omega

/-- A lower bound adapted to integer powers of a large base. -/
theorem choose_lower {p z n m : ℕ} (hp : 3 * m ≤ p) (hz : 1 ≤ z) (hn : p * z ≤ n) :
    z^m ≤ n.choose m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ m^m * z^m := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (m*z)^m := (mul_pow ..).symm
    _ ≤ (n+1-m)^m := by
      have := Nat.mul_le_mul_left m hz
      rw [mul_one] at this
      apply Nat.pow_le_pow_left _
      have hh : 3 * (m*z) ≤ n := by rw [← mul_assoc]; exact (Nat.mul_le_mul_right z hp).trans hn
      omega
    _ ≤ _ := Nat.pow_sub_le_descFactorial n m

lemma sum_le_card_mul (S : Finset ι) (f : ι → ℕ) (n : ℕ) (h : ∀ x ∈ S, f x ≤ n) :
    S.sum f ≤ #S * n := by simpa using sum_le_card_nsmul S f n h

end Arithmetic

section Graphs

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices of `X` adjacent to every vertex of `B`. -/
def common (X B : Finset V) : Finset V := X.filter fun x => ∀ y ∈ B, G.Adj x y

@[simp] lemma mem_common {X B : Finset V} {x : V} : x ∈ common G X B ↔
    x ∈ X ∧ ∀ y ∈ B, G.Adj x y := mem_filter

theorem common_sub (X B : Finset V) : common G X B ⊆ X := filter_subset ..

lemma degree_sum [Fintype V] : (∑ x : V, #(common G univ {x})) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [adj_comm (G := G) (v := x)]

lemma incidence_comm (X Y : Finset V) :
    (∑ x ∈ X, #(common G Y {x})) = ∑ y ∈ Y, #(common G X {y}) := by
  simp only [common, card_filter, mem_singleton, forall_eq]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm (u := y)]

/-- The high-degree vertices (the test is on the original graph). -/
def core [Fintype V] (D : ℕ) : Finset V := univ.filter fun x => D ≤ #(common G univ {x})

/-- Discarding vertices of low degree on both sides loses at most `2 * N * D`
incidences, where `N` is the number of vertices. -/
theorem trim [Fintype V] (D : ℕ) :
    2 * #G.edgeFinset ≤ (∑ x ∈ core G D, #(common G (core G D) {x})) +
      2 * (Fintype.card V * D) := by
  have h (Y : Finset V) : (∑ x : V, #(common G Y {x})) ≤
      (∑ x ∈ core G D, #(common G Y {x})) + Fintype.card V * D := by
    unfold core
    rw [← sum_filter_add_sum_filter_not univ (fun x => D ≤ #(common G univ {x}))]
    apply Nat.add_le_add_left
    refine (sum_le_card_mul _ _ D ?_).trans (Nat.mul_le_mul_right D (card_le_univ _))
    intro x hx
    have hle : common G Y {x} ⊆ common G univ {x} := by
      intro y hy
      exact (mem_common G).mpr ⟨mem_univ _, ((mem_common G).mp hy).2⟩
    exact (card_le_card hle).trans (le_of_not_ge (mem_filter.mp hx).2)
  rw [← degree_sum]
  have ha := h univ
  rw [incidence_comm G (core G D)] at ha
  have hb := h (core G D)
  omega

/-- A set version of the `K_{r,r}`-free property. -/
theorem forbidden {r : ℕ} (h : (completeBipartiteGraph (Fin r) (Fin r)).Free G)
    {B : Finset V} (hB : #B = r) (X : Finset V) : #(common G X B) < r := by
  by_contra! hh
  obtain ⟨A, ha⟩ := powersetCard_nonempty.mpr hh
  obtain ⟨hA, hAc⟩ := mem_powersetCard.mp ha
  let e := (equivFinOfCardEq hAc).symm
  let f := (equivFinOfCardEq hB).symm
  have hadj (a b : Fin r) : G.Adj (e a) (f b) :=
    ((mem_common G).mp (hA (e a).property)).2 _ (f b).property
  let g : Fin r ⊕ Fin r → V := Sum.elim (fun a => (e a).val) (fun b => (f b).val)
  apply h
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · rintro (a|b) (a'|b') h'
    · simp at h'
    · exact hadj a b'
    · exact (hadj a' b).symm
    · simp at h'
  · rintro (a|b) (a'|b') he
    · exact congrArg Sum.inl (e.injective (Subtype.ext he))
    · exact ((hadj a b').ne he).elim
    · exact ((hadj a' b).ne he.symm).elim
    · exact congrArg Sum.inr (f.injective (Subtype.ext he))

/-- Counting stars in a bipartite graph, marked by the set of leaves. -/
theorem count_stars (X Y : Finset V) (b : ℕ) :
    (∑ B ∈ Y.powersetCard b, #(common G X B)) =
      ∑ x ∈ X, (#(common G Y {x})).choose b := by
  conv_lhs => arg 2; ext B; rw [common, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext B
  simp only [mem_filter, mem_powersetCard, subset_iff, mem_common, mem_singleton, forall_eq]
  constructor
  · rintro ⟨⟨hs, hc⟩, he⟩
    exact ⟨fun y hy => ⟨hs hy, (he y hy).symm⟩, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨⟨fun y hy => (hs hy).1, hc⟩, fun y hy => (hs hy).2.symm⟩

/-- Bicliques marked by their two vertex sets. -/
def anchors (X : Finset V) (a b : ℕ) : Finset (Finset V × Finset V) :=
  ((X.powersetCard a) ×ˢ (X.powersetCard b)).filter fun P => ∀ x ∈ P.1, ∀ y ∈ P.2, G.Adj x y

lemma mem_anchors {X : Finset V} {a b : ℕ} {P : Finset V × Finset V} :
    P ∈ anchors G X a b ↔
      P.1 ⊆ X ∧ #P.1 = a ∧ P.2 ⊆ X ∧ #P.2 = b ∧ ∀ x ∈ P.1, ∀ y ∈ P.2, G.Adj x y := by
  simp only [anchors, mem_filter, mem_product, mem_powersetCard, and_assoc]

lemma swap_mem_anchors {X : Finset V} {a b : ℕ} {P : Finset V × Finset V}
    (hp : P ∈ anchors G X a b) : P.swap ∈ anchors G X b a := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := (mem_anchors G).mp hp
  exact (mem_anchors G).mpr ⟨h3,h4,h1,h2,fun y hy x hx => (h5 x hx y hy).symm⟩

lemma count_anchors (X : Finset V) (a b : ℕ) :
    #(anchors G X a b) = ∑ B ∈ X.powersetCard b, (#(common G X B)).choose a := by
  rw [anchors, card_filter, sum_product, sum_comm]
  refine sum_congr rfl fun B _ => ?_
  simp only [← card_filter, ← card_powersetCard]
  congr 1
  ext A
  simp only [mem_filter, mem_powersetCard, subset_iff, mem_common]
  constructor
  · rintro ⟨⟨hs, hc⟩, he⟩
    exact ⟨fun x hx => ⟨hs hx, he x hx⟩, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨⟨fun x hx => (hs hx).1, hc⟩, fun x hx => (hs hx).2⟩

/-- Two applications of the binomial-coefficient inequality. -/
theorem anchors_lower (X : Finset V) {N D Z W p a b : ℕ} (hX : #X ≤ N)
    (ha : 0 < a) (hb : 0 < b) (hp : 3 * a ≤ p) (hp' : 3 * b ≤ p)
    (hz : 1 ≤ Z) (hw : 1 ≤ W) (hD : p * Z ≤ D)
    (he : N * D ≤ ∑ x ∈ X, #(common G X {x})) (hW : N^b * (p * W) ≤ N * Z^b) :
    N^b * W^a ≤ #(anchors G X a b) := by
  have hstars : N * Z^b ≤ ∑ B ∈ X.powersetCard b, #(common G X B) := by
    rw [count_stars]
    exact (Nat.mul_le_mul_left N (choose_lower hp' hz hD)).trans (choose_jensen _ _ hb hX he)
  have hB : #(X.powersetCard b) ≤ N^b := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hX _)
  rw [count_anchors]
  exact (Nat.mul_le_mul_left _ (choose_lower hp hw le_rfl)).trans
    (choose_jensen _ _ ha hB (hW.trans hstars))

/-- The proper codegree bound, obtained by extending `B` up to size `r`. -/
theorem codegree_ext [Fintype V] [DecidableEq V] {r m D p Z : ℕ}
    (hf : (completeBipartiteGraph (Fin r) (Fin r)).Free G)
    (B : Finset V) (hm : m + #B = r) (hp : 3 * m ≤ p) (hz : 1 ≤ Z) (hD : p * Z + r ≤ D) :
    #(common G (core G D) B) * Z^m ≤ (Fintype.card V)^m * r := by
  let X := common G (core G D) B
  let Y := univ \ B
  calc
    #X * Z^m = ∑ _x ∈ X, Z^m := by simp
    _ ≤ ∑ x ∈ X, (#(common G Y {x})).choose m := by
      refine sum_le_sum fun x hx => choose_lower hp hz ?_
      have hx' := (mem_filter.mp ((mem_common G).mp hx).1).2
      have he : common G Y {x} = common G univ {x} \ B := by
        ext y
        simp [Y, and_comm]
      rw [he]
      have h := Finset.card_le_card_sdiff_add_card (s := common G univ {x}) (t := B)
      omega
    _ = ∑ S ∈ Y.powersetCard m, #(common G X S) := (count_stars G X Y m).symm
    _ ≤ #(Y.powersetCard m) * r := by
      apply sum_le_card_mul
      intro S hS
      obtain ⟨hs, he⟩ := mem_powersetCard.mp hS
      have hd : Disjoint S B := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hs hx)).2
      have hu : #(S ∪ B) = r := by rw [card_union_of_disjoint hd, he, hm]
      have heq : common G X S = common G (core G D) (S ∪ B) := by
        ext x
        simp only [X, mem_common, mem_union, or_imp, forall_and]
        tauto
      rw [heq]
      exact (forbidden G hf hu _).le
    _ ≤ (Fintype.card V)^m * r := by
      rw [card_powersetCard]
      exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left (card_le_univ _) _))

variable [DecidableEq V]

/-- Link on one side of a biclique `(A,B)`. -/
def link (X A B : Finset V) : Finset V := common G X B \ A

lemma common_link (X A B S : Finset V) :
    common G (link G X A B) S = common G X (B ∪ S) \ A := by
  ext x
  simp only [link, mem_common, mem_sdiff, mem_union, or_imp, forall_and]
  tauto

lemma link_disjoint {X A B S : Finset V} (hS : S ⊆ link G X B A) : Disjoint B S :=
  disjoint_left.mpr fun _ hB hs => (mem_sdiff.mp (hS hs)).2 hB

lemma adj_anchor {X A B S : Finset V} {a b : ℕ} (h : (A,B) ∈ anchors G X a b)
    (hS : S ⊆ link G X B A) : A ⊆ common G X (B ∪ S) := by
  obtain ⟨ha,_,_,_,he⟩ := (mem_anchors G).mp h
  intro x hx
  refine (mem_common G).mpr ⟨ha hx, fun y hy => ?_⟩
  rcases mem_union.mp hy with hB|hs
  · exact he x hx y hB
  exact (((mem_common G).mp (mem_sdiff.mp (hS hs)).1).2 x hx).symm

/-- A forbidden-size tuple has strictly less than `r - a` common neighbours in the link. -/
lemma link_free {X A B S : Finset V} {r a b s t : ℕ}
    (hf : (completeBipartiteGraph (Fin r) (Fin r)).Free G)
    (ha : a + t = r) (hb : b + s = r)
    (h : (A,B) ∈ anchors G X a b) (hS : S ⊆ link G X B A) (hc : #S = s) :
    #(common G (link G X A B) S) < t := by
  obtain ⟨_,hA,_,hB,_⟩ := (mem_anchors G).mp h
  change #A = a at hA
  change #B = b at hB
  have he : #(B ∪ S) = r := by rw [card_union_of_disjoint (link_disjoint G hS), hB, hc, hb]
  rw [common_link]
  have := card_sdiff_add_card_eq_card (adj_anchor G h hS)
  have := forbidden G hf he X
  omega

/-- Pairs of anchors with a low-codegree extension by `i` further vertices, using the
threshold `m`. Overcounting by allowing nondisjoint extensions is harmless. -/
def bad (X : Finset V) (a b i m : ℕ) : Finset (Finset V × Finset V) :=
  ((X.powersetCard b) ×ˢ (X.powersetCard i)).biUnion fun P =>
    if #(common G X (P.1 ∪ P.2)) < m then
      (common G X (P.1 ∪ P.2)).powersetCard a ×ˢ {P.1}
    else ∅

lemma bad_count (X : Finset V) (a b i m : ℕ) :
    #(bad G X a b i m) ≤ (#X)^(b+i) * m^a := by
  unfold bad
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_mul _ _ (m^a) ?_).trans ?_
  · intro P _
    split
    next h =>
      rw [card_product, card_singleton, mul_one, card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h.le _)
    · simp
  · rw [card_product, card_powersetCard, card_powersetCard, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _))

lemma link_lower {X A B S : Finset V} {a b m : ℕ} (h : (A,B) ∈ anchors G X a b)
    (hS : S ⊆ link G X B A) (hg : (A,B) ∉ bad G X a b (#S) m) :
    m ≤ #(common G (link G X A B) S) + a := by
  obtain ⟨_,hA,hB,hc,_⟩ := (mem_anchors G).mp h
  change #A = a at hA
  rw [common_link, ← hA, card_sdiff_add_card_eq_card (adj_anchor G h hS)]
  by_contra! hm
  apply hg
  refine mem_biUnion.mpr ⟨(B,S), mem_product.mpr ⟨mem_powersetCard.mpr ⟨hB,hc⟩,
    mem_powersetCard.mpr ⟨?_,rfl⟩⟩, ?_⟩
  · exact hS.trans (sdiff_subset.trans (common_sub G _ _))
  · dsimp
    rw [if_pos hm]
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨adj_anchor G h hS,hA⟩, mem_singleton_self _⟩

end Graphs

end Erdos714
