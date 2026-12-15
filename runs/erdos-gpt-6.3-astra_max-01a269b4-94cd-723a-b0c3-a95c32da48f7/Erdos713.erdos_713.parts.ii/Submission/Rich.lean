import Submission.Affine

/-! ## Dependent random choice with exceptional vertices

We allow up to `s` vertices in one color class to have arbitrary degree, while all
other vertices of that class have degree at most `s`. The exceptional vertices
can be placed at the `s` distinct vertices used for the initial sampling.
-/

open Finset SimpleGraph Filter Asymptotics

namespace Erdos713

section DRC

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s q : ℕ}

open scoped Classical in
noncomputable def cn (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun x => ∀ y ∈ S, G.Adj x y

lemma mem_cn {x : V} {S : Finset V} : x ∈ cn G S ↔ ∀ y ∈ S, G.Adj x y := by
  classical
  simp [cn]

lemma cn_anti : Antitone (cn G) := by
  intro U W h x hx
  exact mem_cn.mpr fun y hy => mem_cn.mp hx y (h hy)

lemma cn_sym {S T : Finset V} : S ⊆ cn G T ↔ T ⊆ cn G S := by
  have h {A B : Finset V} (hab : A ⊆ cn G B) : B ⊆ cn G A := by
    intro y hy
    exact mem_cn.mpr fun x hx => (mem_cn.mp (hab hx) _ hy).symm
  exact ⟨h,h⟩

lemma cn_stars (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ∑ v, (G.degree v).choose s = ∑ S ∈ univ.powersetCard s, (cn G S).card := by
  classical
  let R : V → Finset V → Prop := fun v S => ∀ x ∈ S, G.Adj v x
  let A := univ.powersetCard s (α := V)
  have key (v : V) : A.bipartiteAbove R v = (G.neighborFinset v).powersetCard s := by
    ext S
    simp [mem_bipartiteAbove,A,R,mem_powersetCard,subset_iff,and_comm]
  have key' (S : Finset V) : univ.bipartiteBelow R S = cn G S := by
    ext v; simp [mem_bipartiteBelow,mem_cn,R]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := A) R
  simp_rw [key,key',card_powersetCard,card_neighborFinset_eq_degree] at h
  exact h

/-- A clean set in a common neighborhood: all its small subsets have many common neighbors. -/
def Rich (G : SimpleGraph V) (s q : ℕ) : Prop :=
  ∃ U W : Finset V, U.card = s ∧ W ⊆ cn G U ∧ q ≤ W.card ∧
    ∀ S ⊆ W, S.card ≤ s → q ≤ (cn G S).card

lemma stars_of_not_rich (G : SimpleGraph V) [DecidableRel G.Adj] (h : ¬Rich G s q) :
    ∑ v, (G.degree v).choose s ≤ (Fintype.card V).choose s * (q + s + s * q^s) := by
  classical
  let A := univ.powersetCard s (α := V)
  let B := A.filter fun S => (cn G S).card < q
  let R : Finset V → Finset V → Prop := fun U S => S ⊆ cn G U
  have hcard : A.card = (Fintype.card V).choose s := by simp [A]
  have hbad : ∑ U ∈ A, (B.bipartiteAbove R U).card ≤ A.card * q^s := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    have hb : B.card ≤ A.card := card_filter_le _ _
    apply le_trans _ (Nat.mul_le_mul_right _ hb)
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro S hS
    have hc := (mem_filter.mp hS).2
    have hs : A.bipartiteBelow R S ⊆ (cn G S).powersetCard s := by
      intro U hu
      obtain ⟨hU,hR⟩ := (mem_bipartiteBelow R).mp hu
      exact mem_powersetCard.mpr ⟨cn_sym.mp hR, (mem_powersetCard.mp hU).2⟩
    apply (card_le_card hs).trans
    rw [card_powersetCard]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hc.le _)
  have hU (U : Finset V) (hu : U ∈ A) : (cn G U).card ≤
      q + s + s * (B.bipartiteAbove R U).card := by
    let T := B.bipartiteAbove R U
    let D := T.biUnion id
    have hd : D.card ≤ s * T.card := by
      apply card_biUnion_le.trans
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro S hs
      exact (mem_powersetCard.mp (mem_filter.mp ((mem_bipartiteAbove R).mp hs).1).1).2.le
    let W := cn G U \ D
    by_contra! hlt
    have hw : q + s ≤ W.card := by
      have h' : (cn G U).card ≤ W.card + D.card := card_le_card_sdiff_add_card
      change q + s + s * T.card < _ at hlt
      omega
    apply h
    refine ⟨U,W,(mem_powersetCard.mp hu).2, sdiff_subset, by omega, ?_⟩
    intro S hs hc
    by_contra! ht
    obtain ⟨L,hl,hwL,he⟩ := exists_subsuperset_card_eq hs hc (by omega)
    have htL : L ∈ T := (mem_bipartiteAbove R).mpr
      ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,
        lt_of_le_of_lt (card_le_card (cn_anti hl)) ht⟩,hwL.trans sdiff_subset⟩
    have hi : 0 < s := by
      by_contra! hz
      have h1 : S = ∅ := card_eq_zero.mp (by omega)
      have h2 : W ⊆ cn G S := by
        rw [h1]; intro x _; simp [mem_cn]
      exact (not_le.mpr ht) ((show q ≤ W.card by omega).trans (card_le_card h2))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
    exact (mem_sdiff.mp (hwL hx)).2 (mem_biUnion.mpr ⟨L,htL,hx⟩)
  rw [cn_stars,← hcard]
  apply (sum_le_sum hU).trans
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  calc
    _ ≤ A.card * (q+s) + s * (A.card * q^s) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hbad) _
    _ = _ := by ring

end DRC

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s q : ℕ} {H : SimpleGraph (Fin q)}

open scoped Classical in
/-- `H` has a color class with at most `s` vertices of degree greater than `s`.
Here `A` is the *other* color class. -/
def FewHigh (H : SimpleGraph (Fin q)) (s : ℕ) : Prop :=
  ∃ A : Finset (Fin q), (∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A)) ∧
    (Aᶜ.filter fun x => s < H.degree x).card ≤ s

lemma FewHigh.embed (h : FewHigh H s) (hr : Rich G s q) : H ⊑ G := by
  classical
  obtain ⟨A,ha,hk⟩ := h
  obtain ⟨U,W,hU,hW,hWc,hm⟩ := hr
  have hdis (x) (hx : x ∈ W) : x ∉ U :=
    fun hu => (mem_cn.mp (hW hx) _ hu).ne rfl
  obtain ⟨i⟩ : Nonempty (Fin q ↪ ↥W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hWc)
  let g : Fin q → V := fun x => i x
  have hg : Function.Injective g := Subtype.val_injective.comp i.injective
  have hw (x) : g x ∈ W := (i x).property
  let T : Fin q → Finset V := fun x => if x ∈ A then {g x} else
    if s < H.degree x then U else cn G ((H.neighborFinset x).image g)
  have hT (S : Finset (Fin q)) : S.card ≤ (S.biUnion T).card := by
    by_cases he : ∃ x ∈ S, x ∉ A ∧ H.degree x ≤ s
    · obtain ⟨x,hx,hxa,hxd⟩ := he
      have hc : q ≤ (T x).card := by
        rw [show T x = _ from if_neg hxa, if_neg (not_lt.mpr hxd)]
        exact hm _ (image_subset_iff.mpr fun z _ => hw z)
          (by rw [card_image_of_injective _ hg, card_neighborFinset_eq_degree]; exact hxd)
      exact (show S.card ≤ q by simpa using card_le_univ S).trans
        (hc.trans (card_le_card (subset_biUnion_of_mem T hx)))
    have hsh (x) (hx : x ∈ S \ A) : T x = U := by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      have hh : s < H.degree x := lt_of_not_ge fun h => he ⟨x,h₁,h₂,h⟩
      simp [T,h₂,hh]
    have h₁ : (S ∩ A).image g ⊆ S.biUnion T := by
      apply image_subset_iff.mpr
      intro x hx
      obtain ⟨hs,ha⟩ := mem_inter.mp hx
      exact subset_biUnion_of_mem T hs (by simp [T,ha])
    have hcard : ((S ∩ A).image g).card = (S ∩ A).card := card_image_of_injective _ hg
    by_cases hne : (S \ A).Nonempty
    · obtain ⟨x,hx⟩ := hne
      have h₂ : U ⊆ S.biUnion T := by
        rw [← hsh x hx]; exact subset_biUnion_of_mem T (mem_sdiff.mp hx).1
      have h₃ : Disjoint ((S ∩ A).image g) U := by
        refine disjoint_left.mpr ?_
        intro v hv
        obtain ⟨z,_,rfl⟩ := mem_image.mp hv
        exact hdis _ (hw z)
      have h₄ : S \ A ⊆ Aᶜ.filter fun z => s < H.degree z := by
        intro z hz
        obtain ⟨h₅,h₆⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_compl.mpr h₆,lt_of_not_ge fun h => he ⟨z,h₅,h₆,h⟩⟩
      have hd := (card_le_card h₄).trans hk
      apply le_trans _ (card_le_card (union_subset h₁ h₂))
      rw [card_union_of_disjoint h₃, hcard, hU]
      have := card_sdiff_add_card_inter S A
      omega
    apply le_trans _ (card_le_card h₁)
    rw [hcard, inter_eq_left.mpr (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hne))]
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hT
  have hg' {x} (hx : x ∈ A) : f x = g x := by simpa [T,hx] using ht x
  have hc {x y} (he : H.Adj x y) (hx : x ∈ A) : G.Adj (f x) (f y) := by
    rw [hg' hx]
    have hy := (ha he).mp hx
    by_cases hd : s < H.degree y
    · exact mem_cn.mp (hW (hw x)) _ (by simpa [T,hy,hd] using ht y)
    · have h' : f y ∈ cn G ((H.neighborFinset y).image g) := by simpa [T,hy,hd] using ht y
      exact (mem_cn.mp h' _ (mem_image_of_mem g ((H.mem_neighborFinset _ _).mpr he.symm))).symm
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  intro x y hxy
  by_cases hx : x ∈ A
  · exact hc hxy hx
  · exact (hc hxy.symm ((ha hxy.symm).mpr hx)).symm

lemma few_high_bound (hs : 0 < s) (h : FewHigh H s) (n : ℕ) :
    extremalNumber n H ^ s ≤ ((2 * s)^s + 2^s * s.factorial * (q+s+s*q^s)) * n ^ (s-1+s) := by
  rcases Nat.eq_zero_or_pos (extremalNumber n H) with hk|hk
  · rw [hk, zero_pow hs.ne']; exact Nat.zero_le _
  have hlt : extremalNumber n H - 1 < extremalNumber (Fintype.card (Fin n)) H := by
    rw [Fintype.card_fin]; omega
  obtain ⟨G, _, hG, hsize⟩ := (lt_extremalNumber_iff H _).mp hlt
  have hbound := star_power_of_count G hs (stars_of_not_rich G fun hr => hG (h.embed hr))
  rw [Fintype.card_fin] at hbound
  exact (Nat.pow_le_pow_left (show extremalNumber n H ≤ G.edgeFinset.card by omega) s).trans hbound

lemma few_high_exponent {α c : ℝ} (hs : 0 < s) (h : FewHigh H s) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α * s ≤ 2 * s - 1 := by
  let C := (2 * s)^s + 2^s * s.factorial * (q+s+s*q^s)
  have h' : α * s ≤ ((s - 1 + s : ℕ) : ℝ) := by
    apply upper_of_monomial hc hf (C := (C : ℝ))
    apply Eventually.frequently
    filter_upwards with n
    rw [Real.rpow_natCast]
    exact_mod_cast few_high_bound hs h n
  rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_one] at h'
  linarith

theorem exponent_square_few {α c : ℝ} (hsq : squareGraph ⊑ H) (h : FewHigh H 2)
    (hc : 0 < c) (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α = 3/2 := by
  have hu := few_high_exponent (by decide) h hc hf
  have hl := lower_exponent_square hsq hc hf
  push_cast at hu
  linarith

end Erdos713
