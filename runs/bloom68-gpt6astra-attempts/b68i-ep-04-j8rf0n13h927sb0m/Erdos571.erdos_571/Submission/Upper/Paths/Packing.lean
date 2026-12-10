import Submission.Upper.Paths.Counting

/-!
# Finite greedy selection and packing

The generic finite-family lemmas apply to arbitrary internal-label maps and
endpoint keys. This allows the final anchored-path fibre to use only its middle
internal vertices and its middle endpoint pair, rather than the anchors.

The cardinal bounds are division-free, so no rounding conventions are implicit.
-/

open Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths

section Generic

variable {A L K : Type*}

/-- A maximal independent subfamily covers the original family by conflicts. -/
theorem exists_maximal_independent (P : Finset A) (C : A → A → Prop)
    (hrefl : ∀ p ∈ P, C p p) (hsymm : ∀ p q, C p q → C q p) :
    ∃ S ⊆ P, (S : Set A).Pairwise (fun p q => ¬ C p q) ∧
      ∀ p ∈ P, ∃ q ∈ S, C q p := by
  let candidates : Finset (Finset A) := P.powerset.filter fun (S : Finset A) => (S : Set A).Pairwise (fun p q => ¬ C p q)
  have hempty : (∅ : Finset A) ∈ candidates := by simp [candidates, Set.Pairwise]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hempty⟩
  obtain ⟨hSP, hpair⟩ := Finset.mem_filter.mp hS
  have hsub : S ⊆ P := Finset.mem_powerset.mp hSP
  refine ⟨S, hsub, hpair, ?_⟩
  intro p hp
  by_contra hn
  have hnone : ∀ q ∈ S, ¬ C q p := by simpa using hn
  have hnot : p ∉ S := fun h => hnone p h (hrefl p hp)
  have hpair' : ((insert p S : Finset A) : Set A).Pairwise (fun p q => ¬ C p q) := by
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hpair, ?_⟩
    intro q hq _
    exact ⟨fun h => hnone q hq (hsymm p q h), hnone q hq⟩
  have hcard := hmax (insert p S) (by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hsub), hpair'⟩)
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

/-- Greedy selection in a finite conflict system. Selecting one object deletes
at most `D` objects, hence `|P| ≤ |S| D`. -/
theorem exists_large_independent (P : Finset A) (C : A → A → Prop) (D : ℕ)
    (hrefl : ∀ p ∈ P, C p p) (hsymm : ∀ p q, C p q → C q p)
    (hD : ∀ p ∈ P, (P.filter (C p)).card ≤ D) :
    ∃ S ⊆ P, (S : Set A).Pairwise (fun p q => ¬ C p q) ∧ P.card ≤ S.card * D := by
  obtain ⟨S, hSP, hpair, hcover⟩ := exists_maximal_independent P C hrefl hsymm
  refine ⟨S, hSP, hpair, ?_⟩
  calc
    P.card ≤ (S.biUnion fun q => P.filter (C q)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨q, hq, hqp⟩ := hcover p hp
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hp, hqp⟩⟩
    _ ≤ ∑ q ∈ S, (P.filter (C q)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ S, D := Finset.sum_le_sum fun q hq => hD q (hSP hq)
    _ = _ := by simp

/-- Bound conflicts caused by internal labels or an equal endpoint key. -/
theorem card_label_key_conflicts_le (P : Finset A) (labels : A → Finset L) (key : A → K)
    (r B C : ℕ) (hsize : ∀ p ∈ P, (labels p).card ≤ r)
    (hlabel : ∀ v, (P.filter fun p => v ∈ labels p).card ≤ B)
    (hkey : ∀ e, (P.filter fun p => key p = e).card ≤ C) (p : A) (hp : p ∈ P) :
    (P.filter fun q => ¬ Disjoint (labels p) (labels q) ∨ key q = key p).card ≤ r * B + C := by
  have hsub : (P.filter fun q => ¬ Disjoint (labels p) (labels q)) ⊆
      (labels p).biUnion fun v => P.filter fun q => v ∈ labels q := by
    intro q hq
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨v, hvp, hvq⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.mem_biUnion.mpr ⟨v, hvp, Finset.mem_filter.mpr ⟨hq, hvq⟩⟩
  have hlabels : (P.filter fun q => ¬ Disjoint (labels p) (labels q)).card ≤ r * B := by
    calc
      _ ≤ ((labels p).biUnion fun v => P.filter fun q => v ∈ labels q).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ v ∈ labels p, (P.filter fun q => v ∈ labels q).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ labels p, B := Finset.sum_le_sum fun v _ => hlabel v
      _ = (labels p).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hsize p hp)
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hlabels (hkey (key p)))

/-- Simultaneously make all internal-label sets disjoint and all endpoint keys
distinct, losing a factor of at most `r B + C`. -/
theorem exists_disjoint_labels_distinct_keys (P : Finset A) (labels : A → Finset L)
    (key : A → K) (r B C : ℕ) (hsize : ∀ p ∈ P, (labels p).card ≤ r)
    (hlabel : ∀ v, (P.filter fun p => v ∈ labels p).card ≤ B)
    (hkey : ∀ e, (P.filter fun p => key p = e).card ≤ C) :
    ∃ S ⊆ P,
      (S : Set A).Pairwise (fun p q => Disjoint (labels p) (labels q)) ∧
      Set.InjOn key (S : Set A) ∧ P.card ≤ S.card * (r * B + C) := by
  let conflict := fun p q => ¬ Disjoint (labels p) (labels q) ∨ key q = key p
  obtain ⟨S, hSP, hpair, hcard⟩ := exists_large_independent P conflict (r * B + C)
    (fun _ _ => Or.inr rfl) (by
      intro p q h
      rcases h with h | h
      · exact Or.inl (fun hd => h hd.symm)
      · exact Or.inr h.symm)
    (by intro p hp; simpa only [conflict] using
      card_label_key_conflicts_le P labels key r B C hsize hlabel hkey p hp)
  refine ⟨S, hSP, ?_, ?_, hcard⟩
  · intro p hp q hq hpq
    by_contra hd
    exact hpair hp hq hpq (Or.inl hd)
  · intro p hp q hq heq
    by_contra hpq
    exact hpair hp hq hpq (Or.inr heq.symm)

/-- Maximal disjoint packing, including a precise obstruction for every object
outside the packing. No nonemptiness assumption on label sets is needed. -/
theorem exists_maximal_disjoint_labels (P : Finset A) (labels : A → Finset L) :
    ∃ S ⊆ P, (S : Set A).Pairwise (fun p q => Disjoint (labels p) (labels q)) ∧
      ∀ p ∈ P, p ∈ S ∨ ∃ q ∈ S, ¬ Disjoint (labels q) (labels p) := by
  obtain ⟨S, hSP, hpair, hcover⟩ := exists_maximal_independent P
    (fun p q => p = q ∨ ¬ Disjoint (labels p) (labels q))
    (fun _ _ => Or.inl rfl) (by
      intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (fun hd => h hd.symm))
  refine ⟨S, hSP, ?_, ?_⟩
  · intro p hp q hq hpq
    by_contra hd
    exact hpair hp hq hpq (Or.inr hd)
  · intro p hp
    obtain ⟨q, hq, h⟩ := hcover p hp
    rcases h with rfl | h
    · exact Or.inl hq
    · exact Or.inr ⟨q, hq, h⟩

/-- The union of a maximal packing is a hitting set, if each object's labels are
nonempty. It has at most `r |S|` vertices. -/
theorem exists_disjoint_packing_hitting (P : Finset A) (labels : A → Finset L) (r : ℕ)
    (hsize : ∀ p ∈ P, (labels p).card ≤ r) (hne : ∀ p ∈ P, (labels p).Nonempty) :
    ∃ S ⊆ P, (S : Set A).Pairwise (fun p q => Disjoint (labels p) (labels q)) ∧
      (S.biUnion labels).card ≤ S.card * r ∧
      ∀ p ∈ P, ∃ v ∈ S.biUnion labels, v ∈ labels p := by
  obtain ⟨S, hSP, hpair, hcover⟩ := exists_maximal_disjoint_labels P labels
  refine ⟨S, hSP, hpair, ?_, ?_⟩
  · calc
      _ ≤ ∑ p ∈ S, (labels p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S, r := Finset.sum_le_sum fun p hp => hsize p (hSP hp)
      _ = _ := by simp
  · intro p hp
    rcases hcover p hp with hmem | ⟨q, hq, hd⟩
    · obtain ⟨v, hv⟩ := hne p hp
      exact ⟨v, Finset.mem_biUnion.mpr ⟨p, hmem, hv⟩, hv⟩
    · obtain ⟨v, hvq, hvp⟩ := Finset.not_disjoint_iff.mp hd
      exact ⟨v, Finset.mem_biUnion.mpr ⟨q, hq, hvq⟩, hvp⟩

/-- Counting from any hitting set and bounded label multiplicities. -/
theorem card_le_hitting_mul (P : Finset A) (labels : A → Finset L) (Z : Finset L) (B : ℕ)
    (hcover : ∀ p ∈ P, ∃ v ∈ Z, v ∈ labels p)
    (hB : ∀ v ∈ Z, (P.filter fun p => v ∈ labels p).card ≤ B) :
    P.card ≤ Z.card * B := by
  calc
    _ ≤ (Z.biUnion fun v => P.filter fun p => v ∈ labels p).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨v, hv, hvp⟩ := hcover p hp
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hp, hvp⟩⟩
    _ ≤ ∑ v ∈ Z, (P.filter fun p => v ∈ labels p).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Z, B := Finset.sum_le_sum hB
    _ = _ := by simp

/-- A forbidden set meets at most its own size in a family of pairwise disjoint
label sets. This is the collision-avoidance estimate used when lifting links. -/
theorem card_meeting_disjoint_labels_le (S : Finset A) (labels : A → Finset L)
    (hpair : (S : Set A).Pairwise (fun p q => Disjoint (labels p) (labels q))) (Z : Finset L) :
    (S.filter fun p => ¬ Disjoint (labels p) Z).card ≤ Z.card := by
  let bad := S.filter fun p => ¬ Disjoint (labels p) Z
  have hw (p : bad) : ∃ v ∈ labels p.val, v ∈ Z :=
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp p.property).2
  let f : bad → Z := fun p => ⟨(hw p).choose, (hw p).choose_spec.2⟩
  have hf : Function.Injective f := by
    intro p q heq
    apply Subtype.ext
    by_contra hpq
    have hd := hpair (Finset.mem_filter.mp p.property).1 (Finset.mem_filter.mp q.property).1 hpq
    have heq' : (hw p).choose = (hw q).choose := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp hd (hw p).choose_spec.1
      (heq'.symm ▸ (hw q).choose_spec.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem exists_disjoint_labels_avoiding (S : Finset A) (labels : A → Finset L)
    (hpair : (S : Set A).Pairwise (fun p q => Disjoint (labels p) (labels q))) (Z : Finset L)
    (hsize : Z.card < S.card) : ∃ p ∈ S, Disjoint (labels p) Z := by
  obtain ⟨p, hp, hpbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((card_meeting_disjoint_labels_le S labels hpair Z).trans_lt hsize)
  refine ⟨p, hp, ?_⟩
  by_contra hd
  exact hpbad (Finset.mem_filter.mpr ⟨hp, hd⟩)

end Generic

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The path-specialized greedy selection, with ordered endpoint pairs. -/
theorem exists_disjoint_internal_distinct_endpoints (P : Finset (Path G k)) (B C : ℕ)
    (hvertex : ∀ v, (P.filter fun p => v ∈ p.internal).card ≤ B)
    (hpair : ∀ e, (P.filter fun p => p.endpoints = e).card ≤ C) :
    ∃ S ⊆ P, (S : Set (Path G k)).Pairwise (fun p q => Disjoint p.internal q.internal) ∧
      Set.InjOn Path.endpoints (S : Set (Path G k)) ∧
      P.card ≤ S.card * ((k - 1) * B + C) := by
  apply exists_disjoint_labels_distinct_keys P Path.internal Path.endpoints (k - 1) B C
    (fun p _ => le_of_eq p.card_internal) hvertex
  intro e
  convert hpair e using 1
  congr 1
  ext p
  simp

/-- Maximal internally disjoint paths yield a small internal hitting set. -/
theorem exists_internal_packing_hitting (P : Finset (Path G k)) (hk : 2 ≤ k) :
    ∃ S ⊆ P, (S : Set (Path G k)).Pairwise (fun p q => Disjoint p.internal q.internal) ∧
      (S.biUnion Path.internal).card ≤ S.card * (k - 1) ∧
      ∀ p ∈ P, ∃ v ∈ S.biUnion Path.internal, v ∈ p.internal := by
  apply exists_disjoint_packing_hitting P Path.internal (k - 1)
  · intro p _; exact le_of_eq p.card_internal
  · intro p _
    apply Finset.card_pos.mp
    rw [p.card_internal]
    omega

/-- A large enough family with bounded internal-vertex multiplicities contains
`h` internally disjoint paths. This is the packing step of manuscript Lemma 4. -/
theorem exists_many_internal_disjoint (P : Finset (Path G k)) (hk : 2 ≤ k) (B h : ℕ)
    (hvertex : ∀ v, (P.filter fun p => v ∈ p.internal).card ≤ B)
    (hlarge : (h - 1) * (k - 1) * B < P.card) :
    ∃ S ⊆ P, h ≤ S.card ∧
      (S : Set (Path G k)).Pairwise (fun p q => Disjoint p.internal q.internal) := by
  obtain ⟨S, hSP, hpair, hsize, hcover⟩ := exists_internal_packing_hitting P hk
  refine ⟨S, hSP, ?_, hpair⟩
  have hcount := card_le_hitting_mul P Path.internal (S.biUnion Path.internal) B hcover
    (fun v _ => hvertex v)
  by_contra hh
  have hs : S.card ≤ h - 1 := by omega
  have hbound : P.card ≤ (h - 1) * (k - 1) * B :=
    hcount.trans (Nat.mul_le_mul_right B
      (hsize.trans (Nat.mul_le_mul_right (k - 1) hs)))
  omega

/-- More internally disjoint paths than forbidden vertices supply a path avoiding
the forbidden set entirely, provided their endpoints are not forbidden. -/
theorem exists_path_avoiding (S : Finset (Path G k))
    (hpair : (S : Set (Path G k)).Pairwise (fun p q => Disjoint p.internal q.internal))
    (Z : Finset V) (hsize : Z.card < S.card)
    (hstart : ∀ p ∈ S, p.start ∉ Z) (hfinish : ∀ p ∈ S, p.finish ∉ Z) :
    ∃ p ∈ S, Disjoint p.vertices Z := by
  obtain ⟨p, hp, hd⟩ := exists_disjoint_labels_avoiding S Path.internal hpair Z hsize
  exact ⟨p, hp, (p.disjoint_vertices_iff Z).mpr ⟨hstart p hp, hfinish p hp, hd⟩⟩

end Erdos571Proof.Paths
