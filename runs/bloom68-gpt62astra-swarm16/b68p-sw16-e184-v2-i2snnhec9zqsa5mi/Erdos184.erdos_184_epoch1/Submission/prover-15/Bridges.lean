import FormalConjecturesUtil

/-! # Bridge graph on dense-routing pieces -/

open SimpleGraph
namespace Erdos184.Bridge

variable {V I : Type*}
open scoped Classical in
/-- Oriented bridges from piece `i` to piece `j`, with both ends eligible. -/
noncomputable def links (G : SimpleGraph V) (U : Finset V) (part : V → I) (i j : I) :
    Finset (V × V) :=
  (U ×ˢ U).filter (fun p ↦ G.Adj p.1 p.2 ∧ part p.1 = i ∧ part p.2 = j)

@[simp] lemma mem_links {G : SimpleGraph V} {U : Finset V} {part : V → I} {i j : I}
    {x y : V} : (x,y) ∈ links G U part i j ↔
      x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ part x = i ∧ part y = j := by
  simp only [links, Finset.mem_filter, Finset.mem_product, and_assoc]

lemma card_links_comm (G : SimpleGraph V) (U : Finset V) (part : V → I) (i j : I) :
    (links G U part i j).card = (links G U part j i).card := by
  classical
  apply Finset.card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap)
  · intros; rfl
  · intros; rfl
  · rintro ⟨x,y⟩ h
    rcases mem_links.mp h with ⟨hx,hy,hxy,hi,hj⟩
    exact mem_links.mpr ⟨hy,hx,hxy.symm,hj,hi⟩
  · rintro ⟨x,y⟩ h
    rcases mem_links.mp h with ⟨hx,hy,hxy,hj,hi⟩
    exact mem_links.mpr ⟨hy,hx,hxy.symm,hi,hj⟩

/-- Strong quotient on the set of piece labels. -/
noncomputable def strong (G : SimpleGraph V) (U : Finset V) (part : V → I) (T : ℕ) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ T ≤ (links G U part i j).card
  symm.symm {i j} h := ⟨h.1.symm, by rw [card_links_comm G U part j i]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

@[simp] lemma strong_adj {G : SimpleGraph V} {U : Finset V} {part : V → I} {T : ℕ}
    {i j : I} : (strong G U part T).Adj i j ↔ i ≠ j ∧ T ≤ (links G U part i j).card := Iff.rfl

/-- Boundary across distinct connected components in the strong quotient. -/
def weak (G : SimpleGraph V) (U : Finset V) (part : V → I) (T : ℕ) : SimpleGraph V where
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ ¬(strong G U part T).Reachable (part x) (part y)
  symm.symm {_ _} h := ⟨h.2.1, h.1, h.2.2.1.symm, fun h' ↦ h.2.2.2 h'.symm⟩
  loopless.irrefl _ h := h.2.2.1.ne rfl

@[simp] lemma weak_adj {G : SimpleGraph V} {U : Finset V} {part : V → I} {T : ℕ}
    {x y : V} : (weak G U part T).Adj x y ↔
    x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ ¬(strong G U part T).Reachable (part x) (part y) := Iff.rfl

variable (G : SimpleGraph V) (U : Finset V) (part : V → I) (T : ℕ)

lemma weak_le : weak G U part T ≤ G := fun _ _ h ↦ h.2.2.1

private lemma weak_fiber_le (i j : I) :
    (links (weak G U part T) U part i j).card ≤ T := by
  classical
  by_cases h : (strong G U part T).Reachable i j
  · rw [show links (weak G U part T) U part i j = ∅ by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ hp
      obtain ⟨_,_,⟨_,_,_,hne⟩,rfl,rfl⟩ := mem_links.mp hp
      exact hne h]
    simp
  · have hij : i ≠ j := fun he ↦ h (he ▸ SimpleGraph.Reachable.rfl)
    have hn : ¬ (strong G U part T).Adj i j := fun ha ↦ h ha.reachable
    have ht : (links G U part i j).card < T := lt_of_not_ge (fun h' ↦ hn ⟨hij,h'⟩)
    refine le_trans (Finset.card_le_card ?_) ht.le
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,hxy,hi,hj⟩ := mem_links.mp hp
    exact mem_links.mpr ⟨hx,hy,hxy.2.2.1,hi,hj⟩

open scoped Classical

variable [Fintype V] [Fintype I]

/-- Count ordered boundary edges. -/
lemma twice_card_weak_le : 2 * (weak G U part T).edgeFinset.card ≤ Fintype.card I ^ 2 * T := by
  classical
  set H := weak G U part T
  let φ : H.Dart → I × I := fun d ↦ (part d.fst,part d.snd)
  rw [← SimpleGraph.dart_card_eq_twice_card_edges H]
  change Fintype.card H.Dart ≤ _
  rw [← Finset.card_univ (α := H.Dart)]
  have hf (p : I × I) (_ : p ∈ (Finset.univ : Finset (I × I))) :
      (Finset.univ.filter (fun d : H.Dart ↦ φ d = p)).card ≤ T := by
    rcases p with ⟨i,j⟩
    apply le_trans ?_ (weak_fiber_le G U part T i j)
    apply Finset.card_le_card_of_injOn (f := fun d : H.Dart ↦ d.toProd)
    · intro d hd
      have hh := (Finset.mem_filter.mp hd).2
      have hij : (part d.fst,part d.snd) = (i,j) := hh
      obtain ⟨hi,hj⟩ := Prod.mk.inj hij
      exact mem_links.mpr ⟨d.adj.1,d.adj.2.1,d.adj,hi,hj⟩
    · intro a _ b _ h
      exact SimpleGraph.Dart.ext _ _ h
  simpa [mul_comm, sq] using (Finset.card_le_mul_card_image_of_maps_to
     (fun d (_ : d ∈ (Finset.univ : Finset H.Dart)) ↦ Finset.mem_univ (φ d)) T hf)

/-- Turn the bound on boundary edges into a high-degree-exception bound. -/
lemma bound_hubs (D : ℕ) : D * (Finset.univ.filter (fun x : V ↦ D ≤ (weak G U part T).degree x)).card
    ≤ Fintype.card I ^ 2 * T := by
  classical
  set H := weak G U part T
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : V ↦ D ≤ H.degree x), D := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : V ↦ D ≤ H.degree x), H.degree x :=
      Finset.sum_le_sum fun _ hx ↦ (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, H.degree x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := H.sum_degrees_eq_twice_card_edges ▸ twice_card_weak_le G U part T

/-- A strong-component route skeleton as an injective sequence of labels. -/
structure Skeleton (H : SimpleGraph I) (start finish : I) where
  len : ℕ
  len_lt : len < Fintype.card I
  label : Fin (len + 1) → I
  initial : label 0 = start
  final : label (Fin.last len) = finish
  simple : Function.Injective label
  step : ∀ k : Fin len, H.Adj (label k.castSucc) (label k.succ)

omit [Fintype V] in
lemma exists_skeleton {i j : I} (h : (strong G U part T).Reachable i j) :
    Nonempty (Skeleton (strong G U part T) i j) := by
  classical
  obtain ⟨p,hp⟩ := h.exists_isPath
  refine ⟨⟨p.length,hp.length_lt,fun a ↦ p.getVert a.val,p.getVert_zero,p.getVert_length,?_,?_⟩⟩
  · intro a b hab
    apply Fin.ext
    exact hp.getVert_injOn (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) hab
  · exact fun k ↦ p.adj_getVert_succ k.isLt

omit [Fintype V] in
lemma skeleton_abundance {i j : I} (p : Skeleton (strong G U part T) i j) (k : Fin p.len) :
    T ≤ (links G U part (p.label k.castSucc) (p.label k.succ)).card :=
  (p.step k).2

omit [Fintype V] [Fintype I] in
lemma reaches_or_weak {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) :
    (strong G U part T).Reachable (part x) (part y) ∨ (weak G U part T).Adj x y :=
  by classical exact em' _ |>.elim (fun h ↦ Or.inr ⟨hx,hy,hxy,h⟩) Or.inl

/-- Removing `q` vertices costs at most `2 * q * n` candidate bridges. -/
lemma card_avoiding (B : Finset (V × V)) (X : Finset V) :
    B.card ≤ (B.filter (fun p ↦ p.1 ∉ X ∧ p.2 ∉ X)).card + 2 * X.card * Fintype.card V := by
  classical
  let S : Finset (V × V) := (X ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ X)
  have hc : S.card ≤ 2 * X.card * Fintype.card V := by
    apply (Finset.card_union_le _ _).trans
    simp [two_mul, Nat.mul_comm (Fintype.card V), Nat.add_mul]
  have hsb : B \ S ⊆ B.filter (fun p ↦ p.1 ∉ X ∧ p.2 ∉ X) := by
    rintro ⟨x,y⟩ hp
    simp_all [S]
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (Finset.card_le_card hsb) hc)

end Erdos184.Bridge
