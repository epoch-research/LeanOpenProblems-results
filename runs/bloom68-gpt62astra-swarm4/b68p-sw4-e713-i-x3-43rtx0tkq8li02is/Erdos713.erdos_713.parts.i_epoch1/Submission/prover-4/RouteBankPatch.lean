import Submission.RouteBankRows

/-! Assemble disjoint columns into a patch; choose rows and columns after the
forbidden set is supplied. -/
namespace Erdos713.Routing.BankProof
open Finset
set_option backward.isDefEq.respectTransparency false

private lemma index_finset {V : Type*} {F : Finset V} {n : ℕ} (h : n ≤ F.card) :
    ∃ f : Fin n ↪ V, ∀ k, f k ∈ F := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ F) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h)
  exact ⟨e.trans (.subtype _), fun k ↦ (e k).property⟩

private lemma root_index {V : Type*} {F : Finset V} {p : V} {n : ℕ} (h : n ≤ F.card) (hp : p ∉ F) :
    ∃ f : Side n ↪ V, f none = p ∧ ∀ k, f (some k) ∈ F := by
  obtain ⟨e,he⟩ := index_finset h
  have hnot : p ∉ Set.range e := by rintro ⟨i,rfl⟩; exact hp (he i)
  exact ⟨e.optionElim p hnot, rfl, he⟩

private def joinEmb {α β V : Type*} (f : α ↪ V) (g : β ↪ V) (h : ∀ a b, f a ≠ g b) : α ⊕ β ↪ V where
  toFun := Sum.elim f g
  inj' := by
    rintro (a|b) (a'|b') he
    · exact congrArg Sum.inl (f.injective he)
    · exact (h a b' he).elim
    · exact (h a' b he.symm).elim
    · exact congrArg Sum.inr (g.injective he)

namespace Env
variable {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ} (D : Env W m)

/-- Choose the free rows in a column at the right root. Pairwise disjoint row
blocks imply that at most `|Z|` rows are spoiled, even when `Z` contains a root. -/
lemma pin_rows {M K : ℕ} {S Z : Finset W} {p b : W} (hcol : D.Column S b) (hp : p ∈ S)
    (hZ : Z.card ≤ K) (hS : 1+(M+K) ≤ S.card) :
    ∃ l : Side M ↪ W, l none = p ∧ (∀ i, l i ∈ S) ∧
      ∀ i, i ≠ none → Disjoint (D.rowBlock (l i) b) Z := by
  let bad := S.filter (fun a ↦ ¬Disjoint (D.rowBlock a b) Z)
  have hbad : bad.card ≤ Z.card := by
    apply card_le_card_of_forall_subsingleton (fun a z ↦ z ∈ D.rowBlock a b)
    · intro a ha
      obtain ⟨z,hz,hZ⟩ := not_disjoint_iff.mp (mem_filter.mp ha).2
      exact ⟨z,hZ,hz⟩
    · intro z _ u hu v hv
      by_contra huv
      exact disjoint_left.mp (hcol.sep u (mem_filter.mp hu.1).1 v (mem_filter.mp hv.1).1 huv) hu.2 hv.2
  let F := S \ insert p bad
  have hF : M ≤ F.card := by
    have hcut : S.card ≤ F.card + (insert p bad).card := card_le_card_sdiff_add_card
    have := card_insert_le p bad
    omega
  obtain ⟨l,h₀,hl⟩ := root_index hF (p := p) (by simp [F])
  refine ⟨l,h₀,?_,?_⟩
  · intro i; cases i with
    | none => simpa [h₀] using hp
    | some k => exact (mem_sdiff.mp (hl k)).1
  · rintro (_|k) hi
    · exact (hi rfl).elim
    · obtain ⟨hS,hnot⟩ := mem_sdiff.mp (hl k)
      by_contra hd
      exact hnot (mem_insert_of_mem (mem_filter.mpr ⟨hS,hd⟩))

/-- An indexed two-sided clean grid gives the required embedding, omitting the
root-root witnesses. Rows and payloads are disjoint by within-column cleanness. -/
lemma grid_patch {M : ℕ} {S Z : Finset W} (l r : Side M ↪ W)
    (hS : S ⊆ D.N) (hl : ∀ i, l i ∈ S) (hr : ∀ j, r j ∈ D.N)
    (col : ∀ j, D.Column S (r j))
    (sep : ∀ i j, i ≠ j → Disjoint (D.payload S (r i)) (D.payload S (r j)))
    (lc : ∀ i, i ≠ none → Disjoint (D.rowBlock (l i) (r none)) Z)
    (rc : ∀ j, j ≠ none → Disjoint (D.payload S (r j)) Z) :
    Nonempty (Patch D.H M m D.x (l none) (r none) Z) := by
  have rel (i j : Side M) := (col j).edge (l i) (hl i)
  choose z hz using fun e : Edge M ↦ index_finset (D.wit_spec (rel e.1.1 e.1.2)).2.ge
  have zp (e : Edge M) (k : Fin m) : z e k ∈ D.payload S (r e.1.2) := D.wit_subset_payload (hl _) _ (hz e k)
  have rp (j : Side M) : r j ∈ D.payload S (r j) := mem_insert_self ..
  let w : Edge M × Fin m ↪ W := ⟨fun s ↦ z s.1 s.2, by
    rintro ⟨e,k⟩ ⟨f,k'⟩ (h : z e k = z f k')
    have hj : e.1.2 = f.1.2 := by
      by_contra hn
      exact disjoint_iff_ne.mp (sep _ _ hn) _ (zp e k) _ (zp f k') h
    have hi : e.1.1 = f.1.1 := by
      by_contra hn
      have hf : z f k' ∈ D.wit (l f.1.1) (r e.1.2) := by rw [hj]; exact hz f k'
      exact disjoint_iff_ne.mp ((col e.1.2).sep _ (hl _) _ (hl _) (l.injective.ne hn)) _
        (mem_insert_of_mem (hz e k)) _ (mem_insert_of_mem hf) h
    have hef : e = f := Subtype.ext (Prod.ext hi hj)
    subst f
    exact Prod.ext rfl ((z e).injective h)⟩
  let rwEmb := joinEmb r w (by
    rintro j ⟨e,k⟩
    by_cases hh : j = e.1.2
    · subst j; exact (D.wit_mem (rel _ _) (hz e k)).2.1.ne
    · exact disjoint_iff_ne.mp (sep _ _ hh) _ (rp j) _ (zp e k))
  let f : Piece M m ↪ W := joinEmb l rwEmb (by
    rintro i (j|⟨e,k⟩)
    · exact disjoint_iff_ne.mp (Column.disjoint_rows D (col j)) _ (hl i) _ (rp j)
    · exact disjoint_iff_ne.mp (Column.disjoint_rows D (col e.1.2)) _ (hl i) _ (zp e k))
  refine ⟨⟨f,rfl,rfl,fun i ↦ mem_Nbh.mp (hS (hl i)),fun j ↦ mem_Nbh.mp (hr j),
    fun e k ↦ (D.wit_mem (rel _ _) (hz e k)).1,fun e k ↦ (D.wit_mem (rel _ _) (hz e k)).2.1,?_⟩⟩
  rintro (i|j|⟨e,k⟩) hleft hright
  · exact disjoint_left.mp (lc i (fun hi ↦ hleft (by subst i; rfl))) (mem_insert_self ..)
  · exact disjoint_left.mp (rc j (fun hj ↦ hright (by subst j; rfl))) (rp j)
  · by_cases hj : e.1.2 = none
    · have hi : e.1.1 ≠ none := e.property.resolve_right (not_not.mpr hj)
      have hz' : z e k ∈ D.rowBlock (l e.1.1) (r none) := by
        have ht := hz e k; rw [hj] at ht; exact mem_insert_of_mem ht
      exact disjoint_left.mp (lc _ hi) hz'
    · exact disjoint_left.mp (rc _ hj) (zp e k)

/-- A set of selected columns, including the prescribed first column. -/
structure Bouquet (S Y Z : Finset W) (b : W) (C : Finset W) : Prop where
  pin : b ∈ C
  sub : C ⊆ Y
  sep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (D.payload S i) (D.payload S j)
  clean : ∀ i ∈ C, i ≠ b → Disjoint (D.payload S i) Z

lemma pick_columns {A q d R M K c : ℕ} {S Y Z : Finset W} {b : W} (h : D.Bounds A q d)
    (st : D.Pool d R S Y) (hb : b ∈ Y) (hZ : Z.card ≤ K) (hY : d ≤ c * Y.card)
    (hq : 2*(K+(M+1)*(S.card*m+1))*(2*c) ≤ q) :
    ∃ C, C.card = M+1 ∧ D.Bouquet S Y Z b C := by
  suffices aux : ∀ n ≤ M, ∃ C, C.card = n+1 ∧ D.Bouquet S Y Z b C from aux M le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨{b},by simp,⟨mem_singleton_self _,singleton_subset_iff.mpr hb,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨C,hC,old⟩ := ih (by omega)
    let F := Z ∪ C.biUnion (D.payload S)
    have hF : F.card ≤ K+(M+1)*(S.card*m+1) := calc
      _ ≤ Z.card + (C.biUnion (D.payload S)).card := card_union_le ..
      _ ≤ K + C.card*(S.card*m+1) := Nat.add_le_add hZ (card_biUnion_le_card_mul _ _ _
        (fun i hi ↦ Column.card_payload D (st.clean i (old.sub hi))))
      _ ≤ _ := by rw [hC]; gcongr; omega
    have hh := D.hazard_small h.qpos h.large h.cap F (2*c)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hF)).trans hq)
    have ht : (D.hazard F).card < Y.card := by
      by_contra! hn'
      have hu := hY.trans (Nat.mul_le_mul_left c hn')
      have hd := h.qpos.trans_le h.large
      nlinarith only [hu,hh,hd]
    obtain ⟨v,hv,hnot⟩ := exists_mem_notMem_of_card_lt_card ht
    have hdis := Column.disjoint_payload D (st.clean v hv) hnot
    have hsub {u : W} (hu : u ∈ C) : D.payload S u ⊆ F :=
      fun _ hz ↦ mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hz⟩)
    have hvc : v ∉ C := fun hc ↦ hnot (D.subset_hazard _ (hsub hc (mem_insert_self ..)))
    refine ⟨insert v C,by rw [card_insert_of_notMem hvc,hC],⟨mem_insert_of_mem old.pin,insert_subset hv old.sub,?_,?_⟩⟩
    · intro i hi j hj hne
      rcases mem_insert.mp hi with hiv | hiC
      · subst i
        rcases mem_insert.mp hj with hjv | hjC
        · exact (hne hjv.symm).elim
        · exact hdis.mono_right (hsub hjC)
      · rcases mem_insert.mp hj with hjv | hjC
        · subst j; exact (hdis.mono_right (hsub hiC)).symm
        · exact old.sep i hiC j hjC hne
    · intro i hi hne
      rcases mem_insert.mp hi with hiv | hiC
      · subst i; exact hdis.mono_right subset_union_left
      · exact old.clean i hiC hne

/-- All right roots in a large clean pool work for the *same* left root, and
they work for every later choice of the forbidden set. -/
lemma bank_of_pool {A q d R M K c : ℕ} {S Y : Finset W} {p b : W} (h : D.Bounds A q d)
    (st : D.Pool d R S Y) (hp : p ∈ S) (hb : b ∈ Y) (hS : 1+(M+K) ≤ S.card)
    (hY : d ≤ c * Y.card) (hq : 2*(K+(M+1)*(S.card*m+1))*(2*c) ≤ q) :
    Bank D.H M m K D.x p b := by
  intro Z hZ
  obtain ⟨l,hl₀,hl,lc⟩ := D.pin_rows (st.clean b hb) hp hZ hS
  obtain ⟨C,hC,sel⟩ := D.pick_columns h st hb hZ hY hq
  have hce : M ≤ (C.erase b).card := by rw [card_erase_of_mem sel.pin,hC]; omega
  obtain ⟨r,hr₀,hrr⟩ := root_index hce (p := b) (by simp)
  have hr (j : Side M) : r j ∈ C := by
    cases j with
    | none => rw [hr₀]; exact sel.pin
    | some k => exact (mem_erase.mp (hrr k)).2
  have patch := D.grid_patch l r st.rows hl (fun j ↦ st.cols (sel.sub (hr j)))
    (fun j ↦ st.clean _ (sel.sub (hr j)))
    (fun i j hij ↦ sel.sep _ (hr i) _ (hr j) (r.injective.ne hij))
    (fun i hi ↦ by rw [hr₀]; exact lc i hi)
    (fun j hj ↦ sel.clean _ (hr j) (by rw [← hr₀]; exact r.injective.ne hj))
  simpa only [hl₀,hr₀] using patch

end Env
end Erdos713.Routing.BankProof
