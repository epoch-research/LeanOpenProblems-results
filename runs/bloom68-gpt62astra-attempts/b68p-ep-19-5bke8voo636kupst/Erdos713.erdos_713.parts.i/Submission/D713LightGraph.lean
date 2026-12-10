import Submission.D713LightMarks

/-! One undirected edge per light first diagonal; the labels come from one
square, not the union over its representatives. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open SimpleGraph Finset Function Heavy Route
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} (D : Deck G) {θ : ℝ}

abbrev light := D.books \ D.heavy
abbrev diag (f : Tuple V) := s(f A,f V₁)
def Realized (e : Sym2 V) := ∃ f ∈ light D, diag f = e

def graph : SimpleGraph V where
  Adj x y := Realized D s(x,y)
  symm := ⟨fun x y h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by
    rintro x ⟨f,hf,e⟩; rcases Sym2.eq_iff.mp e with ⟨h,k⟩|⟨h,k⟩ <;>
      exact (by decide : A ≠ V₁) (D.inj _ (mem_sdiff.mp hf).1 (h.trans k.symm))⟩

def rep {e : Sym2 V} (h : Realized D e) := h.choose

theorem rep_spec {e} (h : Realized D e) : rep D h ∈ D.books ∧ diag (rep D h) = e :=
  ⟨(mem_sdiff.mp h.choose_spec.1).1,h.choose_spec.2⟩

def label (θ : ℝ) (e : Sym2 V) := if h : Realized D e then insert (rep D h U) (token D θ (rep D h B)) else ∅

theorem label_eq {x y} (h : (graph D).Adj x y) : label D θ s(x,y) = insert (rep D h U) (token D θ (rep D h B)) := dif_pos h

theorem ends {x y} (h : (graph D).Adj x y) :
    (rep D h A = x ∧ rep D h V₁ = y) ∨ (rep D h A = y ∧ rep D h V₁ = x) := Sym2.eq_iff.mp (rep_spec D h).2

def shore := univ.filter (HasRole D A)

theorem cross : Cross (graph D) (shore D) := by
  intro x y h; have hb := (rep_spec D h).1
  have pos : rep D h A ∈ shore D := mem_filter.mpr ⟨mem_univ _,_,hb,rfl⟩
  have neg : rep D h V₁ ∉ shore D := fun hz ↦ (by decide : A ≠ V₁) (role_unique D (mem_filter.mp hz).2 ⟨_,hb,rfl⟩)
  rcases ends D h with ⟨e,k⟩|⟨e,k⟩ <;> rw [e] at pos <;> rw [k] at neg <;> tauto

theorem au : (bookCount kk).Adj A U := book_flag.mpr (Or.inl rfl)
theorem vu : (bookCount kk).Adj V₁ U := book_flag.mpr (Or.inr (Or.inr rfl))

theorem square {x y} (h : (graph D).Adj x y) {i : Role} (hi : i = B ∨ i = U) :
    G.Adj x (rep D h i) ∧ G.Adj y (rep D h i) := by
  have hb := (rep_spec D h).1
  have ha := D.legal _ hb A i (hi.elim (· ▸ spine) (· ▸ au))
  have hv := D.legal _ hb V₁ i (hi.elim (· ▸ lastEdge) (· ▸ vu))
  rcases ends D h with ⟨e,k⟩|⟨e,k⟩ <;> rw [e] at ha <;> rw [k] at hv <;> exact ⟨by assumption,by assumption⟩

theorem distinct_at {x y v} (h : (graph D).Adj x y) (h' : (graph D).Adj x v) {i : Role}
    (hi : i = B ∨ i = U) (eqn : rep D h i = rep D h' i) : y = v := by
  have b := (rep_spec D h).1; have b' := (rep_spec D h').1
  have aux {j k : Role} (a : rep D h j = x) (a' : rep D h' k = x) (adj : (bookCount kk).Adj j i) : y = v := by
    have e := a.trans a'.symm; obtain rfl := D.sorted _ b _ b' j k e
    have same := D.apart _ b _ b' _ _ adj e eqn
    have := (rep_spec D h).2.symm.trans ((congrArg diag same).trans (rep_spec D h').2)
    rcases Sym2.eq_iff.mp this with e|e; exact e.2; exact e.2.trans e.1
  rcases ends D h with e|e <;> rcases ends D h' with k|k
  · exact aux e.1 k.1 (hi.elim (· ▸ spine) (· ▸ au))
  · exact aux e.1 k.2 (hi.elim (· ▸ spine) (· ▸ au))
  · exact aux e.2 k.1 (hi.elim (· ▸ lastEdge) (· ▸ vu))
  · exact aux e.2 k.2 (hi.elim (· ▸ lastEdge) (· ▸ vu))

theorem local_bound {c C θ} (reg : D.Regular c C) (hc : 0<c) (hC : 0<C) (hθ : 0<θ)
    (hn : 0 < Fintype.card V) : Local (G := graph D) (label D θ) univ (quota c C θ) := by
  constructor
  · intro x _ y hy; rw [label_eq D (mem_filter.mp hy).2]; exact (card_insert_le ..).trans (token_size D hθ _)
  · intro x _ z
    let row₀ := row (graph D) univ x
    let f (y : V) (i : Role) := if h : (graph D).Adj x y then rep D h i else x
    have inj i (hi : i = B ∨ i = U) : Set.InjOn (fun y ↦ f y i) row₀ := by
      intro y hy v hv e; have h := (mem_filter.mp hy).2; have h' := (mem_filter.mp hv).2
      exact distinct_at D h h' hi (by simpa only [f,dif_pos h,dif_pos h'] using e)
    let S := row₀.filter fun y ↦ f y U = z
    let T := row₀.filter fun y ↦ f y B ∈ owners D θ z
    have one : S.card ≤ 1 := card_le_one.mpr fun a ha b hb ↦ inj U (Or.inr rfl) (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have bnd : T.card ≤ (owners D θ z).card := card_le_card_of_injOn (fun y ↦ f y B) (fun _ hy ↦ (mem_filter.mp hy).2) (fun _ hy _ hy' ↦ inj B (Or.inl rfl) (mem_filter.mp hy).1 (mem_filter.mp hy').1)
    have sub : row₀.filter (fun y ↦ z ∈ label D θ s(x,y)) ⊆ S ∪ T := by
      intro y hy; obtain ⟨hr,hit⟩ := mem_filter.mp hy; have h := (mem_filter.mp hr).2
      rw [label_eq D h,mem_insert] at hit
      rcases hit with hit|hit
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,by simpa only [f,dif_pos h] using hit.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,mem_filter.mpr ⟨mem_univ _,by simpa only [f,dif_pos h] using hit⟩⟩)
    have bnd' := owners_size D reg hc hC hθ hn z
    exact (card_le_card sub).trans ((card_union_le ..).trans (by omega))
end
end D713.Pack.Light
