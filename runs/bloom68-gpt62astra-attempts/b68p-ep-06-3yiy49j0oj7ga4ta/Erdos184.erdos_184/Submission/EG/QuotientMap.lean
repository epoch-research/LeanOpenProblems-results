import Submission.EG.DenseDefs

/-! The simple quotient: a fresh label per colour and a bijection on the *edges in M*,
although the vertex map need not be injective. -/

namespace EG.Quotient

/-- All three meta labels are strictly above every member of `S`. -/
def tag (S : Finset ℕ) (c : Fin 3) : ℕ := S.sup id + 1 + c.val

theorem tag_notMem (S : Finset ℕ) (c : Fin 3) : tag S c ∉ S := by
  intro hm
  have h : id (tag S c) ≤ S.sup id := Finset.le_sup hm
  simp only [id_eq, tag] at h
  omega

theorem tag_injective (S : Finset ℕ) : Function.Injective (tag S) := by
  intro c d h
  exact Fin.ext (Nat.add_left_cancel h)

/-- Literal identity off the movable part (including on all the pins). -/
def contract (S U Q : Finset ℕ) (col : ℕ → Fin 3) (x : ℕ) : ℕ :=
  if x ∈ U \ Q then tag S (col x) else x

def vertices (S U Q : Finset ℕ) (col : ℕ → Fin 3) : Finset ℕ :=
  S.image (contract S U Q col)

def edges (S U Q : Finset ℕ) (col : ℕ → Fin 3) (M : Edges ℕ) : Edges ℕ :=
  M.image (Sym2.map (contract S U Q col))

/-- Pull a quotient edge set back *inside M*. -/
def pull (S U Q : Finset ℕ) (col : ℕ → Fin 3) (M P : Edges ℕ) : Edges ℕ :=
  M.filter fun e => e.map (contract S U Q col) ∈ P

variable {S U Q : Finset ℕ} {col : ℕ → Fin 3} {M : Edges ℕ} {N : ℕ}
local notation "π" => contract S U Q col

lemma contract_eq_tag {x : ℕ} (hx : x ∈ S) {c : Fin 3} :
    π x = tag S c ↔ x ∈ U \ Q ∧ col x = c := by
  by_cases hm : x ∈ U \ Q
  · simp [contract, hm, (tag_injective S).eq_iff]
  · have h : x ≠ tag S c := fun e => tag_notMem S c (e ▸ hx)
    simp [contract, hm, h]

lemma ordinary_fiber {x y : ℕ} (hx : x ∈ S) (ho : x ∉ U \ Q) (he : π x = π y) :
    y ∉ U \ Q ∧ x = y := by
  rw [contract, if_neg ho] at he
  by_cases hy : y ∈ U \ Q
  · rw [contract, if_pos hy] at he
    exact (tag_notMem S _ (he ▸ hx)).elim
  · simpa [contract, hy] using And.intro hy he

lemma far_end (h : Compressible S U Q col M N) {x z : ℕ} (hx : x ∈ U \ Q)
    (he : s(x,z) ∈ M) : z ∈ S \ U :=
  Finset.mem_sdiff.mpr ⟨(h.onS x z he).2.1, fun hz => h.ex x hx z hz he⟩

/-- In aligned orientations, even a movable endpoint is determined by the image edge:
its other endpoint is fixed, and `Compressible.unique` applies there. -/
private lemma endpoint_unique (h : Compressible S U Q col M N) {x y a b : ℕ}
    (he : s(x,y) ∈ M) (hf : s(a,b) ∈ M) (hxa : π x = π a) (hyb : π y = π b) : x = a := by
  by_cases hx : x ∈ U \ Q
  · have ha := (contract_eq_tag (h.onS a b hf).1).mp
      (hxa.symm.trans (if_pos hx : π x = tag S (col x)))
    have hy := far_end h hx he
    obtain ⟨_, rfl⟩ := ordinary_fiber (Finset.mem_sdiff.mp hy).1
      (fun hm => (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hm).1) hyb
    exact h.unique x hx a ha.1 y hy ha.2.symm he hf
  · exact (ordinary_fiber (h.onS x y he).1 hx hxa).2

lemma edge_injective (h : Compressible S U Q col M N) :
    (M : Set (Sym2 ℕ)).InjOn (Sym2.map π) := by
  intro e he f hf
  induction e using Sym2.inductionOn with | _ x y =>
  induction f using Sym2.inductionOn with | _ a b =>
  intro hef
  rcases Sym2.eq_iff.mp hef with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · apply Sym2.eq_iff.mpr <| Or.inl ⟨endpoint_unique h he hf hxa hyb, ?_⟩
    exact endpoint_unique h (Sym2.eq_swap (a := x) (b := y) ▸ he) (Sym2.eq_swap (a := a) (b := b) ▸ hf) hyb hxa
  · apply Sym2.eq_iff.mpr <| Or.inr ⟨endpoint_unique h he (Sym2.eq_swap (a := a) (b := b) ▸ hf) hxb hya, ?_⟩
    exact endpoint_unique h (Sym2.eq_swap (a := x) (b := y) ▸ he) hf hya hxb

/-- Lift an oriented edge, preserving its orientation. -/
lemma lift_edge {u v : ℕ} (he : s(u,v) ∈ edges S U Q col M) :
    ∃ x y, s(x,y) ∈ M ∧ π x = u ∧ π y = v := by
  obtain ⟨e, he, hmap⟩ := Finset.mem_image.mp he
  induction e using Sym2.inductionOn with | _ x y =>
  rcases Sym2.eq_iff.mp hmap with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨x,y,he,h1,h2⟩
  · exact ⟨y,x,Sym2.eq_swap (a := x) (b := y) ▸ he,h2,h1⟩

lemma on_vertices (h : Compressible S U Q col M N) :
    On (edges S U Q col M) (vertices S U Q col) := by
  intro u v he
  obtain ⟨x,y,hxy,rfl,rfl⟩ := lift_edge he
  obtain ⟨hx,hy,hne⟩ := h.onS _ _ hxy
  exact ⟨Finset.mem_image_of_mem π hx, Finset.mem_image_of_mem π hy, fun heq =>
    hne (endpoint_unique h hxy (Sym2.eq_swap (a := x) (b := y) ▸ hxy) heq heq.symm)⟩

lemma card_vertices (h : Compressible S U Q col M N) :
    (vertices S U Q col).card ≤ S.card - U.card + Q.card + 3 := by
  let K := (Finset.univ : Finset (Fin 3)).image (tag S)
  have hk : K.card ≤ 3 := (Finset.card_image_le).trans_eq (by simp)
  have hs : vertices S U Q col ⊆ (S \ U) ∪ Q ∪ K := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    by_cases hm : x ∈ U \ Q
    · rw [contract, if_pos hm]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rw [contract, if_neg hm]; apply Finset.mem_union_left _
      by_cases hU : x ∈ U
      · exact Finset.mem_union_right _ (by by_contra hQ; exact hm (Finset.mem_sdiff.mpr ⟨hU,hQ⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hU⟩)
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ ((S \ U) ∪ Q).card + K.card := Finset.card_union_le ..
    _ ≤ ((S \ U).card + Q.card) + 3 := Nat.add_le_add (Finset.card_union_le ..) hk
    _ = _ := by rw [Finset.card_sdiff_of_subset h.Usub]

lemma pull_image (h : Compressible S U Q col M N) {B : Edges ℕ} (hb : B ⊆ M) :
    pull S U Q col M (B.image (Sym2.map π)) = B := by
  ext e
  constructor
  · intro he
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp hi
    exact edge_injective h (hb hf) hm heq ▸ hf
  · intro he
    exact Finset.mem_filter.mpr ⟨hb he, Finset.mem_image_of_mem _ he⟩

end EG.Quotient
