import Submission.Core

/-! Edge pullback, fresh common middles, and the incidence account for one tour. -/
namespace EG.Lift
open SimpleGraph

def common (R : ES) (Z : VS) (x y : ℕ) : VS := Z.filter fun z ↦ s(x,z) ∈ R ∧ s(y,z) ∈ R

/-- Only collisions on actual body vertices impose a reservoir requirement. -/
structure Setup (B R : ES) (X Z : VS) (π : ℕ → ℕ) (D : ℕ) : Prop where
  separate : Disjoint B R
  cleared : Disjoint (verts B) Z
  outside : Disjoint X Z
  uniqueEdge : Set.InjOn (Sym2.map π) (B : Set (Sym2 ℕ))
  degree : ∀ x ∈ X, deg B x ≤ D
  collision : ∀ x ∈ verts B, ∀ y ∈ verts B, x ≠ y → π x = π y →
    x ∈ X ∧ y ∈ X ∧ 3*D < (common R Z x y).card

def pull (B : ES) (π : ℕ → ℕ) (A : ES) : ES := B.filter fun e ↦ Sym2.map π e ∈ A

@[simp] lemma mem_pull {B : ES} {π : ℕ → ℕ} {A : ES} {e : Sym2 ℕ} :
    e ∈ pull B π A ↔ e ∈ B ∧ Sym2.map π e ∈ A := Finset.mem_filter

lemma pull_insert {B : ES} {π : ℕ → ℕ} (hi : Set.InjOn (Sym2.map π) (B : Set (Sym2 ℕ)))
    {e : Sym2 ℕ} (he : e ∈ B) (A : ES) : pull B π (insert (Sym2.map π e) A) = insert e (pull B π A) := by
  ext f; simp only [mem_pull, Finset.mem_insert]
  constructor
  · rintro ⟨hf, h | h⟩
    · exact Or.inl (hi hf he h)
    · exact Or.inr ⟨hf, h⟩
  · rintro (rfl | h)
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨h.1, Or.inr h.2⟩

lemma orient {A : ES} {π : ℕ → ℕ} {i j : ℕ} (h : s(i,j) ∈ A.image (Sym2.map π)) :
    ∃ x y, s(x,y) ∈ A ∧ π x = i ∧ π y = j := by
  obtain ⟨e, he, hi⟩ := Finset.mem_image.mp h
  induction e using Sym2.inductionOn with | _ x y =>
    rcases Sym2.eq_iff.mp hi with h | h
    · exact ⟨x,y,he,h⟩
    · exact ⟨y,x,Sym2.eq_swap ▸ he,h.2,h.1⟩

lemma verts_mono {A B : ES} (h : A ⊆ B) : verts A ⊆ verts B := by
  intro v hv; obtain ⟨e,he,ht⟩ := Finset.mem_biUnion.mp hv; exact Finset.mem_biUnion.mpr ⟨e,h he,ht⟩

lemma ends_mem {A : ES} {x y : ℕ} (h : s(x,y) ∈ A) : x ∈ verts A ∧ y ∈ verts A := by
  constructor <;> apply Finset.mem_biUnion.mpr <;> exact ⟨_, h, by simp⟩

lemma deg_pos {A : ES} {x : ℕ} (h : x ∈ verts A) : 0 < deg A x := by
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp h
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, by simpa using hx⟩⟩

lemma deg_mono {A B : ES} (h : A ⊆ B) (x : ℕ) : deg A x ≤ deg B x := Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma deg_union_le (A B : ES) (x : ℕ) : deg (A ∪ B) x ≤ deg A x + deg B x := by
  simp only [deg, Finset.filter_union]; apply Finset.card_union_le

lemma deg_add {A B : ES} (h : Disjoint A B) (x : ℕ) : deg (A ∪ B) x = deg A x + deg B x := by
  simp only [deg, Finset.filter_union]; apply Finset.card_union_of_disjoint (h.mono (Finset.filter_subset ..) (Finset.filter_subset ..))

/-- At an end `x` the forbidden centers from old spokes inject into the old star. -/
lemma blocked_le (Z : VS) (F : ES) (x : ℕ) : (Z.filter fun z ↦ s(x,z) ∈ F).card ≤ deg F x := by
  let K := Z.filter fun z ↦ s(x,z) ∈ F
  have hi : Set.InjOn (fun z ↦ s(x,z)) (K : Set ℕ) := by
    intro a _ b _ h; rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  rw [show (Z.filter fun z ↦ s(x,z) ∈ F) = K from rfl, ← Finset.card_image_of_injOn hi]
  apply Finset.card_le_card; intro e he
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, by simp⟩

lemma fresh_middle {R F : ES} {Z : VS} {x y D : ℕ} (h : 3*D < (common R Z x y).card)
    (hx : deg F x ≤ D) (hy : deg F y ≤ D) (guard : List ℕ) :
    ∃ z ∈ Z, s(x,z) ∈ R ∧ s(y,z) ∈ R ∧ s(x,z) ∉ F ∧ s(y,z) ∉ F ∧ z ∉ guard.take D := by
  let K := Z.filter fun z ↦ s(x,z) ∈ F
  let L := Z.filter fun z ↦ s(y,z) ∈ F
  let bad := K ∪ L ∪ (guard.take D).toFinset
  have hk : K.card ≤ D := (blocked_le ..).trans hx
  have hl : L.card ≤ D := (blocked_le ..).trans hy
  have hg := (List.toFinset_card_le _).trans (List.length_take_le D guard)
  have hb : bad.card ≤ 3*D := by
    have := Finset.card_union_le K L
    have := Finset.card_union_le (K ∪ L) (guard.take D).toFinset
    dsimp [bad]; omega
  obtain ⟨z,hz,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (hb.trans_lt h)
  obtain ⟨hz,hx,hy⟩ := Finset.mem_filter.mp hz
  simp [bad,K,L,hz] at hn
  exact ⟨z,hz,hx,hy,by tauto⟩

/-- A tour uses at most one spoke at each nonmiddle. `p` specifies its
possible physical terminal ends, not the whole fibre of the quotient. -/
structure Batch (p : ℕ → Prop) (Z : VS) (U : ES) : Prop where
  ends : ∀ e ∈ U, ∃ t, p t ∧ t ∉ Z ∧ ∃ z ∈ Z, e = s(t,z)
  once : ∀ t ∉ Z, deg U t ≤ 1

namespace Batch
variable {p q r : ℕ → Prop} {Z : VS} {U V : ES}

lemma empty (p : ℕ → Prop) (Z : VS) : Batch p Z ∅ := ⟨by simp, by simp [deg]⟩

lemma mono (h : Batch p Z U) (hp : ∀ t, p t → q t) : Batch q Z U := by
  refine ⟨?_,h.once⟩; intro e he; obtain ⟨t,ht,hn,h⟩ := h.ends e he; exact ⟨t,hp t ht,hn,h⟩

lemma label (h : Batch p Z U) {e : Sym2 ℕ} (he : e ∈ U) {t : ℕ} (hn : t ∉ Z) (ht : t ∈ e) : p t := by
  obtain ⟨w,hw,_,z,hz,rfl⟩ := h.ends e he
  rcases Sym2.mem_iff.mp ht with rfl | rfl
  · exact hw
  · exact (hn hz).elim

lemma zero (h : Batch p Z U) {t : ℕ} (ht : t ∉ Z) (hn : ¬p t) : deg U t = 0 := by
  apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
  obtain ⟨he,he'⟩ := Finset.mem_filter.mp he; exact hn (h.label he ht he')

lemma disjoint (hu : Batch p Z U) (hv : Batch q Z V) (hd : ∀ t, p t → q t → False) : Disjoint U V := by
  apply Finset.disjoint_left.mpr; intro e he hf
  obtain ⟨t,ht,hn,z,_,rfl⟩ := hu.ends e he
  exact hd t ht (hv.label hf hn (by simp))

lemma union (hu : Batch p Z U) (hv : Batch q Z V) (hd : ∀ t, p t → q t → False)
    (hp : ∀ t, p t → r t) (hq : ∀ t, q t → r t) : Batch r Z (U ∪ V) := by
  refine ⟨?_,?_⟩
  · intro e he; rcases Finset.mem_union.mp he with he | he
    · exact (hu.mono hp).ends e he
    · exact (hv.mono hq).ends e he
  · intro t ht; have h := deg_union_le U V t
    by_cases hpt : p t
    · rw [hv.zero ht (hd t hpt)] at h; simpa using h.trans (by simpa using hu.once t ht)
    · rw [hu.zero ht hpt] at h; simpa using h.trans (by simpa using hv.once t ht)

lemma pair {x y z : ℕ} (hx : p x) (hy : p y) (nx : x ∉ Z) (ny : y ∉ Z) (hz : z ∈ Z) (ne : x ≠ y) :
    Batch p Z {s(x,z),s(y,z)} := by
  constructor
  · intro e he; simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨x,hx,nx,z,hz,rfl⟩
    · exact ⟨y,hy,ny,z,hz,rfl⟩
  · intro t ht; have nt : t ≠ z := fun h ↦ ht (h ▸ hz)
    by_cases h : t = x
    · subst t; simp [deg, Finset.filter_insert, Sym2.mem_iff, ne, nt]
    · simp [deg, Finset.filter_insert, Sym2.mem_iff, h, nt]
      exact (Finset.card_filter_le ..).trans_eq (Finset.card_singleton _)

end Batch
end EG.Lift
