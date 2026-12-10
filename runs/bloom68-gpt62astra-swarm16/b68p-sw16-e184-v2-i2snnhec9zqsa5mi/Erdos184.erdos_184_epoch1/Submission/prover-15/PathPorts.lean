import Submission.TwoInvolutions

/-! Local alternating paths between consecutive pairs of ports. -/
namespace Erdos184.PathPorts
open Function Finset
open scoped Classical

namespace Index

def flip {n : ℕ} (i : Fin n) : Fin n :=
  if i.val % 2 = 1 then ⟨i.val - 1, by omega⟩
  else if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

@[simp] theorem flip_flip {n : ℕ} (i : Fin n) : flip (flip i) = i := by
  apply Fin.ext
  simp only [flip]
  split_ifs <;> simp_all <;> omega

lemma flip_consecutive {n : ℕ} (i j : Fin n) (hne : i ≠ j)
    (hb : i.val / 2 = j.val / 2) : flip i = j := by
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  apply Fin.ext
  simp only [flip]
  split_ifs <;> simp_all <;> omega

/-- An incoming member of a complete block of two exits via the opposite-colored member
of the next block. -/
def Next {n : ℕ} (χ : Fin n → Bool) (b : Bool) (i j : Fin n) : Prop :=
  i.val / 2 < n/2 ∧ j.val / 2 < n/2 ∧ j.val / 2 = i.val / 2 + 1 ∧ χ i = b ∧ χ j ≠ b

lemma next_lt {n : ℕ} {χ : Fin n → Bool} {b : Bool} {i j : Fin n} (h : Next χ b i j) : i<j := by
  obtain ⟨_,_,hi,_,_⟩ := h
  change i.val < j.val
  omega

variable {n : ℕ} (χ : Fin n → Bool)
    (hc : ∀ i, flip i ≠ i → χ (flip i) ≠ χ i)
include hc

lemma index_unique {i j : Fin n} (hb : i.val / 2 = j.val / 2) (hχ : χ i = χ j) : i=j := by
  by_contra hne
  have he := flip_consecutive i j hne hb
  apply hc i
  · rwa [he, ne_comm]
  · rwa [he, eq_comm]

lemma colorInBlock (b : Bool) {j : ℕ} (hj : j < n/2) : ∃ i : Fin n, i.val/2 = j ∧ χ i = b := by
  let i : Fin n := ⟨2*j, by omega⟩
  let k : Fin n := ⟨2*j+1, by omega⟩
  have hi : i.val / 2 = j := by dsimp [i]; omega
  have hk : k.val / 2 = j := by dsimp [k]; omega
  have hne : i ≠ k := by intro h; have hh := Fin.ext_iff.mp h; dsimp [i,k] at hh; omega
  have hchi : χ i ≠ χ k := fun h => hne (index_unique χ hc (hi.trans hk.symm) h)
  by_cases h : χ i = b
  · exact ⟨_,hi,h⟩
  · refine ⟨_,hk,?_⟩
    cases hi' : χ i <;> cases hk' : χ k <;> cases b <;> simp_all

lemma next_left_unique (b : Bool) : Relator.LeftUnique (Next χ b) := by
  rintro i k j ⟨_,_,hj,hi,h⟩ ⟨_,_,hj',hk,_⟩
  apply index_unique χ hc (by omega) (hi.trans hk.symm)

lemma next_right_unique (b : Bool) : Relator.RightUnique (Next χ b) := by
  rintro i j k ⟨_,_,hj,_,hj'⟩ ⟨_,_,hk,_,hk'⟩
  apply index_unique χ hc (by omega)
  cases h : χ j <;> cases h' : χ k <;> cases b <;> simp_all

def bad {n : ℕ} (χ : Fin n → Bool) (b : Bool) : Finset (Fin n) :=
  univ.filter (fun i => n/2 ≤ i.val/2 ∨ (i.val/2 = 0 ∧ χ i ≠ b) ∨ (i.val/2+1 = n/2 ∧ χ i = b))

lemma no_next_mem {b : Bool} {i : Fin n} (hi : χ i = b) (hn : ¬ ∃j, Next χ b i j) : i ∈ bad χ b := by
  simp only [bad, mem_filter, mem_univ, true_and]
  by_cases h : i.val / 2 < n/2
  · right; right
    refine ⟨?_,hi⟩
    by_contra h'
    obtain ⟨j,hj,hχj⟩ := colorInBlock χ hc (!b) (show i.val/2+1<n/2 by omega)
    exact hn ⟨j,h,by omega,hj,hi, by rw [hχj]; cases b <;> decide⟩
  · exact Or.inl (le_of_not_gt h)

lemma no_prev_mem {b : Bool} {i : Fin n} (hi : χ i ≠ b) (hn : ¬ ∃j, Next χ b j i) : i ∈ bad χ b := by
  simp only [bad, mem_filter, mem_univ, true_and]
  by_cases h : i.val / 2 < n/2
  · right; left
    refine ⟨?_,hi⟩
    by_contra h'
    obtain ⟨j,hj,hχj⟩ := colorInBlock χ hc b (show i.val/2-1<n/2 by omega)
    exact hn ⟨j,by omega,h,by omega,hχj,hi⟩
  · exact Or.inl (le_of_not_gt h)

lemma bad_card (b : Bool) : (bad χ b).card ≤ 3 := by
  classical
  let f (i : Fin n) : Fin 3 := if n/2 ≤ i.val/2 then 0 else if χ i = b then 1 else 2
  have hf : Set.InjOn f (bad χ b : Set (Fin n)) := by
    intro i him k hkm h
    have hi := (Finset.mem_filter.mp him).2
    have hk := (Finset.mem_filter.mp hkm).2
    dsimp only [f] at h
    have eqc (h3 : χ i ≠ b) (h4 : χ k ≠ b) : χ i = χ k := by
      cases h' : χ i <;> cases h'' : χ k <;> cases b <;> simp_all
    by_cases h1 : n/2 ≤ i.val/2 <;> by_cases h2 : n/2 ≤ k.val/2 <;>
      by_cases h3 : χ i = b <;> by_cases h4 : χ k = b <;> simp_all
    all_goals first | exact Fin.ext (by omega) | exact index_unique χ hc (by omega) (by aesop)
  simpa using Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 3))) f (by simp) hf
end Index

/-- A finite ordered fiber for each port location. -/
structure Bundle (E A : Type*) where
  key : E → A
  n : A → ℕ
  enum : ∀ v, Fin (n v) ≃ {e : E // key e = v}

namespace Bundle
variable {E A : Type*} (B : Bundle E A)

def elem (v : A) (i : Fin (B.n v)) : E := (B.enum v i).1
@[simp] theorem key_elem (v : A) (i : Fin (B.n v)) : B.key (B.elem v i) = v := (B.enum v i).2
lemma elem_inj (v : A) : Injective (B.elem v) := fun i j h => (B.enum v).injective (Subtype.ext h)
lemma exists_index {e : E} {v : A} (he : B.key e = v) : ∃ i, B.elem v i = e :=
  ⟨(B.enum v).symm ⟨e,he⟩, congrArg Subtype.val ((B.enum v).apply_symm_apply ⟨e,he⟩)⟩

def flip (e : E) : E :=
  let v := B.key e
  B.elem v (Index.flip ((B.enum v).symm ⟨e,rfl⟩))
lemma flip_elem (v : A) (i : Fin (B.n v)) : B.flip (B.elem v i) = B.elem v (Index.flip i) := by
  unfold flip
  dsimp only
  generalize hx : B.elem v i = e
  have hv : B.key e = v := hx ▸ B.key_elem v i
  subst v
  congr 2
  apply (B.enum _).injective
  exact Subtype.ext ((congrArg Subtype.val ((B.enum _).apply_symm_apply _)).trans hx.symm)
lemma flip_invol : Involutive B.flip := by
  intro e
  obtain ⟨i,hi⟩ := B.exists_index (e := e) rfl
  conv_lhs => rw [← hi]
  simpa only [flip_elem,Index.flip_flip] using hi

variable (χ : E → Bool) (b : Bool)
variable (hχ : ∀ e, B.flip e ≠ e → χ (B.flip e) ≠ χ e)
include hχ
lemma local_col (v : A) : ∀i, Index.flip i ≠ i → (χ ∘ B.elem v) (Index.flip i) ≠ (χ ∘ B.elem v) i := by
  intro i hi
  have hp : B.flip (B.elem v i) ≠ B.elem v i := by rw [flip_elem]; exact fun h => hi (B.elem_inj _ h)
  simpa only [Function.comp_apply,flip_elem] using hχ _ hp
omit hχ

def Next (e f : E) : Prop := ∃ (v : A) (i j : Fin (B.n v)), B.elem v i = e ∧ B.elem v j = f ∧ Index.Next (χ ∘ B.elem v) b i j
lemma next_color {e f : E} (h : B.Next χ b e f) : χ e = b ∧ χ f ≠ b := by
  obtain ⟨_,_,_,rfl,rfl,h⟩ := h
  exact ⟨h.2.2.2.1,h.2.2.2.2⟩
lemma key_next {e f : E} (h : B.Next χ b e f) : B.key e = B.key f := by
  obtain ⟨_,_,_,rfl,rfl,_⟩ := h
  simp
lemma localNext {v : A} {i j : Fin (B.n v)} :
    B.Next χ b (B.elem v i) (B.elem v j) ↔ Index.Next (χ ∘ B.elem v) b i j := by
  refine ⟨?_,fun h => ⟨v,i,j,rfl,rfl,h⟩⟩
  rintro ⟨v',k,l,he,hf,h⟩
  have hv' := congrArg B.key he
  simp only [key_elem] at hv'
  subst v'
  cases B.elem_inj _ he
  cases B.elem_inj _ hf
  exact h
include hχ
lemma next_left_unique : Relator.LeftUnique (B.Next χ b) := by
  intro e f k he hf
  let v := B.key k
  obtain ⟨i,hi⟩ := B.exists_index (v := v) (B.key_next _ _ he)
  obtain ⟨j,hj⟩ := B.exists_index (v := v) (B.key_next _ _ hf)
  obtain ⟨l,hl⟩ := B.exists_index (e := k) rfl
  rw [← hi, ← hl] at he
  rw [← hj, ← hl] at hf
  have hij := Index.next_left_unique _ (B.local_col _ hχ v) b ((B.localNext _ _).1 he) ((B.localNext _ _).1 hf)
  exact (hi.symm.trans (congrArg _ hij)).trans hj
lemma next_right_unique : Relator.RightUnique (B.Next χ b) := by
  intro k e f he hf
  let v := B.key k
  obtain ⟨i,hi⟩ := B.exists_index (v := v) (B.key_next _ _ he).symm
  obtain ⟨j,hj⟩ := B.exists_index (v := v) (B.key_next _ _ hf).symm
  obtain ⟨l,hl⟩ := B.exists_index (e := k) rfl
  rw [← hi, ← hl] at he
  rw [← hj, ← hl] at hf
  have hij := Index.next_right_unique _ (B.local_col _ hχ v) b ((B.localNext _ _).1 he) ((B.localNext _ _).1 hf)
  exact (hi.symm.trans (congrArg _ hij)).trans hj
omit hχ

noncomputable def bad (v : A) : Finset E := (Index.bad (χ ∘ B.elem v) b).image (B.elem v)
include hχ
lemma bad_card (v : A) : (B.bad χ b v).card ≤ 3 :=
  Finset.card_image_le.trans (Index.bad_card _ (B.local_col _ hχ v) b)
lemma no_prev_mem {e : E} (he : χ e ≠ b) (hn : ¬ ∃f, B.Next χ b f e) : e ∈ B.bad χ b (B.key e) := by
  obtain ⟨i,hi⟩ := B.exists_index (e := e) rfl
  apply Finset.mem_image.mpr
  refine ⟨i,Index.no_prev_mem _ (B.local_col _ hχ _) (by simpa only [Function.comp_apply,hi] using he) (fun ⟨j,hj⟩ => hn ?_),hi⟩
  exact ⟨_,_,j,i,rfl,hi,hj⟩
lemma no_next_mem {e : E} (he : χ e = b) (hn : ¬ ∃f, B.Next χ b e f) : e ∈ B.bad χ b (B.key e) := by
  obtain ⟨i,hi⟩ := B.exists_index (e := e) rfl
  apply Finset.mem_image.mpr
  refine ⟨i,Index.no_next_mem _ (B.local_col _ hχ _) (by simpa only [Function.comp_apply,hi] using he) (fun ⟨j,hj⟩ => hn ?_),hi⟩
  exact ⟨_,_,i,j,hi,rfl,hj⟩
end Bundle
end Erdos184.PathPorts
