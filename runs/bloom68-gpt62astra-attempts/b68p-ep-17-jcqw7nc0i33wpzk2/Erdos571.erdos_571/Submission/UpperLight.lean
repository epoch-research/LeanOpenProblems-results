import Submission.UpperCounts

namespace E571.UpperProof
open Finset
variable {W : Type*} {m j L : ℕ}

noncomputable def ends (S : Finset (Tuple W m)) (x y : W) : Finset (Tuple W m) := by
  classical exact S.filter (fun p => first p = x ∧ last p = y)
@[simp] theorem mem_ends {S : Finset (Tuple W m)} {x y : W} {p : Tuple W m} :
    p ∈ ends S x y ↔ p ∈ S ∧ first p = x ∧ last p = y := by classical simp [ends]

def Tame (S : Finset (Tuple W m)) (L : ℕ) := ∀ x y, (ends S x y).card ≤ L
noncomputable abbrev blocks (S : Finset (Tuple W m)) (a j : ℕ) (h : a+j ≤ m) := img S (fun p => slice p a j h)

def Light (S : Finset (Tuple W m)) (j L : ℕ) := ∀ a t (hat : a+t ≤ m), 0 < t → t ≤ j → Tame (blocks S a t hat) L

theorem tame_mono {S R : Finset (Tuple W m)} {L' : ℕ} (hs : Tame S L) (hr : R ⊆ S) (hl : L ≤ L') : Tame R L' := by
  intro x y; exact (card_le_card (fun p hp => mem_ends.mpr ⟨hr (mem_ends.mp hp).1,(mem_ends.mp hp).2⟩)).trans ((hs x y).trans hl)

theorem blocks_mono {S R : Finset (Tuple W m)} (hr : R ⊆ S) (a t : ℕ) (hh : a+t ≤ m) : blocks R a t hh ⊆ blocks S a t hh := by
  rintro q hq; obtain ⟨p,hp,rfl⟩ := mem_img.mp hq; exact mem_img.mpr ⟨_,hr hp,rfl⟩

theorem light_mono {S R : Finset (Tuple W m)} {L' j' : ℕ} (hs : Light S j L) (hr : R ⊆ S) (hl : L ≤ L') (hj : j' ≤ j) : Light R j' L' :=
  fun _ _ _ ht ht' => tame_mono (hs _ _ _ ht (ht'.trans hj)) (blocks_mono hr ..) hl

theorem light_blocks {S : Finset (Tuple W m)} (hs : Light S j L) (a t : ℕ) (hh : a+t ≤ m) : Light (blocks S a t hh) j L := by
  intro b u hbu hu hu'; apply tame_mono (hs (a+b) u (by omega) hu hu') _ le_rfl
  rintro q hq; obtain ⟨_,hp,rfl⟩ := mem_img.mp hq; obtain ⟨p,hp',rfl⟩ := mem_img.mp hp
  exact mem_img.mpr ⟨p,hp',(slice_slice ..).symm⟩

theorem tame_one (S : Finset (Tuple W 1)) : Tame S 1 := by
  intro x y; apply card_le_one.mpr; intro p hp q hq
  obtain ⟨_,h,h'⟩ := mem_ends.mp hp; obtain ⟨_,e,e'⟩ := mem_ends.mp hq
  funext i; fin_cases i
  · exact h.trans e.symm
  · exact h'.trans e'.symm

/-- Two simultaneously pinned ends control the number of collisions at an interior vertex. -/
theorem split_count {S R : Finset (Tuple W m)} (hr : R ⊆ S) (x z y : W) (i : Fin (m+1))
    (hp : Tame (blocks S 0 i.val (by omega)) L) (hq : Tame (blocks S i.val (m-i.val) (by omega)) L)
    (he : ∀ p ∈ R, first p = x ∧ p i = z ∧ last p = y) : R.card ≤ L*L := by
  classical
  let A := ends (blocks S 0 i.val (by omega)) x z
  let B := ends (blocks S i.val (m-i.val) (by omega)) z y
  calc R.card ≤ (A ×ˢ B).card := by
         apply count_maps (f := fun p => (slice p 0 i.val (by omega),slice p i.val (m-i.val) (by omega)))
         · intro p h; obtain ⟨hx,hz,hy⟩ := he _ h
           apply mem_product.mpr
           refine ⟨mem_ends.mpr ⟨mem_img.mpr ⟨p,hr h,rfl⟩,hx,?_⟩,mem_ends.mpr ⟨mem_img.mpr ⟨p,hr h,rfl⟩,?_,?_⟩⟩
           · convert hz using 1; apply congrArg p; apply Fin.ext; simp [slice,last]
           · exact hz
           · convert hy using 1; apply congrArg p; apply Fin.ext; simp [slice,last]; omega
         · intro p _ q _ h; exact eq_of_halves _ (by omega) (congrArg Prod.fst h) (congrArg Prod.snd h)
       _ ≤ L*L := by rw [card_product]; exact Nat.mul_le_mul (hp ..) (hq ..)

def Internal (i : Fin (m+1)) : Prop := 0 < i.val ∧ i.val < m

def Link (G : SimpleGraph W) (m : ℕ) (x y : W) (T : Finset W) : Prop :=
  ∃ p : Tuple W m, Valid G p ∧ first p = x ∧ last p = y ∧ ∀ i, Internal i → p i ∉ T

def Robust (G : SimpleGraph W) (m : ℕ) (x y : W) (N : ℕ) := ∀ T : Finset W, T.card ≤ N → Link G m x y T

theorem flexible {G : SimpleGraph W} {S : Finset (Tuple W j)} (hs : ∀ p ∈ S, Valid G p)
    (hl : Light S (j-1) L) {x y : W} {N : ℕ} (hh : (j+1)*N*(L*L) < (ends S x y).card) : Robust G j x y N := by
  classical
  intro T hT; by_contra hn
  let A := ends S x y
  let idx := ((univ : Finset (Fin (j+1))).filter Internal) ×ˢ T
  have h := count_cover (s := A) (idx := idx) (fun (v : Fin (j+1) × W) => A.filter (fun p => p v.1 = v.2))
    (M := L*L) (by
      intro p hp; obtain ⟨hp',hx,hy⟩ := mem_ends.mp hp
      by_contra! hnone
      apply hn; refine ⟨p,hs _ hp',hx,hy,?_⟩
      intro i hi hz; exact hnone (i,p i) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,hz⟩) (mem_filter.mpr ⟨hp,rfl⟩)) (by
      intro v hv; obtain ⟨hi,_⟩ := mem_product.mp hv; obtain ⟨hpos,hlt⟩ := (mem_filter.mp hi).2
      apply split_count (S := S) (fun p hp => (mem_ends.mp (mem_filter.mp hp).1).1) x v.2 y v.1
        (hl _ _ _ hpos (by omega)) (hl _ _ _ (by omega) (by omega))
      intro p hp; obtain ⟨ha,he⟩ := mem_filter.mp hp
      exact ⟨(mem_ends.mp ha).2.1,he,(mem_ends.mp ha).2.2⟩)
  have hi : idx.card ≤ (j+1)*N := by
    rw [show idx.card = _ by exact card_product ..]; apply Nat.mul_le_mul _ hT
    exact card_filter_le .. |>.trans_eq (by simp)
  exact hh.not_ge (h.trans (Nat.mul_le_mul_right _ hi))

end E571.UpperProof
