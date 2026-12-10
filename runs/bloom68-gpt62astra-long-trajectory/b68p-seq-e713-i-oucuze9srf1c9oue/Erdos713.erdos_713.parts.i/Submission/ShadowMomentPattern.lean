import Submission.ShadowPaths

/-! Finite fresh-label allocation and two certificates for the actual 45-vertex
`J`: a rich biclique under a pole, and the split-root system of seven triples
with a preembedded universal center. -/

namespace Shadow713.Moment
open Finset SimpleGraph Function
noncomputable section
attribute [local instance] Fintype.decidableExistsFintype

/-- Allocate disjoint blocks one at a time, avoiding a preassigned head. -/
theorem allocate {H I A V : Type*} [Fintype H] [Fintype I] [Fintype A] [Nonempty V]
    (head : H → V) (hh : Injective head) (P : I → (A → V) → Prop)
    (hf : ∀ i (B : Finset V), B.card ≤ Fintype.card H + Fintype.card I * Fintype.card A →
      ∃ f, P i f ∧ Injective f ∧ ∀ a, f a ∉ B) :
    ∃ f : I → A → V, (∀ i, P i (f i)) ∧ Injective (Sum.elim head (uncurry f)) := by
  classical
  have aux (s : Finset I) : ∃ f : I → A → V,
      (∀ i ∈ s, P i (f i) ∧ Injective (f i) ∧ ∀ a h, f i a ≠ head h) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, f i a ≠ f j b) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ ↦ Classical.arbitrary _, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,hd⟩ := ih
      let B := univ.image head ∪ (s ×ˢ univ).image (uncurry g)
      obtain ⟨v,hv,hin,hdv⟩ := hf i B (calc
        _ ≤ (univ.image head).card + ((s ×ˢ univ).image (uncurry g)).card := card_union_le ..
        _ ≤ (univ : Finset H).card + (s ×ˢ (univ : Finset A)).card := Nat.add_le_add card_image_le card_image_le
        _ ≤ _ := by simp only [card_product,card_univ]; gcongr; exact s.card_le_univ)
      have safe (a : A) (h : H) : v a ≠ head h := fun e ↦ hdv a (e ▸ mem_union_left _ (mem_image_of_mem head (mem_univ h)))
      have fresh (a : A) (j : I) (hj : j ∈ s) (b : A) : v a ≠ g j b := fun e ↦ hdv a
        (e ▸ mem_union_right _ (mem_image_of_mem (a := (j,b)) (uncurry g) (mem_product.mpr ⟨hj,mem_univ b⟩)))
      refine ⟨fun j ↦ if j = i then v else g j, ?_, ?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · simpa using And.intro hv (And.intro hin safe)
        · simpa [ne_of_mem_of_not_mem hj hi] using hg j hj
      · intro j hj k hk hjk a b
        by_cases ej : j = i
        · subst j; simpa [hjk.symm] using fresh a k (mem_of_mem_insert_of_ne hk hjk.symm) b
        · have hj' := mem_of_mem_insert_of_ne hj ej
          by_cases ek : k = i
          · subst k; simpa [ej] using (fresh b j hj' a).symm
          · simpa [ej,ek] using hd _ hj' _ (mem_of_mem_insert_of_ne hk ek) hjk a b
  obtain ⟨g,hg,hd⟩ := aux univ
  refine ⟨g,fun i ↦ (hg i (mem_univ _)).1,hh.sumElim ?_ (fun h x ↦ ((hg x.1 (mem_univ _)).2.2 x.2 h).symm)⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases e : i = j
  · subst j; exact Prod.ext rfl ((hg i (mem_univ _)).2.1 h)
  · exact (hd _ (mem_univ _) _ (mem_univ _) e a b h).elim

abbrev Role := Fin 5 ⊕ Fin 3
abbrev Head := (Role × Bool) ⊕ Bool
abbrev Petal := Option (Fin 3)
abbrev Label := Head ⊕ (Fin 7 × Petal)

def corner (i : Fin 5) : Role := .inl i
def diag (i : Fin 3) : Role := .inr i

def req : Fin 7 → Fin 3 → Role :=
  ![![corner 0,corner 1,diag 0], ![corner 2,corner 3,diag 0], ![corner 0,corner 2,diag 1],
    ![corner 1,corner 3,diag 1], ![corner 0,corner 3,diag 2], ![corner 1,corner 2,diag 2],
    ![diag 0,diag 1,corner 4]]

theorem req_inj : ∀ i, Injective (req i) := by decide

def Across : Role → Role → Prop
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False
instance : DecidableRel Across := by rintro (i|i) (j|j) <;> dsimp [Across] <;> infer_instance

theorem req_partner : ∀ i j, ∃ k, Across (req i j) (req i k) := by decide

def root (i : Role) : Head := .inl (i,false)
def spoke (i : Role) : Head := .inl (i,true)
def pole : Head := .inr false
def universal : Head := .inr true

def branch : Fin 16 → Label :=
  ![.inl (root (corner 0)),.inl (root (corner 1)),.inl (root (corner 2)),.inl (root (corner 3)),
    .inl (root (diag 0)),.inl (root (diag 1)),.inl (root (diag 2)),.inr (0,none),.inr (1,none),
    .inr (2,none),.inr (3,none),.inr (4,none),.inr (5,none),.inr (6,none),.inl universal,.inl (root (corner 4))]

def joiner : Fin 29 → Label :=
  ![.inr (0,some 0),.inr (0,some 1),.inr (0,some 2),.inr (1,some 0),.inr (1,some 1),.inr (1,some 2),
    .inr (2,some 0),.inr (2,some 1),.inr (2,some 2),.inr (3,some 0),.inr (3,some 1),.inr (3,some 2),
    .inr (4,some 0),.inr (4,some 1),.inr (4,some 2),.inr (5,some 0),.inr (5,some 1),.inr (5,some 2),
    .inr (6,some 0),.inr (6,some 1),.inr (6,some 2),.inl (spoke (corner 0)),.inl (spoke (corner 1)),
    .inl (spoke (corner 2)),.inl (spoke (corner 3)),.inl (spoke (diag 0)),.inl (spoke (diag 1)),
    .inl (spoke (diag 2)),.inl pole]

private theorem b_inj : Injective branch := by decide
private theorem j_inj : Injective joiner := by decide
private theorem bj_disj : ∀ i j, branch i ≠ joiner j := by decide

variable {V : Type*} {G : SimpleGraph V}

/-- `w'` is branch label 15. The single pole is the joiner of slot 28,
not a new branch label or a contracted edge. -/
theorem contains_of_pole (h : Head → V) (f : Fin 7 → Petal → V)
    (hf : Injective (Sum.elim h (uncurry f)))
    (hp : ∀ i, G.Adj (h (root i)) (h pole))
    (hu : ∀ i, G.Adj (h (root i)) (h (spoke i)) ∧ G.Adj (h universal) (h (spoke i)))
    (ht : ∀ i j, G.Adj (h (root (req i j))) (f i (some j)) ∧ G.Adj (f i none) (f i (some j))) : J ⊑ G := by
  let g := Sum.elim h (uncurry f)
  refine contains_iff.mpr ⟨g ∘ branch,g ∘ joiner,hf.comp b_inj,hf.comp j_inj,
    fun i j ↦ hf.ne (bj_disj i j),?_⟩
  have table : ∀ e, (∃ i j, branch (fst e) = .inl (root (req i j)) ∧ branch (snd e) = .inr (i,none) ∧ joiner e = .inr (i,some j)) ∨
      (∃ i, branch (fst e) = .inl (root i) ∧ branch (snd e) = .inl universal ∧ joiner e = .inl (spoke i)) ∨
      (∃ i j, branch (fst e) = .inl (root i) ∧ branch (snd e) = .inl (root j) ∧ joiner e = .inl pole) := by 
    intro e; fin_cases e
    · exact Or.inl ⟨0,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨0,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨0,2,rfl,rfl,rfl⟩
    · exact Or.inl ⟨1,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨1,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨1,2,rfl,rfl,rfl⟩
    · exact Or.inl ⟨2,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨2,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨2,2,rfl,rfl,rfl⟩
    · exact Or.inl ⟨3,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨3,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨3,2,rfl,rfl,rfl⟩
    · exact Or.inl ⟨4,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨4,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨4,2,rfl,rfl,rfl⟩
    · exact Or.inl ⟨5,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨5,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨5,2,rfl,rfl,rfl⟩
    · exact Or.inl ⟨6,0,rfl,rfl,rfl⟩
    · exact Or.inl ⟨6,1,rfl,rfl,rfl⟩
    · exact Or.inl ⟨6,2,rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨corner 0,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨corner 1,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨corner 2,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨corner 3,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨diag 0,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨diag 1,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨diag 2,rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨diag 2,corner 4,rfl,rfl,rfl⟩)
  intro e; simp only [comp_apply]; rcases table e with ⟨i,j,ha,hb,hc⟩|⟨i,ha,hb,hc⟩|⟨i,j,ha,hb,hc⟩ <;> rw [ha,hb,hc]
  · exact ht i j
  · exact hu i
  · exact ⟨hp i,hp j⟩

variable [Fintype V]

open Classical in
def common (G : SimpleGraph V) (u v : V) : Finset V := univ.filter fun x ↦ G.Adj u x ∧ G.Adj v x

def Light (G : SimpleGraph V) (u v : V) : Prop := u ≠ v ∧ (common G u v).card < 64

theorem light_comm (u v : V) : Light G u v ↔ Light G v u := by
  have h : common G u v = common G v u := by ext; simp [common,and_comm]
  simp only [Light,h,ne_comm]

private def side : Fin 16 → Fin 8 ⊕ Fin 8 :=
  ![.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inl 7]
private theorem side_inj : Injective side := by decide
private theorem side_edges : ∀ i : Fin 28, ∃ x y, side (fst i.castSucc) = .inl x ∧ side (snd i.castSucc) = .inr y := by decide

/-- The rich-pair graph on *any subset* of a star cannot realize this
injective `K₈,₈` in a `J`-free graph. -/
theorem contains_of_rich_box (p : V) (r : Fin 8 ⊕ Fin 8 → V) (hr : Injective r)
    (hp : ∀ i, G.Adj (r i) p) (hrich : ∀ i j, ¬ Light G (r (.inl i)) (r (.inr j))) : J ⊑ G := by
  classical
  let head := Option.elim' p (r ∘ side)
  have hh : Injective head := by
    rintro (a|a) (b|b) h
    · rfl
    · exact ((hp (side b)).ne h.symm).elim
    · exact ((hp (side a)).ne h).elim
    · exact congrArg some ((hr.comp side_inj) h)
  let _ : Nonempty V := ⟨p⟩
  obtain ⟨g,hg,hin⟩ := allocate (I := Fin 28) (A := Unit) head hh
    (fun e f ↦ f () ∈ common G (r (side (fst e.castSucc))) (r (side (snd e.castSucc)))) (by
      intro e B hb; obtain ⟨x,y,hx,hy⟩ := side_edges e; rw [hx,hy]
      have hxy : r (.inl x) ≠ r (.inr y) := hr.ne Sum.inl_ne_inr
      have hc : 64 ≤ (common G (r (.inl x)) (r (.inr y))).card := by simpa [Light,hxy] using hrich x y
      simp at hb
      obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt ((by decide : 17+28 < 64).trans_le hc))
      exact ⟨fun _ ↦ w,hw,fun _ _ _ ↦ Subsingleton.elim ..,fun _ ↦ hn⟩)
  let middle : Fin 29 → Option (Fin 16) ⊕ (Fin 28 × Unit) := Fin.lastCases (.inl none) (fun i ↦ .inr (i,()))
  have hm : Injective middle := by decide +revert
  have hd : ∀ i j, Sum.inl (some i) ≠ middle j := by decide +revert
  let a := fun i ↦ r (side i)
  let b := Sum.elim head (uncurry g) ∘ middle
  refine contains_iff.mpr ⟨a,b,hr.comp side_inj,hin.comp hm,fun i j ↦ hin.ne (hd i j),?_⟩
  intro j; induction j using Fin.lastCases with
  | last => exact ⟨hp _,hp _⟩
  | cast i => simpa [a,b,middle] using (mem_filter.mp (hg i)).2

end
end Shadow713.Moment
