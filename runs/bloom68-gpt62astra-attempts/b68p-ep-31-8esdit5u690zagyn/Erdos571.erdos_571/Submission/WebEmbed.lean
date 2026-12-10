import Submission.WebPath

/-! Greedy representatives with private interiors. Extending a rich path through an
alternating minimum-degree pair of layers costs one extra forbidden vertex per step. -/
namespace Erdos571.Work.WebCount
open Finset Classical
noncomputable section
variable {U : Type} {G : SimpleGraph U}

def mids (k : ℕ) (p : Seq U) : Finset U := (univ : Finset (Fin k)).image (fun i => p (i.val+1))

theorem mids_le (k : ℕ) (p : Seq U) : (mids k p).card ≤ k := by simpa [mids] using
  (card_image_le (s := (univ : Finset (Fin k))) (f := fun i => p (i.val+1)))

theorem mid_mem {p : Seq U} {k : ℕ} (i : Fin k) : p (i.val+1) ∈ mids k p := mem_image_of_mem _ (mem_univ _)

theorem avoids_mids {k : ℕ} {T : Finset U} {p : Seq U}
    (h : ∀ i, 0 < i → i < k+1 → p i ∉ T) : Disjoint (mids k p) T := by
  apply disjoint_left.mpr; intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact h _ (by omega) (by have := i.isLt; omega)

/-- Choose private representatives of all demands, with a common set of forbidden vertices. -/
theorem choose_private {α β : Type*} [Nonempty β] (A : Finset α) (Z : Finset U)
    (foot : β → Finset U) (ok : α → β → Prop) {k : ℕ} (size : ∀ b, (foot b).card ≤ k)
    (flex : ∀ a ∈ A, ∀ T : Finset U, T.card ≤ Z.card + A.card*k →
      ∃ b, ok a b ∧ Disjoint (foot b) T) :
    ∃ f : α → β, (∀ a ∈ A, ok a (f a) ∧ Disjoint (foot (f a)) Z) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (foot (f a)) (foot (f b)) := by
  suffices aux : ∀ P ⊆ A, ∃ f : α → β, (∀ a ∈ P, ok a (f a) ∧ Disjoint (foot (f a)) Z) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (foot (f a)) (foot (f b)) by exact aux A Subset.rfl
  intro P; induction P using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => Classical.arbitrary β,by simp,by simp⟩
  | @insert a P ha ih =>
    intro hPA; obtain ⟨f,hf,hsep⟩ := ih ((subset_insert ..).trans hPA)
    let W := P.biUnion fun b => foot (f b)
    have hW : W.card ≤ A.card*k := calc
      W.card ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ P,k := sum_le_sum fun b _ => size (f b)
      _ = P.card*k := by simp
      _ ≤ A.card*k := Nat.mul_le_mul_right _ (card_le_card ((subset_insert _ _).trans hPA))
    obtain ⟨v,hv,hd⟩ := flex a (hPA (mem_insert_self ..)) (Z ∪ W) ((card_union_le Z W).trans (Nat.add_le_add_left hW _))
    have hz := (Finset.disjoint_union_right.mp hd).1
    have hw := (Finset.disjoint_union_right.mp hd).2
    have hb (b) (hb : b ∈ P) : Disjoint (foot v) (foot (f b)) :=
      hw.mono_right (fun _ hm => mem_biUnion.mpr ⟨b,hb,hm⟩)
    refine ⟨Function.update f a v,?_,?_⟩
    · intro b hm; rcases mem_insert.mp hm with rfl | hm
      · simpa using And.intro hv hz
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hm ha)] using hf _ hm
    · intro b h₁ c h₂ hbc; rcases mem_insert.mp h₁ with e | hb' <;> rcases mem_insert.mp h₂ with e' | hc'
      · exact (hbc (e.trans e'.symm)).elim
      · subst b; simpa [Function.update_of_ne (ne_of_mem_of_not_mem hc' ha)] using hb _ hc'
      · subst c; simpa [Function.update_of_ne (ne_of_mem_of_not_mem hb' ha)] using (hb _ hb').symm
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hb' ha), Function.update_of_ne (ne_of_mem_of_not_mem hc' ha)] using hsep _ hb' _ hc' hbc

/-- Package a family of oriented vertex sequences as a web. -/
def mkWeb {k : ℕ} (u v : U) (huv : u ≠ v) (A : Finset (U × U))
    (f : ↥A → Seq U) (hr : ∀ a, Route G (k+1) (f a)) (he : ∀ a, ends (k+1) (f a) = a.val)
    (hl : ∀ a ∈ A, G.Adj u a.1) (ht : ∀ a ∈ A, G.Adj v a.2)
    (hn : ∀ a ∈ A, a.1 ≠ v ∧ a.2 ≠ u) (hsep : ∀ a ∈ A, ∀ b ∈ A, a.1 ≠ b.2)
    (hpr : ∀ a b, a ≠ b → Disjoint (mids k (f a)) (mids k (f b)))
    (hoff : ∀ a, ∀ x ∈ mids k (f a), x ≠ u ∧ x ≠ v ∧ ∀ b ∈ A, x ≠ b.1 ∧ x ≠ b.2) : Web G k where
  u := u
  v := v
  uv := huv
  pairs := A
  leftNbr := hl
  rightNbr := ht
  leftNotV := fun a ha => (hn a ha).1
  rightNotU := fun a ha => (hn a ha).2
  separate := hsep
  paths a := { pt := fun i => f a i.val, first := congrArg Prod.fst (he a), last := congrArg Prod.snd (he a),
               adj := fun i => (hr a).edge i.val i.isLt }
  privateMid := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    change f a (i.val+1) = f b (j.val+1) at eq
    by_cases e : a = b
    · subst b; have hij := (hr a).inj _ (by have := i.isLt; omega) _ (by have := j.isLt; omega) eq
      have : i = j := Fin.ext (by omega); subst j; rfl
    · exact (disjoint_left.mp (hpr a b e) (mid_mem i) (eq ▸ mid_mem j)).elim
  midOff := fun a i => hoff a _ (mid_mem i)

/-- Budget for a web on s+s terminals, including used middle vertices and the hubs. -/
def budget (k s : ℕ) := 2 + s + s + s*s*k

theorem full_of_flex {k s : ℕ} {u v : U} (huv : u ≠ v) (X Y : Finset U)
    (hX : X.card = s) (hY : Y.card = s) (hsep : Disjoint X Y) (hv : v ∉ X) (hu : u ∉ Y)
    (hl : ∀ x ∈ X, G.Adj u x) (hr : ∀ y ∈ Y, G.Adj v y)
    (flex : ∀ x ∈ X, ∀ y ∈ Y, ∀ T : Finset U, T.card ≤ budget k s →
      ∃ p : Seq U, Route G (k+1) p ∧ ends (k+1) p = (x,y) ∧ ∀ i, 0 < i → i < k+1 → p i ∉ T) :
    ∃ w : Web G k, w.Full s := by
  letI : Nonempty (Seq U) := ⟨fun _ => u⟩
  let A := X ×ˢ Y
  let Z := insert u (insert v (X ∪ Y))
  have hZ : Z.card ≤ 2 + s + s := by
    have h₁ := card_insert_le u (insert v (X ∪ Y)); have h₂ := card_insert_le v (X ∪ Y)
    have h₃ := card_union_le (s := X) (t := Y); dsimp [Z]; omega
  obtain ⟨f,hf,hpr⟩ := choose_private A Z (mids k) (fun a p => Route G (k+1) p ∧ ends (k+1) p = a) (mids_le k) (by
    intro a ha T hc; obtain ⟨hx,hy⟩ := mem_product.mp ha
    obtain ⟨p,hp,he,hav⟩ := flex _ hx _ hy T (hc.trans (by
      dsimp [budget,A]; rw [card_product,hX,hY]; omega))
    exact ⟨p,⟨hp,he⟩,avoids_mids hav⟩)
  let w := mkWeb u v huv A (fun a => f a.val) (fun a => (hf _ a.2).1.1) (fun a => (hf _ a.2).1.2)
    (fun _ ha => hl _ (mem_product.mp ha).1) (fun _ ha => hr _ (mem_product.mp ha).2)
    (fun _ ha => ⟨ne_of_mem_of_not_mem (mem_product.mp ha).1 hv,ne_of_mem_of_not_mem (mem_product.mp ha).2 hu⟩)
    (fun _ ha _ hb e => disjoint_left.mp hsep (mem_product.mp ha).1 (e ▸ (mem_product.mp hb).2))
    (fun a b h => hpr _ a.2 _ b.2 (fun e => h (Subtype.ext e))) (by
      intro a x hx; have hn := disjoint_left.mp (hf _ a.2).2 hx
      simp only [Z,mem_insert,mem_union,not_or] at hn
      exact ⟨hn.1,hn.2.1,fun b hb => ⟨fun e => hn.2.2.1 (e ▸ (mem_product.mp hb).1),fun e => hn.2.2.2 (e ▸ (mem_product.mp hb).2)⟩⟩)
  exact ⟨w,X,Y,hX,hY,Subset.rfl⟩

/-- A core of actual edges; the two sides can overlap in underlying vertices. -/
structure Core (G : SimpleGraph U) (M : ℕ) where
  side : Bool → Finset U
  nonempty : ∀ b, (side b).Nonempty
  deg : ∀ b, ∀ x ∈ side b, M ≤ ((side (!b)).filter (G.Adj x)).card

def parity : ℕ → Bool | 0 => false | n+1 => !(parity n)

theorem Core.size {M : ℕ} (C : Core G M) (b : Bool) : M ≤ (C.side b).card := by
  obtain ⟨x,hx⟩ := C.nonempty (!b); have h := C.deg _ _ hx; simp only [Bool.not_not] at h
  exact h.trans (card_filter_le ..)

theorem fresh {V T : Finset U} (h : T.card < V.card) : ∃ x ∈ V, x ∉ T := by
  by_contra! hn; exact h.not_ge (card_le_card hn)

/-- From a rich path to the correct layer, add the remaining edges one at a time.
The recursion ensures that the *underlying* vertices stay distinct. -/
theorem Core.stretch {M Q j : ℕ} (C : Core G M) (hM : Q+2 < M) (x : U)
    (base : ∀ y ∈ C.side false, x ≠ y → ∀ T : Finset U, T.card ≤ Q →
      ∃ p : Seq U, Route G j p ∧ ends j p = (x,y) ∧ ∀ i, 0 < i → i < j → p i ∉ T)
    (h : ℕ) (y : U) (hy : y ∈ C.side (parity h)) (hne : x ≠ y) (T : Finset U) (hc : T.card+h ≤ Q) :
    ∃ p : Seq U, Route G (j+h) p ∧ ends (j+h) p = (x,y) ∧ ∀ i, 0 < i → i < j+h → p i ∉ T := by
  induction h generalizing y T with
  | zero => exact base y hy hne T hc
  | succ h ih =>
    have hd := C.deg _ _ hy; simp only [parity,Bool.not_not] at hd
    let Z := insert x (insert y T)
    have hz : Z.card < ((C.side (parity h)).filter (G.Adj y)).card := by
      have := card_insert_le x (insert y T); have := card_insert_le y T; dsimp [Z]; omega
    obtain ⟨z,hz,hz'⟩ := fresh hz
    obtain ⟨hside,hadj⟩ := mem_filter.mp hz
    simp only [Z,mem_insert,not_or] at hz'
    obtain ⟨p,hp,he,hav⟩ := ih z hside (Ne.symm hz'.1) (insert y T) (by have := card_insert_le y T; omega)
    obtain ⟨h0,hj⟩ : p 0 = x ∧ p (j+h) = z := Prod.mk.inj he
    have hy' : y ∉ verts (j+h) p := by
      intro hh; obtain ⟨i,hi,ei⟩ := mem_image.mp hh; have hil := mem_range.mp hi
      by_cases hi0 : i = 0
      · subst i; exact hne (h0.symm.trans ei)
      by_cases hie : i = j+h
      · subst i; exact hz'.2.1 (hj.symm.trans ei)
      exact hav i (by omega) (by omega) (mem_insert.mpr (Or.inl ei))
    refine ⟨snoc (j+h) p y, hp.snoc (hj ▸ hadj.symm) hy',?_,?_⟩
    · simp [ends,snoc,h0,show ¬ j+(h+1) ≤ j+h by omega]
    · intro i hi hij
      have hil : i ≤ j+h := by omega
      simp only [snoc,if_pos hil]
      rcases hil.lt_or_eq with lt | rfl
      · exact fun hh => hav i hi lt (mem_insert_of_mem hh)
      · exact hj ▸ hz'.2.2

end
end Erdos571.Work.WebCount
