import Submission.WebPath

/-! Bounds on fibers of interval shadows. For fixed ends and one fixed interior
vertex, a path is determined by two proper interval shadows. -/
namespace Erdos571.Work.WebCount
open Finset Classical
noncomputable section
variable {U : Type} {G : SimpleGraph U}

def Bounded (S : Finset (Seq U)) (a j F : ℕ) : Prop :=
  ∀ e, (fib (S.image (seg a j)) (ends j) e).card ≤ F

theorem Bounded.mono {S T : Finset (Seq U)} {a j F F' : ℕ} (h : Bounded S a j F)
    (hs : T ⊆ S) (hf : F ≤ F') : Bounded T a j F' := fun e =>
  ((card_le_card (fib_mono (image_subset_image hs) _ e)).trans (h e)).trans hf

theorem Bounded.on_family {S T : Finset (Seq U)} {a j F : ℕ} (h : Bounded S a j F)
    (hs : T ⊆ S) (x y : U) (h₁ : ∀ p ∈ T, p a = x) (h₂ : ∀ p ∈ T, p (a+j) = y) :
    (T.image (seg a j)).card ≤ F := by
  apply le_trans (card_le_card ?_) (h (x,y)); intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact mem_fib.mpr ⟨mem_image_of_mem _ (hs hp), by simp [ends,h₁ _ hp,h₂ _ hp]⟩

theorem bounded_seg {S : Finset (Seq U)} {a j b m F : ℕ} (h : b+m ≤ j) (hb : Bounded S (a+b) m F) :
    Bounded (S.image (seg a j)) b m F := by
  have he : seg b m ∘ seg a j = (seg (a+b) m : Seq U → Seq U) := funext (seg_seg a j b m h)
  simpa only [Bounded,image_image,he] using hb

theorem bounded_zero (S : Finset (Seq U)) (a : ℕ) : Bounded S a 0 1 := by
  intro e; apply card_le_one.mpr; intro p hp q hq
  obtain ⟨h₁,h₂⟩ := mem_fib.mp hp; obtain ⟨h₃,h₄⟩ := mem_fib.mp hq
  obtain ⟨p,_,rfl⟩ := mem_image.mp h₁; obtain ⟨q,_,rfl⟩ := mem_image.mp h₃
  have ex := congrArg Prod.fst (h₂.trans h₄.symm); funext i; simpa [ends,seg] using ex

def Proper (S : Finset (Seq U)) (j F : ℕ) := ∀ b m, m < j → b+m ≤ j → Bounded S b m F

theorem fixed_split {S T : Finset (Seq U)} {i j F : ℕ} (hi : i ≤ j) (hr : ∀ p ∈ T, Route G j p)
    (hsub : T ⊆ S) (hl : Bounded S 0 i F) (ht : Bounded S i (j-i) F)
    (x z y : U) (hx : ∀ p ∈ T, p 0 = x) (hz : ∀ p ∈ T, p i = z) (hy : ∀ p ∈ T, p j = y) :
    T.card ≤ F*F := by
  apply (split_count T hi hr).trans; apply Nat.mul_le_mul
  · exact hl.on_family hsub x z hx (by simpa using hz)
  · exact ht.on_family hsub z y hz (by simpa [Nat.add_sub_of_le hi] using hy)

def rich (A : Finset (Seq U)) (j f : ℕ) (e : U × U) := f < (fib A (ends j) e).card

def heavy (A : Finset (Seq U)) (j f : ℕ) := A.filter (fun p => rich A j f (ends j p))

theorem rich_avoids {A : Finset (Seq U)} {j F f : ℕ} (hr : ∀ p ∈ A, Route G j p) (hp : Proper A j F)
    {x y : U} (h : rich A j f (x,y)) (T : Finset U) (hf : T.card*j*(F*F) ≤ f) :
    ∃ p : Seq U, Route G j p ∧ ends j p = (x,y) ∧ ∀ i, 0 < i → i < j → p i ∉ T := by
  by_contra! hn
  let S := fib A (ends j) (x,y)
  let B := fun t : U × ℕ => S.filter fun p => 0 < t.2 ∧ p t.2 = t.1
  have hc : S.card ≤ (T ×ˢ range j).card * (F*F) := by
    apply cover_bound S _ B
    · intro p hm; obtain ⟨ha,he⟩ := mem_fib.mp hm
      obtain ⟨i,hi,hij,ht⟩ := hn p (hr _ ha) he
      exact ⟨(p i,i),mem_product.mpr ⟨ht,mem_range.mpr hij⟩,mem_filter.mpr ⟨hm,hi,rfl⟩⟩
    · intro ⟨z,i⟩ hm; have hij := mem_range.mp (mem_product.mp hm).2
      by_cases hi : 0 < i
      · have hsub (p) (h : p ∈ B (z,i)) := mem_fib.mp (mem_filter.mp h).1
        apply fixed_split (G := G) (S := A) hij.le (fun p h => hr p (hsub p h).1) (fun p h => (hsub p h).1)
          (hp 0 i hij (by omega)) (hp i (j-i) (by omega) (by omega)) x z y
        · exact fun p h => congrArg Prod.fst (hsub p h).2
        · exact fun p h => (mem_filter.mp h).2.2
        · exact fun p h => congrArg Prod.snd (hsub p h).2
      · simp [B,hi]
  rw [card_product,card_range] at hc
  exact (not_lt_of_ge (hc.trans hf)) h

/-- For a fixed first vertex, restriction to the suffix from time 1 is injective. -/
theorem suffix_inj {p q : Seq U} {m : ℕ} (hp : Route G (m+1) p) (hq : Route G (m+1) q)
    (h0 : p 0 = q 0) (he : seg 1 m p = seg 1 m q) : p = q := by
  apply hp.ext_on hq; intro i hi; cases i with
  | zero => exact h0
  | succ i => simpa [seg,min_eq_left (show i ≤ m by omega),Nat.add_comm] using congrFun he i

/-- For a fixed last vertex, restriction to the prefix is injective. -/
theorem prefix_inj {p q : Seq U} {m : ℕ} (hp : Route G (m+1) p) (hq : Route G (m+1) q)
    (hl : p (m+1) = q (m+1)) (he : seg 0 m p = seg 0 m q) : p = q := by
  apply hp.ext_on hq; intro i hi; rcases hi.lt_or_eq with lt | rfl
  · simpa [seg,min_eq_left (show i ≤ m by omega)] using congrFun he i
  · exact hl

end
end Erdos571.Work.WebCount
