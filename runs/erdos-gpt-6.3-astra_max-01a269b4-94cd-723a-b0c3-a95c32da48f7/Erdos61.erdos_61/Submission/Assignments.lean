import Submission.Finite

/-!
# Counts of assignments of a finite set of variables

The resampling identities here use counting measure, without any rounding or division.
-/

namespace Erdos61

open Finset Function

variable {I J V : Type*}

/-- Count satisfying inputs. -/
noncomputable def tally {X : Type*} [Fintype X] (p : X → Prop) : ℕ := by
  classical
  exact #{x | p x}

section
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma tally_card (p : X → Prop) [DecidablePred p] : tally p = #{x | p x} := by
  unfold tally
  congr

lemma tally_sum (p : X → Prop) [DecidablePred p] :
    tally p = ∑ x, if p x then 1 else 0 := by
  rw [sum_boole, Nat.cast_id, tally_card]

lemma tally_zero {p : X → Prop} (hp : ∀ x, ¬ p x) : tally p = 0 := by
  classical
  simp [tally_sum, hp]

lemma tally_mono {p q : X → Prop} (h : ∀ x, p x → q x) : tally p ≤ tally q := by
  classical
  apply Finset.card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

lemma tally_union {p : X → Prop} (q : X → Y → Prop) (h : ∀ x, p x → ∃ y, q x y) :
    tally p ≤ ∑ y, tally (fun x => q x y) := by
  classical
  refine le_trans (b := #(univ.biUnion (fun y => {x | q x y}))) ?_ ?_
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨y,hy⟩ := h x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  · simp only [tally_card]
    exact card_biUnion_le

lemma tally_prod (p : X × Y → Prop) :
    tally p = ∑ x, tally (fun y => p (x,y)) := by
  classical
  simp only [tally_sum, Fintype.sum_prod_type]

/-- A change of variables on pairs. -/
lemma tally_swap {σ : X × Y → X × Y} (hσ : Involutive σ) (p : X → Prop) :
    (∑ x, tally (fun y => p (σ (x,y)).1)) = Fintype.card Y * tally p := by
  classical
  let e : X × Y ≃ X × Y := ⟨σ,σ,hσ,hσ⟩
  calc
    _ = ∑ z : X × Y, if p (σ z).1 then 1 else 0 := by
      simp only [tally_sum, Fintype.sum_prod_type]
    _ = ∑ z : X × Y, if p z.1 then 1 else 0 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, tally_sum, mul_sum]
      congr 1
      funext x
      by_cases h : p x <;> simp [h]
end

variable [Fintype I] [DecidableEq I] [Fintype V]

/-- Pulling back along an embedding preserves the proportion of satisfying assignments. -/
lemma tally_restrict [Fintype J] [DecidableEq J] (e : I ↪ J) (p : (I → V) → Prop) :
    Fintype.card V ^ Fintype.card I * tally (fun f : J → V => p (f ∘ e)) =
    Fintype.card V ^ Fintype.card J * tally p := by
  let σ : (J → V) × (I → V) → (J → V) × (I → V) :=
    fun w => (extend e w.2 w.1, w.1 ∘ e)
  have hσ : Involutive σ := by
    rintro ⟨f,g⟩
    refine Prod.ext ?_ (extend_comp e.injective g f)
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      exact e.injective.extend_apply (f ∘ e) (extend e g f) i
    · exact (extend_apply' _ _ _ h).trans (extend_apply' _ _ _ h)
  have he := tally_swap hσ (fun f : J → V => p (f ∘ e))
  simpa [σ, extend_comp e.injective, Fintype.card_fun] using he.symm

/-- Resampling the value of a single coordinate. -/
lemma tally_resample (i : I) (p : (I → V) → Prop) :
    (∑ f, tally (fun v => p (update f i v))) = Fintype.card V * tally p := by
  apply tally_swap (σ := fun z => (update z.1 i z.2, z.1 i))
  rintro ⟨f,x⟩
  simp [update_idem, update_eq_self]

/-- Resampling the values of two distinct coordinates. -/
lemma tally_resample_pair {i j : I} (hij : i ≠ j) (p : (I → V) → Prop) :
    (∑ f, tally (fun w : V × V => p (update (update f i w.1) j w.2))) =
      Fintype.card V * (Fintype.card V * tally p) := by
  let σ : (I → V) × (V × V) → (I → V) × (V × V) := fun t =>
    (update (update t.1 i t.2.1) j t.2.2, t.1 i, t.1 j)
  have hσ : Involutive σ := by
    rintro ⟨f,x,y⟩
    refine Prod.ext ?_ ?_
    · change update (update (update (update f i x) j y) i (f i)) j (f j) = f
      funext a
      by_cases hi : a = i
      · simp [hi,hij]
      · by_cases hj : a = j <;> simp [hj,hi]
    · simp [σ,hij]
  simpa only [Fintype.card_prod, mul_assoc] using tally_swap hσ p

lemma tally_collision {i j : I} (hij : i ≠ j) :
    Fintype.card V * tally (fun f : I → V => f i = f j) =
      Fintype.card V ^ Fintype.card I := by
  classical
  rw [← tally_resample i]
  have h (f : I → V) : ({x | x = f j} : Finset V) = {f j} := by ext; simp
  simp [tally_card, hij.symm,h]

/-- If every assignment satisfying `p` has some collision, at most a proportion
`|I|² / |V|` of all assignments satisfy `p`. -/
lemma tally_noninj {p : (I → V) → Prop} (h : ∀ f, p f → ¬ Injective f) :
    Fintype.card V * tally p ≤
      Fintype.card I ^ 2 * Fintype.card V ^ Fintype.card I := by
  classical
  let q := fun (f : I → V) (e : I × I) => e.1 ≠ e.2 ∧ f e.1 = f e.2
  have h' : ∀ f, p f → ∃ e, q f e := by
    intro f hf
    have hi := h f hf
    unfold Injective at hi
    push Not at hi
    obtain ⟨i,j,he,hn⟩ := hi
    exact ⟨(i,j),hn,he⟩
  refine (Nat.mul_le_mul_left _ (tally_union q h')).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _e : I × I, Fintype.card V ^ Fintype.card I := by
      apply sum_le_sum
      rintro ⟨i,j⟩ _
      by_cases hij : i = j
      · simp [q,hij,tally_card]
      · simpa [q,hij] using (tally_collision (V := V) hij).le
    _ = _ := by simp [sq]

end Erdos61
