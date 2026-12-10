import Submission.Bose

/-!
# A collision budget for a second packing

Fold the proper signed sites `x+y-z`, with `x<y` and `z∉{x,y}`, modulo a test period.
In addition to folds of these *ordinary* sites, charge intersections with blocks `b-A` and
repetitions within the block system. At the quadratic number of blocks the resulting finite
bound has leading cube coefficient one. No modular uniqueness assumption on the input is made.
-/

open Finset
open scoped Pointwise
namespace Erdos241.CompletionBound

def pairs (A : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ) :=
  (((A.erase z) ×ˢ (A.erase z))).filter (fun xy ↦ xy.1 < xy.2)

def slice (A : Finset ℕ) (z : ℕ) : Finset ℤ :=
  (pairs A z).image fun xy ↦ (xy.1 : ℤ) + xy.2 - z

def sites (A : Finset ℕ) : Finset ℤ := A.biUnion (slice A)

private lemma pair_mem {A : Finset ℕ} {z a b} (he : (a,b) ∈ pairs A z) :
    (a ∈ A ∧ b ∈ A) ∧ a < b ∧ a ≠ z ∧ b ≠ z := by
  simp only [pairs,mem_filter,mem_product,mem_erase] at he
  exact ⟨⟨he.1.1.2, he.1.2.2⟩, he.2, he.1.1.1, he.1.2.1⟩

private lemma record_eq {A : Finset ℕ} (hu : UniqueSums A 3) {z w a b c d : ℕ}
    (hz : z ∈ A) (hw : w ∈ A) (hab : (a,b) ∈ pairs A z) (hcd : (c,d) ∈ pairs A w)
    (eq : (a : ℤ)+b-z=c+d-w) : z=w ∧ a=c ∧ b=d := by
  have ⟨⟨ha,hb⟩,h₁,h₂,h₃⟩ := pair_mem hab
  have ⟨⟨hc,hd⟩,h₄,h₅,h₆⟩ := pair_mem hcd
  have e : a ::ₘ b ::ₘ {w} = c ::ₘ d ::ₘ {z} := by
    apply hu
    all_goals simp_all <;> omega
  have hz' : z ∈ a ::ₘ b ::ₘ ({w} : Multiset ℕ) := e.symm ▸ (by simp)
  simp only [Multiset.mem_cons,Multiset.mem_singleton] at hz'
  have zw : z=w := by omega
  subst w
  have ha' : a ∈ c ::ₘ d ::ₘ ({z} : Multiset ℕ) := e ▸ (by simp)
  have hc' : c ∈ a ::ₘ b ::ₘ ({z} : Multiset ℕ) := e.symm ▸ (by simp)
  simp only [Multiset.mem_cons,Multiset.mem_singleton] at ha' hc'
  exact ⟨rfl,by omega,by omega⟩

/-- Exact number of squarefree signed sites in the ordinary integers. -/
theorem card_sites {A : Finset ℕ} (hu : UniqueSums A 3) :
    (sites A).card = A.card * (A.card - 1).choose 2 := by
  classical
  unfold sites
  rw [card_biUnion]
  · apply Eq.trans <| sum_congr (s₂ := A) (g := fun _ ↦ (A.card-1).choose 2) rfl ?_
    · simp
    · intro z hz
      rw [slice, card_image_of_injOn, pairs, card_product_filter_lt, card_erase_of_mem hz]
      rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
      have h := record_eq hu hz hz hab hcd e
      exact Prod.ext h.2.1 h.2.2
  · intro z hz w hw ne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,d⟩,hcd,e⟩ := mem_image.mp hx'
    exact ne (record_eq hu hz hw hab hcd e.symm).1

variable (m : ℕ) [NeZero m]

def folded (A : Finset ℕ) : Finset (ZMod m) := (sites A).image (Int.cast : ℤ → ZMod m)

def blocks (A : Finset ℕ) (B : Finset (ZMod m)) : Finset (ZMod m) :=
  (B ×ˢ A).image (fun p ↦ p.1 - (p.2 : ZMod m))

/-- Three distinct obstructions: losses on reducing distinct integer sites modulo `m`,
block-site overlaps, and coincident block presentations. -/
def defects (A : Finset ℕ) (B : Finset (ZMod m)) : ℕ :=
  ((sites A).card - (folded m A).card) + ((folded m A) ∩ (blocks m A B)).card +
    (B.card * A.card - (blocks m A B).card)

omit [NeZero m] in
theorem ledger_eq {A : Finset ℕ} (hu : UniqueSums A 3) (B : Finset (ZMod m)) :
    A.card * ((A.card-1).choose 2 + B.card) =
      ((folded m A) ∪ (blocks m A B)).card + defects m A B := by
  have hf : (folded m A).card ≤ (sites A).card := card_image_le
  have hb : (blocks m A B).card ≤ B.card * A.card := by simpa [blocks] using (card_image_le (s := B ×ˢ A) (f := fun p ↦ p.1 - (p.2 : ZMod m)))
  have he := card_union_add_card_inter (folded m A) (blocks m A B)
  unfold defects
  rw [Nat.mul_add, ← card_sites hu, Nat.mul_comm A.card B.card]
  omega

theorem finite_bound {A : Finset ℕ} (hu : UniqueSums A 3) (B : Finset (ZMod m))
    (hB : (A.card-1).choose 2 ≤ B.card) :
    A.card^3 ≤ m + 3*A.card^2 + defects m A B := by
  have hu' : ((folded m A) ∪ (blocks m A B)).card ≤ m := by simpa using (card_le_univ ((folded m A) ∪ (blocks m A B)))
  have h : A.card * ((A.card-1).choose 2 + (A.card-1).choose 2) ≤ m + defects m A B :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hB _)).trans ((ledger_eq m hu B).trans_le (Nat.add_le_add_right hu' _))
  have hd := Nat.choose_two_right (A.card - 1)
  cases e : A.card with
  | zero => simp
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [e,Nat.add_one_sub_one] at h hd
      have h2 : 2 * (n+1).choose 2 = (n+1)*n := by
        have ev := Nat.two_dvd_mul_add_one n
        rw [hd, mul_comm, Nat.div_mul_cancel (by simpa [mul_comm] using ev)]
      nlinarith only [h,congrArg (fun x : ℕ ↦ (n+1+1)*x) h2]

omit [NeZero m] in
/-- No block can meet a signed site if each center avoids the projected four-term
set. The signed sites are taken from actual integer triples. -/
theorem isolated_blocks {A : Finset ℕ} {B : Finset (ZMod m)}
    (avoid : ∀ b ∈ B, ∀ a ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ z ∈ A,
      b ≠ (a : ZMod m) + c + d - z) :
    Disjoint (folded m A) (blocks m A B) := by
  apply disjoint_left.mpr
  intro r hr hs
  obtain ⟨s, hsites, rfl⟩ := mem_image.mp hr
  obtain ⟨z,hz, hslice⟩ := mem_biUnion.mp hsites
  obtain ⟨⟨a,c⟩,hac,rfl⟩ := mem_image.mp hslice
  obtain ⟨⟨b,d⟩,hbd,e⟩ := mem_image.mp hs
  have ⟨⟨ha,hc⟩,_⟩ := pair_mem hac
  obtain ⟨hb,hd⟩ := mem_product.mp hbd
  apply avoid b hb a ha c hc d hd z hz
  dsimp at e
  push_cast at e
  linear_combination e

omit [NeZero m] in
/-- Ordinary difference multiplicities within distinct blocks are permitted in `finite_bound`.
This simpler sufficient condition forbids them entirely. -/
theorem no_defects {A : Finset ℕ} {B : Finset (ZMod m)}
    (injs : Set.InjOn (Int.cast : ℤ → ZMod m) ↑(sites A))
    (avoid : ∀ b ∈ B, ∀ a ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ z ∈ A,
      b ≠ (a : ZMod m)+c+d-z)
    (injb : Set.InjOn (fun p : ZMod m × ℕ ↦ p.1 - (p.2 : ZMod m)) ↑(B ×ˢ A)) :
    defects m A B = 0 := by
  have h := disjoint_iff_inter_eq_empty.mp (isolated_blocks m avoid)
  simp only [defects,h,card_empty,add_zero]
  simp only [folded,blocks,card_image_of_injOn injs,card_image_of_injOn injb,
    card_product,Nat.sub_self,zero_add]

end Erdos241.CompletionBound
