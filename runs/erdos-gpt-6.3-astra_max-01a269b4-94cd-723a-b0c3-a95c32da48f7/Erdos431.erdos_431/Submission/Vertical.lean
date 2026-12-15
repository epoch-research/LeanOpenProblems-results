import Submission.Walsh
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! Counting the possible vertical sums above a fixed horizontal sum. -/
namespace Erdos431.Cube
open Finset
open scoped Pointwise NNRat
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y Z K J : Type} {D : Finset X} {a b c : ℕ}

def Few (D : Finset X) (f : X → Y) (a : ℕ) : Prop := by
  classical
  exact #(D.image f) ≤ a

set_option linter.style.openClassical false
open Classical

theorem Few.of_mem {f : X → Y} {S : Finset Y} (h : ∀ x ∈ D, f x ∈ S) (hS : #S ≤ a) :
    Few D f a := by
  exact le_trans (card_le_card (image_subset_iff.mpr h)) hS

theorem Few.mono {f : X → Y} (h : Few D f a) (hab : a ≤ b) : Few D f b :=
  le_trans (show #(D.image f) ≤ a from h) hab

theorem Few.restrict {f : X → Y} {E : Finset X} (h : Few D f a) (he : E ⊆ D) :
    Few E f a := by
  exact le_trans (card_le_card (image_mono f he)) h

theorem Few.comp {f : X → Y} (h : Few D f a) (g : Y → Z) : Few D (fun x ↦ g (f x)) a := by
  unfold Few at *
  exact le_trans (by simpa [image_image, Function.comp_def] using
    (card_image_le (s := D.image f) (f := g))) h

theorem Few.congr {f g : X → Y} (h : Few D f a) (e : ∀ x ∈ D, f x = g x) : Few D g a := by
  unfold Few at *
  rwa [← image_congr e]

theorem few_const (D : Finset X) (c : Y) : Few D (fun _ ↦ c) 1 :=
  Few.of_mem (S := {c}) (by simp) (by simp)

theorem Few.pair {f : X → Y} {g : X → Z} (h : Few D f a) (k : Few D g b) :
    Few D (fun x ↦ (f x,g x)) (a*b) := by
  refine Few.of_mem (S := D.image f ×ˢ D.image g) (fun x hx ↦
    mem_product.mpr ⟨mem_image_of_mem f hx,mem_image_of_mem g hx⟩) ?_
  rw [card_product]; exact Nat.mul_le_mul h k

theorem few_pi [Fintype J] {f : X → J → Y} (h : ∀ j, Few D (fun x ↦ f x j) a) :
    Few D f (a ^ Fintype.card J) := by
  let s (j : J) := D.image fun x ↦ f x j
  refine Few.of_mem (S := Fintype.piFinset s) (fun x hx ↦
    Fintype.mem_piFinset.mpr fun j ↦ mem_image_of_mem _ hx) ?_
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _j : J, a := Finset.prod_le_prod' fun j _ ↦ h j
    _ = _ := by simp

theorem few_sum [Fintype J] [AddCommMonoid Y] {f : X → J → Y}
    (h : ∀ j, Few D (fun x ↦ f x j) a) :
    Few D (fun x ↦ ∑ j, f x j) (a ^ Fintype.card J) :=
  (few_pi (f := f) h).comp (fun r ↦ ∑ j, r j)

theorem Few.casesOn {f : X → Y} {g : X → Z} (h : Few D f a)
    (k : ∀ v, Few (D.filter fun x ↦ f x = v) g b) : Few D g (a*b) := by
  let S v := (D.filter fun x ↦ f x = v).image g
  refine Few.of_mem (S := (D.image f).biUnion S) (fun x hx ↦
    mem_biUnion.mpr ⟨f x,mem_image_of_mem f hx,mem_image_of_mem g (mem_filter.mpr ⟨hx,rfl⟩)⟩) ?_
  calc
    _ ≤ ∑ v ∈ D.image f, #(S v) := card_biUnion_le
    _ ≤ ∑ _v ∈ D.image f, b := sum_le_sum fun v _ ↦ k v
    _ = #(D.image f)*b := by simp
    _ ≤ _ := Nat.mul_le_mul_right b h

variable [Field K] {S : Finset K} {f g : K → K}

/-- The vertical list bound for signed sums, valid on arbitrary subdomains. -/
def Vertical (S : Finset K) (f : K → K) (a : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (e : J → K), (∀ j, e j = 1 ∨ e j = -1) →
    ∀ (D : Finset K) (u : K → J → K), (∀ x ∈ D, ∀ j, u x j ∈ S) →
    ∀ z : K, (∀ x ∈ D, ∑ j, e j * u x j = z) →
      Few D (fun x ↦ ∑ j, e j * f (u x j)) (a ^ (2*Fintype.card J+1))

theorem Vertical.diff {T : Finset K} (hf : Vertical S f a) (hg : Vertical T g b) :
    Vertical (S ∩ T) (fun z ↦ f z - g z) (a*b) := by
  intro J _ e he D u hu z hz
  have h := (hf e he D u (fun x hx j ↦ (mem_inter.mp (hu x hx j)).1) z hz).pair
    (hg e he D u (fun x hx j ↦ (mem_inter.mp (hu x hx j)).2) z hz)
  rw [mul_pow]
  exact (h.comp (fun p ↦ p.1-p.2)).congr fun x _ ↦ by simp [mul_sub,sum_sub_distrib]

theorem Vertical.bound (hv : Vertical S f a) [Fintype J]
    (e : J → K) (he : ∀ j, e j = 1 ∨ e j = -1) (D : Finset K) (u : K → J → K)
    (hu : ∀ x ∈ D, ∀ j, u x j ∈ S) (h : Few D (fun x ↦ ∑ j, e j * u x j) b) :
    Few D (fun x ↦ ∑ j, e j * f (u x j)) (b * a^(2*Fintype.card J+1)) := by
  apply h.casesOn
  exact fun v ↦ hv e he _ u (fun x hx ↦ hu x (mem_filter.mp hx).1) v
    (fun x hx ↦ (mem_filter.mp hx).2)

private theorem sum_mem_iter {G : Type} [AddCommGroup G] [DecidableEq G] (s : Finset J)
    (f : J → G) (A : Finset G) (h : ∀ j ∈ s, f j ∈ A) :
    ∑ j ∈ s, f j ∈ #s • A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, card_insert_of_notMem hj, succ_nsmul, add_comm (_ • A)]
    exact add_mem_add (h j (mem_insert_self ..)) (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem vertical_of_graph (Γ : Finset (K × K)) (hn : Γ.Nonempty)
    (inj : ∀ u ∈ Γ, ∀ v ∈ Γ, u.1 = v.1 → u = v)
    (sub : ∀ x ∈ S, (x,f x) ∈ Γ) (hD : #(Γ - Γ) ≤ a * #Γ) (ha : 1 ≤ a) :
    Vertical S f a := by
  intro J _ e he D u hu z hz
  let L : Finset J := {j | e j = 1}
  let R : Finset J := {j | ¬ e j = 1}
  let F x := ∑ j, e j * f (u x j)
  have hm (x : K) (hx : x ∈ D) : (z,F x) ∈ (#L • Γ) - (#R • Γ) := by
    let g j := (u x j,f (u x j))
    have hg (j : J) : g j ∈ Γ := sub _ (hu x hx j)
    have eq : (z,F x) = ∑ j ∈ L, g j - ∑ j ∈ R, g j := by
      have e1 (w : J → K) : ∑ j, e j * w j = ∑ j ∈ L, w j - ∑ j ∈ R, w j := by
        rw [← sum_filter_add_sum_filter_not univ (fun j ↦ e j = 1), sub_eq_add_neg,
          ← sum_neg_distrib]
        exact congrArg₂ (· + ·)
          (sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2, one_mul])
          (sum_congr rfl fun j hj ↦ by rw [(he j).resolve_left (mem_filter.mp hj).2, neg_one_mul])
      ext <;> simp [F, g, ← hz x hx, e1, Prod.fst_sum, Prod.snd_sum]
    rw [eq]
    exact sub_mem_sub (sum_mem_iter L g Γ (fun j _ ↦ hg j)) (sum_mem_iter R g Γ (fun j _ ↦ hg j))
  let m := #L+1
  let n := #R
  let A := m • Γ - n • Γ
  have inj' : #((D.image F) ×ˢ Γ) ≤ #A := by
    apply card_le_card_of_injOn (fun p ↦ (z,p.1) + p.2)
    · intro r hr
      obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
      obtain ⟨x,hx,he⟩ := mem_image.mp hr₁
      change (z,r.1) + r.2 ∈ m • Γ - n • Γ
      rw [← he, show m = #L+1 from rfl, succ_nsmul, add_sub_right_comm]
      exact add_mem_add (hm x hx) hr₂
    · intro r hr t ht eq
      have h : r.2 = t.2 := inj _ (mem_product.mp hr).2 _ (mem_product.mp ht).2
        (by simpa using congrArg Prod.fst eq)
      exact Prod.ext (by simpa [h] using congrArg Prod.snd eq) h
  rw [card_product] at inj'
  have hb : #A ≤ a^(m+n) * #Γ := by
    have hp := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hn Γ m n
    have h : 0 < #Γ := card_pos.mpr hn
    have hh : (#(Γ - Γ) / #Γ : ℚ≥0) ≤ a := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast hD
    have hh' : (#A : ℚ≥0) ≤ (a:ℚ≥0)^(m+n) * #Γ := by
      apply hp.trans; gcongr
    exact_mod_cast hh'
  have h1 : m+n ≤ 2 * Fintype.card J+1 := by
    have : #L ≤ Fintype.card J := card_le_univ _
    have : #R ≤ Fintype.card J := card_le_univ _
    unfold m n; omega
  exact (Nat.le_of_mul_le_mul_right (inj'.trans hb) (card_pos.mpr hn)).trans
    (Nat.pow_le_pow_right ha h1)

end
end Erdos431.Cube
