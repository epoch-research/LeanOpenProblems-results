import Submission.Erdos571.DualSmallRoute

/-! Second-moment pruning. `heavy` is a union of actual offending fibres;
for marked fibres the index includes the specific mark, not just its slot.
Counting extensions and summing over slot tests takes place before the poles
are fixed. -/
namespace E571Work.Dual.Small
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] (H : Host V M)

section Heavy
variable {I A : Type*} [Fintype I]

def heavy (F : I → Finset A) (T : ℕ) : Finset A :=
  (univ.filter (fun i ↦ T < (F i).card)).biUnion F

lemma light_of_not_heavy {F : I → Finset A} {T : ℕ} {p : A} {i : I}
    (hp : p ∈ F i) (hn : p ∉ heavy F T) : (F i).card ≤ T := by
  by_contra! h; exact hn (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hp⟩)

lemma heavy_le (F : I → Finset A) (T : ℕ) : (T : ℝ) * (heavy F T).card ≤ ∑ i, ((F i).card : ℝ)^2 := by
  let S := univ.filter (fun i ↦ T < (F i).card)
  have hc : ((heavy F T).card : ℝ) ≤ ∑ i ∈ S, ((F i).card : ℝ) := by exact_mod_cast card_biUnion_le (s := S) (t := F)
  calc _ ≤ (T : ℝ) * ∑ i ∈ S, ((F i).card : ℝ) := by gcongr
       _ = ∑ i ∈ S, (T : ℝ)*(F i).card := mul_sum ..
       _ ≤ ∑ i ∈ S, ((F i).card : ℝ)^2 := by
         apply sum_le_sum; intro i hi; rw [sq]; gcongr
         exact_mod_cast (mem_filter.mp hi).2.le
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

end Heavy

/-- Routes whose prescribed interval belongs to a given exceptional family;
impossible intervals cost nothing. -/
def cyl (n a j : ℕ) (F : Finset (Route V j)) : Finset (Route V n) :=
  if h : a+j ≤ n then univ.filter (fun p ↦ adjRoute H p ∧ seg p a j h ∈ F) else ∅

lemma mem_cyl {n a j : ℕ} (h : a+j ≤ n) {F : Finset (Route V j)} {p : Route V n} :
    p ∈ cyl H n a j F ↔ adjRoute H p ∧ seg p a j h ∈ F := by simp [cyl,h]

lemma cyl_le {D : ℝ} (hD : 0 ≤ D) (hd : ∀ x, (H.G.degree x : ℝ) ≤ D) (n a j : ℕ)
    (F : Finset (Route V j)) : ((cyl H n a j F).card : ℝ) ≤ F.card * D^(n-j) := by
  by_cases h : a+j ≤ n
  · exact extension_le H hD hd h _ F (fun _ hp ↦ ((mem_cyl H h).mp hp).1) (fun _ hp ↦ ((mem_cyl H h).mp hp).2)
  · simp only [cyl,dif_neg h,card_empty,Nat.cast_zero]; positivity

lemma cyl_heavy {I : Type*} [Fintype I] {D Z : ℝ} (hD : 0 ≤ D) (hd : ∀ x, (H.G.degree x : ℝ) ≤ D)
    {n j : ℕ} (hj : j ≤ n) (a T : ℕ) (F : I → Finset (Route V j))
    (h : (∑ i, ((F i).card : ℝ)^2) ≤ Z*D^j) : (T : ℝ) * (cyl H n a j (heavy F T)).card ≤ Z*D^n := calc
  _ ≤ (T : ℝ)*((heavy F T).card * D^(n-j)) := mul_le_mul_of_nonneg_left (cyl_le H hD hd _ _ _ _) (by positivity)
  _ = ((T : ℝ)*(heavy F T).card) * D^(n-j) := (mul_assoc ..).symm
  _ ≤ (Z*D^j)*D^(n-j) := mul_le_mul_of_nonneg_right ((heavy_le F T).trans h) (pow_nonneg hD _)
  _ = _ := by rw [mul_assoc,← pow_add, Nat.add_sub_of_le hj]

def plain (j : ℕ) (u : V × V) := routes H j u.1 u.2

def marked (j : ℕ) (i : Fin j) (u : V × V × M) :=
  (routes H j u.1 u.2.1).filter (fun p ↦ u.2.2 ∈ lab H p i)

abbrev Tests (s : ℕ) := Fin (s+4) × Fin (s+2)

def shortEx (s T : ℕ) (u : Tests s) := cyl H (s+3) u.1 u.2 (heavy (plain H u.2) T)

def markEx [Fintype M] (s T : ℕ) (u : Tests s) := cyl H (s+3) u.1 (s+2) (heavy (marked H (s+2) u.2) T)

def exceptions [Fintype M] (s T : ℕ) : Finset (Window V s) :=
  univ.biUnion (fun u ↦ shortEx H s T u ∪ markEx H s T u)

/-- A uniform exception bound; the degree majorant `A` can also be used as
the growth factor in the moment bounds. -/
lemma exceptions_le [Fintype M] (s T : ℕ) {A Z : ℝ} (hA : 0 ≤ A) (hd : ∀ x, (H.G.degree x : ℝ) ≤ A)
    (hw : ∀ j ≤ s+1, (∑ x, ∑ y, μ H j x y ^ 2) ≤ nV V * A^j)
    (hm : ∀ i : Fin (s+2), (∑ x, ∑ y, ∑ c, μmark H (s+2) i x y c ^ 2) ≤ Z * A^(s+2)) :
    (T : ℝ)*(exceptions H s T).card ≤ ((s+4:ℕ)*(s+2:ℕ) : ℕ) * ((nV V+Z)*A^(s+3)) := by
  let E (u : Tests s) := shortEx H s T u ∪ markEx H s T u
  have hU : ((exceptions H s T).card : ℝ) ≤ ∑ u, ((E u).card : ℝ) := by exact_mod_cast card_biUnion_le (s := univ) (t := E)
  have hc (u : Tests s) : (T : ℝ) * (E u).card ≤ (nV V+Z)*A^(s+3) := by
    have h₁ : (T : ℝ)*(shortEx H s T u).card ≤ nV V*A^(s+3) := by
      apply cyl_heavy H hA hd (by have := u.2.isLt; omega)
      simpa only [Fintype.sum_prod_type, plain, μ] using hw u.2 (by omega)
    have h₂ : (T : ℝ)*(markEx H s T u).card ≤ Z*A^(s+3) := by
      apply cyl_heavy H hA hd (by omega)
      simpa only [Fintype.sum_prod_type,marked,μmark] using hm u.2
    have h₃ : ((E u).card : ℝ) ≤ (shortEx H s T u).card + (markEx H s T u).card := by exact_mod_cast card_union_le _ _
    calc _ ≤ (T : ℝ)*((shortEx H s T u).card + (markEx H s T u).card) := by gcongr
         _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add h₁ h₂
  calc _ ≤ (T : ℝ)*∑ u, ((E u).card : ℝ) := by gcongr
       _ = _ := mul_sum ..
       _ ≤ ∑ _u : Tests s, (nV V+Z)*A^(s+3) := sum_le_sum fun u _ ↦ hc u
       _ = _ := by simp [Tests,Fintype.card_prod]

/-- The pointwise tests that survive pruning. These are upper bounds on
*all* routes at the indicated endpoints, not only on retained routes. -/
structure Tested (s T : ℕ) (p : Window V s) : Prop where
  short : ∀ a j (h : a+j ≤ s+3), j ≤ s+1 →
    (routes H j (pt p a (by omega)) (pt p (a+j) h)).card ≤ T
  mark : ∀ a (h : a+(s+2) ≤ s+3) (i : Fin (s+2)) c, c ∈ lab H (seg p a (s+2) h) i →
    ((routes H (s+2) (pt p a (by omega)) (pt p (a+(s+2)) h)).filter (fun q ↦ c ∈ lab H q i)).card ≤ T

lemma tested_of_not_exception [Fintype M] {s T : ℕ} {p : Window V s} (hp : adjRoute H p)
    (hn : p ∉ exceptions H s T) : Tested H s T p := by
  have avoid (u : Tests s) : p ∉ shortEx H s T u ∧ p ∉ markEx H s T u :=
    ⟨fun he ↦ hn (mem_biUnion.mpr ⟨u,mem_univ _,mem_union_left _ he⟩),
     fun he ↦ hn (mem_biUnion.mpr ⟨u,mem_univ _,mem_union_right _ he⟩)⟩
  constructor
  · intro a j h hj
    let u : Tests s := (⟨a,by omega⟩,⟨j,by omega⟩)
    apply light_of_not_heavy (F := plain H j) (i := (pt p a (by omega),pt p (a+j) h)) (seg_mem H hp h)
    exact fun he ↦ (avoid u).1 ((mem_cyl H h).mpr ⟨hp,he⟩)
  · intro a h i c hc
    let u : Tests s := (⟨a,by omega⟩,i)
    apply light_of_not_heavy (F := marked H (s+2) i) (i := (pt p a (by omega),pt p (a+(s+2)) h,c))
      (mem_filter.mpr ⟨seg_mem H hp h,hc⟩)
    exact fun he ↦ (avoid u).2 ((mem_cyl H h).mpr ⟨hp,he⟩)

end
end E571Work.Dual.Small
