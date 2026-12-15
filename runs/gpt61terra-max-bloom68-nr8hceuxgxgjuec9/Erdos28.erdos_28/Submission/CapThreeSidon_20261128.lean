import Submission.DifferenceDescent_20261128

/-!
# Two Sidon colors for ordered cap three

This companion file does not import the conjectural specification.  It aims to
formalize the sharp fact that a globally ordered-cap-three set of natural
numbers is the union of two ordered-cap-two (Sidon) sets.  The proof colors a
progression center opposite its unique lower endpoint.
-/

open Finset Set AdditiveCombinatorics Erdos28DifferenceDescent

namespace Erdos28CapThreeSidon

/-- Under cap three, two sums of two distinct summands determine the same
    unordered pair. -/
lemma offdiag_unique (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (a b c d : ℕ) (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A)
    (hab : a < b) (hcd : c < d) (hs : a+b=c+d) : a=c ∧ b=d := by
  classical
  by_cases h : a=c
  · constructor <;> omega
  · have hne1 : a ≠ b := by omega
    have hne2 : c ≠ d := by omega
    have hne3 : a ≠ c := h
    have hne4 : a ≠ d := by omega
    have hne5 : b ≠ c := by omega
    have hne6 : b ≠ d := by omega
    let T : Finset (ℕ × ℕ) := {(a,b),(b,a),(c,d),(d,c)}
    have hT : T ⊆ reps A (a+b) := by
      intro p hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (mem_reps A (a+b) a b).mpr ⟨rfl,ha,hb⟩
      · exact (mem_reps A (a+b) b a).mpr ⟨by omega,hb,ha⟩
      · exact (mem_reps A (a+b) c d).mpr ⟨by omega,hc,hd⟩
      · exact (mem_reps A (a+b) d c).mpr ⟨by omega,hd,hc⟩
    have hcard : T.card = 4 := by
      simp [T, Prod.ext_iff, hne1, hne2, hne3, hne4, hne5, hne6,
        Ne.symm hne1, Ne.symm hne2]
    have hle := Finset.card_le_card hT
    rw [hcard, reps_card] at hle
    have hk := hcap (a+b)
    omega

/-- The lower endpoint of the nontrivial progression centered at `y`, when
    one exists, is unique. -/
lemma center_unique (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (x z x' z' y : ℕ)
    (hx : x∈A) (hz : z∈A) (hx' : x'∈A) (hz' : z'∈A)
    (_hxy : x<y) (hyz : y<z) (_hx'y : x'<y) (hyz' : y<z')
    (hs : x+z=2*y) (hs' : x'+z'=2*y) : x=x' := by
  exact (offdiag_unique A hcap x z x' z' hx hz hx' hz'
    (by omega) (by omega) (by omega)).1

/-- A lower endpoint witnessing that `y` is the center of a 3-AP in `A`. -/
def CenterPred (A : Set ℕ) (y x : ℕ) : Prop :=
  x<y ∧ x∈A ∧ y∈A ∧ ∃ z, z∈A ∧ y<z ∧ x+z=2*y

open scoped Classical in
/-- Well-founded coloring: a center has the opposite color from its chosen
    lower endpoint, which is strictly smaller. -/
noncomputable def progColor (A : Set ℕ) (y : ℕ) : Bool :=
  if h : ∃ x, CenterPred A y x then !(progColor A (Nat.find h)) else false
termination_by y
decreasing_by exact (Nat.find_spec h).1

/-- Every 3-AP has opposite colors on its lower endpoint and its center. -/
lemma progColor_opposes (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (x y z : ℕ) (hx : x∈A) (hy : y∈A) (hz : z∈A)
    (hxy : x<y) (hyz : y<z) (hs : x+z=2*y) :
    progColor A y = !(progColor A x) := by
  classical
  have h : ∃ a, CenterPred A y a := ⟨x,hxy,hx,hy,z,hz,hyz,hs⟩
  obtain ⟨ht,ha,_,z',hz',hyz',hs'⟩ := Nat.find_spec h
  have he : Nat.find h = x := center_unique A hcap (Nat.find h) z' x z y
    ha hz' hx hz ht hyz' hxy hyz hs' hs
  rw [progColor]
  simp only [dif_pos h]
  rw [he]

noncomputable def colorClass (A : Set ℕ) (b : Bool) : Set ℕ :=
  {x | x∈A ∧ progColor A x=b}

lemma colorClass_no_ap (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3) (b : Bool)
    (x y z : ℕ) (hx : x∈colorClass A b) (hy : y∈colorClass A b)
    (hz : z∈colorClass A b) (hxy : x<y) (hyz : y<z) (hs : x+z=2*y) :
    False := by
  obtain ⟨hxA,hxc⟩ := hx
  obtain ⟨hyA,hyc⟩ := hy
  obtain ⟨hzA,hzc⟩ := hz
  have h := progColor_opposes A hcap x y z hxA hyA hzA hxy hyz hs
  rw [hxc,hyc] at h
  cases b <;> simp at h

/-- If a subset of a cap-three set is progression-free then its unordered
    two-term sums are all unique, including diagonal sums. -/
lemma unique_pair_of_no_ap (A S : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3)
    (hsub : S ⊆ A)
    (hno : ∀ x y z, x∈S → y∈S → z∈S → x<y → y<z → x+z=2*y → False)
    (a b c d : ℕ) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (hs : a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases hab : a=b
  · by_cases hcd : c=d
    · left; constructor <;> omega
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · exact False.elim (hno c a d hc ha hd (by omega) (by omega) (by omega))
      · exact False.elim (hno d a c hd ha hc (by omega) (by omega) (by omega))
  · by_cases hcd : c=d
    · rcases lt_or_gt_of_ne hab with hab' | hba'
      · exact False.elim (hno a c b ha hc hb (by omega) (by omega) (by omega))
      · exact False.elim (hno b c a hb hc ha (by omega) (by omega) (by omega))
    · rcases lt_or_gt_of_ne hab with hab' | hba'
      · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
        · have h := offdiag_unique A hcap a b c d (hsub ha) (hsub hb)
            (hsub hc) (hsub hd) hab' hcd' hs
          exact Or.inl h
        · have h := offdiag_unique A hcap a b d c (hsub ha) (hsub hb)
            (hsub hd) (hsub hc) hab' hdc' (by omega)
          exact Or.inr h
      · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
        · have h := offdiag_unique A hcap b a c d (hsub hb) (hsub ha)
            (hsub hc) (hsub hd) hba' hcd' (by omega)
          right; constructor <;> omega
        · have h := offdiag_unique A hcap b a d c (hsub hb) (hsub ha)
            (hsub hd) (hsub hc) hba' hdc' (by omega)
          left; constructor <;> omega

/-- Unordered uniqueness gives the ordered sum bound two. -/
lemma sumRep_le_two_of_unique (S : Set ℕ)
    (huniq : ∀ a b c d, a∈S → b∈S → c∈S → d∈S → a+b=c+d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c)) : ∀ n, sumRep S n ≤ 2 := by
  classical
  intro n
  by_cases he : (reps S n).Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := he
    obtain ⟨hs,ha,hb⟩ := (mem_reps S n a b).mp hab
    let T : Finset (ℕ × ℕ) := {(a,b),(b,a)}
    have hsub : reps S n ⊆ T := by
      rintro ⟨c,d⟩ hcd
      obtain ⟨ht,hc,hd⟩ := (mem_reps S n c d).mp hcd
      have hu := huniq a b c d ha hb hc hd (by omega)
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · left; apply Prod.ext <;> omega
      · right; apply Prod.ext <;> omega
    calc
      sumRep S n = (reps S n).card := (reps_card S n).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ ≤ 2 := by
        have h := Finset.card_insert_le (a,b) ({(b,a)} : Finset (ℕ × ℕ))
        simpa [T] using h
  · have hz : reps S n = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [← reps_card, hz]
    simp

/-- The two explicit progression colors are Sidon in the ordered convention. -/
theorem colorClass_cap_two (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3) (b : Bool) :
    ∀ n, sumRep (colorClass A b) n ≤ 2 := by
  apply sumRep_le_two_of_unique
  intro a c d e ha hc hd he hs
  apply unique_pair_of_no_ap A (colorClass A b) hcap
  · intro x hx; exact hx.1
  · exact colorClass_no_ap A hcap b
  · exact ha
  · exact hc
  · exact hd
  · exact he
  · exact hs

/-- Ordered cap three is exactly two-Sidon-colorable; this does not assert
    that either color class retains additive-basis coverage. -/
theorem cap_three_two_sidons (A : Set ℕ) (hcap : ∀ n, sumRep A n ≤ 3) :
    ∃ C D : Set ℕ, C ∪ D = A ∧
      (∀ n, sumRep C n ≤ 2) ∧ (∀ n, sumRep D n ≤ 2) := by
  refine ⟨colorClass A false,colorClass A true,?_,colorClass_cap_two A hcap false,
    colorClass_cap_two A hcap true⟩
  ext x
  simp only [Set.mem_union, colorClass, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
  · intro hx
    cases h : progColor A x <;> simp [hx]

#print axioms offdiag_unique
#print axioms center_unique
#print axioms progColor_opposes
#print axioms colorClass_no_ap
#print axioms unique_pair_of_no_ap
#print axioms colorClass_cap_two
#print axioms cap_three_two_sidons

end Erdos28CapThreeSidon
