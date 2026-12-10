import Submission.Heavy.PHTerms

namespace PP.PH
open Finset
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Incidence matrix, partial row sum, and restricted multiplicity of a pair. -/
def bit (c x : V) : ℕ := if G.Adj c x then 1 else 0
def degIn (U : Finset V) (c : V) := ∑ x ∈ U, bit G c x
def meet (A : Finset V) (x y : V) := ∑ c ∈ A, bit G c x * bit G c y
def wt (B : ℕ) (A : Finset V) (x y : V) := min B (meet G A x y)
def row (B : ℕ) (U A : Finset V) (x : V) := ∑ y ∈ U, wt G B A x y
def mass (B : ℕ) (U A : Finset V) := ∑ x ∈ U, row G B U A x
def incid (U A : Finset V) := ∑ c ∈ A, degIn G U c

lemma degIn_card (U : Finset V) (c : V) : degIn G U c = (U.filter (G.Adj c)).card := by
  simp [degIn,bit,sum_boole]
lemma degIn_univ (c : V) : degIn G univ c = G.degree c := by
  rw [degIn_card, ← G.card_neighborFinset_eq_degree]
  congr 1; ext; simp
lemma bit_symm (c x : V) : bit G c x = bit G x c := by simp [bit,G.adj_comm]
lemma meet_card (A : Finset V) (x y : V) : meet G A x y = (A.filter fun c => G.Adj x c ∧ G.Adj c y).card := by
  rw [card_filter]; apply sum_congr rfl
  intro c _; by_cases h : G.Adj c x <;> by_cases h' : G.Adj c y <;> simp [bit,h,h',G.adj_comm x c]
lemma meet_univ (x y : V) : meet G univ x y = codeg G x y := by rw [meet_card]; simp [codeg,G.adj_comm y]
lemma wt_symm (B : ℕ) (A : Finset V) (x y : V) : wt G B A x y = wt G B A y x := by simp [wt,meet,mul_comm]
lemma degIn_mono {U U' : Finset V} (h : U ⊆ U') (c : V) : degIn G U c ≤ degIn G U' c :=
  sum_le_sum_of_subset_of_nonneg h (by intros; omega)
lemma incid_mono {U U' : Finset V} (h : U ⊆ U') (A : Finset V) : incid G U A ≤ incid G U' A :=
  sum_le_sum fun c _ => degIn_mono G h c
lemma incid_le {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (U A : Finset V) : incid G U A ≤ U.card * D := by
  unfold incid degIn; rw [sum_comm]; apply (sum_le_card_nsmul U _ D _ :)
  intro x _; calc ∑ c ∈ A, bit G c x = degIn G A x := by simp [degIn,bit_symm G x]
                  _ ≤ degIn G univ x := degIn_mono G (subset_univ _) _
                  _ ≤ D := (degIn_univ G x) ▸ hd x

lemma doubleMeet (Z U A : Finset V) :
    ∑ x ∈ Z, ∑ y ∈ U, meet G A x y = ∑ c ∈ A, degIn G Z c * degIn G U c := by
  unfold meet
  simp_rw [sum_comm (s := U) (t := A)]
  rw [sum_comm]
  simp [degIn,sum_mul,mul_sum]; exact sum_congr rfl fun _ _ => sum_comm

lemma mass_drop_vertex (B : ℕ) (U A : Finset V) {u : V} (hu : u ∈ U) :
    mass G B U A ≤ mass G B (U.erase u) A + 2 * row G B U A u := by
  have sub (x) := sum_erase_add U (wt G B A x) hu
  calc mass G B U A = (∑ x ∈ U.erase u, row G B U A x) + row G B U A u := (sum_erase_add U _ hu).symm
       _ = (∑ x ∈ U.erase u, (row G B (U.erase u) A x + wt G B A x u)) + row G B U A u := by
         congr 1; exact sum_congr rfl fun x _ => (sub x).symm
       _ = mass G B (U.erase u) A + row G B (U.erase u) A u + row G B U A u := by
         rw [sum_add_distrib]; simp only [mass,row,wt_symm G B A _ u]
       _ ≤ _ := by have h : row G B (U.erase u) A u ≤ row G B U A u :=
                       sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; omega)
                   omega

lemma mass_drop_center (B : ℕ) (U A : Finset V) {c : V} (hc : c ∈ A) :
    mass G B U A ≤ mass G B U (A.erase c) + (degIn G U c)^2 := by
  have h (x y) : wt G B A x y ≤ wt G B (A.erase c) x y + bit G c x * bit G c y := by
    have he : meet G (A.erase c) x y + bit G c x * bit G c y = meet G A x y := sum_erase_add A _ hc
    unfold wt; omega
  calc mass G B U A ≤ ∑ x ∈ U, ∑ y ∈ U, (wt G B (A.erase c) x y + bit G c x * bit G c y) :=
         sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
       _ = _ := by simp [sum_add_distrib,mass,row,degIn,pow_two,sum_mul,mul_sum]; exact sum_comm

/-- Ordered simple heavy two-paths contribute a full cap each to the sum of
    neighbourhood masses.  Non-simple paths need not be subtracted. -/
lemma mass_bad (B : ℕ) : B * (badTwo G B).card ≤ ∑ z, mass G B (G.neighborFinset z) univ := by
  rw [badTwo,card_filter,mul_sum,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  have W : G.neighborFinset z = univ.filter (G.Adj z) := by ext; simp
  simp only [mass,row,W,sum_filter]
  apply sum_le_sum
  intro x _
  by_cases hx : G.Adj z x
  case neg => simp [hx,show ¬G.Adj x z from fun h => hx h.symm]
  rw [if_pos hx]
  apply sum_le_sum
  intro y _
  by_cases H : x ≠ y ∧ G.Adj x z ∧ G.Adj z y ∧ B < codeg G x y
  · simp [H,wt,meet_univ,min_eq_left H.2.2.2.le]
  · simp [H]

end
end PP.PH
