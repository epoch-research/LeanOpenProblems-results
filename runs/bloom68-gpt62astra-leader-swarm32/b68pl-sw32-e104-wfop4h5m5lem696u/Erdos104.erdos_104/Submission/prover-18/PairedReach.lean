import Submission.FoldedTests

/-! Finite reach of Boolean sign pairs on the plane and on a restricted carrier. -/

namespace Erdos104.PairedReach
noncomputable section
open Erdos104.Radical Erdos104.FoldedPolys MvPolynomial SignType Function
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Pt := Plane ℝ

abbrev signs {I : Type*} (q : I → P) (x : Pt) : I → SignType := FoldedTests.signs q x

def bits {I : Type*} (q : I → P) (x : Pt) : I → Bool := fun j => decide (0 < eval x (q j))

variable {ι : Type*} {U V J : Type}

def profiles (S : Finset ι) (b c : ι → Pt) (p : U → P) (q : V → P) :=
  S.image fun e => (bits p (b e),bits q (c e))

/-- A unary bank admits a bounded number of injectively realized sign profiles. -/
def Unary (r : J → P) (A : Set Pt) (k : ℕ) := ∀ (I : Type) [Fintype I] (x : I → Pt),
  (∀ i, x i ∈ A) → Injective (fun i => signs r (x i)) → Fintype.card I ≤ k

/-- The sign decoder comparison, in the only form needed from the folded chart.
`z` can repeat either input label and can use a different branch at each true mark. -/
def Comparison (S : Finset ι) (b c : ι → Pt) (p : U → P) (q : V → P) (r : J → P) :=
  ∀ (I : Type) [Fintype I] (z : I → ι), (∀ i, z i ∈ S) →
    Injective (fun i => (signs p (b (z i)), signs q (c (z i)))) →
    Fintype.card I ≤ 9 * (Set.range (fun i => signs r (b (z i)))).ncard

lemma unary_range {I : Type*} [Finite I] (x : I → Pt) {r : J → P} {A : Set Pt} {k : ℕ}
    (H : Unary r A k) (h : ∀ i, x i ∈ A) : (Set.range (fun i => signs r (x i))).ncard ≤ k := by
  let S := Set.range (fun i => signs r (x i))
  have hS : S.Finite := Set.finite_range _
  let _ := hS.fintype
  let w (s : S) := s.property.choose
  have hw (s : S) : signs r (x (w s)) = s.val := s.property.choose_spec
  rw [show Set.range (fun i => signs r (x i))=S from rfl, ← Set.fintypeCard_eq_ncard]
  exact H S (fun s => x (w s)) (fun s => h (w s))
    (fun s t heq => Subtype.ext ((hw s).symm.trans (heq.trans (hw t))))

lemma bits_of_signs {J : Type*} {q : J → P} {x y : Pt} (h : signs q x = signs q y) :
    bits q x = bits q y := by
  funext j
  change decide (0 < eval x (q j)) = decide (0 < eval y (q j))
  apply Bool.decide_congr
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, show sign (eval x (q j)) = sign (eval y (q j)) from congrFun h j]

/-- One representative from each Boolean profile is enough: injectivity then also
holds for the ternary profiles on those representatives. -/
theorem pair_count (S : Finset ι) (b c : ι → Pt) (p : U → P) (q : V → P) (r : J → P)
    {A : Set Pt} {k : ℕ} (H : Comparison S b c p q r) (hr : Unary r A k)
    (ha : ∀ e ∈ S, b e ∈ A) : (profiles S b c p q).card ≤ 9*k := by
  let T := profiles S b c p q
  have hw (v : T) : ∃ e ∈ S, (bits p (b e),bits q (c e)) = (v : _ ) := Finset.mem_image.mp v.property
  let z (v : T) : ι := (hw v).choose
  have hz (v : T) : z v ∈ S ∧ (bits p (b (z v)),bits q (c (z v))) = v.val := (hw v).choose_spec
  have hinj : Injective (fun v : T => (signs p (b (z v)),signs q (c (z v)))) := by
    intro v w hh
    apply Subtype.ext
    rw [← (hz v).2, ← (hz w).2]
    exact Prod.ext (bits_of_signs (congrArg Prod.fst hh)) (bits_of_signs (congrArg Prod.snd hh))
  have h1 := H T z (fun i => (hz i).1) hinj
  have h2 := unary_range (fun i : T => b (z i)) hr (fun i => ha _ (hz i).1)
  simpa only [Fintype.card_coe] using h1.trans (Nat.mul_le_mul_left 9 h2)

/-- Switch sides to use a carrier containing the second site. -/
theorem card_profiles_swap (S : Finset ι) (b c : ι → Pt) (p : U → P) (q : V → P) :
    (profiles S b c p q).card = (profiles S c b q p).card := by
  have hh : (profiles S b c p q).image Prod.swap = profiles S c b q p := by
    simp only [profiles, Finset.image_image]; rfl
  rw [← hh]
  exact (Finset.card_image_of_injective _ Prod.swap_injective).symm

/-- Unary (whole plane and one irreducible curve) sign budgets. -/
def sumDeg {J : Type*} [Fintype J] (q : J → P) : ℕ := ∑ j, (q j).totalDegree

structure SignBounds : Prop where
  plane : ∀ {J : Type} [Fintype J] (q : J → P), Unary q Set.univ ((2 + 2*sumDeg q)^2)
  curve : ∀ {J : Type} [Fintype J] (q : J → P) (f : P), Irreducible f →
    Unary q {x | eval x f = 0} (f.totalDegree*(2 + 2*sumDeg q + f.totalDegree))

/-- A common constant for bounds on the folded correspondence. -/
def visitBound : ℕ := 110000000

lemma comparison_fold (S : Finset ι) (b c : ι → Pt) (a g : Pt) (p : U → P) (q : V → P)
    (hf : ∀ e ∈ S, FoldGeometry.Fold a g (b e) (c e)) (ha : ∀ e ∈ S, a ≠ b e) (hg : ∀ e ∈ S, g ≠ b e) :
    Comparison S b c p q (FoldedTests.combined a g p q) := by
  intro I _ z hz hi
  exact FoldedTests.card_paired a g (b ∘ z) (c ∘ z) (fun i => hf _ (hz i))
    (fun i => ha _ (hz i)) (fun i => hg _ (hz i)) p q hi

variable [Fintype U] [Fintype V]

theorem plane (B : SignBounds) (S : Finset ι) (b c : ι → Pt) (a g : Pt) (p : U → P) (q : V → P)
    (hf : ∀ e ∈ S, FoldGeometry.Fold a g (b e) (c e)) (ha : ∀ e ∈ S, a ≠ b e) (hg : ∀ e ∈ S, g ≠ b e) :
    (profiles S b c p q).card ≤ visitBound * (1 + sumDeg p + sumDeg q)^2 := by
  let r := FoldedTests.combined a g p q
  have h := pair_count S b c p q r (comparison_fold S b c a g p q hf ha hg) (B.plane r) (by simp)
  have d : sumDeg r ≤ 1692 * (sumDeg p + sumDeg q) := FoldedTests.combined_degree ..
  apply h.trans
  calc 9*(2 + 2*sumDeg r)^2 ≤ 9*(3384*(1 + sumDeg p + sumDeg q))^2 := by gcongr; omega
       _ ≤ _ := by rw [mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

theorem left (B : SignBounds) (S : Finset ι) (b c : ι → Pt) (a g : Pt) (p : U → P) (q : V → P)
    (hf : ∀ e ∈ S, FoldGeometry.Fold a g (b e) (c e)) (ha : ∀ e ∈ S, a ≠ b e) (hg : ∀ e ∈ S, g ≠ b e)
    (f : P) (hirr : Irreducible f) (hz : ∀ e ∈ S, eval (b e) f = 0) :
    (profiles S b c p q).card ≤ visitBound * f.totalDegree * (1 + f.totalDegree + sumDeg p + sumDeg q) := by
  let r := FoldedTests.combined a g p q
  let d := f.totalDegree
  have h := pair_count S b c p q r (comparison_fold S b c a g p q hf ha hg) (B.curve r f hirr) hz
  have hd : sumDeg r ≤ 1692 * (sumDeg p + sumDeg q) := FoldedTests.combined_degree ..
  apply h.trans
  calc 9*(d*(2+2*sumDeg r+d)) ≤ 9*(d*(3384*(1+d+sumDeg p+sumDeg q))) := by gcongr; omega
       _ = (9*3384)*d*(1+d+sumDeg p+sumDeg q) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 9*3384 ≤ visitBound))

theorem right (B : SignBounds) (S : Finset ι) (b c : ι → Pt) (a g : Pt) (p : U → P) (q : V → P)
    (hf : ∀ e ∈ S, FoldGeometry.Fold a g (b e) (c e)) (ha : ∀ e ∈ S, a ≠ c e) (hg : ∀ e ∈ S, g ≠ c e)
    (f : P) (hirr : Irreducible f) (hz : ∀ e ∈ S, eval (c e) f = 0) :
    (profiles S b c p q).card ≤ visitBound * f.totalDegree * (1 + f.totalDegree + sumDeg p + sumDeg q) := by
  rw [card_profiles_swap]
  simpa only [add_right_comm (1+f.totalDegree)] using
    left B S c b a g q p (fun e he => (hf e he).swap) ha hg f hirr hz

end
end Erdos104.PairedReach
