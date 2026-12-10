import Submission.StarBip
import Submission.StarMatch
import Submission.StarFlex

/-! # Total arm mass and the simultaneous seven-submatching test

These lemmas choose one pointwise subfamily of the input links. All four-match
atoms have a uniform per-link degree regime; their mass pays for the fourth
moment of the *original* arm count. No regularity of the sizes of the links is
assumed. Predicates on their seven tested subatoms can have unrelated blockers.
-/

namespace Erdos713.StarAtom
open Finset Function StarBip
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]

/-- The actual four-match as an edge of the bipartite graph of stars. -/
def mkAtom (L : Links A B) (u : A) (v : B) (w : Fin 4 → B × A)
    (hw : w ∈ matchings (L u v) 4) : StarBip.F L :=
  ⟨((u,fun i => (w i).1), (v,fun i => (w i).2)),
    (mem_matches.mp hw).2.1, (mem_matches.mp hw).2.2, (mem_matches.mp hw).1⟩

def atomEquiv (L : Links A B) : (Σ p : A × B, ↥(matchings (L p.1 p.2) 4)) ≃ StarBip.F L where
  toFun a := mkAtom L a.1.1 a.1.2 a.2.1 a.2.2
  invFun e := ⟨(e.1.1.1,e.1.2.1), fun i => (e.1.1.2 i,e.1.2.2 i),
    mem_matches.mpr ⟨e.2.2.2,e.2.1,e.2.2.1⟩⟩
  left_inv := by rintro ⟨⟨u,v⟩,w,hw⟩; rfl
  right_inv := fun _ => rfl

theorem card_F_eq_sum (L : Links A B) : Fintype.card (StarBip.F L) =
    ∑ p : A × B, (matchings (L p.1 p.2) 4).card := by
  rw [← Fintype.card_congr (atomEquiv L), Fintype.card_sigma]; simp only [Fintype.card_coe]

/-- Total count of all single arms across links, including their original centers. -/
def armMass (L : Links A B) : ℕ := ∑ p : A × B, (L p.1 p.2).card

/-- Every nonempty link could have all its middle degrees replaced by the given global cap. -/
def Wide (L : Links A B) (D : ℕ) : Prop :=
  ∀ u v, (L u v).Nonempty → 256*D ≤ (L u v).card

/-- The final caps of the two-coordinate incidence relation in every link. -/
def Caps (L : Links A B) (D : ℕ) : Prop :=
  (∀ u v x, (leftFiber (L u v) x).card ≤ D) ∧ (∀ u v y, (rightFiber (L u v) y).card ≤ D)

omit [Fintype A] [Fintype B] in
theorem Caps.mono {L T : Links A B} {D : ℕ} (h : Caps L D) (hTL : T ≤ L) : Caps T D := by
  constructor
  · intro u v x; refine (card_le_card ?_).trans (h.1 u v x)
    exact fun y hy => mem_leftFiber.mpr (hTL u v (mem_leftFiber.mp hy))
  · intro u v y; refine (card_le_card ?_).trans (h.2 u v y)
    exact fun x hx => mem_rightFiber.mpr (hTL u v (mem_rightFiber.mp hx))

theorem exists_wide_flexible (R : Links A B) (m D : ℕ)
    (hsize : 4096 * D * Fintype.card (A × B) ≤ armMass R) :
    ∃ L ≤ R, LeftDegreeSplit L (16*m) m ∧ LeftDegreeSplit (transpose L) (16*m) m ∧
      Wide L D ∧ armMass R ≤ 16 * armMass L := by
  choose S hSR hsizeS hLeft hRight using fun u v => exists_degree_split_subrelation (R u v) m
  let L : Links A B := fun u v => if 256*D ≤ (S u v).card then S u v else ∅
  have point (u : A) (v : B) : L u v = S u v ∨ L u v = ∅ := by dsimp [L]; split <;> simp
  have emptyL {u : A} {v : B} (he : L u v = ∅) :
      (∀ x, (leftFiber (L u v) x).card ≤ 16*m) ∧
        (∀ y, (rightFiber (L u v) y).card ≤ 16*m) := by simp [he, leftFiber, rightFiber]
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; rcases point u v with he | he <;> simp only [he]
    · exact hSR u v
    · exact empty_subset _
  · intro u v; rcases point u v with he | he
    · rw [he]; exact hLeft u v
    · exact Or.inl (emptyL he).1
  · intro v u; simp only [leftFiber_transpose]; rcases point u v with he | he
    · rw [he]; exact hRight u v
    · exact Or.inl (emptyL he).2
  · intro u v; dsimp [L]; split <;> simp [*]
  · have h1 : armMass R ≤ 8 * armMass S := by
      simpa only [armMass, mul_sum] using sum_le_sum (s := univ)
        (fun (p : A×B) _ => hsizeS p.1 p.2)
    have hp (p : A × B) : (S p.1 p.2).card ≤ (L p.1 p.2).card + 256*D := by
      dsimp [L]; split <;> simp [*]; omega
    have h2 := sum_le_sum (s := univ) (fun p _ => hp p)
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h2
    change armMass S ≤ armMass L + Fintype.card (A × B) * (256 * D) at h2
    rw [show 4096*D*Fintype.card (A × B) = 16*(Fintype.card (A × B)*(256*D)) by ring] at hsize
    omega

private theorem pow4_sum_le {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∑ i, f i)^4 ≤ (Fintype.card ι)^3 * ∑ i, (f i)^4 := by
  set N := Fintype.card ι
  have h : (∑ i, f i)^2 ≤ N * ∑ i, (f i)^2 := by simpa [N] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := f))
  have h' : (∑ i, (f i)^2)^2 ≤ N * ∑ i, (f i)^4 := calc
    _ ≤ N * ∑ i, (f i ^ 2)^2 := by simpa [N] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (f i)^2))
    _ = _ := by congr 1; apply sum_congr rfl; intros; ring
  calc (∑ i, f i)^4 = ((∑ i, f i)^2)^2 := by ring
       _ ≤ (N*(∑ i, (f i)^2))^2 := Nat.pow_le_pow_left h 2
       _ = N^2 * (∑ i, (f i)^2)^2 := mul_pow ..
       _ ≤ N^2 * (N * ∑ i, (f i)^4) := Nat.mul_le_mul_left _ h'
       _ = N^3 * ∑ i, (f i)^4 := by ring

theorem armMass_le_atoms (L : Links A B) {D : ℕ} (hc : Caps L D) (hw : Wide L D) :
    (armMass L)^4 ≤ 2 * Fintype.card (A × B)^3 * Fintype.card (StarBip.F L) := by
  have hp (p : A×B) : (L p.1 p.2).card^4 ≤ 2*(matchings (L p.1 p.2) 4).card := by
    by_cases he : (L p.1 p.2).Nonempty
    · exact pow_le_twice_card_matchings 4 (hc.1 p.1 p.2) (hc.2 p.1 p.2)
        (by have := hw _ _ he; omega)
    · simp [not_nonempty_iff_eq_empty.mp he]
  have h := pow4_sum_le (fun p : A×B => (L p.1 p.2).card)
  rw [card_F_eq_sum]; unfold armMass
  calc _ ≤ _ := h
       _ ≤ Fintype.card (A × B)^3 * ∑ p : A×B, 2*(matchings (L p.1 p.2) 4).card :=
         Nat.mul_le_mul_left _ (sum_le_sum fun p _ => hp p)
       _ = _ := by rw [←mul_sum]; ring

theorem exists_atom_supply (R : Links A B) (m D : ℕ) (hc : Caps R D)
    (hsize : 4096*D*Fintype.card (A × B) ≤ armMass R) :
    ∃ L ≤ R, LeftDegreeSplit L (16*m) m ∧ LeftDegreeSplit (transpose L) (16*m) m ∧
      Wide L D ∧ Caps L D ∧
      (armMass R)^4 ≤ 131072*(Fintype.card A * Fintype.card B)^3*Fintype.card (StarBip.F L) := by
  obtain ⟨L,hLR,hx,hy,hw,hMass⟩ := exists_wide_flexible R m D hsize
  refine ⟨L,hLR,hx,hy,hw,hc.mono hLR,?_⟩
  have h4 := Nat.pow_le_pow_left hMass 4
  rw [mul_pow] at h4
  calc _ ≤ _ := h4
       _ ≤ 16^4*(2*Fintype.card (A×B)^3*Fintype.card (StarBip.F L)) :=
         Nat.mul_le_mul_left _ (armMass_le_atoms L (hc.mono hLR) hw)
       _ = _ := by rw [Fintype.card_prod]; ring

end Erdos713.StarAtom

namespace Erdos713.StarAtom
open Finset Function StarBip
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]

private def centers {L : Links A B} (a : StarBip.F L) : A×B := (a.1.1.1,a.1.2.1)
private def arms {L : Links A B} (a : StarBip.F L) : Fin 4 → B × A :=
  fun i => (a.1.1.2 i,a.1.2.2 i)

omit [Fintype A] [Fintype B] in
private theorem ext_centers_arms {L : Links A B} {a b : StarBip.F L}
    (hc : centers a = centers b) (hw : arms a = arms b) : a = b := by
  apply Subtype.ext; apply Prod.ext
  · exact Prod.ext (congrArg (fun x : A × B => x.1) hc) (funext (fun i => congrArg (fun z : B × A => z.1) (congrFun hw i)))
  · exact Prod.ext (congrArg (fun x : A × B => x.2) hc) (funext (fun i => congrArg (fun z : B × A => z.2) (congrFun hw i)))

private noncomputable def cellBad {L : Links A B} (Bad : Finset (StarBip.F L)) (p : A×B) :=
  (Bad.filter fun a => centers a = p).image arms

private theorem sum_cellBad {L : Links A B} (Bad : Finset (StarBip.F L)) :
    (∑ p, (cellBad Bad p).card) = Bad.card := by
  have hc (p : A×B) : (cellBad Bad p).card = (Bad.filter fun a => centers a = p).card := by
    apply card_image_of_injOn
    exact fun _ ha _ hb h => ext_centers_arms ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  simp_rw [hc]; exact (card_eq_sum_card_fiberwise (fun a _ => mem_univ (centers a))).symm

omit [Fintype A] [Fintype B] in
private theorem matchings_le_pow (R : Finset (B×A)) (k : ℕ) :
    (matchings R k).card ≤ R.card^k := by
  simpa [matchings] using card_filter_le (s := Fintype.piFinset fun _ : Fin k => R)
    (fun w => Injective (fun i => (w i).1) ∧ Injective (fun i => (w i).2))

/-- If the sum of the seven rejected atom counts is at most one fourth of all
atoms, there is one eight-match supporting all seven differently indexed tests. -/
theorem exists_seven_good (L : Links A B) (D : ℕ) (hc : Caps L D) (hw : Wide L D)
    (σ : Fin 7 → (Fin 4 ↪ Fin 8)) (Bad : Fin 7 → Finset (StarBip.F L))
    (hpos : 0 < Fintype.card (StarBip.F L))
    (hbad : 4 * ∑ j, (Bad j).card ≤ Fintype.card (StarBip.F L)) :
    ∃ (u : A) (v : B) (w : Fin 8 → B × A) (hw : w ∈ matchings (L u v) 8),
      ∀ j, mkAtom L u v (w ∘ σ j) (comp_mem_matchings hw (σ j)) ∉ Bad j := by
  let b (p : A×B) := ∑ j, (cellBad (Bad j) p).card
  let n (p : A×B) := (L p.1 p.2).card
  have hF : Fintype.card (StarBip.F L) ≤ ∑ p, (n p)^4 :=
    (card_F_eq_sum L).le.trans (sum_le_sum fun p _ => matchings_le_pow (L p.1 p.2) 4)
  have hB : (∑ p, 4*b p) = 4*∑ j, (Bad j).card := by
    rw [←mul_sum]; congr 1; unfold b; rw [sum_comm]; simp_rw [sum_cellBad]
  obtain ⟨p,hp,hgood⟩ : ∃ p, 0 < n p ∧ 4*b p ≤ (n p)^4 := by
    by_contra! hf
    have hpoint (p : A×B) : (n p)^4 ≤ 4*b p := by
      by_cases h : n p = 0
      · simp [h]
      · exact (hf p (Nat.pos_of_ne_zero h)).le
    have hex : ∃ p, 0 < n p := by
      by_contra! hn
      have hzero (p : A×B) := Nat.eq_zero_of_le_zero (hn p)
      simp [hzero] at hF; omega
    obtain ⟨q,hq⟩ := hex
    have ht := sum_lt_sum (s := univ) (fun p _ => hpoint p) ⟨q,mem_univ _,hf q hq⟩
    omega
  obtain ⟨w,hm,hkeep⟩ := exists_matching_avoiding_seven (L p.1 p.2) σ (fun j => cellBad (Bad j) p)
    (hc.1 p.1 p.2) (hc.2 p.1 p.2) hp (hw _ _ (card_pos.mp hp)) hgood
  refine ⟨p.1,p.2,w,hm,?_⟩
  intro j hj
  exact hkeep j (mem_image.mpr ⟨_,mem_filter.mpr ⟨hj,rfl⟩,rfl⟩)

end Erdos713.StarAtom
