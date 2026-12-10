import Submission.GaugeLayer
import Submission.OwnerBall

/-!
# Finite signed layer charges

We count the four exceptional classes of `GaugeLayer`. The first three consume, respectively,
a pointwise mixed-order quota, a two-owner pair count, and an owner-vs-ball collision budget.
-/

noncomputable section
namespace Erdos104.GaugeLayer
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

@[simp] theorem χ_true : χ True = 1 := if_pos trivial
@[simp] theorem χ_false : χ False = 0 := if_neg not_false
private lemma chi_mono {p q : Prop} (h : p → q) : χ p ≤ χ q := by
  by_cases hp : p
  · simp [χ,hp,h hp]
  · simp [χ,hp]
private lemma chi_le_one (p : Prop) : χ p ≤ 1 := by simp [χ]; split <;> simp
private lemma sum_eq_card_chi {T : Type*} [Fintype T] (p : T → Prop) :
    (∑ i, χ (p i)) = (univ.filter p).card := (card_filter ..).symm
private lemma chi_exists_le {T : Type*} [Fintype T] (p : T → Prop) :
    χ (∃ i, p i) ≤ ∑ i, χ (p i) := by
  by_cases he : ∃ i, p i
  · obtain ⟨i,hi⟩ := he
    calc _ ≤ χ (p i) := by simp [χ,hi,show ∃ a, p a from ⟨i,hi⟩]
         _ ≤ _ := single_le_sum (f := fun i => χ (p i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · simp [χ,he]

private theorem sum_threshold (R h : ℕ) : (∑ i : Fin R, χ (i.val < h)) = min R h := by
  rw [Fin.sum_univ_eq_sum_range (fun i => χ (i < h))]
  have hS : (range R).filter (fun i => i < h) = range (min R h) := by ext; simp
  have hC := congrArg card hS
  rw [card_range,card_filter] at hC
  convert hC using 1
  apply sum_congr rfl; intro i hi; by_cases h₁ : i < h <;> simp [χ,h₁]

private theorem sum_broad_threshold (R h : ℕ) : (∑ i : Fin R, χ (i.val/2 < h)) ≤ 2*h := by
  simp_rw [show ∀ i:ℕ, i/2<h ↔ i<2*h from by intro; omega]
  rw [sum_threshold]
  exact min_le_right ..

/-- Group a finite count by two site labels. -/
private lemma pair_sum {T I : Type*} [Fintype T] [Fintype I]
    (P : T → Prop) (f g : T → I) :
    (∑ i, ∑ j, ∑ e, χ (P e ∧ f e = i ∧ g e = j)) = ∑ e, χ (P e) := by
  classical
  calc
    _ = ∑ e, ∑ i, ∑ j, χ (P e ∧ f e = i ∧ g e = j) := by
      simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset T))]
    _ = _ := by
      apply sum_congr rfl; intro e _
      by_cases he : P e <;> simp [he, χ, ite_and, Eq.comm (a := f e), Eq.comm (a := g e)]

namespace Diagram
variable {F I E V : Type*} [Field F] [Fintype I] [Fintype E] [Fintype V]
variable (D : Diagram F I E) (o : V → Ord F)

/-- Actual broad owners at zero-based depth `t`. -/
def pool (o : Ord F) (t : ℕ) : Finset I := univ.filter (fun i => t/2 < o.pole (D.z i))

abbrev layer (_D : Diagram F I E) (V : Type*) (R : ℕ) := V × Fin R

variable {R : ℕ}

def light (M : ℕ) (l : D.layer V R) : Prop := (D.pool (o l.1) l.2).card ≤ M

omit [Fintype E] in
theorem pool_budget : ∑ l : D.layer V R, (D.pool (o l.1) l.2).card ≤
    2 * ∑ v, ∑ i, (o v).pole (D.z i) := by
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro v _
  change (∑ t : Fin R, (D.pool (o v) t).card) ≤ _
  simp only [pool, card_filter, mul_sum]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  apply le_trans _ (sum_broad_threshold R ((o v).pole (D.z i)))
  apply Eq.le
  apply sum_congr rfl; intro t _
  by_cases h : t.val/2 < (o v).pole (D.z i) <;> simp [χ,h]

/-- Contribution from the locations where the full pool is large. -/
def macroMass (M : ℕ) : ℕ :=
  ∑ l : D.layer V R, ∑ e, χ (¬D.light o M l ∧ D.Mixed (o l.1) e)
/-- Light layers with two or more owners on a single mark. -/
def multiMass (M : ℕ) : ℕ :=
  ∑ l : D.layer V R, ∑ e, χ (D.light o M l ∧ D.Multi (o l.1) l.2 e)
/-- Light layers where the opposite-coordinate depth ball contains the owner itself. -/
def coarseMass (M : ℕ) (a : Fin 3) : ℕ :=
  ∑ l : D.layer V R, ∑ e, χ (D.light o M l ∧ D.Coarse (o l.1) l.2 e a)
/-- Residual private mixed-alignment contacts, with the owner in a specified slot. -/
def privateMass (M : ℕ) (a : Fin 3) : ℕ :=
  ∑ l : D.layer V R, ∑ e, χ (D.light o M l ∧ D.Private (o l.1) l.2 e a)

/-- The number of places with a large pool is charged using the total site pole budget;
no uniform bound on either the number of places or pole orders is needed. -/
theorem macro_budget {T B : ℕ} (M : ℕ) (hmix : ∀ v, ∑ e, χ (D.Mixed (o v) e) ≤ T)
    (hsites : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B) :
    (M+1) * D.macroMass (R:=R) o M ≤ 2*B*T := by
  calc
    _ ≤ ∑ l : D.layer V R, (D.pool (o l.1) l.2).card * T := by
      rw [macroMass,mul_sum]
      apply sum_le_sum; intro l _
      by_cases h : D.light o M l
      · simp [h]
      · have h' : M+1 ≤ (D.pool (o l.1) l.2).card := by simpa [light] using h
        simpa only [h, not_false_eq_true, true_and] using Nat.mul_le_mul h' (hmix l.1)
    _ ≤ _ := by rw [←sum_mul]; gcongr; exact (D.pool_budget o).trans (Nat.mul_le_mul_left _ hsites)

/-- Sum over all marked fibers restricted to a given pool pair. -/
private lemma pool_pair {K : ℕ} (hc : D.PairCap K) (O : Finset I) (a b : Fin 3) :
    (∑ e, χ (a ≠ b ∧ D.site e a ∈ O ∧ D.site e b ∈ O)) ≤ K*O.card^2 := by
  classical
  by_cases hab : a = b
  · simp [hab]
  let P e := a ≠ b ∧ D.site e a ∈ O ∧ D.site e b ∈ O
  rw [← pair_sum (P := P) (D.site · a) (D.site · b)]
  calc
    _ ≤ ∑ i, ∑ j, (if i ∈ O ∧ j ∈ O then K else 0) := by
      gcongr with i hi j hj
      by_cases hij : i ∈ O ∧ j ∈ O
      · rw [if_pos hij]
        exact le_trans (sum_le_sum fun _ _ => chi_mono And.right) (hc a b hab i j)
      · rw [if_neg hij]
        apply Nat.le_zero.mpr <| sum_eq_zero ?_
        intro e _
        apply if_neg
        rintro ⟨hh, rfl, rfl⟩; exact hij hh.2
    _ = K*O.card^2 := by
      simp only [ite_and, sum_ite_irrel, sum_const_zero]
      simp
      ring

/-- Two distinct broad owners on a mark cost one bounded-codegree pair. -/
theorem multi_budget {K B : ℕ} (M : ℕ) (hc : D.PairCap K)
    (hsites : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B) :
    D.multiMass (R:=R) o M ≤ 18 * K * M * B := by
  have rows (l : D.layer V R) : (∑ e, χ (D.light o M l ∧ D.Multi (o l.1) l.2 e)) ≤
      9 * K * M * (D.pool (o l.1) l.2).card := by
    by_cases h : D.light o M l
    swap
    · simp [h]
    let O := D.pool (o l.1) l.2
    have hO (i) : i ∈ O ↔ (l.2:ℕ)/2 < (o l.1).pole (D.z i) := by simp [O,pool]
    calc
      _ ≤ ∑ e, ∑ a : Fin 3, ∑ b : Fin 3, χ (a ≠ b ∧ D.site e a ∈ O ∧ D.site e b ∈ O) := by
        apply sum_le_sum; intro e _
        let p a b := a ≠ b ∧ D.site e a ∈ O ∧ D.site e b ∈ O
        have hh : χ (D.light o M l ∧ D.Multi (o l.1) l.2 e) ≤ χ (∃ a b, p a b) :=
          chi_mono (by simp [Multi, p, hO])
        exact hh.trans <| (chi_exists_le _).trans (sum_le_sum fun a _ => chi_exists_le (p a))
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ e, χ (a ≠ b ∧ D.site e a ∈ O ∧ D.site e b ∈ O) := by
        rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, K * O.card^2 := by gcongr with a _ b _; exact D.pool_pair hc O a b
      _ ≤ _ := by
        change O.card ≤ M at h
        change _ ≤ 9*K*M*O.card
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc _ = 9*K*O.card*O.card := by ring
             _ ≤ _ := by gcongr
  calc
    _ ≤ ∑ l : D.layer V R, 9*K*M*(D.pool (o l.1) l.2).card := sum_le_sum fun l _ => rows l
    _ ≤ _ := by
      rw [← mul_sum]
      calc _ ≤ 9*K*M*(2*B) := Nat.mul_le_mul_left _
                              ((D.pool_budget o).trans (Nat.mul_le_mul_left 2 hsites))
           _ = _ := by ring

/-- Germs in the same opposite-coordinate ball at the given positive precision. Explicit
equality is necessary because `Ord.val` has a finite junk value at zero. -/
def Close (o : Ord F) (t : ℕ) (i j : I) : Prop :=
  i = j ∨ (t : ℤ) < o.val (D.w i-D.w j)

omit [Fintype E] [Fintype I] in
private lemma close_symm {o : Ord F} {t : ℕ} {i j : I} (h : D.Close o t i j) :
    D.Close o t j i := by
  rcases h with (rfl | h)
  · exact Or.inl rfl
  · apply Or.inr
    simpa only [← neg_sub (D.w i) (D.w j), o.neg] using h

omit [Fintype I] [Fintype E] in
private lemma close_trans {o : Ord F} {t : ℕ} {i j k : I} (h₁ : D.Close o t i j)
    (h₂ : D.Close o t j k) : D.Close o t i k := by
  by_cases hik : i=k
  · exact Or.inl hik
  rcases h₁ with (rfl|h₁)
  · exact h₂
  rcases D.close_symm h₂ with (rfl|h₂)
  · exact Or.inr h₁
  have hh : D.w i-D.w j-(D.w k-D.w j) ≠ 0 := by
    rw [sub_sub_sub_cancel_right, sub_ne_zero]; exact D.w_inj.ne hik
  have ho := o.tri hh
  rw [sub_sub_sub_cancel_right] at ho
  exact Or.inr ((lt_min h₁ h₂).trans_le ho)

/-- A tag realizing exactly equality in that ball. -/
def ballTag (o : Ord F) (t : ℕ) (i : I) : Set I := {j | D.Close o t i j}

omit [Fintype I] [Fintype E] in
lemma ballTag_eq_iff {o : Ord F} {t : ℕ} {i j : I} :
    D.ballTag o t i = D.ballTag o t j ↔ D.Close o t i j := by
  constructor
  · intro h
    have hj : j ∈ D.ballTag o t j := Or.inl rfl
    rwa [← h] at hj
  · intro h
    ext k
    exact ⟨fun ik => D.close_trans (D.close_symm h) ik, fun jk => D.close_trans h jk⟩

/-- Opposite-coordinate agreement across all depths costs at most the total zero orders. -/
theorem agreement_budget (H : ℕ)
    (hH : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H) :
    (∑ l : D.layer V R, ∑ i, Erdos104.OwnerBall.otherCount (D.ballTag (o l.1) l.2) i) ≤
      Fintype.card I*(Fintype.card I-1)*H := by
  apply Erdos104.OwnerBall.agreement_energy
  intro i j hji
  rw [card_filter, Fintype.sum_prod_type]
  apply le_trans _ (hH j i hji)
  apply sum_le_sum; intro v _
  calc
    _ = ∑ t : Fin R, χ (t.val < ((o v).val (D.w j-D.w i)).toNat) := by
      apply sum_congr rfl; intro t _
      simp only [ballTag_eq_iff, Close, or_iff_right hji, χ]
      split <;> split <;> omega
    _ = _ := sum_threshold ..
    _ ≤ _ := min_le_right ..

/-- The concentration estimate for one possible owner slot. The bound involves the number of
light owners, *not* an upper bound on the number of sites in the contacting ball. -/
theorem coarse_budget {K B H : ℕ} (M : ℕ) (a : Fin 3) (hc : D.PairCap K)
    (hsites : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B)
    (hH : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H) :
    (D.coarseMass (R:=R) o M a)^2 ≤ K^2 * M * (2*B) * (Fintype.card I*(Fintype.card I-1)*H) := by
  classical
  let b : Fin 3 := a+1
  have hab : a ≠ b := by fin_cases a <;> decide
  let P (l : D.layer V R) e := D.light o M l ∧ D.Coarse (o l.1) l.2 e a
  let W (l : D.layer V R) i j := ∑ e, χ (P l e ∧ D.site e a = i ∧ D.site e b = j)
  let O (l : D.layer V R) := if D.light o M l then D.pool (o l.1) l.2 else ∅
  have hOM l : (O l).card ≤ M := by dsimp [O]; split <;> simp_all [light]
  have hO l : (O l).card ≤ (D.pool (o l.1) l.2).card := by dsimp [O]; split <;> simp
  have hOc : ∑ l, (O l).card ≤ 2*B :=
    (sum_le_sum fun l _ => hO l).trans ((D.pool_budget o).trans (Nat.mul_le_mul_left 2 hsites))
  have hWK l i j : W l i j ≤ K :=
    le_trans (sum_le_sum fun _ _ => chi_mono And.right) (hc a b hab i j)
  have hConv l i j (h : 0 < W l i j) :
      i ∈ O l ∧ j ≠ i ∧ D.ballTag (o l.1) l.2 j = D.ballTag (o l.1) l.2 i := by
    obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
    obtain ⟨⟨hl, hm, hclose⟩, rfl, rfl⟩ : P l e ∧ D.site e a = i ∧ D.site e b = j := by
      by_contra he'; exact he <| if_neg he'
    refine ⟨by simp only [O, hl, ↓reduceIte, pool, mem_filter, mem_univ, true_and]; omega,
      (D.site_inj e).ne hab.symm, D.ballTag_eq_iff.mpr <| D.close_symm <| Or.inr ?_⟩
    have := hclose b hab; omega
  have hb := Erdos104.OwnerBall.concentration (fun l : D.layer V R => D.ballTag (o l.1) l.2)
    O W K M hOM hWK hConv
  calc
    _ = (∑ l, ∑ i, ∑ j, W l i j)^2 := by
      simp only [W, pair_sum, coarseMass, P]
    _ ≤ _ := hb
    _ ≤ _ := by gcongr; exact D.agreement_budget o H hH

/-- Common site potential on one coordinate side, formed from light layers only. -/
def potential (R M : ℕ) (v : V) (i : I) : ℤ :=
  ∑ t : Fin R, (χ (D.light o M (v,t) ∧ t.val < (o v).pole (D.z i)) : ℤ)

/-- Pairwise error after fitting the difference of two actual pole depths by site potentials. -/
def residual (R M : ℕ) (v : V) (e : E) (a b : Fin 3) : ℤ :=
  ((o v).pole (D.u e a) : ℤ) - ((o v).pole (D.u e b) : ℤ) -
    (D.potential o R M v (D.site e a) - D.potential o R M v (D.site e b))

omit [Fintype E] [Fintype V] in
private lemma sum_atom_eq (M : ℕ) (v : V) (e : E) (a : Fin 3)
    (hr : (o v).pole (D.u e a) ≤ R) :
    ∑ t : Fin R, D.atom (o v) t (D.light o M (v,t)) e a =
      ((o v).pole (D.u e a) : ℤ) - D.potential o R M v (D.site e a) := by
  have ht (t : Fin R) : D.atom (o v) t (D.light o M (v,t)) e a =
      (χ (t.val < (o v).pole (D.u e a)) : ℤ) -
      (χ (D.light o M (v,t) ∧ t.val < (o v).pole (D.z (D.site e a))) : ℤ) := by
    rw [atom_eq]
    unfold χ
    push_cast
    congr 1
  simp only [ht, sum_sub_distrib, potential]
  have hs := congrArg (Nat.cast : ℕ → ℤ) (sum_threshold R ((o v).pole (D.u e a)))
  rw [Nat.cast_sum, min_eq_right hr] at hs
  rw [hs]

private def charge (M : ℕ) (l : D.layer V R) (e : E) : ℕ :=
  χ (¬D.light o M l ∧ D.Mixed (o l.1) e) + χ (D.light o M l ∧ D.Multi (o l.1) l.2 e) +
    ∑ a, (χ (D.light o M l ∧ D.Coarse (o l.1) l.2 e a) + χ (D.light o M l ∧ D.Private (o l.1) l.2 e a))

omit [Fintype E] [Fintype V] in
private lemma atomPair_le (M : ℕ) (l : D.layer V R) (e : E) (a b : Fin 3) :
    (D.atom (o l.1) l.2 (D.light o M l) e a - D.atom (o l.1) l.2 (D.light o M l) e b).natAbs ≤
      2*D.charge o M l e := by
  have hle a := D.atom_bounds (o l.1) l.2 (D.light o M l) e a
  have ht : (D.atom (o l.1) l.2 (D.light o M l) e a - D.atom (o l.1) l.2 (D.light o M l) e b).natAbs ≤ 2 := by
    obtain ⟨_,_⟩ := hle a; obtain ⟨_,_⟩ := hle b; omega
  rcases D.classify (o l.1) l.2 (D.light o M l) e with (he|hM|hm|⟨hl,i,hi⟩|⟨hl,i,hi⟩)
  · rw [he a b, sub_self]; simp
  all_goals
    refine ht.trans ?_
    unfold charge
  · rw [show χ (¬ D.light o M l ∧ D.Mixed (o l.1) e) = 1 from if_pos hM]; omega
  · rw [show χ (D.light o M l ∧ D.Multi (o l.1) l.2 e) = 1 from if_pos hm]; omega
  all_goals
    let c (k : Fin 3) := χ (D.light o M l ∧ D.Coarse (o l.1) l.2 e k) + χ (D.light o M l ∧ D.Private (o l.1) l.2 e k)
    have hs := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h₁ : 1 ≤ c i := by simp [c,χ,hl,hi]
    dsimp [c] at hs h₁
    omega

private def sideMass (R M : ℕ) : ℕ := D.macroMass (R:=R) o M + D.multiMass (R:=R) o M +
  ∑ a, (D.coarseMass (R:=R) o M a + D.privateMass (R:=R) o M a)

private lemma sum_charge (M : ℕ) : (∑ l : D.layer V R, ∑ e, D.charge o M l e) = D.sideMass o R M := by
  rw [sideMass, macroMass,multiMass]
  simp only [charge, sum_add_distrib]
  rw [add_assoc, add_assoc]
  congr 2
  all_goals first | rfl | (simp_rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin 3))),
      sum_comm (s := (univ : Finset (D.layer V R))) (t := (univ : Finset (Fin 3)))])
  all_goals simp [coarseMass, privateMass]

private lemma single_side (M : ℕ) (a b : E → Fin 3) (hR : ∀ v e k, (o v).pole (D.u e k) ≤ R) :
    (∑ e, ∑ v, (D.residual o R M v e (a e) (b e)).natAbs) ≤ 2*D.sideMass o R M := by
  calc
    _ ≤ ∑ e, ∑ v, ∑ t : Fin R, 2*D.charge o M (v,t) e := by
      apply sum_le_sum; intro e _; apply sum_le_sum; intro v _
      have HH := Int.natAbs_sum_le univ (fun t : Fin R => D.atom (o v) t (D.light o M (v,t)) e (a e) -
        D.atom (o v) t (D.light o M (v,t)) e (b e))
      have H := HH.trans (sum_le_sum fun t _ => D.atomPair_le o M (v,t) e (a e) (b e))
      rw [sum_sub_distrib,D.sum_atom_eq o M v e _ (hR ..),D.sum_atom_eq o M v e _ (hR ..)] at H
      convert H using 2; unfold residual; ring
    _ = _ := by
      rw [←D.sum_charge o M, Fintype.sum_prod_type]
      simp only [mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro v _; rw [sum_comm]

/-- Budget for the first three (nonprivate) discrepancy causes on a single coordinate side.
`B` bounds the sum of pole degrees of the sites, `H` bounds the zero degree for a difference of
two opposite site coordinates. `T` bounds the number of marks with nonidentical spoke orders at
any one place. Free threshold `M` caps the number of owners on light layers. -/
def basicBudget (n K B H T M : ℕ) := (2*B*T)/(M+1) + 18*K*M*B +
  3*(K^2*M*(2*B)*(n*(n-1)*H)).sqrt

private theorem side_budget {K B H T : ℕ} (M : ℕ) (hc : D.PairCap K)
    (hz : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B)
    (hw : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H)
    (hmix : ∀ v, ∑ e, χ (D.Mixed (o v) e) ≤ T) :
    D.sideMass o R M ≤ basicBudget (Fintype.card I) K B H T M + ∑ a, D.privateMass (R:=R) o M a := by
  have hM := (D.macro_budget (R:=R) o M hmix hz)
  rw [mul_comm, ←Nat.le_div_iff_mul_le (by omega : 0<M+1)] at hM
  have hm := D.multi_budget (R:=R) o M hc hz
  have hC (a : Fin 3) : D.coarseMass (R:=R) o M a ≤
      (K^2*M*(2*B)*(Fintype.card I*(Fintype.card I-1)*H)).sqrt :=
    Nat.le_sqrt.mpr (by simpa only [sq] using D.coarse_budget (R:=R) o M a hc hz hw)
  unfold sideMass basicBudget
  rw [sum_add_distrib]
  have hc' := sum_le_sum (s := (univ : Finset (Fin 3))) fun a _ => hC a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc'
  omega

/-- Unary potential for the actual orders of split spoke quotients: positive contributions
from light `w` poles, negative from light `z` poles. -/
def signedPotential (R M : ℕ) (v : V) (i : I) : ℤ :=
  D.flip.potential o R M v i - D.potential o R M v i

omit [Fintype E] [Fintype I] [Fintype V] in
private lemma val_split (v : V) (e : E) (a : Fin 3) : (o v).val (D.u e a) =
    ((o v).pole (D.flip.u e a) : ℤ) - ((o v).pole (D.u e a) : ℤ) := by
  simp only [Ord.pole, D.reciprocity, neg_neg, Int.toNat_sub_toNat_neg]

/-- Finite quantitative signed-gauge estimate, valid simultaneously for every choice of two
slots in each marked triple. The remaining private masses are counts of the actual mixed
alignment contacts in `Diagram.Private`, *not* counts of arbitrary coincident pairs. -/
theorem signed_estimate {K B H T : ℕ} (M : ℕ) (a b : E → Fin 3) (hc : D.PairCap K)
    (hRz : ∀ v e k, (o v).pole (D.u e k) ≤ R) (hRw : ∀ v e k, (o v).pole (D.flip.u e k) ≤ R)
    (hz : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B) (hw : ∑ v, ∑ i, (o v).pole (D.w i) ≤ B)
    (hzw : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.z i-D.z j)).toNat ≤ H)
    (hww : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H)
    (hmix : ∀ v, ∑ e, χ (D.Mixed (o v) e) ≤ T) :
    (∑ e, ∑ v, ((o v).val (D.u e (a e) / D.u e (b e)) -
      (D.signedPotential o R M v (D.site e (a e)) - D.signedPotential o R M v (D.site e (b e)))).natAbs) ≤
      4*basicBudget (Fintype.card I) K B H T M + 2*∑ k,
        (D.privateMass (R:=R) o M k + D.flip.privateMass (R:=R) o M k) := by
  have hmix' v : ∑ e, χ (D.flip.Mixed (o v) e) ≤ T := by
    simpa only [Mixed, D.reciprocity, ne_eq, neg_inj] using hmix v
  calc
    _ ≤ ∑ e, ∑ v, ((D.flip.residual o R M v e (a e) (b e)).natAbs +
                    (D.residual o R M v e (a e) (b e)).natAbs) := by
      apply sum_le_sum; intro e _; apply sum_le_sum; intro v _
      have h := Int.natAbs_sub_le (D.flip.residual o R M v e (a e) (b e)) (D.residual o R M v e (a e) (b e))
      apply le_trans _ h
      apply Eq.le; congr 1
      rw [div_eq_mul_inv, (o v).mul (D.u_ne e _) (inv_ne_zero (D.u_ne e _)), (o v).inv]
      simp only [signedPotential, residual, D.val_split o v, flip]
      ring
    _ ≤ _ := by
      simp only [sum_add_distrib]
      have f := D.flip.single_side o M a b hRw
      have g := D.single_side o M a b hRz
      have f' := D.flip.side_budget (R:=R) o M hc hw hzw hmix'
      have g' := D.side_budget (R:=R) o M hc hz hww hmix
      omega

end Diagram
end Erdos104.GaugeLayer
