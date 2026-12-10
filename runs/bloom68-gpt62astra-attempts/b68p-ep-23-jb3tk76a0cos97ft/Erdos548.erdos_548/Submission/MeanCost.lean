import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Factorial-weighted prefix counts. All arithmetic in this file is integral. -/
namespace CyclicMean
open Finset
variable {α : Type*} [DecidableEq α]

/-- `|U|!` times the expected sum of `f` on all prefixes of a uniform ordering of `U`. -/
def mass (U : Finset α) (f : Finset α → ℕ) : ℕ :=
  ∑ t ∈ U.powerset, t.card.factorial * (U.card - t.card).factorial * f t

omit [DecidableEq α] in
theorem mass_le {U : Finset α} {f g : Finset α → ℕ} (h : ∀ t ⊆ U, f t ≤ g t) :
    mass U f ≤ mass U g :=
  sum_le_sum fun t ht => Nat.mul_le_mul_left _ (h t (mem_powerset.mp ht))

omit [DecidableEq α] in
theorem mass_add (U : Finset α) (f g : Finset α → ℕ) :
    mass U (fun t => f t + g t) = mass U f + mass U g := by simp [mass, mul_add, sum_add_distrib]

theorem mass_compl (U : Finset α) (f : Finset α → ℕ) :
    mass U (fun t => f (U \ t)) = mass U f := by
  apply sum_bij' (fun t _ => U \ t) (fun t _ => U \ t)
  · simp
  · simp
  · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · intro t ht
    replace ht := mem_powerset.mp ht
    have h := card_le_card ht
    rw [card_sdiff_of_subset ht, show U.card - (U.card - t.card) = t.card by omega, mul_comm t.card.factorial]

/-- Split on the last element of the order. The full prefix is counted separately. -/
theorem mass_last (U : Finset α) (f : Finset α → ℕ) :
    mass U f = U.card.factorial * f U + ∑ x ∈ U, mass (U.erase x) f := by
  unfold mass
  rw [← add_sum_erase U.powerset _ (a := U) (mem_powerset.mpr (Subset.rfl))]
  simp only [Nat.sub_self, Nat.factorial_zero, mul_one]
  congr 1
  rw [sum_comm' (t' := U.powerset.erase U) (s' := fun t => U \ t) (by
    intro x t
    simp only [mem_powerset, subset_erase, mem_sdiff, mem_erase]
    grind)]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hne,hsub⟩ := mem_erase.mp ht
  replace hsub := mem_powerset.mp hsub
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  have hsum : (∑ x ∈ U \ t, t.card.factorial * ((U.erase x).card-t.card).factorial * f t) =
      ∑ _x ∈ U \ t, t.card.factorial * (U.card-1-t.card).factorial * f t := by
    apply sum_congr rfl
    intro x hx
    rw [card_erase_of_mem (mem_sdiff.mp hx).1]
  rw [hsum, sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub,
    show U.card - t.card = (U.card-1-t.card)+1 by omega, Nat.factorial_succ]
  norm_cast
  ring

noncomputable def fail (P : Prop) : ℕ := by classical exact if P then 0 else 1

/-- Complement trick at a failing top set, deletion at a successful top set.
`J` may be *any* success property implied by disjoint simultaneous witnesses. -/
theorem join_mass (U : Finset α) (F H J : Finset α → Prop)
    (glue : ∀ a b, Disjoint a b → F a → H b → J (a ∪ b)) :
    mass U (fun t => fail (J t)) ≤ mass U (fun t => fail (F t)) + mass U (fun t => fail (H t)) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : J U
    · rw [mass_last U (fun t => fail (J t)), mass_last U (fun t => fail (F t)),
        mass_last U (fun t => fail (H t))]
      have hsum := sum_le_sum (fun x (hx : x ∈ U) => ih (U.erase x) (erase_ssubset hx))
      rw [sum_add_distrib] at hsum
      simp only [fail, if_pos h, mul_zero, zero_add] at *
      omega
    · rw [← mass_compl U (fun t => fail (H t)), ← mass_add]
      apply mass_le
      intro t ht
      have hmiss : ¬ (F t ∧ H (U \ t)) := fun hh => h (union_sdiff_of_subset ht ▸ glue t _ sdiff_disjoint.symm hh.1 hh.2)
      simp only [fail]; split_ifs <;> first | decide | exact (hmiss ⟨by assumption, by assumption⟩).elim

omit [DecidableEq α] in
theorem mass_congr {U : Finset α} {f g : Finset α → ℕ} (h : ∀ t ⊆ U, f t = g t) :
    mass U f = mass U g := le_antisymm (mass_le fun t ht => (h t ht).le) (mass_le fun t ht => (h t ht).ge)

/-- Split instead on the *first* element. -/
theorem mass_first (U : Finset α) (f : Finset α → ℕ) :
    mass U f = U.card.factorial * f ∅ + ∑ x ∈ U, mass (U.erase x) (fun t => f (insert x t)) := by
  rw [← mass_compl U, mass_last]
  simp only [sdiff_self]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [← mass_compl (U.erase x) (fun t => f (U \ t))]
  apply mass_congr
  intro t ht
  congr 1
  ext z
  simp only [mem_sdiff, mem_erase, mem_insert]
  have ht' := subset_erase.mp ht
  grind

/-- The total weight of one uniform insertion slot experiment. -/
theorem mass_one (U : Finset α) : mass U (fun _ => 1) = (U.card + 1).factorial := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rw [mass_last, mul_one]
    have h' : ∀ x ∈ U, mass (U.erase x) (fun _ => 1) = U.card.factorial := by
      intro x hx
      have hpos := Finset.card_pos.mpr ⟨x,hx⟩
      rw [ih _ (erase_ssubset hx), card_erase_of_mem hx, show U.card-1+1=U.card by omega]
    rw [sum_congr rfl h', sum_const, nsmul_eq_mul, Nat.factorial_succ]
    norm_cast
    ring

/-- Charging an arrival only when it changes success costs at most one unit across
all choices of arriving site, even when only the neighbors `Y` are counted. -/
theorem boundary (U Y : Finset α) (hY : Y ⊆ U) (f : Finset α → ℕ) (q : α → Finset α → ℕ)
    (h0 : f ∅ ≤ 1)
    (hdown : ∀ x ∈ U, ∀ t ⊆ U.erase x, f (insert x t) ≤ f t)
    (hpivot : ∀ x ∈ Y, ∀ t ⊆ U.erase x, f (insert x t) ≤ q x t) :
    ∑ x ∈ Y, mass (U.erase x) f ≤ U.card.factorial + ∑ x ∈ Y, mass (U.erase x) (q x) := by
  have hl := (mass_last U f).symm.trans (mass_first U f)
  rw [← sum_sdiff hY, ← sum_sdiff hY] at hl
  have hns := Finset.sum_le_sum (s := U \ Y) (fun x (hx : x ∈ U \ Y) => mass_le (hdown x (mem_sdiff.mp hx).1))
  have hys := Finset.sum_le_sum (s := Y) (fun x (hx : x ∈ Y) => mass_le (hpivot x hx))
  have hconst : U.card.factorial * f ∅ ≤ U.card.factorial := by simpa using Nat.mul_le_mul_left U.card.factorial h0
  omega

/-- A rooted tree expression: a point, adjoining a new unary root, and identifying two roots. -/
inductive Limb
| point | stem (a : Limb) | join (a b : Limb)
deriving Repr

namespace Limb

def edges : Limb → ℕ
| .point => 0 | .stem a => a.edges + 1 | .join a b => a.edges + b.edges

/-- `S` contains the sites available for the nonroot roles. Budget applications have `x ∉ S`. -/
def Fits (G : SimpleGraph α) : Limb → α → Finset α → Prop
| .point, _, _ => True
| .stem a, x, S => ∃ z ∈ S, G.Adj x z ∧ a.Fits G z (S.erase z)
| .join a b, x, S => ∃ t u, Disjoint t u ∧ t ∪ u ⊆ S ∧ a.Fits G x t ∧ b.Fits G x u

theorem fits_mono {G : SimpleGraph α} (L : Limb) {x : α} {s t : Finset α} (hst : s ⊆ t) :
    L.Fits G x s → L.Fits G x t := by
  induction L generalizing x s t with
  | point => exact id
  | stem a ih =>
    rintro ⟨z,hz,hadj,hold⟩
    exact ⟨z,hst hz,hadj,ih (Finset.erase_subset_erase z hst) hold⟩
  | join a b _ _ =>
    rintro ⟨u,v,hd,hu,ha,hb⟩
    exact ⟨u,v,hd,hu.trans hst,ha,hb⟩

noncomputable def fan (G : SimpleGraph α) (U : Finset α) (x : α) : Finset α :=
  by classical exact U.filter (G.Adj x ·)

omit [DecidableEq α] in
@[simp] theorem mem_fan {G : SimpleGraph α} {U : Finset α} {x y : α} :
    y ∈ fan G U x ↔ y ∈ U ∧ G.Adj x y := by classical simp [fan]

/-- The integer dart cost has denominator `(|U|-1)!` for `x,y ∈ U`, `x ≠ y`. -/
noncomputable def dart (G : SimpleGraph α) (L : Limb) (U : Finset α) (x y : α) : ℕ :=
  mass ((U.erase x).erase y) (fun s => fail (L.Fits G x s))
noncomputable def total (G : SimpleGraph α) (L : Limb) (U : Finset α) : ℕ :=
  ∑ x ∈ U, ∑ y ∈ fan G U x, dart G L U x y

theorem dart_join (G : SimpleGraph α) (a b : Limb) (U : Finset α) (x y : α) :
    dart G (.join a b) U x y ≤ dart G a U x y + dart G b U x y :=
  join_mass _ _ _ _ fun s t hd ha hb => ⟨s,t,hd,Subset.rfl,ha,hb⟩

private theorem fail_anti {P Q : Prop} (h : P → Q) : fail Q ≤ fail P := by
  classical simp only [fail]; split_ifs <;> first | decide | exact (‹¬Q› (h ‹P›)).elim

/-- The old limb in the second sum is rooted at the *other* endpoint. -/
theorem stem_tail (G : SimpleGraph α) (a : Limb) (U : Finset α) (x : α) :
    ∑ y ∈ fan G U x, dart G (.stem a) U x y ≤
    (U.erase x).card.factorial + ∑ y ∈ fan G U x, dart G a U y x := by
  have hf : fan G U x ⊆ U.erase x := by
    intro y hy
    have h := mem_fan.mp hy
    exact mem_erase.mpr ⟨h.2.ne.symm,h.1⟩
  have hp := boundary (U.erase x) (fan G U x) hf (fun t => fail ((stem a).Fits G x t))
    (fun y t => fail (a.Fits G y t)) (by classical simp [fail]; split_ifs <;> decide)
    (fun y _ t _ => fail_anti ((stem a).fits_mono (subset_insert y t))) (by
      intro y hy t ht
      apply fail_anti
      intro hold
      refine ⟨y,mem_insert_self _ _,(mem_fan.mp hy).2,?_⟩
      rwa [erase_insert (subset_erase.mp ht).2])
  apply hp.trans_eq
  congr 1
  apply sum_congr rfl
  intro y _
  unfold dart
  rw [erase_right_comm]

theorem sharp (G : SimpleGraph α) (L : Limb) (U : Finset α) :
    total G L U ≤ L.edges * (U.card * (U.card-1).factorial) := by
  induction L with
  | point => simp [total, dart, mass, fail, Fits, edges]
  | join a b ia ib =>
    have h := sum_le_sum (s := U) (fun x _ => sum_le_sum (s := fan G U x) (fun y _ => dart_join G a b U x y))
    simp only [sum_add_distrib] at h
    simpa only [edges,add_mul,total] using h.trans (Nat.add_le_add ia ib)
  | stem a ia =>
    have h := sum_le_sum (s := U) (fun x _ => stem_tail G a U x)
    rw [sum_add_distrib] at h
    have hc : (∑ x ∈ U, (U.erase x).card.factorial) = U.card * (U.card-1).factorial := by
      exact (sum_congr rfl (fun x hx => congrArg Nat.factorial (card_erase_of_mem hx))).trans (by simp)
    have hrev : (∑ x ∈ U, ∑ y ∈ fan G U x, dart G a U y x) = total G a U := by
      unfold total
      rw [sum_comm' (t' := U) (s' := fan G U) (by intro x y; simp [and_left_comm, and_comm, G.adj_comm])]
    rw [hc,hrev] at h
    simpa only [edges,add_mul,one_mul,add_comm,total] using h.trans (Nat.add_le_add_left ia _)

/-- At strict density some dart's tail supports the limb even after excluding its head. -/
theorem exists_fit [Fintype α] (G : SimpleGraph α) (L : Limb)
    (hd : L.edges * Fintype.card α < 2 * G.edgeSet.ncard) :
    ∃ x y, G.Adj x y ∧ L.Fits G x (((univ : Finset α).erase x).erase y) := by
  classical
  by_contra! no
  let d := (Fintype.card α - 1).factorial
  have val (x y : α) (hxy : G.Adj x y) : dart G L univ x y = d := by
    let U := ((univ : Finset α).erase x).erase y
    have hsub : ∀ s ⊆ U, fail (L.Fits G x s) = 1 := by
      intro s hs
      exact if_neg fun hg => no x y hxy (L.fits_mono hs hg)
    have hy : y ∈ (univ : Finset α).erase x := mem_erase.mpr ⟨hxy.ne.symm,mem_univ _⟩
    have hpos := Finset.card_pos.mpr ⟨y,hy⟩
    show mass U _ = d
    rw [mass_congr hsub, mass_one]
    dsimp only [U]
    rw [card_erase_of_mem hy,
      show ((univ : Finset α).erase x).card-1+1=((univ : Finset α).erase x).card by omega,
      card_erase_of_mem (mem_univ x), card_univ]
  have ht : total G L univ = (2 * G.edgeSet.ncard) * d := by
    unfold total
    calc
      _ = ∑ x : α, G.degree x * d := by
        apply sum_congr rfl; intro x _
        rw [sum_const_nat (m := d) (fun y hy => val x y (mem_fan.mp hy).2)]
        congr 1
        rw [show fan G univ x = G.neighborFinset x by ext y; simp]
        exact G.card_neighborFinset_eq_degree x
      _ = _ := by rw [← sum_mul, G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']; rfl
  have h := L.sharp G (univ : Finset α)
  rw [ht, card_univ, ← mul_assoc] at h
  exact (Nat.mul_lt_mul_of_pos_right hd (Nat.factorial_pos _)).not_ge h

#print axioms exists_fit
#print axioms sharp

end Limb

end CyclicMean
