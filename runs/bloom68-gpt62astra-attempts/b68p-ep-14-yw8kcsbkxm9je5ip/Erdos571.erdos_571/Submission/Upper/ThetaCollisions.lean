import Submission.Upper.ThetaWalk
import Submission.Upper.ThetaMoments

/-! # Counting closed walks with a repeated vertex

For prescribed repeated positions `a < b`, pin their common value and cut in
three. Summing over the start vertex joins the outer pieces in the opposite
order; the two resulting local moments are estimated by `loop_product`.
-/

namespace Erdos571.Theta
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma card_route (n : ℕ) (x y : V) : Fintype.card (Route G n x y) = walks G n x y := by
  calc
    _ = Fintype.card {p : G.Walk x y | p.length = n} := Fintype.card_congr (Equiv.refl _)
    _ = _ := by simpa only [Nat.cast_id] using (G.adjMatrix_pow_apply_eq_card_walk (α := ℕ) n x y).symm

open Classical in
noncomputable def repeats (n : ℕ) (x : V) := (univ : Finset (Route G n x x)).filter fun p ↦ ¬p.Clean

open Classical in
private noncomputable def pins (n a b : ℕ) (x v : V) := (univ : Finset (Route G n x x)).filter
  fun p ↦ a < b ∧ p.get a = v ∧ p.get b = v

private lemma pins_bound {n a b : ℕ} (hab : a ≤ b) (hn : b ≤ n) (x v : V) :
    (pins G n a b x v).card ≤ walks G a x v * (walks G (b-a) v v * walks G (n-b) v x) := by
  classical
  let A := pins G n a b x v
  have hs (p : A) : p.val.get a = v := (mem_filter.mp p.property).2.2.1
  have he (p : A) : p.val.get b = v := (mem_filter.mp p.property).2.2.2
  let f (p : A) : Route G a x v × Route G (b-a) v v × Route G (n-b) v x :=
    (p.val.cut 0 a (by omega) p.val.get_zero (by simpa using hs p),
     p.val.cut a (b-a) (by omega) (hs p) (by simpa [Nat.add_sub_of_le hab] using he p),
     p.val.cut b (n-b) (by omega) (he p) (by simp [Nat.add_sub_of_le hn]))
  have inj : Function.Injective f := by
    intro p q e; apply Subtype.ext; apply Route.ext_pos; intro j hj
    by_cases ha : j ≤ a
    · simpa only [f,Route.cut_get _ ha,zero_add] using congrArg (fun s ↦ s.1.get j) e
    by_cases hb : j ≤ b
    · have hj' : j-a ≤ b-a := by omega
      simpa only [f,Route.cut_get _ hj',Nat.add_sub_of_le (by omega : a ≤ j)] using congrArg (fun s ↦ s.2.1.get (j-a)) e
    · have hj' : j-b ≤ n-b := by omega
      simpa only [f,Route.cut_get _ hj',Nat.add_sub_of_le (by omega : b ≤ j)] using congrArg (fun s ↦ s.2.2.get (j-b)) e
  simpa only [A,Fintype.card_coe,Fintype.card_prod,card_route] using Fintype.card_le_of_injective f inj

private lemma repeats_cover (n : ℕ) (x : V) : (repeats G n x).card ≤
    ∑ ij : Fin n × Fin n, ∑ v, (pins G n ij.1 ij.2 x v).card := by
  classical
  rw [← Fintype.sum_prod_type (fun z : (Fin n × Fin n) × V ↦ (pins G n z.1.1 z.1.2 x z.2).card)]
  apply card_le_sum_cover
  intro p hp
  have hh := (mem_filter.mp hp).2
  change ¬ Function.Injective (fun i : Fin n ↦ p.get i) at hh
  simp only [Function.Injective,not_forall,exists_prop] at hh
  obtain ⟨i,j,e,hij⟩ := hh
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact ⟨((i,j),p.get j),mem_filter.mpr ⟨mem_univ _,hl,e,rfl⟩⟩
  · exact ⟨((j,i),p.get i),mem_filter.mpr ⟨mem_univ _,hl,e.symm,rfl⟩⟩

/-- At most `(2k)^2 Δ tr(A^(2k-2))` closed walks have a repeated position
before the final return. -/
theorem repeats_bound {k D : ℕ} (hpos : ∀ x, 1 ≤ G.degree x) (hD : ∀ x, G.degree x ≤ D) :
    ∑ x, (repeats G (2*k) x).card ≤ (2*k)^2 * (D * total G (k-1)) := by
  classical
  let n := 2*k
  have per (ij : Fin n × Fin n) : ∑ x, ∑ v, (pins G n ij.1 ij.2 x v).card ≤ D * total G (k-1) := by
    let a := ij.1.val; let b := ij.2.val
    by_cases hab : a < b
    · have hb : b < n := ij.2.isLt
      calc
        _ ≤ ∑ x, ∑ v, walks G a x v * (walks G (b-a) v v * walks G (n-b) v x) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun v _ ↦ pins_bound G hab.le hb.le x v
        _ = ∑ v, walks G (b-a) v v * walks G ((n-b)+a) v v := by
          rw [sum_comm]; refine sum_congr rfl fun v _ ↦ ?_
          rw [walks_add,mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
        _ ≤ ∑ v, D * moment G (k-1) v := sum_le_sum fun v _ ↦
          (loop_product G hpos v (by omega) (by omega) (by dsimp [n] at *; omega)).trans (Nat.mul_le_mul_right _ (hD v))
        _ = _ := (mul_sum ..).symm
    · simp [pins,show ¬ij.1.val < ij.2.val from hab]
  calc
    _ ≤ ∑ x, ∑ ij : Fin n × Fin n, ∑ v, (pins G n ij.1 ij.2 x v).card := sum_le_sum fun x _ ↦ repeats_cover G n x
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun ij _ ↦ per ij
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,n,pow_two]

open Classical in
noncomputable def badPairs (k : ℕ) (x y : V) := (univ : Finset (Route G k x y × Route G k x y)).filter
  fun p ↦ ¬(p.1.round p.2).Clean

/-- Summing bad pairs over their midpoints incurs *no* multiplicity loss. -/
lemma badPairs_bound (k : ℕ) (x : V) : ∑ y, (badPairs G k x y).card ≤ (repeats G (2*k) x).card := by
  classical
  let f (z : Σ y, ↥(badPairs G k x y)) : ↥(repeats G (2*k) x) :=
    ⟨z.2.val.1.round z.2.val.2,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z.2.property).2⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨y,⟨p,hp⟩⟩ ⟨y',⟨p',hp'⟩⟩ h
    have he : (⟨y,p⟩ : Σ y, Route G k x y × Route G k x y) = ⟨y',p'⟩ :=
      Route.round_injective G k x (congrArg Subtype.val h)
    cases he; rfl
  simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end Erdos571.Theta
