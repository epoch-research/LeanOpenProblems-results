import Submission.Potential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators

/-!
## A sparse class

In graphs omitting a fixed complete bipartite graph, the local assertion from
`Potential` is vacuous for sufficiently many vertices. Indeed, counting stars
with `r` leaves gives the requisite power saving. Importantly the resulting
cost bound applies also to *any subgraph* of such a graph.
-/

namespace EG
open Finset
universe u
variable {V : Type u} [DecidableEq V] {G F : ES V} {U X : Finset V} {r : ℕ}

def Free (r : ℕ) (G : ES V) : Prop :=
  ∀ ⦃A B : Finset V⦄, A.card = r → B.card = r → ¬ rect A B ⊆ G

lemma Free.sub (h : Free r G) (s : F ⊆ G) : Free r F :=
  fun _ _ a b t => h a b (t.trans s)

lemma Free.stars (h : Free r G) (g : On G U) (X : Finset V) :
    ∑ x ∈ X, (deg G x).choose r ≤ U.card ^ r * r := by
  let I := U.powersetCard r
  let M := fun A : Finset V => X.filter (fun x => A ⊆ nb G x)
  have hm : ∀ A ∈ I, (M A).card ≤ r := by
    intro A ha
    by_contra! lt
    obtain ⟨B,hb,hbr⟩ := exists_subset_card_eq lt.le
    apply h (mem_powersetCard.mp ha).2 hbr
    apply es_sub
    intro x y he
    rcases mem_rect.mp he with h' | h'
    · exact flip (mem_nb.mp ((mem_filter.mp (hb h'.2)).2 h'.1))
    · exact mem_nb.mp ((mem_filter.mp (hb h'.2)).2 h'.1)
  have e (x : V) : (deg G x).choose r = ∑ A ∈ I, if A ⊆ nb G x then 1 else 0 := by
    have eq : I.filter (fun A => A ⊆ nb G x) = (nb G x).powersetCard r := by
      ext A
      simp only [I, mem_filter,mem_powersetCard]
      exact ⟨fun ⟨⟨_,a⟩,s⟩ => ⟨s,a⟩, fun ⟨s,a⟩ => ⟨⟨s.trans (g.nb_sub _),a⟩,s⟩⟩
    rw [← card_filter, eq, card_powersetCard]; rfl
  calc
    _ = ∑ A ∈ I, (M A).card := by simp_rw [e, M, card_filter]; rw [sum_comm]
    _ ≤ ∑ _A ∈ I, r := sum_le_sum hm
    _ = U.card.choose r * r := by rw [sum_const_nat (m := r) fun _ _ => rfl, card_powersetCard]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)

namespace Sparse

lemma pow_choose {d : ℕ} (hr : 2*r ≤ d) : d ^ r ≤ (2*r)^r * d.choose r := by
  calc
    _ ≤ (2 * (d+1-r)) ^ r := Nat.pow_le_pow_left (by omega) _
    _ = 2^r * (d+1-r)^r := Nat.mul_pow ..
    _ ≤ 2^r * d.descFactorial r := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
    _ = 2^r * r.factorial * d.choose r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc]
    _ ≤ _ := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _))

/-- In the local assertion for `b = 2r-1`, a minimum degree `d` on the
cover would imply both `n^(2r-1) ≤ d^(2r)` and `n*d^r ≤ C*n^r`. -/
lemma bounded (n d C : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hd : n^(2*r-1) ≤ d^(2*r)) (h : n*d^r ≤ C*n^r) : n ≤ C^2 := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 2*r) hn)
  calc
    _ = n ^ 2 * n ^ (2*r-1) := by
      rw [← Nat.pow_add, ← Nat.pow_succ', show 2 + (2*r-1) = 2*r + 1 by omega]
    _ ≤ n ^ 2 * d ^ (2*r) := Nat.mul_le_mul_left _ hd
    _ = (n * d^r)^2 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r]
    _ ≤ (C*n^r)^2 := Nat.pow_le_pow_left h _
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r]

lemma local_free (hr : 0 < r) (h : Free r G) :
    Local (2*r-1) ((2*r)^(2*r) + (6 * (2*r)^r * r)^2) G := by
  intro F hf W X g _ wx _ hd
  apply (cost_le_card _).trans
  apply g.card.trans
  apply Nat.mul_le_mul_right
  by_cases wn : W.card = 0
  · omega
  obtain ⟨x,hx,hmin⟩ := exists_min_image X (deg F) (card_pos.mp (by omega))
  have hd' := hd x hx
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*r)] at hd'
  by_cases hsmall : deg F x < 2*r
  · have hw := (Nat.le_self_pow (by omega : 2*r-1 ≠ 0) W.card).trans hd'
    exact (hw.trans (Nat.pow_le_pow_left hsmall.le _)).trans (Nat.le_add_right ..)
  · apply (Nat.le_add_left _ _).trans' -- it suffices to bound by the second term
    apply bounded _ _ _ (by omega) hr hd'
    have hstars : X.card * (deg F x).choose r ≤ W.card^r * r := by
      calc
        _ = ∑ _i ∈ X, (deg F x).choose r := (sum_const_nat fun _ _ => rfl).symm
        _ ≤ ∑ i ∈ X, (deg F i).choose r := sum_le_sum fun i hi => Nat.choose_le_choose _ (hmin i hi)
        _ ≤ _ := (h.sub hf).stars g X
    calc
      _ ≤ 6 * X.card * ((2*r)^r * (deg F x).choose r) :=
        Nat.mul_le_mul wx (pow_choose (by omega))
      _ = 6 * (2*r)^r * (X.card * (deg F x).choose r) := by ac_rfl
      _ ≤ 6 * (2*r)^r * (W.card^r * r) := Nat.mul_le_mul_left _ hstars
      _ = _ := by ac_rfl
end Sparse

theorem free_bound (r : ℕ) (hr : 0 < r) :
    ∃ K : ℕ, ∀ {V : Type u} [DecidableEq V] {G : ES V} {U : Finset V},
      Free r G → On G U → cost G ≤ K * U.card := by
  obtain ⟨K,hK⟩ := local_to_global.{u} (2*r-1) ((2*r)^(2*r)+(6*(2*r)^r*r)^2) (by omega)
  exact ⟨K, fun h g => hK (Sparse.local_free hr h) g⟩

end EG
