import Submission.Edges
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
## Robust breadth first search

Following the dense packing argument of Conlon, Fox and Sudakov, we first
consider pieces in which each cut has density at least `1/p`. Starting with
the neighbours of a vertex, repeatedly include all vertices which have at
least `s` neighbours in the current set. For suitable parameters, each round
adds at least `s` vertices or finishes.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {G : ES V} {A U : Finset V} {p s h k : ℕ}

/-- Every cut has at least a `1/p` fraction of the possible edges. -/
def Dense (G : ES V) (U : Finset V) (p : ℕ) : Prop :=
  ∀ A ⊆ U, A.card * (U \ A).card ≤ p * (G ∩ rect A (U \ A)).card

lemma Dense.min_bound (d : Dense G U p) {x : V} (hx : x ∈ U) : U.card ≤ p * EG.deg G x + 1 := by
  have t := singleton_subset_iff.mpr hx
  have a := d _ t
  rw [card_singleton,Nat.one_mul] at a
  have u := card_sdiff_add_card_eq_card t
  rw [card_singleton] at u
  have sub : G ∩ rect {x} (U \ {x}) ⊆ star G x := by
    apply es_sub
    intro y z hy
    simp only [mem_inter,mem_rect,mem_singleton,mem_star,Sym2.mem_iff] at hy ⊢
    tauto
  rw [← u,← card_star]
  exact Nat.add_le_add_right (a.trans (Nat.mul_le_mul_left _ (card_le_card sub))) _

lemma cut_bound (G : ES V) (A B : Finset V) :
    (G ∩ rect A B).card ≤ ∑ y ∈ B, (nb G y ∩ A).card := by
  let L (y : V) := (nb G y ∩ A).image (fun z => s(y,z))
  have sub : G ∩ rect A B ⊆ B.biUnion L := by
    apply es_sub
    intro y z e
    obtain ⟨h,m⟩ := mem_inter.mp e
    rcases mem_rect.mp m with ⟨hy,hz⟩|⟨hz,hy⟩
    · exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr
        ⟨y,mem_inter.mpr ⟨mem_nb.mpr (flip h),hy⟩,Sym2.eq_swap⟩⟩
    · exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr
        ⟨z,mem_inter.mpr ⟨mem_nb.mpr h,hz⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

def spread (G : ES V) (U : Finset V) (s : ℕ) (A : Finset V) :=
  A ∪ U.filter (fun z => s ≤ (nb G z ∩ A).card)

lemma spread_sub (G : ES V) (s : ℕ) (ha : A ⊆ U) : spread G U s A ⊆ U :=
  union_subset ha (filter_subset ..)

lemma Dense.grow (d : Dense G U p) (g : On G U) (hd : ∀ x ∈ U, 2*h ≤ deg G x)
    (hs : s ≤ h) (hp : p * (2 * U.card * s) < h*h)
    (ha : A ⊆ U) (sz : h ≤ A.card) :
    spread G U s A = U ∨ A.card + s ≤ (spread G U s A).card := by
  let B := U \ A
  let T := spread G U s A
  have tU : T ⊆ U := spread_sub G s ha
  have at' : A ⊆ T := subset_union_left
  by_cases sm : B.card < h
  · left
    apply Subset.antisymm tU
    intro x hx
    refine mem_union_right _ (mem_filter.mpr ⟨hx,?_⟩)
    have sub : nb G x \ A ⊆ B := sdiff_subset_sdiff (g.nb_sub x) Subset.rfl
    have hco := card_le_card sub
    have hc := card_sdiff_add_card_inter (nb G x) A
    have hdeg := hd x hx
    unfold deg at hdeg
    omega
  right
  change A.card + s ≤ T.card
  by_contra! small
  have hc : (B.filter (· ∈ T)).card ≤ s := by
    have sub : B.filter (· ∈ T) ⊆ T \ A := fun x hx =>
      mem_sdiff.mpr ⟨(mem_filter.mp hx).2,(mem_sdiff.mp (mem_filter.mp hx).1).2⟩
    apply (card_le_card sub).trans
    have := card_sdiff_add_card_eq_card at'
    omega
  have c : (G ∩ rect A B).card ≤ 2 * U.card * s := by
    calc
      _ ≤ _ := cut_bound G A B
      _ ≤ ∑ y ∈ B, (s + if y ∈ T then U.card else 0) := by
        refine sum_le_sum fun y hy => ?_
        split
        · exact (card_le_card (inter_subset_right : nb G y ∩ A ⊆ A)).trans
            ((card_le_card ha).trans (Nat.le_add_left ..))
        · rename_i hno
          rw [Nat.add_zero]
          exact le_of_not_ge fun hy' => hno (mem_union_right _
            (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hy'⟩))
      _ = B.card * s + (B.filter (· ∈ T)).card * U.card := by
        rw [sum_add_distrib,← sum_filter,sum_const_nat (m := s) fun _ _ => rfl,
          sum_const_nat (m := U.card) fun _ _ => rfl]
      _ ≤ U.card * s + s * U.card := Nat.add_le_add
        (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)) (Nat.mul_le_mul_right _ hc)
      _ = _ := by rw [Nat.mul_comm s,Nat.two_mul,Nat.add_mul]
  exact not_lt_of_ge ((Nat.mul_le_mul sz (le_of_not_gt sm)).trans
    ((d A ha).trans (Nat.mul_le_mul_left _ c))) hp

def wave (G : ES V) (U : Finset V) (s : ℕ) (x : V) : ℕ → Finset V
  | 0 => nb G x
  | i+1 => spread G U s (wave G U s x i)

lemma wave_sub (g : On G U) (s : ℕ) (x : V) (i : ℕ) : wave G U s x i ⊆ U := by
  induction i with
  | zero => exact g.nb_sub x
  | succ i ih => exact spread_sub G s ih

lemma wave_succ (G : ES V) (U : Finset V) (s : ℕ) (x : V) (i : ℕ) :
    wave G U s x i ⊆ wave G U s x (i+1) := by
  rw [wave]; exact subset_union_left

lemma Dense.full (d : Dense G U p) (g : On G U) (hd : ∀ x ∈ U, 2*h ≤ deg G x)
    (hs : s ≤ h) (hp : p * (2 * U.card * s) < h*h) (hk : U.card < k*s)
    (x : V) (hx : x ∈ U) : wave G U s x k = U := by
  have hg : ∀ i : ℕ, wave G U s x i = U ∨ h + i*s ≤ (wave G U s x i).card := by
    intro i
    induction i with
    | zero =>
      right
      have t := hd x hx
      simp only [wave,Nat.zero_mul,Nat.add_zero]
      unfold deg at t
      omega
    | succ i ih =>
      rcases ih with hi|hi
      · exact .inl (Subset.antisymm (wave_sub g _ _ _) (hi.symm.subset.trans (wave_succ G U s x i)))
      rcases d.grow g hd hs hp (wave_sub g s x i) (by omega) with e|e
      · exact .inl e
      · right
        rw [wave, Nat.succ_mul]
        omega
  rcases hg k with e|e
  · exact e
  · have := card_le_card (wave_sub g s x k)
    omega
end EG
