import Mathlib

/-!
# Finite coloring and batching

First color a symmetric conflict relation greedily. Number the members of each color
and split its ranks into consecutive intervals of size `d`. The total number of used
labels is at most the palette size plus the *total* cardinality divided by `d`.
-/

namespace EG184.Batching

variable {α : Type*} [DecidableEq α]

/-- A finite greedy coloring; the degree estimate need not exclude the point itself. -/
theorem greedy_color (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ ⦃a b⦄, R a b → R b a) {k : ℕ} (hdeg : ∀ a ∈ s, (s.filter (R a)).card ≤ k) :
    ∃ c : α → Fin (k+1), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    have hsub := Finset.subset_insert a s
    have hcard (x : α) (hx : x ∈ insert a s) : (s.filter (R x)).card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg x hx)
    obtain ⟨c, hc⟩ := ih (fun x hx => hcard x (hsub hx))
    have hlt : ((s.filter (R a)).image c).card < (Finset.univ : Finset (Fin (k+1))).card := by
      simpa only [Finset.card_fin] using
        (Finset.card_image_le.trans (hcard a (Finset.mem_insert_self ..))).trans_lt (Nat.lt_succ_self k)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have fresh (b : α) (hb : b ∈ s) (hab : R a b) : j ≠ c b := by
      intro e; apply hj; rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hab⟩)
    refine ⟨fun x => if x = a then j else c x, ?_⟩
    intro x hx y hy hne hxy
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · have hy' := (Finset.mem_insert.mp hy).resolve_left hne.symm
      simpa [hne.symm] using fresh y hy' hxy
    rcases Finset.mem_insert.mp hy with rfl | hys
    · simpa [hne] using (fresh x hxs (hsym hxy)).symm
    · simpa only [if_neg (ne_of_mem_of_not_mem hxs ha), if_neg (ne_of_mem_of_not_mem hys ha)] using
        hc x hxs y hys hne hxy

/-- Index a set in chunks. In one quotient fiber the remainder of the rank is injective. -/
theorem chunk_index (s : Finset α) {d : ℕ} (hd : 0 < d) :
    ∃ q : α → ℕ, (∀ a ∈ s, q a ∈ Finset.range (s.card / d + 1)) ∧
      ∀ i, (s.filter fun a => q a = i).card ≤ d := by
  classical
  let e := Fintype.equivFin s
  let rank (a : α) := if h : a ∈ s then (e ⟨a, h⟩).val else 0
  have bound {a : α} (ha : a ∈ s) : rank a < s.card := by
    simpa only [rank, dif_pos ha, Fintype.card_coe] using (e ⟨a,ha⟩).isLt
  have inj {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : rank a = rank b) : a = b := by
    simp only [rank, dif_pos ha, dif_pos hb] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  refine ⟨fun a => rank a / d, fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (bound ha).le)), ?_⟩
  intro i
  refine le_trans ?_ (Finset.card_range d).le
  apply Finset.card_le_card_of_injOn (fun a => rank a % d)
  · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  · intro a ha b hb he
    obtain ⟨ha, ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hb
    apply inj ha hb
    calc rank a = d * (rank a / d) + rank a % d := (Nat.div_add_mod ..).symm
         _ = d * (rank b / d) + rank b % d := congrArg₂ (· + ·) (congrArg (d * ·) (ea.trans eb.symm)) he
         _ = rank b := Nat.div_add_mod ..

/-- The fibers of `c` partition `s` into small independent batches with additive
(rather than multiplicative) overhead for chunking. Only nonempty fibers are counted. -/
theorem bounded_batches (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ ⦃a b⦄, R a b → R b a) {k d : ℕ} (hdeg : ∀ a ∈ s, (s.filter (R a)).card ≤ k)
    (hd : 0 < d) : ∃ c : α → Fin (k+1) × ℕ,
      (s.image c).card ≤ k+1+s.card/d ∧ (∀ z, (s.filter fun a => c a = z).card ≤ d) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a = c b → ¬ R a b := by
  classical
  obtain ⟨col, proper⟩ := greedy_color s R hsym hdeg
  let A (i : Fin (k+1)) := s.filter (fun a => col a = i)
  choose q hq hcap using fun i => chunk_index (A i) hd
  let code (a : α) := (col a, q (col a) a)
  let labels (i : Fin (k+1)) := (Finset.range ((A i).card / d + 1)).image (Prod.mk i)
  have sub : s.image code ⊆ Finset.univ.biUnion labels := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr ⟨col a, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (hq _ _ (Finset.mem_filter.mpr ⟨ha,rfl⟩))⟩
  have htotal : (∑ i, (A i).card) = s.card :=
    (Finset.card_eq_sum_card_fiberwise (f := col) (fun _ _ => Finset.mem_univ _)).symm
  have hdiv : (∑ i, (A i).card / d) ≤ s.card / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Finset.sum_mul, ← htotal]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self ..
  refine ⟨code, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (labels i).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
      _ ≤ ∑ i, ((A i).card / d + 1) := Finset.sum_le_sum fun i _ =>
        Finset.card_image_le.trans (Finset.card_range _).le
      _ ≤ _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]; omega
  · rintro ⟨i,j⟩
    refine (Finset.card_le_card ?_).trans (hcap i j)
    intro a ha
    obtain ⟨has, eq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hi, hj⟩ := Prod.mk.inj eq
    subst i
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨has,rfl⟩,hj⟩
  · intro a ha b hb hne eq hR
    exact proper a ha b hb hne hR (congrArg Prod.fst eq)

end EG184.Batching
