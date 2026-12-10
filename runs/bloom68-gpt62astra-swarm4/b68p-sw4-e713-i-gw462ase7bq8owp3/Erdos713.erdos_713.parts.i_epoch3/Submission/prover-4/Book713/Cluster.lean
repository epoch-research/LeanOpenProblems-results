import Submission.Book713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Clustering from degree variance and wedge disagreement

`Book713.exists_hasCore_of_variance_disagree` extracts a five-fold blow-up from
the two error bounds. `Cluster.hasCore_of_energy` gives the explicit dart loss
`370 τ n d + 10 K n` when both errors are at most `τ³ n d²`.

The proof separates modal consistency (`Certified.eq_of_mem`), reference
charging (`closedRows_loss`), energy concentration (`partition_of_energy`),
complete rectangles (`full_blocks`), physical books (`squarefree_of_copy`),
and the spanning low-degree peel (`exists_peel`).
-/
namespace Book713
open Finset SimpleGraph
open scoped Classical
universe u

namespace Cluster

/-! ## Consistent modal groups

A label is certified by a large fiber of the neighbor-to-group map. Two certified
fibers can be compared inside *one* neighborhood. Incoming references to a bad
vertex are charged to its oriented friend lists, not to a maximum degree bound.
-/
section Modal
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbors supporting a specified label. -/
def fiber (J : ℕ) (y : V) (s : Finset V) : Finset V :=
  (G.neighborFinset y).filter fun p => group G J y p = s

lemma fiber_subset (J : ℕ) (y : V) (s : Finset V) : fiber G J y s ⊆ G.neighborFinset y :=
  filter_subset ..

lemma mem_of_fiber {J : ℕ} {y p : V} {s : Finset V} (hp : p ∈ fiber G J y s) : y ∈ s := by
  rw [← (mem_filter.mp hp).2]; exact mem_insert_self ..

lemma adj_of_fiber {J : ℕ} {y p z : V} {s : Finset V} (hp : p ∈ fiber G J y s) (hz : z ∈ s) :
    G.Adj p z := by
  rw [← (mem_filter.mp hp).2] at hz
  rcases mem_insert.mp hz with rfl | h
  · exact ((G.mem_neighborFinset ..).mp (mem_filter.mp hp).1).symm
  · exact (G.mem_neighborFinset ..).mp (mem_filter.mp h).1

/-- A certificate at a row, with absolute tolerance `h` at degree scale `d`. -/
structure Certified (J : ℕ) (d h : ℝ) (y : V) (s : Finset V) : Prop where
  size : s.card = 5
  degree_le : (G.degree y : ℝ) ≤ d+h
  many : d-3*h ≤ ((fiber G J y s).card : ℝ)

variable {G} {J : ℕ} {d h : ℝ} {y z : V} {s u : Finset V}

lemma Certified.nonempty_fiber (hs : Certified G J d h y s) (hd : 0 < d) (hh : 100*h ≤ d) :
    (fiber G J y s).Nonempty := by
  apply card_pos.mp
  exact_mod_cast (show (0:ℝ) < (fiber G J y s).card by linarith [hs.many])

lemma Certified.self_mem (hs : Certified G J d h y s) (hd : 0 < d) (hh : 100*h ≤ d) : y ∈ s := by
  obtain ⟨p,hp⟩ := hs.nonempty_fiber hd hh
  exact mem_of_fiber G hp

/-- Consistency is local: both fibers lie in `N(z)`. Each point of their large
intersection sees every member of `u`, making each such member equal or heavy with `y`. -/
theorem Certified.eq_of_mem (hs : Certified G J d h y s) (hu : Certified G J d h z u)
    (hz : z ∈ s) (hh : 100*h ≤ d) (hJ : (J : ℝ) < d/4) : u = s := by
  let A := fiber G J y s
  let B := fiber G J z u
  have hsub : A ∪ B ⊆ G.neighborFinset z := union_subset
    (fun _ hp => (G.mem_neighborFinset ..).mpr (adj_of_fiber G hp hz).symm) (fiber_subset G ..)
  have hc : (A.card : ℝ) + B.card ≤ G.degree z + (↑(A ∩ B).card : ℝ) := by
    have h := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at h
    have := card_union_add_card_inter A B
    exact_mod_cast (show A.card + B.card ≤ G.degree z + (A ∩ B).card by omega)
  have hm : (J : ℝ) < (A ∩ B).card := by
    have hA : d-3*h ≤ (A.card : ℝ) := hs.many
    have hB : d-3*h ≤ (B.card : ℝ) := hu.many
    have hpos : 0 ≤ (J : ℝ) := by positivity
    linarith [hu.degree_le]
  have hbig : J < (A ∩ B).card := by exact_mod_cast hm
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_le J |>.trans_lt hbig)
  obtain ⟨hpa,hpb⟩ := mem_inter.mp hp
  apply eq_of_subset_of_card_le _ (by rw [hs.size,hu.size])
  intro w hw
  rw [← (mem_filter.mp hpa).2]
  by_cases he : w = y
  · exact mem_insert.mpr (Or.inl he)
  · apply mem_insert_of_mem
    apply mem_filter.mpr
    refine ⟨(G.mem_neighborFinset ..).mpr (adj_of_fiber G hpb hw), he, hbig.trans_le (card_le_card ?_)⟩
    intro q hq
    obtain ⟨hqa,hqb⟩ := mem_inter.mp hq
    exact (mem_cn G).mpr ⟨(G.mem_neighborFinset ..).mp (mem_filter.mp hqa).1, (adj_of_fiber G hqb hw).symm⟩

/-- Rows whose whole label consists of certified rows. -/
def closedRows (S : Finset V) (C : V → Finset V) := S.filter fun y => C y ⊆ S

lemma closedRows_spec {S : Finset V} {C : V → Finset V}
    (cert : ∀ y ∈ S, Certified G J d h y (C y)) (hh : 100*h ≤ d) (hJ : (J : ℝ) < d/4)
    {y : V} (hy : y ∈ closedRows S C) {z : V} (hz : z ∈ C y) :
    z ∈ closedRows S C ∧ C z = C y := by
  obtain ⟨hyS, hyC⟩ := mem_filter.mp hy
  have he := (cert y hyS).eq_of_mem (cert z (hyC hz)) hz hh hJ
  exact ⟨mem_filter.mpr ⟨hyC hz, he ▸ hyC⟩, he⟩

private lemma swap_count {α β : Type*} (a : Finset α) (b : Finset β) (P : α → β → Prop)
    [∀ x, DecidablePred (P x)] [∀ y, DecidablePred (fun x => P x y)] :
    (∑ x ∈ a, (b.filter (P x)).card) = ∑ y ∈ b, (a.filter (fun x => P x y)).card := by
  simp_rw [card_filter]; rw [sum_comm]

/-- Incoming charge at a single bad vertex, with its *actual* degree. -/
theorem incoming_degree_le {S : Finset V} {C : V → Finset V}
    (cert : ∀ y ∈ S, Certified G J d h y (C y)) (hd : 0 < d) (hh : 100*h ≤ d)
    (cap : ∀ y p, G.Adj y p → (friends G J y p).card ≤ 8) {z : V} (hz : z ∉ S) :
    (∑ y ∈ S.filter (fun y => z ∈ C y), G.degree y) ≤ 16*G.degree z := by
  let R := S.filter (fun y => z ∈ C y)
  let N := G.neighborFinset z
  let A (y : V) := fiber G J y (C y)
  have hsub y (hy : y ∈ R) : A y ⊆ N := fun p hp =>
    (G.mem_neighborFinset ..).mpr (adj_of_fiber G hp (mem_filter.mp hy).2).symm
  have hfriend p : R.filter (fun y => p ∈ A y) ⊆ friends G J z p := by
    intro y hy
    obtain ⟨hyr,hp⟩ := mem_filter.mp hy
    obtain ⟨hys,hzy⟩ := mem_filter.mp hyr
    have hne : z ≠ y := fun he => hz (he ▸ hys)
    rw [← (mem_filter.mp hp).2] at hzy
    have hf := mem_filter.mp ((mem_insert.mp hzy).resolve_left hne)
    exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp (mem_filter.mp hp).1).symm,
      hne.symm, by rw [cn_comm]; exact hf.2.2⟩
  have hm : (∑ y ∈ R, (A y).card) ≤ 8*G.degree z := calc
    _ = ∑ y ∈ R, (N.filter (fun p => p ∈ A y)).card := sum_congr rfl fun y hy => by
      congr 1; ext p; simp only [mem_filter]; exact (and_iff_right_of_imp (fun hp => hsub y hy hp)).symm
    _ = ∑ p ∈ N, (R.filter (fun y => p ∈ A y)).card := swap_count ..
    _ ≤ ∑ _p ∈ N, 8 := sum_le_sum fun p hp => (card_le_card (hfriend p)).trans
      (cap z p ((G.mem_neighborFinset ..).mp hp))
    _ = _ := by simp [N, Nat.mul_comm]
  calc
    _ ≤ ∑ y ∈ R, 2*(A y).card := sum_le_sum fun y hy => by
      have cy := cert y (mem_filter.mp hy).1
      have h1 : d-3*h ≤ ((A y).card : ℝ) := cy.many
      exact_mod_cast (show (G.degree y : ℝ) ≤ 2 * (A y).card by linarith [cy.degree_le])
    _ = 2*(∑ y ∈ R, (A y).card) := (mul_sum ..).symm
    _ ≤ _ := by omega

private lemma sum_union_bound {α : Type*} [DecidableEq α] (a b : Finset α) (f : α → ℕ) :
    (∑ x ∈ a ∪ b, f x) ≤ (∑ x ∈ a, f x) + ∑ x ∈ b, f x := by
  have h := sum_union_inter (s₁ := a) (s₂ := b) (f := f); omega

private lemma sum_cover_bound {α β : Type*} [DecidableEq β] (a : Finset α) (r : α → Finset β) (f : β → ℕ) :
    (∑ y ∈ a.biUnion r, f y) ≤ ∑ z ∈ a, ∑ y ∈ r z, f y := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [biUnion_insert, sum_insert hx]
    exact (sum_union_bound ..).trans (Nat.add_le_add_left ih _)

/-- After cleaning references, uncovered degrees total at most seventeen times
the initially bad degree mass. -/
theorem closedRows_loss {S : Finset V} {C : V → Finset V}
    (cert : ∀ y ∈ S, Certified G J d h y (C y)) (hd : 0 < d) (hh : 100*h ≤ d)
    (cap : ∀ y p, G.Adj y p → (friends G J y p).card ≤ 8) :
    (∑ y ∈ (closedRows S C)ᶜ, G.degree y) ≤ 17 * ∑ y ∈ Sᶜ, G.degree y := by
  let R (z : V) := S.filter (fun y => z ∈ C y)
  have hs : (closedRows S C)ᶜ ⊆ Sᶜ ∪ Sᶜ.biUnion R := by
    intro y hy
    by_cases h : y ∈ S
    · have hc : ¬ C y ⊆ S := fun hc => (mem_compl.mp hy) (mem_filter.mpr ⟨h,hc⟩)
      obtain ⟨z,hzy,hz⟩ := not_subset.mp hc
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_compl.mpr hz,mem_filter.mpr ⟨h,hzy⟩⟩)
    · exact mem_union_left _ (mem_compl.mpr h)
  calc
    _ ≤ ∑ y ∈ Sᶜ ∪ Sᶜ.biUnion R, G.degree y := sum_le_sum_of_subset hs
    _ ≤ _ := sum_union_bound ..
    _ ≤ (∑ y ∈ Sᶜ, G.degree y) + ∑ z ∈ Sᶜ, ∑ y ∈ R z, G.degree y :=
      Nat.add_le_add_left (sum_cover_bound ..) _
    _ ≤ (∑ y ∈ Sᶜ, G.degree y) + ∑ z ∈ Sᶜ, 16*G.degree z := Nat.add_le_add_left
      (sum_le_sum fun z hz => incoming_degree_le cert hd hh cap (mem_compl.mp hz)) _
    _ = _ := by rw [← mul_sum]; omega

/-- Labels partitioning a (possibly empty) covered set into five-sets. -/
structure FivePartition (T : Finset V) (C : V → Finset V) : Prop where
  self_mem : ∀ y ∈ T, y ∈ C y
  size : ∀ y ∈ T, (C y).card = 5
  closed : ∀ y ∈ T, ∀ z ∈ C y, z ∈ T ∧ C z = C y

/-- Darts out of `y` at which the entire label is not adjacent to the head. -/
def misses (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (y : V) :=
  (G.neighborFinset y).filter fun p => ¬ s ⊆ G.neighborFinset p

end Modal

/-! ## From variance and disagreement to a partition with few failed darts -/
section Energy
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Failed comparisons against the neighbor `p` in row `y`. -/
def fails (J : ℕ) (y p : V) : Finset V := univ.filter fun q => (y,p,q) ∈ disagree G J

def rowErrors (J : ℕ) (y : V) : ℕ := ∑ p, (fails G J y p).card

lemma sum_rowErrors (J : ℕ) : (∑ y, rowErrors G J y) = (disagree G J).card := by
  calc
    _ = ∑ t : V × V × V, if t ∈ disagree G J then 1 else 0 := by
      simp_rw [Fintype.sum_prod_type, rowErrors, fails, card_filter]
    _ = _ := by rw [← card_filter]; simp

private lemma fail_of {J : ℕ} {y p q : V} (hp : p ∈ G.neighborFinset y) (hq : q ∈ G.neighborFinset y)
    (hne : p ≠ q) (h : (group G J y p).card ≠ 5 ∨ group G J y p ≠ group G J y q) :
    q ∈ fails G J y p := by
  simp only [fails, disagree, wedges, mem_filter, mem_univ, true_and]
  exact ⟨⟨(G.mem_neighborFinset ..).mp hp, (G.mem_neighborFinset ..).mp hq, hne⟩, h⟩

/-- Averaging at a regular row. The possible missing diagonal comparison costs
just one when ruling out a label of the wrong size. -/
theorem exists_certified {J : ℕ} {y : V} {d h : ℝ} (hd : 4 ≤ d) (hh : 100*h ≤ d) (h0 : 0 ≤ h)
    (hv : ((G.degree y : ℝ)-d)^2 ≤ h^2) (he : (rowErrors G J y : ℝ) ≤ h^2) :
    ∃ s, Certified G J d h y s := by
  let N := G.neighborFinset y
  have hv' := abs_le.mp (show |(G.degree y : ℝ)-d| ≤ h by simpa [abs_of_nonneg h0] using sq_le_sq.mp hv)
  have hn : d-h ≤ (N.card : ℝ) := by change d-h ≤ (G.degree y : ℝ); linarith [hv'.1]
  have hsum : (∑ p ∈ N, ((fails G J y p).card : ℝ)) ≤ ∑ _p ∈ N, h := calc
    _ ≤ (rowErrors G J y : ℝ) := by exact_mod_cast (sum_le_sum_of_subset (subset_univ N) :
      (∑ p ∈ N, (fails G J y p).card) ≤ rowErrors G J y)
    _ ≤ h*h := by simpa [sq] using he
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul]; gcongr; linarith
  have hN : N.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < N.card by linarith))
  obtain ⟨p,hp,hfail⟩ := exists_le_of_sum_le hN hsum
  let s := group G J y p
  have hs : s.card = 5 := by
    by_contra h
    have hsub : N.erase p ⊆ fails G J y p := fun q hq =>
      fail_of G hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm (Or.inl h)
    have h1 : (N.card : ℝ) ≤ (fails G J y p).card+1 := by
      exact_mod_cast (show N.card ≤ (fails G J y p).card+1 by
        have := card_le_card hsub; have := card_erase_add_one hp; omega)
    linarith
  have hsub : N \ fiber G J y s ⊆ fails G J y p := by
    intro q hq
    obtain ⟨hqN,hqn⟩ := mem_sdiff.mp hq
    have hne : group G J y p ≠ group G J y q := fun he => hqn (mem_filter.mpr ⟨hqN, he.symm⟩)
    exact fail_of G hp hqN (fun he => hne (congrArg (group G J y) he)) (Or.inr hne)
  have h1 : (N.card : ℝ) ≤ (fails G J y p).card + ((fiber G J y s).card : ℝ) := by
    exact_mod_cast (show N.card ≤ (fails G J y p).card + (fiber G J y s).card by
      have := card_le_card hsub; have := card_le_card_sdiff_add_card (s := N) (t := fiber G J y s); omega)
  exact ⟨s, hs, by linarith [hv'.2], by linarith⟩

private lemma certified_misses {J : ℕ} {d h : ℝ} {y : V} {s : Finset V} (hs : Certified G J d h y s) :
    ((misses G s y).card : ℝ) ≤ 4*h := by
  have hsub : misses G s y ⊆ G.neighborFinset y \ fiber G J y s := by
    intro p hp
    obtain ⟨hpy,h⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hpy, fun hf => h fun z hz => (G.mem_neighborFinset ..).mpr (adj_of_fiber G hf hz)⟩
  have hcard : ((misses G s y).card : ℝ) + (fiber G J y s).card ≤ G.degree y := by
    exact_mod_cast (show (misses G s y).card + (fiber G J y s).card ≤ G.degree y by
      have h1 := card_sdiff_add_card_eq_card (fiber_subset G J y s)
      rw [G.card_neighborFinset_eq_degree] at h1
      have := card_le_card hsub; omega)
  linarith [hs.many, hs.degree_le]

/-- Explicit finite stability for the group labels. No maximum degree hypothesis:
energy at the initially bad rows also bounds their total degree mass. -/
theorem partition_of_energy {J : ℕ} {τ d : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/100) (hd : 4 ≤ d)
    (hJ : (J : ℝ) < d/4) (cap : ∀ y p, G.Adj y p → (friends G J y p).card ≤ 8)
    (var : (∑ y, ((G.degree y : ℝ)-d)^2) ≤ τ^3*(Fintype.card V : ℝ)*d^2)
    (err : ((disagree G J).card : ℝ) ≤ τ^3*(Fintype.card V : ℝ)*d^2) :
    ∃ (T : Finset V) (C : V → Finset V), FivePartition T C ∧
      ((∑ y ∈ Tᶜ, G.degree y : ℕ) : ℝ) ≤ 85*τ*(Fintype.card V : ℝ)*d ∧
      ((∑ y ∈ T, (misses G (C y) y).card : ℕ) : ℝ) ≤ 4*τ*(Fintype.card V : ℝ)*d := by
  let n : ℝ := Fintype.card V
  let h := τ*d
  have hd0 : 0 < d := by linarith
  have hh0 : 0 < h := mul_pos ht hd0
  have hh : 100*h ≤ d := by dsimp [h]; nlinarith [mul_le_mul_of_nonneg_right ht' hd0.le]
  let v (y : V) := ((G.degree y : ℝ)-d)^2
  let r (y : V) : ℝ := rowErrors G J y
  let S := univ.filter fun y => v y ≤ h^2 ∧ r y ≤ h^2
  have hs (y) : y ∈ S ↔ v y ≤ h^2 ∧ r y ≤ h^2 := by simp [S]
  have hchoose y (hy : y ∈ S) := exists_certified G hd hh hh0.le ((hs y).mp hy).1 ((hs y).mp hy).2
  let C (y : V) := if hy : y ∈ S then (hchoose y hy).choose else ∅
  have cert y (hy : y ∈ S) : Certified G J d h y (C y) := by
    simpa only [C, dif_pos hy] using (hchoose y hy).choose_spec
  have hsumr : (∑ y, r y) ≤ τ^3*n*d^2 := by
    simpa only [r, ← Nat.cast_sum, sum_rowErrors, n] using err
  have estimate (s : Finset V) : (∑ y ∈ s, v y) ≤ ∑ y, v y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _
  have hsize : (Sᶜ.card : ℝ) ≤ 2*τ*n := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hh0)).mp
    calc
      _ = ∑ _y ∈ Sᶜ, h^2 := by simp
      _ ≤ ∑ y ∈ Sᶜ, (v y + r y) := by
        apply sum_le_sum
        intro y hy
        have hnot := mt (hs y).mpr (mem_compl.mp hy)
        have hv : 0 ≤ v y := sq_nonneg _
        have hr : 0 ≤ r y := Nat.cast_nonneg _
        by_contra! hl
        exact hnot ⟨by linarith, by linarith⟩
      _ ≤ (∑ y, v y) + ∑ y, r y := by
        rw [sum_add_distrib]; exact add_le_add (estimate _) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ τ^3*n*d^2 + τ^3*n*d^2 := add_le_add var hsumr
      _ = _ := by dsimp [h]; ring
  have hbad : ((∑ y ∈ Sᶜ, G.degree y : ℕ) : ℝ) ≤ 5*τ*n*d := by
    apply (mul_le_mul_iff_left₀ hd0).mp
    push_cast
    rw [sum_mul]
    calc
      _ ≤ ∑ y ∈ Sᶜ, (2*d^2 + v y) := sum_le_sum fun y _ => by
        dsimp [v]; nlinarith [sq_nonneg ((G.degree y : ℝ)-3*d/2), sq_nonneg d]
      _ ≤ (Sᶜ.card : ℝ)*(2*d^2) + ∑ y, v y := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul]; exact add_le_add le_rfl (estimate _)
      _ ≤ (2*τ*n)*(2*d^2) + τ^3*n*d^2 := add_le_add (mul_le_mul_of_nonneg_right hsize (by positivity)) var
      _ ≤ (2*τ*n)*(2*d^2) + τ*n*d^2 := by
        gcongr
        calc τ^3 = τ*(τ*τ) := by ring
             _ ≤ τ*(1*1) := by gcongr <;> linarith
             _ = _ := by ring
      _ = _ := by ring
  let T := closedRows S C
  have good y (hy : y ∈ T) : y ∈ S := (mem_filter.mp hy).1
  refine ⟨T,C, ⟨fun y hy => (cert y (good y hy)).self_mem hd0 hh,
    fun y hy => (cert y (good y hy)).size, fun _ hy _ hz => closedRows_spec cert hh hJ hy hz⟩, ?_, ?_⟩
  · have hloss : ((∑ y ∈ Tᶜ, G.degree y : ℕ) : ℝ) ≤ 17*((∑ y ∈ Sᶜ, G.degree y : ℕ) : ℝ) := by
      exact_mod_cast closedRows_loss cert hd0 hh cap
    change _ ≤ 85*τ*n*d; linarith
  · calc
      _ = ∑ y ∈ T, ((misses G (C y) y).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _y ∈ T, 4*h := sum_le_sum fun y hy => certified_misses G (cert y (good y hy))
      _ ≤ n*(4*h) := by simp only [sum_const,nsmul_eq_mul]; gcongr; dsimp [n]; exact_mod_cast card_le_univ T
      _ = _ := by dsimp [n,h]; ring

end Energy

/-! ## Retaining complete five-by-five blocks

All sums count ordered physical darts. An incomplete occupied rectangle costs
at most 25 darts and contains a failed dart in one of the two orientations.
-/
section Blocks
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def arc {I : Type*} (H : SimpleGraph I) [DecidableRel H.Adj] (x y : I) : ℕ := if H.Adj x y then 1 else 0

private lemma sum_arc {I : Type*} [Fintype I] (H : SimpleGraph I) [DecidableRel H.Adj] (x : I) :
    (∑ y, arc H x y) = H.degree x := by
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]; rfl

/-- Discarding all darts with at least one endpoint outside `T` costs at most
 twice the uncovered degree sum (crossing darts count in both orientations). -/
private lemma restrict_cost (T : Finset V) : dartCount G ≤
    (∑ x ∈ T, ∑ y ∈ T, arc G x y) + 2*(∑ y ∈ Tᶜ, G.degree y) := by
  have hsplit : (∑ x ∈ T, G.degree x) = (∑ x ∈ T, ∑ y ∈ T, arc G x y) + ∑ x ∈ T, ∑ y ∈ Tᶜ, arc G x y := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => ((T.sum_add_sum_compl _).trans (sum_arc G x)).symm
  have hcross : (∑ x ∈ T, ∑ y ∈ Tᶜ, arc G x y) ≤ ∑ y ∈ Tᶜ, G.degree y := by
    rw [sum_comm]; apply sum_le_sum; intro y _
    calc
      _ ≤ ∑ x, arc G x y := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ x, arc G y x := sum_congr rfl fun x _ => by simp only [arc, G.adj_comm x y]
      _ = _ := sum_arc G y
  rw [dartCount, ← T.sum_add_sum_compl, hsplit]; omega

private def Full (s u : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ u, G.Adj x y

private def breaks (s u : Finset V) := ∑ x ∈ s, ∑ y ∈ u, if y ∈ misses G s x then 1 else 0

private lemma clear_of_zero {s u : Finset V} (hb : breaks G s u = 0) {x y : V} (hx : x ∈ s) (hy : y ∈ u)
    (he : G.Adj x y) : s ⊆ G.neighborFinset y := by
  by_contra hn
  have h : y ∈ misses G s x := mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr he, hn⟩
  have b : (if y ∈ misses G s x then 1 else 0) ≤ breaks G s u :=
    (single_le_sum_of_canonicallyOrdered (f := fun z => if z ∈ misses G s x then 1 else 0) hy).trans
    (single_le_sum_of_canonicallyOrdered (f := fun x => ∑ z ∈ u, if z ∈ misses G s x then 1 else 0) hx)
  simp [h, hb] at b

private lemma block_charge {s u : Finset V} (hs : s.card = 5) (hu : u.card = 5) :
    (∑ x ∈ s, ∑ y ∈ u, arc G x y) ≤
      25*(if Full G s u then 1 else 0) + 25*(breaks G s u + breaks G u s) := by
  have h25 : (∑ x ∈ s, ∑ y ∈ u, arc G x y) ≤ 25 := calc
    _ ≤ ∑ _x ∈ s, ∑ _y ∈ u, 1 := sum_le_sum fun x _ => sum_le_sum fun y _ => by simp [arc]; split <;> decide
    _ = _ := by simp [hs,hu]
  by_cases hf : Full G s u
  · rw [if_pos hf]; omega
  rw [if_neg hf]
  by_cases hb : 0 < breaks G s u + breaks G u s
  · omega
  have hno x (hx : x ∈ s) y (hy : y ∈ u) : ¬ G.Adj x y := by
    intro he
    apply hf
    have hsy := clear_of_zero G (s := s) (u := u) (by omega) hx hy he
    intro z hz w hw
    have hzy := (G.mem_neighborFinset ..).mp (hsy hz)
    exact (G.mem_neighborFinset ..).mp (clear_of_zero G (s := u) (u := s) (by omega) hy hz hzy hw)
  have hzero : (∑ x ∈ s, ∑ y ∈ u, arc G x y) = 0 := sum_eq_zero fun x hx =>
    sum_eq_zero fun y hy => if_neg (hno x hx y hy)
  omega

omit [Fintype V] [DecidableEq V] in
private lemma sum_rect {I : Type*} [Fintype I] (A : I → Finset V) (T : Finset V)
    (parts : ∀ f : V → ℕ, (∑ i, ∑ x ∈ A i, f x) = ∑ x ∈ T, f x) (f : V → V → ℕ) :
    (∑ i, ∑ j, ∑ x ∈ A i, ∑ y ∈ A j, f x y) = ∑ x ∈ T, ∑ y ∈ T, f x y := by
  calc
    _ = ∑ i, ∑ x ∈ A i, ∑ j, ∑ y ∈ A j, f x y := sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ x ∈ A i, ∑ y ∈ T, f x y := sum_congr rfl fun i _ => sum_congr rfl fun x _ => parts _
    _ = _ := parts _

/-- A closed five-partition yields an actual copy, including when the covered
set is empty. The only losses are uncovered degrees and failed oriented darts. -/
theorem full_blocks {T : Finset V} {C : V → Finset V} (hp : FivePartition T C) :
    ∃ (b : ℕ) (B : SimpleGraph (Fin b)), Nonempty ((blow B 5).Copy G) ∧ 5*b ≤ Fintype.card V ∧
      dartCount G ≤ 25*dartCount B + 2*(∑ y ∈ Tᶜ, G.degree y) + 50*(∑ y ∈ T, (misses G (C y) y).card) := by
  let L := T.image C
  let b := L.card
  let e : Fin b ≃ L := (equivFinOfCardEq (s := L) rfl).symm
  let A (i : Fin b) : Finset V := (e i).val
  have hL s (hs : s ∈ L) : s.card = 5 ∧ ∀ x ∈ s, x ∈ T ∧ C x = s := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    exact ⟨hp.size y hy, hp.closed y hy⟩
  have ha i := hL (A i) (e i).property
  have parts (f : V → ℕ) : (∑ i, ∑ x ∈ A i, f x) = ∑ x ∈ T, f x := calc
    _ = ∑ s : L, ∑ x ∈ s.val, f x := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ s ∈ L, ∑ x ∈ s, f x := (L.sum_subtype (fun _ => Iff.rfl) (fun s => ∑ x ∈ s, f x)).symm
    _ = ∑ s ∈ L, ∑ x ∈ T.filter (fun x => C x = s), f x := by
      apply sum_congr rfl; intro s hs; congr 1; ext x
      rw [mem_filter]
      exact ⟨fun hx => (hL s hs).2 x hx, fun ⟨ht,he⟩ => he ▸ hp.self_mem x ht⟩
    _ = _ := sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem C hx) _
  let B : SimpleGraph (Fin b) := {
    Adj := fun i j => Full G (A i) (A j)
    symm := ⟨fun _ _ hij x hx y hy => (hij y hy x hx).symm⟩
    loopless := ⟨fun i h => by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A i).card by rw [(ha i).1]; decide)
      exact G.irrefl (h x hx x hx)⟩ }
  let idx (i : Fin b) : Fin 5 ≃ A i := (equivFinOfCardEq (ha i).1).symm
  let label (p : Fin b × Fin 5) : V := (idx p.1 p.2).val
  have inj : Function.Injective label := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    have hi := ((ha i).2 _ (idx i k).property).2
    have hj := ((ha j).2 _ (idx j l).property).2
    have hij : i = j := e.injective (Subtype.ext (hi.symm.trans ((congrArg C he).trans hj)))
    subst j
    exact Prod.ext rfl ((idx i).injective (Subtype.ext he))
  let copy : (blow B 5).Copy G := ⟨⟨label, fun {p q} h =>
    (show Full G (A p.1) (A q.1) from h) _ (idx p.1 p.2).property _ (idx q.1 q.2).property⟩, inj⟩
  refine ⟨b,B,⟨copy⟩, by simpa [Nat.mul_comm] using Fintype.card_le_of_injective label inj, ?_⟩
  let D := ∑ i, ∑ j, breaks G (A i) (A j)
  have hrev : (∑ i, ∑ j, breaks G (A j) (A i)) = D := sum_comm
  let m (x y : V) : ℕ := if y ∈ misses G (C x) x then 1 else 0
  have hD : D ≤ ∑ x ∈ T, (misses G (C x) x).card := calc
    _ = ∑ i, ∑ j, ∑ x ∈ A i, ∑ y ∈ A j, m x y := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro x hx; simp only [m, ((ha i).2 x hx).2]
    _ = ∑ x ∈ T, ∑ y ∈ T, m x y := sum_rect A T parts m
    _ ≤ _ := sum_le_sum fun x _ => calc
      _ ≤ ∑ y, m x y := sum_le_sum_of_subset (subset_univ T)
      _ = _ := by simp only [m, ← card_filter, filter_mem_eq_inter, univ_inter]
  have hmass : (∑ x ∈ T, ∑ y ∈ T, arc G x y) ≤ 25*dartCount B + 50*D := calc
    _ = ∑ i, ∑ j, ∑ x ∈ A i, ∑ y ∈ A j, arc G x y := (sum_rect A T parts _).symm
    _ ≤ ∑ i, ∑ j, (25*arc B i j + 25*(breaks G (A i) (A j) + breaks G (A j) (A i))) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => block_charge G (ha i).1 (ha j).1
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← mul_sum, sum_arc, hrev, dartCount]; dsimp [D]; ring
  have := restrict_cost G T
  omega

end Blocks

/-! ## Square-free bases and peeling

A square in the base of a five-fold blow-up already contains a physical
`K₁₀,₁₀` upstairs. Pair the nine unused vertices on each side to get a book
in the sense of `Basic`; there is no bipartite-role relaxation here.
-/
section Peel
variable {I V : Type*} {G : SimpleGraph V}

/-- A complete pair of tens contains nine physically disjoint pages. -/
theorem book_of_tens (a b : Fin 10 ↪ V) (cross : ∀ i j, G.Adj (a i) (b j)) : HasBookAt G 9 (a 0) (b 0) := by
  let f (p : Fin 9 × Bool) := if p.2 then a p.1.succ else b p.1.succ
  have hf : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    cases s <;> cases t
    · exact Prod.ext (Fin.succ_injective _ (b.injective h)) rfl
    · exact ((cross j.succ i.succ).ne' h).elim
    · exact ((cross i.succ j.succ).ne h).elim
    · exact Prod.ext (Fin.succ_injective _ (a.injective h)) rfl
  refine ⟨cross 0 0, ⟨f,hf⟩, ?_, ?_⟩
  · rintro ⟨i,s⟩; cases s
    · exact ⟨(cross 0 i.succ).ne', fun h => Fin.succ_ne_zero _ (b.injective h)⟩
    · exact ⟨fun h => Fin.succ_ne_zero _ (a.injective h), (cross i.succ 0).ne⟩
  · intro i; exact ⟨cross 0 i.succ, (cross i.succ i.succ).symm, cross i.succ 0⟩

private def two (x y : I) (h : x ≠ y) : Bool ↪ I where
  toFun := fun s => if s then y else x
  inj' := by intro s t he; cases s <;> cases t <;> simp_all [Ne.symm h]

/-- The base of *any* full five-fold blow-up in a book-free host is square-free,
without a minimum-degree qualification. -/
theorem squarefree_of_copy [Fintype I] [DecidableEq I] {B : SimpleGraph I} [DecidableRel B.Adj]
    (free : BookFree G 9) (copy : (blow B 5).Copy G) {x y : I} (hxy : x ≠ y) : (cn B x y).card ≤ 1 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h
  obtain ⟨hxp,hyp⟩ := (mem_cn B).mp hp
  obtain ⟨hxq,hyq⟩ := (mem_cn B).mp hq
  let e : Fin 10 ≃ Bool × Fin 5 := Fintype.equivOfCardEq (by decide)
  let pair (u v : I) (huv : u ≠ v) := e.toEmbedding.trans ((two u v huv).prodMap (Function.Embedding.refl (Fin 5)))
  let a := (pair x y hxy).trans copy.toEmbedding
  let b := (pair p q hpq).trans copy.toEmbedding
  apply free _ _ (book_of_tens a b ?_)
  have hcross (s t : Bool) : B.Adj (two x y hxy s) (two p q hpq t) := by
    cases s <;> cases t <;> assumption
  exact fun i j => copy.toHom.map_rel' (show (blow B 5).Adj (pair x y hxy i) (pair p q hpq j) from hcross (e i).1 (e j).1)

/-- Spanning peel with isolates. Maximize `edges − K * support` among spanning
subgraphs: deleting the incidence set of a positive-degree vertex below `K`
would improve the score. The total dart loss is at most `2*K*|I|`. -/
theorem exists_peel [Fintype I] [DecidableEq I] (A : SimpleGraph I) [DecidableRel A.Adj] (K : ℕ) :
    ∃ B : SimpleGraph I, B ≤ A ∧ (∀ x, B.degree x ≠ 0 → K ≤ B.degree x) ∧
      dartCount A ≤ dartCount B + 2*K*Fintype.card I := by
  let graphs : Finset (SimpleGraph I) := univ.filter fun H => H ≤ A
  let score (H : SimpleGraph I) : ℤ := (H.edgeFinset.card : ℤ) - (K : ℤ)*Fintype.card H.support
  have hA : A ∈ graphs := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  obtain ⟨B,hB,hm⟩ := exists_max_image graphs score ⟨A,hA⟩
  have hBA : B ≤ A := (mem_filter.mp hB).2
  have hK : 0 ≤ (K : ℤ) := by positivity
  refine ⟨B,hBA, ?_, ?_⟩
  · intro x hx
    let D := B.deleteIncidenceSet x
    have hD : D ∈ graphs := mem_filter.mpr ⟨mem_univ _, (B.deleteIncidenceSet_le x).trans hBA⟩
    have hxs : x ∈ B.support := (B.degree_pos_iff_mem_support x).mp (Nat.pos_of_ne_zero hx)
    have hcard : 0 < Fintype.card B.support := Fintype.card_pos_iff.mpr ⟨⟨x,hxs⟩⟩
    have drop : Fintype.card D.support + 1 ≤ Fintype.card B.support := by
      have h := B.card_support_deleteIncidenceSet hxs
      change Fintype.card D.support ≤ _ at h; omega
    have he : D.edgeFinset.card + B.degree x = B.edgeFinset.card := by
      rw [show D.edgeFinset.card = _ from B.card_edgeFinset_deleteIncidenceSet x]
      exact Nat.sub_add_cancel (B.degree_le_card_edgeFinset x)
    have h' : (Fintype.card D.support : ℤ) + 1 ≤ Fintype.card B.support := by exact_mod_cast drop
    have e' : (D.edgeFinset.card : ℤ) + B.degree x = B.edgeFinset.card := by exact_mod_cast he
    have hscore := hm D hD
    dsimp only [score] at hscore
    simp only [edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hscore h' e'
    exact_mod_cast (show (K : ℤ) ≤ B.degree x by nlinarith only [e',hscore,mul_le_mul_of_nonneg_left h' hK])
  · have hscore := hm A hA
    dsimp only [score] at hscore
    have hs : (Fintype.card A.support : ℤ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_subtype_le (· ∈ A.support)
    have hm' := mul_le_mul_of_nonneg_left hs hK
    have h0 : 0 ≤ (K : ℤ)*Fintype.card B.support := by positivity
    have e : A.edgeFinset.card ≤ B.edgeFinset.card + K*Fintype.card I := by
      simp only [edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hscore hm' h0 ⊢
      exact_mod_cast (show (Nat.card A.edgeSet : ℤ) ≤ Nat.card B.edgeSet + (K : ℤ)*Nat.card I by linarith only [hm',h0,hscore])
    rw [dartCount_eq,dartCount_eq, mul_assoc 2 K]; omega

end Peel

/-! ## Quantitative and uniform core extraction -/
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma weaken {K : ℕ} {a b : ℝ} (hc : HasCore G K b) (h : a ≤ b) : HasCore G K a := by
  obtain ⟨n,B,c,h1,h2,h3,h4⟩ := hc
  exact ⟨n,B,c,h1,h2,h3,h.trans h4⟩

/-- Geometric part of the stability estimate. One failed directed dart can be
charged up to 25 times per orientation; peeling costs only `10*K*n` upstairs. -/
theorem hasCore_of_partition (K : ℕ) {T : Finset V} {C : V → Finset V}
    (hp : FivePartition T C) (hfree : BookFree G 9) :
    HasCore G K ((dartCount G : ℝ) - 2*((∑ y ∈ Tᶜ, G.degree y : ℕ) : ℝ) -
      50*((∑ y ∈ T, (misses G (C y) y).card : ℕ) : ℝ) - 10*(K : ℝ)*(Fintype.card V : ℝ)) := by
  obtain ⟨b,A,⟨acopy⟩,hsize,hmass⟩ := full_blocks G hp
  obtain ⟨B,hBA,hdeg,hpeel⟩ := exists_peel A K
  let copy : (blow B 5).Copy G := acopy.comp (.ofLE _ _ (fun _ _ h => hBA h))
  refine ⟨b,B,⟨copy⟩, fun _ _ hxy => squarefree_of_copy hfree copy hxy, hdeg, hsize, ?_⟩
  have hm : (dartCount G : ℝ) ≤ 25*(dartCount A : ℝ) + 2*((∑ y ∈ Tᶜ, G.degree y : ℕ) : ℝ) +
      50*((∑ y ∈ T, (misses G (C y) y).card : ℕ) : ℝ) := by exact_mod_cast hmass
  have hpe : (dartCount A : ℝ) ≤ dartCount B + 2*(K : ℝ)*b := by
    rw [Fintype.card_fin] at hpeel; exact_mod_cast hpeel
  have hn : 5*(b : ℝ) ≤ Fintype.card V := by exact_mod_cast hsize
  linarith only [hm,hpe,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg K : 0 ≤ (K : ℝ))]

/-- Explicit stability estimate: error tolerances `τ³ n d²` suffice for total
loss `370 τ n d + 10 K n`. The degree scale need not be the exact average. -/
theorem hasCore_of_energy (K : ℕ) {J : ℕ} {τ d : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/100) (hd : 4 ≤ d)
    (hJ : (J : ℝ) < d/4) (hfree : BookFree G 9)
    (cap : ∀ y p, G.Adj y p → (friends G J y p).card ≤ 8)
    (var : (∑ y, ((G.degree y : ℝ)-d)^2) ≤ τ^3*(Fintype.card V : ℝ)*d^2)
    (err : ((disagree G J).card : ℝ) ≤ τ^3*(Fintype.card V : ℝ)*d^2) :
    HasCore G K ((dartCount G : ℝ) - 370*τ*(Fintype.card V : ℝ)*d - 10*(K : ℝ)*(Fintype.card V : ℝ)) := by
  obtain ⟨T,C,hp,h1,h2⟩ := partition_of_energy G hτ hτ' hd hJ cap var err
  apply weaken (hasCore_of_partition K hp hfree)
  linarith only [h1,h2]

end Cluster

/-- Uniform extraction of a square-free, peeled five-fold blow-up with an actual
injective copy in `G`. Empty hosts, isolates, and `K = 0` are included. -/
theorem exists_hasCore_of_variance_disagree (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ d0 : ℝ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℕ) (d : ℝ),
        d0 ≤ d → 0 < d → (J : ℝ) < d/4 → BookFree G 9 →
        (∀ y p, G.Adj y p → (friends G J y p).card ≤ 8) →
        (∑ y, ((G.degree y : ℝ)-d)^2) ≤ η*(Fintype.card V : ℝ)*d^2 →
        ((disagree G J).card : ℝ) ≤ η*(Fintype.card V : ℝ)*d^2 →
        HasCore G K ((dartCount G : ℝ) - ε*(Fintype.card V : ℝ)*d) := by
  let τ : ℝ := min (1/100) (ε/1000)
  have ht : 0 < τ := lt_min (by norm_num) (by positivity)
  refine ⟨τ^3, pow_pos ht _, max 4 (10*(K : ℝ)/τ), ?_⟩
  intro V _ _ G _ J d hd hd0 hJ hfree cap var err
  obtain ⟨hd4,hK⟩ := max_le_iff.mp hd
  have hc := Cluster.hasCore_of_energy K ht (min_le_left ..) hd4 hJ hfree cap var err
  apply Cluster.weaken hc
  have hk := (div_le_iff₀ ht).mp hK
  have htε : τ ≤ ε/1000 := min_le_right ..
  have hcoeff : 371*τ ≤ ε := by linarith
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hk hn, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hn) hd0.le]

end Book713
