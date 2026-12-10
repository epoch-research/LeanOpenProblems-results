import Submission.Graph.UpperInterface
import Submission.Graph.AlmostRegular

/-! Elementary finite bounds and selections for the two-hub upper transfer. -/
namespace Erdos571Proof
namespace UpperTransfer

open Function Finset SimpleGraph
open scoped Classical

/-- An asymptotic extremal bound gives one constant valid at every positive order. -/
theorem uniform_bound {U : Type*} {J : SimpleGraph U} {r : ℝ} (hJ : Upper J r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (extremalNumber n J : ℝ) ≤ C * (n : ℝ) ^ r := by
  obtain ⟨C, hC, hb⟩ := Asymptotics.bound_of_isBigO_nat_atTop hJ
  refine ⟨C, hC, fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n J by positivity),
    abs_of_pos hp] using hb hp.ne'

/-- A specified finite bipartition embeds color-preservingly into equal positive parts. -/
noncomputable def completeCopy {U : Type*} [Fintype U] (J : SimpleGraph U)
    (c : J.Coloring (Fin 2)) :
    J.Copy (completeBipartiteGraph (Fin (Fintype.card U + 1))
      (Fin (Fintype.card U + 1))) := by
  classical
  let e : U ↪ Fin (Fintype.card U + 1) :=
    (Fintype.equivFin U).toEmbedding.trans Fin.castSuccEmb
  let f : U → Fin (Fintype.card U + 1) ⊕ Fin (Fintype.card U + 1) :=
    fun u => if c u = 0 then .inl (e u) else .inr (e u)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro u v huv
    have hc : (c u = 0 ∧ c v = 1) ∨ (c u = 1 ∧ c v = 0) :=
      ColoredEdge.colors_of_adj J c huv
    rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [f, hu, hv]
  · intro u v h
    dsimp [f] at h
    split_ifs at h
    · exact e.injective (Sum.inl.inj h)
    · exact e.injective (Sum.inr.inj h)

@[simp] theorem completeCopy_color {U : Type*} [Fintype U] (J : SimpleGraph U)
    (c : J.Coloring (Fin 2)) (u : U) :
    completeColoring (Fintype.card U + 1) (Fintype.card U + 1)
      (completeCopy J c u) = c u := by
  classical
  change Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)
    (if c u = 0 then Sum.inl _ else Sum.inr _) = c u
  split_ifs with h
  · exact h.symm
  · dsimp; omega

/-- The forbidden complete two-hub graph is larger, in the required direction. -/
theorem B_isContained_complete {U : Type*} [Fintype U] (J : SimpleGraph U)
    (c : J.Coloring (Fin 2)) (k : ℕ) :
    (B J c k).IsContained (TwoHubComplete (Fintype.card U + 1)
      (Fintype.card U + 1) k) :=
  ⟨TwoHub.mapCopy (completeCopy J c) (completeCopy_color J c) (k - 1)
    (fun _ _ => trivial)⟩

/-- A maximal independent family in a reflexive symmetric conflict relation.
The bound counts the closed conflict neighborhoods, so no subtraction is needed. -/
theorem select_no_conflicts {α : Type*} (S : Finset α) (R : α → α → Prop)
    (hrefl : ∀ p, R p p) (hsymm : ∀ {p q}, R p q → R q p) {Q : ℕ}
    (hload : ∀ p ∈ S, (S.filter (R p)).card ≤ Q) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ Q * T.card ∧
      (T : Set α).Pairwise (fun p q => ¬ R p q) := by
  classical
  let choices := S.powerset.filter (fun T : Finset α =>
    (T : Set α).Pairwise (fun p q => ¬ R p q))
  obtain ⟨T, hT, hmax⟩ := choices.exists_max_image Finset.card
    (show choices.Nonempty from ⟨∅, by simp [choices]⟩)
  have hTS : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
  have hpair : (T : Set α).Pairwise (fun p q => ¬ R p q) := (mem_filter.mp hT).2
  have hcover : S ⊆ T.biUnion (fun p => S.filter (R p)) := by
    intro q hq
    by_contra hq'
    have hnone : ∀ p ∈ T, ¬ R p q := by
      intro p hp hpq
      exact hq' (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hq, hpq⟩⟩)
    have hqT : q ∉ T := fun h => hnone q h (hrefl q)
    have hnew : insert q T ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq hTS), ?_⟩
      rw [coe_insert]
      exact hpair.insert (fun p hp _ => ⟨fun h => hnone p hp (hsymm h), hnone p hp⟩)
    have h := hmax _ hnew
    rw [card_insert_of_notMem hqT] at h
    omega
  refine ⟨T, hTS, ?_, hpair⟩
  calc
    S.card ≤ (T.biUnion (fun p => S.filter (R p))).card := card_le_card hcover
    _ ≤ ∑ p ∈ T, (S.filter (R p)).card := card_biUnion_le
    _ ≤ ∑ _p ∈ T, Q := sum_le_sum (fun p hp => hload p (hTS hp))
    _ = Q * T.card := by simp [Nat.mul_comm]

/-- Averaging over the fibers, stated without division or rounding. -/
theorem largest_fiber {α β : Type*} [Fintype β] [Nonempty β]
    (S : Finset α) (f : α → β) :
    ∃ b : β, S.card ≤ Fintype.card β * (S.filter (fun a => f a = b)).card := by
  classical
  obtain ⟨b, _, hb⟩ := (univ : Finset β).exists_max_image
    (fun b => (S.filter (fun a => f a = b)).card) univ_nonempty
  refine ⟨b, ?_⟩
  calc
    S.card = ∑ b : β, (S.filter (fun a => f a = b)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _b : β, (S.filter (fun a => f a = b)).card :=
      sum_le_sum (fun b' hb' => hb b' hb')
    _ = _ := by simp

/-- Correct a labeling on an injective tuple, leaving all other vertices unchanged. -/
noncomputable def correctLabels {V : Type*} {q : ℕ} (p : Fin q ↪ V)
    (f : V → Fin q) (v : V) : Fin q :=
  if h : ∃ i, p i = v then Classical.choose h else f v

@[simp] theorem correctLabels_apply {V : Type*} {q : ℕ} (p : Fin q ↪ V)
    (f : V → Fin q) (i : Fin q) : correctLabels p f (p i) = i := by
  classical
  rw [correctLabels, dif_pos ⟨i, rfl⟩]
  exact p.injective (Classical.choose_spec (show ∃ j, p j = p i from ⟨i, rfl⟩))

/-- Prescribing the labels on `q` distinct vertices loses at most a factor `q^q`. -/
theorem label_count {V : Type*} [Fintype V] {q : ℕ} (p : Fin q ↪ V) :
    Fintype.card (V → Fin q) ≤ q ^ q *
      ((univ : Finset (V → Fin q)).filter (fun f => ∀ i, f (p i) = i)).card := by
  classical
  let A := ((univ : Finset (V → Fin q)).filter (fun f => ∀ i, f (p i) = i))
  let encode : (V → Fin q) → (Fin q → Fin q) × A := fun f =>
    (fun i => f (p i), ⟨correctLabels p f, by simp [A]⟩)
  have hi : Injective encode := by
    intro f g h
    have hleft := congrArg Prod.fst h
    have hright := congrArg (fun a : (Fin q → Fin q) × A => (a.2 : V → Fin q)) h
    funext v
    by_cases hv : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun hleft i
    · have he := congrFun hright v
      simpa only [encode, correctLabels, dif_neg hv] using he
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    A] using Fintype.card_le_of_injective encode hi

/-- Finite random partitioning of injective tuples, proved by double counting. -/
theorem choose_layers {α V : Type*} [Fintype V] {q : ℕ} (hq : 0 < q)
    (S : Finset α) (p : α → Fin q ↪ V) :
    ∃ f : V → Fin q, S.card ≤ q ^ q * (S.filter (fun a => ∀ i, f (p a i) = i)).card := by
  classical
  let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let colors := (univ : Finset (V → Fin q))
  let R : α → (V → Fin q) → Prop := fun a f => ∀ i, f (p a i) = i
  obtain ⟨f, _, hf⟩ := colors.exists_max_image (fun f => (S.filter (fun a => R a f)).card)
    univ_nonempty
  have hb : S.card * colors.card ≤ q ^ q *
      (colors.card * (S.filter (fun a => R a f)).card) := by
    calc
      S.card * colors.card = ∑ _a ∈ S, colors.card := by simp
      _ ≤ ∑ a ∈ S, q ^ q * (colors.filter (R a)).card :=
        sum_le_sum (fun a _ => label_count (p a))
      _ = q ^ q * ∑ a ∈ S, (colors.bipartiteAbove R a).card := by
        rw [mul_sum]; rfl
      _ = q ^ q * ∑ g ∈ colors, (S.bipartiteBelow R g).card := by
        rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      _ ≤ q ^ q * ∑ _g ∈ colors, (S.filter (fun a => R a f)).card :=
        Nat.mul_le_mul_left _ (sum_le_sum (fun g hg => hf g hg))
      _ = _ := by simp
  refine ⟨f, ?_⟩
  have hc : 0 < colors.card := card_pos.mpr univ_nonempty
  apply Nat.le_of_mul_le_mul_right (c := colors.card)
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, R] using hb
  · exact hc

end UpperTransfer
end Erdos571Proof
