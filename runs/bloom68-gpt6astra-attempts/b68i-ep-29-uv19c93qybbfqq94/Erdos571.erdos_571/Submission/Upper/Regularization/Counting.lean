import Submission.Upper.Interface

/-! Elementary finite counting for density-preserving regularization. We use
ordered edge mass (twice the ordinary edge count) to keep all identities exact. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Regularization
open Finset Function SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

noncomputable def degreeInto (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card
noncomputable def cross (S T : Finset V) : ℕ := ∑ v ∈ S, degreeInto G T v
noncomputable def mass (S : Finset V) : ℕ := cross G S S

@[simp] theorem degreeInto_empty (v : V) : degreeInto G ∅ v = 0 := by simp [degreeInto]
@[simp] theorem cross_empty_left (T : Finset V) : cross G ∅ T = 0 := by simp [cross]
@[simp] theorem cross_empty_right (S : Finset V) : cross G S ∅ = 0 := by simp [cross]
@[simp] theorem mass_empty : mass G ∅ = 0 := by simp [mass]
@[simp] theorem mass_singleton (v : V) : mass G {v} = 0 := by simp [mass, cross, degreeInto]
@[simp] theorem cross_singleton (v : V) (T : Finset V) : cross G {v} T = degreeInto G T v := by simp [cross]

theorem degreeInto_mono {S T : Finset V} (hST : S ⊆ T) (v : V) :
    degreeInto G S v ≤ degreeInto G T v := card_le_card (filter_subset_filter _ hST)

theorem cross_mono {S S' T T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    cross G S T ≤ cross G S' T' := by
  apply (sum_le_sum (fun v _ => degreeInto_mono G hT v)).trans
  exact sum_le_sum_of_subset hS

theorem mass_mono {S T : Finset V} (h : S ⊆ T) : mass G S ≤ mass G T := cross_mono G h h

theorem cross_symm (S T : Finset V) : cross G S T = cross G T S := by
  unfold cross degreeInto
  rw [Erdos571.Upper.sum_row_eq_sum_column S T G.Adj]
  simp only [G.adj_comm]

theorem degreeInto_union {S T : Finset V} (hd : Disjoint S T) (v : V) :
    degreeInto G (S ∪ T) v = degreeInto G S v + degreeInto G T v := by
  unfold degreeInto
  rw [filter_union, card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

theorem cross_union_left {S T U : Finset V} (hd : Disjoint S T) :
    cross G (S ∪ T) U = cross G S U + cross G T U := sum_union hd

theorem cross_union_right {S T U : Finset V} (hd : Disjoint T U) :
    cross G S (T ∪ U) = cross G S T + cross G S U := by
  simp only [cross, degreeInto_union G hd, sum_add_distrib]

theorem mass_union {S T : Finset V} (hd : Disjoint S T) :
    mass G (S ∪ T) = mass G S + mass G T + 2*cross G S T := by
  unfold mass
  rw [cross_union_left G hd, cross_union_right G hd, cross_union_right G hd, cross_symm G T S]
  ring

@[simp] theorem degreeInto_erase_self (S : Finset V) (v : V) :
    degreeInto G (S.erase v) v = degreeInto G S v := by
  unfold degreeInto
  congr 1
  ext w
  simp only [mem_filter, mem_erase]
  constructor
  · tauto
  · rintro ⟨hw, ha⟩
    exact ⟨⟨G.ne_of_adj ha |>.symm, hw⟩, ha⟩

/-- Exact edge loss when deleting one vertex. -/
theorem mass_erase_add (S : Finset V) (v : V) (hv : v ∈ S) :
    mass G (S.erase v) + 2*degreeInto G S v = mass G S := by
  have hd : Disjoint ({v} : Finset V) (S.erase v) := by simp
  have he := mass_union G hd
  simpa [singleton_union, insert_erase hv, cross_singleton] using he.symm

/-- The ordered mass removed by deleting a vertex set is at most twice the
sum of its degrees; edges internal to that set are only overcounted. -/
theorem mass_compl_lower (U A : Finset V) (hA : A ⊆ U) :
    mass G U ≤ mass G (U \ A) + 2*cross G A U := by
  have hd : Disjoint A (U \ A) := disjoint_sdiff_self_right
  have hu : A ∪ (U \ A) = U := union_sdiff_of_subset hA
  have he := mass_union G hd
  have hc := cross_union_right (G := G) (S := A) hd
  rw [hu] at he hc
  change cross G A U = mass G A + cross G A (U \ A) at hc
  omega

section Finite
variable [Fintype V] [DecidableRel G.Adj]
@[simp] theorem degreeInto_univ (v : V) : degreeInto G univ v = G.degree v := by
  unfold degreeInto
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

@[simp] theorem mass_univ : mass G univ = 2*G.edgeFinset.card := by
  simpa only [mass, cross, degreeInto_univ] using G.sum_degrees_eq_twice_card_edges

theorem degree_induce (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = degreeInto G S v.val := by
  classical
  rw [← card_neighborFinset_eq_degree]
  unfold degreeInto
  apply card_bij (fun w _ => w.val)
  · intro w hw
    simp only [mem_filter]
    exact ⟨w.property, ((G.induce (S : Set V)).mem_neighborFinset v w).mp hw⟩
  · intro w _ w' _ he
    exact Subtype.ext he
  · intro w hw
    simp only [mem_filter] at hw
    refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
    exact ((G.induce (S : Set V)).mem_neighborFinset v ⟨w, hw.1⟩).mpr hw.2

/-- Ordered mass is twice the edge count of the actual induced graph. -/
theorem mass_eq_twice_edges (S : Finset V) :
    mass G S = 2*(G.induce (S : Set V)).edgeFinset.card := by
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
  simp_rw [degree_induce]
  exact (Finset.sum_coe_sort S (fun v => degreeInto G S v)).symm

/-- The induced graph injects into the original graph, so freeness descends. -/
theorem free_induce {W : Type*} {F : SimpleGraph W} (hfree : F.Free G) (S : Finset V) :
    F.Free (G.induce (S : Set V)) := by
  intro h
  exact hfree (h.trans ⟨SimpleGraph.Copy.induce G (S : Set V)⟩)
end Finite

/-- Fixed-cardinality subset averaging, proved by a maximizing subset and
single-element exchanges. No probabilistic sampling theorem is assumed. -/
theorem exists_subset_average (S : Finset V) (a : ℕ) (ha : a ≤ S.card) (f : V → ℝ) :
    ∃ T ⊆ S, T.card = a ∧
      (a : ℝ)*(∑ v ∈ S, f v) ≤ (S.card : ℝ)*(∑ v ∈ T, f v) := by
  obtain ⟨T₀, hT₀, hc₀⟩ := exists_subset_card_eq ha
  have hchoices : (S.powersetCard a).Nonempty := ⟨T₀, mem_powersetCard.mpr ⟨hT₀, hc₀⟩⟩
  obtain ⟨T, hT, hmax⟩ := (S.powersetCard a).exists_max_image (fun T => ∑ v ∈ T, f v) hchoices
  obtain ⟨hTS, hTa⟩ := mem_powersetCard.mp hT
  have hswap (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ S \ T) : f y ≤ f x := by
    have hyT : y ∉ T := (mem_sdiff.mp hy).2
    have hx' : y ∉ T.erase x := fun hh => hyT (mem_of_mem_erase hh)
    have hc : (insert y (T.erase x)).card = a := by
      rw [card_insert_of_notMem hx', card_erase_of_mem hx, hTa]
      have : 0 < a := hTa ▸ card_pos.mpr ⟨x, hx⟩
      omega
    have hsub : insert y (T.erase x) ⊆ S := insert_subset (mem_sdiff.mp hy).1
      ((erase_subset _ _).trans hTS)
    have hh := hmax _ (mem_powersetCard.mpr ⟨hsub, hc⟩)
    rw [sum_insert hx'] at hh
    have he := sum_erase_add T f hx
    linarith
  have hpair : (T.card : ℝ)*(∑ y ∈ S \ T, f y) ≤
      ((S \ T).card : ℝ)*(∑ x ∈ T, f x) := by
    calc
      _ = ∑ x ∈ T, ∑ y ∈ S \ T, f y := by simp
      _ ≤ ∑ x ∈ T, ∑ y ∈ S \ T, f x :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => hswap x hx y hy
      _ = _ := by simp [← mul_sum]
  have hsum := sum_sdiff hTS (f := f)
  have hcard := card_sdiff_add_card_eq_card hTS
  have hcardR : ((S \ T).card : ℝ) + (T.card : ℝ) = S.card := by exact_mod_cast hcard
  refine ⟨T, hTS, hTa, ?_⟩
  rw [← hTa, ← hsum, ← hcardR]
  nlinarith [hpair]

end Erdos571.Upper.Regularization
