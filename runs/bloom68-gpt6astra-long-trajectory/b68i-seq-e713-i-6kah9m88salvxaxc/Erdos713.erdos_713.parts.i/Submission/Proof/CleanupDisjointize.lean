import Submission.Proof.CleanupSupports
import Mathlib.Data.Fintype.Powerset

/-! # Genuine edge-retaining support disjointization
Uniform finite marking is proved by counting, with no probabilistic oracle.
The constant is exponential in the fixed conflict-degree cap; this is enough
for qualitative cleanup. Both endpoints survive in ONE globally disjoint
family. Proper coloring alone would not give this assertion.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Finset Fintype
namespace Cleanup
universe u v w
noncomputable section
open scoped Classical

/-- Overwrite only the finite coordinate set `C`, setting precisely `T` there. -/
def overwrite {ι : Type u} (C T A : Finset ι) : Finset ι := (A \ C) ∪ T

lemma overwrite_encoding_injective {ι : Type u} (C T : Finset ι) (hT : T ⊆ C) :
    Function.Injective (fun A : Finset ι => (overwrite C T A, A ∩ C)) := by
  intro A B heq
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  ext x
  by_cases hx : x ∈ C
  · have := congrArg (fun E : Finset ι => x ∈ E) h₂
    simpa [hx] using this
  · have hxt : x ∉ T := fun ht => hx (hT ht)
    have := congrArg (fun E : Finset ι => x ∈ E) h₁
    simpa [overwrite, hx, hxt] using this

/-- If forcing at most `|C|` bits makes a property hold, at least a `2^-|C|`
fraction of all finite markings have that property. Actual markings, not
independent edgewise choices, are counted. -/
theorem count_good_markings {ι : Type u} [Fintype ι]
    (C T : Finset ι) (hT : T ⊆ C) (Good : Finset ι → Prop)
    (hGood : ∀ A, Good (overwrite C T A)) :
    Fintype.card (Finset ι) ≤ 2 ^ C.card * (univ.filter Good).card := by
  let good := univ.filter Good
  let f : Finset ι → good × C.powerset := fun A =>
    (⟨overwrite C T A, by simp [good, hGood]⟩,
      ⟨A ∩ C, mem_powerset.mpr inter_subset_right⟩)
  have hf : Function.Injective f := by
    intro A B hab
    apply overwrite_encoding_injective C T hT
    have h₁ := congrArg (fun z : good × C.powerset => z.1.val) hab
    have h₂ := congrArg (fun z : good × C.powerset => z.2.val) hab
    exact Prod.ext h₁ h₂
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_coe, card_powerset, Nat.mul_comm] using hc

/-- Exact finite double counting and averaging, in multiplicative form so
there is no rounding, positivity, or division convention hidden in the bound. -/
theorem exists_dense_filter {ε : Type u} {Ω : Type v} [Fintype Ω] [Nonempty Ω]
    (E : Finset ε) (R : ε → Ω → Prop) (L : ℕ)
    (hR : ∀ e ∈ E, Fintype.card Ω ≤ L * (univ.filter (R e)).card) :
    ∃ ω, E.card ≤ L * (E.filter (fun e => R e ω)).card := by
  have heq : (∑ e ∈ E, (univ.filter (R e)).card) =
      ∑ ω : Ω, (E.filter (fun e => R e ω)).card := by
    simp only [card_filter]
    exact sum_comm
  have hlower := sum_le_sum hR
  have hlower' : E.card * Fintype.card Ω ≤
      ∑ ω : Ω, L * (E.filter (fun e => R e ω)).card := by
    simpa only [sum_const, smul_eq_mul, ← mul_sum, heq] using hlower
  by_contra! h
  have hupper : (∑ ω : Ω, L * (E.filter (fun e => R e ω)).card) <
      ∑ _ω : Ω, E.card := sum_lt_sum_of_nonempty univ_nonempty (fun ω _ => h ω)
  simp only [sum_const, card_univ, smul_eq_mul] at hupper
  have := hlower'.trans_lt hupper
  rw [Nat.mul_comm] at this
  exact (lt_irrefl _ this)

/-- Force a specified disjoint pair to survive the isolated-mark construction. -/
lemma force_pair_isolated {α : Type u} {ι : Type v} [Fintype ι]
    (S : ι → Finset α) (i j : ι) (hij : i ≠ j) (hdis : Disjoint (S i) (S j))
    (A : Finset ι) :
    let C := insert i (insert j ((conflictGraph S).neighborFinset i ∪
      (conflictGraph S).neighborFinset j))
    i ∈ isolatedMarks S (overwrite C {i,j} A) ∧
      j ∈ isolatedMarks S (overwrite C {i,j} A) := by
  dsimp
  let C := insert i (insert j ((conflictGraph S).neighborFinset i ∪
      (conflictGraph S).neighborFinset j))
  let B := overwrite C {i,j} A
  have hiB : i ∈ B := by simp [B, overwrite]
  have hjB : j ∈ B := by simp [B, overwrite]
  have hgood : ∀ x ∈ B, i ≠ x → Disjoint (S i) (S x) := by
    intro x hx hix
    rcases mem_union.mp hx with hx | hx
    · have hxC := (mem_sdiff.mp hx).2
      by_contra hd
      have hneigh : x ∈ (conflictGraph S).neighborFinset i :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hix, hd⟩
      exact hxC (by simp [C, hneigh])
    · have hx' : x = i ∨ x = j := by simpa using hx
      rcases hx' with rfl | rfl
      · exact (hix rfl).elim
      · exact hdis
  have hgood' : ∀ x ∈ B, j ≠ x → Disjoint (S j) (S x) := by
    intro x hx hjx
    rcases mem_union.mp hx with hx | hx
    · have hxC := (mem_sdiff.mp hx).2
      by_contra hd
      have hneigh : x ∈ (conflictGraph S).neighborFinset j :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hjx, hd⟩
      exact hxC (by simp [C, hneigh])
    · have hx' : x = i ∨ x = j := by simpa using hx
      rcases hx' with rfl | rfl
      · exact hdis.symm
      · exact (hjx rfl).elim
  exact ⟨mem_filter.mpr ⟨hiB, hgood⟩, mem_filter.mpr ⟨hjB, hgood'⟩⟩

/-- Every family of disjoint support pairs has a globally disjoint subfamily
retaining a fixed positive fraction of its ACTUAL ordered pair set. -/
theorem disjointize_pairs {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]
    (S : ι → Finset α) (K μ : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ)
    (E : Finset (ι × ι))
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ Disjoint (S e.1) (S e.2)) :
    ∃ A : Finset ι,
      (A : Set ι).Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      E.card ≤ 2 ^ (2 * (K * (μ-1)) + 2) *
        (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card := by
  let L := 2 ^ (2 * (K * (μ-1)) + 2)
  have hR : ∀ e ∈ E, Fintype.card (Finset ι) ≤ L *
      (univ.filter (fun marks => e.1 ∈ isolatedMarks S marks ∧
        e.2 ∈ isolatedMarks S marks)).card := by
    intro e he
    let C := insert e.1 (insert e.2 ((conflictGraph S).neighborFinset e.1 ∪
      (conflictGraph S).neighborFinset e.2))
    have hT : ({e.1,e.2} : Finset ι) ⊆ C := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [C]
    have hcount := count_good_markings C {e.1,e.2} hT
      (fun marks => e.1 ∈ isolatedMarks S marks ∧ e.2 ∈ isolatedMarks S marks)
      (force_pair_isolated S e.1 e.2 (hE e he).1 (hE e he).2)
    have hC : C.card ≤ 2 * (K * (μ-1)) + 2 := by
      have h₁ := card_insert_le e.1 (insert e.2 ((conflictGraph S).neighborFinset e.1 ∪
        (conflictGraph S).neighborFinset e.2))
      have h₂ := card_insert_le e.2 ((conflictGraph S).neighborFinset e.1 ∪
        (conflictGraph S).neighborFinset e.2)
      have h₃ := card_union_le ((conflictGraph S).neighborFinset e.1)
        ((conflictGraph S).neighborFinset e.2)
      have h₄ := conflict_degree_le S K μ hK hμ e.1
      have h₅ := conflict_degree_le S K μ hK hμ e.2
      simp only [SimpleGraph.card_neighborFinset_eq_degree] at h₁ h₂ h₃
      dsimp [C]
      omega
    have hb := Nat.mul_le_mul_right
      (univ.filter (fun marks => e.1 ∈ isolatedMarks S marks ∧ e.2 ∈ isolatedMarks S marks)).card
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hC)
    apply hcount.trans
    convert hb using 1 <;> first | rfl | congr 3
  obtain ⟨marks, hm⟩ := exists_dense_filter E
    (fun e marks => e.1 ∈ isolatedMarks S marks ∧ e.2 ∈ isolatedMarks S marks) L (by
      intro e he
      convert hR e he using 1; congr 3)
  refine ⟨isolatedMarks S marks, isolatedMarks_disjoint S marks, ?_⟩
  convert hm using 1; congr 3

/-- A directed bipartite cut retains at least one quarter of any actual
loopless ordered pair set. The orientation is fixed, not swapped afterwards. -/
theorem directed_cut {ι : Type u} [Fintype ι] (E : Finset (ι × ι))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ U : Finset ι, E.card ≤ 4 * (E.filter (fun e => e.1 ∈ U ∧ e.2 ∉ U)).card := by
  have hR : ∀ e ∈ E, Fintype.card (Finset ι) ≤
      4 * (univ.filter (fun U : Finset ι => e.1 ∈ U ∧ e.2 ∉ U)).card := by
    intro e he
    have hne := hE e he
    have hcount := count_good_markings {e.1,e.2} {e.1} (by simp)
      (fun U => e.1 ∈ U ∧ e.2 ∉ U) (by
        intro A
        simp [overwrite, hne, hne.symm])
    simp only [card_insert_of_notMem (show e.1 ∉ ({e.2} : Finset ι) by simpa),
      card_singleton, Nat.reduceAdd, Nat.reducePow] at hcount
    convert hcount using 1; congr 3
  obtain ⟨U, hU⟩ := exists_dense_filter E (fun e (U : Finset ι) => e.1 ∈ U ∧ e.2 ∉ U) 4 (by
    intro e he
    convert hR e he using 1; congr 3)
  refine ⟨U, ?_⟩
  convert hU using 1; congr 3

/-- One globally disjoint selected family followed by a prescribed directed
cut. The two returned shores are subsets of that ONE family. -/
theorem disjointize_directed_pairs {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]
    (S : ι → Finset α) (K μ : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ)
    (E : Finset (ι × ι))
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ Disjoint (S e.1) (S e.2)) :
    ∃ A U V : Finset ι,
      (A : Set ι).Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      U ∪ V = A ∧ Disjoint U V ∧
      E.card ≤ (4 * 2 ^ (2 * (K * (μ-1)) + 2)) *
        (E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ V)).card := by
  obtain ⟨A, hA, hretain⟩ := disjointize_pairs S K μ hK hμ E hE
  let EA := E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)
  obtain ⟨cut, hcut⟩ := directed_cut EA (fun e he => (hE e (mem_filter.mp he).1).1)
  have hfilter : EA.filter (fun e => e.1 ∈ cut ∧ e.2 ∉ cut) =
      E.filter (fun e => e.1 ∈ A ∩ cut ∧ e.2 ∈ A \ cut) := by
    ext e
    simp only [EA, mem_filter, mem_inter, mem_sdiff]
    tauto
  have hb := hretain.trans (Nat.mul_le_mul_left (2 ^ (2 * (K * (μ-1)) + 2)) hcut)
  refine ⟨A, A ∩ cut, A \ cut, hA, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2)
  · rw [hfilter] at hb
    simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hb


end
end Cleanup
