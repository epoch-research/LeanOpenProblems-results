import Submission.TwinBranch

/-! # Plane partition: TwinPartitionVisits -/
noncomputable section
attribute [local instance low] Classical.propDecidable
open Erdos104.TwinPlane Erdos104.TwinBranch MvPolynomial Set
open scoped BigOperators
namespace Erdos104.TwinPartitionVisits
private lemma graph_image {ι α β U V : Type*} [DecidableEq α] [DecidableEq U] [DecidableEq V]
    (E : Finset ι) (a : ι → α) (b : ι → β) (L : α → U) (R : β → V)
    (g : α → β) (he : ∀ e ∈ E, b e = g (a e)) :
    E.image (fun e => (L (a e), R (b e))) = (E.image a).image (fun x => (L x, R (g x))) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro e h
  exact Prod.ext rfl (congrArg R (he e h))
private lemma four_charge {ι α δ : Type*} [DecidableEq δ] (Z : Finset α) (E : Finset ι)
    (site : ι → α) (box : ι → δ) (read : α → Bool × Bool → δ) (hs : ∀ e ∈ E, site e ∈ Z)
    (decode : ∀ e ∈ E, ∃ k, box e = read (site e) k) :
    (E.image box).card ≤ 4 * Z.card := by
  let T := Z ×ˢ (Finset.univ : Finset (Bool × Bool))
  apply (Finset.card_le_card_of_surjOn (s := T) (fun p => read p.1 p.2) ?_).trans
  · simp [T, Nat.mul_comm]
  · rintro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, hk⟩ := decode e he
    exact ⟨(site e, k), Finset.mem_product.mpr ⟨hs e he, Finset.mem_univ _⟩, hk.symm⟩
private lemma cell_charge {ι α δ : Type*} [Nonempty α] [DecidableEq δ] (E : Finset ι)
    (site : ι → α) (box : ι → δ) (C : α → Set α) (cells : (Set.range C).Finite)
    (point : ∀ x, x ∈ C x) (read : α → δ)
    (decode : ∀ e ∈ E, ∀ z ∈ C (site e), read z = box e) :
    (E.image box).card ≤ (Set.range C).ncard := by
  let rep (s : Set α) : α := Classical.epsilon (· ∈ s)
  have hr (x : α) : rep (C x) ∈ C x := Classical.epsilon_spec ⟨x, point x⟩
  rw [Set.ncard_eq_toFinset_card _ cells]
  apply Finset.card_le_card_of_surjOn (fun s => read (rep s))
  rintro u hu
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨C (site e), cells.mem_toFinset.mpr ⟨site e, rfl⟩, decode e he _ (hr _)⟩
variable {ι I J U V : Type*}
def OnSheet (E : Finset ι) (a b : ι → Plane) (c c' : Plane) (k : Branch) : Prop :=
  ∀ e ∈ E, Admitted c c' k (a e) ∧ b e = g c c' k (a e)
def ProperEdges (E : Finset ι) (a b : ι → Plane) (c c' : Plane) : Prop :=
  ∀ e ∈ E, ∃ k, Admitted c c' k (a e) ∧ b e = g c c' k (a e)
theorem ProperEdges.reverse {E : Finset ι} {a b : ι → Plane} {c c' : Plane}
    (h : ProperEdges E a b c c') : ProperEdges E b a c c' := by
  intro e he
  obtain ⟨k, hk, hbe⟩ := h e he
  rw [hbe]
  exact reverse_branch hk
theorem visits {δ : Type*} [DecidableEq δ] (E : Finset ι) (a b : ι → Plane)
    (c c' : Plane) (link : ProperEdges E a b c c') (name : ι → δ) (cost : Branch → ℕ)
    (one : ∀ k (T : Finset ι), T ⊆ E → OnSheet T a b c c' k → (T.image name).card ≤ cost k) :
    (E.image name).card ≤ ∑ k, cost k := by
  let T (k : Branch) := E.filter (fun e => Admitted c c' k (a e) ∧ b e = g c c' k (a e))
  have cover : E.image name ⊆ Finset.univ.biUnion (fun k => (T k).image name) := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k, hk⟩ := link e he
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨he, hk⟩ : e ∈ T k)⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum
    (fun k _ => one k (T k) (Finset.filter_subset ..) (fun _ he => (Finset.mem_filter.mp he).2))))
private theorem word_eq_of_mem {H : Type*} {P : H → PlanePoly} {x z : Plane}
    (h : z ∈ cell (obs P) x) : word (obs P) z = word (obs P) x :=
  (connectedComponentIn_subset {y | word (obs P) y = word (obs P) x} x) h
theorem regular_cell_of_tests {PA : I → PlanePoly} {F : PlanePoly}
    (hF : F ∈ range PA) (hD : pderiv 1 F ∈ range PA) {x : Plane}
    (hx : eval x F = 0 ∧ eval x (pderiv 1 F) ≠ 0) :
    ∀ z ∈ cell (obs PA) x, eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0 := by
  obtain ⟨i, hi⟩ := hF
  obtain ⟨j, hj⟩ := hD
  intro z hz
  have hw := word_eq_of_mem hz
  have hs (p : I) : eval z (PA p) = 0 ↔ eval x (PA p) = 0 := by
    have H : word (obs PA) z p = 0 ↔ word (obs PA) x p = 0 := by rw [hw]
    simpa only [word, obs, sign_eq_zero_iff] using H
  simpa only [hi, hj] using And.intro ((hs i).mpr (hi ▸ hx.1)) ((hs j).not.mpr (hj ▸ hx.2))
section Sheets
variable [Fintype I] [Fintype J]
abbrev branchBound (c c' : Plane) (k : Branch) (PA : I → PlanePoly) (PB : J → PlanePoly) :=
  (8 * (∑ j, (master c c' k PA PB j).totalDegree) + 9)^2
variable {PA : I → PlanePoly} {PB : J → PlanePoly} {A B : Finset Plane}
variable {L : Plane → U} {R : Plane → V} [DecidableEq U] [DecidableEq V]
theorem regular_regular (MA : Unary A PA L) (MB : Unary B PB R) (E : Finset ι)
    (a b : ι → Plane) (F : PlanePoly) (c c' : Plane) (k : Branch)
    (sa : ∀ e ∈ E, a e ∈ A) (sb : ∀ e ∈ E, b e ∈ B) (link : OnSheet E a b c c' k)
    (reg : ∀ e ∈ E, ∀ z ∈ cell (obs PA) (a e), eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0) :
    (E.image (fun e => (L (a e), R (b e)))).card ≤
      branchBound c c' k PA PB + 2*(MA.cuts.card + 4*MB.cuts.card) := by
  rw [graph_image E a b L R (g c c' k) (fun e he => (link e he).2)]
  refine visits_master MA MB _ F c c' k (Finset.image_subset_iff.mpr sa) ?_ ?_ ?_
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rw [← (link e he).2]
    exact sb e he
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (link e he).1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact reg e he
theorem regular_strict (MA : Unary A PA L) (PB : J → PlanePoly) (E : Finset ι)
    (a b : ι → Plane) (F : PlanePoly) (c c' : Plane) (k : Branch)
    (sa : ∀ e ∈ E, a e ∈ A) (link : OnSheet E a b c c' k)
    (reg : ∀ e ∈ E, ∀ z ∈ cell (obs PA) (a e), eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0) :
    (E.image (fun e => (L (a e), word (obs PB) (b e)))).card ≤
      branchBound c c' k PA PB + 2*MA.cuts.card := by
  simpa only [word_unary, Finset.card_empty, Nat.mul_zero, Nat.add_zero] using
    regular_regular MA (word_unary (E.image b) PB) E a b F c c' k sa
      (fun e he => Finset.mem_image_of_mem b he) link reg
theorem strict_strict (PA : I → PlanePoly) (PB : J → PlanePoly) (E : Finset ι)
    (a b : ι → Plane) (c c' : Plane) (k : Branch) (link : OnSheet E a b c c' k) :
    (E.image (fun e => (word (obs PA) (a e), word (obs PB) (b e)))).card ≤
      branchBound c c' k PA PB := by
  let M := master c c' k PA PB
  obtain ⟨hfin, hcard⟩ := plane_components M
  refine (cell_charge E a _ (cell (obs M)) hfin (mem_cell _) (fun z =>
    (word (obs PA) z, word (obs PB) (g c c' k z))) ?_).trans hcard
  intro e he z hz
  have dec := master_congr c c' k PA PB (word_eq_of_mem hz)
  exact Prod.ext dec.2.1 (dec.2.2.1.trans (congrArg (word (obs PB)) (link e he).2.symm))
theorem strict_regular (MB : Unary B PB R) (PA : I → PlanePoly) (E : Finset ι)
    (a b : ι → Plane) (G : PlanePoly) (c c' : Plane) (sb : ∀ e ∈ E, b e ∈ B)
    (link : ProperEdges E a b c c')
    (reg : ∀ e ∈ E, ∀ z ∈ cell (obs PB) (b e), eval z G = 0 ∧ eval z (pderiv 1 G) ≠ 0) :
    (E.image (fun e => (word (obs PA) (a e), R (b e)))).card ≤
      ∑ k, (branchBound c c' k PB PA + 2*MB.cuts.card) := by
  let name e := (R (b e), word (obs PA) (a e))
  have eq : (E.image name).image Prod.swap = E.image (fun e => (word (obs PA) (a e), R (b e))) := by
    rw [Finset.image_image]; rfl
  rw [← eq, Finset.card_image_of_injective _ Prod.swap_injective]
  apply visits E b a c c' link.reverse name
  intro k T sub h
  exact regular_strict MB PA T b a G c c' k (fun e he => sb e (sub he)) h (fun e he => reg e (sub he))
end Sheets
section Singular
variable [DecidableEq U] [DecidableEq V]
theorem singular_source (Z : Finset Plane) (E : Finset ι) (a b : ι → Plane)
    (L : Plane → U) (R : Plane → V) (c c' : Plane) (hz : ∀ e ∈ E, a e ∈ Z)
    (h : ProperEdges E a b c c') : (E.image (fun e => (L (a e), R (b e)))).card ≤ 4 * Z.card := by
  refine four_charge Z E a _ (fun x k => (L x, R (g c c' k x))) hz ?_
  intro e he
  obtain ⟨k, _, hk⟩ := h e he
  exact ⟨k, Prod.ext rfl (congrArg R hk)⟩
theorem singular_target (Z : Finset Plane) (E : Finset ι) (a b : ι → Plane)
    (L : Plane → U) (R : Plane → V) (c c' : Plane) (hz : ∀ e ∈ E, b e ∈ Z)
    (h : ProperEdges E a b c c') : (E.image (fun e => (L (a e), R (b e)))).card ≤ 4 * Z.card := by
  refine four_charge Z E b _ (fun y k => (L (g c c' k y), R y)) hz ?_
  intro e he
  obtain ⟨k, _, hk⟩ := h.reverse e he
  exact ⟨k, Prod.ext (congrArg L hk) rfl⟩
end Singular
end Erdos104.TwinPartitionVisits
