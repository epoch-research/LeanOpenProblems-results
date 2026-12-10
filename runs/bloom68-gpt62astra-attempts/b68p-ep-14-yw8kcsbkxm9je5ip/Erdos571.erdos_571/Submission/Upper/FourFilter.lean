import Submission.Upper.FourFilterBoard

/-! # Filtering before pruning

A neighbor `y` is tested against the entire two-step reach from `b`. Light
paths removed by this test can be charged per ordered edge `(b,y)`, since
at a fixed third end `x` and internal hit `b` there are at most `L²` paths.
Thus the overlap obstruction applies to a filter whose cost does not depend
on the later retained packing size. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Bounce Pool Hub

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
set_option maxHeartbeats 700000 in
/-- At fixed proper-light and tolerance cutoffs this returns uniform crossing
and exception budgets *for all later raw-rich cutoffs*. -/
theorem filter_before {h t : ℕ} (a : Hubs h → ℕ) {cut : ℕ → ℕ} {L : ℕ} (bd : Counts cut 2 L) (A : ℕ) :
    ∃ B s₀ : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s D : ℕ},
      s₀ ≤ s → (∀ v, G.degree v ≤ D) → (Alg.cleanPower (template a 4) t).Free G →
      ∀ F : Finset (Path G), (∀ p ∈ F, RichEnds G 3 s (leaf p) (pivot p)) → (∀ p ∈ F, LightTo cut 2 p) →
      ∃ U E : V → Finset V, (∀ b, (E b).card ≤ B) ∧ (∀ b z, z ∉ E b → (nbr (U b) G.Adj z).card ≤ B) ∧
        A*(F.filter fun p ↦ leaf p ∉ U (ray p)).card ≤ Fintype.card V*D^3 := by
  classical
  let C := A*(L*L)
  obtain ⟨B,s₀,board⟩ := obstruction (t := t) a C
  refine ⟨B,s₀,?_⟩
  intro V _ G _ s D hs deg free F raw light
  let X (b : V) := reach G 2 b
  let R := RichEnds G 3 s
  let U (b : V) := (G.neighborFinset b).filter fun y ↦ D^2 < C*(nbr (X b) R y).card
  have ok (b : V) := board hs deg free (U b) (X b) (reach_le deg ..) (fun _ hy ↦ (mem_filter.mp hy).2)
  choose E size cross using ok
  refine ⟨U,E,size,cross,?_⟩
  let bad := F.filter fun p ↦ leaf p ∉ U (ray p)
  let key (p : Path G) : Σ _ : V, V := ⟨ray p,leaf p⟩
  let K := univ.sigma fun b ↦ G.neighborFinset b
  have maps (p : Path G) (_ : p ∈ bad) : key p ∈ K := mem_sigma.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mpr (leaf_adj p).symm⟩
  have fiber (k : Σ _ : V, V) (hk : k ∈ K) : A*(binAt bad key k).card ≤ D^2 := by
    let H := binAt bad key k
    have read {p : Path G} (hp : p ∈ H) : p ∈ F ∧ leaf p ∉ U (ray p) ∧ ray p = k.1 ∧ leaf p = k.2 := by
      simp only [H,binAt,bad,mem_filter] at hp
      exact ⟨hp.1.1,hp.1.2,congrArg Sigma.fst hp.2,congrArg (fun z : Σ _ : V, V ↦ z.2) hp.2⟩
    rcases H.eq_empty_or_nonempty with e | ⟨p,hp⟩
    · change A*H.card ≤ _; simp [e]
    have miss := (read hp).2.1; rw [(read hp).2.2.1,(read hp).2.2.2] at miss
    have small : C*(nbr (X k.1) R k.2).card ≤ D^2 := le_of_not_gt fun he ↦ miss (mem_filter.mpr ⟨(mem_sigma.mp hk).2,he⟩)
    have cnt : H.card ≤ (L*L)*(nbr (X k.1) R k.2).card := by
      apply card_le_mul_card_image_of_maps_to (f := pivot)
      · intro q hq
        obtain ⟨hu,_,hb,hy⟩ := read hq
        refine mem_nbr.mpr ⟨?_,hy ▸ raw q hu⟩
        let z := q.slice 1 2 (by decide)
        have h₀ : z.get 0 = ray q := Segment.get_slice q (a := 1) (m := 2) (by decide : 0 ≤ 2)
        have h₂ : z.get 2 = pivot q := Segment.get_slice q (a := 1) (m := 2) le_rfl
        have eq := get_mem_reach z (i := 2) le_rfl
        rw [h₀,h₂] at eq
        exact hb ▸ eq
      · intro x _
        exact middle_bound bd _ (j := 1) (by decide) (by decide) (fun _ hq ↦ (read (mem_filter.mp hq).1).2.2.2)
          (fun _ hq ↦ (mem_filter.mp hq).2) (fun _ hq ↦ (read (mem_filter.mp hq).1).2.2.1)
          (fun q hq ↦ light q (read (mem_filter.mp hq).1).1)
    exact (Nat.mul_le_mul_left A cnt).trans (by rwa [← Nat.mul_assoc])
  have nK : K.card ≤ Fintype.card V*D := by
    rw [card_sigma]; simpa using sum_le_sum (s := univ) (fun b _ ↦ deg b)
  change A*bad.card ≤ _
  rw [card_eq_sum_card_fiberwise maps,mul_sum]
  simp only [bin_eq] at fiber
  apply (sum_le_sum fiber).trans
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact (Nat.mul_le_mul_right (D^2) nK).trans_eq (by ring)

end Erdos571.Local.Four
