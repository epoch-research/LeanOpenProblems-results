import Submission.Proof.WindowMoviePermutation

/-! Simultaneous order changes on a fixed active roster. The price is the
number of actual ordered colliding pairs at *this* base. -/
namespace Research104.WindowMovie
noncomputable section
open Finset List FiberSweep FiberSweep.Polar MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {A Z : Type*} [Fintype A]

def pairSet (z : A → Z) := (univ : Finset (A×A)).filter (fun e ↦ e.1≠e.2 ∧ z e.1=z e.2)

theorem fiber_bill (z : A → Z) : (∑ k ∈ univ.image z, ((univ.filter fun i ↦ z i=k).card.choose 2)) ≤ (pairSet z).card := by
  let G (k : Z) := univ.filter (fun i ↦ z i=k)
  let T := pairSet z
  have h {k} (a : A) (ha : a∈G k) : (T.filter fun e ↦ e.1=a).card=((G k).erase a).card := by
    apply card_bij (fun e _ ↦ e.2)
    · rintro ⟨i,j⟩ h; obtain ⟨inT,rfl⟩ := mem_filter.mp h; obtain ⟨ne,eq⟩ := (mem_filter.mp inT).2
      exact mem_erase.mpr ⟨Ne.symm ne,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp ha).2⟩⟩
    · intro x hx y hy eq; exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    · intro j hj; obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact ⟨(a,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne.symm,(mem_filter.mp ha).2.trans (mem_filter.mp hj).2.symm⟩,rfl⟩,rfl⟩
  change _≤T.card; rw [card_eq_sum_card_fiberwise (t := univ) (f := Prod.fst) (fun _ _ ↦ mem_univ _),←sum_fiberwise_of_maps_to (s := univ) (g := z) (fun a ha ↦ mem_image_of_mem z ha)]
  apply Finset.sum_le_sum; intro k _; change (G k).card.choose 2 ≤ ∑ a ∈ G k,(T.filter _).card
  calc _ ≤ (G k).card*((G k).card-1) := by rw [Nat.choose_two_right]; exact Nat.div_le_self ..
       _ = _ := by symm; apply (sum_congr rfl (fun a ha ↦ (h a ha).trans (card_erase_of_mem ha))).trans; simp

/-- Description of edges allowing transport through tied names. -/
theorem arc_test {F : P4} {b : ℝ×ℝ} {y : A → ℝ×ℝ} (inj : Function.Injective y) (i j : A) :
    (i,j) ∈ arcs F b y ↔ Linked F b (y i) (y j) ∧ (y i).1<(y j).1 ∧
      ∀ k, Linked F b (y i) (y k) → ¬((y i).1<(y k).1 ∧ (y k).1<(y j).1) := by
  constructor
  · intro e; obtain ⟨ne,⟨N⟩⟩ := (mem_filter.mp e).2; have l : Linked F b (y i) (y j) := Or.inl ⟨N.link⟩
    exact ⟨l,N.link.ordered.lt_of_ne (fun h ↦ ne (inj (l.same_height h))),N.internal⟩
  · rintro ⟨l,lt,no⟩; exact mem_filter.mpr ⟨mem_univ _,fun e ↦ lt.ne (congrArg (fun k ↦ (y k).1) e),
      ⟨⟨(l.resolve_right fun ⟨L⟩ ↦ lt.not_ge L.ordered).some,no⟩⟩⟩

/-- Enough to nominate any of the pairs of names at this one level, all in the
same incoming state. -/
def Captured (z : A → ℝ×ℝ) (w : List A) := w.Nodup ∧ ∀ i, ∃ r : List A, r <:+: w ∧ ∀ j,j ∈ r ↔ z j=z i

theorem contact_step (F : P4) (b₀ b c : ℝ×ℝ) (z y v : A → ℝ×ℝ) (iy : Function.Injective y) (iv : Function.Injective v)
    (rt : ∀ i, eval (frame b₀ (z i).1 (z i).2) F=0) (pos : ∀ i, 0<eval (frame b₀ (z i).1 (z i).2) (pderiv 3 F))
    (sy : ∀ i j, (Linked F b (y i) (y j) ↔ Linked F b₀ (z i) (z j)) ∧ ((z i).1<(z j).1 → (y i).1<(y j).1))
    (sv : ∀ i j, (Linked F c (v i) (v j) ↔ Linked F b₀ (z i) (z j)) ∧ ((z i).1<(z j).1 → (v i).1<(v j).1))
    (w : List A) (nd : w.Nodup) (full : ∀ i,i∈w) (ok : arcs F b y ⊆ edges w) {p : ℝ} (hp : 0≤p) (m : Movie A w) :
    Captured z w ∧ ∃ (w' : List A) (out : Movie A w'), w'.Nodup ∧ (∀ i,i∈w') ∧ arcs F c v ⊆ edges w' ∧
      m.states ⊆ out.states ∧ out.budget p ≤ m.budget p + (pairSet z).card*(3*p) := by
  have blk (i : A) := contact_block y z i iy (rt i) (pos i) (fun i j ↦ (sy i j).1) (fun i j ↦ (sy i j).2) w nd full ok
  have blocks (i : A) : ∃ r : List A, r <:+: w ∧ ∀ j,j∈r ↔ z j=z i := by obtain ⟨r,h,_,e⟩ := blk i; exact ⟨r,h,e⟩
  have same (i j) (eq : z i=z j) : Linked F b₀ (z i) (z j) := by rw [←eq]; exact linked_of_eq (rt i) (pos i)
  obtain ⟨σ,ks,rank⟩ := match_ranks z (fun i ↦ (y i).1) (fun i ↦ (v i).1)
    (fun i j eq h ↦ iy (((sy i j).1.mpr (same i j eq)).same_height h)) (fun i j eq h ↦ iv (((sv i j).1.mpr (same i j eq)).same_height h))
  have lk (i j) : Linked F c (v (σ i)) (v (σ j)) ↔ Linked F b (y i) (y j) := by rw [(sv ..).1,ks,ks,(sy ..).1]
  have cmp (i j) (L : Linked F b (y i) (y j)) : (v (σ i)).1<(v (σ j)).1 ↔ (y i).1<(y j).1 := by
    rcases lt_trichotomy (z i).1 (z j).1 with h|e|h
    · have a := (sy i j).2 h; have b := (sv (σ i) (σ j)).2 (by rwa [ks,ks]); simp [a,b]
    · exact rank i j (((sy ..).1.mp L).same_height e)
    · have a := (sy j i).2 h; have b := (sv (σ j) (σ i)).2 (by rwa [ks,ks]); simp [a.not_gt,b.not_gt]
  have arc (i j) (h : (σ i,σ j) ∈ arcs F c v) : (i,j) ∈ arcs F b y := by
    obtain ⟨L,lt,no⟩ := (arc_test iv ..).mp h; have l := (lk ..).mp L
    refine (arc_test iy ..).mpr ⟨l,(cmp _ _ l).mp lt,?_⟩
    intro k ik mid; exact no (σ k) ((lk ..).mpr ik) ⟨(cmp _ _ ik).mpr mid.1,(cmp _ _ (ik.symm.trans l)).mpr mid.2⟩
  obtain ⟨out,st,cost⟩ := compile_fibers z σ ks w nd full blocks hp m
  refine ⟨⟨nd,blocks⟩,_,out,nd.map σ.injective,fun i ↦ List.mem_map.mpr ⟨σ.symm i,full _,σ.apply_symm_apply _⟩,?_,st,?_⟩
  · rintro ⟨i,j⟩ h; obtain ⟨i,rfl⟩ := σ.surjective i; obtain ⟨j,rfl⟩ := σ.surjective j
    exact (edge_iff ..).mpr ((edge_iff .. |>.mp (ok (arc i j h))).map σ)
  · rw [←sum_mul,←Nat.cast_sum] at cost
    exact cost.trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber_bill z)) (show 0≤3*p by positivity)) _)
end
end Research104.WindowMovie
