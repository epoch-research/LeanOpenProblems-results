import Submission.Upper.MarkDefs

/-! # Colouring original rows by all free hubs of a flower

The colour describes the entire set of unpinned hubs in a single through-flower.
In particular, every hub of the interval outside the colour is pinned in that
same flower. No connectivity of the colour is required.
-/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch

variable {h k : ℕ} {a : Hubs h → ℕ} {V : Type} {G : SimpleGraph V}

/-- The short at the source is pinned. If an internal arm position were pinned
as well, short-path closure would pin the intervening source. This works at
*every* free source, not just in a chosen component. -/
private theorem private_free_of_sources {R I : Type*} {J : SimpleGraph R}
    (D : Shape J I k) {fixed : R → Prop} (closed : PinClosed J D.roles k fixed)
    (root : ∀ r ∈ D.roots, fixed r) {H : Finset R} (free : ∀ r ∈ H, ¬fixed r) :
    ∀ r, D.Private H r → ¬fixed r := by
  rintro r (hr | ⟨l,hl,m,-,hm,rfl⟩)
  · exact free r hr
  · intro hp
    let p := D.arm l
    let x := D.short (p.get 0)
    let q := p.prepend x (D.short_edge _ (D.arm_src l)) (D.fresh_short l)
    let u := q.slice 0 (m+1) (by omega)
    have hstart : u.get 0 = x := by simp [u,q]
    have hsucc {j : ℕ} (hj : j ≤ m) : u.get (j+1) = p.get j := by
      simp [u,q,hj,show j ≤ k by omega]
    apply free _ hl
    rw [← hsucc (Nat.zero_le m)]
    apply closed (m+1) (by omega) u _ _ _ 1 (by omega)
    · rintro (_ | j) hj
      · rw [hstart]; exact D.short_role _ (D.arm_src l)
      · rw [hsucc (by omega)]; exact D.arm_role _ _ (by omega)
    · rw [hstart]; exact root _ (D.short_root _ (D.arm_src l))
    · rwa [hsucc le_rfl]

private theorem bin_subset {I K : Type*} (O : Finset I) (key : I → K) (b : K) :
    binAt O key b ⊆ O := by
  classical exact filter_subset ..

/-- Classify this flower through this original row. The usual shape resolution
witnesses that at least one hub is free; we retain *all* the free hubs. -/
private theorem petals_of_through (B : Interval h) (hk : 2 ≤ k)
    {O : Finset (Interval.Row a k G)} {f : Interval.Row a k G} {s P : ℕ}
    (typed : TypedOn O (fun g ↦ ⇑g)) (light : Light (template a k) G k s f)
    (hs : s ≤ P) (htwo : 2 ≤ P)
    (through : Through (binAt O (B.rowKey hk) (B.rowKey hk f))
      (support (B.roles hk) (fun g : Interval.Row a k G ↦ ⇑g)) P f) :
    ∃ C ⊆ B.inside, C.Nonempty ∧ Petals B hk C O f P := by
  classical
  let val (g : Interval.Row a k G) := ⇑g
  obtain ⟨S,hS,hf,hP,flower⟩ := through
  have hO : S ⊆ O := hS.trans (bin_subset ..)
  have ty : TypedOn S val := fun _ hi _ hj _ _ he ↦ typed (hO hi) (hO hj) he
  have closed : PinClosed (B.graph hk) (B.roles hk) k (Pinned S val) :=
    pinClosed_of_light ty flower (fun g _ _ _ e ↦ g.toHom.map_adj (B.physical hk e)) hf
      (light.restrict_graph (B.physical hk)) (hs.trans hP)
  have root : ∀ r ∈ (B.shape hk).roots, Pinned S val r :=
    fun _ hr i hi j hj ↦ B.roots_pinned hk O _ hr i (hS hi) j (hS hj)
  obtain ⟨H,res⟩ := (B.shape hk).resolve closed root (exists_unpinned flower (by omega))
  obtain ⟨r,hr⟩ := res.nonempty
  obtain ⟨i,hi,rfl⟩ := B.mem_hubs.mp (res.hubs hr)
  let C := B.inside.filter fun j ↦ ¬Pinned S val (hub j)
  have hiC : i ∈ C := mem_filter.mpr ⟨hi,res.private_free _ (Or.inl hr)⟩
  refine ⟨C,filter_subset ..,⟨i,hiC⟩,S,hS,hf,hP,flower,?_,?_⟩
  · intro j hj hout
    by_contra hfree
    exact hout (mem_filter.mpr ⟨hj,hfree⟩)
  · apply private_free_of_sources _ closed root
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hj).2

-- The bin keys are functions on a finite domain, with a computable equality
-- test in the interval counts; `uniform_through` uses classical equality.
private theorem image_choice {I K : Type*} [d : DecidableEq K] (A : Finset I) (key : I → K) :
    @Finset.image _ _ (fun x y ↦ Classical.propDecidable (x = y)) key A = A.image key :=
  congrArg (fun e : DecidableEq K ↦ @Finset.image _ _ e key A) (Subsingleton.elim _ _)

open Classical in
/-- After paying for the non-through rows and the powerset of hub colours,
the same nonempty colour works through each retained original individually. -/
theorem uniform_petals (B : Interval h) (hk : 2 ≤ k) (O : Finset (Interval.Row a k G))
    (s P q : ℕ) (typed : TypedOn O (fun g ↦ ⇑g))
    (light : ∀ g ∈ O, Light (template a k) G k s g) (hs : s ≤ P) (htwo : 2 ≤ P)
    (large : (O.image (B.rowKey hk)).card *
      (flowerCost P (B.roles (a:=a) hk).card * B.maxMult hk O) + 2^(h+1)*q < O.card) :
    ∃ C ⊆ B.inside, C.Nonempty ∧ ∃ A' ⊆ O, q < A'.card ∧ ∀ f ∈ A', Petals B hk C O f P := by
  classical
  let colors := (univ : Finset (Hubs h)).powerset
  let good (f : Interval.Row a k G) (C : Finset (Hubs h)) :=
    C ⊆ B.inside ∧ C.Nonempty ∧ Petals B hk C O f P
  have cardColors : colors.card = 2^(h+1) := by simp [colors,Hubs]
  obtain ⟨C,_,hq⟩ := uniform_through O (B.rowKey hk)
    (support (B.roles hk) (fun g : Interval.Row a k G ↦ ⇑g)) (B.roles (a:=a) hk).card P
    (B.maxMult hk O) q colors good (fun _ hi ↦ support_card typed _ hi)
    (fun b img ↦ B.mult_le_max hk O b img) (fun f hf flower ↦ by
      obtain ⟨C,hC,hn,petals⟩ := petals_of_through B hk typed (light f hf) hs htwo flower
      exact ⟨C,mem_powerset.mpr (subset_univ _),hC,hn,petals⟩)
    (by rw [cardColors,image_choice O (B.rowKey hk)]; exact large)
  let _ : DecidablePred (fun i ↦ good i C) := fun _ ↦ Classical.propDecidable _
  obtain ⟨f,hf⟩ := card_pos.mp ((Nat.zero_le q).trans_lt hq)
  have gf : good f C := (mem_filter.mp hf).2
  exact ⟨C,gf.1,gf.2.1,_,filter_subset ..,hq,fun _ hi ↦ (mem_filter.mp hi).2.2.2⟩

end Erdos571.Hub.Mark
