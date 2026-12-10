import Submission.Core

/-! ## Bipartite certificates for sets covered by finitely many balls -/

open SimpleGraph
namespace E74.Ann
variable {V : Type*} {G : SimpleGraph V}

def regionProper (G : SimpleGraph V) (R : Set V) (c : V → Bool) :=
  ∀ ⦃x y⦄, x ∈ R → y ∈ R → G.Adj x y → c x ≠ c y

def domBound (s r : ℕ) := (s * 2 * (s * 2)) * ((r + 1) + (r + 1))

private def flip {x y : V} : G.Walk x y → Bool
  | .nil => false
  | .cons _ p => !(flip p)

private theorem along {x y : V} (p : G.Walk x y) (c : V → Bool) (T : Finset V)
    (h : ProperOn G T c) : (∀ w ∈ p.support, w ∈ T) → c x = (flip p ^^ c y) := by
  induction p with
  | nil => simp [flip]
  | @cons x v y hxy p ih =>
    intro hs
    have hs' : ∀ w ∈ p.support, w ∈ T := fun w hw => hs w (List.mem_cons_of_mem _ hw)
    have hvv := h (hs x (List.mem_cons_self)) (hs' v p.start_mem_support) hxy
    rw [Bool.eq_not_of_ne hvv, ih hs', flip, Bool.not_xor]

/-- Short paths to few centers allow the whole region to be colored by sampling two
representative paths for each realized pair of (center, path parity) labels. -/
theorem dominated_color (G : SimpleGraph V) (S : Finset V) (R : Set V) (r : ℕ)
    (dom : ∀ v ∈ R, ∃ s ∈ S, ∃ p : G.Walk v s, p.length ≤ r)
    (localColor : ∀ T : Finset V, T.card ≤ domBound S.card r → ∃ c : V → Bool, ProperOn G T c) :
    ∃ c : V → Bool, regionProper G R c := by
  classical
  have dw (v : R) : ∃ s : S, ∃ p : G.Walk v.val s.val, p.length ≤ r := by
    obtain ⟨s, hs, p, hp⟩ := dom _ v.property
    exact ⟨⟨s, hs⟩, p, hp⟩
  choose center path hlen using dw
  let tag (v : R) : ↥S × Bool := ⟨center v, flip (path v)⟩
  let Lab := ↥S × Bool
  let occurs (i : Lab × Lab) := ∃ x y : R, tag x = i.1 ∧ tag y = i.2 ∧ G.Adj x.val y.val
  let I : Finset (Lab × Lab) := Finset.univ.filter occurs
  have hi (i : I) : occurs i := (Finset.mem_filter.mp i.property).2
  choose X Y hX hY hXY using hi
  let pts (v : R) : Finset V := (path v).support.toFinset
  let samp (i : I) := pts (X i) ∪ pts (Y i)
  let T : Finset V := Finset.univ.biUnion samp
  have hIC : Fintype.card I ≤ S.card * 2 * (S.card * 2) := by
    calc
      Fintype.card I = I.card := Fintype.card_coe _
      _ ≤ Fintype.card (Lab × Lab) := Finset.card_le_univ I
      _ = _ := by simp [Lab]
  have hp (v : R) : (pts v).card ≤ r + 1 := by
    calc
      (pts v).card ≤ (path v).support.length := List.toFinset_card_le _
      _ = (path v).length + 1 := (path v).length_support
      _ ≤ r + 1 := Nat.succ_le_succ (hlen v)
  have hsamp (i : I) : (samp i).card ≤ (r + 1) + (r + 1) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (hp _) (hp _))
  have hT : T.card ≤ domBound S.card r := by
    calc
      T.card ≤ ∑ i, (samp i).card := Finset.card_biUnion_le
      _ ≤ (Fintype.card I) * ((r + 1) + (r + 1)) := (Finset.sum_le_sum (fun i _ => hsamp i)).trans_eq (by simp)
      _ ≤ domBound S.card r := Nat.mul_le_mul_right _ hIC
  obtain ⟨c, hc⟩ := localColor T hT
  let dec (ℓ : Lab) : Bool := ℓ.2 ^^ c ℓ.1.val
  have pathOk (v : R) (hv : pts v ⊆ T) : c v = dec (tag v) :=
    along _ _ _ hc (fun w hw => hv (List.mem_toFinset.mpr hw))
  have sample_ok (i : I) : dec i.val.1 ≠ dec i.val.2 := by
    have hIncl : samp i ⊆ T := Finset.subset_biUnion_of_mem samp (Finset.mem_univ i)
    have lx : pts (X i) ⊆ T := Finset.subset_union_left.trans hIncl
    have ly : pts (Y i) ⊆ T := Finset.subset_union_right.trans hIncl
    rw [← hX i, ← hY i, ← pathOk _ lx, ← pathOk _ ly]
    exact hc (lx (List.mem_toFinset.mpr (path _).start_mem_support))
      (ly (List.mem_toFinset.mpr (path _).start_mem_support)) (hXY i)
  have ok (x y : R) (hxy : G.Adj x y) : dec (tag x) ≠ dec (tag y) := by
    have hm : (tag x, tag y) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, rfl, rfl, hxy⟩
    exact sample_ok ⟨(tag x, tag y), hm⟩
  refine ⟨fun x => if hx : x ∈ R then dec (tag ⟨x, hx⟩) else false, ?_⟩
  intro x y hx hy hxy
  simpa only [hx, hy, dif_pos] using ok ⟨x, hx⟩ ⟨y, hy⟩ hxy

end E74.Ann
