import Submission.Cu.DiagramRank

/-! Minimizing the maximal rank over countable bases and selecting disjoint states. -/

noncomputable section
namespace Erdos104.Cu.Extract

variable {K ι : Type} [Field K] [CharZero K] [DecidableEq ι]
variable {t : Table K ι} {m : Marks ι} {k : Subfield K} {d : ℕ}

/-- A base over which the rank bound is sharp even after countable extensions. -/
structure Bounds (t : Table K ι) (m : Marks ι) (k : Subfield K) (d : ℕ) : Prop where
  small : Countable k
  pres : Preserves t.st k
  base : Set.range (state t m ∅) ⊆ k
  upper : ∀ I, clean m I → dim k (state t m I) ≤ d
  pos : 0 < d
  lower : ∀ l : Subfield K, Countable l → ∃ I, clean m I ∧ d ≤ dim l (state t m I)

private theorem positive [Uncountable ι] (small : Countable k)
    (up : ∀ I, clean m I → dim k (state t m I) ≤ d) : 0 < d := by
  obtain ⟨L,hL,hs⟩ := safe_set t k
  obtain ⟨a,ha⟩ : ∃ a, a ∉ L ∪ Set.range m := by
    by_contra! h
    exact Set.not_countable_univ ((hL.union (Set.countable_range m)).mono fun x _ ↦ h x)
  have hi : clean m {a} := by
    intro i h
    exact ha (.inr ⟨i,Finset.mem_singleton.mp h⟩)
  have ga : generic k (t.A (tag m {a} 0)) := by
    by_contra h
    exact ha (.inl (hs.A _ h (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))))
  apply lt_of_lt_of_le _ (up _ hi)
  by_contra! h
  have he : values k (state t m {a}) = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  apply ga.1
  apply (alg_iff_der _ _).mpr
  intro D hD
  exact congrFun (LinearMap.congr_fun he ⟨D,hD⟩) (.inl 0,true)

/-- Start with a countable field attaining the least possible upper bound, then
adjoin the empty state and close under the involution. Ranks can only decrease. -/
theorem bounds_exist [Uncountable ι] (t : Table K ι) (m : Marks ι) :
    ∃ k d, Bounds t m k d := by
  classical
  let P (n : ℕ) := ∃ k : Subfield K, Countable k ∧ ∀ I, clean m I → dim k (state t m I) ≤ n
  have ex : ∃ n, P n := by
    exact ⟨Fintype.card Slot, Subfield.closure ∅, small_closure Set.countable_empty,
      fun _ _ ↦ dim_bound _ _⟩
  let d := Nat.find ex
  obtain ⟨b,hb,hu⟩ : P d := Nat.find_spec ex
  have h : (b : Set K).Countable := Set.countable_coe_iff.mp hb
  obtain ⟨k,hk,hsub,hpr⟩ := stable_hull t.invol (h.union (Set.countable_range (state t m ∅)))
  have le : b ≤ k := fun _ hx ↦ hsub (.inl hx)
  have up (I) (hi : clean m I) := (dim_mono le (state t m I)).trans (hu I hi)
  have pos := positive hk up
  refine ⟨k,d,hk,hpr,fun _ hx ↦ hsub (.inr hx),up,pos,?_⟩
  intro l hl
  by_contra! hn
  have hd : P (d-1) := ⟨l,hl,fun I hi ↦ Nat.le_pred_of_lt (hn I hi)⟩
  have : d ≤ d - 1 := Nat.find_min' ex hd
  omega

omit [CharZero K] in
/-- Adjoin all states supported on a countable forbidden set. This also includes
the empty state, so the triangle may be used over the enlarged field. -/
private theorem cover (t : Table K ι) (m : Marks ι) (l : Subfield K) [Countable l]
    {L : Set ι} (hL : L.Countable) :
    ∃ w : Subfield K, Countable w ∧ l ≤ w ∧
      ∀ I : Finset ι, (I : Set ι) ⊆ L → Set.range (state t m I) ⊆ w := by
  let U := {I : Finset ι | (I : Set ι) ⊆ L}
  have hU : U.Countable := by
    apply ((Set.countable_ofPred_finite_subset hL).preimage Finset.coe_injective).mono
    exact fun I hi ↦ ⟨I.finite_toSet,hi⟩
  let S := ⋃ I ∈ U, Set.range (state t m I)
  have hS : S.Countable := hU.biUnion fun I _ ↦ Set.countable_range (state t m I)
  refine ⟨Adj l S, Orbit.countableAdj hS, fun _ hx ↦ Orbit.mem_k hx, ?_⟩
  exact fun I hi _ hx ↦ Orbit.mem_s (Set.mem_iUnion₂.mpr ⟨I,hi,hx⟩)

/-- Choose a full rank state even with a prescribed countable set of indices
excluded. Remove the forbidden part of an optimizer; this part has rank zero over
`w`, so the forward implication of the triangle shows there is no rank loss. -/
theorem pick (b : Bounds t m k d) (l : Subfield K) [Countable l] {L : Set ι} (hL : L.Countable) :
    ∃ I : Finset ι, clean m I ∧ d ≤ dim l (state t m I) ∧ I.Nonempty ∧ ∀ a ∈ I, a ∉ L := by
  classical
  obtain ⟨w,hw,hl,hsub⟩ := cover t m l hL
  obtain ⟨I,hi,hd⟩ := b.lower w hw
  let J := I.filter (· ∈ L)
  have hj : J ⊆ I := Finset.filter_subset _ _
  have hjL : (J : Set ι) ⊆ L := fun _ h ↦ (Finset.mem_filter.mp h).2
  have hJ : clean m J := fun i h ↦ hi i (hj h)
  have hR : clean m (I \ J) := fun i h ↦ hi i (Finset.mem_sdiff.mp h).1
  have dis : Disjoint J (I \ J) :=
    Finset.disjoint_left.mpr fun _ ha h ↦ (Finset.mem_sdiff.mp h).2 ha
  have h0 := hsub ∅ (by simp)
  have hdim : d ≤ dim w (state t m (I \ J)) := by
    refine hd.trans (dim_le_of_kill ?_)
    intro D hw' hR'
    have hJ' : still t m J D := still_iff.mpr fun i ↦ hw' _ (hsub J hjL (Set.mem_range_self i))
    have h := (triangle hJ hR dis (still_zero h0 hw')).1 hJ' (still_iff.mpr hR')
    rw [Finset.union_sdiff_of_subset hj] at h
    exact still_iff.mp h
  refine ⟨I \ J, hR, hdim.trans (dim_mono hl _), Finset.nonempty_iff_ne_empty.mpr ?_, ?_⟩
  · intro he
    rw [he, dim_zero h0] at hdim
    exact (not_lt_of_ge hdim) b.pos
  · intro a ha hx
    have h := Finset.mem_sdiff.mp ha
    exact h.2 (Finset.mem_filter.mpr ⟨h.1,hx⟩)

variable {I J H : Finset ι}

def Grid (t : Table K ι) (m : Marks ι) (k : Subfield K) (I J H : Finset ι) :=
  Cube k (fieldOf k t m I) (fieldOf k t m J) (fieldOf k t m H)
    (fieldOf k t m (I ∪ J)) (fieldOf k t m (I ∪ H)) (fieldOf k t m (J ∪ H))
    (fieldOf k t m (I ∪ J ∪ H))

theorem grid_of_selection (b : Bounds t m k d) (hi : clean m I) (hj : clean m J) (hh : clean m H)
    (hd : Disjoint I J) (he : Disjoint (I ∪ J) H)
    (hx : d ≤ dim k (state t m I)) (hy : d ≤ dim (fieldOf k t m I) (state t m J))
    (l : Subfield K) (xl : fieldOf k t m I ≤ l) (yl : fieldOf k t m J ≤ l)
    (hz : d ≤ dim l (state t m H)) : Grid t m k I J H := by
  have kl : k ≤ l := le_trans le_piece xl
  have kx : k ≤ fieldOf k t m I := le_piece
  obtain ⟨di,dj⟩ := Finset.disjoint_union_left.mp he
  have vy := tri_fields b.base (clean_union hi hh) hj (Finset.disjoint_union_left.mpr ⟨hd,dj.symm⟩)
  have wx := tri_fields b.base (clean_union hj hh) hi (Finset.disjoint_union_left.mpr ⟨hd.symm,di.symm⟩)
  rw [Finset.union_right_comm I H J] at vy
  rw [Finset.union_right_comm J H I, Finset.union_comm J I] at wx
  exact cube_of_ranks (tri_fields b.base hi hj hd) (tri_fields b.base hi hh di)
    (tri_fields b.base hj hh dj) (tri_fields b.base (clean_union hi hj) hh he) vy wx
    hx (hy.trans (dim_mono kx _)) (hz.trans (dim_mono kl _))
    (b.upper _ (clean_union hi hj)) (b.upper _ (clean_union hi hh)) (b.upper _ (clean_union hj hh))
    (b.upper _ (clean_union (clean_union hi hj) hh)) xl yl
    (separate_of_dim kx ((b.upper _ hj).trans hy)) (separate_of_dim kl ((b.upper _ hh).trans hz))

/-- Select the axes in order. The first two axes also avoid the exceptional
indices for nongeneric cells. -/
theorem select (b : Bounds t m k d) {L : Set ι} (hL : L.Countable) :
    ∃ I J H : Finset ι, clean m I ∧ clean m J ∧ Disjoint I J ∧
      ¬ (I : Set ι) ⊆ L ∧ ¬ (J : Set ι) ⊆ L ∧ Grid t m k I J H := by
  have : Countable k := b.small
  obtain ⟨I,hi,hx,⟨a,ha⟩,hI⟩ := pick b k hL
  let X := fieldOf k t m I
  have : Countable X := small_piece _ _
  obtain ⟨J,hj,hy,⟨c,hc⟩,hJ⟩ := pick b X (hL.union I.countable_toSet)
  have hd : Disjoint I J := Finset.disjoint_right.mpr fun _ h g ↦ hJ _ h (.inr g)
  let Y := fieldOf k t m J
  let l := Adj X (Y : Set K)
  have : Countable l := Orbit.countableAdj (Set.countable_coe_iff.mp (small_piece k (state t m J)))
  obtain ⟨H,hh,hz,_,hH⟩ := pick b l (I ∪ J).countable_toSet
  have he : Disjoint (I ∪ J) H := Finset.disjoint_right.mpr fun _ h ↦ hH _ h
  exact ⟨I,J,H,hi,hj,hd,fun g ↦ hI a ha (g ha),fun g ↦ hJ c hc (.inl (g hc)),
    grid_of_selection b hi hj hh hd he hx hy l (fun _ h ↦ Orbit.mem_k h)
      (fun _ h ↦ Orbit.mem_s h) hz⟩

end Erdos104.Cu.Extract
