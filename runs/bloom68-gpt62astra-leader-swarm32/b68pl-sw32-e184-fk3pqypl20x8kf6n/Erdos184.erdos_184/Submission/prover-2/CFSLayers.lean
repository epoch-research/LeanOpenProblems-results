import FormalConjecturesUtil

/-! # Layers in a cut-expanding graph

Construct the nested neighborhoods from the CFS small-reservoir lemma, with explicit integer
thresholds for the number of neighbors in lower layers and the number of layers.
-/

namespace Erdos184.CFS

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem inter_sum (S T : Finset V) :
    (G.interedges S T).card = ∑ v ∈ S, (T.filter (G.Adj v)).card := by
  simp only [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]

omit [Fintype V] [DecidableEq V] in
private theorem inter_sum' (S T : Finset V) :
    (G.interedges S T).card = ∑ v ∈ T, (S.filter (G.Adj v)).card := by
  simp only [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  exact if_congr (G.adj_comm _ _) rfl rfl

/-- Cut expansion implies the same bound on every vertex degree (for non-singleton vertex set). -/
theorem degree_of_fullCut (s : ℕ) (hn : 1 < Fintype.card V)
    (he : ∀ S : Finset V, s * min S.card (univ \ S).card ≤ (G.interedges S (univ \ S)).card)
    (v : V) : s ≤ (G.neighborFinset v).card := by
  have h := he {v}
  have ht : #((univ : Finset V) \ {v}) = Fintype.card V - 1 := by simp [card_sdiff_of_subset]
  rw [card_singleton, ht, min_eq_left (by omega), Nat.mul_one, inter_sum, sum_singleton] at h
  refine h.trans (card_le_card ?_)
  intro z hz
  exact (G.mem_neighborFinset _ _).2 (mem_filter.mp hz).2

private def addLayer (S : Finset V) (b : ℕ) : Finset V :=
  S ∪ ((univ \ S).filter (fun v ↦ b ≤ (S.filter (G.Adj v)).card))

private theorem addLayer_progress {s b : ℕ} (hb : 0 < b) (hn : 1 < Fintype.card V)
    (hcap : 4*b*Fintype.card V ≤ s*s)
    (he : ∀ S : Finset V, s * min S.card (univ \ S).card ≤ (G.interedges S (univ \ S)).card)
    (S : Finset V) (hs : s ≤ S.card) : addLayer G S b = univ ∨ S.card + b ≤ (addLayer G S b).card := by
  let T := (univ : Finset V) \ S
  let n := Fintype.card V
  let f (z : V) := (S.filter (G.Adj z)).card
  let P (z : V) := b ≤ f z
  let M : Finset V := T.filter P
  have hSn : S.card ≤ n := card_le_univ _
  have hTn : T.card ≤ n := card_le_univ _
  have hgn : s ≤ n := hs.trans hSn
  have hb4 : 4*b ≤ s := Nat.le_of_mul_le_mul_right (hcap.trans (Nat.mul_le_mul_left _ hgn)) (by omega)
  change S ∪ M = univ ∨ S.card + b ≤ (S ∪ M).card
  by_cases hsmall : 2*T.card < s
  · left
    have hall (v : V) : b ≤ f v := by
      have hnear : G.neighborFinset v ⊆ S.filter (G.Adj v) ∪ T := by
        intro z hz
        by_cases h : z ∈ S
        · exact mem_union_left _ (mem_filter.mpr ⟨h, (G.mem_neighborFinset _ _).1 hz⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have H := (degree_of_fullCut G s hn he v).trans ((card_le_card hnear).trans (Finset.card_union_le _ _))
      change s ≤ f v + T.card at H
      omega
    apply eq_univ_of_forall
    intro v
    by_cases h : v ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h⟩, hall v⟩)
  · right
    have hM : b ≤ M.card := by
      by_contra! hM
      have hcut := he S
      change s * min S.card T.card ≤ (G.interedges S T).card at hcut
      have hcut' : s*s ≤ 2*(G.interedges S T).card := by
        have hh : s ≤ 2*min S.card T.card := by omega
        nlinarith [Nat.mul_le_mul_left s hh]
      have hf (z : V) : f z ≤ n := (Finset.card_filter_le _ _).trans hSn
      have hhi : ∑ z ∈ T.filter P, f z ≤ M.card * n := by
        calc
          _ ≤ ∑ _ ∈ T.filter P, n := Finset.sum_le_sum (fun _ _ ↦ hf _)
          _ = _ := by simp [M]
      have hlo : ∑ z ∈ T.filter (fun z ↦ ¬P z), f z ≤ n*b := by
        calc
          _ ≤ ∑ _ ∈ T.filter (fun z ↦ ¬P z), b := Finset.sum_le_sum (fun z hz ↦ by
            have := (Finset.mem_filter.mp hz).2
            change ¬b ≤ f z at this
            omega)
          _ = (T.filter (fun z ↦ ¬P z)).card*b := by simp
          _ ≤ _ := Nat.mul_le_mul_right b ((Finset.card_filter_le _ _).trans hTn)
      have htot := Finset.sum_filter_add_sum_filter_not T P f
      have heq : (G.interedges S T).card = ∑ z ∈ T, f z := inter_sum' _ _ _
      have hm := Nat.mul_lt_mul_of_pos_right hM (show 0 < n by omega)
      change 4*b*n ≤ s*s at hcap
      nlinarith
    have hd : Disjoint S M := Finset.disjoint_left.mpr fun z hz hz' ↦
      (mem_sdiff.mp (mem_filter.mp hz').1).2 hz
    rw [Finset.card_union_of_disjoint hd]
    omega

/-- For any root of a finite cut-expanding graph there is a bounded-depth integer layering in which
all vertices above level one have at least `b` neighbors in strictly lower layers. Level one
consists of neighbors of the root. -/
theorem exists_levels (s b : ℕ) (hb : 0 < b) (hn : 1 < Fintype.card V)
    (hcap : 4*b*Fintype.card V ≤ s*s)
    (he : ∀ S : Finset V, s * min S.card (univ \ S).card ≤ (G.interedges S (univ \ S)).card)
    (x : V) : ∃ lvl : V → ℕ, lvl x = 0 ∧ (∀ v, lvl v ≤ Fintype.card V/b + 2) ∧
      (∀ v, lvl v = 0 → v = x) ∧ (∀ v, lvl v = 1 → G.Adj x v) ∧
      ∀ v, 2 ≤ lvl v → b ≤ ((G.neighborFinset v).filter (fun z ↦ lvl z < lvl v)).card := by
  let S : ℕ → Finset V := Nat.rec (insert x (G.neighborFinset x)) (fun _ T ↦ addLayer G T b)
  have h0 : S 0 = insert x (G.neighborFinset x) := rfl
  have hstep (i : ℕ) : S (i+1) = addLayer G (S i) b := rfl
  have hsub (i : ℕ) : S i ⊆ S (i+1) := subset_union_left
  have mono : Monotone S := monotone_nat_of_le_succ hsub
  have hsize (i : ℕ) : s ≤ (S i).card := (degree_of_fullCut G s hn he x).trans
    (card_le_card ((subset_insert _ _).trans (mono (Nat.zero_le i))))
  have hbound (i : ℕ) : S i = univ ∨ i*b ≤ (S i).card := by
    induction i with
    | zero => exact Or.inr (by simp)
    | succ i ih =>
      rcases ih with h | h
      · exact Or.inl (univ_subset_iff.mp (h ▸ hsub i))
      · rcases addLayer_progress G hb hn hcap he (S i) (hsize i) with hu | hbig
        · exact Or.inl hu
        · exact Or.inr (by rw [Nat.succ_mul, hstep]; omega)
  let h := Fintype.card V/b + 1
  have hfull : S h = univ := (hbound h).resolve_right (by
    intro hn'
    have := hn'.trans (card_le_univ _)
    have := Nat.lt_mul_div_succ (Fintype.card V) hb
    dsimp [h] at *
    nlinarith)
  have hex (v : V) : ∃i, v ∈ S i := ⟨h, hfull.symm ▸ mem_univ v⟩
  classical
  let dec (v : V) : DecidablePred (fun i : ℕ ↦ v ∈ S i) := fun _ ↦ Classical.propDecidable _
  let first (v : V) := @Nat.find (fun i : ℕ ↦ v ∈ S i) (dec v) (hex v)
  let lvl (v : V) := if v = x then 0 else first v + 1
  have hmem (v : V) : v ∈ S (first v) := @Nat.find_spec (fun i : ℕ ↦ v ∈ S i) (dec v) (hex v)
  have hmin (v : V) (i : ℕ) (hi : v ∈ S i) : first v ≤ i := @Nat.find_min' (fun i : ℕ ↦ v ∈ S i) (dec v) (hex v) i hi
  refine ⟨lvl, by simp [lvl], ?_, ?_, ?_, ?_⟩
  · intro v
    have hh := hmin v h (hfull.symm ▸ mem_univ v)
    dsimp [lvl,h] at *
    split <;> omega
  · intro v hv
    by_contra h
    simp [lvl,h] at hv
  · intro v hv
    by_cases h : v = x
    · simp [lvl,h] at hv
    have hfv : first v = 0 := by simpa [lvl,h] using hv
    have hv0 := hmem v
    rw [hfv,h0,mem_insert] at hv0
    exact (G.mem_neighborFinset _ _).1 (hv0.resolve_left h)
  · intro v hv
    have hvx : v ≠ x := by rintro rfl; simp [lvl] at hv
    have hhpos : 0 < first v := by simp [lvl,hvx] at hv; omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hhpos.ne'
    have hver := hmem v
    rw [hj,hstep,addLayer,mem_union] at hver
    have hhi := hver.resolve_left (by intro h; have := hmin v j h; omega)
    have hg := (Finset.mem_filter.mp hhi).2
    refine hg.trans (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨hzj,hza⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 hza, ?_⟩
    have hm := hmin z j hzj
    simp only [lvl, if_neg hvx,hj]
    split <;> omega

end Erdos184.CFS
