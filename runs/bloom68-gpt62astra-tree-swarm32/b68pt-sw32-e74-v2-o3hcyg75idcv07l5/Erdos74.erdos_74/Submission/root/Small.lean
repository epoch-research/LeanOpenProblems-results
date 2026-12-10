import Submission.Core

/-!
# A small witness for failure of a specified repair

Add the endpoints of the specified deletions to the original centers. Each
vertex in the ball is linked to one of these enlarged centers along at most
`r` undeleted edges. Thus its color is forced by that center's color on a set
of at most `r+1` vertices. For each assignment to the centers, keep the two
such sets leading to a violated edge. Their union witnesses non-bipartiteness
after the specified deletions.
-/
open SimpleGraph
namespace E74

variable {V : Type*}

private def cleanOn (G : SimpleGraph V) (P : Finset V) (E : Finset (Sym2 V)) (c : V → Bool) :=
    ∀ ⦃x y : V⦄, x ∈ P → y ∈ P → G.Adj x y → s(x,y) ∉ E → c x ≠ c y

private theorem clean_mono {G : SimpleGraph V} {P Q : Finset V} {E : Finset (Sym2 V)}
    {c : V → Bool} (hc : cleanOn G Q E c) (h : P ⊆ Q) : cleanOn G P E c :=
  fun _ _ hx hy => hc (h hx) (h hy)

private theorem ball_cert [Fintype V] (G : SimpleGraph V) (S C : Finset V)
    (E : Finset (Sym2 V)) (hS : S ⊆ C) (hE : ∀ x y : V, s(x,y) ∈ E → y ∈ C) (r : ℕ)
    {x : V} (hx : x ∈ ball G S r) : ∃ (P : Finset V) (a : C) (φ : Bool → Bool),
      x ∈ P ∧ P ⊆ ball G S r ∧ P.card ≤ r+1 ∧
        ∀ c, cleanOn G P E c → c x = φ (c a) := by
  classical
  have hbase (s : Finset V) (x : V) (hxC : x ∈ C) (hxs : x ∈ s) (n : ℕ) :
      ∃ (P : Finset V) (a : C) (φ : Bool → Bool), x ∈ P ∧ P ⊆ s ∧ P.card ≤ n+1 ∧
        ∀ c, cleanOn G P E c → c x = φ (c a) := by
    refine ⟨{x}, ⟨x,hxC⟩, id, by simp, by simpa, ?_, by simp⟩
    simp
  induction r generalizing x with
  | zero => exact hbase _ _ (hS hx) hx 0
  | succ r ih =>
    have sub : ball G S r ⊆ ball G S (r+1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hz⟩
    change x ∈ grow G (ball G S r) at hx
    have hx' := (Finset.mem_filter.mp hx).2
    rcases hx' with h | ⟨y, hy, hxy⟩
    · obtain ⟨P, a, φ, h1, h2, h3, h4⟩ := ih h
      exact ⟨P,a,φ,h1, h2.trans sub, by omega, h4⟩
    · by_cases he : s(y,x) ∈ E
      · exact hbase _ _ (hE y x he) hx _
      obtain ⟨P, a, φ, h1, h2, h3, h4⟩ := ih hy
      refine ⟨insert x P, a, fun b => !(φ b), by simp, Finset.insert_subset hx (h2.trans sub), ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro c hc
        have hcol := h4 c (clean_mono hc (Finset.subset_insert _ _))
        have hne := hc (Finset.mem_insert_of_mem h1) (Finset.mem_insert_self ..) hxy he
        change c x = !(φ (c a))
        rw [← hcol]
        cases h0 : c x <;> cases h1 : c y <;> simp_all

/-- An upper bound on the number of vertices needed to witness failure of a fixed patch,
in terms of the number of centers, the radius, and the number of deleted edges. -/
def smallBound (m r d : ℕ) : ℕ := 2 ^ (m + 2 * d) * (2 * (r + 1))

theorem smallBound_mono {m r d m' r' d' : ℕ} (hm : m ≤ m') (hr : r ≤ r') (hd : d ≤ d') :
    smallBound m r d ≤ smallBound m' r' d' := by
  unfold smallBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)

/-- Every failed bipartite patch on a finite ball has a bounded support sub-obstruction. -/
theorem small_of_not_patch [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (r : ℕ) (D : Finset (Sym2 V)) (h : ¬ Patch G (ball G S r) D) :
    ∃ U : Finset V, U ⊆ ball G S r ∧
      U.card ≤ smallBound S.card r D.card ∧ ¬ Patch G U D := by
  classical
  let W := ball G S r
  let C := S ∪ D.biUnion Sym2.toFinset
  have hs : S ⊆ C := Finset.subset_union_left
  have hd (x y : V) (hd : s(x,y) ∈ D) : y ∈ C := by
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨_, hd, by simp⟩
  have hc : C.card ≤ S.card + 2 * D.card := by
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    calc (D.biUnion Sym2.toFinset).card ≤ ∑ e ∈ D, e.toFinset.card := Finset.card_biUnion_le
         _ ≤ ∑ _ ∈ D, 2 := by
            apply Finset.sum_le_sum; intro i hi; rw [Sym2.card_toFinset]; split <;> decide
         _ = _ := by simp [Nat.mul_comm]
  have H (x : W) := ball_cert G S C D hs hd r x.property
  choose P a φ hmem hsub hcard hdet using H
  have H' (σ : C → Bool) : ∃ x y : W, G.Adj (x : V) (y : V) ∧ s((x : V), (y : V)) ∉ D ∧
      φ x (σ (a x)) = φ y (σ (a y)) := by
    by_contra! hn
    apply h
    refine ⟨fun x => if hx : x ∈ W then φ ⟨x,hx⟩ (σ (a ⟨x,hx⟩)) else false, ?_⟩
    intro x y hx hy hxy he
    change x ∈ W at hx
    change y ∈ W at hy
    simpa [hx, hy] using hn ⟨x,hx⟩ ⟨y,hy⟩ hxy he
  choose x y hadj hdel heq using H'
  let B (σ : C → Bool) := P (x σ) ∪ P (y σ)
  let U := Finset.univ.biUnion B
  have hB (σ : C → Bool) : B σ ⊆ U := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hz⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp hz
    exact Finset.union_subset (hsub _) (hsub _) hσ
  · calc U.card ≤ ∑ σ, (B σ).card := Finset.card_biUnion_le
         _ ≤ ∑ _ : C → Bool, 2 * (r+1) := by
           apply Finset.sum_le_sum; intro σ _
           have hxc := hcard (x σ); have hyc := hcard (y σ)
           exact (Finset.card_union_le _ _).trans (by omega)
         _ = 2 ^ C.card * (2 * (r+1)) := by simp
         _ ≤ _ := by unfold smallBound; gcongr; decide
  · rintro ⟨c, hclean⟩
    let σ : C → Bool := fun z => c z
    have hx : P (x σ) ⊆ U := Finset.subset_union_left.trans (hB σ)
    have hy : P (y σ) ⊆ U := Finset.subset_union_right.trans (hB σ)
    have hx' := hdet (x σ) c (clean_mono (show cleanOn G U D c from hclean) hx)
    have hy' := hdet (y σ) c (clean_mono (show cleanOn G U D c from hclean) hy)
    exact (hclean (hx (hmem _)) (hy (hmem _)) (hadj σ) (hdel σ))
      (hx'.trans ((heq σ).trans hy'.symm))

end E74
