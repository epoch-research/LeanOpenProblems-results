import Submission.Geometry

/-! # From multiscale short-walk deletion bounds to a four-coloring -/

open SimpleGraph Filter

namespace Erdos74

/-- Collect endpoints through stage `i`. The resulting increasing family of centers has
quadratic size because the `i`th exceptional edge set has cost at most `i`. -/
theorem exists_edgeCenters {V : Type*} (E : ℕ → Finset (Sym2 V)) (hE : ∀ i, (E i).card ≤ i) :
    ∃ S : ℕ → Finset V, S 0 = ∅ ∧ (∀ i, S i ⊆ S (i+1)) ∧
      (∀ i {x y : V}, s(x, y) ∈ E i → x ∈ S i) ∧ ∀ i, (S i).card ≤ 2 * (i + 1)^2 := by
  classical
  let C (i : ℕ) := (E i).biUnion Sym2.toFinset
  let S (i : ℕ) := (Finset.range (i+1)).biUnion C
  have h0 : E 0 = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hE 0))
  have hC (i : ℕ) : (C i).card ≤ 2 * i := by
    refine (Finset.card_biUnion_le_card_mul (E i) Sym2.toFinset 2 ?_).trans ?_
    · intro e _
      rw [Sym2.card_toFinset]
      split <;> decide
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (hE i)
  refine ⟨S, by simp [S,C,h0], ?_, ?_, ?_⟩
  · intro i
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ _))
  · intro i x y hxy
    exact Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_biUnion.mpr
      ⟨s(x,y), hxy, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩
  · intro i
    have h := Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) C (2*i) (by
      intro j hj
      exact (hC j).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    exact h.trans (by rw [Finset.card_range]; nlinarith)

/-- A walk length large enough to make balls around all centers at the next stage bipartite. -/
def protectionLength (i : ℕ) : ℕ := (2*(i+1)+1) * 3 ^ (2*(i+2)^2)

lemma protectionLength_unbounded (m : ℕ) : m ≤ protectionLength m := by
  have h : 0 < 3 ^ (2*(m+2)^2) := by positivity
  unfold protectionLength
  have hmul := Nat.mul_le_mul_left (2*(m+1)+1) h
  omega

lemma protectionLength_covers {i c : ℕ} (h : c ≤ 2*(i+2)^2) :
    (2*(i+1)+1) * 3^c ≤ protectionLength i := by
  unfold protectionLength
  gcongr; decide

/-- When every walk is protected up to the prescribed length, the expanding regions
and their exteriors furnish a four-coloring. -/
theorem colorable_of_protected {V : Type*} (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i)
    (hh : ∀ i x (p : (G.deleteEdges (E i)).Walk x x), p.length ≤ protectionLength i → Even p.length) :
    G.Colorable 4 := by
  obtain ⟨S, h0, hs, he, hc⟩ := exists_edgeCenters E hcard
  let U (i : ℕ) := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U, h0]
  · exact fun i _ _ hx hxy => vertexRegion_adj G (hs i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (he i) (hs i)
    apply color_union_balls
    exact fun x p hp => hh i x p (hp.trans (protectionLength_covers (hc (i+1))))
  · apply outsideColorable G U E protectionLength _ _ hh
    · intro i x y hxy
      exact vertexRegion_mem G (he i hxy) i
    · exact fun m => ⟨m, protectionLength_unbounded m⟩

/-- A divergent function bounded above by prescribed levels on an arbitrary sequence of
finite initial intervals. No monotonicity or growth hypotheses on the intervals are needed. -/
theorem exists_slowly_diverging (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ N i → f n ≤ i := by
  classical
  have hex (n : ℕ) : ∃ i, n ≤ i + N i := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup (fun i => i + N i) + 1, ?_⟩
    intro n hn
    by_contra! h
    have hmem : f n ∈ Finset.range b := Finset.mem_range.mpr h
    have hs := Finset.le_sup (f := fun i => i + N i) hmem
    have hle : n ≤ f n + N (f n) := Nat.find_spec (hex n)
    omega
  · intro i n hn
    exact Nat.find_min' (hex n) (le_trans hn (Nat.le_add_left _ _))

end Erdos74
