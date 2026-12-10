import Submission.LayerColor

open SimpleGraph

namespace Erdos74.Disproof

variable {V : Type*}

noncomputable def edgeEndpoints (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

theorem card_edgeEndpoints (F : Finset (Sym2 V)) : (edgeEndpoints F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

theorem left_mem_edgeEndpoints {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ edgeEndpoints F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact Nat.rec (edgeEndpoints (E 0)) fun i s => s ∪ edgeEndpoints (E (i+1))

theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

theorem edgeEndpoints_subset_centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) :
    edgeEndpoints (E i) ⊆ centers E i := by
  classical
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact Finset.subset_union_right

theorem left_mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) :
    x ∈ centers E i := edgeEndpoints_subset_centers E i (left_mem_edgeEndpoints h)

theorem card_centers {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_edgeEndpoints (E 0)).trans (by have := hc 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (edgeEndpoints (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_edgeEndpoints _).trans (Nat.mul_le_mul_right _ (hc _)))
      _ = _ := by ring

/-- The radius-`r` neighborhood of a set of centers. -/
def walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ S, ∃ p : G.Walk z x, p.length ≤ r}

lemma subset_walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : S ⊆ walkBall G S r :=
  fun x hx => ⟨x, hx, Walk.nil, Nat.zero_le r⟩

lemma walkBall_mono (G : SimpleGraph V) {S T : Set V} {r q : ℕ}
    (hS : S ⊆ T) (hr : r ≤ q) : walkBall G S r ⊆ walkBall G T q := by
  rintro x ⟨z, hz, p, hp⟩
  exact ⟨z, hS hz, p, hp.trans hr⟩

lemma walkBall_step (G : SimpleGraph V) {S T : Set V} {r : ℕ} (hS : S ⊆ T) {x y : V}
    (hx : x ∈ walkBall G S r) (hxy : G.Adj x y) : y ∈ walkBall G T (r+1) := by
  obtain ⟨z, hz, p, hp⟩ := hx
  exact ⟨z, hS hz, p.concat hxy, by simpa using Nat.add_le_add_right hp 1⟩

private lemma truncate_from (G : SimpleGraph V) {S : Set V} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) {x z : V}
    (p : G.Walk x z) (hz : z ∈ S) :
    ∃ a ∈ S, ∃ q : (G.deleteEdges E).Walk x a, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hz, Walk.nil, le_rfl⟩
  | @cons x y z h p ih =>
    by_cases hE : s(x,y) ∈ E
    · exact ⟨x, he hE, Walk.nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih hz
      exact ⟨a, ha, Walk.cons (deleteEdges_adj.mpr ⟨h, hE⟩) q, by simpa using hq⟩

lemma walkBall_transfer (G : SimpleGraph V) {S : Set V} {r : ℕ} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) : walkBall G S r ⊆ walkBall (G.deleteEdges E) S r := by
  rintro x ⟨z, hz, p, hp⟩
  obtain ⟨a, ha, q, hq⟩ := truncate_from G E he p.reverse hz
  exact ⟨a, ha, q.reverse, by simpa using hq.trans (p.length_reverse.le.trans hp)⟩

private theorem lift_walk_bound {A B : Type*} (K : SimpleGraph A) (H : SimpleGraph B)
    (f : A → B) (D : ℕ)
    (hedge : ∀ ⦃x y⦄, K.Adj x y → ∃ p : H.Walk (f x) (f y), p.length ≤ D)
    {x y : A} (p : K.Walk x y) : ∃ q : H.Walk (f x) (f y), q.length ≤ p.length * D := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | cons hxy p ih =>
    obtain ⟨a, ha⟩ := hedge hxy
    obtain ⟨b, hb⟩ := ih
    exact ⟨a.append b, by simp only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩

/-- Chain together the centers of adjacent vertices. The resulting center paths need
not revisit any center, so can be uniformly bounded in length. With large odd
girth, parity of short paths from chosen roots gives a proper coloring. -/
theorem covered_bipartite (H : SimpleGraph V) (S : Set V) (T : Finset V) (r L : ℕ)
    (cover : ∀ x ∈ S, ∃ c ∈ T, ∃ p : H.Walk c x, p.length ≤ r)
    (hlen : (4*r+4)*(T.card+1) ≤ L)
    (noOdd : ∀ (v : V) (p : H.Walk v v), p.length ≤ L → ¬ Odd p.length) :
    (H.induce S).IsBipartite := by
  classical
  have hcov (x : S) : ∃ c : T, ∃ p : H.Walk c.1 x.1, p.length ≤ r := by
    obtain ⟨c, hc, p, hp⟩ := cover x x.2
    exact ⟨⟨c,hc⟩, p, hp⟩
  choose cent to_v h_to_v using hcov
  let D := 2*r+1
  let K : SimpleGraph T := {
    Adj := fun c d => c ≠ d ∧ ∃ p : H.Walk c.1 d.1, p.length ≤ D
    symm := ⟨by
      rintro c d ⟨hn, p, hp⟩
      exact ⟨hn.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨by rintro c ⟨hn, _⟩; exact hn rfl⟩
  }
  have near {x y : S} (hxy : (H.induce S).Adj x y) : K.Reachable (cent x) (cent y) := by
    by_cases h : cent x = cent y
    · rw [h]
    · have hxy' : H.Adj x.1 y.1 := hxy
      apply Adj.reachable
      refine ⟨h, (to_v x).append (Walk.cons hxy' (to_v y).reverse), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse, D]
      have := h_to_v x
      have := h_to_v y
      omega
  let root (x : S) : T := Quot.out (K.connectedComponentMk (cent x) : K.ConnectedComponent)
  have root_walk (x : S) : ∃ p : H.Walk (root x).1 x.1, p.length ≤ T.card * D + r := by
    have h : K.Reachable (root x) (cent x) :=
      ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨q, hq⟩ := h.exists_isPath
    have hq' : q.length ≤ T.card := le_of_lt (by simpa using hq.length_lt)
    obtain ⟨p, hp⟩ := lift_walk_bound K H Subtype.val D (fun _ _ h => h.2) q
    exact ⟨p.append (to_v x), by
      simpa only [Walk.length_append] using Nat.add_le_add (hp.trans (Nat.mul_le_mul_right _ hq')) (h_to_v x)⟩
  choose w hw using root_walk
  refine ⟨Coloring.mk (fun x => ⟨(w x).length % 2, by omega⟩) ?_⟩
  intro x y hxy heq
  have hxy' : H.Adj x.1 y.1 := hxy
  have heq' := congrArg Fin.val heq
  have hr : root y = root x := congrArg Quot.out (ConnectedComponent.sound (near hxy).symm)
  let cycle : H.Walk (root x).1 (root x).1 := (w x).append
      (Walk.cons hxy' ((w y).reverse.copy rfl (congrArg Subtype.val hr)))
  have hcycle : cycle.length = (w x).length + (w y).length + 1 := by
    simp only [cycle, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_copy]; omega
  have hshort : cycle.length ≤ L := by
    apply le_trans _ hlen
    have hx := hw x
    have hy := hw y
    rw [hcycle]
    dsimp [D] at hx hy
    nlinarith
  apply noOdd _ cycle hshort
  rw [hcycle, Nat.odd_iff]
  change (w x).length % 2 = (w y).length % 2 at heq'
  omega

def stageRadius (i : ℕ) : ℕ := 100 * (i + 2)^4

theorem self_le_stageRadius (i : ℕ) : i ≤ stageRadius i := by
  unfold stageRadius
  ring_nf
  omega

theorem cover_le_stageRadius {i m : ℕ} (hm : m ≤ 2 * (i + 2)^2) :
    (4 * (i + 1) + 4) * (m + 1) ≤ stageRadius i := by
  calc
    _ ≤ (4 * (i + 1) + 4) * (2 * (i + 2)^2 + 1) := by gcongr
    _ ≤ _ := by unfold stageRadius; ring_nf; omega

/-- Finite edge transversals to odd walks at polynomially growing scales
produce bipartite metric layers. -/
theorem colorable_of_short_deletions (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      p.length ≤ stageRadius i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hcard nodd using h
  let B (i : ℕ) := walkBall G (centers E i : Set V) i
  have hcent i : (centers E i : Set V) ⊆ (centers E (i+1) : Set V) := centers_mono E (Nat.le_succ i)
  have hcov {i : ℕ} {x y : V} (he : s(x,y) ∈ E i) : x ∈ B i :=
    subset_walkBall G _ i (left_mem_centers he)
  refine layeredColorable G B (fun i => walkBall_mono G (hcent i) (Nat.le_succ i))
    (fun {i x y} hx hxy => walkBall_step G (hcent i) hx hxy) ?_ ?_
    (exteriorColorable G B E stageRadius (fun m => ⟨m, self_le_stageRadius m⟩) (fun h => hcov h) nodd)
  · have hc0 : centers E 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hcard 0))
    have emp : B 0 = ∅ := by ext x; simp [B, walkBall, hc0]
    rw [emp]
    exact Colorable.of_isEmpty _
  · intro i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    let S := B (i+1) \ B i
    have cover {x : V} (hx : x ∈ S) : x ∈ walkBall H (centers E (i+1) : Set V) (i+1) :=
      walkBall_transfer G (E i : Set (Sym2 V)) (fun h => hcent i (left_mem_centers h)) hx.1
    have small : (centers E (i+1)).card ≤ 2*(i+2)^2 := (card_centers hcard _).trans (by ring_nf; omega)
    have hc : (H.induce S).Colorable 2 := covered_bipartite H S (centers E (i+1)) (i+1) (stageRadius i)
      (fun _ hx => cover hx) (cover_le_stageRadius small)
      (fun x w hw => Nat.not_odd_iff_even.mpr (nodd i x w hw))
    have emb : G.induce S →g H.induce S := ⟨id, fun {x y} h => deleteEdges_adj.mpr ⟨h, fun he => x.2.2 (hcov he)⟩⟩
    exact hc.of_hom emb

end Erdos74.Disproof
