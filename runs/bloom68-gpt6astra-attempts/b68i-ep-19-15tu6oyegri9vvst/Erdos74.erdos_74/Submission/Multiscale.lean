import Submission.Geometry

/-!
# Four-coloring from linear-budget short-odd-walk deletions

At stage `i` the centers are all endpoints of the first `i + 1` deletion sets.
Their radius-`i` neighborhoods form nested layers. Each annulus is bipartite:
deleting the preceding stage's edges does not change distances to the centers,
and changes no edges of the annulus. A final bipartite complement closes the
finite construction. Adjacent vertices have layer ranks differing by at most one,
so layer parity together with the bipartite color gives four colors.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- The accumulated endpoints of the deletion sets through stage `i`. -/
private noncomputable def deletionCenters (D : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact fun i => Nat.rec ((D 0).biUnion Sym2.toFinset)
    (fun j S => S ∪ (D (j + 1)).biUnion Sym2.toFinset) i

private theorem deletionCenters_step (D : ℕ → Finset (Sym2 V)) (i : ℕ) :
    deletionCenters D i ⊆ deletionCenters D (i + 1) := by
  classical
  exact Finset.subset_union_left

private theorem mem_deletionCenters (D : ℕ → Finset (Sym2 V)) (i : ℕ)
    {a b : V} (h : s(a, b) ∈ D i) : a ∈ deletionCenters D i := by
  classical
  have ha : a ∈ (D i).biUnion Sym2.toFinset :=
    Finset.mem_biUnion.mpr ⟨s(a, b), h, by simp⟩
  cases i with
  | zero => exact ha
  | succ i => exact Finset.mem_union_right _ ha

private theorem deletionCenters_card (D : ℕ → Finset (Sym2 V))
    (hD : ∀ i, (D i).card ≤ i) (i : ℕ) :
    (deletionCenters D i).card ≤ i * (i + 1) := by
  classical
  have hend (j : ℕ) : ((D j).biUnion Sym2.toFinset).card ≤ 2 * j := calc
    _ ≤ (D j).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (by
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega)
    _ ≤ j * 2 := Nat.mul_le_mul_right _ (hD j)
    _ = 2 * j := by omega
  induction i with
  | zero => simpa [deletionCenters] using hend 0
  | succ i ih =>
    change (deletionCenters D i ∪ (D (i + 1)).biUnion Sym2.toFinset).card ≤
      (i + 1) * (i + 1 + 1)
    calc
      _ ≤ (deletionCenters D i).card + ((D (i + 1)).biUnion Sym2.toFinset).card :=
        Finset.card_union_le _ _
      _ ≤ i * (i + 1) + 2 * (i + 1) := Nat.add_le_add ih (hend (i + 1))
      _ = (i + 1) * (i + 1 + 1) := by ring

/-- Truncate a walk as soon as it reaches a center. Edges deleted entirely
among the centers therefore do not enlarge the distance to the center set. -/
private theorem near_deleteEdges (G : SimpleGraph V) (D : Finset (Sym2 V))
    (S : Finset V) (hD : ∀ a b, s(a, b) ∈ D → a ∈ S) (r : ℕ) :
    Near G S r ⊆ Near (G.deleteEdges (D : Set (Sym2 V))) S r := by
  classical
  rintro v ⟨s, hs, p, hp⟩
  suffices hwalk : ∃ t ∈ S, ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk v t,
      q.length ≤ p.length by
    obtain ⟨t, ht, q, hq⟩ := hwalk
    exact ⟨t, ht, q, hq.trans hp⟩
  clear hp
  induction p with
  | nil => exact ⟨_, hs, .nil, by simp⟩
  | @cons a b c hab p ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, .nil, by simp⟩
    · obtain ⟨t, ht, q, hq⟩ := ih hs
      have hab' : (G.deleteEdges (D : Set (Sym2 V))).Adj a b :=
        deleteEdges_adj.mpr ⟨hab, fun he => ha (hD a b he)⟩
      refine ⟨t, ht, .cons hab' q, ?_⟩
      simpa only [Walk.length_cons] using Nat.add_le_add_right hq 1

private theorem shortOddFree_mono {G : SimpleGraph V} {L K : ℕ}
    (h : ShortOddFree G K) (hLK : L ≤ K) : ShortOddFree G L :=
  fun v p hp => h v p (hp.trans hLK)

private theorem ballBound_mono {s t r : ℕ} (hst : s ≤ t) :
    ballBound s r ≤ ballBound t r := by
  unfold ballBound
  gcongr

/-- Bipartite rank fibers give four colors when edges only join equal or
consecutive ranks. -/
private theorem four_colorable_of_rank (G : SimpleGraph V) (rank : V → ℕ)
    (hstep : ∀ {a b}, G.Adj a b → rank b ≤ rank a + 1)
    (hfiber : ∀ i, (G.induce {v | rank v = i}).Colorable 2) : G.Colorable 4 := by
  classical
  let C (i : ℕ) := (hfiber i).some
  let color (v : V) : Fin 2 × Fin 2 :=
    (⟨rank v % 2, Nat.mod_lt _ (by omega)⟩, C (rank v) ⟨v, rfl⟩)
  have hvalid : ∀ {a b}, G.Adj a b → color a ≠ color b := by
    intro a b hab heq
    have hpar : rank a % 2 = rank b % 2 :=
      congrArg (fun x : Fin 2 × Fin 2 => x.1.val) heq
    have habound := hstep hab
    have hbbound := hstep hab.symm
    have hrank : rank a = rank b := by omega
    have hcol := congrArg Prod.snd heq
    change C (rank a) ⟨a, rfl⟩ = C (rank b) ⟨b, rfl⟩ at hcol
    have hdiff (i j : ℕ) (hij : i = j) (ha : rank a = i) (hb : rank b = j) :
        C i ⟨a, ha⟩ ≠ C j ⟨b, hb⟩ := by
      subst j
      exact (C i).valid hab
    exact hdiff _ _ hrank rfl rfl hcol
  simpa using (Coloring.mk color hvalid).colorable

/-- Linear-size deletions destroying progressively longer odd closed walks
force a finite graph to be four-colorable. -/
theorem four_colorable_of_deletions {V : Type u} [Fintype V] (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) (scale i)) : G.Colorable 4 := by
  classical
  choose D hD hfree using h
  let S := deletionCenters D
  let U (i : ℕ) := Near G (S i) i
  have hSstep (i : ℕ) : S i ⊆ S (i + 1) := deletionCenters_step D i
  have hSend (i : ℕ) {a b : V} (he : s(a, b) ∈ D i) : a ∈ S i :=
    mem_deletionCenters D i he
  have hScard (i : ℕ) : (S i).card ≤ i * (i + 1) :=
    deletionCenters_card D hD i
  have hSzero : S 0 = ∅ := Finset.card_eq_zero.mp (by have := hScard 0; omega)
  have hUzero : U 0 = ∅ := by
    ext v
    simp [U, Near, hSzero]
  have hUstep {i : ℕ} {a b : V} (ha : a ∈ U i) (hab : G.Adj a b) :
      b ∈ U (i + 1) := by
    obtain ⟨s, hs, p, hp⟩ := ha
    refine ⟨s, hSstep i hs, .cons hab.symm p, ?_⟩
    simpa only [Walk.length_cons] using Nat.add_le_add_right hp 1
  have hring (j : ℕ) : (G.induce (U (j + 1) \ U j)).Colorable 2 := by
    let Q := G.deleteEdges (D j : Set (Sym2 V))
    have hnear : (Q.induce (Near Q (S (j + 1)) (j + 1))).Colorable 2 := by
      apply near_bipartite
      apply shortOddFree_mono (hfree j)
      exact ballBound_mono (hScard (j + 1))
    let f : G.induce (U (j + 1) \ U j) →g
        Q.induce (Near Q (S (j + 1)) (j + 1)) :=
      { toFun := fun a => ⟨a.val, near_deleteEdges G (D j) (S (j + 1))
          (fun x y he => hSstep j (hSend j he)) (j + 1) a.property.1⟩
        map_rel' := by
          intro a b hab
          apply deleteEdges_adj.mpr
          refine ⟨hab, ?_⟩
          intro he
          apply a.property.2
          exact ⟨a.val, hSend j he, .nil, by simp⟩ }
    exact Colorable.of_hom f hnear
  let M := Fintype.card V
  have hMscale : 2 * (Fintype.card V + 1) + 1 ≤ scale M := by
    change 2 * (M + 1) + 1 ≤
      2 * ((M + 1) * (M + 2) + 1) * (2 * (M + 1) + 1) + 1
    calc
      _ ≤ 2 * 1 * (2 * (M + 1) + 1) + 1 := by omega
      _ ≤ _ := by gcongr; omega
  have htail : (G.induce (U M)ᶜ).Colorable 2 := by
    have hQ := finite_bipartite (G.deleteEdges (D M : Set (Sym2 V)))
      (shortOddFree_mono (hfree M) hMscale)
    let f : G.induce (U M)ᶜ →g G.deleteEdges (D M : Set (Sym2 V)) :=
      { toFun := fun a => a.val
        map_rel' := by
          intro a b hab
          apply deleteEdges_adj.mpr
          refine ⟨hab, ?_⟩
          intro he
          apply a.property
          exact ⟨a.val, hSend M he, .nil, by simp⟩ }
    exact Colorable.of_hom f hQ
  have hex (v : V) : ∃ i : ℕ, i = M + 1 ∨ v ∈ U i := ⟨M + 1, Or.inl rfl⟩
  let rank (v : V) := Nat.find (hex v)
  have hrank_le (v : V) : rank v ≤ M + 1 := Nat.find_min' (hex v) (Or.inl rfl)
  have hrank_le_mem {v : V} {i : ℕ} (hv : v ∈ U i) : rank v ≤ i :=
    Nat.find_min' (hex v) (Or.inr hv)
  have hrank_mem {v : V} (hv : rank v ≤ M) : v ∈ U (rank v) := by
    have hs := Nat.find_spec (hex v)
    change rank v = M + 1 ∨ v ∈ U (rank v) at hs
    rcases hs with hs | hs
    · omega
    · exact hs
  have hrank_not_mem {v : V} {i : ℕ} (hi : i < rank v) : v ∉ U i :=
    fun hv => (not_le_of_gt hi) (hrank_le_mem hv)
  have hrank_pos (v : V) : 0 < rank v := by
    by_contra hn
    have hz : rank v = 0 := by omega
    have hv := hrank_mem (v := v) (by omega)
    rw [hz, hUzero] at hv
    exact hv
  apply four_colorable_of_rank G rank
  · intro a b hab
    by_cases ha : rank a ≤ M
    · exact hrank_le_mem (hUstep (hrank_mem ha) hab)
    · have := hrank_le b
      omega
  · intro i
    by_cases hi : i ≤ M
    · cases i with
      | zero =>
        refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
        intro a b _
        have hp := hrank_pos a.val
        have ha : rank a.val = 0 := a.property
        omega
      | succ j =>
        apply Colorable.of_hom (G.induceHomOfLE
          (show {v | rank v = j + 1} ⊆ U (j + 1) \ U j from ?_)).toHom (hring j)
        intro v hv
        change rank v = j + 1 at hv
        constructor
        · have hm := hrank_mem (v := v) (by omega)
          simpa only [hv] using hm
        · exact hrank_not_mem (by omega)
    · apply Colorable.of_hom (G.induceHomOfLE
        (show {v | rank v = i} ⊆ (U M)ᶜ from ?_)).toHom htail
      intro v hv
      change rank v = i at hv
      exact hrank_not_mem (by omega)

end Erdos74Proof
