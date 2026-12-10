import Submission.Odd
import Submission.Glue

/-!
# Bounded local witnesses to the obstruction to bipartizing after `d` deletions

On a graph covered by a bounded number of balls of bounded radius, failure of a
bound on the number of monochromatic edges is witnessed by a bounded set of vertices.
We branch on the candidate deleted edges in a bounded obstruction to an exact two-coloring.
-/

open SimpleGraph Sym2 Filter
open scoped BigOperators

namespace E74

universe u
variable {V : Type u}

/-- Some 2-coloring of `U` has all its monochromatic edges in a set of size at most `d`. -/
def Fits (G : SimpleGraph V) (U : Set V) (d : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ d ∧ ∃ q : V → Bool,
    ∀ ⦃x y : V⦄, x ∈ U → y ∈ U → G.Adj x y → q x = q y → s(x,y) ∈ D

private lemma colorable_two_fits {G : SimpleGraph V} (h : G.Colorable 2)
    (d : ℕ) : Fits G Set.univ d := by
  obtain ⟨p⟩ := h
  refine ⟨∅, by simp, fun v ↦ finTwoEquiv (p v), ?_⟩
  intro x y _ _ hxy he
  exact False.elim ((p.valid hxy) (finTwoEquiv.injective he))

private lemma Fits.succ_of_delete {G : SimpleGraph V} {U : Set V} {d : ℕ}
    (e : Sym2 V) (h : Fits (G.deleteEdges {e}) U d) : Fits G U (d+1) := by
  classical
  obtain ⟨D, hD, p, hp⟩ := h
  refine ⟨insert e D, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hD), p, ?_⟩
  intro x y hx hy hxy he
  by_cases hxe : s(x,y) = e
  · simp [hxe]
  · exact Finset.mem_insert_of_mem (hp hx hy (deleteEdges_adj.mpr ⟨hxy, hxe⟩) he)

/-- A bound on the witness size (`r` radius, `d` allowed deletions, `m` centers). -/
def branchBound (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => oddBound m r
  | d+1, m => oddBound m r + (oddBound m r)^2 * branchBound r d (m+2)

private lemma oddBound_le {a b : ℕ} (h : a ≤ b) (r : ℕ) : oddBound a r ≤ oddBound b r := by
  unfold oddBound
  gcongr
  norm_num

/-- A recursively branched bounded witness inside a graph covered by bounded-radius balls. -/
theorem exists_branch {G : SimpleGraph V} {s : Finset V} {m r d : ℕ}
    (hcov : RadiusCover G s r) (hm : s.card ≤ m) (hf : ¬ Fits G Set.univ d) :
    ∃ U : Finset V, U.card ≤ branchBound r d m ∧ ¬ Fits G (↑U) d := by
  classical
  induction d generalizing G s m with
  | zero =>
    obtain ⟨U, hU, hodd⟩ := exists_small_odd hcov (fun h ↦ hf (colorable_two_fits h 0))
    refine ⟨U, hU.trans (oddBound_le hm r), ?_⟩
    rintro ⟨D, hD, q, hq⟩
    obtain ⟨x, hx, y, hy, he, heq⟩ := hodd q
    have hmem := hq hx hy he heq
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)] at hmem
  | succ d ih =>
    obtain ⟨U, hU, hodd⟩ := exists_small_odd hcov (fun h ↦ hf (colorable_two_fits h (d+1)))
    have hUm := hU.trans (oddBound_le hm r)
    let I := U × U
    let del (i : I) := G.deleteEdges {s((i.1 : V), (i.2 : V))}
    have hw (i : I) : ∃ W : Finset V,
        W.card ≤ branchBound r d (m+2) ∧ ¬ Fits (del i) (↑W) d := by
      obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := i
      apply ih (radiusCover_delete hcov x y)
      · exact (Finset.card_insert_le x _).trans ((Nat.succ_le_succ (Finset.card_insert_le y _)).trans
          (Nat.add_le_add_right hm 2))
      · exact fun h ↦ hf (Fits.succ_of_delete _ h)
    choose W hcard hbad using hw
    let Z := U ∪ Finset.univ.biUnion W
    refine ⟨Z, ?_, ?_⟩
    · have hi : (Finset.univ : Finset I).card = U.card^2 := by simp [I, pow_two]
      calc Z.card ≤ U.card + (Finset.univ.biUnion W).card := Finset.card_union_le ..
        _ ≤ U.card + Finset.univ.card * branchBound r d (m+2) :=
          Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ fun i _ ↦ hcard i) _
        _ ≤ branchBound r (d+1) m := by
          rw [hi, branchBound]
          gcongr
    · rintro ⟨D, hD, q, hq⟩
      obtain ⟨x, hx, y, hy, hxy, heq⟩ := hodd q
      let i : I := (⟨x,hx⟩, ⟨y,hy⟩)
      let e : Sym2 V := s(x,y)
      have heD : e ∈ D := hq (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy heq
      have hWZ : W i ⊆ Z := fun v hv ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
      apply hbad i
      refine ⟨D.erase e, by have := Finset.card_erase_add_one heD; omega, q, ?_⟩
      intro a b ha hb hab hqeq
      obtain ⟨ha', hb'⟩ := deleteEdges_adj.mp hab
      exact Finset.mem_erase.mpr ⟨hb', hq (hWZ ha) (hWZ hb) ha' hqeq⟩

private lemma Fits.mono_cost {G : SimpleGraph V} {U : Set V} {d d' : ℕ}
    (h : Fits G U d) (hle : d ≤ d') : Fits G U d' := by
  obtain ⟨D, hd, hp⟩ := h
  exact ⟨D, hd.trans hle, hp⟩

/-- Inheritance of a local deletion bound by induced subgraphs. -/
theorem local_induce {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ S : Finset V, Fits G (↑S) (f S.card)) (U : Set V) :
    ∀ S : Finset U, Fits (G.induce U) (↑S) (f S.card) := by
  classical
  let emb : U ↪ V := Function.Embedding.subtype _
  intro S
  obtain ⟨D, hD, p, hp⟩ := h (S.map emb)
  let e : Sym2 U ↪ Sym2 V := emb.sym2Map
  refine ⟨D.preimage e e.injective.injOn, ?_, p ∘ emb, ?_⟩
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le ..).trans (by simpa using hD)
  · intro x y hx hy hxy hsame
    exact Finset.mem_preimage.mpr (hp (Finset.mem_map_of_mem _ hx) (Finset.mem_map_of_mem _ hy)
      hxy hsame)

/-- Size at which the radius-`radius (k+1)` witness with `k/2` deletions can be detected. -/
private noncomputable def cutoff (k : ℕ) := k + branchBound (radius (k+1)) (k/2) (k+1)

private theorem cutoff_exists (n : ℕ) : ∃ k : ℕ, n ≤ cutoff k :=
  ⟨n, Nat.le_add_right ..⟩

/-- A divergent budget slow enough that the bounded witnesses all contradict the local bounds. -/
noncomputable def slow (n : ℕ) : ℕ := Nat.find (cutoff_exists n) / 2

theorem slow_tendsto : Tendsto slow atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((Finset.range (2*b)).sup cutoff + 1)] with n hn
  let i := Nat.find (cutoff_exists n)
  have hn' : n ≤ cutoff i := Nat.find_spec (cutoff_exists n)
  change b ≤ i/2
  by_contra! hh
  have hi : i ∈ Finset.range (2*b) := Finset.mem_range.mpr (by omega)
  have := Finset.le_sup (f := cutoff) hi
  omega

private lemma slow_le {k n : ℕ} (h : n ≤ branchBound (radius (k+1)) (k/2) (k+1)) :
    slow n ≤ k/2 := by
  have hc : n ≤ cutoff k := h.trans (Nat.le_add_left ..)
  exact Nat.div_le_div_right (Nat.find_min' (cutoff_exists n) hc)

/-- Under the local deletion hypothesis with budget `slow`, inside any neighborhood
of `k+1` centers one can keep the monochromatic endpoints confined to just `k` vertices. -/
theorem shrink_of_local (G : SimpleGraph V)
    (h : ∀ S : Finset V, Fits G (↑S) (slow S.card)) : Shrink G := by
  classical
  intro k S hS
  let U := {x | Near G S (radius (k+1)) x}
  let H := G.induce U
  obtain ⟨s, hs, hcov⟩ := induced_near_cover G S (radius (k+1))
  have hfit : Fits H Set.univ (k/2) := by
    by_contra hf
    obtain ⟨W, hW, hlocal⟩ := exists_branch hcov (hs.trans hS) hf
    exact hlocal ((local_induce h U W).mono_cost (slow_le hW))
  obtain ⟨D,hD,p,hp⟩ := hfit
  let T := D.biUnion fun e ↦ e.toFinset
  let emb : U ↪ V := Function.Embedding.subtype _
  refine ⟨T.map emb, fun x ↦ if hx : x ∈ U then p ⟨x,hx⟩ else false, ?_, ?_⟩
  · rw [Finset.card_map]
    have hT : T.card ≤ D.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun i _ ↦ by
      simp [Sym2.card_toFinset]; split <;> decide
    omega
  · intro x y hx hy he hcol
    change x ∈ U at hx
    change y ∈ U at hy
    have hbad : s((⟨x,hx⟩ : U), (⟨y,hy⟩ : U)) ∈ D :=
      hp trivial trivial he (by simpa [hx,hy] using hcol)
    have hxy : ∀ v ∈ s((⟨x,hx⟩ : U), (⟨y,hy⟩ : U)).toFinset, v ∈ T := fun v hv ↦
      Finset.mem_biUnion.mpr ⟨_, hbad, hv⟩
    exact ⟨Finset.mem_map_of_mem emb (hxy ⟨x,hx⟩ (by simp)),
      Finset.mem_map_of_mem emb (hxy ⟨y,hy⟩ (by simp))⟩

end E74
