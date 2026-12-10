import Submission.RouteDefs

/-!
# A star with resilient tails

A walk with fixed starting point can be encoded by indexing the choices for its
successive vertices. In particular, if one marked move is constrained to a set
of at most `C` choices known from an earlier vertex, it costs `C` rather than
the maximum degree `D`. This applies both to a choice of a resilient neighbor
and to a marked later visit to a taboo set.
-/

namespace Erdos571.Anchor

universe u

variable {V : Type u}

private noncomputable def localIndex (A : Finset V) (z : V) : ℕ := by
  classical
  exact if hz : z ∈ A then ((Fintype.equivFin A) ⟨z, hz⟩).val else A.card

private lemma localIndex_lt {A : Finset V} {z : V} (hz : z ∈ A) :
    localIndex A z < A.card := by
  classical
  simpa [localIndex, hz] using ((Fintype.equivFin A) ⟨z, hz⟩).isLt

private lemma localIndex_injOn (A : Finset V) : Set.InjOn (localIndex A) A := by
  classical
  intro z hz z' hz' h
  have hm : z ∈ A := hz
  have hm' : z' ∈ A := hz'
  simp only [localIndex, dif_pos hm, dif_pos hm'] at h
  exact congrArg Subtype.val ((Fintype.equivFin A).injective (Fin.ext h))

/-- Count sequences by a product of local branching bounds. At each step the
set of options may depend on the vertex at any specified earlier position. -/
theorem card_seq_le_prod_of_branching {j : ℕ} (P : Finset (Seq V j)) (x : V)
    (hstart : ∀ p ∈ P, p 0 = x)
    (readAt : Fin j → Fin (j + 1)) (hpast : ∀ i, readAt i ≤ i.castSucc)
    (A : Fin j → V → Finset V) (cap : Fin j → ℕ)
    (hcap : ∀ i z, (A i z).card ≤ cap i)
    (hstep : ∀ p ∈ P, ∀ i : Fin j, p i.succ ∈ A i (p (readAt i))) :
    P.card ≤ ∏ i, cap i := by
  classical
  let encode (p : P) (i : Fin j) : Fin (cap i) :=
    ⟨localIndex (A i (p.val (readAt i))) (p.val i.succ),
      (localIndex_lt (hstep p.val p.property i)).trans_le (hcap i _)⟩
  have hencode : Function.Injective encode := by
    intro p q heq
    apply Subtype.ext
    funext k
    suffices hk : ∀ k' : Fin (j + 1), k' ≤ k → p.val k' = q.val k' from hk k le_rfl
    induction k using Fin.induction with
    | zero =>
      intro k' hk'
      have : k' = 0 := le_antisymm hk' (Fin.zero_le _)
      subst k'
      exact (hstart p.val p.property).trans (hstart q.val q.property).symm
    | succ i ih =>
      intro k' hk'
      by_cases hh : k' ≤ i.castSucc
      · exact ih k' hh
      · have hk : k' = i.succ := by
          apply Fin.ext
          change k'.val ≤ i.val + 1 at hk'
          change ¬ k'.val ≤ i.val at hh
          change k'.val = i.val + 1
          omega
        subst k'
        have hr := ih (readAt i) (hpast i)
        have he := congrArg Fin.val (congrFun heq i)
        change localIndex (A i (p.val (readAt i))) (p.val i.succ) =
          localIndex (A i (q.val (readAt i))) (q.val i.succ) at he
        rw [hr] at he
        have hp := hstep p.val p.property i
        rw [hr] at hp
        exact localIndex_injOn _ hp (hstep q.val q.property i) he
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hencode

/-- If at a marked step `e` every walk must move into a particular small set
`A (p d)` determined by a vertex at or before `e`, there are at most
`C * D^(j-1)` such walks of length `j` from a given starting point. -/
theorem card_walks_le_of_marked_step [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {j D : ℕ} (hdeg : ∀ z, G.degree z ≤ D) (P : Finset (Seq V j)) (x : V)
    (hstart : ∀ p ∈ P, p 0 = x) (hwalk : ∀ p ∈ P, Walking G p)
    (e : Fin j) (d : Fin (j + 1)) (hd : d ≤ e.castSucc) (A : V → Finset V) (C : ℕ)
    (hcap : ∀ z, (A z).card ≤ C) (hmark : ∀ p ∈ P, p e.succ ∈ A (p d)) :
    P.card ≤ C * D ^ (j - 1) := by
  classical
  let readAt (i : Fin j) := if i = e then d else i.castSucc
  let choices (i : Fin j) (z : V) := if i = e then A z else G.neighborFinset z
  let cap (i : Fin j) := if i = e then C else D
  have hprod : P.card ≤ ∏ i, cap i := by
    refine card_seq_le_prod_of_branching P x hstart readAt ?_ choices cap ?_ ?_
    · intro i
      by_cases h : i = e
      · simpa [readAt, h] using hd
      · simp [readAt, h]
    · intro i z
      by_cases h : i = e
      · simpa [choices, cap, h] using hcap z
      · simpa [choices, cap, h] using hdeg z
    · intro p hp i
      by_cases h : i = e
      · simpa [readAt, choices, h] using hmark p hp
      · simpa [readAt, choices, h] using hwalk p hp i
  have hrest (i : Fin j) (hi : i ∈ Finset.univ.erase e) : cap i = D :=
    if_neg (Finset.mem_erase.mp hi).1
  calc
    P.card ≤ ∏ i, cap i := hprod
    _ = cap e * ∏ i ∈ Finset.univ.erase e, cap i :=
      (Finset.mul_prod_erase Finset.univ cap (Finset.mem_univ e)).symm
    _ = C * D ^ (j - 1) := by
      rw [Finset.prod_congr rfl hrest]
      simp [cap, Finset.card_erase_of_mem]

/-- A suffix of a simple path ending in `S` witnesses `Tail`, unless there is
a marked step *after* its starting vertex at which the path visits `T`. -/
theorem tail_or_hit_of_path (G : SimpleGraph V) {j r : ℕ} (a : Fin j)
    (hlen : a.val + 1 + r = j) {p : Seq V j} (hw : Walking G p)
    (hi : Function.Injective p) {S : Finset V} (hend : p (Fin.last j) ∈ S) (T : Finset V) :
    Tail G r (p a.succ) S T ∨
      ∃ i : Fin j, a.succ ≤ i.castSucc ∧ p i.succ ∈ T := by
  classical
  by_cases hit : ∃ i : Fin j, a.succ ≤ i.castSucc ∧ p i.succ ∈ T
  · exact Or.inr hit
  · let pos (k : Fin (r + 1)) : Fin (j + 1) := ⟨a.val + 1 + k.val, by omega⟩
    refine Or.inl ⟨fun k => p (pos k), ?_, ?_, rfl, ?_, ?_⟩
    · intro i
      exact hw ⟨a.val + 1 + i.val, by omega⟩
    · intro k k' h
      have he := congrArg Fin.val (hi h)
      change a.val + 1 + k.val = a.val + 1 + k'.val at he
      exact Fin.ext (by omega)
    · have he : pos (Fin.last r) = Fin.last j := Fin.ext hlen
      simpa only [he] using hend
    · intro k hk hh
      have hkpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk
      let i : Fin j := ⟨a.val + k.val, by omega⟩
      have he : i.succ = pos k := by
        apply Fin.ext
        change a.val + k.val + 1 = a.val + 1 + k.val
        omega
      apply hit
      refine ⟨i, ?_, he.symm ▸ hh⟩
      change a.val + 1 ≤ a.val + k.val
      omega

/-- The simple paths from `x` to `S` for which the marked star center is not `v`. -/
noncomputable def centerPaths [Fintype V] (G : SimpleGraph V) {j : ℕ} (a : Fin j)
    (x v : V) (S : Finset V) : Finset (Seq V j) := by
  classical
  exact Finset.univ.filter fun p : Seq V j => Walking G p ∧ Function.Injective p ∧
    p 0 = x ∧ p (Fin.last j) ∈ S ∧ p a.castSucc ≠ v

@[simp] theorem mem_centerPaths [Fintype V] {G : SimpleGraph V} {j : ℕ} {a : Fin j}
    {x v : V} {S : Finset V} {p : Seq V j} :
    p ∈ centerPaths G a x v S ↔ Walking G p ∧ Function.Injective p ∧
      p 0 = x ∧ p (Fin.last j) ∈ S ∧ p a.castSucc ≠ v := by
  classical
  simp [centerPaths]

/-- A rich endpoint contributes at least `m` distinct paths, even if we must
avoid `v` at the center. Otherwise ban `v` and all first neighbors already
represented in that endpoint's fiber. The first neighbor is internal since `2 ≤ j`. -/
theorem card_centerPaths_ge_of_rich [Fintype V] (G : SimpleGraph V) {j m : ℕ}
    (hj : 2 ≤ j) (a : Fin j) {x v : V} (hx : x ≠ v) {S : Finset V}
    (hrich : ∀ s ∈ S, Rich G j m x s) :
    m * S.card ≤ (centerPaths G a x v S).card := by
  classical
  let P := centerPaths G a x v S
  let first : Fin (j + 1) := ⟨1, by omega⟩
  have hf0 : first ≠ 0 := fun h => by have : 1 = 0 := congrArg Fin.val h; omega
  have hfl : first ≠ Fin.last j := fun h => by have : 1 = j := congrArg Fin.val h; omega
  have hfiber (s : V) (hs : s ∈ S) :
      m ≤ (P.filter fun p => p (Fin.last j) = s).card := by
    let F := P.filter fun p => p (Fin.last j) = s
    change m ≤ F.card
    by_contra! hsmall
    let N := F.image fun p => p first
    let T := insert v N
    have hc : T.card ≤ m := calc
      T.card ≤ N.card + 1 := Finset.card_insert_le v N
      _ ≤ F.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ m := hsmall
    obtain ⟨p, hpw, hpi, hpx, hps, hpclean⟩ := hrich s hs T hc
    have hw : p a.castSucc ≠ v := by
      by_cases hz : a.castSucc = 0
      · simpa only [hz, hpx] using hx
      · intro he
        apply hpclean a.castSucc hz a.castSucc_ne_last
        simp [he, T]
    have hp : p ∈ P := mem_centerPaths.mpr ⟨hpw, hpi, hpx, hps ▸ hs, hw⟩
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp, hps⟩
    exact hpclean first hf0 hfl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpF))
  calc
    m * S.card = ∑ _ ∈ S, m := by simp [Nat.mul_comm]
    _ ≤ ∑ s ∈ S, (P.filter fun p => p (Fin.last j) = s).card := Finset.sum_le_sum hfiber
    _ = P.card := (Finset.card_eq_sum_card_fiberwise
      (f := fun p : Seq V j => p (Fin.last j)) (s := P) (t := S)
      (fun _ hp => (mem_centerPaths.mp hp).2.2.2.1)).symm

/-- Many simple paths suffice for a star of neighbors with resilient `r`-tails.
If no center works, each path has a cheap move: either the step into the resilient
neighbors, or one of the later steps that hits the chosen taboo for a bad neighbor. -/
theorem rightStar_of_many_paths [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {j r D h b : ℕ} (hdeg : ∀ z, G.degree z ≤ D) (a : Fin j) (hlen : a.val + 1 + r = j)
    (x v : V) (S : Finset V)
    (hmany : (h + j * b) * D ^ (j - 1) < (centerPaths G a x v S).card) :
    ∃ (w : V) (B : Finset V), w ≠ v ∧ h ≤ B.card ∧ ∀ y ∈ B, G.Adj w y ∧
      ∀ T : Finset V, T.card ≤ b → Tail G r y S T := by
  classical
  by_contra noStar
  let Good (y : V) := ∀ T : Finset V, T.card ≤ b → Tail G r y S T
  let B (w : V) := (G.neighborFinset w).filter fun y => w ≠ v ∧ Good y
  have hB (w : V) : (B w).card ≤ h := by
    by_cases hv : w = v
    · simp [B, hv]
    · by_contra! hgt
      apply noStar
      refine ⟨w, B w, hv, hgt.le, ?_⟩
      intro y hy
      have hm := Finset.mem_filter.mp hy
      exact ⟨(G.mem_neighborFinset _ _).mp hm.1, hm.2.2⟩
  -- One fixed taboo per vertex; if the corresponding tail survives, the vertex is good.
  have exT (y : V) : ∃ T : Finset V, T.card ≤ b ∧ (Tail G r y S T → Good y) := by
    by_cases hy : Good y
    · exact ⟨∅, by simp, fun _ => hy⟩
    · change ¬ ∀ T : Finset V, T.card ≤ b → Tail G r y S T at hy
      push Not at hy
      obtain ⟨T, hc, hfail⟩ := hy
      exact ⟨T, hc, fun ht => (hfail ht).elim⟩
  choose taboo htaboo hsurvive using exT
  let P := centerPaths G a x v S
  have hstart (p : Seq V j) (hp : p ∈ P) : p 0 = x := (mem_centerPaths.mp hp).2.2.1
  have hwalk (p : Seq V j) (hp : p ∈ P) : Walking G p := (mem_centerPaths.mp hp).1
  let good := P.filter fun p => p a.succ ∈ B (p a.castSucc)
  let hit (i : Fin j) := P.filter fun p => a.succ ≤ i.castSucc ∧ p i.succ ∈ taboo (p a.succ)
  have hgood : good.card ≤ h * D ^ (j - 1) :=
    card_walks_le_of_marked_step G hdeg good x
      (fun p hp => hstart p (Finset.mem_filter.mp hp).1)
      (fun p hp => hwalk p (Finset.mem_filter.mp hp).1)
      a a.castSucc le_rfl B h hB (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hhit (i : Fin j) : (hit i).card ≤ b * D ^ (j - 1) := by
    by_cases hi : a.succ ≤ i.castSucc
    · exact card_walks_le_of_marked_step G hdeg (hit i) x
        (fun p hp => hstart p (Finset.mem_filter.mp hp).1)
        (fun p hp => hwalk p (Finset.mem_filter.mp hp).1)
        i a.succ hi taboo b htaboo (fun _ hp => (Finset.mem_filter.mp hp).2.2)
    · simp only [hit, hi, false_and]
      simp
  have hcover : P ⊆ good ∪ Finset.univ.biUnion hit := by
    intro p hp
    have hs := mem_centerPaths.mp hp
    obtain ht | ⟨i, hi, hm⟩ :=
      tail_or_hit_of_path G a hlen hs.1 hs.2.1 hs.2.2.2.1 (taboo (p a.succ))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (hs.1 a), hs.2.2.2.2, hsurvive _ ht⟩⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hi, hm⟩⟩))
  have hsum : (Finset.univ.biUnion hit).card ≤ j * (b * D ^ (j - 1)) := calc
    (Finset.univ.biUnion hit).card ≤ ∑ i, (hit i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin j, b * D ^ (j - 1) := Finset.sum_le_sum (fun i _ => hhit i)
    _ = j * (b * D ^ (j - 1)) := by simp
  apply hmany.not_ge
  calc
    P.card ≤ (good ∪ Finset.univ.biUnion hit).card := Finset.card_le_card hcover
    _ ≤ good.card + (Finset.univ.biUnion hit).card := Finset.card_union_le _ _
    _ ≤ h * D ^ (j - 1) + j * (b * D ^ (j - 1)) := Nat.add_le_add hgood hsum
    _ = (h + j * b) * D ^ (j - 1) := by ring

/-- A large set of rich endpoints forces a star with at least `h` neighbors,
each supporting an `r`-tail into `S` after any at most `b` vertices are banned.
The center avoids `v`. This includes `r = 0`, when the neighbors themselves lie in `S`. -/
theorem rightStar (j r c h b : ℕ) (hj : 2 ≤ j) (hr : r < j) :
    ∃ M D0 : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (v x0 : V) (S : Finset V), D0 ≤ D → (∀ z, G.degree z ≤ D) →
      x0 ≠ v → D ^ (j - 1) ≤ c * S.card → (∀ s ∈ S, Rich G j M x0 s) →
      ∃ (w : V) (B : Finset V), w ≠ v ∧ h ≤ B.card ∧ ∀ y ∈ B, G.Adj w y ∧
        ∀ T : Finset V, T.card ≤ b → Tail G r y S T := by
  refine ⟨(h + j * b + 1) * c, 1, ?_⟩
  intro V _ G _ D v x0 S hD hdeg hx hsize hrich
  let a : Fin j := ⟨j - r - 1, by omega⟩
  have hlen : a.val + 1 + r = j := by dsimp [a]; omega
  apply rightStar_of_many_paths G hdeg a hlen x0 v S
  have hpos : 0 < D ^ (j - 1) := pow_pos hD _
  calc
    (h + j * b) * D ^ (j - 1) < (h + j * b + 1) * D ^ (j - 1) := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
    _ ≤ (h + j * b + 1) * (c * S.card) := Nat.mul_le_mul_left _ hsize
    _ = ((h + j * b + 1) * c) * S.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ (centerPaths G a x0 v S).card := card_centerPaths_ge_of_rich G hj a hx hrich

end Erdos571.Anchor
