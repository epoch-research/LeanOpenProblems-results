import Submission.Demand

/-! # Balanced separator batches of vertex-disjoint demand paths -/

namespace EG184
open scoped Classical
open SimpleGraph

/-- Merge equally numbered batches from two disjoint vertex domains. -/
def mergeBatches {α : Type*} : List (List α) → List (List α) → List (List α)
  | [], y => y
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ++ y) :: mergeBatches xs ys

theorem length_mergeBatches {α : Type*} (X Y : List (List α)) :
    (mergeBatches X Y).length = max X.length Y.length := by
  induction X generalizing Y with
  | nil => simp [mergeBatches]
  | cons x xs ih => cases Y <;> simp [mergeBatches, ih, max_add_add_right]

theorem flatten_perm_mergeBatches {α : Type*} (X Y : List (List α)) :
    (mergeBatches X Y).flatten.Perm (X.flatten ++ Y.flatten) := by
  induction X generalizing Y with
  | nil => simp [mergeBatches]
  | cons x xs ih =>
    cases Y with
    | nil => simp [mergeBatches]
    | cons y ys =>
      simp only [mergeBatches, List.flatten_cons]
      refine ((ih ys).append_left (x ++ y)).trans ?_
      have h : (y ++ xs.flatten).Perm (xs.flatten ++ y) := List.perm_append_comm
      simpa only [List.append_assoc] using ((h.append_right ys.flatten).append_left x)

theorem pairwise_mergeBatches {α : Type*} (r : α → α → Prop) {X Y : List (List α)}
    (hx : ∀ l ∈ X, l.Pairwise r) (hy : ∀ l ∈ Y, l.Pairwise r)
    (hxy : ∀ a ∈ X.flatten, ∀ b ∈ Y.flatten, r a b) :
    ∀ l ∈ mergeBatches X Y, l.Pairwise r := by
  induction X generalizing Y with
  | nil => simpa [mergeBatches] using hy
  | cons x xs ih =>
    cases Y with
    | nil => simpa [mergeBatches] using hx
    | cons y ys =>
      intro l hl
      rcases List.mem_cons.mp hl with h | h
      · subst l
        exact List.pairwise_append.mpr ⟨hx x (by simp), hy y (by simp),
          fun a ha b hb => hxy a (by simp [ha]) b (by simp [hb])⟩
      · exact ih (fun t ht => hx t (by simp [ht])) (fun t ht => hy t (by simp [ht]))
          (fun a ha b hb => hxy a (by simp [ha]) b (by simp [hb])) l h

private lemma flatten_singles {α : Type*} (P : List α) : (P.map (fun p => [p])).flatten = P := by
  induction P <;> simp [*]

variable {V : Type*} {G : SimpleGraph V}

/-- All edges of `S` having both ends in `U`. -/
noncomputable def insideEdges (S : Finset (Sym2 V)) (U : Finset V) : Finset (Sym2 V) :=
  S.filter (fun e => ∀ x ∈ e, x ∈ U)

@[simp] theorem mem_insideEdges {S : Finset (Sym2 V)} {U : Finset V} {x y : V} :
    s(x,y) ∈ insideEdges S U ↔ s(x,y) ∈ S ∧ x ∈ U ∧ y ∈ U := by
  simp [insideEdges, Sym2.mem_iff]

/-- The only external ingredient: each bipartite edge set has a short partition. -/
def BipOracle (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset (Sym2 V)) (t : Finset V) (c : V → Bool),
    (∀ u v, s(u,v) ∈ S → G.Adj u v) → (∀ u v, s(u,v) ∈ S → u ∈ t ∧ v ∈ t) →
    (∀ u v, s(u,v) ∈ S → c u ≠ c v) →
    ∃ L : List (Piece G), IsPack L ∧ covered L = S ∧ L.length ≤ 2*t.card

private theorem verts_le_of_cover_inside {L : List (Demand G)} {T : Finset V}
    (h : ∀ u v, s(u,v) ∈ demandCover L → u ∈ T ∧ v ∈ T) {p : Demand G} (hp : p∈L) :
    p.verts ⊆ T := by
  intro v hv
  obtain ⟨e, he, hv⟩ := p.mem_verts_iff.mp hv
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha,hb⟩ := h a b ((mem_demandCover).mpr ⟨p,hp,he⟩)
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

private theorem empty_on_one {S : Finset (Sym2 V)} {W : Finset V}
    (h : W.card ≤ 1) (hadj : ∀ u v, s(u,v) ∈ S → G.Adj u v)
    (hs : ∀ u v, s(u,v) ∈ S → u ∈ W ∧ v ∈ W) : S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v => exact (hadj u v he).ne ((Finset.card_le_one.mp h) u (hs _ _ he).1 v (hs _ _ he).2)

/-- With a linear bipartite partition oracle, any edge set supported on `W` has a partition
into at most `12 (|W|−1)` independent batches of vertex-disjoint simple paths. The *total*
number of paths is at most `4k|W|` for `|W| ≤ 2^k`. This is the no-depth-fee batching lemma. -/
theorem balanced_batches (oracle : BipOracle G) (k : ℕ) (W : Finset V) (S : Finset (Sym2 V))
    (hw : W.card ≤ 2^k) (hadj : ∀ u v, s(u,v) ∈ S → G.Adj u v)
    (hs : ∀ u v, s(u,v) ∈ S → u ∈ W ∧ v ∈ W) :
    ∃ L : List (List (Demand G)), DemandPack L.flatten ∧ demandCover L.flatten = S ∧
      (∀ b ∈ L, DisjointBatch b) ∧ L.length ≤ 12*(W.card-1) ∧ L.flatten.length ≤ 4*k*W.card := by
  induction k generalizing W S with
  | zero =>
    have hz := empty_on_one (by simpa using hw) hadj hs
    subst S
    exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    by_cases hsmall : W.card ≤ 1
    · have hz := empty_on_one hsmall hadj hs
      subst S
      exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨X,hX,hcX⟩ := Finset.exists_subset_card_eq (s := W) (Nat.div_le_self W.card 2)
    let Y := W \ X
    have hcY : Y.card = W.card - X.card := Finset.card_sdiff_of_subset hX
    have hXY : Disjoint X Y := Finset.disjoint_sdiff
    have hXY' : ∀ v ∈ W, v∈X ∨ v∈Y := fun v hv => by by_cases h : v∈X <;> simp [Y,h,hv]
    let SX := insideEdges S X
    let SY := insideEdges S Y
    let C := S \ (SX ∪ SY)
    have hSX : SX ⊆ S := Finset.filter_subset ..
    have hSY : SY ⊆ S := Finset.filter_subset ..
    have hC : C ⊆ S := Finset.sdiff_subset
    have hsep : Disjoint SX SY := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      induction e using Sym2.inductionOn with
      | _ u v => exact Finset.disjoint_left.mp hXY (mem_insideEdges.mp he).2.1 (mem_insideEdges.mp hf).2.1
    have hxor : ∀ u v, s(u,v) ∈ C → decide (u∈X) ≠ decide (v∈X) := by
      intro u v h
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hu,hv⟩ := hs u v he
      simp only [SX,SY, Finset.mem_union, mem_insideEdges] at hn
      by_cases h1 : u∈X <;> by_cases h2 : v∈X <;> simp_all [Y]
    obtain ⟨LE, hpE, heE, hnE⟩ := oracle C W (fun u => decide (u∈X))
      (fun u v h => hadj u v (hC h)) (fun u v h => hs u v (hC h)) hxor
    obtain ⟨P,hp,he,hn⟩ := pack_to_demands LE hpE
    rw [heE] at he
    have hnP : P.length ≤ 4*W.card := by omega
    have hw' : W.card ≤ 2^k * 2 := by simpa [pow_succ] using hw
    obtain ⟨LX,hpX,heX,hbX,hnX,hmX⟩ := ih X SX (by omega)
      (fun u v h => hadj u v (hSX h)) (fun _ _ h => (mem_insideEdges.mp h).2)
    obtain ⟨LY,hpY,heY,hbY,hnY,hmY⟩ := ih Y SY (by omega)
      (fun u v h => hadj u v (hSY h)) (fun _ _ h => (mem_insideEdges.mp h).2)
    let D := mergeBatches LX LY
    have hperm : D.flatten.Perm (LX.flatten ++ LY.flatten) := flatten_perm_mergeBatches ..
    have hpD : DemandPack D.flatten := by
      apply (hperm.pairwise_iff (fun h => Disjoint.symm h)).mpr
      exact demandPack_append.mpr ⟨hpX,hpY, by simpa only [heX,heY] using hsep⟩
    have heD : demandCover D.flatten = SX ∪ SY := by
      have h : demandCover D.flatten = demandCover (LX.flatten ++ LY.flatten) := by
        ext e
        simp only [mem_demandCover, hperm.mem_iff]
      rw [h, demandCover_append, heX, heY]
    have hbD : ∀ b ∈ D, DisjointBatch b := by
      apply pairwise_mergeBatches (fun p q : Demand G => Disjoint p.verts q.verts) hbX hbY
      intro p hq q hr
      apply hXY.mono
      · exact verts_le_of_cover_inside (fun u v h => (mem_insideEdges.mp (heX ▸ h)).2) hq
      · exact verts_le_of_cover_inside (fun u v h => (mem_insideEdges.mp (heY ▸ h)).2) hr
    let E := P.map (fun p => [p])
    have hef : E.flatten = P := flatten_singles P
    refine ⟨E ++ D, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatten_append,hef,demandPack_append,hp,hpD,he,heD,true_and]
      exact Finset.disjoint_sdiff.symm
    · simp only [List.flatten_append,hef,demandCover_append,he,heD]
      exact Finset.sdiff_union_of_subset (Finset.union_subset hSX hSY)
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
        exact .cons (by simp) .nil
      · exact hbD b h
    · simp only [List.length_append, E, List.length_map, D,length_mergeBatches]
      omega
    · rw [List.flatten_append,hef,List.length_append, hperm.length_eq,List.length_append]
      have hh : X.card + Y.card = W.card := by omega
      have hsum := Nat.add_le_add hmX hmY
      rw [← Nat.mul_add, hh] at hsum
      rw [Nat.mul_succ, Nat.add_mul]
      omega

end EG184
