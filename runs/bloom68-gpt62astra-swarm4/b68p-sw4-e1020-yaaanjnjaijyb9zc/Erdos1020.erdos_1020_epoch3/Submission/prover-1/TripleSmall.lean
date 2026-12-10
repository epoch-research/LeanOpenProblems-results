import Submission.TriplePartition

/-!
# The eight-vertex pair/triple tradeoff

Write an edge in increasing order. If an edge is absent from a left-shifted family,
so is its entire coordinatewise upper cone. In the certificate below each fork is
labelled by three disjoint edges, at least one of which must be absent. At each leaf
we count the pairs and triples outside the upper cones of the chosen absent edges.
The 11 forks have 23 leaves. The coordinatewise maximal leaf capacities `(pairs, triples)`
are `(0,56), (3,50), (5,47), (6,46), (7,45), (8,43), (10,40), (13,36)`; each has
`20 * pairs + 13 * triples ≤ 13 * 56 = 728`. No collections of edges are enumerated.
-/

namespace Erdos1020.TripleSmall
open Finset Shifts TriplePartition

private abbrev Edge := Finset (Fin 8)

private def vertices (e : Edge) : List (Fin 8) :=
  (List.finRange 8).filter (· ∈ e)

/-- Coordinatewise comparison, false for edges of different ranks. -/
private def below (a b : Edge) : Bool :=
  (vertices a).isEqv (vertices b) (fun x y ↦ decide (x ≤ y))

private theorem mem_of_below {G : Finset Edge} (hs : LeftShifted G) {a b : Edge}
    (hab : below a b = true) (hb : b ∈ G) : a ∈ G := by
  have sorted (e : Edge) : vertices e = e.sort :=
    ((List.pairwise_lt_finRange 8).filter _).sortedLT.eq_of_mem_iff e.sortedLT_sort (by simp)
  rw [below, sorted, sorted, List.isEqv_eq_decide] at hab
  split at hab
  · rename_i heq
    have hc : a.card = b.card := by simpa using heq
    let u := a.orderEmbOfFin hc
    let v := b.orderEmbOfFin rfl
    have huv (i : Fin b.card) : u i ≤ v i :=
      of_decide_eq_true ((of_decide_eq_true hab) i.val (by simp [hc]))
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair v u v.injective u.injective
    have cover {x : Fin 8} (hx : x ∈ b) : ∃ i, v i = x :=
      show x ∈ Set.range v from by simpa [v] using hx
    have hmap : b.map σ.toEmbedding = a := by
      apply eq_of_subset_of_card_le _ (by simpa using hc.le)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨i, rfl⟩ := cover hx
      exact (hσ i).symm ▸ a.orderEmbOfFin_mem hc i
    rw [← hmap]
    apply hs.map_mem b hb σ
    intro x hx
    obtain ⟨i, rfl⟩ := cover hx
    rw [hσ]; exact huv i
  · contradiction

/-- Rank-`r` edges still possible after excluding the edges in `bad`. -/
private def available (bad : List Edge) (r : ℕ) : Finset Edge :=
  (univ.powersetCard r).filter (fun e ↦ bad.all (fun a ↦ !(below a e)))

private theorem card_le_available {G : Finset Edge} {r : ℕ} {bad : List Edge}
    (hu : (G : Set Edge).Sized r) (hs : LeftShifted G) (h : ∀ a ∈ bad, a ∉ G) :
    G.card ≤ (available bad r).card := by
  apply card_le_card
  intro e he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, hu he⟩, List.all_eq_true.mpr ?_⟩
  intro a ha
  simpa using (show ¬ below a e = true from fun hab ↦ h a ha (mem_of_below hs hab he))

private abbrev legal (a b c : Edge) : Prop :=
  let M : Finset Edge := {a,b,c}
  M.card = 3 ∧ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y

private theorem one_missing {G : Finset Edge} (hn : ¬ HasMatching G 3) {a b c : Edge}
    (hw : legal a b c) : a ∉ G ∨ b ∉ G ∨ c ∉ G := by
  by_contra! h
  apply hn
  exact ⟨{a,b,c}, by simpa [insert_subset_iff] using h, hw.1, fun _ hx _ hy hxy ↦ hw.2 _ hx _ hy hxy⟩

private inductive Cert
  | leaf
  | fork (a b c : Edge) (left middle right : Cert)

private def Cert.check : Cert → List Edge → Bool
  | .leaf, bad => decide (20 * (available bad 2).card + 13 * (available bad 3).card ≤ 728)
  | .fork a b c l m r, bad => decide (legal a b c) &&
      (l.check (a :: bad) && (m.check (b :: bad) && r.check (c :: bad)))

private theorem Cert.sound {L F : Finset Edge} (hu : (L : Set Edge).Sized 2)
    (hv : (F : Set Edge).Sized 3) (hn : ¬ HasMatching (L ∪ F) 3)
    (hs : LeftShifted L) (ht : LeftShifted F) (t : Cert) :
    ∀ bad, t.check bad = true → (∀ a ∈ bad, a ∉ L ∪ F) → 20 * L.card + 13 * F.card ≤ 728 := by
  induction t with
  | leaf =>
    intro bad ok exc
    have hL := card_le_available hu hs (fun a ha he ↦ exc a ha (mem_union_left _ he))
    have hF := card_le_available hv ht (fun a ha he ↦ exc a ha (mem_union_right _ he))
    exact (Nat.add_le_add (Nat.mul_le_mul_left 20 hL) (Nat.mul_le_mul_left 13 hF)).trans
      (of_decide_eq_true ok)
  | fork a b c l m r il im ir =>
    intro bad ok exc
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hw, hl, hm, hr⟩ := ok
    have add {e : Edge} (he : e ∉ L ∪ F) : ∀ x ∈ e :: bad, x ∉ L ∪ F := List.forall_mem_cons.mpr ⟨he, exc⟩
    rcases one_missing hn hw with h | h | h
    · exact il _ hl (add h)
    · exact im _ hm (add h)
    · exact ir _ hr (add h)

/-- Reading left to right, the three subtrees assume the first, second, or third edge absent. -/
private def certificate : Cert :=
  let z := Cert.leaf
  let f := Cert.fork
  let last (a b c : Edge) := f a b c z z z
  f {0,4} {1,5,7} {2,3,6}
    (f {0,1} {2,5,6} {3,4,7} z z (last {0,3} {1,4,7} {2,5,6}))
    (f {0,5} {1,3} {2,4,6}
      (f {1,3} {0,5,6} {2,4,7} z z (last {1,4} {2,3} {0,5,6}))
      (last {0,5} {1,2,7} {3,4,6})
      (f {0,5} {1,4} {2,3} z z (last {0,6} {1,4} {2,3,5})))
    (f {0,5} {1,4} {2,3} z z (last {0,6} {1,5} {2,3,4}))

/-- Disjointness at every fork and the numerical bound at every leaf are kernel computations. -/
private theorem certificate_ok : certificate.check [] = true := by decide +kernel

/-- In fact the eight-vertex bound for shifted layers does not require nesting. -/
theorem shifted_bound {L F : Finset (Finset (Fin 8))} (hu : (L : Set (Finset (Fin 8))).Sized 2)
    (hv : (F : Set (Finset (Fin 8))).Sized 3) (hn : ¬ HasMatching (L ∪ F) 3)
    (hs : LeftShifted L) (ht : LeftShifted F) : 20 * L.card ≤ (56 - F.card) * 13 := by
  have h := certificate.sound hu hv hn hs ht [] certificate_ok (by simp)
  omega

/-- The small `s = 2` case of the armed-frame reduction. -/
theorem frameBound_two : FrameBound 2 := by
  intro L F h hs ht _
  exact shifted_bound h.pairs h.triples h.noMatching hs ht

/-- The rank-three, three-edge-matching two-layer inequality on `Fin 8`. -/
theorem twoLayer_three_three : LayerReduction.TwoLayer 3 3 :=
  (twoLayer_iff_frameBound 2).mpr frameBound_two

end Erdos1020.TripleSmall
