import Submission.Basic

/-!
# Locally compatible edge patterns differ by a cut

A Boolean edge labeling which is a cut on every set of at most `L` vertices
is a cut globally whenever each connected component has walks of length at
most `R` between its vertices and `2 * R + 2 ≤ L`.  We choose a root in each
component and take the XOR along independently chosen short root walks.
Two such walks have at most `2 * R + 2` vertices in their combined support,
so a local potential on that support proves the required edge identity.

Applying this to the XOR of two locally compatible exceptional-edge patterns
gives `exists_switchOn_of_localCompatible`.  No finiteness assumption on the
ambient vertex type is needed.
-/

namespace Erdos74Proof

universe u
variable {V : Type u}

private lemma bool_xor_eq_iff (a b c d : Bool) :
    Bool.xor a b = Bool.xor c d ↔ (a = b ↔ c = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two compatible colorings on the same set give a switching potential by XOR. -/
lemma CompatibleOn.exists_switchOn {G : SimpleGraph V} {S : Set V}
    {E F : Finset (V × V)} (hE : CompatibleOn G E S) (hF : CompatibleOn G F S) :
    ∃ p : V → Bool, SwitchOn G S E F p := by
  obtain ⟨a, ha⟩ := hE
  obtain ⟨b, hb⟩ := hF
  refine ⟨fun v => Bool.xor (a v) (b v), ?_⟩
  intro v w hv hw hadj
  change Bool.xor (a v) (b v) = Bool.xor (a w) (b w) ↔ _
  rw [← ha hv hw hadj, ← hb hv hw hadj]
  cases a v <;> cases a w <;> cases b v <;> cases b w <;> decide

/-- The XOR of the labels of the successive ordered edges of a walk. -/
private def walkXor {G : SimpleGraph V} (label : V → V → Bool) {x y : V} :
    G.Walk x y → Bool
  | .nil => false
  | .cons' x z _ _ P => Bool.xor (label x z) (walkXor label P)

/-- A potential on the support of a walk telescopes its edge-label XOR. -/
private lemma walkXor_eq_of_potential {G : SimpleGraph V} (label : V → V → Bool)
    (d : V → Bool) (T : Set V)
    (hd : ∀ ⦃v w : V⦄, v ∈ T → w ∈ T → G.Adj v w →
      label v w = Bool.xor (d v) (d w))
    {x y : V} (P : G.Walk x y) (hP : ∀ z ∈ P.support, z ∈ T) :
    walkXor label P = Bool.xor (d x) (d y) := by
  revert hP
  induction P with
  | nil =>
      intro _
      simp [walkXor]
  | @cons x z y hadj P ih =>
      intro hP
      have hx : x ∈ T := hP x (by simp)
      have hz : z ∈ T := hP z (List.mem_cons_of_mem _ P.start_mem_support)
      have htail : ∀ t ∈ P.support, t ∈ T :=
        fun t ht => hP t (List.mem_cons_of_mem _ ht)
      rw [walkXor, hd hx hz hadj, ih htail]
      cases d x <;> cases d z <;> cases d y <;> rfl

/-- Local Boolean edge potentials glue globally when connected pairs admit
uniformly short walks.  The finite test set is the union of two root-walk supports. -/
theorem exists_bool_potential_of_bounded_paths (G : SimpleGraph V)
    (label : V → V → Bool) (R L : ℕ)
    (hlocal : ∀ T : Finset V, T.card ≤ L →
      ∃ d : V → Bool, ∀ ⦃x y : V⦄, x ∈ T → y ∈ T → G.Adj x y →
        label x y = Bool.xor (d x) (d y))
    (hsize : 2 * R + 2 ≤ L)
    (hpaths : ∀ x y : V, G.Reachable x y →
      ∃ P : G.Walk x y, P.length ≤ R) :
    ∃ p : V → Bool, ∀ ⦃x y : V⦄, G.Adj x y →
      label x y = Bool.xor (p x) (p y) := by
  classical
  let root : V → V := fun x => (G.connectedComponentMk x).out
  have hreach (x : V) : G.Reachable (root x) x :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk x).out_eq
  have hshort (x : V) : ∃ P : G.Walk (root x) x, P.length ≤ R :=
    hpaths (root x) x (hreach x)
  choose P hP using hshort
  refine ⟨fun x => walkXor label (P x), ?_⟩
  intro x y hadj
  have hroot : root x = root y :=
    congrArg (fun C : G.ConnectedComponent => C.out)
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
  let T : Finset V := (P x).support.toFinset ∪ (P y).support.toFinset
  have hT : T.card ≤ L := by
    calc
      T.card ≤ (P x).support.toFinset.card + (P y).support.toFinset.card :=
        Finset.card_union_le _ _
      _ ≤ ((P x).length + 1) + ((P y).length + 1) := by
        simpa only [SimpleGraph.Walk.length_support] using
          Nat.add_le_add (List.toFinset_card_le (P x).support)
            (List.toFinset_card_le (P y).support)
      _ ≤ 2 * R + 2 := by
        have hx := hP x
        have hy := hP y
        omega
      _ ≤ L := hsize
  obtain ⟨d, hd⟩ := hlocal T hT
  have hxT : ∀ z ∈ (P x).support, z ∈ T := by
    intro z hz
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr hz)
  have hyT : ∀ z ∈ (P y).support, z ∈ T := by
    intro z hz
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
  have hpx := walkXor_eq_of_potential label d (T : Set V) hd (P x) hxT
  have hpy := walkXor_eq_of_potential label d (T : Set V) hd (P y) hyT
  change label x y = Bool.xor (walkXor label (P x)) (walkXor label (P y))
  rw [hpx, hpy, hroot, hd (hxT x (P x).end_mem_support) (hyT y (P y).end_mem_support) hadj]
  cases d (root y) <;> cases d x <;> cases d y <;> rfl

/-- On a set whose induced connected components have walk diameter at most `R`,
two patterns compatible on all sets of size at most `L ≥ 2 * R + 2` differ by a cut.
The potential is extended by `false` outside `S`; empty sets and empty graphs
require no separate assumptions. -/
theorem exists_switchOn_of_localCompatible (G : SimpleGraph V) (S : Set V)
    (E F : Finset (V × V)) (R L : ℕ)
    (hE : LocalCompatible G E L) (hF : LocalCompatible G F L)
    (hsize : 2 * R + 2 ≤ L)
    (hpaths : ∀ x y : S, (G.induce S).Reachable x y →
      ∃ P : (G.induce S).Walk x y, P.length ≤ R) :
    ∃ p : V → Bool, SwitchOn G S E F p := by
  classical
  let label : S → S → Bool := fun v w =>
    Bool.xor (decide ((v.val, w.val) ∈ E)) (decide ((v.val, w.val) ∈ F))
  have hlocal (T : Finset S) (hT : T.card ≤ L) :
      ∃ d : S → Bool, ∀ ⦃x y : S⦄, x ∈ T → y ∈ T → (G.induce S).Adj x y →
        label x y = Bool.xor (d x) (d y) := by
    let U : Finset V := T.image Subtype.val
    have hU : U.card ≤ L := Finset.card_image_le.trans hT
    obtain ⟨d, hd⟩ := (hE U hU).exists_switchOn (hF U hU)
    refine ⟨fun v => d v.val, ?_⟩
    intro x y hx hy hadj
    have hxy := hd (Finset.mem_image_of_mem Subtype.val hx)
      (Finset.mem_image_of_mem Subtype.val hy) hadj
    exact (bool_xor_eq_iff _ _ _ _).mpr (decide_eq_decide.trans hxy.symm)
  obtain ⟨q, hq⟩ := exists_bool_potential_of_bounded_paths (G.induce S) label R L
    hlocal hsize hpaths
  let p : V → Bool := fun v => if hv : v ∈ S then q ⟨v, hv⟩ else false
  refine ⟨p, ?_⟩
  intro v w hv hw hadj
  have hxy := (bool_xor_eq_iff _ _ _ _).mp
    (hq (x := ⟨v, hv⟩) (y := ⟨w, hw⟩) hadj)
  have hsame : q ⟨v, hv⟩ = q ⟨w, hw⟩ ↔ ((v, w) ∈ E ↔ (v, w) ∈ F) :=
    hxy.symm.trans decide_eq_decide
  simpa only [p, dif_pos hv, dif_pos hw] using hsame

end Erdos74Proof
