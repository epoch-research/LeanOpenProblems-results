import Submission.WireRoot

/-! Global finite Janzer counting and bad-dart rerouting for labelled multigraphs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict.Net
universe u v w
variable {V : Type u} {E : Type v} {L : Type w} (G : Net V E)

def exposed (vertex : V → Finset L) (foot : E → Finset L) (e : E) : Finset L :=
  vertex (G.src e) ∪ foot e

def tagged (vertex : V → Finset L) (foot block : E → Finset L) (e : E) : Finset L :=
  (vertex (G.src e) ∪ vertex (G.dst e)) ∪ (foot e ∪ block e)

theorem tagged_card (vertex : V → Finset L) (foot block : E → Finset L) {v f b : ℕ}
    (hv : ∀ x, (vertex x).card ≤ v) (hf : ∀ e, (foot e).card ≤ f)
    (hb : ∀ e, (block e).card ≤ b) (e : E) : (G.tagged vertex foot block e).card ≤ (v+v)+(f+b) :=
  (Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add (hv _) (hv _)))
    ((Finset.card_union_le ..).trans (Nat.add_le_add (hf _) (hb _))))

theorem Reversal.tagged_flip (R : G.Reversal) (vertex : V → Finset L) (foot block : E → Finset L)
    (hf : ∀ e, foot (R.flip e) = foot e) (hb : ∀ e, block (R.flip e) = block e) (e : E) :
    G.tagged vertex foot block (R.flip e) = G.tagged vertex foot block e := by
  simp only [tagged,R.src_flip,R.dst_flip,hf,hb,Finset.union_comm (vertex (G.dst e))]

theorem hits_of_meet {k t : ℕ} (cap : ∀ x y : V, Finset (G.Fibre x y))
    (unknown tag : E → Finset L) (c : G.Closed (period k)) (ht : 0 < t) (hj : t ≤ k+1)
    (he : (G.view k c).2.2.1 ∈ cap (G.view k c).1 (G.view k c).2.1)
    (h : ¬Disjoint (unknown (G.dart c 0)) (tag (G.dart c t))) :
    G.Hits (G.labelRule k cap unknown tag) c := by
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp h
  rw [G.view_dart] at ha
  apply Finset.mem_filter.mpr
  refine ⟨he,a,?_,ha⟩
  exact Finset.mem_biUnion.mpr ⟨G.dart c t,List.mem_toFinset.mpr (G.mem_front c ht hj),hb⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- Exact union bound covering all pairs of conflict positions. The finite family of
`cap`s covers possible directions of the incoming dart (e.g. two disjoint directions
in the bipartite case). Each summand can use its *own* opposite-side degree bounds. -/
theorem dirty_le_rooted {I : Type*} [Fintype I] (R : G.Reversal) (k : ℕ)
    (cap : I → ∀ x y : V, Finset (G.Fibre x y))
    (hcover : ∀ x y (e : G.Fibre x y), ∃ i, e ∈ cap i x y)
    (vertex : V → Finset L) (foot tag : E → Finset L)
    (hf : ∀ e, foot (R.flip e) = foot e) (ht : ∀ e, tag (R.flip e) = tag e) :
    (univ.filter fun c : G.Closed (period k) => ¬Clean vertex foot tag c).card ≤
      (2*(period k+1)) * ∑ i, G.bad (G.labelRule k (cap i) (G.exposed vertex foot) tag) := by
  let F := Bool × Fin (period k+1)
  let rule i := G.labelRule k (cap i) (G.exposed vertex foot) tag
  let A (o : F × I) : Finset (G.Closed (period k)) :=
    univ.filter fun c => G.Hits (rule o.2) (frame R o.1.1 o.1.2 c)
  have sub : (univ.filter fun c : G.Closed (period k) => ¬Clean vertex foot tag c) ⊆ univ.biUnion A := by
    intro c hc
    by_contra hn
    exact (mem_filter.mp hc).2 (clean_of_frames R vertex foot tag hf ht c (by
      intro d a t hp hj
      dsimp only
      by_contra h
      let c' := frame R d a c
      obtain ⟨i,he⟩ := hcover (G.view k c').1 (G.view k c').2.1 (G.view k c').2.2.1
      have hit := G.hits_of_meet (cap i) (G.exposed vertex foot) tag c' hp hj he h
      exact hn (mem_biUnion.mpr ⟨((d,a),i),mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)))
  have cardA (o : F × I) : (A o).card = G.bad (rule o.2) := by
    let f := frame R o.1.1 o.1.2
    apply Finset.card_bij (fun c _ => f c)
    · intro c hc; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩
    · intro c _ c' _ hh; exact f.injective hh
    · intro c hc
      refine ⟨f.symm c,?_,f.apply_symm_apply c⟩
      exact mem_filter.mpr ⟨mem_univ _,show G.Hits (rule o.2) (f (f.symm c)) by
        rw [f.apply_symm_apply]; exact (mem_filter.mp hc).2⟩
  calc
    _ ≤ (univ.biUnion A).card := card_le_card sub
    _ ≤ ∑ o, (A o).card := card_biUnion_le
    _ = _ := by simp [cardA,Fintype.sum_prod_type,F,rule,Nat.mul_assoc]

/-- Count ALL dirty labelled 2j-cycles in a finite auxiliary multigraph.
Use `k=j-1`. An entry of `cap i x y` is a *particular* oriented multiedge, so all
hypotheses are counts with multiplicity. `D i` is a maximum outgoing degree; `t i`
is the load of an original label among candidate darts INCOMING at a fixed head.
No bound on the number of darts that put a particular label in a blocker. -/
theorem dirty_count {I : Type*} [Fintype I] (R : G.Reversal) (k : ℕ)
    (cap : I → ∀ x y : V, Finset (G.Fibre x y)) (D t : I → ℕ)
    (hcover : ∀ x y (e : G.Fibre x y), ∃ i, e ∈ cap i x y)
    (vertex : V → Finset L) (foot block : E → Finset L)
    (hf : ∀ e, foot (R.flip e) = foot e) (hb : ∀ e, block (R.flip e) = block e)
    {B : ℕ} (hB : ∀ e, (G.tagged vertex foot block e).card ≤ B)
    (hD : ∀ i x, ∑ y, (cap i x y).card ≤ D i)
    (ht : ∀ i y a, ∑ x, ((cap i x y).filter fun e => a ∈ G.exposed vertex foot e.val).card ≤ t i) :
    ((univ.filter fun c : G.Closed (period k) => ¬Clean vertex foot (G.tagged vertex foot block) c).card : ℝ) ≤
      (2*(period k+1):ℕ) * ∑ i, Real.sqrt
        ((D i * halfTrace G.mult k) * (((k+1)*B*t i : ℕ) * halfTrace G.mult (k+1))) := by
  have h := G.dirty_le_rooted R k cap hcover vertex foot (G.tagged vertex foot block) hf
    (Reversal.tagged_flip G R vertex foot block hf hb)
  apply (Nat.cast_le.mpr h : (_ : ℝ) ≤ _).trans
  rw [Nat.cast_mul,Nat.cast_sum]
  gcongr with i
  exact Real.le_sqrt_of_sq_le (G.labelBad_sq_le k (cap i) (G.exposed vertex foot)
    (G.tagged vertex foot block) (hD i) hB (ht i))

/-- Fully finite, asymmetric clean-cycle criterion, ready for either a density
lower bound on `halfTrace` or direct computation. -/
theorem exists_clean {I : Type*} [Fintype I] (R : G.Reversal) (k : ℕ)
    (cap : I → ∀ x y : V, Finset (G.Fibre x y)) (D t : I → ℕ)
    (hcover : ∀ x y (e : G.Fibre x y), ∃ i, e ∈ cap i x y)
    (vertex : V → Finset L) (foot block : E → Finset L)
    (hf : ∀ e, foot (R.flip e) = foot e) (hb : ∀ e, block (R.flip e) = block e)
    {B : ℕ} (hB : ∀ e, (G.tagged vertex foot block e).card ≤ B)
    (hD : ∀ i x, ∑ y, (cap i x y).card ≤ D i)
    (ht : ∀ i y a, ∑ x, ((cap i x y).filter fun e => a ∈ G.exposed vertex foot e.val).card ≤ t i)
    (hdense : (2*(period k+1):ℕ) * ∑ i, Real.sqrt
        ((D i * halfTrace G.mult k) * (((k+1)*B*t i : ℕ) * halfTrace G.mult (k+1))) <
      halfTrace G.mult (k+1)) :
    ∃ c : G.Closed (period k), Clean vertex foot (G.tagged vertex foot block) c := by
  have h := (G.dirty_count R k cap D t hcover vertex foot block hf hb hB hD ht).trans_lt hdense
  rw [← R.card_closed] at h
  by_contra! H
  simp [H] at h

end Erdos713.WireConflict.Net
