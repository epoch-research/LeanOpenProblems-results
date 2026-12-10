import Submission.Proof.BalanceSquare

/-! Physical-edge incidences: each square is counted ONCE at an undirected edge. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def AtEdge (G : SimpleGraph V) (r : Rung V) (q : SquareKey V) : Prop :=
  ∃ s, IsSquare G r s ∧ squareKey r s = q

theorem atEdge_swap {G : SimpleGraph V} (r : Rung V) (q : SquareKey V) :
    AtEdge G r.swap q ↔ AtEdge G r q := by
  constructor
  · rintro ⟨s,hs,hq⟩
    exact ⟨s.swap, by simpa only [Prod.swap_swap] using hs.swap, by
      rw [← squareKey_swap r s.swap, Prod.swap_swap]
      exact hq⟩
  · rintro ⟨s,hs,hq⟩
    exact ⟨s.swap, hs.swap, (squareKey_swap r s).trans hq⟩

theorem key_right_unique {G : SimpleGraph V} {r s t : Rung V}
    (h : IsSquare G r s) (hk : squareKey r t = squareKey r s) : t = s := by
  classical
  have ht := (key_eq_iff_mem_orbit r s r t).mp hk
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩
  simpa [orbit, Prod.swap, h1,h2,h3,h4,h5,h6, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6] using ht

theorem atEdge_mem_square {G : SimpleGraph V} {r : Rung V} {q : SquareKey V}
    (h : AtEdge G r q) : q ∈ squares G := by
  obtain ⟨s,hs,rfl⟩ := h
  exact mem_image.mpr ⟨(r,s), by simpa [orientations] using hs, rfl⟩

/-- Unordered physical edge membership of the actual ordinary square. -/
def Incident (G : SimpleGraph V) (q : SquareKey V) (e : Sym2 V) : Prop :=
  ∃ r : Rung V, s(r.1,r.2) = e ∧ AtEdge G r q

@[simp] theorem incident_mk (G : SimpleGraph V) (q : SquareKey V) (r : Rung V) :
    Incident G q s(r.1,r.2) ↔ AtEdge G r q := by
  rcases r with ⟨c,d⟩
  constructor
  · rintro ⟨⟨a,b⟩,he,hq⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hq
    · exact (atEdge_swap (b,a) q).mp hq
  · intro h
    exact ⟨(c,d),rfl,h⟩

theorem incident_mem_edges {G : SimpleGraph V} [DecidableRel G.Adj] {q : SquareKey V} {e : Sym2 V}
    (h : Incident G q e) : e ∈ G.edgeFinset := by
  obtain ⟨r,rfl,s,hs,_⟩ := h
  exact SimpleGraph.mem_edgeFinset.mpr hs.2.2.2.2.2.2.1

theorem sum_mask_subset {A : Type*} [DecidableEq A] (S Q : Finset A) (hQ : Q ⊆ S) (f : A → ℝ) :
    (∑ q ∈ S, if q ∈ Q then f q else 0) = ∑ q ∈ Q, f q := by
  have he : S.filter (· ∈ Q) = Q := by
    ext q
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hQ h,h⟩⟩
  rw [← sum_filter, he]

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

/-- Load is the sum of weights of actual squares incident to this edge, without multiplicity. -/
theorem load_eq_atEdge (r : Rung V) :
    w.load r = ∑ q ∈ squares G, if AtEdge G r q then w.weight q else 0 := by
  classical
  let S : Finset (Rung V) := univ.filter (IsSquare G r)
  have he : S.image (squareKey r) = (squares G).filter (AtEdge G r) := by
    ext q
    constructor
    · intro h
      obtain ⟨s,hs,hq⟩ := mem_image.mp h
      have hh : AtEdge G r q := ⟨s,(mem_filter.mp hs).2,hq⟩
      exact mem_filter.mpr ⟨atEdge_mem_square hh,hh⟩
    · intro h
      obtain ⟨s,hs,hq⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,hq⟩
  have hi : ∀ a ∈ S, ∀ b ∈ S, squareKey r a = squareKey r b → a = b := by
    intro a ha b _ hk
    exact (key_right_unique (mem_filter.mp ha).2 hk.symm).symm
  calc
    w.load r = ∑ s ∈ S, w.weight (squareKey r s) := by simp [load,kernel,S,sum_filter]
    _ = ∑ q ∈ S.image (squareKey r), w.weight q := (sum_image hi).symm
    _ = _ := by rw [he, sum_filter]

theorem load_eq_incident (r : Rung V) :
    w.load r = ∑ q ∈ squares G, if Incident G q s(r.1,r.2) then w.weight q else 0 := by
  simpa only [incident_mk] using w.load_eq_atEdge r

/-- Real restriction of square weights, not a change of host or a rounding to naturals. -/
def restrict (Q : Finset (SquareKey V)) : SquareWeight G where
  weight q := if q ∈ Q then w.weight q else 0
  nonneg q := by split_ifs <;> first | exact w.nonneg q | exact le_rfl

theorem restrict_le (Q : Finset (SquareKey V)) (q : SquareKey V) : (w.restrict Q).weight q ≤ w.weight q := by
  change (if q ∈ Q then w.weight q else 0) ≤ _
  split_ifs <;> first | exact le_rfl | exact w.nonneg q

theorem kernel_mono {v : SquareWeight G} (h : ∀ q, v.weight q ≤ w.weight q) (r s : Rung V) :
    v.kernel r s ≤ w.kernel r s := by
  unfold kernel
  split_ifs <;> first | exact h _ | exact le_rfl

theorem load_mono {v : SquareWeight G} (h : ∀ q, v.weight q ≤ w.weight q) (r : Rung V) :
    v.load r ≤ w.load r := sum_le_sum (fun s _ => w.kernel_mono h r s)

theorem restrict_mass (Q : Finset (SquareKey V)) (hQ : Q ⊆ squares G) :
    (w.restrict Q).mass = ∑ q ∈ Q, w.weight q := sum_mask_subset _ _ hQ _

theorem restrict_load (Q : Finset (SquareKey V)) (hQ : Q ⊆ squares G) (r : Rung V) :
    (w.restrict Q).load r = ∑ q ∈ Q, if Incident G q s(r.1,r.2) then w.weight q else 0 := by
  rw [(w.restrict Q).load_eq_incident]
  calc
    _ = ∑ q ∈ squares G, if q ∈ Q then (if Incident G q s(r.1,r.2) then w.weight q else 0) else 0 := by
      apply sum_congr rfl
      intro q _
      by_cases h1 : q ∈ Q <;> by_cases h2 : Incident G q s(r.1,r.2) <;> simp [restrict,h1,h2]
    _ = _ := sum_mask_subset _ _ hQ _

end SquareWeight
end
end Balance713
