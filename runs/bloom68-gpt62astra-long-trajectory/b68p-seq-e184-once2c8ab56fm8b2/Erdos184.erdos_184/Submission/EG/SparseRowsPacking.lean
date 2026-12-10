import Submission.EG.SparseRowsColor

/-! Accounting for partial packings, before converting the oriented edges to paths. -/

namespace EG.SparseRows

def word (b : Edge) : List ℕ := [b.1, b.2]

def render (rs : List (List Edge)) : List Row := rs.map (List.map word)

def keys (rs : List (List Edge)) : List Edge := rs.flatten.map key

theorem word_toFinset (b : Edge) : (word b).toFinset = verts b := by simp [word, verts]

theorem segment_on {D : Finset ℕ} {K : Edges} (hK : On D K) {b : Edge} (hb : key b ∈ K) :
    b.1 ∈ D ∧ b.2 ∈ D ∧ b.1 ≠ b.2 := by
  have h := hK _ hb
  rcases le_total b.1 b.2 with hle | hle
  · rw [key_eq hle] at h
    exact ⟨h.1, h.2.1, h.2.2.ne⟩
  · simp only [key, edge, min_eq_right hle, max_eq_left hle] at h
    exact ⟨h.2.1, h.1, h.2.2.ne'⟩

def Good (f : ℕ → ℕ) (d : ℕ) (r : List Edge) : Prop :=
  r ≠ [] ∧ (r.flatMap word).Nodup ∧ Joined f (r.map word) ∧ r.length ≤ 2*d

/-- `keys` lists the edges used by the rows; the unused edges are kept in `F`. -/
structure Packing (f : ℕ → ℕ) (d : ℕ) (K : Edges) (rs : List (List Edge)) (F : Edges) : Prop where
  good : ∀ r ∈ rs, Good f d r
  distinct : (keys rs).Nodup
  sub : (keys rs).toFinset ⊆ K
  extra : F ⊆ K
  cover : K ⊆ (keys rs).toFinset ∪ F

theorem Packing.unused (f : ℕ → ℕ) (d : ℕ) (K : Edges) : Packing f d K [] K := by
  constructor <;> simp [keys]

theorem Packing.single {f d r K} (hgood : Good f d r) (hd : (r.map key).Nodup)
    (heq : (r.map key).toFinset = K) : Packing f d K [r] ∅ := by
  constructor <;> simp [keys, hgood, hd, heq]

/-- Packings of disjoint sets may be concatenated: the distinct-key invariant is global. -/
theorem Packing.append {f d K A rs ts F H} (p : Packing f d K rs F) (q : Packing f d A ts H)
    (hdis : Disjoint K A) : Packing f d (K ∪ A) (rs ++ ts) (F ∪ H) := by
  have hk : keys (rs ++ ts) = keys rs ++ keys ts := by simp only [keys, List.flatten_append, List.map_append]
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim (p.good _) (q.good _)
  · rw [hk, List.nodup_append']
    exact ⟨p.distinct, q.distinct, List.disjoint_toFinset_iff_disjoint.mp (hdis.mono p.sub q.sub)⟩
  · rw [hk, List.toFinset_append]
    exact Finset.union_subset_union p.sub q.sub
  · exact Finset.union_subset_union p.extra q.extra
  · rw [hk, List.toFinset_append]
    have h := Finset.union_subset_union p.cover q.cover
    convert h using 1; ac_rfl

end EG.SparseRows
