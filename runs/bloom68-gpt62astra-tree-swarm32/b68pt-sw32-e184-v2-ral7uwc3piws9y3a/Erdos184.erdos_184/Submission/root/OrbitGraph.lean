import FormalConjecturesUtil

/-! # Cycle subgraphs obtained from simple orbits of an oriented edge permutation -/

namespace Erdos184

open SimpleGraph
open scoped Classical

namespace OrbitGraph

variable {V E : Type*} (G : SimpleGraph V) (p : Equiv.Perm E) (t : E → V)
variable (hG : ∀ e, G.Adj (t e) (t (p e)))

private def piece (a : E) : G.Subgraph where
  verts := {v | ∃ e, p.SameCycle a e ∧ t e = v}
  Adj v w := ∃ e, p.SameCycle a e ∧ s(t e, t (p e)) = s(v, w)
  adj_sub := by
    rintro v w ⟨e, _, h⟩
    rw [← G.mem_edgeSet, ← h]
    exact hG e
  edge_vert := by
    rintro v w ⟨e, he, h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · exact ⟨e, he, h.1⟩
    · exact ⟨p e, (Equiv.Perm.sameCycle_apply_right).mpr he, h.2⟩
  symm := ⟨by
    intro v w
    rintro ⟨e, he, h⟩
    exact ⟨e, he, h.trans (Sym2.eq_swap)⟩⟩

private theorem mem_piece (a : E) (d : Sym2 V) :
    d ∈ (piece G p t hG a).edgeSet ↔ ∃ e, p.SameCycle a e ∧ s(t e, t (p e)) = d := by
  induction d using Sym2.ind with | h x y => rfl

private def point {a e : E} (h : p.SameCycle a e) : (piece G p t hG a).verts :=
  ⟨t e, e, h, rfl⟩

private theorem next_adj {a e : E} (he : p.SameCycle a e) :
    (piece G p t hG a).coe.Adj (point G p t hG he)
      (point G p t hG (Equiv.Perm.sameCycle_apply_right.mpr he)) :=
  ⟨e, he, rfl⟩

private theorem pow_reach (a : E) (n : ℕ) :
    (piece G p t hG a).coe.Reachable (point G p t hG (Equiv.Perm.SameCycle.refl p a))
      (point G p t hG (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl p a) : p.SameCycle a ((p ^ n) a))) := by
  induction n with
  | zero => simpa [point] using @SimpleGraph.Reachable.refl _ (piece G p t hG a).coe (point G p t hG (Equiv.Perm.SameCycle.refl p a))
  | succ i ih =>
    have ha : p.SameCycle a ((p ^ i) a) := Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl p a)
    have hj := (next_adj G p t hG ha).reachable
    simpa [point, pow_succ', Equiv.Perm.mul_apply] using ih.trans hj

private theorem connected [Finite E] (a : E) : (piece G p t hG a).coe.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨point G p t hG (Equiv.Perm.SameCycle.refl p a), ?_⟩
  rintro ⟨v, e, he, rfl⟩
  obtain ⟨n, hn⟩ := he.exists_nat_pow_eq
  simpa [point, hn] using pow_reach G p t hG a n

private theorem regular [Fintype V] (a : E)
    (hinj : Function.Injective fun e => s(t e, t (p e)))
    (hsim : ∀ e f, p.SameCycle e f → t e = t f → e = f) :
    (piece G p t hG a).coe.IsRegularOfDegree 2 := by
  classical
  rintro ⟨v, e, he, rfl⟩
  have hn : p.SameCycle a (p e) := Equiv.Perm.sameCycle_apply_right.mpr he
  have hp : p.SameCycle a (p.symm e) := Equiv.Perm.sameCycle_symm_apply_right.mpr he
  let vn := point G p t hG hn
  let vp := point G p t hG hp
  have hne : vp ≠ vn := by
    intro h
    have h' : t (p.symm e) = t (p e) := congrArg Subtype.val h
    have hd : s(t (p.symm e), t (p (p.symm e))) = s(t e, t (p e)) := by
      simp only [Equiv.apply_symm_apply, h']
      exact Sym2.eq_swap
    have h'' := hinj hd
    exact (hG (p.symm e)).ne (by simpa using congrArg t h'')
  have hset : (piece G p t hG a).coe.neighborFinset (point G p t hG he) = {vp, vn} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨f, hf, hd⟩
      rcases Sym2.eq_iff.mp hd with h | h
      · have : f = e := hsim f e (hf.symm.trans he) h.1
        subst f
        exact Or.inr (Subtype.ext h.2.symm)
      · have hc : p.SameCycle (p f) e := Equiv.Perm.sameCycle_apply_left.mpr (hf.symm.trans he)
        have hh := hsim (p f) e hc h.2
        have : f = p.symm e := (Equiv.eq_symm_apply p).mpr hh
        subst f
        exact Or.inl (Subtype.ext h.1.symm)
    · rintro (rfl | rfl)
      · refine ⟨p.symm e, hp, ?_⟩
        change s(t (p.symm e), t (p (p.symm e))) = s(t e, t (p.symm e))
        rw [p.apply_symm_apply]
        exact Sym2.eq_swap
      · exact ⟨e, he, rfl⟩
  change ((piece G p t hG a).coe.neighborFinset (point G p t hG he)).card = 2
  simp [hset, hne]

private theorem piece_eq_of_same {a b : E} (hab : p.SameCycle a b) :
    piece G p t hG a = piece G p t hG b := by
  ext x y
  · constructor <;> rintro ⟨e, h, rfl⟩
    · exact ⟨e, hab.symm.trans h, rfl⟩
    · exact ⟨e, hab.trans h, rfl⟩
  · constructor <;> rintro ⟨e, h, hc⟩
    · exact ⟨e, hab.symm.trans h, hc⟩
    · exact ⟨e, hab.trans h, hc⟩

end OrbitGraph

/-- A permutation of the edges of a finite graph whose orbits are simple cyclically directed
trails gives a decomposition into at most one connected 2-regular subgraph per orbit. -/
theorem orbitGraphDecomp {V E : Type*} [Fintype V] [Fintype E]
    (G : SimpleGraph V) (p : Equiv.Perm E) (t : E → V)
    (hinj : Function.Injective fun e => s(t e, t (p e)))
    (hc : Set.range (fun e => s(t e, t (p e))) = G.edgeSet)
    (hsim : ∀ e f, p.SameCycle e f → t e = t f → e = f)
    (R : Finset E) (hr : ∀ e, ∃ a ∈ R, p.SameCycle a e) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ R.card := by
  classical
  have hG : ∀ e, G.Adj (t e) (t (p e)) := by
    intro e
    rw [← G.mem_edgeSet, ← hc]
    exact ⟨e, rfl⟩
  let F := OrbitGraph.piece G p t hG
  refine ⟨R.image F, ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro H hH
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨OrbitGraph.connected G p t hG a, OrbitGraph.regular G p t hG a hinj hsim⟩
  · intro X hX Y hY hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hY
    change Disjoint (F a).edgeSet (F b).edgeSet
    rw [Set.disjoint_left]
    intro d h1 h2
    obtain ⟨e, he, hd⟩ := (OrbitGraph.mem_piece G p t hG a d).mp h1
    obtain ⟨f, hf, hf'⟩ := (OrbitGraph.mem_piece G p t hG b d).mp h2
    have hef := hinj (hd.trans hf'.symm)
    apply hxy
    subst f
    exact OrbitGraph.piece_eq_of_same G p t hG (he.trans hf.symm)
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun H => Set.iUnion_subset fun _ => H.edgeSet_subset
    · intro d hd
      have ⟨e, hde⟩ := hc.ge hd
      obtain ⟨a, ha, hae⟩ := hr e
      exact Set.mem_iUnion₂.mpr ⟨F a, Finset.mem_image_of_mem F ha,
        (OrbitGraph.mem_piece G p t hG a d).mpr ⟨e, hae, hde⟩⟩

end Erdos184
