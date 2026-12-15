import Submission.Peel

/-!
## A necessary obstruction to filling a missing edge

For a partition with an end at each side of a missing edge, set those
two ends aside. All rotations preserve the remaining multiset `r`.
In the absence of any way to restore the edge with two ends together,
the possible missing edges on the zeros of `r` have a nonempty core
of minimum degree at least two. All vertices of this core are even.
-/

namespace Erdos583
variable {V : Type*} [Fintype V] [DecidableEq V] {x y : V} {F : Multiset (Sym2 V)}
  {r : Multiset V}

def Gap (F : Multiset (Sym2 V)) (r : Multiset V) (x y : V) : Prop :=
  ∃ E, F = s(y,x) ::ₘ E ∧ Pack E (x ::ₘ y ::ₘ r)

omit [Fintype V] [DecidableEq V] in
theorem Gap.flip (g : Gap F r x y) : Gap F r y x := by
  obtain ⟨E,rfl,d⟩ := g
  exact ⟨E,by rw [Sym2.eq_swap],by rw [Multiset.cons_swap]; exact d⟩

omit [Fintype V] in
theorem Gap.site (g : Gap F r x y) (hd : Simple F) (hx : x ∉ r) :
    s(y,x) ∈ F ∧ deg F x % 2 = 0 := by
  obtain ⟨E,rfl,d⟩ := g
  have hxy : x ≠ y := by rintro rfl; exact hd.2 _ (Multiset.mem_cons_self _ _)
  refine ⟨Multiset.mem_cons_self _ _,?_⟩
  have h := d.parity x
  simp only [Multiset.count_cons_self,Multiset.count_cons,if_neg hxy,
    Multiset.count_eq_zero.mpr hx,deg] at h
  rw [deg,Multiset.countP_cons_of_pos _ (by simp)]
  omega

/-- Either restore toward the fixed end, or find a different position for the
moving end at a vertex with no end in the baseline. -/
theorem Gap.shift (g : Gap F r x y) (hd : Simple F) :
    Pack F (y ::ₘ y ::ₘ r) ∨ ∃ z, z ≠ x ∧ z ∉ r ∧ Gap F r z y := by
  obtain ⟨E,rfl,d⟩ := g
  obtain ⟨A,f,k,ha⟩ := d.arms y
  rcases ha.fan_positions hd.1 (hd.2 y) with ⟨_,_,_,d',_⟩|⟨X,hx,_,hc,hp⟩
  · exact .inl d'.pack
  right
  by_cases hz : ∃ z ∈ X, z ≠ x ∧ z ∉ r
  · obtain ⟨z,hm,hn,hz⟩ := hz
    obtain ⟨E',B,he,d',_⟩ := hp _ hm
    exact ⟨z,hn,hz,E',he,d'.pack⟩
  have hle : X.val ≤ (x ::ₘ y ::ₘ r).filter (· ∈ X) := by
    apply (Multiset.le_iff_subset X.nodup).mpr
    intro z hm
    refine Multiset.mem_filter.mpr ⟨?_,hm⟩
    by_cases heq : z = x
    · exact Multiset.mem_cons.mpr (.inl heq)
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Classical.byContradiction fun hn => hz ⟨_,hm,heq,hn⟩))
  rw [Multiset.countP_eq_card_filter] at hc
  exact (Nat.not_succ_le_self _ (hc.trans (Multiset.card_le_card hle))).elim

/-- The obstruction is internal to the even vertices missing from `r`,
not just the set of all even-degree vertices. -/
theorem Gap.core (g : Gap F r x y) (hd : Simple F) :
    (∃ v : V, Pack F (v ::ₘ v ::ₘ r)) ∨
    ∃ U : Finset V, U.Nonempty ∧ ∀ v ∈ U, v ∉ r ∧ deg F v % 2 = 0 ∧
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ s(v,a) ∈ F ∧ s(v,b) ∈ F ∧
        Gap F r a v ∧ Gap F r b v := by
  classical
  by_cases h : ∃ v : V, Pack F (v ::ₘ v ::ₘ r)
  · exact .inl h
  have next (u v : V) (d : Gap F r u v) : ∃ w, w ≠ u ∧ w ∉ r ∧ Gap F r w v :=
    (d.shift hd).resolve_left fun p => h ⟨v,p⟩
  let U := Finset.univ.filter fun v => v ∉ r ∧ ∃ a, a ∉ r ∧ Gap F r a v
  have memU (u v : V) (hu : u ∉ r) (hv : v ∉ r) (d : Gap F r u v) : v ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,u,hu,d⟩
  obtain ⟨z,_,hz,gz⟩ := next x y g
  obtain ⟨w,_,hw,gw⟩ := next y z gz.flip
  refine .inr ⟨U,⟨z,memU w z hw hz gw⟩,?_⟩
  intro v hv
  obtain ⟨_,hv',a,ha,ga⟩ := Finset.mem_filter.mp hv
  obtain ⟨b,hne,hb,gb⟩ := next _ _ ga
  exact ⟨hv',(ga.flip.site hd hv').2,a,memU _ _ hv' ha ga.flip,b,memU _ _ hv' hb gb.flip,
    hne.symm,(ga.site hd ha).1,(gb.site hd hb).1,ga,gb⟩

/-- Restore an edge when every nonempty set of missing even vertices
has a vertex with at most one neighbor in the set. -/
theorem Gap.fill (g : Gap F r x y) (hd : Simple F)
    (h : ∀ U : Finset V, U.Nonempty → (∀ v ∈ U, v ∉ r ∧ deg F v % 2 = 0) →
      ∃ v ∈ U, ∀ a ∈ U, ∀ b ∈ U, s(v,a) ∈ F → s(v,b) ∈ F → a = b) :
    ∃ v : V, Pack F (v ::ₘ v ::ₘ r) := by
  rcases g.core hd with e|⟨U,hU,hh⟩
  · exact e
  obtain ⟨v,hv,hv'⟩ := h U hU fun v hm => ⟨(hh v hm).1,(hh v hm).2.1⟩
  obtain ⟨_,_,a,ha,b,hb,hne,h1,h2,_⟩ := hh v hv
  exact (hne (hv' a ha b hb h1 h2)).elim

end Erdos583
