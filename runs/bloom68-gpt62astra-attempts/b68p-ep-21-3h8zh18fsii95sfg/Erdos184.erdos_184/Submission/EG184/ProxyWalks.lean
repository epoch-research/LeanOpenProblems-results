import Submission.EG184.ProxyEdges

/-! # Cutting proxy cycles

Cycles not meeting `none` come entirely from `H`. For a cycle meeting `none`,
rotation preserves the edge multiset. Deleting the first and last edges then
leaves a nonempty simple path in `H` and identifies both tags.
-/

open SimpleGraph

namespace EG184.Proxy

variable {V W : Type*}

private abbrev someHom (H : SimpleGraph W) (a : W → Option V) : H →g proxy H a :=
  ⟨some, fun h ↦ h⟩

/-- A walk supported on the exterior is literally the image of a walk in `H`.
In particular no choice of a dummy value for `none` is involved. -/
private theorem unmap {H : SimpleGraph W} {a : W → Option V} {i j : Option W}
    (p : (proxy H a).Walk i j) (avoid : none ∉ p.support) {u v : W}
    (hi : i = some u) (hj : j = some v) :
    ∃ r : H.Walk u v, p.copy hi hj = r.map (someHom H a) := by
  induction p generalizing u v with
  | nil =>
    subst_vars
    obtain rfl := Option.some.inj hj
    exact ⟨.nil, rfl⟩
  | @cons i k j h p ih =>
    subst i j
    cases k with
    | none => exact (avoid (List.mem_cons_of_mem _ p.start_mem_support)).elim
    | some w =>
      obtain ⟨r, hr⟩ := ih (fun hm ↦ avoid (List.mem_cons_of_mem _ hm)) rfl rfl
      refine ⟨.cons (show H.Adj u w from h) r, ?_⟩
      change Walk.cons h p = Walk.cons h (r.map (someHom H a))
      exact congrArg (Walk.cons h) hr

/-- Multiset formula for surrounding a walk by two edges. The outside vertex
is written first in both unordered boundary edges. -/
theorem surround_edges {U : Type*} {G : SimpleGraph U} {x u v y : U} (p : G.Walk u v)
    (h₁ : G.Adj x u) (h₂ : G.Adj v y) :
    ((Walk.cons h₁ (p.concat h₂)).edges : Multiset _) =
      {s(x,u)} + (p.edges : Multiset _) + {s(y,v)} := by
  rw [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, ← Multiset.cons_coe,
    ← Multiset.singleton_add, ← Multiset.coe_add, Multiset.coe_singleton,
    (Sym2.eq_swap (a := v) (b := y)), add_assoc]

/-- The precise result of cutting the two spokes of a cycle based at `none`. -/
private theorem cut_at_none {H : SimpleGraph W} {a : W → Option V}
    {c : (proxy H a).Walk none none} (hc : c.IsCycle) :
    ∃ (u v : W) (x y : V) (r : H.Walk u v), a u = some x ∧ a v = some y ∧
      r.IsPath ∧ 0 < r.length ∧ (c.edges : Multiset _) =
        {spoke u} + (r.edges : Multiset (Sym2 W)).map (Sym2.map some) + {spoke v} := by
  obtain ⟨i, hi, t, rfl⟩ := Walk.not_nil_iff.mp hc.not_nil
  have ht := Walk.not_nil_of_isCycle_cons hc
  obtain ⟨j, p, hj, rfl⟩ : ∃ (j : Option W) (p : (proxy H a).Walk i j)
      (hj : (proxy H a).Adj j none), t = p.concat hj :=
    ⟨t.penultimate,t.dropLast,t.adj_penultimate ht,(t.concat_dropLast _).symm⟩
  rcases i with _|u
  · exact False.elim hi
  rcases j with _|v
  · exact False.elim hj
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨hp, hav⟩ := (Walk.concat_isPath_iff hj).mp ((Walk.cons_isCycle_iff _ hi).mp hc).1
  obtain ⟨r, hr⟩ := unmap p hav rfl rfl
  change p = r.map (someHom H a) at hr
  subst p
  refine ⟨u,v,x,y,r,hx,hy,hp.of_map,?_,?_⟩
  · have h := hc.three_le_length
    simp only [Walk.length_cons, Walk.length_concat, Walk.length_map] at h
    omega
  · rw [surround_edges, Walk.edges_map]
    rfl

/-- A rotation changes the list of edges, not its multiset. Thus both alternatives
below give exact ledger identities for the *original* cycle. -/
theorem cycle_cases {H : SimpleGraph W} {a : W → Option V} {i : Option W}
    {c : (proxy H a).Walk i i} (hc : c.IsCycle) :
    (∃ (w : W) (r : H.Walk w w), r.IsCycle ∧
      (c.edges : Multiset _) = (r.edges : Multiset (Sym2 W)).map (Sym2.map some)) ∨
    ∃ (u v : W) (x y : V) (r : H.Walk u v), a u = some x ∧ a v = some y ∧
      r.IsPath ∧ 0 < r.length ∧ (c.edges : Multiset _) =
        {spoke u} + (r.edges : Multiset (Sym2 W)).map (Sym2.map some) + {spoke v} := by
  classical
  by_cases hn : none ∈ c.support
  · have e : ((c.rotate none hn).edges : Multiset (Sym2 (Option W))) = (c.edges : Multiset (Sym2 (Option W))) :=
      Multiset.coe_eq_coe.mpr (c.rotate_edges none hn).perm
    right
    rw [← e]
    exact cut_at_none (hc.rotate hn)
  · left
    rcases i with _|w
    · exact (hn c.start_mem_support).elim
    obtain ⟨r, hr⟩ := unmap c hn rfl rfl
    change c = r.map (someHom H a) at hr
    subst c
    exact ⟨w,r,hc.of_map,by rw [Walk.edges_map]; rfl⟩

end EG184.Proxy
