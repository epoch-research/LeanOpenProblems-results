import Submission.PLBase

/-! Transfer a missing edge by switching a set of endpoint slots simultaneously. -/

namespace Erdos184.PL

open scoped BigOperators

universe u

/-- On the part reachable from `v`, the partial successor has exactly one missing value.
Filling it with `v` gives a permutation; filling it with `u` instead transfers an end. -/
private theorem reachable_ends {V : Type*} [Fintype V] (u v : V) (huv : u ≠ v)
    (next : V → Option V)
    (hinj : ∀ x y w, next x = some w → next y = some w → x = y)
    (hu : ∀ x, next x ≠ some u) (hv : ∀ x, next x ≠ some v) :
    ∃ (R : Finset V) (z : V), (∀ x ∈ R, x ≠ u) ∧
      (∀ x ∈ R, next x = none → x = z) ∧
      (∑ x ∈ R, opts (next x)) + {v} = ∑ x ∈ R, ({x} : Multiset V) ∧
      (∑ x ∈ R, ({(next x).getD u} : Multiset V)) = (∑ x ∈ R, opts (next x)) + {u} := by
  classical
  let step (x y : V) := next x = some y
  let R := Finset.univ.filter (Relation.ReflTransGen step v)
  have memR (x : V) : x ∈ R ↔ Relation.ReflTransGen step v x := by simp [R]
  let start : R := ⟨v, (memR v).2 .refl⟩
  let f (x : R) : R := ⟨(next x.val).getD v, by
    cases hx : next x.val with
    | none => exact start.property
    | some w => exact (memR w).2 (((memR _).1 x.property).tail hx)⟩
  have hval (x : R) : (f x).val = (next x.val).getD v := rfl
  -- If every reachable point had a successor, `f` would be injective but miss `start`.
  have hex : ∃ z : R, next z.val = none := by
    by_contra! hn
    have hs (x : R) := Option.ne_none_iff_exists'.1 (hn x)
    have hi : Function.Injective f := by
      intro a b hab
      obtain ⟨w, ha⟩ := hs a
      obtain ⟨w', hb⟩ := hs b
      have heq : w = w' := by simpa only [hval, ha, hb, Option.getD_some] using congrArg Subtype.val hab
      subst w'
      exact Subtype.ext (hinj _ _ _ ha hb)
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi start
    obtain ⟨w, hw⟩ := hs a
    have hwv : w = v := by simpa only [hval, hw, Option.getD_some, start] using congrArg Subtype.val ha
    exact hv _ (hwv ▸ hw)
  obtain ⟨z, hz⟩ := hex
  have hf : Function.Bijective f := by
    apply Finite.surjective_iff_bijective.mp
    intro y
    rcases ((memR _).1 y.property).cases_tail with hy | ⟨p, hp, hpy⟩
    · exact ⟨z, Subtype.ext (by simp [hval, hz, hy])⟩
    · refine ⟨⟨p, (memR _).2 hp⟩, Subtype.ext ?_⟩
      change next p = some y.val at hpy
      simp [hval, hpy]
  have unique_none (x : V) (hx : x ∈ R) (hn : next x = none) : x = z.val := by
    have h : f ⟨x, hx⟩ = f z := Subtype.ext (by simp [hval, hn, hz])
    exact congrArg Subtype.val (hf.injective h)
  have hfill (w : V) : (∑ x ∈ R, ({(next x).getD w} : Multiset V)) =
      (∑ x ∈ R, opts (next x)) + {w} := by
    calc
      _ = ∑ x ∈ R, (opts (next x) + if x = z.val then {w} else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases he : x = z.val
        · simp [he, hz, opts]
        · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (fun hn => he (unique_none x hx hn))
          simp [ha, he, opts]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [z.property]
  refine ⟨R, z.val, ?_, unique_none, ?_, hfill u⟩
  · intro x hx hxu
    subst x
    rcases ((memR _).1 hx).cases_tail with huv' | ⟨p, _, hp⟩
    · exact huv huv'
    · exact hu p hp
  · rw [← hfill v, ← Finset.sum_coe_sort R (fun x => ({(next x).getD v} : Multiset V)),
      ← Finset.sum_coe_sort R (fun x => ({x} : Multiset V))]
    exact Fintype.sum_bijective f hf _ (fun x : R => ({x.val} : Multiset V)) fun _ => rfl

/-- Mark one slot for each vertex of the reachable set, using a section of `term`. -/
private theorem mark_slots {V I : Type*} [Fintype V] (u v : V) (huv : u ≠ v)
    (term : I → V) (old : I → Option V) (hterm : Function.Surjective term)
    (hinj : ∀ j k w, old j = some w → old k = some w → j = k)
    (hu : ∀ j, old j ≠ some u) (hv : ∀ j, old j ≠ some v) :
    ∃ S : Finset I, (∀ j ∈ S, term j ≠ u) ∧
      (∀ j ∈ S, ∀ k ∈ S, old j = none → old k = none → j = k) ∧
      (∑ j ∈ S, opts (old j)) + {v} = ∑ j ∈ S, ({term j} : Multiset V) ∧
      (∑ j ∈ S, ({(old j).getD u} : Multiset V)) = (∑ j ∈ S, opts (old j)) + {u} := by
  classical
  choose slot hslot using hterm
  have hi : Function.Injective slot := Function.LeftInverse.injective hslot
  obtain ⟨R, z, hRu, hRz, hRv, hRend⟩ := reachable_ends u v huv (fun x => old (slot x))
    (fun _ _ _ hx hy => hi (hinj _ _ _ hx hy)) (fun x => hu (slot x)) (fun x => hv (slot x))
  refine ⟨R.image slot, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    simpa only [hslot] using hRu x hx
  · intro j hj k hk hjn hkn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk
    exact congrArg slot ((hRz _ hx hjn).trans (hRz _ hy hkn).symm)
  · simpa only [Finset.sum_image hi.injOn, hslot] using hRv
  · simpa only [Finset.sum_image hi.injOn] using hRend

/-- Summands of a nodup multiset cannot share a value unless their indices coincide. -/
private theorem eq_of_common_mem {I A : Type*} [Fintype I] (g : I → Multiset A)
    (hn : (∑ i, g i).Nodup) {a : A} {j k : I} (hj : a ∈ g j) (hk : a ∈ g k) : j = k := by
  classical
  by_contra hne
  have hle : g j + g k ≤ ∑ i, g i := by
    simpa [Finset.sum_insert, hne] using
      (Finset.sum_le_sum_of_subset (f := g) (Finset.subset_univ ({j, k} : Finset I)))
  exact Multiset.disjoint_left.mp
    (Multiset.disjoint_of_nodup_add (Multiset.nodup_of_le hle hn)) hj hk

/-- Sum rowwise conservation laws, collecting the marked contributions by slot. -/
private theorem sum_rows {I J M : Type*} [Fintype I] [AddCommMonoid M]
    (S : Finset (I × J)) (B : I → Finset J) (hB : ∀ i b, b ∈ B i ↔ (i, b) ∈ S)
    (a a' : I → M) (g g' : I × J → M)
    (h : ∀ i, a i + (∑ b ∈ B i, g (i, b)) = a' i + ∑ b ∈ B i, g' (i, b)) :
    (∑ i, a i) + (∑ j ∈ S, g j) = (∑ i, a' i) + ∑ j ∈ S, g' j := by
  have rows (f : I × J → M) := Finset.sum_finset_product S .univ B
    (fun ⟨i, b⟩ => by simp only [Finset.mem_univ, true_and, hB]) (f := f)
  rw [rows g, rows g', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

/-- A local switch at each end suffices to transfer any missing edge to the family. -/
theorem transferProperty_of_hasSwitch : HasSwitch.{u} → TransferProperty.{u} := by
  classical
  intro H V _ n F u v huv hF hnodup hmissing hends
  let d (i : Fin n) : SwitchData u (F i) := Classical.choice (H u _ (hF i))
  let term (j : Fin n × Bool) := (d j.1).term j.2
  let old (j : Fin n × Bool) := (d j.1).old j.2
  let edge (j : Fin n × Bool) := (opts (old j)).map (fun w => s(u,w))
  have hterm : Function.Surjective term := by
    intro w
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp (hends w)
    rw [(d i).end_eq] at hi
    obtain ⟨b, _, hb⟩ := Multiset.mem_sum.mp hi
    exact ⟨(i, b), (Multiset.mem_singleton.mp hb).symm⟩
  have hle : (∑ j, edge j) ≤ sumEdges F := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => (d i).old_edges
  have hmem (j w) (hj : old j = some w) : s(u,w) ∈ edge j := by simp [edge, hj, opts]
  obtain ⟨S, hSu, hSnone, hSv, hSend⟩ := mark_slots u v huv term old hterm
    (fun j k w hj hk => eq_of_common_mem edge (Multiset.nodup_of_le hle hnodup)
      (hmem j w hj) (hmem k w hk))
    (fun j => (d j.1).not_loop j.2)
    (fun j hj => hmissing (Multiset.subset_of_le hle
      (Multiset.mem_sum.mpr ⟨j, Finset.mem_univ _, hmem j v hj⟩)))
  let B (i : Fin n) := Finset.univ.filter (fun b : Bool => (i, b) ∈ S)
  have hB (i b) : b ∈ B i ↔ (i, b) ∈ S := by simp [B]
  have hcard (i) : ((B i).filter (fun b => ((d i).old b).isNone)).card ≤ 1 := by
    apply Finset.card_le_one_iff.2
    intro b c hb hc
    obtain ⟨hb, hbo⟩ := Finset.mem_filter.1 hb
    obtain ⟨hc, hco⟩ := Finset.mem_filter.1 hc
    exact congrArg Prod.snd (hSnone (i, b) ((hB i b).1 hb) (i, c) ((hB i c).1 hc)
      (Option.isNone_iff_eq_none.1 hbo) (Option.isNone_iff_eq_none.1 hco))
  choose F' hF' he' ht' using fun i =>
    (d i).switch (B i) (fun b hb => hSu _ ((hB i b).1 hb)) (hcard i)
  have he : sumEdges F' + (∑ j ∈ S, edge j) =
      sumEdges F + ∑ j ∈ S, ({s(u,term j)} : Multiset (Sym2 V)) :=
    sum_rows S B hB _ _ edge (fun j => {s(u,term j)}) he'
  have ht : sumEnds F' + (∑ j ∈ S, ({term j} : Multiset V)) =
      sumEnds F + ∑ j ∈ S, ({(old j).getD u} : Multiset V) :=
    sum_rows S B hB _ _ (fun j => {term j}) (fun j => {(old j).getD u}) ht'
  -- Apply the incident-edge map to the balance of marked endpoints.
  have heS : (∑ j ∈ S, edge j) + {s(u,v)} = ∑ j ∈ S, ({s(u,term j)} : Multiset (Sym2 V)) := by
    simpa only [map_add, map_sum, Multiset.mapAddMonoidHom_apply, Multiset.map_singleton, edge]
      using congrArg (Multiset.mapAddMonoidHom (fun w => s(u,w))) hSv
  refine ⟨F', hF', ?_, ?_⟩
  · apply add_right_cancel (b := ∑ j ∈ S, edge j)
    rw [he, ← heS]
    ac_rfl
  · rw [← hSv, hSend] at ht
    apply add_right_cancel (b := ∑ j ∈ S, opts (old j))
    calc
      _ = sumEnds F' + ((∑ j ∈ S, opts (old j)) + {v}) := by ac_rfl
      _ = sumEnds F + ((∑ j ∈ S, opts (old j)) + {u}) := ht
      _ = _ := by ac_rfl

end Erdos184.PL
