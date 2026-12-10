import Submission.LocalDefs
import Submission.RoutingLoad
import Submission.RoutingPath

/-! # Greedy edge-disjoint routing of a fan scheme

The partial state is indexed by the finite set of completed requests. A new
path is laid in one expanding part after deleting all used edges. Saturation,
fan vertices of the current batch, and its old interiors are vertex deletions,
except that the two requested ends are always kept.
-/

open SimpleGraph
namespace Weighted184
universe u
variable {V : Type u}

namespace Routing

private abbrev Connector (R : SimpleGraph V) (A : Scheme V) (i : A.Idx) :=
  R.Walk (A.body i).b (A.body (A.nxt i)).a
private abbrev Family (R : SimpleGraph V) (A : Scheme V) := (i : A.Idx) → Connector R A i

variable {R : SimpleGraph V} {A : Scheme V} {parts : Finset (Finset V)}
variable {S : Finset A.Idx} {p : Family R A} {K L : ℕ}

private structure Good (parts : Finset (Finset V)) (L : ℕ) (i : A.Idx) (q : Connector R A i) : Prop where
  simple : q.IsPath
  short : q.length ≤ L
  withinPart : ∃ C ∈ parts, ∀ x ∈ q.support, x ∈ C
  avoids : ∀ j : A.Idx, i.1 = j.1 → Disjoint (interior q) (A.body j).verts

private def Compatible (i j : A.Idx) (q : Connector R A i) (r : Connector R A j) : Prop :=
  Disjoint q.toSubgraph.edgeSet r.toSubgraph.edgeSet ∧
    (i.1 = j.1 → Disjoint (interior q) (interior r))

private theorem Compatible.symm {i j : A.Idx} {q : Connector R A i} {r : Connector R A j}
    (hc : Compatible i j q r) : Compatible j i r q := ⟨hc.1.symm, fun e => (hc.2 e.symm).symm⟩

private structure Partial (parts : Finset (Finset V)) (K L : ℕ) (S : Finset A.Idx) (p : Family R A) : Prop where
  good : ∀ i ∈ S, Good parts L i (p i)
  compat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Compatible i j (p i) (p j)
  cap : ∀ x : V, transit S p x ≤ K

/-- Extending by `Function.update` preserves every old path. Only vertices
inside `q` acquire a new transit. -/
private theorem Partial.extend (hS : Partial parts K L S p) {i : A.Idx} (hi : i ∉ S)
    {q : Connector R A i} (hg : Good parts L i q)
    (hc : ∀ j ∈ S, Compatible i j q (p j))
    (hfree : ∀ x ∈ interior q, transit S p x < K) :
    ∃ p' : Family R A, Partial parts K L (insert i S) p' := by
  classical
  let p' := Function.update p i q
  have new : p' i = q := Function.update_self ..
  have old (j : A.Idx) (hj : j ∈ S) : p' j = p j := Function.update_of_ne
    (show j ≠ i from fun e => hi (e ▸ hj)) ..
  refine ⟨p', ⟨?_, ?_, ?_⟩⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rwa [new]
    · rw [old j hj]; exact hS.good j hj
  · intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with e | hjS
    · subst j
      have hk' := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hne)
      rw [new, old _ hk']; exact hc _ hk'
    · rcases Finset.mem_insert.mp hk with e | hkS
      · subst k; rw [new, old _ hjS]; exact (hc _ hjS).symm
      · rw [old _ hjS, old _ hkS]; exact hS.compat _ hjS _ hkS hne
  · intro x
    have same : (S.filter fun j => x ∈ interior (p' j)) = S.filter fun j => x ∈ interior (p j) :=
      Finset.filter_congr fun j hj => by rw [old j hj]
    rw [transit, Finset.filter_insert, same, new]
    split_ifs with h
    · exact (Finset.card_insert_le ..).trans (hfree x h)
    · exact hS.cap x

open Classical in
/-- All original vertices and all previously used interiors of batch `j`. -/
private noncomputable def obstacles (S : Finset A.Idx) (p : Family R A) (j : Fin A.n) : Finset V :=
  Finset.univ.biUnion fun k : Fin (A.len j) =>
    (A.fan j k).verts ∪ (if (⟨j,k⟩ : A.Idx) ∈ S then interior (p ⟨j,k⟩) else ∅)

private theorem fan_subset_obstacles (j : A.Idx) : (A.body j).verts ⊆ obstacles S p j.1 := by
  classical
  exact fun _ hx => Finset.mem_biUnion.mpr ⟨j.2, Finset.mem_univ _, Finset.mem_union_left _ hx⟩

private theorem prior_subset_obstacles {j : A.Idx} (hj : j ∈ S) : interior (p j) ⊆ obstacles S p j.1 := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨j.2, Finset.mem_univ _, Finset.mem_union_right _ (by
    simpa only [Sigma.eta, if_pos hj] using hx)⟩

private theorem card_obstacles_le (hS : ∀ i ∈ S, (p i).length ≤ L) (j : Fin A.n) :
    (obstacles S p j).card ≤ A.len j * (3+L) := by
  classical
  let f (k : Fin (A.len j)) := if (⟨j,k⟩ : A.Idx) ∈ S then interior (p ⟨j,k⟩) else ∅
  have bound (k : Fin (A.len j)) : ((A.fan j k).verts ∪ f k).card ≤ 3 + L := by
    refine (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_le_three ?_)
    dsimp only [f]
    split_ifs with h
    · exact (card_interior_le _).trans (hS _ h)
    · simp
  simpa only [obstacles, f, Finset.card_univ, Fintype.card_fin] using Finset.card_biUnion_le_card_mul
    Finset.univ (fun k => (A.fan j k).verts ∪ f k) (3+L) (fun k _ => bound k)

variable [Fintype V] {F : SimpleGraph V} {T : Finset V} {E : Finset (Sym2 V)} {D s M h : ℕ}

open Classical in
private theorem Partial.degree_bound (hS : Partial parts K L S p) (hp : FanPacking F T parts A E D)
    (x : V) : (usedGraph S p).degree x ≤ 2*K + D := by
  classical
  have bound := degree_usedGraph (fun i hi => (hS.good i hi).simple) x
  have left := Finset.card_le_card (Finset.filter_subset_filter (fun i : A.Idx => (A.body i).b = x)
    (Finset.subset_univ S))
  have right := Finset.card_le_card (Finset.filter_subset_filter (fun i : A.Idx => (A.body (A.nxt i)).a = x)
    (Finset.subset_univ S))
  have load := hp.load x
  have cap := hS.cap x
  omega

/-- Selection for a single request. The old paths' supports may include a
saturated endpoint of this request; only *interior* vertices must be fresh. -/
private theorem findNext (hp : FanPacking F T parts A E D) (hex : ∀ C ∈ parts, Expands R s C)
    (hlen : ∀ j, A.len j ≤ h) (hM : Fintype.card A.Idx ≤ M) (hK : 0 < K)
    (hbudget : 2*(2*K + D + M*L/K + (3+L)*h) < s) (hdiam : 6*Fintype.card V ≤ s*L)
    (hS : Partial parts K L S p) (i : A.Idx) :
    ∃ q : Connector R A i, Good parts L i q ∧ (∀ j ∈ S, Compatible i j q (p j)) ∧
      ∀ x ∈ interior q, transit S p x < K := by
  classical
  let U := Finset.univ.filter fun x => K ≤ transit S p x
  let W := obstacles S p i.1
  let Z := (U ∪ W) \ {(A.body i).b, (A.body (A.nxt i)).a}
  have hs := fun j hj => (hS.good j hj).short
  have hu : U.card ≤ M*L/K := (card_saturated_le hK hs).trans
    (Nat.div_le_div_right (Nat.mul_le_mul_right L (S.card_le_univ.trans hM)))
  have hw : W.card ≤ (3+L)*h := (card_obstacles_le hs i.1).trans <| by
    rw [mul_comm (3+L)]; exact Nat.mul_le_mul_right _ (hlen _)
  have hz : Z.card ≤ M*L/K + (3+L)*h := (Finset.card_le_card Finset.sdiff_subset).trans <|
    (Finset.card_union_le U W).trans (Nat.add_le_add hu hw)
  have damage : 2 * (2*K + D + Z.card) < s := by omega
  obtain ⟨C, hC, hc₁, hc₂⟩ := hp.joins i
  obtain ⟨q, hq, hl, hin, hf⟩ := shortPath_of_damage (hex C hC)
    (fun x _ => hS.degree_bound hp x) (by omega : 2*K + D + Z.card < s)
    (Finset.mem_sdiff.mpr ⟨hc₁, by simp [Z]⟩) (Finset.mem_sdiff.mpr ⟨hc₂, by simp [Z]⟩)
  have short : q.length ≤ L := by
    let t := s - (2*K + D + Z.card)
    have ht : s ≤ 2*t := by dsimp [t]; omega
    apply Nat.le_of_mul_le_mul_left (c := s) _ (by omega)
    calc
      s*q.length ≤ (2*t)*q.length := Nat.mul_le_mul_right _ ht
      _ = 2*(t*q.length) := Nat.mul_assoc ..
      _ ≤ 2*(3*(C\Z).card) := Nat.mul_le_mul_left _ hl
      _ ≤ 6*Fintype.card V := by have := (C\Z).card_le_univ; omega
      _ ≤ s*L := hdiam
  have free (x : V) (hx : x ∈ interior q) : x ∉ U ∪ W := by
    obtain ⟨hsup, hb, ha⟩ := mem_interior.mp hx
    intro hbad
    apply (Finset.mem_sdiff.mp (hin x hsup)).2
    exact Finset.mem_sdiff.mpr ⟨hbad, by simp [hb, ha]⟩
  have hW : Disjoint (interior q) W := Finset.disjoint_left.mpr fun x hx hW =>
    free x hx (Finset.mem_union_right U hW)
  refine ⟨q, ⟨hq, short, ⟨C, hC, fun x hx => (Finset.mem_sdiff.mp (hin x hx)).1⟩, ?_⟩, ?_, ?_⟩
  · intro j he
    apply hW.mono_right
    change _ ⊆ obstacles S p i.1
    rw [he]; exact fan_subset_obstacles j
  · intro j hj
    refine ⟨hf.mono_right (edgeSet_subset_usedGraph S p hj), fun he => hW.mono_right ?_⟩
    change _ ⊆ obstacles S p i.1
    rw [he]; exact prior_subset_obstacles hj
  · intro x hx
    by_contra! h
    exact free x hx (Finset.mem_union_left W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

private theorem partialRouting (hp : FanPacking F T parts A E D) (hex : ∀ C ∈ parts, Expands R s C)
    (hlen : ∀ j, A.len j ≤ h) (hM : Fintype.card A.Idx ≤ M) (hK : 0 < K)
    (hbudget : 2*(2*K + D + M*L/K + (3+L)*h) < s) (hdiam : 6*Fintype.card V ≤ s*L)
    (S : Finset A.Idx) : ∃ p : Family R A, Partial parts K L S p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    -- A total dependent function is convenient for updates. The initial walks
    -- on unprocessed indices are just witnesses of reachability and cost nothing.
    have initial (i : A.Idx) : Nonempty (Connector R A i) := by
      obtain ⟨C, hC, hu, hv⟩ := hp.joins i
      obtain ⟨q, _⟩ := shortPath_of_damage (B := ⊥) (Z := ∅) (d := 0) (hex C hC)
        (by simp) (by simp; omega) (by simpa using hu) (by simpa using hv)
      exact ⟨q⟩
    exact ⟨fun i => (initial i).some, ⟨by simp, by simp, by simp [transit]⟩⟩
  | insert i S hi ih =>
    obtain ⟨p, hS⟩ := ih
    obtain ⟨q, hg, hc, hf⟩ := findNext hp hex hlen hM hK hbudget hdiam hS i
    exact hS.extend hi hg hc hf

end Routing

variable [Fintype V] {F R : SimpleGraph V} {T : Finset V} {parts : Finset (Finset V)}
  {A : Scheme V} {E : Finset (Sym2 V)} {D s h M K L : ℕ}

open Classical in
/-- Simultaneous routing with quantitative guarantees: path lengths, containment
in the routers, per-vertex transit load, and degree of the union of used edges. -/
theorem exists_bounded_routes (hp : FanPacking F T parts A E D) (hex : ∀ C ∈ parts, Expands R s C)
    (hlen : ∀ j, A.len j ≤ h) (hM : Fintype.card A.Idx ≤ M) (hK : 0 < K)
    (hbudget : 2*(2*K + D + M*L/K + (3+L)*h) < s) (hdiam : 6*Fintype.card V ≤ s*L) :
    ∃ r : Routes R A, (∀ i, (r.path i).length ≤ L) ∧
      (∀ i, ∃ C ∈ parts, ∀ x ∈ (r.path i).support, x ∈ C) ∧
      (∀ x : V, Routing.transit Finset.univ r.path x ≤ K) ∧
      ∀ x : V, (Routing.usedGraph Finset.univ r.path).degree x ≤ 2*K + D := by
  classical
  obtain ⟨p, hS⟩ := Routing.partialRouting hp hex hlen hM hK hbudget hdiam Finset.univ
  have good (i : A.Idx) := hS.good i (Finset.mem_univ _)
  have pair (i j : A.Idx) (hne : i ≠ j) := hS.compat i (Finset.mem_univ _) j (Finset.mem_univ _) hne
  let r : Routes R A := {
    path := p
    simple := fun i => (good i).simple
    fresh := fun i j hne => (pair i j hne).1
    avoid := fun i j he x hx hb ha =>
      Finset.disjoint_left.mp ((good i).avoids j he) (Routing.mem_interior.mpr ⟨hx, hb, ha⟩)
    interiors := by
      intro i j he hne x hx hb ha hy
      have hi := Routing.mem_interior.mpr ⟨hx, hb, ha⟩
      -- The two endpoints of path `j` are vertices of fans in this same batch.
      have notFan (k : A.Idx) (hk : i.1 = k.1) : x ∉ (A.body k).verts :=
        Finset.disjoint_left.mp ((good i).avoids k hk) hi
      have h₁ : x ≠ (A.body j).b := fun e => notFan j he (by simp [Fan.verts, e])
      have h₂ : x ≠ (A.body (A.nxt j)).a := fun e => notFan (A.nxt j) he (by simp [Fan.verts, e])
      exact Finset.disjoint_left.mp ((pair i j hne).2 he) hi (Routing.mem_interior.mpr ⟨hy, h₁, h₂⟩)
  }
  exact ⟨r, fun i => (good i).short, fun i => (good i).withinPart, hS.cap, hS.degree_bound hp⟩

/-- Existence-only interface for the routing step. The diameter coefficient is
`6`, and no slack constant is needed in the damage budget. -/
theorem nonempty_routes (hp : FanPacking F T parts A E D) (hex : ∀ C ∈ parts, Expands R s C)
    (hlen : ∀ j, A.len j ≤ h) (hM : Fintype.card A.Idx ≤ M) (hK : 0 < K)
    (hbudget : 2*(2*K + D + M*L/K + (3+L)*h) < s) (hdiam : 6*Fintype.card V ≤ s*L) :
    Nonempty (Routes R A) :=
  let ⟨r, _⟩ := exists_bounded_routes hp hex hlen hM hK hbudget hdiam
  ⟨r⟩

end Weighted184
