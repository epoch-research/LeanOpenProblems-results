import Submission.HighBase

/-!
# Local routing requests for labelled paths

The count uses finite sets of terminals, not occurrences along a path. In particular,
repeated labels require neither extra cross edges nor a choice of a simple label trace.
-/

namespace EG.High

open SimpleGraph

universe u v w
variable {V : Type u} {κ : Type v} {I : Type w}

@[simp] theorem mem_terms {X : Finset (Sym2 V)} {a b x : V} :
    x ∈ terms X a b ↔ x = a ∨ x = b ∨ x ∈ feet X := by simp [terms]

/-- Either endpoint of an edge in `X` is a terminal. -/
theorem mem_terms_of_mem {X : Finset (Sym2 V)} {e : Sym2 V} {a b x : V}
    (he : e ∈ X) (hx : x ∈ e) : x ∈ terms X a b := by
  classical
  exact mem_terms.mpr (.inr (.inr (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩)))

/-- The number of distinct endpoints can only decrease when edges share a vertex. -/
theorem card_feet_le (X : Finset (Sym2 V)) : (feet X).card ≤ 2 * X.card := by
  classical
  rw [feet, Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

/-- The two transformed ends and all the endpoints of the chosen cross edges. -/
theorem card_terms (X : Finset (Sym2 V)) (a b : V) :
    (terms X a b).card ≤ 2 * X.card + 2 := by
  classical
  unfold terms
  have ha := Finset.card_insert_le a (insert b (feet X))
  have hb := Finset.card_insert_le b (feet X)
  have hX := card_feet_le X
  omega

/-- A demanded type is a nonconstant pair of labels realized by an actual walk edge. -/
theorem mem_crossTypes {lab : V → κ} {p : OpPath V} {t : Sym2 κ} :
    t ∈ crossTypes lab p ↔ (∃ e ∈ p.walk.edges, Sym2.map lab e = t) ∧ ¬t.IsDiag := by
  simp [crossTypes, pe]

/-- Only labels seen on the support can occur in a demanded type. -/
theorem crossTypes_subset_sym2 (lab : V → κ) (p : OpPath V) (L : Finset κ)
    (hL : ∀ x ∈ p.walk.support, lab x ∈ L) : crossTypes lab p ⊆ L.sym2 := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := (mem_crossTypes.mp ht).1
  apply Finset.mem_sym2_iff.mpr
  intro l hl
  obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hl
  exact hL x (p.walk.mem_support_of_mem_edges he hx)

/-- A square bound with no finiteness assumption on the whole label type. -/
theorem card_crossTypes (lab : V → κ) (p : OpPath V) (L : Finset κ)
    (hL : ∀ x ∈ p.walk.support, lab x ∈ L) : (crossTypes lab p).card ≤ L.card ^ 2 := by
  classical
  calc
    _ ≤ L.sym2.card := Finset.card_le_card (crossTypes_subset_sym2 lab p L hL)
    _ ≤ (L ×ˢ L).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = _ := by rw [Finset.card_product, pow_two]

theorem card_crossTypes_le (lab : V → κ) (p : OpPath V) (L : Finset κ) {k : ℕ}
    (hL : ∀ x ∈ p.walk.support, lab x ∈ L) (hk : L.card ≤ k) :
    (crossTypes lab p).card ≤ k ^ 2 := (card_crossTypes lab p L hL).trans (Nat.pow_le_pow_left hk 2)

theorem card_crossTypes_univ [Fintype κ] (lab : V → κ) (p : OpPath V) :
    (crossTypes lab p).card ≤ Fintype.card κ ^ 2 :=
  card_crossTypes lab p Finset.univ fun _ _ => Finset.mem_univ _

/-- The terminal budget for one path of a link plan, with a numerical bound on its labels. -/
theorem LinkPlan.card_terms_le {lab : V → κ} {p : I → OpPath V} (P : LinkPlan lab p)
    (i : I) (a b : V) (L : Finset κ) {k : ℕ} (hL : ∀ x ∈ (p i).walk.support, lab x ∈ L)
    (hk : L.card ≤ k) : (terms (P.link i) a b).card ≤ 2 * k ^ 2 + 2 := by
  calc
    _ ≤ 2 * (P.link i).card + 2 := card_terms _ _ _
    _ ≤ 2 * k ^ 2 + 2 := by gcongr; exact (P.card_le i).trans (card_crossTypes_le lab _ L hL hk)

/-- Ordered requests have two *distinct* terminals in the same path and label. -/
@[simp] theorem mem_jobs [Fintype I] {lab : V → κ} {T : I → Finset V} {i : I} {x y : V} :
    (i, x, y) ∈ jobs lab T ↔ x ∈ T i ∧ y ∈ T i ∧ lab x = lab y ∧ x ≠ y := by
  classical
  simp [jobs, and_assoc]

/-- Each path requests at most the square of its terminal budget. -/
theorem card_jobs [Fintype I] (lab : V → κ) (T : I → Finset V) {K : ℕ}
    (hK : ∀ i, (T i).card ≤ K) : (jobs lab T).card ≤ Fintype.card I * K ^ 2 := by
  classical
  unfold jobs
  apply Finset.card_biUnion_le_card_mul
  intro i _
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul (hK i) (hK i)

/-- An endpoint can occur only at an index whose terminal set contains it. At each such
index, either orientation of a request leaves only the other terminal to choose. -/
theorem card_jobs_endpoint [Fintype I] [DecidableEq V] (lab : V → κ) (T : I → Finset V)
    {K D : ℕ} (hK : ∀ i, (T i).card ≤ K)
    (hD : ∀ x, (Finset.univ.filter fun i => x ∈ T i).card ≤ D) (x : V) :
    ((jobs lab T).filter fun j => j.2.1 = x ∨ j.2.2 = x).card ≤ 2 * K * D := by
  classical
  let S := Finset.univ.filter fun i => x ∈ T i
  let F (i : I) := ((T i).image fun y => (i, x, y)) ∪ ((T i).image fun y => (i, y, x))
  have cover : ((jobs lab T).filter fun j => j.2.1 = x ∨ j.2.2 = x) ⊆ S.biUnion F := by
    rintro ⟨i, u, v⟩ hj
    obtain ⟨hjob, hor⟩ := Finset.mem_filter.mp hj
    obtain ⟨hu, hv, _, _⟩ := mem_jobs.mp hjob
    change u = x ∨ v = x at hor
    rcases hor with rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)⟩
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  calc
    _ ≤ (S.biUnion F).card := Finset.card_le_card cover
    _ ≤ S.card * (2 * K) := by
      apply Finset.card_biUnion_le_card_mul
      intro i _
      rw [two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans (hK i)) (Finset.card_image_le.trans (hK i)))
    _ ≤ D * (2 * K) := Nat.mul_le_mul_right _ (hD x)
    _ = _ := Nat.mul_comm ..

/-- Propagate an invariant along a walk by checking its steps. It suffices to know that
an edge belongs to the walk, not where or how often it occurs. -/
private theorem along_walk {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (P : V → Prop)
    (hu : P u) (hstep : ∀ {x y}, s(x,y) ∈ w.edges → P x → P y) : P v := by
  induction w with
  | nil => exact hu
  | cons h q ih =>
    exact ih (hstep List.mem_cons_self hu) fun he => hstep (List.mem_cons_of_mem _ he)

/-- Orient a representative edge according to the specified order of its two labels. -/
private theorem oriented_of_mem_image {lab : V → κ} {X : Finset (Sym2 V)}
    {_d : DecidableEq (Sym2 κ)} {l m : κ} (ht : s(l,m) ∈ X.image (Sym2.map lab)) :
    ∃ u v, s(u,v) ∈ X ∧ lab u = l ∧ lab v = m := by
  obtain ⟨⟨u, v⟩, he, hm⟩ := Finset.mem_image.mp ht
  rcases Sym2.eq_iff.mp hm with ⟨hul, hvm⟩ | ⟨hum, hvl⟩
  · exact ⟨u, v, he, hul, hvm⟩
  · exact ⟨v, u, Sym2.eq_swap (a := u) (b := v) ▸ he, hvl, hum⟩

/-- Reach the original stop using the ports, the chosen cross edges, and same-label
routes between terminals. The invariant is a reachable terminal carrying the current
label: it stays put on a constant-label step and can use either orientation of a cross
edge on a changing step. No path in the label space has to be chosen or loop-erased.
The decision procedure for `image` is inferred from `hlabels`, so in particular
`LinkPlan.labels` can be used directly. -/
theorem reachable_of_label_routes (lab : V → κ) (p : OpPath V) (A : SimpleGraph V)
    (a b : V) (X : Finset (Sym2 V)) (ha : lab a = lab p.start) (hb : lab b = lab p.stop)
    (hstart : A.Reachable p.start a) (hstop : A.Reachable b p.stop)
    {_d : DecidableEq (Sym2 κ)} (hlabels : X.image (Sym2.map lab) = crossTypes lab p)
    (hX : (X : Set (Sym2 V)) ⊆ A.edgeSet)
    (hroutes : ∀ x ∈ terms X a b, ∀ y ∈ terms X a b, lab x = lab y → A.Reachable x y) :
    A.Reachable p.start p.stop := by
  let P (u : V) := ∃ z ∈ terms X a b, lab z = lab u ∧ A.Reachable p.start z
  have finish : P p.stop := by
    apply along_walk p.walk P (show P p.start from ⟨a, by simp, ha, hstart⟩)
    rintro u v huv ⟨z, hz, hzu, hr⟩
    by_cases hsame : lab u = lab v
    · exact ⟨z, hz, hzu.trans hsame, hr⟩
    have ht : s(lab u, lab v) ∈ crossTypes lab p := mem_crossTypes.mpr
      ⟨⟨s(u,v), huv, rfl⟩, fun hd => hsame (Sym2.mk_isDiag_iff.mp hd)⟩
    rw [← hlabels] at ht
    obtain ⟨c, d, hcd, hc, hd⟩ := oriented_of_mem_image ht
    have hct : c ∈ terms X a b := mem_terms_of_mem hcd (Sym2.mem_mk_left c d)
    have hdt : d ∈ terms X a b := mem_terms_of_mem hcd (Sym2.mem_mk_right c d)
    have hzc := hroutes z hz c hct (hzu.trans hc.symm)
    exact ⟨d, hdt, hd, (hr.trans hzc).trans (A.mem_edgeSet.mp (hX hcd)).reachable⟩
  obtain ⟨z, hz, hl, hr⟩ := finish
  exact (hr.trans (hroutes z hz b (by simp) (hl.trans hb.symm))).trans hstop

/-- Apply the label-routing lemma to an indexed link plan. The request set omits
self-routes; they are supplied by reflexivity, not by a job. -/
theorem LinkPlan.reachable_of_jobs [Fintype I] {lab : V → κ} {p : I → OpPath V}
    (P : LinkPlan lab p) (A : I → SimpleGraph V) (a b : I → V)
    (ha : ∀ i, lab (a i) = lab (p i).start) (hb : ∀ i, lab (b i) = lab (p i).stop)
    (hstart : ∀ i, (A i).Reachable (p i).start (a i))
    (hstop : ∀ i, (A i).Reachable (b i) (p i).stop)
    (hX : ∀ i, (P.link i : Set (Sym2 V)) ⊆ (A i).edgeSet)
    (hjobs : ∀ j ∈ jobs lab (fun i => terms (P.link i) (a i) (b i)),
      (A j.1).Reachable j.2.1 j.2.2) (i : I) : (A i).Reachable (p i).start (p i).stop := by
  apply reachable_of_label_routes lab (p i) (A i) (a i) (b i) (P.link i) (ha i) (hb i)
    (hstart i) (hstop i) (P.labels i) (hX i)
  intro x hx y hy hxy
  by_cases h : x = y
  · subst y; exact Reachable.rfl
  · exact hjobs (i, x, y) (mem_jobs.mpr ⟨hx, hy, hxy, h⟩)

end EG.High
