import Submission.RoutesDefs

/-! Routing paths through the reserved inter-cluster edges. -/

namespace EG
namespace RouteSkeletonAux

/-- The unordered pair of labels of a vertex edge. -/
private def key (c : ℕ → ℕ) (e : Edge) : Edge := ed (c e.1) (c e.2)

private theorem key_ed (c : ℕ → ℕ) (x y : ℕ) : key c (ed x y) = ed (c x) (c y) := by
  rcases le_total x y with h | h
  · simp [key, min_eq_left h, max_eq_right h]
  · simp [key, min_eq_right h, max_eq_left h, ed_comm (c y) (c x)]

/-- The nontrivial label transitions available from the original edges `D`. -/
private def labelGraph (D : ES) (c : ℕ → ℕ) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ ∃ e ∈ D, key c e = ed i j
  symm := ⟨fun i j ⟨hn, e, he, hk⟩ => ⟨hn.symm, e, he, hk.trans (ed_comm i j)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Project a vertex list to a label walk, skipping steps within a label. -/
private theorem project {D : ES} (c : ℕ → ℕ) (x : ℕ) (xs : List ℕ)
    (hs : pe (x :: xs) ⊆ D) :
    Nonempty ((labelGraph D c).Walk (c x) (c (x :: xs).getLast!)) := by
  induction xs generalizing x with
  | nil => exact ⟨.nil⟩
  | cons y ys ih =>
    have he : ed x y ∈ D := hs (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hs' : pe (y :: ys) ⊆ D := fun _ hz =>
      hs (List.mem_toFinset.mpr (List.mem_cons_of_mem (ed x y) (List.mem_toFinset.mp hz)))
    obtain ⟨w⟩ := ih y hs'
    have hl : (x :: y :: ys).getLast! = (y :: ys).getLast! := by simp
    rw [hl]
    by_cases h : c x = c y
    · rw [h]; exact ⟨w⟩
    · exact ⟨.cons (show (labelGraph D c).Adj (c x) (c y) from
        ⟨h, ed x y, he, key_ed c x y⟩) w⟩

/-- Directed label steps fit together end to end. -/
private def Fits (i j : ℕ) : List Edge → Prop
  | [] => i = j
  | d :: ds => i = d.1 ∧ Fits d.2 j ds

private def steps {G : SimpleGraph ℕ} {i j : ℕ} (w : G.Walk i j) : List Edge :=
  w.darts.map SimpleGraph.Dart.toProd

private theorem steps_fit {G : SimpleGraph ℕ} {i j : ℕ} (w : G.Walk i j) : Fits i j (steps w) := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ⟨rfl, ih⟩

private theorem steps_nodup {G : SimpleGraph ℕ} {i j : ℕ} {w : G.Walk i j} (hw : w.IsPath) :
    ((steps w).map unor).Nodup := by
  let enc : Sym2 ℕ ↪ Edge := Sym2.sortEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have h : (steps w).map unor = w.edges.map enc := by
    simp only [steps, SimpleGraph.Walk.edges, List.map_map]; rfl
  rw [h]
  exact hw.edges_nodup.map enc.injective

private def Route (c : ℕ → ℕ) (p : List ℕ) (ds : List Edge) : Prop :=
  Fits (c p.head!) (c p.getLast!) ds ∧ (ds.map unor).Nodup ∧
    ∀ d ∈ ds, d.1 ≠ d.2 ∧ ∃ e ∈ pe p, key c e = unor d

/-- Loop erasure preserves endpoints, and leaves a list which requests each
unordered pair at most once. Every request still has an original edge witness. -/
private theorem shortcut (c : ℕ → ℕ) (p : List ℕ) (hp : p ≠ []) : ∃ ds, Route c p ds := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨w⟩ := project c x xs (Finset.Subset.refl _)
  refine ⟨steps w.bypass, steps_fit _, steps_nodup w.bypass_isPath, ?_⟩
  intro d hd
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
  exact t.adj

/-- A path requests an unordered key if its shortcut contains that key. -/
private def demand (P : Finset (List ℕ)) (L : Bridges) (k : Edge) : Finset (List ℕ) :=
  P.filter (fun p => k ∈ (L p).map unor)

private def fiber (E : ES) (S : VS) (c : ℕ → ℕ) (k : Edge) : ES :=
  (ind E S).filter (fun e => key c e = k)

/-- Charge each requesting path to one of its original edges of this key.
The charges are distinct because the original paths partition the edges. -/
private theorem count_demand {P : Finset (List ℕ)} {E : ES} {A : VS} {L : Bridges} {c : ℕ → ℕ}
    (hP : Part P pe (ind E A)) (hL : ∀ p ∈ P, Route c p (L p)) (k : Edge) :
    (demand P L k).card ≤ (fiber E A c k).card := by
  classical
  have witness (p) (hp : p ∈ demand P L k) : ∃ e ∈ pe p, e ∈ fiber E A c k := by
    obtain ⟨hpP, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨d, hd, hdk⟩ := List.mem_map.mp hpk
    obtain ⟨e, he, hek⟩ := ((hL p hpP).2.2 d hd).2
    exact ⟨e, he, Finset.mem_filter.mpr ⟨hP.subset hpP he, hek.trans hdk⟩⟩
  choose! e he hf using witness
  refine Finset.card_le_card_of_injOn e (fun p hp => hf p hp) ?_
  intro p hp q hq heq
  by_contra hpq
  have hd := hP.1 (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq
  exact Finset.disjoint_left.mp hd (he p hp) (heq.symm ▸ he q hq)

/-- For each label pair separately, inject all its requesting paths into the
reserved fiber. No finite range for the labels is needed. -/
private theorem allocate {P : Finset (List ℕ)} {E F : ES} {A U : VS} {L : Bridges} {c : ℕ → ℕ}
    (hP : Part P pe (ind E A)) (hL : ∀ p ∈ P, Route c p (L p)) (hk : P.card ≤ 10 * U.card)
    (hc : ∀ i j, i ≠ j → min (10 * U.card) ((pairE E A c i j).card) ≤
      (pairE F (U \ A) c i j).card) (k : Edge) :
    ∃ a : List ℕ → Edge, (∀ p ∈ demand P L k, a p ∈ F ∧ key c (a p) = k) ∧
      Set.InjOn a (demand P L k) := by
  classical
  have hle : (demand P L k).card ≤ (fiber F (U \ A) c k).card := by
    by_cases h : (demand P L k).Nonempty
    · obtain ⟨p, hp⟩ := h
      obtain ⟨hpP, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨d, hd, hdk⟩ := List.mem_map.mp hpk
      calc
        (demand P L k).card ≤ min (10 * U.card) (fiber E A c k).card :=
          le_min ((Finset.card_le_card (Finset.filter_subset ..)).trans hk) (count_demand hP hL k)
        _ ≤ _ := by
          rw [← hdk]; exact hc d.1 d.2 ((hL p hpP).2.2 d hd).1
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f, hf, hinj⟩ := (demand P L k).finite_toSet.exists_injOn_of_encard_le
    (t := (fiber F (U \ A) c k : Set Edge)) (by simpa using hle)
  refine ⟨f, ?_, hinj⟩
  intro p hp
  have h : f p ∈ fiber F (U \ A) c k := hf hp
  obtain ⟨hmem, hkey⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_filter.mp hmem).1, hkey⟩

/-- Read a reserved edge in the direction of the requested label step. -/
private def orient (c : ℕ → ℕ) (d e : Edge) : Edge :=
  if c e.1 = d.1 then e else e.swap

private theorem orient_spec {c : ℕ → ℕ} {d e : Edge} (hk : key c e = unor d) (he : e.1 ≤ e.2) :
    unor (orient c d e) = e ∧ c (orient c d e).1 = d.1 ∧ c (orient c d e).2 = d.2 := by
  have h₁ := congrArg Prod.fst hk
  have h₂ := congrArg Prod.snd hk
  change min (c e.1) (c e.2) = min d.1 d.2 at h₁
  change max (c e.1) (c e.2) = max d.1 d.2 at h₂
  by_cases h : c e.1 = d.1
  · rw [orient, if_pos h]
    exact ⟨by simp [unor, ed, min_eq_left he, max_eq_right he], h, by omega⟩
  · rw [orient, if_neg h]
    exact ⟨by simp [unor, ed, min_eq_right he, max_eq_left he],
      by change c e.2 = d.1; omega, by change c e.1 = d.2; omega⟩

/-- Replacing a directed label step by a bridge with matching endpoint labels
leaves equal labels on the two sides of every gap, including the terminal gaps. -/
private theorem fits_gaps (c : ℕ → ℕ) (f : Edge → Edge) (x y : ℕ) (ds : List Edge)
    (hfit : Fits (c x) (c y) ds) (hf : ∀ d ∈ ds, c (f d).1 = d.1 ∧ c (f d).2 = d.2) :
    ∀ t ∈ gaps x y (ds.map f), c t.1 = c t.2 := by
  induction ds generalizing x with
  | nil =>
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact hfit
  | cons d ds ih =>
    have h := hf d (List.mem_cons_self ..)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hfit.1.trans h.1.symm
    · exact ih _ (h.2.symm ▸ hfit.2) (fun a ha => hf a (List.mem_cons_of_mem _ ha)) t ht

/-- Different keys give different edges by their labels. For a fixed key the
allocation is injective on paths, and within a path the key occurs only once. -/
private theorem unique_allocated {P : Finset (List ℕ)} {L B : Bridges} {a : Edge → List ℕ → Edge}
    {c : ℕ → ℕ} (hL : ∀ p ∈ P, ((L p).map unor).Nodup)
    (hkey : ∀ k, ∀ p ∈ demand P L k, key c (a k p) = k)
    (hinj : ∀ k, Set.InjOn (a k) (demand P L k))
    (hB : ∀ p ∈ P, (B p).map unor = ((L p).map unor).map (fun k => a k p)) :
    ((P.toList.flatMap B).map unor).Nodup := by
  have same {k l p q} (hp : p ∈ demand P L k) (hq : q ∈ demand P L l) (h : a k p = a l q) :
      k = l := (hkey k p hp).symm.trans ((congrArg (key c) h).trans (hkey l q hq))
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro p hp
    have hpP := Finset.mem_toList.mp hp
    rw [hB p hpP]
    exact List.Nodup.map_on (fun _ hk _ hl =>
      same (Finset.mem_filter.mpr ⟨hpP, hk⟩) (Finset.mem_filter.mpr ⟨hpP, hl⟩)) (hL p hpP)
  · refine List.Pairwise.imp_of_mem ?_ P.nodup_toList
    intro p q hp hq hpq
    have hpP := Finset.mem_toList.mp hp
    have hqP := Finset.mem_toList.mp hq
    change List.Disjoint ((B p).map unor) ((B q).map unor)
    rw [hB p hpP, hB q hqP]
    intro e he he'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    obtain ⟨l, hl, h⟩ := List.mem_map.mp he'
    have hpk : p ∈ demand P L k := Finset.mem_filter.mpr ⟨hpP, hk⟩
    have hql : q ∈ demand P L l := Finset.mem_filter.mpr ⟨hqP, hl⟩
    have heq : l = k := same hql hpk h
    subst l
    exact hpq (hinj k hpk hql h.symm)

end RouteSkeletonAux

-- The interface includes `hAU`; the two fiber hypotheses already specify the vertex sets.
set_option linter.unusedVariables false in
open RouteSkeletonAux in
/-- Route each original path on the reserved edges, leaving only within-label gaps. -/
theorem routeSkeleton {E F : ES} {T U A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ}
    (hon : On E T) (hAU : A ⊆ U) (hF : F ⊆ ind E (U \ A)) (hP : Part P pe (ind E A))
    (hpa : PathsOn P A) (hk : P.card ≤ 10 * U.card)
    (hc : ∀ i j, i ≠ j → min (10 * U.card) ((pairE E A c i j).card) ≤
      (pairE F (U \ A) c i j).card) : Nonempty (Skeleton P F c) := by
  classical
  have hne (p) (hp : p ∈ P) : p ≠ [] := by
    intro h
    have hl := (hpa.1 p hp).1.2
    simp [h] at hl
  choose! L hL using fun p (hp : p ∈ P) => shortcut c p (hne p hp)
  choose a ha hinj using allocate hP hL hk hc
  let f (p : List ℕ) (d : Edge) := orient c d (a (unor d) p)
  let B : Bridges := fun p => (L p).map (f p)
  have bought (p) (hp : p ∈ P) (d) (hd : d ∈ L p) :=
    ha (unor d) p (Finset.mem_filter.mpr ⟨hp, List.mem_map_of_mem hd⟩)
  have hf (p) (hp : p ∈ P) (d) (hd : d ∈ L p) : unor (f p d) = a (unor d) p ∧
      c (f p d).1 = d.1 ∧ c (f p d).2 = d.2 := by
    have h := bought p hp d hd
    exact orient_spec h.2 (hon _ (Finset.mem_filter.mp (hF h.1)).1).1.le
  refine ⟨{ B := B, valid := ?_, uniqueEdges := ?_, compatible := ?_ }⟩
  · intro p hp b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    rw [(hf p hp d hd).1]
    exact (bought p hp d hd).1
  · apply unique_allocated (fun p hp => (hL p hp).2.1) (fun k p hp => (ha k p hp).2) hinj
    intro p hp
    simp only [B, List.map_map]
    exact List.map_congr_left (fun d hd => (hf p hp d hd).1)
  · intro p hp
    exact fits_gaps c (f p) _ _ _ (hL p hp).1 (fun d hd => (hf p hp d hd).2)

end EG
