import Submission.RoutesDefs
import Submission.ReservePool

/-! Counting gap occurrences that can ask for a spoke at a given vertex. -/
namespace EG.RouteLinksAux

abbrev Touches (x : ℕ) (d : Edge) := x = d.1 ∨ x = d.2

private theorem touches_unor (x : ℕ) (b : Edge) : Touches x (unor b) ↔ Touches x b := by
  simp only [Touches, unor, ed_fst, ed_snd]
  omega

private theorem path_ends {p : List ℕ} (hp : Path p) :
    p.head! ∈ p ∧ p.getLast! ∈ p ∧ p.head! ≠ p.getLast! := by
  match p with
  | [] | [_] => simp [Path] at hp
  | a :: b :: l =>
    have ht : (a :: b :: l).getLast! ∈ b :: l := List.getLast_mem (List.cons_ne_nil b l)
    exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ ht,
      fun h => (List.nodup_cons.mp hp.1).1 (by change a = _ at h; rwa [h])⟩

private theorem on_pool {E F : ES} {T U A : VS} (hon : On E T) (hF : F ⊆ ind E (U \ A)) :
    On F (U \ A) := by
  intro e he
  obtain ⟨hE, h₁, h₂⟩ := Finset.mem_filter.mp (hF he)
  exact ⟨(hon e hE).1, h₁, h₂⟩

private theorem gaps_projections (s t : ℕ) (bs : List Edge) :
    (gaps s t bs).map Prod.fst = s :: bs.map Prod.snd ∧
    (gaps s t bs).map Prod.snd = bs.map Prod.fst ++ [t] := by
  induction bs generalizing s with
  | nil => simp [gaps]
  | cons b bs ih => simp [gaps, (ih b.2).1, (ih b.2).2]

private theorem request_index {P : Finset (List ℕ)} {B : Bridges} {r : Req}
    (hr : r ∈ requests P B) : r.1 ∈ P ∧ r.2 < (legs B r.1).length := by
  obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  exact ⟨hp, Finset.mem_range.mp hi⟩

/-- A request indexes a real gap. Its vertices are path terminals or bridge
endpoints; in either case they are in `U`. -/
theorem request_spec {E F : ES} {T U A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ}
    (hon : On E T) (hAU : A ⊆ U) (hF : F ⊆ ind E (U \ A)) (hpa : PathsOn P A)
    (sk : Skeleton P F c) {r : Req} (hr : r ∈ requests P sk.B) :
    (leg sk.B r).1 ∈ U ∧ (leg sk.B r).2 ∈ U ∧ c (leg sk.B r).1 = c (leg sk.B r).2 := by
  obtain ⟨hp, hi⟩ := request_index hr
  have hleg : leg sk.B r ∈ legs sk.B r.1 := by
    rw [leg, getElem!_pos (legs sk.B r.1) r.2 hi]; exact List.getElem_mem hi
  obtain ⟨hpath, hv⟩ := hpa.1 _ hp
  obtain ⟨hh, ht, _⟩ := path_ends hpath
  have hb (b) (h : b ∈ sk.B r.1) := (on_pool hon hF).ed (sk.valid r.1 hp b h)
  have proj := gaps_projections r.1.head! r.1.getLast! (sk.B r.1)
  refine ⟨?_, ?_, sk.compatible _ hp _ hleg⟩
  · have hf := List.mem_map_of_mem (f := Prod.fst) hleg
    rw [legs, proj.1] at hf
    rcases List.mem_cons.mp hf with h | h
    · exact h ▸ hAU (hv _ hh)
    · obtain ⟨b, hb', heq⟩ := List.mem_map.mp h
      exact heq ▸ (Finset.mem_sdiff.mp (hb b hb').2.2).1
  · have hs := List.mem_map_of_mem (f := Prod.snd) hleg
    rw [legs, proj.2] at hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨b, hb', heq⟩ := List.mem_map.mp h
      exact heq ▸ (Finset.mem_sdiff.mp (hb b hb').2.1).1
    · exact (List.mem_singleton.mp h) ▸ hAU (hv _ ht)

/-- In the recursion for `gaps`, the two coordinates of each bridge are
charged in successive gaps. At most one of those coordinates can equal `x`. -/
private theorem gaps_count (x s t : ℕ) (bs : List Edge) (hne : ∀ b ∈ bs, b.1 ≠ b.2) :
    (gaps s t bs).countP (Touches x) ≤ (if x = s then 1 else 0) + (if x = t then 1 else 0) +
      (bs.map unor).countP (Touches x) := by
  induction bs generalizing s with
  | nil =>
    simp only [gaps, List.countP_cons, List.countP_nil, List.map_nil, decide_eq_true_eq, Touches]
    split_ifs <;> omega
  | cons b bs ih =>
    have hb := hne b (List.mem_cons_self ..)
    have h := ih b.2 (fun a ha => hne a (List.mem_cons_of_mem b ha))
    simp only [gaps, List.countP_cons, List.map_cons, decide_eq_true_eq, touches_unor]
    change _ + (if x = s ∨ x = b.1 then 1 else 0) ≤
      _ + (_ + if x = b.1 ∨ x = b.2 then 1 else 0)
    split_ifs at h ⊢ <;> omega

private abbrev Terminal (x : ℕ) (p : List ℕ) := x = p.head! ∨ x = p.getLast!

/-- Sum the local accounting over all paths. A path's two terminals are
distinct, so it contributes at most one terminal charge at `x`. -/
private theorem family_count (x : ℕ) (ps : List (List ℕ)) (B : Bridges)
    (hpath : ∀ p ∈ ps, Path p) (hne : ∀ p ∈ ps, ∀ b ∈ B p, b.1 ≠ b.2) :
    (ps.flatMap (legs B)).countP (Touches x) ≤ ps.countP (Terminal x) +
      ((ps.flatMap B).map unor).countP (Touches x) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ht := (path_ends (hpath p (List.mem_cons_self ..))).2.2
    have hg := gaps_count x p.head! p.getLast! (B p) (hne p (List.mem_cons_self ..))
    have hrest := ih (fun q hq => hpath q (List.mem_cons_of_mem p hq))
      (fun q hq => hne q (List.mem_cons_of_mem p hq))
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.map_append, legs,
      Terminal, decide_eq_true_eq]
    simp only [Terminal] at hrest
    split_ifs at hg ⊢ <;> omega

/-- Forgetting request indices gives exactly the concatenated list of gaps.
In particular, repeated equal gaps do not make the occurrence bound invalid. -/
private theorem count_requests (P : Finset (List ℕ)) (B : Bridges) (x : ℕ) :
    ((requests P B).filter (fun r => Touches x (leg B r))).card ≤
      (P.toList.flatMap (legs B)).countP (Touches x) := by
  classical
  let rs := P.toList.flatMap (fun p => List.ofFn (fun i : Fin (legs B p).length => (p, i.val)))
  have hsub : requests P B ⊆ rs.toFinset := by
    intro r hr
    obtain ⟨hp, hi⟩ := request_index hr
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r.1, Finset.mem_toList.mpr hp,
      List.mem_ofFn.mpr ⟨⟨r.2, hi⟩, rfl⟩⟩)
  have hmap : rs.map (leg B) = P.toList.flatMap (legs B) := by
    simp [rs, List.map_flatMap, Function.comp_def, leg]
  calc
    _ ≤ (rs.toFinset.filter (fun r => Touches x (leg B r))).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ ≤ rs.countP (fun r => Touches x (leg B r)) := by
      rw [List.filter_toFinset, List.countP_eq_length_filter]; exact List.toFinset_card_le _
    _ = (rs.map (leg B)).countP (Touches x) := by rw [List.countP_map]; rfl
    _ = _ := by rw [hmap]

/-- Each incident bridge can be charged only once in the whole family, by
`uniqueEdges`. The only remaining charges are the at most eight terminals. -/
theorem congestion {E F : ES} {T U A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ} {L : ℕ}
    (hon : On E T) (hF : F ⊆ ind E (U \ A)) (hpa : PathsOn P A)
    (hdeg : ∀ x ∈ U, (nb F U x).card ≤ L) (sk : Skeleton P F c) (x : ℕ) (hx : x ∈ U) :
    ((requests P sk.B).filter (fun r => Touches x (leg sk.B r))).card ≤ L + 8 := by
  classical
  have hpool := on_pool hon hF
  have ht : P.toList.countP (Terminal x) ≤ 8 := by
    rw [← P.nodup_toList.card_eq_countP (P := Terminal x), Finset.toList_toFinset]
    exact hpa.2 x
  let es := (P.toList.flatMap sk.B).map unor
  have hsub : es.toFinset ⊆ F := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
    exact sk.valid p (Finset.mem_toList.mp hp) b hb
  have he : es.countP (Touches x) ≤ L := by
    calc
      _ = (es.toFinset.filter (Touches x)).card := sk.uniqueEdges.card_eq_countP.symm
      _ ≤ ReserveAux.degree F x := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ = (nb F U x).card := (ReserveAux.card_nb_eq_degree
        (hpool.mono (Finset.Subset.refl F) Finset.sdiff_subset) x).symm
      _ ≤ L := hdeg x hx
  have hf := family_count x P.toList sk.B (fun p hp => (hpa.1 p (Finset.mem_toList.mp hp)).1)
    (fun p hp b hb => (hpool.ed (sk.valid p (Finset.mem_toList.mp hp) b hb)).1)
  exact (count_requests P sk.B x).trans (hf.trans (by change _ + es.countP _ ≤ _; omega))

end EG.RouteLinksAux
