import Submission.Scaffold

/-!
# Routing paths for a cap

A forbidden set constrains the *interior* of a route, not its ends. We can
therefore protect an entire fixed arm (including the intended junction),
route to that junction, and follow the arm backwards. Iterating this operation
alternates the two reservoirs in `chain_route`. Finally, `Pat.cap_fits_of_canRoute`
reserves all old vertices and hubs, selecting edge paths with private interiors.
-/

namespace E571

open E571.Seq

variable {X : Type} {G : SimpleGraph X} {n : ℕ} {x y b : X} {Z : Finset X}

private theorem route_subset {Z' : Finset X} (hr : Route G n x y Z') (hZ : Z ⊆ Z') :
    Route G n x y Z := by
  obtain ⟨p, hp, hx, hy, h⟩ := hr
  exact ⟨p, hp, hx, hy, fun j hj hj' hz => h j hj hj' (hZ hz)⟩

private theorem route_reverse (hr : Route G n x y Z) : Route G n y x Z := by
  obtain ⟨p, hp, hx, hy, h⟩ := hr
  refine ⟨fun j => p j.rev, ⟨hp.1.comp Fin.rev_injective, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp.2 j.rev).symm
  · simpa only [first, last, Fin.rev_zero] using hy
  · simpa only [first, last, Fin.rev_last] using hx
  · intro j hj hj'
    apply h j.rev <;> simp only [Fin.val_rev] <;> omega

/-- Including the last vertex in an avoidance assertion upgrades interior
avoidance to avoidance at every positive coordinate. -/
private theorem positive_avoids {p : Seq X n}
    (h : ∀ j : Fin (n + 1), 0 < j.val → j.val < n → p j ∉ Z) (hl : last p ∉ Z)
    (j : Fin (n + 1)) (hj : 0 < j.val) : p j ∉ Z := by
  by_cases hj' : j.val = n
  · rw [show j = Fin.last n from Fin.ext hj']
    exact hl
  · exact h j hj (by omega)

private theorem outside_range {p : Seq X n}
    (hf : first p ≠ b) (hpos : ∀ j : Fin (n + 1), 0 < j.val → p j ≠ b) :
    b ∉ Set.range p := by
  rintro ⟨j, hj⟩
  cases j using Fin.cases with
  | zero => exact hf hj
  | succ j => exact hpos j.succ (Fin.succ_pos _) hj

open scoped Classical in
private theorem route_snoc (hr : Route G n x y (insert b Z)) (hadj : G.Adj y b)
    (hx : x ≠ b) (hy : y ∉ Z) : Route G (n + 1) x b Z := by
  obtain ⟨r, hp, hf, hl, h⟩ := hr
  have hlast : last r ∉ insert b Z := by simpa [hl] using (And.intro hadj.ne hy)
  have hpos := positive_avoids h hlast
  have hnew : b ∉ Set.range r := outside_range (hf ▸ hx) (fun j hj he =>
    hpos j hj (Finset.mem_insert.mpr (.inl he)))
  refine ⟨Fin.snoc r b, path_snoc hp (hl ▸ hadj) hnew, ?_, Fin.snoc_last _ _, ?_⟩
  · simpa only [first, Fin.snoc_apply_zero] using hf
  · intro j hj₀ hj₁
    cases j using Fin.lastCases with
    | last => simp at hj₁
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact fun hz => hpos j hj₀ (Finset.mem_insert_of_mem hz)

open scoped Classical in
/-- Follow a fixed arm backwards from the end of a route. The route may meet
its forbidden set at the junction; the arm's first vertex may belong to `Z`,
since it is the new terminal. This also works for an arm of length zero. -/
theorem route_with_arm {X : Type} {G : SimpleGraph X} {n i : ℕ} {x y b : X}
    {Z : Finset X} (p : Seq X i) (hp : Seq.path G p) (hb : Seq.first p = b)
    (hy : Seq.last p = y) (hx : x ∉ Set.range p)
    (hfresh : ∀ j : Fin (i + 1), 0 < j.val → p j ∉ Z)
    (hr : Route G n x y (Z ∪ (Finset.univ.image p))) : Route G (n + i) x b Z := by
  induction i generalizing b Z with
  | zero =>
    have hby : b = y := hb.symm.trans hy
    exact hby ▸ route_subset hr Finset.subset_union_left
  | succ i ih =>
    let t : Seq X i := Fin.tail p
    have ht : path G t := ⟨hp.1.comp (Fin.succ_injective _), fun j => hp.2 j.succ⟩
    have htlast : last t = y := by simpa only [t, last, Fin.tail, Fin.succ_last] using hy
    have hbt (j : Fin (i + 1)) : t j ≠ b := fun he =>
      j.succ_ne_zero (hp.1 (he.trans hb.symm))
    have hrt : Route G (n + i) x (first t) (insert b Z) := by
      apply ih t ht rfl htlast (fun ⟨j, he⟩ => hx ⟨j.succ, he⟩)
      · intro j _
        exact fun hj => (Finset.mem_insert.mp hj).elim (hbt j) (hfresh j.succ (Fin.succ_pos j))
      · apply route_subset hr
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hb⟩)
          · exact Finset.mem_union_left _ hv
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩)
    apply route_snoc hrt
    · rw [← hb]
      exact (hp.2 0).symm
    · exact fun he => hx ⟨0, hb.trans he.symm⟩
    · exact hfresh (0 : Fin (i + 1)).succ (Fin.succ_pos _)

/-- Route `q` links of length `l`, ending at `y`. Only an interior junction
has to be chosen outside `Z`; neither `x` nor `y` has this restriction. -/
theorem chain_route (q l U : ℕ) (hq : 0 < q) (hl : 0 < l) :
    ∃ M W : ℕ, ∀ {X : Type} [Fintype X] (G : SimpleGraph X) (R C : Finset X)
      (x y : X) (Z : Finset X), M ≤ R.card → M ≤ C.card → Disjoint R C →
      y ∉ R → x ≠ y → (if q % 2 = 1 then x ∈ R else x ∈ C) → Z.card ≤ U →
      (∀ a ∈ R, ∀ b ∈ C, CanRoute G l W a b) → (∀ a ∈ R, CanRoute G l W a y) →
      Route G (q * l) x y Z := by
  classical
  induction q generalizing U with
  | zero => omega
  | succ q ih =>
    by_cases hq₀ : q = 0
    · subst q
      refine ⟨0, U, ?_⟩
      intro X _ G R C x y Z _ _ _ _ _ hx hZ _ hy
      simpa only [Nat.zero_add, Nat.one_mul] using hy x (by simpa using hx) Z hZ
    -- Construct the last link first. The prefix will avoid its entire image.
    obtain ⟨M, W, hprefix⟩ := ih (U + (l + 1)) (by omega)
    refine ⟨max M (U + (l + 1)), max W (U + 1), ?_⟩
    intro X _ G R C x y Z hR hC hRC _ hxy hx hZ links ends
    have hsize : (insert x Z).card ≤ U + 1 := (Finset.card_insert_le ..).trans (by omega)
    obtain ⟨w, hw, hwZ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (insert x Z).card < R.card by omega)
    obtain ⟨p, hp, hpy, hpw, hav⟩ := route_reverse (ends w hw (insert x Z)
      (hsize.trans (le_max_right ..)))
    have hpos := positive_avoids hav (hpw ▸ hwZ)
    rw [Nat.succ_mul]
    apply route_with_arm p hp hpy hpw
    · exact outside_range (hpy ▸ hxy.symm) fun j hj he => hpos j hj (Finset.mem_insert.mpr (.inl he))
    · exact fun j hj hz => hpos j hj (Finset.mem_insert_of_mem hz)
    -- In the prefix, the color classes trade places, and `w` is its terminal.
    apply hprefix G C R x w _ ((le_max_left ..).trans hC) ((le_max_left ..).trans hR)
      hRC.symm (Finset.disjoint_left.mp hRC hw) (fun he => hwZ (Finset.mem_insert.mpr (.inl he.symm)))
    · split_ifs at hx ⊢ <;> first | assumption | omega
    · have hcard : (Finset.univ.image p).card ≤ l + 1 := by
        simpa using (Finset.card_image_le (s := Finset.univ) (f := p))
      exact (Finset.card_union_le ..).trans (Nat.add_le_add hZ hcard)
    · intro a ha b hb S hS
      exact route_reverse (links b hb a ha S (hS.trans (le_max_left ..)))
    · intro a ha S hS
      exact route_reverse (links w hw a ha S (hS.trans (le_max_left ..)))

/-- Greedily choose one block per index. A new block must have distinct
coordinates, all different from every coordinate in the current assignment.
The seed only supplies dummy blocks for the as-yet unassigned indices. -/
private theorem select_blocks {E T I : Type} [Fintype E] (coord : T → I → X)
    (ok : E → T → Prop) (seed : E → T)
    (pick : ∀ (e : E) (f : E → T), ∃ t, ok e t ∧ Function.Injective (coord t) ∧
      ∀ i a j, coord t i ≠ coord (f a) j) :
    ∃ f : E → T, (∀ e, ok e (f e)) ∧
      Function.Injective (fun q : E × I => coord (f q.1) q.2) := by
  classical
  have partialChoice (S : Finset E) : ∃ f : E → T, (∀ e ∈ S, ok e (f e)) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ i j, coord (f a) i = coord (f b) j → (a, i) = (b, j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨seed, by simp, by simp⟩
    | insert e S he ih =>
      obtain ⟨f, hok, hinj⟩ := ih
      obtain ⟨t, ht, hit, hsep⟩ := pick e f
      let g := Function.update f e t
      have hself : g e = t := Function.update_self ..
      have hkeep {a : E} (ha : a ∈ S) : g a = f a :=
        Function.update_of_ne (show a ≠ e from fun h => he (h ▸ ha)) t f
      refine ⟨g, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rwa [hself]
        · rw [hkeep ha]; exact hok a ha
      · intro a ha b hb i j h
        rcases Finset.mem_insert.mp ha with rfl | haS <;> rcases Finset.mem_insert.mp hb with rfl | hbS
        · rw [hself] at h; exact Prod.ext rfl (hit h)
        · rw [hself, hkeep hbS] at h; exact (hsep _ _ _ h).elim
        · rw [hkeep haS, hself] at h; exact (hsep _ _ _ h.symm).elim
        · rw [hkeep haS, hkeep hbS] at h; exact hinj _ haS _ hbS _ _ h
  obtain ⟨f, hf, hinj⟩ := partialChoice Finset.univ
  exact ⟨f, fun e => hf e (Finset.mem_univ e), fun ⟨a, i⟩ ⟨b, j⟩ =>
    hinj a (Finset.mem_univ a) b (Finset.mem_univ b) i j⟩

namespace Pat

/-- Route each old edge while avoiding the old vertices, the hubs, and the
already selected interiors. There are only `card E * k` interior slots;
shared old endpoints do not have to be removed from the forbidden set. -/
theorem cap_fits_of_canRoute (P : Pat) (k : ℕ) (hb : P.Bip) (he : Nonempty P.E)
    {X : Type} {G : SimpleGraph X} {s : X → Bool}
    (hs : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y)
    (old : P.V ↪ X) (hubs : Bool ↪ X)
    (hOldHubs : Disjoint (Set.range old) (Set.range hubs))
    (hspoke : ∀ v, G.Adj (hubs (P.col v)) (old v))
    (hroute : ∀ e, CanRoute G (k + 1) (Fintype.card P.V + 2 + Fintype.card P.E * k)
      (old (P.start e)) (old (P.stop e))) : (P.cap k).Fits G s := by
  classical
  let fixed := Finset.univ.map old ∪ Finset.univ.map hubs
  have hfixed : fixed.card ≤ Fintype.card P.V + 2 := by
    simpa [fixed] using Finset.card_union_le (Finset.univ.map old) (Finset.univ.map hubs)
  let coord (p : Seq X (k + 1)) (j : Fin k) := p j.succ.castSucc
  let ok (e : P.E) (p : Seq X (k + 1)) := path G p ∧ first p = old (P.start e) ∧
    last p = old (P.stop e) ∧ ∀ j, coord p j ∉ fixed
  obtain ⟨f, hok, hinj⟩ := select_blocks coord ok (fun e _ => old (P.start e)) (by
    intro e f
    let used := Finset.univ.image (P.capInterior f)
    have hused : used.card ≤ Fintype.card P.E * k := by
      simpa [used] using (Finset.card_image_le (s := Finset.univ) (f := P.capInterior f))
    obtain ⟨p, hp, h₀, h₁, hav⟩ := hroute e (fixed ∪ used)
      ((Finset.card_union_le ..).trans (Nat.add_le_add hfixed hused))
    have hcoord (j : Fin k) : coord p j ∉ fixed ∪ used :=
      hav j.succ.castSucc (Fin.succ_pos _) (Nat.succ_lt_succ j.isLt)
    refine ⟨p, ⟨hp, h₀, h₁, fun j hj => hcoord j (Finset.mem_union_left _ hj)⟩,
      fun a b h => Fin.succ_injective _ (Fin.castSucc_injective _ (hp.1 h)), ?_⟩
    intro i a j h
    exact hcoord i (Finset.mem_union_right _ (h ▸
      Finset.mem_image_of_mem (P.capInterior f) (Finset.mem_univ (a, j)))))
  have hav (q : P.E × Fin k) : P.capInterior f q ∉ fixed := (hok q.1).2.2.2 q.2
  refine P.cap_fits_paths k hb he old hubs f old.injective hubs.injective (fun e => (hok e).1)
    (fun e => (hok e).2.1) (fun e => (hok e).2.2.1) hspoke hinj hOldHubs
    (Set.disjoint_range_iff.mpr ?_) (Set.disjoint_range_iff.mpr ?_) hs
  · intro v q h
    exact hav q (h ▸ Finset.mem_union_left _ (Finset.mem_map_of_mem old (Finset.mem_univ v)))
  · intro b q h
    exact hav q (h ▸ Finset.mem_union_right _ (Finset.mem_map_of_mem hubs (Finset.mem_univ b)))

end Pat
end E571
