import Submission.Scaffold

/-!
# Extracting a brush from rich path fibers

After deleting paths hitting a forbidden set, pigeonholing a prefix gives a large
family of *distinct* suffixes at a single root. We use the same two operations to
choose each child. At the child, deleting hits at positive positions allows its
arms to meet at their start but nowhere else.
-/

namespace E571

open E571.Seq

variable {X : Type} {G : SimpleGraph X} {D l m n M i : ℕ}

open scoped Classical in
/-- Only test the positive coordinates: the common root is allowed to be used. -/
private noncomputable def fresh (S : Finset (Seq X n)) (W : Finset X) :=
  S.filter fun p => ∀ j : Fin n, p j.succ ∉ W

open scoped Classical in
/-- Union bound over the position of a hit and the vertex hit there. -/
private theorem card_le_fresh_add [Fintype X] (hD : ∀ v, G.degree v ≤ D)
    {S : Finset (Seq X n)} (hS : S ⊆ paths G n) {x : X} (hx : ∀ p ∈ S, first p = x)
    (W : Finset X) : S.card ≤ (fresh S W).card + n * W.card * D ^ (n - 1) := by
  let hits (a : Fin n × X) := S.filter fun p => first p = x ∧ p a.1.succ = a.2
  let I := (Finset.univ : Finset (Fin n)) ×ˢ W
  let bad := I.biUnion hits
  have hbad : bad.card ≤ n * W.card * D ^ (n - 1) := by
    simpa only [I, Finset.card_product, Finset.card_univ, Fintype.card_fin] using
      I.card_biUnion_le_card_mul hits (D ^ (n - 1)) (fun a _ =>
        card_filter_first_apply_le hD hS (Fin.succ_pos a.1) x a.2)
  have hgood : S \ bad ⊆ fresh S W := by
    intro p hp
    obtain ⟨hpS, hn⟩ := Finset.mem_sdiff.mp hp
    refine Finset.mem_filter.mpr ⟨hpS, fun j hj => hn ?_⟩
    exact Finset.mem_biUnion.mpr ⟨(j, p j.succ), Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩,
      Finset.mem_filter.mpr ⟨hpS, hx p hpS, rfl⟩⟩
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (Finset.card_le_card hgood) hbad)

open scoped Classical in
/-- On a fiber of the prefix map the suffix map is injective, so the pigeonhole
bound counts different tails, not their multiplicities. -/
private theorem many_suffixes [Fintype X] (hD : ∀ v, G.degree v ≤ D)
    {S : Finset (Seq X l)} (hS : S ⊆ paths G l) {x : X} (hx : ∀ p ∈ S, first p = x)
    (e : m + n = l) {A : ℕ} (hmany : D ^ m * A < S.card) :
    ∃ (w : X) (U : Finset (Seq X n)), A < U.card ∧
      ∀ q ∈ U, first q = w ∧ ∃ p ∈ S, q = slice p m n e.le := by
  let pref (p : Seq X l) := slice p 0 m (by omega)
  let tail' (p : Seq X l) := slice p m n e.le
  have hpre := card_cut_prefix_le hD hS hx m (by omega)
  obtain ⟨s, _, hs⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := pref) (fun p hp => slice_mem_cut hp 0 m (by omega))
    ((Nat.mul_le_mul_right A hpre).trans_lt hmany)
  let E := S.filter fun p => pref p = s
  have hinj : Set.InjOn tail' ↑E := by
    intro p hp q hq he
    have h := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    funext j
    by_cases hj : j.val ≤ m
    · simpa [pref, slice] using congrFun h ⟨j.val, by omega⟩
    · simpa [tail', slice, Nat.add_sub_of_le (by omega : m ≤ j.val)] using
        congrFun he ⟨j.val - m, by omega⟩
  refine ⟨last s, E.image tail', (Finset.card_image_of_injOn hinj).symm ▸ hs, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hpS, he⟩ := Finset.mem_filter.mp hp
  exact ⟨by rw [← he]; simp [pref, tail'], p, hpS, rfl⟩

/-- Pack `M` disjoint copies of a block whenever a single block can avoid the
images of the previously chosen copies. `P` records the structure on a block. -/
private theorem pack_copies {V : Type} [Fintype V] (M : ℕ) (P : (V → X) → Prop)
    (pick : ∀ W : Finset X, W.card ≤ M * Fintype.card V →
      ∃ g : V → X, Function.Injective g ∧ (∀ v, g v ∉ W) ∧ P g) :
    ∃ f : Fin M → V → X, Function.Injective (Function.uncurry f) ∧ ∀ a, P (f a) := by
  classical
  induction M with
  | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a.1, fun a => Fin.elim0 a⟩
  | succ k ih =>
    obtain ⟨f, hf, hP⟩ := ih (fun W hW => pick W
      (hW.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))))
    let W := Finset.univ.image (Function.uncurry f)
    have hsize : W.card ≤ k * Fintype.card V := by
      simpa [W] using (Finset.card_image_le (s := Finset.univ) (f := Function.uncurry f))
    obtain ⟨g, hg, hnew, hPg⟩ := pick W (hsize.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)))
    have ne (v : V) (a : Fin k) (u : V) : g v ≠ f a u := fun h => hnew v
      (h ▸ Finset.mem_image_of_mem (Function.uncurry f) (Finset.mem_univ (a,u)))
    refine ⟨Fin.cons g f, ?_, Fin.forall_fin_succ.mpr ⟨hPg, hP⟩⟩
    rintro ⟨a,v⟩ ⟨b,u⟩ he
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact Prod.ext rfl (hg he)
      | succ b => exact False.elim (ne v b u he)
    | succ a =>
      cases b using Fin.cases with
      | zero => exact False.elim (ne u a v he.symm)
      | succ b =>
        have h : (a,v) = (b,u) := hf he
        cases h
        rfl

private def armCost (M i : ℕ) := i * (M * i)

open scoped Classical in
/-- Select `M` paths from a fixed child. Their positive coordinates are
jointly injective. When `i = 0` we need only a nonempty family of paths. -/
private theorem pack_arms [Fintype X] (hD : ∀ v, G.degree v ≤ D)
    {U : Finset (Seq X i)} (hU : U ⊆ paths G i) {c : X} (hc : ∀ q ∈ U, first q = c)
    (hbig : armCost M i * D ^ (i - 1) < U.card) :
    ∃ f : Fin M → Fin i → X, Function.Injective (Function.uncurry f) ∧
      ∀ b, Fin.cons c (f b) ∈ U := by
  apply pack_copies M (fun g => Fin.cons c g ∈ U)
  intro W hW
  rw [Fintype.card_fin] at hW
  have hcost := Nat.mul_le_mul_right (D ^ (i - 1)) (Nat.mul_le_mul_left i hW)
  have hloss := card_le_fresh_add hD hU hc W
  change i * (M * i) * _ < _ at hbig
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (fresh U W).card)
  obtain ⟨hqU, hqW⟩ := Finset.mem_filter.mp hq
  refine ⟨Fin.tail q, (mem_paths.mp (hU hqU)).1.comp (Fin.succ_injective i), hqW, ?_⟩
  rw [← hc q hqU]
  simpa only [first, Fin.cons_self_tail] using hqU

private abbrev BranchV (M i : ℕ) := Unit ⊕ (Fin M × Fin i)

private def armSeq (g : BranchV M i → X) (b : Fin M) : Seq X i :=
  Fin.cons (g (.inl ())) (fun j => g (.inr (b,j)))

private structure BranchOK (G : SimpleGraph X) (Y Z : Finset X) (w : X)
    (g : BranchV M i → X) : Prop where
  spoke : G.Adj w (g (.inl ()))
  paths : ∀ b, path G (armSeq g b)
  tips : ∀ b, last (armSeq g b) ∈ Y
  outside : ∀ v, g v ≠ w ∧ g v ∉ Z

/-- The first summand pays for avoiding earlier branches, the second for
finding a child with enough tails to pack the arms of the next branch. -/
private def brushCost (M i : ℕ) := (i + 1) * (M * (1 + M * i)) + armCost M i

private theorem last_suffix (p : Seq X l) (e : m + n = l) :
    last (slice p m n e.le) = last p := congrArg p (Fin.ext e)

open scoped Classical in
private theorem pick_branch [Fintype X] (hD : ∀ v, G.degree v ≤ D)
    {S : Finset (Seq X (i + 1))} (hS : S ⊆ paths G (i + 1))
    {w : X} (hw : ∀ p ∈ S, first p = w) {Y Z : Finset X}
    (hY : ∀ p ∈ S, last p ∈ Y) (hZ : ∀ p ∈ S, ∀ j, p j ∉ Z)
    (hmany : brushCost M i * D ^ i < S.card)
    (W : Finset X) (hW : W.card ≤ M * Fintype.card (BranchV M i)) :
    ∃ g : BranchV M i → X, Function.Injective g ∧ (∀ v, g v ∉ W) ∧ BranchOK G Y Z w g := by
  have hsize : W.card ≤ M * (1 + M * i) := by simpa [BranchV] using hW
  have hloss := card_le_fresh_add hD hS hw W
  simp only [Nat.add_sub_cancel] at hloss
  have hcost := Nat.mul_le_mul_right (D ^ i) (Nat.mul_le_mul_left (i + 1) hsize)
  rw [brushCost, Nat.add_mul] at hmany
  have hscale : D ^ 1 * (armCost M i * D ^ (i - 1)) = armCost M i * D ^ i := by
    cases i with
    | zero => simp [armCost]
    | succ k => rw [Nat.succ_sub_one, pow_succ D k, pow_one]; ac_rfl
  have hbig : D ^ 1 * (armCost M i * D ^ (i - 1)) < (fresh S W).card := by rw [hscale]; omega
  have hsub : fresh S W ⊆ S := Finset.filter_subset ..
  have e : 1 + i = i + 1 := Nat.add_comm ..
  obtain ⟨c, U, hcard, hsrc⟩ := many_suffixes hD (hsub.trans hS) (fun p hp => hw p (hsub hp)) e hbig
  have hroot (q : Seq X i) (hq : q ∈ U) := (hsrc q hq).1
  have hinfo (q : Seq X i) (hq : q ∈ U) :
      path G q ∧ last q ∈ Y ∧ G.Adj w (first q) ∧ ∀ j, q j ∉ W ∧ q j ≠ w ∧ q j ∉ Z := by
    obtain ⟨p, hp, rfl⟩ := (hsrc q hq).2
    obtain ⟨hpS, hpW⟩ := Finset.mem_filter.mp hp
    have hpath := mem_paths.mp (hS hpS)
    refine ⟨path_slice hpath .., last_suffix p e ▸ hY p hpS, ?_, ?_⟩
    · rw [← hw p hpS]
      exact hpath.2 0
    · intro j
      have he : slice p 1 i e.le j = p j.succ := congrArg p (Fin.ext (Nat.one_add j.val))
      rw [he]
      exact ⟨hpW j, fun h => j.succ_ne_zero (hpath.1 (h.trans (hw p hpS).symm)), hZ p hpS j.succ⟩
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨f, hf, hmem⟩ := pack_arms hD (fun q hq => mem_paths.mpr (hinfo q hq).1) hroot hcard
  let g : BranchV M i → X := Sum.elim (fun _ => c) (Function.uncurry f)
  have hout (v : BranchV M i) : g v ∉ W ∧ g v ≠ w ∧ g v ∉ Z := by
    rcases v with _ | ⟨b,t⟩
    · change c ∉ W ∧ c ≠ w ∧ c ∉ Z
      rw [← hroot q₀ hq₀]
      exact (hinfo q₀ hq₀).2.2.2 0
    · exact (hinfo _ (hmem b)).2.2.2 t.succ
  refine ⟨g, ?_, fun v => (hout v).1, ⟨?_, fun b => (hinfo _ (hmem b)).1,
    fun b => (hinfo _ (hmem b)).2.1, fun v => (hout v).2⟩⟩
  · apply Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim ..) hf
    rintro _ ⟨b,t⟩ he
    apply t.succ_ne_zero
    apply (hinfo _ (hmem b)).1.1
    exact he.symm
  · change G.Adj w c
    rw [← hroot q₀ hq₀]
    exact (hinfo q₀ hq₀).2.2.1

/-- Group the nonroot labels of `BrushV` into whole branches. -/
private def branchIndex : Fin M ⊕ ((Fin M × Fin M) × Fin i) ↪ Fin M × BranchV M i where
  toFun := Sum.elim (fun a => (a, .inl ())) (fun q => (q.1.1, .inr (q.1.2, q.2)))
  inj' := Function.LeftInverse.injective (g := fun ⟨a,v⟩ =>
    v.elim (fun _ => .inl a) (fun ⟨b,t⟩ => .inr ((a,b),t))) (by rintro (a | ⟨⟨a,b⟩,t⟩) <;> rfl)

open scoped Classical in
private theorem brush_of_many [Fintype X] (hD : ∀ v, G.degree v ≤ D)
    {S : Finset (Seq X (i + 1))} (hS : S ⊆ paths G (i + 1))
    {w : X} (hw : ∀ p ∈ S, first p = w) {Y Z : Finset X}
    (hY : ∀ p ∈ S, last p ∈ Y) (hZ : ∀ p ∈ S, ∀ j, p j ∉ Z)
    (hmany : brushCost M i * D ^ i < S.card) :
    ∃ F : Brush G Y M i, ∀ a, F.f a ∉ Z := by
  obtain ⟨g, hg, hok⟩ := pack_copies M (BranchOK G Y Z w (M := M) (i := i))
    (pick_branch hD hS hw hY hZ hmany)
  let f : BrushV M i ↪ X := ⟨Sum.elim (fun _ => w) (Function.uncurry g ∘ branchIndex),
    Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim ..) (hg.comp branchIndex.injective)
      (fun _ v => ((hok (branchIndex v).1).outside (branchIndex v).2).1.symm)⟩
  have hnode (a b : Fin M) (j : Fin (i+1)) : f (brushNode a b j) = armSeq (g a) b j := by
    cases j using Fin.cases <;> rfl
  refine ⟨⟨f, fun a => (hok a).spoke, ?_, ?_⟩, ?_⟩
  · intro a b j
    simpa only [hnode] using ((hok a).paths b).2 j
  · intro a b
    simpa only [hnode, last] using (hok a).tips b
  · rintro (_ | v)
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hmany)
      change w ∉ Z
      rw [← hw p hp]
      exact hZ p hp 0
    · exact ((hok (branchIndex v).1).outside (branchIndex v).2).2

/-- If every endpoint in a sufficiently large set `Y` has a rich fiber from
`x`, there is an embedded brush with all tips in `Y`, avoiding all of `Z`.
The richness threshold is uniform in the host, degree, and path family. -/
theorem extract_brush (l i M J K zmax : ℕ) (hr : i + 1 ≤ l) (hK : 1 ≤ K) :
    ∃ B : ℕ, ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (d : ℕ) (T : Finset (Seq X l))
      (x : X) (Y Z : Finset X), 0 < d → Degrees G d (K * d) → T ⊆ Seq.paths G l →
      d ^ (l - 1) ≤ J * Y.card → (∀ y ∈ Y, B < (Seq.fiber T x y).card) → Z.card ≤ zmax →
      x ∉ Z → ∃ F : Brush G Y M i, ∀ a, F.f a ∉ Z := by
  classical
  let C := brushCost M i + l * zmax
  let L := K ^ (l - 1) * J
  refine ⟨C * L, ?_⟩
  intro X _ G d T x Y Z hd hdeg hT hY hB hZ hxZ
  let D := K * d
  have hD (v : X) : G.degree v ≤ D := (hdeg v).2
  have hYD : D ^ (l - 1) ≤ L * Y.card := by
    dsimp only [D, L]
    rw [mul_pow, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hY
  have hYn : Y.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (Nat.mul_pos hK hd) (l - 1)).trans_le hYD))
  let S := T.filter fun p => first p = x ∧ last p ∈ Y
  have hS : S ⊆ paths G l := (Finset.filter_subset _ _).trans hT
  have hroot (p : Seq X l) (hp : p ∈ S) : first p = x := (Finset.mem_filter.mp hp).2.1
  have hend (p : Seq X l) (hp : p ∈ S) : last p ∈ Y := (Finset.mem_filter.mp hp).2.2
  have hfib (y : X) (hy : y ∈ Y) : (S.filter fun p => last p = y) = fiber T x y := by
    ext p
    simp only [S, Finset.mem_filter, mem_fiber]
    constructor
    · rintro ⟨⟨hp, hx, _⟩, he⟩
      exact ⟨hp, hx, he⟩
    · rintro ⟨hp, hx, he⟩
      exact ⟨⟨hp, hx, he ▸ hy⟩, he⟩
  have htotal : C * D ^ (l - 1) < S.card := calc
    _ ≤ C * (L * Y.card) := Nat.mul_le_mul_left _ hYD
    _ = ∑ _y ∈ Y, C * L := by simp [Nat.mul_comm, Nat.mul_assoc]
    _ < ∑ y ∈ Y, (S.filter fun p => last p = y).card :=
      Finset.sum_lt_sum_of_nonempty hYn (fun y hy => hfib y hy ▸ hB y hy)
    _ = _ := (Finset.card_eq_sum_card_fiberwise (f := last) hend).symm
  -- Delete forbidden hits and pigeonhole prefixes of length `l - (i+1)`.
  have hloss := card_le_fresh_add hD hS hroot Z
  have hbudget := Nat.mul_le_mul_right (D ^ (l - 1)) (Nat.mul_le_mul_left l hZ)
  have e : l - (i + 1) + (i + 1) = l := Nat.sub_add_cancel hr
  have hbig : D ^ (l - (i + 1)) * (brushCost M i * D ^ i) < (fresh S Z).card := calc
    _ = brushCost M i * D ^ (l - 1) := by
      rw [show l - 1 = l - (i + 1) + i by omega, pow_add]; ac_rfl
    _ < _ := by dsimp only [C] at htotal; rw [Nat.add_mul] at htotal; omega
  have hsub : fresh S Z ⊆ S := Finset.filter_subset ..
  obtain ⟨w, U, hcard, hsrc⟩ := many_suffixes hD (hsub.trans hS) (fun p hp => hroot p (hsub hp)) e hbig
  apply brush_of_many hD (S := U) (w := w) ?_ (fun q hq => (hsrc q hq).1) ?_ ?_ hcard
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := (hsrc q hq).2
    exact mem_paths.mpr (path_slice (mem_paths.mp (hS (hsub hp))) ..)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := (hsrc q hq).2
    rw [last_suffix p e]
    exact hend p (hsub hp)
  · have havoid (p : Seq X l) (hp : p ∈ fresh S Z) : ∀ j, p j ∉ Z := by
      refine Fin.forall_fin_succ.mpr ⟨?_, (Finset.mem_filter.mp hp).2⟩
      change first p ∉ Z
      rwa [hroot p (hsub hp)]
    intro q hq j
    obtain ⟨p, hp, rfl⟩ := (hsrc q hq).2
    exact havoid p hp _

end E571
