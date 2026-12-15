import Submission.Small

/-! A rich countable set admits independent copies over every finite base. -/
namespace EP713.Tower
open Finset Filter
open scoped Classical

/-- A copy defined on `dom`. The marginal rank of `B` over the image has
not dropped below its value over the fixed base `A`. -/
private structure PartialCopy (T : Tower) (S : Set T.Point) (A B : Finset S) where
  dom : Finset S
  f : S → S
  base : A ⊆ dom
  fix : ∀ x ∈ A, f x = x
  rel : ∀ {n : ℕ} (a : Fin n → S), pts a ⊆ dom → T.Related S a (f ∘ a)
  bound : T.subrank S (A ∪ B) - T.subrank S A ≤
    T.subrank S (dom.image f ∪ B) - T.subrank S (dom.image f)

variable {T : Tower} {S : Set T.Point} {A B : Finset S}

private lemma pts_image_listing (f : S → S) (D : Finset S) :
    pts (f ∘ listing D) = D.image f := by
  calc
    _ = (pts (listing D)).image f := by unfold pts; rw [image_image]
    _ = D.image f := by rw [pts_listing]

private lemma extend_copy (hs : T.Rich S) (p : PartialCopy T S A B) (x : S) :
    ∃ q : PartialCopy T S A B,
      (∀ z ∈ p.dom, z ∈ q.dom ∧ q.f z = p.f z) ∧ x ∈ q.dom := by
  by_cases hx : x ∈ p.dom
  · exact ⟨p, fun _ hz => ⟨hz, rfl⟩, hx⟩
  have hp := p.rel (listing p.dom) (by rw [pts_listing])
  obtain ⟨y, hxy, hy⟩ := hs _ _ hp x (p.dom.image p.f ∪ B)
  let g := Function.update p.f x y
  have hg (z : S) (hz : z ∈ p.dom) : g z = p.f z :=
    Function.update_of_ne (show z ≠ x from fun e => hx (e ▸ hz)) y p.f
  have hgx : g x = y := Function.update_self ..
  have he : g ∘ vect x (listing p.dom) = vect y (p.f ∘ listing p.dom) := by
    funext i
    cases i using Fin.cases with
    | zero => exact hgx
    | succ i => exact hg (listing p.dom i) (p.dom.equivFin.symm i).property
  refine ⟨⟨insert x p.dom, g, p.base.trans (subset_insert ..), ?_, ?_, ?_⟩,
    fun z hz => ⟨mem_insert_of_mem hz, hg z hz⟩, mem_insert_self ..⟩
  · exact fun z hz => (hg z (p.base hz)).trans (p.fix z hz)
  · intro n a ha
    obtain ⟨j, rfl⟩ := pts_factor (a := a) (b := vect x (listing p.dom))
      (by simpa only [pts_vect, pts_listing] using ha)
    rw [← he] at hxy
    exact T.related_pull S hxy j
  · -- The two rank equalities turn the lower bound for the gain from `y`
    -- into a lower bound for the gain from `B` over the enlarged image.
    have hD := T.related_dim S hp
    have hi := T.related_dim S hxy
    simp only [pts_vect, pts_image_listing, pts_listing] at hD hi hy
    have hgi : p.dom.image g = p.dom.image p.f := image_congr fun z hz => hg z hz
    rw [image_insert, hgx, hgi, insert_union]
    rw [hi, hD] at hy
    apply p.bound.trans
    rw [sub_le_sub_iff, add_comm]
    exact sub_le_sub_iff.mp hy

/-- Exhaust the set by partial copies. Every finite restriction of the limit
already agrees with one of the partial copies. -/
private lemma union_copies [Countable S] (hs : T.Rich S) (A B : Finset S) :
    ∃ f : S → S, ∀ D : Finset S, ∃ p : PartialCopy T S A B,
      D ⊆ p.dom ∧ Set.EqOn f p.f D := by
  -- The extra `none` also allows `S` to be empty.
  obtain ⟨e, he⟩ := exists_surjective_nat (Option S)
  have next (n : ℕ) (p : PartialCopy T S A B) :
      ∃ q : PartialCopy T S A B,
        (∀ z ∈ p.dom, z ∈ q.dom ∧ q.f z = p.f z) ∧
        ∀ x, e n = some x → x ∈ q.dom := by
    cases e n with
    | none => exact ⟨p, fun _ hz => ⟨hz, rfl⟩, by simp⟩
    | some x =>
      obtain ⟨q, hq, hx⟩ := extend_copy hs p x
      exact ⟨q, hq, by simpa using hx⟩
  choose step hstep using next
  let p₀ : PartialCopy T S A B := ⟨A, id, Subset.rfl, fun _ _ => rfl,
    fun _ _ _ => Iff.rfl, by simp⟩
  let p : ℕ → PartialCopy T S A B := Nat.rec p₀ step
  have stable (x : S) : ∃ y : S, ∀ᶠ n in atTop, x ∈ (p n).dom ∧ (p n).f x = y := by
    obtain ⟨n, hn⟩ := he (some x)
    refine ⟨(p (n+1)).f x, eventually_atTop.2 ⟨n+1, ?_⟩⟩
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨(hstep n (p n)).2 x hn, rfl⟩
    | succ m _ ih =>
      obtain ⟨hx, hfx⟩ := (hstep m (p m)).1 x ih.1
      exact ⟨hx, hfx.trans ih.2⟩
  choose f hf using stable
  refine ⟨f, fun D => ?_⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finset D).2 fun x _ => hf x).exists
  exact ⟨p n, fun x hx => (hn x hx).1, fun x hx => (hn x hx).2.symm⟩

private lemma marginal_anti {V : Type} {d : Finset V → ℝ} (hd : IsDim d)
    (B : Finset V) : Antitone (fun Z : Finset V => d (Z ∪ B) - d Z) := by
  intro U Z h
  have hsub := hd.submod Z (U ∪ B)
  rw [← union_assoc, union_eq_left.mpr h] at hsub
  have hi : U ⊆ Z ∩ (U ∪ B) := subset_inter h subset_union_left
  rw [sub_le_sub_iff, add_comm (d (U ∪ B))]
  exact (add_le_add le_rfl (hd.mono hi)).trans hsub

/-- Richness on a countable set yields a rank-preserving self-embedding fixing
`A`, with image independent of `B` over `A`. -/
theorem rich_replicate (T : Tower) (S : Set T.Point) [Countable S] (hs : T.Rich S)
    (A B : Finset S) : ∃ f, CopyOver (T.subgraph S) (T.subrank S) A B f := by
  obtain ⟨f, hf⟩ := union_copies hs A B
  have rel {n : ℕ} (a : Fin n → S) : T.Related S a (f ∘ a) := by
    obtain ⟨p, hp, he⟩ := hf (pts a)
    have h : f ∘ a = p.f ∘ a := funext fun i => he (mem_pts.mpr ⟨i, rfl⟩)
    rw [h]
    exact p.rel a hp
  have hdim (D : Finset S) : T.subrank S (D.image f) = T.subrank S D := by
    simpa only [pts_image_listing, pts_listing] using (T.related_dim S (rel (listing D))).symm
  have hfix (x : S) (hx : x ∈ A) : f x = x := by
    obtain ⟨p, _, he⟩ := hf A
    exact (he hx).trans (p.fix x hx)
  refine ⟨f, ⟨?_, ?_, hdim⟩, hfix, ?_⟩
  · intro x y h
    exact (T.related_eq S (rel ![x,y]) 0 1).mpr h
  · intro x y h
    exact (T.related_adj S (rel ![x,y]) 0 1).mp h
  · intro U
    have hA : A.image f = A := by
      calc
        _ = A.image id := image_congr fun x hx => hfix x hx
        _ = A := image_id
    obtain ⟨p, hp, he⟩ := hf (U ∪ A)
    have hleft : A ⊆ (U ∪ A).image f := by
      rw [image_union, hA]
      exact subset_union_right
    have hright : (U ∪ A).image f ⊆ p.dom.image p.f := by
      rw [image_congr he]
      exact image_mono _ hp
    -- The marginal rank of `B` is squeezed between its values over `A`
    -- and over the whole partial image. The bound on `p` forces equality.
    have anti := marginal_anti (T.subrank_isDim S) B
    have h := le_antisymm (anti hleft) (p.bound.trans (anti hright))
    dsimp only at h
    rw [hdim, image_union, hA, Finset.union_assoc] at h
    exact sub_eq_sub_iff_sub_eq_sub.mp h

end EP713.Tower
