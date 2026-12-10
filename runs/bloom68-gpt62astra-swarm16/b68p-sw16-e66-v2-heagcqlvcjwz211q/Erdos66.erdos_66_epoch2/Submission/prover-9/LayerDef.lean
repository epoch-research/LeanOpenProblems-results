import Submission.PrimeMask

/-! # A parabola digit layer and bounds for its rare duplicated entries -/

namespace Erdos66.PrimeCell

open Finset

variable {p : ℕ} [Fact p.Prime] {C : Type*} {I : Type*}

/-- The two-digit graph indexed by a deterministic tag, marked using a fixed
color map over its field. -/
structure Layer (p : ℕ) (C : Type*) (t : ℕ) where
  D : Fin t → Data p Unit
  H : ZMod p → C
  nonzero : ∀ i, (D i).a ≠ 0
  sum_ne : ∀ i j, (D i).a + (D j).a ≠ 0

namespace Layer

variable {t : ℕ}

abbrev Palette (C : Type*) := C × Fin 2 × Fin 2

/-- Unmarked graph at the selected tag. -/
def untrim (L : Layer p C t) (i : Fin t) : Finset ℕ := graph (L.D i)

/-- The color stored at an integer in its tag's graph. -/
def mark (L : Layer p C t) (i : Fin t) (x : ℕ) : Palette C := maskAt L.H (L.D i) x

/-- The locally selected colored digit set. -/
noncomputable def allowed (L : Layer p C t) (i : Fin t) (b : Palette C) : Finset ℕ :=
  cell L.H (setMask (L.D i) b)

theorem allowed_eq [DecidableEq C] (L : Layer p C t) (i : Fin t) (b : Palette C) :
    L.allowed i b = (L.untrim i).filter (fun x ↦ L.mark i x=b) := cell_mask_eq ..

theorem mem_untrim_lt (L : Layer p C t) {i : Fin t} {x : ℕ} (hx : x ∈ L.untrim i) : x<p^2 := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact code_lt ..

theorem card_untrim (L : Layer p C t) (i : Fin t) : (L.untrim i).card = p := by
  have inj : Function.Injective (code (L.D i)) := fun x y h ↦ by
    simpa only [recover_code] using congrArg (recover (L.D i)) h
  unfold untrim graph
  rw [card_image_of_injective _ inj,card_univ,ZMod.card]

/-- Any fixed high base-`p` digit leaves at most two abscissas. -/
theorem card_high_fiber (L : Layer p C t) (i : Fin t) (z : ℕ) :
    ((L.untrim i).filter (fun x ↦ x/p=z)).card ≤ 2 := by
  classical
  let S := (L.untrim i).filter (fun x ↦ x/p=z)
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha⟩ := hS
    let d := L.D i
    have sw (x : ℕ) (hx : x ∈ S) : (recover d x)^2 = (z-d.dy)*d.a := by
      obtain ⟨hg,hx⟩ := mem_filter.mp hx
      have he := (congrArg (·/p) (code_recover hg)).trans hx
      change code d (recover d x)/p = z at he
      rw [code_high] at he
      have hcast := congrArg (Nat.cast : ℕ→ZMod p) he
      simp only [ZMod.natCast_zmod_val] at hcast
      have h' : (recover d x)^2/d.a = ↑z-d.dy := by rw [←hcast]; ring
      exact (div_eq_iff (L.nonzero i)).mp h'
    have sub : S ⊆ {code d (recover d a), code d (-(recover d a))} := by
      intro x hx
      have h := sq_eq_sq_iff_eq_or_eq_neg.mp ((sw x hx).trans (sw a ha).symm)
      rw [mem_insert, mem_singleton]
      rcases h with h|h
      · left; exact (code_recover (mem_filter.mp hx).1).symm.trans (congrArg (code d) h)
      · right; exact (code_recover (mem_filter.mp hx).1).symm.trans (congrArg (code d) h)
    exact (card_le_card sub).trans Finset.card_le_two
  · change S.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp hS]

end Layer

abbrev AllMasks (C : Type*) := Layer.Palette C × Layer.Palette C

/-- Before normalizing the independent two masks, the weight of entries with
more than one retained representation. -/
noncomputable def heavy (H : ZMod p → C) [Fintype C] (D E : Data p Unit) (n : ℕ) (c e : Fin 2) : ℕ :=
    ∑ k : AllMasks C,
      let w := (pairs H (setMask D k.1) (setMask E k.2) n c e).card
      if 1 < w then w else 0

theorem heavy_le_all [Fintype C] (H : ZMod p → C) (D E : Data p Unit) (n : ℕ) (c e : Fin 2) :
    heavy H D E n c e ≤ (allPairs D E n c e).card := by
  classical
  rw [←sum_pair_masks H]
  apply sum_le_sum
  intro k _
  dsimp only
  split_ifs <;> omega

theorem allPairs_le (D E : Data p Unit) (hp : p%2=1) (ha : D.a ≠ 0) (hb : E.a ≠ 0)
    (hs : D.a+E.a ≠ 0) (n : ℕ) (c e : Fin 2) :
    (allPairs D E n c e).card ≤ 32 := by
  rw [←sum_pair_masks (fun _ ↦ ())]
  refine (sum_le_sum (fun k _ ↦ card_le_two hp ha hb hs (D:=setMask D k.1) (E:=setMask E k.2)
                            n c e (H:=fun _ ↦ ()))).trans ?_
  norm_num

/-- At one actual low digit, only two internal carries need to be tested for
potentially duplicated counts, even as the masks vary. -/
theorem heavy_pos_collision [Fintype C] {H : ZMod p → C} {D E : Data p Unit}
    (hp : p%2=1) (ha : D.a ≠ 0) (n : ℕ) (c e : Fin 2) (h : 0 < heavy H D E n c e) :
    ∃ q : Fin 2, RootTag.Collision H D.a E.a
        ((n%p : ℕ) - (c.val : ZMod p) - (D.dx+E.dx))
        ((n/p : ℕ) - (q.val : ZMod p) - (D.dy+E.dy)) := by
  unfold heavy at h
  obtain ⟨k,_,hk⟩ := sum_pos_iff.mp h
  let D' := setMask D k.1
  let E' := setMask E k.2
  have hmany : 1 < (pairs H D' E' n c e).card := by
    change 0 < (if 1 < (pairs H D' E' n c e).card then (pairs H D' E' n c e).card else 0) at hk
    split_ifs at hk with h
    · exact h
    · omega
  have hh := pairs_collision (D:=D') (E:=E') (H:=H) hp ha n c e hmany
  let q := carry D'.px E'.px c.val (n%p)
  refine ⟨⟨q,Nat.mod_lt _ (by decide)⟩,?_⟩
  change RootTag.Collision H D.a E.a (U D' E' n c) (V D' E' n c) at hh
  change RootTag.Collision H D.a E.a (↑(n%p)-(c.val:ZMod p)-(D.dx+E.dx))
              (↑(n/p)-(q:ZMod p)-(D.dy+E.dy))
  rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub]
  exact hh

/-- Uniform bound on full heavy mass for a fixed ordinary label sum and fixed
sums of the two shift parameters. This already sums over both palette values,
so its normalization is the same as the total unmasked graph mass. -/
theorem heavy_sum_le [Fintype C] (H : ZMod p → C) (P : Finset I) (D E : I → Data p Unit)
    (s dx dy : ZMod p) (hp : p%2=1) (hs : s≠0) (n : ℕ) (c e : Fin 2)
    (hD : ∀ i ∈ P, (D i).a ≠ 0 ∧ (E i).a ≠ 0 ∧ (D i).a+(E i).a=s)
    (hxy : ∀ i ∈ P, (D i).dx+(E i).dx=dx ∧ (D i).dy+(E i).dy=dy)
    (B : ℕ) (hrare : letI := Classical.propDecidable; ∀ q : Fin 2,
        (P.filter (fun i ↦ RootTag.Collision H (D i).a (E i).a
          ((n%p:ℕ)-(c.val:ZMod p)-dx) ((n/p:ℕ)-(q.val:ZMod p)-dy))).card ≤ B) :
    ∑ i ∈ P, heavy H (D i) (E i) n c e ≤ 64*B := by
  classical
  let bad (q : Fin 2) := P.filter (fun i ↦ RootTag.Collision H (D i).a (E i).a
          ((n%p:ℕ)-(c.val:ZMod p)-dx) ((n/p:ℕ)-(q.val:ZMod p)-dy))
  have hP : ∀ i ∈ P, heavy H (D i) (E i) n c e ≤ if i ∈ bad 0 ∪ bad 1 then 32 else 0 := by
    intro i hi
    obtain ⟨ha,hb,hab⟩ := hD i hi
    split_ifs with hb'
    · exact (heavy_le_all ..).trans (allPairs_le _ _ hp ha hb (hab ▸ hs) n c e)
    · by_contra he
      have hh : 0 < heavy H (D i) (E i) n c e := by omega
      have hw := heavy_pos_collision hp ha n c e hh
      obtain ⟨q,hq⟩ := hw
      obtain ⟨hx,hy⟩ := hxy i hi
      rw [hx,hy] at hq
      have hiq : i ∈ bad q := mem_filter.mpr ⟨hi,hq⟩
      apply hb'
      fin_cases q
      · exact mem_union_left _ hiq
      · exact mem_union_right _ hiq
  have hle : bad 0 ∪ bad 1 ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
  refine (sum_le_sum hP).trans ?_
  rw [←sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hle, sum_const, nsmul_eq_mul]
  nlinarith [card_union_le (bad 0) (bad 1),hrare 0,hrare 1]

/-- Uniformly few color-duplications once the hash separates the prescribed
ratio-offset list. This is purely a finite-field assertion; the list can
come from lifting integral radicals through any convenient number field. -/
theorem bad_le_of_lines (H : ZMod p → C) (P : Finset I) (D E : I → Data p Unit)
    (s r : ZMod p) (hs : s≠0) (hr : ¬ IsSquare r)
    (hD : ∀ i ∈ P, (D i).a ≠ 0 ∧ (E i).a ≠ 0 ∧ (D i).a+(E i).a=s)
    (hinj : Set.InjOn (fun i ↦ (D i).a) P) (S : ZMod p → Finset (ZMod p))
    (hS : ∀ ν ∈ ({1,r}:Finset _), ∀ i ∈ P, ∀ t : ZMod p, (D i).a*t^2=ν*(E i).a → t ∈ S ν ∨ -t ∈ S ν)
    (B : ℕ) (hsep : letI := Classical.propDecidable; ∀ ν ∈ ({1,r}:Finset _), ∀ c e : ZMod p, e≠0 →
      ((S ν).filter (fun t ↦ H (c+e*t)=H (c-e*t))).card ≤ B) (u v : ZMod p) :
    letI := Classical.propDecidable
    (P.filter (fun i ↦ RootTag.Collision H (D i).a (E i).a u v)).card ≤ B := by
  classical
  by_cases hd : s*v-u^2 = 0
  · have empty : P.filter (fun i ↦ RootTag.Collision H (D i).a (E i).a u v) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi
      obtain ⟨ha,hb,hab⟩ := hD i hi
      exact RootTag.not_collision_zero ha hb hs hab hd
    rw [empty,card_empty]; omega
  · obtain ⟨ν,hν,g,hg,heq⟩ := RootTag.choose_square_class hr hd
    have hν₀ : ν ≠ 0 := by rintro rfl; exact hd (heq.trans (zero_mul _))
    exact (RootTag.card_bad_le P (fun i ↦ (D i).a) (fun i ↦ (E i).a) H
        s u v ν g hs hν₀ hg heq hD hinj (S ν) (hS ν hν)).trans
      (hsep ν (by simpa only [mem_insert,mem_singleton] using hν) _ _ (div_ne_zero hg hs))

end Erdos66.PrimeCell
