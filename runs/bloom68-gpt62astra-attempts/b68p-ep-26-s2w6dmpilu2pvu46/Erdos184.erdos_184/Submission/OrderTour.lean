import Submission.Words
import Submission.OrderTourPerm

/-! Read the cycles of the ordered successor permutation as cyclic vertex words.
Individual edges index the comparisons in `drops`; grouping them by orbit counts
each bad turn exactly once. -/
namespace EG
namespace OrderTourAux

/-- Rotating an orbit list applies the corresponding power of the permutation to
    every entry. This remains true after projecting to vertices. -/
private theorem rotate_orbit {A B : Type*} [DecidableEq A] [Fintype A]
    (p : Equiv.Perm A) (x : A) (d : ℕ) (v : A → B) :
    ((p.toList x).map v).rotate d = (p.toList x).map (fun e => v ((p ^ d) e)) := by
  have hr : (p.toList x).rotate d = (p.toList x).map (p ^ d) := by
    rw [← p.toList_pow_apply_eq_rotate]
    apply List.ext_getElem
    · rw [p.toList_pow_apply_eq_rotate]; simp
    · intro i hi hj
      simp only [List.getElem_map, Equiv.Perm.getElem_toList]
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, Nat.add_comm i d]
  rw [← List.map_rotate, hr, List.map_map]
  rfl

private theorem zip_on {A B C D : Type*} (op : B → C → D) (f : A → B) (g : A → C) (l : List A) :
    List.zipWith op (l.map f) (l.map g) = l.map (fun e => op (f e) (g e)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

private theorem closed_edges (w : List ℕ) : pel (closeW w) = List.zipWith ed w (w.rotate 1) := by
  cases w with
  | nil => rfl
  | cons x l =>
    have hh := List.zipWith_append (f := ed) (l₁ := x :: l) (l₁' := [x])
      (l₂ := l ++ [x]) (l₂' := []) (by simp)
    simpa [pel, closeW] using hh

variable {E : ES} {S : VS}

private theorem orbit_pel (p : Equiv.Perm ↥E) (v : ↥E → ℕ)
    (hedge : ∀ e, ed (v e) (v (p e)) = e.val) (x : E) :
    pel (closeW ((p.toList x).map v)) = (p.toList x).map Subtype.val := by
  rw [closed_edges, rotate_orbit, zip_on]
  simp only [pow_one, hedge]

private theorem orbit_drops (p : Equiv.Perm ↥E) (v : ↥E → ℕ) (x : E) :
    drops ((p.toList x).map v) = ((p.toList x).filter (fun e => decide (v (p (p e)) < v e))).length := by
  rw [drops, rotate_orbit, List.zip_eq_zipWith, zip_on, List.filter_map, List.length_map]
  simp only [pow_two, Equiv.Perm.mul_apply, Function.comp_def]

/-- A two-vertex closed word would use the same undirected edge twice. -/
private theorem long_word (w : List ℕ) (h₂ : 2 ≤ w.length) (hn : (pel (closeW w)).Nodup) :
    3 ≤ w.length := by
  match w with
  | [] | [_] => simp at h₂
  | [x,y] =>
    change [ed x y, ed y x].Nodup at hn
    simp [ed_comm y x] at hn
  | _ :: _ :: _ :: _ => simp

private theorem read_orbits (h : On E S) (p : Equiv.Perm ↥E) (v : ↥E → ℕ)
    (hedge : ∀ e, ed (v e) (v (p e)) = e.val)
    (hbad : (Finset.univ.filter (fun e => v (p (p e)) < v e)).card ≤ S.card) :
    ∃ F : Finset (List ℕ), Part F we E ∧ (∀ w ∈ F, TrailW w) ∧ ∑ w ∈ F, drops w ≤ S.card := by
  classical
  have moved (e : E) : e ∈ p.support := by
    apply Equiv.Perm.mem_support.mpr
    intro he
    have hloop := hedge e
    rw [he] at hloop
    have hm : ed (v e) (v e) ∈ E := by rw [hloop]; exact e.2
    exact (h.ed hm).1 rfl
  let I := Quotient (Equiv.Perm.SameCycle.setoid p)
  let : Fintype I := Fintype.ofFinite _
  let q : ↥E → I := Quotient.mk _
  let r : I → ↥E := Quotient.out
  have qr (i : I) : q (r i) = i := Quotient.out_eq i
  have mem_orbit (i : I) (e : E) : e ∈ p.toList (r i) ↔ q e = i := by
    rw [Equiv.Perm.mem_toList_iff, and_iff_left (moved _)]
    constructor
    · intro hs
      exact (show q (r i) = q e from Quotient.sound hs).symm.trans (qr i)
    · intro he
      exact Quotient.exact ((qr i).trans he.symm)
  let w (i : I) := (p.toList (r i)).map v
  have pel_w (i : I) : pel (closeW (w i)) = (p.toList (r i)).map Subtype.val := orbit_pel p v hedge _
  have mem_we (i : I) (a : Edge) : a ∈ we (w i) ↔ ∃ e : E, q e = i ∧ e.val = a := by
    simp only [we, pe, pel_w, List.mem_toFinset, List.mem_map, mem_orbit]
  have own (i : I) (e : E) : e.val ∈ we (w i) ↔ q e = i := by
    rw [mem_we]
    constructor
    · rintro ⟨f,hf,eq⟩
      exact (Subtype.ext eq : f = e) ▸ hf
    · intro he; exact ⟨e,he,rfl⟩
  have injw : Function.Injective w := by
    intro i j eq
    have hm := (own i (r i)).mpr (qr i)
    rw [eq] at hm
    exact (qr i).symm.trans ((own j _).mp hm)
  let F := Finset.univ.image w
  refine ⟨F, ⟨?_,?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨f,hf,rfl⟩ := (mem_we i e).mp hei
    exact hab (congrArg w (hf.symm.trans ((own j f).mp hej)))
  · ext a
    constructor
    · intro hm
      obtain ⟨b,hb,ha⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨e,_,rfl⟩ := (mem_we i a).mp ha
      exact e.prop
    · intro ha
      let e : E := ⟨a,ha⟩
      exact Finset.mem_biUnion.mpr ⟨w (q e), Finset.mem_image_of_mem _ (Finset.mem_univ _), (own _ e).mpr rfl⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    have hn : (pel (closeW (w i))).Nodup := by
      rw [pel_w]; exact (p.nodup_toList _).map Subtype.val_injective
    refine ⟨long_word _ ?_ hn,hn⟩
    simpa only [w,List.length_map] using Equiv.Perm.two_le_length_toList_iff_mem_support.mpr (moved (r i))
  · let bad := Finset.univ.filter (fun e => v (p (p e)) < v e)
    have count (i : I) : drops (w i) = (bad.filter (fun e => q e = i)).card := by
      dsimp only [w]
      rw [orbit_drops, ← List.toFinset_card_of_nodup ((p.nodup_toList _).filter _)]
      apply congrArg Finset.card
      ext e
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_orbit,
        bad, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    calc
      ∑ b ∈ F, drops b = ∑ i : I, drops (w i) := Finset.sum_image injw.injOn
      _ = ∑ i : I, (bad.filter (fun e => q e = i)).card := Finset.sum_congr rfl fun i _ => count i
      _ = bad.card := (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
      _ ≤ S.card := hbad

end OrderTourAux

/-- Every even graph on an ordered finite vertex set admits an edge partition into
    closed trails with at most one stride-two descent per vertex in total. -/
theorem orderTours {E : ES} {S : VS} (h : On E S) (hev : ∀ x ∈ S, Even (nb E S x).card) :
    ∃ F : Finset (List ℕ), Part F we E ∧ (∀ w ∈ F, TrailW w) ∧ ∑ w ∈ F, drops w ≤ S.card := by
  obtain ⟨p,v,hedge,hbad⟩ := OrderTourAux.orderedPerm h hev
  exact OrderTourAux.read_orbits h p v hedge hbad

end EG
