import Submission.PathDefs

namespace E571.Cleaning
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {W : Type} {l : ℕ}

/-- The interval of edges starting at `a` and of length `r`. -/
def seg (p : Vec W l) (a r : ℕ) (h : a+r ≤ l) : Vec W r :=
  fun i => p ⟨a+i.val, by have := i.isLt; omega⟩

@[simp] theorem seg_zero (p : Vec W l) (a r : ℕ) (h : a+r ≤ l) :
    seg p a r h 0 = p ⟨a, by omega⟩ := rfl
@[simp] theorem seg_last (p : Vec W l) (a r : ℕ) (h : a+r ≤ l) :
    seg p a r h (Fin.last r) = p ⟨a+r, by omega⟩ := rfl
@[simp] theorem seg_full (p : Vec W l) : seg p 0 l (by omega) = p := by
  funext i; simp [seg]

theorem seg_seg (p : Vec W l) {a r b s : ℕ} (h : a+r ≤ l) (h' : b+s ≤ r) :
    seg (seg p a r h) b s h' = seg p (a+b) s (by omega) := by
  funext i; simp [seg, Nat.add_assoc]

theorem eq_at_of_seg_eq {p q : Vec W l} {a r : ℕ} {h : a+r ≤ l}
    (he : seg p a r h = seg q a r h) (i : Fin (l+1)) (ha : a ≤ i.val) (hb : i.val ≤ a+r) :
    p i = q i := by
  have e := congrFun he ⟨i.val-a, by omega⟩
  simpa [seg, Nat.add_sub_of_le ha] using e

theorem path_seg {G : SimpleGraph W} {p : Vec W l} (hp : IsPath G p) (a r : ℕ) (h : a+r ≤ l) :
    IsPath G (seg p a r h) := by
  constructor
  · intro i j e
    have e' := congrArg Fin.val (hp.1 e)
    apply Fin.ext; change a+i.val = a+j.val at e'; omega
  · intro i
    exact hp.2 ⟨a+i.val, by have := i.isLt; omega⟩

/-- A uniform cover estimate, without choosing a canonical witness of membership. -/
theorem card_cover {α ι : Type*} [Fintype ι] (s : Finset α) (cover : ι → Finset α) (C : ℕ)
    (hs : ∀ p ∈ s, ∃ i, p ∈ cover i) (hc : ∀ i, (cover i).card ≤ C) :
    s.card ≤ Fintype.card ι * C := by
  classical
  calc
    s.card ≤ (univ.biUnion cover).card := card_le_card fun p hp => by
      obtain ⟨i,hi⟩ := hs p hp
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    _ ≤ _ := by simpa using card_biUnion_le_card_mul univ cover C (fun i _ => hc i)

def ends (s : Finset (Vec W l)) (x y : W) : Finset (Vec W l) :=
  s.filter fun p => p 0 = x ∧ p (Fin.last l) = y

@[simp] theorem mem_ends {s : Finset (Vec W l)} {x y : W} {p : Vec W l} :
    p ∈ ends s x y ↔ p ∈ s ∧ p 0 = x ∧ p (Fin.last l) = y := mem_filter

/-- Prefix and suffix, with their shared pinned vertex, determine a path. -/
theorem card_split {s : Finset (Vec W l)} (a : ℕ) (ha : a ≤ l)
    (left : Finset (Vec W a)) (right : Finset (Vec W (l-a)))
    (h₁ : ∀ p ∈ s, seg p 0 a (by omega) ∈ left)
    (h₂ : ∀ p ∈ s, seg p a (l-a) (by omega) ∈ right) :
    s.card ≤ left.card * right.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => (seg p 0 a (by omega),seg p a (l-a) (by omega)))
    (fun p hp => mem_product.mpr ⟨h₁ p hp,h₂ p hp⟩) ?_
  intro p _ q _ e; funext i
  by_cases hi : i.val ≤ a
  · exact eq_at_of_seg_eq (a := 0) (r := a) (h := by omega) (congrArg Prod.fst e) i (by omega) (by omega)
  · exact eq_at_of_seg_eq (a := a) (r := l-a) (h := by omega) (congrArg Prod.snd e) i (by omega) (by have := i.is_le; omega)

variable [Fintype W] (G : SimpleGraph W)

def paths (l : ℕ) : Finset (Vec W l) := univ.filter (IsPath G)
@[simp] theorem mem_paths {p : Vec W l} : p ∈ paths G l ↔ IsPath G p := by simp [paths]

variable [DecidableRel G.Adj]

/-- Label the neighbors of each vertex by distinct elements of `Fin D`. Values on
non-neighbors are immaterial and allow the coding maps to be total. -/
def label {D : ℕ} (hd : 0 < D) (hD : ∀ w, G.degree w ≤ D) (x y : W) : Fin D :=
  if h : y ∈ G.neighborFinset x then
    Fin.castLE (by rw [Fintype.card_coe]; exact hD x) (Fintype.equivFin (G.neighborFinset x) ⟨y,h⟩)
  else ⟨0,hd⟩

theorem label_inj {D : ℕ} {hd : 0 < D} {hD : ∀ w, G.degree w ≤ D} {x y z : W}
    (hy : G.Adj x y) (hz : G.Adj x z) (e : label G hd hD x y = label G hd hD x z) : y=z := by
  have hy' : y ∈ G.neighborFinset x := by simpa using hy
  have hz' : z ∈ G.neighborFinset x := by simpa using hz
  simp only [label,dif_pos hy',dif_pos hz'] at e
  have ev := congrArg (Fin.val (n := D)) e
  have ee : (Fintype.equivFin (G.neighborFinset x)) ⟨y,hy'⟩ =
      (Fintype.equivFin (G.neighborFinset x)) ⟨z,hz'⟩ := Fin.ext ev
  exact congrArg Subtype.val ((Fintype.equivFin (G.neighborFinset x)).injective ee)

theorem card_at_start {D : ℕ} (hd : 0 < D) (hD : ∀ w, G.degree w ≤ D)
    (s : Finset (Vec W l)) (x : W) (hs : ∀ p ∈ s, IsPath G p ∧ p 0 = x) : s.card ≤ D^l := by
  let code (p : Vec W l) (i : Fin l) := label G hd hD (p i.castSucc) (p i.succ)
  calc
    s.card ≤ (univ : Finset (Fin l → Fin D)).card := by
      refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
      intro p hp q hq e; funext i
      induction i using Fin.induction with
      | zero => exact (hs p hp).2.trans (hs q hq).2.symm
      | succ i ih =>
        have he := congrFun e i
        change label G hd hD (p i.castSucc) (p i.succ) = _ at he
        rw [ih] at he
        exact label_inj G (ih ▸ (hs p hp).1.2 i) ((hs q hq).1.2 i) he
    _ = _ := by simp

theorem card_at_end {D : ℕ} (hd : 0 < D) (hD : ∀ w, G.degree w ≤ D)
    (s : Finset (Vec W l)) (x : W) (hs : ∀ p ∈ s, IsPath G p ∧ p (Fin.last l) = x) : s.card ≤ D^l := by
  let code (p : Vec W l) (i : Fin l) := label G hd hD (p i.succ) (p i.castSucc)
  calc
    s.card ≤ (univ : Finset (Fin l → Fin D)).card := by
      refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
      intro p hp q hq e; funext i
      induction i using Fin.reverseInduction with
      | last => exact (hs p hp).2.trans (hs q hq).2.symm
      | cast i ih =>
        have he := congrFun e i
        change label G hd hD (p i.succ) (p i.castSucc) = _ at he
        rw [ih] at he
        exact label_inj G (ih ▸ ((hs p hp).1.2 i).symm) ((hs q hq).1.2 i).symm he
    _ = _ := by simp

/-- With a whole interval pinned, encode the prefix backwards and suffix forwards. -/
theorem card_extensions {D : ℕ} (hd : 0 < D) (hD : ∀ w, G.degree w ≤ D)
    (s : Finset (Vec W l)) (hs : ∀ p ∈ s, IsPath G p) (a r : ℕ) (h : a+r ≤ l) (q : Vec W r)
    (hq : ∀ p ∈ s, seg p a r h = q) : s.card ≤ D^(l-r) := by
  let L := (paths G a).filter fun p => p (Fin.last a) = q 0
  let R := (paths G (l-(a+r))).filter fun p => p 0 = q (Fin.last r)
  have hL : L.card ≤ D^a := card_at_end G hd hD L (q 0) fun p hp => by simpa [L] using hp
  have hR : R.card ≤ D^(l-(a+r)) := card_at_start G hd hD R (q (Fin.last r)) fun p hp => by simpa [R] using hp
  have bound : s.card ≤ (L ×ˢ R).card := by
    refine card_le_card_of_injOn (fun p => (seg p 0 a (by omega),seg p (a+r) (l-(a+r)) (by omega))) ?_ ?_
    · intro p hp
      have h₁ := congrFun (hq p hp) 0
      have h₂ := congrFun (hq p hp) (Fin.last r)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨(mem_paths G).mpr (path_seg (hs p hp) 0 a (by omega)),?_⟩,
        mem_filter.mpr ⟨(mem_paths G).mpr (path_seg (hs p hp) (a+r) (l-(a+r)) (by omega)),?_⟩⟩
      · simpa using h₁
      · simpa using h₂
    · intro p hp p' hp' e; funext i
      by_cases hi : i.val ≤ a
      · exact eq_at_of_seg_eq (a := 0) (r := a) (h := by omega) (congrArg Prod.fst e) i (by omega) (by omega)
      by_cases hi' : i.val ≤ a+r
      · exact eq_at_of_seg_eq (h := h) ((hq p hp).trans (hq p' hp').symm) i (by omega) hi'
      exact eq_at_of_seg_eq (a := a+r) (r := l-(a+r)) (h := by omega) (congrArg Prod.snd e) i (by omega) (by have := i.is_le; omega)
  rw [card_product] at bound
  exact (bound.trans (Nat.mul_le_mul hL hR)).trans_eq (by rw [← pow_add]; congr 1; omega)

omit [Fintype W] [DecidableRel G.Adj] in
/-- Every unused neighbor of the head gives a simple one-edge extension. -/
theorem path_cons {p : Vec W l} {x : W} (hp : IsPath G p) (hx : x ∉ Set.range p)
    (hxp : G.Adj x (p 0)) : IsPath G (Fin.cons x p : Vec W (l+1)) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨hx,hp.1⟩,?_⟩
  intro i; induction i using Fin.cases with
  | zero => simpa using hxp
  | succ i => simpa [← Fin.succ_castSucc] using hp.2 i

theorem paths_growth {d : ℕ} (hg : ∀ w, d ≤ G.degree w) (l : ℕ) :
    (d-(l+1)) * (paths G l).card ≤ (paths G (l+1)).card := by
  let tail (p : Vec W (l+1)) : Vec W l := fun i => p i.succ
  apply mul_card_image_le_card_of_maps_to (f := tail) (fun p hp => ?_)
  · intro q hq
    let used := univ.image q
    let fresh := G.neighborFinset (q 0) \ used
    have hu : used.card ≤ l+1 := by simpa [used] using card_image_le (s := univ) (f := q)
    have hf : d-(l+1) ≤ fresh.card := by
      have h := le_card_sdiff used (G.neighborFinset (q 0))
      rw [G.card_neighborFinset_eq_degree] at h
      have := hg (q 0); dsimp [fresh]; omega
    refine hf.trans (card_le_card_of_injOn (fun x => (Fin.cons x q : Vec W (l+1))) ?_ ?_)
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      have hn : x ∉ Set.range q := by
        rintro ⟨i,rfl⟩; exact h₂ (mem_image_of_mem q (mem_univ _))
      refine mem_filter.mpr ⟨(mem_paths G).mpr (path_cons G ((mem_paths G).mp hq) hn
        ((G.mem_neighborFinset ..).mp h₁).symm),?_⟩
      funext i; exact Fin.cons_succ ..
    · exact (Fin.cons_left_injective (α := fun _ => W) q).injOn
  · apply (mem_paths G).mpr
    have hp' := path_seg ((mem_paths G).mp hp) 1 l (by omega)
    have e : tail p = seg p 1 l (by omega) := by
      funext i; apply congrArg p; apply Fin.ext; change i.val+1 = 1+i.val; omega
    exact e.symm ▸ hp'

theorem paths_lower {d : ℕ} (hg : ∀ w, d ≤ G.degree w) (L : ℕ) :
    Fintype.card W * (d-L)^L ≤ (paths G L).card := by
  suffices h : ∀ j ≤ L, Fintype.card W * (d-L)^j ≤ (paths G j).card by exact h L le_rfl
  intro j; induction j with
  | zero =>
    intro _; simp only [pow_zero,mul_one]
    rw [← card_univ]
    refine card_le_card_of_injOn (fun x _ => x) (fun x _ => (mem_paths G).mpr ?_) ?_
    · exact ⟨fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), Fin.elim0⟩
    · intro x _ y _ h; exact congrFun h 0
  | succ j ih =>
    intro hj
    calc
      Fintype.card W * (d - L) ^ (j+1) = (d-L) * (Fintype.card W * (d-L)^j) := by rw [pow_succ]; ac_rfl
      _ ≤ (d-(j+1)) * (paths G j).card := Nat.mul_le_mul (by omega) (ih (by omega))
      _ ≤ _ := paths_growth G hg j

end
end E571.Cleaning
