import FormalConjecturesUtil

/-! # Full-row diagonal avoidance with arbitrary earlier-stage budgets -/

namespace Erdos595Aux.Slalom
open Cardinal Set
universe u
private theorem small_union {J V : Type u} {s : Cardinal.{u}} (hs : ℵ₀ ≤ s) (hJ : #J ≤ s)
    (U : J → Set V) (hU : ∀ j, #(U j) ≤ s) : #(⋃ j, U j) ≤ s :=
  (mk_iUnion_le U).trans ((mul_le_mul' hJ (ciSup_le' hU)).trans (mul_eq_self hs).le)
private theorem exists_outside {V : Type u} (S : Set V) {s : Cardinal.{u}} (hS : #S ≤ s)
    (hs : s < #V) : ∃ v, v ∉ S := by
  by_contra! h
  have htop : S = Set.univ := eq_univ_of_forall h
  exact hs.not_ge (by simpa only [htop, mk_univ] using hS)
private theorem positive {J C : Type u} {V : J → Type u} (s : J → Cardinal.{u})
    (hs : ∀ j, ℵ₀ ≤ s j) (hV : ∀ j, s j < #(V j)) (hC : ∀ j, #C ≤ s j)
    (f : ((j : J) → V j) → C) :
    ∃ c : C, ∀ U : (j : J) → Set (V j), (∀ j, #(U j) ≤ s j) →
      ∃ x : (j : J) → V j, f x = c ∧ ∀ j, x j ∉ U j := by
  classical
  by_contra hn
  have bad (c : C) : ∃ U : (j : J) → Set (V j), (∀ j, #(U j) ≤ s j) ∧
      ¬ ∃ x : (j : J) → V j, f x = c ∧ ∀ j, x j ∉ U j := by
    obtain ⟨U, h⟩ := not_forall.mp (not_exists.mp hn c)
    exact ⟨U, Classical.not_imp.mp h⟩
  choose U hU hbad using bad
  have fresh (j : J) : ∃ v : V j, v ∉ ⋃ c, U c j :=
    exists_outside _ (small_union (hs j) (hC j) _ (fun c => hU c j)) (hV j)
  choose x hx using fresh
  exact hbad (f x) ⟨x, rfl, fun j h => hx j (mem_iUnion.mpr ⟨f x, h⟩)⟩

theorem exists_rows {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (U : (i : I) → ({j : I // j < i} → Type u) → Type u) :
    ∃ (K : I → Type u) (_ : ∀ i, Inhabited (K i)),
      ∀ F : (i : I) → ((j : I) → K j) → I → Set (K i),
        (∀ i r p, #(F i r p) ≤ #(U i (fun j => K j.val))) →
        ∃ X : I → (j : I) → K j, ∀ i p, i ≠ p → X p i ∉ F i (X i) p := by
  classical
  let B (c : Cardinal.{u}) : Type u := Set c.out
  let step (i : I) (f : (j : I) → j < i → Cardinal.{u}) : Cardinal.{u} :=
    max (max ℵ₀ #I) (max (#(U i (fun j => B (f j.val j.property)))) (max
      (#((j : {k : I // k < i}) → B (f j.val j.property)))
      (Cardinal.sum (fun j : {k : I // k < i} => #(Set (B (f j.val j.property)))))))
  let s : I → Cardinal.{u} := wellFounded_lt.fix step
  let K (i : I) : Type u := B (s i)
  let past (i : I) := (j : {k : I // k < i}) → K j.val
  let future (i : I) := (j : {k : I // i < k}) → K j.val
  have cap (i : I) : (ℵ₀ ≤ s i ∧ #I ≤ s i) ∧
      (#(U i (fun j => K j.val)) ≤ s i ∧ (#(past i) ≤ s i ∧
        Cardinal.sum (fun j : {k : I // k < i} => #(Set (K j.val))) ≤ s i)) := by
    have hh : step i (fun j _ => s j) ≤ s i := (wellFounded_lt.fix_eq step i).symm.le
    simpa only [step, max_le_iff, K, past] using hh
  have ltK (i : I) : s i < #(K i) := by
    simpa only [K, B, mk_set, mk_out] using cantor (s i)
  have capset {i j : I} (h : i < j) : #(Set (K i)) ≤ s j :=
    (le_sum (fun k : {r : I // r < j} => #(Set (K k.val))) ⟨i,h⟩).trans (cap j).2.2.2
  refine ⟨K,fun i => inferInstanceAs (Inhabited (Set (s i).out)),?_⟩
  intro F hF
  let merge (i : I) (p : past i) (y : future i) (j : I) : K j :=
    if h : j < i then p ⟨j,h⟩ else if h : i < j then y ⟨j,h⟩ else ∅
  let bad (i : I) (y : future i) : Set (K i) := ⋃ p : past i, ⋃ t : I, F i (merge i p y) t
  have small (i : I) (y : future i) : #(bad i y) ≤ s i := by
    apply small_union (cap i).1.1 (cap i).2.2.1
    intro p
    apply small_union (cap i).1.1 (cap i).1.2
    exact fun t => (hF i _ t).trans (cap i).2.1
  have pos (i : I) := positive (s := fun j : {k : I // i < k} => s j.val)
    (fun j => (cap _).1.1) (fun j => ltK _) (fun j => capset j.property) (bad i)
  choose A hA using pos
  have sizeA (i : I) : #(A i) ≤ s i := by
    obtain ⟨y,hy,_⟩ := hA i (fun _ => ∅) (by simp)
    rw [←hy]; exact small i y
  choose y he hy using fun i => hA i (fun j => A j.val) (fun j => sizeA j.val)
  choose safe hs using fun i => exists_outside (A i) (sizeA i) (ltK i)
  let X (p : I) : (j : I) → K j := merge p (fun j => safe j.val) (y p)
  refine ⟨X,?_⟩
  intro i p hne hi
  have mem : X p i ∈ A i := by
    rw [←he]
    exact mem_iUnion.mpr ⟨fun j => safe j.val, mem_iUnion.mpr ⟨p, hi⟩⟩
  rcases lt_or_gt_of_ne hne with hl|hr
  · exact hs i (by simpa only [X,merge,dif_pos hl] using mem)
  · apply hy p ⟨i,hr⟩
    simpa only [X,merge,dif_neg hr.not_gt,dif_pos hr] using mem

abbrev Pre {I : Type u} [LT I] (Z : I → Type u) (i : I) := (k : {k : I // k < i}) → Z k.1
abbrev Past {I : Type u} [LT I] (Z : I → Type u) (i : I) := I → Pre Z i
abbrev Args {I : Type u} [LT I] (Z : I → Type u) (i : I) := I × Past Z i × (I → Past Z i) × (I → ℕ)

theorem exists_avoid (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    ∃ (Z : I → Type u), (∀ i, Nonempty (Z i)) ∧
      ∀ F : (i : I) → ((k : I) → Z k) → I → Args Z i → Z i,
      ∃ X : I → (i : I) → Z i, ∀ i p, p ≠ i → ∀ arg, X p i ≠ F i (X i) p arg := by
  classical
  let U (i : I) (r : {k : I // k < i} → Type u) : Type u :=
    I × (I → (k : {k : I // k < i}) → r k) × (I → I → (k : {k : I // k < i}) → r k) × (I → ℕ)
  obtain ⟨Z,hn,hZ⟩ := exists_rows U
  refine ⟨Z,fun i => ⟨(hn i).default⟩,?_⟩
  intro F
  obtain ⟨X,hX⟩ := hZ (fun i r p => range (F i r p)) (fun i r p => mk_range_le)
  exact ⟨X,fun i p h arg eq => hX i p h.symm ⟨arg,eq.symm⟩⟩

end Erdos595Aux.Slalom
