import Submission.PathWords

/-! # Finite counts of ordered simple paths

The upper bounds apply to arbitrary finite subfamilies. `validWith` packages the
family of all valid paths satisfying any additional predicate.
-/

namespace Erdos571.Routing.Word

open Function SimpleGraph Finset

variable {V : Type*} {l : ℕ}

private theorem valid_tail {G : SimpleGraph V} {p : Word V (l + 1)} (hp : Valid G p) :
    Valid G (Fin.tail p : Word V l) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun j ↦ hp.2 j.succ⟩

private theorem valid_reverse {G : SimpleGraph V} {p : Word V l} (hp : Valid G p) :
    Valid G (p ∘ Fin.rev) := by
  refine ⟨hp.1.comp Fin.rev_injective, fun j ↦ ?_⟩
  simpa only [comp_apply, Fin.rev_castSucc, Fin.rev_succ] using (hp.2 j.rev).symm

private theorem valid_cons {G : SimpleGraph V} {q : Word V l} (hv : Valid G q)
    {y : V} (ha : G.Adj y (q 0)) (hy : y ∉ Set.range q) :
    Valid G (Fin.cons y q : Word V (l + 1)) := by
  refine ⟨Fin.cons_injective_of_injective hy hv.1, ?_⟩
  intro j
  cases j using Fin.cases with
  | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using ha
  | succ t =>
    change G.Adj ((Fin.cons y q : Word V (l + 1)) t.castSucc.succ)
      ((Fin.cons y q : Word V (l + 1)) t.succ.succ)
    simpa only [Fin.cons_succ] using hv.2 t

variable [Fintype V] (G : SimpleGraph V)

/-- The finset of all ordered valid paths with `l` edges. -/
noncomputable def validWords (l : ℕ) : Finset (Word V l) := by
  classical exact univ.filter (Valid G)

@[simp] theorem mem_validWords {p : Word V l} : p ∈ validWords G l ↔ Valid G p := by
  classical simp [validWords]

/-- All valid words of the specified length that also satisfy `P`. -/
noncomputable def validWith (l : ℕ) (P : Word V l → Prop) : Finset (Word V l) := by
  classical exact (validWords G l).filter P

@[simp] theorem mem_validWith {P : Word V l → Prop} {p : Word V l} :
    p ∈ validWith G l P ↔ Valid G p ∧ P p := by
  classical simp [validWith]

/-- A zero-step path consists of just its vertex. -/
@[simp] theorem card_validWords_zero : (validWords G 0).card = Fintype.card V := by
  classical
  have hz : validWords G 0 = univ := by
    ext p
    simp only [mem_validWords, mem_univ, iff_true]
    exact ⟨fun a b _ ↦ (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm, fun j ↦ j.elim0⟩
  rw [hz, card_univ]
  simp [Word]

variable [DecidableRel G.Adj]

/-- With the last vertex fixed, each backwards step has at most `D` choices. -/
theorem card_le_of_last {D : ℕ} (hD : ∀ x, G.degree x ≤ D) {l : ℕ}
    (A : Finset (Word V l)) (x : V) (hv : ∀ p ∈ A, Valid G p)
    (hx : ∀ p ∈ A, p (Fin.last l) = x) : A.card ≤ D ^ l := by
  classical
  induction l with
  | zero =>
    rw [pow_zero]
    refine card_le_one.mpr fun p hp r hr ↦ funext fun j ↦ ?_
    have hj : j = Fin.last 0 := Fin.fin_one_eq_zero j
    rw [hj, hx p hp, hx r hr]
  | succ k ih =>
    let f (p : Word V (k + 1)) : Word V k := Fin.tail p
    have ht : (A.image f).card ≤ D ^ k := by
      apply ih (A.image f)
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        exact valid_tail (hv p hp)
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        exact hx p hp
    calc
      A.card ≤ D * (A.image f).card := by
        apply card_le_mul_card_image
        intro q _
        apply le_trans _ (hD (q 0))
        change _ ≤ (G.neighborFinset (q 0)).card
        refine card_le_card_of_injOn (fun p ↦ p 0) ?_ ?_
        · intro p hp
          obtain ⟨hpA, hq⟩ := mem_filter.mp hp
          change p 0 ∈ G.neighborFinset (q 0)
          rw [← hq, G.mem_neighborFinset]
          exact ((hv p hpA).2 0).symm
        · intro p hp r hr he
          change p 0 = r 0 at he
          have htail : f p = f r := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
          calc
            p = Fin.cons (p 0) (f p) := (Fin.cons_self_tail _).symm
            _ = Fin.cons (r 0) (f r) := by rw [he, htail]
            _ = r := Fin.cons_self_tail _
      _ ≤ D * D ^ k := Nat.mul_le_mul_left _ ht
      _ = D ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- With the first vertex fixed, reverse the words and count from the other end. -/
theorem card_le_of_first {D : ℕ} (hD : ∀ x, G.degree x ≤ D) {l : ℕ}
    (A : Finset (Word V l)) (x : V) (hv : ∀ p ∈ A, Valid G p)
    (hx : ∀ p ∈ A, p 0 = x) : A.card ≤ D ^ l := by
  classical
  let f (p : Word V l) : Word V l := p ∘ Fin.rev
  have hf : Injective f := fun p r h ↦ funext fun j ↦ by
    simpa only [f, comp_apply, Fin.rev_rev] using congrFun h j.rev
  rw [← card_image_of_injective A hf]
  apply card_le_of_last G hD _ x
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact valid_reverse (hv p hp)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simpa only [f, comp_apply, Fin.rev_last] using hx p hp

/-- The first vertex is free, and each of the `l` steps has at most `D` choices. -/
theorem card_validWords_le {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (l : ℕ) :
    (validWords G l).card ≤ Fintype.card V * D ^ l := by
  classical
  calc
    _ ≤ D ^ l * (univ : Finset V).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun p ↦ p 0) (fun _ _ ↦ mem_univ _) _
      intro x _
      exact card_le_of_first G hD _ x (fun p hp ↦ (mem_validWords G).mp (mem_filter.mp hp).1)
        (fun p hp ↦ (mem_filter.mp hp).2)
    _ = _ := by rw [card_univ, mul_comm]

/-- The all-paths bound for any finite subfamily. -/
theorem card_le_of_valid {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (A : Finset (Word V l))
    (hv : ∀ p ∈ A, Valid G p) : A.card ≤ Fintype.card V * D ^ l :=
  (card_le_card (show A ⊆ validWords G l from fun p hp ↦ (mem_validWords G).mpr (hv p hp))).trans
    (card_validWords_le G hD l)

omit [Fintype V] in
private theorem eq_on_seg {p r : Word V l} {i m : ℕ} {hi : i + m ≤ l}
    (h : seg p i m hi = seg r i m hi) (j : Fin (l + 1)) (h1 : i ≤ j.val)
    (h2 : j.val ≤ i + m) : p j = r j := by
  let t : Fin (m + 1) := ⟨j.val - i, by omega⟩
  have e : (⟨i + t.val, by dsimp [t]; omega⟩ : Fin (l + 1)) = j :=
    Fin.ext (by dsimp [t]; omega)
  simpa only [seg, e] using congrFun h t

/-- Fixing a consecutive segment fixes its two boundary vertices. A path is
then determined by its prefix and suffix, of total length `l - m`. -/
theorem card_le_of_seg {D : ℕ} (hD : ∀ x, G.degree x ≤ D) {l : ℕ}
    (A : Finset (Word V l)) (i m : ℕ) (hi : i + m ≤ l) (q : Word V m)
    (hv : ∀ p ∈ A, Valid G p) (hs : ∀ p ∈ A, seg p i m hi = q) :
    A.card ≤ D ^ (l - m) := by
  classical
  let k := l - (i + m)
  have hk : i + m + k = l := by dsimp [k]; omega
  let a (p : Word V l) : Word V i := seg p 0 i (by omega)
  let b (p : Word V l) : Word V k := seg p (i + m) k (by omega)
  have ha : (A.image a).card ≤ D ^ i := by
    apply card_le_of_last G hD _ (q 0)
    · intro s h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (hv p hp).seg ..
    · intro s h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      simpa [a, seg] using congrFun (hs p hp) 0
  have hb : (A.image b).card ≤ D ^ k := by
    apply card_le_of_first G hD _ (q (Fin.last m))
    · intro s h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (hv p hp).seg ..
    · intro s h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      simpa [b, seg] using congrFun (hs p hp) (Fin.last m)
  calc
    A.card ≤ ((A.image a) ×ˢ (A.image b)).card := by
      refine card_le_card_of_injOn (fun p ↦ (a p, b p))
        (fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) ?_
      intro p hp r hr he
      funext j
      by_cases hj : j.val ≤ i
      · exact eq_on_seg (hi := show 0 + i ≤ l by omega) (congrArg Prod.fst he : a p = a r)
          j (by omega) (by omega)
      by_cases hm : j.val ≤ i + m
      · exact eq_on_seg (hi := hi) ((hs p hp).trans (hs r hr).symm) j (by omega) hm
      · exact eq_on_seg (hi := hk.le) (congrArg Prod.snd he : b p = b r) j (by omega) (by omega)
    _ = (A.image a).card * (A.image b).card := card_product ..
    _ ≤ D ^ i * D ^ k := Nat.mul_le_mul ha hb
    _ = D ^ (l - m) := by rw [← pow_add, show i + k = l - m by omega]

/-- The corresponding count for the whole family with prescribed first vertex. -/
theorem card_validWith_first_le {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (l : ℕ) (x : V) :
    (validWith G l fun p ↦ p 0 = x).card ≤ D ^ l :=
  card_le_of_first G hD _ x (fun _ hp ↦ ((mem_validWith G).mp hp).1)
    (fun _ hp ↦ ((mem_validWith G).mp hp).2)

/-- The corresponding count for the whole family with prescribed last vertex. -/
theorem card_validWith_last_le {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (l : ℕ) (x : V) :
    (validWith G l fun p ↦ p (Fin.last l) = x).card ≤ D ^ l :=
  card_le_of_last G hD _ x (fun _ hp ↦ ((mem_validWith G).mp hp).1)
    (fun _ hp ↦ ((mem_validWith G).mp hp).2)

/-- The full fixed-segment count; `q` need not itself be valid. -/
theorem card_validWith_seg_le {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (l i m : ℕ)
    (hi : i + m ≤ l) (q : Word V m) :
    (validWith G l fun p ↦ seg p i m hi = q).card ≤ D ^ (l - m) :=
  card_le_of_seg G hD _ i m hi q (fun _ hp ↦ ((mem_validWith G).mp hp).1)
    (fun _ hp ↦ ((mem_validWith G).mp hp).2)

/-- Each valid `k`-step word admits at least `d - (k+1)` fresh first vertices. -/
theorem le_card_validWords_succ {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (k : ℕ) :
    (d - (k + 1)) * (validWords G k).card ≤ (validWords G (k + 1)).card := by
  classical
  apply mul_card_image_le_card_of_maps_to (f := fun p ↦ (Fin.tail p : Word V k))
    (fun p hp ↦ (mem_validWords G).mpr (valid_tail ((mem_validWords G).mp hp))) _
  intro q hq
  let S := univ.image q
  let N := G.neighborFinset (q 0)
  calc
    d - (k + 1) ≤ N.card - S.card := by
      have hN : d ≤ N.card := hd (q 0)
      have hS : S.card ≤ (univ : Finset (Fin (k + 1))).card := card_image_le
      rw [card_univ, Fintype.card_fin] at hS
      omega
    _ ≤ (N \ S).card := le_card_sdiff _ _
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun y ↦ (Fin.cons y q : Word V (k + 1))) ?_ ?_
      · intro y hy
        obtain ⟨ha, hn⟩ := mem_sdiff.mp hy
        have ha' : G.Adj y (q 0) := ((G.mem_neighborFinset _ _).mp ha).symm
        have hn' : y ∉ Set.range q := by
          rintro ⟨j, rfl⟩
          exact hn (mem_image_of_mem _ (mem_univ j))
        exact mem_filter.mpr ⟨(mem_validWords G).mpr (valid_cons ((mem_validWords G).mp hq) ha' hn'),
          Fin.tail_cons ..⟩
      · intro y _ z _ h
        simpa only [Fin.cons_zero] using congrFun h 0

/-- If every vertex has degree at least `d`, greedy extension gives this lower
bound for every `l`, with truncated subtraction and no `l ≤ d` assumption. -/
theorem le_card_validWords {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (l : ℕ) :
    Fintype.card V * (d - l) ^ l ≤ (validWords G l).card := by
  induction l with
  | zero => simp
  | succ k ih =>
    calc
      Fintype.card V * (d - (k + 1)) ^ (k + 1) =
          (d - (k + 1)) * (Fintype.card V * (d - (k + 1)) ^ k) := by rw [pow_succ]; ac_rfl
      _ ≤ (d - (k + 1)) * (Fintype.card V * (d - k) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ ≤ (d - (k + 1)) * (validWords G k).card := Nat.mul_le_mul_left _ ih
      _ ≤ (validWords G (k + 1)).card := le_card_validWords_succ G hd k

/-- Minimum-degree formulation of the greedy lower bound. -/
theorem le_card_validWords_of_le_minDegree {d : ℕ} (hd : d ≤ G.minDegree) (l : ℕ) :
    Fintype.card V * (d - l) ^ l ≤ (validWords G l).card :=
  le_card_validWords G (fun x ↦ hd.trans (G.minDegree_le_degree x)) l

end Erdos571.Routing.Word
