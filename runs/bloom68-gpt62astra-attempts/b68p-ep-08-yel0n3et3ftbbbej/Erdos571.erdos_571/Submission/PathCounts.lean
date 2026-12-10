import Submission.Paths

/-!
# Counting oriented simple paths

Deleting either end bounds the multiplicity of extensions of a prescribed subpath.
For admissible paths, splitting at a prescribed internal vertex instead bounds the
multiplicity by the product of two pair bounds.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.Paths
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : ℕ → Finset (List V)}

omit [Fintype V] in
private theorem exists_ofFn_eq {l : List V} {n : ℕ} (h : l.length = n) :
    ∃ f : Fin n → V, List.ofFn f = l := by
  subst n
  exact ⟨l.get, List.ofFn_get _⟩

theorem mem_paths {p : List V} {j : ℕ} : p ∈ paths G j ↔ p.length = j+1 ∧ p.Nodup ∧ p.IsChain G.Adj := by
  simp only [paths, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hp⟩
    exact ⟨List.length_ofFn, hp⟩
  · rintro ⟨hl, hp⟩
    exact ⟨exists_ofFn_eq hl, hp⟩

theorem subpath_mem {p : List V} {j z i : ℕ} (hp : p ∈ paths G j) (hz : z+i ≤ j) :
    (p.drop z).take (i+1) ∈ paths G i := by
  obtain ⟨hl, hn, hc⟩ := mem_paths.mp hp
  refine mem_paths.mpr ⟨?_, hn.sublist ((List.take_sublist ..).trans (List.drop_sublist ..)),
    (hc.drop z).take _⟩
  simp only [List.length_take, List.length_drop, hl]
  omega

/-- Removing the first vertex from a path of positive length gives a shorter path. -/
theorem tail_mem_paths {p : List V} {j : ℕ} (hp : p ∈ paths G (j+1)) : p.tail ∈ paths G j := by
  obtain ⟨hl, hn, hc⟩ := mem_paths.mp hp
  exact mem_paths.mpr ⟨by simp [hl], hn.tail, hc.tail⟩

/-- Reversing orientation preserves membership in `paths`. -/
theorem reverse_mem_paths {p : List V} {j : ℕ} (hp : p ∈ paths G j) : p.reverse ∈ paths G j := by
  obtain ⟨hl, hn, hc⟩ := mem_paths.mp hp
  exact mem_paths.mpr ⟨by simpa, by simpa, List.isChain_reverse.mpr (hc.imp fun {_ _} h => h.symm)⟩

/-- Removing the last vertex from a path of positive length gives a shorter path. -/
theorem dropLast_mem_paths {p : List V} {j : ℕ} (hp : p ∈ paths G (j+1)) : p.dropLast ∈ paths G j := by
  simpa using reverse_mem_paths (tail_mem_paths (reverse_mem_paths hp))

/-- Each shorter path extends at its first end by any neighbor not already on it. -/
theorem card_paths_succ_lower {d D j : ℕ} (hd : BetweenDegrees G d D) :
    (paths G j).card * (d - (j+1)) ≤ (paths G (j+1)).card := by
  rw [mul_comm]
  apply mul_card_image_le_card_of_maps_to (f := List.tail) (fun p hp => tail_mem_paths hp)
  intro p hp
  obtain ⟨hl, hn, hc⟩ := mem_paths.mp hp
  cases p with
  | nil => simp at hl
  | cons v q =>
    calc
      d - (j+1) ≤ (G.neighborFinset v).card - (v :: q).toFinset.card := by
        rw [List.toFinset_card_of_nodup hn, hl]
        exact Nat.sub_le_sub_right (hd v).1 _
      _ ≤ (G.neighborFinset v \ (v :: q).toFinset).card := le_card_sdiff _ _
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun w => w :: v :: q) _ (fun _ _ _ _ h => (List.cons.inj h).1)
        intro w hw
        obtain ⟨ha, hu⟩ := mem_sdiff.mp hw
        refine mem_filter.mpr ⟨mem_paths.mpr ⟨?_, List.nodup_cons.mpr ⟨by simpa using hu, hn⟩,
          List.IsChain.cons_cons ((G.mem_neighborFinset v w).mp ha).symm hc⟩, rfl⟩
        exact congrArg (· + 1) hl

theorem card_paths_lower {d D j : ℕ} (hd : BetweenDegrees G d D) :
    Fintype.card V * (d-j)^j ≤ (paths G j).card := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [← card_univ]
    exact card_le_card_of_injOn (fun v => [v])
      (fun v _ => mem_paths.mpr ⟨rfl, List.nodup_singleton v, .singleton v⟩)
      (fun _ _ _ _ h => (List.cons.inj h).1)
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    apply (Nat.mul_le_mul_right _ <| le_trans ?_ ih).trans (card_paths_succ_lower hd)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j)

/-- A family of paths has size at most `D` times the size of any family containing all its tails. -/
theorem card_le_of_tail_mem {d D j : ℕ} (hd : BetweenDegrees G d D) {P Q : Finset (List V)}
    (hP : P ⊆ paths G (j+1)) (hQ : ∀ p ∈ P, p.tail ∈ Q) : P.card ≤ Q.card * D := by
  let ext : List V → Finset (List V)
    | [] => ∅
    | v :: q => (G.neighborFinset v).image (fun w => w :: v :: q)
  apply (card_le_card (show P ⊆ Q.biUnion ext from ?_)).trans
    (card_biUnion_le_card_mul _ _ _ ?_)
  · intro p hp
    refine mem_biUnion.mpr ⟨p.tail, hQ _ hp, ?_⟩
    obtain ⟨hl, _, hc⟩ := mem_paths.mp (hP hp)
    match p with
    | [] | [_] => simp at hl
    | w :: v :: q => exact mem_image.mpr ⟨w, (G.mem_neighborFinset v w).mpr hc.rel.symm, rfl⟩
  · intro q _
    cases q with
    | nil => simp [ext]
    | cons v q => exact card_image_le.trans (hd v).2

/-- The same one-step upper bound when removing the last vertex. -/
theorem card_le_of_dropLast_mem {d D j : ℕ} (hd : BetweenDegrees G d D) {P Q : Finset (List V)}
    (hP : P ⊆ paths G (j+1)) (hQ : ∀ p ∈ P, p.dropLast ∈ Q) : P.card ≤ Q.card * D := by
  rw [← card_image_of_injective P List.reverse_injective, ← card_image_of_injective Q List.reverse_injective]
  apply card_le_of_tail_mem hd (j := j)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact reverse_mem_paths (hP hp)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    simpa using mem_image_of_mem List.reverse (hQ p hp)

theorem card_extensions {d D j n z : ℕ} (hd : BetweenDegrees G d D) (T : Finset (List V))
    (hz : z+j ≤ n) : ((paths G n).filter (fun p => (p.drop z).take (j+1) ∈ T)).card ≤
      T.card * D^(n-j) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  rw [Nat.add_sub_cancel_left]
  induction r generalizing z with
  | zero =>
    have : z = 0 := by omega
    subst z
    simp only [Nat.add_zero, List.drop_zero, pow_zero, mul_one]
    apply card_le_card
    intro p hp
    obtain ⟨h, ht⟩ := mem_filter.mp hp
    rwa [← (mem_paths.mp h).1, List.take_length] at ht
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    -- Delete a vertex outside the prescribed slice: the last if `z = 0`, the first otherwise.
    cases z with
    | zero =>
      apply le_trans (card_le_of_dropLast_mem hd (filter_subset _ _) (Q :=
        (paths G (j+r)).filter (fun p => (p.drop 0).take (j+1) ∈ T)) ?_)
        (Nat.mul_le_mul_right _ (ih (z := 0) (by omega)))
      intro p hp
      obtain ⟨h, ht⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨dropLast_mem_paths h, ?_⟩
      simpa [List.dropLast_eq_take, (mem_paths.mp h).1, List.take_take,
        Nat.min_eq_left (show j+1 ≤ j+r+1 by omega)] using ht
    | succ z =>
      apply le_trans (card_le_of_tail_mem hd (filter_subset _ _) (Q :=
        (paths G (j+r)).filter (fun p => (p.drop z).take (j+1) ∈ T)) ?_)
        (Nat.mul_le_mul_right _ (ih (z := z) (by omega)))
      intro p hp
      obtain ⟨h, ht⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨tail_mem_paths h, by simpa only [List.drop_tail] using ht⟩

theorem card_paths_start {d D j : ℕ} (hd : BetweenDegrees G d D) (X : Finset V) :
    ((paths G j).filter (fun p => ∃ x ∈ X, p.head? = some x)).card ≤ X.card * D^j := by
  let T := X.image (fun x => [x])
  calc
    _ ≤ ((paths G j).filter (fun p => (p.drop 0).take (0+1) ∈ T)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨h, x, hx, hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h, by simpa [T, List.take_one, hp] using mem_image_of_mem (fun x => [x]) hx⟩
    _ ≤ T.card * D^(j-0) := card_extensions hd T (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ card_image_le

/-- At a fixed internal position, paths through `v` inject into pairs of selected paths:
    their prefix ending at `v` and their suffix starting at `v`. -/
theorem card_between_adm_through {L j m : ℕ} (hb : bounded S L j) (hm : 1 ≤ m) (hmj : m < j)
    (x y v : V) : ((between (adm G S j) x y).filter (fun p => p[m]? = some v)).card ≤ L^2 := by
  calc
    _ ≤ ((between (S m) x v) ×ˢ (between (S (j-m)) v y)).card := by
      apply card_le_card_of_injOn (fun p => (p.take (m+1), p.drop m))
      · intro p hp
        obtain ⟨hP, hv⟩ := mem_filter.mp hp
        obtain ⟨ha, hx, hy⟩ := mem_filter.mp hP
        obtain ⟨h, hs⟩ := mem_filter.mp ha
        have hl := (mem_paths.mp h).1
        refine mem_product.mpr ⟨mem_filter.mpr ⟨?_, ?_, ?_⟩, mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
        · simpa using hs m hm hmj 0 (by omega)
        · simp [List.head?_take, hx]
        · simp [List.getLast?_take, hv]
        · have ht := hs (j-m) (by omega) (by omega) m (by omega)
          rwa [List.take_of_length_le (by simp only [List.length_drop, hl]; omega)] at ht
        · simpa only [List.head?_drop] using hv
        · simp [List.getLast?_drop, hl, show ¬ j+1 ≤ m by omega, hy]
      · intro p _ q _ he
        have h := congrArg (fun a : List V × List V => a.1 ++ a.2.tail) he
        simpa using h
    _ ≤ L^2 := by
      rw [card_product, pow_two]
      exact Nat.mul_le_mul (hb m hm hmj x v) (hb _ (by omega) (by omega) v y)

omit [Fintype V] in
/-- Express a nodup list with prescribed endpoints by its tuple of internal vertices. -/
theorem exists_internal_tuple {p : List V} {i : ℕ} {x y : V} (hl : p.length = i+1+1)
    (hn : p.Nodup) (hx : p.head? = some x) (hy : p.getLast? = some y) :
    ∃ f : Fin i → V, p = x :: (List.ofFn f ++ [y]) ∧ Function.Injective f ∧
      ∀ k, f k ≠ x ∧ f k ≠ y := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hx
  have hl' : l.length = i+1 := by simpa using hl
  have hl0 : l ≠ [] := by rintro rfl; simp at hl'
  rw [List.getLast?_cons_of_ne_nil hl0] at hy
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  obtain ⟨f, hf⟩ := exists_ofFn_eq (show q.length = i by simpa using hl')
  subst q
  obtain ⟨hx', hnd⟩ := List.nodup_cons.mp hn
  obtain ⟨hnd', _, hdis⟩ := List.nodup_append.mp hnd
  refine ⟨f, rfl, List.nodup_ofFn.mp hnd', ?_⟩
  intro k
  have hk : f k ∈ List.ofFn f := List.mem_ofFn.mpr ⟨k, rfl⟩
  exact ⟨fun h => hx' (List.mem_append_left _ (h ▸ hk)), hdis _ hk _ (by simp)⟩

theorem join_of_rich {i L T B : ℕ} (hb : bounded S L (i+1)) (hT : B * i * L^2 < T)
    {x y : V} (hxy : T ≤ (between (adm G S (i+1)) x y).card) (A : Finset V) (hA : A.card ≤ B) :
    ∃ f : Fin i → V, Function.Injective f ∧ (∀ k, f k ∉ A ∧ f k ≠ x ∧ f k ≠ y) ∧
      (x :: (List.ofFn f ++ [y])).IsChain G.Adj := by
  let P := between (adm G S (i+1)) x y
  let K := A ×ˢ (univ : Finset (Fin i))
  let hit (a : V × Fin i) := P.filter (fun p => p[a.2.val+1]? = some a.1)
  have hc : (K.biUnion hit).card ≤ B * i * L^2 := by
    calc
      _ ≤ K.card * L^2 := by
        apply card_biUnion_le_card_mul
        intro a _
        exact card_between_adm_through hb (Nat.succ_le_succ (Nat.zero_le _))
          (Nat.succ_lt_succ a.2.isLt) x y a.1
      _ ≤ _ := by
        simp only [K, card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
  obtain ⟨p, hp, hnot⟩ := exists_mem_notMem_of_card_lt_card ((hc.trans_lt hT).trans_le hxy)
  obtain ⟨ha, hx, hy⟩ := mem_filter.mp hp
  obtain ⟨hl, hn, hchain⟩ := mem_paths.mp (mem_filter.mp ha).1
  obtain ⟨f, he, hi, hends⟩ := exists_internal_tuple hl hn hx hy
  refine ⟨f, hi, ?_, he ▸ hchain⟩
  intro k
  refine ⟨fun h => hnot (mem_biUnion.mpr ⟨(f k, k), mem_product.mpr ⟨h, mem_univ _⟩,
    mem_filter.mpr ⟨hp, ?_⟩⟩), hends k⟩
  rw [he, List.getElem?_cons_succ, List.getElem?_append_left (by simpa only [List.length_ofFn] using k.isLt)]
  simp

end Erdos571.Paths
