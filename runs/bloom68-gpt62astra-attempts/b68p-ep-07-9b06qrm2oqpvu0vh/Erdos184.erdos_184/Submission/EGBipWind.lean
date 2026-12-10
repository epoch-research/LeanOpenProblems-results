import Submission.EGBase

/-!
# Winding budget for a successor system

Edges have persistent indices, tails `a` and heads `b`. Re-pairing at a vertex changes
only the permutation of indices, not the indexed undirected edges. We extract a shortest
positive segment returning to its starting vertex and close it by swapping two successors.
-/

namespace EG.Bip

open Finset Function

variable {I V : Type*} [LinearOrder V]

/-- Undirected edge forgetful map. -/
def uv (a b : I → V) (i : I) : Sym2 V := s(a i, b i)

/-- Count weak two-step descents. Only the incoming edge and its successor are needed. -/
def drops (a b : I → V) (p : Equiv.Perm I) (S : Finset I) : ℕ :=
  (S.filter fun i ↦ b (p i) ≤ a i).card

private theorem rot_val {k : ℕ} (j : Fin k) :
    (finRotate k j).val = (j.val + 1) % k := by
  let := j.neZero
  simp [finRotate_apply, Fin.val_add, Nat.add_mod_mod]

/-- The list certificate associated to a cycle indexed by `Fin k`. -/
private theorem ring_ofFn_eq {k : ℕ} (f : Fin k → V) :
    ring (List.ofFn f) = univ.image (fun j ↦ s(f j, f (finRotate k j))) := by
  classical
  ext e
  simp only [ring, List.mem_toFinset, List.mem_iff_getElem, List.length_map,
    List.length_zip, List.length_rotate, List.length_ofFn, min_self, List.getElem_map,
    List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j,hj⟩, ?_⟩
    congr 2
    exact Fin.ext (rot_val _)
  · rintro ⟨j, rfl⟩
    refine ⟨j.val, j.isLt, ?_⟩
    congr 2
    exact Fin.ext (rot_val _).symm

private theorem swap_drops (a b : I → V) (p : Equiv.Perm I) (S : Finset I)
    (i j : I) (hi : i ∈ S) (hj : j ∈ S) [DecidableEq I] :
    drops a b ((Equiv.swap i j).trans p) S ≤ drops a b p S + 1 := by
  classical
  by_cases h : i = j
  · subst j; simp [drops]
  let R := (S.erase i).erase j
  have hij : j ∈ S.erase i := mem_erase.mpr ⟨Ne.symm h, hj⟩
  have seq : S = insert i (insert j R) := by simp [R, hij, hi]
  have ir : i ∉ insert j R := by simp [R, h]
  have jr : j ∉ R := by simp [R]
  let c (q : Equiv.Perm I) (t : I) : ℕ := if b (q t) ≤ a t then 1 else 0
  have form (q : Equiv.Perm I) : drops a b q S = c q i + (c q j + ∑ t ∈ R, c q t) := by
    rw [drops, card_filter, seq,
      sum_insert ir, sum_insert jr]
  let q := (Equiv.swap i j).trans p
  have same : ∑ t ∈ R, c q t = ∑ t ∈ R, c p t := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨htj, hti, -⟩ := (show t ≠ j ∧ t ≠ i ∧ t ∈ S by simpa [R] using ht)
    simp [q, c, Equiv.swap_apply_of_ne_of_ne hti htj]
  change drops a b q S ≤ _
  rw [form, form, same]
  simp only [c, q, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs <;> first | omega | order

/-- Each shore supplies a maximum, hence a weak descent, in every nonempty closed system. -/
private theorem two_drops (a b : I → V) (side : V → Bool) (op : ∀ i, side (b i) = !side (a i))
    (p : Equiv.Perm I) (hnext : ∀ i, a (p i) = b i) (S : Finset I) (hne : S.Nonempty)
    (hs : ∀ i ∈ S, p i ∈ S) : 2 ≤ drops a b p S := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hex (c : Bool) : ∃ i ∈ S, side (a i) = c := by
    by_cases hh : side (a u) = c
    · exact ⟨u, hu, hh⟩
    · refine ⟨p u, hs _ hu, ?_⟩
      rw [hnext, op]; revert hh; cases side (a u) <;> cases c <;> decide
  have get (c : Bool) : ∃ i ∈ S.filter (fun i ↦ b (p i) ≤ a i), side (a i) = c := by
    let T := S.filter fun i ↦ side (a i) = c
    obtain ⟨i, hi, hm⟩ := T.exists_max_image a (by simpa [T, Finset.Nonempty] using hex c)
    obtain ⟨hiS, hiC⟩ := mem_filter.mp hi
    refine ⟨i, mem_filter.mpr ⟨hiS, ?_⟩, hiC⟩
    rw [← hnext (p i)]
    apply hm
    simp [T, hs _ (hs i hiS), hnext, op, hiC]
  obtain ⟨i, hi, hi'⟩ := get false
  obtain ⟨j, hj, hj'⟩ := get true
  have hij : i ≠ j := by rintro rfl; simp_all
  have hsub : {i,j} ⊆ S.filter (fun t ↦ b (p t) ≤ a t) := by
    exact insert_subset hi (singleton_subset_iff.mpr hj)
  simpa [drops, hij] using card_le_card hsub

/-- Find the segment between two closest equal tails along the permutation. -/
private theorem segment [Fintype I] (a : I → V) (S : Finset I) (p : Equiv.Perm I)
    (hne : S.Nonempty) (hs : ∀ i ∈ S, p i ∈ S) :
    ∃ (k : ℕ) (u : I), 0 < k ∧ u ∈ S ∧ a ((p ^ k) u) = a u ∧
      Injective (fun j : Fin k ↦ a ((p ^ (j : ℕ)) u)) := by
  classical
  let P := fun k : ℕ ↦ 0 < k ∧ ∃ u ∈ S, a ((p^k) u) = a u
  obtain ⟨u,hu⟩ := hne
  have ex : ∃ k, P k := ⟨orderOf p, orderOf_pos p, u, hu, by simp [pow_orderOf_eq_one]⟩
  let k := Nat.find ex
  obtain ⟨hk, u, hu, hret⟩ := (Nat.find_spec ex : P k)
  refine ⟨k, u, hk, hu, hret, ?_⟩
  have mem (n : ℕ) : (p^n) u ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [pow_succ', Equiv.Perm.mul_apply] using hs _ ih
  have no {m n : ℕ} (hm : m < n) (hn : n < k) (ha : a ((p^m) u) = a ((p^n) u)) : False := by
    apply Nat.find_min ex (show n-m < k by omega)
    refine ⟨by omega, _, mem m, ?_⟩
    rwa [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hm.le, eq_comm]
  intro i j he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (no h j.isLt he).elim
  · exact h
  · exact (no h i.isLt he.symm).elim


private theorem pack_ring {v : List V} (hn : v.Nodup) (hv : v ≠ []) : Pack (ring v) 1 := by
  rcases v with _ | ⟨x, _ | ⟨y, _ | ⟨z,l⟩⟩⟩
  · contradiction
  · simpa [ring, List.rotate_cons_succ] using Pack.one s(x,x)
  · simpa [ring, List.rotate_cons_succ] using Pack.one s(y,x)
  · exact Pack.cycle _ hn (by simp)

/-- In a simple bipartite graph, a successor system packs for its winding budget. -/
theorem winding_pack [Fintype I] (a b : I → V) (side : V → Bool)
    (op : ∀ i, side (b i) = !side (a i)) (inj : Injective (uv a b)) (S : Finset I)
    (p : Equiv.Perm I) (hnext : ∀ i, a (p i) = b i) (hs : ∀ i, p i ∈ S ↔ i ∈ S) :
    Pack (S.image (uv a b)) (drops a b p S) := by
  classical
  induction S using Finset.strongInduction generalizing p with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa [drops] using (Pack.empty (V := V))
    obtain ⟨k,u,hk,hu,hret,hsimple⟩ := segment a S p hne (fun i ↦ (hs i).mpr)
    cases k with
    | zero => omega
    | succ n =>
      let f (j : Fin (n+1)) := (p ^ j.val) u
      have hsimple' : Injective (a ∘ f) := hsimple
      have hf : Injective f := hsimple'.of_comp
      have h0 : f 0 = u := by simp [f]
      have fmem (j : Fin (n+1)) : f j ∈ S := by
        have aux (m : ℕ) : (p^m) u ∈ S := by
          induction m with
          | zero => simpa
          | succ m hm => simpa [pow_succ', Equiv.Perm.mul_apply] using (hs _).mpr hm
        exact aux _
      let i := f (Fin.last n)
      let j := p.symm u
      have hi : i ∈ S := fmem _
      have hj : j ∈ S := (hs _).mp (by simpa [j])
      have hpi : p i = (p^(n+1)) u := by simp [i, f, pow_succ', Equiv.Perm.mul_apply]
      have hends : b i = b j := by simpa [← hnext, hpi, j] using hret
      let q := (Equiv.swap i j).trans p
      have qnext (t : I) : a (q t) = b t := by
        by_cases ht : t = i
        · simp [ht, q, hnext, hends]
        by_cases ht' : t = j
        · simp [ht', q, hnext, hends]
        simp [q, Equiv.swap_apply_of_ne_of_ne ht ht', hnext]
      have qS (t : I) : q t ∈ S ↔ t ∈ S := by
        by_cases ht : t = i
        · simp [ht, q, hs, hi, hj]
        by_cases ht' : t = j
        · simp [ht', q, hs, hi, hj]
        simp [q, hs, Equiv.swap_apply_of_ne_of_ne ht ht']
      have qf (t : Fin (n+1)) : q (f t) = f (finRotate _ t) := by
        by_cases ht : t = Fin.last n
        · subst t
          simp [i, j, q, h0]
        have hti : f t ≠ i := fun he ↦ ht (hf he)
        have step : p (f t) = f (finRotate _ t) := by
          simp only [f, coe_finRotate_of_ne_last ht, pow_succ', Equiv.Perm.mul_apply]
        have htj : f t ≠ j := by
          intro he
          have hh : f (finRotate _ t) = f 0 := by
            rw [← step, he, h0]; exact p.apply_symm_apply _
          exact ht ((finRotate _).injective (by simpa using hf hh))
        simpa [q, Equiv.swap_apply_of_ne_of_ne hti htj] using step
      let C := univ.image f
      have hC : C ⊆ S := by simpa [C, image_subset_iff] using fmem
      have neC : C.Nonempty := ⟨_, mem_image_of_mem f (mem_univ (0 : Fin (n+1)))⟩
      have closed : C.image q ⊆ C := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := mem_image.mp he
        obtain ⟨t, -, rfl⟩ := mem_image.mp hv
        rw [qf]; exact mem_image_of_mem f (mem_univ _)
      have eqC : C.image q = C := eq_of_subset_of_card_le closed (by simp [card_image_of_injective _ q.injective])
      have qC (t : I) : q t ∈ C ↔ t ∈ C := by
        conv_lhs => rw [← eqC]
        simp [q.injective.eq_iff]
      have cycle : Pack (C.image (uv a b)) 1 := by
        have eqr : ring (List.ofFn (a ∘ f)) = C.image (uv a b) := by
          rw [ring_ofFn_eq, image_image]
          apply image_congr; intro t _
          simp only [uv, ← qf, qnext, comp_apply]
        rw [← eqr]
        apply pack_ring (List.nodup_ofFn.mpr hsimple')
        simp
      have rest := ih (S \ C) (sdiff_ssubset hC neC) q qnext
        (fun t ↦ by simp [mem_sdiff, qS, qC])
      have hd : Disjoint C (S \ C) := Finset.disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h
      have part := cycle.join rest ((disjoint_image inj).mpr hd)
      rw [← image_union, union_sdiff_of_subset hC] at part
      refine part.mono ?_
      have two := two_drops a b side op q qnext C neC (fun t ↦ (qC t).mpr)
      have inc := swap_drops a b p S i j hi hj
      have sumc : drops a b q C + drops a b q (S \ C) = drops a b q S := by
        rw [drops, drops, drops, ← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset hC]
        exact hd.mono (filter_subset _ _) (filter_subset _ _)
      change drops a b q S ≤ drops a b p S + 1 at inc
      omega

end EG.Bip
