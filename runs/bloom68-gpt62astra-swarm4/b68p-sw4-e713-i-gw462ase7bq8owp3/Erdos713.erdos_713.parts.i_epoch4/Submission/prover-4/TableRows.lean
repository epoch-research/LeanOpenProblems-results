import Submission.LatinDefs

/-! # From a dense partial Latin table to normalized permutation rows -/

open Finset

namespace E713.Scale.Table

variable {m : ℕ}

/-- The actual occupied columns, independent of any completion of a row. -/
private noncomputable def active (T : Table m) (r : Fin m) : Finset (Fin m) := by
  classical
  exact univ.filter fun x => ∃ s, T.cell r x s

private theorem total_active (T : Table m) : ∑ r, (active T r).card = T.filled := by
  simp only [active, filled, occupied, card_filter, Fintype.sum_prod_type]

private theorem split_card (s : Finset (Fin m)) : (sᶜ.card : ℝ) + s.card = m := by
  exact_mod_cast (show sᶜ.card + s.card = m by simp)

/-- Markov's inequality for the holes, with threshold `e*m` per row. -/
private theorem good_rows (T : Table m) {e : ℝ} (hm : 0 < m) (he : 0 < e)
    (hfilled : (1 - e^2) * (m : ℝ)^2 ≤ T.filled) :
    ∃ G : Finset (Fin m), (1-e)*m ≤ G.card ∧
      ∀ r ∈ G, ((active T r)ᶜ.card : ℝ) ≤ e*m := by
  classical
  have total : (∑ r, (active T r)ᶜ.card) + T.filled = m^2 := by
    rw [← total_active, ← sum_add_distrib]
    simp [card_compl_add_card, sq]
  have total' : (∑ r, ((active T r)ᶜ.card : ℝ)) + T.filled = (m : ℝ)^2 := by
    exact_mod_cast total
  let G := univ.filter fun r => ((active T r)ᶜ.card : ℝ) ≤ e*m
  have upper : (Gᶜ.card : ℝ) * (e*m) ≤ (e*m)^2 := calc
    _ = ∑ _ ∈ Gᶜ, (e*m) := by simp
    _ ≤ ∑ r ∈ Gᶜ, ((active T r)ᶜ.card : ℝ) := by
      apply sum_le_sum
      intro r hr
      exact le_of_lt (by simpa [G] using hr)
    _ ≤ ∑ r, ((active T r)ᶜ.card : ℝ) := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    _ ≤ _ := by nlinarith only [total', hfilled]
  have cut := le_of_mul_le_mul_right (by simpa only [sq] using upper) (by positivity : 0 < e*m)
  refine ⟨G, ?_, fun r hr => (mem_filter.mp hr).2⟩
  linarith only [cut, split_card G]

/-- Extend the partial injection of one row to a permutation; it still represents every
occupied cell of that row. `exists_extending_pair` implements `Equiv.extendSubtype`. -/
private theorem complete_row (T : Table m) (r : Fin m) :
    ∃ p : Equiv.Perm (Fin m), ∀ x ∈ active T r, T.cell r x (p x) := by
  classical
  have hs (x : active T r) : ∃ s, T.cell r x s := (mem_filter.mp x.property).2
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (T.col_unique (hxy ▸ hf x) (hf y))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hinj
  refine ⟨p, fun x hx => ?_⟩
  rw [hp ⟨x, hx⟩]
  exact hf ⟨x, hx⟩

/-- Normalize on the output, so the base row is the identity and relative rows are unchanged. -/
private def normRow (p : Fin m → Equiv.Perm (Fin m)) (b r : Fin m) : Equiv.Perm (Fin m) :=
  (p b)⁻¹ * p r

private theorem normRow_base (p : Fin m → Equiv.Perm (Fin m)) (b : Fin m) :
    normRow p b b = 1 := by simp [normRow]

private theorem normRow_rel (p : Fin m → Equiv.Perm (Fin m)) (b i j : Fin m) :
    (normRow p b j)⁻¹ * normRow p b i = (p j)⁻¹ * p i := by simp [normRow, mul_assoc]

/-- If `x` and `g x` are active in both rows, the equal symbols at `(i,x)` and
`(j,g x)` force the other diagonal to agree, hence `g (g x) = x`. -/
private theorem relative_square (T : Table m) {i j : Fin m} (p q : Equiv.Perm (Fin m))
    (hp : ∀ x ∈ active T i, T.cell i x (p x)) (hq : ∀ x ∈ active T j, T.cell j x (q x)) :
    err ((q⁻¹ * p) * (q⁻¹ * p)) 1 ≤ 2 * ((active T i)ᶜ.card + (active T j)ᶜ.card) := by
  classical
  let g := q⁻¹ * p
  let H := (active T i)ᶜ ∪ (active T j)ᶜ
  have both {x : Fin m} (hx : x ∉ H) : x ∈ active T i ∧ x ∈ active T j := by
    simpa [H, not_or] using hx
  have fixed (x : Fin m) (hx : x ∉ H) (hy : g x ∉ H) : (g * g) x = x := by
    have diag : q (g x) = p x := q.apply_symm_apply _
    have cross := T.rect (hp x (both hx).1) (hp (g x) (both hy).1) (hq x (both hx).2)
      (diag ▸ hq (g x) (both hy).2)
    exact q.symm_apply_eq.mpr cross
  have cover : (univ.filter fun x => (g*g) x ≠ x) ⊆ H ∪ H.map g.symm.toEmbedding := by
    intro x hx
    by_contra hn
    have h : x ∉ H ∧ g x ∉ H := by
      simpa only [mem_union, mem_map_equiv, Equiv.symm_symm, not_or] using hn
    exact (mem_filter.mp hx).2 (fixed x h.1 h.2)
  calc
    err (g*g) 1 ≤ (H ∪ H.map g.symm.toEmbedding).card := card_le_card cover
    _ ≤ H.card + (H.map g.symm.toEmbedding).card := card_union_le _ _
    _ = H.card + H.card := by rw [card_map]
    _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add (card_union_le _ _) (card_union_le _ _)

private theorem err_triangle (p q r : Equiv.Perm (Fin m)) : err p r ≤ err p q + err q r :=
  hammingDist_triangle (β := fun _ : Fin m => Fin m) p q r

private theorem err_symm (p q : Equiv.Perm (Fin m)) : err p q = err q p :=
  hammingDist_comm (β := fun _ : Fin m => Fin m) p q

private theorem err_mul_right (p q r : Equiv.Perm (Fin m)) : err (p*r) (q*r) = err p q := by
  unfold err
  apply card_equiv r
  intro x
  constructor <;> intro h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩

private theorem err_inv (g : Equiv.Perm (Fin m)) : err g g⁻¹ = err (g*g) 1 := by
  simpa only [inv_mul_cancel] using (err_mul_right g g⁻¹ g).symm

/-- Use the two intermediate permutations `u⁻¹*v` and `(u⁻¹*v)⁻¹` in the Hamming triangle. -/
private theorem comm_le (u v : Equiv.Perm (Fin m)) :
    err (u*v) (v*u) ≤ err (u*u) 1 + err ((u⁻¹*v)*(u⁻¹*v)) 1 + err (v*v) 1 := by
  let g := u⁻¹*v
  have left : err (u*v) g = err u u⁻¹ := err_mul_right _ _ _
  have right : err g⁻¹ (v*u) = err v v⁻¹ := by
    simp only [g, mul_inv_rev, inv_inv, err_mul_right]
    exact err_symm _ _
  calc
    _ ≤ err (u*v) g + err g (v*u) := err_triangle _ _ _
    _ ≤ err (u*v) g + (err g g⁻¹ + err g⁻¹ (v*u)) := Nat.add_le_add_left (err_triangle _ _ _) _
    _ = _ := by rw [left, right, err_inv u, err_inv v, err_inv g, add_assoc]

/-- Discard sparse rows and complete the retained rows to permutations, normalized by
one retained row's inverse on the output. The active inputs are the original occupied
columns. The rectangle law controls the Hamming errors of squares and commutators. -/
theorem denseRows (T : Table m) {e : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/10)
    (hfilled : (1 - e^2) * (m : ℝ)^2 ≤ T.filled) : Nonempty (DenseRows m e) := by
  classical
  obtain ⟨G, hG, holes⟩ := good_rows T hm he hfilled
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < (1-e)*(m : ℝ) := mul_pos (by linarith) hm'
  obtain ⟨b, hb⟩ := card_pos.mp (Nat.cast_pos.mp (hpos.trans_le hG))
  choose p hp using complete_row T
  let u (i : G) := normRow p b i.val
  have full (i : G) : (1-e)*m ≤ (active T i.val).card := by
    linarith only [split_card (active T i.val), holes i.val i.property]
  -- Any common active agreement identifies the rows (also after normalization).
  have det (i j : G) {x : Fin m} (hi : x ∈ active T i.val) (hj : x ∈ active T j.val)
      (h : u i x = u j x) : i = j := by
    have h' : p i.val x = p j.val x := ((p b)⁻¹).injective h
    exact Subtype.ext (T.row_unique (h' ▸ hp i.val x hi) (hp j.val x hj))
  have inj : Function.Injective u := by
    intro i j h
    have hover : (active T i.val ∩ active T j.val).Nonempty := by
      apply inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
      simp only [card_univ, Fintype.card_fin]
      have hlt : (m : ℝ) < (active T i.val).card + ((active T j.val).card : ℝ) := by
        nlinarith only [full i, full j, mul_pos (show 0 < 1-2*e by linarith) hm']
      exact_mod_cast hlt
    obtain ⟨x, hx⟩ := hover
    exact det i j (mem_inter.mp hx).1 (mem_inter.mp hx).2 (congrArg (fun z : Equiv.Perm _ => z x) h)
  have pair (i j : G) : (err (((u j)⁻¹*u i)*((u j)⁻¹*u i)) 1 : ℝ) ≤ 4*e*m := by
    simp only [u, normRow_rel]
    have bound : (err (((p j.val)⁻¹*p i.val)*((p j.val)⁻¹*p i.val)) 1 : ℝ) ≤
        2 * (((active T i.val)ᶜ.card : ℝ) + (active T j.val)ᶜ.card) := by
      exact_mod_cast relative_square T (p i.val) (p j.val) (hp i.val) (hp j.val)
    linarith only [bound, holes i.val i.property, holes j.val j.property]
  have sqBound (i : G) : (err (u i * u i) 1 : ℝ) ≤ 4*e*m := by
    simpa only [u, normRow_base, inv_one, one_mul] using pair i ⟨b, hb⟩
  have commBound (i j : G) : (err (u i*u j) (u j*u i) : ℝ) ≤ 12*e*m := by
    have bound : (err (u i*u j) (u j*u i) : ℝ) ≤ (err (u i*u i) 1 : ℝ) +
        err (((u i)⁻¹*u j)*((u i)⁻¹*u j)) 1 + err (u j*u j) 1 := by
      exact_mod_cast comm_le (u i) (u j)
    linarith only [bound, sqBound i, sqBound j, pair j i]
  let A := univ.image u
  let act := Function.extend u (fun i : G => active T i.val) (fun _ => ∅)
  have hact (i : G) : act (u i) = active T i.val := inj.extend_apply _ _ i
  have cardA : A.card = G.card := (card_image_of_injective univ inj).trans (by simp)
  have repr {z} (hz : z ∈ A) : ∃ i, u i = z := by
    obtain ⟨i, _, hi⟩ := mem_image.mp hz
    exact ⟨i, hi⟩
  refine ⟨{ A := A, act := act, card_le := ?_, card_ge := ?_, full := ?_, det := ?_,
            inv_bound := ?_, comm_bound := ?_ }⟩
  · rw [cardA]; simpa using card_le_univ G
  · rwa [cardA]
  · intro z hz
    obtain ⟨i, rfl⟩ := repr hz
    rw [hact]; exact full i
  · intro z w hz hw x hx hy eqv
    obtain ⟨i, rfl⟩ := repr hz
    obtain ⟨j, rfl⟩ := repr hw
    rw [hact] at hx hy
    exact congrArg u (det i j hx hy eqv)
  · intro z hz
    obtain ⟨i, rfl⟩ := repr hz
    exact sqBound i
  · intro z hz w hw
    obtain ⟨i, rfl⟩ := repr hz
    obtain ⟨j, rfl⟩ := repr hw
    exact commBound i j

end E713.Scale.Table
